module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa Cortadellas Benitez, Carlos
   D'Andrea, Ana Belen de Felipe, Joel Hurtado Moreno, M. Eulalia Montoro, "On the effective
   Pourchet's Theorem", arXiv:2511.11783, https://arxiv.org/abs/2511.11783. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
import PaperLib.LinearAlgebra.QuadraticForm.CasselsPfister
import PaperLib.NumberTheory.FunctionField.HasseMinkowski.Local
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import PaperLib.NumberTheory.QuadraticForm.Meyer
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.LocalField.Quaternion.Invariant
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Pourchet's Sum-of-Four-Squares Criterion and Arithmetic of Sums of Squares

This module formalizes the polynomial sums-of-squares foundations and Pourchet's theorem
(`Theorem \ref{padic}`, Pourchet 1971 Proposition 10) from Section 1 (`\eqref{pct}`) and
Section 2 (`\label{back}`) of *On the effective Pourchet's Theorem* (`arXiv:2511.11783`),
proved under standard Lean axioms:

1. **Sums of 4 and 5 squares arithmetic (`\eqref{pct}`)**: multiplicative closure of
   `Ring.sumSqBounded R 4` via Euler's four-square identity (`sumSqBounded_four_mul`), inclusion
   into `Ring.sumSqBounded R 5` (`sumSqBounded_four_subset_five`,
   `sub_sq_mem_sumSqBounded_four_imp_five`), Lagrange's four-square representation of nonnegative
   rationals (`rat_nonneg_mem_sumSqBounded_four`, `poly_rat_nonneg_const_mem_sumSqBounded_four`),
   and invariance under affine substitution (`sumSqBounded_four_comp_affine`).
2. **Dyadic local obstruction over finite extensions of $\mathbb{Q}_2$**:
   - Even-degree finite extensions $L/\mathbb{Q}_2$ represent $-1$ as a sum of two squares
     (`even_finrank_padicTwo_neg_one_mem_sumSqBounded_two`) via local Hasse invariant scaling.
   - Odd-degree finite extensions $L/\mathbb{Q}_2$ do not represent $-1$ as a sum of two squares
     (`odd_finrank_padicTwo_neg_one_notMem_sumSqBounded_two`) via Springer's odd-degree theorem.
   - Any irreducible factor $q \in \mathbb{Q}_2[x]$ occurring with odd multiplicity in a sum of
     four squares in $\mathbb{Q}_2[x]$ has even degree
     (`even_natDegree_of_odd_multiplicity_sumSqBounded_four_padicTwo`).
3. **Pourchet's Theorem (`Theorem \ref{padic}`, Pourchet 1971 Proposition 10)**:
   - `pourchet_sumFourSquares_tfae`: equivalence for nonzero $f \in \mathbb{Q}[x]$ between
     (1) $f \in \Sigma_4(\mathbb{Q}[x])$,
     (2) $\mathrm{lc}(f) > 0$ and $-1 \in \Sigma_2(\mathbb{Q}[x]/(p))$ for every irreducible factor
         $p$ of $f$ of odd multiplicity, and
     (3) $f(t) \ge 0$ for all $t \in \mathbb{R}$ and every irreducible factor
         $q \in \mathbb{Q}_2[x]$ of $f$ of odd multiplicity has even degree.
   - Direct corollaries `mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo` and
     `notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo`.

## Source correspondence

- Equation `\eqref{pct}`: `sumSqBounded_four_mul`, `sumSqBounded_four_subset_five`,
  `sub_sq_mem_sumSqBounded_four_imp_five`, `rat_nonneg_mem_sumSqBounded_four`,
  `poly_rat_nonneg_const_mem_sumSqBounded_four`, `sumSqBounded_four_comp_affine`.
- `Theorem \ref{padic}` (Pourchet 1971 Proposition 10): `pourchet_sumFourSquares_tfae`,
  `mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo`,
  `notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo`.
-/

public section

namespace Papers.arxiv_2511_11783

open Polynomial QuadraticForm QuadraticMap TauCeti
open scoped AdicCompletionExtension Polynomial Quaternion TensorProduct ValuativeRel

/-! ### 1. Sums of 4 and 5 squares arithmetic (`\eqref{pct}`) -/

section SumsOfSquaresArithmetic

/-- Euler's four-square identity gives multiplicative closure of `Ring.sumSqBounded R 4` in any
commutative ring `R`. -/
theorem sumSqBounded_four_mul {R : Type*} [CommRing R] {x y : R}
    (hx : x ∈ Ring.sumSqBounded R 4) (hy : y ∈ Ring.sumSqBounded R 4) :
    x * y ∈ Ring.sumSqBounded R 4 := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  refine ⟨![f 0 * g 0 - f 1 * g 1 - f 2 * g 2 - f 3 * g 3,
      f 0 * g 1 + f 1 * g 0 + f 2 * g 3 - f 3 * g 2,
      f 0 * g 2 - f 1 * g 3 + f 2 * g 0 + f 3 * g 1,
      f 0 * g 3 + f 1 * g 2 - f 2 * g 1 + f 3 * g 0], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  exact (euler_four_squares (f 0) (f 1) (f 2) (f 3) (g 0) (g 1) (g 2) (g 3)).symm

/-- Every sum of four squares in a commutative ring `R` is a sum of five squares. -/
theorem sumSqBounded_four_subset_five {R : Type*} [CommRing R] :
    Ring.sumSqBounded R 4 ⊆ Ring.sumSqBounded R 5 :=
  Ring.sumSqBounded_mono (by decide : 4 ≤ 5)

/-- If `f - h ^ 2` is a sum of four squares in a commutative ring `R`, then `f` is a sum of five
squares (`\eqref{pct}`). -/
theorem sub_sq_mem_sumSqBounded_four_imp_five {R : Type*} [CommRing R] {f h : R}
    (hf : f - h ^ 2 ∈ Ring.sumSqBounded R 4) : f ∈ Ring.sumSqBounded R 5 := by
  have hsq : h ^ 2 ∈ Ring.sumSqBounded R 1 := Ring.mem_sumSqBounded_one_iff.mpr ⟨h, _root_.sq h⟩
  have hsum := Ring.sumSqBounded_add hsq hf
  rwa [add_sub_cancel] at hsum

/-- Every nonnegative rational number `q : ℚ` is a sum of four rational squares, via Lagrange's
four-square theorem on `q.num.natAbs * q.den`. -/
theorem rat_nonneg_mem_sumSqBounded_four {q : ℚ} (hq : 0 ≤ q) : q ∈ Ring.sumSqBounded ℚ 4 := by
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hnum_eq : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, habs]
  refine ⟨![(a : ℚ) / q.den, (b : ℚ) / q.den, (c : ℚ) / q.den, (d : ℚ) / q.den], ?_⟩
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    div_pow, ← add_div]
  have hcast : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) =
      (q.num : ℚ) * (q.den : ℚ) := by
    calc (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2
        = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) := by push_cast; rfl
      _ = ((q.num.natAbs * q.den : ℕ) : ℚ) := by rw [hsum]
      _ = (q.num : ℚ) * (q.den : ℚ) := by push_cast; rw [hnum_eq]
  rw [hcast, _root_.sq, mul_div_mul_right _ _ hden_ne, Rat.num_div_den]

/-- Every nonnegative rational constant polynomial `C q` is a sum of four squares in `ℚ[X]`. -/
theorem poly_rat_nonneg_const_mem_sumSqBounded_four {q : ℚ} (hq : 0 ≤ q) :
    Polynomial.C q ∈ Ring.sumSqBounded ℚ[X] 4 :=
  Ring.map_mem_sumSqBounded Polynomial.C (rat_nonneg_mem_sumSqBounded_four hq)

/-- Sums of four squares in `ℚ[X]` are preserved under affine substitution `x ↦ a x + b`. -/
theorem sumSqBounded_four_comp_affine {f : ℚ[X]} (hf : f ∈ Ring.sumSqBounded ℚ[X] 4)
    (a b : ℚ) :
    f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈ Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨fun i ↦ (g i).comp (Polynomial.C a * Polynomial.X + Polynomial.C b), ?_⟩
  simp [Polynomial.sum_comp, Polynomial.pow_comp]

end SumsOfSquaresArithmetic

/-! ### 2. Local obstruction over finite extensions of `ℚ_[2]` -/

section PadicTwoObstruction

private noncomputable def quaternionBaseChangeAlgEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] (a b : K) :
    (L ⊗[K] ℍ[K, a, b]) ≃ₐ[L] ℍ[L, algebraMap K L a, algebraMap K L b] := by
  let B := ℍ[L, algebraMap K L a, algebraMap K L b]
  have hi : (⟨0, 1, 0, 0⟩ : B) * ⟨0, 1, 0, 0⟩ = a • (1 : B) + (0 : K) • ⟨0, 1, 0, 0⟩ := by
    ext <;> simp [B, Algebra.smul_def, IsScalarTower.algebraMap_apply K L B]
  have hj : (⟨0, 0, 1, 0⟩ : B) * ⟨0, 0, 1, 0⟩ = b • (1 : B) := by
    ext <;> simp [B, Algebra.smul_def, IsScalarTower.algebraMap_apply K L B]
  have hij : (⟨0, 1, 0, 0⟩ : B) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp
  have hji : (⟨0, 0, 1, 0⟩ : B) * ⟨0, 1, 0, 0⟩ = (0 : K) • ⟨0, 0, 1, 0⟩ - ⟨0, 0, 0, 1⟩ := by
    ext <;> simp
  let ψ : ℍ[K, a, b] →ₐ[K] B :=
    QuaternionAlgebra.lift ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, hi, hj, hij, hji⟩
  let φ : (L ⊗[K] ℍ[K, a, b]) →ₐ[L] B :=
    Algebra.TensorProduct.lift (Algebra.ofId L B) ψ fun r x ↦ Algebra.commutes r (ψ x)
  let i' : L ⊗[K] ℍ[K, a, b] := (1 : L) ⊗ₜ[K] ⟨0, 1, 0, 0⟩
  let j' : L ⊗[K] ℍ[K, a, b] := (1 : L) ⊗ₜ[K] ⟨0, 0, 1, 0⟩
  let k' : L ⊗[K] ℍ[K, a, b] := (1 : L) ⊗ₜ[K] ⟨0, 0, 0, 1⟩
  have hi' : i' * i' = (algebraMap K L a) • (1 : L ⊗[K] ℍ[K, a, b]) + (0 : L) • i' := by
    simp only [i', Algebra.TensorProduct.tmul_mul_tmul, one_mul, zero_smul, add_zero]
    have h1 : (⟨0, 1, 0, 0⟩ : ℍ[K, a, b]) * ⟨0, 1, 0, 0⟩ = a • 1 := by ext <;> simp
    rw [h1, TensorProduct.tmul_smul, algebraMap_smul]
    rfl
  have hj' : j' * j' = (algebraMap K L b) • (1 : L ⊗[K] ℍ[K, a, b]) := by
    simp only [j', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h1 : (⟨0, 0, 1, 0⟩ : ℍ[K, a, b]) * ⟨0, 0, 1, 0⟩ = b • 1 := by ext <;> simp
    rw [h1, TensorProduct.tmul_smul, algebraMap_smul]
    rfl
  have hij' : i' * j' = k' := by
    simp only [i', j', k', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1; ext <;> simp
  have hji' : j' * i' = (0 : L) • j' - k' := by
    simp only [i', j', k', Algebra.TensorProduct.tmul_mul_tmul, one_mul, zero_smul, zero_sub,
      ← TensorProduct.tmul_neg]
    congr 1; ext <;> simp
  let ψ_inv : B →ₐ[L] L ⊗[K] ℍ[K, a, b] :=
    QuaternionAlgebra.lift ⟨i', j', k', hi', hj', hij', hji'⟩
  refine AlgEquiv.ofAlgHom φ ψ_inv ?_ ?_
  · ext <;> simp [φ, ψ_inv, ψ, i', j', k', QuaternionAlgebra.Basis.lift]
  · ext <;> simp [φ, ψ_inv, ψ, i', j', k', QuaternionAlgebra.Basis.lift]

private theorem baseChange_quaternionClass_neg_one (K L : Type) [Field K] [Invertible (2 : K)]
    [Field L] [Invertible (2 : L)] [Algebra K L] :
    BrauerGroup.baseChange K L (BrauerGroup.quaternionClass (-1 : Kˣ) (-1)) =
      BrauerGroup.quaternionClass (-1 : Lˣ) (-1) := by
  rw [BrauerGroup.quaternionClass_def, BrauerGroup.quaternionClass_def,
    BrauerGroup.baseChange_mk]
  refine BrauerGroup.mk_eq_mk_of_algEquiv ?_
  have hmap : algebraMap K L (-1 : K) = (-1 : L) := by simp
  have e := quaternionBaseChangeAlgEquiv (K := K) (L := L) (-1) (-1)
  rw [hmap] at e
  simpa only [Units.val_neg, Units.val_one] using e

/-- Over any finite extension `L` of `ℚ_[2]` of even degree, `-1` is a sum of two squares in `L`. -/
theorem even_finrank_padicTwo_neg_one_mem_sumSqBounded_two (L : Type) [Field L]
    [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L] (heven : Even (Module.finrank ℚ_[2] L)) :
    (-1 : L) ∈ Ring.sumSqBounded L 2 := by
  let _ := algebraicExtensionValuativeRel ℚ_[2] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[2] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[2] L
  have _ := algebraicExtension_valuativeExtension ℚ_[2] L
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[2] L).injective
  let _ : Invertible (2 : ℚ_[2]) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : L) := invertibleOfNonzero two_ne_zero
  have hinv_q2 :
      ClassFieldTheory.invMap ℚ_[2] (ClassFieldTheory.brauerGroupEquivBr ℚ_[2]
        (Additive.ofMul (BrauerGroup.quaternionClass (-1 : ℚ_[2]ˣ) (-1)))) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
    (BrauerGroup.invMap_brauerGroupEquivBr_quaternionClass_eq_half_iff ℚ_[2] (-1) (-1)).mpr
      hilbertSymbol_neg_one_neg_one_padicTwo
  have hinv_L :
      ClassFieldTheory.invMap L (ClassFieldTheory.brauerGroupEquivBr L
        (Additive.ofMul (BrauerGroup.quaternionClass (-1 : Lˣ) (-1)))) = 0 := by
    rw [← baseChange_quaternionClass_neg_one ℚ_[2] L,
      ClassFieldTheory.brauerGroupEquivBr_baseChange,
      ClassFieldTheory.invMap_brBaseChange, hinv_q2]
    obtain ⟨m, hm⟩ := heven
    rw [hm, ← two_mul, mul_nsmul]
    have htwo : (2 : ℕ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [← AddCircle.coe_nsmul]
      norm_num
    rw [htwo, smul_zero]
  have hhalf_ne : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    rw [ne_eq, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by linarith
    have h2_int : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  have hhs_ne : hilbertSymbol (-1 : Lˣ) (-1) ≠ -1 := by
    intro hneg
    have hhalf :=
      (BrauerGroup.invMap_brauerGroupEquivBr_quaternionClass_eq_half_iff L (-1 : Lˣ) (-1)).mpr hneg
    rw [hinv_L] at hhalf
    exact hhalf_ne hhalf.symm
  have hhs_one : hilbertSymbol (-1 : Lˣ) (-1) = 1 :=
    (Int.units_eq_one_or _).resolve_right hhs_ne
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff (-1 : Lˣ) (-1)).mp hhs_one
  refine Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, ?_⟩
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add] at hxy
  exact hxy

/-- Over any finite extension `L` of `ℚ_[2]` of odd degree, `-1` is not a sum of two squares in
`L`. -/
theorem odd_finrank_padicTwo_neg_one_notMem_sumSqBounded_two (L : Type) [Field L]
    [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L] (hodd : Odd (Module.finrank ℚ_[2] L)) :
    (-1 : L) ∉ Ring.sumSqBounded L 2 := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hmem
  let _ : Invertible (2 : ℚ_[2]) := invertibleOfNonzero (by norm_num : (2 : ℚ_[2]) ≠ 0)
  let Q : QuadraticForm ℚ_[2] (Fin 3 → ℚ_[2]) :=
    QuadraticMap.weightedSumSquares ℚ_[2] ![1, 1, 1]
  have hQ_ani : Q.Anisotropic := by
    intro v hv
    have hv_eq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
      simpa [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, _root_.sq, add_assoc]
        using hv
    by_cases hv0 : v 0 = 0
    · have hv12 : v 1 ^ 2 + v 2 ^ 2 = 0 := by simpa [hv0] using hv_eq
      by_cases hv2 : v 2 = 0
      · have hv1_sq : v 1 ^ 2 = 0 := by linear_combination hv12 - hv2 * v 2
        have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero hv1_sq
        ext i; fin_cases i <;> simp [hv0, hv1, hv2]
      · exfalso
        have hhs : hilbertSymbol (-1 : ℚ_[2]ˣ) (-1) = 1 :=
          (hilbertSymbol_eq_one_iff (-1 : ℚ_[2]ˣ) (-1)).mpr ⟨v 1 / v 2, 0, by
            simp only [Units.val_neg, Units.val_one, zero_pow (by decide : 2 ≠ 0), mul_zero,
              sub_zero]
            field_simp [hv2]
            linear_combination -hv12⟩
        rw [hilbertSymbol_neg_one_neg_one_padicTwo] at hhs
        exact absurd hhs (by decide)
    · exfalso
      have hhs : hilbertSymbol (-1 : ℚ_[2]ˣ) (-1) = 1 :=
        (hilbertSymbol_eq_one_iff (-1 : ℚ_[2]ˣ) (-1)).mpr ⟨v 1 / v 0, v 2 / v 0, by
          simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add]
          field_simp [hv0]
          linear_combination -hv_eq⟩
      rw [hilbertSymbol_neg_one_neg_one_padicTwo] at hhs
      exact absurd hhs (by decide)
  have hQL_ani : (QuadraticMap.weightedSumSquares L (![1, 1, 1] : Fin 3 → L)).Anisotropic := by
    have h1 := (QuadraticMap.Equivalent.anisotropic_iff
      ⟨baseChangeWeightedSumSquares (A := L) (![1, 1, 1] : Fin 3 → ℚ_[2])⟩).mp
      ((QuadraticForm.anisotropic_baseChange_iff_of_odd_finrank hodd).mpr hQ_ani)
    have hw : (fun i : Fin 3 ↦ algebraMap ℚ_[2] L ((![1, 1, 1] : Fin 3 → ℚ_[2]) i)) =
        (![1, 1, 1] : Fin 3 → L) := by
      ext i; fin_cases i <;> simp
    rwa [hw] at h1
  have hvec0 : (![1, a, b] : Fin 3 → L) = 0 :=
    hQL_ani ![1, a, b] (by
      simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, ← _root_.sq]
      linear_combination -hab)
  exact one_ne_zero (congrFun hvec0 0)

private lemma neg_one_mem_sumSqBounded_two_adjoinRoot_of_odd_multiplicity {K : Type*} [Field K]
    {f q : K[X]} (hf : f ∈ Ring.sumSqBounded K[X] 4) (hf0 : f ≠ 0) (hq : Irreducible q)
    (hmult : Odd (multiplicity q f)) :
    (-1 : AdjoinRoot q) ∈ Ring.sumSqBounded (AdjoinRoot q) 2 := by
  classical
  have _ : Fact (Irreducible q) := ⟨hq⟩
  obtain ⟨g, hg⟩ := hf
  let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ g i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    apply hf0
    rw [hg]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : g i = 0 := by
      by_contra hne
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hS] at this
      exact Finset.notMem_empty i this
    rw [hi, _root_.sq, zero_mul]
  let m : ℕ := S.inf' hS_ne fun i ↦ multiplicity q (g i)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_mem_eq_inf' hS_ne fun i ↦ multiplicity q (g i)
  have hg_i₀_ne : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hfin_i₀ : FiniteMultiplicity q (g i₀) :=
    (hq.prime.finiteMultiplicity_iff_ne_zero).mpr hg_i₀_ne
  have hdvd_all : ∀ i : Fin 4, q ^ m ∣ g i := by
    intro i
    by_cases hgi : g i = 0
    · rw [hgi]; exact dvd_zero _
    · have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      have hm_le : m ≤ multiplicity q (g i) := Finset.inf'_le _ hi_mem
      exact dvd_trans (pow_dvd_pow q hm_le) (pow_multiplicity_dvd q (g i))
  choose h hh using hdvd_all
  let R : K[X] := ∑ i : Fin 4, h i ^ 2
  have hf_eq : f = q ^ (2 * m) * R := by
    rw [hg]
    calc ∑ i : Fin 4, g i ^ 2 = ∑ i : Fin 4, q ^ (2 * m) * h i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hh i, mul_pow, ← pow_mul, mul_comm m 2]
      _ = q ^ (2 * m) * R := by rw [← Finset.mul_sum]
  have hR_ne : R ≠ 0 := fun hR0 ↦ hf0 (by rw [hf_eq, hR0, mul_zero])
  have hfin_f : FiniteMultiplicity q f := (hq.prime.finiteMultiplicity_iff_ne_zero).mpr hf0
  have hmult_f : multiplicity q f = 2 * m + multiplicity q R := by
    rw [hf_eq, multiplicity_mul hq.prime (hf_eq ▸ hfin_f),
      multiplicity_pow_self hq.ne_zero hq.not_isUnit]
  have hmult_R : Odd (multiplicity q R) := by
    rw [hmult_f] at hmult
    obtain ⟨k, hk⟩ := hmult
    exact ⟨k - m, by omega⟩
  have hq_dvd_R : q ∣ R := by
    simpa using dvd_trans (pow_dvd_pow q hmult_R.pos) (pow_multiplicity_dvd q R)
  have hq_ndvd_hi₀ : ¬ q ∣ h i₀ := by
    rintro ⟨c, hc⟩
    have hlt : multiplicity q (g i₀) < m + 1 := by rw [← hi₀_min]; omega
    exact hfin_i₀.not_pow_dvd_of_multiplicity_lt hlt ⟨c, by rw [hh i₀, hc, pow_succ]; ring⟩
  let F := AdjoinRoot q
  have hsum_F : ∑ i : Fin 4, AdjoinRoot.mk q (h i) ^ 2 = 0 := by
    have hmap : AdjoinRoot.mk q R = ∑ i : Fin 4, AdjoinRoot.mk q (h i) ^ 2 := by
      rw [map_sum]
      simp only [map_pow]
    rw [← hmap, (AdjoinRoot.mk_eq_zero).mpr hq_dvd_R]
  have hc₀_ne : AdjoinRoot.mk q (h i₀) ≠ 0 := fun h0 ↦
    hq_ndvd_hi₀ ((AdjoinRoot.mk_eq_zero).mp h0)
  let σ := Equiv.swap (0 : Fin 4) i₀
  have hsum_swap : ∑ j : Fin 4, AdjoinRoot.mk q (h (σ j)) ^ 2 = 0 := by
    rw [Equiv.sum_comp σ fun i ↦ AdjoinRoot.mk q (h i) ^ 2, hsum_F]
  rw [Fin.sum_univ_four] at hsum_swap
  have hσ0 : AdjoinRoot.mk q (h (σ 0)) ≠ 0 := by simpa [σ] using hc₀_ne
  have hneg3 : (-1 : F) ∈ Ring.sumSqBounded F 3 := by
    refine ⟨![AdjoinRoot.mk q (h (σ 1)) / AdjoinRoot.mk q (h (σ 0)),
        AdjoinRoot.mk q (h (σ 2)) / AdjoinRoot.mk q (h (σ 0)),
        AdjoinRoot.mk q (h (σ 3)) / AdjoinRoot.mk q (h (σ 0))], ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, div_pow, ← add_div]
    rw [eq_div_iff (pow_ne_zero 2 hσ0)]
    linear_combination -hsum_swap
  have hstufe_le3 : Ring.stufe F ≤ 3 := (Ring.stufe_le_nat_iff (by decide : 1 ≤ 3)).mpr hneg3
  have hstufe_le2 : Ring.stufe F ≤ 2 := by
    rcases Field.stufe_eq_top_or_exists_two_pow F with htop | ⟨k, hk⟩
    · rw [htop] at hstufe_le3
      exact absurd hstufe_le3 (by decide)
    · rw [hk] at hstufe_le3 ⊢
      have hk_le : 2 ^ k ≤ 3 := by exact_mod_cast hstufe_le3
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · exfalso
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h4 : 4 ≤ 2 ^ (k + 2) := by
          rw [pow_add]
          omega
        omega
  exact (Ring.stufe_le_nat_iff (by decide : 1 ≤ 2)).mp hstufe_le2

/-- Any irreducible polynomial `q : ℚ_[2][X]` occurring with odd multiplicity in a sum of four
squares in `ℚ_[2][X]` has even degree. -/
theorem even_natDegree_of_odd_multiplicity_sumSqBounded_four_padicTwo {f q : ℚ_[2][X]}
    (hf : f ∈ Ring.sumSqBounded ℚ_[2][X] 4) (hf0 : f ≠ 0) (hq : Irreducible q)
    (hmult : Odd (multiplicity q f)) : Even q.natDegree := by
  have _ : Fact (Irreducible q) := ⟨hq⟩
  have hneg2 : (-1 : AdjoinRoot q) ∈ Ring.sumSqBounded (AdjoinRoot q) 2 :=
    neg_one_mem_sumSqBounded_two_adjoinRoot_of_odd_multiplicity hf hf0 hq hmult
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  have _ : FiniteDimensional ℚ_[2] (AdjoinRoot q) := Module.Finite.of_basis pb.basis
  have hfin : Module.finrank ℚ_[2] (AdjoinRoot q) = q.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  by_contra hnot_even
  have hodd : Odd (Module.finrank ℚ_[2] (AdjoinRoot q)) := by
    rw [hfin]
    exact Nat.not_even_iff_odd.mp hnot_even
  exact odd_finrank_padicTwo_neg_one_notMem_sumSqBounded_two (AdjoinRoot q) hodd hneg2

end PadicTwoObstruction

/-! ### 3. Pourchet's Theorem (`Theorem \ref{padic}`, Pourchet 1971 Proposition 10) -/

section PourchetTheorem

private lemma leadingCoeff_pos_of_mem_sumSqBounded_four {f : ℚ[X]}
    (hf : f ∈ Ring.sumSqBounded ℚ[X] 4) (hf0 : f ≠ 0) : 0 < f.leadingCoeff := by
  classical
  obtain ⟨g, hg⟩ := hf
  have hne_exists : ∃ i : Fin 4, g i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf0
    rw [hg]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  let d : ℕ := Finset.univ.sup fun i : Fin 4 ↦ (g i).natDegree
  have hle_d (i : Fin 4) : (g i).natDegree ≤ d :=
    Finset.le_sup (f := fun i : Fin 4 ↦ (g i).natDegree) (Finset.mem_univ i)
  have hcoeff_sq (i : Fin 4) : (g i ^ 2).coeff (2 * d) = ((g i).coeff d) ^ 2 := by
    rw [_root_.sq, coeff_mul, _root_.sq, Finset.sum_eq_single (d, d)]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases h1 : d < ab.1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hle_d i) h1), zero_mul]
      · have h2 : d < ab.2 := by
          by_contra h2'
          apply hne
          ext <;> dsimp <;> omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hle_d i) h2), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal, two_mul]
  have hcoeff_2d : f.coeff (2 * d) = ∑ i : Fin 4, ((g i).coeff d) ^ 2 := by
    rw [hg, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ hcoeff_sq i
  obtain ⟨i₁, -, hi₁_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 4 ↦ (g i).natDegree) Finset.univ_nonempty
  have hd_eq : d = (g i₁).natDegree :=
    le_antisymm (Finset.sup_le fun i _ ↦ hi₁_max i (Finset.mem_univ i)) (hle_d i₁)
  obtain ⟨i₀, hi₀⟩ := hne_exists
  have hpos_2d : 0 < f.coeff (2 * d) := by
    rw [hcoeff_2d]
    by_cases hgi₁ : g i₁ = 0
    · have hd0 : d = 0 := by rw [hd_eq, hgi₁, natDegree_zero]
      have hdeg0 : (g i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hle_d i₀)
      have hcoeff0 : (g i₀).coeff d ≠ 0 := by
        rw [hd0, ← hdeg0]
        exact leadingCoeff_ne_zero.mpr hi₀
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hcoeff0⟩
    · refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₁, Finset.mem_univ i₁, ?_⟩
      rw [hd_eq]
      exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hgi₁)
  have hdeg_le : f.natDegree ≤ 2 * d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hg, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ coeff_eq_zero_of_natDegree_lt ?_
    calc (g i ^ 2).natDegree ≤ 2 * (g i).natDegree := natDegree_pow_le
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 (hle_d i)
      _ < k := hk
  have hdeg_eq : f.natDegree = 2 * d :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero hpos_2d.ne')
  rw [leadingCoeff, hdeg_eq]
  exact hpos_2d

private lemma monic_odd_factorization_rat :
    ∀ f : ℚ[X], f ≠ 0 →
      ∃ (c : ℚˣ) (S : Finset ℚ[X]) (H : ℚ[X]),
        (∀ p ∈ S, p.Monic ∧ Irreducible p ∧ Odd (multiplicity p f)) ∧
        H ≠ 0 ∧
        f = Polynomial.C (c : ℚ) * (∏ p ∈ S, p) * H ^ 2 := by
  classical
  intro f
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro hf0; exact absurd rfl hf0
  | @h1 u hu =>
    intro _
    obtain ⟨c, hc_unit, hc⟩ := Polynomial.isUnit_iff.mp hu
    exact ⟨Units.mk0 c hc_unit.ne_zero, ∅, 1, by simp, one_ne_zero, by simp [← hc]⟩
  | @hpr p i hp =>
    intro _
    have hp_irr : Irreducible p := hp.irreducible
    let a : ℚ := p.leadingCoeff
    have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hp_irr.ne_zero
    let pm : ℚ[X] := Polynomial.C a⁻¹ * p
    have hpm_monic : pm.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ha_ne]
    have hassoc : Associated p pm :=
      ⟨(isUnit_C.mpr (Ne.isUnit (inv_ne_zero ha_ne))).unit, by simp [pm, mul_comm]⟩
    have hpm_irr : Irreducible pm := (Associated.irreducible_iff hassoc).mp hp_irr
    have hpow_eq : p ^ i = Polynomial.C (a ^ i) * pm ^ i := by
      dsimp only [pm]
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ ha_ne,
        one_pow, map_one, one_mul]
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨Units.mk0 (a ^ i) (pow_ne_zero i ha_ne), ∅, pm ^ k, by simp,
        pow_ne_zero k hpm_irr.ne_zero, ?_⟩
      rw [hpow_eq, Finset.prod_empty, mul_one, ← pow_mul, hk, mul_comm k 2, ← two_mul]
      simp
    · refine ⟨Units.mk0 (a ^ i) (pow_ne_zero i ha_ne), {pm}, pm ^ k, ?_,
        pow_ne_zero k hpm_irr.ne_zero, ?_⟩
      · intro q hq
        rw [Finset.mem_singleton.mp hq]
        refine ⟨hpm_monic, hpm_irr, ?_⟩
        have hassoc_pow : Associated (p ^ i) (pm ^ i) :=
          ⟨(isUnit_C.mpr (Ne.isUnit (inv_ne_zero (pow_ne_zero i ha_ne)))).unit, by
            rw [hpow_eq, IsUnit.unit_spec, mul_right_comm, ← map_mul,
              mul_inv_cancel₀ (pow_ne_zero i ha_ne), map_one, one_mul]⟩
        rw [multiplicity_eq_of_associated_right hassoc_pow,
          multiplicity_pow_self hpm_irr.ne_zero hpm_irr.not_isUnit]
        exact ⟨k, hk⟩
      · rw [hpow_eq, Finset.prod_singleton, ← pow_mul, mul_comm k 2]
        have hpm_pow : pm ^ i = pm * pm ^ (2 * k) := by rw [hk, pow_succ']
        rw [hpm_pow]
        simp [mul_assoc]
  | @hcp x y hcop ihx ihy =>
    intro hxy0
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
    obtain ⟨cx, Sx, Hx, hSx, hHx0, hxfac⟩ := ihx hx0
    obtain ⟨cy, Sy, Hy, hSy, hHy0, hyfac⟩ := ihy hy0
    have hdisj : Disjoint Sx Sy := by
      rw [Finset.disjoint_left]
      intro p hpX hpY
      have hpx : p ∣ x :=
        dvd_trans (by simpa using pow_dvd_pow p (hSx p hpX).2.2.pos) (pow_multiplicity_dvd p x)
      have hpy : p ∣ y :=
        dvd_trans (by simpa using pow_dvd_pow p (hSy p hpY).2.2.pos) (pow_multiplicity_dvd p y)
      exact (hSx p hpX).2.1.not_isUnit (hcop hpx hpy)
    refine ⟨cx * cy, Sx ∪ Sy, Hx * Hy, ?_, mul_ne_zero hHx0 hHy0, ?_⟩
    · intro p hp
      have hfin_xy : FiniteMultiplicity p (x * y) := by
        rcases Finset.mem_union.mp hp with hpX | hpY
        · exact ((hSx p hpX).2.1.prime.finiteMultiplicity_iff_ne_zero).mpr hxy0
        · exact ((hSy p hpY).2.1.prime.finiteMultiplicity_iff_ne_zero).mpr hxy0
      rcases Finset.mem_union.mp hp with hpX | hpY
      · obtain ⟨hmon, hirr, hodd⟩ := hSx p hpX
        have hndvd : ¬ p ∣ y := fun hpy ↦ hirr.not_isUnit (hcop
          (dvd_trans (by simpa using pow_dvd_pow p hodd.pos) (pow_multiplicity_dvd p x)) hpy)
        refine ⟨hmon, hirr, ?_⟩
        rw [multiplicity_mul hirr.prime hfin_xy, multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
        exact hodd
      · obtain ⟨hmon, hirr, hodd⟩ := hSy p hpY
        have hndvd : ¬ p ∣ x := fun hpx ↦ hirr.not_isUnit (hcop hpx
          (dvd_trans (by simpa using pow_dvd_pow p hodd.pos) (pow_multiplicity_dvd p y)))
        refine ⟨hmon, hirr, ?_⟩
        rw [multiplicity_mul hirr.prime hfin_xy, multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
        exact hodd
    · rw [Finset.prod_union hdisj, Units.val_mul, map_mul, mul_pow]
      calc x * y = (Polynomial.C (cx : ℚ) * (∏ p ∈ Sx, p) * Hx ^ 2) *
            (Polynomial.C (cy : ℚ) * (∏ p ∈ Sy, p) * Hy ^ 2) := by rw [← hxfac, ← hyfac]
        _ = Polynomial.C (cx : ℚ) * Polynomial.C (cy : ℚ) *
              ((∏ p ∈ Sx, p) * (∏ p ∈ Sy, p)) * (Hx ^ 2 * Hy ^ 2) := by ring

private lemma real_poly_pos_of_monic_no_roots {p : ℚ[X]} (hp_monic : p.Monic)
    (hno_root : ∀ t : ℝ, (p.map (algebraMap ℚ ℝ)).eval t ≠ 0) (t : ℝ) :
    0 < (p.map (algebraMap ℚ ℝ)).eval t := by
  let P : ℝ[X] := p.map (algebraMap ℚ ℝ)
  have hP_monic : P.Monic := hp_monic.map (algebraMap ℚ ℝ)
  set d := P.natDegree
  let B : ℝ := 1 + ∑ i ∈ Finset.range d, |P.coeff i|
  let s : ℝ := max (max t 1) B
  have hs1 : 1 ≤ s := le_trans (le_max_right t 1) (le_max_left _ B)
  have hsB : B ≤ s := le_max_right _ B
  have hs_pos_val : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_pos : 0 < P.eval s := by
    rw [eval_eq_sum_range, Finset.sum_range_succ,
      show P.coeff d = 1 from hP_monic.leadingCoeff, one_mul]
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · dsimp only [d] at hd0; rw [hd0]; simp
    · have hbd : |∑ i ∈ Finset.range d, P.coeff i * s ^ i| ≤
          (∑ i ∈ Finset.range d, |P.coeff i|) * s ^ (d - 1) := by
        calc |∑ i ∈ Finset.range d, P.coeff i * s ^ i|
            ≤ ∑ i ∈ Finset.range d, |P.coeff i * s ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * s ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_lt : i < d := Finset.mem_range.mp hi
              rw [abs_mul, abs_pow, abs_of_pos hs_pos_val]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hs1 (by omega)) (abs_nonneg _)
          _ = (∑ i ∈ Finset.range d, |P.coeff i|) * s ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      have hsd : s ^ d = s * s ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hneg_le := (abs_le.mp hbd).1
      dsimp only [B] at hsB
      nlinarith [pow_pos hs_pos_val (d - 1)]
  by_contra hle
  push Not at hle
  have hlt : P.eval t < 0 := lt_of_le_of_ne hle (hno_root t)
  have hts : t ≤ s := le_trans (le_max_left t 1) (le_max_left _ B)
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hts P.continuous.continuousOn ⟨hlt.le, hs_pos.le⟩
  exact hno_root c hc

private lemma no_real_roots_of_nonneg_odd_factor {f p : ℚ[X]} (hf0 : f ≠ 0)
    (hreal : ∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t)
    (hp_irr : Irreducible p) (hodd : Odd (multiplicity p f)) :
    ∀ t : ℝ, (p.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
  intro t₀ ht₀
  have hfin_f : FiniteMultiplicity p f := (hp_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hf0
  set m := multiplicity p f
  obtain ⟨g, hg⟩ := pow_multiplicity_dvd p f
  have hp_ndvd_g : ¬ p ∣ g := fun ⟨c, hc⟩ ↦
    hfin_f.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self m) ⟨c, by rw [hg, hc, pow_succ]; ring⟩
  let P : ℝ[X] := p.map (algebraMap ℚ ℝ)
  let G : ℝ[X] := g.map (algebraMap ℚ ℝ)
  have hP_root : P.IsRoot t₀ := ht₀
  have hG_ne_root : G.eval t₀ ≠ 0 := by
    intro hG0
    have hnot_cop : ¬ IsCoprime P G := fun hcop ↦
      (irreducible_X_sub_C t₀).not_isUnit
        (hcop.isUnit_of_dvd' (dvd_iff_isRoot.mpr hP_root) (dvd_iff_isRoot.mpr hG0))
    exact hnot_cop ((hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_g).map
      (Polynomial.mapRingHom (algebraMap ℚ ℝ)))
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hP_root
  have hP_sep : P.Separable := hp_irr.separable.map
  have hP_deriv : P.derivative.eval t₀ ≠ 0 := fun hd0 ↦
    (irreducible_X_sub_C t₀).not_isUnit
      (hP_sep.isUnit_of_dvd' (dvd_iff_isRoot.mpr hP_root) (dvd_iff_isRoot.mpr hd0))
  have hq_t₀ : q.eval t₀ ≠ 0 := by
    have hd := congrArg (fun r : ℝ[X] ↦ r.eval t₀) (congrArg Polynomial.derivative hq)
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd ▸ hP_deriv
  let H_R : ℝ[X] := q ^ m * G
  have hH_R_t₀ : H_R.eval t₀ ≠ 0 := by simp [H_R, pow_ne_zero m hq_t₀, hG_ne_root]
  have hf_lin : f.map (algebraMap ℚ ℝ) = (X - C t₀) ^ m * H_R := by
    rw [hg, Polynomial.map_mul, Polynomial.map_pow]
    change P ^ m * G = (X - C t₀) ^ m * H_R
    rw [hq, mul_pow, mul_assoc]
  rcases lt_or_gt_of_ne hH_R_t₀ with hneg | hpos
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp H_R.continuous.continuousAt
      (|H_R.eval t₀| / 2) (half_pos (abs_pos.mpr hH_R_t₀))
    let t₁ := t₀ + δ / 2
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq]
      simp only [t₁, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith
    have h1 := hδ hdist
    rw [Real.dist_eq, abs_of_neg hneg] at h1
    have hH_t₁ : H_R.eval t₁ < 0 := by linarith [(abs_lt.mp h1).2]
    have hpow_pos : 0 < (t₁ - t₀) ^ m := by
      have : t₁ - t₀ = δ / 2 := by simp [t₁]
      rw [this]; positivity
    have hf_neg : (f.map (algebraMap ℚ ℝ)).eval t₁ < 0 := by
      rw [hf_lin, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg hpow_pos hH_t₁
    linarith [hreal t₁]
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp H_R.continuous.continuousAt
      (H_R.eval t₀ / 2) (half_pos hpos)
    let t₁ := t₀ - δ / 2
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq]
      simp only [t₁, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith
    have h1 := hδ hdist
    rw [Real.dist_eq] at h1
    have hH_t₁ : 0 < H_R.eval t₁ := by linarith [(abs_lt.mp h1).1]
    have hpow_neg : (t₁ - t₀) ^ m < 0 := by
      have : t₁ - t₀ = -(δ / 2) := by simp [t₁]
      rw [this, hodd.neg_pow]
      exact neg_lt_zero.mpr (pow_pos (half_pos hδ_pos) m)
    have hf_neg : (f.map (algebraMap ℚ ℝ)).eval t₁ < 0 := by
      rw [hf_lin, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos hpow_neg hH_t₁
    linarith [hreal t₁]

private lemma sumSqBounded_four_of_monic_factors_mem {f : ℚ[X]} (hf0 : f ≠ 0)
    (hreal : ∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t)
    (hodd_mem : ∀ p : ℚ[X], p.Monic → Irreducible p →
      Odd (multiplicity p f) → p ∈ Ring.sumSqBounded ℚ[X] 4) :
    f ∈ Ring.sumSqBounded ℚ[X] 4 := by
  classical
  obtain ⟨c, S, H, hS, hH_ne, hfac⟩ := monic_odd_factorization_rat f hf0
  have hno_root : ∀ p ∈ S, ∀ t : ℝ, (p.map (algebraMap ℚ ℝ)).eval t ≠ 0 := fun p hp ↦
    no_real_roots_of_nonneg_odd_factor hf0 hreal (hS p hp).2.1 (hS p hp).2.2
  have hpos_S : ∀ p ∈ S, ∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t := fun p hp t ↦
    real_poly_pos_of_monic_no_roots (hS p hp).1 (hno_root p hp) t
  have hH_R_ne : H.map (algebraMap ℚ ℝ) ≠ 0 := by
    rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℝ).injective]; exact hH_ne
  have hex_t₀ : ∃ t₀ : ℝ, (H.map (algebraMap ℚ ℝ)).eval t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : {x | (H.map (algebraMap ℚ ℝ)).IsRoot x}.Infinite := by
      have heq : {x | (H.map (algebraMap ℚ ℝ)).IsRoot x} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, IsRoot, Set.mem_univ, iff_true]
        exact hall x
      rw [heq]; exact Set.infinite_univ
    exact hH_R_ne (Polynomial.eq_zero_of_infinite_isRoot (H.map (algebraMap ℚ ℝ)) hinf)
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  have hc_nonneg : (0 : ℚ) ≤ (c : ℚ) := by
    have hev := congrArg (fun g : ℚ[X] ↦ (g.map (algebraMap ℚ ℝ)).eval t₀) hfac
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
      eval_mul, eval_C, eval_prod, eval_pow] at hev
    have hf_t₀ := hreal t₀
    rw [hev] at hf_t₀
    have hprod_pos : 0 < ∏ p ∈ S, (p.map (algebraMap ℚ ℝ)).eval t₀ :=
      Finset.prod_pos fun p hp ↦ hpos_S p hp t₀
    have hH2_pos : 0 < ((H.map (algebraMap ℚ ℝ)).eval t₀) ^ 2 := sq_pos_of_ne_zero ht₀
    have hc_R : (0 : ℝ) ≤ ((c : ℚ) : ℝ) :=
      nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hf_t₀ hH2_pos) hprod_pos
    exact_mod_cast hc_R
  have hprod_mem : ∀ T : Finset ℚ[X],
      (∀ p ∈ T, p.Monic ∧ Irreducible p ∧ Odd (multiplicity p f)) →
      (∏ p ∈ T, p) ∈ Ring.sumSqBounded ℚ[X] 4 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using Ring.one_mem_sumSqBounded (by decide : 1 ≤ 4)
    | @insert p T hpT ih =>
      intro hT
      rw [Finset.prod_insert hpT]
      have hp := hT p (Finset.mem_insert_self p T)
      exact sumSqBounded_four_mul (hodd_mem p hp.1 hp.2.1 hp.2.2)
        (ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
  rw [hfac]
  exact sumSqBounded_four_mul
    (sumSqBounded_four_mul (poly_rat_nonneg_const_mem_sumSqBounded_four hc_nonneg) (hprod_mem S hS))
    (Ring.mem_sumSqBounded_of_isSquare ⟨H, _root_.sq H⟩ (by decide))

private lemma squarefree_multiplicity_eq_one_of_irreducible_dvd {P q : ℚ_[2][X]}
    (hsq : Squarefree P) (hq : Irreducible q) (hdvd : q ∣ P) :
    multiplicity q P = 1 := by
  have hfin : FiniteMultiplicity q P :=
    (hq.prime.finiteMultiplicity_iff_ne_zero).mpr hsq.ne_zero
  have h1 : 1 ≤ multiplicity q P := by
    by_contra h0
    have hm0 : multiplicity q P = 0 := Nat.eq_zero_of_not_pos h0
    have hlt : multiplicity q P < 1 := by omega
    exact hfin.not_pow_dvd_of_multiplicity_lt hlt (by simpa using hdvd)
  have h2 : multiplicity q P < 2 := by
    by_contra hge
    have hge' : 2 ≤ multiplicity q P := Nat.not_lt.mp hge
    have hsq_dvd : q * q ∣ q ^ multiplicity q P := by
      rw [← _root_.sq]
      exact pow_dvd_pow q hge'
    exact hq.not_isUnit (hsq q (dvd_trans hsq_dvd (pow_multiplicity_dvd q P)))
  omega

private lemma multiplicity_map_padicTwo_of_factor {f p : ℚ[X]} {q : ℚ_[2][X]} (hf0 : f ≠ 0)
    (hp : Irreducible p) (hq : Irreducible q) (hpf : Odd (multiplicity p f))
    (hqp : Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2])))) :
    multiplicity q (f.map (algebraMap ℚ ℚ_[2])) =
      multiplicity p f * multiplicity q (p.map (algebraMap ℚ ℚ_[2])) := by
  have hfin_f : FiniteMultiplicity p f := (hp.prime.finiteMultiplicity_iff_ne_zero).mpr hf0
  set m := multiplicity p f
  obtain ⟨g, hg⟩ := pow_multiplicity_dvd p f
  have hp_ndvd_g : ¬ p ∣ g := fun ⟨c, hc⟩ ↦
    hfin_f.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self m) ⟨c, by rw [hg, hc, pow_succ]; ring⟩
  have hcop_pow2 : IsCoprime ((p.map (algebraMap ℚ ℚ_[2])) ^ m)
      (g.map (algebraMap ℚ ℚ_[2])) := by
    rw [← Polynomial.map_pow]
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_g).pow_left.map
      (Polynomial.mapRingHom (algebraMap ℚ ℚ_[2]))
  have hq_dvd_p : q ∣ (p.map (algebraMap ℚ ℚ_[2])) ^ m :=
    dvd_trans (by simpa using dvd_trans (pow_dvd_pow q hqp.pos) (pow_multiplicity_dvd q _))
      (dvd_pow_self _ hpf.pos.ne')
  have hq_ndvd_g : ¬ q ∣ g.map (algebraMap ℚ ℚ_[2]) := fun hd ↦
    hq.not_isUnit (hcop_pow2.isUnit_of_dvd' hq_dvd_p hd)
  have hfin_f2 : FiniteMultiplicity q (f.map (algebraMap ℚ ℚ_[2])) :=
    (hq.prime.finiteMultiplicity_iff_ne_zero).mpr (by
      rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hf0)
  have hfin_p2 : FiniteMultiplicity q (p.map (algebraMap ℚ ℚ_[2])) :=
    (hq.prime.finiteMultiplicity_iff_ne_zero).mpr (by
      rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hp.ne_zero)
  rw [hg, Polynomial.map_mul, Polynomial.map_pow] at hfin_f2 ⊢
  rw [multiplicity_mul hq.prime hfin_f2, multiplicity_pow hq.prime,
    multiplicity_eq_zero_of_not_dvd hq_ndvd_g, add_zero]

private noncomputable def padicRingEquivOfEqTwo (p : Nat.Primes) [Fact (Nat.Prime ↑p)]
    (hp : p = ⟨2, Nat.prime_two⟩) : ℚ_[p] ≃+* ℚ_[2] := by
  subst hp
  exact RingEquiv.refl _

private noncomputable def padicTwoRingEquivOfAdicCompletion
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : Rat.HeightOneSpectrum.primesEquiv v = ⟨2, Nat.prime_two⟩) :
    ℚ_[2] ≃+* v.adicCompletion ℚ :=
  have _ : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e_withVal : WithVal (v.valuation ℚ) ≃+*
      WithVal (Rat.padicValuation (Rat.HeightOneSpectrum.primesEquiv v)) :=
    WithVal.congr (IsDedekindDomain.HeightOneSpectrum.valuation ℚ v)
      (Rat.padicValuation ↑(Rat.HeightOneSpectrum.primesEquiv v)) (RingEquiv.refl ℚ)
  (((IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv ℚ v).trans
    ((UniformSpace.Completion.mapRingEquiv e_withVal
      (Rat.HeightOneSpectrum.withValEquiv v).continuous
      (Rat.HeightOneSpectrum.withValEquiv v).symm.continuous).trans
      Padic.withValRingEquiv)).trans
    (padicRingEquivOfEqTwo (Rat.HeightOneSpectrum.primesEquiv v) hv)).symm

private lemma neg_one_mem_sumSqBounded_two_adjoinRoot_of_pos_of_even_padicTwo {p : ℚ[X]}
    (hp_monic : p.Monic) (hp_irr : Irreducible p)
    (hpos_R : ∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t)
    (heven_2 : ∀ q : ℚ_[2][X], Irreducible q →
      Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree) :
    (-1 : AdjoinRoot p) ∈ Ring.sumSqBounded (AdjoinRoot p) 2 := by
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  let K := AdjoinRoot p
  have _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let pb := AdjoinRoot.powerBasis hp_ne
  have _ : FiniteDimensional ℚ K := Module.Finite.of_basis pb.basis
  have _ : NumberField K := NumberField.mk
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let Q : QuadraticForm K (Fin 3 → K) :=
    QuadraticMap.weightedSumSquares K (fun _ : Fin 3 ↦ (1 : K))
  have hQ_loc : Q.IsLocallyIsotropic := by
    rw [isLocallyIsotropic_iff]
    refine ⟨fun w ↦ ?_, fun u ↦ ?_⟩
    · let Lw := w.adicCompletion K
      let _ : Invertible (2 : Lw) := invertibleOfNonzero two_ne_zero
      have hneg_Lw : (-1 : Lw) ∈ Ring.sumSqBounded Lw 2 := by
        by_cases h2_unit : IsUnit (2 : 𝒪[Lw])
        · obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff (-1 : Lwˣ) (-1)).mp
            (hilbertSymbol_neg_one_neg_one_of_isUnit_two h2_unit)
          refine Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, ?_⟩
          simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add] at hxy
          exact hxy
        · have hw_two_mem : (2 : NumberField.RingOfIntegers K) ∈ w.asIdeal := by
            have h2_int : (2 : Lw) ∈ w.adicCompletionIntegers K := by simp
            let m : w.adicCompletionIntegers K := ⟨2, h2_int⟩
            have hm_not_unit : ¬ IsUnit m := by
              intro hu
              have hu' :=
                (w.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom.isUnit_map hu
              have heq2 : (w.integerEquivAdicCompletionIntegers (K := K)).symm m =
                  (2 : 𝒪[Lw]) := by
                apply (w.integerEquivAdicCompletionIntegers (K := K)).injective
                rw [RingEquiv.apply_symm_apply]
                exact Subtype.ext (w.coe_integerEquivAdicCompletionIntegers (2 : 𝒪[Lw])).symm
              exact h2_unit (heq2 ▸ hu')
            have hm_max : m ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) :=
              (IsLocalRing.mem_maximalIdeal _).mpr hm_not_unit
            have hm_alg : algebraMap (NumberField.RingOfIntegers K)
                (w.adicCompletionIntegers K) 2 ∈
                IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) := by
              have hm_eq : algebraMap (NumberField.RingOfIntegers K)
                  (w.adicCompletionIntegers K) 2 = m :=
                Subtype.ext (by rw [map_ofNat]; rfl)
              exact hm_eq ▸ hm_max
            rw [← Ideal.mem_under, w.under_maximalIdeal_adicCompletionIntegers] at hm_alg
            exact hm_alg
          let v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
            { asIdeal := Ideal.comap (algebraMap (NumberField.RingOfIntegers ℚ)
                (NumberField.RingOfIntegers K)) w.asIdeal
              isPrime := Ideal.IsPrime.comap _
              ne_bot := by
                intro hbot
                have h2_mem : (2 : NumberField.RingOfIntegers ℚ) ∈ Ideal.comap
                    (algebraMap (NumberField.RingOfIntegers ℚ)
                      (NumberField.RingOfIntegers K)) w.asIdeal := by
                  rw [Ideal.mem_comap, map_ofNat]
                  exact hw_two_mem
                rw [hbot, Submodule.mem_bot] at h2_mem
                norm_num at h2_mem }
          have hlies : w.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
          have hv₀_prime : Rat.HeightOneSpectrum.primesEquiv v₀ = ⟨2, Nat.prime_two⟩ := by
            apply Subtype.ext
            have h2_mem : (2 : NumberField.RingOfIntegers ℚ) ∈ v₀.asIdeal := by
              change (2 : NumberField.RingOfIntegers ℚ) ∈ Ideal.comap _ w.asIdeal
              rw [Ideal.mem_comap, map_ofNat]
              exact hw_two_mem
            have hdvd : Rat.HeightOneSpectrum.natGenerator v₀ ∣ 2 :=
              (Rat.HeightOneSpectrum.natGenerator_dvd_iff v₀).mpr (by
                have hm := Ideal.mem_map_of_mem
                  (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)) h2_mem
                rwa [map_ofNat] at hm)
            exact ((Nat.prime_two.dvd_iff_eq
              (Rat.HeightOneSpectrum.prime_natGenerator v₀).ne_one).mp hdvd).symm
          let e_padic : ℚ_[2] ≃+* v₀.adicCompletion ℚ :=
            padicTwoRingEquivOfAdicCompletion v₀ hv₀_prime
          let ι2 : ℚ_[2] →+* w.adicCompletion K :=
            (IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension ℚ K v₀ w).comp
              e_padic.toRingHom
          let _ : Algebra ℚ_[2] (w.adicCompletion K) := ι2.toAlgebra
          let _ : Algebra ℚ_[2] (v₀.adicCompletion ℚ) := e_padic.toRingHom.toAlgebra
          have _ : Module.Finite ℚ_[2] (v₀.adicCompletion ℚ) :=
            Module.Finite.equiv
              ({ toFun := e_padic, invFun := e_padic.symm,
                 left_inv := e_padic.symm_apply_apply,
                 right_inv := e_padic.apply_symm_apply,
                 map_add' := e_padic.map_add,
                 map_smul' := fun r x ↦ e_padic.map_mul r x } :
                ℚ_[2] ≃ₗ[ℚ_[2]] v₀.adicCompletion ℚ)
          have _ : IsScalarTower ℚ_[2] (v₀.adicCompletion ℚ) (w.adicCompletion K) :=
            IsScalarTower.of_algebraMap_eq' (by
              rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
              rfl)
          have _ : FiniteDimensional ℚ_[2] (w.adicCompletion K) :=
            Module.Finite.trans (v₀.adicCompletion ℚ) (w.adicCompletion K)
          let α : Lw := algebraMap K Lw (AdjoinRoot.root p)
          have hα_root : Polynomial.aeval α (p.map (algebraMap ℚ ℚ_[2])) = 0 := by
            have h1 : Polynomial.aeval α (p.map (algebraMap ℚ ℚ_[2])) =
                algebraMap K Lw (Polynomial.aeval (AdjoinRoot.root p) p) := by
              rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def,
                Polynomial.hom_eval₂]
              congr 1
              refine RingHom.ext fun r ↦ ?_
              exact IsScalarTower.algebraMap_apply ℚ K Lw r
            have hroot_K : Polynomial.aeval (AdjoinRoot.root p) p = 0 :=
              (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
            rw [h1, hroot_K, map_zero]
          have hα_int : IsIntegral ℚ_[2] α :=
            ⟨p.map (algebraMap ℚ ℚ_[2]), hp_monic.map _, hα_root⟩
          let q := minpoly ℚ_[2] α
          have hq_irr : Irreducible q := minpoly.irreducible hα_int
          have hq_dvd : q ∣ p.map (algebraMap ℚ ℚ_[2]) := minpoly.dvd ℚ_[2] α hα_root
          have hp2_sep : (p.map (algebraMap ℚ ℚ_[2])).Separable := hp_irr.separable.map
          have hmult_q : multiplicity q (p.map (algebraMap ℚ ℚ_[2])) = 1 :=
            squarefree_multiplicity_eq_one_of_irreducible_dvd hp2_sep.squarefree hq_irr hq_dvd
          have hq_even : Even q.natDegree := heven_2 q hq_irr (by rw [hmult_q]; exact odd_one)
          let E := IntermediateField.adjoin ℚ_[2] ({α} : Set Lw)
          have _ : Module.Free ℚ_[2] E := Module.Free.of_divisionRing ℚ_[2] E
          have hE_deg : Module.finrank ℚ_[2] E = q.natDegree :=
            IntermediateField.adjoin.finrank hα_int
          have hLw_even : Even (Module.finrank ℚ_[2] Lw) := by
            have hm := Module.finrank_mul_finrank ℚ_[2] E Lw
            rw [← hm, hE_deg]
            exact hq_even.mul_right _
          exact even_finrank_padicTwo_neg_one_mem_sumSqBounded_two Lw hLw_even
      rw [QuadraticForm.atFinitePlace_def,
        QuadraticMap.Equivalent.anisotropic_iff ⟨baseChangeWeightedSumSquares (A := Lw) _⟩,
        QuadraticMap.not_anisotropic_iff_exists]
      obtain ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hneg_Lw
      refine ⟨![1, a, b], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
      simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul, one_mul, map_one, ← _root_.sq]
      linear_combination -hab
    · exfalso
      let emb := NumberField.InfinitePlace.embedding_of_isReal u.2
      let t₀ : ℝ := emb (AdjoinRoot.root p)
      have hroot : (p.map (algebraMap ℚ ℝ)).eval t₀ = 0 := by
        have h1 : (p.map (algebraMap ℚ ℝ)).eval t₀ =
            emb (Polynomial.aeval (AdjoinRoot.root p) p) := by
          rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
          congr 1
          ext r
          exact (map_ratCast emb r).symm
        have hroot_K : Polynomial.aeval (AdjoinRoot.root p) p = 0 :=
          (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
        rw [h1, hroot_K, map_zero]
      exact (hpos_R t₀).ne' hroot
  have hQ_not_ani : ¬ Q.Anisotropic :=
    QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank Q
      (by simp) hQ_loc
  rw [QuadraticMap.not_anisotropic_iff_exists] at hQ_not_ani
  obtain ⟨x, hx_ne, hx0⟩ := hQ_not_ani
  have hx_sum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
    simpa [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, _root_.sq, add_assoc]
      using hx0
  by_cases hx0_eq : x 0 = 0
  · have hx2_ne : x 2 ≠ 0 := by
      intro hx2_eq
      have hx1_sq : x 1 ^ 2 = 0 := by
        rw [hx0_eq, hx2_eq] at hx_sum
        linear_combination hx_sum
      have hx1_eq : x 1 = 0 := eq_zero_of_pow_eq_zero hx1_sq
      apply hx_ne
      ext i; fin_cases i <;> simp [hx0_eq, hx1_eq, hx2_eq]
    refine Ring.mem_sumSqBounded_two_iff.mpr ⟨x 1 / x 2, 0, ?_⟩
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, div_pow, eq_div_iff (pow_ne_zero 2 hx2_ne)]
    rw [hx0_eq] at hx_sum
    linear_combination -hx_sum
  · refine Ring.mem_sumSqBounded_two_iff.mpr ⟨x 1 / x 0, x 2 / x 0, ?_⟩
    rw [div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 2 hx0_eq)]
    linear_combination -hx_sum

private lemma exists_sum_two_sq_mul_eq_one_add {p : ℚ[X]} (hp_monic : p.Monic)
    (hp_irr : Irreducible p) (hpos_R : ∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t)
    (heven_2 : ∀ q : ℚ_[2][X], Irreducible q →
      Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree)
    (hneg_K : (-1 : AdjoinRoot p) ∈ Ring.sumSqBounded (AdjoinRoot p) 2) :
    ∃ r : ℚ[X], r ≠ 0 ∧ r.natDegree < p.natDegree ∧
      (∀ t : ℝ, 0 ≤ (r.map (algebraMap ℚ ℝ)).eval t) ∧
      (∀ q : ℚ_[2][X], Irreducible q →
        Odd (multiplicity q (r.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree) ∧
      p * r ∈ Ring.sumSqBounded ℚ[X] 4 := by
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_ne_one : p ≠ 1 := fun h1 ↦ hp_irr.not_isUnit (h1 ▸ isUnit_one)
  obtain ⟨α, β, hαβ⟩ := Ring.mem_sumSqBounded_two_iff.mp hneg_K
  obtain ⟨A₀, hA₀⟩ := AdjoinRoot.mk_surjective α
  obtain ⟨B₀, hB₀⟩ := AdjoinRoot.mk_surjective β
  let A : ℚ[X] := A₀ %ₘ p
  let B : ℚ[X] := B₀ %ₘ p
  have hA_mk : AdjoinRoot.mk p A = α := (AdjoinRoot.mk_modByMonic A₀).trans hA₀
  have hB_mk : AdjoinRoot.mk p B = β := (AdjoinRoot.mk_modByMonic B₀).trans hB₀
  have hA_deg : A.natDegree < p.natDegree := natDegree_modByMonic_lt A₀ hp_monic hp_ne_one
  have hB_deg : B.natDegree < p.natDegree := natDegree_modByMonic_lt B₀ hp_monic hp_ne_one
  have hdvd_p : p ∣ 1 + A ^ 2 + B ^ 2 := by
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_add, map_one, map_pow, map_pow, hA_mk, hB_mk]
    linear_combination -hαβ
  obtain ⟨r, hr⟩ := hdvd_p
  have hsum_ne : 1 + A ^ 2 + B ^ 2 ≠ 0 := by
    intro h0
    have hev := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℝ)).eval 0) h0
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_zero,
      eval_add, eval_one, eval_pow, eval_zero] at hev
    nlinarith [sq_nonneg ((A.map (algebraMap ℚ ℝ)).eval 0),
      sq_nonneg ((B.map (algebraMap ℚ ℝ)).eval 0)]
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hsum_ne)
  have hr_deg_lt : r.natDegree < p.natDegree := by
    have hsum_deg : (1 + A ^ 2 + B ^ 2).natDegree < 2 * p.natDegree := by
      have h1 : (1 + A ^ 2).natDegree ≤ 2 * A.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by simp) natDegree_pow_le)
      have h2 : (1 + A ^ 2 + B ^ 2).natDegree ≤ max (2 * A.natDegree) (2 * B.natDegree) :=
        (natDegree_add_le _ _).trans
          (max_le (le_trans h1 (le_max_left _ _)) (le_trans natDegree_pow_le (le_max_right _ _)))
      omega
    rw [hr, natDegree_mul hp_ne hr_ne] at hsum_deg
    omega
  have hr_pos_R : ∀ t : ℝ, 0 ≤ (r.map (algebraMap ℚ ℝ)).eval t := by
    intro t
    have hev := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℝ)).eval t) hr
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_mul,
      eval_add, eval_one, eval_pow, eval_mul] at hev
    have hsum_pos : 0 < 1 + ((A.map (algebraMap ℚ ℝ)).eval t) ^ 2 +
        ((B.map (algebraMap ℚ ℝ)).eval t) ^ 2 := by
      nlinarith [sq_nonneg ((A.map (algebraMap ℚ ℝ)).eval t),
        sq_nonneg ((B.map (algebraMap ℚ ℝ)).eval t)]
    rw [hev] at hsum_pos
    exact (mul_pos_iff_of_pos_left (hpos_R t)).mp hsum_pos |>.le
  have hr_even_2 : ∀ q : ℚ_[2][X], Irreducible q →
      Odd (multiplicity q (r.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree := by
    intro q hq_irr hmult_r
    have hsum_mem4 : 1 + A ^ 2 + B ^ 2 ∈ Ring.sumSqBounded ℚ[X] 4 :=
      ⟨![1, A, B, 0], by simp [Fin.sum_univ_four, add_assoc]⟩
    have hsum2_mem4 : (1 + A ^ 2 + B ^ 2).map (algebraMap ℚ ℚ_[2]) ∈
        Ring.sumSqBounded ℚ_[2][X] 4 :=
      Ring.map_mem_sumSqBounded (Polynomial.mapRingHom (algebraMap ℚ ℚ_[2])) hsum_mem4
    have hsum2_ne : (1 + A ^ 2 + B ^ 2).map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
      rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hsum_ne
    have hp2_sep : (p.map (algebraMap ℚ ℚ_[2])).Separable := hp_irr.separable.map
    by_cases hq_dvd_p2 : q ∣ p.map (algebraMap ℚ ℚ_[2])
    · have hmult_p : multiplicity q (p.map (algebraMap ℚ ℚ_[2])) = 1 :=
        squarefree_multiplicity_eq_one_of_irreducible_dvd hp2_sep.squarefree hq_irr hq_dvd_p2
      exact heven_2 q hq_irr (by rw [hmult_p]; exact odd_one)
    · have hfin_sum2 : FiniteMultiplicity q ((1 + A ^ 2 + B ^ 2).map (algebraMap ℚ ℚ_[2])) :=
        (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hsum2_ne
      have hmult_sum : multiplicity q ((1 + A ^ 2 + B ^ 2).map (algebraMap ℚ ℚ_[2])) =
          multiplicity q (r.map (algebraMap ℚ ℚ_[2])) := by
        rw [hr, Polynomial.map_mul] at hfin_sum2 ⊢
        rw [multiplicity_mul hq_irr.prime hfin_sum2, multiplicity_eq_zero_of_not_dvd hq_dvd_p2,
          zero_add]
      exact even_natDegree_of_odd_multiplicity_sumSqBounded_four_padicTwo hsum2_mem4 hsum2_ne
        hq_irr (hmult_sum ▸ hmult_r)
  refine ⟨r, hr_ne, hr_deg_lt, hr_pos_R, hr_even_2, ?_⟩
  rw [← hr]
  exact ⟨![1, A, B, 0], by simp [Fin.sum_univ_four, add_assoc]⟩

private lemma monic_irreducible_mem_sumSqBounded_four :
    ∀ n : ℕ, ∀ {p : ℚ[X]}, p.Monic → Irreducible p → p.natDegree = n →
      (∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t) →
      (∀ q : ℚ_[2][X], Irreducible q →
        Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree) →
      p ∈ Ring.sumSqBounded ℚ[X] 4 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp_monic hp_irr hp_deg hpos_R heven_2
    have hneg_K :=
      neg_one_mem_sumSqBounded_two_adjoinRoot_of_pos_of_even_padicTwo hp_monic hp_irr hpos_R heven_2
    obtain ⟨r, hr_ne, hr_deg_lt, hr_pos_R, hr_even_2, hpr_mem4⟩ :=
      exists_sum_two_sq_mul_eq_one_add hp_monic hp_irr hpos_R heven_2 hneg_K
    have hr_mem4 : r ∈ Ring.sumSqBounded ℚ[X] 4 := by
      refine sumSqBounded_four_of_monic_factors_mem hr_ne hr_pos_R fun p₁ hp₁_mon hp₁_irr hm₁ ↦ ?_
      have hp₁_dvd : p₁ ∣ r := by
        simpa using dvd_trans (pow_dvd_pow p₁ hm₁.pos) (pow_multiplicity_dvd p₁ r)
      have hp₁_deg_lt : p₁.natDegree < n :=
        hp_deg ▸ lt_of_le_of_lt (natDegree_le_of_dvd hp₁_dvd hr_ne) hr_deg_lt
      have hp₁_pos_R : ∀ t : ℝ, 0 < (p₁.map (algebraMap ℚ ℝ)).eval t := fun t ↦
        real_poly_pos_of_monic_no_roots hp₁_mon
          (no_real_roots_of_nonneg_odd_factor hr_ne hr_pos_R hp₁_irr hm₁) t
      have hp₁_even_2 : ∀ q : ℚ_[2][X], Irreducible q →
          Odd (multiplicity q (p₁.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree :=
        fun q hq hm_q ↦ hr_even_2 q hq <|
          (multiplicity_map_padicTwo_of_factor hr_ne hp₁_irr hq hm₁ hm_q) ▸ hm₁.mul hm_q
      exact ih p₁.natDegree hp₁_deg_lt hp₁_mon hp₁_irr rfl hp₁_pos_R hp₁_even_2
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    let ι := algebraMap ℚ[X] (RatFunc ℚ)
    have hpr_rf : ι (p * r) ∈ Ring.sumSqBounded (RatFunc ℚ) 4 :=
      Ring.map_mem_sumSqBounded ι hpr_mem4
    have hr_rf : ι r ∈ Ring.sumSqBounded (RatFunc ℚ) 4 := Ring.map_mem_sumSqBounded ι hr_mem4
    have hr_rf_ne : ι r ≠ 0 := RatFunc.algebraMap_ne_zero hr_ne
    have hrinv_rf : (ι r)⁻¹ ∈ Ring.sumSqBounded (RatFunc ℚ) 4 := by
      have hid : (ι r)⁻¹ = ι r * ((ι r)⁻¹) ^ 2 := by field_simp [hr_rf_ne]
      rw [hid]
      exact Ring.mul_sq_mem_sumSqBounded hr_rf _
    have hp_rf : ι p ∈ Ring.sumSqBounded (RatFunc ℚ) 4 := by
      have hid : ι p = ι (p * r) * (ι r)⁻¹ := by
        rw [map_mul, mul_inv_cancel_right₀ hr_rf_ne]
      rw [hid]
      exact sumSqBounded_four_mul hpr_rf hrinv_rf
    obtain ⟨q_rat, hq_rat⟩ := hp_rf
    obtain ⟨q_poly, hq_poly⟩ :=
      (QuadraticForm.exists_sum_sq_ratFunc_iff 4 p).mp ⟨q_rat, hq_rat.symm⟩
    exact ⟨q_poly, hq_poly.symm⟩

/-- **Pourchet's Theorem** (`Theorem \ref{padic}`, Pourchet 1971 Proposition 10): for any nonzero
polynomial $f \in \mathbb{Q}[x]$, the following three conditions are equivalent:
1. $f$ is a sum of four squares in $\mathbb{Q}[x]$;
2. $\mathrm{lc}(f) > 0$ and $-1$ is a sum of two squares in $\mathbb{Q}[x]/(p)$ for every
   irreducible factor $p \in \mathbb{Q}[x]$ of $f$ of odd multiplicity;
3. $f(t) \ge 0$ for all $t \in \mathbb{R}$ and every irreducible factor $q \in \mathbb{Q}_2[x]$ of
   $f$ of odd multiplicity has even degree. -/
theorem pourchet_sumFourSquares_tfae {f : ℚ[X]} (hf0 : f ≠ 0) :
    List.TFAE [
      f ∈ Ring.sumSqBounded ℚ[X] 4,
      0 < f.leadingCoeff ∧
        ∀ p : ℚ[X], Irreducible p → Odd (multiplicity p f) →
          (-1 : AdjoinRoot p) ∈ Ring.sumSqBounded (AdjoinRoot p) 2,
      (∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t) ∧
        ∀ q : ℚ_[2][X], Irreducible q →
          Odd (multiplicity q (f.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree
    ] := by
  tfae_have 1 → 2 := fun hf4 ↦ ⟨leadingCoeff_pos_of_mem_sumSqBounded_four hf4 hf0,
    fun _ hq hmult ↦ neg_one_mem_sumSqBounded_two_adjoinRoot_of_odd_multiplicity hf4 hf0 hq hmult⟩
  tfae_have 2 → 3 := by
    rintro ⟨hlead, hp_cond⟩
    obtain ⟨c, S, H, hS, hH_ne, hfac⟩ := monic_odd_factorization_rat f hf0
    have hno_root : ∀ p ∈ S, ∀ t : ℝ, (p.map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
      intro p hp t ht
      obtain ⟨_, hp_irr, hmult⟩ := hS p hp
      have _ : Fact (Irreducible p) := ⟨hp_irr⟩
      let φ : AdjoinRoot p →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) t (by
        simpa [Polynomial.eval_map] using ht)
      have hneg_R : (-1 : ℝ) ∈ Ring.sumSqBounded ℝ 2 := by
        simpa using Ring.map_mem_sumSqBounded φ (hp_cond p hp_irr hmult)
      obtain ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hneg_R
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hpos_S : ∀ p ∈ S, ∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t := fun p hp t ↦
      real_poly_pos_of_monic_no_roots (hS p hp).1 (hno_root p hp) t
    have hc_pos : (0 : ℚ) < (c : ℚ) := by
      have hlc := congrArg Polynomial.leadingCoeff hfac
      have hprod_monic : (∏ p ∈ S, p).Monic := monic_prod_of_monic S _ fun p hp ↦ (hS p hp).1
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hprod_monic.leadingCoeff,
        mul_one, leadingCoeff_pow] at hlc
      rw [hlc] at hlead
      exact pos_of_mul_pos_left hlead (sq_nonneg _)
    refine ⟨fun t ↦ ?_, fun q hq_irr hmult_q ↦ ?_⟩
    · have hev := congrArg (fun g : ℚ[X] ↦ (g.map (algebraMap ℚ ℝ)).eval t) hfac
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
        eval_mul, eval_C, eval_prod, eval_pow] at hev
      rw [hev]
      have hc_R : (0 : ℝ) < ((c : ℚ) : ℝ) := by exact_mod_cast hc_pos
      have hprod_pos : 0 < ∏ p ∈ S, (p.map (algebraMap ℚ ℝ)).eval t :=
        Finset.prod_pos fun p hp ↦ hpos_S p hp t
      exact mul_nonneg (mul_pos hc_R hprod_pos).le (sq_nonneg _)
    · have hfac2 := congrArg (Polynomial.map (algebraMap ℚ ℚ_[2])) hfac
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow]
        at hfac2
      have hf2_ne : f.map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
        rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hf0
      have hH2_ne : H.map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
        rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hH_ne
      have hfin_f2 : FiniteMultiplicity q (f.map (algebraMap ℚ ℚ_[2])) :=
        (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hf2_ne
      have hfin_H2 : FiniteMultiplicity q (H.map (algebraMap ℚ ℚ_[2])) :=
        (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hH2_ne
      have hmult_prod : ∀ T : Finset ℚ[X],
          (∀ p ∈ T, p.map (algebraMap ℚ ℚ_[2]) ≠ 0) →
          multiplicity q (∏ p ∈ T, p.map (algebraMap ℚ ℚ_[2])) =
            ∑ p ∈ T, multiplicity q (p.map (algebraMap ℚ ℚ_[2])) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp [multiplicity_eq_zero_of_not_dvd hq_irr.not_dvd_one]
        | @insert a T haT ih =>
          intro hT
          rw [Finset.prod_insert haT, Finset.sum_insert haT]
          have hfin_a : FiniteMultiplicity q (a.map (algebraMap ℚ ℚ_[2])) :=
            (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr
              (hT a (Finset.mem_insert_self a T))
          have hfin_T : FiniteMultiplicity q (∏ p ∈ T, p.map (algebraMap ℚ ℚ_[2])) :=
            (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr
              (Finset.prod_ne_zero_iff.mpr fun p hp ↦ hT p (Finset.mem_insert_of_mem hp))
          rw [multiplicity_mul hq_irr.prime (hq_irr.prime.finiteMultiplicity_mul hfin_a hfin_T),
            ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)]
      have hmult_exp : multiplicity q (f.map (algebraMap ℚ ℚ_[2])) =
          (∑ p ∈ S, multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) +
            2 * multiplicity q (H.map (algebraMap ℚ ℚ_[2])) := by
        rw [hfac2] at hfin_f2 ⊢
        rw [multiplicity_mul hq_irr.prime hfin_f2,
          multiplicity_mul hq_irr.prime (hq_irr.prime.finiteMultiplicity_mul
            ((hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr (by simp))
            ((hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr
              (Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
                rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]
                exact (hS p hp).2.1.ne_zero))),
          multiplicity_eq_zero_of_not_dvd (fun hd ↦
            hq_irr.not_isUnit (isUnit_of_dvd_unit hd
              (isUnit_C.mpr (IsUnit.map (algebraMap ℚ ℚ_[2]) c.isUnit)))),
          zero_add, multiplicity_pow hq_irr.prime,
          hmult_prod S fun p hp ↦ by
            rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]
            exact (hS p hp).2.1.ne_zero]
      have hex_p : ∃ p ∈ S, Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) := by
        by_contra hnone
        push Not at hnone
        have hev_sum : ∀ T : Finset ℚ[X],
            (∀ p ∈ T, Even (multiplicity q (p.map (algebraMap ℚ ℚ_[2])))) →
            Even (∑ p ∈ T, multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert a T haT ih =>
            intro hT
            rw [Finset.sum_insert haT]
            exact (hT a (Finset.mem_insert_self a T)).add
              (ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb))
        have hev_tot : Even (multiplicity q (f.map (algebraMap ℚ ℚ_[2]))) := by
          rw [hmult_exp]
          exact (hev_sum S hnone).add (even_two_mul _)
        exact (Nat.not_odd_iff_even.mpr hev_tot) hmult_q
      obtain ⟨p, hpS, hmult_qp⟩ := hex_p
      obtain ⟨_, hp_irr, hmult_pf⟩ := hS p hpS
      have _ : Fact (Irreducible p) := ⟨hp_irr⟩
      have _ : Fact (Irreducible q) := ⟨hq_irr⟩
      have hq_dvd_p2 : q ∣ p.map (algebraMap ℚ ℚ_[2]) := by
        simpa using dvd_trans (pow_dvd_pow q hmult_qp.pos) (pow_multiplicity_dvd q _)
      let φ : AdjoinRoot p →+* AdjoinRoot q :=
        AdjoinRoot.lift ((AdjoinRoot.of q).comp (algebraMap ℚ ℚ_[2])) (AdjoinRoot.root q) (by
          have h1 : Polynomial.eval₂ ((AdjoinRoot.of q).comp (algebraMap ℚ ℚ_[2]))
              (AdjoinRoot.root q) p = Polynomial.aeval (AdjoinRoot.root q)
              (p.map (algebraMap ℚ ℚ_[2])) := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_map]
            rfl
          rw [h1]
          exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hq_dvd_p2
            ((AdjoinRoot.aeval_eq q).trans AdjoinRoot.mk_self))
      have hneg_q : (-1 : AdjoinRoot q) ∈ Ring.sumSqBounded (AdjoinRoot q) 2 := by
        simpa using Ring.map_mem_sumSqBounded φ (hp_cond p hp_irr hmult_pf)
      let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
      have _ : FiniteDimensional ℚ_[2] (AdjoinRoot q) := Module.Finite.of_basis pb.basis
      have hfin : Module.finrank ℚ_[2] (AdjoinRoot q) = q.natDegree := by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim]
      by_contra hnot_even
      have hodd : Odd (Module.finrank ℚ_[2] (AdjoinRoot q)) := by
        rw [hfin]
        exact Nat.not_even_iff_odd.mp hnot_even
      exact odd_finrank_padicTwo_neg_one_notMem_sumSqBounded_two (AdjoinRoot q) hodd hneg_q
  tfae_have 3 → 1 := by
    rintro ⟨hreal, hpadic⟩
    refine sumSqBounded_four_of_monic_factors_mem hf0 hreal fun p hp_mon hp_irr hmult_pf ↦ ?_
    have hp_pos_R : ∀ t : ℝ, 0 < (p.map (algebraMap ℚ ℝ)).eval t := fun t ↦
      real_poly_pos_of_monic_no_roots hp_mon
        (no_real_roots_of_nonneg_odd_factor hf0 hreal hp_irr hmult_pf) t
    have hp_even_2 : ∀ q : ℚ_[2][X], Irreducible q →
        Odd (multiplicity q (p.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree := fun q hq hm_q ↦
      hpadic q hq
        ((multiplicity_map_padicTwo_of_factor hf0 hp_irr hq hmult_pf hm_q) ▸ hmult_pf.mul hm_q)
    exact monic_irreducible_mem_sumSqBounded_four p.natDegree hp_mon hp_irr rfl hp_pos_R hp_even_2
  tfae_finish

/-- If `f : ℚ[X]` is nonnegative on `ℝ` and every irreducible factor of `f` over `ℚ_[2]` has
even degree, then `f` is a sum of four squares in `ℚ[X]`. -/
theorem mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo {f : ℚ[X]}
    (hreal : ∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t)
    (hpadic : ∀ q : ℚ_[2][X], Irreducible q →
      q ∣ f.map (algebraMap ℚ ℚ_[2]) → Even q.natDegree) :
    f ∈ Ring.sumSqBounded ℚ[X] 4 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Ring.zero_mem_sumSqBounded 4
  · have h31 : ((∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t) ∧
        ∀ q : ℚ_[2][X], Irreducible q →
          Odd (multiplicity q (f.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree) ↔
        f ∈ Ring.sumSqBounded ℚ[X] 4 := (pourchet_sumFourSquares_tfae hf0).out 3 1
    refine h31.mp ⟨hreal, fun q hq hmult ↦ ?_⟩
    have hdvd : q ∣ f.map (algebraMap ℚ ℚ_[2]) := by
      simpa using dvd_trans (pow_dvd_pow q hmult.pos) (pow_multiplicity_dvd q _)
    exact hpadic q hq hdvd

/-- If `f ≠ 0` has an irreducible factor `q : ℚ_[2][X]` of odd degree occurring with odd
multiplicity, then `f` is not a sum of four squares in `ℚ[X]`. -/
theorem notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo {f : ℚ[X]} (hf0 : f ≠ 0)
    {q : ℚ_[2][X]} (hq : Irreducible q) (hdeg : Odd q.natDegree)
    (hmult : Odd (multiplicity q (f.map (algebraMap ℚ ℚ_[2])))) :
    f ∉ Ring.sumSqBounded ℚ[X] 4 := by
  intro hf4
  have h13 : f ∈ Ring.sumSqBounded ℚ[X] 4 ↔
      ((∀ t : ℝ, 0 ≤ (f.map (algebraMap ℚ ℝ)).eval t) ∧
        ∀ q : ℚ_[2][X], Irreducible q →
          Odd (multiplicity q (f.map (algebraMap ℚ ℚ_[2]))) → Even q.natDegree) :=
    (pourchet_sumFourSquares_tfae hf0).out 1 3
  have heven : Even q.natDegree := (h13.mp hf4).2 q hq hmult
  exact (Nat.not_odd_iff_even.mpr heven) hdeg

end PourchetTheorem

end Papers.arxiv_2511_11783
