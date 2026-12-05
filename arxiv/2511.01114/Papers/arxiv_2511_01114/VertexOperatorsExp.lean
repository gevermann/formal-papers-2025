module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2511_01114.VertexOperators

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Papers.arxiv_2511_01114.RaisingBridge

/-!
# Exponential Power-Sum Vertex Operators, Dual Jing Operator, and Alternative Families

Formalizes the remaining material of Section 4 of `main.tex`
(`arXiv:2511.01114v1`, lines 792–838) under standard Lean axioms:

## Main declarations
- `Papers.arxiv_2511_01114.columnAppendPartition`,
  `Papers.arxiv_2511_01114.bernsteinE_of_stableSchur`: `t = 0` column-appending Bernstein
  identity `E_n(s_λ) = s_{1^n + λ}` for `n ≥ ℓ(λ)`.
- `Papers.arxiv_2511_01114.psiSeries`, `Papers.arxiv_2511_01114.derivative_seriesNegE_id`,
  `Papers.arxiv_2511_01114.derivative_seriesH_id`,
  `Papers.arxiv_2511_01114.derivative_seriesE_id`: Newton differential equations and power-sum
  generating function `Ψ_z = ∑_{n ≥ 1} p_n z^{n-1}`.
- `Papers.arxiv_2511_01114.sigmaSeries_eq_exp`, `Papers.arxiv_2511_01114.lambdaSeries_eq_exp`,
  `Papers.arxiv_2511_01114.alphaSeries_eq_exp_psum`,
  `Papers.arxiv_2511_01114.betaSeries_eq_exp_psum`: exponential power-sum formulas for
  `σ_z`, `λ_z`, `α_z`, and `β_z`.
- `Papers.arxiv_2511_01114.symAdjointAlgHom`,
  `Papers.arxiv_2511_01114.expPsumAdjointEndo`,
  `Papers.arxiv_2511_01114.betaAdjointNegInvZ_eq_exp_psumAdjoint`,
  `Papers.arxiv_2511_01114.alphaAdjointNegInvZ_eq_exp_psumAdjoint`,
  `Papers.arxiv_2511_01114.vertexOpQ_eq_exp`,
  `Papers.arxiv_2511_01114.vertexOpB_eq_exp`: truncated exponential adjoint formulas for
  `α_{-1/z}^⊥`, `β_{-1/z}^⊥`, `H(z)`, and `H̄(z)`.
- `Papers.arxiv_2511_01114.laurentSeriesNegZ`,
  `Papers.arxiv_2511_01114.jingDualVertexOp`,
  `Papers.arxiv_2511_01114.jingDualVertexOp_eq_laurentSeriesNegZ_vertexOpB`,
  `Papers.arxiv_2511_01114.coeff_jingDualVertexOp_eq_neg_one_pow_tBernsteinB`: dual Jing
  operator `H^*(z) = H̄(-z)` and homogeneous components `H^*_n = (-1)^n H̄_n`.
- `Papers.arxiv_2511_01114.altRaiseWeight`, `Papers.arxiv_2511_01114.altBComp`,
  `Papers.arxiv_2511_01114.altQComp`, `Papers.arxiv_2511_01114.altBernsteinBB`,
  `Papers.arxiv_2511_01114.altBernsteinAA`, `Papers.arxiv_2511_01114.vertexOpBB`,
  `Papers.arxiv_2511_01114.vertexOpAA`: Section 4.2 alternative vertex operators
  `β_z β_{-1/z}^⊥` and `α_z α_{-1/z}^⊥` and their generated families.

## Source correspondence
- Section 4.1 (`arXiv:2511.01114v1`, lines 792–819): `bernsteinE_of_stableSchur`,
  `alphaSeries_eq_exp_psum`..`vertexOpB_eq_exp`,
  `jingDualVertexOp_eq_laurentSeriesNegZ_vertexOpB`, and
  `coeff_jingDualVertexOp_eq_neg_one_pow_tBernsteinB`.
- Section 4.2 (`arXiv:2511.01114v1`, lines 830–838): `altBComp`, `altQComp`, `altBernsteinBB`,
  `altBernsteinAA`, `vertexOpBB_altBComp`, and `vertexOpAA_altQComp`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial
open YoungDiagram (ofPartition)

/-! ### 1. Classical `t = 0` column-appending Bernstein identity -/

section ColumnAppend

/-- Column-appended partition `1^n + μ` for `n ≥ ℓ(μ)`. -/
def columnAppendPartition (n : ℕ) {d : ℕ} (μ : d.Partition) (hn : μ.parts.card ≤ n) :
    (n + d).Partition :=
  (partitionCons n μ.conjugate
    (by simpa [partitionFirstPart_def, YoungDiagram.colLen_zero_ofPartition] using hn)).conjugate

theorem columnAppendPartition_def (n : ℕ) {d : ℕ} (μ : d.Partition) (hn : μ.parts.card ≤ n) :
    columnAppendPartition n μ hn =
      (partitionCons n μ.conjugate (by
        simpa [partitionFirstPart_def, YoungDiagram.colLen_zero_ofPartition]
          using hn)).conjugate :=
  (rfl)

@[simp] theorem columnAppendPartition_conjugate (n : ℕ) {d : ℕ} (μ : d.Partition)
    (hn : μ.parts.card ≤ n) :
    (columnAppendPartition n μ hn).conjugate =
      partitionCons n μ.conjugate
        (by simpa [partitionFirstPart_def, YoungDiagram.colLen_zero_ofPartition] using hn) := by
  rw [columnAppendPartition_def, Nat.Partition.conjugate_conjugate]

theorem rowLen_ofPartition_columnAppendPartition (n : ℕ) {d : ℕ} (μ : d.Partition)
    (hn : μ.parts.card ≤ n) (i : ℕ) :
    (ofPartition (columnAppendPartition n μ hn)).rowLen i =
      (if i < n then 1 else 0) + (ofPartition μ).rowLen i := by
  have hcol : (ofPartition (columnAppendPartition n μ hn)).rowLen i =
      (ofPartition (partitionCons n μ.conjugate (by
        simpa [partitionFirstPart_def, YoungDiagram.colLen_zero_ofPartition]
          using hn))).colLen i := by
    rw [columnAppendPartition_def, Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.rowLen_transpose]
  rw [hcol, YoungDiagram.colLen_ofPartition]
  have hconj_col : (ofPartition μ).rowLen i = (μ.conjugate.parts.filter (i < ·)).card := by
    rw [← YoungDiagram.colLen_ofPartition, Nat.Partition.conjugate,
      YoungDiagram.ofPartition_toPartition, YoungDiagram.colLen_transpose]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, hconj_col, partitionCons_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    rw [partitionCons_parts_of_pos hn_pos, Multiset.filter_cons, hconj_col]
    split_ifs <;> simp [add_comm]

/-- Classical column-appending Bernstein identity `E_n(s_λ) = s_{1^n + λ}` for `n ≥ ℓ(λ)`
(`main.tex` L794). -/
theorem bernsteinE_of_stableSchur (R : Type*) [CommRing R] {n d : ℕ} (μ : d.Partition)
    (hn : μ.parts.card ≤ n) :
    bernsteinE R n (DirectSum.of _ d (stableSchur R μ)) =
      DirectSum.of _ (n + d) (stableSchur R (columnAppendPartition n μ hn)) := by
  have hconj_schur : DirectSum.of _ d (stableSchur R μ) = hlB R (0 : R) μ.conjugate := by
    rw [Papers.arxiv_2511_01114.hlB_eval_zero R μ.conjugate, Nat.Partition.conjugate_conjugate]
  have hres : hlB R (0 : R) (columnAppendPartition n μ hn).conjugate =
      DirectSum.of _ (n + d) (stableSchur R (columnAppendPartition n μ hn)) := by
    rw [Papers.arxiv_2511_01114.hlB_eval_zero R (columnAppendPartition n μ hn).conjugate,
      Nat.Partition.conjugate_conjugate]
  rw [hconj_schur, hlB_def, bernsteinE_hlBComp_zero, ← hres, columnAppendPartition_conjugate,
    hlB_def]
  by_cases hn0 : n = 0
  · subst hn0
    have hμ_zero : partitionFirstPart μ.conjugate = 0 := by
      rw [partitionFirstPart_def]
      simpa [YoungDiagram.colLen_zero_ofPartition] using hn
    have hcons : partitionToIntList (partitionCons 0 μ.conjugate hμ_zero.le) =
        partitionToIntList μ.conjugate := by
      simp [partitionToIntList_def]
    rw [hcons, Nat.cast_zero]
    have hspec : hlBComp R (0 : R) ((0 : ℤ) :: partitionToIntList μ.conjugate) =
        bernsteinE R (0 : ℤ) (hlBComp R (0 : R) (partitionToIntList μ.conjugate)) :=
      (bernsteinE_hlBComp_zero (R := R) (0 : ℤ) _).symm
    rw [hspec, ← hlB_def, Papers.arxiv_2511_01114.hlB_eval_zero R μ.conjugate,
      Nat.Partition.conjugate_conjugate, bernsteinE_def, alternatingVertexLinearMap_apply]
    have hcard : μ.parts.card = 0 := Nat.le_zero.mp hn
    have hd0 : d = 0 := by
      rw [← μ.parts_sum, Multiset.card_eq_zero.mp hcard, Multiset.sum_zero]
    subst hd0
    have hb0 : symDegBound (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 0
        (stableSchur R μ)) = 0 :=
      Nat.eq_zero_of_le_zero (symDegBound_of 0 _)
    rw [hb0, Finset.range_one, Finset.sum_singleton]
    simp [stableHsymm_zero, of_stableSymmetricOne]
  · rw [partitionToIntList_partitionCons (Nat.pos_of_ne_zero hn0)]

end ColumnAppend

/-! ### 2. Newton identities and exponential power-sum formulas -/

section ExponentialFormulas

/-- Power-sum generating series `Ψ_z = ∑_{n ≥ 1} p_n z^{n - 1}` (`main.tex` L799). -/
noncomputable def psiSeries (R : Type*) [CommRing R] : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ DirectSum.of _ (n + 1) (stablePsum R (Nat.succ_ne_zero n))

@[simp, grind =] theorem coeff_psiSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (psiSeries R) =
      DirectSum.of _ (n + 1) (stablePsum R (Nat.succ_ne_zero n)) :=
  PowerSeries.coeff_mk n _

/-- Newton differential equation `d/dz E(-z) = -E(-z) Ψ_z` (`main.tex` L802). -/
theorem derivative_seriesNegE_id (R : Type*) [CommRing R] :
    PowerSeries.derivative (R := SymmetricFunction R)
        (seriesNegE (AlgHom.id R (SymmetricFunction R))) =
      -seriesNegE (AlgHom.id R (SymmetricFunction R)) * psiSeries R := by
  refine PowerSeries.ext fun m ↦ SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, coeff_seriesNegE,
    AlgHom.id_apply, map_mul, map_pow, map_neg, map_one, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableEsymm, neg_mul, map_neg, map_neg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  dsimp only
  have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin d) R (m + 1)
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at hnewton
  dsimp only at hnewton
  simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hnewton
  have hleft : (-1 : MvPolynomial (Fin d) R) ^ (m + 1) * esymm (Fin d) R (m + 1) *
      ((m : MvPolynomial (Fin d) R) + 1) =
      (-1 : MvPolynomial (Fin d) R) ^ (m + 1) *
        (((m + 1 : ℕ) : MvPolynomial (Fin d) R) * esymm (Fin d) R (m + 1)) := by
    push_cast; ring
  rw [hleft, hnewton]
  have hpow : (-1 : MvPolynomial (Fin d) R) ^ (m + 1) * (-1) ^ (m + 1 + 1) = -1 := by
    rw [← pow_add, show m + 1 + (m + 1 + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
    simp
  rw [← mul_assoc, hpow, neg_one_mul, neg_inj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < m + 1 := Finset.mem_range.mp hi
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi_lt h), map_mul, coeff_seriesNegE, coeff_psiSeries,
    AlgHom.id_apply, map_mul, map_pow, map_neg, map_one, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableEsymm, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stablePsum, show m + 1 - i = (m - i) + 1 by omega]

/-- Newton differential equation `d/dz H(z) = H(z) Ψ_z` (`main.tex` L802). -/
theorem derivative_seriesH_id (R : Type*) [CommRing R] :
    PowerSeries.derivative (R := SymmetricFunction R)
        (seriesH (AlgHom.id R (SymmetricFunction R))) =
      seriesH (AlgHom.id R (SymmetricFunction R)) * psiSeries R := by
  let H := seriesH (AlgHom.id R (SymmetricFunction R))
  let E := seriesNegE (AlgHom.id R (SymmetricFunction R))
  have hprod : PowerSeries.derivative (R := SymmetricFunction R) (H * E) = 0 := by
    rw [seriesH_mul_seriesNegE, PowerSeries.derivative_one]
  rw [Derivation.leibniz, derivative_seriesNegE_id, smul_eq_mul, smul_eq_mul] at hprod
  have h1 : PowerSeries.derivative (R := SymmetricFunction R) H * E = H * E * psiSeries R := by
    calc PowerSeries.derivative (R := SymmetricFunction R) H * E
      _ = -(H * (-E * psiSeries R)) := by
          rw [← eq_neg_of_add_eq_zero_right hprod,
            mul_comm E (PowerSeries.derivative (R := SymmetricFunction R) H)]
      _ = H * E * psiSeries R := by ring
  calc PowerSeries.derivative (R := SymmetricFunction R) H
    _ = PowerSeries.derivative (R := SymmetricFunction R) H * (E * H) := by
        rw [seriesNegE_mul_seriesH, mul_one]
    _ = (PowerSeries.derivative (R := SymmetricFunction R) H * E) * H := by rw [mul_assoc]
    _ = (H * E * psiSeries R) * H := by rw [h1]
    _ = (H * E) * H * psiSeries R := by ring
    _ = H * psiSeries R := by rw [seriesH_mul_seriesNegE, one_mul]

/-- Dual Newton differential equation `d/dz E(z) = E(z) Ψ_{-z}` (`main.tex` L802). -/
theorem derivative_seriesE_id (R : Type*) [CommRing R] :
    PowerSeries.derivative (R := SymmetricFunction R)
        (seriesE (AlgHom.id R (SymmetricFunction R))) =
      seriesE (AlgHom.id R (SymmetricFunction R)) *
        PowerSeries.rescale (-1 : SymmetricFunction R) (psiSeries R) := by
  have h := congrArg (PowerSeries.rescale (-1 : SymmetricFunction R)) (derivative_seriesNegE_id R)
  have hE : PowerSeries.rescale (-1 : SymmetricFunction R)
      (seriesNegE (AlgHom.id R (SymmetricFunction R))) =
      seriesE (AlgHom.id R (SymmetricFunction R)) := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_rescale, coeff_seriesNegE, coeff_seriesE, AlgHom.id_apply,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hderiv : PowerSeries.rescale (-1 : SymmetricFunction R)
      (PowerSeries.derivative (R := SymmetricFunction R)
        (seriesNegE (AlgHom.id R (SymmetricFunction R)))) =
      -PowerSeries.derivative (R := SymmetricFunction R)
        (seriesE (AlgHom.id R (SymmetricFunction R))) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, map_neg,
      PowerSeries.coeff_derivative, ← hE, PowerSeries.coeff_rescale, pow_succ', neg_one_mul]
    ring
  rw [hderiv, map_mul, map_neg, hE] at h
  exact neg_inj.mp (by simpa using h)

section FieldExpFormulas

private noncomputable def symExpSeries (F : Type*) [Field F] [CharZero F] :
    PowerSeries (SymmetricFunction F) :=
  PowerSeries.map (algebraMap F (SymmetricFunction F)) (PowerSeries.exp F)

private theorem subst_exp_eq_subst_symExpSeries {F : Type*} [Field F] [CharZero F]
    {a : PowerSeries (SymmetricFunction F)} (ha : a.constantCoeff = 0) :
    PowerSeries.subst a (PowerSeries.exp F) = PowerSeries.subst a (symExpSeries F) := by
  dsimp only [symExpSeries]
  rw [PowerSeries.map_algebraMap_eq_subst_X (R := F) (S := SymmetricFunction F),
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X'
      (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' ha)]

private theorem derivative_symExpSeries {F : Type*} [Field F] [CharZero F] :
    PowerSeries.derivative (R := SymmetricFunction F) (symExpSeries F) = symExpSeries F := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, symExpSeries, PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp,
    show ((n : SymmetricFunction F) + 1) =
      algebraMap F (SymmetricFunction F) (algebraMap ℚ F ((n + 1 : ℕ) : ℚ)) by
        simp [map_natCast],
    ← map_mul, ← map_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hfne : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private theorem exp_subst_ode_unique {F : Type*} [Field F] [CharZero F]
    {f a : PowerSeries (SymmetricFunction F)} (ha : a.constantCoeff = 0)
    (hdf : PowerSeries.derivative (R := SymmetricFunction F) f =
      f * PowerSeries.derivative (R := SymmetricFunction F) a)
    (hcf : f.constantCoeff = 1) :
    f = PowerSeries.subst a (PowerSeries.exp F) := by
  have heF_subst := subst_exp_eq_subst_symExpSeries ha
  have hda : PowerSeries.derivative (R := SymmetricFunction F)
        (PowerSeries.subst a (PowerSeries.exp F)) =
      PowerSeries.subst a (PowerSeries.exp F) *
        PowerSeries.derivative (R := SymmetricFunction F) a := by
    rw [heF_subst, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
      derivative_symExpSeries]
  have hca : MvPowerSeries.constantCoeff (PowerSeries.subst a (PowerSeries.exp F)) = 1 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha, PowerSeries.constantCoeff_exp,
      map_one]
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hcf,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eq]
      exact hca.symm
    · have h1 := congrArg (PowerSeries.coeff k) hdf
      have h2 := congrArg (PowerSeries.coeff k) hda
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 h2
      dsimp only at h1 h2
      have hsum : (∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i f *
            PowerSeries.coeff (k - i) (PowerSeries.derivative (R := SymmetricFunction F) a)) =
          ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.subst a (PowerSeries.exp F)) *
              PowerSeries.coeff (k - i) (PowerSeries.derivative (R := SymmetricFunction F) a) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
      have h1' : PowerSeries.coeff (k + 1) f * ((k : SymmetricFunction F) + 1) =
          ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.subst a (PowerSeries.exp F)) *
              PowerSeries.coeff (k - i) (PowerSeries.derivative (R := SymmetricFunction F) a) :=
        h1.trans hsum
      have h2' : PowerSeries.coeff (k + 1) (PowerSeries.subst a (PowerSeries.exp F)) *
            ((k : SymmetricFunction F) + 1) =
          ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.subst a (PowerSeries.exp F)) *
              PowerSeries.coeff (k - i) (PowerSeries.derivative (R := SymmetricFunction F) a) :=
        h2
      have hmul : PowerSeries.coeff (k + 1) f * ((k : SymmetricFunction F) + 1) =
          PowerSeries.coeff (k + 1) (PowerSeries.subst a (PowerSeries.exp F)) *
            ((k : SymmetricFunction F) + 1) := h1'.trans h2'.symm
      have hsmul : ((k + 1 : ℕ) : F) • PowerSeries.coeff (k + 1) f =
          ((k + 1 : ℕ) : F) •
            PowerSeries.coeff (k + 1) (PowerSeries.subst a (PowerSeries.exp F)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_comm,
          mul_comm (algebraMap F (SymmetricFunction F) ((k + 1 : ℕ) : F)), map_natCast]
        push_cast; exact hmul
      exact (smul_right_inj (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).mp hsmul

/-- Power-sum integral `∫ Ψ_z dz = ∑_{n ≥ 1} (p_n / n) z^n` (`main.tex` L805). -/
noncomputable def logSigmaSeries (F : Type*) [Field F] : PowerSeries (SymmetricFunction F) :=
  PowerSeries.mk fun n ↦ if hn : n = 0 then 0 else
    ((n : F)⁻¹) • DirectSum.of _ n (stablePsum F hn)

@[simp, grind =] theorem coeff_logSigmaSeries_zero (F : Type*) [Field F] :
    PowerSeries.coeff 0 (logSigmaSeries F) = 0 := by simp [logSigmaSeries]

@[simp, grind =] theorem coeff_logSigmaSeries_succ (F : Type*) [Field F] (n : ℕ) :
    PowerSeries.coeff (n + 1) (logSigmaSeries F) =
      (((n + 1 : ℕ) : F)⁻¹) • DirectSum.of _ (n + 1) (stablePsum F (Nat.succ_ne_zero n)) := by
  simp [logSigmaSeries]

@[simp] theorem constantCoeff_logSigmaSeries (F : Type*) [Field F] :
    PowerSeries.constantCoeff (logSigmaSeries F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logSigmaSeries_zero]

theorem derivative_logSigmaSeries (F : Type*) [Field F] [CharZero F] :
    PowerSeries.derivative (R := SymmetricFunction F) (logSigmaSeries F) = psiSeries F := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_logSigmaSeries_succ, coeff_psiSeries, smul_mul_assoc,
    show ((n : SymmetricFunction F) + 1) =
      algebraMap F (SymmetricFunction F) ((n + 1 : ℕ) : F) by simp [map_natCast],
    mul_comm _ (algebraMap F (SymmetricFunction F) ((n + 1 : ℕ) : F)),
    ← Algebra.smul_def, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]

/-- `σ_z = exp(∑_{n ≥ 1} (p_n / n) z^n)` (`main.tex` L805). -/
theorem sigmaSeries_eq_exp (F : Type*) [Field F] [CharZero F] :
    seriesH (AlgHom.id F (SymmetricFunction F)) =
      PowerSeries.subst (logSigmaSeries F) (PowerSeries.exp F) := by
  refine exp_subst_ode_unique (constantCoeff_logSigmaSeries F) ?_ (constantCoeff_seriesH _)
  rw [derivative_logSigmaSeries]; exact derivative_seriesH_id F

/-- `λ_z = exp(-∑_{n ≥ 1} (p_n / n) (-z)^n)` (`main.tex` L805). -/
theorem lambdaSeries_eq_exp (F : Type*) [Field F] [CharZero F] :
    seriesE (AlgHom.id F (SymmetricFunction F)) =
      PowerSeries.subst (-PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F))
        (PowerSeries.exp F) := by
  have hca : (-PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F)).constantCoeff =
      0 := by
    rw [map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, coeff_logSigmaSeries_zero, neg_zero]
  refine exp_subst_ode_unique hca ?_ (constantCoeff_seriesE _)
  have hderiv : PowerSeries.derivative (R := SymmetricFunction F)
      (-PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F)) =
      PowerSeries.rescale (-1 : SymmetricFunction F) (psiSeries F) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_neg, map_neg, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
      coeff_logSigmaSeries_succ, PowerSeries.coeff_rescale, coeff_psiSeries, pow_succ',
      neg_one_mul, neg_mul, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc,
      show ((n : SymmetricFunction F) + 1) =
        algebraMap F (SymmetricFunction F) ((n + 1 : ℕ) : F) by simp [map_natCast],
      mul_comm _ (algebraMap F (SymmetricFunction F) ((n + 1 : ℕ) : F)),
      ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  rw [hderiv]; exact derivative_seriesE_id F

/-- Exponential power-sum series `∑_{n ≥ 1} ((1 - t^n) / n) p_n z^n`. -/
noncomputable def logAlphaSeries (F : Type*) [Field F] (t : F) :
    PowerSeries (SymmetricFunction F) :=
  PowerSeries.map (plethysticMap F t).toRingHom (logSigmaSeries F)

@[simp, grind =] theorem coeff_logAlphaSeries_zero (F : Type*) [Field F] (t : F) :
    PowerSeries.coeff 0 (logAlphaSeries F t) = 0 := by
  rw [logAlphaSeries, PowerSeries.coeff_map, coeff_logSigmaSeries_zero, map_zero]

@[simp, grind =] theorem coeff_logAlphaSeries_succ (F : Type*) [Field F] (t : F) (n : ℕ) :
    PowerSeries.coeff (n + 1) (logAlphaSeries F t) =
      (((1 - t ^ (n + 1)) / ((n + 1 : ℕ) : F))) •
        DirectSum.of _ (n + 1) (stablePsum F (Nat.succ_ne_zero n)) := by
  rw [logAlphaSeries, PowerSeries.coeff_map, coeff_logSigmaSeries_succ, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_smul, plethysticMap_of_stablePsum, smul_smul, div_eq_inv_mul]

@[simp] theorem constantCoeff_logAlphaSeries (F : Type*) [Field F] (t : F) :
    PowerSeries.constantCoeff (logAlphaSeries F t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logAlphaSeries_zero]

private theorem map_plethysticMap_symExpSeries (F : Type*) [Field F] [CharZero F] (t : F) :
    PowerSeries.map (plethysticMap F t).toRingHom (symExpSeries F) = symExpSeries F := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, symExpSeries, PowerSeries.coeff_map, PowerSeries.coeff_exp,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

/-- `α_z = exp(∑_{n ≥ 1} ((1 - t^n)/n) p_n z^n)` (`main.tex` L807). -/
theorem alphaSeries_eq_exp_psum (F : Type*) [Field F] [CharZero F] (t : F) :
    alphaSeries F t = PowerSeries.subst (logAlphaSeries F t) (PowerSeries.exp F) := by
  rw [alphaSeries_eq_seriesH]
  have hmap_sig : PowerSeries.map (plethysticMap F t).toRingHom
      (seriesH (AlgHom.id F (SymmetricFunction F))) = seriesH (plethysticMap F t) :=
    PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_map, coeff_seriesH, coeff_seriesH, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.id_apply]
  rw [← hmap_sig, sigmaSeries_eq_exp,
    subst_exp_eq_subst_symExpSeries (constantCoeff_logSigmaSeries F),
    subst_exp_eq_subst_symExpSeries (constantCoeff_logAlphaSeries F t)]
  exact (PowerSeries.map_subst (R := SymmetricFunction F) (S := SymmetricFunction F)
      (h := (plethysticMap F t).toRingHom)
      (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logSigmaSeries F))
      (symExpSeries F)).trans (by rw [map_plethysticMap_symExpSeries]; rfl)

/-- `β_z = exp(-∑_{n ≥ 1} ((1 - t^n)/n) p_n (-z)^n)` (`main.tex` L807). -/
theorem betaSeries_eq_exp_psum (F : Type*) [Field F] [CharZero F] (t : F) :
    betaSeries F t =
      PowerSeries.subst (-PowerSeries.rescale (-1 : SymmetricFunction F) (logAlphaSeries F t))
        (PowerSeries.exp F) := by
  rw [betaSeries_eq_seriesE]
  have hmap_lam : PowerSeries.map (plethysticMap F t).toRingHom
      (seriesE (AlgHom.id F (SymmetricFunction F))) = seriesE (plethysticMap F t) :=
    PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_map, coeff_seriesE, coeff_seriesE, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.id_apply]
  have hca : (-PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F)).constantCoeff =
      0 := by
    rw [map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, coeff_logSigmaSeries_zero, neg_zero]
  have hca' : (-PowerSeries.rescale (-1 : SymmetricFunction F)
      (logAlphaSeries F t)).constantCoeff = 0 := by
    rw [map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, coeff_logAlphaSeries_zero, neg_zero]
  have harg : PowerSeries.map (plethysticMap F t).toRingHom
      (-PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F)) =
      -PowerSeries.rescale (-1 : SymmetricFunction F) (logAlphaSeries F t) := by
    rw [map_neg, ← PowerSeries.rescale_map]; simp [logAlphaSeries]
  rw [← hmap_lam, lambdaSeries_eq_exp, subst_exp_eq_subst_symExpSeries hca,
    subst_exp_eq_subst_symExpSeries hca']
  exact (PowerSeries.map_subst (R := SymmetricFunction F) (S := SymmetricFunction F)
      (h := (plethysticMap F t).toRingHom)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hca) (symExpSeries F)).trans
    (by rw [map_plethysticMap_symExpSeries]
        exact congrArg (PowerSeries.subst · (symExpSeries F)) harg)

end FieldExpFormulas
end ExponentialFormulas

/-! ### 3. Truncated exponential adjoint formulas and dual Jing operator -/

section ExponentialAdjoint

/-- `F`-algebra homomorphism lifting `symAdjoint F` into `Module.End F (SymmetricFunction F)`. -/
noncomputable def symAdjointAlgHom (F : Type*) [Field F] :
    SymmetricFunction F →ₐ[F] Module.End F (SymmetricFunction F) where
  toFun := symAdjoint F
  map_one' := symAdjoint_one
  map_mul' f₁ f₂ := by rw [mul_comm, symAdjoint_mul]; rfl
  map_zero' := (symAdjoint F).map_zero
  map_add' := (symAdjoint F).map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, symAdjoint_one]
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem symAdjointAlgHom_apply (F : Type*) [Field F] (f : SymmetricFunction F) :
    symAdjointAlgHom F f = symAdjoint F f := (rfl)

/-- Coefficient-wise lifting of an `F`-linear map `SymmetricFunction F →ₗ[F] SymmetricFunction F`
to `LaurentPolynomial (SymmetricFunction F)`. -/
noncomputable def laurentMapCoeffLinear {F : Type*} [Field F]
    (T : Module.End F (SymmetricFunction F)) :
    Module.End F (LaurentPolynomial (SymmetricFunction F)) :=
  (AddMonoidAlgebra.coeffLinearEquiv F).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap T ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

@[simp] theorem coeff_laurentMapCoeffLinear {F : Type*} [Field F]
    (T : Module.End F (SymmetricFunction F)) (p : LaurentPolynomial (SymmetricFunction F))
    (k : ℤ) :
    (laurentMapCoeffLinear T p).coeff k = T (p.coeff k) := by
  simp only [laurentMapCoeffLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, Finsupp.mapRange.linearMap_apply,
    AddMonoidAlgebra.coeffLinearEquiv_symm_apply, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapRange_apply]

private theorem laurentMapCoeffLinear_C_mul_T {F : Type*} [Field F]
    (T : Module.End F (SymmetricFunction F)) (g : SymmetricFunction F) (m : ℤ) :
    laurentMapCoeffLinear T (LaurentPolynomial.C g * LaurentPolynomial.T m) =
      LaurentPolynomial.C (T g) * LaurentPolynomial.T m := by
  ext k
  rw [coeff_laurentMapCoeffLinear, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T]
  have hsingle : (AddMonoidAlgebra.single m g : LaurentPolynomial (SymmetricFunction F)).coeff k =
      Finsupp.single m g k := rfl
  have hsingle' : (AddMonoidAlgebra.single m (T g) :
      LaurentPolynomial (SymmetricFunction F)).coeff k = Finsupp.single m (T g) k := rfl
  rw [hsingle, hsingle']
  by_cases hkm : m = k
  · subst hkm; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm hkm)]

private theorem laurentMapCoeffLinear_comp {F : Type*} [Field F]
    (T₁ T₂ : Module.End F (SymmetricFunction F)) :
    laurentMapCoeffLinear (T₁.comp T₂) =
      (laurentMapCoeffLinear T₁).comp (laurentMapCoeffLinear T₂) := by
  refine LinearMap.ext fun p ↦ LaurentPolynomial.ext fun k ↦ ?_
  simp only [LinearMap.comp_apply, coeff_laurentMapCoeffLinear]

private theorem laurentMapCoeffLinear_id {F : Type*} [Field F] :
    laurentMapCoeffLinear (LinearMap.id : Module.End F (SymmetricFunction F)) = LinearMap.id := by
  refine LinearMap.ext fun p ↦ LaurentPolynomial.ext fun k ↦ ?_
  simp only [coeff_laurentMapCoeffLinear, LinearMap.id_apply]

/-- Algebra lift of `f ↦ laurentMapCoeffLinear (symAdjoint F f)` into
`Module.End F (LaurentPolynomial (SymmetricFunction F))`. -/
noncomputable def laurentSymAdjointAlgHom (F : Type*) [Field F] :
    SymmetricFunction F →ₐ[F] Module.End F (LaurentPolynomial (SymmetricFunction F)) where
  toFun f := laurentMapCoeffLinear (symAdjointAlgHom F f)
  map_one' := by
    rw [map_one, Module.End.one_eq_id, laurentMapCoeffLinear_id]; rfl
  map_mul' f₁ f₂ := by rw [map_mul, Module.End.mul_eq_comp, laurentMapCoeffLinear_comp]; rfl
  map_zero' := by
    refine LinearMap.ext fun p ↦ LaurentPolynomial.ext fun k ↦ ?_
    simp [coeff_laurentMapCoeffLinear]
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun p ↦ LaurentPolynomial.ext fun k ↦ ?_
    simp [coeff_laurentMapCoeffLinear]
  commutes' r := by
    refine LinearMap.ext fun p ↦ LaurentPolynomial.ext fun k ↦ ?_
    change (laurentMapCoeffLinear (symAdjointAlgHom F (algebraMap F _ r)) p).coeff k =
      (algebraMap F (Module.End F (LaurentPolynomial (SymmetricFunction F))) r p).coeff k
    rw [AlgHom.commutes, coeff_laurentMapCoeffLinear, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply]
    change r • p.coeff k = (r • p).coeff k; symm
    rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul,
      ← Algebra.smul_def]

theorem laurentSymAdjointAlgHom_apply {F : Type*} [Field F]
    (f : SymmetricFunction F) :
    laurentSymAdjointAlgHom F f = laurentMapCoeffLinear (symAdjoint F f) := (rfl)

@[simp] theorem laurentSymAdjointAlgHom_apply_C {F : Type*} [Field F]
    (f g : SymmetricFunction F) :
    laurentSymAdjointAlgHom F f (LaurentPolynomial.C g) =
      LaurentPolynomial.C (symAdjoint F f g) := by
  rw [laurentSymAdjointAlgHom_apply, ← mul_one (LaurentPolynomial.C g),
    ← mul_one (LaurentPolynomial.C (symAdjoint F f g)), ← LaurentPolynomial.T_zero]
  exact laurentMapCoeffLinear_C_mul_T _ _ _

private theorem laurentSymAdjointAlgHom_commute_T {F : Type*} [Field F]
    (f : SymmetricFunction F) (m : ℤ) (p : LaurentPolynomial (SymmetricFunction F)) :
    laurentSymAdjointAlgHom F f (LaurentPolynomial.T m * p) =
      LaurentPolynomial.T m * laurentSymAdjointAlgHom F f p := by
  refine LaurentPolynomial.ext fun k ↦ ?_
  change symAdjoint F f ((LaurentPolynomial.T m * p).coeff k) =
    (LaurentPolynomial.T m * laurentSymAdjointAlgHom F f p).coeff k
  rw [LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul]; rfl

section FieldCharZeroExpAdj
variable (F : Type*) [Field F] [CharZero F]

private lemma laurentC_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (c : R) (x : A) :
    LaurentPolynomial.C (c • x) = c • LaurentPolynomial.C x := by
  rw [Algebra.smul_def, map_mul, ← LaurentPolynomial.algebraMap_apply, ← Algebra.smul_def]

omit [CharZero F] in
private lemma toLaurentSeries_C_mul_neg_T_neg_one_pow (x : SymmetricFunction F) (i : ℕ) :
    LaurentPolynomial.toLaurentSeries
      (LaurentPolynomial.C x *
        (-LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)) ^ i) =
      HahnSeries.single (-(i : ℤ)) ((-1 : F) ^ i • x) := by
  rw [← neg_one_smul F (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)),
    smul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_smul_comm, ← smul_mul_assoc,
    ← laurentC_smul, ← LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.toLaurentSeries_single]

/-- Power-sum adjoint relation `(1 - t^n) p_n^{⊥_t} = p_n^{⊥_0}` for `n ≥ 1`. -/
theorem one_sub_pow_smul_deformedAdjoint_psum (t : F) (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    (1 - t ^ n) • deformedAdjoint F t ht (DirectSum.of _ n (stablePsum F hn)) =
      symAdjoint F (DirectSum.of _ n (stablePsum F hn)) := by
  rw [deformedAdjoint_apply, plethysticMapInv_of_stablePsum, map_smul, smul_smul,
    mul_inv_cancel₀ (ht n (Nat.pos_of_ne_zero hn)), one_smul]

/-- Degree-`N` truncated exponential of `∑_{n=1}^N c_n s^n p_n^{⊥_0} z^{-n}` acting as an
`F`-linear endomorphism of `LaurentPolynomial (SymmetricFunction F)`. -/
noncomputable def expPsumAdjointEndo (N : ℕ) (c : ℕ → F) (s : F) :
    Module.End F (LaurentPolynomial (SymmetricFunction F)) :=
  ∑ k ∈ Finset.range (N + 1),
    ((k.factorial : F)⁻¹) •
      (∑ n ∈ Finset.Icc 1 N,
        (c n * s ^ n) •
          (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
              (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
            laurentMapCoeffLinear
              (symAdjoint F
                (DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn))))) ^ k

omit [CharZero F] in
theorem expPsumAdjointEndo_def (N : ℕ) (c : ℕ → F) (s : F) :
    expPsumAdjointEndo F N c s =
      ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : F)⁻¹) •
          (∑ n ∈ Finset.Icc 1 N,
            (c n * s ^ n) •
              (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
                  (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
                laurentMapCoeffLinear
                  (symAdjoint F
                    (DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn))))) ^ k :=
  (rfl)

private noncomputable def truncExpCoeffPowerSeries (N : ℕ)
    (a : PowerSeries (SymmetricFunction F)) : PowerSeries (SymmetricFunction F) :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : F)⁻¹) • a ^ k

private theorem coeff_subst_exp_eq_sum_range_of_le {a : PowerSeries (SymmetricFunction F)}
    (ha : a.constantCoeff = 0) {N m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (PowerSeries.subst a (PowerSeries.exp F)) =
      PowerSeries.coeff m (truncExpCoeffPowerSeries F N a) := by
  have ha_subst : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [PowerSeries.coeff_subst' ha_subst, truncExpCoeffPowerSeries, map_sum]
  have hvanish : ∀ d : ℕ, N < d →
      PowerSeries.coeff d (PowerSeries.exp F) • PowerSeries.coeff m (a ^ d) = 0 := by
    intro d hd
    have hm_lt : (m : ℕ∞) < (a ^ d).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_lt hm hd))
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d ha)
    rw [PowerSeries.coeff_of_lt_order m hm_lt, smul_zero]
  rw [finsum_eq_sum_of_support_subset _]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_exp, Algebra.smul_def,
      show algebraMap ℚ F (1 / (d.factorial : ℚ)) = ((d.factorial : F)⁻¹) by simp [map_natCast],
      ← Algebra.smul_def]
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (hvanish d (not_lt.mp hge))

private noncomputable def truncPsumTerm (N : ℕ) (c : ℕ → F) (s : F) :
    PowerSeries (SymmetricFunction F) :=
  ∑ n ∈ Finset.Icc 1 N,
    PowerSeries.monomial n
      ((c n * s ^ n) • DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn))

omit [CharZero F] in
private theorem constantCoeff_truncPsumTerm (N : ℕ) (c : ℕ → F) (s : F) :
    PowerSeries.constantCoeff (truncPsumTerm F N c s) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, truncPsumTerm, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr (by omega)]

private noncomputable def psumStepOp (N : ℕ) (c : ℕ → F) (s : F) :
    Module.End F (LaurentPolynomial (SymmetricFunction F)) :=
  ∑ n ∈ Finset.Icc 1 N,
    (c n * s ^ n) •
      (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
          (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
        laurentMapCoeffLinear
          (symAdjoint F (DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn))))

omit [CharZero F] in
private theorem psumStepOp_eq_sum (N : ℕ) (c : ℕ → F) (s : F) :
    psumStepOp F N c s = ∑ n ∈ Finset.Icc 1 N,
      (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
          (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
        laurentSymAdjointAlgHom F
          (PowerSeries.coeff n (truncPsumTerm F N c s))) := by
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hcoeff : PowerSeries.coeff n (truncPsumTerm F N c s) =
      (c n * s ^ n) • DirectSum.of _ n (if hn0 : n = 0 then 0 else stablePsum F hn0) := by
    rw [truncPsumTerm, map_sum, Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmn]
    · intro hmem; exact absurd hn hmem
  rw [hcoeff, map_smul, laurentSymAdjointAlgHom_apply, LinearMap.comp_smul]

private lemma sum_range_sum_Icc_eq_sum_range_antidiagonal {M : Type*} [AddCommMonoid M]
    (N k : ℕ) (f : ℕ → ℕ → M) (h0 : ∀ a, f a 0 = 0)
    (hb : ∀ a b, N < b → f a b = 0) (ha : ∀ a b, k * N < a → f a b = 0) :
    (∑ m ∈ Finset.range (k * N + 1), ∑ n ∈ Finset.Icc 1 N, f m n) =
      ∑ r ∈ Finset.range ((k + 1) * N + 1),
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal r : Finset (ℕ × ℕ)), f p.1 p.2 := by
  let S := (Finset.range ((k + 1) * N + 1)).sigma
    fun r ↦ (Finset.HasAntidiagonal.antidiagonal r : Finset (ℕ × ℕ))
  let Q := Finset.range (k * N + 1) ×ˢ Finset.Icc 1 N
  let emb : (ℕ × ℕ) ↪ Σ _ : ℕ, ℕ × ℕ :=
    ⟨fun p ↦ ⟨p.1 + p.2, p⟩, fun _ _ h ↦ by injection h⟩
  have hmap : Q.map emb ⊆ S := fun ⟨r, a, b⟩ hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨⟨m, n⟩, hmn, h⟩; cases h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by nlinarith),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  rw [← Finset.sum_product']
  refine Eq.trans ?_ (Finset.sum_sigma (Finset.range ((k + 1) * N + 1))
    (fun r ↦ (Finset.HasAntidiagonal.antidiagonal r : Finset (ℕ × ℕ)))
    (fun x ↦ f x.2.1 x.2.2))
  rw [← Finset.sum_subset hmap fun ⟨r, a, b⟩ hmS hnm ↦ ?_]
  · exact (Finset.sum_map Q emb (fun x ↦ f x.2.1 x.2.2)).symm
  · have hr_eq : a + b = r := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hmS).2
    by_cases ha_le : a ≤ k * N
    · by_cases hb0 : b = 0
      · subst hb0; exact h0 a
      · have hb_gt : N < b := by
          by_contra hb_le
          exact hnm (Finset.mem_map.mpr ⟨(a, b), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0, not_lt.mp hb_le⟩⟩,
            show emb (a, b) = ⟨r, (a, b)⟩ from by cases hr_eq; rfl⟩)
        exact hb a b hb_gt
    · exact ha a b (not_le.mp ha_le)

omit [CharZero F] in
private lemma sum_antidiag_C_symAdjoint_mul_T
    (P Q : PowerSeries (SymmetricFunction F)) (G : SymmetricFunction F) (r : ℕ) :
    (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal r : Finset (ℕ × ℕ)),
      LaurentPolynomial.C (symAdjoint F (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) G) *
        LaurentPolynomial.T (-((p.1 + p.2 : ℕ) : ℤ))) =
      LaurentPolynomial.C (symAdjoint F (PowerSeries.coeff r (P * Q)) G) *
        LaurentPolynomial.T (-(r : ℤ)) := by
  have h1 : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal r : Finset (ℕ × ℕ)),
      LaurentPolynomial.C (symAdjoint F (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) G) *
        LaurentPolynomial.T (-((p.1 + p.2 : ℕ) : ℤ)) =
      LaurentPolynomial.C (symAdjoint F (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) G) *
        LaurentPolynomial.T (-(r : ℤ)) := fun p hp ↦ by
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
    ← map_sum (LaurentPolynomial.C : SymmetricFunction F →+* LaurentPolynomial _),
    ← LinearMap.sum_apply, ← map_sum, ← PowerSeries.coeff_mul]

omit [CharZero F] in
private theorem pow_psumStepOp_apply_C (N k : ℕ) (c : ℕ → F) (s : F)
    (G : SymmetricFunction F) :
    ((psumStepOp F N c s) ^ k) (LaurentPolynomial.C G) =
      ∑ m ∈ Finset.range (k * N + 1),
        LaurentPolynomial.C
          (symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
          LaurentPolynomial.T (-(m : ℤ)) := by
  have hterm_C (n : ℕ) (f g : SymmetricFunction F) (m : ℤ) :
      (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
            (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
          laurentSymAdjointAlgHom F f) (LaurentPolynomial.C g * LaurentPolynomial.T m) =
        LaurentPolynomial.C (symAdjoint F f g) * LaurentPolynomial.T (m - n) := by
    rw [LinearMap.comp_apply]
    change LaurentPolynomial.T (-(n : ℤ)) * _ = _
    rw [mul_comm (LaurentPolynomial.C g), laurentSymAdjointAlgHom_commute_T,
      laurentSymAdjointAlgHom_apply_C, ← mul_assoc, ← LaurentPolynomial.T_add,
      mul_comm (LaurentPolynomial.T _), add_comm, ← sub_eq_add_neg]
  have hcoeff_gt (m : ℕ) (hm : N < m) :
      PowerSeries.coeff m (truncPsumTerm F N c s) = 0 := by
    rw [truncPsumTerm, map_sum]
    exact Finset.sum_eq_zero fun n hn ↦ by
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr (by omega)]
  have hpow_deg : ∀ d m : ℕ, d * N < m →
      PowerSeries.coeff m (truncPsumTerm F N c s ^ d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm
      rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
    | succ d ih =>
      intro m hm
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hp_eq : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 ≤ N
      · rw [ih p.1 (by nlinarith), zero_mul]
      · rw [hcoeff_gt p.2 (not_le.mp hp2), mul_zero]
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum, psumStepOp_eq_sum]
    simp only [LinearMap.sum_apply]
    have hstep (m n : ℕ) :
        (Algebra.lmul F (LaurentPolynomial (SymmetricFunction F))
              (LaurentPolynomial.T (-(n : ℤ))) ∘ₗ
            laurentSymAdjointAlgHom F (PowerSeries.coeff n (truncPsumTerm F N c s)))
          (LaurentPolynomial.C
              (symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
            LaurentPolynomial.T (-(m : ℤ))) =
          LaurentPolynomial.C
            (symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k) *
              PowerSeries.coeff n (truncPsumTerm F N c s)) G) *
            LaurentPolynomial.T (-((m + n : ℕ) : ℤ)) := by
      rw [hterm_C, ← LinearMap.comp_apply, ← symAdjoint_mul,
        show (-(m : ℤ)) - n = -((m + n : ℕ) : ℤ) by push_cast; ring]
    rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hstep m n]
    rw [sum_range_sum_Icc_eq_sum_range_antidiagonal N k
      (fun a b ↦ LaurentPolynomial.C
        (symAdjoint F (PowerSeries.coeff a (truncPsumTerm F N c s ^ k) *
          PowerSeries.coeff b (truncPsumTerm F N c s)) G) *
        LaurentPolynomial.T (-((a + b : ℕ) : ℤ)))
      (fun a ↦ by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_truncPsumTerm,
          mul_zero, map_zero, LinearMap.zero_apply, map_zero, zero_mul])
      (fun a b hb ↦ by
        rw [hcoeff_gt b hb, mul_zero, map_zero, LinearMap.zero_apply, map_zero, zero_mul])
      (fun a b ha ↦ by
        rw [hpow_deg k a ha, zero_mul, map_zero, LinearMap.zero_apply, map_zero, zero_mul])]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ]
    exact sum_antidiag_C_symAdjoint_mul_T F (truncPsumTerm F N c s ^ k)
      (truncPsumTerm F N c s) G r

omit [CharZero F] in
private theorem coeff_truncPsumTerm_pow_component_eq_zero (N k m d : ℕ) (c : ℕ → F) (s : F)
    (hdm : d ≠ m) :
    PowerSeries.coeff m (truncPsumTerm F N c s ^ k) d = 0 := by
  induction k generalizing m d with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hm0
    · subst hm0; exact DirectSum.of_eq_of_ne _ _ _ hdm
    · simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, DirectSum.sum_apply, Finset.sum_eq_zero]
    intro p hp
    have hp_eq : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcoeff1 : PowerSeries.coeff p.1 (truncPsumTerm F N c s ^ k) =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule F i) p.1
          (PowerSeries.coeff p.1 (truncPsumTerm F N c s ^ k) p.1) :=
      DirectSum.ext fun i ↦ by
        by_cases hip : i = p.1
        · subst hip; simp
        · rw [DirectSum.of_eq_of_ne _ _ _ hip, ih p.1 i hip]
    have hcoeff2 : PowerSeries.coeff p.2 (truncPsumTerm F N c s) =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule F i) p.2
          (PowerSeries.coeff p.2 (truncPsumTerm F N c s) p.2) :=
      DirectSum.ext fun i ↦ by
        by_cases hip : i = p.2
        · subst hip; simp
        · rw [DirectSum.of_eq_of_ne _ _ _ hip, truncPsumTerm, map_sum, DirectSum.sum_apply]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [PowerSeries.coeff_monomial]
          by_cases hnp : p.2 = n
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnp h, DirectSum.smul_apply,
              DirectSum.of_eq_of_ne _ _ _ (hnp ▸ hip), smul_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnp]; rfl
    rw [hcoeff1, hcoeff2, DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]

private theorem expPsumAdjointEndo_apply_C (N : ℕ) (c : ℕ → F) (s : F)
    (G : SymmetricFunction F) (hGN : symDegBound G ≤ N) :
    expPsumAdjointEndo F N c s (LaurentPolynomial.C G) =
      ∑ m ∈ Finset.range (N + 1),
        LaurentPolynomial.C
          (symAdjoint F (PowerSeries.coeff m (PowerSeries.subst (truncPsumTerm F N c s)
            (PowerSeries.exp F))) G) *
          LaurentPolynomial.T (-(m : ℤ)) := by
  have hexp_def : expPsumAdjointEndo F N c s = ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : F)⁻¹) • (psumStepOp F N c s) ^ k := rfl
  rw [hexp_def, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, pow_psumStepOp_apply_C, Finset.smul_sum]
  have hterm_vanish : ∀ k m : ℕ, N < m →
      symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G = 0 := by
    intro k m hm
    have hcomp : PowerSeries.coeff m (truncPsumTerm F N c s ^ k) =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule F i) m
          (PowerSeries.coeff m (truncPsumTerm F N c s ^ k) m) :=
      DirectSum.ext fun d ↦ by
        by_cases hdm : d = m
        · subst hdm; simp
        · rw [DirectSum.of_eq_of_ne _ _ _ hdm,
            coeff_truncPsumTerm_pow_component_eq_zero F N k m d c s hdm]
    rw [hcomp, symAdjoint_of_eq_zero_of_degBound_lt G (lt_of_le_of_lt hGN hm)]
  have hsum_k : ∀ k ∈ Finset.range (N + 1),
      (∑ m ∈ Finset.range (k * N + 1), ((k.factorial : F)⁻¹) •
          (LaurentPolynomial.C
            (symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
            LaurentPolynomial.T (-(m : ℤ)))) =
      ∑ m ∈ Finset.range (N + 1),
        LaurentPolynomial.C
          (symAdjoint F
            (((k.factorial : F)⁻¹) • PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
          LaurentPolynomial.T (-(m : ℤ)) := by
    intro k _
    have hinner (m : ℕ) :
        ((k.factorial : F)⁻¹) •
          (LaurentPolynomial.C
            (symAdjoint F (PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
            LaurentPolynomial.T (-(m : ℤ))) =
          LaurentPolynomial.C
            (symAdjoint F
              (((k.factorial : F)⁻¹) • PowerSeries.coeff m (truncPsumTerm F N c s ^ k)) G) *
            LaurentPolynomial.T (-(m : ℤ)) := by
      rw [← smul_mul_assoc, ← laurentC_smul, ← LinearMap.smul_apply, ← map_smul]
    rw [Finset.sum_congr rfl fun m _ ↦ hinner m]
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.zero_mul, Finset.range_one, Finset.sum_singleton]
      symm
      refine Finset.sum_eq_single 0 (fun m _ hm0 ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0)
      rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
        smul_zero, map_zero, LinearMap.zero_apply, map_zero, zero_mul]
    · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hk0)))) fun m _ hnm ↦ by
        rw [map_smul, LinearMap.smul_apply,
          hterm_vanish k m (by rw [Finset.mem_range] at hnm; omega),
          smul_zero, map_zero, zero_mul]).symm
  rw [Finset.sum_congr rfl hsum_k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [coeff_subst_exp_eq_sum_range_of_le F (constantCoeff_truncPsumTerm F N c s)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
    truncExpCoeffPowerSeries, map_sum, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_smul]

private theorem coeff_subst_truncPsumTerm_eq_logAlpha_of_le (N : ℕ) (c : ℕ → F) (s : F)
    (a : PowerSeries (SymmetricFunction F)) (ha0 : a.constantCoeff = 0)
    (hmatch : ∀ n ∈ Finset.Icc 1 N, PowerSeries.coeff n a = (c n * s ^ n) •
        DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn))
    {m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (PowerSeries.subst (truncPsumTerm F N c s) (PowerSeries.exp F)) =
      PowerSeries.coeff m (PowerSeries.subst a (PowerSeries.exp F)) := by
  rw [coeff_subst_exp_eq_sum_range_of_le F (constantCoeff_truncPsumTerm F N c s) hm,
    coeff_subst_exp_eq_sum_range_of_le F ha0 hm]
  simp only [truncExpCoeffPowerSeries, map_sum, PowerSeries.coeff_smul]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (_ • ·) ?_
  clear * - ha0 hmatch hm
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ih (by omega)]
    congr 1
    by_cases hp2_0 : p.2 = 0
    · rw [hp2_0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_truncPsumTerm, ha0]
    · have hp2_mem : p.2 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp2_0, by omega⟩
      rw [hmatch p.2 hp2_mem, truncPsumTerm, map_sum, Finset.sum_eq_single p.2
        (fun _ _ hnp ↦ by
          rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnp])
        (fun hmem ↦ absurd hp2_mem hmem)]
      simp

/-- Truncated exponential formula for `β_{-1/z}^⊥` on `G` with `symDegBound G ≤ N`
(`main.tex` L809). -/
theorem betaAdjointNegInvZ_eq_exp_psumAdjoint (N : ℕ) (G : SymmetricFunction F)
    (hGN : symDegBound G ≤ N) :
    betaAdjointNegInvZ F G =
      expPsumAdjointEndo F N (fun n ↦ -(n : F)⁻¹) 1 (LaurentPolynomial.C G) := by
  have hlog : ∀ m : ℕ, m ≤ N →
      PowerSeries.coeff m (PowerSeries.subst (truncPsumTerm F N (fun n ↦ -(n : F)⁻¹) 1)
        (PowerSeries.exp F)) = (-1 : F) ^ m • DirectSum.of _ m (stableEsymm F m) := by
    intro m hm
    let a := -logSigmaSeries F
    have ha0 : a.constantCoeff = 0 := by
      dsimp only [a]; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logSigmaSeries, neg_zero]
    have hmatch : ∀ n ∈ Finset.Icc 1 N, PowerSeries.coeff n a =
        ((-(n : F)⁻¹) * (1 : F) ^ n) •
          DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn) := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1) with
        ⟨k, rfl⟩
      dsimp only [a]
      rw [map_neg, coeff_logSigmaSeries_succ, dite_eq_right (by simp), one_pow, mul_one, neg_smul]
    rw [coeff_subst_truncPsumTerm_eq_logAlpha_of_le F N _ _ a ha0 hmatch hm]
    have hseriesNegE : PowerSeries.subst a (PowerSeries.exp F) =
        seriesNegE (AlgHom.id F (SymmetricFunction F)) :=
      (exp_subst_ode_unique ha0 (by
        dsimp only [a]; rw [map_neg, derivative_logSigmaSeries, mul_neg, ← neg_mul]
        exact derivative_seriesNegE_id F) (constantCoeff_seriesNegE _)).symm
    rw [hseriesNegE, coeff_seriesNegE, AlgHom.id_apply, Algebra.smul_def, map_pow, map_neg,
      map_one]
  rw [expPsumAdjointEndo_apply_C F N _ 1 G hGN, betaAdjointNegInvZ_def,
    betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_apply,
    sum_symAdjoint_of_eq_of_le G (stableEsymm F) (fun m x ↦ LaurentPolynomial.C x *
      (-LaurentPolynomial.T (-1)) ^ m) (fun _ ↦ by simp) hGN]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hlog m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), map_smul, LinearMap.smul_apply,
    laurentC_smul, smul_mul_assoc,
    ← neg_one_smul F (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)),
    smul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_smul_comm]

/-- Truncated exponential formula for `α_{-1/z}^⊥` on `G` with `symDegBound G ≤ N`
(`main.tex` L809). -/
theorem alphaAdjointNegInvZ_eq_exp_psumAdjoint (N : ℕ) (G : SymmetricFunction F)
    (hGN : symDegBound G ≤ N) :
    alphaAdjointNegInvZ F G =
      expPsumAdjointEndo F N (fun n ↦ (n : F)⁻¹) (-1) (LaurentPolynomial.C G) := by
  have hlog : ∀ m : ℕ, m ≤ N →
      PowerSeries.coeff m (PowerSeries.subst (truncPsumTerm F N (fun n ↦ (n : F)⁻¹) (-1))
        (PowerSeries.exp F)) = (-1 : F) ^ m • DirectSum.of _ m (stableHsymm F m) := by
    intro m hm
    let a := PowerSeries.rescale (-1 : SymmetricFunction F) (logSigmaSeries F)
    have ha0 : a.constantCoeff = 0 := by
      dsimp only [a]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        pow_zero, one_mul, coeff_logSigmaSeries_zero]
    have hmatch : ∀ n ∈ Finset.Icc 1 N, PowerSeries.coeff n a =
        (((n : F)⁻¹) * (-1 : F) ^ n) •
          DirectSum.of _ n (if hn : n = 0 then 0 else stablePsum F hn) := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1) with
        ⟨k, rfl⟩
      dsimp only [a]
      rw [PowerSeries.coeff_rescale, coeff_logSigmaSeries_succ, dite_eq_right (by simp),
        mul_smul_comm,
        show (-1 : SymmetricFunction F) ^ (k + 1) * DirectSum.of (fun i ↦
          stableSymmetricSubmodule F i) (k + 1) (stablePsum F (Nat.succ_ne_zero k)) =
          (-1 : F) ^ (k + 1) • DirectSum.of _ (k + 1) (stablePsum F (Nat.succ_ne_zero k)) by
            rw [Algebra.smul_def, map_pow, map_neg, map_one],
        smul_smul, mul_comm (((k + 1 : ℕ) : F)⁻¹)]
    rw [coeff_subst_truncPsumTerm_eq_logAlpha_of_le F N _ _ a ha0 hmatch hm]
    have hsubst_res : PowerSeries.subst a (PowerSeries.exp F) =
        PowerSeries.rescale (-1 : SymmetricFunction F)
          (PowerSeries.subst (logSigmaSeries F) (PowerSeries.exp F)) := by
      rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logSigmaSeries F))
        (PowerSeries.HasSubst.smul_X' (-1 : SymmetricFunction F))]
      congr 1; dsimp only [a]; rw [PowerSeries.rescale_eq_subst]
    rw [hsubst_res, ← sigmaSeries_eq_exp, PowerSeries.coeff_rescale, coeff_seriesH,
      AlgHom.id_apply, Algebra.smul_def, map_pow, map_neg, map_one]
  rw [expPsumAdjointEndo_apply_C F N _ (-1) G hGN, alphaAdjointNegInvZ_def,
    alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_apply,
    sum_symAdjoint_of_eq_of_le G (stableHsymm F) (fun m x ↦ LaurentPolynomial.C x *
      (-LaurentPolynomial.T (-1)) ^ m) (fun _ ↦ by simp) hGN]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hlog m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), map_smul, LinearMap.smul_apply,
    laurentC_smul, smul_mul_assoc,
    ← neg_one_smul F (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)),
    smul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_smul_comm]

/-- Exponential vertex-operator identity for `H(z)` on `G` with `symDegBound G ≤ N`
(`main.tex` L812). -/
theorem vertexOpQ_eq_exp (t : F) (N : ℕ) (G : SymmetricFunction F) (hGN : symDegBound G ≤ N) :
    vertexOpQ F t G =
      HahnSeries.ofPowerSeries ℤ (SymmetricFunction F)
          (PowerSeries.subst (logAlphaSeries F t) (PowerSeries.exp F)) *
        LaurentPolynomial.toLaurentSeries
          (expPsumAdjointEndo F N (fun n ↦ -(n : F)⁻¹) 1 (LaurentPolynomial.C G)) := by
  rw [vertexOpQ_def, alphaSeries_eq_exp_psum, betaAdjointNegInvZ_eq_exp_psumAdjoint F N G hGN]

/-- Exponential dual vertex-operator identity for `H̄(z)` on `G` with `symDegBound G ≤ N`
(`main.tex` L813). -/
theorem vertexOpB_eq_exp (t : F) (N : ℕ) (G : SymmetricFunction F) (hGN : symDegBound G ≤ N) :
    vertexOpB F t G =
      HahnSeries.ofPowerSeries ℤ (SymmetricFunction F)
          (PowerSeries.subst
            (-PowerSeries.rescale (-1 : SymmetricFunction F) (logAlphaSeries F t))
            (PowerSeries.exp F)) *
        LaurentPolynomial.toLaurentSeries
          (expPsumAdjointEndo F N (fun n ↦ (n : F)⁻¹) (-1) (LaurentPolynomial.C G)) := by
  rw [vertexOpB_def, betaSeries_eq_exp_psum, alphaAdjointNegInvZ_eq_exp_psumAdjoint F N G hGN]

end FieldCharZeroExpAdj

section DualJingOperator

/-- Substitution `z ↦ -z` on Laurent series over any commutative ring `R`, multiplying the
`k`-th coefficient by `(-1 : R) ^ k.natAbs`. -/
@[expose] noncomputable def laurentSeriesNegZ {R : Type*} [CommRing R] (f : LaurentSeries R) :
    LaurentSeries R where
  coeff k := (-1 : R) ^ k.natAbs * f.coeff k
  isPWO_support' := f.isPWO_support.mono fun k hk ↦ by
    rw [HahnSeries.mem_support]; intro h0
    rw [Function.mem_support, h0, mul_zero] at hk; exact hk rfl

@[simp, grind =] theorem coeff_laurentSeriesNegZ {R : Type*} [CommRing R] (f : LaurentSeries R)
    (k : ℤ) :
    (laurentSeriesNegZ f).coeff k = (-1 : R) ^ k.natAbs * f.coeff k := rfl

@[simp] theorem laurentSeriesNegZ_ofPowerSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    laurentSeriesNegZ (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale (-1 : R) f) := by
  ext k
  rw [coeff_laurentSeriesNegZ, coeff_ofPowerSeries_int, coeff_ofPowerSeries_int]
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [hk, Int.natAbs_natCast, Int.toNat_natCast, PowerSeries.coeff_rescale]
  · simp [hk]

@[simp] theorem laurentSeriesNegZ_single {R : Type*} [CommRing R] (k : ℤ) (r : R) :
    laurentSeriesNegZ (HahnSeries.single k r) =
      HahnSeries.single k ((-1 : R) ^ k.natAbs * r) := by
  ext j
  rw [coeff_laurentSeriesNegZ, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

theorem laurentSeriesNegZ_add {R : Type*} [CommRing R] (f g : LaurentSeries R) :
    laurentSeriesNegZ (f + g) = laurentSeriesNegZ f + laurentSeriesNegZ g := by
  ext k
  simp [coeff_laurentSeriesNegZ, HahnSeries.coeff_add, mul_add]

private theorem laurentSeriesNegZ_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentSeries R) :
    laurentSeriesNegZ (∑ i ∈ s, f i) = ∑ i ∈ s, laurentSeriesNegZ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext k; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentSeriesNegZ_add, ih]

theorem laurentSeriesNegZ_mul {R : Type*} [CommRing R] (f g : LaurentSeries R) :
    laurentSeriesNegZ (f * g) = laurentSeriesNegZ f * laurentSeriesNegZ g := by
  ext k
  have hneg_sq (n : ℕ) : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsupp_eq (h : LaurentSeries R) : (laurentSeriesNegZ h).support = h.support :=
    Set.ext fun j ↦ by
      simp only [HahnSeries.mem_support, coeff_laurentSeriesNegZ, ne_eq]
      refine ⟨fun hne h0 ↦ hne (by rw [h0, mul_zero]), fun hne h0 ↦ hne ?_⟩
      have h1 := congrArg ((-1 : R) ^ j.natAbs * ·) h0
      rwa [← mul_assoc, hneg_sq, one_mul, mul_zero] at h1
  have hant : Finset.antidiagonal f.isPWO_support g.isPWO_support k =
      Finset.antidiagonal (laurentSeriesNegZ f).isPWO_support
        (laurentSeriesNegZ g).isPWO_support k := by
    ext p
    simp only [Finset.mem_antidiagonal, hsupp_eq f, hsupp_eq g]
  rw [coeff_laurentSeriesNegZ, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum, hant]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp).2.2
  rw [coeff_laurentSeriesNegZ, coeff_laurentSeriesNegZ]
  have hpow_neg : ∀ z : ℤ, (-1 : R) ^ z.natAbs = ((z.negOnePow : ℤ) : R) := fun z ↦ by
    cases z <;> simp [Int.negOnePow_def]
  have hsign : (-1 : R) ^ k.natAbs = (-1 : R) ^ p.1.natAbs * (-1 : R) ^ p.2.natAbs := by
    rw [hpow_neg k, hpow_neg p.1, hpow_neg p.2, ← hp_eq, Int.negOnePow_add]; push_cast; rfl
  rw [hsign]
  ring

/-- Dual Jing vertex operator `H^*(z) G = β_{-z} · (α_{1/z}^⊥ G)` (`main.tex` L815). -/
noncomputable def jingDualVertexOp (F : Type*) [Field F] (t : F) (G : SymmetricFunction F) :
    LaurentSeries (SymmetricFunction F) :=
  (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F)
      (PowerSeries.rescale (-1 : SymmetricFunction F) (betaSeries F t))) *
    LaurentPolynomial.toLaurentSeries (alphaAdjointLaur F (LaurentPolynomial.T (-1)) G)

theorem jingDualVertexOp_def (F : Type*) [Field F] (t : F) (G : SymmetricFunction F) :
    jingDualVertexOp F t G =
      (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F)
          (PowerSeries.rescale (-1 : SymmetricFunction F) (betaSeries F t))) *
        LaurentPolynomial.toLaurentSeries
          (alphaAdjointLaur F (LaurentPolynomial.T (-1)) G) := (rfl)

/-- Dual Jing relation `H^*(z) = H̄(-z)` (`main.tex` L815). -/
theorem jingDualVertexOp_eq_laurentSeriesNegZ_vertexOpB (F : Type*) [Field F] (t : F)
    (G : SymmetricFunction F) :
    jingDualVertexOp F t G = laurentSeriesNegZ (vertexOpB F t G) := by
  rw [jingDualVertexOp_def, vertexOpB_def, laurentSeriesNegZ_mul, laurentSeriesNegZ_ofPowerSeries]
  congr 1
  rw [alphaAdjointNegInvZ_def, alphaAdjointLaur_eq_symAdjointHGen,
    alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_apply, symAdjointHGen_apply,
    map_sum, map_sum, laurentSeriesNegZ_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlhs : LaurentPolynomial.toLaurentSeries
      (LaurentPolynomial.C (symAdjoint F (DirectSum.of _ m (stableHsymm F m)) G) *
        LaurentPolynomial.T (-1) ^ m) =
      HahnSeries.single (-(m : ℤ))
        (symAdjoint F (DirectSum.of _ m (stableHsymm F m)) G) := by
    rw [LaurentPolynomial.T_pow, mul_neg_one, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single]
  have hrhs : laurentSeriesNegZ (LaurentPolynomial.toLaurentSeries
      (LaurentPolynomial.C (symAdjoint F (DirectSum.of _ m (stableHsymm F m)) G) *
        (-LaurentPolynomial.T (-1)) ^ m)) =
      HahnSeries.single (-(m : ℤ))
        ((-1 : SymmetricFunction F) ^ m *
          ((-1 : F) ^ m • symAdjoint F (DirectSum.of _ m (stableHsymm F m)) G)) := by
    rw [toLaurentSeries_C_mul_neg_T_neg_one_pow, laurentSeriesNegZ_single, Int.natAbs_neg,
      Int.natAbs_natCast]
  rw [hlhs, hrhs]
  congr 1
  rw [Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Homogeneous component relation `H^*_n = (-1)^n H̄_n` (`main.tex` L819). -/
theorem coeff_jingDualVertexOp_eq_neg_one_pow_tBernsteinB (F : Type*) [Field F]
    (t : F) (G : SymmetricFunction F) (n : ℤ) :
    (jingDualVertexOp F t G).coeff n = (-1 : F) ^ n.natAbs • tBernsteinB F t n G := by
  rw [jingDualVertexOp_eq_laurentSeriesNegZ_vertexOpB, coeff_laurentSeriesNegZ,
    coeff_vertexOpB_eq_tBernsteinB,
    show (-1 : SymmetricFunction F) ^ n.natAbs =
      algebraMap F (SymmetricFunction F) ((-1 : F) ^ n.natAbs) by simp,
    ← Algebra.smul_def]

end DualJingOperator

end ExponentialAdjoint

/-! ### 4. Section 4.2: Other vertex operators `β_z β_{-1/z}^⊥` and `α_z α_{-1/z}^⊥` -/

section OtherVertexOperators

section CommRingOtherVO
variable {R : Type*} [CommRing R]

variable (R) in
/-- Alternative raising-operator weight matching `β_z β_{-1/z}^⊥` and `α_z α_{-1/z}^⊥`:
`1` for `k = 0`, and `(-1)^k (1 - t)` for `k ≥ 1`. -/
def altRaiseWeight (t : R) (k : ℕ) : R :=
  if k = 0 then 1 else (-1 : R) ^ k * (1 - t)

theorem altRaiseWeight_def (t : R) (k : ℕ) :
    altRaiseWeight R t k = if k = 0 then 1 else (-1 : R) ^ k * (1 - t) := (rfl)

@[simp, grind =] theorem altRaiseWeight_zero (t : R) : altRaiseWeight R t 0 = 1 := by
  simp [altRaiseWeight_def]

@[simp, grind =] theorem altRaiseWeight_succ (t : R) (k : ℕ) :
    altRaiseWeight R t (k + 1) = (-1 : R) ^ (k + 1) * (1 - t) := by
  simp [altRaiseWeight_def]

variable (R) in
/-- Composition family generated by the alternative operator `β_z β_{-1/z}^⊥`
(`main.tex` L833). -/
noncomputable def altBComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  generalRaiseComp (bGen R t) (altRaiseWeight R t) v

theorem altBComp_def (t : R) (v : List ℤ) :
    altBComp R t v = generalRaiseComp (bGen R t) (altRaiseWeight R t) v := (rfl)

variable (R) in
/-- Composition family generated by the alternative operator `α_z α_{-1/z}^⊥`
(`main.tex` L835). -/
noncomputable def altQComp (t : R) (v : List ℤ) : SymmetricFunction R :=
  generalRaiseComp (qGen R t) (altRaiseWeight R t) v

theorem altQComp_def (t : R) (v : List ℤ) :
    altQComp R t v = generalRaiseComp (qGen R t) (altRaiseWeight R t) v := (rfl)

private theorem generalRaiseComp_nil_eq_one (gen : ℤ → SymmetricFunction R) (wt : ℕ → R) :
    generalRaiseComp gen wt [] = 1 := by
  rw [generalRaiseComp_def]
  have : IsEmpty (RaisePair ([] : List ℤ).length) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
  have : Unique (RaiseCfg ([] : List ℤ).length (raiseBound [])) := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]
  simp [Finset.prod_empty]

@[simp] theorem altBComp_nil (t : R) : altBComp R t [] = 1 :=
  generalRaiseComp_nil_eq_one _ _

@[simp] theorem altQComp_nil (t : R) : altQComp R t [] = 1 :=
  generalRaiseComp_nil_eq_one _ _

private theorem generalRaiseComp_eq_zero_of_sum_neg (gen : ℤ → SymmetricFunction R)
    (hneg : ∀ m : ℤ, m < 0 → gen m = 0) (wt : ℕ → R) {v : List ℤ} (hv : v.sum < 0) :
    generalRaiseComp gen wt v = 0 := by
  rw [generalRaiseComp_def, Finset.sum_eq_zero]
  intro f _
  have hfin : (∑ s : Fin v.length, v.get s) = v.sum := by
    clear f ‹_›
    induction v with
    | nil => simp
    | cons a l ih => simp [Fin.sum_univ_succ]
  have hsum : ∑ s : Fin v.length, raiseShift (fun s ↦ v.get s) f s < 0 := by
    have h1 (s : Fin v.length) : raiseShift (fun idx ↦ v.get idx) f s = v.get s +
        ((∑ p : RaisePair v.length, if p.1.1 = s then (f p : ℤ) else 0) -
          ∑ p : RaisePair v.length, if p.1.2 = s then (f p : ℤ) else 0) := by
      rw [raiseShift_def]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ s : Fin v.length, ∑ p : RaisePair v.length,
        (if p.1.1 = s then (f p : ℤ) else 0) = ∑ p : RaisePair v.length, (f p : ℤ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hs2 : ∑ s : Fin v.length, ∑ p : RaisePair v.length,
        (if p.1.2 = s then (f p : ℤ) else 0) = ∑ p : RaisePair v.length, (f p : ℤ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hs1, hs2, sub_self, add_zero, hfin]; exact hv
  have hex : ∃ s, raiseShift (fun s ↦ v.get s) f s < 0 := by
    by_contra h; push Not at h
    exact absurd (Finset.sum_nonneg fun s _ ↦ h s) (not_le_of_gt hsum)
  rcases hex with ⟨s, hs⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (hneg _ hs), smul_zero]

theorem altBComp_eq_zero_of_sum_neg (t : R) {v : List ℤ} (hv : v.sum < 0) :
    altBComp R t v = 0 :=
  generalRaiseComp_eq_zero_of_sum_neg (bGen R t) (fun _ h ↦ bGen_of_neg t h) _ hv

theorem altQComp_eq_zero_of_sum_neg (t : R) {v : List ℤ} (hv : v.sum < 0) :
    altQComp R t v = 0 :=
  generalRaiseComp_eq_zero_of_sum_neg (qGen R t) (fun _ h ↦ qGen_of_neg t h) _ hv

variable (R) in
/-- Homogeneous degree-`n` component `[z^n] β_z β_{-1/z}^⊥` (`main.tex` L832). -/
noncomputable def altBernsteinBB (t : R) (n : ℤ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap (bGen R t) (stableEsymm R) n

theorem altBernsteinBB_def (t : R) (n : ℤ) :
    altBernsteinBB R t n = alternatingVertexLinearMap (bGen R t) (stableEsymm R) n := (rfl)

variable (R) in
/-- Homogeneous degree-`n` component `[z^n] α_z α_{-1/z}^⊥` (`main.tex` L834). -/
noncomputable def altBernsteinAA (t : R) (n : ℤ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap (qGen R t) (stableHsymm R) n

theorem altBernsteinAA_def (t : R) (n : ℤ) :
    altBernsteinAA R t n = alternatingVertexLinearMap (qGen R t) (stableHsymm R) n := (rfl)

/-- Creation theorem for `β_z β_{-1/z}^⊥`: `[z^n] β_z β_{-1/z}^⊥` prepends `n` to `altBComp`
(`main.tex` L833). -/
theorem altBernsteinBB_altBComp (t : R) (n : ℤ) (v : List ℤ) :
    altBernsteinBB R t n (altBComp R t v) = altBComp R t (n :: v) := by
  rw [altBernsteinBB_def, altBComp_def, altBComp_def]
  refine alternatingVertexLinearMap_generalRaiseComp (bGen R t) (fun _ h ↦ bGen_of_neg t h)
    (fun a ↦ symDegBound_le_of_forall fun _ hd ↦ bGen_component_eq_zero t a (Or.inr (by omega)))
    (altRaiseWeight R t) (altRaiseWeight_zero t) (stableEsymm R)
    (symAdjointEGen R (-LaurentPolynomial.T (-1))) (symAdjointEGen_apply _)
    (fun m a ↦ by
      rw [symAdjoint_of_stableEsymm_bGen]
      rcases m with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, altRaiseWeight_succ]
        congr 1
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]) n v

/-- Creation theorem for `α_z α_{-1/z}^⊥`: `[z^n] α_z α_{-1/z}^⊥` prepends `n` to `altQComp`
(`main.tex` L835). -/
theorem altBernsteinAA_altQComp (t : R) (n : ℤ) (v : List ℤ) :
    altBernsteinAA R t n (altQComp R t v) = altQComp R t (n :: v) := by
  rw [altBernsteinAA_def, altQComp_def, altQComp_def]
  refine alternatingVertexLinearMap_generalRaiseComp (qGen R t) (fun _ h ↦ qGen_of_neg t h)
    (fun a ↦ symDegBound_le_of_forall fun _ hd ↦ qGen_component_eq_zero t a (Or.inr (by omega)))
    (altRaiseWeight R t) (altRaiseWeight_zero t) (stableHsymm R)
    (symAdjointHGen R (-LaurentPolynomial.T (-1))) (symAdjointHGen_apply _)
    (fun m a ↦ by
      rw [symAdjoint_of_stableHsymm_qGen]
      rcases m with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, altRaiseWeight_succ]
        congr 1
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]) n v

theorem altBernsteinBB_iter_one (t : R) (v : List ℤ) :
    v.foldr (fun m acc ↦ altBernsteinBB R t m acc) 1 = altBComp R t v := by
  induction v with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ih, altBernsteinBB_altBComp]

theorem altBernsteinAA_iter_one (t : R) (v : List ℤ) :
    v.foldr (fun m acc ↦ altBernsteinAA R t m acc) 1 = altQComp R t v := by
  induction v with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ih, altBernsteinAA_altQComp]

end CommRingOtherVO

section FieldOtherVO
variable (F : Type*) [Field F]

/-- Alternative vertex operator series `β_z β_{-1/z}^⊥` (`main.tex` L832). -/
noncomputable def vertexOpBB (t : F) (G : SymmetricFunction F) :
    LaurentSeries (SymmetricFunction F) :=
  (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (betaSeries F t)) *
    LaurentPolynomial.toLaurentSeries (betaAdjointNegInvZ F G)

theorem vertexOpBB_def (t : F) (G : SymmetricFunction F) :
    vertexOpBB F t G =
      (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (betaSeries F t)) *
        LaurentPolynomial.toLaurentSeries (betaAdjointNegInvZ F G) := (rfl)

/-- Alternative vertex operator series `α_z α_{-1/z}^⊥` (`main.tex` L834). -/
noncomputable def vertexOpAA (t : F) (G : SymmetricFunction F) :
    LaurentSeries (SymmetricFunction F) :=
  (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (alphaSeries F t)) *
    LaurentPolynomial.toLaurentSeries (alphaAdjointNegInvZ F G)

theorem vertexOpAA_def (t : F) (G : SymmetricFunction F) :
    vertexOpAA F t G =
      (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (alphaSeries F t)) *
        LaurentPolynomial.toLaurentSeries (alphaAdjointNegInvZ F G) := (rfl)

theorem coeff_vertexOpBB_eq_altBernsteinBB (t : F) (G : SymmetricFunction F) (n : ℤ) :
    (vertexOpBB F t G).coeff n = altBernsteinBB F t n G := by
  rw [vertexOpBB_def, betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen,
    symAdjointEGen_apply, map_sum]
  simp_rw [toLaurentSeries_C_mul_neg_T_neg_one_pow, Finset.mul_sum, HahnSeries.coeff_sum,
    HahnSeries.coeff_mul_single, sub_neg_eq_add, coeff_ofPowerSeries_int, altBernsteinBB_def,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, coeff_betaSeries]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), bGen_of_neg t (not_le.mp hni)]

theorem coeff_vertexOpAA_eq_altBernsteinAA (t : F) (G : SymmetricFunction F) (n : ℤ) :
    (vertexOpAA F t G).coeff n = altBernsteinAA F t n G := by
  rw [vertexOpAA_def, alphaAdjointNegInvZ_def, alphaAdjointLaur_eq_symAdjointHGen,
    symAdjointHGen_apply, map_sum]
  simp_rw [toLaurentSeries_C_mul_neg_T_neg_one_pow, Finset.mul_sum, HahnSeries.coeff_sum,
    HahnSeries.coeff_mul_single, sub_neg_eq_add, coeff_ofPowerSeries_int, altBernsteinAA_def,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, coeff_alphaSeries]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), qGen_of_neg t (not_le.mp hni)]

private theorem sum_le_raiseBound_exp (v : List ℤ) : v.sum ≤ (raiseBound v : ℤ) := by
  induction v with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, raiseBound_def, Nat.cast_sum,
      show (∑ s : Fin (a :: l).length, (((a :: l).get s).natAbs : ℤ)) =
        (a.natAbs : ℤ) + ∑ s : Fin l.length, ((l.get s).natAbs : ℤ) from
        Fin.sum_univ_succ (fun s : Fin (l.length + 1) ↦ (((a :: l).get s).natAbs : ℤ)),
      show (∑ s : Fin l.length, ((l.get s).natAbs : ℤ)) = (raiseBound l : ℤ) by
        rw [raiseBound_def, Nat.cast_sum]]
    linarith [Int.le_natAbs (a := a)]

/-- Section 4.2 creation formula `β_z β_{-1/z}^⊥ B̃_v = ∑_{n ∈ ℤ} B̃_{(n, v)} z^n`
(`main.tex` L833). -/
theorem vertexOpBB_altBComp (t : F) (v : List ℤ) :
    vertexOpBB F t (altBComp F t v) =
      HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ altBComp F t (n :: v))
        ⟨-(raiseBound v : ℤ), fun n hn ↦ by
          rw [Function.mem_support] at hn
          by_contra hlt; push Not at hlt
          exact hn (altBComp_eq_zero_of_sum_neg t (by
            rw [List.sum_cons]; linarith [sum_le_raiseBound_exp v]))⟩ :=
  HahnSeries.ext (funext fun n ↦
    (coeff_vertexOpBB_eq_altBernsteinBB F t (altBComp F t v) n).trans
      (altBernsteinBB_altBComp t n v))

/-- Section 4.2 creation formula `α_z α_{-1/z}^⊥ Q̃_v = ∑_{n ∈ ℤ} Q̃_{(n, v)} z^n`
(`main.tex` L835). -/
theorem vertexOpAA_altQComp (t : F) (v : List ℤ) :
    vertexOpAA F t (altQComp F t v) =
      HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ altQComp F t (n :: v))
        ⟨-(raiseBound v : ℤ), fun n hn ↦ by
          rw [Function.mem_support] at hn
          by_contra hlt; push Not at hlt
          exact hn (altQComp_eq_zero_of_sum_neg t (by
            rw [List.sum_cons]; linarith [sum_le_raiseBound_exp v]))⟩ :=
  HahnSeries.ext (funext fun n ↦
    (coeff_vertexOpAA_eq_altBernsteinAA F t (altQComp F t v) n).trans
      (altBernsteinAA_altQComp t n v))

end FieldOtherVO

end OtherVertexOperators

end Papers.arxiv_2511_01114
