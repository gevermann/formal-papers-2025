module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Projective
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2508_07373.ModuleSeries

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal Exponentials, Logarithms, Projective Determinants, and Block Matrices

Formalizes §2.1.2 and §2.2 of Gambheera–Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms: formal exponential and logarithm series over
not-necessarily-commutative $\mathbb{Q}$-algebras, $u$-adic homeomorphism and power series
exponentiation $P^a$, the Jacobi trace-determinant identity
$\det(\exp(M)) = \exp_R(\mathrm{tr}(M))$, Goldman's direct-summand characterizations of
projective trace and determinant, the Hattori–Stallings rank on short exact sequences, and
Silvester's block determinant formula.

## Main declarations

- `expPowerSeries`, `logPowerSeries`, `ZeroConstPowerSeries`, `OneAddPowerSeries`: formal
  exponential and logarithm series on $u A\llbracket u \rrbracket$ and
  $1 + u A\llbracket u \rrbracket$ over a $\mathbb{Q}$-algebra $A$, with commutative bridges
  `expPowerSeries_eq_subst_exp` and `logPowerSeries_eq_logOf`.
- `uAdicTopology`, `expLogEquiv`, `expLogHomeomorph`: $u$-adic topology on
  $A\llbracket u \rrbracket$ and mutual inverse homeomorphism between
  $u A\llbracket u \rrbracket$ and $1 + u A\llbracket u \rrbracket$.
- `algHom_expPowerSeries`, `algHom_logPowerSeries`, `expPowerSeries_add_of_commute`: functoriality
  under $\mathbb{Q}\llbracket u \rrbracket$-algebra morphisms and exponential addition formula for
  commuting series.
- `powerSeriesPow`, `powerSeriesPowUnit`: power series exponentiation $P^a = \exp_A(a \log_A(P))$
  and unit-valued lift in $(A\llbracket u \rrbracket)^\times$.
- `matrixPowerSeriesEquiv`, `expMatrixPowerSeries`, `det_expMatrixPowerSeries`,
  `det_expMatrixPowerSeries_fin`: matrix power series exponential and $\det(\exp(M)) =
  \exp_R(\mathrm{tr}(M))$.
- `projectiveTrace_eq_trace_of_equiv_prod`, `projectiveDet_eq_det_of_equiv_prod`,
  `projectiveTrace_and_det_prodMap`, `rankOneEndAlgEquiv`,
  `rankOneEndAlgEquiv_spec_and_invariants`: direct-summand, direct-sum, and rank-one
  characterizations of projective trace and determinant.
- `hsRank`, `hsRank_prod`, `hsRank_free`, `hsRank_baseChange`, `hsRank_eq_add_of_exact`:
  Hattori–Stallings rank and additivity on short exact sequences of finitely generated projective
  modules.
- `silvester_block_det`, `blockFlattenFinAlgEquiv`, `silvester_fin_block_det`: Silvester's block
  matrix determinant theorem.

## Source correspondence

- Proposition 2.4 -> `logPowerSeries_expPowerSeries`,
  `expPowerSeries_logPowerSeries`, `expLogEquiv`, `expLogHomeomorph`, `algHom_expPowerSeries`,
  `algHom_logPowerSeries`, `expPowerSeries_add_of_commute`.
- Equation (2.2) and Proposition 2.5 -> `powerSeriesPow`,
  `powerSeriesPow_add`, `map_powerSeriesPow`, `powerSeriesPow_natCast`, `powerSeriesPowUnit`,
  `powerSeriesPowUnit_intCast`.
- Theorem 2.6 -> `det_expMatrixPowerSeries`,
  `det_expMatrixPowerSeries_fin`.
- Equations (2.3)–(2.5)
  and Hattori–Stallings rank -> `projectiveTrace_eq_trace_of_equiv_prod`,
  `projectiveDet_eq_det_of_equiv_prod`, `projectiveTrace_and_det_prodMap`, `rankOneEndAlgEquiv`,
  `rankOneEndAlgEquiv_spec_and_invariants`, `hsRank`, `hsRank_eq_add_of_exact`.
- Theorem 2.7 -> `silvester_block_det`, `blockFlattenFinAlgEquiv`,
  `silvester_fin_block_det`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2508_07373
noncomputable section
open Finset Polynomial PowerSeries TensorProduct

private lemma coeff_pow_zero {A : Type*} [Semiring A] {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 0) : ∀ {n k : ℕ}, k < n → PowerSeries.coeff k (P ^ n) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]; refine sum_eq_zero fun ij hij ↦ ?_
    by_cases h2 : ij.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, mul_zero]
    · rw [coeff_pow_zero hP (by have := mem_antidiagonal.mp hij; omega), zero_mul]

private lemma coeff_pow_congr {A : Type*} [Semiring A] {P₁ P₂ : A⟦X⟧} {N : ℕ}
    (h : ∀ j < N, PowerSeries.coeff j P₁ = PowerSeries.coeff j P₂) :
    ∀ (n : ℕ) {k : ℕ}, k < N → PowerSeries.coeff k (P₁ ^ n) = PowerSeries.coeff k (P₂ ^ n)
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact sum_congr rfl fun ij hij ↦ by
      have := mem_antidiagonal.mp hij; rw [coeff_pow_congr h n (by omega), h ij.2 (by omega)]

/-- Formal exponential $\exp_A(P) = \sum_{n \ge 0} \frac{1}{n!} P^n$ over a $\mathbb{Q}$-algebra
$A$. -/
def expPowerSeries (A : Type*) [Ring A] [Algebra ℚ A] (P : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun k ↦
    ∑ n ∈ range (k + 1), algebraMap ℚ A (1 / (n.factorial : ℚ)) * PowerSeries.coeff k (P ^ n)

/-- Formal logarithm $\log_A(Q) = \sum_{n \ge 1} \frac{(-1)^{n-1}}{n} (Q - 1)^n$. -/
def logPowerSeries (A : Type*) [Ring A] [Algebra ℚ A] (Q : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else ∑ n ∈ Icc 1 k,
    algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * PowerSeries.coeff k ((Q - 1) ^ n)

/-- Subset $u A\llbracket u \rrbracket$ of power series with zero constant term. -/
abbrev ZeroConstPowerSeries (A : Type*) [Semiring A] : Type _ :=
  {P : A⟦X⟧ // PowerSeries.constantCoeff P = 0}

/-- Subset $1 + u A\llbracket u \rrbracket$ of power series with constant term $1$. -/
abbrev OneAddPowerSeries (A : Type*) [Semiring A] : Type _ :=
  {Q : A⟦X⟧ // PowerSeries.constantCoeff Q = 1}

/-- The $u$-adic topology on $A\llbracket u \rrbracket$. -/
@[reducible] def uAdicTopology (A : Type*) [Ring A] : TopologicalSpace A⟦X⟧ :=
  TopologicalSpace.induced (fun (P : A⟦X⟧) (k : ℕ) ↦ PowerSeries.coeff k P)
    (@Pi.topologicalSpace ℕ (fun _ ↦ A) fun _ ↦ ⊥)

/-- Neighborhoods in `uAdicTopology A` are cosets $P + u^N A\llbracket u \rrbracket$. -/
theorem mem_nhds_uAdicTopology_iff {A : Type*} [Ring A] (P : A⟦X⟧) (U : Set A⟦X⟧) :
    U ∈ @nhds A⟦X⟧ (uAdicTopology A) P ↔
      ∃ N : ℕ, ∀ Q : A⟦X⟧, (PowerSeries.X : A⟦X⟧) ^ N ∣ Q - P → Q ∈ U := by
  let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  simp_rw [PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]
  rw [uAdicTopology, nhds_induced, Filter.mem_comap]
  refine ⟨fun ⟨V, hV, hVU⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨(↑(range N) : Set ℕ).pi
    fun k ↦ {PowerSeries.coeff k P}, set_pi_mem_nhds (finite_toSet (range N))
    fun _ _ ↦ by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl,
    fun Q hQ ↦ hN Q fun k hk ↦ hQ k (mem_coe.mpr (mem_range.mpr hk))⟩⟩
  rw [nhds_pi, Filter.mem_pi] at hV; obtain ⟨I, hIfin, t, ht, hIt⟩ := hV
  let s : Finset ℕ := hIfin.toFinset
  refine ⟨s.sup id + 1, fun Q hQ ↦ hVU (hIt fun i hi ↦ ?_)⟩
  dsimp; rw [hQ i (Nat.lt_succ_of_le (le_sup (f := id) (hIfin.mem_toFinset.mpr hi)))]
  exact mem_of_mem_nhds (ht i)

section ExpLogCoeffs
variable {A : Type*} [Ring A] [Algebra ℚ A]

private def substQ (f : ℚ⟦X⟧) (P : A⟦X⟧) : A⟦X⟧ := PowerSeries.mk fun k ↦
  ∑ n ∈ range (k + 1), algebraMap ℚ A (PowerSeries.coeff n f) * PowerSeries.coeff k (P ^ n)

@[simp] theorem coeff_expPowerSeries (P : A⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (expPowerSeries A P) =
      ∑ n ∈ range (k + 1), algebraMap ℚ A (1 / (n.factorial : ℚ)) * PowerSeries.coeff k (P ^ n) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem coeff_logPowerSeries (Q : A⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (logPowerSeries A Q) = if k = 0 then 0 else ∑ n ∈ Icc 1 k,
      algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * PowerSeries.coeff k ((Q - 1) ^ n) :=
  PowerSeries.coeff_mk _ _

private lemma exp_eq_substQ (P : A⟦X⟧) : expPowerSeries A P = substQ (PowerSeries.exp ℚ) P := by
  ext k; simp [substQ, PowerSeries.coeff_exp]

private lemma log_eq_substQ (Q : A⟦X⟧) :
    logPowerSeries A Q = substQ (PowerSeries.log ℚ) (Q - 1) := by
  ext k; simp only [coeff_logPowerSeries, substQ, PowerSeries.coeff_mk]
  rw [show range (k + 1) = insert 0 (Icc 1 k) by
    ext n; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp)]
  simp only [PowerSeries.coeff_log, ↓reduceIte, map_zero, zero_mul, zero_add]; split_ifs with hk
  · subst hk; simp
  · refine sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := mem_Icc.mp hn; omega
    have hsign : (-1 : ℚ) ^ (n - 1) = (-1 : ℚ) ^ (n + 1) := by
      rw [show n + 1 = n - 1 + 2 by omega, pow_add]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hsign]; simp

@[simp] theorem constantCoeff_expPowerSeries (P : A⟦X⟧) :
    PowerSeries.constantCoeff (expPowerSeries A P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expPowerSeries]; simp

@[simp] theorem constantCoeff_logPowerSeries (Q : A⟦X⟧) :
    PowerSeries.constantCoeff (logPowerSeries A Q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logPowerSeries]; simp
end ExpLogCoeffs

@[simp] theorem expPowerSeries_zero (A : Type*) [Ring A] [Algebra ℚ A] :
    expPowerSeries A 0 = 1 := by
  ext k; rw [coeff_expPowerSeries, PowerSeries.coeff_one]; split_ifs with hk; · subst hk; simp
  exact sum_eq_zero fun n _ ↦ by
    rcases eq_or_ne n 0 with rfl | hn <;> [simp [PowerSeries.coeff_one, hk]; simp [zero_pow hn]]

@[simp] theorem logPowerSeries_one (A : Type*) [Ring A] [Algebra ℚ A] :
    logPowerSeries A 1 = 0 := by
  ext k; rw [coeff_logPowerSeries, map_zero]; split_ifs with hk; · rfl
  exact sum_eq_zero fun n hn ↦ by
    rw [sub_self, zero_pow (by have := mem_Icc.mp hn; omega), map_zero, mul_zero]

section NonCommExpLog
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

private def evalPolyHom (P : A⟦X⟧) : ℚ[X] →+* A⟦X⟧ :=
  Polynomial.eval₂RingHom' (PowerSeries.C.comp (algebraMap ℚ A)) P fun _ ↦ by
    ext; simp [Algebra.commutes]

private lemma coeff_eval_trunc (f : ℚ⟦X⟧) {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 0)
    {N m : ℕ} (hm : m < N) :
    PowerSeries.coeff m (evalPolyHom P (trunc N f)) = PowerSeries.coeff m (substQ f P) := by
  change PowerSeries.coeff m ((trunc N f).eval₂ _ P) = _
  rw [eval₂_trunc_eq_sum_range, map_sum, substQ, PowerSeries.coeff_mk]
  simp_rw [RingHom.comp_apply, PowerSeries.coeff_C_mul]
  exact (sum_subset (range_mono (by omega)) fun n _ hn ↦ by
    rw [coeff_pow_zero hP (by simp at hn; omega), mul_zero]).symm

private lemma coeff_trunc_comp {f g : ℚ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) {N k : ℕ}
    (hN : k < N) : ((trunc N f).comp (trunc N g)).coeff k = PowerSeries.coeff k (f.subst g) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hpow (n : ℕ) : ((trunc N g) ^ n).coeff k = PowerSeries.coeff k (g ^ n) := by
    calc ((trunc N g) ^ n).coeff k = PowerSeries.coeff k ((trunc N g : ℚ⟦X⟧) ^ n) := by
          rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
      _ = (trunc N ((trunc N g : ℚ⟦X⟧) ^ n)).coeff k := by simp only [coeff_trunc, hN, ↓reduceIte]
      _ = PowerSeries.coeff k (g ^ n) := by
            simp only [trunc_trunc_pow, coeff_trunc, hN, ↓reduceIte]
  rw [Polynomial.comp, eval₂_trunc_eq_sum_range, finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, hpow]
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := range N)]
  · exact sum_congr rfl fun _ _ ↦ (smul_eq_mul _ _).symm
  · intro n hn; rw [mem_coe, mem_range]; by_contra hle; exact Function.mem_support.mp hn
      (by rw [coeff_pow_zero hg (by omega), smul_zero])

private lemma substQ_subst (f : ℚ⟦X⟧) {g : ℚ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 0) : substQ f (substQ g P) = substQ (f.subst g) P := by
  ext k; set N := k + 1
  let p := (trunc N f).comp (trunc N g) - trunc N (f.subst g)
  have hzero : PowerSeries.coeff k (evalPolyHom P p) = 0 := by
    change PowerSeries.coeff k (p.eval₂ (PowerSeries.C.comp (algebraMap ℚ A)) P) = 0
    rw [Polynomial.eval₂_eq_sum_range, map_sum]; refine sum_eq_zero fun n _ ↦ ?_
    rw [RingHom.comp_apply, PowerSeries.coeff_C_mul]
    by_cases hnk : n < k + 1
    · rw [show p.coeff n = 0 by rw [Polynomial.coeff_sub, coeff_trunc_comp hg hnk, coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ absurd hnk h, sub_self], map_zero, zero_mul]
    · rw [coeff_pow_zero hP (by omega), mul_zero]
  have hcomp (q r : ℚ[X]) : evalPolyHom P (q.comp r) = evalPolyHom (evalPolyHom P r) q := by
    induction q using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [Polynomial.add_comp, map_add, h₁, h₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow]
      have hC (S : A⟦X⟧) : evalPolyHom S (Polynomial.C c) = PowerSeries.C (algebraMap ℚ A c) :=
        Polynomial.eval₂_C _ _
      have hX (S : A⟦X⟧) : evalPolyHom S Polynomial.X = S := Polynomial.eval₂_X _ _
      rw [hC, hC, hX]
  rw [show p = _ - _ from rfl, map_sub, hcomp, map_sub, sub_eq_zero,
    coeff_eval_trunc (f.subst g) hP (Nat.lt_succ_self k)] at hzero
  have hg0 : PowerSeries.constantCoeff (evalPolyHom P (trunc N g)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_eval_trunc g hP (Nat.zero_lt_succ k), substQ, PowerSeries.coeff_mk]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  rw [← hzero, coeff_eval_trunc f hg0 (Nat.lt_succ_self k)]
  refine (PowerSeries.coeff_mk k _).trans (Eq.trans ?_ (PowerSeries.coeff_mk k _).symm)
  exact sum_congr rfl fun n _ ↦ by
    rw [coeff_pow_congr (fun j hj ↦ coeff_eval_trunc g hP hj) n (Nat.lt_succ_self k)]

private lemma substQ_X {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 0) :
    substQ (PowerSeries.X : ℚ⟦X⟧) P = P := by
  ext (_ | k); · simp [substQ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hP]
  simp only [substQ, PowerSeries.coeff_mk]
  rw [sum_eq_single 1 (fun n _ hn ↦ by simp [PowerSeries.coeff_X, hn]) (by simp)]; simp

private lemma substQ_sub_one (f : ℚ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) (P : A⟦X⟧) :
    substQ f P - 1 = substQ (f - 1) P := by
  ext (_ | k); · simp [substQ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  simp only [map_sub, substQ, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero,
    ↓reduceIte, sub_zero]
  rw [show range (k + 2) = insert 0 (Icc 1 (k + 1)) by
    ext n; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp),
    sum_insert (by simp)]
  simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
  exact sum_congr rfl fun n hn ↦ by simp [show n ≠ 0 by have := mem_Icc.mp hn; omega]

/-- For any power series $P \in u A\llbracket u \rrbracket$ over a $\mathbb{Q}$-algebra $A$,
$\log_A(\exp_A(P)) = P$. -/
theorem logPowerSeries_expPowerSeries {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 0) :
    logPowerSeries A (expPowerSeries A P) = P := by
  rw [log_eq_substQ, exp_eq_substQ, substQ_sub_one _ PowerSeries.constantCoeff_exp,
    substQ_subst _ (by simp) hP, PowerSeries.subst_log_exp_sub_one, substQ_X hP]

/-- For any power series $Q \in 1 + u A\llbracket u \rrbracket$ over a $\mathbb{Q}$-algebra $A$,
$\exp_A(\log_A(Q)) = Q$. -/
theorem expPowerSeries_logPowerSeries {Q : A⟦X⟧} (hQ : PowerSeries.constantCoeff Q = 1) :
    expPowerSeries A (logPowerSeries A Q) = Q := by
  have hQ0 : PowerSeries.constantCoeff (Q - 1) = 0 := by simp [hQ]
  have h1X : substQ (1 + PowerSeries.X : ℚ⟦X⟧) (Q - 1) = Q := by
    have := substQ_sub_one (1 + PowerSeries.X) (by simp) (Q - 1)
    rwa [add_sub_cancel_left, substQ_X hQ0, sub_eq_iff_eq_add, sub_add_cancel] at this
  rw [exp_eq_substQ, log_eq_substQ, substQ_subst _ PowerSeries.constantCoeff_log hQ0,
    PowerSeries.subst_exp_log, h1X]

private lemma map_X_algHom (φ : A⟦X⟧ →ₐ[ℚ⟦X⟧] B⟦X⟧) : φ PowerSeries.X = PowerSeries.X := by
  rw [← PowerSeries.map_X (algebraMap ℚ A), ← PowerSeries.map_X (algebraMap ℚ B)]
  exact φ.commutes PowerSeries.X

private lemma algHom_substQ (φ : A⟦X⟧ →ₐ[ℚ⟦X⟧] B⟦X⟧) (f : ℚ⟦X⟧) {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 0) : φ (substQ f P) = substQ f (φ P) := by
  have hC (q : ℚ) : φ (PowerSeries.C (algebraMap ℚ A q)) = PowerSeries.C (algebraMap ℚ B q) := by
    rw [← PowerSeries.map_C (algebraMap ℚ A) q, ← PowerSeries.map_C (algebraMap ℚ B) q]
    exact φ.commutes (PowerSeries.C q)
  ext k
  let S := ∑ n ∈ range (k + 1), PowerSeries.C (algebraMap ℚ A (PowerSeries.coeff n f)) * P ^ n
  obtain ⟨R, hR⟩ : (PowerSeries.X : A⟦X⟧) ^ (k + 1) ∣ substQ f P - S :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
      rw [map_sub, substQ, PowerSeries.coeff_mk, sub_eq_zero]
      simp only [S, map_sum, PowerSeries.coeff_C_mul]
      exact sum_subset (range_mono (by omega)) fun n _ hn ↦ by
        rw [coeff_pow_zero hP (by simp at hn; omega), mul_zero]
  rw [eq_add_of_sub_eq' hR, map_add, map_mul, map_pow, map_X_algHom φ, map_add,
    PowerSeries.X_pow_dvd_iff.mp ⟨φ R, rfl⟩ k (Nat.lt_succ_self k), add_zero]
  simp only [S, substQ, PowerSeries.coeff_mk, map_sum, map_mul, map_pow, hC,
    PowerSeries.coeff_C_mul]

/-- Every $\mathbb{Q}\llbracket u \rrbracket$-algebra morphism preserves zero constant term. -/
theorem constantCoeff_algHom_eq_zero (φ : A⟦X⟧ →ₐ[ℚ⟦X⟧] B⟦X⟧) {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 0) : PowerSeries.constantCoeff (φ P) = 0 := by
  obtain ⟨H, hH⟩ := PowerSeries.X_dvd_iff.mpr hP
  rw [hH, map_mul, map_X_algHom φ, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- Every $\mathbb{Q}\llbracket u \rrbracket$-algebra morphism commutes with $\exp$ on
$u A\llbracket u \rrbracket$. -/
theorem algHom_expPowerSeries (φ : A⟦X⟧ →ₐ[ℚ⟦X⟧] B⟦X⟧) {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 0) : φ (expPowerSeries A P) = expPowerSeries B (φ P) := by
  rw [exp_eq_substQ, exp_eq_substQ, algHom_substQ φ _ hP]

/-- Every $\mathbb{Q}\llbracket u \rrbracket$-algebra morphism commutes with $\log$ on
$1 + u A\llbracket u \rrbracket$. -/
theorem algHom_logPowerSeries (φ : A⟦X⟧ →ₐ[ℚ⟦X⟧] B⟦X⟧) {Q : A⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = 1) : φ (logPowerSeries A Q) = logPowerSeries B (φ Q) := by
  rw [log_eq_substQ, log_eq_substQ, algHom_substQ φ _ (by simp [hQ]), map_sub, map_one]

/-- If $P_1, P_2 \in u A\llbracket u \rrbracket$ commute over a $\mathbb{Q}$-algebra $A$, then
$\exp_A(P_1 + P_2) = \exp_A(P_1) \cdot \exp_A(P_2)$. -/
theorem expPowerSeries_add_of_commute {P₁ P₂ : A⟦X⟧} (h₁ : PowerSeries.constantCoeff P₁ = 0)
    (h₂ : PowerSeries.constantCoeff P₂ = 0) (hcomm : Commute P₁ P₂) :
    expPowerSeries A (P₁ + P₂) = expPowerSeries A P₁ * expPowerSeries A P₂ := by
  ext k; rw [coeff_expPowerSeries, PowerSeries.coeff_mul]
  let c : ℕ → A := fun m ↦ algebraMap ℚ A (1 / (m.factorial : ℚ))
  have hrat {n i j : ℕ} (hij : i + j = n) : c n * (n.choose i : A) = c i * c j := by
    subst hij; simp only [c, ← map_natCast (algebraMap ℚ A), ← map_mul]; congr 1
    have hfac : ((i + j).choose j : ℚ) * i.factorial * j.factorial = (i + j).factorial := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
    rw [← Nat.choose_symm_add] at hfac
    have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hn : ((i + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (i + j).factorial_ne_zero
    rw [one_div_mul_one_div, div_mul_eq_mul_div, one_mul, div_eq_div_iff hn (mul_ne_zero hi hj)]
    linarith
  have hext : ∀ ab ∈ antidiagonal k,
      PowerSeries.coeff ab.1 (expPowerSeries A P₁) *
          PowerSeries.coeff ab.2 (expPowerSeries A P₂) =
        ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
          c i * c j * (PowerSeries.coeff ab.1 (P₁ ^ i) * PowerSeries.coeff ab.2 (P₂ ^ j)) := by
    intro ab hab; have := mem_antidiagonal.mp hab
    have hsub1 : (∑ i ∈ range (ab.1 + 1), c i * PowerSeries.coeff ab.1 (P₁ ^ i)) =
        ∑ i ∈ range (k + 1), c i * PowerSeries.coeff ab.1 (P₁ ^ i) :=
      sum_subset (range_mono (by omega)) fun i _ hi ↦ by
        rw [coeff_pow_zero h₁ (by simp at hi; omega), mul_zero]
    have hsub2 : (∑ j ∈ range (ab.2 + 1), c j * PowerSeries.coeff ab.2 (P₂ ^ j)) =
        ∑ j ∈ range (k + 1), c j * PowerSeries.coeff ab.2 (P₂ ^ j) :=
      sum_subset (range_mono (by omega)) fun j _ hj ↦ by
        rw [coeff_pow_zero h₂ (by simp at hj; omega), mul_zero]
    rw [coeff_expPowerSeries, coeff_expPowerSeries]
    change (∑ i ∈ _, c i * _) * (∑ j ∈ _, c j * _) = _; rw [hsub1, hsub2, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    have hcj : PowerSeries.coeff ab.1 (P₁ ^ i) * c j = c j * PowerSeries.coeff ab.1 (P₁ ^ i) :=
      (Algebra.commutes (1 / (j.factorial : ℚ)) (PowerSeries.coeff ab.1 (P₁ ^ i))).symm
    calc (c i * PowerSeries.coeff ab.1 (P₁ ^ i)) * (c j * PowerSeries.coeff ab.2 (P₂ ^ j))
      _ = c i * (PowerSeries.coeff ab.1 (P₁ ^ i) * c j) * PowerSeries.coeff ab.2 (P₂ ^ j) := by
          simp only [mul_assoc]
      _ = c i * c j * (PowerSeries.coeff ab.1 (P₁ ^ i) * PowerSeries.coeff ab.2 (P₂ ^ j)) := by
          rw [hcj]; simp only [mul_assoc]
  symm; calc (∑ ab ∈ antidiagonal k,
        PowerSeries.coeff ab.1 (expPowerSeries A P₁) *
          PowerSeries.coeff ab.2 (expPowerSeries A P₂))
    _ = ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
          c i * c j * PowerSeries.coeff k (P₁ ^ i * P₂ ^ j) := by
        rw [sum_congr rfl hext, sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [← mul_sum, ← PowerSeries.coeff_mul]
    _ = ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
          c i * c j * PowerSeries.coeff k (P₁ ^ i * P₂ ^ j) :=
        (sum_congr rfl fun i _ ↦ sum_subset (range_mono (Nat.sub_le _ _)) fun j hj hnot ↦ by
          have hgt : k < i + j := by simp only [mem_range] at hj hnot; omega
          rw [PowerSeries.coeff_mul, sum_eq_zero fun ab hab ↦ ?_, mul_zero]
          by_cases ha : ab.1 < i
          · rw [coeff_pow_zero h₁ ha, zero_mul]
          · rw [coeff_pow_zero h₂ (by have := mem_antidiagonal.mp hab; omega), mul_zero]).symm
    _ = ∑ n ∈ range (k + 1), c n * PowerSeries.coeff k ((P₁ + P₂) ^ n) := by
        rw [← Finset.Nat.sum_range_sum_antidiagonal
          (fun i j ↦ c i * c j * PowerSeries.coeff k (P₁ ^ i * P₂ ^ j)) (k + 1)]
        refine sum_congr rfl fun n _ ↦ ?_; symm; rw [hcomm.add_pow' n, map_sum, mul_sum]
        exact sum_congr rfl fun ij hij ↦ by
          rw [map_nsmul, ← Nat.cast_smul_eq_nsmul A, smul_eq_mul, ← mul_assoc,
            hrat (mem_antidiagonal.mp hij)]
end NonCommExpLog

/-- Mutual inverse bijection between $u A\llbracket u \rrbracket$ and
$1 + u A\llbracket u \rrbracket$. -/
@[expose] def expLogEquiv (A : Type*) [Ring A] [Algebra ℚ A] :
    ZeroConstPowerSeries A ≃ OneAddPowerSeries A :=
  ⟨fun P ↦ ⟨expPowerSeries A P.1, constantCoeff_expPowerSeries P.1⟩,
   fun Q ↦ ⟨logPowerSeries A Q.1, constantCoeff_logPowerSeries Q.1⟩,
   fun P ↦ Subtype.ext (logPowerSeries_expPowerSeries P.2),
   fun Q ↦ Subtype.ext (expPowerSeries_logPowerSeries Q.2)⟩

private lemma continuous_of_local {A : Type*} [Ring A] (g : A⟦X⟧ → A⟦X⟧)
    (hg : ∀ k P Q, (∀ j < k + 1, PowerSeries.coeff j Q = PowerSeries.coeff j P) →
      PowerSeries.coeff k (g Q) = PowerSeries.coeff k (g P)) :
    @Continuous A⟦X⟧ A⟦X⟧ (uAdicTopology A) (uAdicTopology A) g := by
  let _ : TopologicalSpace A := ⊥; have hd : DiscreteTopology A := ⟨rfl⟩
  let _ : TopologicalSpace A⟦X⟧ := uAdicTopology A
  rw [continuous_induced_rng]
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun P ↦ ?_
  rw [ContinuousAt, @nhds_discrete A _ hd, Filter.tendsto_pure, Filter.Eventually,
    mem_nhds_uAdicTopology_iff]
  exact ⟨k + 1, fun Q hQP ↦ hg k P Q fun j hj ↦ sub_eq_zero.mp
    ((map_sub (PowerSeries.coeff j) Q P).symm.trans (PowerSeries.X_pow_dvd_iff.mp hQP j hj))⟩

/-- Mutual inverse homeomorphism between $u A\llbracket u \rrbracket$ and
$1 + u A\llbracket u \rrbracket$ induced by $\exp_A$ and $\log_A$ with respect to the $u$-adic
topology. -/
def expLogHomeomorph (A : Type*) [Ring A] [Algebra ℚ A] :
    @Homeomorph (ZeroConstPowerSeries A) (OneAddPowerSeries A)
      (@instTopologicalSpaceSubtype A⟦X⟧ _ (uAdicTopology A))
      (@instTopologicalSpaceSubtype A⟦X⟧ _ (uAdicTopology A)) :=
  let _ : TopologicalSpace A⟦X⟧ := uAdicTopology A
  { toEquiv := expLogEquiv A
    continuous_toFun := Continuous.subtype_mk
      ((continuous_of_local (expPowerSeries A) fun k P Q h ↦ by
        simp only [coeff_expPowerSeries]; exact sum_congr rfl fun n _ ↦ by
          rw [coeff_pow_congr h n (Nat.lt_succ_self k)]).comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      ((continuous_of_local (logPowerSeries A) fun k P Q h ↦ by
        simp only [coeff_logPowerSeries]; split_ifs; · rfl
        refine sum_congr rfl fun n _ ↦ ?_
        have h1 : ∀ j < k + 1, PowerSeries.coeff j (Q - 1) = PowerSeries.coeff j (P - 1) :=
          fun j hj ↦ by rw [map_sub, map_sub, h j hj]
        rw [coeff_pow_congr h1 n (Nat.lt_succ_self k)]).comp continuous_subtype_val) _ }

/-- Formal power series exponentiation $P^a = \exp_A(a \cdot \log_A(P))$ over a
$\mathbb{Q}$-algebra $A$. -/
@[expose] def powerSeriesPow {A : Type*} [Ring A] [Algebra ℚ A] (P : A⟦X⟧) (a : A) : A⟦X⟧ :=
  expPowerSeries A (PowerSeries.C a * logPowerSeries A P)

/-- Unfolding equation for `powerSeriesPow`. -/
theorem powerSeriesPow_def {A : Type*} [Ring A] [Algebra ℚ A] (P : A⟦X⟧) (a : A) :
    powerSeriesPow P a = expPowerSeries A (PowerSeries.C a * logPowerSeries A P) := rfl

@[simp] theorem constantCoeff_powerSeriesPow {A : Type*} [Ring A] [Algebra ℚ A] (P : A⟦X⟧)
    (a : A) : PowerSeries.constantCoeff (powerSeriesPow P a) = 1 := constantCoeff_expPowerSeries _

@[simp] theorem powerSeriesPow_zero {A : Type*} [Ring A] [Algebra ℚ A] (P : A⟦X⟧) :
    powerSeriesPow P 0 = 1 := by simp [powerSeriesPow]

/-- Raising $P \in 1 + u A\llbracket u \rrbracket$ to the exponent $1 \in A$ recovers $P$. -/
theorem powerSeriesPow_one {A : Type*} [Ring A] [Algebra ℚ A] {P : A⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 1) : powerSeriesPow P 1 = P := by
  simp [powerSeriesPow, expPowerSeries_logPowerSeries hP]

/-- Coefficientwise $\mathbb{Q}$-algebra morphisms commute with power series exponentiation on
$1 + u A\llbracket u \rrbracket$: $\varphi(P^a) = \varphi(P)^{\varphi(a)}$. -/
theorem map_powerSeriesPow {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (a : A) :
    PowerSeries.map φ.toRingHom (powerSeriesPow P a) =
      powerSeriesPow (PowerSeries.map φ.toRingHom P) (φ a) := by
  rw [← powerSeriesMapAlgHom_apply φ, powerSeriesPow,
    algHom_expPowerSeries (powerSeriesMapAlgHom φ) (by simp), map_mul,
    algHom_logPowerSeries (powerSeriesMapAlgHom φ) hP, powerSeriesMapAlgHom_apply,
    powerSeriesMapAlgHom_apply, PowerSeries.map_C]; rfl

section CommExpAndPow
variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma substQ_eq_subst (f : ℚ⟦X⟧) {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 0) :
    substQ f P = (PowerSeries.map (algebraMap ℚ A) f).subst P := by
  have hsub : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  ext k; rw [substQ, PowerSeries.coeff_mk, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset (s := range (k + 1))]
  · exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]
  · intro n hn; rw [mem_coe, mem_range]; by_contra hle; exact Function.mem_support.mp hn
      (by rw [coeff_pow_zero hP (by omega), smul_zero])

/-- Commutative compatibility `expPowerSeries A P = (PowerSeries.exp A).subst P` on
$u A\llbracket u \rrbracket$. -/
theorem expPowerSeries_eq_subst_exp {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 0) :
    expPowerSeries A P = (PowerSeries.exp A).subst P := by
  rw [exp_eq_substQ, substQ_eq_subst _ hP, PowerSeries.map_exp]

/-- Commutative compatibility `logPowerSeries A Q = PowerSeries.logOf Q` on
$1 + u A\llbracket u \rrbracket$. -/
theorem logPowerSeries_eq_logOf {Q : A⟦X⟧} (hQ : PowerSeries.constantCoeff Q = 1) :
    logPowerSeries A Q = PowerSeries.logOf Q := by
  rw [log_eq_substQ, substQ_eq_subst _ (by simp [hQ]), PowerSeries.map_log, PowerSeries.logOf_eq]

/-- Addition law $P^{a_1 + a_2} = P^{a_1} \cdot P^{a_2}$ for power series exponentiation of
$P \in 1 + u A\llbracket u \rrbracket$ over a commutative $\mathbb{Q}$-algebra $A$. -/
theorem powerSeriesPow_add {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (a₁ a₂ : A) :
    powerSeriesPow P (a₁ + a₂) = powerSeriesPow P a₁ * powerSeriesPow P a₂ := by
  simp only [powerSeriesPow, logPowerSeries_eq_logOf hP, map_add, add_mul]
  exact expPowerSeries_add_of_commute (by simp [PowerSeries.constantCoeff_logOf hP])
    (by simp [PowerSeries.constantCoeff_logOf hP]) (Commute.all _ _)

/-- Compatibility of `powerSeriesPow` with natural-number powers on
$1 + u A\llbracket u \rrbracket$. -/
theorem powerSeriesPow_natCast {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (n : ℕ) :
    powerSeriesPow P (n : A) = P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, powerSeriesPow_add hP, ih, powerSeriesPow_one hP, pow_succ]

/-- Unit-valued power series exponentiation $P^a \in (A\llbracket u \rrbracket)^\times$. -/
@[expose] def powerSeriesPowUnit {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (a : A) :
    A⟦X⟧ˣ :=
  ⟨powerSeriesPow P a, powerSeriesPow P (-a),
   by rw [← powerSeriesPow_add hP, add_neg_cancel, powerSeriesPow_zero],
   by rw [← powerSeriesPow_add hP, neg_add_cancel, powerSeriesPow_zero]⟩

@[simp] theorem val_powerSeriesPowUnit {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (a : A) :
    (powerSeriesPowUnit hP a : A⟦X⟧) = powerSeriesPow P a := rfl

/-- Compatibility of `powerSeriesPowUnit` with integer powers in
$(A\llbracket u \rrbracket)^\times$. -/
theorem powerSeriesPowUnit_intCast {P : A⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) (z : ℤ) :
    powerSeriesPowUnit hP (z : A) = powerSeriesPowUnit hP 1 ^ z := by
  let hom : Multiplicative A →* A⟦X⟧ˣ :=
    ⟨⟨fun x ↦ powerSeriesPowUnit hP x.toAdd, Units.ext (powerSeriesPow_zero P)⟩,
     fun _ _ ↦ Units.ext (powerSeriesPow_add hP _ _)⟩
  simpa [hom, zpow_one] using hom.map_zpow (Multiplicative.ofAdd (1 : A)) z
end CommExpAndPow

/-- Canonical $R\llbracket u \rrbracket$-algebra isomorphism
$M_\iota(R\llbracket u \rrbracket) \simeq M_\iota(R)\llbracket u \rrbracket$. -/
@[expose] def matrixPowerSeriesEquiv (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    Matrix ι ι R⟦X⟧ ≃ₐ[R⟦X⟧] PowerSeries (Matrix ι ι R) where
  toFun M := PowerSeries.mk fun k ↦ Matrix.of fun i j ↦ PowerSeries.coeff k (M i j)
  invFun F := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (PowerSeries.coeff k F) i j
  left_inv M := by ext i j k; simp
  right_inv F := by ext k i j; simp
  map_add' _ _ := by ext k i j; simp
  map_mul' X Y := by
    ext k i j; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Matrix.of_apply,
      Matrix.sum_apply, Matrix.mul_apply, map_sum]; exact sum_comm
  commutes' f := by
    ext k i j
    have h : PowerSeries.coeff k (algebraMap R⟦X⟧ (PowerSeries (Matrix ι ι R)) f) =
        algebraMap R (Matrix ι ι R) (PowerSeries.coeff k f) := by
      change PowerSeries.coeff k (PowerSeries.map (algebraMap R (Matrix ι ι R)) f) = _; simp
    rw [h]; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

@[simp] theorem coeff_matrixPowerSeriesEquiv_apply (ι R : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R⟦X⟧) (k : ℕ) (i j : ι) :
    (PowerSeries.coeff k (matrixPowerSeriesEquiv ι R M)) i j = PowerSeries.coeff k (M i j) := by
  simp [matrixPowerSeriesEquiv]

@[simp] theorem coeff_matrixPowerSeriesEquiv_symm_apply (ι R : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing R] (F : PowerSeries (Matrix ι ι R)) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k ((matrixPowerSeriesEquiv ι R).symm F i j) =
      (PowerSeries.coeff k F) i j := by
  simp [matrixPowerSeriesEquiv]

section MatrixExp
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-- Matrix exponential on $M_\iota(R\llbracket u \rrbracket)$. -/
@[expose] def expMatrixPowerSeries (M : Matrix ι ι R⟦X⟧) : Matrix ι ι R⟦X⟧ :=
  (matrixPowerSeriesEquiv ι R).symm (expPowerSeries (Matrix ι ι R) (matrixPowerSeriesEquiv ι R M))

@[simp] theorem coeff_expMatrixPowerSeries_entry (M : Matrix ι ι R⟦X⟧) (i j : ι) (d : ℕ) :
    PowerSeries.coeff d (expMatrixPowerSeries M i j) =
      ∑ k ∈ range (d + 1), algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        PowerSeries.coeff d ((M ^ k) i j) := by
  have hpow (k : ℕ) : (PowerSeries.coeff d ((matrixPowerSeriesEquiv ι R M) ^ k)) i j =
      PowerSeries.coeff d ((M ^ k) i j) := by rw [← map_pow]; simp [matrixPowerSeriesEquiv]
  change PowerSeries.coeff d (PowerSeries.mk fun k ↦
    (PowerSeries.coeff k (expPowerSeries (Matrix ι ι R) (matrixPowerSeriesEquiv ι R M))) i j) = _
  rw [PowerSeries.coeff_mk, coeff_expPowerSeries, Matrix.sum_apply]
  exact sum_congr rfl fun k _ ↦ by
    rw [← hpow k, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, Algebra.smul_def]

@[simp] theorem constantCoeff_expMatrixPowerSeries (M : Matrix ι ι R⟦X⟧) :
    (expMatrixPowerSeries M).map PowerSeries.constantCoeff = 1 := by
  ext i j; rw [Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_expMatrixPowerSeries_entry]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma det_one_add_inr {T : Type*} [CommRing T] (A : Matrix ι ι T) :
    ((1 : Matrix ι ι (TrivSqZeroExt T T)) + A.map TrivSqZeroExt.inr).det =
      1 + TrivSqZeroExt.inr (Matrix.trace A) := by
  let φ : T[X] →+* TrivSqZeroExt T T :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom T T) (TrivSqZeroExt.inr 1)
  have hφ (p : T[X]) :
      φ p = TrivSqZeroExt.inl (p.coeff 0) + TrivSqZeroExt.inr (p.coeff 1) := by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq =>
      simp only [map_add, hp, hq, Polynomial.coeff_add, TrivSqZeroExt.inl_add,
        TrivSqZeroExt.inr_add]; abel
    | monomial n a =>
      rcases n with _ | _ | n; · simp [φ]
      · simp [φ, ← Polynomial.C_mul_X_pow_eq_monomial, TrivSqZeroExt.inl_mul_inr]
      · have h0 : (TrivSqZeroExt.inr (1 : T) : TrivSqZeroExt T T) ^ (n + 2) = 0 := by
          rw [pow_succ, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr, mul_zero]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_eq_right]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show φ Polynomial.X = TrivSqZeroExt.inr 1 by simp [φ], h0]; simp
  have hmat : (1 : Matrix ι ι (TrivSqZeroExt T T)) + A.map TrivSqZeroExt.inr =
      φ.mapMatrix (1 + (Polynomial.X : T[X]) • A.map Polynomial.C) := by
    ext i j <;> by_cases hij : i = j <;>
      simp [φ, hij, smul_eq_mul, mul_comm (Polynomial.X : T[X])]
  rw [hmat, ← RingHom.map_det, hφ, Matrix.coeff_det_one_add_X_smul_one A]
  have hc0 : ((1 + (Polynomial.X : T[X]) • A.map Polynomial.C).det).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have : (Polynomial.evalRingHom (0 : T)).mapMatrix
        (1 + (Polynomial.X : T[X]) • A.map Polynomial.C) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [this, Matrix.det_one]
  rw [hc0]; rfl

private lemma det_expNilpotentPoly {S : Type*} [CommRing S] [Algebra ℚ S]
    {N : Matrix ι ι S} {d : ℕ} (hN : N ^ (d + 1) = 0) (htr : (Matrix.trace N) ^ (d + 1) = 0) :
    (Matrix.of fun i j ↦ ∑ k ∈ range (d + 1), ((1 / (k.factorial : ℚ)) • N ^ k) i j).det =
      ∑ k ∈ range (d + 1), (1 / (k.factorial : ℚ)) • (Matrix.trace N) ^ k := by
  let q (k : ℕ) : ℚ := 1 / k.factorial
  let Ep : Matrix ι ι S[X] :=
    Matrix.of fun i j ↦ ∑ k ∈ range (d + 1), Polynomial.monomial k ((q k • N ^ k) i j)
  let ψ : S[X] →+* TrivSqZeroExt S[X] S[X] :=
    Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp Polynomial.C)
      (TrivSqZeroExt.inl Polynomial.X + TrivSqZeroExt.inr (1 : S[X]))
  have hpow (n : ℕ) :
      (TrivSqZeroExt.inl (Polynomial.X : S[X]) + TrivSqZeroExt.inr (1 : S[X])) ^ n =
        TrivSqZeroExt.inl (Polynomial.X ^ n) +
          TrivSqZeroExt.inr (Polynomial.derivative (Polynomial.X ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]; exact TrivSqZeroExt.ext (by simp [pow_succ]) (by simp [pow_succ]; ring)
  have hψ (p : S[X]) : ψ p = TrivSqZeroExt.inl p + TrivSqZeroExt.inr p.derivative := by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq =>
      simp only [map_add, hp, hq, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; abel
    | monomial n a =>
      have hψC : ψ (Polynomial.C a) = TrivSqZeroExt.inl (Polynomial.C a) := by simp [ψ]
      have hψX : ψ (Polynomial.X ^ n) = TrivSqZeroExt.inl (Polynomial.X ^ n) +
          TrivSqZeroExt.inr (Polynomial.derivative (Polynomial.X ^ n)) := by
        rw [map_pow, show ψ Polynomial.X =
          TrivSqZeroExt.inl (Polynomial.X : S[X]) + TrivSqZeroExt.inr (1 : S[X]) by simp [ψ]]
        exact hpow n
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hψC, hψX, mul_add,
        ← TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul_inr, Polynomial.derivative_C_mul,
        smul_eq_mul]
  have hEp_deriv : Ep.map Polynomial.derivative = Ep * N.map Polynomial.C := by
    apply Matrix.ext; intro i j; simp only [Matrix.map_apply, Ep, Matrix.of_apply, map_sum,
      Polynomial.derivative_monomial, Matrix.mul_apply]
    rw [sum_range_succ', Nat.cast_zero, mul_zero, Polynomial.monomial_zero_right, add_zero]
    have hfac (k : ℕ) :
        ((q (k + 1) • N ^ (k + 1)) i j) * (k + 1 : S) = (q k • N ^ (k + 1)) i j := by
      have hrat : q (k + 1) * (k + 1 : ℚ) = q k := by
        simp only [q, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero hk1 hk0) hk0]; ring
      rw [Matrix.smul_apply, Matrix.smul_apply, show (k : S) + 1 = algebraMap ℚ S (k + 1) by simp,
        Algebra.smul_def, mul_right_comm, ← map_mul, hrat, Algebra.smul_def]
    simp_rw [Nat.add_sub_cancel, Nat.cast_add_one, hfac]
    have hd0 : Polynomial.monomial d ((q d • N ^ (d + 1)) i j) = 0 := by simp [hN]
    rw [← add_zero (∑ k ∈ range d, _), ← hd0, ← sum_range_succ]
    simp_rw [pow_succ, Matrix.smul_apply, Matrix.mul_apply, smul_sum, map_sum]
    rw [sum_comm]; refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
    rw [← smul_mul_assoc, ← Polynomial.monomial_zero_left (a := N l j),
      Polynomial.monomial_mul_monomial, add_zero]
  have hψ_mat : ψ.mapMatrix Ep =
      Ep.map TrivSqZeroExt.inl * (1 + (N.map Polynomial.C).map TrivSqZeroExt.inr) := by
    apply Matrix.ext; intro i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hψ,
      Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply]
    have hterm (l : ι) : TrivSqZeroExt.inl (Ep i l) *
        ((if l = j then (1 : TrivSqZeroExt _ _) else 0) +
          TrivSqZeroExt.inr (Polynomial.C (N l j))) =
        (if l = j then TrivSqZeroExt.inl (Ep i l) else 0) +
          TrivSqZeroExt.inr (Ep i l * Polynomial.C (N l j)) := by
      by_cases hlj : l = j <;> simp [hlj, mul_add, TrivSqZeroExt.inl_mul_inr]
    simp_rw [hterm, sum_add_distrib, ← TrivSqZeroExt.inr_sum]
    rw [sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]; simp only [↓reduceIte]
    congr 2; simpa [Matrix.mul_apply] using congrFun (congrFun hEp_deriv i) j
  have hinl :
      Ep.map (TrivSqZeroExt.inl (M := S[X])) = (TrivSqZeroExt.inlHom S[X] S[X]).mapMatrix Ep := by
    apply Matrix.ext; intro i j; simp
  have hinl_det :
      (Ep.map (TrivSqZeroExt.inl (M := S[X]))).det = TrivSqZeroExt.inl Ep.det := by
    rw [hinl, ← RingHom.map_det]; simp
  have hdet := congrArg Matrix.det hψ_mat
  rw [← RingHom.map_det, hψ, Matrix.det_mul, hinl_det, det_one_add_inr] at hdet
  have hderiv : Ep.det.derivative = Polynomial.C (Matrix.trace N) * Ep.det := by
    have hsnd := congrArg TrivSqZeroExt.snd hdet
    simp only [mul_add, mul_one, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul] at hsnd
    rw [hsnd, show Matrix.trace (N.map Polynomial.C) = Polynomial.C (Matrix.trace N) by
      simp [Matrix.trace, Matrix.diag], mul_comm]
  have hc0 : Ep.det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have : (Polynomial.evalRingHom 0).mapMatrix Ep = 1 := by
      ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      simp only [Ep, Matrix.of_apply, map_sum, Polynomial.coe_evalRingHom, eval_monomial]
      rw [sum_eq_single 0 (fun k _ hk ↦ by rw [zero_pow hk, mul_zero]) (by simp)]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply, q]
    rw [this, Matrix.det_one]
  have hcoeff (k : ℕ) : Ep.det.coeff k = q k • (Matrix.trace N) ^ k := by
    induction k with
    | zero => simp [hc0, q]
    | succ k ih =>
      have hk := congrArg (fun p ↦ p.coeff k) hderiv
      rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, ih] at hk
      have cancel : ((k + 1 : ℚ)⁻¹) • (Ep.det.coeff (k + 1) * (k + 1 : S)) =
          Ep.det.coeff (k + 1) := by
        rw [show (k : S) + 1 = algebraMap ℚ S (k + 1) by simp, ← Algebra.commutes,
          ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [← cancel, hk, Algebra.mul_smul_comm, ← pow_succ', smul_smul]; congr 1
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      simp only [q, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; field_simp
  have hEp_det : Ep.det =
      ∑ k ∈ range (d + 1), Polynomial.monomial k (q k • (Matrix.trace N) ^ k) := by
    ext k; rw [hcoeff, finsetSum_coeff]; by_cases hkd : k < d + 1
    · rw [sum_eq_single k (fun _ _ hn ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn]) (fun h ↦ absurd (mem_range.mpr hkd) h)]
      simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hkd)
      rw [sum_eq_zero fun n hn ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (by have := mem_range.mp hn; omega)],
        pow_add, htr, zero_mul, smul_zero]
  have heval := congrArg (Polynomial.evalRingHom 1) hEp_det; rw [RingHom.map_det] at heval
  have hlhs : (Polynomial.evalRingHom 1).mapMatrix Ep =
      Matrix.of fun i j ↦ ∑ k ∈ range (d + 1), (q k • N ^ k) i j := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [Ep, Matrix.of_apply, map_sum, Polynomial.coe_evalRingHom, eval_monomial,
      one_pow, mul_one]
  rw [hlhs] at heval; simpa [map_sum, q] using heval

/-- Jacobi trace-determinant identity $\det(\exp(M)) = \exp_R(\mathrm{tr}(M))$ for a matrix
$M \in u M_\iota(R\llbracket u \rrbracket)$ over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem det_expMatrixPowerSeries {M : Matrix ι ι R⟦X⟧}
    (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    (expMatrixPowerSeries M).det = expPowerSeries R (Matrix.trace M) := by
  ext d; set m : ℕ := d + 1
  let I : Ideal R⟦X⟧ := Ideal.span {(PowerSeries.X : R⟦X⟧) ^ m}
  let π : R⟦X⟧ →+* R⟦X⟧ ⧸ I := Ideal.Quotient.mk I
  have hπ_eq {F G : R⟦X⟧} (h : ∀ l < m, PowerSeries.coeff l F = PowerSeries.coeff l G) :
      π F = π G := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        (PowerSeries.X_pow_dvd_iff.mpr fun l hl ↦ by rw [map_sub, h l hl, sub_self]))
  suffices π (expMatrixPowerSeries M).det = π (expPowerSeries R (Matrix.trace M)) by
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp this)
    exact sub_eq_zero.mp ((map_sub (PowerSeries.coeff d) _ _).symm.trans
      (PowerSeries.X_pow_dvd_iff.mp ⟨h, hh⟩ d (Nat.lt_succ_self d)))
  let N : Matrix ι ι (R⟦X⟧ ⧸ I) := π.mapMatrix M
  have hM_ord (k : ℕ) : ∀ (i j : ι) {l : ℕ}, l < k → PowerSeries.coeff l ((M ^ k) i j) = 0 := by
    induction k with
    | zero => intro _ _ _ hl; exact absurd hl (Nat.not_lt_zero _)
    | succ k ih =>
      intro i j l hl; rw [pow_succ, Matrix.mul_apply, map_sum]; refine sum_eq_zero fun s _ ↦ ?_
      rw [PowerSeries.coeff_mul]; refine sum_eq_zero fun ab hab ↦ ?_
      by_cases hb : ab.2 = 0
      · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, hM s j, mul_zero]
      · rw [ih i s (by have := mem_antidiagonal.mp hab; omega), zero_mul]
  have hN_nil : N ^ m = 0 := by
    ext i j; rw [show (N ^ m) i j = π ((M ^ m) i j) by
      change (N ^ m) i j = (π.mapMatrix (M ^ m)) i j; rw [map_pow]]
    exact hπ_eq fun l hl ↦ by rw [hM_ord m i j hl, map_zero]
  have htr0 : PowerSeries.constantCoeff (Matrix.trace M) = 0 := by
    simp [Matrix.trace, Matrix.diag, hM]
  have htr_nil : (Matrix.trace N) ^ m = 0 := by
    rw [show Matrix.trace N = π (Matrix.trace M) by simp [N, Matrix.trace, Matrix.diag],
      ← map_pow]
    exact hπ_eq fun l hl ↦ by rw [coeff_pow_zero htr0 hl, map_zero]
  have hkey := det_expNilpotentPoly hN_nil htr_nil
  have hsmul_π (q : ℚ) (F : R⟦X⟧) : q • π F = π (PowerSeries.C (algebraMap ℚ R q)) * π F := by
    change π (q • F) = _; rw [← map_mul]; congr 1; ext n; simp [Algebra.smul_def]
  have hlhs : (Matrix.of fun i j ↦ ∑ k ∈ range m, ((1 / (k.factorial : ℚ)) • N ^ k) i j) =
      π.mapMatrix (expMatrixPowerSeries M) := by
    ext i j; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 : π (expMatrixPowerSeries M i j) =
        π (∑ k ∈ range m, PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) * (M ^ k) i j) :=
      hπ_eq fun l hl ↦ by
        rw [coeff_expMatrixPowerSeries_entry, map_sum]; simp_rw [PowerSeries.coeff_C_mul]
        exact sum_subset (range_mono (by omega)) fun k _ hk ↦ by
          rw [hM_ord k i j (by simp at hk; omega), mul_zero]
    rw [h1, map_sum]; refine sum_congr rfl fun k _ ↦ ?_
    have hpow_π : (N ^ k) i j = π ((M ^ k) i j) := by
      change (N ^ k) i j = (π.mapMatrix (M ^ k)) i j; rw [map_pow]
    rw [Matrix.smul_apply, hpow_π, map_mul, hsmul_π]
  have hrhs : (∑ k ∈ range m, (1 / (k.factorial : ℚ)) • (Matrix.trace N) ^ k) =
      π (expPowerSeries R (Matrix.trace M)) := by
    have h1 : π (expPowerSeries R (Matrix.trace M)) =
        π (∑ k ∈ range m, PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
          (Matrix.trace M) ^ k) :=
      hπ_eq fun l hl ↦ by
        rw [coeff_expPowerSeries, map_sum]; simp_rw [PowerSeries.coeff_C_mul]
        exact sum_subset (range_mono (by omega)) fun k _ hk ↦ by
          rw [coeff_pow_zero htr0 (by simp at hk; omega), mul_zero]
    rw [h1, map_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show Matrix.trace N = π (Matrix.trace M) by simp [N, Matrix.trace, Matrix.diag],
      ← map_pow, map_mul, hsmul_π]
  rw [hlhs, ← RingHom.map_det, hrhs] at hkey; exact hkey
end MatrixExp

/-- Specialization of `det_expMatrixPowerSeries` to $n \times n$ matrices indexed by `Fin n` over
a commutative $\mathbb{Q}$-algebra $R$. -/
theorem det_expMatrixPowerSeries_fin {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    {M : Matrix (Fin n) (Fin n) R⟦X⟧} (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    (expMatrixPowerSeries M).det = expPowerSeries R (Matrix.trace M) :=
  det_expMatrixPowerSeries hM

private lemma fin_proj_of_prod {R M N F : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] [Module.Finite R F]
    [Module.Free R F] (e : (M × N) ≃ₗ[R] F) : Module.Finite R N ∧ Module.Projective R N :=
  ⟨Module.Finite.of_surjective (LinearMap.snd R M N ∘ₗ e.symm.toLinearMap)
     ((Prod.snd_surjective (α := M)).comp e.symm.surjective),
   Module.Projective.of_split (e.toLinearMap ∘ₗ LinearMap.inr R M N)
     (LinearMap.snd R M N ∘ₗ e.symm.toLinearMap) (LinearMap.ext fun _ ↦ by simp)⟩

section ProjectiveDirectSummand
variable {R M M₁ M₂ N F : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [Module.Projective R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂] [Module.Projective R M₂]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]

/-- Direct-summand characterization $\mathrm{tr}_R(f) = \mathrm{tr}_R(f \oplus 0_N)$ of the
projective trace when $M \oplus N \simeq F$ is finite free. -/
theorem projectiveTrace_eq_trace_of_equiv_prod [Module.Finite R F] [Module.Free R F]
    (e : (M × N) ≃ₗ[R] F) (f : Module.End R M) :
    LinearMap.projectiveTrace R M f =
      LinearMap.trace R F (e.conj (f.prodMap (0 : Module.End R N))) := by
  obtain ⟨_, _⟩ := fin_proj_of_prod e
  rw [← LinearMap.projectiveTrace_eq_trace, LinearMap.projectiveTrace_conj,
    LinearMap.projectiveTrace_prodMap, map_zero, add_zero]

/-- Direct-summand characterization $\det_R(f) = \det_R(f \oplus \mathrm{id}_N)$ of the
projective determinant when $M \oplus N \simeq F$ is finite free. -/
theorem projectiveDet_eq_det_of_equiv_prod [Module.Finite R F] [Module.Free R F]
    (e : (M × N) ≃ₗ[R] F) (f : Module.End R M) :
    LinearMap.projectiveDet f =
      LinearMap.det (e.conj (f.prodMap (LinearMap.id : Module.End R N))) := by
  obtain ⟨_, _⟩ := fin_proj_of_prod e
  rw [← LinearMap.projectiveDet_eq_det, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.projectiveDet_conj, LinearMap.projectiveDet_prodMap, LinearMap.projectiveDet_id,
    mul_one]

/-- Additivity of projective trace and multiplicativity of projective determinant on direct sums
$f_1 \oplus f_2 \in \mathrm{End}_R(M_1 \oplus M_2)$. -/
theorem projectiveTrace_and_det_prodMap (f₁ : Module.End R M₁) (f₂ : Module.End R M₂) :
    LinearMap.projectiveTrace R (M₁ × M₂) (f₁.prodMap f₂) =
        LinearMap.projectiveTrace R M₁ f₁ + LinearMap.projectiveTrace R M₂ f₂ ∧
      LinearMap.projectiveDet (f₁.prodMap f₂) =
        LinearMap.projectiveDet f₁ * LinearMap.projectiveDet f₂ :=
  ⟨LinearMap.projectiveTrace_prodMap f₁ f₂, LinearMap.projectiveDet_prodMap f₁ f₂⟩
end ProjectiveDirectSummand

section RankOneEnd
variable {R F ι : Type*} [CommRing R] [AddCommGroup F] [Module R F] [Unique ι]

/-- Canonical $R$-algebra isomorphism $\mathrm{End}_R(F) \xrightarrow{\sim} R$ on a rank-one free
$R$-module $F$. -/
@[expose] def rankOneEndAlgEquiv (b : Module.Basis ι R F) : Module.End R F ≃ₐ[R] R where
  toFun f := b.repr (f (b default)) default
  invFun r := algebraMap R (Module.End R F) r
  left_inv f := LinearMap.ext fun m ↦ by
    classical
    have hu (x : F) : x = b.repr x default • b default := by
      conv_lhs => rw [← b.sum_repr x]
      simp [univ_unique]
    change b.repr (f (b default)) default • m = f m
    calc b.repr (f (b default)) default • m
      _ = b.repr (f (b default)) default • (b.repr m default • b default) := by rw [← hu m]
      _ = b.repr m default • (b.repr (f (b default)) default • b default) := smul_comm _ _ _
      _ = b.repr m default • f (b default) := by rw [← hu (f (b default))]
      _ = f m := by rw [← map_smul, ← hu m]
  right_inv _ := by simp [Module.algebraMap_end_apply]
  map_mul' f g := by
    classical
    have hgb : g (b default) = b.repr (g (b default)) default • b default := by
      conv_lhs => rw [← b.sum_repr (g (b default))]
      simp [univ_unique]
    conv_lhs => rw [show (f * g) (b default) = f (g (b default)) from rfl, hgb]
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  map_add' _ _ := by simp
  commutes' _ := by simp [Module.algebraMap_end_apply]

@[simp] theorem rankOneEndAlgEquiv_smul (b : Module.Basis ι R F) (f : Module.End R F)
    (m : F) : rankOneEndAlgEquiv b f • m = f m := by
  simpa [rankOneEndAlgEquiv, Module.algebraMap_end_apply] using
    congrArg (· m) ((rankOneEndAlgEquiv b).symm_apply_apply f)

/-- Uniqueness of `rankOneEndAlgEquiv b f` and coincidence with $\mathrm{tr}_R$ and $\det_R$. -/
theorem rankOneEndAlgEquiv_spec_and_invariants [Module.Finite R F] [Module.Free R F]
    (b : Module.Basis ι R F) (f : Module.End R F) :
    (∀ r : R, (∀ m : F, f m = r • m) ↔ r = rankOneEndAlgEquiv b f) ∧
      LinearMap.projectiveTrace R F f = rankOneEndAlgEquiv b f ∧
      LinearMap.projectiveDet f = rankOneEndAlgEquiv b f := by
  classical
  have hf_eq : f = rankOneEndAlgEquiv b f • LinearMap.id :=
    LinearMap.ext fun m ↦ (rankOneEndAlgEquiv_smul b f m).symm
  refine ⟨fun r ↦ ⟨fun hr ↦ ?_, fun hr m ↦ by rw [hr, rankOneEndAlgEquiv_smul]⟩, ?_, ?_⟩
  · simpa [rankOneEndAlgEquiv] using (congrArg (fun x ↦ b.repr x default) (hr (b default))).symm
  · rw [LinearMap.projectiveTrace_eq_trace, LinearMap.trace_eq_matrix_trace R b]
    conv_lhs => rw [hf_eq]
    simp [Matrix.trace, univ_unique]
  · rw [LinearMap.projectiveDet_eq_det, ← LinearMap.det_toMatrix b]
    conv_lhs => rw [hf_eq]
    simp [Matrix.det_unique]
end RankOneEnd

/-- The Hattori–Stallings rank $\mathrm{rank}_R(M) = \mathrm{tr}_R(\mathrm{id}_M) \in R$. -/
@[expose] def hsRank (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : R := LinearMap.projectiveTrace R M LinearMap.id

/-- Unfolding lemma expressing `hsRank R M` as `LinearMap.projectiveTrace R M LinearMap.id`. -/
theorem hsRank_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    hsRank R M = LinearMap.projectiveTrace R M LinearMap.id := rfl

@[simp] theorem hsRank_prod (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [Module.Finite R M₁] [Module.Projective R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₂] [Module.Projective R M₂] :
    hsRank R (M₁ × M₂) = hsRank R M₁ + hsRank R M₂ := by
  have hid : (LinearMap.id : Module.End R (M₁ × M₂)) =
      (LinearMap.id : Module.End R M₁).prodMap (LinearMap.id : Module.End R M₂) :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  rw [hsRank_def, hid, LinearMap.projectiveTrace_prodMap, ← hsRank_def, ← hsRank_def]

@[simp] theorem hsRank_free (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : hsRank R M = (Module.finrank R M : R) := by
  nontriviality R; rw [hsRank_def, LinearMap.projectiveTrace_eq_trace, LinearMap.trace_id]

@[simp] theorem hsRank_baseChange (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    hsRank S (S ⊗[R] M) = algebraMap R S (hsRank R M) := by
  rw [hsRank_def, hsRank_def, ← LinearMap.baseChange_id, LinearMap.projectiveTrace_baseChange]

section HSRankExact
variable {R M₁ M₂ M₃ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [Module.Projective R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂] [Module.Projective R M₂]
  [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃] [Module.Projective R M₃]

/-- Invariance of the Hattori–Stallings rank under $R$-linear isomorphism. -/
theorem hsRank_congr (e : M₁ ≃ₗ[R] M₂) : hsRank R M₁ = hsRank R M₂ := by
  rw [hsRank_def, hsRank_def, ← LinearMap.projectiveTrace_conj LinearMap.id e]; congr 1; ext; simp

/-- Additivity of `hsRank` on short exact sequences of finitely generated projective
$R$-modules. -/
theorem hsRank_eq_add_of_exact {i : M₁ →ₗ[R] M₂} {p : M₂ →ₗ[R] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hexact : Function.Exact i p) :
    hsRank R M₂ = hsRank R M₁ + hsRank R M₃ := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  have : Module.Finite R (LinearMap.ker p) := LinearMap.finite_ker_of_comp_eq_id hσ
  have : Module.Projective R (LinearMap.ker p) := LinearMap.projective_ker_of_comp_eq_id hσ
  let eKer : M₁ ≃ₗ[R] LinearMap.ker p :=
    (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hexact.linearMap_ker_eq.symm)
  rw [← hsRank_congr (LinearMap.splitProdKerEquiv p σ hσ), hsRank_prod, ← hsRank_congr eKer,
    add_comm]
end HSRankExact

/-- Silvester's block matrix determinant theorem over arbitrary finite index types. -/
theorem silvester_block_det {μ ν R S : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    [DecidableEq ν] [CommRing R] [CommRing S] (ρ : S →+* Matrix ν ν R) (M : Matrix μ μ S) :
    (Matrix.comp μ μ ν ν R (ρ.mapMatrix M)).det = (ρ M.det).det := Matrix.det_comp_map_ringHom ρ M

/-- Canonical $R$-algebra isomorphism $M_m(M_n(R)) \xrightarrow{\sim} M_{mn}(R)$. -/
@[expose] def blockFlattenFinAlgEquiv (m n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R) ≃ₐ[R]
      Matrix (Fin (m * n)) (Fin (m * n)) R where
  toFun B := (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R B).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm
  invFun C := Matrix.of fun i₁ i₂ ↦ Matrix.of fun j₁ j₂ ↦
    C (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))
  left_inv _ := by ext i₁ i₂ j₁ j₂; simp [Matrix.comp_apply]
  right_inv _ := by
    ext k₁ k₂; simp only [Matrix.submatrix_apply, Matrix.comp_apply, Matrix.of_apply,
      Prod.mk.eta, Equiv.apply_symm_apply]
  map_mul' B₁ B₂ := by
    ext k₁ k₂
    simp only [Matrix.submatrix_apply, Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply]
    exact ((Equiv.sum_comp finProdFinEquiv.symm fun p : Fin m × Fin n ↦
      B₁ (finProdFinEquiv.symm k₁).1 p.1 (finProdFinEquiv.symm k₁).2 p.2 *
        B₂ p.1 (finProdFinEquiv.symm k₂).1 p.2 (finProdFinEquiv.symm k₂).2).trans
      (Fintype.sum_prod_type _)).symm
  map_add' _ _ := by ext k₁ k₂; simp [Matrix.comp_apply]
  commutes' r := by
    ext k₁ k₂; obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective k₁
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k₂
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.comp_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, Matrix.one_apply]

@[simp] theorem blockFlattenFinAlgEquiv_apply_finProdFinEquiv (m n : ℕ) (R : Type*) [CommRing R]
    (B : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    blockFlattenFinAlgEquiv m n R B (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) =
      B i₁ i₂ j₁ j₂ := by
  simp [blockFlattenFinAlgEquiv, Matrix.comp_apply]

/-- Silvester's block matrix determinant formula on $M_m(S) \to M_{mn}(R)$ along a ring
homomorphism $\rho : S \to M_n(R)$. -/
theorem silvester_fin_block_det {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (ρ : S →+* Matrix (Fin n) (Fin n) R) (M : Matrix (Fin m) (Fin m) S) :
    (blockFlattenFinAlgEquiv m n R (ρ.mapMatrix M)).det = (ρ M.det).det := by
  change ((Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R (ρ.mapMatrix M)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm).det = (ρ M.det).det
  rw [Matrix.det_submatrix_equiv_self, silvester_block_det]

end
end Papers.arxiv_2508_07373
