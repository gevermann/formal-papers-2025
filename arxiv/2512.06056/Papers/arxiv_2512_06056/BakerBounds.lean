module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samer Seraj, "Diophantine Analysis of a
   Digital Anomaly", arXiv:2512.06056 (v1), https://arxiv.org/abs/2512.06056v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
public import TauCeti.FieldTheory.Minpoly.Primitive
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.Height.Absolute

/-!
# Baker–Wüstholz Lower Bounds for Linear Forms in Logarithms

This module formalizes Lemma 4.1 (repaired with the necessary nonvanishing hypothesis `Λ ≠ 0`,
together with a non-vacuity witness and a counterexample illustrating the omitted hypothesis) and
Lemma 4.2 (the prime-logarithm specialization) from Samer Seraj, *Diophantine Analysis of a Digital
Anomaly* (`arXiv:2512.06056v1`, Section 4).

The general lower bound is derived from the Baker–Wüstholz linear forms in logarithms megatheorem
`NumberField.bakerWustholz_linearForm_log`; the non-vacuity witness and the counterexample use
standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2512_06056

/-! ### Internal Helpers for Height and Constant Bounds -/

private lemma natDegree_minpoly_pos {K : Type*} [Field K] [NumberField K] (α : K) :
    1 ≤ (minpoly ℚ α).natDegree :=
  minpoly.natDegree_pos (IsIntegral.of_finite ℚ α)

private lemma natDegree_minpoly_le_finrank {K : Type*} [Field K] [NumberField K] (α : K) :
    (minpoly ℚ α).natDegree ≤ Module.finrank ℚ K := by
  have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) =
      (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ α)
  rw [← hfin]
  exact Submodule.finrank_le (IntermediateField.adjoin ℚ ({α} : Set K)).toSubmodule

private lemma mahlerMeasure_le_sqrt_mul {K : Type*} [Field K] [NumberField K]
    (α : K) {A : ℝ}
    (hA : ∀ j, |((TauCeti.primitiveMinpoly α).coeff j : ℝ)| ≤ A) :
    TauCeti.mahlerMeasure α ≤ √(((minpoly ℚ α).natDegree : ℝ) + 1) * A := by
  let P := TauCeti.primitiveMinpoly α
  let PC := P.map (Int.castRingHom ℂ)
  have hdef : TauCeti.mahlerMeasure α = PC.mahlerMeasure := TauCeti.mahlerMeasure_def α
  have hM : PC.mahlerMeasure ≤ √((PC.natDegree : ℝ) + 1) * PC.supNorm :=
    Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm PC
  have hdeg : PC.natDegree ≤ (minpoly ℚ α).natDegree := by
    calc PC.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
      _ = (minpoly ℚ α).natDegree := TauCeti.natDegree_primitiveMinpoly α
  have hsqrt : √((PC.natDegree : ℝ) + 1) ≤ √(((minpoly ℚ α).natDegree : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.add_le_add_right hdeg 1
  have hsup : PC.supNorm ≤ A := by
    obtain ⟨j, hj⟩ := PC.exists_eq_supNorm
    rw [hj, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
    exact hA j
  rw [hdef]
  exact hM.trans (mul_le_mul hsqrt hsup PC.supNorm_nonneg (Real.sqrt_nonneg _))

private lemma absLogHeight₁_le_three_halves_log {K : Type*} [Field K] [NumberField K]
    (α : K) {A : ℝ} (hAe : Real.exp 1 ≤ A)
    (hA : ∀ j, |((TauCeti.primitiveMinpoly α).coeff j : ℝ)| ≤ A) :
    NumberField.absLogHeight₁ α ≤ (3 / 2 : ℝ) * Real.log A := by
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hAe
  have hlogA : 1 ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos 1) hAe
    rwa [Real.log_exp] at this
  have hm_ge1 : 1 ≤ (minpoly ℚ α).natDegree := natDegree_minpoly_pos α
  have hm_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by exact_mod_cast hm_ge1
  have hm_ge1R : (1 : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by exact_mod_cast hm_ge1
  have hM_pos : 0 < TauCeti.mahlerMeasure α :=
    lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure α)
  have hlog_M :
      Real.log (TauCeti.mahlerMeasure α) ≤
        Real.log (√(((minpoly ℚ α).natDegree : ℝ) + 1) * A) :=
    Real.log_le_log hM_pos (mahlerMeasure_le_sqrt_mul α hA)
  have hlog_rhs :
      Real.log (√(((minpoly ℚ α).natDegree : ℝ) + 1) * A) =
        Real.log (((minpoly ℚ α).natDegree : ℝ) + 1) / 2 + Real.log A := by
    rw [Real.log_mul (Real.sqrt_ne_zero'.mpr (by positivity)) hA_pos.ne',
      Real.log_sqrt (by positivity)]
  have hlog_m1 : Real.log (((minpoly ℚ α).natDegree : ℝ) + 1) ≤ ((minpoly ℚ α).natDegree : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) +
      1 by positivity)]
  have hmul :
      ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α ≤
        ((minpoly ℚ α).natDegree : ℝ) * ((3 / 2 : ℝ) * Real.log A) := by
    rw [← TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α]
    have h1 : Real.log (TauCeti.mahlerMeasure α) ≤
        ((minpoly ℚ α).natDegree : ℝ) / 2 + Real.log A := by
      linarith [hlog_M, hlog_rhs, hlog_m1]
    have h2 : ((minpoly ℚ α).natDegree : ℝ) / 2 ≤
        ((minpoly ℚ α).natDegree : ℝ) / 2 * Real.log A :=
      le_mul_of_one_le_right (by positivity) hlogA
    have h3 : Real.log A ≤ ((minpoly ℚ α).natDegree : ℝ) * Real.log A :=
      le_mul_of_one_le_left (by positivity) hm_ge1R
    linarith
  exact le_of_mul_le_mul_left hmul hm_pos

private lemma norm_embedding_le_mahlerMeasure {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    ‖σ α‖ ≤ TauCeti.mahlerMeasure α := by
  have hint : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hmem : σ α ∈ (minpoly ℚ α).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have hcomp : σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    have heval : Polynomial.aeval (σ α) (minpoly ℚ α) = σ (Polynomial.aeval α (minpoly ℚ α)) := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hq : algebraMap ℚ ℂ ((minpoly ℚ α).coeff i) =
          σ (algebraMap ℚ K ((minpoly ℚ α).coeff i)) := by
        rw [← RingHom.comp_apply, hcomp]
      rw [hq]
    rw [heval, minpoly.aeval, map_zero]
  have hmem_map :
      max (1 : ℝ) ‖σ α‖ ∈ ((minpoly ℚ α).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖) :=
    Multiset.mem_map_of_mem _ hmem
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem_map
  have ht_ge1 : ∀ x ∈ t, (1 : ℝ) ≤ x := by
    intro x hx
    have hx' : x ∈ ((minpoly ℚ α).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖) := by
      rw [ht]
      exact Multiset.mem_cons_of_mem hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx'
    exact le_max_left _ _
  have hprod_ge : max (1 : ℝ) ‖σ α‖ ≤
      (((minpoly ℚ α).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖)).prod := by
    rw [ht, Multiset.prod_cons]
    exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _))
      (Multiset.one_le_prod ht_ge1)
  have hlc : (1 : ℝ) ≤ ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) := by
    have hpos : 0 < (TauCeti.primitiveMinpoly α).leadingCoeff :=
      TauCeti.leadingCoeff_primitiveMinpoly_pos α
    exact_mod_cast Int.add_one_le_of_lt hpos
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod α]
  calc ‖σ α‖ ≤ max (1 : ℝ) ‖σ α‖ := le_max_right _ _
    _ ≤ (((minpoly ℚ α).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖)).prod := hprod_ge
    _ ≤ ((TauCeti.primitiveMinpoly α).leadingCoeff : ℝ) *
          (((minpoly ℚ α).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖)).prod :=
      le_mul_of_one_le_left (le_trans (le_trans zero_le_one (le_max_left _ _)) hprod_ge) hlc

private lemma abs_log_norm_le_log_mahlerMeasure {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) (hα0 : α ≠ 0) :
    |Real.log ‖σ α‖| ≤ Real.log (TauCeti.mahlerMeasure α) := by
  have hnorm_pos : 0 < ‖σ α‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hα0)
  have h1 : Real.log ‖σ α‖ ≤ Real.log (TauCeti.mahlerMeasure α) :=
    Real.log_le_log hnorm_pos (norm_embedding_le_mahlerMeasure σ α)
  have h2 : -Real.log ‖σ α‖ ≤ Real.log (TauCeti.mahlerMeasure α) := by
    rw [← Real.log_inv]
    have hinv : ‖σ α‖⁻¹ ≤ TauCeti.mahlerMeasure α := by
      have := norm_embedding_le_mahlerMeasure σ α⁻¹
      rwa [map_inv₀, norm_inv, TauCeti.mahlerMeasure_inv] at this
    exact Real.log_le_log (inv_pos.mpr hnorm_pos) hinv
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma bakerModifiedHeight_le_five_mul_log {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) (hα0 : α ≠ 0) {A : ℝ} (hAe : Real.exp 1 ≤ A)
    (hA : ∀ j, |((TauCeti.primitiveMinpoly α).coeff j : ℝ)| ≤ A) :
    NumberField.bakerModifiedHeight σ α ≤ 5 * Real.log A := by
  have hlogA : 1 ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos 1) hAe
    rwa [Real.log_exp] at this
  have hd_ge1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_ge1
  have hd_ge1R : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_ge1
  have hh : NumberField.absLogHeight₁ α ≤ (3 / 2 : ℝ) * Real.log A :=
    absLogHeight₁_le_three_halves_log α hAe hA
  have hnorm_log : ‖Complex.log (σ α)‖ ≤ |Real.log ‖σ α‖| + Real.pi := by
    have htri : ‖Complex.log (σ α)‖ ≤ |(Complex.log (σ α)).re| + |(Complex.log (σ α)).im| := by
      calc ‖Complex.log (σ α)‖
          = ‖((Complex.log (σ α)).re : ℂ) + ((Complex.log (σ α)).im : ℂ) * Complex.I‖ := by
            rw [Complex.re_add_im]
        _ ≤ ‖((Complex.log (σ α)).re : ℂ)‖ + ‖((Complex.log (σ α)).im : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |(Complex.log (σ α)).re| + |(Complex.log (σ α)).im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have harg : |Complex.arg (σ α)| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    rw [Complex.log_re, Complex.log_im] at htri
    linarith
  have hlog_norm_le : |Real.log ‖σ α‖| ≤ (Module.finrank ℚ K : ℝ) * ((3 / 2 : ℝ) * Real.log A) := by
    have hm_le_d : ((minpoly ℚ α).natDegree : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast natDegree_minpoly_le_finrank α
    calc |Real.log ‖σ α‖|
        ≤ Real.log (TauCeti.mahlerMeasure α) := abs_log_norm_le_log_mahlerMeasure σ α hα0
      _ = ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α :=
          TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α
      _ ≤ ((minpoly ℚ α).natDegree : ℝ) * ((3 / 2 : ℝ) * Real.log A) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ (Module.finrank ℚ K : ℝ) * ((3 / 2 : ℝ) * Real.log A) :=
          mul_le_mul_of_nonneg_right hm_le_d (by positivity)
  have hpi_div : Real.pi / (Module.finrank ℚ K : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le hd_ge1R
  have hterm2 : ‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ) ≤ 5 * Real.log A := by
    have hdiv :
        ‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ) ≤
          ((Module.finrank ℚ K : ℝ) * ((3 / 2 : ℝ) * Real.log A) + Real.pi) /
            (Module.finrank ℚ K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hnorm_log, hlog_norm_le]) hd_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
    linarith [hdiv, hpi_div, Real.pi_lt_d2]
  have hterm3 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ 5 * Real.log A := by
    have h1 : (1 : ℝ) / (Module.finrank ℚ K : ℝ) ≤ 1 := div_le_self zero_le_one hd_ge1R
    linarith
  rw [NumberField.bakerModifiedHeight_def]
  exact max_le (by linarith) (max_le hterm2 hterm3)

private lemma pow_add_mul_le_succ_pow (u : ℕ) :
    ∀ k : ℕ, 1 ≤ k → u ^ k + k * u ^ (k - 1) ≤ (u + 1) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, pow_succ]
    have hk1 : k * u ^ (k - 1) * u = k * u ^ k := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    calc u ^ (k + 1) + (k + 1) * u ^ k
        = u ^ k * u + u ^ k + k * u ^ (k - 1) * u := by rw [pow_succ, hk1]; ring
      _ ≤ u ^ k * u + u ^ k + k * u ^ (k - 1) * u + k * u ^ (k - 1) := Nat.le_add_right _ _
      _ = (u ^ k + k * u ^ (k - 1)) * (u + 1) := by ring
      _ ≤ (u + 1) ^ k * (u + 1) := Nat.mul_le_mul_right _ ih

private lemma factorial_succ_le_two_mul_pow {u : ℕ} (hu : 1 ≤ u) :
    (u + 1).factorial ≤ 2 * u ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h2pow : 2 * u ^ u ≤ (u + 1) ^ u := by
      have h := pow_add_mul_le_succ_pow u u hu
      have hmul : u * u ^ (u - 1) = u ^ u := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hu]
      linarith
    have hstep : (u + 2) * u ^ u ≤ (u + 1) ^ (u + 1) := by
      calc (u + 2) * u ^ u
          ≤ (u + 1) * (2 * u ^ u) := by nlinarith
        _ ≤ (u + 1) * (u + 1) ^ u := Nat.mul_le_mul_left _ h2pow
        _ = (u + 1) ^ (u + 1) := by rw [pow_succ']
    calc (u + 1 + 1).factorial
        = (u + 2) * (u + 1).factorial := Nat.factorial_succ (u + 1)
      _ ≤ (u + 2) * (2 * u ^ u) := Nat.mul_le_mul_left _ ih
      _ = 2 * ((u + 2) * u ^ u) := by ring
      _ ≤ 2 * (u + 1) ^ (u + 1) := Nat.mul_le_mul_left _ hstep

private lemma bakerWustholzConst_mul_five_pow_lt {u d : ℕ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    NumberField.bakerWustholzConst u d * (5 : ℝ) ^ u <
      (16 * (u : ℝ) * (d : ℝ)) ^ (2 * (u + 2)) := by
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac : ((u + 1).factorial : ℝ) ≤ 2 * (u : ℝ) ^ u := by
    exact_mod_cast factorial_succ_le_two_mul_pow hu
  have hlog_lt : Real.log (2 * (u : ℝ) * (d : ℝ)) < 2 * (u : ℝ) * (d : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (u : ℝ) * (d : ℝ) by positivity)]
  have hstep1 :
      NumberField.bakerWustholzConst u d * (5 : ℝ) ^ u <
        18 * (2 * (u : ℝ) ^ u) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) *
          (2 * (u : ℝ) * (d : ℝ)) * (5 : ℝ) ^ u := by
    rw [NumberField.bakerWustholzConst_def]
    have hpre_pos :
        0 < 18 * ((u + 1).factorial : ℝ) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) := by
      positivity
    have hpre_le :
        18 * ((u + 1).factorial : ℝ) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) ≤
          18 * (2 * (u : ℝ) ^ u) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) := by
      gcongr
    have hmid :
        18 * ((u + 1).factorial : ℝ) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) *
            Real.log (2 * (u : ℝ) * (d : ℝ)) <
          18 * (2 * (u : ℝ) ^ u) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) *
            (2 * (u : ℝ) * (d : ℝ)) := by
      have hlog_pos : 0 < Real.log (2 * (u : ℝ) * (d : ℝ)) :=
        Real.log_pos (by nlinarith)
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hpre_le hlog_pos.le)
        (mul_lt_mul_of_pos_left hlog_lt (by positivity))
    exact mul_lt_mul_of_pos_right hmid (by positivity)
  have hrewrite :
      18 * (2 * (u : ℝ) ^ u) * (u : ℝ) ^ (u + 1) * (32 * (d : ℝ)) ^ (u + 2) *
          (2 * (u : ℝ) * (d : ℝ)) * (5 : ℝ) ^ u =
        73728 * (160 : ℝ) ^ u * (u : ℝ) ^ (2 * u + 2) * (d : ℝ) ^ (u + 3) := by
    have hu_pow : (u : ℝ) ^ u * (u : ℝ) ^ (u + 1) * (u : ℝ) = (u : ℝ) ^ (2 * u + 2) := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have hd_pow : (d : ℝ) ^ (u + 2) * (d : ℝ) = (d : ℝ) ^ (u + 3) := by
      rw [← pow_succ]
    have hnum_pow : (32 : ℝ) ^ (u + 2) * (5 : ℝ) ^ u = 1024 * (160 : ℝ) ^ u := by
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
      ring
    rw [mul_pow]
    calc 18 * (2 * (u : ℝ) ^ u) * (u : ℝ) ^ (u + 1) * ((32 : ℝ) ^ (u + 2) * (d : ℝ) ^ (u + 2)) *
            (2 * (u : ℝ) * (d : ℝ)) * (5 : ℝ) ^ u
        = 72 * ((32 : ℝ) ^ (u + 2) * (5 : ℝ) ^ u) *
            ((u : ℝ) ^ u * (u : ℝ) ^ (u + 1) * (u : ℝ)) * ((d : ℝ) ^ (u + 2) * (d : ℝ)) := by
          ring
      _ = 72 * (1024 * (160 : ℝ) ^ u) * (u : ℝ) ^ (2 * u + 2) * (d : ℝ) ^ (u + 3) := by
          rw [hnum_pow, hu_pow, hd_pow]
      _ = 73728 * (160 : ℝ) ^ u * (u : ℝ) ^ (2 * u + 2) * (d : ℝ) ^ (u + 3) := by ring
  have hrhs :
      (16 * (u : ℝ) * (d : ℝ)) ^ (2 * (u + 2)) =
        65536 * (256 : ℝ) ^ u * (u : ℝ) ^ (2 * u + 4) * (d : ℝ) ^ (2 * u + 4) := by
    have hexp : 2 * (u + 2) = 2 * u + 4 := by omega
    rw [hexp, mul_pow, mul_pow]
    have h16 : (16 : ℝ) ^ (2 * u + 4) = 65536 * (256 : ℝ) ^ u := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [h16]
  have hconst : 73728 * (160 : ℝ) ^ u ≤ 65536 * (256 : ℝ) ^ u := by
    have hu1 : u = u - 1 + 1 := by omega
    conv_lhs => rw [hu1, pow_succ]
    conv_rhs => rw [hu1, pow_succ]
    have hpow : (160 : ℝ) ^ (u - 1) ≤ (256 : ℝ) ^ (u - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 160 by norm_num) (u - 1)]
  have hu_le : (u : ℝ) ^ (2 * u + 2) ≤ (u : ℝ) ^ (2 * u + 4) :=
    pow_le_pow_right₀ huR (by omega)
  have hd_le : (d : ℝ) ^ (u + 3) ≤ (d : ℝ) ^ (2 * u + 4) :=
    pow_le_pow_right₀ hdR (by omega)
  have hle :
      73728 * (160 : ℝ) ^ u * (u : ℝ) ^ (2 * u + 2) * (d : ℝ) ^ (u + 3) ≤
        65536 * (256 : ℝ) ^ u * (u : ℝ) ^ (2 * u + 4) * (d : ℝ) ^ (2 * u + 4) := by
    gcongr
  linarith [hstep1, hrewrite, hrhs, hle]

private lemma abs_coeff_primitiveMinpoly_natCast (n j : ℕ) :
    |((TauCeti.primitiveMinpoly (n : ℚ)).coeff j : ℝ)| ≤ max 1 (n : ℝ) := by
  have hpoly : TauCeti.primitiveMinpoly (n : ℚ) = Polynomial.X - Polynomial.C (n : ℤ) := by
    simpa [Rat.den_natCast, Rat.num_natCast] using TauCeti.primitiveMinpoly_ratCast (F := ℚ) (n : ℚ)
  rw [hpoly]
  rcases j with _ | _ | j
  · simp
  · simp
  · simp [Polynomial.coeff_X, le_trans zero_le_one (le_max_left _ _)]

private lemma prime_dvd_univ_prod {u q : ℕ} (hq : q.Prime) (f : Fin u → ℕ)
    (hdvd : q ∣ ∏ i : Fin u, f i) : ∃ i : Fin u, q ∣ f i := by
  have hmem : ∀ s : Finset (Fin u), q ∣ ∏ i ∈ s, f i → ∃ i ∈ s, q ∣ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, imp_false]
      exact hq.not_dvd_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      rcases hq.dvd_mul.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨i, hi, hdi⟩ := ih h2
        exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩
  obtain ⟨i, -, hdi⟩ := hmem Finset.univ hdvd
  exact ⟨i, hdi⟩

private lemma linearForm_prime_log_ne_zero {u : ℕ} (p : Fin u → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (c : Fin u → ℤ) (hc : c ≠ 0) :
    (∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ)) ≠ 0 := by
  intro hzero
  have hexp : Real.exp (∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ)) = 1 := by
    rw [hzero, Real.exp_zero]
  have hprodR :
      (∏ i : Fin u, ((p i : ℝ) ^ (c i).toNat)) =
        (∏ i : Fin u, ((p i : ℝ) ^ (-c i).toNat)) := by
    have hterm : ∀ i : Fin u,
        Real.exp ((c i : ℝ) * Real.log (p i : ℝ)) =
          ((p i : ℝ) ^ (c i).toNat) / ((p i : ℝ) ^ (-c i).toNat) := by
      intro i
      have hpi_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
      rw [mul_comm, Real.exp_mul, Real.exp_log hpi_pos, Real.rpow_intCast]
      have hdecomp : c i = ((c i).toNat : ℤ) - ((-c i).toNat : ℤ) := by omega
      conv_lhs => rw [hdecomp, zpow_sub₀ hpi_pos.ne', zpow_natCast, zpow_natCast]
    rw [Real.exp_sum] at hexp
    simp only [hterm, Finset.prod_div_distrib] at hexp
    have hden_ne : (∏ i : Fin u, ((p i : ℝ) ^ (-c i).toNat)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
      exact_mod_cast (hp i).ne_zero
    exact (div_eq_one_iff_eq hden_ne).mp hexp
  have hprodN :
      (∏ i : Fin u, (p i) ^ (c i).toNat) = (∏ i : Fin u, (p i) ^ (-c i).toNat) := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    exact hprodR
  have hex_i : ∃ i : Fin u, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  obtain ⟨i₀, hci₀⟩ := hex_i
  rcases lt_or_gt_of_ne hci₀ with hneg | hpos
  · have hzero_pos : (c i₀).toNat = 0 := by omega
    have hdvd_rhs : p i₀ ∣ ∏ i : Fin u, (p i) ^ (-c i).toNat := by
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      exact dvd_pow_self (p i₀) (by omega)
    rw [← hprodN] at hdvd_rhs
    obtain ⟨j, hdj⟩ := prime_dvd_univ_prod (hp i₀) (fun i ↦ (p i) ^ (c i).toNat) hdvd_rhs
    have hpi_pj : p i₀ ∣ p j := (hp i₀).prime.dvd_of_dvd_pow hdj
    have hij : i₀ = j := hinj ((Nat.prime_dvd_prime_iff_eq (hp i₀) (hp j)).mp hpi_pj)
    subst hij
    rw [hzero_pos, pow_zero] at hdj
    exact (hp i₀).not_dvd_one hdj
  · have hzero_neg : (-c i₀).toNat = 0 := by omega
    have hdvd_lhs : p i₀ ∣ ∏ i : Fin u, (p i) ^ (c i).toNat := by
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      exact dvd_pow_self (p i₀) (by omega)
    rw [hprodN] at hdvd_lhs
    obtain ⟨j, hdj⟩ := prime_dvd_univ_prod (hp i₀) (fun i ↦ (p i) ^ (-c i).toNat) hdvd_lhs
    have hpi_pj : p i₀ ∣ p j := (hp i₀).prime.dvd_of_dvd_pow hdj
    have hij : i₀ = j := hinj ((Nat.prime_dvd_prime_iff_eq (hp i₀) (hp j)).mp hpi_pj)
    subst hij
    rw [hzero_neg, pow_zero] at hdj
    exact (hp i₀).not_dvd_one hdj

/-! ### General Baker–Wüstholz Lower Bound, Non-Vacuity, and Counterexample -/

/-- Repaired Baker–Wüstholz lower bound for a nonvanishing linear form in principal logarithms of
nonzero algebraic numbers in a number field `K` embedded in `ℂ`, with upper bounds `A i ≥ e` on the
coefficients of the primitive minimal polynomial of `α i` and `C ≥ e` on the integer coefficients
`|c i|`. -/
theorem baker_wustholz_general_lower_bound
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {u : ℕ} (hu : 1 ≤ u)
    (α : Fin u → K) (hα0 : ∀ i, α i ≠ 0)
    (A : Fin u → ℝ) (hAe : ∀ i, Real.exp 1 ≤ A i)
    (hA_bound : ∀ i j, |((TauCeti.primitiveMinpoly (α i)).coeff j : ℝ)| ≤ A i)
    (c : Fin u → ℤ) {C : ℝ} (hCe : Real.exp 1 ≤ C)
    (hC_bound : ∀ i, |(c i : ℝ)| ≤ C)
    (hΛ : NumberField.linearFormLog σ α c ≠ 0) :
    -((16 * (u : ℝ) * (Module.finrank ℚ K : ℝ)) ^ (2 * (u + 2)) *
        (∏ i : Fin u, Real.log (A i)) * Real.log C) <
      Real.log ‖NumberField.linearFormLog σ α c‖ := by
  have hbw := NumberField.bakerWustholz_linearForm_log σ hu α hα0 c hΛ
  have hd_ge1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hB_le_C : NumberField.bakerCoeffBound c ≤ C := by
    rw [NumberField.bakerCoeffBound_def]
    refine max_le hCe ?_
    have hne : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ (c i).natAbs)
    rw [hi]
    have habs : ((c i).natAbs : ℝ) = |(c i : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [habs]
    exact hC_bound i
  have hlogB_le_logC : Real.log (NumberField.bakerCoeffBound c) ≤ Real.log C :=
    Real.log_le_log (NumberField.bakerCoeffBound_pos c) hB_le_C
  have hlogC_pos : 0 < Real.log C :=
    lt_of_lt_of_le zero_lt_one (by
      have := Real.log_le_log (Real.exp_pos 1) hCe
      rwa [Real.log_exp] at this)
  have hlogA_ge1 : ∀ i : Fin u, 1 ≤ Real.log (A i) := fun i ↦ by
    have := Real.log_le_log (Real.exp_pos 1) (hAe i)
    rwa [Real.log_exp] at this
  have hprod_logA_pos : 0 < ∏ i : Fin u, Real.log (A i) :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (hlogA_ge1 i)
  have hprod_h :
      (∏ i : Fin u, NumberField.bakerModifiedHeight σ (α i)) ≤
        (5 : ℝ) ^ u * ∏ i : Fin u, Real.log (A i) := by
    calc (∏ i : Fin u, NumberField.bakerModifiedHeight σ (α i))
        ≤ ∏ i : Fin u, (5 * Real.log (A i)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ (α i))
            (fun i _ ↦ bakerModifiedHeight_le_five_mul_log σ (α i) (hα0 i) (hAe i) (hA_bound i))
      _ = (5 : ℝ) ^ u * ∏ i : Fin u, Real.log (A i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hconst_lt :
      NumberField.bakerWustholzConst u (Module.finrank ℚ K) * (5 : ℝ) ^ u <
        (16 * (u : ℝ) * (Module.finrank ℚ K : ℝ)) ^ (2 * (u + 2)) :=
    bakerWustholzConst_mul_five_pow_lt hu hd_ge1
  have hbound :
      NumberField.bakerWustholzConst u (Module.finrank ℚ K) *
          (∏ i : Fin u, NumberField.bakerModifiedHeight σ (α i)) *
          Real.log (NumberField.bakerCoeffBound c) <
        (16 * (u : ℝ) * (Module.finrank ℚ K : ℝ)) ^ (2 * (u + 2)) *
          (∏ i : Fin u, Real.log (A i)) * Real.log C := by
    have hstep1 :
        NumberField.bakerWustholzConst u (Module.finrank ℚ K) *
            (∏ i : Fin u, NumberField.bakerModifiedHeight σ (α i)) *
            Real.log (NumberField.bakerCoeffBound c) ≤
          (NumberField.bakerWustholzConst u (Module.finrank ℚ K) * (5 : ℝ) ^ u) *
            (∏ i : Fin u, Real.log (A i)) * Real.log C := by
      have h1 :
          NumberField.bakerWustholzConst u (Module.finrank ℚ K) *
              (∏ i : Fin u, NumberField.bakerModifiedHeight σ (α i)) ≤
            (NumberField.bakerWustholzConst u (Module.finrank ℚ K) * (5 : ℝ) ^ u) *
              (∏ i : Fin u, Real.log (A i)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod_h
          (NumberField.bakerWustholzConst_nonneg u (Module.finrank ℚ K))
      have hlogB_nonneg : 0 ≤ Real.log (NumberField.bakerCoeffBound c) :=
        le_trans zero_le_one (NumberField.one_le_log_bakerCoeffBound c)
      have hconst_nonneg :
          0 ≤ (NumberField.bakerWustholzConst u (Module.finrank ℚ K) * (5 : ℝ) ^ u) *
            (∏ i : Fin u, Real.log (A i)) :=
        mul_nonneg
          (mul_nonneg (NumberField.bakerWustholzConst_nonneg u (Module.finrank ℚ K))
            (by positivity))
          hprod_logA_pos.le
      exact mul_le_mul h1 hlogB_le_logC hlogB_nonneg hconst_nonneg
    have hstep2 :
        (NumberField.bakerWustholzConst u (Module.finrank ℚ K) * (5 : ℝ) ^ u) *
            (∏ i : Fin u, Real.log (A i)) * Real.log C <
          (16 * (u : ℝ) * (Module.finrank ℚ K : ℝ)) ^ (2 * (u + 2)) *
            (∏ i : Fin u, Real.log (A i)) * Real.log C := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hconst_lt hprod_logA_pos) hlogC_pos
    exact lt_of_le_of_lt hstep1 hstep2
  linarith

/-- Non-vacuity witness showing that all hypotheses of `baker_wustholz_general_lower_bound`
(together with `α i ≠ 1` and `c ≠ 0`) are jointly satisfiable. -/
theorem baker_wustholz_general_nonvacuous :
    ∃ (u : ℕ) (_ : 1 ≤ u) (α : Fin u → ℚ) (A : Fin u → ℝ) (c : Fin u → ℤ) (C : ℝ),
      (∀ i, α i ≠ 0) ∧ (∀ i, α i ≠ 1) ∧
      (∀ i, Real.exp 1 ≤ A i) ∧
      (∀ i j, |((TauCeti.primitiveMinpoly (α i)).coeff j : ℝ)| ≤ A i) ∧
      c ≠ 0 ∧ Real.exp 1 ≤ C ∧ (∀ i, |(c i : ℝ)| ≤ C) ∧
      NumberField.linearFormLog (Rat.castHom ℂ) α c ≠ 0 := by
  refine ⟨2, by omega, ![2, 3], ![3, 3], ![1, -1], 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.exp_one_lt_d9]
  · intro i j
    fin_cases i
    · have h := abs_coeff_primitiveMinpoly_natCast 2 j
      norm_num at h ⊢
      linarith
    · have h := abs_coeff_primitiveMinpoly_natCast 3 j
      norm_num at h ⊢
      linarith
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · linarith [Real.exp_one_lt_d9]
  · intro i; fin_cases i <;> norm_num
  · rw [NumberField.linearFormLog_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, map_ofNat]
    have h2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2)).symm
    have h3 : Complex.log (3 : ℂ) = (Real.log 3 : ℂ) :=
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 3)).symm
    rw [h2, h3, ← Complex.ofReal_neg, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by
      have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith)

/-- Counterexample showing that the hypotheses of the source paper's general Baker–Wüstholz lemma
without the nonvanishing condition `Λ ≠ 0` allow `Λ = 0` (e.g. `2 log 2 - log 4 = 0`). -/
theorem erratum_baker_missing_nonzero :
    let α : Fin 2 → ℚ := ![2, 4]
    let A : Fin 2 → ℝ := ![3, 4]
    let c : Fin 2 → ℤ := ![2, -1]
    let C : ℝ := 3
    (∀ i, α i ≠ 0) ∧ (∀ i, α i ≠ 1) ∧
      (∀ i, Real.exp 1 ≤ A i) ∧
      (∀ i j, |((TauCeti.primitiveMinpoly (α i)).coeff j : ℝ)| ≤ A i) ∧
      c ≠ 0 ∧ Real.exp 1 ≤ C ∧ (∀ i, |(c i : ℝ)| ≤ C) ∧
      NumberField.linearFormLog (Rat.castHom ℂ) α c = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.exp_one_lt_d9]
  · intro i j
    fin_cases i
    · have h := abs_coeff_primitiveMinpoly_natCast 2 j
      norm_num at h ⊢
      linarith
    · have h := abs_coeff_primitiveMinpoly_natCast 4 j
      norm_num at h ⊢
      linarith
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · linarith [Real.exp_one_lt_d9]
  · intro i; fin_cases i <;> norm_num
  · rw [NumberField.linearFormLog_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, map_ofNat]
    have h2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2)).symm
    have h4 : Complex.log (4 : ℂ) = (Real.log 4 : ℂ) :=
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4)).symm
    rw [h2, h4, show (2 : ℂ) * (Real.log 2 : ℂ) = ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_neg, ← Complex.ofReal_add]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [hlog4, add_neg_cancel, Complex.ofReal_zero]

/-! ### Prime-Logarithm Baker–Wüstholz Lower Bound -/

/-- Linear forms in natural logarithms of distinct primes satisfy an explicit Baker–Wüstholz lower
bound with an extra factor of `2` accommodating the possible appearance of the prime `2 < e`. -/
theorem special_baker_lower_bound {u : ℕ} (hu : 1 ≤ u) (p : Fin u → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (c : Fin u → ℤ) (hc : c ≠ 0) {C : ℝ} (hCe : Real.exp 1 ≤ C)
    (hC_bound : ∀ i, |(c i : ℝ)| ≤ C) :
    -(2 * (16 * (u : ℝ)) ^ (2 * (u + 2)) *
        (∏ i : Fin u, Real.log (p i : ℝ)) * Real.log C) <
      Real.log |∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ)| := by
  have hne : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ p hne
  let α : Fin u → ℚ := fun i ↦ (p i : ℚ)
  let A : Fin u → ℝ := fun i ↦ if i = i₀ then (p i : ℝ) ^ 2 else (p i : ℝ)
  have hα0 : ∀ i, α i ≠ 0 := fun i ↦ by
    dsimp only [α]
    exact_mod_cast (hp i).ne_zero
  have hAe : ∀ i, Real.exp 1 ≤ A i := by
    intro i
    dsimp only [A]
    split_ifs with hi
    · have h2 : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast (hp i).two_le
      nlinarith [Real.exp_one_lt_d9]
    · have hle : p i₀ ≤ p i := hi₀_min i (Finset.mem_univ i)
      have hne_p : p i₀ ≠ p i := fun h ↦ hi (hinj h).symm
      have h3 : (3 : ℝ) ≤ (p i : ℝ) := by
        have h2 : 2 ≤ p i₀ := (hp i₀).two_le
        exact_mod_cast (show 3 ≤ p i by omega)
      linarith [Real.exp_one_lt_d9]
  have hA_bound : ∀ i j, |((TauCeti.primitiveMinpoly (α i)).coeff j : ℝ)| ≤ A i := by
    intro i j
    have hbase := abs_coeff_primitiveMinpoly_natCast (p i) j
    have hpi_ge1 : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast (hp i).one_le
    have hmax : max (1 : ℝ) (p i : ℝ) = (p i : ℝ) := max_eq_right hpi_ge1
    rw [hmax] at hbase
    dsimp only [A]
    split_ifs
    · exact hbase.trans (by nlinarith)
    · exact hbase
  have hΛ_eq :
      NumberField.linearFormLog (Rat.castHom ℂ) α c =
        ((∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ) : ℝ) : ℂ) := by
    rw [NumberField.linearFormLog_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast : (Rat.castHom ℂ) (α i) = ((p i : ℝ) : ℂ) := by
      simp [α]
    rw [hcast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (p i : ℝ))]
    push_cast
    rfl
  have hΛ : NumberField.linearFormLog (Rat.castHom ℂ) α c ≠ 0 := by
    rw [hΛ_eq]
    exact Complex.ofReal_ne_zero.mpr (linearForm_prime_log_ne_zero p hp hinj c hc)
  have hgen := baker_wustholz_general_lower_bound (Rat.castHom ℂ) hu α hα0 A hAe hA_bound c hCe
    hC_bound hΛ
  have hprod_A : ∏ i : Fin u, Real.log (A i) = 2 * ∏ i : Fin u, Real.log (p i : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.log (A i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.log (p i : ℝ)) (Finset.mem_univ i₀)]
    have hAi₀ : Real.log (A i₀) = 2 * Real.log (p i₀ : ℝ) := by
      simp [A, Real.log_pow]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, Real.log (A i) =
          ∏ i ∈ Finset.univ.erase i₀, Real.log (p i : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [A, hne_i]
    rw [hAi₀, hrest, mul_assoc]
  have hnorm_Λ :
      ‖NumberField.linearFormLog (Rat.castHom ℂ) α c‖ =
        |∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ)| := by
    rw [hΛ_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [Module.finrank_self, Nat.cast_one, mul_one, hprod_A, hnorm_Λ] at hgen
  linarith

end Papers.arxiv_2512_06056
