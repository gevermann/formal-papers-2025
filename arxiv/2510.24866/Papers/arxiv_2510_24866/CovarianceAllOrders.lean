module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.DiagramExpansion
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.Combinatorics.Enumerative.BellComposition
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.Deriv.Comp

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Field
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# All-Orders Covariance of Tree-Level Amputated Connected Functions

Formalization of the all-orders covariance theorem for on-shell amputated tree-level connected
functions under arbitrary nonlinear field redefinitions (`counting.tex` Section 4.1,
`arXiv:2510.24866v3`, `CC BY 4.0`).

## Proof Method

Over any commutative `ℚ`-algebra `R`:
1. Embed `fSeries Γderiv z + C (X * C (z 1)) * gSeries Γderiv z` into `(R⟦X⟧)⟦Y⟧` via
   `polySeriesToDouble`, and lift `H := Γ₀.subst Ψ` and `Ψ := expGenSeries z` to `X(1 + Y)`
   via `shiftOnePlusY`.
2. With `Φ := -((Γ₂⁻¹ z₁⁻²) • fgSeriesY)` and `Ftilde := shiftOnePlusY H - (Γ₂ z₁ X) •
   shiftOnePlusY Ψ`, prove `d⁄dY Ftilde = C (C (Γ₂ * z₁ ^ 2) * X ^ 2) * (Y - Φ)`.
3. Solve `Y_star = T * Φ.subst Y_star` via `PowerSeries.implicitTreeSeries Φ` and telescope
   `n! * [X^n] evalOne (Ftilde.subst Y_star)` to `amputatedAmplitude` for `3 ≤ n`.
4. Use `evalOne (G.subst Y_star) = evalY (evalOne Y_star) G` to obtain
   `(d⁄dX Γ₀).subst W_star = C (Γ₂ * z₁) * X`, uniquely determining `W_star` and
   `evalOne (Ftilde.subst Y_star)` solely from `Γderiv` and `z 1`.

## Main declarations

- `polySeriesToDouble`, `shiftOnePlusY`, `evalOne`, `evalY`: bivariate series maps.
- `amputatedAmplitude_eq_linear`, `amputatedAmplitude_eq_z1_pow_mul`: algebraic covariance.
- `amputatedAmplitude_comp_eq_linear`, `amputatedAmplitude_comp_chain`: smooth covariance.
- `exists_covarianceAllOrders_witness`: rational (`n = 4, 5`) and smooth witnesses.
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. Bivariate Series Embeddings (`polySeriesToDouble` and `shiftOnePlusY`) -/

section BivariateEmbeddings

variable {R : Type*} [CommRing R]

private lemma sum_range_pair_le_eq_sum_antidiagonal {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : ℕ × ℕ → A) :
    (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
        if u + v ≤ n then f (u, v) else 0) =
      ∑ k ∈ Finset.range (n + 1), ∑ uv ∈ Finset.antidiagonal k, f uv := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (fun uv huv ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp huv).2)) f]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  exact ⟨fun ⟨_, huv⟩ ↦ huv, fun huv ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, huv⟩⟩

/-- Continuous bivariate embedding `PowerSeries (Polynomial R) →+* PowerSeries (PowerSeries R)`
swapping the outer `X`-variable and the inner polynomial `Y`-variable. -/
noncomputable def polySeriesToDouble :
    PowerSeries (Polynomial R) →+* PowerSeries (PowerSeries R) where
  toFun P := PowerSeries.mk fun l ↦ PowerSeries.mk fun d ↦ (PowerSeries.coeff d P).coeff l
  map_one' := by
    ext l d; by_cases hd : d = 0 <;> by_cases hl : l = 0 <;> simp [hd, hl, Polynomial.coeff_one]
  map_mul' P Q := by
    ext l d
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul, map_sum]
    rw [Finset.sum_comm]
  map_zero' := by ext l d; simp
  map_add' P Q := by ext l d; simp

/-- Definitional unfolding of `polySeriesToDouble`. -/
theorem polySeriesToDouble_def (P : PowerSeries (Polynomial R)) :
    polySeriesToDouble P =
      PowerSeries.mk fun l ↦ PowerSeries.mk fun d ↦ (PowerSeries.coeff d P).coeff l := by rfl

/-- `Y^l`-coefficient formula for `polySeriesToDouble`. -/
theorem coeff_polySeriesToDouble (P : PowerSeries (Polynomial R)) (l : ℕ) :
    PowerSeries.coeff l (polySeriesToDouble P) =
      PowerSeries.mk fun d ↦ (PowerSeries.coeff d P).coeff l := by
  rw [polySeriesToDouble_def, PowerSeries.coeff_mk]

/-- Double coefficient extraction for `polySeriesToDouble`. -/
@[simp]
theorem coeff_coeff_polySeriesToDouble (P : PowerSeries (Polynomial R)) (l d : ℕ) :
    PowerSeries.coeff d (PowerSeries.coeff l (polySeriesToDouble P)) =
      (PowerSeries.coeff d P).coeff l := by
  rw [coeff_polySeriesToDouble, PowerSeries.coeff_mk]

/-- Image under `polySeriesToDouble` of `PowerSeries.C (Polynomial.X * Polynomial.C c)`. -/
theorem polySeriesToDouble_C_X_mul_C (c : R) :
    polySeriesToDouble (PowerSeries.C (Polynomial.X * Polynomial.C c)) =
      PowerSeries.C (PowerSeries.C c) * PowerSeries.X := by
  ext l d
  rw [coeff_coeff_polySeriesToDouble, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases d with _ | d <;> rcases l with _ | _ | l <;> simp [mul_comm Polynomial.X]

/-- Shift ring homomorphism `PowerSeries R →+* PowerSeries (PowerSeries R)` representing
`P(X(1 + Y))` with outer variable `Y` and inner variable `X`. -/
noncomputable def shiftOnePlusY : PowerSeries R →+* PowerSeries (PowerSeries R) where
  toFun P :=
    PowerSeries.mk fun l ↦ PowerSeries.mk fun m ↦ (m.choose l : R) * PowerSeries.coeff m P
  map_one' := by ext l m; rcases m with _ | m <;> rcases l with _ | l <;> simp
  map_mul' P Q := by
    ext l m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hab, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_; push_cast; ring
  map_zero' := by ext l m; simp
  map_add' P Q := by ext l m; simp [mul_add]

/-- Definitional unfolding of `shiftOnePlusY`. -/
theorem shiftOnePlusY_def (P : PowerSeries R) :
    shiftOnePlusY P =
      PowerSeries.mk fun l ↦
        PowerSeries.mk fun m ↦ (m.choose l : R) * PowerSeries.coeff m P := by rfl

/-- `Y^l`-coefficient formula for `shiftOnePlusY`. -/
theorem coeff_shiftOnePlusY (P : PowerSeries R) (l : ℕ) :
    PowerSeries.coeff l (shiftOnePlusY P) =
      PowerSeries.mk fun m ↦ (m.choose l : R) * PowerSeries.coeff m P := by
  rw [shiftOnePlusY_def, PowerSeries.coeff_mk]

/-- Double coefficient extraction for `shiftOnePlusY`. -/
@[simp]
theorem coeff_coeff_shiftOnePlusY (P : PowerSeries R) (l m : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff l (shiftOnePlusY P)) =
      (m.choose l : R) * PowerSeries.coeff m P := by
  rw [coeff_shiftOnePlusY, PowerSeries.coeff_mk]

/-- At `Y = 0`, `shiftOnePlusY P` specializes to `P`. -/
@[simp]
theorem coeff_zero_shiftOnePlusY (P : PowerSeries R) :
    PowerSeries.coeff 0 (shiftOnePlusY P) = P := by
  rw [coeff_shiftOnePlusY]; ext m; simp

/-- Formal `Y`-derivative identity:
`d⁄dY (shiftOnePlusY P) = C PowerSeries.X * shiftOnePlusY (d⁄dX P)`. -/
theorem derivative_shiftOnePlusY (P : PowerSeries R) :
    PowerSeries.derivative (shiftOnePlusY P) =
      PowerSeries.C (PowerSeries.X : PowerSeries R) *
        shiftOnePlusY (PowerSeries.derivative P) := by
  ext l m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    show ((l : PowerSeries R) + 1) = PowerSeries.C ((l + 1 : ℕ) : R) by push_cast; simp,
    mul_comm _ (PowerSeries.C ((l + 1 : ℕ) : R)), PowerSeries.coeff_C_mul,
    coeff_coeff_shiftOnePlusY]
  cases m with
  | zero => simp
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_coeff_shiftOnePlusY, PowerSeries.coeff_derivative]
    have hch := congrArg (Nat.cast (R := R))
      (show (l + 1) * (r + 1).choose (l + 1) = (r + 1) * r.choose l by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq r l, mul_comm])
    push_cast at hch
    rw [← mul_assoc ((l + 1 : ℕ) : R), show ((l + 1 : ℕ) : R) = (l : R) + 1 by push_cast; rfl,
      hch]
    ring

end BivariateEmbeddings

/-! ### 2. `X`-Valuation, `evalOne`, and `evalY` -/

section EvalOneAndY

variable {R : Type*} [CommRing R]

private lemma coeff_lt_mul {f g : PowerSeries R} {a b : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0) (hg : ∀ j < b, PowerSeries.coeff j g = 0) :
    ∀ r < a + b, PowerSeries.coeff r (f * g) = 0 := fun r hr ↦ by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have huv' : uv.1 + uv.2 = r := Finset.mem_antidiagonal.mp huv
  by_cases h1 : uv.1 < a
  · rw [hf uv.1 h1, zero_mul]
  · rw [hg uv.2 (by omega), mul_zero]

private lemma coeff_lt_pow_of_const_zero {U : PowerSeries R} (hU : PowerSeries.coeff 0 U = 0)
    (l : ℕ) : ∀ j < l, PowerSeries.coeff j (U ^ l) = 0 := by
  induction l with
  | zero => intro j hj; omega
  | succ l ih =>
    rw [pow_succ]
    refine coeff_lt_mul (a := l) (b := 1) ih fun j hj ↦ ?_
    obtain rfl : j = 0 := (by omega); exact hU

private def HasConstXZero (F : PowerSeries (PowerSeries R)) : Prop :=
  ∀ l : ℕ, PowerSeries.coeff 0 (PowerSeries.coeff l F) = 0

private def HasDiagXVal (F : PowerSeries (PowerSeries R)) : Prop :=
  ∀ k j : ℕ, j < k → PowerSeries.coeff j (PowerSeries.coeff k F) = 0

private lemma coeff_lt_pow_of_hasConstXZero {Φ : PowerSeries (PowerSeries R)}
    (hΦ : HasConstXZero Φ) (m l : ℕ) :
    ∀ j < m, PowerSeries.coeff j (PowerSeries.coeff l (Φ ^ m)) = 0 := by
  induction m generalizing l with
  | zero => intro j hj; omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]; intro j hj; rw [map_sum]
    refine Finset.sum_eq_zero fun uv _ ↦ coeff_lt_mul (a := m) (b := 1) (ih uv.1)
      (fun r hr ↦ by obtain rfl : r = 0 := (by omega); exact hΦ uv.2) j hj

private lemma hasDiagXVal_pow {A : PowerSeries (PowerSeries R)} (hA : HasDiagXVal A) (d : ℕ) :
    HasDiagXVal (A ^ d) := by
  induction d with
  | zero => intro k j hj; cases k with | zero => omega | succ k => simp
  | succ d ih =>
    intro k j hj; rw [pow_succ, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huv' : uv.1 + uv.2 = k := Finset.mem_antidiagonal.mp huv
    exact coeff_lt_mul (a := uv.1) (b := uv.2) (ih uv.1) (hA uv.2) j (by omega)

private lemma hasDiagXVal_implicitTreeSeries [Algebra ℚ R] (Φ : PowerSeries (PowerSeries R))
    (hΦ : HasConstXZero Φ) : HasDiagXVal (PowerSeries.implicitTreeSeries Φ) := by
  intro k j hj
  cases k with
  | zero => omega
  | succ m =>
    have hc :=
      congrArg (PowerSeries.coeff j) (PowerSeries.nsmul_coeff_succ_implicitTreeSeries Φ m)
    rw [nsmul_eq_mul, ← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul,
      coeff_lt_pow_of_hasConstXZero hΦ (m + 1) m j hj] at hc
    have hmul := congrArg (algebraMap ℚ R (1 / (m + 1 : ℚ)) * ·) hc
    rwa [mul_zero, ← mul_assoc, show ((m + 1 : ℕ) : R) = algebraMap ℚ R (m + 1 : ℚ) by simp,
      ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul] at hmul

private lemma sum_diag_mul_eq (a b c : ℕ → PowerSeries R)
    (ha : ∀ k j, j < k → PowerSeries.coeff j (a k) = 0)
    (hb : ∀ k j, j < k → PowerSeries.coeff j (b k) = 0)
    (hc : ∀ k, c k = ∑ uv ∈ Finset.antidiagonal k, a uv.1 * b uv.2) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (c k)) =
      PowerSeries.coeff n
        ((PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (a k)) *
          (PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (b k))) := by
  rw [PowerSeries.coeff_mul]
  have hLHS :
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (c k)) =
        ∑ ij ∈ Finset.antidiagonal n, ∑ k ∈ Finset.range (n + 1), ∑ uv ∈ Finset.antidiagonal k,
          PowerSeries.coeff ij.1 (a uv.1) * PowerSeries.coeff ij.2 (b uv.2) := by
    rw [← Finset.sum_comm (s := Finset.range (n + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc k, map_sum]; simp_rw [PowerSeries.coeff_mul]; exact Finset.sum_comm
  rw [hLHS]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have h1 : (∑ k ∈ Finset.range (n + 1), ∑ uv ∈ Finset.antidiagonal k,
        PowerSeries.coeff ij.1 (a uv.1) * PowerSeries.coeff ij.2 (b uv.2)) =
      ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
        PowerSeries.coeff ij.1 (a u) * PowerSeries.coeff ij.2 (b v) := by
    rw [← sum_range_pair_le_eq_sum_antidiagonal]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with huv
    · rfl
    · by_cases hu : ij.1 < u
      · simp [ha u ij.1 hu]
      · simp [hb v ij.2 (by omega)]
  refine h1.trans (Eq.symm ?_)
  simp only [PowerSeries.coeff_mk, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun u hu hnot ↦
    Finset.sum_eq_zero fun v _ ↦ by
      rw [Finset.mem_range] at hu hnot; simp [ha u ij.1 (by omega)]).trans
    (Finset.sum_congr rfl fun u _ ↦
      Finset.sum_subset (Finset.range_mono (by omega)) fun v hv hnot ↦ by
        rw [Finset.mem_range] at hv hnot; simp [hb v ij.2 (by omega)])

/-- Diagonal evaluation `T ↦ 1` on `PowerSeries (PowerSeries R)`, well-defined on all series
whose `T^k`-coefficient has `X`-valuation at least `k`. -/
noncomputable def evalOne (S : PowerSeries (PowerSeries R)) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k S)

/-- Definitional unfolding of `evalOne`. -/
theorem evalOne_def (S : PowerSeries (PowerSeries R)) :
    evalOne S =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k S) := by rfl

/-- `n`-th coefficient formula for `evalOne`. -/
@[simp]
theorem coeff_evalOne (n : ℕ) (S : PowerSeries (PowerSeries R)) :
    PowerSeries.coeff n (evalOne S) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k S) := by
  rw [evalOne_def, PowerSeries.coeff_mk]

private lemma evalOne_mul {A B : PowerSeries (PowerSeries R)}
    (hA : HasDiagXVal A) (hB : HasDiagXVal B) : evalOne (A * B) = evalOne A * evalOne B := by
  ext n; rw [coeff_evalOne, evalOne_def, evalOne_def]
  exact sum_diag_mul_eq (fun k ↦ PowerSeries.coeff k A) (fun k ↦ PowerSeries.coeff k B)
    (fun k ↦ PowerSeries.coeff k (A * B)) hA hB (fun k ↦ PowerSeries.coeff_mul k A B) n

private lemma evalOne_pow {A : PowerSeries (PowerSeries R)} (hA : HasDiagXVal A) (d : ℕ) :
    evalOne (A ^ d) = evalOne A ^ d := by
  induction d with
  | zero =>
    ext n; rw [pow_zero, pow_zero, coeff_evalOne, Finset.sum_eq_single 0
      (fun k _ hk ↦ by simp [hk]) (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
    simp
  | succ d ih => rw [pow_succ, pow_succ, evalOne_mul (hasDiagXVal_pow hA d) hA, ih]

private lemma coeff_zero_implicitTreeSeries (Φ : PowerSeries (PowerSeries R)) :
    PowerSeries.coeff 0 (PowerSeries.implicitTreeSeries Φ) = 0 := by
  have h := PowerSeries.constantCoeff_implicitTreeSeries Φ
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

private lemma evalOne_implicitTreeSeries [Algebra ℚ R] (Φ : PowerSeries (PowerSeries R))
    (hΦ : HasConstXZero Φ) :
    evalOne (PowerSeries.implicitTreeSeries Φ) =
      evalOne (Φ.subst (PowerSeries.implicitTreeSeries Φ)) := by
  let Ys := PowerSeries.implicitTreeSeries Φ
  have hYs : Ys = PowerSeries.X * Φ.subst Ys := PowerSeries.implicitTreeSeries_eq_X_mul_subst Φ
  have hYs0 : PowerSeries.constantCoeff Ys = 0 := PowerSeries.constantCoeff_implicitTreeSeries Φ
  have hYs_val : HasDiagXVal Ys := hasDiagXVal_implicitTreeSeries Φ hΦ
  have hSn : ∀ n, PowerSeries.coeff n (PowerSeries.coeff n (Φ.subst Ys)) = 0 := fun n ↦ by
    rw [PowerSeries.coeff_subst_eq_sum_range Φ hYs0 n, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [smul_eq_mul]
    exact coeff_lt_mul (a := 1) (b := n)
      (fun r hr ↦ by obtain rfl : r = 0 := (by omega); exact hΦ d)
      (hasDiagXVal_pow hYs_val d n) n (by omega)
  ext n; rw [coeff_evalOne, coeff_evalOne, Finset.sum_range_succ', Finset.sum_range_succ,
    coeff_zero_implicitTreeSeries, map_zero, add_zero, hSn n, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hck := congrArg (PowerSeries.coeff (k + 1)) hYs
  rw [PowerSeries.coeff_succ_X_mul] at hck
  change PowerSeries.coeff n (PowerSeries.coeff (k + 1) Ys) = _; rw [hck]

/-- Evaluation ring homomorphism `PowerSeries (PowerSeries R) →+* PowerSeries R` sending the
outer variable `Y` to `U : PowerSeries R` whenever `PowerSeries.coeff 0 U = 0`. -/
noncomputable def evalY (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0) :
    PowerSeries (PowerSeries R) →+* PowerSeries R where
  toFun G :=
    PowerSeries.mk fun n ↦
      ∑ l ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff l G * U ^ l)
  map_one' := by
    ext n; rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0 (fun l _ hl ↦ by simp [hl])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
    simp
  map_mul' A B := by
    ext n; rw [PowerSeries.coeff_mk]
    exact sum_diag_mul_eq (fun k ↦ PowerSeries.coeff k A * U ^ k)
      (fun k ↦ PowerSeries.coeff k B * U ^ k) (fun k ↦ PowerSeries.coeff k (A * B) * U ^ k)
      (fun k j hj ↦ coeff_lt_mul (a := 0) (b := k) (fun _ h ↦ by omega)
        (coeff_lt_pow_of_const_zero hU k) j (by omega))
      (fun k j hj ↦ coeff_lt_mul (a := 0) (b := k) (fun _ h ↦ by omega)
        (coeff_lt_pow_of_const_zero hU k) j (by omega))
      (fun k ↦ by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        rw [← Finset.mem_antidiagonal.mp huv, pow_add]; ring) n
  map_zero' := by ext n; simp
  map_add' A B := by ext n; simp [add_mul, Finset.sum_add_distrib]

/-- Definitional unfolding of `evalY`. -/
theorem evalY_def (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0)
    (G : PowerSeries (PowerSeries R)) :
    evalY U hU G =
      PowerSeries.mk fun n ↦
        ∑ l ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff l G * U ^ l) := by
  rfl

/-- `n`-th coefficient formula for `evalY`. -/
@[simp]
theorem coeff_evalY (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0)
    (G : PowerSeries (PowerSeries R)) (n : ℕ) :
    PowerSeries.coeff n (evalY U hU G) =
      ∑ l ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff l G * U ^ l) := by
  rw [evalY_def, PowerSeries.coeff_mk]

/-- Evaluating a constant series `C f` under `evalY` recovers `f`. -/
@[simp]
theorem evalY_C (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0) (f : PowerSeries R) :
    evalY U hU (PowerSeries.C f) = f := by
  ext n; rw [coeff_evalY, Finset.sum_eq_single 0
    (fun l _ hl ↦ by
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), zero_mul, map_zero])
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0),
    PowerSeries.coeff_zero_C, pow_zero, mul_one]

/-- Evaluating the outer indeterminate `Y` under `evalY U` yields `U`. -/
@[simp]
theorem evalY_X (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0) :
    evalY U hU PowerSeries.X = U := by
  ext n
  cases n with
  | zero =>
    rw [coeff_evalY, Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X, zero_mul,
      map_zero, hU]
  | succ n =>
    rw [coeff_evalY, Finset.sum_eq_single 1
      (fun l _ hl ↦ by
        rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), zero_mul, map_zero])
      (fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1),
      PowerSeries.coeff_one_X, pow_one, one_mul]

private lemma evalOne_subst_implicitTreeSeries [Algebra ℚ R] (Φ : PowerSeries (PowerSeries R))
    (hΦ : HasConstXZero Φ) (G : PowerSeries (PowerSeries R)) :
    let Ys := PowerSeries.implicitTreeSeries Φ
    let Us := evalOne Ys
    have hUs : PowerSeries.coeff 0 Us = 0 := by
      dsimp only [Us, Ys]
      rw [coeff_evalOne, Finset.sum_range_one, coeff_zero_implicitTreeSeries, map_zero]
    evalOne (G.subst Ys) = evalY Us hUs G := by
  intro Ys Us hUs
  have hYs0 : PowerSeries.constantCoeff Ys = 0 := PowerSeries.constantCoeff_implicitTreeSeries Φ
  have hYs_val : HasDiagXVal Ys := hasDiagXVal_implicitTreeSeries Φ hΦ
  ext n; rw [coeff_evalOne, coeff_evalY]
  have hLHS :
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k (G.subst Ys))) =
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          PowerSeries.coeff n (PowerSeries.coeff l G * PowerSeries.coeff k (Ys ^ l)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_subst_eq_sum_range G hYs0 k, map_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl hnot
    rw [PowerSeries.coeff_of_lt_order k ((Nat.cast_lt.mpr (by omega)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero l hYs0)), smul_zero, map_zero]
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← evalOne_pow hYs_val l, PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [← Finset.mul_sum, coeff_evalOne]; congr 1; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  exact hasDiagXVal_pow hYs_val l k ij.2 (by omega)

private lemma evalY_shiftOnePlusY (U : PowerSeries R) (hU : PowerSeries.coeff 0 U = 0)
    (P : PowerSeries R) :
    evalY U hU (shiftOnePlusY P) = P.subst (PowerSeries.X * (1 + U)) := by
  have hXU0 : PowerSeries.constantCoeff (PowerSeries.X * (1 + U)) = 0 := by simp
  ext n; rw [coeff_evalY, PowerSeries.coeff_subst_eq_sum_range P hXU0 n]
  have hLHS :
      (∑ l ∈ Finset.range (n + 1),
          PowerSeries.coeff n (PowerSeries.coeff l (shiftOnePlusY P) * U ^ l)) =
        ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          (m.choose l : R) * PowerSeries.coeff m P *
            PowerSeries.coeff n (PowerSeries.X ^ m * U ^ l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [coeff_coeff_shiftOnePlusY, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), mul_assoc]
  have hRHS :
      (∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m P • PowerSeries.coeff n ((PowerSeries.X * (1 + U)) ^ m)) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (m.choose l : R) * PowerSeries.coeff m P *
            PowerSeries.coeff n (PowerSeries.X ^ m * U ^ l) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, mul_pow, add_comm 1 U, add_pow, Finset.mul_sum, map_sum, Finset.mul_sum]
    have hterm : ∀ l,
        PowerSeries.coeff m P * PowerSeries.coeff n
            (PowerSeries.X ^ m * (U ^ l * 1 ^ (m - l) * (m.choose l : PowerSeries R))) =
          (m.choose l : R) * PowerSeries.coeff m P *
            PowerSeries.coeff n (PowerSeries.X ^ m * U ^ l) := fun l ↦ by
      rw [one_pow, mul_one, ← map_natCast (PowerSeries.C (R := R)),
        show PowerSeries.X ^ m * (U ^ l * PowerSeries.C (m.choose l : R)) =
          PowerSeries.C (m.choose l : R) * (PowerSeries.X ^ m * U ^ l) by ring,
        PowerSeries.coeff_C_mul]; ring
    simp_rw [hterm]
    by_cases hmn : m ≤ n
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
      rw [Finset.mem_range] at hl hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
      rw [Finset.mem_range] at hl hnot
      rw [coeff_lt_mul (a := m) (b := l)
        (fun r hr ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega)])
        (coeff_lt_pow_of_const_zero hU l) n (by omega), mul_zero]
  rw [hLHS, hRHS, Finset.sum_comm]

end EvalOneAndY

/-! ### 3. Generating Series Identity and Telescoping Reduction -/

section TelescopingReduction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable def gammaZeroSeries (Γderiv : ℕ → R) : PowerSeries R :=
  PowerSeries.expGenSeries (fun r ↦ if r = 1 then 0 else Γderiv r)

private noncomputable def psiSeries (z : ℕ → R) : PowerSeries R :=
  PowerSeries.expGenSeries z

private noncomputable def compHSeries (Γderiv z : ℕ → R) : PowerSeries R :=
  (gammaZeroSeries Γderiv).subst (psiSeries z)

private noncomputable def fgSeries (Γderiv z : ℕ → R) : PowerSeries (Polynomial R) :=
  fSeries Γderiv z + PowerSeries.C (Polynomial.X * Polynomial.C (z 1)) * gSeries Γderiv z

private noncomputable def phiSeries (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) : PowerSeries (PowerSeries R) :=
  -(PowerSeries.C (PowerSeries.C ((↑(hG2.unit⁻¹) : R) * (↑(hz1.unit⁻¹) : R) ^ 2)) *
    polySeriesToDouble (fgSeries Γderiv z))

private noncomputable def fTildeSeries (Γderiv z : ℕ → R) : PowerSeries (PowerSeries R) :=
  shiftOnePlusY (compHSeries Γderiv z) -
    PowerSeries.C (PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X) * shiftOnePlusY (psiSeries z)

private lemma derivative_C_mul_ps {S : Type*} [CommSemiring S] (c : S) (F : PowerSeries S) :
    PowerSeries.derivative (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative F := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, mul_assoc]

private lemma factorial_mul_inv_factorial_rat (m : ℕ) :
    (m.factorial : R) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]

private lemma inv_factorial_succ_mul_right (m : ℕ) :
    algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * ((m : R) + 1) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
  rw [show (m : R) + 1 = ((m + 1 : ℕ) : R) by push_cast; rfl,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ]; push_cast; field_simp

private lemma coeff_compHSeries_one (Γderiv z : ℕ → R) :
    PowerSeries.coeff 1 (compHSeries Γderiv z) = 0 := by
  have h := PowerSeries.coeff_subst_expGenSeries (gammaZeroSeries Γderiv) z 1
  rw [Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [compHSeries, psiSeries, gammaZeroSeries, Combinatorics.incompleteBellPoly_succ_zero]
    using h

private lemma factorial_mul_coeff_compHSeries (Γderiv z : ℕ → R) (hvac : Γderiv 1 = 0) (m : ℕ) :
    (m.factorial : R) * PowerSeries.coeff m (compHSeries Γderiv z) =
      transformed1PI Γderiv z m := by
  rw [compHSeries, psiSeries, PowerSeries.coeff_subst_expGenSeries]
  cases m with
  | zero => simp [gammaZeroSeries]
  | succ m =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1))]
    simp only [gammaZeroSeries, PowerSeries.coeff_expGenSeries_zero, mul_zero, zero_mul, zero_add,
      show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext; simp, transformed1PI_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, factorial_mul_inv_factorial_rat,
      one_mul]
    by_cases hk0 : k' = 0
    · subst hk0; simp [hvac]
    · simp [hk0]

private lemma coeff_compHSeries_of_vac (Γderiv z : ℕ → R) (hvac : Γderiv 1 = 0) (m : ℕ) :
    PowerSeries.coeff m (compHSeries Γderiv z) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * transformed1PI Γderiv z m := by
  have h := congrArg (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * ·)
    (factorial_mul_coeff_compHSeries Γderiv z hvac m)
  rwa [← mul_assoc, mul_comm (algebraMap ℚ R _), factorial_mul_inv_factorial_rat, one_mul] at h

private lemma coeff_zero_fPoly (Γderiv z : ℕ → R) (M : ℕ) : (fPoly Γderiv z M).coeff 0 = 0 := by
  rw [fPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := (Finset.mem_Icc.mp hi).1
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]

private lemma coeff_zero_gPoly (Γderiv z : ℕ → R) (M : ℕ) : (gPoly Γderiv z M).coeff 0 = 0 := by
  rw [gPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := (Finset.mem_Icc.mp hi).1
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]

private lemma coeff_fgSeries_zero (Γderiv z : ℕ → R) :
    PowerSeries.coeff 0 (fgSeries Γderiv z) = 0 := by
  rw [fgSeries, map_add, PowerSeries.coeff_C_mul,
    ← coeff_coe_fPoly Γderiv z (M := 0) (d := 0) le_rfl,
    ← coeff_coe_gPoly Γderiv z (M := 0) (d := 0) le_rfl, Polynomial.coeff_coe,
    Polynomial.coeff_coe, coeff_zero_fPoly, coeff_zero_gPoly, mul_zero, add_zero]

private lemma coeff_fgSeries_succ (Γderiv z : ℕ → R) (i : ℕ) :
    PowerSeries.coeff (i + 1) (fgSeries Γderiv z) =
      Polynomial.C (algebraMap ℚ R (((i + 2).factorial : ℚ)⁻¹) * tildeA Γderiv z (i + 2)) *
          (Polynomial.X + 1) ^ (i + 2) +
        (Polynomial.X * Polynomial.C (z 1)) *
          (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 2)) *
            (Polynomial.X + 1) ^ (i + 1)) := by
  rw [fgSeries, map_add, PowerSeries.coeff_C_mul]
  have hf := coeff_coe_fPoly Γderiv z (M := i + 1) (d := i + 1) le_rfl
  have hg := coeff_coe_gPoly Γderiv z (M := i + 1) (d := i + 1) le_rfl
  rw [Polynomial.coeff_coe, fPoly_def, Polynomial.finsetSum_coeff] at hf
  rw [Polynomial.coeff_coe, gPoly_def, Polynomial.finsetSum_coeff] at hg
  simp_rw [Polynomial.coeff_C_mul_X_pow] at hf hg
  have hs : ∀ g : ℕ → Polynomial R,
      (∑ j ∈ Finset.Icc 1 (i + 1), if i + 1 = j then g j else 0) = g (i + 1) := fun g ↦ by
    rw [Finset.sum_eq_single (i + 1) (fun _ _ h ↦ ite_eq_right_iff.mpr (fun e ↦ absurd e.symm h))
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, le_rfl⟩) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  rw [← hf, ← hg, hs, hs]

private lemma hasConstXZero_phiSeries (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) : HasConstXZero (phiSeries Γderiv z hz1 hG2) := fun l ↦ by
  rw [phiSeries, map_neg, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_coeff_polySeriesToDouble, coeff_fgSeries_zero, Polynomial.coeff_zero, mul_zero,
    neg_zero]

private lemma derivative_fTildeSeries (Γderiv z : ℕ → R) (hvac : Γderiv 1 = 0)
    (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) :
    PowerSeries.derivative (fTildeSeries Γderiv z) =
      PowerSeries.C (PowerSeries.C (Γderiv 2 * z 1 ^ 2) * PowerSeries.X ^ 2) *
        (PowerSeries.X - phiSeries Γderiv z hz1 hG2) := by
  have hc0 : PowerSeries.C (PowerSeries.C (Γderiv 2 * z 1) * (PowerSeries.X : PowerSeries R)) *
      (PowerSeries.C (PowerSeries.X : PowerSeries R) *
        shiftOnePlusY (PowerSeries.derivative (psiSeries z))) =
      PowerSeries.C (PowerSeries.C (Γderiv 2 * z 1) * (PowerSeries.X : PowerSeries R) ^ 2) *
        shiftOnePlusY (PowerSeries.derivative (psiSeries z)) := by
    rw [← mul_assoc, ← map_mul]; congr 2; ring
  rw [fTildeSeries, map_sub, derivative_C_mul_ps, derivative_shiftOnePlusY,
    derivative_shiftOnePlusY, hc0]
  have hunit : (Γderiv 2 * z 1 ^ 2) * ((↑(hG2.unit⁻¹) : R) * (↑(hz1.unit⁻¹) : R) ^ 2) = 1 := by
    rw [show (Γderiv 2 * z 1 ^ 2) * ((↑(hG2.unit⁻¹) : R) * (↑(hz1.unit⁻¹) : R) ^ 2) =
      (Γderiv 2 * ↑(hG2.unit⁻¹)) * (z 1 * ↑(hz1.unit⁻¹)) ^ 2 by ring,
      hG2.mul_val_inv, hz1.mul_val_inv, one_pow, mul_one]
  have hX2_lt : ∀ (c : R) (f : PowerSeries R) {r : ℕ}, r < 2 →
      PowerSeries.coeff r (PowerSeries.C c * PowerSeries.X ^ 2 * f) = 0 := fun c f r hr ↦ by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega), mul_zero]
  ext l r
  rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, map_sub]
  rcases r with _ | _ | i
  · rw [PowerSeries.coeff_zero_X_mul, zero_sub, hX2_lt _ _ (by omega), neg_zero,
      hX2_lt _ _ (by omega)]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_coeff_shiftOnePlusY, PowerSeries.coeff_derivative,
      coeff_compHSeries_one, zero_mul, mul_zero, zero_sub, hX2_lt _ _ (by omega), neg_zero,
      hX2_lt _ _ (by omega)]
  · rw [show i + 1 + 1 = i + 2 by omega, PowerSeries.coeff_succ_X_mul,
      mul_assoc (PowerSeries.C (Γderiv 2 * z 1)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ i + 2) h),
      Nat.add_sub_cancel, coeff_coeff_shiftOnePlusY, PowerSeries.coeff_derivative,
      coeff_coeff_shiftOnePlusY, PowerSeries.coeff_derivative,
      mul_assoc (PowerSeries.C (Γderiv 2 * z 1 ^ 2)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ i + 2) h),
      Nat.add_sub_cancel]
    cases i with
    | zero =>
      have hH2 : PowerSeries.coeff 2 (compHSeries Γderiv z) * ((1 : R) + 1) =
          Γderiv 2 * z 1 ^ 2 := by
        have h2q : algebraMap ℚ R ((Nat.factorial 2 : ℚ)⁻¹) * ((1 : R) + 1) = 1 := by
          rw [← map_one (algebraMap ℚ R), ← map_add, ← map_mul]; norm_num [Nat.factorial]
        rw [coeff_compHSeries_of_vac Γderiv z hvac 2, transformed1PI_two_of_vac z hvac,
          mul_right_comm (algebraMap ℚ R _), h2q, one_mul, mul_comm]
      have hPsi1 : PowerSeries.coeff 1 (psiSeries z) * ((0 : R) + 1) = z 1 := by simp [psiSeries]
      simp only [Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_zero]
      rw [hH2, hPsi1, map_sub, hasConstXZero_phiSeries Γderiv z hz1 hG2 l, sub_zero,
        PowerSeries.coeff_X]
      rcases l with _ | _ | l
      · simp; ring
      · simp
      · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < l + 2)]
    | succ i' =>
      set i : ℕ := i' + 1
      have hLHS1 : PowerSeries.coeff (i + 2) (compHSeries Γderiv z) * (((i + 1 : ℕ) : R) + 1) =
          algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * transformed1PI Γderiv z (i + 2) := by
        rw [coeff_compHSeries_of_vac Γderiv z hvac (i + 2), show i + 2 = (i + 1) + 1 from rfl,
          mul_right_comm, inv_factorial_succ_mul_right (i + 1)]
      have hLHS2 : PowerSeries.coeff (i + 1) (psiSeries z) * ((i : R) + 1) =
          algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * z (i + 1) := by
        rw [psiSeries, PowerSeries.coeff_expGenSeries_succ, mul_right_comm,
          inv_factorial_succ_mul_right i]
      have hXi : PowerSeries.coeff i
          (PowerSeries.coeff l (PowerSeries.X : PowerSeries (PowerSeries R))) = 0 := by
        rw [PowerSeries.coeff_X]; split_ifs <;> simp [i]
      rw [show i + 1 + 1 = i + 2 by omega, hLHS1, hLHS2, map_sub, hXi, zero_sub, phiSeries,
        map_neg, map_neg, neg_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        coeff_coeff_polySeriesToDouble, show i = i' + 1 from rfl, coeff_fgSeries_succ Γderiv z i',
        ← show i = i' + 1 from rfl, ← mul_assoc (Γderiv 2 * z 1 ^ 2), hunit, one_mul,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow,
        mul_assoc Polynomial.X, tildeA_def, hvac, zero_mul, sub_zero, bCoeff_def,
        show i + 1 + 1 = i + 2 by omega]
      have hinv_eq := inv_factorial_succ_mul_right (R := R) i
      rw [show (i : R) + 1 = ((i + 1 : ℕ) : R) by push_cast; rfl] at hinv_eq
      cases l with
      | zero =>
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
        rw [← hinv_eq]; dsimp only [i]; push_cast; ring
      | succ l' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_add_one_pow]
        have hch := congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ i l')
        push_cast at hch
        rw [← hinv_eq, hch, Nat.succ_eq_add_one]; dsimp only [i]; push_cast; ring

private lemma coeff_fgSeries_pow_eq_fgPoly (Γderiv z : ℕ → R) {M k d : ℕ}
    (hd : d - k + 1 ≤ M) :
    PowerSeries.coeff d (fgSeries Γderiv z ^ k) =
      ((fPoly Γderiv z M +
          Polynomial.C (Polynomial.X * Polynomial.C (z 1)) * gPoly Γderiv z M) ^ k).coeff d := by
  let Fp : PowerSeries (Polynomial R) := fPoly Γderiv z M
  let Gp : PowerSeries (Polynomial R) := gPoly Γderiv z M
  have hFp0 : PowerSeries.coeff 0 Fp = 0 := by rw [Polynomial.coeff_coe, coeff_zero_fPoly]
  have hGp0 : PowerSeries.coeff 0 Gp = 0 := by rw [Polynomial.coeff_coe, coeff_zero_gPoly]
  have hFs0 : PowerSeries.coeff 0 (fSeries Γderiv z) = 0 := by
    rw [← coeff_coe_fPoly Γderiv z (M := 0) (d := 0) le_rfl,
      Polynomial.coeff_coe, coeff_zero_fPoly]
  have hGs0 : PowerSeries.coeff 0 (gSeries Γderiv z) = 0 := by
    rw [← coeff_coe_gPoly Γderiv z (M := 0) (d := 0) le_rfl,
      Polynomial.coeff_coe, coeff_zero_gPoly]
  have hbin : ∀ A B : PowerSeries (Polynomial R),
      (A + PowerSeries.C (Polynomial.X * Polynomial.C (z 1)) * B) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((Polynomial.X * Polynomial.C (z 1)) ^ j *
              (k.choose j : Polynomial R)) * (A ^ (k - j) * B ^ j) := fun A B ↦ by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_natCast (PowerSeries.C (R := Polynomial R))]
    calc _ = (PowerSeries.C ((Polynomial.X * Polynomial.C (z 1)) ^ j) *
            PowerSeries.C (k.choose j : Polynomial R)) * (A ^ (k - j) * B ^ j) := by ring
      _ = _ := by rw [← map_mul]
  rw [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C, fgSeries]
  change PowerSeries.coeff d ((fSeries Γderiv z +
    PowerSeries.C (Polynomial.X * Polynomial.C (z 1)) * gSeries Γderiv z) ^ k) =
    PowerSeries.coeff d ((Fp + PowerSeries.C (Polynomial.X * Polynomial.C (z 1)) * Gp) ^ k)
  rw [hbin, hbin, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < k - j
  · rw [coeff_lt_pow_of_const_zero hFs0 (k - j) ab.1 h1,
      coeff_lt_pow_of_const_zero hFp0 (k - j) ab.1 h1, zero_mul, zero_mul]
  · by_cases h2 : ab.2 < j
    · rw [coeff_lt_pow_of_const_zero hGs0 j ab.2 h2,
        coeff_lt_pow_of_const_zero hGp0 j ab.2 h2, mul_zero, mul_zero]
    · rw [← coeff_coe_fPoly_pow Γderiv z (M := M) (by omega : ab.1 - (k - j) + 1 ≤ M),
        ← coeff_coe_gPoly_pow Γderiv z (M := M) (by omega : ab.2 - j + 1 ≤ M)]

omit [Algebra ℚ R] in
private lemma sum_range_shift_eq_Icc (n s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (g : ℕ → R)
    (hg_low : ∀ k, k < 2 → g k = 0) (hg_high : ∀ k, n - 2 < k → g k = 0) :
    (∑ m ∈ Finset.range n, g (m + s)) = ∑ k ∈ Finset.Icc 2 (n - 2), g k := by
  have hbij : (∑ m ∈ Finset.range n, g (m + s)) = ∑ k ∈ Finset.Icc s (n + s - 1), g k :=
    Finset.sum_bij (fun m _ ↦ m + s)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - s, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]; symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [Finset.mem_Icc] at hk hnot
    by_cases hk2 : k < 2
    · exact hg_low k hk2
    · exact hg_high k (by omega)

private lemma factorial_mul_coeff_evalOne_fTilde_subst (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2))
    {n : ℕ} (hn : 3 ≤ n) :
    (n.factorial : R) * PowerSeries.coeff n
        (evalOne ((fTildeSeries Γderiv z).subst
          (PowerSeries.implicitTreeSeries (phiSeries Γderiv z hz1 hG2)))) =
      amputatedAmplitude Γderiv z hz1 hG2 n := by
  let Φ := phiSeries Γderiv z hz1 hG2
  let Ys := PowerSeries.implicitTreeSeries Φ
  let Ft := fTildeSeries Γderiv z
  have hΦ : HasConstXZero Φ := hasConstXZero_phiSeries Γderiv z hz1 hG2
  have hYs0 : PowerSeries.constantCoeff Ys = 0 := PowerSeries.constantCoeff_implicitTreeSeries Φ
  rw [coeff_evalOne, Finset.mul_sum, Finset.sum_range_succ']
  have hk0 :
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.coeff 0 (Ft.subst Ys)) =
        propFactor (z 1) (Γderiv 2) hz1 hG2 1 * refinedCountingCoeff (aPhys Γderiv z) n 1 := by
    have h0 : PowerSeries.coeff 0 (Ft.subst Ys) =
        compHSeries Γderiv z - PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * psiSeries z := by
      dsimp only [Ft]
      rw [PowerSeries.coeff_subst_eq_sum_range _ hYs0 0, Finset.range_one, Finset.sum_singleton,
        pow_zero, PowerSeries.coeff_zero_one, smul_eq_mul, mul_one, fTildeSeries, map_sub,
        PowerSeries.coeff_C_mul, coeff_zero_shiftOnePlusY, coeff_zero_shiftOnePlusY]
    rw [h0, map_sub, mul_sub, factorial_mul_coeff_compHSeries Γderiv z hvac n]
    have hsub : (n.factorial : R) * PowerSeries.coeff n
          (PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * psiSeries z) =
        (n : R) * Γderiv 2 * z 1 * z (n - 1) := by
      have hn1 : (n - 1) + 1 = n := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 1)
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      conv_lhs => rhs; rw [← hn1, PowerSeries.coeff_succ_X_mul]
      rw [psiSeries, hm, PowerSeries.coeff_expGenSeries_succ, ← hm]
      have hfacR : (n.factorial : R) * algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) = (n : R) := by
        conv_lhs => lhs; rw [← hn1, Nat.factorial_succ]
        rw [Nat.cast_mul, mul_assoc, factorial_mul_inv_factorial_rat, mul_one, hn1]
      rw [show (n.factorial : R) * (Γderiv 2 * z 1 *
            (algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) * z (n - 1))) =
          ((n.factorial : R) * algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹)) *
            (Γderiv 2 * z 1 * z (n - 1)) by ring, hfacR]; ring
    rw [hsub, propFactor_one, one_mul, refinedCountingCoeff_one, aPhys_def, hvac, zero_mul,
      sub_zero]
    push_cast; ring
  let T : ℕ → R := fun k ↦
    if k < 2 then 0
    else (Γderiv 2 * z 1 ^ 2) * PowerSeries.coeff (n - 2) (PowerSeries.coeff (k - 2) (Φ ^ k))
  have hT_vanish : ∀ k, n - 2 < k → T k = 0 := fun k hk ↦ by
    dsimp only [T]; split_ifs with hk2
    · rfl
    · rw [coeff_lt_pow_of_hasConstXZero hΦ k (k - 2) (n - 2) hk, mul_zero]
  have hm_eq : ∀ m : ℕ,
      PowerSeries.coeff n (PowerSeries.coeff (m + 1) (Ft.subst Ys)) =
        algebraMap ℚ R (1 / (m + 1 : ℚ)) * T (m + 1) -
          algebraMap ℚ R (1 / (m + 1 : ℚ)) * T (m + 2) := fun m ↦ by
    rw [PowerSeries.coeff_succ_subst_implicitTreeSeries Φ Ft m,
      IsScalarTower.algebraMap_apply ℚ R (PowerSeries R),
      show algebraMap R (PowerSeries R) = PowerSeries.C from rfl,
      PowerSeries.coeff_C_mul, derivative_fTildeSeries Γderiv z hvac hz1 hG2,
      mul_assoc (PowerSeries.C _), sub_mul, ← pow_succ', PowerSeries.coeff_C_mul,
      mul_assoc (PowerSeries.C (Γderiv 2 * z 1 ^ 2)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ n) h),
      map_sub, map_sub]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, map_zero, zero_sub, mul_neg]
      dsimp only [T, Φ]; simp only [show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, pow_two]; simp
    | succ m' =>
      rw [PowerSeries.coeff_succ_X_mul, mul_sub]
      dsimp only [T, Φ]
      simp only [show ¬ m' + 1 + 1 < 2 by omega, show ¬ m' + 1 + 2 < 2 by omega, ↓reduceIte,
        show m' + 1 + 1 - 2 = m' by omega, show m' + 1 + 2 - 2 = m' + 1 by omega,
        show m' + 1 + 1 + 1 = m' + 1 + 2 by omega]; ring
  have hsum_tele :
      (∑ m ∈ Finset.range n,
          (n.factorial : R) * PowerSeries.coeff n (PowerSeries.coeff (m + 1) (Ft.subst Ys))) =
        ∑ k ∈ Finset.Icc 2 (n - 2),
          propFactor (z 1) (Γderiv 2) hz1 hG2 k * refinedCountingCoeff (aPhys Γderiv z) n k := by
    simp_rw [hm_eq, mul_sub, Finset.sum_sub_distrib]
    have hsum1 := sum_range_shift_eq_Icc n 1 le_rfl (by omega)
      (fun k ↦ (n.factorial : R) * (algebraMap ℚ R (1 / (k : ℚ)) * T k))
      (fun k hk ↦ by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_zero, mul_zero])
      (fun k hk ↦ by rw [hT_vanish k hk, mul_zero, mul_zero])
    have hsum2 := sum_range_shift_eq_Icc n 2 (by omega) le_rfl
      (fun k ↦ (n.factorial : R) * (algebraMap ℚ R (1 / ((k - 1 : ℕ) : ℚ)) * T k))
      (fun k hk ↦ by
        dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_zero, mul_zero])
      (fun k hk ↦ by rw [hT_vanish k hk, mul_zero, mul_zero])
    simp only [Nat.cast_add, Nat.cast_one] at hsum1
    simp only [show ∀ m : ℕ, m + 2 - 1 = m + 1 from fun _ ↦ rfl,
      Nat.cast_add, Nat.cast_one] at hsum2
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have hq_sub : (1 / ((k' + 2 : ℕ) : ℚ)) - (1 / ((k' + 2 - 1 : ℕ) : ℚ)) =
        -(((k' + 2 - 2).factorial : ℚ) / ((k' + 2).factorial : ℚ)) := by
      rw [show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega,
        Nat.factorial_succ (k' + 1), Nat.factorial_succ k']
      have h1 : (k'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
      push_cast; field_simp; ring
    have hPhi_pow :
        PowerSeries.coeff (n - 2) (PowerSeries.coeff (k' + 2 - 2) (Φ ^ (k' + 2))) =
          (-1 : R) ^ (k' + 2) *
              ((↑(hG2.unit⁻¹) : R) ^ (k' + 2) * (↑(hz1.unit⁻¹) : R) ^ (2 * (k' + 2))) *
            ((fgSeries Γderiv z ^ (k' + 2)).coeff (n - 2)).coeff (k' + 2 - 2) := by
      rw [show Φ =
          PowerSeries.C (PowerSeries.C (-((↑(hG2.unit⁻¹) : R) * (↑(hz1.unit⁻¹) : R) ^ 2))) *
            polySeriesToDouble (fgSeries Γderiv z) by simp only [Φ, phiSeries, map_neg, neg_mul],
        mul_pow, ← map_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, coeff_coeff_polySeriesToDouble, neg_eq_neg_one_mul, mul_pow,
        mul_pow, ← pow_mul, mul_comm 2 (k' + 2)]
    have hprop_eq :
        -(Γderiv 2 * z 1 ^ 2 *
            ((-1 : R) ^ (k' + 2) *
              ((↑(hG2.unit⁻¹) : R) ^ (k' + 2) * (↑(hz1.unit⁻¹) : R) ^ (2 * (k' + 2))))) =
          propFactor (z 1) (Γderiv 2) hz1 hG2 (k' + 2) := by
      rw [propFactor_def, show k' + 2 - 1 = k' + 1 by omega,
        show 2 * (k' + 2) - 2 = 2 * k' + 2 by omega, pow_succ (-1 : R) (k' + 1),
        pow_succ (↑(hG2.unit⁻¹) : R) (k' + 1), show 2 * (k' + 2) = (2 * k' + 2) + 2 by omega,
        pow_add (↑(hz1.unit⁻¹) : R)]
      calc
        -(Γderiv 2 * z 1 ^ 2 * ((-1 : R) ^ (k' + 1) * (-1) *
            ((↑(hG2.unit⁻¹) : R) ^ (k' + 1) * ↑(hG2.unit⁻¹) *
              ((↑(hz1.unit⁻¹) : R) ^ (2 * k' + 2) * (↑(hz1.unit⁻¹) : R) ^ 2))))
          = (Γderiv 2 * ↑(hG2.unit⁻¹)) * (z 1 * ↑(hz1.unit⁻¹)) ^ 2 *
              ((-1 : R) ^ (k' + 1) * (↑(hz1.unit⁻¹) : R) ^ (2 * k' + 2) *
                (↑(hG2.unit⁻¹) : R) ^ (k' + 1)) := by ring
        _ = _ := by rw [hG2.mul_val_inv, hz1.mul_val_inv, one_pow, one_mul, one_mul]
    have hcoeff_fg :
        ((fgSeries Γderiv z ^ (k' + 2)).coeff (n - 2)).coeff (k' + 2 - 2) =
          ((Polynomial.C Polynomial.X ^ (k' + 2) *
              (fPoly Γderiv z (n - (k' + 2) - 1) +
                Polynomial.C (Polynomial.X * Polynomial.C (z 1)) *
                  gPoly Γderiv z (n - (k' + 2) - 1)) ^ (k' + 2)).coeff (n - 2)).coeff
            (2 * (k' + 2) - 2) := by
      rw [coeff_fgSeries_pow_eq_fgPoly Γderiv z
          (by omega : (n - 2) - (k' + 2) + 1 ≤ n - (k' + 2) - 1),
        ← Polynomial.C_pow, Polynomial.coeff_C_mul,
        show 2 * (k' + 2) - 2 = (k' + 2) + (k' + 2 - 2) by omega, Polynomial.coeff_X_pow_mul']
      simp
    calc
      (n.factorial : R) * (algebraMap ℚ R (1 / ((k' + 2 : ℕ) : ℚ)) * T (k' + 2)) -
          (n.factorial : R) * (algebraMap ℚ R (1 / ((k' + 2 - 1 : ℕ) : ℚ)) * T (k' + 2))
        = (n.factorial : R) *
            algebraMap ℚ R ((1 / ((k' + 2 : ℕ) : ℚ)) - (1 / ((k' + 2 - 1 : ℕ) : ℚ))) *
              T (k' + 2) := by rw [map_sub]; ring
      _ = -(algebraMap ℚ R
            ((n.factorial * (k' + 2 - 2).factorial : ℚ) / ((k' + 2).factorial : ℚ))) *
            T (k' + 2) := by
            rw [hq_sub, map_neg, mul_neg, neg_mul, ← map_natCast (algebraMap ℚ R), ← map_mul,
              mul_div_assoc', neg_mul]
      _ = propFactor (z 1) (Γderiv 2) hz1 hG2 (k' + 2) *
            (algebraMap ℚ R
              ((n.factorial * (k' + 2 - 2).factorial : ℚ) / ((k' + 2).factorial : ℚ)) *
              ((fgSeries Γderiv z ^ (k' + 2)).coeff (n - 2)).coeff (k' + 2 - 2)) := by
            dsimp only [T]; rw [ite_eq_right_iff.mpr (by omega), hPhi_pow, ← hprop_eq]; ring
      _ = propFactor (z 1) (Γderiv 2) hz1 hG2 (k' + 2) *
            refinedCountingCoeff (aPhys Γderiv z) n (k' + 2) := by
            rw [refinedCountingCoeff_aPhys_eq_y_form Γderiv z hn hk2 hkn, hcoeff_fg]
  rw [hk0, hsum_tele, amputatedAmplitude_def,
    show Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), add_comm]

end TelescopingReduction

/-! ### 4. All-Orders Covariance Theorem and Homogeneous Scaling -/

section AllOrdersCovariance

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma coeff_pow_eq_of_forall_le {W₁ W₂ : PowerSeries R} :
    ∀ {e m : ℕ}, (∀ r ≤ m, PowerSeries.coeff r W₁ = PowerSeries.coeff r W₂) →
      PowerSeries.coeff m (W₁ ^ e) = PowerSeries.coeff m (W₂ ^ e)
  | 0, _, _ => by simp
  | e + 1, m, h => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have := Finset.mem_antidiagonal.mp hab
    rw [coeff_pow_eq_of_forall_le (e := e) (fun r hr ↦ h r (by omega)), h ab.2 (by omega)]

omit [Algebra ℚ R] in
private lemma coeff_pow_eq_of_forall_lt {W₁ W₂ : PowerSeries R}
    (hW₁ : PowerSeries.constantCoeff W₁ = 0) (hW₂ : PowerSeries.constantCoeff W₂ = 0)
    {m : ℕ} (h : ∀ j < m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂)
    {d : ℕ} (hd : 2 ≤ d) :
    PowerSeries.coeff m (W₁ ^ d) = PowerSeries.coeff m (W₂ ^ d) := by
  have hpow : ∀ W : PowerSeries R, W ^ d = W * W ^ (d - 1) := fun W ↦ by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  rw [hpow W₁, hpow W₂, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have := Finset.mem_antidiagonal.mp hij
  by_cases hi0 : ij.1 = 0
  · simp [hi0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hW₁, hW₂]
  · by_cases hj0 : ij.2 = 0
    · have h1p : PowerSeries.constantCoeff (W₁ ^ (d - 1)) = 0 := by
        rw [map_pow, hW₁, zero_pow (by omega)]
      have h2p : PowerSeries.constantCoeff (W₂ ^ (d - 1)) = 0 := by
        rw [map_pow, hW₂, zero_pow (by omega)]
      simp [hj0, PowerSeries.coeff_zero_eq_constantCoeff_apply, h1p, h2p]
    · rw [h ij.1 (by omega),
        coeff_pow_eq_of_forall_le (e := d - 1) (fun r hr ↦ h r (by omega))]

private lemma eq_of_derivative_gammaZero_subst_eq (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2))
    {W₁ W₂ : PowerSeries R}
    (hW₁ : PowerSeries.constantCoeff W₁ = 0) (hW₂ : PowerSeries.constantCoeff W₂ = 0)
    (heq : (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W₁ =
      (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W₂) :
    W₁ = W₂ := by
  let DΓ := PowerSeries.derivative (gammaZeroSeries Γderiv)
  have hDΓ0 : PowerSeries.coeff 0 DΓ = 0 := by
    dsimp only [DΓ]
    rw [PowerSeries.coeff_derivative, gammaZeroSeries, PowerSeries.coeff_expGenSeries_succ]; simp
  have hDΓ1 : PowerSeries.coeff 1 DΓ = Γderiv 2 := by
    dsimp only [DΓ, gammaZeroSeries]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_expGenSeries_succ]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [mul_comm (algebraMap ℚ R _) (Γderiv 2), mul_assoc, inv_factorial_succ_mul_right 1]; simp
  ext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hW₁, hW₂]
    | succ m =>
      have hcoeff := congrArg (PowerSeries.coeff (m + 1)) heq
      rw [PowerSeries.coeff_subst_eq_sum_range DΓ hW₁ (m + 1),
        PowerSeries.coeff_subst_eq_sum_range DΓ hW₂ (m + 1)] at hcoeff
      have hsplit : ∀ W : PowerSeries R, PowerSeries.constantCoeff W = 0 →
          (∑ d ∈ Finset.range (m + 2),
              PowerSeries.coeff d DΓ • PowerSeries.coeff (m + 1) (W ^ d)) =
            Γderiv 2 * PowerSeries.coeff (m + 1) W +
              ∑ d ∈ Finset.Icc 2 (m + 1),
                PowerSeries.coeff d DΓ * PowerSeries.coeff (m + 1) (W ^ d) := fun W hW ↦ by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), hDΓ0, zero_smul, zero_add,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2), pow_one, smul_eq_mul, hDΓ1,
          show Finset.Ico (1 + 1) (m + 2) = Finset.Icc 2 (m + 1) by
            ext d; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
        exact congrArg (Γderiv 2 * PowerSeries.coeff (m + 1) W + ·)
          (Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _)
      rw [hsplit W₁ hW₁, hsplit W₂ hW₂] at hcoeff
      have htail : (∑ d ∈ Finset.Icc 2 (m + 1),
          PowerSeries.coeff d DΓ * PowerSeries.coeff (m + 1) (W₁ ^ d)) = _ :=
        Finset.sum_congr rfl fun d hd ↦ congrArg (PowerSeries.coeff d DΓ * ·)
          (coeff_pow_eq_of_forall_lt hW₁ hW₂ ih (Finset.mem_Icc.mp hd).1)
      rw [htail] at hcoeff
      exact hG2.mul_left_cancel (add_right_cancel hcoeff)

private lemma evalOne_fTilde_subst_char (Γderiv z : ℕ → R) (hvac : Γderiv 1 = 0)
    (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) :
    ∃ W : PowerSeries R,
      PowerSeries.constantCoeff W = 0 ∧
      (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W =
        PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X ∧
      evalOne ((fTildeSeries Γderiv z).subst
        (PowerSeries.implicitTreeSeries (phiSeries Γderiv z hz1 hG2))) =
        (gammaZeroSeries Γderiv).subst W -
          PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * W := by
  let Φ := phiSeries Γderiv z hz1 hG2
  let Ys := PowerSeries.implicitTreeSeries Φ
  let Us := evalOne Ys
  have hΦ : HasConstXZero Φ := hasConstXZero_phiSeries Γderiv z hz1 hG2
  have hUs : PowerSeries.coeff 0 Us = 0 := by
    dsimp only [Us, Ys]
    rw [coeff_evalOne, Finset.sum_range_one, coeff_zero_implicitTreeSeries, map_zero]
  have hU_eq : Us = evalY Us hUs Φ :=
    (evalOne_implicitTreeSeries Φ hΦ).trans (evalOne_subst_implicitTreeSeries Φ hΦ Φ)
  have hderiv_ev : evalY Us hUs (PowerSeries.derivative (fTildeSeries Γderiv z)) = 0 := by
    rw [derivative_fTildeSeries Γderiv z hvac hz1 hG2, map_mul, map_sub, evalY_X, ← hU_eq,
      sub_self, mul_zero]
  let Xarg : PowerSeries R := PowerSeries.X * (1 + Us)
  have hXarg0 : PowerSeries.constantCoeff Xarg = 0 := by simp [Xarg]
  have hXarg_subst : PowerSeries.HasSubst Xarg :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hXarg0
  have hpsi_subst : PowerSeries.HasSubst (psiSeries z) := PowerSeries.hasSubst_expGenSeries z
  have hderiv_comp :
      PowerSeries.derivative (fTildeSeries Γderiv z) =
        PowerSeries.C PowerSeries.X *
            shiftOnePlusY (PowerSeries.derivative (compHSeries Γderiv z)) -
          PowerSeries.C (PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X ^ 2) *
            shiftOnePlusY (PowerSeries.derivative (psiSeries z)) := by
    rw [fTildeSeries, map_sub, derivative_C_mul_ps, derivative_shiftOnePlusY,
      derivative_shiftOnePlusY, ← mul_assoc, ← map_mul,
      mul_assoc (PowerSeries.C (Γderiv 2 * z 1)), ← pow_two]
  rw [hderiv_comp, map_sub, map_mul, map_mul, evalY_C, evalY_C,
    evalY_shiftOnePlusY, evalY_shiftOnePlusY] at hderiv_ev
  let W : PowerSeries R := (psiSeries z).subst Xarg
  let DΨ : PowerSeries R := (PowerSeries.derivative (psiSeries z)).subst Xarg
  have hW0 : PowerSeries.constantCoeff W = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hXarg0 (psiSeries z)
      (PowerSeries.constantCoeff_expGenSeries z)
  have hchain : (PowerSeries.derivative (compHSeries Γderiv z)).subst Xarg =
      (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W * DΨ := by
    rw [compHSeries, PowerSeries.derivative_subst hpsi_subst, PowerSeries.subst_mul hXarg_subst,
      PowerSeries.subst_comp_subst_apply hpsi_subst hXarg_subst]
  have hX_factor : PowerSeries.X *
      ((PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W * DΨ -
        PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * DΨ) = 0 := by
    rw [mul_sub, ← hchain, show PowerSeries.X * (PowerSeries.C (Γderiv 2 * z 1) *
      PowerSeries.X * DΨ) = PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X ^ 2 * DΨ by ring,
      hderiv_ev]
  have hX_cancel : (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W * DΨ =
      PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * DΨ := by
    rw [← sub_eq_zero]; ext m
    have h := congrArg (PowerSeries.coeff (m + 1)) hX_factor
    rwa [PowerSeries.coeff_succ_X_mul, map_zero] at h
  have hDΨ_const : PowerSeries.constantCoeff DΨ = z 1 := by
    dsimp only [DΨ]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ hXarg0 0, Finset.range_one, Finset.sum_singleton,
      pow_zero, PowerSeries.coeff_zero_one, smul_eq_mul, mul_one, PowerSeries.coeff_derivative,
      psiSeries, PowerSeries.coeff_expGenSeries_succ]
    simp
  have hW_eq : (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst W =
      PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (hDΨ_const ▸ hz1)).mul_right_cancel hX_cancel
  have heval : evalOne ((fTildeSeries Γderiv z).subst Ys) =
      (gammaZeroSeries Γderiv).subst W - PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X * W := by
    rw [evalOne_subst_implicitTreeSeries Φ hΦ (fTildeSeries Γderiv z), fTildeSeries, map_sub,
      map_mul, evalY_C, evalY_shiftOnePlusY, evalY_shiftOnePlusY, compHSeries,
      PowerSeries.subst_comp_subst_apply hpsi_subst hXarg_subst]
  exact ⟨W, hW0, hW_eq, heval⟩

/-- **All-Orders Covariance Theorem (`counting.tex` Section 4.1).** Over any commutative
`ℚ`-algebra `R`, if `Γderiv 1 = 0`, `z 1` is a unit, and `Γderiv 2` is a unit, then for every
`n : ℕ`, the on-shell amputated connected amplitude `amputatedAmplitude Γderiv z hz1 hG2 n` is
independent of all nonlinear field-redefinition coefficients `z 2, z 3, ...`, matching the
linear field redefinition `fun m ↦ if m = 1 then z 1 else 0`. -/
theorem amputatedAmplitude_eq_linear (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n =
      amputatedAmplitude Γderiv (fun m ↦ if m = 1 then z 1 else 0)
        (by simpa using hz1) hG2 n := by
  by_cases hn : 3 ≤ n
  · let zLin : ℕ → R := fun m ↦ if m = 1 then z 1 else 0
    have hz1Lin : IsUnit (zLin 1) := by simpa [zLin] using hz1
    obtain ⟨W, hW0, hWeq, hEval⟩ := evalOne_fTilde_subst_char Γderiv z hvac hz1 hG2
    obtain ⟨WL, hWL0, hWLeq, hEvalL⟩ := evalOne_fTilde_subst_char Γderiv zLin hvac hz1Lin hG2
    have hW_unique : W = WL :=
      eq_of_derivative_gammaZero_subst_eq Γderiv hG2 hW0 hWL0 (hWeq.trans hWLeq.symm)
    have hEval_eq :
        evalOne ((fTildeSeries Γderiv z).subst
            (PowerSeries.implicitTreeSeries (phiSeries Γderiv z hz1 hG2))) =
          evalOne ((fTildeSeries Γderiv zLin).subst
            (PowerSeries.implicitTreeSeries (phiSeries Γderiv zLin hz1Lin hG2))) := by
      rw [hEval, hEvalL, hW_unique]; simp [zLin]
    rw [← factorial_mul_coeff_evalOne_fTilde_subst Γderiv z hvac hz1 hG2 hn,
      ← factorial_mul_coeff_evalOne_fTilde_subst Γderiv zLin hvac hz1Lin hG2 hn, hEval_eq]
  · rw [amputatedAmplitude_def, amputatedAmplitude_def, show n - 2 = 0 by omega]; simp

/-- **Homogeneous Jacobian-Power Scaling Theorem.** Under `Γderiv 1 = 0`, `IsUnit (z 1)`, and
`IsUnit (Γderiv 2)`, the `n`-point amputated connected amplitude transforms homogeneously as
`z 1 ^ n` times the amplitude in the normalized `z 1 = 1` coordinates. -/
theorem amputatedAmplitude_eq_z1_pow_mul (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n =
      z 1 ^ n * amputatedAmplitude Γderiv (fun m ↦ if m = 1 then (1 : R) else 0)
        (by simp) hG2 n := by
  by_cases hn : 3 ≤ n
  · let zId : ℕ → R := fun m ↦ if m = 1 then (1 : R) else 0
    have hzId : IsUnit (zId 1) := by simp [zId]
    obtain ⟨W, hW0, hWeq, hEval⟩ := evalOne_fTilde_subst_char Γderiv z hvac hz1 hG2
    obtain ⟨WI, hWI0, hWIeq, hEvalI⟩ := evalOne_fTilde_subst_char Γderiv zId hvac hzId hG2
    let c : R := z 1
    let WIc : PowerSeries R := PowerSeries.rescale c WI
    have hWIc0 : PowerSeries.constantCoeff WIc = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hWI0]
    have hWI_subst : PowerSeries.HasSubst WI := PowerSeries.HasSubst.of_constantCoeff_zero' hWI0
    have hcx_subst : PowerSeries.HasSubst (c • PowerSeries.X : PowerSeries R) :=
      PowerSeries.HasSubst.smul_X' c
    have hres : WIc = WI.subst (c • PowerSeries.X : PowerSeries R) :=
      PowerSeries.rescale_eq_subst c WI
    have hWIceq : (PowerSeries.derivative (gammaZeroSeries Γderiv)).subst WIc =
        PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X := by
      rw [hres, ← PowerSeries.subst_comp_subst_apply hWI_subst hcx_subst, hWIeq,
        PowerSeries.subst_mul hcx_subst, PowerSeries.subst_C, PowerSeries.subst_X hcx_subst,
        PowerSeries.smul_eq_C_mul]
      change PowerSeries.C (Γderiv 2 * zId 1) * (PowerSeries.C c * PowerSeries.X) = _
      rw [← mul_assoc, ← map_mul]; simp [zId, c]
    have hW_eq_WIc : W = WIc :=
      eq_of_derivative_gammaZero_subst_eq Γderiv hG2 hW0 hWIc0 (hWeq.trans hWIceq.symm)
    have hEval_res :
        evalOne ((fTildeSeries Γderiv z).subst
            (PowerSeries.implicitTreeSeries (phiSeries Γderiv z hz1 hG2))) =
          PowerSeries.rescale c
            (evalOne ((fTildeSeries Γderiv zId).subst
              (PowerSeries.implicitTreeSeries (phiSeries Γderiv zId hzId hG2)))) := by
      rw [hEval, hEvalI, hW_eq_WIc, hres, PowerSeries.rescale_eq_subst c _,
        PowerSeries.subst_sub hcx_subst, ← PowerSeries.subst_comp_subst_apply hWI_subst hcx_subst,
        PowerSeries.subst_mul hcx_subst, PowerSeries.subst_mul hcx_subst, PowerSeries.subst_C,
        PowerSeries.subst_X hcx_subst, PowerSeries.smul_eq_C_mul]
      simp only [zId, ↓reduceIte, mul_one, c]
      congr 2
      change PowerSeries.C (Γderiv 2 * z 1) * PowerSeries.X =
        PowerSeries.C (Γderiv 2) * (PowerSeries.C (z 1) * PowerSeries.X)
      rw [← mul_assoc, ← map_mul]
    rw [← factorial_mul_coeff_evalOne_fTilde_subst Γderiv z hvac hz1 hG2 hn,
      ← factorial_mul_coeff_evalOne_fTilde_subst Γderiv zId hvac hzId hG2 hn,
      hEval_res, PowerSeries.coeff_rescale]; ring
  · rw [amputatedAmplitude_def, amputatedAmplitude_def, show n - 2 = 0 by omega]; simp

end AllOrdersCovariance

/-! ### 5. Smooth `ContDiff ℝ ⊤` Covariance and Composition-Chain Invariance -/

section SmoothCovariance

open scoped ContDiff

private lemma unit_inv_eq_inv {F : Type*} [Field F] {a : F} (ha : IsUnit a) :
    (↑(ha.unit⁻¹) : F) = a⁻¹ :=
  (inv_eq_of_mul_eq_one_right ha.mul_val_inv).symm

private lemma incompleteBellPoly_shift_of_linear {S : Type*} [CommRing S] [Algebra ℚ S]
    {y : ℕ → S} (hy : ∀ m, 2 ≤ m → y m = 0) (m j : ℕ) :
    Combinatorics.incompleteBellPoly m j (fun r ↦ y (r + 1)) =
      if m = 0 ∧ j = 0 then 1 else 0 := by
  rw [Combinatorics.incompleteBellPoly_congr (y := fun _ ↦ (0 : S))
    fun r hr _ ↦ hy (r + 1) (by omega)]
  rcases j with _ | j
  · cases m <;> simp [Combinatorics.incompleteBellPoly_succ_zero]
  · rw [show (fun _ : ℕ ↦ (0 : S)) = fun _ ↦ (0 : S) * 1 from by ext; simp,
      Combinatorics.incompleteBellPoly_smul, zero_pow (Nat.succ_ne_zero j), zero_mul]; simp

private lemma unsimplifiedTensorTerm_of_linear_two_le {S : Type*} [CommRing S] [Algebra ℚ S]
    (Γderiv zLin : ℕ → S) (hvac : Γderiv 1 = 0) (hz : ∀ m, 2 ≤ m → zLin m = 0)
    {n k : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    unsimplifiedTensorTerm Γderiv zLin n k =
      algebraMap ℚ S (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
        Combinatorics.incompleteBellPoly (n - 2) k
          (fun r ↦ algebraMap ℚ S (((r + 1 : ℕ) : ℚ)⁻¹) *
            (Γderiv (r + 2) * zLin 1 ^ (r + 2))) := by
  rw [unsimplifiedTensorTerm_of_two_le Γderiv zLin n hk, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.factorial_zero, Nat.sub_zero,
        pow_zero, one_mul, Combinatorics.incompleteBellPoly_zero_zero]
      congr 1; refine Combinatorics.incompleteBellPoly_congr fun r hr _ ↦ ?_
      rw [tildeA_of_linear Γderiv zLin hvac hz (by omega)]
    · intro m _ hm; rw [incompleteBellPoly_shift_of_linear hz m 0]; simp [hm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · intro j _ hj; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [incompleteBellPoly_shift_of_linear hz m j]; simp [hj]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hmem

/-- **Smooth `ContDiff ℝ ⊤` All-Orders Covariance Theorem.** Given smooth maps `Γ ψ : ℝ → ℝ`
and a vacuum point `φ₀ : ℝ` satisfying `deriv Γ (ψ φ₀) = 0`, `deriv ψ φ₀ ≠ 0`, and
`iteratedDeriv 2 Γ (ψ φ₀) ≠ 0`, for every `n : ℕ`:
1. when `1 ≤ n`, `iteratedDeriv n (Γ ∘ ψ) φ₀` matches `transformed1PI`;
2. the `n`-point amputated connected amplitude equals the linear-redefinition amplitude; and
3. the `n`-point amplitude transforms homogeneously by `(deriv ψ φ₀) ^ n`. -/
theorem amputatedAmplitude_comp_eq_linear {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ)
    (hvac : deriv Γ (ψ φ₀) = 0) (hψ1 : deriv ψ φ₀ ≠ 0) (hΓ2 : iteratedDeriv 2 Γ (ψ φ₀) ≠ 0)
    (n : ℕ) :
    (1 ≤ n → iteratedDeriv n (Γ ∘ ψ) φ₀ =
      transformed1PI (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) (fun j ↦ iteratedDeriv j ψ φ₀) n) ∧
    amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) (fun j ↦ iteratedDeriv j ψ φ₀)
        (by simpa [iteratedDeriv_one] using hψ1.isUnit) hΓ2.isUnit n =
      amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
        (fun m ↦ if m = 1 then deriv ψ φ₀ else 0)
        (by simpa using hψ1.isUnit) hΓ2.isUnit n ∧
    amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ φ₀)) (fun j ↦ iteratedDeriv j ψ φ₀)
        (by simpa [iteratedDeriv_one] using hψ1.isUnit) hΓ2.isUnit n =
      (deriv ψ φ₀) ^ n *
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
          (fun m ↦ if m = 1 then (1 : ℝ) else 0) (by simp) hΓ2.isUnit n := by
  have hvac' : iteratedDeriv 1 Γ (ψ φ₀) = 0 := by simpa [iteratedDeriv_one] using hvac
  have hz1 : IsUnit (iteratedDeriv 1 ψ φ₀) := by simpa [iteratedDeriv_one] using hψ1.isUnit
  refine ⟨fun hn ↦ iteratedDeriv_comp_eq_transformed1PI φ₀ hΓ hψ hn, ?_, ?_⟩
  · simpa [iteratedDeriv_one] using
      amputatedAmplitude_eq_linear (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
        (fun j ↦ iteratedDeriv j ψ φ₀) hvac' hz1 hΓ2.isUnit n
  · simpa [iteratedDeriv_one] using
      amputatedAmplitude_eq_z1_pow_mul (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
        (fun j ↦ iteratedDeriv j ψ φ₀) hvac' hz1 hΓ2.isUnit n

/-- **Smooth Composition-Chain Invariance.** Under two smooth field redefinitions `ψ₁, ψ₂ : ℝ → ℝ`
at `φ₀ : ℝ` with `deriv Γ (ψ₁ (ψ₂ φ₀)) = 0`, `deriv ψ₁ (ψ₂ φ₀) ≠ 0`, `deriv ψ₂ φ₀ ≠ 0`, and
`iteratedDeriv 2 Γ (ψ₁ (ψ₂ φ₀)) ≠ 0`:
1. `iteratedDeriv n ((Γ ∘ ψ₁) ∘ ψ₂) φ₀ = iteratedDeriv n (Γ ∘ (ψ₁ ∘ ψ₂)) φ₀` (associativity of
   transformed 1PI functions);
2. the `n`-point amplitude of `Γ` under `ψ₁ ∘ ψ₂` at `φ₀` equals `(deriv ψ₂ φ₀) ^ n` times the
   amplitude of `Γ` under `ψ₁` at `ψ₂ φ₀`; and
3. when `ψ₁` is locally linear at `ψ₂ φ₀` (`∀ k ≥ 2, iteratedDeriv k ψ₁ (ψ₂ φ₀) = 0`), the
   staged amplitude of `(Γ ∘ ψ₁)` under `ψ₂` agrees with that of `Γ` under `ψ₁ ∘ ψ₂`. -/
theorem amputatedAmplitude_comp_chain {Γ ψ₁ ψ₂ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ₁ : ContDiff ℝ ⊤ ψ₁) (hψ₂ : ContDiff ℝ ⊤ ψ₂)
    (hvac : deriv Γ (ψ₁ (ψ₂ φ₀)) = 0)
    (h1 : deriv ψ₁ (ψ₂ φ₀) ≠ 0) (h2 : deriv ψ₂ φ₀ ≠ 0)
    (hΓ2 : iteratedDeriv 2 Γ (ψ₁ (ψ₂ φ₀)) ≠ 0) (n : ℕ) :
    iteratedDeriv n ((Γ ∘ ψ₁) ∘ ψ₂) φ₀ = iteratedDeriv n (Γ ∘ (ψ₁ ∘ ψ₂)) φ₀ ∧
    amputatedAmplitude (fun k ↦ iteratedDeriv k Γ ((ψ₁ ∘ ψ₂) φ₀))
        (fun j ↦ iteratedDeriv j (ψ₁ ∘ ψ₂) φ₀)
        (by
          rw [iteratedDeriv_one, deriv_comp φ₀ (hψ₁.differentiable (by simp) _)
            (hψ₂.differentiable (by simp) _)]
          exact (mul_ne_zero h1 h2).isUnit)
        hΓ2.isUnit n =
      (deriv ψ₂ φ₀) ^ n *
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ₁ (ψ₂ φ₀)))
          (fun j ↦ iteratedDeriv j ψ₁ (ψ₂ φ₀))
          (by simpa [iteratedDeriv_one] using h1.isUnit) hΓ2.isUnit n ∧
    ((∀ k, 2 ≤ k → iteratedDeriv k ψ₁ (ψ₂ φ₀) = 0) →
      amputatedAmplitude (fun k ↦ iteratedDeriv k (Γ ∘ ψ₁) (ψ₂ φ₀))
          (fun j ↦ iteratedDeriv j ψ₂ φ₀)
          (by simpa [iteratedDeriv_one] using h2.isUnit)
          (by
            rw [iteratedDeriv_comp_two_of_vac (ψ₂ φ₀) hΓ hψ₁ hvac]
            exact (mul_ne_zero (pow_ne_zero 2 h1) hΓ2).isUnit) n =
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ ((ψ₁ ∘ ψ₂) φ₀))
          (fun j ↦ iteratedDeriv j (ψ₁ ∘ ψ₂) φ₀)
          (by
            rw [iteratedDeriv_one, deriv_comp φ₀ (hψ₁.differentiable (by simp) _)
              (hψ₂.differentiable (by simp) _)]
            exact (mul_ne_zero h1 h2).isUnit)
          hΓ2.isUnit n) := by
  have hd_comp : deriv (ψ₁ ∘ ψ₂) φ₀ = deriv ψ₁ (ψ₂ φ₀) * deriv ψ₂ φ₀ :=
    deriv_comp φ₀ (hψ₁.differentiable (by simp) _) (hψ₂.differentiable (by simp) _)
  have h12 : deriv (ψ₁ ∘ ψ₂) φ₀ ≠ 0 := by rw [hd_comp]; exact mul_ne_zero h1 h2
  have hψ₁₂ : ContDiff ℝ ⊤ (ψ₁ ∘ ψ₂) := hψ₁.comp hψ₂
  refine ⟨rfl, ?_, ?_⟩
  · have hA := (amputatedAmplitude_comp_eq_linear (Γ := Γ) (ψ := ψ₁ ∘ ψ₂)
      φ₀ hΓ hψ₁₂ hvac h12 hΓ2 n).2.2
    have hB := (amputatedAmplitude_comp_eq_linear (Γ := Γ) (ψ := ψ₁)
      (ψ₂ φ₀) hΓ hψ₁ hvac h1 hΓ2 n).2.2
    dsimp only [Function.comp_apply] at hA ⊢; rw [hA, hB, hd_comp, mul_pow]; ring
  · intro hlin
    have hvac_comp : deriv (Γ ∘ ψ₁) (ψ₂ φ₀) = 0 := by
      rw [deriv_comp (ψ₂ φ₀) (hΓ.differentiable (by simp) _) (hψ₁.differentiable (by simp) _),
        hvac, zero_mul]
    have hΓψ₁ : ContDiff ℝ ⊤ (Γ ∘ ψ₁) := hΓ.comp hψ₁
    have hΓ2_comp : iteratedDeriv 2 (Γ ∘ ψ₁) (ψ₂ φ₀) ≠ 0 := by
      rw [iteratedDeriv_comp_two_of_vac (ψ₂ φ₀) hΓ hψ₁ hvac]
      exact mul_ne_zero (pow_ne_zero 2 h1) hΓ2
    have hL := (amputatedAmplitude_comp_eq_linear (Γ := Γ ∘ ψ₁) (ψ := ψ₂)
      φ₀ hΓψ₁ hψ₂ hvac_comp h2 hΓ2_comp n).2.2
    have hR := (amputatedAmplitude_comp_eq_linear (Γ := Γ) (ψ := ψ₁ ∘ ψ₂)
      φ₀ hΓ hψ₁₂ hvac h12 hΓ2 n).2.2
    dsimp only [Function.comp_apply] at hR ⊢; rw [hL, hR, hd_comp, mul_pow]
    let c₁ : ℝ := deriv ψ₁ (ψ₂ φ₀)
    let Γderiv' : ℕ → ℝ := fun k ↦ iteratedDeriv k (Γ ∘ ψ₁) (ψ₂ φ₀)
    let Γderiv₁ : ℕ → ℝ := fun k ↦ iteratedDeriv k Γ (ψ₁ (ψ₂ φ₀))
    let zId : ℕ → ℝ := fun m ↦ if m = 1 then (1 : ℝ) else 0
    let zLin₁ : ℕ → ℝ := fun m ↦ if m = 1 then c₁ else 0
    have hzId : IsUnit (zId 1) := by simp [zId]
    have hz1_lin : IsUnit (zLin₁ 1) := by simpa [zLin₁] using h1.isUnit
    have hvac₁ : Γderiv₁ 1 = 0 := by simpa [Γderiv₁, iteratedDeriv_one] using hvac
    have hvac' : Γderiv' 1 = 0 := by simpa [Γderiv', iteratedDeriv_one] using hvac_comp
    have hcongr : amputatedAmplitude Γderiv' zId hzId hΓ2_comp.isUnit n =
        amputatedAmplitude Γderiv₁ zLin₁ hz1_lin hΓ2.isUnit n := by
      by_cases hn3 : 3 ≤ n
      · rw [amputatedAmplitude_eq_unsimplifiedTensorSum,
          amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def,
          unsimplifiedTensorSum_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        have hderiv_lin : ∀ m, 1 ≤ m → Γderiv' m = Γderiv₁ m * c₁ ^ m := fun m hm ↦ by
          rw [show Γderiv' m = iteratedDeriv m (Γ ∘ ψ₁) (ψ₂ φ₀) from rfl,
            iteratedDeriv_comp_eq_transformed1PI (ψ₂ φ₀) hΓ hψ₁ hm,
            transformed1PI_of_linear _ _ hlin hm, iteratedDeriv_one]
        have h2eq :
            iteratedDeriv 2 (Γ ∘ ψ₁) (ψ₂ φ₀) = c₁ ^ 2 * iteratedDeriv 2 Γ (ψ₁ (ψ₂ φ₀)) :=
          iteratedDeriv_comp_two_of_vac (ψ₂ φ₀) hΓ hψ₁ hvac
        have hprop : propFactor (zId 1) (Γderiv' 2) hzId hΓ2_comp.isUnit k =
            propFactor (zLin₁ 1) (Γderiv₁ 2) hz1_lin hΓ2.isUnit k := by
          rw [propFactor_def, propFactor_def, unit_inv_eq_inv hz1_lin, unit_inv_eq_inv hzId,
            unit_inv_eq_inv hΓ2.isUnit, unit_inv_eq_inv hΓ2_comp.isUnit, h2eq]
          dsimp only [zId, zLin₁]; simp only [↓reduceIte, inv_one, one_pow, mul_one]
          rw [show 2 * k - 2 = 2 * (k - 1) by omega, mul_inv, mul_pow, pow_mul, inv_pow]; ring
        have hzId_tail : ∀ m, 2 ≤ m → zId m = 0 := fun m hm ↦ by simp [zId, show m ≠ 1 by omega]
        have hzLin_tail : ∀ m, 2 ≤ m → zLin₁ m = 0 := fun m hm ↦ by
          simp [zLin₁, show m ≠ 1 by omega]
        have hterm : unsimplifiedTensorTerm Γderiv' zId n k =
            unsimplifiedTensorTerm Γderiv₁ zLin₁ n k := by
          by_cases hk1_eq : k = 1
          · subst hk1_eq
            rw [unsimplifiedTensorTerm_one _ _ hn3, unsimplifiedTensorTerm_one _ _ hn3,
              tildeA_of_linear _ _ hvac' hzId_tail (by omega),
              tildeA_of_linear _ _ hvac₁ hzLin_tail (by omega),
              bCoeff_def, bCoeff_def, show n - 1 + 1 = n by omega, hderiv_lin n (by omega)]
            simp [zId, zLin₁, show n - 1 ≠ 1 by omega]
          · rw [unsimplifiedTensorTerm_of_linear_two_le Γderiv' zId hvac' hzId_tail
                (by omega) hn3,
              unsimplifiedTensorTerm_of_linear_two_le Γderiv₁ zLin₁ hvac₁ hzLin_tail (by omega)
                hn3]
            congr 1; refine Combinatorics.incompleteBellPoly_congr fun r _ _ ↦ ?_
            simp [zId, zLin₁, hderiv_lin (r + 2) (by omega)]
        rw [hprop, hterm]
      · rw [amputatedAmplitude_def, amputatedAmplitude_def, show n - 2 = 0 by omega]; simp
    rw [hcongr, amputatedAmplitude_eq_z1_pow_mul Γderiv₁ zLin₁ hvac₁ hz1_lin hΓ2.isUnit n]
    dsimp only [Function.comp_apply, zLin₁, Γderiv₁, c₁]; simp; ring

end SmoothCovariance

/-! ### 6. Non-Vacuity Witnesses (`n = 4, 5` with Nonzero Nonlinear `z`) -/

section Witnesses

open scoped ContDiff

/-- Concrete rational witness at `n = 4` and `n = 5` with strictly nonzero nonlinear
field-redefinition parameters `z 2 = 3`, `z 3 = 4`, `z 4 = 5`, together with a smooth
`ContDiff ℝ ⊤` witness verifying `amputatedAmplitude_comp_eq_linear` with nonzero `ψ''`, `ψ'''`,
and nonzero `4`-point amplitude (`-864 ≠ 0`). -/
theorem exists_covarianceAllOrders_witness :
    ∃ (Γderiv z : ℕ → ℚ) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)),
      z 2 ≠ 0 ∧ z 3 ≠ 0 ∧ z 4 ≠ 0 ∧
      amputatedAmplitude Γderiv z hz1 hG2 4 =
        amputatedAmplitude Γderiv (fun m ↦ if m = 1 then z 1 else 0) (by simpa using hz1) hG2 4 ∧
      amputatedAmplitude Γderiv z hz1 hG2 4 = -152 ∧
      amputatedAmplitude Γderiv z hz1 hG2 5 =
        amputatedAmplitude Γderiv (fun m ↦ if m = 1 then z 1 else 0) (by simpa using hz1) hG2 5 ∧
      amputatedAmplitude Γderiv z hz1 hG2 5 = 1480 ∧
      (∃ (Γ ψ : ℝ → ℝ) (hψ1 : deriv ψ 0 ≠ 0) (hΓ2 : iteratedDeriv 2 Γ (ψ 0) ≠ 0),
        ContDiff ℝ ⊤ Γ ∧ ContDiff ℝ ⊤ ψ ∧ deriv Γ (ψ 0) = 0 ∧
        iteratedDeriv 2 ψ 0 ≠ 0 ∧ iteratedDeriv 3 ψ 0 ≠ 0 ∧
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ 0)) (fun j ↦ iteratedDeriv j ψ 0)
          (by simpa [iteratedDeriv_one] using hψ1.isUnit) hΓ2.isUnit 4 =
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ 0))
          (fun m ↦ if m = 1 then deriv ψ 0 else 0)
          (by simpa using hψ1.isUnit) hΓ2.isUnit 4 ∧
        amputatedAmplitude (fun k ↦ iteratedDeriv k Γ (ψ 0)) (fun j ↦ iteratedDeriv j ψ 0)
          (by simpa [iteratedDeriv_one] using hψ1.isUnit) hΓ2.isUnit 4 ≠ 0) := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (k : ℚ)
  let z : ℕ → ℚ := fun m ↦ (m : ℚ) + 1
  have hz1 : IsUnit (z 1) := by norm_num [z]
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  have hvac : Γderiv 1 = 0 := by simp [Γderiv]
  let zLin : ℕ → ℚ := fun m ↦ if m = 1 then z 1 else 0
  have hz1Lin : IsUnit (zLin 1) := by simpa [zLin] using hz1
  have hzlin_tail : ∀ m, 2 ≤ m → zLin m = 0 := fun m hm ↦ by simp [zLin, show m ≠ 1 by omega]
  have hval4 : amputatedAmplitude Γderiv zLin hz1Lin hG2 4 = -152 := by
    rw [amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def,
      show Finset.Icc 1 (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide),
      propFactor_one, propFactor_def, unsimplifiedTensorTerm_one _ _ (by decide),
      unsimplifiedTensorTerm_of_linear_two_le _ _ hvac hzlin_tail le_rfl (by decide),
      tildeA_of_linear _ _ hvac hzlin_tail (by decide), bCoeff_def,
      Combinatorics.incompleteBellPoly_two_two, unit_inv_eq_inv hz1Lin, unit_inv_eq_inv hG2]
    norm_num [Γderiv, zLin, z, Nat.factorial]
  have hval5 : amputatedAmplitude Γderiv zLin hz1Lin hG2 5 = 1480 := by
    rw [amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def,
      show Finset.Icc 1 (5 - 2) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), propFactor_one, propFactor_def, propFactor_def,
      unsimplifiedTensorTerm_one _ _ (by decide),
      unsimplifiedTensorTerm_of_linear_two_le _ _ hvac hzlin_tail (k := 2) le_rfl (by decide),
      unsimplifiedTensorTerm_of_linear_two_le _ _ hvac hzlin_tail (k := 3) (by decide)
        (by decide),
      tildeA_of_linear _ _ hvac hzlin_tail (by decide), bCoeff_def,
      Combinatorics.incompleteBellPoly_three_two, Combinatorics.incompleteBellPoly_three_three,
      unit_inv_eq_inv hz1Lin, unit_inv_eq_inv hG2]
    norm_num [Γderiv, zLin, z, Nat.factorial]
  let Γs : ℝ → ℝ := fun x ↦ x ^ 2 + x ^ 3
  let ψs : ℝ → ℝ := fun x ↦ 2 * x + x ^ 2 + x ^ 3
  have hp1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 * x ^ 1) := contDiff_const.mul (contDiff_id.pow 1)
  have hp2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hp3 : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
  have hp12 : ContDiff ℝ ⊤ ((fun x : ℝ ↦ 2 * x ^ 1) + fun x ↦ x ^ 2) := hp1.add hp2
  have hΓs : ContDiff ℝ ⊤ Γs := hp2.add hp3
  have hψs : ContDiff ℝ ⊤ ψs := ((contDiff_const.mul contDiff_id).add hp2).add hp3
  have hψ0 : ψs 0 = 0 := by norm_num [ψs]
  have hd_Γ : ∀ k, iteratedDeriv k Γs 0 =
      (if k = 2 then (Nat.factorial 2 : ℝ) else 0) +
        (if k = 3 then (Nat.factorial 3 : ℝ) else 0) := fun k ↦ by
    rw [show Γs = (fun x : ℝ ↦ x ^ 2) + (fun x : ℝ ↦ x ^ 3) by rfl,
      iteratedDeriv_add (hp2.of_le le_top).contDiffAt (hp3.of_le le_top).contDiffAt,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    simp only [Nat.cast_ite, Nat.cast_zero]
  have hd_ψ : ∀ k, iteratedDeriv k ψs 0 =
      2 * (if k = 1 then (Nat.factorial 1 : ℝ) else 0) +
        (if k = 2 then (Nat.factorial 2 : ℝ) else 0) +
        (if k = 3 then (Nat.factorial 3 : ℝ) else 0) := fun k ↦ by
    rw [show ψs = ((fun x : ℝ ↦ 2 * x ^ 1) + (fun x : ℝ ↦ x ^ 2)) + (fun x : ℝ ↦ x ^ 3) by
        ext x; dsimp only [ψs, Pi.add_apply]; ring,
      iteratedDeriv_add (hp12.of_le le_top).contDiffAt (hp3.of_le le_top).contDiffAt,
      iteratedDeriv_add (hp1.of_le le_top).contDiffAt (hp2.of_le le_top).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero,
      iteratedDeriv_fun_pow_zero]
    simp only [Nat.cast_ite, Nat.cast_zero]
  have hvac_s : deriv Γs (ψs 0) = 0 := by rw [hψ0, ← iteratedDeriv_one, hd_Γ 1]; norm_num
  have hψ1_s : deriv ψs 0 ≠ 0 := by rw [← iteratedDeriv_one, hd_ψ 1]; norm_num
  have hψ2_s : iteratedDeriv 2 ψs 0 ≠ 0 := by rw [hd_ψ 2]; norm_num [Nat.factorial]
  have hψ3_s : iteratedDeriv 3 ψs 0 ≠ 0 := by rw [hd_ψ 3]; norm_num [Nat.factorial]
  have hΓ2_s : iteratedDeriv 2 Γs (ψs 0) ≠ 0 := by rw [hψ0, hd_Γ 2]; norm_num [Nat.factorial]
  have hamp_nz : amputatedAmplitude (fun k ↦ iteratedDeriv k Γs (ψs 0))
      (fun j ↦ iteratedDeriv j ψs 0) (by simpa [iteratedDeriv_one] using hψ1_s.isUnit)
      hΓ2_s.isUnit 4 ≠ 0 := by
    have hlin := (amputatedAmplitude_comp_eq_linear 0 hΓs hψs hvac_s hψ1_s hΓ2_s 4).2.1
    have hvac_r : iteratedDeriv 1 Γs (ψs 0) = 0 := by simpa [iteratedDeriv_one] using hvac_s
    have hztail : ∀ m, 2 ≤ m → (fun m ↦ if m = 1 then deriv ψs 0 else 0) m = 0 :=
      fun m hm ↦ by simp [show m ≠ 1 by omega]
    have hpsi1 : deriv ψs 0 = 2 := by rw [← iteratedDeriv_one, hd_ψ 1]; norm_num
    rw [hlin, amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def,
      show Finset.Icc 1 (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide),
      propFactor_one, propFactor_def, unsimplifiedTensorTerm_one _ _ (by decide),
      unsimplifiedTensorTerm_of_linear_two_le _ _ hvac_r hztail le_rfl (by decide),
      tildeA_of_linear _ _ hvac_r hztail (by decide), bCoeff_def,
      Combinatorics.incompleteBellPoly_two_two, unit_inv_eq_inv, unit_inv_eq_inv, hψ0, hd_Γ 4,
      hd_Γ 3, hd_Γ 2, hpsi1]
    simp [Nat.factorial]
  refine ⟨Γderiv, z, hz1, hG2, by norm_num [z], by norm_num [z], by norm_num [z],
    amputatedAmplitude_eq_linear Γderiv z hvac hz1 hG2 4,
    (amputatedAmplitude_eq_linear Γderiv z hvac hz1 hG2 4).trans hval4,
    amputatedAmplitude_eq_linear Γderiv z hvac hz1 hG2 5,
    (amputatedAmplitude_eq_linear Γderiv z hvac hz1 hG2 5).trans hval5,
    Γs, ψs, hψ1_s, hΓ2_s, hΓs, hψs, hvac_s, hψ2_s, hψ3_s,
    (amputatedAmplitude_comp_eq_linear 0 hΓs hψs hvac_s hψ1_s hΓ2_s 4).2.1, hamp_nz⟩

end Witnesses

end Papers.arxiv_2510_24866
