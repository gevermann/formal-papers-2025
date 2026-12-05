module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02442.DetLowerBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Border Determinantal Lower Bounds and Literal Border-Cost Counterexample

Formalization of Observation 10 (`boolean_sum.tex:590-596`), the border determinantal half of
Theorem 4 (`boolean_sum.tex:320`), and the refutation of the literal
sequence-perturbation border definition in `boolean_sum.tex:285-290` from
Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, and Amir Yehudayoff,
*The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`).

## Main results

* `Papers.arxiv_2502_02442.card_le_two_mul_borderDetComplexity_of_smooth_zero`: smooth border
  Mignon–Ressayre lower bound via formal power-series Hensel lifting over any field.
* `Papers.arxiv_2502_02442.borderDetComplexity_boolSumDiagDet_ge`: Observation 10,
  `underline{dc}(Σ_{x_{1,1}, x_{2,2}} det_n) ≥ 2(n - 2)` (`boolean_sum.tex:590-596`).
* `Papers.arxiv_2502_02442.borderBoolSumCost_det_two_eq_top`: repaired border statement
  `underline{α}_det(2) = ∞` (Theorem 4, `boolean_sum.tex:320`).
* `Papers.arxiv_2502_02442.borderBoolSumCostLiteral_det_two_le_one`,
  `Papers.arxiv_2502_02442.borderBoolSumCostLiteral_det_two_ne_top`: compiling counterexample
  showing that the literal sequence-perturbation definition in `boolean_sum.tex:285-290` satisfies
  `underline{α}^{lit}_det(2) ≤ 1 < ∞`.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib.Circuits.Arithmetic MvPolynomial Matrix Finset
open scoped PowerSeries LaurentSeries

section BorderLowerBound

variable {K : Type*} [Field K]

/-- Recursive coefficients for coefficient-wise Hensel lifting over `K⟦X⟧`. -/
private noncomputable def henselCoeff (P : Polynomial K⟦X⟧) (a1 : K) : ℕ → K
  | 0 => 0
  | k + 1 =>
    -a1⁻¹ * PowerSeries.coeff (k + 1)
      (P.eval (PowerSeries.mk fun m => if _ : m < k + 1 then henselCoeff P a1 m else 0))

/-- Coefficient-wise Hensel lifting for a polynomial `P(t) ∈ K⟦ε⟧[t]` with
`constantCoeff (P.eval 0) = 0` and `constantCoeff (P.derivative.eval 0) ≠ 0`:
there exists `t ∈ K⟦ε⟧` with `t.constantCoeff = 0` and `P.eval t = 0`. -/
private theorem exists_powerSeries_root_of_simple (P : Polynomial K⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P.eval 0) = 0)
    (h1 : PowerSeries.constantCoeff (P.derivative.eval 0) ≠ 0) :
    ∃ t : K⟦X⟧, PowerSeries.constantCoeff t = 0 ∧ P.eval t = 0 := by
  let a1 : K := PowerSeries.constantCoeff (P.derivative.eval 0)
  have ha1 : a1 ≠ 0 := h1
  let c : ℕ → K := henselCoeff P a1
  have hc0 : c 0 = 0 := by simp [c, henselCoeff]
  have hc_succ (k : ℕ) :
      c (k + 1) =
        -a1⁻¹ * PowerSeries.coeff (k + 1)
          (P.eval (PowerSeries.mk fun m => if m < k + 1 then c m else 0)) := by
    simp [c, henselCoeff]
  let t : K⟦X⟧ := PowerSeries.mk c
  have ht0 : PowerSeries.constantCoeff t = 0 := by
    simpa [t] using hc0
  have hpow_coeff : ∀ (j k : ℕ) (u v : K⟦X⟧),
      PowerSeries.constantCoeff u = 0 → PowerSeries.constantCoeff v = 0 →
      (∀ m ≤ k, PowerSeries.coeff m u = PowerSeries.coeff m v) →
      2 ≤ j → ∀ m ≤ k + 1, PowerSeries.coeff m (u ^ j) = PowerSeries.coeff m (v ^ j) := by
    intro j k u v hu0 hv0 hag hj
    have hmul_eq : ∀ (a b a' b' : K⟦X⟧),
        PowerSeries.constantCoeff a = 0 → PowerSeries.constantCoeff a' = 0 →
        PowerSeries.constantCoeff b = 0 → PowerSeries.constantCoeff b' = 0 →
        (∀ r ≤ k, PowerSeries.coeff r a = PowerSeries.coeff r a') →
        (∀ r ≤ k, PowerSeries.coeff r b = PowerSeries.coeff r b') →
        ∀ r ≤ k + 1, PowerSeries.coeff r (a * b) = PowerSeries.coeff r (a' * b') := by
      intro a b a' b' ha0 ha0' hb0 hb0' ha hb r hr
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      have hsum : pq.1 + pq.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
      by_cases hp : pq.1 = 0
      · simp [hp, ha0, ha0']
      · by_cases hq : pq.2 = 0
        · simp [hq, hb0, hb0']
        · rw [ha pq.1 (by omega), hb pq.2 (by omega)]
    have hpow0 (w : K⟦X⟧) (hw : PowerSeries.constantCoeff w = 0) :
        ∀ d, 1 ≤ d → PowerSeries.constantCoeff (w ^ d) = 0 := by
      intro d hd
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [pow_succ, map_mul, hw, mul_zero]
    induction j with
    | zero => omega
    | succ j ih =>
      intro m hm
      rcases eq_or_lt_of_le hj with hj2 | hjgt
      · have hj1 : j = 1 := by omega
        subst hj1
        simpa [sq] using hmul_eq u u v v hu0 hv0 hu0 hv0 hag hag m hm
      · have hjge2 : 2 ≤ j := by omega
        rw [pow_succ, pow_succ]
        refine hmul_eq (u ^ j) u (v ^ j) v (hpow0 u hu0 j (by omega))
          (hpow0 v hv0 j (by omega)) hu0 hv0
          (fun r hr => ih hjge2 r (by omega)) hag m hm
  refine ⟨t, ht0, ?_⟩
  ext k
  rw [map_zero]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hmap (x : K⟦X⟧) : PowerSeries.constantCoeff (P.eval x) =
        (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff x) := by
      rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
      rfl
    calc PowerSeries.constantCoeff (P.eval t)
        = (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff t) := hmap t
      _ = (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff 0) := by
            rw [ht0, map_zero]
      _ = PowerSeries.constantCoeff (P.eval 0) := (hmap 0).symm
      _ = 0 := h0
  | succ k =>
    let trunc : K⟦X⟧ := PowerSeries.mk fun m => if m < k + 1 then c m else 0
    have htr0 : PowerSeries.constantCoeff trunc = 0 := by
      simpa [trunc] using hc0
    have hag : ∀ m ≤ k, PowerSeries.coeff m t = PowerSeries.coeff m trunc := by
      intro m hm
      simp only [t, trunc, PowerSeries.coeff_mk]
      rw [ite_eq_left_iff.2 fun h => absurd (Nat.lt_succ_of_le hm) h]
    have hdiff : PowerSeries.coeff (k + 1) (P.eval t) -
        PowerSeries.coeff (k + 1) (P.eval trunc) =
        a1 * c (k + 1) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
        map_sum, map_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
          PowerSeries.coeff (k + 1) (P.coeff j * t ^ j) -
            PowerSeries.coeff (k + 1) (P.coeff j * trunc ^ j) =
          if j = 1 then PowerSeries.constantCoeff (P.coeff 1) * c (k + 1) else 0 := by
        intro j _
        cases j with
        | zero => simp
        | succ j =>
          cases j with
          | zero =>
            simp only [zero_add, pow_one, ↓reduceIte]
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single (0, k + 1)]
            · simp [t, trunc]
            · intro pq hpq hne
              have hsum : pq.1 + pq.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
              have hq_le : pq.2 ≤ k := by
                by_contra hgt
                have hq : pq.2 = k + 1 := by omega
                have hp : pq.1 = 0 := by omega
                exact hne (Prod.ext hp hq)
              rw [hag pq.2 hq_le, sub_self]
            · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _)) h
          | succ j =>
            simp only [show j + 1 + 1 ≠ 1 by omega, ↓reduceIte]
            rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun pq hpq => ?_
            have hsum : pq.1 + pq.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
            rw [hpow_coeff (j + 2) k t trunc ht0 htr0 hag (by omega) pq.2 (by omega), sub_self]
      rw [Finset.sum_congr rfl hterm]
      have ha1_eq : a1 = PowerSeries.constantCoeff (P.coeff 1) := by
        simp [a1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      rw [ha1_eq]
      by_cases h1deg : 1 ∈ Finset.range (P.natDegree + 1)
      · simp [h1deg]
      · simp only [Finset.sum_ite_eq', h1deg, ↓reduceIte]
        have hP1 : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range, not_lt] at h1deg; omega)
        simp [hP1]
    have hcalc : PowerSeries.coeff (k + 1) (P.eval t) =
        PowerSeries.coeff (k + 1) (P.eval trunc) + a1 * c (k + 1) := by
      linear_combination hdiff
    rw [hcalc, hc_succ k]
    field_simp [ha1]
    ring

/-- **Smooth Border Mignon–Ressayre Lemma**: if `f ∈ K[σ]` vanishes at `a : σ → K` with a
nonzero partial derivative `∂_{i₀} f(a) ≠ 0`, and a `κ × κ` submatrix of `H_f(a)` is invertible,
then `card κ ≤ 2 * underline{dc}(f)` over every field `K`. -/
theorem card_le_two_mul_borderDetComplexity_of_smooth_zero {σ κ : Type*}
    [Finite σ] [Fintype κ] [DecidableEq κ] {f : MvPolynomial σ K} {a : σ → K}
    (ha : eval a f = 0) {i₀ : σ} (hsmooth : eval a (pderiv i₀ f) ≠ 0)
    (row col : κ → σ) (hunit : IsUnit ((hessian a f).submatrix row col).det) :
    (Fintype.card κ : ℕ∞) ≤ 2 * borderDetComplexity f := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hbound : ∀ (k : ℕ) (F : MvPolynomial σ (RatFunc K)), IsBorderApprox F f →
      IsScaledProjection F (genericMatrix (RatFunc K) k).det → Fintype.card κ ≤ 2 * k := by
    intro k F hF hproj
    obtain ⟨g, Q, M, hFeq⟩ := hF
    let Ftilde : MvPolynomial σ K⟦X⟧ :=
      MvPolynomial.map PowerSeries.C f +
        C PowerSeries.X * MvPolynomial.map Polynomial.coeToPowerSeries.ringHom g
    -- Build the canonical field embedding `ιRF : RatFunc K →+* K⸨X⸩` via `IsLocalization.lift`.
    let ιPS : K⟦X⟧ →+* K⸨X⸩ := algebraMap K⟦X⟧ K⸨X⸩
    let ιPoly : Polynomial K →+* K⸨X⸩ := ιPS.comp Polynomial.coeToPowerSeries.ringHom
    have hιPS_inj : Function.Injective ιPS := IsFractionRing.injective K⟦X⟧ K⸨X⸩
    have hcoe_inj : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := K)) := by
      intro p q h
      ext n
      simpa using congrArg (PowerSeries.coeff n) h
    have hιPoly_inj : Function.Injective ιPoly := hιPS_inj.comp hcoe_inj
    have hιPoly_unit : ∀ y : nonZeroDivisors (Polynomial K), IsUnit (ιPoly y) := fun ⟨y, hy⟩ =>
      isUnit_iff_ne_zero.2 (by
        rw [← map_zero ιPoly]
        exact hιPoly_inj.ne (nonZeroDivisors.ne_zero hy))
    let ιRF : RatFunc K →+* K⸨X⸩ :=
      IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (S := RatFunc K) hιPoly_unit
    have hιRF_comp : ιRF.comp (algebraMap (Polynomial K) (RatFunc K)) = ιPoly :=
      RingHom.ext fun p =>
        IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) (S := RatFunc K) hιPoly_unit p
    have hdenom_ne :
        (1 : RatFunc K) + RatFunc.X * algebraMap (Polynomial K) (RatFunc K) Q ≠ 0 := by
      have hpoly : (1 + Polynomial.X * Q : Polynomial K) ≠ 0 := by
        intro h
        have hc := congrArg (fun p : Polynomial K => p.coeff 0) h
        simp at hc
      have hmap : algebraMap (Polynomial K) (RatFunc K) (1 + Polynomial.X * Q) =
          1 + RatFunc.X * algebraMap (Polynomial K) (RatFunc K) Q := by
        simp [map_add, map_mul, RatFunc.algebraMap_X]
      rw [← hmap, ← map_zero (algebraMap (Polynomial K) (RatFunc K))]
      exact (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne hpoly
    have hscale_ne :
        (RatFunc.X ^ M / (1 + RatFunc.X * algebraMap (Polynomial K) (RatFunc K) Q) : RatFunc K) ≠
          0 :=
      div_ne_zero (zpow_ne_zero M (RatFunc.X_ne_zero (K := K))) hdenom_ne
    have hFtilde_proj : IsScaledProjection (MvPolynomial.map ιPS Ftilde)
        (genericMatrix K⸨X⸩ k).det := by
      obtain ⟨c, ρ, hc, hρ⟩ := hproj
      let s : RatFunc K :=
        (RatFunc.X ^ M / (1 + RatFunc.X * algebraMap (Polynomial K) (RatFunc K) Q))⁻¹
      have hs : s ≠ 0 := inv_ne_zero hscale_ne
      have hFtilde_eq : MvPolynomial.map ιPS Ftilde =
          C (ιRF (s * c)) *
            projection (fun j => (ρ j).map id ιRF) (genericMatrix K⸨X⸩ k).det := by
        have hF_rearr : MvPolynomial.map RatFunc.C f +
            C (RatFunc.X : RatFunc K) *
              MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) g =
            C s * F := by
          rw [hFeq, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hscale_ne, map_one, one_mul]
        have hmap_lhs : MvPolynomial.map ιPS Ftilde = MvPolynomial.map ιRF (C s * F) := by
          rw [← hF_rearr]
          simp only [Ftilde, map_add, map_mul, map_C, MvPolynomial.map_map]
          have h1 : ιPS.comp PowerSeries.C = ιRF.comp RatFunc.C := by
            refine RingHom.ext fun x => ?_
            have hx := congrFun (congrArg DFunLike.coe hιRF_comp) (Polynomial.C x)
            simpa [ιPoly, RatFunc.algebraMap_C] using hx.symm
          have h2 : ιPS PowerSeries.X = ιRF RatFunc.X := by
            have hx := congrFun (congrArg DFunLike.coe hιRF_comp) Polynomial.X
            simpa [ιPoly, RatFunc.algebraMap_X] using hx.symm
          rw [h1, h2, hιRF_comp]
        rw [hmap_lhs, ← hρ, map_mul, map_mul, map_C, map_C, ← mul_assoc, ← MvPolynomial.C_mul,
          ← map_mul]
        congr 1
        have hdet_map : (genericMatrix K⸨X⸩ k).det =
            MvPolynomial.map ιRF (genericMatrix (RatFunc K) k).det := by
          rw [RingHom.map_det]
          congr 1
          ext i j
          simp [genericMatrix]
        rw [hdet_map]
        have hproj_map (P : MvPolynomial (Fin (k * k)) (RatFunc K)) :
            MvPolynomial.map ιRF (projection ρ P) =
            projection (fun j => (ρ j).map id ιRF) (MvPolynomial.map ιRF P) := by
          induction P using MvPolynomial.induction_on with
          | C b => simp
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p j hp =>
            simp only [map_mul, projection_X, map_X, hp]
            rcases ρ j with x | b <;> simp
        exact hproj_map _
      have hsc_ne : ιRF (s * c) ≠ 0 := by
        rw [← map_zero ιRF]
        exact (RingHom.injective ιRF).ne (mul_ne_zero hs hc)
      exact ⟨ιRF (s * c), fun j => (ρ j).map id ιRF, hsc_ne, hFtilde_eq.symm⟩
    -- Build `P(t) = Ftilde(a + t e_{i₀}) ∈ K⟦X⟧[t]` and solve via Hensel lifting.
    let line : σ → Polynomial K⟦X⟧ := fun j =>
      if j = i₀ then Polynomial.C (PowerSeries.C (a i₀)) + Polynomial.X
      else Polynomial.C (PowerSeries.C (a j))
    let P : Polynomial K⟦X⟧ := aeval line Ftilde
    have hcc_Ftilde : MvPolynomial.map PowerSeries.constantCoeff Ftilde = f := by
      simp only [Ftilde, map_add, map_mul, map_C, MvPolynomial.map_map]
      have h1 : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id K :=
        RingHom.ext fun x => by simp
      rw [h1, MvPolynomial.map_id, PowerSeries.constantCoeff_X, map_zero, zero_mul, add_zero]
    have hcc_eval (q : MvPolynomial σ K⟦X⟧) (v : σ → K⟦X⟧) :
        PowerSeries.constantCoeff (eval v q) =
          eval (fun j => PowerSeries.constantCoeff (v j))
            (MvPolynomial.map PowerSeries.constantCoeff q) := by
      induction q using MvPolynomial.induction_on with
      | C b => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ j h₁ => simp [map_mul, h₁]
    have hP0 : PowerSeries.constantCoeff (P.eval 0) = 0 := by
      have hev : P.eval 0 = eval (fun j => PowerSeries.C (a j)) Ftilde := by
        have hcomp : (Polynomial.aeval (0 : K⟦X⟧)).comp (aeval line) =
            MvPolynomial.aeval (fun j => PowerSeries.C (a j)) := by
          refine algHom_ext fun j => ?_
          by_cases hj : j = i₀ <;> simp [line, hj]
        exact AlgHom.congr_fun hcomp Ftilde
      rw [hev, hcc_eval, hcc_Ftilde]
      simpa using ha
    have hP1 : PowerSeries.constantCoeff (P.derivative.eval 0) ≠ 0 := by
      have hderiv : P.derivative = aeval line (pderiv i₀ Ftilde) := by
        have hgen (Q' : MvPolynomial σ K⟦X⟧) :
            (aeval line Q').derivative = aeval line (pderiv i₀ Q') := by
          induction Q' using MvPolynomial.induction_on with
          | C b => simp
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p j hp =>
            simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz,
              pderiv_X, smul_eq_mul, map_add]
            by_cases hj : j = i₀
            · subst hj
              simp only [line, ↓reduceIte, map_add, Polynomial.derivative_C,
                Polynomial.derivative_X, zero_add, Pi.single_eq_same, map_one, mul_one]
              ring
            · simp only [line, hj, ↓reduceIte, Polynomial.derivative_C,
                mul_zero, add_zero, Pi.single_eq_of_ne hj, map_zero]
              ring
        exact hgen Ftilde
      have hev : (aeval line (pderiv i₀ Ftilde)).eval 0 =
          eval (fun j => PowerSeries.C (a j)) (pderiv i₀ Ftilde) := by
        have hcomp : (Polynomial.aeval (0 : K⟦X⟧)).comp (aeval line) =
            MvPolynomial.aeval (fun j => PowerSeries.C (a j)) := by
          refine algHom_ext fun j => ?_
          by_cases hj : j = i₀ <;> simp [line, hj]
        exact AlgHom.congr_fun hcomp _
      rw [hderiv, hev, hcc_eval, ← pderiv_map, hcc_Ftilde]
      simpa using hsmooth
    obtain ⟨t, ht0, hPt⟩ := exists_powerSeries_root_of_simple P hP0 hP1
    let aTilde : σ → K⟦X⟧ := fun j =>
      if j = i₀ then PowerSeries.C (a i₀) + t else PowerSeries.C (a j)
    have haTilde_root : eval aTilde Ftilde = 0 := by
      have hcomp : (Polynomial.aeval t).comp (aeval line) = MvPolynomial.aeval aTilde := by
        refine algHom_ext fun j => ?_
        by_cases hj : j = i₀ <;> simp [line, aTilde, hj]
      simpa [P] using (AlgHom.congr_fun hcomp Ftilde).symm.trans hPt
    have heval_map_ps (q : MvPolynomial σ K⟦X⟧) :
        eval (ιPS ∘ aTilde) (MvPolynomial.map ιPS q) = ιPS (eval aTilde q) := by
      induction q using MvPolynomial.induction_on with
      | C b => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ j h₁ => simp [map_mul, h₁]
    have hL_root : eval (ιPS ∘ aTilde) (MvPolynomial.map ιPS Ftilde) = 0 := by
      rw [heval_map_ps, haTilde_root, map_zero]
    have hMR := rank_hessian_le_two_mul_of_isScaledProjection_det hFtilde_proj hL_root
    have hhess_map : hessian (ιPS ∘ aTilde) (MvPolynomial.map ιPS Ftilde) =
        (hessian aTilde Ftilde).map ιPS := by
      ext x y
      simp only [hessian, Matrix.map_apply, pderiv_map, heval_map_ps]
    have hhess_cc : (hessian aTilde Ftilde).map PowerSeries.constantCoeff = hessian a f := by
      ext x y
      simp only [hessian, Matrix.map_apply]
      rw [hcc_eval, ← pderiv_map, ← pderiv_map, hcc_Ftilde]
      congr 2
      funext j
      by_cases hj : j = i₀ <;> simp [aTilde, hj, ht0]
    have hdet_ne : ((hessian (ιPS ∘ aTilde) (MvPolynomial.map ιPS Ftilde)).submatrix row col).det ≠
        0 := by
      rw [hhess_map]
      have hdet_eq :
          (((hessian aTilde Ftilde).map ιPS).submatrix row col).det =
            ιPS ((hessian aTilde Ftilde).submatrix row col).det := by
        rw [RingHom.map_det]
        rfl
      rw [hdet_eq, ← map_zero ιPS]
      have hne_ps : ((hessian aTilde Ftilde).submatrix row col).det ≠ 0 := by
        intro h0
        have hcc0 := congrArg PowerSeries.constantCoeff h0
        rw [RingHom.map_det, map_zero] at hcc0
        have hsub_cc :
            PowerSeries.constantCoeff.mapMatrix ((hessian aTilde Ftilde).submatrix row col) =
              (hessian a f).submatrix row col := by
          rw [← hhess_cc]; rfl
        rw [hsub_cc] at hcc0
        exact hunit.ne_zero hcc0
      exact hιPS_inj.ne hne_ps
    let H_L := hessian (ιPS ∘ aTilde) (MvPolynomial.map ιPS Ftilde)
    let P_row : Matrix κ σ K⸨X⸩ := Matrix.of fun r x => if row r = x then 1 else 0
    let P_col : Matrix σ κ K⸨X⸩ := Matrix.of fun x c => if col c = x then 1 else 0
    have hsub_mul : H_L.submatrix row col = P_row * H_L * P_col := by
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, P_row, P_col, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hrank_sub : (H_L.submatrix row col).rank = Fintype.card κ :=
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet_ne))
    have hcard_le : Fintype.card κ ≤ H_L.rank := by
      calc Fintype.card κ
          = (H_L.submatrix row col).rank := hrank_sub.symm
        _ = (P_row * H_L * P_col).rank := by rw [hsub_mul]
        _ ≤ (P_row * H_L).rank := Matrix.rank_mul_le_left _ _
        _ ≤ H_L.rank := Matrix.rank_mul_le_right _ _
    exact hcard_le.trans hMR
  have hhalf : (((Fintype.card κ + 1) / 2 : ℕ) : ℕ∞) ≤ borderDetComplexity f := by
    rw [le_borderDetComplexity_iff]
    intro k F hF hproj
    have := hbound k F hF hproj
    exact_mod_cast (show (Fintype.card κ + 1) / 2 ≤ k by omega)
  calc (Fintype.card κ : ℕ∞)
      ≤ ((2 * ((Fintype.card κ + 1) / 2) : ℕ) : ℕ∞) := by exact_mod_cast (by omega)
    _ = 2 * (((Fintype.card κ + 1) / 2 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ 2 * borderDetComplexity f := by gcongr

/-- **Observation 10 (`boolean_sum.tex:590-596`)**:
`underline{dc}(Σ_{x_{1,1}, x_{2,2}} det_n) ≥ 2(n - 2)` over every field with `2 ≠ 0`. -/
theorem borderDetComplexity_boolSumDiagDet_ge (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ((2 * (n - 2) : ℕ) : ℕ∞) ≤ borderDetComplexity (boolSumDiagDet K n) := by
  by_cases hn : 2 ≤ n
  · have hs : eval (detZeroPoint K n)
        (pderiv (finProdFinEquiv ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)))
          (boolSumDiagDet K n)) ≠ 0 := by
      rw [pderiv_01_boolSumDiagDet_detZeroPoint K hn]
      exact neg_ne_zero.2 h2
    have hle := card_le_two_mul_borderDetComplexity_of_smooth_zero
      (eval_boolSumDiagDet_detZeroPoint K h2 hn) hs
      (fun p => finProdFinEquiv (hessSubIndex hn p))
      (fun p => finProdFinEquiv (hessSubIndex hn p))
      (isUnit_submatrix_hessian_boolSumDiagDet K h2 hn)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
    rw [le_borderDetComplexity_iff]
    intro k F hF hproj
    have hk : borderDetComplexity (boolSumDiagDet K n) ≤ k := borderDetComplexity_le hF hproj
    have h2le : ((4 * (n - 2) : ℕ) : ℕ∞) ≤ 2 * (k : ℕ∞) := hle.trans (by gcongr)
    have hnat : 4 * (n - 2) ≤ 2 * k := by
      rw [show (2 : ℕ∞) * (k : ℕ∞) = ((2 * k : ℕ) : ℕ∞) by push_cast; rfl] at h2le
      exact_mod_cast h2le
    exact_mod_cast (show 2 * (n - 2) ≤ k by omega)
  · have : n - 2 = 0 := by omega
    simp [this]

/-- **Theorem 4 (repaired border statement, `boolean_sum.tex:320`)**:
`underline{α}_det(2) = ∞` over every field with `2 ≠ 0`. -/
theorem borderBoolSumCost_det_two_eq_top (h2 : (2 : K) ≠ 0) :
    borderBoolSumCost (detFamily K) 2 = ⊤ := by
  rw [borderBoolSumCost_eq_top_iff]
  intro k hk
  obtain ⟨F, hF, hproj⟩ := hk (k + 5) (diagPairSet (k + 5)) (card_diagPairSet_le_two _)
  dsimp only [detFamily] at F hF hproj
  have hdiag : boolSumOn (diagPairSet (k + 5)) (genericMatrix K (k + 5)).det =
      boolSumDiagDet K (k + 5) := (boolSumDiagDet_eq K (k + 5)).symm
  rw [hdiag] at hF
  have hmap_det : MvPolynomial.map RatFunc.C (genericMatrix K (k + 5 + k)).det =
      (genericMatrix (RatFunc K) (k + 5 + k)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [genericMatrix]
  have hproj' : IsSimpleScaledProjection F (genericMatrix (RatFunc K) (k + 5 + k)).det := by
    obtain ⟨c, ρ, hc, hs, hP⟩ := hproj
    refine ⟨c, ρ, hc, hs, ?_⟩
    rw [← hmap_det]
    exact hP
  have hle : borderDetComplexity (boolSumDiagDet K (k + 5)) ≤ ((k + 5 + k : ℕ) : ℕ∞) :=
    borderDetComplexity_le hF hproj'.isScaledProjection
  have hge := borderDetComplexity_boolSumDiagDet_ge (K := K) h2 (k + 5)
  have hnat : 2 * (k + 5 - 2) ≤ k + 5 + k := by exact_mod_cast hge.trans hle
  omega

end BorderLowerBound

/-! ### Counterexample to the literal border definition (`boolean_sum.tex:285-290`) -/

/-- Recursive border sequence `F_i ∈ K[ε][Fin (i * i)]` approximating `det_i` (with `M = 0`,
`Q = 0`) whose `(n + 1)`-st perturbation encodes all Boolean sums `Σ_S F_n` (`|S| ≤ 2`) via
Lagrange interpolation in `x_{0, n}` while row `n` annihilates `det_{n+1}`. -/
private noncomputable def counterexampleSeq (K : Type*) [Field K] :
    (i : ℕ) → MvPolynomial (Fin (i * i)) (Polynomial K)
  | 0 => (genericMatrix (Polynomial K) 0).det
  | 1 => (genericMatrix (Polynomial K) 1).det + C Polynomial.X * C 2
  | n + 2 =>
    let prev := counterexampleSeq K (n + 1)
    let Slist : List (Finset (Fin ((n + 1) * (n + 1)))) :=
      (Finset.univ.filter fun S : Finset (Fin ((n + 1) * (n + 1))) => S.card ≤ 2).toList
    let embed : Fin ((n + 1) * (n + 1)) → Fin ((n + 2) * (n + 2)) := fun k =>
      let rc := finProdFinEquiv.symm k
      finProdFinEquiv (rc.1.castSucc, rc.2.castSucc)
    let w : Fin ((n + 2) * (n + 2)) :=
      finProdFinEquiv (⟨0, by omega⟩, ⟨n + 1, by omega⟩)
    let g : MvPolynomial (Fin ((n + 2) * (n + 2))) (Polynomial K) :=
      ∑ r : Fin Slist.length,
        (∏ j ∈ Finset.univ.erase r, (X w - C (Polynomial.X ^ (j.1 + 1)))) *
          rename embed (boolSumOn Slist[r] prev)
    (genericMatrix (Polynomial K) (n + 2)).det + C Polynomial.X * g

section BorderCounterexample

variable {K : Type*} [Field K]

private theorem counterexampleSeq_isBorderApprox (i : ℕ) :
    IsBorderApprox
      (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) (counterexampleSeq K i))
      (genericMatrix K i).det := by
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hmap_det_poly (m : ℕ) :
      MvPolynomial.map ι (genericMatrix (Polynomial K) m).det =
        MvPolynomial.map RatFunc.C (genericMatrix K m).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext r c
    simp [genericMatrix]
  cases i with
  | zero =>
    refine ⟨0, 0, 0, ?_⟩
    change MvPolynomial.map ι (genericMatrix (Polynomial K) 0).det = _
    rw [hmap_det_poly 0]
    simp
  | succ i =>
    cases i with
    | zero =>
      refine ⟨C 2, 0, 0, ?_⟩
      change MvPolynomial.map ι ((genericMatrix (Polynomial K) 1).det + C Polynomial.X * C 2) = _
      rw [map_add, map_mul, map_C, hmap_det_poly 1]
      simp [ι, RatFunc.algebraMap_X]
    | succ n =>
      let prev := counterexampleSeq K (n + 1)
      let Slist : List (Finset (Fin ((n + 1) * (n + 1)))) :=
        (Finset.univ.filter fun S : Finset (Fin ((n + 1) * (n + 1))) => S.card ≤ 2).toList
      let embed : Fin ((n + 1) * (n + 1)) → Fin ((n + 2) * (n + 2)) := fun k =>
        let rc := finProdFinEquiv.symm k
        finProdFinEquiv (rc.1.castSucc, rc.2.castSucc)
      let w : Fin ((n + 2) * (n + 2)) :=
        finProdFinEquiv (⟨0, by omega⟩, ⟨n + 1, by omega⟩)
      let g : MvPolynomial (Fin ((n + 2) * (n + 2))) (Polynomial K) :=
        ∑ r : Fin Slist.length,
          (∏ j ∈ Finset.univ.erase r, (X w - C (Polynomial.X ^ (j.1 + 1)))) *
            rename embed (boolSumOn Slist[r] prev)
      refine ⟨g, 0, 0, ?_⟩
      change MvPolynomial.map ι ((genericMatrix (Polynomial K) (n + 2)).det + C Polynomial.X * g)
        = _
      rw [map_add, map_mul, map_C, hmap_det_poly (n + 2)]
      simp [ι, RatFunc.algebraMap_X]

private theorem counterexampleSeq_boolSum_proj (n : ℕ) (S : Finset (Fin (n * n)))
    (hS : S.card ≤ 2) :
    IsSimpleScaledProjection
      (boolSumOn S (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))
        (counterexampleSeq K n)))
      (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))
        (counterexampleSeq K (n + 1))) := by
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  cases n with
  | zero =>
    have hS0 : S = ∅ := by
      ext x; exact Fin.elim0 x
    subst hS0
    refine ⟨(RatFunc.X : RatFunc K)⁻¹, fun _ => Sum.inr 0,
      inv_ne_zero (RatFunc.X_ne_zero (K := K)), fun _ _ _ h => by simp at h, ?_⟩
    change C (RatFunc.X : RatFunc K)⁻¹ *
        projection (fun _ => Sum.inr 0)
          (MvPolynomial.map ι ((genericMatrix (Polynomial K) 1).det + C Polynomial.X * C 2)) =
      boolSumOn ∅ (MvPolynomial.map ι (genericMatrix (Polynomial K) 0).det)
    have hdet1 : (genericMatrix (Polynomial K) 1).det = X 0 := by
      rw [Matrix.det_unique]
      rfl
    have hdet0 : (genericMatrix (Polynomial K) 0).det = 1 := Matrix.det_isEmpty
    rw [hdet1, hdet0, boolSumOn_empty, map_add, map_mul, map_X, map_C, map_C, map_one,
      map_add, map_mul, projection_X, projection_C, projection_C, Sum.elim_inr, map_zero,
      zero_add, ← mul_assoc, ← MvPolynomial.C_mul]
    have hX : ι Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
    rw [hX, inv_mul_cancel₀ (RatFunc.X_ne_zero (K := K)), map_one, one_mul, map_ofNat, mul_one]
  | succ m =>
    let prev := counterexampleSeq K (m + 1)
    let Slist : List (Finset (Fin ((m + 1) * (m + 1)))) :=
      (Finset.univ.filter fun T : Finset (Fin ((m + 1) * (m + 1))) => T.card ≤ 2).toList
    have hSmem : S ∈ Slist := by
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hS⟩
    obtain ⟨r_idx, hr_lt, hr_eq⟩ := List.mem_iff_getElem.1 hSmem
    let r : Fin Slist.length := ⟨r_idx, hr_lt⟩
    let embed : Fin ((m + 1) * (m + 1)) → Fin ((m + 2) * (m + 2)) := fun k =>
      let rc := finProdFinEquiv.symm k
      finProdFinEquiv (rc.1.castSucc, rc.2.castSucc)
    let w : Fin ((m + 2) * (m + 2)) :=
      finProdFinEquiv (⟨0, by omega⟩, ⟨m + 1, by omega⟩)
    let ρ : Fin ((m + 2) * (m + 2)) → Fin ((m + 1) * (m + 1)) ⊕ RatFunc K := fun idx =>
      let rc := finProdFinEquiv.symm idx
      if hr : rc.1.1 < m + 1 then
        if hc : rc.2.1 < m + 1 then
          Sum.inl (finProdFinEquiv (⟨rc.1.1, hr⟩, ⟨rc.2.1, hc⟩))
        else if idx = w then Sum.inr (RatFunc.X ^ (r.1 + 1))
        else Sum.inr 0
      else Sum.inr 0
    have hρ_simple : IsSimpleMap ρ := by
      intro x y₁ y₂ h₁ h₂
      simp only [ρ] at h₁ h₂
      split_ifs at h₁
      split_ifs at h₂
      have heq := Equiv.injective finProdFinEquiv (Sum.inl.inj (h₁.trans h₂.symm))
      have h1' : (finProdFinEquiv.symm y₁).1 = (finProdFinEquiv.symm y₂).1 :=
        Fin.ext (congrArg (fun p : Fin (m + 1) × Fin (m + 1) => p.1.1) heq)
      have h2' : (finProdFinEquiv.symm y₁).2 = (finProdFinEquiv.symm y₂).2 :=
        Fin.ext (congrArg (fun p : Fin (m + 1) × Fin (m + 1) => p.2.1) heq)
      exact finProdFinEquiv.symm.injective (Prod.ext h1' h2')
    have hρ_embed (k : Fin ((m + 1) * (m + 1))) : ρ (embed k) = Sum.inl k := by
      simp only [ρ, embed, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
        Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
    have hρ_w : ρ w = Sum.inr (RatFunc.X ^ (r.1 + 1)) := by
      simp only [ρ, w, Equiv.symm_apply_apply]
      have h0lt : (⟨0, by omega⟩ : Fin (m + 2)).1 < m + 1 := by simp
      simp [h0lt]
    have hρ_lastRow (c : Fin (m + 2)) :
        ρ (finProdFinEquiv (⟨m + 1, by omega⟩, c)) = Sum.inr 0 := by
      simp only [ρ, Equiv.symm_apply_apply]
      simp
    let cr : RatFunc K := ∏ j ∈ Finset.univ.erase r,
      ((RatFunc.X : RatFunc K) ^ (r.1 + 1) - RatFunc.X ^ (j.1 + 1))
    have hcr_ne : cr ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hjr : j ≠ r := Finset.ne_of_mem_erase hj
      intro heq
      have hpow : (RatFunc.X : RatFunc K) ^ (r.1 + 1) = RatFunc.X ^ (j.1 + 1) :=
        sub_eq_zero.1 heq
      have hpoly : (Polynomial.X : Polynomial K) ^ (r.1 + 1) = Polynomial.X ^ (j.1 + 1) := by
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simpa [map_pow, RatFunc.algebraMap_X] using hpow
      have hdeg := congrArg Polynomial.natDegree hpoly
      simp only [Polynomial.natDegree_X_pow] at hdeg
      exact hjr (Fin.ext (by omega))
    have hscale_ne : ((RatFunc.X : RatFunc K) * cr)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (RatFunc.X_ne_zero (K := K)) hcr_ne)
    refine ⟨((RatFunc.X : RatFunc K) * cr)⁻¹, ρ, hscale_ne, hρ_simple, ?_⟩
    have hdet0 : projection ρ (MvPolynomial.map ι (genericMatrix (Polynomial K) (m + 2)).det) =
        0 := by
      have hdet_eq : MvPolynomial.map ι (genericMatrix (Polynomial K) (m + 2)).det =
          (genericMatrix (RatFunc K) (m + 2)).det := by
        rw [RingHom.map_det]
        congr 1
        ext i j
        simp [genericMatrix]
      rw [hdet_eq, AlgHom.map_det]
      refine Matrix.det_eq_zero_of_row_eq_zero (⟨m + 1, by omega⟩ : Fin (m + 2)) fun c => ?_
      simp [genericMatrix, hρ_lastRow c]
    have hproj_embed (P : MvPolynomial (Fin ((m + 1) * (m + 1))) (RatFunc K)) :
        projection ρ (rename embed P) = P := by
      rw [projection, aeval_rename]
      have hfun : (fun i => Sum.elim X (fun a => C a) (ρ i)) ∘ embed = X := by
        funext k; simp [hρ_embed k]
      rw [hfun]
      exact aeval_X_left_apply P
    have hbool_map (T : Finset (Fin ((m + 1) * (m + 1)))) :
        MvPolynomial.map ι (boolSumOn T prev) = boolSumOn T (MvPolynomial.map ι prev) := by
      have hsub_map (b : Polynomial K) :
          MvPolynomial.map ι (projection (substSetConst T b) prev) =
          projection (substSetConst T (ι b)) (MvPolynomial.map ι prev) := by
        induction prev using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p k hp =>
          simp only [map_mul, projection_X, map_X, hp]
          by_cases hk : k ∈ T
          · simp [substSetConst_apply_mem hk]
          · simp [substSetConst_apply_notMem hk]
      simp only [boolSumOn_eq, map_add, hsub_map, map_zero, map_one]
    have hfactor (j : Fin Slist.length) :
        projection ρ (MvPolynomial.map ι (X w - C (Polynomial.X ^ (j.1 + 1)))) =
          C ((RatFunc.X : RatFunc K) ^ (r.1 + 1) - RatFunc.X ^ (j.1 + 1)) := by
      have hX : ι (Polynomial.X ^ (j.1 + 1)) = RatFunc.X ^ (j.1 + 1) := by
        rw [map_pow, RatFunc.algebraMap_X]
      rw [map_sub, map_X, map_C, hX, map_sub, projection_X, projection_C, hρ_w, Sum.elim_inr,
        map_sub]
    change C ((RatFunc.X * cr)⁻¹) *
        projection ρ (MvPolynomial.map ι (counterexampleSeq K (m + 2))) =
      boolSumOn S (MvPolynomial.map ι prev)
    dsimp only [counterexampleSeq]
    rw [map_add, map_mul, map_C, RatFunc.algebraMap_X, map_add, hdet0, zero_add, map_mul,
      projection_C, map_sum, map_sum, Finset.sum_eq_single r]
    · rw [map_mul, map_mul, map_prod, map_prod]
      have hprod :
          (∏ j ∈ Finset.univ.erase r,
              projection ρ (MvPolynomial.map ι (X w - C (Polynomial.X ^ (j.1 + 1))))) =
            C cr := by
        simp_rw [hfactor]
        rw [← map_prod C]
      change C ((RatFunc.X * cr)⁻¹) * (C RatFunc.X *
          ((∏ j ∈ Finset.univ.erase r,
              projection ρ (MvPolynomial.map ι (X w - C (Polynomial.X ^ (j.1 + 1))))) *
            projection ρ (MvPolynomial.map ι (rename embed (boolSumOn Slist[r] prev))))) = _
      rw [hprod, map_rename, hproj_embed, hbool_map]
      have hS_eq : Slist[r] = S := hr_eq
      rw [hS_eq, ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
        mul_assoc ((RatFunc.X * cr)⁻¹),
        inv_mul_cancel₀ (mul_ne_zero (RatFunc.X_ne_zero (K := K)) hcr_ne), map_one, one_mul]
    · intro r' _ hr'
      rw [map_mul, map_mul, map_prod, map_prod]
      change (∏ j ∈ Finset.univ.erase r',
            projection ρ (MvPolynomial.map ι (X w - C (Polynomial.X ^ (j.1 + 1))))) * _ = 0
      have hzero :
          (∏ j ∈ Finset.univ.erase r',
              projection ρ (MvPolynomial.map ι (X w - C (Polynomial.X ^ (j.1 + 1))))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hr'.symm, Finset.mem_univ r⟩) ?_
        rw [hfactor, sub_self, map_zero]
      rw [hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h

/-- **Refutation of the literal border-cost claim (`boolean_sum.tex:285-290, 320`)**:
Under the literal sequence-perturbation definition `borderBoolSumCostLiteral` from
`boolean_sum.tex:285-290`, the determinant satisfies `underline{α}^{lit}_det(2) ≤ 1`. -/
theorem borderBoolSumCostLiteral_det_two_le_one :
    borderBoolSumCostLiteral (detFamily K) 2 ≤ 1 :=
  borderBoolSumCostLiteral_le
    (fun i => MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) (counterexampleSeq K i))
    (fun i => counterexampleSeq_isBorderApprox i)
    (boolSumCost_le fun n S hS => counterexampleSeq_boolSum_proj n S hS)

/-- Disproof of the literal claim `underline{α}^{lit}_det(2) = ∞` (`boolean_sum.tex:285-290, 320`):
under the literal sequence-perturbation definition,
`borderBoolSumCostLiteral (detFamily K) 2 ≠ ⊤`. -/
theorem borderBoolSumCostLiteral_det_two_ne_top :
    borderBoolSumCostLiteral (detFamily K) 2 ≠ ⊤ := by
  intro htop
  have hle := borderBoolSumCostLiteral_det_two_le_one (K := K)
  rw [htop] at hle
  exact absurd hle (by simp)

end BorderCounterexample

end Papers.arxiv_2502_02442
