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
public import PaperLib.Combinatorics.Enumerative.WardPolynomial
public import PaperLib.Combinatorics.Enumerative.BellComposition
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Tactic.Field
import TauCeti.RingTheory.Binomial

/-!
# Linear-Limit Covariance and First-Order Derivative Decomposition (Section 4.1)

Formalization of Section 4.1 (`counting.tex:1085-1145`) of Mohammad Alminawi, *Covariance of
Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`); continued in
`Papers/arxiv_2510_24866/CovarianceFirstOrder.lean`.

## Main declarations

- **Covariant tensor sum (`counting.tex:1085-1088`)**: `covariantTensorSum`,
  `covariantTensorSum_def`, `covariantTensorSum_eq_sum_wardPoly`.
- **Linear field redefinition theorem (`counting.tex:1094-1105`)**:
  `amputatedAmplitude_of_linear`.
- **Multivariate setup and partial-derivative decomposition (`counting.tex:1109-1145`)**:
  `zPoly`, `evalZero`, `hz1Poly`, `hG2Poly`, `pderiv_tildeA_evalZero`,
  `pderiv_incompleteBellPoly_div_X`, `pderiv_bell_tildeA_evalZero`,
  `pderiv_incompleteBellPoly_zPoly`, `pderiv_bell_z_evalZero`, `firstDerivSum`,
  `secondDerivSum`, `pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum`.

## Formalization notes

- **Prose $z_1$ exponent (`counting.tex:1092`)**: mentions $z_1^{n+2}$ while
  `counting.tex:1086, 1103` give $z_1^n$.
- **Bell ellipsis (`counting.tex:1095`)**: $B_{n+1,r}(z_1,\dots,z_{n+2})$ prints $z_{n+2}$ for
  $z_{n-r+2}$.
- **Differentiated tensor sum (`counting.tex:1110`)**: `\label{Differentiation by z_i}` omits
  $(\Gamma^{(2)})^{k-1}$ in the denominator, writes $\binom{k-3}{j}$ for $\binom{k-2}{j}$, and
  writes $\sum_{m=0}^n \binom{n}{m}$ for $\sum_{m=0}^{n-2} \binom{n-2}{m}$.
- **Intermediate propagator exponent (`counting.tex:1116`)**: writes $(\Gamma^{(2)})^k$ instead of
  $(\Gamma^{(2)})^{k-1}$ (restored at `counting.tex:1124-1125`).
- **Linear subtraction in $\partial \tilde{a}_r / \partial z_i$ (`counting.tex:1120`)**: omits
  $-r \Gamma^{(2)} z_1 \delta_{r,i}$ from $\partial \tilde{a}_r / \partial z_i$; at $r = i$,
  $\binom{i+1}{i}\Gamma^{(2)} z_1 - i\Gamma^{(2)} z_1 = \Gamma^{(2)} z_1$ (matching
  `counting.tex:1124`).
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. Covariant Tensor Sum (`counting.tex:1085-1088`) -/

section CovariantSum

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The manifestly covariant $n$-point amputated tensor sum (`counting.tex:1085-1088`),
stripped of the $z_1^n$ Jacobian factor:
$\sum_{k=1}^{n-2} (-1)^{k-1} (\Gamma^{(2)})^{-(k-1)} \frac{(n + k - 2)!}{(n - 2)!}
  B_{n - 2, k}\!\left(\frac{1}{2}\Gamma^{(3)}, \frac{1}{3}\Gamma^{(4)}, \dots\right)$. -/
noncomputable def covariantTensorSum (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
      algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
      Combinatorics.incompleteBellPoly (n - 2) k
        (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))

/-- Definitional unfolding of `covariantTensorSum`. -/
theorem covariantTensorSum_def (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantTensorSum Γderiv hG2 n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
          Combinatorics.incompleteBellPoly (n - 2) k
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2)) := by rfl

/-- At $n = 0$, `covariantTensorSum` vanishes. -/
@[simp]
theorem covariantTensorSum_zero (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) :
    covariantTensorSum Γderiv hG2 0 = 0 := by
  simp [covariantTensorSum_def]

/-- At $n = 1$, `covariantTensorSum` vanishes. -/
@[simp]
theorem covariantTensorSum_one (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) :
    covariantTensorSum Γderiv hG2 1 = 0 := by
  simp [covariantTensorSum_def]

/-- At $n = 2$, `covariantTensorSum` vanishes. -/
@[simp]
theorem covariantTensorSum_two (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2)) :
    covariantTensorSum Γderiv hG2 2 = 0 := by
  simp [covariantTensorSum_def]

/-- Expressing `covariantTensorSum` in terms of `Combinatorics.wardPoly` (`2 ≤ n`, and vacuously
for all `n : ℕ`). -/
theorem covariantTensorSum_eq_sum_wardPoly (Γderiv : ℕ → R) (hG2 : IsUnit (Γderiv 2))
    (n : ℕ) :
    covariantTensorSum Γderiv hG2 n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          Combinatorics.wardPoly (n - 2) k (fun r ↦ Γderiv (r + 2)) := by
  rw [covariantTensorSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hn2 : 2 ≤ n := by omega
  rw [Combinatorics.wardPoly_def, show n - 2 + k = n + k - 2 by omega]
  ring

end CovariantSum

/-! ### 2. Linear Field Redefinition Theorem (`counting.tex:1094-1105`) -/

section LinearLimit

/-- Cancellation of unit inverse powers against positive powers: `u⁻¹ ^ p * a ^ q = a ^ r` when
`p + r = q`. -/
theorem unit_inv_pow_mul_pow {S : Type*} [CommRing S] {a : S} (ha : IsUnit a)
    {p q r : ℕ} (h : p + r = q) :
    (↑(ha.unit⁻¹) : S) ^ p * a ^ q = a ^ r := by
  have hainv : (↑(ha.unit⁻¹) : S) * a = 1 := ha.unit.inv_val
  rw [← h, pow_add, ← mul_assoc, ← mul_pow, hainv, one_pow, one_mul]

private lemma factorial_rat_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma coeff_add_X_pow_mul_ps {R : Type*} [CommRing R] (k n : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff (n + k) ((PowerSeries.X : PowerSeries R) ^ k * F) =
      PowerSeries.coeff n F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, show n + (k + 1) = (n + k) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, ih]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma incompleteBellPoly_ite_one (n k : ℕ) (c : R) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ if m = 1 then c else 0) =
      if n = k then c ^ n else 0 := by
  let x : ℕ → R := fun m ↦ if m = 1 then c else 0
  have hx : PowerSeries.expGenSeries x = PowerSeries.C c * PowerSeries.X := by
    ext m; rcases m with _ | _ | m <;> simp [x]
  have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [PowerSeries.coeff_smul, smul_eq_mul, hx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow] at hpow
  have hfac_n : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (factorial_rat_ne_zero n), map_one]
  have hmul := congrArg ((n.factorial : R) * ·) hpow.symm
  rw [← mul_assoc, hfac_n, one_mul] at hmul
  rw [hmul]
  split_ifs with hnk
  · subst hnk; rw [mul_one, ← mul_assoc, hfac_n, one_mul]
  · simp

private lemma incompleteBellPoly_zero_seq (m j : ℕ) :
    Combinatorics.incompleteBellPoly m j (fun _ ↦ (0 : R)) =
      if m = 0 ∧ j = 0 then 1 else 0 := by
  have h := incompleteBellPoly_ite_one m j (0 : R)
  have hfun : (fun _ : ℕ ↦ (0 : R)) = fun r ↦ if r = 1 then (0 : R) else 0 := by
    ext r; split_ifs <;> rfl
  rw [hfun, h]
  by_cases hmj : m = 0 ∧ j = 0
  · simp [hmj]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hmj)]
    split_ifs with hEq
    · subst hEq; exact zero_pow (fun h0 ↦ hmj ⟨h0, h0⟩)
    · rfl

private lemma wardPoly_eq_incompleteBellPoly_zero_first (n k : ℕ) (a : ℕ → R) :
    Combinatorics.wardPoly n k a =
      Combinatorics.incompleteBellPoly (n + k) k
        (fun r ↦ if r ≤ 1 then 0 else a (r - 1)) := by
  let x₀ : ℕ → R := fun r ↦ if r ≤ 1 then 0 else a (r - 1)
  have hx₀ : (PowerSeries.X : PowerSeries R) * PowerSeries.wardGenSeries a =
      PowerSeries.expGenSeries x₀ := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp [x₀]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_wardGenSeries_succ,
        PowerSeries.coeff_expGenSeries_succ]
      simp [x₀]
  have hpow :
      (PowerSeries.X : PowerSeries R) ^ k *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.wardGenSeries a) ^ k) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (PowerSeries.expGenSeries x₀) ^ k := by
    rw [← hx₀, mul_pow, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff (n + k)) hpow
  rw [coeff_add_X_pow_mul_ps, PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow] at hcoeff
  have hmul := congrArg (fun r : R ↦ ((n + k).factorial : R) * r) hcoeff
  have hfac : ((n + k).factorial : R) * algebraMap ℚ R (((n + k).factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (factorial_rat_ne_zero (n + k)), map_one]
  rw [PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow, ← mul_assoc, hfac, one_mul] at hmul
  exact hmul

/-- Shifting the factorial-weighted Ward Bell polynomial into an incomplete Bell polynomial with
zero first entry. -/
theorem ward_gamma_shift (Γderiv : ℕ → R) (d j : ℕ) :
    algebraMap ℚ R (((d + j).factorial : ℚ) / (d.factorial : ℚ)) *
        Combinatorics.incompleteBellPoly d j
          (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2)) =
      Combinatorics.incompleteBellPoly (d + j) j
        (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)) := by
  have hward := wardPoly_eq_incompleteBellPoly_zero_first d j (fun s ↦ Γderiv (s + 2))
  rw [Combinatorics.wardPoly_def] at hward
  rw [hward]
  refine Combinatorics.incompleteBellPoly_congr fun s _ _ ↦ ?_
  by_cases hs1 : s ≤ 1
  · simp [hs1]
  · simp [hs1, show s - 1 + 2 = s + 1 by omega]

/-- Linear field redefinition theorem (`counting.tex:1094-1105`):
when $\Gamma^{(1)} = 0$ and $z_m = 0$ for all $m \ge 2$, the $n$-point amputated connected
amplitude transforms covariantly as $z_1^n$ times `covariantTensorSum Γderiv hG2 n`. -/
theorem amputatedAmplitude_of_linear (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz : ∀ m, 2 ≤ m → z m = 0)
    (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n = z 1 ^ n * covariantTensorSum Γderiv hG2 n := by
  by_cases hn : 3 ≤ n
  · rw [amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def,
      covariantTensorSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hk1, hkn⟩
    have hz_bell : ∀ m j,
        Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) =
          if m = 0 ∧ j = 0 then 1 else 0 := fun m j ↦ by
      rw [Combinatorics.incompleteBellPoly_congr (y := fun _ ↦ (0 : R))
        (fun r hr _ ↦ hz (r + 1) (by omega)), incompleteBellPoly_zero_seq]
    rw [unsimplifiedTensorTerm_eq_sum_intCast]
    simp_rw [hz_bell]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · let B := Combinatorics.incompleteBellPoly (n - 2) k
          (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))
        have hbell_congr :
            Combinatorics.incompleteBellPoly (n - 2) k
                (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) =
              z 1 ^ (2 * k + (n - 2)) * B := by
          trans Combinatorics.incompleteBellPoly (n - 2) k
              (fun r ↦ z 1 ^ 2 * (z 1 ^ r *
                (algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))))
          · refine Combinatorics.incompleteBellPoly_congr fun r hr _ ↦ ?_
            rw [tildeA_of_linear Γderiv z hvac hz (by omega : 2 ≤ r + 1),
              show r + 1 + 1 = r + 2 by omega, pow_add]
            ring
          · rw [Combinatorics.incompleteBellPoly_smul,
              Combinatorics.incompleteBellPoly_pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        simp only [Ring.choose_zero_right, Int.cast_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.factorial_zero, Nat.sub_zero, pow_zero, one_mul, mul_one, and_self, ↓reduceIte]
        rw [hbell_congr, propFactor_def]
        have hzpow : (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * z 1 ^ (2 * k + (n - 2)) = z 1 ^ n :=
          unit_inv_pow_mul_pow hz1 (by omega)
        calc
          _ = ((↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * z 1 ^ (2 * k + (n - 2))) *
                ((-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
                  algebraMap ℚ R (((n + k - 2).factorial : ℚ) /
                    ((n - 2).factorial : ℚ)) * B) := by ring
          _ = _ := by rw [hzpow]
      · intro m _ hm0; simp [hm0]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro j _ hj0; exact Finset.sum_eq_zero fun m _ ↦ by simp [hj0]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  · rw [amputatedAmplitude_def, covariantTensorSum_def, show n - 2 = 0 by omega]
    simp

end LinearLimit

/-! ### 3. First-Order Non-Tensor Cancellation (`counting.tex:1109-1175`) -/

section FirstOrderCancellation

section CommRingSetup

variable {R : Type*} [CommRing R]

/-- Polynomial sequence keeping $z_1$ as a constant parameter and $z_m = X_m$ as formal
variables for $m \ge 2$. -/
@[expose]
noncomputable def zPoly (z1 : R) : ℕ → MvPolynomial ℕ R :=
  fun m ↦ if m = 1 then MvPolynomial.C z1 else MvPolynomial.X m

/-- Definitional unfolding of `zPoly`. -/
theorem zPoly_def (z1 : R) :
    zPoly z1 = fun m ↦ if m = 1 then MvPolynomial.C z1 else MvPolynomial.X m := by rfl

/-- Evaluation of `zPoly` at `m`. -/
theorem zPoly_apply (z1 : R) (m : ℕ) :
    zPoly z1 m = if m = 1 then MvPolynomial.C z1 else MvPolynomial.X m := by rfl

/-- At `m = 1`, `zPoly z1 1 = MvPolynomial.C z1`. -/
theorem zPoly_one (z1 : R) : zPoly z1 1 = MvPolynomial.C z1 := by simp [zPoly]

/-- For `m ≠ 1`, `zPoly z1 m = MvPolynomial.X m`. -/
theorem zPoly_of_ne_one (z1 : R) {m : ℕ} (hm : m ≠ 1) :
    zPoly z1 m = MvPolynomial.X m := by simp [zPoly, hm]

/-- Ring homomorphism evaluating all variables $X_m$ ($z_2, z_3, \dots$) at zero (`counting.tex`
$\cdot|_{z_2,\dots = 0}$). -/
@[expose]
noncomputable def evalZero : MvPolynomial ℕ R →+* R :=
  MvPolynomial.eval (fun _ ↦ 0)

/-- Definitional unfolding of `evalZero`. -/
theorem evalZero_def :
    (evalZero : MvPolynomial ℕ R →+* R) = MvPolynomial.eval (fun _ ↦ 0) := by rfl

/-- Evaluation of `evalZero` on a polynomial. -/
theorem evalZero_apply (p : MvPolynomial ℕ R) :
    evalZero p = MvPolynomial.eval (fun _ ↦ 0) p := by rfl

/-- `evalZero` sends constants `MvPolynomial.C a` to `a`. -/
@[simp]
theorem evalZero_C (a : R) : evalZero (MvPolynomial.C a) = a := by
  rw [evalZero_apply, MvPolynomial.eval_C]

/-- `evalZero` sends variables `MvPolynomial.X i` to `0`. -/
@[simp]
theorem evalZero_X (i : ℕ) : evalZero (MvPolynomial.X i : MvPolynomial ℕ R) = 0 := by
  rw [evalZero_apply, MvPolynomial.eval_X]

/-- `evalZero` evaluates `zPoly z1 m` to `if m = 1 then z1 else 0`. -/
theorem evalZero_zPoly (z1 : R) (m : ℕ) :
    evalZero (zPoly z1 m) = if m = 1 then z1 else 0 := by
  by_cases hm : m = 1 <;> simp [zPoly, hm]

/-- `IsUnit` witness for `zPoly z1 1` in `MvPolynomial ℕ R`. -/
theorem hz1Poly {z1 : R} (hz1 : IsUnit z1) : IsUnit (zPoly z1 1) :=
  hz1.map MvPolynomial.C

/-- `IsUnit` witness for `(MvPolynomial.C ∘ Γderiv) 2` in `MvPolynomial ℕ R`. -/
theorem hG2Poly {Γderiv : ℕ → R} (hG2 : IsUnit (Γderiv 2)) :
    IsUnit ((MvPolynomial.C (σ := ℕ) ∘ Γderiv) 2) :=
  hG2.map MvPolynomial.C

private lemma pderiv_zPoly (z1 : R) {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    MvPolynomial.pderiv i (zPoly z1 m) = if m = i then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst hm1; simp [zPoly, show (1 : ℕ) ≠ i by omega]
  · rw [zPoly_of_ne_one z1 hm1]
    by_cases hmi : m = i
    · subst hmi; simp
    · simp [MvPolynomial.pderiv_X_of_ne hmi, hmi]

end CommRingSetup

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma pderiv_C_rat_mul (i : ℕ) (q : ℚ) (p : MvPolynomial ℕ R) :
    MvPolynomial.pderiv i (algebraMap ℚ (MvPolynomial ℕ R) q * p) =
      algebraMap ℚ (MvPolynomial ℕ R) q * MvPolynomial.pderiv i p := by
  rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R), MvPolynomial.algebraMap_eq,
    MvPolynomial.pderiv_C_mul]

/-- Evaluating `B_{m, j}(z_2, z_3, ...)` at `z_2 = z_3 = ... = 0` leaves only `(0, 0)`. -/
theorem incompleteBellPoly_evalZero_zPoly_shift (z1 : R) (m j : ℕ) :
    Combinatorics.incompleteBellPoly m j (fun r ↦ evalZero (zPoly z1 (r + 1))) =
      if m = 0 ∧ j = 0 then 1 else 0 := by
  rw [Combinatorics.incompleteBellPoly_congr (y := fun _ ↦ (0 : R)) (fun r hr _ ↦ ?_),
    incompleteBellPoly_zero_seq]
  rw [evalZero_zPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Evaluating `tildeA (C ∘ Γderiv) (zPoly z1) r` at `z_2 = z_3 = ... = 0` gives
`Γderiv (r + 1) * z1 ^ (r + 1)` for `2 ≤ r` and `0` otherwise. -/
theorem tildeA_zPoly_evalZero (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    (r : ℕ) :
    evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) r) =
      if 2 ≤ r then Γderiv (r + 1) * z1 ^ (r + 1) else 0 := by
  have hmap : evalZero (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) r) =
      tildeA Γderiv (fun m ↦ if m = 1 then z1 else 0) r := by
    rw [tildeA_def, tildeA_def, transformed1PI_def, transformed1PI_def]
    simp only [map_sub, map_mul, map_sum, map_natCast, Combinatorics.map_incompleteBellPoly,
      Function.comp_apply, evalZero_C, evalZero_zPoly]
  rw [hmap]
  by_cases hr : 2 ≤ r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    exact tildeA_of_linear Γderiv _ hvac
      (fun m hm ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))) hr
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
    · rw [tildeA_def, transformed1PI_one, hvac]; simp
    · rw [tildeA_def, transformed1PI_two_of_vac _ hvac]; simp; ring

/-- First-order partial derivative of $\tilde{a}_r$ with respect to $z_i$ ($i \ge 2$) at
$z_2, z_3, \dots = 0$ (`counting.tex:1120`, repaired for $r = i$ by including the
$-r \Gamma^{(2)} z_1 z_r$ subtraction term):
- $0$ for $r < i$,
- $\Gamma^{(2)} z_1$ for $r = i$,
- $\binom{r + 1}{i} \Gamma^{(r - i + 2)} z_1^{r - i + 1}$ for $r > i$. -/
theorem pderiv_tildeA_evalZero (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    {i : ℕ} (hi : 2 ≤ i) (r : ℕ) :
    evalZero (MvPolynomial.pderiv i (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) r)) =
      if r < i then 0
      else if r = i then Γderiv 2 * z1
      else ((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1) := by
  rw [tildeA_def, transformed1PI_def]
  simp only [Function.comp_apply]
  rw [hvac, MvPolynomial.C_0, zero_mul, sub_zero]
  have hCnat : MvPolynomial.pderiv i ((r : MvPolynomial ℕ R) *
      MvPolynomial.C (Γderiv 2) * zPoly z1 1 * zPoly z1 r) =
      (r : MvPolynomial ℕ R) * MvPolynomial.C (Γderiv 2) * zPoly z1 1 *
        MvPolynomial.pderiv i (zPoly z1 r) := by
    have hp1 : MvPolynomial.pderiv i (r : MvPolynomial ℕ R) = 0 := by
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C]
    have hp2 : MvPolynomial.pderiv i (zPoly z1 1) = 0 := by
      rw [zPoly_one, MvPolynomial.pderiv_C]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hp1,
      MvPolynomial.pderiv_C, hp2]
    ring
  rw [map_sub, map_sum, hCnat, zPoly_one]
  have heval_sum :
      evalZero (∑ l ∈ Finset.Icc 1 (r + 1),
          MvPolynomial.pderiv i (MvPolynomial.C (Γderiv l) *
            Combinatorics.incompleteBellPoly (r + 1) l (zPoly z1))) =
        ∑ l ∈ Finset.Icc 1 (r + 1),
          Γderiv l * ((r + 1).choose i : R) *
            if r + 1 - i = l - 1 then z1 ^ (r + 1 - i) else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hl).1
    rw [MvPolynomial.pderiv_C_mul, map_mul, evalZero_C,
      Combinatorics.mvPolynomial_pderiv_incompleteBellPoly, map_sum]
    simp_rw [pderiv_zPoly z1 hi, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      apply_ite evalZero, map_zero]
    rw [Finset.sum_ite_eq']
    have hrest :
        (if i ∈ Finset.Icc 1 (r + 1 - l') then
            evalZero (((r + 1).choose i : MvPolynomial ℕ R) *
              Combinatorics.incompleteBellPoly (r + 1 - i) l' (zPoly z1)) else 0) =
          evalZero (((r + 1).choose i : MvPolynomial ℕ R) *
            Combinatorics.incompleteBellPoly (r + 1 - i) l' (zPoly z1)) := by
      split_ifs with himem
      · rfl
      · simp only [Finset.mem_Icc, not_and, not_le] at himem
        by_cases hir : i ≤ r + 1
        · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by have := himem (by omega); omega),
            mul_zero, map_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero]
    rw [hrest, map_mul, map_natCast, Combinatorics.map_incompleteBellPoly,
      show (fun m ↦ evalZero (zPoly z1 m)) = fun m ↦ if m = 1 then z1 else 0 from
        funext (evalZero_zPoly z1),
      incompleteBellPoly_ite_one, Nat.add_sub_cancel]
    split_ifs <;> ring
  rw [map_sub, heval_sum, map_mul, map_mul, map_mul, map_natCast, evalZero_C, evalZero_C,
    pderiv_zPoly z1 hi]
  by_cases hlt : r < i
  · have hne : r ≠ i := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), map_zero, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    by_cases hri : r + 1 = i
    · by_cases hl1 : l = 1
      · subst hl1; simp [hvac]
      · simp [show r + 1 - i ≠ l - 1 by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have hle : i ≤ r := by omega
    have hsum_le :
        (∑ l ∈ Finset.Icc 1 (r + 1),
            Γderiv l * ((r + 1).choose i : R) *
              if r + 1 - i = l - 1 then z1 ^ (r + 1 - i) else 0) =
          ((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1) := by
      have heq : ∀ l ∈ Finset.Icc 1 (r + 1),
          (Γderiv l * ((r + 1).choose i : R) *
            if r + 1 - i = l - 1 then z1 ^ (r + 1 - i) else 0) =
            if l = r - i + 2 then
              ((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1)
            else 0 := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        by_cases hll : l = r - i + 2
        · subst hll
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show r + 1 - i = r - i + 1 by omega]
          ring
        · have hne : r + 1 - i ≠ l - 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hll)]
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
    rw [hsum_le]
    by_cases hreq : r = i
    · subst hreq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_one, mul_one,
        Nat.sub_self, zero_add, Nat.choose_succ_self_right]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hreq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hreq), map_zero, mul_zero, sub_zero]

/-- Partial derivative identity for incomplete Bell polynomials in scaled variables
(`counting.tex:1129`):
$\frac{\partial}{\partial \tilde{a}_r} B_{m, k}\!\left(\frac{\tilde{a}_2}{2}, \dots\right) =
\frac{1}{r} \binom{m}{r - 1} B_{m - r + 1, k - 1}\!\left(\frac{\tilde{a}_2}{2}, \dots\right)$. -/
theorem pderiv_incompleteBellPoly_div_X {r : ℕ} (hr : 2 ≤ r) (m k : ℕ) :
    MvPolynomial.pderiv r (Combinatorics.incompleteBellPoly m k
        (fun s ↦ algebraMap ℚ (MvPolynomial ℕ R) (((s + 1 : ℕ) : ℚ)⁻¹) *
          MvPolynomial.X (s + 1))) =
      if k = 0 then 0
      else algebraMap ℚ (MvPolynomial ℕ R) ((r : ℚ)⁻¹) * (m.choose (r - 1) : MvPolynomial ℕ R) *
        Combinatorics.incompleteBellPoly (m + 1 - r) (k - 1)
          (fun s ↦ algebraMap ℚ (MvPolynomial ℕ R) (((s + 1 : ℕ) : ℚ)⁻¹) *
            MvPolynomial.X (s + 1)) := by
  let xX : ℕ → MvPolynomial ℕ R :=
    fun s ↦ algebraMap ℚ (MvPolynomial ℕ R) (((s + 1 : ℕ) : ℚ)⁻¹) * MvPolynomial.X (s + 1)
  change MvPolynomial.pderiv r (Combinatorics.incompleteBellPoly m k xX) =
    if k = 0 then 0 else algebraMap ℚ (MvPolynomial ℕ R) ((r : ℚ)⁻¹) *
      (m.choose (r - 1) : MvPolynomial ℕ R) *
      Combinatorics.incompleteBellPoly (m + 1 - r) (k - 1) xX
  cases k with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Combinatorics.derivation_incompleteBellPoly_zero]
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel,
      Combinatorics.mvPolynomial_pderiv_incompleteBellPoly]
    have hterm : ∀ s ∈ Finset.Icc 1 (m - k),
        (m.choose s : MvPolynomial ℕ R) * MvPolynomial.pderiv r (xX s) *
          Combinatorics.incompleteBellPoly (m - s) k xX =
          if s = r - 1 then
            algebraMap ℚ (MvPolynomial ℕ R) ((r : ℚ)⁻¹) *
              (m.choose (r - 1) : MvPolynomial ℕ R) *
              Combinatorics.incompleteBellPoly (m + 1 - r) k xX
          else 0 := by
      intro s _
      dsimp only [xX]
      rw [pderiv_C_rat_mul]
      by_cases hsr : s = r - 1
      · subst hsr
        rw [show r - 1 + 1 = r by omega, MvPolynomial.pderiv_X_self, mul_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show m - (r - 1) = m + 1 - r by omega]
        ring
      · rw [MvPolynomial.pderiv_X_of_ne (by omega), mul_zero, mul_zero, zero_mul,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsr)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp only [Finset.mem_Icc, not_and, not_le] at hmem
      by_cases hrm : r - 1 ≤ m
      · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by have := hmem (by omega); omega),
          mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- Chain-rule derivative of $B_{m, k}(\tilde{a}_2 / 2, \dots)$ with respect to $z_i$ ($i \ge 2$)
evaluated at $z_2, z_3, \dots = 0$ (`counting.tex:1116, 1129`). -/
theorem pderiv_bell_tildeA_evalZero (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    {i : ℕ} (hi : 2 ≤ i) (m k : ℕ) :
    evalZero (MvPolynomial.pderiv i (Combinatorics.incompleteBellPoly m k
        (fun s ↦ algebraMap ℚ (MvPolynomial ℕ R) (((s + 1 : ℕ) : ℚ)⁻¹) *
          tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (s + 1)))) =
      if k = 0 then 0
      else ∑ r ∈ Finset.Icc i (m - (k - 1) + 1),
        algebraMap ℚ R ((r : ℚ)⁻¹) * (m.choose (r - 1) : R) *
          evalZero (MvPolynomial.pderiv i (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) r)) *
          Combinatorics.incompleteBellPoly (m + 1 - r) (k - 1)
            (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2))) := by
  cases k with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Combinatorics.derivation_incompleteBellPoly_zero, map_zero]
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel,
      Combinatorics.mvPolynomial_pderiv_incompleteBellPoly, map_sum]
    trans ∑ r ∈ Finset.Icc 2 (m - k + 1),
        algebraMap ℚ R ((r : ℚ)⁻¹) * (m.choose (r - 1) : R) *
          evalZero (MvPolynomial.pderiv i (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) r)) *
          Combinatorics.incompleteBellPoly (m + 1 - r) k
            (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2)))
    · refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ _ s₂ _ h; exact Nat.succ.inj h
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        rw [Finset.mem_Icc] at hs
        rw [pderiv_C_rat_mul, map_mul, map_mul, map_mul, map_natCast,
          RingHom.map_rat_algebraMap, Combinatorics.map_incompleteBellPoly]
        have hbell_congr :
            Combinatorics.incompleteBellPoly (m - s) k
                (fun t ↦ evalZero (algebraMap ℚ (MvPolynomial ℕ R) (((t + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (t + 1))) =
              Combinatorics.incompleteBellPoly (m + 1 - (s + 1)) k
                (fun t ↦ algebraMap ℚ R (((t + 1 : ℕ) : ℚ)⁻¹) *
                  (Γderiv (t + 2) * z1 ^ (t + 2))) := by
          rw [show m + 1 - (s + 1) = m - s by omega]
          refine Combinatorics.incompleteBellPoly_congr fun t _ _ ↦ ?_
          rw [map_mul, RingHom.map_rat_algebraMap, tildeA_zPoly_evalZero _ _ hvac,
            ite_eq_left_iff.mpr (fun h ↦ absurd (show 2 ≤ t + 1 by omega) h),
            show t + 1 + 1 = t + 2 by omega]
        rw [hbell_congr, Nat.add_sub_cancel]
        ring
    · symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left hi) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      rw [pderiv_tildeA_evalZero Γderiv z1 hvac hi r,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r < i) h), mul_zero, zero_mul]

/-- Partial derivative identity for $B_{m, j}(z_2, z_3, \dots)$ with respect to $z_i$ ($i \ge 2$)
(`counting.tex:1144`). -/
theorem pderiv_incompleteBellPoly_zPoly (z1 : R) {i : ℕ} (hi : 2 ≤ i) (m j : ℕ) :
    MvPolynomial.pderiv i (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1))) =
      if j = 0 then 0
      else (m.choose (i - 1) : MvPolynomial ℕ R) *
        Combinatorics.incompleteBellPoly (m - (i - 1)) (j - 1) (fun r ↦ zPoly z1 (r + 1)) := by
  cases j with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Combinatorics.derivation_incompleteBellPoly_zero]
  | succ j =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)), Nat.add_sub_cancel,
      Combinatorics.mvPolynomial_pderiv_incompleteBellPoly]
    have hterm : ∀ r ∈ Finset.Icc 1 (m - j),
        (m.choose r : MvPolynomial ℕ R) * MvPolynomial.pderiv i (zPoly z1 (r + 1)) *
          Combinatorics.incompleteBellPoly (m - r) j (fun s ↦ zPoly z1 (s + 1)) =
          if r = i - 1 then
            (m.choose (i - 1) : MvPolynomial ℕ R) *
              Combinatorics.incompleteBellPoly (m - (i - 1)) j (fun s ↦ zPoly z1 (s + 1))
          else 0 := by
      intro r _; rw [pderiv_zPoly z1 hi]
      by_cases hri : r = i - 1
      · subst hri
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i - 1 + 1 = i) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · have hne : r + 1 ≠ i := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_mul,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hri)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp only [Finset.mem_Icc, not_and, not_le] at hmem
      by_cases him : i - 1 ≤ m
      · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by have := hmem (by omega); omega),
          mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- At $z_2, z_3, \dots = 0$, the partial derivative $\partial_{z_i} B_{m, j}(z_2, z_3, \dots)$
($i \ge 2$) survives exclusively at `(j = 1 ∧ m = i - 1)` with value `1`
(`counting.tex:1144`). -/
theorem pderiv_bell_z_evalZero (z1 : R) {i : ℕ} (hi : 2 ≤ i) (m j : ℕ) :
    evalZero (MvPolynomial.pderiv i
        (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1)))) =
      if j = 1 ∧ m = i - 1 then 1 else 0 := by
  rw [pderiv_incompleteBellPoly_zPoly z1 hi]
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)), Nat.add_sub_cancel,
      map_mul, map_natCast, Combinatorics.map_incompleteBellPoly,
      incompleteBellPoly_evalZero_zPoly_shift]
    by_cases hj : j = 0
    · subst hj
      by_cases hm : m = i - 1
      · subst hm; simp
      · by_cases hlt : m < i - 1
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm)]
        · simp [show m - (i - 1) ≠ 0 by omega, hm]
    · simp [hj]

/-- First sum from differentiating `unsimplifiedTensorSum` wrt $z_i$ (`counting.tex:1109-1112`,
first bracket term). -/
noncomputable def firstDerivSum (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) : MvPolynomial ℕ R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    MvPolynomial.C (propFactor z1 (Γderiv 2) hz1 hG2 k) *
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
        MvPolynomial.C
          (((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z1 ^ j * Γderiv 2 ^ j) *
        MvPolynomial.pderiv i
          (Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
              tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1))) *
        Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1))

/-- Definitional unfolding of `firstDerivSum`. -/
theorem firstDerivSum_def (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) :
    firstDerivSum Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        MvPolynomial.C (propFactor z1 (Γderiv 2) hz1 hG2 k) *
          ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
            MvPolynomial.C
              (((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
                algebraMap ℚ R
                  (((j.factorial * (n + k - j - 2).factorial : ℚ) /
                    ((n - 2).factorial : ℚ))) *
                z1 ^ j * Γderiv 2 ^ j) *
            MvPolynomial.pderiv i
              (Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
                (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1))) *
            Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1)) := by rfl

/-- Second sum from differentiating `unsimplifiedTensorSum` wrt $z_i$ (`counting.tex:1109-1112`,
second bracket term). -/
noncomputable def secondDerivSum (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) : MvPolynomial ℕ R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    MvPolynomial.C (propFactor z1 (Γderiv 2) hz1 hG2 k) *
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
        MvPolynomial.C
          (((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z1 ^ j * Γderiv 2 ^ j) *
        Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
          (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
            tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1)) *
        MvPolynomial.pderiv i
          (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1)))

/-- Definitional unfolding of `secondDerivSum`. -/
theorem secondDerivSum_def (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) :
    secondDerivSum Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        MvPolynomial.C (propFactor z1 (Γderiv 2) hz1 hG2 k) *
          ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
            MvPolynomial.C
              (((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
                algebraMap ℚ R
                  (((j.factorial * (n + k - j - 2).factorial : ℚ) /
                    ((n - 2).factorial : ℚ))) *
                z1 ^ j * Γderiv 2 ^ j) *
            Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
              (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
                tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1)) *
            MvPolynomial.pderiv i
              (Combinatorics.incompleteBellPoly m j (fun r ↦ zPoly z1 (r + 1))) := by rfl

private lemma map_isUnit_inv {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    {a : S} (ha : IsUnit a) :
    (↑((ha.map f).unit⁻¹) : T) = f (↑(ha.unit⁻¹) : S) := by
  apply (ha.map f).mul_right_cancel
  have h1 : (↑((ha.map f).unit⁻¹) : T) * f a = 1 := (ha.map f).unit.inv_val
  have hainv : (↑(ha.unit⁻¹) : S) * a = 1 := ha.unit.inv_val
  have h2 : f (↑(ha.unit⁻¹) : S) * f a = 1 := by rw [← map_mul, hainv, map_one]
  exact h1.trans h2.symm

private lemma propFactor_C {S : Type*} [CommRing S] (a b : S) (ha : IsUnit a) (hb : IsUnit b)
    (k : ℕ) :
    propFactor (MvPolynomial.C a : MvPolynomial ℕ S) (MvPolynomial.C b)
        (ha.map MvPolynomial.C) (hb.map MvPolynomial.C) k =
      MvPolynomial.C (propFactor a b ha hb k) := by
  rw [propFactor_def, propFactor_def, map_isUnit_inv MvPolynomial.C ha,
    map_isUnit_inv MvPolynomial.C hb]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- Decomposition of $\partial_{z_i} \mathcal{A}_n$ into `firstDerivSum + secondDerivSum`
(`counting.tex:1109-1112`). -/
theorem pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum
    (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) :
    MvPolynomial.pderiv i (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
        (hz1Poly hz1) (hG2Poly hG2) n) =
      firstDerivSum Γderiv z1 hz1 hG2 n i + secondDerivSum Γderiv z1 hz1 hG2 n i := by
  rw [amputatedAmplitude_eq_unsimplifiedTensorSum, unsimplifiedTensorSum_def, firstDerivSum_def,
    secondDerivSum_def, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unsimplifiedTensorTerm_eq_sum_intCast]
  have hp_eq :
      propFactor (zPoly z1 1) ((MvPolynomial.C (σ := ℕ) ∘ Γderiv) 2)
          (hz1Poly hz1) (hG2Poly hG2) k =
        MvPolynomial.C (propFactor z1 (Γderiv 2) hz1 hG2 k) := by
    simpa [zPoly_one] using propFactor_C z1 (Γderiv 2) hz1 hG2 k
  rw [hp_eq, MvPolynomial.pderiv_C_mul, ← mul_add]
  refine congrArg _ ?_
  simp_rw [map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hC_eq :
      (((Ring.choose ((k : ℤ) - 2) j : ℤ) : MvPolynomial ℕ R) *
          ((n - 2).choose m : MvPolynomial ℕ R) *
          algebraMap ℚ (MvPolynomial ℕ R)
            (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
          zPoly z1 1 ^ j * (MvPolynomial.C ∘ Γderiv) 2 ^ j) =
        MvPolynomial.C
          (((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z1 ^ j * Γderiv 2 ^ j) := by
    rw [zPoly_one, Function.comp_apply,
      IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R), MvPolynomial.algebraMap_eq]
    simp only [map_mul, map_pow, map_intCast, map_natCast]
  rw [hC_eq, mul_assoc (MvPolynomial.C _), MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul]
  ring

end FirstOrderCancellation

end Papers.arxiv_2510_24866
