module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2505_06028.AsymptoticTaylor

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Logarithmic Cumulant Taylor Polynomials and $k = 1$ Formula (`arXiv:2505.06028`, Appendix A.4)

Formalizes the formal logarithmic cumulant Taylor polynomials `logCumulantTaylorPoly` of order
$m = 1, 2, 3$ and the explicit first-order polynomial `asymptTaylorPoly_one` (retaining the
coordinatewise $\zeta_j$ factor on $\partial_j A(\bm{\zeta})$) used in Appendix A.4
(`\label{th:asympt_expansion}`, lines 3126–3625).

## Main declarations

- `logCumulantTaylorPoly`: order-$m$ logarithmic cumulant Taylor polynomial $L_m(\bm{X})$.
- `logCumulantTaylorPoly_one`, `logCumulantTaylorPoly_two`, `logCumulantTaylorPoly_three`:
  explicit identifications with $\bm{\lambda}^T \bm{X}$, $\frac{1}{2}\bm{X}^T H \bm{X}$, and the
  cubic cumulant tensor `B.cumulantThirdMoment`.
- `asymptTaylorPoly_one`: explicit $k = 1$ formula for `asymptTaylorPoly`.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3216–3625).

## Formalization notes

- Lines 3502 and 3520: the coefficient of $y^1$ in
  $A(\bm{\zeta} e^{i \bm{t} y})$ carries the coordinatewise factor $\zeta_j$ on
  $\partial_j A(\bm{\zeta})$, proved explicitly in `asymptTaylorPoly_one`.
-/

public section

namespace Papers.arxiv_2505_06028

open Filter MvPowerSeries
open scoped Matrix Topology

private noncomputable def unitCumulantSeries {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) : PowerSeries (MvPolynomial (Fin d) ℝ) :=
  let ζ := Real.expVec τ
  let Z := B.evalReal ζ
  PowerSeries.mk fun q ↦ if q = 0 then 0 else MvPolynomial.C (1 / Z) * expMomentPoly B ζ q

/-- Order-$m$ formal Taylor polynomial $L_m(\bm{X})$ of $\log(B(\bm{\zeta} e^{\bm{X}}) /
B(\bm{\zeta}))$ extracted from the formal logarithm expansion. -/
noncomputable def logCumulantTaylorPoly {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ a ∈ Finset.Ico 1 (m + 1),
    MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) *
      PowerSeries.coeff m (unitCumulantSeries B τ ^ a)

/-- Unfolding definition of `logCumulantTaylorPoly`. -/
theorem logCumulantTaylorPoly_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (m : ℕ) :
    logCumulantTaylorPoly B τ m =
      ∑ a ∈ Finset.Ico 1 (m + 1),
        MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) *
          PowerSeries.coeff m ((PowerSeries.mk fun q ↦
            if q = 0 then 0
            else MvPolynomial.C (1 / B.evalReal (Real.expVec τ)) *
              expMomentPoly B (Real.expVec τ) q) ^ a) := by
  rfl

private noncomputable def tailS1 {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦ expMomentPoly A (Real.expVec τ) q

private noncomputable def tailS2 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.subcriticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (Real.expVec τ j))) *
      MvPolynomial.X j ^ m

private noncomputable def tailS3 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.criticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m

private noncomputable def tailS4 {d : ℕ} (dvec : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦
    MvPolynomial.C (1 / (q.factorial : ℝ)) *
      (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q

private noncomputable def tailETail {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else logCumulantTaylorPoly B τ (m + 2)

private noncomputable def tailS5 {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦
    ∑ s ∈ Finset.range (m + 1),
      MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (tailETail B τ ^ s)

private lemma asymptTaylorPoly_eq_tailProd {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    asymptTaylorPoly B A τ k dvec =
      PowerSeries.coeff k (tailS1 A τ * tailS2 τ * tailS3 τ * tailS4 dvec * tailS5 B τ) := by
  rw [asymptTaylorPoly_def]
  rfl

private lemma summable_boltzmannProb_mul_sum_abs_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) (q : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦
      B.boltzmannProb τ n * (∑ j : Fin d, (n j : ℝ)) ^ q) := by
  have hζ_conv : B.OnClosedPolydisc (Real.expVec τ) :=
    (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal (Real.expVec τ) := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  exact ((B.summable_boltzmannWeight_mul_sum_pow hτ_mem q).div_const
    (B.evalReal (Real.expVec τ))).congr fun n ↦ by
      simp [boltzmannProb_def, div_mul_eq_mul_div]

private lemma tsum_boltzmannProb_eq_one_local {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) :
    (∑' n : Fin d →₀ ℕ, B.boltzmannProb τ n) = 1 :=
  tsum_boltzmannProb_eq_one hB (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc

private lemma summable_boltzmannProb_mul_linear_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (t : Fin d → ℝ) (q : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦
      B.boltzmannProb τ n * (∑ j : Fin d, (n j : ℝ) * t j) ^ q) := by
  have hdom := (summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem q).mul_right (‖t‖ ^ q)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boltzmannProb_nonneg τ n), abs_pow]
  have hlin : |∑ j : Fin d, (n j : ℝ) * t j| ≤ (∑ j : Fin d, (n j : ℝ)) * ‖t‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm t j)
      (Nat.cast_nonneg _)
  calc B.boltzmannProb τ n * |∑ j : Fin d, (n j : ℝ) * t j| ^ q
      ≤ B.boltzmannProb τ n * ((∑ j : Fin d, (n j : ℝ)) * ‖t‖) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlin q)
          (boltzmannProb_nonneg τ n)
    _ = B.boltzmannProb τ n * (∑ j : Fin d, (n j : ℝ)) ^ q * ‖t‖ ^ q := by rw [mul_pow]; ring

private lemma one_div_Z_mul_eval_expMomentPoly {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (q : ℕ) (t : Fin d → ℝ) :
    (1 / B.evalReal (Real.expVec τ)) * MvPolynomial.eval t (expMomentPoly B (Real.expVec τ) q) =
      (1 / (q.factorial : ℝ)) *
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb τ n * (∑ j : Fin d, (n j : ℝ) * t j) ^ q := by
  have hζ_pos : ∀ j, 0 ≤ Real.expVec τ j := fun j ↦ (Real.expVec_pos τ j).le
  have hconv : B.ConvergesNear (Real.expVec τ) := mem_logConvDomain_iff.mp hτ_mem
  rw [expMomentPoly_eval hζ_pos hconv q t, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [boltzmannProb_def, boltzmannWeight_eq_coeff_mul_prod_exp]
  simp only [Real.expVec_apply]
  ring

private lemma tsum_boltzmannProb_mul_linear_one {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (t : Fin d → ℝ) :
    (∑' n : Fin d →₀ ℕ, B.boltzmannProb τ n * ∑ j : Fin d, (n j : ℝ) * t j) =
      ∑ j : Fin d, lam j * t j := by
  have hterm : ∀ j : Fin d, Summable (fun n : Fin d →₀ ℕ ↦
      B.boltzmannProb τ n * ((n j : ℝ) * t j)) := fun j ↦ by
    have hdom := (summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 1).mul_right |t j|
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (boltzmannProb_nonneg τ n),
      abs_of_nonneg (Nat.cast_nonneg _), pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (abs_nonneg _))
      (boltzmannProb_nonneg τ n)
  have hswap : (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb τ n * ∑ j : Fin d, (n j : ℝ) * t j) =
      fun n ↦ ∑ j : Fin d, B.boltzmannProb τ n * ((n j : ℝ) * t j) :=
    funext fun n ↦ Finset.mul_sum Finset.univ (fun j ↦ (n j : ℝ) * t j) (B.boltzmannProb τ n)
  rw [hswap, Summable.tsum_finsetSum (fun j _ ↦ hterm j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [tsum_mul_right, ← B.cumulantGrad_apply τ j, hτ_grad]

/-- First logarithmic cumulant Taylor polynomial equals $\sum_j \lambda_j X_j$. -/
theorem logCumulantTaylorPoly_one {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) :
    logCumulantTaylorPoly B τ 1 = ∑ j : Fin d, MvPolynomial.C (lam j) * MvPolynomial.X j := by
  refine MvPolynomial.funext fun t ↦ ?_
  rw [logCumulantTaylorPoly, show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide,
    Finset.sum_singleton]
  dsimp only [unitCumulantSeries]
  rw [pow_one, PowerSeries.coeff_mk]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, Nat.cast_one, div_one,
    MvPolynomial.C_1, one_mul, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
  rw [one_div_Z_mul_eval_expMomentPoly hτ_mem 1 t]
  simp [tsum_boltzmannProb_mul_linear_one hB hτ_mem hτ_grad t]

/-- Second logarithmic cumulant Taylor polynomial equals
$\frac{1}{2}\sum_{j,k} H_{jk}(\tau) X_j X_k$. -/
theorem logCumulantTaylorPoly_two {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) :
    logCumulantTaylorPoly B τ 2 = MvPolynomial.C (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
      MvPolynomial.C (B.cumulantHessian τ j k) * MvPolynomial.X j * MvPolynomial.X k := by
  refine MvPolynomial.funext fun t ↦ ?_
  have h0 : PowerSeries.coeff 0 (unitCumulantSeries B τ) = 0 := by
    rw [unitCumulantSeries, PowerSeries.coeff_mk]; simp
  have ha2 : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  have hsq : PowerSeries.coeff 2 (unitCumulantSeries B τ ^ 2) =
      PowerSeries.coeff 1 (unitCumulantSeries B τ) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, ha2]
    simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1, 1) ∉ ({(2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_singleton, h0, zero_mul, mul_zero, zero_add, add_zero, sq]
  rw [logCumulantTaylorPoly, show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, pow_one, hsq]
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, MvPolynomial.C_1, one_mul,
    show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat, unitCumulantSeries, PowerSeries.coeff_mk,
    one_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X,
    one_div_Z_mul_eval_expMomentPoly hτ_mem]
  set p := B.boltzmannProb τ
  set W : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, (n j : ℝ) * t j
  set μ₁ : ℝ := ∑ j : Fin d, lam j * t j
  have hW1 : (∑' n, p n * W n ^ 1) = μ₁ := by
    simpa [W, pow_one] using tsum_boltzmannProb_mul_linear_one hB hτ_mem hτ_grad t
  have hs0 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 0
  have hs1 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 1
  have hs2 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 2
  have hs0' : Summable p := hs0.congr fun n ↦ by simp [p]
  have hs1' : Summable (fun n ↦ p n * W n) := hs1.congr fun n ↦ by simp [p, W]
  have hs2' : Summable (fun n ↦ p n * W n ^ 2) := hs2
  have hsum1 : (∑' n, p n) = 1 := tsum_boltzmannProb_eq_one_local hB hτ_mem
  have hW1' : (∑' n, p n * W n) = μ₁ := by simpa [pow_one] using hW1
  have hcent_sq : (∑' n, p n * (W n - μ₁) ^ 2) = (∑' n, p n * W n ^ 2) - μ₁ ^ 2 := by
    have hpoly : ∀ n, p n * (W n - μ₁) ^ 2 =
        p n * W n ^ 2 - 2 * μ₁ * (p n * W n) + μ₁ ^ 2 * p n := fun n ↦ by ring
    simp_rw [hpoly]
    have h12 := hs2'.sub (hs1'.mul_left (2 * μ₁))
    rw [h12.tsum_add (hs0'.mul_left (μ₁ ^ 2)), hs2'.tsum_sub (hs1'.mul_left (2 * μ₁)),
      tsum_mul_left, tsum_mul_left, hW1', hsum1]
    ring
  have hcent_hess : (∑' n, p n * (W n - μ₁) ^ 2) =
      ∑ j : Fin d, ∑ k : Fin d, B.cumulantHessian τ j k * t j * t k := by
    have hterm_jk : ∀ j k : Fin d, Summable (fun n : Fin d →₀ ℕ ↦
        p n * ((n j : ℝ) - B.cumulantGrad τ j) * ((n k : ℝ) - B.cumulantGrad τ k) *
          (t j * t k)) := fun j k ↦ by
      have hdom := ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 2).add
        ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 1).mul_right
          (|lam j| + |lam k|))).add
        ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 0).mul_right (|lam j| * |lam k|))
      refine Summable.of_norm_bounded (hdom.mul_right |t j * t k|) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (boltzmannProb_nonneg τ n)]
      have hnj_abs : |(n j : ℝ)| = (n j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hnk_abs : |(n k : ℝ)| = (n k : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hnj : |(n j : ℝ) - B.cumulantGrad τ j| ≤ ∑ l : Fin d, (n l : ℝ) + |lam j| := by
        rw [hτ_grad]
        exact (abs_sub _ _).trans (add_le_add (hnj_abs.symm ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) le_rfl)
      have hnk : |(n k : ℝ) - B.cumulantGrad τ k| ≤ ∑ l : Fin d, (n l : ℝ) + |lam k| := by
        rw [hτ_grad]
        exact (abs_sub _ _).trans (add_le_add (hnk_abs.symm ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k)) le_rfl)
      have h1 : B.boltzmannProb τ n * |(n j : ℝ) - B.cumulantGrad τ j| *
            |(n k : ℝ) - B.cumulantGrad τ k| ≤
          B.boltzmannProb τ n * ((∑ l : Fin d, (n l : ℝ)) ^ 2 +
            (∑ l : Fin d, (n l : ℝ)) * (|lam j| + |lam k|) + |lam j| * |lam k|) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (boltzmannProb_nonneg τ n)
        nlinarith [abs_nonneg ((n j : ℝ) - B.cumulantGrad τ j),
          abs_nonneg ((n k : ℝ) - B.cumulantGrad τ k),
          Finset.sum_nonneg (s := Finset.univ) (fun l _ ↦ (Nat.cast_nonneg (n l) : (0 : ℝ) ≤ _)),
          abs_nonneg (lam j), abs_nonneg (lam k)]
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq ?_
      simp only [pow_zero, pow_one, mul_one]; ring
    have hWsub : ∀ n : Fin d →₀ ℕ,
        p n * (W n - μ₁) ^ 2 = ∑ j : Fin d, ∑ k : Fin d,
          p n * ((n j : ℝ) - B.cumulantGrad τ j) * ((n k : ℝ) - B.cumulantGrad τ k) *
            (t j * t k) := fun n ↦ by
      have hlin : W n - μ₁ = ∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad τ j) * t j := by
        simp only [W, μ₁, hτ_grad, sub_mul, Finset.sum_sub_distrib]
      rw [hlin, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hWsub]
    rw [Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦ hterm_jk j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Summable.tsum_finsetSum fun k _ ↦ hterm_jk j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [p]
    rw [tsum_mul_right, ← B.cumulantHessian_apply τ j k]; ring
  have hW_sq_eq : (∑' n, p n * (∑ j : Fin d, (n j : ℝ) * t j) ^ 2) =
      μ₁ ^ 2 + ∑ j : Fin d, ∑ k : Fin d, B.cumulantHessian τ j k * t j * t k := by
    dsimp only [W] at hcent_sq hcent_hess
    linarith [hcent_sq, hcent_hess]
  rw [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, hW1,
    hW_sq_eq]
  ring

/-- Third logarithmic cumulant Taylor polynomial equals
$\sum_{j,k,l} C_{j,k,l}(\tau) X_j X_k X_l$. -/
theorem logCumulantTaylorPoly_three {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) :
    logCumulantTaylorPoly B τ 3 = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      MvPolynomial.C (B.cumulantThirdMoment τ j k l) *
        MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l := by
  refine MvPolynomial.funext fun t ↦ ?_
  have h0 : PowerSeries.coeff 0 (unitCumulantSeries B τ) = 0 := by
    rw [unitCumulantSeries, PowerSeries.coeff_mk]; simp
  have ha0 : (Finset.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
  have ha2 : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : (Finset.antidiagonal 3 : Finset (ℕ × ℕ)) =
      {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hsq0 : PowerSeries.coeff 0 (unitCumulantSeries B τ ^ 2) = 0 := by
    rw [sq, PowerSeries.coeff_mul, ha0, Finset.sum_singleton, h0, zero_mul]
  have hsq1 : PowerSeries.coeff 1 (unitCumulantSeries B τ ^ 2) = 0 := by
    have ha1 : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
    rw [sq, PowerSeries.coeff_mul, ha1]
    simp [h0]
  have hsq2 : PowerSeries.coeff 2 (unitCumulantSeries B τ ^ 2) =
      PowerSeries.coeff 1 (unitCumulantSeries B τ) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, ha2]
    simp [h0, sq]
  have hc2 : PowerSeries.coeff 3 (unitCumulantSeries B τ ^ 2) =
      MvPolynomial.C 2 * PowerSeries.coeff 1 (unitCumulantSeries B τ) *
        PowerSeries.coeff 2 (unitCumulantSeries B τ) := by
    rw [sq, PowerSeries.coeff_mul, ha3]
    simp only [Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1), (3, 0)} : Finset _)),
      Finset.sum_insert (by decide : (1, 2) ∉ ({(2, 1), (3, 0)} : Finset _)),
      Finset.sum_insert (by decide : (2, 1) ∉ ({(3, 0)} : Finset _)),
      Finset.sum_singleton, h0, zero_mul, mul_zero, zero_add, add_zero, map_ofNat]
    ring
  have hc3 : PowerSeries.coeff 3 (unitCumulantSeries B τ ^ 3) =
      PowerSeries.coeff 1 (unitCumulantSeries B τ) ^ 3 := by
    rw [pow_succ', PowerSeries.coeff_mul, ha3]
    simp only [Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1), (3, 0)} : Finset _)),
      Finset.sum_insert (by decide : (1, 2) ∉ ({(2, 1), (3, 0)} : Finset _)),
      Finset.sum_insert (by decide : (2, 1) ∉ ({(3, 0)} : Finset _)),
      Finset.sum_singleton, h0, zero_mul, hsq0, hsq1, mul_zero, hsq2, zero_add, add_zero]
    ring
  rw [logCumulantTaylorPoly, show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, pow_one, hc2, hc3]
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, MvPolynomial.C_1, one_mul,
    show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat, show 3 - 1 = 2 from rfl,
    unitCumulantSeries, PowerSeries.coeff_mk, show (1 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_C, map_sum,
    MvPolynomial.eval_X, one_div_Z_mul_eval_expMomentPoly hτ_mem]
  set p := B.boltzmannProb τ
  set W : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, (n j : ℝ) * t j
  set μ₁ : ℝ := ∑ j : Fin d, lam j * t j
  have hs0 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 0
  have hs1 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 1
  have hs2 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 2
  have hs3 := summable_boltzmannProb_mul_linear_pow hB hτ_mem t 3
  have hs0' : Summable p := hs0.congr fun n ↦ by simp [p]
  have hs1' : Summable (fun n ↦ p n * W n) := hs1.congr fun n ↦ by simp [p, W]
  have hs2' : Summable (fun n ↦ p n * W n ^ 2) := hs2
  have hs3' : Summable (fun n ↦ p n * W n ^ 3) := hs3
  have hsum1 : (∑' n, p n) = 1 := tsum_boltzmannProb_eq_one_local hB hτ_mem
  have hW1 : (∑' n, p n * W n ^ 1) = μ₁ := by
    simpa [W, pow_one] using tsum_boltzmannProb_mul_linear_one hB hτ_mem hτ_grad t
  have hW1' : (∑' n, p n * W n) = μ₁ := by simpa [pow_one] using hW1
  have hcent_cube : (∑' n, p n * (W n - μ₁) ^ 3) =
      (∑' n, p n * W n ^ 3) - 3 * μ₁ * (∑' n, p n * W n ^ 2) + 2 * μ₁ ^ 3 := by
    have hpoly : ∀ n, p n * (W n - μ₁) ^ 3 =
        p n * W n ^ 3 - 3 * μ₁ * (p n * W n ^ 2) +
          3 * μ₁ ^ 2 * (p n * W n) - μ₁ ^ 3 * p n := fun n ↦ by ring
    simp_rw [hpoly]
    have h12 := hs3'.sub (hs2'.mul_left (3 * μ₁))
    have h123 := h12.add (hs1'.mul_left (3 * μ₁ ^ 2))
    rw [h123.tsum_sub (hs0'.mul_left (μ₁ ^ 3)),
      h12.tsum_add (hs1'.mul_left (3 * μ₁ ^ 2)),
      hs3'.tsum_sub (hs2'.mul_left (3 * μ₁)), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      hW1', hsum1]
    ring
  have hcent_third : (1 / 6 : ℝ) * (∑' n, p n * (W n - μ₁) ^ 3) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        B.cumulantThirdMoment τ j k l * t j * t k * t l := by
    have hterm_jkl : ∀ j k l : Fin d, Summable (fun n : Fin d →₀ ℕ ↦
        p n * ((n j : ℝ) - B.cumulantGrad τ j) * ((n k : ℝ) - B.cumulantGrad τ k) *
          ((n l : ℝ) - B.cumulantGrad τ l) * (t j * t k * t l)) := fun j k l ↦ by
      let S := fun n : Fin d →₀ ℕ ↦ ∑ a : Fin d, (n a : ℝ)
      let C₁ := |lam j| + |lam k| + |lam l|
      let C₂ := |lam j| * |lam k| + |lam j| * |lam l| + |lam k| * |lam l|
      let C₃ := |lam j| * |lam k| * |lam l|
      have hdom := (((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 3).add
        ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 2).mul_right C₁)).add
        ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 1).mul_right C₂)).add
        ((summable_boltzmannProb_mul_sum_abs_pow hB hτ_mem 0).mul_right C₃)
      refine Summable.of_norm_bounded (hdom.mul_right |t j * t k * t l|) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (boltzmannProb_nonneg τ n)]
      have hbd : ∀ a : Fin d, |(n a : ℝ) - B.cumulantGrad τ a| ≤ S n + |lam a| := fun a ↦ by
        rw [hτ_grad]
        have hna : |(n a : ℝ)| = (n a : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        exact (abs_sub _ _).trans (add_le_add (hna.symm ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a)) le_rfl)
      have hprod3 : |(n j : ℝ) - B.cumulantGrad τ j| * |(n k : ℝ) - B.cumulantGrad τ k| *
            |(n l : ℝ) - B.cumulantGrad τ l| ≤
          S n ^ 3 + S n ^ 2 * C₁ + S n * C₂ + C₃ := by
        have hS_nn : 0 ≤ S n := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        calc |(n j : ℝ) - B.cumulantGrad τ j| * |(n k : ℝ) - B.cumulantGrad τ k| *
              |(n l : ℝ) - B.cumulantGrad τ l|
            ≤ (S n + |lam j|) * (S n + |lam k|) * (S n + |lam l|) :=
              mul_le_mul (mul_le_mul (hbd j) (hbd k) (abs_nonneg _) (by positivity))
                (hbd l) (abs_nonneg _) (by positivity)
          _ = S n ^ 3 + S n ^ 2 * C₁ + S n * C₂ + C₃ := by dsimp [C₁, C₂, C₃]; ring
      calc p n * |(n j : ℝ) - B.cumulantGrad τ j| * |(n k : ℝ) - B.cumulantGrad τ k| *
              |(n l : ℝ) - B.cumulantGrad τ l| * |t j * t k * t l|
          ≤ p n * (S n ^ 3 + S n ^ 2 * C₁ + S n * C₂ + C₃) * |t j * t k * t l| := by
            rw [mul_assoc (p n), mul_assoc (p n)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod3 (boltzmannProb_nonneg τ n)) (abs_nonneg _)
        _ = _ := by
            dsimp only [S, p]; simp only [pow_zero, pow_one, mul_one]; ring
    have hWsub : ∀ n : Fin d →₀ ℕ,
        p n * (W n - μ₁) ^ 3 = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          p n * ((n j : ℝ) - B.cumulantGrad τ j) * ((n k : ℝ) - B.cumulantGrad τ k) *
            ((n l : ℝ) - B.cumulantGrad τ l) * (t j * t k * t l) := fun n ↦ by
      have hlin : W n - μ₁ = ∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad τ j) * t j := by
        simp only [W, μ₁, hτ_grad, sub_mul, Finset.sum_sub_distrib]
      let g : Fin d → ℝ := fun j ↦ ((n j : ℝ) - B.cumulantGrad τ j) * t j
      have hcube : (∑ j : Fin d, g j) ^ 3 =
          ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, g j * g k * g l := by
        calc (∑ j : Fin d, g j) ^ 3
            = (∑ j : Fin d, g j) * (∑ k : Fin d, g k) * (∑ l : Fin d, g l) := by ring
          _ = (∑ j : Fin d, g j * ∑ k : Fin d, g k) * (∑ l : Fin d, g l) := by
              rw [Finset.sum_mul]
          _ = ∑ j : Fin d, (g j * ∑ k : Fin d, g k) * (∑ l : Fin d, g l) := by
              rw [Finset.sum_mul]
          _ = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, g j * g k * g l := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hlin]
      change p n * (∑ j : Fin d, g j) ^ 3 = _
      rw [hcube, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [g]; ring
    simp_rw [hWsub]
    rw [Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦
      summable_sum fun l _ ↦ hterm_jkl j k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦ hterm_jkl j k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Summable.tsum_finsetSum fun l _ ↦ hterm_jkl j k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [p]
    rw [tsum_mul_right, cumulantThirdMoment_def]; ring
  have hW_cube_eq : (∑' n, p n * (∑ j : Fin d, (n j : ℝ) * t j) ^ 3) =
      3 * μ₁ * (∑' n, p n * (∑ j : Fin d, (n j : ℝ) * t j) ^ 2) - 2 * μ₁ ^ 3 +
        6 * ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          B.cumulantThirdMoment τ j k l * t j * t k * t l := by
    dsimp only [W] at hcent_cube hcent_third
    linarith [hcent_cube, hcent_third]
  rw [show Nat.factorial 1 = 1 by decide, show Nat.factorial 2 = 2 by decide,
    show Nat.factorial 3 = 6 by decide, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, hW1,
    hW_cube_eq]
  push_cast; ring

/-- Explicit formula for the first Taylor polynomial `asymptTaylorPoly B A τ 1 dvec`
(`\label{th:compute_a1}`, `arxiv.tex` lines 3461–3624), retaining the exact coordinatewise
$\zeta_j$ factor on `A.evalRealGrad ζ j`. -/
theorem asymptTaylorPoly_one {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (dvec : Fin d → ℝ) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    asymptTaylorPoly B A τ 1 dvec =
      MvPolynomial.C (1 / ∏ j ∈ S, (1 - ζ j)) *
        (MvPolynomial.C (A.evalReal ζ) *
          ((∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              MvPolynomial.C (B.cumulantThirdMoment τ j k l) *
                MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l) +
            ∑ j : Fin d, MvPolynomial.C (singularityShiftVec τ j - dvec j) *
              MvPolynomial.X j) +
         ∑ j : Fin d, MvPolynomial.C (ζ j * A.evalRealGrad ζ j) * MvPolynomial.X j) := by
  intro ζ S
  by_cases hd0 : d = 0
  · subst hd0
    have h1 : asymptTaylorPoly B A τ 1 dvec = 0 := by
      rw [asymptTaylorPoly_eq_tailProd]
      have hS_emp : MvPowerSeries.subcriticalSet τ = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
      have hC_emp : MvPowerSeries.criticalSet τ = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
      have hS1 : tailS1 A τ = PowerSeries.C (expMomentPoly A ζ 0) := by
        ext k; simp only [tailS1, PowerSeries.coeff_mk, PowerSeries.coeff_C]
        split_ifs with hk
        · subst hk; rfl
        · rw [expMomentPoly_def]
          have hIsEmpty : IsEmpty (Fin k → Fin 0) :=
            ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hk⟩)⟩
          simp
      have hS2 : tailS2 τ = 1 := by simp [tailS2, hS_emp]
      have hS3 : tailS3 τ = 1 := by simp [tailS3, hC_emp]
      have hS4 : tailS4 dvec = 1 := by
        refine PowerSeries.ext fun k ↦ ?_
        simp only [tailS4, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        split_ifs with hk
        · subst hk; simp
        · rw [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_pow hk, mul_zero]
      have hlog0 : ∀ m, 1 ≤ m → logCumulantTaylorPoly B τ m = 0 := fun m hm ↦ by
        rw [logCumulantTaylorPoly]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
        have hUB0 : unitCumulantSeries B τ = 0 := by
          refine PowerSeries.ext fun q ↦ ?_
          simp only [unitCumulantSeries, PowerSeries.coeff_mk, map_zero]
          split_ifs with hq
          · rfl
          · rw [expMomentPoly_def]
            have hIsEmpty : IsEmpty (Fin q → Fin 0) :=
              ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hq⟩)⟩
            simp
        rw [hUB0, zero_pow (by omega), map_zero, mul_zero]
      have hE0 : tailETail B τ = 0 := by
        refine PowerSeries.ext fun m ↦ ?_
        simp only [tailETail, PowerSeries.coeff_mk, map_zero]
        split_ifs
        · rfl
        · exact hlog0 (m + 2) (by omega)
      have hS5 : tailS5 B τ = 1 := by
        refine PowerSeries.ext fun m ↦ ?_
        simp only [tailS5, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        split_ifs with hm
        · subst hm; simp
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [hE0]; cases s with
          | zero => simp [PowerSeries.coeff_one, hm]
          | succ s => rw [zero_pow (Nat.succ_ne_zero s), map_zero, mul_zero]
      rw [hS1, hS2, hS3, hS4, hS5, mul_one, mul_one, mul_one, mul_one, PowerSeries.coeff_C]
      simp
    rw [h1]
    simp
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  rw [asymptTaylorPoly_eq_tailProd]
  let P12 := tailS1 A τ * tailS2 τ
  let P123 := P12 * tailS3 τ
  let P1234 := P123 * tailS4 dvec
  have hc0_S1 : PowerSeries.coeff 0 (tailS1 A τ) = MvPolynomial.C (A.evalReal ζ) := by
    rw [tailS1, PowerSeries.coeff_mk, expMomentPoly_zero]
  have hc1_S1 : PowerSeries.coeff 1 (tailS1 A τ) =
      ∑ j : Fin d, MvPolynomial.C (ζ j * A.evalRealGrad ζ j) * MvPolynomial.X j := by
    rw [tailS1, PowerSeries.coeff_mk, expMomentPoly_one]
  have hc0_S2 : PowerSeries.coeff 0 (tailS2 τ) =
      MvPolynomial.C (∏ j ∈ S, (1 - ζ j)⁻¹) := by
    rw [tailS2, powerSeries_coeff_zero_prod]
    simp only [PowerSeries.coeff_mk, subcriticalFactorSeries_coeff_zero, pow_zero, mul_one]
    rw [← map_prod]
  have hc1_S2 : PowerSeries.coeff 1 (tailS2 τ) =
      MvPolynomial.C (∏ j ∈ S, (1 - ζ j)⁻¹) *
        ∑ j ∈ S, MvPolynomial.C (ζ j / (1 - ζ j)) * MvPolynomial.X j := by
    rw [tailS2, powerSeries_coeff_one_prod]
    simp only [PowerSeries.coeff_mk, subcriticalFactorSeries_coeff_zero,
      subcriticalFactorSeries_coeff_one, pow_zero, mul_one, pow_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : ζ j < 1 := by
      dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
    have hj_ne : 1 - ζ j ≠ 0 := (sub_pos.mpr hj_lt).ne'
    have hprod_erase : (∏ l ∈ S.erase j, (MvPolynomial.C (1 - ζ l)⁻¹ : MvPolynomial (Fin d) ℝ)) *
          MvPolynomial.C (ζ j / (1 - ζ j) ^ 2) =
        MvPolynomial.C (∏ l ∈ S, (1 - ζ l)⁻¹) * MvPolynomial.C (ζ j / (1 - ζ j)) := by
      rw [← map_prod, ← map_mul, ← map_mul]
      congr 1
      rw [← Finset.mul_prod_erase S (fun l ↦ (1 - ζ l)⁻¹) hj]
      field_simp [hj_ne]
    calc (∏ l ∈ S.erase j, MvPolynomial.C (1 - ζ l)⁻¹) *
          (MvPolynomial.C (ζ j / (1 - ζ j) ^ 2) * MvPolynomial.X j)
        = ((∏ l ∈ S.erase j, MvPolynomial.C (1 - ζ l)⁻¹) *
            MvPolynomial.C (ζ j / (1 - ζ j) ^ 2)) * MvPolynomial.X j := by ring
      _ = MvPolynomial.C (∏ l ∈ S, (1 - ζ l)⁻¹) * (MvPolynomial.C (ζ j / (1 - ζ j)) *
            MvPolynomial.X j) := by rw [hprod_erase, mul_assoc]
  have hc0_S3 : PowerSeries.coeff 0 (tailS3 τ) = 1 := by
    rw [tailS3, powerSeries_coeff_zero_prod]
    simp [criticalFactorSeries_coeff_zero]
  have hc1_S3 : PowerSeries.coeff 1 (tailS3 τ) =
      ∑ j ∈ MvPowerSeries.criticalSet τ, MvPolynomial.C (-(1 / 2 : ℝ)) * MvPolynomial.X j := by
    rw [tailS3, powerSeries_coeff_one_prod]
    simp [criticalFactorSeries_coeff_zero, criticalFactorSeries_coeff_one]
  have hc0_S4 : PowerSeries.coeff 0 (tailS4 dvec) = 1 := by
    rw [tailS4, PowerSeries.coeff_mk]; simp
  have hc1_S4 : PowerSeries.coeff 1 (tailS4 dvec) =
      - ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j := by
    rw [tailS4, PowerSeries.coeff_mk]; simp
  have hc0_S5 : PowerSeries.coeff 0 (tailS5 B τ) = 1 := by
    rw [tailS5, PowerSeries.coeff_mk]; simp
  have hc1_S5 : PowerSeries.coeff 1 (tailS5 B τ) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        MvPolynomial.C (B.cumulantThirdMoment τ j k l) *
          MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l := by
    rw [tailS5, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, mul_zero, zero_add,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one, MvPolynomial.C_1, one_mul, tailETail,
      PowerSeries.coeff_mk]
    exact logCumulantTaylorPoly_three hB hτ_mem hτ_grad
  have hSC_disj : Disjoint S (MvPowerSeries.criticalSet τ) :=
    disjoint_subcriticalSet_criticalSet τ
  have hSC_univ : S ∪ MvPowerSeries.criticalSet τ = Finset.univ :=
    subcriticalSet_union_criticalSet_eq_univ fun j ↦ Real.exp_le_one_iff.mp (hζ_le j)
  have hsum_sing : (∑ j ∈ S, MvPolynomial.C (ζ j / (1 - ζ j)) * MvPolynomial.X j) +
        (∑ j ∈ MvPowerSeries.criticalSet τ, MvPolynomial.C (-(1 / 2 : ℝ)) * MvPolynomial.X j) =
      ∑ j : Fin d, MvPolynomial.C (singularityShiftVec τ j) * MvPolynomial.X j := by
    have h1 : (∑ j ∈ S, MvPolynomial.C (ζ j / (1 - ζ j)) * MvPolynomial.X j) =
        ∑ j ∈ S, MvPolynomial.C (singularityShiftVec τ j) * MvPolynomial.X j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjnot : j ∉ MvPowerSeries.criticalSet τ := Finset.disjoint_left.mp hSC_disj hj
        simp [singularityShiftVec_apply, hjnot, ζ]
    have h2 : (∑ j ∈ MvPowerSeries.criticalSet τ,
          MvPolynomial.C (-(1 / 2 : ℝ)) * MvPolynomial.X j) =
        ∑ j ∈ MvPowerSeries.criticalSet τ,
          MvPolynomial.C (singularityShiftVec τ j) * MvPolynomial.X j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [singularityShiftVec_apply, hj]
    rw [h1, h2, ← Finset.sum_union hSC_disj, hSC_univ]
  have hsub_dvec : (∑ j : Fin d, MvPolynomial.C (singularityShiftVec τ j) * MvPolynomial.X j) -
        (∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) =
      ∑ j : Fin d, MvPolynomial.C (singularityShiftVec τ j - dvec j) * MvPolynomial.X j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul, map_sub]
  rw [powerSeries_coeff_one_mul P1234 (tailS5 B τ)]
  conv_lhs =>
    simp only [P1234, P123, P12, powerSeries_coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul]
    tactic => simp_rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hc0_S1, hc1_S1, hc0_S2, hc1_S2, hc0_S3, hc1_S3, hc0_S4, hc1_S4, hc0_S5, hc1_S5]
  have hC_inv : MvPolynomial.C (∏ j ∈ S, (1 - ζ j)⁻¹) =
      (MvPolynomial.C (1 / ∏ j ∈ S, (1 - ζ j)) : MvPolynomial (Fin d) ℝ) := by
    rw [one_div, Finset.prod_inv_distrib]
  rw [hC_inv]
  have halg : ∀ a c p1 p2 p3 p4 p5 : MvPolynomial (Fin d) ℝ,
      a * c * 1 * 1 * p5 +
        ((a * c * 1 * -p4 + (a * c * p3 + (a * (c * p2) + p1 * c) * 1) * 1) * 1) =
      c * (a * (p5 + (p2 + p3 - p4)) + p1) := fun _ _ _ _ _ _ _ ↦ by ring
  rw [halg, hsum_sing, hsub_dvec]

end Papers.arxiv_2505_06028

end
