module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2509_16714.Asymptotics

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Explicit Limit-Root Bounds and Pairwise Separation

Perturbation polynomial $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda + r_j)$, explicit upper bound
$a_1 \le N B / D$ on the largest root of $P_N$, rate-neighborhood lower bound
$|P_N(\lambda)| \ge b r^{N-1} / 2$, and quantitative pairwise separation $|a_i - a_j| \ge 2 \mu$ for
the limit characteristic polynomial $P_N$ (`arXiv:2509.16714v1`,
`Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmPerturbPoly`: perturbation polynomial $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda + r_j)$
  appearing in $P_N^k(\lambda) = P_N(\lambda) + (2k - 1)^{-2} f(\lambda)$.
* `ebmMaxCoupling`, `ebmLimitRoot_zero_add_rate_le`, `ebmLimitRoot_zero_le_maxCoupling_div`:
  maximum coupling weight $B = \max_{1 \le i \le N} b_i$ and top limit-root bound $a_1 \le N B / D$.
* `ebmMinCoupling`, `ebmMinRateGap`, `ebmSepRadius`: minimum coupling weight $b$, minimum adjacent
  relaxation-rate gap $r$, and explicit separation radius $\mu$.
* `abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd`, `neg_rate_add_ebmSepRadius_lt_ebmLimitRoot`,
  `ebmLimitRoot_lt_neg_rate_sub_ebmSepRadius`, `abs_ebmLimitRoot_sub_ge_two_mul_ebmSepRadius`:
  rate-neighborhood lower bound $|P_N(\lambda)| \ge b r^{N-1} / 2$ and root separation
  $|a_i - a_j| \ge 2 \mu$.

## Source correspondence

* Perturbation polynomial (`\eqref{f_lambda}`): `ebmPerturbPoly`,
  `ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly`, `derivative_ebmPerturbPoly`.
* Top limit-root bound (`\label{lem6.1}`, `\eqref{n6.3}`, `\eqref{n6.4}`): `ebmMaxCoupling`,
  `ebmLimitRoot_zero_add_rate_le`, `ebmLimitRoot_zero_le_maxCoupling_div`.
* Rate-neighborhood lower bound and root separation (`\label{lem6.2}`, `\eqref{b_r_mu}`,
  `\eqref{n6.5}`, `\eqref{dist_of_roots}`): `ebmMinCoupling`, `ebmMinRateGap`, `ebmSepRadius`,
  `abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd`, `abs_ebmLimitRoot_sub_ge_two_mul_ebmSepRadius`.

## Formalization Notes

None. (In `\label{lem6.2}`, the adjacent-rate gap $r = \min_{1 \le i \le N - 1} |r_{i+1} - r_i|$
and pairwise separation $1 \le i < j \le N$ index over $N - 1 \ge 1$ intervals, made explicit via
`2 ≤ N`.)
-/

public section

namespace Papers.arxiv_2509_16714

section
open Polynomial

/-! ### Perturbation polynomial $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda + r_j)$ -/

/-- Perturbation polynomial $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda + r_j)$ scaling with
$(2k - 1)^{-2}$ in $P_N^k(\lambda) = P_N(\lambda) + (2k - 1)^{-2} f(\lambda)$. -/
noncomputable def ebmPerturbPoly {N : ℕ} (r : Fin N → ℝ) : ℝ[X] :=
  X ^ 2 * pronyLinearProd r

theorem ebmPerturbPoly_def {N : ℕ} (r : Fin N → ℝ) :
    ebmPerturbPoly r = X ^ 2 * pronyLinearProd r := by rfl

@[simp, grind =]
theorem eval_ebmPerturbPoly {N : ℕ} (r : Fin N → ℝ) (x : ℝ) :
    (ebmPerturbPoly r).eval x = x ^ 2 * ∏ j, (x + r j) := by
  simp [ebmPerturbPoly_def]

/-- Characteristic polynomial decomposition $P_N^k = P_N + (2k - 1)^{-2} f$. -/
theorem ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharPoly D r b k =
      ebmLimitPoly D r b + C (((ebmModeFreq k) ^ 2)⁻¹) * ebmPerturbPoly r := by
  rw [ebmCharPoly_eq_ebmLimitPoly_add, ebmPerturbPoly_def]

/-- Derivative of `pronyLinearProd r` expressed as the sum of `pronyEraseProd r i`. -/
theorem derivative_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) :
    (pronyLinearProd r).derivative = ∑ i : Fin N, pronyEraseProd r i := by
  rw [pronyLinearProd_def, derivative_prod_finset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_add, derivative_X, derivative_C, add_zero, mul_one, ← pronyEraseProd_def]

/-- Product-rule formula for the derivative of `ebmPerturbPoly r`. -/
theorem derivative_ebmPerturbPoly {N : ℕ} (r : Fin N → ℝ) :
    (ebmPerturbPoly r).derivative =
      C 2 * X * pronyLinearProd r + X ^ 2 * ∑ i : Fin N, pronyEraseProd r i := by
  rw [ebmPerturbPoly_def, derivative_mul, derivative_X_pow, derivative_pronyLinearProd]
  simp

/-- Pointwise evaluation of `(ebmPerturbPoly r).derivative`. -/
theorem eval_derivative_ebmPerturbPoly {N : ℕ} (r : Fin N → ℝ) (x : ℝ) :
    (ebmPerturbPoly r).derivative.eval x =
      2 * x * (∏ j, (x + r j)) + x ^ 2 * ∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x + r j) := by
  rw [derivative_ebmPerturbPoly]
  simp [eval_finsetSum]

/-! ### Maximum coupling weight and top limit-root upper bound -/

/-- Maximum coupling weight $B = \max_{1 \le i \le N} b_i$ for $N \ge 1$. -/
def ebmMaxCoupling {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ b

theorem ebmMaxCoupling_def {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) :
    ebmMaxCoupling hN b = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ b := by rfl

/-- Every coupling weight $b_i$ is bounded above by `ebmMaxCoupling hN b`. -/
theorem le_ebmMaxCoupling {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) (i : Fin N) :
    b i ≤ ebmMaxCoupling hN b :=
  Finset.le_sup' b (Finset.mem_univ i)

/-- If all coupling weights are positive, `ebmMaxCoupling hN b` is strictly positive. -/
theorem ebmMaxCoupling_pos {N : ℕ} (hN : 1 ≤ N) {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    0 < ebmMaxCoupling hN b :=
  (hb ⟨0, hN⟩).trans_le (le_ebmMaxCoupling hN b ⟨0, hN⟩)

/-- Shifted top limit-root bound $a_1 + r_1 \le N B / D$ for $N \ge 1$, $D > 0$, strictly
increasing rates $r$, and positive couplings $b_i > 0$. -/
theorem ebmLimitRoot_zero_add_rate_le {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D)
    {r b : Fin N → ℝ} (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ebmLimitRoot D r b ⟨0, hN⟩ + r ⟨0, hN⟩ ≤ (N : ℝ) * ebmMaxCoupling hN b / D := by
  set a₁ := ebmLimitRoot D r b ⟨0, hN⟩
  have ha₁_gt : 0 < a₁ + r ⟨0, hN⟩ := by linarith [neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩]
  have hD_le : D ≤ (N : ℝ) * ebmMaxCoupling hN b / (a₁ + r ⟨0, hN⟩) := by
    rw [← sum_div_ebmLimitRoot_add_eq hD hr hb ⟨0, hN⟩]
    calc
      (∑ i : Fin N, b i / (a₁ + r i)) ≤
          ∑ _i : Fin N, ebmMaxCoupling hN b / (a₁ + r ⟨0, hN⟩) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hri : r ⟨0, hN⟩ ≤ r i := hr.monotone (Nat.zero_le i.val)
        exact div_le_div₀ (ebmMaxCoupling_pos hN hb).le (le_ebmMaxCoupling hN b i) ha₁_gt
          (by linarith)
      _ = (N : ℝ) * ebmMaxCoupling hN b / (a₁ + r ⟨0, hN⟩) := by simp [mul_div_assoc]
  rw [le_div_iff₀ hD]
  have hmul := (le_div_iff₀ ha₁_gt).mp hD_le
  linarith

/-- Strict upper bound $a_1 < N B / D$ when rates $r_i > 0$ are strictly positive. -/
theorem ebmLimitRoot_zero_lt_maxCoupling_div {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D)
    {r b : Fin N → ℝ} (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmLimitRoot D r b ⟨0, hN⟩ < (N : ℝ) * ebmMaxCoupling hN b / D := by
  linarith [ebmLimitRoot_zero_add_rate_le hN hD hr hb, hr_pos ⟨0, hN⟩]

/-- Upper bound $a_1 \le N B / D$ on the largest root of the limit polynomial $P_N$. -/
theorem ebmLimitRoot_zero_le_maxCoupling_div {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D)
    {r b : Fin N → ℝ} (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmLimitRoot D r b ⟨0, hN⟩ ≤ (N : ℝ) * ebmMaxCoupling hN b / D :=
  (ebmLimitRoot_zero_lt_maxCoupling_div hN hD hr hr_pos hb).le

/-! ### Minimum coupling, rate gap, separation radius $\mu$, and root separation -/

/-- Minimum coupling weight $b = \min_{1 \le i \le N} b_i$ for $N \ge 1$. -/
def ebmMinCoupling {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ b

theorem ebmMinCoupling_def {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) :
    ebmMinCoupling hN b = Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ b := by rfl

/-- `ebmMinCoupling hN b` is a lower bound for every coupling weight $b_i$. -/
theorem ebmMinCoupling_le {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) (i : Fin N) :
    ebmMinCoupling hN b ≤ b i :=
  Finset.inf'_le b (Finset.mem_univ i)

/-- If all coupling weights are positive, `ebmMinCoupling hN b` is strictly positive. -/
theorem ebmMinCoupling_pos {N : ℕ} (hN : 1 ≤ N) {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    0 < ebmMinCoupling hN b := by
  unfold ebmMinCoupling
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hb i

/-- `ebmMinCoupling hN b ≤ ebmMaxCoupling hN b`. -/
theorem ebmMinCoupling_le_ebmMaxCoupling {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) :
    ebmMinCoupling hN b ≤ ebmMaxCoupling hN b :=
  (ebmMinCoupling_le hN b ⟨0, hN⟩).trans (le_ebmMaxCoupling hN b ⟨0, hN⟩)

/-- Minimum adjacent relaxation-rate gap $r = \min_{1 \le i \le N - 1} |r_{i+1} - r_i|$ for
$N \ge 2$. -/
def ebmMinRateGap {N : ℕ} (hN₂ : 2 ≤ N) (r : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun i : Fin (N - 1) ↦ |r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩|

theorem ebmMinRateGap_def {N : ℕ} (hN₂ : 2 ≤ N) (r : Fin N → ℝ) :
    ebmMinRateGap hN₂ r =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i : Fin (N - 1) ↦ |r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩| := by rfl

/-- Each adjacent gap $|r_{i+1} - r_i|$ is bounded below by `ebmMinRateGap hN₂ r`. -/
theorem ebmMinRateGap_le_abs_sub {N : ℕ} (hN₂ : 2 ≤ N) (r : Fin N → ℝ) {m : ℕ}
    (hm : m + 1 < N) :
    ebmMinRateGap hN₂ r ≤ |r ⟨m + 1, hm⟩ - r ⟨m, by omega⟩| := by
  unfold ebmMinRateGap
  exact Finset.inf'_le
    (fun i : Fin (N - 1) ↦ |r ⟨i.val + 1, by omega⟩ - r ⟨i.val, by omega⟩|)
    (Finset.mem_univ ⟨m, by omega⟩)

/-- For strictly increasing rates `StrictMono r`, `ebmMinRateGap hN₂ r` is strictly positive. -/
theorem ebmMinRateGap_pos {N : ℕ} (hN₂ : 2 ≤ N) {r : Fin N → ℝ} (hr : StrictMono r) :
    0 < ebmMinRateGap hN₂ r := by
  unfold ebmMinRateGap
  refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
  have hlt : r ⟨i.val, by omega⟩ < r ⟨i.val + 1, by omega⟩ :=
    hr (Fin.lt_def.mpr (by dsimp; omega))
  exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne')

private lemma mul_ebmMinRateGap_le_sub_aux {N : ℕ} (hN₂ : 2 ≤ N) {r : Fin N → ℝ}
    (hr : StrictMono r) (m d : ℕ) (hmd : m + d < N) :
    (d : ℝ) * ebmMinRateGap hN₂ r ≤ r ⟨m + d, hmd⟩ - r ⟨m, by omega⟩ := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hk : m + k < N := by omega
    have hstep := ebmMinRateGap_le_abs_sub hN₂ r (m := m + k) (by omega)
    have hlt : r ⟨m + k, hk⟩ < r ⟨m + k + 1, by omega⟩ :=
      hr (Fin.lt_def.mpr (by dsimp; omega))
    rw [abs_of_pos (sub_pos.mpr hlt)] at hstep
    have heq_idx : (⟨m + (k + 1), hmd⟩ : Fin N) = ⟨m + k + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq_idx]
    push_cast
    linarith [ih hk]

/-- Telescoping lower bound $(j - i) r \le r_j - r_i$ for $i \le j$ under `StrictMono r`. -/
theorem mul_ebmMinRateGap_le_sub {N : ℕ} (hN₂ : 2 ≤ N) {r : Fin N → ℝ} (hr : StrictMono r)
    {i j : Fin N} (hij : i ≤ j) :
    ((j.val - i.val : ℕ) : ℝ) * ebmMinRateGap hN₂ r ≤ r j - r i := by
  have heq : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j := Fin.ext heq
  simpa [hj] using mul_ebmMinRateGap_le_sub_aux hN₂ hr i.val (j.val - i.val) (by omega)

/-- Separation radius
$\mu = \min\{b r^{N-1} / (4 D (2 r_N)^{N-1} + 4 N B (2 r_N)^{N-2} + 1), r / 4, r_1 / 4\}$. -/
noncomputable def ebmSepRadius (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  let hN : 1 ≤ N := by omega
  let bMin := ebmMinCoupling hN b
  let B := ebmMaxCoupling hN b
  let rGap := ebmMinRateGap hN₂ r
  let rTop := r ⟨N - 1, by omega⟩
  let rBot := r ⟨0, hN⟩
  min (bMin * rGap ^ (N - 1) /
      (4 * D * (2 * rTop) ^ (N - 1) + 4 * (N : ℝ) * B * (2 * rTop) ^ (N - 2) + 1))
    (min (rGap / 4) (rBot / 4))

theorem ebmSepRadius_def (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmSepRadius D hN₂ r b =
      min (ebmMinCoupling (by omega) b * (ebmMinRateGap hN₂ r) ^ (N - 1) /
          (4 * D * (2 * r ⟨N - 1, by omega⟩) ^ (N - 1) +
            4 * (N : ℝ) * ebmMaxCoupling (by omega) b *
              (2 * r ⟨N - 1, by omega⟩) ^ (N - 2) + 1))
        (min (ebmMinRateGap hN₂ r / 4) (r ⟨0, by omega⟩ / 4)) := by rfl

/-- `ebmSepRadius D hN₂ r b` is bounded above by the rational modulus-coupling ratio. -/
theorem ebmSepRadius_le_frac (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmSepRadius D hN₂ r b ≤
      ebmMinCoupling (by omega) b * (ebmMinRateGap hN₂ r) ^ (N - 1) /
        (4 * D * (2 * r ⟨N - 1, by omega⟩) ^ (N - 1) +
          4 * (N : ℝ) * ebmMaxCoupling (by omega) b *
            (2 * r ⟨N - 1, by omega⟩) ^ (N - 2) + 1) :=
  min_le_left _ _

/-- `ebmSepRadius D hN₂ r b ≤ ebmMinRateGap hN₂ r / 4`. -/
theorem ebmSepRadius_le_div_four_gap (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmSepRadius D hN₂ r b ≤ ebmMinRateGap hN₂ r / 4 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `ebmSepRadius D hN₂ r b ≤ r_1 / 4`. -/
theorem ebmSepRadius_le_div_four_bot (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmSepRadius D hN₂ r b ≤ r ⟨0, by omega⟩ / 4 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Under $D > 0$, strictly increasing positive rates $r_i > 0$, and positive couplings $b_i > 0$,
`ebmSepRadius D hN₂ r b` is strictly positive. -/
theorem ebmSepRadius_pos {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ} (hD : 0 < D)
    (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    0 < ebmSepRadius D hN₂ r b := by
  rw [ebmSepRadius_def, lt_min_iff, lt_min_iff]
  have hb_min := ebmMinCoupling_pos (by omega) hb
  have hB := ebmMaxCoupling_pos (by omega) hb
  have hgap := ebmMinRateGap_pos hN₂ hr
  have hrN := hr_pos ⟨N - 1, by omega⟩
  have hr0 := hr_pos ⟨0, by omega⟩
  exact ⟨div_pos (mul_pos hb_min (pow_pos hgap _)) (by positivity),
    by linarith, by linarith⟩

private lemma prod_abs_add_rate_ge_of_mem_nhd {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hr : StrictMono r) (l : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (-r l - ebmSepRadius D hN₂ r b) (-r l + ebmSepRadius D hN₂ r b)) :
    (3 / 4 : ℝ) * (ebmMinRateGap hN₂ r) ^ (N - 1) ≤
      ∏ j ∈ Finset.univ.erase l, |x + r j| := by
  set μ := ebmSepRadius D hN₂ r b
  set rGap := ebmMinRateGap hN₂ r
  have hgap_pos : 0 < rGap := ebmMinRateGap_pos hN₂ hr
  have hμ_le : μ ≤ rGap / 4 := ebmSepRadius_le_div_four_gap D hN₂ r b
  rcases le_total 0 (x + r l) with hnonneg | hnonpos
  · let p : Fin N := if hl : 1 ≤ l.val then ⟨l.val - 1, by omega⟩ else ⟨1, hN₂⟩
    have hpl : p ≠ l := by
      by_cases hl : 1 ≤ l.val <;> simp [p, hl, Fin.ext_iff] <;> omega
    have hp_mem : p ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hpl, Finset.mem_univ p⟩
    have hp_ge : (3 / 4 : ℝ) * rGap ≤ |x + r p| := by
      by_cases hl : 1 ≤ l.val
      · simp only [p, hl, ↓reduceDIte]
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr
          (show (⟨l.val - 1, by omega⟩ : Fin N) ≤ l from Fin.le_def.mpr (by dsimp; omega))
        have hd : ((l.val - (l.val - 1) : ℕ) : ℝ) = 1 := by
          exact_mod_cast (show l.val - (l.val - 1) = 1 by omega)
        rw [hd, one_mul] at hstep
        linarith [hx.2, neg_le_abs (x + r ⟨l.val - 1, by omega⟩)]
      · simp only [p, hl, ↓reduceDIte]
        have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr
          (show l ≤ (⟨1, hN₂⟩ : Fin N) from Fin.le_def.mpr (by simp [hl0]))
        have hd : (((1 : ℕ) - l.val : ℕ) : ℝ) = 1 := by
          exact_mod_cast (show 1 - l.val = 1 by omega)
        rw [hd, one_mul] at hstep
        linarith [le_abs_self (x + r ⟨1, hN₂⟩)]
    have hrest : ∀ j ∈ (Finset.univ.erase l).erase p, rGap ≤ |x + r j| := fun j hj ↦ by
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      have hjl : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · have hl1 : 1 ≤ l.val := by omega
        have hjp_val : j.val ≠ l.val - 1 := fun hv ↦ hjp (by simp [p, hl1, Fin.ext_iff, hv])
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr hlt.le
        have hd : (2 : ℝ) ≤ ((l.val - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ l.val - j.val)
        have hdiff : 2 * rGap ≤ r l - r j :=
          (mul_le_mul_of_nonneg_right hd hgap_pos.le).trans hstep
        linarith [hx.2, neg_le_abs (x + r j)]
      · have hstep := mul_ebmMinRateGap_le_sub hN₂ hr hgt.le
        have hd : (1 : ℝ) ≤ ((j.val - l.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ j.val - l.val)
        have hdiff : rGap ≤ r j - r l := by
          simpa using (mul_le_mul_of_nonneg_right hd hgap_pos.le).trans hstep
        linarith [le_abs_self (x + r j)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase l) (fun j ↦ |x + r j|) hp_mem]
    have hcard : ((Finset.univ.erase l).erase p).card = N - 2 := by
      rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_fin]
      omega
    have hprod_ge : rGap ^ (N - 2) ≤ ∏ j ∈ (Finset.univ.erase l).erase p, |x + r j| := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hgap_pos.le) hrest
    calc
      (3 / 4 : ℝ) * rGap ^ (N - 1) = ((3 / 4 : ℝ) * rGap) * rGap ^ (N - 2) := by
        rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]; ring
      _ ≤ |x + r p| * ∏ j ∈ (Finset.univ.erase l).erase p, |x + r j| :=
        mul_le_mul hp_ge hprod_ge (pow_nonneg hgap_pos.le _) (abs_nonneg _)
  · let p : Fin N := if hl : l.val + 1 < N then ⟨l.val + 1, hl⟩ else ⟨l.val - 1, by omega⟩
    have hpl : p ≠ l := by
      by_cases hl : l.val + 1 < N
      · simp [p, hl, Fin.ext_iff]
      · simp [p, hl, Fin.ext_iff]; omega
    have hp_mem : p ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hpl, Finset.mem_univ p⟩
    have hp_ge : (3 / 4 : ℝ) * rGap ≤ |x + r p| := by
      by_cases hl : l.val + 1 < N
      · simp only [p, hl, ↓reduceDIte]
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr
          (show l ≤ (⟨l.val + 1, hl⟩ : Fin N) from Fin.le_def.mpr (by dsimp; omega))
        have hd : ((l.val + 1 - l.val : ℕ) : ℝ) = 1 := by simp
        rw [hd, one_mul] at hstep
        linarith [hx.1, le_abs_self (x + r ⟨l.val + 1, hl⟩)]
      · simp only [p, hl, ↓reduceDIte]
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr
          (show (⟨l.val - 1, by omega⟩ : Fin N) ≤ l from Fin.le_def.mpr (by dsimp; omega))
        have hd : ((l.val - (l.val - 1) : ℕ) : ℝ) = 1 := by
          exact_mod_cast (show l.val - (l.val - 1) = 1 by omega)
        rw [hd, one_mul] at hstep
        linarith [neg_le_abs (x + r ⟨l.val - 1, by omega⟩)]
    have hrest : ∀ j ∈ (Finset.univ.erase l).erase p, rGap ≤ |x + r j| := fun j hj ↦ by
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      have hjl : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · have hstep := mul_ebmMinRateGap_le_sub hN₂ hr hlt.le
        have hd : (1 : ℝ) ≤ ((l.val - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ l.val - j.val)
        have hdiff : rGap ≤ r l - r j := by
          simpa using (mul_le_mul_of_nonneg_right hd hgap_pos.le).trans hstep
        linarith [neg_le_abs (x + r j)]
      · have hl1 : l.val + 1 < N := by omega
        have hjp_val : j.val ≠ l.val + 1 := fun hv ↦ hjp (by simp [p, hl1, Fin.ext_iff, hv])
        have hstep := mul_ebmMinRateGap_le_sub hN₂ hr hgt.le
        have hd : (2 : ℝ) ≤ ((j.val - l.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ j.val - l.val)
        have hdiff : 2 * rGap ≤ r j - r l :=
          (mul_le_mul_of_nonneg_right hd hgap_pos.le).trans hstep
        linarith [hx.1, le_abs_self (x + r j)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase l) (fun j ↦ |x + r j|) hp_mem]
    have hcard : ((Finset.univ.erase l).erase p).card = N - 2 := by
      rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_fin]
      omega
    have hprod_ge : rGap ^ (N - 2) ≤ ∏ j ∈ (Finset.univ.erase l).erase p, |x + r j| := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hgap_pos.le) hrest
    calc
      (3 / 4 : ℝ) * rGap ^ (N - 1) = ((3 / 4 : ℝ) * rGap) * rGap ^ (N - 2) := by
        rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]; ring
      _ ≤ |x + r p| * ∏ j ∈ (Finset.univ.erase l).erase p, |x + r j| :=
        mul_le_mul hp_ge hprod_ge (pow_nonneg hgap_pos.le _) (abs_nonneg _)

/-- Uniform lower bound $|P_N(\lambda)| \ge b r^{N-1} / 2 > 0$ across the union of rate
neighborhoods $\bigcup_{j=1}^N [-r_j - \mu, -r_j + \mu]$. -/
theorem abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) {x : ℝ}
    (hx : x ∈ ⋃ j : Fin N, Set.Icc (-r j - ebmSepRadius D hN₂ r b)
      (-r j + ebmSepRadius D hN₂ r b)) :
    0 < ebmMinCoupling (by omega) b * (ebmMinRateGap hN₂ r) ^ (N - 1) / 2 ∧
      ebmMinCoupling (by omega) b * (ebmMinRateGap hN₂ r) ^ (N - 1) / 2 ≤
        |(ebmLimitPoly D r b).eval x| := by
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
  set hN : 1 ≤ N := by omega
  set μ := ebmSepRadius D hN₂ r b
  set bMin := ebmMinCoupling hN b
  set B := ebmMaxCoupling hN b
  set rGap := ebmMinRateGap hN₂ r
  set rTop := r ⟨N - 1, by omega⟩
  have hb_min := ebmMinCoupling_pos hN hb
  have hB_pos := ebmMaxCoupling_pos hN hb
  have hgap := ebmMinRateGap_pos hN₂ hr
  have hrTop_pos := hr_pos ⟨N - 1, by omega⟩
  have hpos : 0 < bMin * rGap ^ (N - 1) / 2 :=
    div_pos (mul_pos hb_min (pow_pos hgap _)) two_pos
  refine ⟨hpos, ?_⟩
  have hxl : |x + r l| ≤ μ := abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hμ_bot : μ ≤ r ⟨0, hN⟩ / 4 := ebmSepRadius_le_div_four_bot D hN₂ r b
  have hr0_le_Top : r ⟨0, hN⟩ ≤ rTop :=
    hr.monotone (show (⟨0, hN⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
  have hr_le_Top : ∀ j : Fin N, r j ≤ rTop := fun j ↦
    hr.monotone (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
  have hx_bound : ∀ j : Fin N, |x + r j| ≤ 2 * rTop := fun j ↦ by
    have hrl := hr_le_Top l
    have hrj := hr_le_Top j
    have hrl_pos := hr_pos l
    have hrj_pos := hr_pos j
    exact abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hmain : (3 / 4 : ℝ) * bMin * rGap ^ (N - 1) ≤
      |-(b l * ∏ j ∈ Finset.univ.erase l, (x + r j))| := by
    rw [abs_neg, abs_mul, abs_of_pos (hb l), Finset.abs_prod]
    calc
      (3 / 4 : ℝ) * bMin * rGap ^ (N - 1) = bMin * ((3 / 4 : ℝ) * rGap ^ (N - 1)) := by ring
      _ ≤ b l * ∏ j ∈ Finset.univ.erase l, |x + r j| :=
        mul_le_mul (ebmMinCoupling_le hN b l) (prod_abs_add_rate_ge_of_mem_nhd hN₂ hr l hl)
          (by positivity) (hb l).le
  have htermD : |D * ∏ j : Fin N, (x + r j)| ≤ μ * D * (2 * rTop) ^ (N - 1) := by
    rw [abs_mul, abs_of_pos hD, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ |x + r j|) (Finset.mem_univ l)]
    have hprod_le : (∏ j ∈ Finset.univ.erase l, |x + r j|) ≤ (2 * rTop) ^ (N - 1) := by
      have hcard : (Finset.univ.erase l : Finset (Fin N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hx_bound j
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hxl
    calc
      D * (|x + r l| * ∏ j ∈ Finset.univ.erase l, |x + r j|) =
          D * |x + r l| * ∏ j ∈ Finset.univ.erase l, |x + r j| := by ring
      _ ≤ (D * μ) * (2 * rTop) ^ (N - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxl hD.le) hprod_le
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hD.le hμ0)
      _ = μ * D * (2 * rTop) ^ (N - 1) := by ring
  have htermB : |∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j)| ≤
      μ * (N : ℝ) * B * (2 * rTop) ^ (N - 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ i ∈ Finset.univ.erase l,
        |b i * ∏ j ∈ Finset.univ.erase i, (x + r j)| ≤ B * (μ * (2 * rTop) ^ (N - 2)) :=
      fun i hi ↦ by
        have hli : l ≠ i := (Finset.mem_erase.mp hi).1.symm
        have hl_mem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
        rw [abs_mul, abs_of_pos (hb i), Finset.abs_prod,
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ |x + r j|) hl_mem]
        have hcard : ((Finset.univ.erase i).erase l).card = N - 2 := by
          rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin]
          omega
        have hprod2 : (∏ j ∈ (Finset.univ.erase i).erase l, |x + r j|) ≤ (2 * rTop) ^ (N - 2) := by
          rw [← hcard, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hx_bound j
        have hμ_nonneg : 0 ≤ μ := (abs_nonneg _).trans hxl
        exact mul_le_mul (le_ebmMaxCoupling hN b i)
          (mul_le_mul hxl hprod2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hμ_nonneg)
          (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hB_pos.le
    calc
      (∑ i ∈ Finset.univ.erase l, |b i * ∏ j ∈ Finset.univ.erase i, (x + r j)|) ≤
          ∑ _i ∈ Finset.univ.erase l, B * (μ * (2 * rTop) ^ (N - 2)) :=
        Finset.sum_le_sum heach
      _ = ((N - 1 : ℕ) : ℝ) * (B * (μ * (2 * rTop) ^ (N - 2))) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ l)]
      _ ≤ (N : ℝ) * (B * (μ * (2 * rTop) ^ (N - 2))) := by
        have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hxl
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB_pos.le
          (mul_nonneg hμ0 (pow_nonneg (by linarith) _)))
        exact_mod_cast Nat.sub_le N 1
      _ = μ * (N : ℝ) * B * (2 * rTop) ^ (N - 2) := by ring
  have hsplit : (ebmLimitPoly D r b).eval x =
      -(b l * ∏ j ∈ Finset.univ.erase l, (x + r j)) +
        (D * ∏ j : Fin N, (x + r j)) -
        ∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j) := by
    rw [eval_ebmLimitPoly, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
    ring
  have hμ_frac := ebmSepRadius_le_frac D hN₂ r b
  have hden_pos : 0 < 4 * D * (2 * rTop) ^ (N - 1) + 4 * (N : ℝ) * B * (2 * rTop) ^ (N - 2) + 1 :=
    by positivity
  have hμ_comb : μ * (4 * D * (2 * rTop) ^ (N - 1) +
      4 * (N : ℝ) * B * (2 * rTop) ^ (N - 2) + 1) ≤ bMin * rGap ^ (N - 1) :=
    (le_div_iff₀ hden_pos).mp hμ_frac
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hxl
  rw [hsplit]
  have htri1 := abs_add_le ((ebmLimitPoly D r b).eval x)
    ((∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j)) -
      D * ∏ j : Fin N, (x + r j))
  rw [hsplit] at htri1
  have hcan : -(b l * ∏ j ∈ Finset.univ.erase l, (x + r j)) + (D * ∏ j : Fin N, (x + r j)) -
      (∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j)) +
      ((∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j)) -
        D * ∏ j : Fin N, (x + r j)) =
      -(b l * ∏ j ∈ Finset.univ.erase l, (x + r j)) := by ring
  rw [hcan] at htri1
  have htri2 := abs_sub (∑ i ∈ Finset.univ.erase l, b i * ∏ j ∈ Finset.univ.erase i, (x + r j))
    (D * ∏ j : Fin N, (x + r j))
  nlinarith

/-- Lower rate-margin bound $-r_j + \mu < a_j$ for every limit root $a_j$. -/
theorem neg_rate_add_ebmSepRadius_lt_ebmLimitRoot {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) (j : Fin N) :
    -r j + ebmSepRadius D hN₂ r b < ebmLimitRoot D r b j := by
  by_contra hle
  push Not at hle
  have hgt := neg_rate_lt_ebmLimitRoot hD hr hb j
  have hmem : ebmLimitRoot D r b j ∈
      ⋃ l : Fin N, Set.Icc (-r l - ebmSepRadius D hN₂ r b) (-r l + ebmSepRadius D hN₂ r b) :=
    Set.mem_iUnion.mpr ⟨j, ⟨by linarith [ebmSepRadius_pos hN₂ hD hr hr_pos hb], hle⟩⟩
  have hge := abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd hN₂ hD hr hr_pos hb hmem
  rw [eval_ebmLimitPoly_ebmLimitRoot hD hr hb j, abs_zero] at hge
  linarith [hge.1, hge.2]

/-- Upper rate-margin bound $a_j < -r_i - \mu$ whenever $i < j$. -/
theorem ebmLimitRoot_lt_neg_rate_sub_ebmSepRadius {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) ⦃i j : Fin N⦄ (hij : i < j) :
    ebmLimitRoot D r b j < -r i - ebmSepRadius D hN₂ r b := by
  by_contra hge
  push Not at hge
  have hlt := ebmLimitRoot_lt_neg_rate hD hr hb hij
  have hmem : ebmLimitRoot D r b j ∈
      ⋃ l : Fin N, Set.Icc (-r l - ebmSepRadius D hN₂ r b) (-r l + ebmSepRadius D hN₂ r b) :=
    Set.mem_iUnion.mpr ⟨i, ⟨hge, by linarith [ebmSepRadius_pos hN₂ hD hr hr_pos hb]⟩⟩
  have hval := abs_eval_ebmLimitPoly_ge_of_mem_rate_nhd hN₂ hD hr hr_pos hb hmem
  rw [eval_ebmLimitPoly_ebmLimitRoot hD hr hb j, abs_zero] at hval
  linarith [hval.1, hval.2]

/-- Strict quantitative separation $(j - 1 - i) r + 2 \mu < a_i - a_j$ for $i < j$. -/
theorem ebmLimitRoot_sub_gt_gap_add_two_mul_ebmSepRadius {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) ⦃i j : Fin N⦄ (hij : i < j) :
    ((j.val - 1 - i.val : ℕ) : ℝ) * ebmMinRateGap hN₂ r + 2 * ebmSepRadius D hN₂ r b <
      ebmLimitRoot D r b i - ebmLimitRoot D r b j := by
  let j' : Fin N := ⟨j.val - 1, by omega⟩
  have hij' : i ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
  have hj'j : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
  have hlow := neg_rate_add_ebmSepRadius_lt_ebmLimitRoot hN₂ hD hr hr_pos hb i
  have hhigh := ebmLimitRoot_lt_neg_rate_sub_ebmSepRadius hN₂ hD hr hr_pos hb hj'j
  have hgap := mul_ebmMinRateGap_le_sub hN₂ hr hij'
  have hd : j'.val - i.val = j.val - 1 - i.val := rfl
  rw [hd] at hgap
  linarith

/-- Pairwise root separation $|a_i - a_j| \ge 2 \mu$ for all $i < j$. -/
theorem abs_ebmLimitRoot_sub_ge_two_mul_ebmSepRadius {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) ⦃i j : Fin N⦄ (hij : i < j) :
    2 * ebmSepRadius D hN₂ r b ≤ |ebmLimitRoot D r b i - ebmLimitRoot D r b j| := by
  have hstep := ebmLimitRoot_sub_gt_gap_add_two_mul_ebmSepRadius hN₂ hD hr hr_pos hb hij
  have hnonneg : 0 ≤ ((j.val - 1 - i.val : ℕ) : ℝ) * ebmMinRateGap hN₂ r :=
    mul_nonneg (Nat.cast_nonneg _) (ebmMinRateGap_pos hN₂ hr).le
  linarith [le_abs_self (ebmLimitRoot D r b i - ebmLimitRoot D r b j)]

end

end Papers.arxiv_2509_16714

end
