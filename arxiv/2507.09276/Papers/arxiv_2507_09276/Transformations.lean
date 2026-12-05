module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Certain positive $q$-series and inequalities for two-color partitions", arXiv:2507.09276 (v1),
   https://arxiv.org/abs/2507.09276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09276.Defs
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Heine Transformations and Small-$(k, m)$ Generating Series

Heine ${}_2\phi_1$ transformations for the odd-smallest-part series $C'(k, m, n)$ and
even-smallest-part series $D'(k, m, n)$, explicit generating-function evaluations and positivity for
$(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1)\}$, and reduced generating-series specializations for
$(k, m) \in \{(2, 3), (4, 1)\}$ and $D'(2, 1, n)$ from George E. Andrews and Mohamed El Bachraoui,
*"Certain positive $q$-series and inequalities for two-color partitions"* (`arXiv:2507.09276v1`),
proved under standard Lean axioms.

For positive integers $k, m$ and complex $q$ with $\lVert q \rVert < 1$, applying Heine's first
transformation
$${}_2\phi_1\left(\begin{matrix} a, b \\ c \end{matrix}; q, z\right)
  = \frac{(b, a z; q)_\infty}{(c, z; q)_\infty}
    {}_2\phi_1\left(\begin{matrix} c / b, z \\ a z \end{matrix}; q, b\right)$$
at base $q^2$ with $a = b = q$, $c = q^{2k}$, and $z = q^{2m}$ transforms the infinite-product sum
for $\sum_{n \ge 0} C'(k, m, n)\, q^n$ into a single finite-$q$-Pochhammer series splitting
according to $k \le m$ versus $m < k$, and the shift relation between $D'(k, m, n)$ and
$C'(k, m, n)$ yields the corresponding piecewise evaluation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$.

## Main declarations

* `Papers.arxiv_2507_09276.invOneSubPow`,
  `Papers.arxiv_2507_09276.one_sub_X_pow_mul_invOneSubPow`,
  `Papers.arxiv_2507_09276.invOneSubPow_mul_one_sub_X_pow`,
  `Papers.arxiv_2507_09276.coeff_invOneSubPow`,
  `Papers.arxiv_2507_09276.hasSum_coeff_invOneSubPow`,
  `Papers.arxiv_2507_09276.tsum_coeff_invOneSubPow`: formal geometric series
  $(1 - X^d)^{-1} = \sum_{r \ge 0} X^{r d}$ in `PowerSeries ℤ` and evaluation on
  $\lVert q \rVert < 1$.
* `Papers.arxiv_2507_09276.summable_transformedC_ge`,
  `Papers.arxiv_2507_09276.summable_transformedC_lt`,
  `Papers.arxiv_2507_09276.tsum_coeffC_of_ge`, `Papers.arxiv_2507_09276.tsum_coeffC_of_lt`,
  `Papers.arxiv_2507_09276.tsum_coeffC_piecewise`: Heine transformation and piecewise finite
  $q$-Pochhammer series for $\sum_{n \ge 0} C'(k, m, n)\, q^n$.
* `Papers.arxiv_2507_09276.coeffD_eq_coeffC_add_sub`,
  `Papers.arxiv_2507_09276.tsum_coeffD_eq_zpow_mul_tsum_coeffC_sub`,
  `Papers.arxiv_2507_09276.tsum_coeffD_of_ge`, `Papers.arxiv_2507_09276.tsum_coeffD_of_lt`,
  `Papers.arxiv_2507_09276.tsum_coeffD_piecewise`: shift relation and piecewise Heine
  transformation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$ on $\lVert q \rVert < 1$.
* `Papers.arxiv_2507_09276.tsum_coeffC_one_one`, `Papers.arxiv_2507_09276.coeffC_one_one`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_one_one`,
  `Papers.arxiv_2507_09276.tsum_coeffC_two_one`, `Papers.arxiv_2507_09276.coeffC_two_one`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_two_one`,
  `Papers.arxiv_2507_09276.tsum_coeffC_two_two`,
  `Papers.arxiv_2507_09276.tsum_coeffC_two_two_sub`, `Papers.arxiv_2507_09276.coeffC_two_two`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_two_two`,
  `Papers.arxiv_2507_09276.tsum_coeffC_three_one`,
  `Papers.arxiv_2507_09276.tsum_coeffC_three_one_rat`,
  `Papers.arxiv_2507_09276.coeffC_three_one`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_three_one`: closed forms and positivity for
  $(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1)\}$.
* `Papers.arxiv_2507_09276.tsum_coeffC_two_three`, `Papers.arxiv_2507_09276.seriesC_two_three`,
  `Papers.arxiv_2507_09276.tsum_coeffC_four_one`, `Papers.arxiv_2507_09276.seriesC_four_one`,
  `Papers.arxiv_2507_09276.tsum_coeffD_two_one`: reduced analytic and formal generating series for
  $(k, m) \in \{(2, 3), (4, 1)\}$ and $D'(2, 1, n)$.

## Source correspondence

Corresponds to Sections 2, 3, and 4 (and the opening reductions of Sections 5, 6, and 7) of
`GEAMELp7positivity.tex`:
* Theorem 1 (`\label{thm C'}`, lines 187--198) and its proof via `\eqref{Heine-1}` (lines
  346--381): `summable_transformedC_ge`, `summable_transformedC_lt`, `tsum_coeffC_of_ge`,
  `tsum_coeffC_of_lt`, `tsum_coeffC_piecewise`.
* Equations `\eqref{C'11}`--`\eqref{C'31}` and positivity for $(1, 1), (2, 1), (2, 2), (3, 1)$
  (lines 200--224): `tsum_coeffC_one_one`, `coeffC_one_one`, `isPositiveSeries_coeffC_one_one`,
  `tsum_coeffC_two_one`, `coeffC_two_one`, `isPositiveSeries_coeffC_two_one`,
  `tsum_coeffC_two_two`, `tsum_coeffC_two_two_sub`, `coeffC_two_two`,
  `isPositiveSeries_coeffC_two_two`, `tsum_coeffC_three_one`, `tsum_coeffC_three_one_rat`,
  `coeffC_three_one`, `isPositiveSeries_coeffC_three_one`.
* Theorem 4 (`\label{thm D'}`, lines 298--314) and its proof (lines 383--410):
  `coeffD_eq_coeffC_add_sub`, `tsum_coeffD_eq_zpow_mul_tsum_coeffC_sub`, `tsum_coeffD_of_ge`,
  `tsum_coeffD_of_lt`, `tsum_coeffD_piecewise`.
* Specializations for $(2, 3)$, $(4, 1)$, and $D'(2, 1)$ (lines 412--415, 545--548, 580--584):
  `tsum_coeffC_two_three`, `seriesC_two_three`, `tsum_coeffC_four_one`, `seriesC_four_one`,
  `tsum_coeffD_two_one`.

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_09276

/-! ### Formal geometric series `invOneSubPow` in `PowerSeries ℤ` and analytic evaluation -/

/-- The formal geometric series $\sum_{r = 0}^\infty X^{r d}$ in `PowerSeries ℤ`, representing
$(1 - X^d)^{-1}$ for $d > 0$. -/
noncomputable def invOneSubPow (d : ℕ) : PowerSeries ℤ :=
  ∑' r : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (r * d)

/-- Definitional unfolding of `invOneSubPow`. -/
theorem invOneSubPow_def (d : ℕ) :
    invOneSubPow d = ∑' r : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (r * d) :=
  rfl

private lemma hasSum_invOneSubPow_mk {d : ℕ} (hd : 0 < d) :
    HasSum (fun r : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (r * d))
      (PowerSeries.mk fun N : ℕ ↦ if d ∣ N then 1 else 0) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro N
  rw [PowerSeries.coeff_mk]
  by_cases hdvd : d ∣ N
  · rcases hdvd with ⟨s, rfl⟩
    rw [ite_eq_left ⟨s, rfl⟩]
    refine (hasSum_ite_eq s (1 : ℤ)).congr_fun fun r ↦ ?_
    rw [PowerSeries.coeff_X_pow]
    have heq : (d * s = r * d) ↔ r = s := by
      rw [mul_comm r d, mul_eq_mul_left_iff, or_iff_left hd.ne', eq_comm]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left (mul_comm d r), ite_eq_left rfl]
    · rw [ite_eq_right (mt heq.mp hrs), ite_eq_right hrs]
  · rw [ite_eq_right hdvd]
    refine hasSum_zero.congr_fun fun r ↦ ?_
    rw [PowerSeries.coeff_X_pow]
    have hne : N ≠ r * d := fun hN ↦ hdvd ⟨r, by rw [hN, mul_comm]⟩
    rw [ite_eq_right hne]

/-- For $d > 0$, the formal series $\sum_{r \ge 0} X^{r d}$ converges unconditionally to
`invOneSubPow d` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_invOneSubPow {d : ℕ} (hd : 0 < d) :
    HasSum (fun r : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (r * d)) (invOneSubPow d) := by
  have hp := hasSum_invOneSubPow_mk hd
  rw [invOneSubPow_def]
  exact hp.tsum_eq.symm ▸ hp

/-- Coefficient formula for `invOneSubPow d` ($d > 0$): $[X^N]\, \mathrm{invOneSubPow}(d)$ equals
$1$ if $d \mid N$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_invOneSubPow {d : ℕ} (hd : 0 < d) (N : ℕ) :
    PowerSeries.coeff N (invOneSubPow d) = if d ∣ N then 1 else 0 := by
  rw [(hasSum_invOneSubPow hd).unique (hasSum_invOneSubPow_mk hd), PowerSeries.coeff_mk]

/-- Left-inverse identity $(1 - X^d) \cdot \mathrm{invOneSubPow}(d) = 1$ in `PowerSeries ℤ` for
$d > 0$. -/
theorem one_sub_X_pow_mul_invOneSubPow {d : ℕ} (hd : 0 < d) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * invOneSubPow d = 1 := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_invOneSubPow hd N,
    PowerSeries.coeff_one]
  by_cases hN0 : N = 0
  · subst hN0
    simp [not_le.mpr hd]
  · rw [ite_eq_right hN0]
    by_cases hNd : d ≤ N
    · rw [ite_eq_left hNd, coeff_invOneSubPow hd (N - d)]
      have hdvd_iff : d ∣ N ↔ d ∣ N - d := by
        conv_lhs => rw [← Nat.sub_add_cancel hNd]
        exact Nat.dvd_add_self_right
      by_cases hdvd : d ∣ N
      · rw [ite_eq_left hdvd, ite_eq_left (hdvd_iff.mp hdvd), sub_self]
      · rw [ite_eq_right hdvd, ite_eq_right (mt hdvd_iff.mpr hdvd), sub_self]
    · have hndvd : ¬ d ∣ N := fun h ↦ hNd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h)
      rw [ite_eq_right hNd, ite_eq_right hndvd, sub_self]

/-- Right-inverse identity $\mathrm{invOneSubPow}(d) \cdot (1 - X^d) = 1$ in `PowerSeries ℤ` for
$d > 0$. -/
theorem invOneSubPow_mul_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    invOneSubPow d * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) = 1 := by
  rw [mul_comm, one_sub_X_pow_mul_invOneSubPow hd]

/-- Absolute summability of $\sum_{N \ge 0} ([X^N]\, \mathrm{invOneSubPow}(d))\, q^N$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for $d > 0$. -/
theorem summable_norm_coeff_invOneSubPow {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N (invOneSubPow d) : ℤ) : ℂ) * q ^ N‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [coeff_invOneSubPow hd N]
  split_ifs <;> simp

/-- Analytic evaluation of `invOneSubPow d` on $\lVert q \rVert < 1$ for $d > 0$:
$\sum_{N \ge 0} ([X^N]\, \mathrm{invOneSubPow}(d))\, q^N = (1 - q^d)^{-1}$. -/
theorem hasSum_coeff_invOneSubPow {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (invOneSubPow d) : ℤ) : ℂ) * q ^ N)
      ((1 - q ^ d)⁻¹) := by
  have hqd : ‖q ^ d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hgeom : HasSum (fun r : ℕ ↦ (q ^ d) ^ r) ((1 - q ^ d)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hqd
  have hsup : ∀ N : ℕ, N ∉ Set.range (fun r : ℕ ↦ r * d) →
      ((PowerSeries.coeff N (invOneSubPow d) : ℤ) : ℂ) * q ^ N = 0 := by
    intro N hN
    have hndvd : ¬ d ∣ N := by
      rintro ⟨r, rfl⟩
      exact hN ⟨r, mul_comm r d⟩
    rw [coeff_invOneSubPow hd N, ite_eq_right hndvd, Int.cast_zero, zero_mul]
  have hinj : Function.Injective (fun r : ℕ ↦ r * d) := fun r₁ r₂ h ↦
    Nat.eq_of_mul_eq_mul_right hd h
  rw [← hinj.hasSum_iff hsup]
  refine hgeom.congr_fun fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_invOneSubPow hd (r * d), ite_eq_left ⟨r, mul_comm r d⟩, Int.cast_one, one_mul,
    ← pow_mul, mul_comm d r]

/-- `tsum` form of `hasSum_coeff_invOneSubPow` on $\lVert q \rVert < 1$ for $d > 0$. -/
theorem tsum_coeff_invOneSubPow {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, ((PowerSeries.coeff N (invOneSubPow d) : ℤ) : ℂ) * q ^ N) = (1 - q ^ d)⁻¹ :=
  (hasSum_coeff_invOneSubPow hd hq).tsum_eq

/-! ### Nonvanishing and ratio helpers for $q$-Pochhammer symbols on `‖q‖ < 1` -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    ‖q ^ r‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hr.ne'

private lemma pow_ne_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    q ^ r ≠ 1 := by
  intro h
  have hlt := norm_pow_lt_one_of_pos hq hr
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_pow_ne_zero_of_pos {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    1 - q ^ r ≠ 0 :=
  sub_ne_zero.mpr (pow_ne_one_of_pos hq hr).symm

private lemma qPochhammer_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (ha : 0 < a) (n : ℕ) :
    TauCeti.qPochhammer (q ^ a) (q ^ b) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _
  rw [← pow_mul, ← pow_add]
  exact pow_ne_one_of_pos hq (by omega)

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    TauCeti.qPochhammerInf (q ^ a) (q ^ b) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq hb)
    (norm_pow_lt_one_of_pos hq ha)

private lemma qPochhammerInf_pow_shift {q : ℂ} (hq : ‖q‖ < 1) (a n : ℕ) :
    TauCeti.qPochhammerInf (q ^ a) (q ^ 2) =
      TauCeti.qPochhammer (q ^ a) (q ^ 2) n *
        TauCeti.qPochhammerInf (q ^ (a + 2 * n)) (q ^ 2) := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_pow_lt_one_of_pos hq two_pos) (q ^ a) n,
    ← pow_mul, ← pow_add]

/-! ### Theorem 1: Heine transformation for $\sum_{n \ge 0} C'(k, m, n)\, q^n$ -/

private lemma norm_qPochhammer_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a M : ℕ) :
    ‖TauCeti.qPochhammer (q ^ a) (q ^ 2) M‖ ≤ 2 ^ M := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hle : ‖q ^ a * (q ^ 2) ^ M‖ ≤ 1 := by
      rw [← pow_mul, ← pow_add, norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    have hfac : ‖1 - q ^ a * (q ^ 2) ^ M‖ ≤ 2 := by
      calc ‖1 - q ^ a * (q ^ 2) ^ M‖
          ≤ ‖(1 : ℂ)‖ + ‖q ^ a * (q ^ 2) ^ M‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have h2M : (0 : ℝ) ≤ 2 ^ M := by positivity
    exact mul_le_mul ih hfac (norm_nonneg _) h2M

private lemma norm_one_le_qPochhammer_pow_of_large {q : ℂ} (hq : ‖q‖ < 1) (c M : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 / 2 : ℝ) ^ M ≤ ‖TauCeti.qPochhammer (q ^ (2 * n + c)) (q ^ 2) M‖ := by
  have htend : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (2 * n + c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (‖q‖ ^ 2) ^ n * ‖q‖ ^ c) atTop (𝓝 (0 * ‖q‖ ^ c)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg q) 2)
        (pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)).mul tendsto_const_nhds
    simpa only [zero_mul, ← pow_mul, ← pow_add] using h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (1 / 2) (by norm_num))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hlt : ‖q‖ ^ (2 * n + c) < 1 / 2 := hN₀ n hn
  rw [TauCeti.qPochhammer_def, norm_prod]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hj : ‖q ^ (2 * n + c) * (q ^ 2) ^ M‖ ≤ 1 / 2 := by
      rw [← pow_mul, ← pow_add, norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans hlt.le
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * n + c) * (q ^ 2) ^ M)
    rw [norm_one] at htri
    have hfac : (1 / 2 : ℝ) ≤ ‖1 - q ^ (2 * n + c) * (q ^ 2) ^ M‖ := by linarith
    exact mul_le_mul ih hfac (by norm_num) (le_trans (by positivity) ih)

/-- Summability of the Heine-transformed series for $C'(k, m, n)$ in the regime $k \le m$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ (with $k > 0$). -/
theorem summable_transformedC_ge {k m : ℕ} (hk : 0 < k) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
      q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) /
        TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1)) := by
  obtain ⟨N₀, hN₀⟩ := norm_one_le_qPochhammer_pow_of_large hq (2 * k - 1) (m - k + 1)
  let C : ℝ := 2 ^ (m - 1) / (1 / 2 : ℝ) ^ (m - k + 1)
  have hgeom : Summable fun n : ℕ ↦ C * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have h2k : 2 * n + 2 * k - 1 = 2 * n + (2 * k - 1) := by omega
  rw [h2k, norm_div, norm_mul, norm_pow]
  have hnum := norm_qPochhammer_pow_le hq (2 * n + 2) (m - 1)
  have hden := hN₀ n hn
  have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m - k + 1) := by positivity
  calc ‖q‖ ^ n * ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1)‖ /
          ‖TauCeti.qPochhammer (q ^ (2 * n + (2 * k - 1))) (q ^ 2) (m - k + 1)‖
      ≤ ‖q‖ ^ n * 2 ^ (m - 1) / (1 / 2 : ℝ) ^ (m - k + 1) := by
        calc ‖q‖ ^ n * ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1)‖ /
                ‖TauCeti.qPochhammer (q ^ (2 * n + (2 * k - 1))) (q ^ 2) (m - k + 1)‖
            ≤ ‖q‖ ^ n * 2 ^ (m - 1) /
                ‖TauCeti.qPochhammer (q ^ (2 * n + (2 * k - 1))) (q ^ 2) (m - k + 1)‖ := by
              gcongr
          _ ≤ ‖q‖ ^ n * 2 ^ (m - 1) / (1 / 2 : ℝ) ^ (m - k + 1) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = C * ‖q‖ ^ n := by dsimp only [C]; ring

/-- Summability of the Heine-transformed series for $C'(k, m, n)$ in the regime $m < k$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_transformedC_lt (k m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
      q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) *
        TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1)) := by
  let C : ℝ := 2 ^ (m - 1) * 2 ^ (k - m - 1)
  have hgeom : Summable fun n : ℕ ↦ C * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  refine hgeom.of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_pow_le hq (2 * n + 2) (m - 1)
  have h2 := norm_qPochhammer_pow_le hq (2 * n + 2 * m + 1) (k - m - 1)
  calc ‖q‖ ^ n * ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1)‖ *
          ‖TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1)‖
      ≤ ‖q‖ ^ n * 2 ^ (m - 1) * 2 ^ (k - m - 1) := by
        have hstep1 :
            ‖q‖ ^ n * ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1)‖ ≤
              ‖q‖ ^ n * 2 ^ (m - 1) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg q) n)
        exact mul_le_mul hstep1 h2 (norm_nonneg _) (by positivity)
    _ = C * ‖q‖ ^ n := by dsimp only [C]; ring

/-- Piecewise Heine transformation for $\sum_{n \ge 0} C'(k, m, n)\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for positive integers $k, m$. -/
theorem tsum_coeffC_piecewise {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) =
      if k ≤ m then
        q ^ m / TauCeti.qPochhammer q (q ^ 2) (k - 1) *
          ∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) /
            TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1)
      else
        q ^ m / TauCeti.qPochhammer q (q ^ 2) (k - 1) *
          ∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) *
            TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1) := by
  rw [tsum_coeffC_eq k hm hq]
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs : (∑' n : ℕ, (0 : ℂ) ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf ((0 : ℂ) ^ (2 * n + 2)) ((0 : ℂ) ^ 2) *
          TauCeti.qPochhammerInf ((0 : ℂ) ^ (2 * n + 2 * k)) ((0 : ℂ) ^ 2) /
          TauCeti.qPochhammerInf ((0 : ℂ) ^ (2 * n + 1)) ((0 : ℂ) ^ 2) ^ 2)) = 0 := by
      convert tsum_zero with n
      have hpos : m * (2 * n + 1) ≠ 0 := Nat.mul_ne_zero hm.ne' (Nat.succ_ne_zero _)
      rw [zero_pow hpos, zero_mul]
    rw [hlhs, zero_pow hm.ne', zero_div]
    split_ifs <;> rw [zero_mul]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
    have hz : ‖q ^ (2 * m)‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
    have hc_ne : ∀ j : ℕ, q ^ (2 * k) * (q ^ 2) ^ j ≠ 1 := fun j ↦ by
      rw [← pow_mul, ← pow_add]
      exact pow_ne_one_of_pos hq (by omega)
    have haz_ne : ∀ j : ℕ, q * q ^ (2 * m) * (q ^ 2) ^ j ≠ 1 := fun j ↦ by
      rw [← pow_succ', ← pow_mul, ← pow_add]
      exact pow_ne_one_of_pos hq (by omega)
    have hinf_q : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 := by
      simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq one_pos two_pos
    have hinf_2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq two_pos two_pos
    have hinf_2k : TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq (by omega) two_pos
    have hinf_2m : TauCeti.qPochhammerInf (q ^ (2 * m)) (q ^ 2) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq (by omega) two_pos
    have hinf_2m1 : TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq (by omega) two_pos
    have hstep1 :
        (∑' n : ℕ, q ^ (m * (2 * n + 1)) *
          (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)) =
        q ^ m * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
          QCalculus.phi21 q q (q ^ (2 * k)) (q ^ 2) (q ^ (2 * m)) := by
      rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hs2 := qPochhammerInf_pow_shift hq 2 n
      have hs2k := qPochhammerInf_pow_shift hq (2 * k) n
      have hs1 := qPochhammerInf_pow_shift hq 1 n
      rw [pow_one] at hs1
      rw [show 2 + 2 * n = 2 * n + 2 by omega] at hs2
      rw [show 2 * k + 2 * n = 2 * n + 2 * k by omega] at hs2k
      rw [show 1 + 2 * n = 2 * n + 1 by omega] at hs1
      have hp2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq two_pos n
      have hp2k_ne : TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq (by omega) n
      have hp1_ne : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
        simpa only [pow_one] using qPochhammer_pow_ne_zero hq one_pos n
      have hinf2n1_ne : TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      have hexp : q ^ (m * (2 * n + 1)) = q ^ m * (q ^ (2 * m)) ^ n := by
        rw [← pow_mul, ← pow_add, show m + 2 * m * n = m * (2 * n + 1) by ring]
      rw [hexp, hs2, hs2k, hs1]
      field_simp [hp2_ne, hp2k_ne, hp1_ne, hinf2n1_ne]
    have hheine := QCalculus.heine_first_transform q hq2 hz hq hq0 hc_ne haz_ne
    have hcb : q ^ (2 * k) / q = q ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hq0]
    have haz_eq : q * q ^ (2 * m) = q ^ (2 * m + 1) := by rw [← pow_succ']
    rw [hcb, haz_eq] at hheine
    have hstep2 :
        q ^ m * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
          QCalculus.phi21 q q (q ^ (2 * k)) (q ^ 2) (q ^ (2 * m)) =
        q ^ m * (TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2)) *
          ∑' n : ℕ, q ^ n *
            (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m + 1)) (q ^ 2) /
              (TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k - 1)) (q ^ 2) *
                TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m)) (q ^ 2))) := by
      rw [hheine]
      have hpre :
          q ^ m * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
            ((TauCeti.qPochhammerInf q (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2)) /
              (TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) *
                TauCeti.qPochhammerInf (q ^ (2 * m)) (q ^ 2)) *
              QCalculus.phi21 (q ^ (2 * k - 1)) (q ^ (2 * m)) (q ^ (2 * m + 1)) (q ^ 2) q) =
          q ^ m * (TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2)) *
            ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) /
              (TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) *
                TauCeti.qPochhammerInf (q ^ (2 * m)) (q ^ 2))) *
              QCalculus.phi21 (q ^ (2 * k - 1)) (q ^ (2 * m)) (q ^ (2 * m + 1)) (q ^ 2) q) := by
        have hinf_2k1 : TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) ≠ 0 :=
          qPochhammerInf_pow_ne_zero hq (by omega) two_pos
        field_simp [hinf_q, hinf_2k, hinf_2m, hinf_2k1]
      rw [hpre]
      congr 1
      rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hs2 := qPochhammerInf_pow_shift hq 2 n
      have hs2m1 := qPochhammerInf_pow_shift hq (2 * m + 1) n
      have hs2k1 := qPochhammerInf_pow_shift hq (2 * k - 1) n
      have hs2m := qPochhammerInf_pow_shift hq (2 * m) n
      rw [show 2 + 2 * n = 2 * n + 2 by omega] at hs2
      rw [show 2 * m + 1 + 2 * n = 2 * n + 2 * m + 1 by omega] at hs2m1
      rw [show 2 * k - 1 + 2 * n = 2 * n + 2 * k - 1 by omega] at hs2k1
      rw [show 2 * m + 2 * n = 2 * n + 2 * m by omega] at hs2m
      have hp2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq two_pos n
      have hp2m1_ne : TauCeti.qPochhammer (q ^ (2 * m + 1)) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq (by omega) n
      have hp2k1_ne : TauCeti.qPochhammer (q ^ (2 * k - 1)) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq (by omega) n
      have hp2m_ne : TauCeti.qPochhammer (q ^ (2 * m)) (q ^ 2) n ≠ 0 :=
        qPochhammer_pow_ne_zero hq (by omega) n
      have hi2k1_ne : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k - 1)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      have hi2m_ne : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      rw [hs2, hs2m1, hs2k1, hs2m]
      field_simp [hp2_ne, hp2m1_ne, hp2k1_ne, hp2m_ne, hi2k1_ne, hi2m_ne]
    have houter :
        TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) =
        1 / TauCeti.qPochhammer q (q ^ 2) (k - 1) := by
      have hs := qPochhammerInf_pow_shift hq 1 (k - 1)
      rw [pow_one, show 1 + 2 * (k - 1) = 2 * k - 1 by omega] at hs
      have hp_ne : TauCeti.qPochhammer q (q ^ 2) (k - 1) ≠ 0 := by
        simpa only [pow_one] using qPochhammer_pow_ne_zero hq one_pos (k - 1)
      have hi_ne : TauCeti.qPochhammerInf (q ^ (2 * k - 1)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      rw [hs]
      field_simp [hp_ne, hi_ne]
    rw [hstep1, hstep2, houter, mul_one_div]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hs_even := qPochhammerInf_pow_shift hq (2 * n + 2) (m - 1)
      rw [show 2 * n + 2 + 2 * (m - 1) = 2 * n + 2 * m by omega] at hs_even
      have hs_odd := qPochhammerInf_pow_shift hq (2 * n + 2 * k - 1) (m - k + 1)
      rw [show 2 * n + 2 * k - 1 + 2 * (m - k + 1) = 2 * n + 2 * m + 1 by omega] at hs_odd
      have hi_even : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      have hi_odd : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m + 1)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      have hp_odd : TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1) ≠ 0 :=
        qPochhammer_pow_ne_zero hq (by omega) (m - k + 1)
      rw [hs_even, hs_odd]
      field_simp [hi_even, hi_odd, hp_odd]
    · rw [ite_eq_right hkm]
      have hmk : m < k := Nat.lt_of_not_ge hkm
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hs_even := qPochhammerInf_pow_shift hq (2 * n + 2) (m - 1)
      rw [show 2 * n + 2 + 2 * (m - 1) = 2 * n + 2 * m by omega] at hs_even
      have hs_odd := qPochhammerInf_pow_shift hq (2 * n + 2 * m + 1) (k - m - 1)
      rw [show 2 * n + 2 * m + 1 + 2 * (k - m - 1) = 2 * n + 2 * k - 1 by omega] at hs_odd
      have hi_even : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * m)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      have hi_odd : TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k - 1)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq (by omega) two_pos
      rw [hs_even, hs_odd]
      field_simp [hi_even, hi_odd]

/-- Heine transformation for $\sum_{n \ge 0} C'(k, m, n)\, q^n$ in the regime $0 < k \le m$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem tsum_coeffC_of_ge {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) =
      q ^ m / TauCeti.qPochhammer q (q ^ 2) (k - 1) *
        ∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) /
          TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1) := by
  rw [tsum_coeffC_piecewise hk (lt_of_lt_of_le hk hkm) hq, ite_eq_left hkm]

/-- Heine transformation for $\sum_{n \ge 0} C'(k, m, n)\, q^n$ in the regime $0 < m < k$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem tsum_coeffC_of_lt {k m : ℕ} (hm : 0 < m) (hmk : m < k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) =
      q ^ m / TauCeti.qPochhammer q (q ^ 2) (k - 1) *
        ∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) *
          TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1) := by
  rw [tsum_coeffC_piecewise (lt_trans hm hmk) hm hq, ite_eq_right (not_le.mpr hmk)]

/-! ### Theorem 4: Shift relation and Heine transformation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$ -/

/-- Exact coefficient shift identity relating $D'(k, m, n)$ and $C'(k, m, n + m)$ for $m > 0$. -/
theorem coeffD_eq_coeffC_add_sub {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    coeffD k m n = coeffC k m (n + m) - PowerSeries.coeff (n + m) (seriesCTerm k m 0) := by
  have h := congrArg (PowerSeries.coeff (n + m)) (X_pow_mul_seriesD_add_zero hm k)
  rw [map_add, PowerSeries.coeff_X_pow_mul, ← coeffD_def, ← coeffC_def] at h
  linarith

/-- Analytic shift identity relating $\sum_{n \ge 0} D'(k, m, n)\, q^n$ and
$\sum_{n \ge 0} C'(k, m, n)\, q^n$ for $m > 0$, $\lVert q \rVert < 1$, and $q \ne 0$:
$\sum_{n \ge 0} D'(k, m, n)\, q^n = q^{-m} \sum_{n \ge 0} C'(k, m, n)\, q^n -
\frac{(q^2, q^{2k}; q^2)_\infty}{(q; q^2)_\infty^2}$. -/
theorem tsum_coeffD_eq_zpow_mul_tsum_coeffC_sub (k : ℕ) {m : ℕ} (hm : 0 < m)
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) =
      q ^ (-(m : ℤ)) * (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) -
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq0
  have hD_mul : HasSum (fun n : ℕ ↦ q ^ m *
      (q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)))
      (q ^ m * ∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) := by
    simpa only [← tsum_coeffD_eq k hm hq] using
      (summable_seriesD_rhs k hm hq).hasSum.mul_left (q ^ m)
  let f : ℕ → ℂ := fun n ↦ q ^ (m * (2 * n + 1)) *
    (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)
  have hf_succ : ∀ n : ℕ, f (n + 1) = q ^ m *
      (q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)) := fun n ↦ by
    dsimp only [f]
    rw [← mul_assoc, ← pow_add,
      show m + m * (2 * n + 2) = m * (2 * (n + 1) + 1) by ring,
      show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
      show 2 * (n + 1) + 2 * k = 2 * n + 2 + 2 * k by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  have hf0 : f 0 = q ^ m *
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
    dsimp only [f]
    simp only [mul_zero, zero_add, mul_one, pow_one]
  have hsum_f : HasSum f (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) := by
    rw [tsum_coeffC_eq k hm hq]
    exact (summable_seriesC_rhs k hm hq).hasSum
  have hsum_shift : HasSum (fun n : ℕ ↦ f (n + 1))
      (q ^ m * ∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) :=
    hD_mul.congr_fun fun n ↦ hf_succ n
  have hsum_f' : HasSum f
      (f 0 + q ^ m * ∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) :=
    HasSum.zero_add (f := f) hsum_shift
  have hrel := hsum_f'.unique hsum_f
  rw [hf0] at hrel
  rw [zpow_neg, zpow_natCast]
  apply mul_left_cancel₀ hqm_ne
  calc q ^ m * ∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n
      = (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) -
          q ^ m * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by linear_combination hrel
    _ = q ^ m * ((q ^ m)⁻¹ * (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) -
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hqm_ne, one_mul]

/-- Piecewise Heine transformation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for positive integers $k, m$. -/
theorem tsum_coeffD_piecewise {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) =
      if k ≤ m then
        (1 / TauCeti.qPochhammer q (q ^ 2) (k - 1)) *
          (∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) /
            TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1)) -
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2
      else
        (1 / TauCeti.qPochhammer q (q ^ 2) (k - 1)) *
          (∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) *
            TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1)) -
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs : (∑' n : ℕ, (coeffD k m n : ℂ) * (0 : ℂ) ^ n) = 0 := by
      rw [tsum_eq_single 0]
      · rw [pow_zero, mul_one, coeffD_of_lt hm (by omega), Int.cast_zero]
      · intro n hn
        rw [zero_pow hn, mul_zero]
    have hp0 : TauCeti.qPochhammer (0 : ℂ) ((0 : ℂ) ^ 2) (k - 1) = 1 := by simp
    have hinf0 : TauCeti.qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) *
        TauCeti.qPochhammerInf ((0 : ℂ) ^ (2 * k)) ((0 : ℂ) ^ 2) /
        TauCeti.qPochhammerInf (0 : ℂ) ((0 : ℂ) ^ 2) ^ 2 = 1 := by
      rw [zero_pow two_ne_zero, zero_pow (by omega : 2 * k ≠ 0)]
      simp
    rw [hlhs, hp0, hinf0, div_one, one_mul, one_mul]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm]
      have hts : (∑' n : ℕ, (0 : ℂ) ^ n *
          TauCeti.qPochhammer ((0 : ℂ) ^ (2 * n + 2)) ((0 : ℂ) ^ 2) (m - 1) /
          TauCeti.qPochhammer ((0 : ℂ) ^ (2 * n + 2 * k - 1)) ((0 : ℂ) ^ 2) (m - k + 1)) = 1 := by
        rw [tsum_eq_single 0]
        · rw [pow_zero, one_mul, mul_zero, zero_add, zero_add, zero_pow two_ne_zero,
            zero_pow (by omega : 2 * k - 1 ≠ 0)]
          simp
        · intro n hn
          rw [zero_pow hn, zero_mul, zero_div]
      rw [hts, sub_self]
    · rw [ite_eq_right hkm]
      have hts : (∑' n : ℕ, (0 : ℂ) ^ n *
          TauCeti.qPochhammer ((0 : ℂ) ^ (2 * n + 2)) ((0 : ℂ) ^ 2) (m - 1) *
          TauCeti.qPochhammer ((0 : ℂ) ^ (2 * n + 2 * m + 1)) ((0 : ℂ) ^ 2) (k - m - 1)) = 1 := by
        rw [tsum_eq_single 0]
        · rw [pow_zero, one_mul, mul_zero, zero_add, zero_add, zero_pow two_ne_zero,
            zero_pow (by omega : 2 * m + 1 ≠ 0)]
          simp
        · intro n hn
          rw [zero_pow hn, zero_mul, zero_mul]
      rw [hts, sub_self]
  · have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq0
    rw [tsum_coeffD_eq_zpow_mul_tsum_coeffC_sub k hm hq hq0, tsum_coeffC_piecewise hk hm hq,
      zpow_neg, zpow_natCast]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm, ite_eq_left hkm]
      congr 1
      rw [← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hqm_ne]
    · rw [ite_eq_right hkm, ite_eq_right hkm]
      congr 1
      rw [← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hqm_ne]

/-- Heine transformation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$ in the regime $0 < k \le m$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem tsum_coeffD_of_ge {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) =
      (1 / TauCeti.qPochhammer q (q ^ 2) (k - 1)) *
        (∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) /
          TauCeti.qPochhammer (q ^ (2 * n + 2 * k - 1)) (q ^ 2) (m - k + 1)) -
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  rw [tsum_coeffD_piecewise hk (lt_of_lt_of_le hk hkm) hq, ite_eq_left hkm]

/-- Heine transformation for $\sum_{n \ge 0} D'(k, m, n)\, q^n$ in the regime $0 < m < k$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem tsum_coeffD_of_lt {k m : ℕ} (hm : 0 < m) (hmk : m < k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) =
      (1 / TauCeti.qPochhammer q (q ^ 2) (k - 1)) *
        (∑' n : ℕ, q ^ n * TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) (m - 1) *
          TauCeti.qPochhammer (q ^ (2 * n + 2 * m + 1)) (q ^ 2) (k - m - 1)) -
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  rw [tsum_coeffD_piecewise (lt_trans hm hmk) hm hq, ite_eq_right (not_le.mpr hmk)]

/-! ### Formal-analytic bridge helpers for `PowerSeries ℤ` evaluations -/

private lemma summable_norm_coeff_X_pow (m : ℕ) (q : ℂ) :
    Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) : ℂ) * q ^ N‖ := by
  refine summable_of_ne_finset_zero (s := {m}) fun N hN ↦ ?_
  rw [Finset.mem_singleton] at hN
  rw [PowerSeries.coeff_X_pow, ite_eq_right hN, Int.cast_zero, zero_mul, norm_zero]

private lemma hasSum_coeff_X_pow (m : ℕ) (q : ℂ) :
    HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) : ℂ) * q ^ N)
      (q ^ m) := by
  refine (hasSum_ite_eq m (q ^ m)).congr_fun fun N ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

private lemma summable_norm_coeff_one_sub_X_pow_local (m : ℕ) (q : ℂ) :
    Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) :
          ℂ) * q ^ N‖ := by
  refine summable_of_ne_finset_zero (s := {0, m}) fun N hN ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hN
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ite_eq_right hN.1,
    ite_eq_right hN.2, sub_zero, Int.cast_zero, zero_mul, norm_zero]

private lemma hasSum_coeff_one_sub_X_pow_local (m : ℕ) (q : ℂ) :
    HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) :
            ℂ) * q ^ N)
      (1 - q ^ m) := by
  have h1 := hasSum_coeff_X_pow 0 q
  simp only [pow_zero] at h1
  have hm := hasSum_coeff_X_pow m q
  refine (h1.sub hm).congr_fun fun N ↦ ?_
  rw [map_sub, Int.cast_sub, sub_mul]

private lemma seriesC_eq_of_hasSum_tsum {k m : ℕ} (hm : 0 < m) {F : PowerSeries ℤ}
    (hFn : ∀ {q : ℂ}, ‖q‖ < 1 →
      Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N‖)
    (hFh : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N)
        (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n)) :
    seriesC k m = F := by
  have heq : coeffC k m = fun N ↦ PowerSeries.coeff N F :=
    intCast_eq_of_tsum_pow_eq_on_unitBall
      (fun hq ↦ (summable_norm_coeffC k hm hq).of_norm)
      (fun hq ↦ (hFn hq).of_norm)
      (fun hq ↦ (hFh hq).tsum_eq.symm)
  ext N
  exact congrFun heq N

/-! ### Specializations and positivity for `(1, 1)`, `(2, 1)`, `(2, 2)`, and `(3, 1)` -/

private lemma abs_coeff_one_sub_X_pow_le (m j : ℕ) :
    |PowerSeries.coeff j ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ m)| ≤ 1 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hm0 : 0 = m <;> simp [hm0]
  · rw [ite_eq_right hj0, zero_sub, abs_neg]
    split_ifs <;> simp

private lemma abs_coeff_invOneSubPow_le {d : ℕ} (hd : 0 < d) (j : ℕ) :
    |PowerSeries.coeff j (invOneSubPow d)| ≤ 1 := by
  rw [coeff_invOneSubPow hd j]
  split_ifs <;> simp

private lemma abs_coeff_mul_le_sum {F G : PowerSeries ℤ} {a b : ℕ → ℤ}
    (hF : ∀ j : ℕ, |PowerSeries.coeff j F| ≤ a j)
    (hG : ∀ j : ℕ, |PowerSeries.coeff j G| ≤ b j) (j : ℕ) :
    |PowerSeries.coeff j (F * G)| ≤ ∑ uv ∈ Finset.antidiagonal j, a uv.1 * b uv.2 := by
  rw [PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hF uv.1) (hG uv.2) (abs_nonneg _) ((abs_nonneg _).trans (hF uv.1))

private lemma abs_coeff_mul_const_le {F G : PowerSeries ℤ} {A B : ℤ}
    (hF : ∀ j : ℕ, |PowerSeries.coeff j F| ≤ A)
    (hG : ∀ j : ℕ, |PowerSeries.coeff j G| ≤ B) (j : ℕ) :
    |PowerSeries.coeff j (F * G)| ≤ (j + 1 : ℤ) * (A * B) := by
  calc |PowerSeries.coeff j (F * G)|
      ≤ ∑ _uv ∈ Finset.antidiagonal j, A * B := abs_coeff_mul_le_sum hF hG j
    _ = (j + 1 : ℤ) * (A * B) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

private lemma abs_coeff_two_factors_three_invs_le {a b d₁ d₂ d₃ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (j : ℕ) :
    |PowerSeries.coeff j
        (((1 - (PowerSeries.X : PowerSeries ℤ) ^ a) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ b)) *
          (invOneSubPow d₁ * invOneSubPow d₂ * invOneSubPow d₃))| ≤
      (j + 1 : ℤ) ^ 4 := by
  set P₁ := (1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ a
  set P₂ := (1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ b
  set Q₁ := invOneSubPow d₁
  set Q₂ := invOneSubPow d₂
  set Q₃ := invOneSubPow d₃
  have hP12 : ∀ r : ℕ, |PowerSeries.coeff r (P₁ * P₂)| ≤ (r + 1 : ℤ) := fun r ↦ by
    simpa using abs_coeff_mul_const_le (abs_coeff_one_sub_X_pow_le a)
      (abs_coeff_one_sub_X_pow_le b) r
  have hQ12 : ∀ r : ℕ, |PowerSeries.coeff r (Q₁ * Q₂)| ≤ (r + 1 : ℤ) := fun r ↦ by
    simpa using abs_coeff_mul_const_le (abs_coeff_invOneSubPow_le hd₁)
      (abs_coeff_invOneSubPow_le hd₂) r
  have hQ123 : ∀ r : ℕ, |PowerSeries.coeff r (Q₁ * Q₂ * Q₃)| ≤ (r + 1 : ℤ) ^ 2 := fun r ↦ by
    refine (abs_coeff_mul_le_sum hQ12 (abs_coeff_invOneSubPow_le hd₃) r).trans ?_
    calc ∑ uv ∈ Finset.antidiagonal r, (uv.1 + 1 : ℤ) * 1
        ≤ ∑ _uv ∈ Finset.antidiagonal r, (r + 1 : ℤ) := by
          refine Finset.sum_le_sum fun uv huv ↦ ?_
          have := Finset.mem_antidiagonal.mp huv
          omega
      _ = (r + 1 : ℤ) ^ 2 := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one, sq]
  refine (abs_coeff_mul_le_sum hP12 hQ123 j).trans ?_
  calc ∑ uv ∈ Finset.antidiagonal j, (uv.1 + 1 : ℤ) * (uv.2 + 1 : ℤ) ^ 2
      ≤ ∑ _uv ∈ Finset.antidiagonal j, (j + 1 : ℤ) * (j + 1 : ℤ) ^ 2 := by
        refine Finset.sum_le_sum fun uv huv ↦ ?_
        have hm := Finset.mem_antidiagonal.mp huv
        have h1 : (uv.1 + 1 : ℤ) ≤ (j + 1 : ℤ) := by omega
        have h2 : (uv.2 + 1 : ℤ) ^ 2 ≤ (j + 1 : ℤ) ^ 2 :=
          pow_le_pow_left₀ (by omega) (by omega) 2
        exact mul_le_mul h1 h2 (by positivity) (by omega)
    _ = (j + 1 : ℤ) ^ 4 := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring

private lemma hasSum_two_factors_three_invs {a b d₁ d₂ d₃ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d : ℕ ↦
      ((PowerSeries.coeff d
          ((PowerSeries.X : PowerSeries ℤ) ^ s *
            (((1 - (PowerSeries.X : PowerSeries ℤ) ^ a) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ b)) *
              (invOneSubPow d₁ * invOneSubPow d₂ * invOneSubPow d₃))) : ℤ) : ℂ) * q ^ d)
      (q ^ s * ((1 - q ^ a) * (1 - q ^ b) *
        ((1 - q ^ d₁)⁻¹ * (1 - q ^ d₂)⁻¹ * (1 - q ^ d₃)⁻¹))) := by
  have hP1n := summable_norm_coeff_one_sub_X_pow_local a q
  have hP1h := hasSum_coeff_one_sub_X_pow_local a q
  have hP2n := summable_norm_coeff_one_sub_X_pow_local b q
  have hP2h := hasSum_coeff_one_sub_X_pow_local b q
  have hQ1n := summable_norm_coeff_invOneSubPow hd₁ hq
  have hQ1h := hasSum_coeff_invOneSubPow hd₁ hq
  have hQ2n := summable_norm_coeff_invOneSubPow hd₂ hq
  have hQ2h := hasSum_coeff_invOneSubPow hd₂ hq
  have hQ3n := summable_norm_coeff_invOneSubPow hd₃ hq
  have hQ3h := hasSum_coeff_invOneSubPow hd₃ hq
  have hPn := summable_norm_coeff_mul hP1n hP2n
  have hPh := hasSum_coeff_mul hP1h hP2h hP1n hP2n
  have hQ12n := summable_norm_coeff_mul hQ1n hQ2n
  have hQ12h := hasSum_coeff_mul hQ1h hQ2h hQ1n hQ2n
  have hQn := summable_norm_coeff_mul hQ12n hQ3n
  have hQh := hasSum_coeff_mul hQ12h hQ3h hQ12n hQ3n
  exact hasSum_coeff_mul (hasSum_coeff_X_pow s q) (hasSum_coeff_mul hPh hQh hPn hQn)
    (summable_norm_coeff_X_pow s q) (summable_norm_coeff_mul hPn hQn)

private lemma seriesC_eq_of_shifted_formal_sum {k m : ℕ} (hm : 0 < m)
    {s : ℕ → ℕ} (hs : ∀ n : ℕ, n + 1 ≤ s n) {core : ℕ → PowerSeries ℤ}
    (hcore_bound : ∀ n j : ℕ, |PowerSeries.coeff j (core n)| ≤ (j + 1 : ℤ) ^ 4)
    {rhs : ℂ → ℕ → ℂ}
    (hcore_eval : ∀ {q : ℂ}, ‖q‖ < 1 → ∀ n : ℕ,
      HasSum (fun d : ℕ ↦
        ((PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n) : ℤ) : ℂ) * q ^ d)
        (rhs q n))
    (htsum_eq : ∀ {q : ℂ}, ‖q‖ < 1 →
      (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) = ∑' n : ℕ, rhs q n) :
    (HasSum (fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n) (seriesC k m)) ∧
      seriesC k m = ∑' n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n := by
  let term : ℕ → PowerSeries ℤ := fun n ↦ (PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n
  let F : PowerSeries ℤ := PowerSeries.mk fun d ↦
    ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (term n)
  have hF_hasSum : HasSum term F := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [PowerSeries.coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    have hge : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
    have hlt : d < s n := by have := hs n; omega
    dsimp only [term]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]
  suffices hF : seriesC k m = F by
    rw [hF]
    exact ⟨hF_hasSum, hF_hasSum.tsum_eq.symm⟩
  have hfubini : ∀ {q : ℂ}, ‖q‖ < 1 →
      (Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d F : ℤ) : ℂ) * q ^ d‖) ∧
        HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d F : ℤ) : ℂ) * q ^ d)
          (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) := fun {q} hq ↦ by
    have hq_norm : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
    have hmaj : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ 4) * ‖q‖ ^ j := by
      have h0 := summable_geometric_of_lt_one (norm_nonneg q) hq
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm
      have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hq_norm
      have h4 := summable_pow_mul_geometric_of_norm_lt_one 4 hq_norm
      refine ((((h4.add (h3.mul_left 4)).add (h2.mul_left 6)).add (h1.mul_left 4)).add h0).congr
        fun j ↦ by ring
    let Mq : ℝ := ∑' j : ℕ, ((j + 1 : ℝ) ^ 4) * ‖q‖ ^ j
    have hMq_nn : 0 ≤ Mq := tsum_nonneg fun j ↦ by positivity
    let H : ℕ → ℕ → ℂ := fun n d ↦ ((PowerSeries.coeff d (term n) : ℤ) : ℂ) * q ^ d
    have hrow_norm : ∀ n : ℕ, (Summable fun d : ℕ ↦ ‖H n d‖) ∧
        (∑' d : ℕ, ‖H n d‖) ≤ ‖q‖ ^ (s n) * Mq := fun n ↦ by
      have hcore_le : ∀ j : ℕ,
          ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖ ≤
            ((j + 1 : ℝ) ^ 4) * ‖q‖ ^ j := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs]
        have hbR : ((|PowerSeries.coeff j (core n)| : ℤ) : ℝ) ≤ (j + 1 : ℝ) ^ 4 := by
          exact_mod_cast hcore_bound n j
        exact mul_le_mul_of_nonneg_right hbR (pow_nonneg (norm_nonneg q) j)
      have hcore_sum : Summable fun j : ℕ ↦
          ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖ :=
        hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcore_le
      have hsup : ∀ d : ℕ, d ∉ Set.range (fun j : ℕ ↦ j + s n) → ‖H n d‖ = 0 := fun d hd ↦ by
        have hlt : d < s n := by
          by_contra hge
          exact hd ⟨d - s n, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
        dsimp only [H, term]
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero,
          zero_mul, norm_zero]
      have hhas : HasSum (fun d ↦ ‖H n d‖)
          (‖q‖ ^ (s n) *
            ∑' j : ℕ, ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖) := by
        rw [← (add_left_injective (s n)).hasSum_iff hsup]
        refine (hcore_sum.hasSum.mul_left (‖q‖ ^ (s n))).congr_fun fun j ↦ ?_
        dsimp only [Function.comp_apply, H, term]
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (s n) j),
          Nat.add_sub_cancel,
          show ((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ (j + s n) =
            q ^ (s n) * (((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j) by rw [pow_add]; ring,
          norm_mul, norm_pow]
      refine ⟨hhas.summable, ?_⟩
      rw [hhas.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hcore_sum.tsum_le_tsum hcore_le hmaj)
        (pow_nonneg (norm_nonneg q) _)
    have hsum_rows : Summable fun n : ℕ ↦ ∑' d : ℕ, ‖H n d‖ := by
      have hgeom : Summable fun n : ℕ ↦ ‖q‖ ^ (n + 1) * Mq :=
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_right Mq |>
          Summable.congr <| fun n ↦ by rw [pow_succ']
      refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦
        (hrow_norm n).2.trans <| mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hs n)) hMq_nn
    have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖H p.1 p.2‖ :=
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun n ↦ (hrow_norm n).1, hsum_rows⟩
    have hprod : Summable (Function.uncurry H) := hprod_norm.of_norm
    have hswap_norm := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_norm.prod_symm
    have hcol_eval : ∀ d : ℕ, (∑' n : ℕ, H n d) = ((PowerSeries.coeff d F : ℤ) : ℂ) * q ^ d :=
      fun d ↦ by
        have hvan : ∀ n : ℕ, n ∉ Finset.range (d + 1) → H n d = 0 := fun n hn ↦ by
          have hge : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
          have hlt : d < s n := by have := hs n; omega
          dsimp only [H, term]
          rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero, zero_mul]
        rw [tsum_eq_sum hvan, PowerSeries.coeff_mk, Int.cast_sum, Finset.sum_mul]
    have hF_norm : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d F : ℤ) : ℂ) * q ^ d‖ := by
      refine hswap_norm.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
      rw [← hcol_eval d]
      exact norm_tsum_le_tsum_norm (hswap_norm.1 d)
    have hcomm := hprod.tsum_comm' (fun n ↦ (hrow_norm n).1.of_norm)
      (fun d ↦ (hswap_norm.1 d).of_norm)
    have htsum_F : (∑' d : ℕ, ((PowerSeries.coeff d F : ℤ) : ℂ) * q ^ d) =
        ∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n := by
      simp_rw [← hcol_eval]
      rw [hcomm, htsum_eq hq]
      exact tsum_congr fun n ↦ (hcore_eval hq n).tsum_eq
    exact ⟨hF_norm, htsum_F ▸ hF_norm.of_norm.hasSum⟩
  exact seriesC_eq_of_hasSum_tsum hm (fun hq ↦ (hfubini hq).1) (fun hq ↦ (hfubini hq).2)

/-- Closed-form Lambert-series evaluation for $(k, m) = (1, 1)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(1, 1, n)\, q^n = \sum_{n \ge 0} \frac{q^{n + 1}}{1 - q^{2n + 1}}$. -/
theorem tsum_coeffC_one_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 1 1 n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (2 * n + 1)) := by
  rw [tsum_coeffC_of_ge one_pos le_rfl hq]
  norm_num [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [pow_add q n 1, pow_one]
  ring

/-- Explicit divisor-count formula for $C'(1, 1, N)$: for $N \in \mathbb{N}$, $C'(1, 1, N)$ counts
the indices $n < N$ such that $(2n + 1) \mid (N - (n + 1))$. -/
theorem coeffC_one_one (N : ℕ) :
    coeffC 1 1 N =
      ∑ n ∈ Finset.range N, if (2 * n + 1) ∣ (N - (n + 1)) then 1 else 0 := by
  have hser := (seriesC_eq_of_shifted_formal_sum (k := 1) (m := 1) one_pos
    (s := fun n ↦ n + 1) (fun _ ↦ le_rfl) (core := fun n ↦ invOneSubPow (2 * n + 1))
    (fun n j ↦ (abs_coeff_invOneSubPow_le (Nat.succ_pos (2 * n)) j).trans (one_le_pow₀ (by omega)))
    (rhs := fun q n ↦ q ^ (n + 1) / (1 - q ^ (2 * n + 1)))
    (fun hq n ↦ by
      rw [div_eq_mul_inv]
      exact hasSum_coeff_mul (hasSum_coeff_X_pow (n + 1) _)
        (hasSum_coeff_invOneSubPow (Nat.succ_pos (2 * n)) hq)
        (summable_norm_coeff_X_pow (n + 1) _)
        (summable_norm_coeff_invOneSubPow (Nat.succ_pos (2 * n)) hq))
    (fun hq ↦ tsum_coeffC_one_one hq)).1
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hser N
  rw [coeffC_def, ← hcoeff.tsum_eq]
  have hvan : ∀ n : ℕ, n ∉ Finset.range N →
      PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * invOneSubPow (2 * n + 1)) = 0 :=
    fun n hn ↦ by
      have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [tsum_eq_sum hvan]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hle : n + 1 ≤ N := Finset.mem_range.mp hn
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hle,
    coeff_invOneSubPow (Nat.succ_pos (2 * n)) (N - (n + 1))]

/-- Positivity of $\sum_{n \ge 0} C'(1, 1, n)\, q^n$: $C'(1, 1, n) \ge 0$ for all
$n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_one_one : IsPositiveSeries (coeffC 1 1) := fun N ↦ by
  rw [coeffC_one_one]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs <;> omega

/-- Rational closed form for $(k, m) = (2, 1)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(2, 1, n)\, q^n = \frac{q}{(1 - q)^2}$. -/
theorem tsum_coeffC_two_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 2 1 n : ℂ) * q ^ n) = q / (1 - q) ^ 2 := by
  rw [tsum_coeffC_of_lt one_pos (by omega) hq]
  norm_num [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
  rw [(hasSum_geometric_of_norm_lt_one hq).tsum_eq]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  field_simp [h1q]

/-- Exact evaluation $C'(2, 1, n) = n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeffC_two_one (n : ℕ) : coeffC 2 1 n = n := by
  let F : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) * (invOneSubPow 1 * invOneSubPow 1)
  have hsq : ∀ d : ℕ, PowerSeries.coeff d (invOneSubPow 1 * invOneSubPow 1) = d + 1 := fun d ↦ by
    rw [PowerSeries.coeff_mul]
    have h1 : ∀ uv ∈ Finset.antidiagonal d,
        PowerSeries.coeff uv.1 (invOneSubPow 1) *
          PowerSeries.coeff uv.2 (invOneSubPow 1) = 1 := fun uv _ ↦ by
      simp [coeff_invOneSubPow one_pos]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.Nat.card_antidiagonal]
    simp
  have hF_coeff : ∀ N : ℕ, PowerSeries.coeff N F = N := fun N ↦ by
    dsimp only [F]
    simpa only [pow_one] using
      (PowerSeries.coeff_X_pow_mul' (p := invOneSubPow 1 * invOneSubPow 1) (n := 1) (d := N)).trans
        (by
          cases N with
          | zero => simp
          | succ d =>
            rw [ite_eq_left (by omega : 1 ≤ d + 1), Nat.add_sub_cancel, hsq d]
            push_cast; rfl)
  have hser : seriesC 2 1 = F := by
    refine seriesC_eq_of_hasSum_tsum one_pos (fun {q} hq ↦ ?_) (fun {q} hq ↦ ?_)
    · have h1 := summable_norm_coeff_invOneSubPow one_pos hq
      exact summable_norm_coeff_mul (by simpa only [pow_one] using summable_norm_coeff_X_pow 1 q)
        (summable_norm_coeff_mul h1 h1)
    · have h1n := summable_norm_coeff_invOneSubPow one_pos hq
      have h1h := hasSum_coeff_invOneSubPow one_pos hq
      rw [pow_one] at h1h
      have hXh : HasSum (fun N : ℕ ↦
          ((PowerSeries.coeff N (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℂ) * q ^ N) q := by
        simpa only [pow_one] using hasSum_coeff_X_pow 1 q
      have hXn : Summable fun N : ℕ ↦
          ‖((PowerSeries.coeff N (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℂ) * q ^ N‖ := by
        simpa only [pow_one] using summable_norm_coeff_X_pow 1 q
      have hprod := hasSum_coeff_mul hXh (hasSum_coeff_mul h1h h1h h1n h1n)
        hXn (summable_norm_coeff_mul h1n h1n)
      have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
      have hval : q * ((1 - q)⁻¹ * (1 - q)⁻¹) = ∑' m : ℕ, (coeffC 2 1 m : ℂ) * q ^ m := by
        rw [tsum_coeffC_two_one hq]; field_simp [h1q]
      exact hval ▸ hprod
  rw [coeffC_def, hser, hF_coeff]

/-- Positivity of $\sum_{n \ge 0} C'(2, 1, n)\, q^n$: $C'(2, 1, n) \ge 0$ for all
$n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_two_one : IsPositiveSeries (coeffC 2 1) := fun n ↦ by
  rw [coeffC_two_one]; exact Int.natCast_nonneg n

/-- First closed-form Lambert-series evaluation for $(k, m) = (2, 2)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(2, 2, n)\, q^n = \sum_{n \ge 0}
\frac{q^{n + 2}(1 - q^{2n + 2})}{(1 - q)(1 - q^{2n + 3})}$. -/
theorem tsum_coeffC_two_two {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 2 2 n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (n + 2) * (1 - q ^ (2 * n + 2)) /
        ((1 - q) * (1 - q ^ (2 * n + 3))) := by
  rw [tsum_coeffC_of_ge two_pos le_rfl hq]
  norm_num [TauCeti.qPochhammer_one]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  rw [pow_add q n 2]; field_simp [h1q, h2n3]

/-- Difference-of-series evaluation for $(k, m) = (2, 2)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(2, 2, n)\, q^n = \frac{q^2}{(1 - q)^2} -
\sum_{n \ge 0} \frac{q^{3n + 4}}{1 - q^{2n + 3}}$. -/
theorem tsum_coeffC_two_two_sub {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 2 2 n : ℂ) * q ^ n) =
      q ^ 2 / (1 - q) ^ 2 - ∑' n : ℕ, q ^ (3 * n + 4) / (1 - q ^ (2 * n + 3)) := by
  rw [tsum_coeffC_two_two hq]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h1 : HasSum (fun n : ℕ ↦ q ^ (n + 2) / (1 - q)) (q ^ 2 / (1 - q) ^ 2) := by
    have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left (q ^ 2 / (1 - q))
    rw [show q ^ 2 / (1 - q) * (1 - q)⁻¹ = q ^ 2 / (1 - q) ^ 2 by field_simp [h1q]] at hg
    exact hg.congr_fun fun n ↦ by rw [pow_add q n 2]; field_simp [h1q]
  have h2 : Summable fun n : ℕ ↦ q ^ (3 * n + 4) / (1 - q ^ (2 * n + 3)) := by
    obtain ⟨N₀, hN₀⟩ := norm_one_le_qPochhammer_pow_of_large hq 3 1
    have hq3 : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) 3) hq3).mul_left
        (2 * ‖q‖ ^ 4)) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hden := hN₀ n hn
    rw [TauCeti.qPochhammer_one, pow_one] at hden
    rw [norm_div, norm_pow]
    calc ‖q‖ ^ (3 * n + 4) / ‖1 - q ^ (2 * n + 3)‖
        ≤ ‖q‖ ^ (3 * n + 4) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) (by norm_num) hden
      _ = 2 * ‖q‖ ^ 4 * (‖q‖ ^ 3) ^ n := by rw [pow_add, pow_mul]; ring
  refine ((h1.sub h2.hasSum).congr_fun fun n ↦ ?_).tsum_eq
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  field_simp [h1q, h2n3]
  rw [pow_add q n 2, show q ^ (2 * n + 2) = q ^ (2 * n) * q ^ 2 by rw [← pow_add],
    show q ^ (2 * n + 3) = q ^ (2 * n) * q ^ 3 by rw [← pow_add],
    show q ^ (3 * n + 4) = q ^ n * q ^ (2 * n) * q ^ 4 by
      rw [← pow_add, ← pow_add, show n + 2 * n + 4 = 3 * n + 4 by omega]]
  ring

/-- The finite geometric block $\sum_{j = 0}^{m - 1} X^j = \frac{1 - X^m}{1 - X}$ in
`PowerSeries ℤ`. -/
noncomputable def geomBlock (m : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range m, (PowerSeries.X : PowerSeries ℤ) ^ j

/-- Definitional unfolding of `geomBlock`. -/
theorem geomBlock_def (m : ℕ) :
    geomBlock m = ∑ j ∈ Finset.range m, (PowerSeries.X : PowerSeries ℤ) ^ j :=
  rfl

/-- Telescoping factorization $(1 - X) \cdot \mathrm{geomBlock}(m) = 1 - X^m$ in
`PowerSeries ℤ`. -/
theorem one_sub_X_mul_geomBlock (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ)) * geomBlock m =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ m := by
  induction m with
  | zero => simp [geomBlock_def]
  | succ m ih =>
    rw [geomBlock_def, Finset.sum_range_succ, mul_add, ← geomBlock_def, ih, pow_succ']; ring

/-- Coefficient indicator formula for `geomBlock m`: $[X^j]\, \mathrm{geomBlock}(m)$ equals $1$
for $j < m$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_geomBlock (m j : ℕ) :
    PowerSeries.coeff j (geomBlock m) = if j < m then 1 else 0 := by
  rw [geomBlock_def, map_sum]
  by_cases hjm : j < m
  · rw [ite_eq_left hjm, Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; rw [PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hrj)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hjm) hnot
  · rw [ite_eq_right hjm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hlt : r < m := Finset.mem_range.mp hr
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

private lemma coeff_geomBlock_nonneg (m j : ℕ) : 0 ≤ PowerSeries.coeff j (geomBlock m) := by
  rw [coeff_geomBlock]; split_ifs <;> omega

private lemma abs_coeff_geomBlock_le (m j : ℕ) : |PowerSeries.coeff j (geomBlock m)| ≤ 1 := by
  rw [coeff_geomBlock]; split_ifs <;> simp

private lemma geomBlock_eq_mul_invOneSubPow (m : ℕ) :
    geomBlock m = (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) * invOneSubPow 1 := by
  calc geomBlock m
      = geomBlock m * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 1) * invOneSubPow 1) := by
          rw [one_sub_X_pow_mul_invOneSubPow one_pos, mul_one]
    _ = ((1 - (PowerSeries.X : PowerSeries ℤ)) * geomBlock m) * invOneSubPow 1 := by
          rw [pow_one]; ring
    _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) * invOneSubPow 1 := by
          rw [one_sub_X_mul_geomBlock]

private lemma abs_coeff_geomBlock_mul_invOneSubPow_le (a : ℕ) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    |PowerSeries.coeff j (geomBlock a * invOneSubPow d)| ≤ (j + 1 : ℤ) ^ 4 := by
  have hb := abs_coeff_mul_const_le (abs_coeff_geomBlock_le a) (abs_coeff_invOneSubPow_le hd) j
  rw [mul_one, mul_one] at hb
  calc |PowerSeries.coeff j (geomBlock a * invOneSubPow d)|
      ≤ (j + 1 : ℤ) ^ 1 := by simpa using hb
    _ ≤ (j + 1 : ℤ) ^ 4 := pow_le_pow_right₀ (by omega) (by omega)

private lemma hasSum_X_pow_mul_geomBlock_mul_invOneSubPow (s a : ℕ) {d : ℕ} (hd : 0 < d)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦
      ((PowerSeries.coeff N
          ((PowerSeries.X : PowerSeries ℤ) ^ s * (geomBlock a * invOneSubPow d)) : ℤ) : ℂ) * q ^ N)
      (q ^ s * (1 - q ^ a) / ((1 - q) * (1 - q ^ d))) := by
  have hg_eq := geomBlock_eq_mul_invOneSubPow a
  have hgn : Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N (geomBlock a) : ℤ) : ℂ) * q ^ N‖ := by
    rw [hg_eq]
    exact summable_norm_coeff_mul (summable_norm_coeff_one_sub_X_pow_local a q)
      (summable_norm_coeff_invOneSubPow one_pos hq)
  have hgh : HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (geomBlock a) : ℤ) : ℂ) * q ^ N)
      ((1 - q ^ a) * (1 - q)⁻¹) := by
    rw [hg_eq]
    have h1h := hasSum_coeff_invOneSubPow one_pos hq
    rw [pow_one] at h1h
    exact hasSum_coeff_mul (hasSum_coeff_one_sub_X_pow_local a q) h1h
      (summable_norm_coeff_one_sub_X_pow_local a q) (summable_norm_coeff_invOneSubPow one_pos hq)
  have hfull := hasSum_coeff_mul (hasSum_coeff_X_pow s q)
    (hasSum_coeff_mul hgh (hasSum_coeff_invOneSubPow hd hq) hgn
      (summable_norm_coeff_invOneSubPow hd hq))
    (summable_norm_coeff_X_pow s q)
    (summable_norm_coeff_mul hgn (summable_norm_coeff_invOneSubPow hd hq))
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have hqd : 1 - q ^ d ≠ 0 := one_sub_pow_ne_zero_of_pos hq hd
  have hval : q ^ s * ((1 - q ^ a) * (1 - q)⁻¹ * (1 - q ^ d)⁻¹) =
      q ^ s * (1 - q ^ a) / ((1 - q) * (1 - q ^ d)) := by field_simp [h1q, hqd]
  rwa [hval] at hfull

/-- Explicit nonnegative coefficient decomposition for $C'(2, 2, N)$:
$C'(2, 2, N) = \sum_{n < N} [X^N]\big(X^{n + 2} (\sum_{j = 0}^{2n + 1} X^j)
\sum_{r \ge 0} X^{r(2n + 3)}\big)$. -/
theorem coeffC_two_two (N : ℕ) :
    coeffC 2 2 N =
      ∑ n ∈ Finset.range N,
        PowerSeries.coeff N
          ((PowerSeries.X : PowerSeries ℤ) ^ (n + 2) *
            (geomBlock (2 * n + 2) * invOneSubPow (2 * n + 3))) := by
  have hser := (seriesC_eq_of_shifted_formal_sum (k := 2) (m := 2) two_pos
    (s := fun n ↦ n + 2) (fun n ↦ by omega)
    (core := fun n ↦ geomBlock (2 * n + 2) * invOneSubPow (2 * n + 3))
    (fun n j ↦ abs_coeff_geomBlock_mul_invOneSubPow_le (2 * n + 2) (by omega) j)
    (rhs := fun q n ↦
      q ^ (n + 2) * (1 - q ^ (2 * n + 2)) / ((1 - q) * (1 - q ^ (2 * n + 3))))
    (fun hq n ↦ hasSum_X_pow_mul_geomBlock_mul_invOneSubPow (n + 2) (2 * n + 2) (by omega) hq)
    (fun hq ↦ tsum_coeffC_two_two hq)).1
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hser N
  rw [coeffC_def, ← hcoeff.tsum_eq]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Positivity of $\sum_{n \ge 0} C'(2, 2, n)\, q^n$: $C'(2, 2, n) \ge 0$ for all
$n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_two_two : IsPositiveSeries (coeffC 2 2) := fun N ↦ by
  rw [coeffC_two_two]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun uv _ ↦ mul_nonneg (coeff_geomBlock_nonneg _ _) ?_
    have hd : 0 < 2 * n + 3 := by omega
    rw [coeff_invOneSubPow hd]; split_ifs <;> omega
  · exact le_rfl

/-- Series evaluation for $(k, m) = (3, 1)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(3, 1, n)\, q^n = \sum_{n \ge 0}
\frac{q^{n + 1}(1 - q^{2n + 3})}{(1 - q)(1 - q^3)}$. -/
theorem tsum_coeffC_three_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 3 1 n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (n + 1) * (1 - q ^ (2 * n + 3)) / ((1 - q) * (1 - q ^ 3)) := by
  rw [tsum_coeffC_of_lt one_pos (by omega) hq]
  norm_num [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, TauCeti.qPochhammer_succ]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  have hq3 : q * q ^ 2 = q ^ 3 := by ring
  rw [hq3, pow_add q n 1, pow_one]; field_simp [h1q, h1q3]

/-- Rational closed form for $(k, m) = (3, 1)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(3, 1, n)\, q^n = \frac{q(1 + q + q^2 - q^3)}{(1 - q)(1 - q^3)^2}$. -/
theorem tsum_coeffC_three_one_rat {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 3 1 n : ℂ) * q ^ n) =
      q * (1 + q + q ^ 2 - q ^ 3) / ((1 - q) * (1 - q ^ 3) ^ 2) := by
  rw [tsum_coeffC_three_one hq]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  have hq3_norm : ‖q ^ 3‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have h1 : HasSum (fun n : ℕ ↦ q ^ (n + 1) / ((1 - q) * (1 - q ^ 3)))
      (q / ((1 - q) ^ 2 * (1 - q ^ 3))) := by
    have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left (q / ((1 - q) * (1 - q ^ 3)))
    have hval : q / ((1 - q) * (1 - q ^ 3)) * (1 - q)⁻¹ =
        q / ((1 - q) ^ 2 * (1 - q ^ 3)) := by field_simp [h1q, h1q3]
    rw [hval] at hg
    refine hg.congr_fun fun n ↦ ?_
    rw [pow_add q n 1, pow_one]; field_simp [h1q, h1q3]
  have h2 : HasSum (fun n : ℕ ↦ q ^ (3 * n + 4) / ((1 - q) * (1 - q ^ 3)))
      (q ^ 4 / ((1 - q) * (1 - q ^ 3) ^ 2)) := by
    have hg := (hasSum_geometric_of_norm_lt_one hq3_norm).mul_left
      (q ^ 4 / ((1 - q) * (1 - q ^ 3)))
    have hval : q ^ 4 / ((1 - q) * (1 - q ^ 3)) * (1 - q ^ 3)⁻¹ =
        q ^ 4 / ((1 - q) * (1 - q ^ 3) ^ 2) := by field_simp [h1q, h1q3]
    rw [hval] at hg
    refine hg.congr_fun fun n ↦ ?_
    rw [← pow_mul, pow_add q (3 * n) 4]; field_simp [h1q, h1q3]
  have hcomb : q / ((1 - q) ^ 2 * (1 - q ^ 3)) - q ^ 4 / ((1 - q) * (1 - q ^ 3) ^ 2) =
      q * (1 + q + q ^ 2 - q ^ 3) / ((1 - q) * (1 - q ^ 3) ^ 2) := by
    field_simp [h1q, h1q3]; ring
  rw [← hcomb]
  refine ((h1.sub h2).congr_fun fun n ↦ ?_).tsum_eq
  rw [← sub_div, show q ^ (3 * n + 4) = q ^ (n + 1) * q ^ (2 * n + 3) by
    rw [← pow_add, show n + 1 + (2 * n + 3) = 3 * n + 4 by omega]]
  ring

/-- Explicit nonnegative coefficient decomposition for $C'(3, 1, N)$:
$C'(3, 1, N) = \sum_{n < N} [X^N]\big(X^{n + 1} (\sum_{j = 0}^{2n + 2} X^j)
\sum_{r \ge 0} X^{3 r}\big)$. -/
theorem coeffC_three_one (N : ℕ) :
    coeffC 3 1 N =
      ∑ n ∈ Finset.range N,
        PowerSeries.coeff N
          ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
            (geomBlock (2 * n + 3) * invOneSubPow 3)) := by
  have hser := (seriesC_eq_of_shifted_formal_sum (k := 3) (m := 1) one_pos
    (s := fun n ↦ n + 1) (fun _ ↦ le_rfl)
    (core := fun n ↦ geomBlock (2 * n + 3) * invOneSubPow 3)
    (fun n j ↦ abs_coeff_geomBlock_mul_invOneSubPow_le (2 * n + 3) (by omega) j)
    (rhs := fun q n ↦ q ^ (n + 1) * (1 - q ^ (2 * n + 3)) / ((1 - q) * (1 - q ^ 3)))
    (fun hq n ↦ hasSum_X_pow_mul_geomBlock_mul_invOneSubPow (n + 1) (2 * n + 3) (by omega) hq)
    (fun hq ↦ tsum_coeffC_three_one hq)).1
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hser N
  rw [coeffC_def, ← hcoeff.tsum_eq]
  refine tsum_eq_sum fun n hn ↦ ?_
  have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Positivity of $\sum_{n \ge 0} C'(3, 1, n)\, q^n$: $C'(3, 1, n) \ge 0$ for all
$n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_three_one : IsPositiveSeries (coeffC 3 1) := fun N ↦ by
  rw [coeffC_three_one]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun uv _ ↦ mul_nonneg (coeff_geomBlock_nonneg _ _) ?_
    have hd3 : 0 < 3 := by omega
    rw [coeff_invOneSubPow hd3]; split_ifs <;> omega
  · exact le_rfl

/-! ### Downstream reduced generating series for `(2, 3)`, `(4, 1)`, and `D'(2, 1)` -/

/-- Reduced analytic generating-series specialization for $(k, m) = (2, 3)$ on
$\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(2, 3, n)\, q^n = \sum_{n \ge 0}
\frac{q^{n + 3}(1 - q^{2n + 2})(1 - q^{2n + 4})}{(1 - q)(1 - q^{2n + 3})(1 - q^{2n + 5})}$. -/
theorem tsum_coeffC_two_three {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 2 3 n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (n + 3) * (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 4)) /
        ((1 - q) * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))) := by
  rw [tsum_coeffC_of_ge two_pos (by omega) hq]
  norm_num [TauCeti.qPochhammer_one, TauCeti.qPochhammer_succ]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  have h2n5 : 1 - q ^ (2 * n + 5) ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  have heven : q ^ (2 * n + 2) * q ^ 2 = q ^ (2 * n + 4) := by rw [← pow_add]
  have hodd2 : q ^ (2 * n + 3) * q ^ 2 = q ^ (2 * n + 5) := by rw [← pow_add]
  rw [heven, hodd2, pow_add q n 3]; field_simp [h1q, h2n3, h2n5]

/-- Formal generating-series specialization for `seriesC 2 3` in `PowerSeries ℤ` (together with
unconditional convergence in `PowerSeries.WithPiTopology`). -/
theorem seriesC_two_three :
    HasSum (fun n : ℕ ↦
      (PowerSeries.X : PowerSeries ℤ) ^ (n + 3) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
          (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5))))
      (seriesC 2 3) ∧
    seriesC 2 3 =
      ∑' n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 3) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
          (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5))) := by
  refine seriesC_eq_of_shifted_formal_sum (k := 2) (m := 3) (by omega)
    (s := fun n ↦ n + 3) (fun n ↦ by omega)
    (core := fun n ↦
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
        (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5)))
    (fun n j ↦ abs_coeff_two_factors_three_invs_le one_pos (by omega) (by omega) j)
    (rhs := fun q n ↦
      q ^ (n + 3) * (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 4)) /
        ((1 - q) * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))))
    (fun {q} hq n ↦ ?_) (fun hq ↦ tsum_coeffC_two_three hq)
  have hd2 : 0 < 2 * n + 3 := by omega
  have hd3 : 0 < 2 * n + 5 := by omega
  have hfull := hasSum_two_factors_three_invs (a := 2 * n + 2) (b := 2 * n + 4)
    one_pos hd2 hd3 (n + 3) hq
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero_of_pos hq hd2
  have h2n5 : 1 - q ^ (2 * n + 5) ≠ 0 := one_sub_pow_ne_zero_of_pos hq hd3
  have hval : q ^ (n + 3) *
      ((1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 4)) *
        ((1 - q ^ 1)⁻¹ * (1 - q ^ (2 * n + 3))⁻¹ * (1 - q ^ (2 * n + 5))⁻¹)) =
      q ^ (n + 3) * (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 4)) /
        ((1 - q) * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))) := by
    rw [pow_one]; field_simp [h1q, h2n3, h2n5]
  rwa [hval] at hfull

/-- Reduced analytic generating-series specialization for $(k, m) = (4, 1)$ on
$\lVert q \rVert < 1$:
$\sum_{n \ge 0} C'(4, 1, n)\, q^n = \frac{q}{(1 - q)(1 - q^3)(1 - q^5)}
\sum_{n \ge 0} q^n (1 - q^{2n + 3})(1 - q^{2n + 5})$. -/
theorem tsum_coeffC_four_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC 4 1 n : ℂ) * q ^ n) =
      q / ((1 - q) * (1 - q ^ 3) * (1 - q ^ 5)) *
        ∑' n : ℕ, q ^ n * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5)) := by
  rw [tsum_coeffC_of_lt one_pos (by omega) hq]
  norm_num [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, TauCeti.qPochhammer_succ]
  have hq3 : q * q ^ 2 = q ^ 3 := by ring
  have hq5 : q * (q ^ 2) ^ 2 = q ^ 5 := by ring
  rw [hq3, hq5]; congr 1; refine tsum_congr fun n ↦ ?_
  have hodd : q ^ (2 * n + 3) * q ^ 2 = q ^ (2 * n + 5) := by rw [← pow_add]
  rw [hodd]; ring

/-- Formal generating-series specialization for `seriesC 4 1` in `PowerSeries ℤ` (together with
unconditional convergence in `PowerSeries.WithPiTopology`). -/
theorem seriesC_four_one :
    HasSum (fun n : ℕ ↦
      (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 5)) *
          (invOneSubPow 1 * invOneSubPow 3 * invOneSubPow 5)))
      (seriesC 4 1) ∧
    seriesC 4 1 =
      ∑' n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 5)) *
          (invOneSubPow 1 * invOneSubPow 3 * invOneSubPow 5)) := by
  refine seriesC_eq_of_shifted_formal_sum (k := 4) (m := 1) one_pos
    (s := fun n ↦ n + 1) (fun _ ↦ le_rfl)
    (core := fun n ↦
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 5)) *
        (invOneSubPow 1 * invOneSubPow 3 * invOneSubPow 5))
    (fun n j ↦ abs_coeff_two_factors_three_invs_le one_pos (by omega) (by omega) j)
    (rhs := fun q n ↦
      q / ((1 - q) * (1 - q ^ 3) * (1 - q ^ 5)) *
        (q ^ n * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))))
    (fun {q} hq n ↦ ?_) (fun {q} hq ↦ by rw [tsum_coeffC_four_one hq, tsum_mul_left])
  have hd3 : 0 < 3 := by omega
  have hd5 : 0 < 5 := by omega
  have hfull := hasSum_two_factors_three_invs (a := 2 * n + 3) (b := 2 * n + 5)
    one_pos hd3 hd5 (n + 1) hq
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_pos hq hd3
  have h1q5 : 1 - q ^ 5 ≠ 0 := one_sub_pow_ne_zero_of_pos hq hd5
  have hval : q ^ (n + 1) *
      ((1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5)) *
        ((1 - q ^ 1)⁻¹ * (1 - q ^ 3)⁻¹ * (1 - q ^ 5)⁻¹)) =
      q / ((1 - q) * (1 - q ^ 3) * (1 - q ^ 5)) *
        (q ^ n * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))) := by
    rw [pow_add q n 1, pow_one]; field_simp [h1q, h1q3, h1q5]
  rwa [hval] at hfull

/-- Analytic generating-series evaluation for $D'(2, 1, n)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} D'(2, 1, n)\, q^n = \frac{1}{(1 - q)^2} -
\frac{(q^2, q^4; q^2)_\infty}{(q; q^2)_\infty^2}$. -/
theorem tsum_coeffD_two_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD 2 1 n : ℂ) * q ^ n) =
      1 / (1 - q) ^ 2 -
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  rw [tsum_coeffD_of_lt one_pos (by omega) hq]
  norm_num [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
  rw [(hasSum_geometric_of_norm_lt_one hq).tsum_eq]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero_of_pos hq one_pos
  field_simp [h1q]

end Papers.arxiv_2507_09276
