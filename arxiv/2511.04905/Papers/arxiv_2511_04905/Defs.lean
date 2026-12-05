module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WoldDecomposition
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum

/-!
# Core Definitions for Forecasting Sequences with Periodically Stationary GM Increments

Algebraic, spectral, probabilistic, and block-Fourier definitions for stochastic sequences with
periodically stationary generalized multiple (GM) increments observed with additive stationary
noise, together with seasonally cointegrated vector sequences.

## Main declarations

- GM increments & polynomials: `backwardShift`, `IsPosGMOrders`, `IsUniformSignStep`,
  `gmTotalOrder`, `gmLagDegree`, `gmLagDegreeInt`, `singleDiff`, `gmIncrement`, `gmVecIncrement`,
  `gmPoly`, `gmCoeff`, `gmInvSeries`, `gmInvCoeff`, `gmIncrement_eq_multibinomial`,
  `gmIncrement_eq_sum_gmCoeff`, `sum_gmCoeff_mul_gmInvCoeff`, `sum_gmInvCoeff_mul_gmCoeff`.
- Frequency symbols: `gmFreqChar`, `gmBeta`, `gmSpectralWeight`, `gmFreqChar_eq_sum`,
  `star_gmFreqChar`, `norm_gmBeta_eq`.
- Stationarity, Gladyshev vectorization & Wold classes: `gladyshevVec`, `gladyshevCoeff`,
  `gladyshevCoeffFin`, `gmVecIncrement_gladyshevVec`, `gmMean`, `gmStructuralFun`,
  `HasStationaryGMIncrements`, `HasPeriodicGMIncrements`, `HasPeriodicallyStationaryGMIncrements`,
  `IsHilbertStationaryGMIncrements`, `IsRegularGMIncrement`, `IsSingularGMIncrement`,
  `IsSeasonallyCointegratedWith`, `IsSeasonallyCointegrated`.
- Forecasting transforms, minimality & Fourier blocks: `IsAdmissibleForecastCoeff`, `truncCoeff`,
  `gmCoeffTransform`, `gmCoeffTransformFin`, `gmInitCoeff`, `gmInitCoeffFin`, `gmFilteredCoeff`,
  `gmFilteredCoeffFin`, `combinedSpectralDensity`, `MinimalityConditionDensity`,
  `MinimalityCondition`, `matrixFourierCoeff`, `fourierP`, `fourierT`, `fourierQ`,
  `fourierPAlpha`, `fourierTAlpha`, `fourierQAlpha`.

## Source correspondence & errata

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`):
Sec. 2.1--2.3, Sec. 3.1, and Sec. 3.4. Source discrepancies: none.
-/

public section

open ComplexConjugate MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Backward Shift and GM Increment Operators -/

section BackwardShift
variable {E : Type*}

/-- Backward shift operator $(B_{\mu}\xi)(m) = \xi(m - \mu)$ with integer step $\mu$. -/
def backwardShift (μ : ℤ) (ξ : ℤ → E) (m : ℤ) : E := ξ (m - μ)
lemma backwardShift_def (μ : ℤ) (ξ : ℤ → E) : backwardShift μ ξ = fun m ↦ ξ (m - μ) := by rfl
@[simp] lemma backwardShift_apply (μ : ℤ) (ξ : ℤ → E) (m : ℤ) :
    backwardShift μ ξ m = ξ (m - μ) := by rfl
@[simp] lemma backwardShift_zero (ξ : ℤ → E) : backwardShift 0 ξ = ξ := by funext m; simp
lemma backwardShift_comp (μ₁ μ₂ : ℤ) (ξ : ℤ → E) :
    backwardShift μ₁ (backwardShift μ₂ ξ) = backwardShift (μ₁ + μ₂) ξ := by
  funext m; simp [sub_sub]

/-- Iterated backward shift $B_{\mu}^s \xi(m) = \xi(m - s\mu)$. -/
theorem backwardShift_iterate (μ : ℤ) (s : ℕ) (ξ : ℤ → E) (m : ℤ) :
    (backwardShift μ)^[s] ξ m = ξ (m - (s : ℤ) * μ) := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', backwardShift_apply, ih]; congr 1; push_cast; ring

end BackwardShift

section GMOrders
variable {r : ℕ}

/-- Positivity condition $\overline{d}, \overline{s} \in (\mathbb{N}^*)^r$ on GM orders. -/
def IsPosGMOrders (d s : Fin r → ℕ) : Prop := ∀ j : Fin r, 0 < d j ∧ 0 < s j
@[simp] lemma isPosGMOrders_iff {d s : Fin r → ℕ} :
    IsPosGMOrders d s ↔ ∀ j : Fin r, 0 < d j ∧ 0 < s j := by rfl

/-- Uniform-sign step condition $\overline{\mu} \in (\mathbb{N}^*)^r$ or
$\overline{\mu} \in (\mathbb{Z} \setminus \mathbb{N})^r$. -/
def IsUniformSignStep (μ : Fin r → ℤ) : Prop := (∀ j : Fin r, 0 < μ j) ∨ (∀ j : Fin r, μ j < 0)
@[simp] lemma isUniformSignStep_iff {μ : Fin r → ℤ} :
    IsUniformSignStep μ ↔ (∀ j : Fin r, 0 < μ j) ∨ (∀ j : Fin r, μ j < 0) := by rfl

/-- Total differentiation order $d = \sum_{j=1}^r d_j$. -/
def gmTotalOrder (d : Fin r → ℕ) : ℕ := ∑ j : Fin r, d j
lemma gmTotalOrder_def (d : Fin r → ℕ) : gmTotalOrder d = ∑ j : Fin r, d j := by rfl

/-- Total lag degree $n(\gamma) = \sum_{j=1}^r \mu_j s_j d_j$ for nonnegative step $\overline{\mu}$.
-/
def gmLagDegree (d s μ : Fin r → ℕ) : ℕ := ∑ j : Fin r, μ j * s j * d j
lemma gmLagDegree_def (d s μ : Fin r → ℕ) :
    gmLagDegree d s μ = ∑ j : Fin r, μ j * s j * d j := by rfl
@[simp] lemma gmLagDegree_zero_dim (d s μ : Fin 0 → ℕ) : gmLagDegree d s μ = 0 := by
  simp [gmLagDegree_def]

/-- Signed lag degree $\sum_{j=1}^r \mu_j s_j d_j \in \mathbb{Z}$ for integer step $\overline{\mu}$.
-/
def gmLagDegreeInt (d s : Fin r → ℕ) (μ : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, μ j * (s j : ℤ) * (d j : ℤ)
lemma gmLagDegreeInt_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) :
    gmLagDegreeInt d s μ = ∑ j : Fin r, μ j * (s j : ℤ) * (d j : ℤ) := by rfl
@[simp] lemma gmLagDegreeInt_natCast (d s μ : Fin r → ℕ) :
    gmLagDegreeInt d s (fun j ↦ (μ j : ℤ)) = (gmLagDegree d s μ : ℤ) := by
  simp [gmLagDegreeInt_def, gmLagDegree_def]

end GMOrders

section GMIncrementOperator
variable {E : Type*} [AddCommGroup E]

/-- Single-factor backward difference operator $((1 - B_L)\xi)(m) = \xi(m) - \xi(m - L)$. -/
def singleDiff (L : ℤ) (ξ : ℤ → E) (m : ℤ) : E := ξ m - ξ (m - L)
lemma singleDiff_def (L : ℤ) (ξ : ℤ → E) : singleDiff L ξ = fun m ↦ ξ m - ξ (m - L) := by rfl
@[simp] lemma singleDiff_apply (L : ℤ) (ξ : ℤ → E) (m : ℤ) :
    singleDiff L ξ m = ξ m - ξ (m - L) := by rfl
lemma singleDiff_comm (L₁ L₂ : ℤ) (ξ : ℤ → E) :
    singleDiff L₁ (singleDiff L₂ ξ) = singleDiff L₂ (singleDiff L₁ ξ) := by
  funext m; simp only [singleDiff_apply]; rw [show m - L₁ - L₂ = m - L₂ - L₁ by omega]; abel

private lemma singleDiff_iterate_eq_sum (L : ℤ) (n : ℕ) (ξ : ℤ → E) (m : ℤ) :
    (singleDiff L)^[n] ξ m =
      ∑ l ∈ Finset.range (n + 1), ((-1 : ℤ) ^ l * (Nat.choose n l : ℤ)) • ξ (m - (l : ℤ) * L) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', singleDiff_apply, ih m, ih (m - L)]
    let f : ℕ → E := fun k ↦ ξ (m - (k : ℤ) * L)
    let c : ℕ → ℕ → ℤ := fun a b ↦ (-1 : ℤ) ^ b * (Nat.choose a b : ℤ)
    have hf : ∀ l : ℕ, ξ (m - L - (l : ℤ) * L) = f (l + 1) := fun l ↦ by
      dsimp only [f]; congr 1; push_cast; ring
    have h1 : ∑ l ∈ Finset.range (n + 1), c n l • f l =
        f 0 + ∑ k ∈ Finset.range n, c n (k + 1) • f (k + 1) := by
      rw [Finset.sum_range_succ']; simp [c, add_comm]
    have h2 : ∑ l ∈ Finset.range (n + 1), c n l • ξ (m - L - (l : ℤ) * L) =
        (∑ k ∈ Finset.range n, c n k • f (k + 1)) + c n n • f (n + 1) := by
      simp_rw [hf]; rw [Finset.sum_range_succ]
    have hrhs : ∑ l ∈ Finset.range (n + 2), c (n + 1) l • f l =
        f 0 + (∑ k ∈ Finset.range n, c (n + 1) (k + 1) • f (k + 1)) +
          c (n + 1) (n + 1) • f (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [c, add_comm]
    have hmid : (∑ k ∈ Finset.range n, c n (k + 1) • f (k + 1)) -
        (∑ k ∈ Finset.range n, c n k • f (k + 1)) =
        ∑ k ∈ Finset.range n, c (n + 1) (k + 1) • f (k + 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_smul]; congr 1; dsimp only [c]; rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have hlast : -(c n n • f (n + 1)) = c (n + 1) (n + 1) • f (n + 1) := by
      rw [← neg_smul]; congr 1; simp [c, pow_succ]
    change (∑ l ∈ Finset.range (n + 1), c n l • f l) - _ =
      ∑ l ∈ Finset.range (n + 2), c (n + 1) l • f l
    rw [h1, h2, hrhs, ← hmid, ← hlast]; abel

/-- Generalized multiple (GM) increment operator
$\chi_{\overline{\mu},\overline{s}}^{(d)}(\xi(m)) =
(1 - B_{\mu_1}^{s_1})^{d_1} \cdots (1 - B_{\mu_r}^{s_r})^{d_r} \xi(m)$. -/
def gmIncrement : ∀ {r : ℕ}, (Fin r → ℕ) → (Fin r → ℕ) → (Fin r → ℤ) → (ℤ → E) → ℤ → E
  | 0, _, _, _, ξ, m => ξ m
  | _ + 1, d, s, μ, ξ, m => (singleDiff (μ 0 * (s 0 : ℤ)))^[d 0]
      (gmIncrement (fun j ↦ d j.succ) (fun j ↦ s j.succ) (fun j ↦ μ j.succ) ξ) m
@[simp] lemma gmIncrement_zero_dim (d s : Fin 0 → ℕ) (μ : Fin 0 → ℤ) (ξ : ℤ → E) (m : ℤ) :
    gmIncrement d s μ ξ m = ξ m := by rfl
lemma gmIncrement_succ_dim {r : ℕ} (d s : Fin (r + 1) → ℕ) (μ : Fin (r + 1) → ℤ) (ξ : ℤ → E)
    (m : ℤ) : gmIncrement d s μ ξ m = (singleDiff (μ 0 * (s 0 : ℤ)))^[d 0]
      (gmIncrement (fun j ↦ d j.succ) (fun j ↦ s j.succ) (fun j ↦ μ j.succ) ξ) m := by rfl

/-- Multi-binomial expansion of $\chi_{\overline{\mu},\overline{s}}^{(d)}(\xi(m))$. -/
theorem gmIncrement_eq_multibinomial {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → E) (m : ℤ) :
    gmIncrement d s μ ξ m =
      ∑ l ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range (d j + 1)),
        ((-1 : ℤ) ^ (∑ j : Fin r, l j) * ∏ j : Fin r, (Nat.choose (d j) (l j) : ℤ)) •
          ξ (m - ∑ j : Fin r, μ j * (s j : ℤ) * (l j : ℤ)) := by
  induction r generalizing m with
  | zero =>
    rw [gmIncrement_zero_dim, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro l _ hl; exact absurd (funext fun j ↦ j.elim0) hl
    · intro hmem; exact absurd (Fintype.mem_piFinset.mpr fun j ↦ j.elim0) hmem
  | succ r ih =>
    rw [gmIncrement_succ_dim, singleDiff_iterate_eq_sum]
    simp_rw [ih, Finset.smul_sum, smul_smul, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
      exact Fin.cases (by simpa using hp.1) fun k ↦ by simpa using Fintype.mem_piFinset.mp hp.2 k
    · intro p₁ _ p₂ _ heq; ext k
      · simpa using congrFun heq 0
      · simpa using congrFun heq k.succ
    · intro l hl
      exact ⟨(l 0, fun k ↦ l k.succ), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hl 0,
        Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp hl k.succ⟩, Fin.cons_self_tail l⟩
    · intro p _
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add]
      simp only [Fin.cons_zero, Fin.cons_succ]; congr 1; · ring
      · congr 1; ring

lemma gmIncrement_add {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ η : ℤ → E) (m : ℤ) :
    gmIncrement d s μ (ξ + η) m = gmIncrement d s μ ξ m + gmIncrement d s μ η m := by
  simp_rw [gmIncrement_eq_multibinomial, Pi.add_apply, smul_add, Finset.sum_add_distrib]
lemma gmIncrement_sub {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ η : ℤ → E) (m : ℤ) :
    gmIncrement d s μ (ξ - η) m = gmIncrement d s μ ξ m - gmIncrement d s μ η m := by
  simp_rw [gmIncrement_eq_multibinomial, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
lemma gmIncrement_neg {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → E) (m : ℤ) :
    gmIncrement d s μ (-ξ) m = -gmIncrement d s μ ξ m := by
  simp_rw [gmIncrement_eq_multibinomial, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
@[simp] lemma gmIncrement_zero {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (m : ℤ) :
    gmIncrement d s μ (0 : ℤ → E) m = 0 := by simp [gmIncrement_eq_multibinomial]
lemma gmIncrement_smul {R : Type*} [Semiring R] [Module R E] {r : ℕ}
    (d s : Fin r → ℕ) (μ : Fin r → ℤ) (c : R) (ξ : ℤ → E) (m : ℤ) :
    gmIncrement d s μ (c • ξ) m = c • gmIncrement d s μ ξ m := by
  simp_rw [gmIncrement_eq_multibinomial, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
lemma gmIncrement_map {F : Type*} [AddCommGroup F] (f : E →+ F) {r : ℕ}
    (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → E) (m : ℤ) :
    f (gmIncrement d s μ ξ m) = gmIncrement d s μ (fun k ↦ f (ξ k)) m := by
  simp_rw [gmIncrement_eq_multibinomial, map_sum, map_zsmul]
lemma gmIncrement_shift {r : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → E) (h m : ℤ) :
    gmIncrement d s μ (fun k ↦ ξ (k + h)) m = gmIncrement d s μ ξ (m + h) := by
  simp_rw [gmIncrement_eq_multibinomial, sub_add_eq_add_sub]

/-- Componentwise GM increment of a $T$-variate sequence. -/
def gmVecIncrement {r T : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → Fin T → E) (m : ℤ)
    (p : Fin T) : E := gmIncrement d s μ (fun k ↦ ξ k p) m
lemma gmVecIncrement_def {r T : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → Fin T → E) :
    gmVecIncrement d s μ ξ = fun m p ↦ gmIncrement d s μ (fun k ↦ ξ k p) m := by rfl
@[simp] lemma gmVecIncrement_apply {r T : ℕ} (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (ξ : ℤ → Fin T → E) (m : ℤ) (p : Fin T) :
    gmVecIncrement d s μ ξ m p = gmIncrement d s μ (fun k ↦ ξ k p) m := by rfl

end GMIncrementOperator

section GMPolynomialAndInverse
variable {r : ℕ}

/-- Increment characteristic polynomial
$\chi_{\overline{\mu},\overline{s}}^{(d)}(z) = \prod_{j=1}^r (1 - z^{\mu_j s_j})^{d_j}$. -/
noncomputable def gmPoly (d s μ : Fin r → ℕ) : Polynomial ℤ :=
  ∏ j : Fin r, (1 - Polynomial.X ^ (μ j * s j)) ^ (d j)
lemma gmPoly_def (d s μ : Fin r → ℕ) :
    gmPoly d s μ = ∏ j : Fin r, (1 - Polynomial.X ^ (μ j * s j)) ^ (d j) := by rfl

/-- Increment polynomial coefficients $e_{\gamma}(k) = [z^k]\,\chi_{\overline{\mu}}^{(d)}(z)$. -/
noncomputable def gmCoeff (d s μ : Fin r → ℕ) (k : ℕ) : ℤ := (gmPoly d s μ).coeff k
lemma gmCoeff_def (d s μ : Fin r → ℕ) (k : ℕ) : gmCoeff d s μ k = (gmPoly d s μ).coeff k := by rfl

/-- The degree of $\chi_{\overline{\mu},\overline{s}}^{(d)}$ is at most $n(\gamma)$. -/
theorem gmPoly_natDegree_le (d s μ : Fin r → ℕ) :
    (gmPoly d s μ).natDegree ≤ gmLagDegree d s μ := by
  rw [gmPoly_def, gmLagDegree_def]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hsub : (1 - (Polynomial.X : Polynomial ℤ) ^ (μ j * s j)).natDegree ≤ μ j * s j :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hsub).trans (Nat.mul_comm _ _).le

/-- For $k > n(\gamma)$, the increment polynomial coefficient $e_{\gamma}(k)$ vanishes. -/
theorem gmCoeff_eq_zero_of_gt (d s μ : Fin r → ℕ) {k : ℕ} (hk : gmLagDegree d s μ < k) :
    gmCoeff d s μ k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (gmPoly_natDegree_le d s μ) hk)

/-- For strictly positive lags $\mu_j s_j > 0$, the leading coefficient $e_{\gamma}(0)$ is $1$. -/
theorem gmCoeff_zero {d s μ : Fin r → ℕ} (hpos : ∀ j : Fin r, 0 < μ j * s j) :
    gmCoeff d s μ 0 = 1 := by
  rw [gmCoeff_def, Polynomial.coeff_zero_eq_eval_zero, gmPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun j _ ↦ by simp [zero_pow (Nat.ne_of_gt (hpos j))]

section PolyShift
variable {E : Type*} [AddCommGroup E]

private def polyShift (P : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) : E :=
  P.sum fun k c ↦ c • ξ (m - (k : ℤ))
private lemma polyShift_add (P Q : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (P + Q) ξ m = polyShift P ξ m + polyShift Q ξ m := by
  simpa [polyShift] using Polynomial.sum_add_index (p := P) (q := Q)
    (f := fun k c ↦ c • ξ (m - (k : ℤ))) (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
private lemma polyShift_monomial (k : ℕ) (c : ℤ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (Polynomial.monomial k c) ξ m = c • ξ (m - (k : ℤ)) := by simp [polyShift]
private lemma polyShift_mul (P Q : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (P * Q) ξ m = polyShift P (polyShift Q ξ) m := by
  induction P using Polynomial.induction_on' generalizing m with
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, polyShift_add, polyShift_add, ih₁, ih₂]
  | monomial k c =>
    rw [polyShift_monomial]
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ => rw [mul_add, polyShift_add, polyShift_add, smul_add, ih₁, ih₂]
    | monomial l a =>
      rw [Polynomial.monomial_mul_monomial, polyShift_monomial, polyShift_monomial, smul_smul]
      congr 2; push_cast; ring
private lemma polyShift_pow (P : Polynomial ℤ) (n : ℕ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (P ^ n) ξ m = (polyShift P)^[n] ξ m := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, show (1 : Polynomial ℤ) = Polynomial.monomial 0 1 by simp, polyShift_monomial]
    simp
  | succ n ih =>
    rw [pow_succ', polyShift_mul, Function.iterate_succ_apply',
      show polyShift (P ^ n) ξ = (polyShift P)^[n] ξ from funext ih]
private lemma polyShift_one_sub_X_pow (L : ℕ) :
    polyShift (E := E) (1 - Polynomial.X ^ L) = singleDiff (L : ℤ) := by
  funext ξ m
  have hsub : polyShift (1 - Polynomial.X ^ L) ξ m =
      polyShift 1 ξ m - polyShift (Polynomial.X ^ L) ξ m :=
    eq_sub_of_add_eq (by rw [← polyShift_add, sub_add_cancel])
  rw [hsub, show (1 : Polynomial ℤ) = Polynomial.monomial 0 1 by simp,
    Polynomial.X_pow_eq_monomial, polyShift_monomial, polyShift_monomial]; simp
private lemma polyShift_gmPoly {r : ℕ} (d s μ : Fin r → ℕ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (gmPoly d s μ) ξ m = gmIncrement d s (fun j ↦ (μ j : ℤ)) ξ m := by
  induction r generalizing m with
  | zero =>
    rw [show gmPoly d s μ = Polynomial.monomial 0 1 by simp [gmPoly_def], polyShift_monomial]; simp
  | succ r ih =>
    rw [gmPoly_def, Fin.prod_univ_succ, polyShift_mul, polyShift_pow, polyShift_one_sub_X_pow,
      gmIncrement_succ_dim, ← gmPoly_def (fun j ↦ d j.succ) (fun j ↦ s j.succ) (fun j ↦ μ j.succ),
      show polyShift (gmPoly (fun j ↦ d j.succ) (fun j ↦ s j.succ) (fun j ↦ μ j.succ)) ξ =
        gmIncrement (fun j ↦ d j.succ) (fun j ↦ s j.succ) (fun j ↦ (μ j.succ : ℤ)) ξ from
        funext fun k ↦ ih _ _ _ k]; push_cast; rfl

/-- Polynomial expansion $\chi_{\overline{\mu},\overline{s}}^{(d)}(\xi(m)) =
\sum_{k=0}^{n(\gamma)} e_{\gamma}(k)\,\xi(m - k)$ for nonnegative steps $\overline{\mu}$. -/
theorem gmIncrement_eq_sum_gmCoeff (d s μ : Fin r → ℕ) (ξ : ℤ → E) (m : ℤ) :
    gmIncrement d s (fun j ↦ (μ j : ℤ)) ξ m =
      ∑ k ∈ Finset.range (gmLagDegree d s μ + 1), (gmCoeff d s μ k) • ξ (m - (k : ℤ)) := by
  rw [← polyShift_gmPoly, polyShift, Polynomial.sum_def]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Polynomial.le_natDegree_of_mem_supp k hk).trans (gmPoly_natDegree_le d s μ))))
    fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

end PolyShift

private noncomputable def geomSeries (L : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ if L ∣ k then (1 : ℤ) else 0
private lemma one_sub_X_pow_mul_geomSeries {L : ℕ} (hL : 0 < L) :
    (1 - PowerSeries.X ^ L) * geomSeries L = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_comm (PowerSeries.X ^ L), PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one]; dsimp only [geomSeries]; rw [PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn; simp [show ¬ L ≤ 0 by omega]
  · by_cases hle : L ≤ n
    · have hdvd : L ∣ n ↔ L ∣ n - L := ⟨fun h ↦ Nat.dvd_sub h (dvd_refl L),
        fun h ↦ by have hadd := dvd_add h (dvd_refl L); rwa [Nat.sub_add_cancel hle] at hadd⟩
      by_cases h : L ∣ n <;> simp [hn, hle, h, hdvd.mp, mt hdvd.mpr]
    · simp [hn, hle, show ¬ L ∣ n from fun h ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)]

/-- Formal generating series $\sum_{k=0}^{\infty} d_{\overline{\mu}}(k) x^k =
\prod_{j=1}^r (\sum_{l=0}^{\infty} x^{\mu_j s_j l})^{d_j}$. -/
noncomputable def gmInvSeries (d s μ : Fin r → ℕ) : PowerSeries ℤ :=
  ∏ j : Fin r, (PowerSeries.mk fun k ↦ if μ j * s j ∣ k then (1 : ℤ) else 0) ^ (d j)
lemma gmInvSeries_def (d s μ : Fin r → ℕ) :
    gmInvSeries d s μ =
      ∏ j : Fin r, (PowerSeries.mk fun k ↦ if μ j * s j ∣ k then (1 : ℤ) else 0) ^ (d j) := by rfl

/-- Inverse GM increment coefficients $d_{\overline{\mu}}(k) = [x^k]\,\mathrm{gmInvSeries}$. -/
noncomputable def gmInvCoeff (d s μ : Fin r → ℕ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (gmInvSeries d s μ)
lemma gmInvCoeff_def (d s μ : Fin r → ℕ) (k : ℕ) :
    gmInvCoeff d s μ k = PowerSeries.coeff k (gmInvSeries d s μ) := by rfl

/-- The constant inverse coefficient $d_{\overline{\mu}}(0)$ equals $1$. -/
theorem gmInvCoeff_zero (d s μ : Fin r → ℕ) : gmInvCoeff d s μ 0 = 1 := by
  rw [gmInvCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff, gmInvSeries_def, map_prod]
  exact Finset.prod_eq_one fun j _ ↦ by rw [map_pow, PowerSeries.constantCoeff_mk]; simp

private lemma coeff_mul_nonneg {f g : PowerSeries ℤ}
    (hf : ∀ k, 0 ≤ PowerSeries.coeff k f) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (f * g) := by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)
private lemma coeff_pow_nonneg {f : PowerSeries ℤ} (hf : ∀ k, 0 ≤ PowerSeries.coeff k f)
    (n k : ℕ) : 0 ≤ PowerSeries.coeff k (f ^ n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact coeff_mul_nonneg ih hf k

/-- Every inverse GM increment coefficient $d_{\overline{\mu}}(k)$ is nonnegative. -/
theorem gmInvCoeff_nonneg (d s μ : Fin r → ℕ) (k : ℕ) : 0 ≤ gmInvCoeff d s μ k := by
  rw [gmInvCoeff_def, gmInvSeries_def]; revert k
  refine Finset.prod_induction
    (fun j : Fin r ↦ (PowerSeries.mk fun k ↦ if μ j * s j ∣ k then (1 : ℤ) else 0) ^ (d j))
    (fun f : PowerSeries ℤ ↦ ∀ k, 0 ≤ PowerSeries.coeff k f)
    (fun _ _ hf hg k ↦ coeff_mul_nonneg hf hg k)
    (fun k ↦ by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num)
    fun j _ k ↦ coeff_pow_nonneg (fun m ↦ by rw [PowerSeries.coeff_mk]; split_ifs <;> norm_num) _ k

private lemma gmPoly_coe_powerSeries (d s μ : Fin r → ℕ) :
    ((gmPoly d s μ : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ j : Fin r, (1 - PowerSeries.X ^ (μ j * s j)) ^ (d j) := by
  rw [gmPoly_def]; change Polynomial.coeToPowerSeries.ringHom _ = _; rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [Polynomial.coeToPowerSeries.ringHom]

/-- Formal inversion $\chi_{\overline{\mu},\overline{s}}^{(d)}(x) \cdot
\sum_{k=0}^{\infty} d_{\overline{\mu}}(k) x^k = 1$. -/
theorem gmPoly_mul_gmInvSeries {d s μ : Fin r → ℕ} (hpos : ∀ j : Fin r, 0 < μ j * s j) :
    ((gmPoly d s μ : Polynomial ℤ) : PowerSeries ℤ) * gmInvSeries d s μ = 1 := by
  rw [gmPoly_coe_powerSeries, gmInvSeries_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← mul_pow]; change ((1 - PowerSeries.X ^ (μ j * s j)) * geomSeries (μ j * s j)) ^ d j = 1
  rw [one_sub_X_pow_mul_geomSeries (hpos j), one_pow]

/-- Exact discrete convolution identity
$\sum_{j=0}^{m} e_{\gamma}(j)\,d_{\overline{\mu}}(m - j) = \delta_{m,0}$. -/
theorem sum_gmCoeff_mul_gmInvCoeff {d s μ : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < μ j * s j) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), gmCoeff d s μ j * gmInvCoeff d s μ (m - j) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m) (gmPoly_mul_gmInvSeries (d := d) hpos)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((gmPoly d s μ : Polynomial ℤ) : PowerSeries ℤ) *
      PowerSeries.coeff j (gmInvSeries d s μ))] at h
  simpa [gmCoeff_def, gmInvCoeff_def] using h

/-- Symmetric discrete convolution identity
$\sum_{j=0}^{m} d_{\overline{\mu}}(j)\,e_{\gamma}(m - j) = \delta_{m,0}$. -/
theorem sum_gmInvCoeff_mul_gmCoeff {d s μ : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < μ j * s j) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), gmInvCoeff d s μ j * gmCoeff d s μ (m - j) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m)
    ((mul_comm (gmInvSeries d s μ) _).trans (gmPoly_mul_gmInvSeries (d := d) hpos))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (gmInvSeries d s μ) *
      PowerSeries.coeff j ((gmPoly d s μ : Polynomial ℤ) : PowerSeries ℤ))] at h
  simpa [gmCoeff_def, gmInvCoeff_def] using h

end GMPolynomialAndInverse

/-! ### Section 2: Frequency Symbols and Spectral Weights -/

section FrequencySymbols
variable {r : ℕ}

/-- Frequency characteristic $\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})$. -/
noncomputable def gmFreqChar (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) : ℂ :=
  ∏ j : Fin r, (1 - Complex.exp (-Complex.I * (lam : ℂ) * ((μ j * (s j : ℤ) : ℤ) : ℂ))) ^ (d j)
lemma gmFreqChar_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) :
    gmFreqChar d s μ lam = ∏ j : Fin r,
      (1 - Complex.exp (-Complex.I * (lam : ℂ) * ((μ j * (s j : ℤ) : ℤ) : ℂ))) ^ (d j) := by rfl

/-- Polynomial Fourier expansion $\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda}) =
\sum_{k=0}^{n(\gamma)} e_{\gamma}(k) e^{-i\lambda k}$. -/
theorem gmFreqChar_eq_sum (d s μ : Fin r → ℕ) (lam : ℝ) :
    gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam =
      ∑ k ∈ Finset.range (gmLagDegree d s μ + 1),
        (gmCoeff d s μ k : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by
  have heval : Polynomial.eval₂ (Int.castRingHom ℂ) (Complex.exp (-Complex.I * (lam : ℂ)))
      (gmPoly d s μ) = gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam := by
    rw [← Polynomial.coe_eval₂RingHom, gmPoly_def, gmFreqChar_def, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_sub, map_one, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      ← Complex.exp_nat_mul]; congr 3; push_cast; ring
  rw [← heval, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (gmPoly_natDegree_le d s μ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gmCoeff_def, ← Complex.exp_nat_mul]; simp only [eq_intCast]; congr 2; ring

/-- Complex conjugate $\overline{\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})} =
\chi_{\overline{\mu}}^{(d)}(e^{i\lambda})$. -/
theorem star_gmFreqChar (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) :
    starRingEnd ℂ (gmFreqChar d s μ lam) = gmFreqChar d s μ (-lam) := by
  rw [gmFreqChar_def, gmFreqChar_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_sub, map_one, ← Complex.exp_conj]; congr 3; simp [Complex.conj_I]

/-- Seasonal factor $\beta^{(d)}(i\lambda) =
\prod_{j=1}^r \prod_{k = -\lfloor s_j/2 \rfloor}^{\lfloor s_j/2 \rfloor}
(i\lambda - 2\pi i k / s_j)^{d_j}$. -/
noncomputable def gmBeta (d s : Fin r → ℕ) (lam : ℝ) : ℂ :=
  ∏ j : Fin r, ∏ k ∈ Finset.Icc (-((s j / 2 : ℕ) : ℤ)) ((s j / 2 : ℕ) : ℤ),
    (Complex.I * (lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s j : ℂ)) ^ (d j)
lemma gmBeta_def (d s : Fin r → ℕ) (lam : ℝ) :
    gmBeta d s lam = ∏ j : Fin r, ∏ k ∈ Finset.Icc (-((s j / 2 : ℕ) : ℤ)) ((s j / 2 : ℕ) : ℤ),
      (Complex.I * (lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s j : ℂ)) ^ (d j) := by
  rfl

/-- Modulus formula $|\beta^{(d)}(i\lambda)| =
\prod_{j=1}^r \prod_{k = -\lfloor s_j/2 \rfloor}^{\lfloor s_j/2 \rfloor}
|\lambda - 2\pi k / s_j|^{d_j}$. -/
theorem norm_gmBeta_eq (d s : Fin r → ℕ) (lam : ℝ) :
    ‖gmBeta d s lam‖ =
      ∏ j : Fin r, ∏ k ∈ Finset.Icc (-((s j / 2 : ℕ) : ℤ)) ((s j / 2 : ℕ) : ℤ),
        |lam - 2 * Real.pi * (k : ℝ) / (s j : ℝ)| ^ (d j) := by
  rw [gmBeta_def, norm_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [norm_pow]
  have hfac : Complex.I * (lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s j : ℂ) =
      Complex.I * ((lam - 2 * Real.pi * (k : ℝ) / (s j : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hfac, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Spectral weight $|\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})|^2 / |\beta^{(d)}(i\lambda)|^2$. -/
noncomputable def gmSpectralWeight (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) : ℝ :=
  ‖gmFreqChar d s μ lam‖ ^ 2 / ‖gmBeta d s lam‖ ^ 2
lemma gmSpectralWeight_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) :
    gmSpectralWeight d s μ lam = ‖gmFreqChar d s μ lam‖ ^ 2 / ‖gmBeta d s lam‖ ^ 2 := by rfl
theorem gmSpectralWeight_nonneg (d s : Fin r → ℕ) (μ : Fin r → ℤ) (lam : ℝ) :
    0 ≤ gmSpectralWeight d s μ lam := div_nonneg (sq_nonneg _) (sq_nonneg _)
theorem continuous_gmFreqChar (d s : Fin r → ℕ) (μ : Fin r → ℤ) :
    Continuous (gmFreqChar d s μ) := by unfold gmFreqChar; fun_prop
theorem continuous_gmBeta (d s : Fin r → ℕ) : Continuous (gmBeta d s) := by unfold gmBeta; fun_prop

end FrequencySymbols

/-! ### Section 3: Stationary, Periodically Stationary, and Regular GM Increments -/

section Gladyshev

/-- Gladyshev vectorization $\vec{\xi}(m)_p = \xi(mT + p)$ for $p \in \mathrm{Fin}\,T$. -/
def gladyshevVec {E : Type*} (T : ℕ) (ξ : ℤ → E) (m : ℤ) (p : Fin T) : E :=
  ξ (m * (T : ℤ) + (p.1 : ℤ))
lemma gladyshevVec_def {E : Type*} (T : ℕ) (ξ : ℤ → E) :
    gladyshevVec T ξ = fun m p ↦ ξ (m * (T : ℤ) + (p.1 : ℤ)) := by rfl
@[simp] lemma gladyshevVec_apply {E : Type*} (T : ℕ) (ξ : ℤ → E) (m : ℤ) (p : Fin T) :
    gladyshevVec T ξ m p = ξ (m * (T : ℤ) + (p.1 : ℤ)) := by rfl

/-- Gladyshev vectorization of scalar forecasting coefficients $a_p(m) = a(mT + p)$. -/
def gladyshevCoeff (T : ℕ) (a : ℕ → ℂ) (m : ℕ) (p : Fin T) : ℂ := a (m * T + p.1)
lemma gladyshevCoeff_def (T : ℕ) (a : ℕ → ℂ) :
    gladyshevCoeff T a = fun m p ↦ a (m * T + p.1) := by rfl
@[simp] lemma gladyshevCoeff_apply (T : ℕ) (a : ℕ → ℂ) (m : ℕ) (p : Fin T) :
    gladyshevCoeff T a m p = a (m * T + p.1) := by rfl

/-- Finite-horizon Gladyshev coefficient vectorization truncated at scalar horizon $M$. -/
def gladyshevCoeffFin (T M : ℕ) (a : ℕ → ℂ) (m : ℕ) (p : Fin T) : ℂ :=
  if m * T + p.1 ≤ M then a (m * T + p.1) else 0
lemma gladyshevCoeffFin_def (T M : ℕ) (a : ℕ → ℂ) :
    gladyshevCoeffFin T M a = fun m p ↦ if m * T + p.1 ≤ M then a (m * T + p.1) else 0 := by rfl
@[simp] lemma gladyshevCoeffFin_apply (T M : ℕ) (a : ℕ → ℂ) (m : ℕ) (p : Fin T) :
    gladyshevCoeffFin T M a m p = if m * T + p.1 ≤ M then a (m * T + p.1) else 0 := by rfl

/-- Gladyshev increment correspondence:
$\chi_{\overline{\mu},\overline{s}}^{(d)}(\vec{\xi}(m)_p) =
\chi_{\overline{\mu}, T\overline{s}}^{(d)}(\xi(mT + p))$. -/
theorem gmVecIncrement_gladyshevVec {E : Type*} [AddCommGroup E] {r T : ℕ}
    (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → E) (m : ℤ) (p : Fin T) :
    gmVecIncrement d s μ (gladyshevVec T ξ) m p =
      gmIncrement d (fun j ↦ T * s j) μ ξ (m * (T : ℤ) + (p.1 : ℤ)) := by
  simp_rw [gmVecIncrement_apply, gmIncrement_eq_multibinomial, gladyshevVec_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2; rw [sub_mul, Finset.sum_mul, sub_add_eq_add_sub]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

end Gladyshev

section ProbabilisticGMIncrements
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {r T : ℕ}

/-- Mean value $c_{\overline{s}}^{(d)}(\overline{\mu})_p =
\mathbb{E}[\chi_{\overline{\mu},\overline{s}}^{(d)}(\xi_p(0))]$. -/
noncomputable def gmMean (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ)
    (μ : Fin r → ℤ) (p : Fin T) : ℂ := ∫ ω, gmVecIncrement d s μ ξ 0 p ω ∂P
lemma gmMean_def (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ) (μ : Fin r → ℤ)
    (p : Fin T) : gmMean P d s ξ μ p = ∫ ω, gmVecIncrement d s μ ξ 0 p ω ∂P := by rfl

/-- Structural function $D_{\overline{s}}^{(d)}(m; \overline{\mu}_1, \overline{\mu}_2)$. -/
noncomputable def gmStructuralFun (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ)
    (m : ℤ) (μ₁ μ₂ : Fin r → ℤ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦
    ∫ ω, gmVecIncrement d s μ₁ ξ m p ω * starRingEnd ℂ (gmVecIncrement d s μ₂ ξ 0 q ω) ∂P
lemma gmStructuralFun_def (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ)
    (m : ℤ) (μ₁ μ₂ : Fin r → ℤ) : gmStructuralFun P d s ξ m μ₁ μ₂ = Matrix.of fun p q ↦
      ∫ ω, gmVecIncrement d s μ₁ ξ m p ω * starRingEnd ℂ (gmVecIncrement d s μ₂ ξ 0 q ω) ∂P := by
  rfl
@[simp] lemma gmStructuralFun_apply (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ)
    (m : ℤ) (μ₁ μ₂ : Fin r → ℤ) (p q : Fin T) : gmStructuralFun P d s ξ m μ₁ μ₂ p q =
      ∫ ω, gmVecIncrement d s μ₁ ξ m p ω * starRingEnd ℂ (gmVecIncrement d s μ₂ ξ 0 q ω) ∂P := by
  rfl

/-- Wide-sense stationary GM increments on $(\Omega, \mathcal{F}, P)$: all uniform-sign GM
increments lie in $L^2(P)$ with shift-invariant mean and structural function. -/
def HasStationaryGMIncrements (P : Measure Ω) (d s : Fin r → ℕ) (ξ : ℤ → Fin T → Ω → ℂ) : Prop :=
  (∀ μ, IsUniformSignStep μ → ∀ m p, MemLp (gmVecIncrement d s μ ξ m p) 2 P) ∧
  (∀ μ, IsUniformSignStep μ → ∀ m₀ p,
    ∫ ω, gmVecIncrement d s μ ξ m₀ p ω ∂P = gmMean P d s ξ μ p) ∧
  (∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m₀ m p q,
    ∫ ω, gmVecIncrement d s μ₁ ξ (m₀ + m) p ω *
      starRingEnd ℂ (gmVecIncrement d s μ₂ ξ m₀ q ω) ∂P = gmStructuralFun P d s ξ m μ₁ μ₂ p q)
lemma hasStationaryGMIncrements_iff {P : Measure Ω} {d s : Fin r → ℕ} {ξ : ℤ → Fin T → Ω → ℂ} :
    HasStationaryGMIncrements P d s ξ ↔
      (∀ μ, IsUniformSignStep μ → ∀ m p, MemLp (gmVecIncrement d s μ ξ m p) 2 P) ∧
      (∀ μ, IsUniformSignStep μ → ∀ m₀ p,
        ∫ ω, gmVecIncrement d s μ ξ m₀ p ω ∂P = gmMean P d s ξ μ p) ∧
      (∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m₀ m p q,
        ∫ ω, gmVecIncrement d s μ₁ ξ (m₀ + m) p ω *
          starRingEnd ℂ (gmVecIncrement d s μ₂ ξ m₀ q ω) ∂P =
          gmStructuralFun P d s ξ m μ₁ μ₂ p q) := by rfl
lemma HasStationaryGMIncrements.memLp {P : Measure Ω} {d s : Fin r → ℕ} {ξ : ℤ → Fin T → Ω → ℂ}
    (hξ : HasStationaryGMIncrements P d s ξ) {μ : Fin r → ℤ} (hμ : IsUniformSignStep μ)
    (m : ℤ) (p : Fin T) : MemLp (gmVecIncrement d s μ ξ m p) 2 P :=
  (hasStationaryGMIncrements_iff.mp hξ).1 μ hμ m p
lemma HasStationaryGMIncrements.integral_eq_gmMean {P : Measure Ω} {d s : Fin r → ℕ}
    {ξ : ℤ → Fin T → Ω → ℂ} (hξ : HasStationaryGMIncrements P d s ξ)
    {μ : Fin r → ℤ} (hμ : IsUniformSignStep μ) (m₀ : ℤ) (p : Fin T) :
    ∫ ω, gmVecIncrement d s μ ξ m₀ p ω ∂P = gmMean P d s ξ μ p :=
  (hasStationaryGMIncrements_iff.mp hξ).2.1 μ hμ m₀ p
lemma HasStationaryGMIncrements.integral_mul_conj_eq {P : Measure Ω} {d s : Fin r → ℕ}
    {ξ : ℤ → Fin T → Ω → ℂ} (hξ : HasStationaryGMIncrements P d s ξ)
    {μ₁ μ₂ : Fin r → ℤ} (hμ₁ : IsUniformSignStep μ₁) (hμ₂ : IsUniformSignStep μ₂)
    (m₀ m : ℤ) (p q : Fin T) :
    ∫ ω, gmVecIncrement d s μ₁ ξ (m₀ + m) p ω *
        starRingEnd ℂ (gmVecIncrement d s μ₂ ξ m₀ q ω) ∂P =
      gmStructuralFun P d s ξ m μ₁ μ₂ p q :=
  (hasStationaryGMIncrements_iff.mp hξ).2.2 μ₁ μ₂ hμ₁ hμ₂ m₀ m p q

/-- Each uniform-sign GM increment of a stationary GM increment process is Hilbert stationary. -/
theorem HasStationaryGMIncrements.isHilbertStationary_toLp {P : Measure Ω} {d s : Fin r → ℕ}
    {ξ : ℤ → Fin T → Ω → ℂ} (hξ : HasStationaryGMIncrements P d s ξ)
    {μ : Fin r → ℤ} (hμ : IsUniformSignStep μ) :
    ProbabilityTheory.IsHilbertStationary
      (fun m p ↦ (hξ.memLp hμ m p).toLp (gmVecIncrement d s μ ξ m p)) := by
  rw [ProbabilityTheory.isHilbertStationary_toLp_iff]; intro t t' k p q
  have hcomm : ∀ a b : ℤ,
      ∫ ω, starRingEnd ℂ (gmVecIncrement d s μ ξ b q ω) * gmVecIncrement d s μ ξ a p ω ∂P =
        ∫ ω, gmVecIncrement d s μ ξ a p ω * starRingEnd ℂ (gmVecIncrement d s μ ξ b q ω) ∂P :=
    fun a b ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [hcomm, hcomm]
  have h1 := hξ.integral_mul_conj_eq hμ hμ (t' + k) (t - t') p q
  have h2 := hξ.integral_mul_conj_eq hμ hμ t' (t - t') p q
  rw [show t' + k + (t - t') = t + k by omega] at h1
  rw [show t' + (t - t') = t by omega] at h2; exact h1.trans h2.symm

/-- Period-$T$ invariance of GM increments $\chi_{\overline{\mu}, T\overline{s}}^{(d)}(\xi(m))$
for a scalar complex stochastic sequence, without requiring minimality of $T$. -/
def HasPeriodicGMIncrements (P : Measure Ω) (d s : Fin r → ℕ) (T : ℕ) (ξ : ℤ → Ω → ℂ) : Prop :=
  0 < T ∧
  (∀ μ, IsUniformSignStep μ → ∀ m, MemLp (gmIncrement d (fun j ↦ T * s j) μ ξ m) 2 P) ∧
  (∀ μ, IsUniformSignStep μ → ∀ m,
    ∫ ω, gmIncrement d (fun j ↦ T * s j) μ ξ (m + (T : ℤ)) ω ∂P =
      ∫ ω, gmIncrement d (fun j ↦ T * s j) μ ξ m ω ∂P) ∧
  (∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m k,
    ∫ ω, gmIncrement d (fun j ↦ T * s j) μ₁ ξ (m + (T : ℤ)) ω *
        starRingEnd ℂ (gmIncrement d (fun j ↦ T * s j) μ₂ ξ (k + (T : ℤ)) ω) ∂P =
      ∫ ω, gmIncrement d (fun j ↦ T * s j) μ₁ ξ m ω *
        starRingEnd ℂ (gmIncrement d (fun j ↦ T * s j) μ₂ ξ k ω) ∂P)
lemma hasPeriodicGMIncrements_iff {P : Measure Ω} {d s : Fin r → ℕ} {T : ℕ} {ξ : ℤ → Ω → ℂ} :
    HasPeriodicGMIncrements P d s T ξ ↔
      0 < T ∧
      (∀ μ, IsUniformSignStep μ → ∀ m, MemLp (gmIncrement d (fun j ↦ T * s j) μ ξ m) 2 P) ∧
      (∀ μ, IsUniformSignStep μ → ∀ m,
        ∫ ω, gmIncrement d (fun j ↦ T * s j) μ ξ (m + (T : ℤ)) ω ∂P =
          ∫ ω, gmIncrement d (fun j ↦ T * s j) μ ξ m ω ∂P) ∧
      (∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m k,
        ∫ ω, gmIncrement d (fun j ↦ T * s j) μ₁ ξ (m + (T : ℤ)) ω *
            starRingEnd ℂ (gmIncrement d (fun j ↦ T * s j) μ₂ ξ (k + (T : ℤ)) ω) ∂P =
          ∫ ω, gmIncrement d (fun j ↦ T * s j) μ₁ ξ m ω *
            starRingEnd ℂ (gmIncrement d (fun j ↦ T * s j) μ₂ ξ k ω) ∂P) := by rfl

/-- Periodically stationary GM increments with minimal period $T > 0$. -/
def HasPeriodicallyStationaryGMIncrements (P : Measure Ω) (d s : Fin r → ℕ) (T : ℕ)
    (ξ : ℤ → Ω → ℂ) : Prop :=
  HasPeriodicGMIncrements P d s T ξ ∧ ∀ T' : ℕ, HasPeriodicGMIncrements P d s T' ξ → T ≤ T'
lemma hasPeriodicallyStationaryGMIncrements_iff {P : Measure Ω} {d s : Fin r → ℕ} {T : ℕ}
    {ξ : ℤ → Ω → ℂ} : HasPeriodicallyStationaryGMIncrements P d s T ξ ↔
      HasPeriodicGMIncrements P d s T ξ ∧
        ∀ T' : ℕ, HasPeriodicGMIncrements P d s T' ξ → T ≤ T' := by rfl

end ProbabilisticGMIncrements

section HilbertGMIncrements
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T : ℕ}

/-- Wide-sense Hilbert-space stationarity of GM increments for all uniform-sign steps. -/
def IsHilbertStationaryGMIncrements (d s : Fin r → ℕ) (ξ : ℤ → Fin T → H) : Prop :=
  ∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m₀ m p q,
    ⟪gmVecIncrement d s μ₂ ξ m₀ q, gmVecIncrement d s μ₁ ξ (m₀ + m) p⟫_ℂ =
      ⟪gmVecIncrement d s μ₂ ξ 0 q, gmVecIncrement d s μ₁ ξ m p⟫_ℂ
lemma isHilbertStationaryGMIncrements_iff {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H} :
    IsHilbertStationaryGMIncrements d s ξ ↔
      ∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m₀ m p q,
        ⟪gmVecIncrement d s μ₂ ξ m₀ q, gmVecIncrement d s μ₁ ξ (m₀ + m) p⟫_ℂ =
          ⟪gmVecIncrement d s μ₂ ξ 0 q, gmVecIncrement d s μ₁ ξ m p⟫_ℂ := by rfl

/-- Each uniform-sign GM increment sequence is `ProbabilityTheory.IsHilbertStationary`. -/
theorem IsHilbertStationaryGMIncrements.isHilbertStationary {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H}
    (hξ : IsHilbertStationaryGMIncrements d s ξ) {μ : Fin r → ℤ} (hμ : IsUniformSignStep μ) :
    ProbabilityTheory.IsHilbertStationary (gmVecIncrement d s μ ξ) := by
  rw [ProbabilityTheory.isHilbertStationary_iff]; intro t t' k p q
  have h1 := isHilbertStationaryGMIncrements_iff.mp hξ μ μ hμ hμ (t' + k) (t - t') p q
  have h2 := isHilbertStationaryGMIncrements_iff.mp hξ μ μ hμ hμ t' (t - t') p q
  rw [show t' + k + (t - t') = t + k by omega] at h1
  rw [show t' + (t - t') = t by omega] at h2; exact h1.trans h2.symm

/-- Regularity of a GM increment sequence via `ProbabilityTheory.IsRegularTimeSeries`. -/
def IsRegularGMIncrement (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → Fin T → H) : Prop :=
  ProbabilityTheory.IsRegularTimeSeries (gmVecIncrement d s μ ξ)
@[simp] lemma isRegularGMIncrement_iff {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ξ : ℤ → Fin T → H} :
    IsRegularGMIncrement d s μ ξ ↔
      ProbabilityTheory.IsRegularTimeSeries (gmVecIncrement d s μ ξ) := by rfl

/-- Singularity of a GM increment sequence via `ProbabilityTheory.IsSingularTimeSeries`. -/
def IsSingularGMIncrement (d s : Fin r → ℕ) (μ : Fin r → ℤ) (ξ : ℤ → Fin T → H) : Prop :=
  ProbabilityTheory.IsSingularTimeSeries (gmVecIncrement d s μ ξ)
@[simp] lemma isSingularGMIncrement_iff {d s : Fin r → ℕ} {μ : Fin r → ℤ} {ξ : ℤ → Fin T → H} :
    IsSingularGMIncrement d s μ ξ ↔
      ProbabilityTheory.IsSingularTimeSeries (gmVecIncrement d s μ ξ) := by rfl

/-- Seasonal cointegration with $\alpha \ne 0$: $\vec{\zeta} - \alpha \vec{\xi}$ is stationary. -/
def IsSeasonallyCointegratedWith (α : ℝ) (ξ ζ : ℤ → Fin T → H) : Prop :=
  α ≠ 0 ∧ ProbabilityTheory.IsHilbertStationary (fun m p ↦ ζ m p - (α : ℂ) • ξ m p)
@[simp] lemma isSeasonallyCointegratedWith_iff {α : ℝ} {ξ ζ : ℤ → Fin T → H} :
    IsSeasonallyCointegratedWith α ξ ζ ↔
      α ≠ 0 ∧ ProbabilityTheory.IsHilbertStationary (fun m p ↦ ζ m p - (α : ℂ) • ξ m p) := by rfl

/-- Seasonal cointegration: existence of $\alpha \ne 0$ with $\vec{\zeta} - \alpha \vec{\xi}$
stationary. -/
def IsSeasonallyCointegrated (ξ ζ : ℤ → Fin T → H) : Prop :=
  ∃ α : ℝ, IsSeasonallyCointegratedWith α ξ ζ
@[simp] lemma isSeasonallyCointegrated_iff {ξ ζ : ℤ → Fin T → H} :
    IsSeasonallyCointegrated ξ ζ ↔ ∃ α : ℝ, IsSeasonallyCointegratedWith α ξ ζ := by rfl

end HilbertGMIncrements

/-! ### Section 4: Forecasting Coefficients, Minimality, and Block Fourier Operators -/

section ForecastingCoeffs
variable {r T : ℕ}

/-- Admissibility: $\sum \|\vec{a}(k)\| < \infty$ and $\sum (k + 1)\|\vec{a}(k)\|^2 < \infty$. -/
def IsAdmissibleForecastCoeff (a : ℕ → Fin T → ℂ) : Prop :=
  Summable (fun k : ℕ ↦ ‖a k‖) ∧ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a k‖ ^ 2)
lemma isAdmissibleForecastCoeff_iff {a : ℕ → Fin T → ℂ} :
    IsAdmissibleForecastCoeff a ↔
      Summable (fun k : ℕ ↦ ‖a k‖) ∧ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a k‖ ^ 2) := by rfl

/-- Any finitely supported forecasting coefficient sequence is admissible. -/
theorem isAdmissibleForecastCoeff_of_finite_support {a : ℕ → Fin T → ℂ} (N : ℕ)
    (ha : ∀ k, N < k → a k = 0) : IsAdmissibleForecastCoeff a :=
  ⟨summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [ha k (Nat.lt_of_succ_le hk)],
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [ha k (Nat.lt_of_succ_le hk)]⟩

/-- Truncation $\mathbf{a}_N$ of a forecasting coefficient sequence at horizon $N$. -/
def truncCoeff (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ) (p : Fin T) : ℂ :=
  if k ≤ N then a k p else 0
lemma truncCoeff_def (N : ℕ) (a : ℕ → Fin T → ℂ) :
    truncCoeff N a = fun k p ↦ if k ≤ N then a k p else 0 := by rfl
@[simp] lemma truncCoeff_apply (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ) (p : Fin T) :
    truncCoeff N a k p = if k ≤ N then a k p else 0 := by rfl

/-- Coefficient transform $(D^{\overline{\mu}}\mathbf{a})_k$ with weights $d_{\overline{\mu}}$. -/
noncomputable def gmCoeffTransform (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ) (p : Fin T) :
    ℂ := ∑' m : ℕ, (gmInvCoeff d s μ m : ℂ) * a (k + m) p
lemma gmCoeffTransform_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ) (p : Fin T) :
    gmCoeffTransform d s μ a k p = ∑' m : ℕ, (gmInvCoeff d s μ m : ℂ) * a (k + m) p := by rfl

/-- Finite-horizon coefficient transform $(D^{\overline{\mu}}_N \mathbf{a}_N)_k$. -/
noncomputable def gmCoeffTransformFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ)
    (p : Fin T) : ℂ :=
  ∑ j ∈ Finset.range (N + 1 - k), (gmInvCoeff d s μ j : ℂ) * a (k + j) p
lemma gmCoeffTransformFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℕ) (p : Fin T) :
    gmCoeffTransformFin d s μ N a k p =
      ∑ j ∈ Finset.range (N + 1 - k), (gmInvCoeff d s μ j : ℂ) * a (k + j) p := by rfl

/-- Applying `gmCoeffTransform` to `truncCoeff N a` recovers `gmCoeffTransformFin`. -/
theorem gmCoeffTransform_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (k : ℕ) (p : Fin T) :
    gmCoeffTransform d s μ (truncCoeff N a) k p = gmCoeffTransformFin d s μ N a k p := by
  rw [gmCoeffTransform_def, gmCoeffTransformFin_def, tsum_eq_sum (s := Finset.range (N + 1 - k))]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show k + j ≤ N by omega]
  · intro m hm; rw [Finset.mem_range, not_lt] at hm; simp [show ¬ k + m ≤ N by omega]

/-- Initial-value coefficient $\vec{v}(k)$ for $k \in \{-n(\gamma), \dots, -1\}$. -/
noncomputable def gmInitCoeff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (k : ℤ) (p : Fin T) : ℂ :=
  ∑ l ∈ Finset.range ((k + (gmLagDegree d s μ : ℤ)).toNat + 1),
    (gmCoeff d s μ ((l : ℤ) - k).toNat : ℂ) * gmCoeffTransform d s μ a l p
lemma gmInitCoeff_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (k : ℤ) (p : Fin T) :
    gmInitCoeff d s μ a k p =
      ∑ l ∈ Finset.range ((k + (gmLagDegree d s μ : ℤ)).toNat + 1),
        (gmCoeff d s μ ((l : ℤ) - k).toNat : ℂ) * gmCoeffTransform d s μ a l p := by rfl

/-- Finite-horizon initial-value coefficient $\vec{v}_N(k)$. -/
noncomputable def gmInitCoeffFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℤ)
    (p : Fin T) : ℂ :=
  ∑ l ∈ Finset.range (min N (k + (gmLagDegree d s μ : ℤ)).toNat + 1),
    (gmCoeff d s μ ((l : ℤ) - k).toNat : ℂ) * gmCoeffTransformFin d s μ N a l p
lemma gmInitCoeffFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℤ) (p : Fin T) :
    gmInitCoeffFin d s μ N a k p =
      ∑ l ∈ Finset.range (min N (k + (gmLagDegree d s μ : ℤ)).toNat + 1),
        (gmCoeff d s μ ((l : ℤ) - k).toNat : ℂ) * gmCoeffTransformFin d s μ N a l p := by rfl

/-- Applying `gmInitCoeff` to `truncCoeff N a` recovers `gmInitCoeffFin`. -/
theorem gmInitCoeff_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (k : ℤ) (p : Fin T) :
    gmInitCoeff d s μ (truncCoeff N a) k p = gmInitCoeffFin d s μ N a k p := by
  rw [gmInitCoeff_def, gmInitCoeffFin_def]; simp_rw [gmCoeffTransform_truncCoeff]
  refine (Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega) fun l hl hnot ↦ by
    rw [Finset.mem_range] at hl hnot
    simp [gmCoeffTransformFin_def, show N + 1 - l = 0 by omega]).symm

/-- On $k \ge -n(\gamma)$, `gmInitCoeffFin` may be summed over all $l \le N$. -/
theorem gmInitCoeffFin_eq_sum_range (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) {k : ℤ}
    (hklo : -(gmLagDegree d s μ : ℤ) ≤ k) (p : Fin T) :
    gmInitCoeffFin d s μ N a k p =
      ∑ l ∈ Finset.range (N + 1),
        (gmCoeff d s μ ((l : ℤ) - k).toNat : ℂ) * gmCoeffTransformFin d s μ N a l p := by
  rw [gmInitCoeffFin_def]
  refine Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega) fun l hl hnot ↦ by
    rw [Finset.mem_range] at hl hnot; rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp

/-- Filtered forecasting coefficients $\vec{a}_{\overline{\mu}}(m)$. -/
noncomputable def gmFilteredCoeff (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) (p : Fin T) : ℂ :=
  ∑ l ∈ Finset.Icc (m - gmLagDegree d s μ) m, (gmCoeff d s μ (m - l) : ℂ) * a l p
lemma gmFilteredCoeff_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) (p : Fin T) :
    gmFilteredCoeff d s μ a m p =
      ∑ l ∈ Finset.Icc (m - gmLagDegree d s μ) m, (gmCoeff d s μ (m - l) : ℂ) * a l p := by rfl

/-- Full-range formula $\vec{a}_{\overline{\mu}}(m) = \sum_{l=0}^m e_{\gamma}(m - l)\vec{a}(l)$. -/
theorem gmFilteredCoeff_eq_sum_range (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) (p : Fin T) :
    gmFilteredCoeff d s μ a m p =
      ∑ l ∈ Finset.range (m + 1), (gmCoeff d s μ (m - l) : ℂ) * a l p := by
  rw [gmFilteredCoeff_def]
  refine Finset.sum_subset
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega) fun l hl hnot ↦ by
      rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hnot
      rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp

/-- Finite-horizon filtered forecasting coefficients $\vec{a}_{\overline{\mu}, N}(m)$. -/
noncomputable def gmFilteredCoeffFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ)
    (p : Fin T) : ℂ :=
  ∑ l ∈ Finset.Icc (m - gmLagDegree d s μ) (min m N), (gmCoeff d s μ (m - l) : ℂ) * a l p
lemma gmFilteredCoeffFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (m : ℕ) (p : Fin T) :
    gmFilteredCoeffFin d s μ N a m p =
      ∑ l ∈ Finset.Icc (m - gmLagDegree d s μ) (min m N),
        (gmCoeff d s μ (m - l) : ℂ) * a l p := by rfl

/-- Applying `gmFilteredCoeff` to `truncCoeff N a` recovers `gmFilteredCoeffFin`. -/
theorem gmFilteredCoeff_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (m : ℕ) (p : Fin T) :
    gmFilteredCoeff d s μ (truncCoeff N a) m p = gmFilteredCoeffFin d s μ N a m p := by
  rw [gmFilteredCoeff_def, gmFilteredCoeffFin_def]
  refine (Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega) fun l hl hnot ↦ by
    rw [Finset.mem_Icc] at hl hnot; simp [show ¬ l ≤ N by omega]).symm.trans
    (Finset.sum_congr rfl fun l hl ↦ by rw [Finset.mem_Icc] at hl; simp [show l ≤ N by omega])

end ForecastingCoeffs

section MinimalityAndFourierBlocks
variable {r T : ℕ}

/-- Combined spectral density $p(\lambda) = f(\lambda) + |\beta^{(d)}(i\lambda)|^2 g(\lambda)$. -/
noncomputable def combinedSpectralDensity (d s : Fin r → ℕ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam
lemma combinedSpectralDensity_def (d s : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) :
    combinedSpectralDensity d s f g =
      fun lam ↦ f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam := by rfl
@[simp] lemma combinedSpectralDensity_apply (d s : Fin r → ℕ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (lam : ℝ) :
    combinedSpectralDensity d s f g lam = f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam := by rfl

/-- Minimality condition: $p(\lambda) \succ 0$ a.e. on $[-\pi, \pi]$ and
$(|\beta^{(d)}|^2 / |\chi_{\overline{\mu}}^{(d)}|^2) \mathrm{Tr}(p^{-1})$ is integrable. -/
def MinimalityConditionDensity (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), (p lam).PosDef) ∧
  IntervalIntegrable
    (fun lam : ℝ ↦ (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2) * ((p lam)⁻¹.trace).re)
    volume (-Real.pi) Real.pi
lemma minimalityConditionDensity_iff {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {p : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    MinimalityConditionDensity d s μ p ↔
      (∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), (p lam).PosDef) ∧
      IntervalIntegrable
        (fun lam : ℝ ↦ (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2) * ((p lam)⁻¹.trace).re)
        volume (-Real.pi) Real.pi := by rfl

/-- Minimality condition for noisy observations with signal density $f$ and noise density $g$. -/
def MinimalityCondition (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  MinimalityConditionDensity d s μ (combinedSpectralDensity d s f g)
@[simp] lemma minimalityCondition_iff {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    MinimalityCondition d s μ f g ↔
      MinimalityConditionDensity d s μ (combinedSpectralDensity d s f g) := by rfl

/-- Matrix-valued Fourier block coefficient
$\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{-i\lambda(k-j)} M(\lambda)\,d\lambda$. -/
noncomputable def matrixFourierCoeff (M : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) :
    Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun a b ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ lam in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (lam : ℂ) * ((k : ℂ) - (j : ℂ))) * M lam a b
lemma matrixFourierCoeff_def (M : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) :
    matrixFourierCoeff M k j = Matrix.of fun a b ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * ((k : ℂ) - (j : ℂ))) * M lam a b := by rfl
@[simp] lemma matrixFourierCoeff_apply (M : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) (a b : Fin T) :
    matrixFourierCoeff M k j a b = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * ((k : ℂ) - (j : ℂ))) * M lam a b := by rfl

/-- Block-Toeplitz shift invariance of `matrixFourierCoeff`. -/
theorem matrixFourierCoeff_add_right (M : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j n : ℕ) :
    matrixFourierCoeff M (k + n) (j + n) = matrixFourierCoeff M k j := by
  ext a b; simp only [matrixFourierCoeff_apply, Nat.cast_add, add_sub_add_right_eq_sub]

/-- Conjugate-transpose symmetry of `matrixFourierCoeff` for Hermitian matrix symbols. -/
theorem matrixFourierCoeff_conjTranspose {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hM : ∀ lam : ℝ, (M lam).IsHermitian) (k j : ℕ) :
    (matrixFourierCoeff M k j)ᴴ = matrixFourierCoeff M j k := by
  ext a b
  rw [Matrix.conjTranspose_apply, matrixFourierCoeff_apply, matrixFourierCoeff_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, show starRingEnd ℂ (M lam b a) = M lam a b by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM lam) a) b]
  congr 2; simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  ring

/-- Block Fourier coefficient $P_{k,j}^{\overline{\mu}}$. -/
noncomputable def fourierP (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
    (combinedSpectralDensity d s f g lam)⁻¹ᵀ) k j
lemma fourierP_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (k j : ℕ) : fourierP d s μ f g k j =
      matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
        (combinedSpectralDensity d s f g lam)⁻¹ᵀ) k j := by rfl

/-- Block Fourier coefficient $T_{k,j}^{\overline{\mu}}$. -/
noncomputable def fourierT (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
    (g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ) k j
lemma fourierT_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (k j : ℕ) : fourierT d s μ f g k j =
      matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
        (g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ) k j := by rfl

/-- Block Fourier coefficient $Q_{k,j}$ of $[f(f + |\beta^{(d)}|^2 g)^{-1} g]^{\top}$. -/
noncomputable def fourierQ (d s : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) :
    Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ (f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam)ᵀ) k j
lemma fourierQ_def (d s : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) :
    fourierQ d s f g k j =
      matrixFourierCoeff (fun lam ↦ (f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam)ᵀ) k j
        := by rfl

/-- Cointegrated block Fourier coefficient $P_{k,j}^{\overline{\mu}, \alpha}$. -/
noncomputable def fourierPAlpha (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (p : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
    (p lam)⁻¹ᵀ) k j
lemma fourierPAlpha_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (p : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (k j : ℕ) : fourierPAlpha d s μ p k j =
      matrixFourierCoeff (fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
        (p lam)⁻¹ᵀ) k j := by rfl

/-- Cointegrated block Fourier coefficient $T_{k,j}^{\overline{\mu}, \alpha}$. -/
noncomputable def fourierTAlpha (d s : Fin r → ℕ) (μ : Fin r → ℤ) (α : ℝ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ (((‖gmFreqChar d s μ lam‖ ^ 2)⁻¹ : ℝ) : ℂ) •
    ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹)ᵀ) k j
lemma fourierTAlpha_def (d s : Fin r → ℕ) (μ : Fin r → ℤ) (α : ℝ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : fourierTAlpha d s μ α f p k j =
      matrixFourierCoeff (fun lam ↦ (((‖gmFreqChar d s μ lam‖ ^ 2)⁻¹ : ℝ) : ℂ) •
        ((p lam - ((α ^ 2 : ℝ) : ℂ) • f lam) * (p lam)⁻¹)ᵀ) k j := by rfl

/-- Cointegrated block Fourier coefficient $Q_{k,j}^{\alpha}$. -/
noncomputable def fourierQAlpha (d s : Fin r → ℕ) (α : ℝ)
    (f p : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  matrixFourierCoeff (fun lam ↦ (((‖gmBeta d s lam‖ ^ 2)⁻¹ : ℝ) : ℂ) •
    (f lam * (p lam)⁻¹ * (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam))ᵀ) k j
lemma fourierQAlpha_def (d s : Fin r → ℕ) (α : ℝ) (f p : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (k j : ℕ) : fourierQAlpha d s α f p k j =
      matrixFourierCoeff (fun lam ↦ (((‖gmBeta d s lam‖ ^ 2)⁻¹ : ℝ) : ℂ) •
        (f lam * (p lam)⁻¹ * (p lam - ((α ^ 2 : ℝ) : ℂ) • f lam))ᵀ) k j := by rfl

/-- When $p = f + |\beta^{(d)}|^2 g$, `fourierPAlpha` coincides with `fourierP`. -/
theorem fourierPAlpha_combinedSpectralDensity (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (k j : ℕ) :
    fourierPAlpha d s μ (combinedSpectralDensity d s f g) k j = fourierP d s μ f g k j := by rfl

end MinimalityAndFourierBlocks

end Papers.arxiv_2511_04905
