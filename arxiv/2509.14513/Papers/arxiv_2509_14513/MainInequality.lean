module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_14513.DerivativeIdentities

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher-Order Integral Inequalities via Differential Operator Factorizations

This file formalizes the general `L²` integral inequality for higher-order differential expressions
on extended open intervals `(a, b) ⊆ ℝ` (`-∞ ≤ a < b ≤ ∞`), together with the formal adjoint
identity, the exact `L²` remainder formula, the nonnegative coefficient refinement criterion, and
the first-order (`n = 1`), Cole–Hopf Sturm–Liouville, and second-order (`n = 2`) specializations.

## Main declarations

* `factorizationCoeff`: the lower-order weight functions `c_{n, m}(x)` defined from
  coefficients `a_0, …, a_n` and the generalized Lucas derivative coefficients `t_{n, k}`.
* `factorizationCoeff_eq_sum_Icc_succ`, `factorizationCoeff_one_zero`,
  `factorizationCoeff_two_zero`, `factorizationCoeff_two_one`:
  untruncated summation form and explicit formulas for `c_{1, 0}`, `c_{2, 0}`, and `c_{2, 1}`.
* `diffOp`, `formalAdjointDiffOp`: the `n`th-order differential
  expression `T = ∑_{k=0}^n a_k (d/dx)^k` and formal adjoint `T^+ = ∑_{k=0}^n (-1)^k (d/dx)^k a_k`.
* `exists_formalAdjointDiffOp_comp_diffOp_ne_unshifted_choose`,
  `formalAdjointDiffOp_comp_diffOp_eq`: counterexample to the unshifted binomial
  factor `\binom{k}{m}` and repaired Leibniz expansion with `\binom{k}{m - j}` for `(T^+ T f)(x)`.
* `integral_diffOp_norm_sq_eq_re_formalAdjointDiffOp`,
  `integral_diffOp_norm_sq_eq_formalAdjointDiffOp_testFunction`: the formal adjoint
  `L²` identity `0 ≤ ‖T f‖_{L²}^2 = ⟨f, T^+ T f⟩_{L²}`.
* `integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq`: exact `L²` remainder
  identity equating `∫ |a_n f^{(n)}|^2 - ∑_{m=0}^{n-1} ∫ c_{n, m} |f^{(m)}|^2` to `∫ |T f|^2`.
* `integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff_testFunction`,
  `integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff`: the main higher-order
  integral inequality for test functions `𝓓(erealOpens a b, ℂ)` and general `RCLike`-valued smooth
  compactly supported functions.
* `sum_integral_factorizationCoeff_nonneg_and_le_testFunction`,
  `sum_integral_factorizationCoeff_nonneg_and_le`: refinement criterion when
  `c_{n, m} ≥ 0` on `(a, b)` for `0 ≤ m < n`.
* `integral_first_order_factorization_le`,
  `coleHopf_sturmLiouville_riccati`,
  `integral_first_order_of_sturmLiouville`,
  `integral_second_order_factorization_le`: first-order, Cole–Hopf Sturm–Liouville,
  and second-order specializations.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Eq. `\label{3.6}`, Eq. `\label{3.5}`, Eq. `\label{4.1}`, Eq. `\label{4.50}`
    (`factorizationCoeff`, `factorizationCoeff_eq_sum_Icc_succ`,
    `factorizationCoeff_one_zero`, `factorizationCoeff_two_zero`,
    `factorizationCoeff_two_one`)
  * Eq. `\label{2.1}`, Eq. `\label{2.3}`, Eq. `\label{2.6}` (`diffOp`,
    `formalAdjointDiffOp`,
    `exists_formalAdjointDiffOp_comp_diffOp_ne_unshifted_choose`,
    `formalAdjointDiffOp_comp_diffOp_eq`,
    `integral_diffOp_norm_sq_eq_re_formalAdjointDiffOp`,
    `integral_diffOp_norm_sq_eq_formalAdjointDiffOp_testFunction`)
  * Theorem `\label{t3.2}`, Eq. `\label{3.2}`
    (`integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq`,
    `integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff_testFunction`,
    `integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff`)
  * Corollary `\label{t3.3}`, Eq. `\label{diffineq}`
    (`sum_integral_factorizationCoeff_nonneg_and_le_testFunction`,
    `sum_integral_factorizationCoeff_nonneg_and_le`)
  * Eqs. `\label{4.5}`–`\label{4.6}`, Eq. `\label{5.1}`, Eq. `\label{5.18}`
    (`integral_first_order_factorization_le`,
    `coleHopf_sturmLiouville_riccati`,
    `integral_first_order_of_sturmLiouville`,
    `integral_second_order_factorization_le`)
-/

@[expose] public section

open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Polynomial Real

/-! ### Coefficient functions `c_{n, m}(x)` -/

/-- The lower-order weight function `c_{n, m}(x)` associated with an `n`th-order real-coefficient
differential expression `∑_{k = 0}^n a_k (d/dx)^k`:
`c_{n, m}(x) = -a_m(x)^2 - ∑_{j = 0}^m ∑_{k = max(j + 1, 2m - j)}^n (-1)^{k - j} t_{k - j, m - j}
(a_j a_k)^{(k + j - 2m)}(x)`. -/
noncomputable def factorizationCoeff (n : ℕ) (coeff : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  -coeff m x ^ 2 -
    ∑ j ∈ Finset.Iic m,
      ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x

/-- Explicit unfolding of `factorizationCoeff n coeff m x`. -/
theorem factorizationCoeff_def (n : ℕ) (coeff : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    factorizationCoeff n coeff m x =
      -coeff m x ^ 2 -
        ∑ j ∈ Finset.Iic m,
          ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
            (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
              iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x :=
  rfl

/-- Since `lucasDerivCoeff (k - j) (m - j) = 0` whenever `k < 2m - j`, the inner sum in
`factorizationCoeff` may be taken over all `k ∈ Finset.Icc (j + 1) n`. -/
theorem factorizationCoeff_eq_sum_Icc_succ (n : ℕ) (coeff : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    factorizationCoeff n coeff m x =
      -coeff m x ^ 2 -
        ∑ j ∈ Finset.Iic m,
          ∑ k ∈ Finset.Icc (j + 1) n,
            (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
              iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x := by
  rw [factorizationCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Iic] at hj
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
  · rw [Finset.mem_Icc] at hk ⊢
    exact ⟨le_trans (le_max_left _ _) hk.1, hk.2⟩
  · rw [Finset.mem_Icc] at hk hnot
    simp [lucasDerivCoeff_of_gt (by omega : (k - j) / 2 < m - j)]

/-- First-order coefficient formula `c_{1, 0}(x) = -a_0(x)^2 + (a_0 a_1)'(x)`. -/
@[simp]
theorem factorizationCoeff_one_zero (coeff : ℕ → ℝ → ℝ) (x : ℝ) :
    factorizationCoeff 1 coeff 0 x =
      -coeff 0 x ^ 2 + deriv (fun y ↦ coeff 0 y * coeff 1 y) x := by
  rw [factorizationCoeff_def]
  rw [show (Finset.Iic 0 : Finset ℕ) = {0} from rfl, Finset.sum_singleton,
    show Finset.Icc (max (0 + 1) (2 * 0 - 0)) 1 = {1} from rfl, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_one, lucasDerivCoeff_zero_right le_rfl, Int.cast_one, mul_one,
    add_zero, mul_zero, iteratedDeriv_one]
  ring

/-- Second-order zeroth coefficient formula
`c_{2, 0}(x) = -a_0(x)^2 + (a_0 a_1)'(x) - (a_0 a_2)''(x)`. -/
@[simp]
theorem factorizationCoeff_two_zero (coeff : ℕ → ℝ → ℝ) (x : ℝ) :
    factorizationCoeff 2 coeff 0 x =
      -coeff 0 x ^ 2 + deriv (fun y ↦ coeff 0 y * coeff 1 y) x -
        iteratedDeriv 2 (fun y ↦ coeff 0 y * coeff 2 y) x := by
  rw [factorizationCoeff_def]
  rw [show (Finset.Iic 0 : Finset ℕ) = {0} from rfl, Finset.sum_singleton,
    show Finset.Icc (max (0 + 1) (2 * 0 - 0)) 2 = {1, 2} from rfl, Finset.sum_pair (by decide)]
  simp only [Nat.sub_zero, pow_one, lucasDerivCoeff_zero_right (by omega : 1 ≤ 1),
    lucasDerivCoeff_zero_right (by omega : 1 ≤ 2), Int.cast_one, mul_one, add_zero, mul_zero,
    iteratedDeriv_one]
  ring

/-- Second-order first coefficient formula
`c_{2, 1}(x) = -a_1(x)^2 + 2 a_0(x) a_2(x) + (a_1 a_2)'(x)`. -/
@[simp]
theorem factorizationCoeff_two_one (coeff : ℕ → ℝ → ℝ) (x : ℝ) :
    factorizationCoeff 2 coeff 1 x =
      -coeff 1 x ^ 2 + 2 * coeff 0 x * coeff 2 x +
        deriv (fun y ↦ coeff 1 y * coeff 2 y) x := by
  rw [factorizationCoeff_def]
  have ht21 : lucasDerivCoeff 2 1 = -2 := by
    rw [lucasDerivCoeff_of_pos_of_le le_rfl le_rfl]; decide
  rw [show (Finset.Iic 1 : Finset ℕ) = {0, 1} from rfl, Finset.sum_pair (by decide),
    show Finset.Icc (max (0 + 1) (2 * 1 - 0)) 2 = {2} from rfl,
    show Finset.Icc (max (1 + 1) (2 * 1 - 1)) 2 = {2} from rfl,
    Finset.sum_singleton, Finset.sum_singleton]
  simp only [Nat.sub_zero, ht21, Int.cast_neg, Int.cast_ofNat, add_zero, Nat.sub_self,
    iteratedDeriv_zero, lucasDerivCoeff_zero_right (by omega : 1 ≤ 2 - 1), Int.cast_one,
    show 2 - 1 = 1 from rfl, pow_one, mul_one, iteratedDeriv_one]
  ring

/-! ### Calculus and integration helpers on extended open intervals -/

private lemma contDiffAt_iteratedDeriv_of_add_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {x : ℝ}
    {n m k : ℕ} (hf : ContDiffAt ℝ n f x) (hmk : m + k ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by exact_mod_cast hmk))

private lemma continuousOn_iteratedDeriv_of_isOpen {𝕜 : Type*} [RCLike 𝕜] {U : Set ℝ}
    (hU : IsOpen U) {f : ℝ → 𝕜} {n k : ℕ} (hf : ContDiffOn ℝ n f U) (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) U :=
  show ContinuousOn (iteratedDeriv k f) U from
    ContDiffOn.continuousOn (n := 0) fun _ hx ↦
      (contDiffAt_iteratedDeriv_of_add_le (hf.contDiffAt (hU.mem_nhds hx))
        (m := 0) (by omega)).contDiffWithinAt

private lemma contDiff_infty_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f)
  | 0 => hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iteratedDeriv hf k)).2

private lemma iteratedDeriv_add_eq {𝕜 : Type*} [RCLike 𝕜] (m k : ℕ) (f : ℝ → 𝕜) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {U : Set ℝ} (hU : IsOpen U)
    {k : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ k f U) {x : ℝ} (hx : x ∈ U) :
    iteratedDeriv k (fun y ↦ L (f y)) x = L (iteratedDeriv k f x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
      have h_eq : Set.EqOn (iteratedDeriv k (fun y ↦ L (f y)))
          (fun y ↦ L (iteratedDeriv k f y)) U :=
        fun _ hy ↦ ih (hf.of_le (by exact_mod_cast Nat.le_succ k)) hy
      have hdf : DifferentiableAt ℝ (iteratedDeriv k f) x := by
        have hcd : ContDiffAt ℝ 1 (iteratedDeriv k f) x := by
          rw [iteratedDeriv_eq_equiv_comp]
          exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.contDiff.contDiffAt.comp x
            ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
              (by exact_mod_cast (by omega : 1 + k ≤ k + 1)))
        exact hcd.differentiableAt one_ne_zero
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        Filter.EventuallyEq.deriv_eq (h_eq.eventuallyEq_of_mem (hU.mem_nhds hx))]
      exact (L.hasFDerivAt.comp_hasDerivAt x hdf.hasDerivAt).deriv

private lemma contDiffOn_realCast {𝕜 : Type*} [RCLike 𝕜] {d : WithTop ℕ∞} {g : ℝ → ℝ}
    {U : Set ℝ} (hg : ContDiffOn ℝ d g U) : ContDiffOn ℝ d (fun y ↦ (g y : 𝕜)) U := by
  have h : (fun y ↦ (g y : 𝕜)) = fun y ↦ g y • (1 : 𝕜) := by
    ext y; rw [Algebra.smul_def, mul_one, RCLike.algebraMap_eq_ofReal]
  rw [h]
  exact hg.smul contDiffOn_const

private lemma continuousOn_finsetSum {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {f : ι → ℝ → E} {t : Set ℝ} (h : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E] {s : Finset ι}
    {f : ι → ℝ → E} {α β : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume α β) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Under the continuity of `coeff m` and smoothness of pairwise products `coeff j * coeff k`,
`factorizationCoeff n coeff m` is continuous on `erealOpenInterval a b`. -/
theorem continuousOn_factorizationCoeff {a b : EReal} {n m : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcm : ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b)) :
    ContinuousOn (factorizationCoeff n coeff m) (erealOpenInterval a b) := by
  have hU := isOpen_erealOpenInterval a b
  refine (hcm.pow 2).neg.sub (continuousOn_finsetSum fun j hj ↦ ?_)
  rw [Finset.mem_Iic] at hj
  refine continuousOn_finsetSum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (le_max_left _ _) hk.1)
  exact continuousOn_const.mul
    (continuousOn_iteratedDeriv_of_isOpen hU (hprod j k hjk hk.2) (by omega))

private lemma integrableOn_of_continuousOn_of_tsupport {E F : Type*} [Zero E]
    [NormedAddCommGroup F] {a b : EReal} {f : ℝ → E} {ψ : ℝ → F}
    (hcont : ContinuousOn ψ (erealOpenInterval a b))
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ erealOpenInterval a b)
    (hψ0 : ∀ x, f =ᶠ[𝓝 x] 0 → ψ x = 0) :
    IntegrableOn ψ (erealOpenInterval a b) := by
  by_cases hab : a < b
  · obtain ⟨α, β, _, hIcc, _, hzero⟩ :=
      exists_Icc_subset_erealOpenInterval_of_tsupport hab hsupp ht
    exact (((hcont.mono hIcc).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self).of_forall_sdiff_eq_zero (measurableSet_erealOpenInterval a b)
      fun x hx ↦ hψ0 x (hzero x fun hm ↦ hx.2 ⟨hm.1, hm.2.le⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp (mt erealOpenInterval_nonempty_iff.mp hab)]
    exact integrableOn_empty

private lemma setIntegral_erealOpenInterval_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : EReal} {α β : ℝ} {ψ : ℝ → E}
    (hαβ : α ≤ β) (hIcc : Set.Icc α β ⊆ erealOpenInterval a b)
    (hψ0 : ∀ x ∈ erealOpenInterval a b, x ∉ Set.Ioo α β → ψ x = 0) :
    ∫ x in erealOpenInterval a b, ψ x = ∫ x in α..β, ψ x := by
  rw [intervalIntegral.integral_of_le hαβ]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_erealOpenInterval a b)
    (Set.Ioc_subset_Icc_self.trans hIcc)
    fun x hx ↦ hψ0 x hx.1 fun hmem ↦ hx.2 ⟨hmem.1, hmem.2.le⟩

private lemma intervalIntegral_mul_iteratedDeriv_eq {𝕜 : Type*} [RCLike 𝕜]
    {U : Set ℝ} (hU : IsOpen U) {α β : ℝ} (hαβ : α ≤ β) (hIcc : Set.Icc α β ⊆ U)
    {m : ℕ} {u v : ℝ → 𝕜} (hu : ContDiffOn ℝ m u U) (hv : ContDiffOn ℝ m v U)
    (hbdry : ∀ i < m,
      iteratedDeriv i u α * iteratedDeriv (m - 1 - i) v α = 0 ∧
        iteratedDeriv i u β * iteratedDeriv (m - 1 - i) v β = 0) :
    ∫ x in α..β, u x * iteratedDeriv m v x =
      (-1 : 𝕜) ^ m * ∫ x in α..β, iteratedDeriv m u x * v x := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
      have hu_deriv : ∀ x ∈ Set.uIcc α β, HasDerivAt u (deriv u x) x := by
        rw [Set.uIcc_of_le hαβ]
        intro x hx
        have hu1 : ContDiffAt ℝ 1 u x :=
          (hu.contDiffAt (hU.mem_nhds (hIcc hx))).of_le (by exact_mod_cast Nat.le_add_left 1 m)
        exact (hu1.differentiableAt one_ne_zero).hasDerivAt
      have hv_deriv : ∀ x ∈ Set.uIcc α β,
          HasDerivAt (iteratedDeriv m v) (deriv (iteratedDeriv m v) x) x := by
        rw [Set.uIcc_of_le hαβ]
        intro x hx
        exact ((contDiffAt_iteratedDeriv_of_add_le
          (hv.contDiffAt (hU.mem_nhds (hIcc hx))) (m := 1) (k := m)
          (by omega)).differentiableAt one_ne_zero).hasDerivAt
      have hu'_cont : ContinuousOn (deriv u) (Set.Icc α β) :=
        (hu.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.le_add_left 1 m)).mono hIcc
      have hv'_cont : ContinuousOn (deriv (iteratedDeriv m v)) (Set.Icc α β) := by
        rw [← iteratedDeriv_succ]
        exact (continuousOn_iteratedDeriv_of_isOpen hU hv le_rfl).mono hIcc
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
        (hu'_cont.intervalIntegrable_of_Icc hαβ) (hv'_cont.intervalIntegrable_of_Icc hαβ)
      have hb0 := hbdry 0 (Nat.zero_lt_succ m)
      simp only [iteratedDeriv_zero, Nat.add_sub_cancel, Nat.sub_zero] at hb0
      have hstep1 : ∫ x in α..β, u x * iteratedDeriv (m + 1) v x =
          -∫ x in α..β, deriv u x * iteratedDeriv m v x := by
        simp_rw [iteratedDeriv_succ]
        rw [hibp, hb0.2, hb0.1, sub_zero, zero_sub]
      have hstep2 := ih (hu.deriv_of_isOpen hU le_rfl)
        (hv.of_le (by exact_mod_cast Nat.le_succ m)) fun i hi ↦ by
          have hbi := hbdry (i + 1) (Nat.succ_lt_succ hi)
          have hidx : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
          rw [hidx] at hbi
          rwa [← iteratedDeriv_one, iteratedDeriv_add_eq]
      rw [hstep1, hstep2, show iteratedDeriv m (deriv u) = iteratedDeriv (m + 1) u by
        rw [← iteratedDeriv_one, iteratedDeriv_add_eq], pow_succ]
      ring

/-! ### Differential expression `T`, formal adjoint `T^+`, Eq. `(2.3)`, and Eq. `(2.6)` -/

/-- The `n`th-order linear differential expression
`(T f)(x) = ∑_{k = 0}^n a_k(x) f^{(k)}(x)` with real-valued coefficients `coeff k = a_k` acting on
functions `f : ℝ → 𝕜`. -/
noncomputable def diffOp (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑ k ∈ Finset.range (n + 1), (coeff k x : 𝕜) * iteratedDeriv k f x

/-- Function-level unfolding of `diffOp n coeff f`. -/
theorem diffOp_def (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) :
    diffOp n coeff f =
      fun x ↦ ∑ k ∈ Finset.range (n + 1), (coeff k x : 𝕜) * iteratedDeriv k f x :=
  rfl

@[simp, grind =]
theorem diffOp_apply (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    diffOp n coeff f x = ∑ k ∈ Finset.range (n + 1), (coeff k x : 𝕜) * iteratedDeriv k f x :=
  rfl

/-- The formal adjoint differential expression
`(T^+ g)(x) = ∑_{k = 0}^n (-1)^k (a_k g)^{(k)}(x)` associated with real-valued coefficients
`coeff k = a_k`. -/
noncomputable def formalAdjointDiffOp (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (g : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑ k ∈ Finset.range (n + 1), (-1 : 𝕜) ^ k * iteratedDeriv k (fun y ↦ (coeff k y : 𝕜) * g y) x

/-- Function-level unfolding of `formalAdjointDiffOp n coeff g`. -/
theorem formalAdjointDiffOp_def (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜] (g : ℝ → 𝕜) :
    formalAdjointDiffOp n coeff g =
      fun x ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜) ^ k * iteratedDeriv k (fun y ↦ (coeff k y : 𝕜) * g y) x :=
  rfl

@[simp, grind =]
theorem formalAdjointDiffOp_apply (n : ℕ) (coeff : ℕ → ℝ → ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (g : ℝ → 𝕜) (x : ℝ) :
    formalAdjointDiffOp n coeff g x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜) ^ k * iteratedDeriv k (fun y ↦ (coeff k y : 𝕜) * g y) x :=
  rfl

private lemma contDiffOn_diffOp {a b : EReal} {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcoeff : ∀ k ≤ n, ContDiffOn ℝ n (coeff k) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ n (diffOp n coeff f) (erealOpenInterval a b) := by
  rw [diffOp_def]
  refine ContDiffOn.sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact (contDiffOn_realCast (hcoeff k (by omega))).mul
    ((contDiff_infty_iteratedDeriv hf k).contDiffOn.of_le (by simp))

/-- Counterexample to the unshifted binomial factor `\binom{k}{m}` in the expansion of
`(T^+ T f)(x)`: on `(0, 1)` at order `n = 1` with smooth real coefficients `a_0 = 0`, `a_1 = 1`,
there exists a smooth compactly supported test function `f ∈ 𝓓(erealOpens 0 1, ℂ)` and a point
`x ∈ (0, 1)` where `(T^+ T f)(x) = -f''(x) ≠ 0`, whereas the sum with `\binom{k}{m}` vanishes
identically because `\binom{1}{2} = 0`. -/
theorem exists_formalAdjointDiffOp_comp_diffOp_ne_unshifted_choose :
    ∃ (coeff : ℕ → ℝ → ℝ) (f : 𝓓(erealOpens 0 1, ℂ)) (x : ℝ),
      (∀ k ≤ 1, ContDiffOn ℝ 1 (coeff k) (erealOpenInterval 0 1)) ∧
      x ∈ erealOpenInterval 0 1 ∧
      formalAdjointDiffOp 1 coeff (diffOp 1 coeff (f : ℝ → ℂ)) x ≠
        ∑ k ∈ Finset.range 2, (-1 : ℂ) ^ k *
          ∑ j ∈ Finset.range 2,
            ∑ m ∈ Finset.Icc j (j + k),
              (Nat.choose k m : ℂ) *
                (iteratedDeriv (k + j - m) (fun y ↦ coeff k y * coeff j y) x : ℂ) *
                iteratedDeriv m (f : ℝ → ℂ) x := by
  let coeff : ℕ → ℝ → ℝ := fun k _ ↦ if k = 1 then 1 else 0
  let b₀ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb₀_supp : tsupport (fun y : ℝ ↦ ((b₀ y : ℝ) : ℂ)) ⊆ erealOpenInterval 0 1 := by
    refine (tsupport_comp_subset Complex.ofReal_zero (b₀ : ℝ → ℝ)).trans ?_
    rw [b₀.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    have hbounds := abs_le.mp hy
    rw [show erealOpenInterval 0 1 = Set.Ioo (0 : ℝ) 1 from erealOpenInterval_coe_coe 0 1,
      Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  let f : 𝓓(erealOpens 0 1, ℂ) :=
    ⟨fun y ↦ ((b₀ y : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp b₀.contDiff,
      b₀.hasCompactSupport.comp_left Complex.ofReal_zero, hb₀_supp⟩
  have hex_x : ∃ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 (b₀ : ℝ → ℝ) x ≠ 0 := by
    by_contra! hall
    have hb_diff : Differentiable ℝ (b₀ : ℝ → ℝ) := (contDiff_infty_iff_deriv.mp b₀.contDiff).1
    have hdb_diff : Differentiable ℝ (deriv (b₀ : ℝ → ℝ)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp b₀.contDiff).2).1
    have hb_out : (b₀ : ℝ → ℝ) =ᶠ[𝓝 (1 / 8 : ℝ)] 0 := by
      refine notMem_tsupport_iff_eventuallyEq.mp ?_
      rw [b₀.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]; norm_num
    have hdb_eight : deriv (b₀ : ℝ → ℝ) (1 / 8) = 0 := by simpa using hb_out.deriv_eq
    have hdb_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (b₀ : ℝ → ℝ) y = 0 := fun y hy ↦
      ((convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdb_diff.differentiableOn
        (fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hz) (hdb_diff z)]
          ext1
          have hz2 : deriv (deriv (b₀ : ℝ → ℝ)) z = 0 := by
            simpa [iteratedDeriv_succ, iteratedDeriv_one] using hall z hz
          simp [hz2])
        hy (by norm_num : (1 / 8 : ℝ) ∈ Set.Ioo 0 1)).trans hdb_eight
    have hb_half_eq : (b₀ : ℝ → ℝ) (1 / 2) = (b₀ : ℝ → ℝ) (1 / 8) :=
      (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hb_diff.differentiableOn
        (fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hz) (hb_diff z)]
          ext1; simp [hdb_zero z hz])
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 8 : ℝ) ∈ Set.Ioo 0 1)
    have hb2 : (b₀ : ℝ → ℝ) (1 / 2) = 1 := b₀.one_of_mem_closedBall (by simp [b₀])
    have hb8 : (b₀ : ℝ → ℝ) (1 / 8) = 0 := hb_out.eq_of_nhds
    linarith
  obtain ⟨x, hxIoo, hx_ne⟩ := hex_x
  have hx : x ∈ erealOpenInterval 0 1 := by
    rwa [show erealOpenInterval 0 1 = Set.Ioo (0 : ℝ) 1 from erealOpenInterval_coe_coe 0 1]
  refine ⟨coeff, f, x, fun _ _ ↦ contDiffOn_const, hx, ?_⟩
  have hdiffOp : diffOp 1 coeff (f : ℝ → ℂ) = deriv (f : ℝ → ℂ) := by
    ext y; simp [coeff, iteratedDeriv_one]
  have hlhs : formalAdjointDiffOp 1 coeff (diffOp 1 coeff (f : ℝ → ℂ)) x =
      -iteratedDeriv 2 (f : ℝ → ℂ) x := by
    rw [formalAdjointDiffOp_apply, hdiffOp]
    simp [coeff, Finset.sum_range_succ, iteratedDeriv_succ]
  have hrhs : (∑ k ∈ Finset.range 2, (-1 : ℂ) ^ k *
      ∑ j ∈ Finset.range 2,
        ∑ m ∈ Finset.Icc j (j + k),
          (Nat.choose k m : ℂ) *
            (iteratedDeriv (k + j - m) (fun y ↦ coeff k y * coeff j y) x : ℂ) *
            iteratedDeriv m (f : ℝ → ℂ) x) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show Finset.Icc 0 (0 + 0) = ({0} : Finset ℕ) from rfl,
      show Finset.Icc 1 (1 + 0) = ({1} : Finset ℕ) from rfl,
      show Finset.Icc 0 (0 + 1) = ({0, 1} : Finset ℕ) from rfl,
      show Finset.Icc 1 (1 + 1) = ({1, 2} : Finset ℕ) from rfl,
      Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [coeff, iteratedDeriv_one]
  rw [hlhs, hrhs]
  have hf2 : iteratedDeriv 2 (f : ℝ → ℂ) x = ((iteratedDeriv 2 (b₀ : ℝ → ℝ) x : ℝ) : ℂ) := by
    change iteratedDeriv 2 (fun y ↦ Complex.ofRealCLM ((b₀ : ℝ → ℝ) y)) x = _
    exact iteratedDeriv_comp_clm Complex.ofRealCLM isOpen_univ
      (b₀.contDiff.contDiffOn (s := Set.univ)) (Set.mem_univ x) (k := 2)
  rw [hf2, neg_ne_zero]
  exact Complex.ofReal_ne_zero.mpr hx_ne

/-- General Leibniz expansion of `(T^+ T f)(x)` on `erealOpenInterval a b` (with the shifted
binomial factor `\binom{k}{m - j}`): if `coeff k` is `C^n` on `(a, b)` for `0 ≤ k ≤ n` and `f` is
`C^{2n}` on `(a, b)`, then for every `x ∈ (a, b)`,
`(T^+ T f)(x) = ∑_{k = 0}^n (-1)^k ∑_{j = 0}^n ∑_{m = j}^{j + k} \binom{k}{m - j}
(a_k a_j)^{(k + j - m)}(x) f^{(m)}(x)`. -/
theorem formalAdjointDiffOp_comp_diffOp_eq
    {a b : EReal} {n : ℕ} {coeff : ℕ → ℝ → ℝ} {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {x : ℝ}
    (hcoeff : ∀ k ≤ n, ContDiffOn ℝ n (coeff k) (erealOpenInterval a b))
    (hf : ContDiffOn ℝ (2 * n) f (erealOpenInterval a b))
    (hx : x ∈ erealOpenInterval a b) :
    formalAdjointDiffOp n coeff (diffOp n coeff f) x =
      ∑ k ∈ Finset.range (n + 1), (-1 : 𝕜) ^ k *
        ∑ j ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.Icc j (j + k),
            (Nat.choose k (m - j) : 𝕜) *
              (iteratedDeriv (k + j - m) (fun y ↦ coeff k y * coeff j y) x : 𝕜) *
              iteratedDeriv m f x := by
  have hnhds := (isOpen_erealOpenInterval a b).mem_nhds hx
  have hf' : ContDiffOn ℝ (↑(2 * n)) f (erealOpenInterval a b) := by simpa using hf
  rw [formalAdjointDiffOp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  congr 1
  have hfn : (fun y ↦ (coeff k y : 𝕜) * diffOp n coeff f y) =
      fun y ↦ ∑ j ∈ Finset.range (n + 1),
        ((coeff k y : 𝕜) * (coeff j y : 𝕜)) * iteratedDeriv j f y := by
    ext y; rw [diffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcd_prod : ∀ j ∈ Finset.range (n + 1),
      ContDiffAt ℝ k (fun y ↦ (coeff k y : 𝕜) * (coeff j y : 𝕜)) x := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact ((contDiffOn_realCast ((hcoeff k (by omega)).of_le
      (Nat.cast_le.mpr (by omega)))).contDiffAt hnhds).mul
      ((contDiffOn_realCast ((hcoeff j (by omega)).of_le
        (Nat.cast_le.mpr (by omega)))).contDiffAt hnhds)
  have hcd_jf : ∀ j ∈ Finset.range (n + 1), ContDiffAt ℝ k (iteratedDeriv j f) x := by
    intro j hj; rw [Finset.mem_range] at hj
    exact contDiffAt_iteratedDeriv_of_add_le (hf'.contDiffAt hnhds) (by omega)
  rw [hfn, iteratedDeriv_fun_sum fun j hj ↦ (hcd_prod j hj).mul (hcd_jf j hj)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [iteratedDeriv_fun_mul (hcd_prod j hj) (hcd_jf j hj)]
  rw [Finset.mem_range] at hj
  refine Finset.sum_bij (fun i _ ↦ j + (k - i)) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact ⟨k - (m - j), Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [show j + (k - i) - j = k - i by omega, show k + j - (j + (k - i)) = i by omega,
      Nat.choose_symm (by omega : i ≤ k), iteratedDeriv_add_eq, add_comm (k - i) j]

/-- Nonnegativity of the `L²` norm square `∫ x in (a, b), ‖(T f)(x)‖^2`. -/
theorem integral_diffOp_norm_sq_nonneg (a b : EReal) (n : ℕ) (coeff : ℕ → ℝ → ℝ)
    {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) :
    0 ≤ ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Formal adjoint `L²` identity in `𝕜`: for `a < b`, real coefficients `coeff k ∈ C^n((a, b))`
(`0 ≤ k ≤ n`), and smooth `f : ℝ → 𝕜` with compact support in `(a, b)`,
`((∫ x in (a, b), ‖(T f)(x)‖^2 : ℝ) : 𝕜) = ∫ x in (a, b), conj (f x) * (T^+ T f)(x)`. -/
theorem integral_diffOp_norm_sq_eq_formalAdjointDiffOp
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcoeff : ∀ k ≤ n, ContDiffOn ℝ n (coeff k) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    ((∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 : ℝ) : 𝕜) =
      ∫ x in erealOpenInterval a b,
        starRingEnd 𝕜 (f x) * formalAdjointDiffOp n coeff (diffOp n coeff f) x := by
  have hU := isOpen_erealOpenInterval a b
  obtain ⟨α, β, hαβ, hIcc, _, hzero⟩ :=
    exists_Icc_subset_erealOpenInterval_of_tsupport hab hsupp ht
  have hTf_cd := contDiffOn_diffOp hcoeff hf
  have hTf_out : ∀ x, x ∉ Set.Ioo α β → diffOp n coeff f x = 0 := fun x hx ↦ by
    rw [diffOp_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : iteratedDeriv k f x = 0 := by simpa using (hzero x hx).iteratedDeriv_eq k
    simp [hk0]
  rw [setIntegral_erealOpenInterval_eq_intervalIntegral hαβ.le hIcc
      (fun x _ hx ↦ by rw [hTf_out x hx]; simp),
    RCLike.intervalIntegral_ofReal.symm,
    setIntegral_erealOpenInterval_eq_intervalIntegral hαβ.le hIcc
      (fun x _ hx ↦ by simp [(hzero x hx).eq_of_nhds])]
  have hconj_cd : ∀ k : ℕ, ContDiffOn ℝ k (fun y ↦ starRingEnd 𝕜 (f y)) (erealOpenInterval a b) :=
    fun k ↦ ((RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.contDiff.comp hf).contDiffOn.of_le
      (by simp)
  have hprod_cd : ∀ k ≤ n,
      ContDiffOn ℝ k (fun y ↦ (coeff k y : 𝕜) * diffOp n coeff f y) (erealOpenInterval a b) :=
    fun k hk ↦ (contDiffOn_realCast ((hcoeff k hk).of_le (Nat.cast_le.mpr hk))).mul
      (hTf_cd.of_le (Nat.cast_le.mpr hk))
  have hsum_fn : ∀ x, starRingEnd 𝕜 (f x) * formalAdjointDiffOp n coeff (diffOp n coeff f) x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜) ^ k * (starRingEnd 𝕜 (f x) *
          iteratedDeriv k (fun y ↦ (coeff k y : 𝕜) * diffOp n coeff f y) x) := fun x ↦ by
    rw [formalAdjointDiffOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsum_fn]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range (n + 1),
        (∫ x in α..β, (-1 : 𝕜) ^ k * (starRingEnd 𝕜 (f x) *
            iteratedDeriv k (fun y ↦ (coeff k y : 𝕜) * diffOp n coeff f y) x)) =
          ∫ x in α..β,
            starRingEnd 𝕜 ((coeff k x : 𝕜) * iteratedDeriv k f x) * diffOp n coeff f x := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [intervalIntegral.integral_const_mul, intervalIntegral_mul_iteratedDeriv_eq hU hαβ.le hIcc
        (hconj_cd k) (hprod_cd k (by omega))]
      · rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hαβ.le] at hx
        have hconj_deriv : iteratedDeriv k (fun y ↦ starRingEnd 𝕜 (f y)) x =
            starRingEnd 𝕜 (iteratedDeriv k f x) :=
          iteratedDeriv_comp_clm (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap hU
            (hf.contDiffOn.of_le (by simp)) (hIcc hx)
        rw [hconj_deriv, map_mul, RCLike.conj_ofReal]
        ring
      · intro i _
        have hbd : ∀ c ∉ Set.Ioo α β, iteratedDeriv i (fun y ↦ starRingEnd 𝕜 (f y)) c = 0 := by
          intro c hc
          have heq : (fun y ↦ starRingEnd 𝕜 (f y)) =ᶠ[𝓝 c] 0 := by
            filter_upwards [hzero c hc] with y hy; simp [hy]
          simpa using heq.iteratedDeriv_eq i
        simp [hbd α (by simp), hbd β (by simp)]
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum, ← diffOp_apply, RCLike.conj_mul]
      push_cast; rfl
    · intro k hk
      rw [Finset.mem_range] at hk
      exact (ContinuousOn.mul
        ((RCLike.conjCLE (K := 𝕜)).continuous.comp_continuousOn <|
          ((contDiffOn_realCast (hcoeff k (by omega))).continuousOn.mono hIcc).mul
            (contDiff_infty_iteratedDeriv hf k).continuous.continuousOn)
        (hTf_cd.continuousOn.mono hIcc)).intervalIntegrable_of_Icc hαβ.le
  · intro k hk
    rw [Finset.mem_range] at hk
    exact (continuousOn_const.mul <|
      ((RCLike.conjCLE (K := 𝕜)).continuous.comp_continuousOn hf.continuous.continuousOn).mul
        ((continuousOn_iteratedDeriv_of_isOpen hU (hprod_cd k (by omega)) le_rfl).mono hIcc)
      ).intervalIntegrable_of_Icc hαβ.le

/-- Formal adjoint `L²` identity over `[RCLike 𝕜]`: `0 ≤ ∫ x in (a, b), ‖(T f)(x)‖^2` and
`∫ x in (a, b), ‖(T f)(x)‖^2 = ∫ x in (a, b), Re (conj (f x) * (T^+ T f)(x))`. -/
theorem integral_diffOp_norm_sq_eq_re_formalAdjointDiffOp
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcoeff : ∀ k ≤ n, ContDiffOn ℝ n (coeff k) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    0 ≤ ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 ∧
      ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 =
        ∫ x in erealOpenInterval a b,
          RCLike.re (starRingEnd 𝕜 (f x) * formalAdjointDiffOp n coeff (diffOp n coeff f) x) := by
  refine ⟨integral_diffOp_norm_sq_nonneg a b n coeff f, ?_⟩
  have hU := isOpen_erealOpenInterval a b
  have hTf_cd := contDiffOn_diffOp hcoeff hf
  have hint_adj : IntegrableOn
      (fun x ↦ starRingEnd 𝕜 (f x) * formalAdjointDiffOp n coeff (diffOp n coeff f) x)
      (erealOpenInterval a b) := by
    refine integrableOn_of_continuousOn_of_tsupport ?_ hsupp ht fun x hx ↦ by
      simp [hx.eq_of_nhds]
    refine ((RCLike.conjCLE (K := 𝕜)).continuous.comp_continuousOn
      hf.continuous.continuousOn).mul ?_
    rw [formalAdjointDiffOp_def]
    refine continuousOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hp : ContDiffOn ℝ k (fun y ↦ (coeff k y : 𝕜) * diffOp n coeff f y)
        (erealOpenInterval a b) :=
      (contDiffOn_realCast ((hcoeff k (by omega)).of_le (Nat.cast_le.mpr (by omega)))).mul
        (hTf_cd.of_le (Nat.cast_le.mpr (by omega)))
    exact continuousOn_const.mul (continuousOn_iteratedDeriv_of_isOpen hU hp le_rfl)
  have hre := congrArg RCLike.re (integral_diffOp_norm_sq_eq_formalAdjointDiffOp hab hcoeff
    hf hsupp ht)
  rw [RCLike.ofReal_re] at hre
  exact hre.trans ((RCLike.reCLM (K := 𝕜)).integral_comp_comm hint_adj).symm

/-- Formal adjoint `L²` identity for bundled complex test functions `f ∈ 𝓓(erealOpens a b, ℂ)`. -/
theorem integral_diffOp_norm_sq_eq_formalAdjointDiffOp_testFunction
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcoeff : ∀ k ≤ n, ContDiffOn ℝ n (coeff k) (erealOpenInterval a b))
    (f : 𝓓(erealOpens a b, ℂ)) :
    ((∫ x in erealOpenInterval a b, ‖diffOp n coeff (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in erealOpenInterval a b,
        starRingEnd ℂ (f x) *
          formalAdjointDiffOp n coeff (diffOp n coeff (f : ℝ → ℂ)) x :=
  integral_diffOp_norm_sq_eq_formalAdjointDiffOp hab hcoeff
    f.contDiff f.hasCompactSupport f.tsupport_subset

/-! ### Integrability, exact `L²` remainder identity, and main inequality -/

/-- Integrability of `x ↦ ‖c(x) f^{(m)}(x)‖^2` on `erealOpenInterval a b` for continuous `c` and
smooth compactly supported `f`. -/
theorem integrableOn_mul_iteratedDeriv_norm_sq
    {a b : EReal} {c : ℝ → ℝ} (hc : ContinuousOn c (erealOpenInterval a b)) (m : ℕ)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ ‖(c x : 𝕜) * iteratedDeriv m f x‖ ^ 2) (erealOpenInterval a b) := by
  refine integrableOn_of_continuousOn_of_tsupport ?_ hsupp ht fun x hx ↦ ?_
  · have hfn : (fun x ↦ ‖(c x : 𝕜) * iteratedDeriv m f x‖ ^ 2) =
        fun x ↦ (|c x| * ‖iteratedDeriv m f x‖) ^ 2 := by ext x; simp [norm_mul]
    rw [hfn]
    exact (hc.abs.mul (contDiff_infty_iteratedDeriv hf m).continuous.norm.continuousOn).pow 2
  · have hm0 : iteratedDeriv m f x = 0 := by simpa using hx.iteratedDeriv_eq m
    simp [hm0]

/-- Integrability of `x ↦ c_{n, m}(x) ‖f^{(m)}(x)‖^2` on `erealOpenInterval a b` under the
regularity hypotheses on `coeff`. -/
theorem integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq
    {a b : EReal} {n m : ℕ} {coeff : ℕ → ℝ → ℝ} (hm : m ≤ n)
    (hcont : ∀ k ≤ n, ContinuousOn (coeff k) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ factorizationCoeff n coeff m x * ‖iteratedDeriv m f x‖ ^ 2)
      (erealOpenInterval a b) := by
  refine integrableOn_of_continuousOn_of_tsupport
    ((continuousOn_factorizationCoeff (hcont m hm) hprod).mul
      ((contDiff_infty_iteratedDeriv hf m).continuous.norm.pow 2).continuousOn)
    hsupp ht fun x hx ↦ ?_
  have hm0 : iteratedDeriv m f x = 0 := by simpa using hx.iteratedDeriv_eq m
  simp [hm0]

/-- Integrability of `x ↦ ‖(T f)(x)‖^2` on `erealOpenInterval a b` for continuous coefficients
`coeff m` (`0 ≤ m ≤ n`) and smooth compactly supported `f`. -/
theorem integrableOn_diffOp_norm_sq
    {a b : EReal} {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ ‖diffOp n coeff f x‖ ^ 2) (erealOpenInterval a b) := by
  refine integrableOn_of_continuousOn_of_tsupport ?_ hsupp ht fun x hx ↦ ?_
  · refine (ContinuousOn.pow (ContinuousOn.norm ?_) 2)
    rw [diffOp_def]
    refine continuousOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsmul : (fun x ↦ (coeff k x : 𝕜) * iteratedDeriv k f x) =
        fun x ↦ coeff k x • iteratedDeriv k f x := by ext x; rw [RCLike.real_smul_eq_coe_mul]
    rw [hsmul]
    exact (hcont k (by omega)).smul (contDiff_infty_iteratedDeriv hf k).continuous.continuousOn
  · rw [diffOp_apply]
    have hs : ∑ k ∈ Finset.range (n + 1), (coeff k x : 𝕜) * iteratedDeriv k f x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : iteratedDeriv k f x = 0 := by simpa using hx.iteratedDeriv_eq k
      simp [hk0]
    simp [hs]

private lemma sq_sum_range_succ_eq (n : ℕ) (v : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), v k) ^ 2 =
      (∑ k ∈ Finset.range (n + 1), v k ^ 2) +
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n, 2 * v j * v k := by
  induction n with
  | zero => simp
  | succ r ih =>
      have hrhs_cross :
          ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.Icc (j + 1) (r + 1), 2 * v j * v k =
            (∑ j ∈ Finset.range r, ∑ k ∈ Finset.Icc (j + 1) r, 2 * v j * v k) +
              (∑ j ∈ Finset.range r, 2 * v j * v (r + 1)) + 2 * v r * v (r + 1) := by
        rw [Finset.sum_range_succ _ r, Finset.Icc_self, Finset.sum_singleton]
        congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          Finset.sum_Icc_succ_top (by rw [Finset.mem_range] at hj; omega) _
      calc
        (∑ k ∈ Finset.range (r + 2), v k) ^ 2
          = (∑ k ∈ Finset.range (r + 1), v k + v (r + 1)) ^ 2 := by rw [Finset.sum_range_succ]
        _ = (∑ k ∈ Finset.range (r + 1), v k) ^ 2 + v (r + 1) ^ 2 +
              2 * (∑ j ∈ Finset.range (r + 1), v j) * v (r + 1) := by ring
        _ = (∑ k ∈ Finset.range (r + 1), v k ^ 2) +
              (∑ j ∈ Finset.range r, ∑ k ∈ Finset.Icc (j + 1) r, 2 * v j * v k) +
              v (r + 1) ^ 2 +
              ((∑ j ∈ Finset.range r, 2 * v j * v (r + 1)) + 2 * v r * v (r + 1)) := by
              rw [ih, Finset.sum_range_succ (fun j ↦ v j) r, mul_add, add_mul, Finset.mul_sum,
                Finset.sum_mul]
        _ = (∑ k ∈ Finset.range (r + 2), v k ^ 2) +
              ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.Icc (j + 1) (r + 1), 2 * v j * v k := by
              rw [Finset.sum_range_succ (fun k ↦ v k ^ 2) (r + 1), hrhs_cross]
              ring

private lemma sq_last_sub_sq_sum_range_succ (n : ℕ) (v : ℕ → ℝ) :
    v n ^ 2 - (∑ k ∈ Finset.range (n + 1), v k) ^ 2 =
      -(∑ m ∈ Finset.range n, v m ^ 2) -
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n, 2 * v j * v k := by
  rw [sq_sum_range_succ_eq, Finset.sum_range_succ (fun k ↦ v k ^ 2) n]
  ring

private lemma sum_lucas_reindexing (n : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1), F j k (j + ℓ)) =
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.Iic m,
        ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n, F j k m := by
  let S₁ : Finset (Σ j : ℕ, Σ k : ℕ, ℕ) :=
    (Finset.range n).sigma fun j ↦
      (Finset.Icc (j + 1) n).sigma fun k ↦ Finset.range ((k - j) / 2 + 1)
  let S₂ : Finset (Σ m : ℕ, Σ j : ℕ, ℕ) :=
    (Finset.range n).sigma fun m ↦
      (Finset.Iic m).sigma fun j ↦ Finset.Icc (max (j + 1) (2 * m - j)) n
  have hL : (∑ p ∈ S₁, F p.1 p.2.1 (p.1 + p.2.2)) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1), F j k (j + ℓ) := by
    simp only [S₁, Finset.sum_sigma']
  have hR : (∑ q ∈ S₂, F q.2.1 q.2.2 q.1) =
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.Iic m,
        ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n, F j k m := by
    simp only [S₂, Finset.sum_sigma']
  rw [← hL, ← hR]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2.2, ⟨p.1, p.2.1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k, ℓ⟩ hp
    simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    simp only [S₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, ⟨max_le (by omega) (by omega), hp.2.1.2⟩⟩⟩
  · rintro ⟨j₁, k₁, ℓ₁⟩ _ ⟨j₂, k₂, ℓ₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨hm, rfl, rfl⟩ := heq
    obtain rfl : ℓ₁ = ℓ₂ := by omega
    rfl
  · rintro ⟨m, j, k⟩ hq
    simp only [S₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic, Finset.mem_Icc] at hq
    refine ⟨⟨j, k, m - j⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      have hj1 : j + 1 ≤ k := le_trans (le_max_left _ _) hq.2.2.1
      have h2m : 2 * m - j ≤ k := le_trans (le_max_right _ _) hq.2.2.1
      exact ⟨by omega, ⟨⟨hj1, hq.2.2.2⟩, by omega⟩⟩
    · have hm : j + (m - j) = m := by omega
      simp [hm]
  · rintro ⟨j, k, ℓ⟩ _; rfl

private lemma pointwise_sq_sub_diffOp_sq {n : ℕ} {coeff : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (coeff n x * iteratedDeriv n f x) ^ 2 - diffOp n coeff f x ^ 2 =
      -(∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) -
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
          ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
            (lucasDerivCoeff (k - j) ℓ : ℝ) *
              ((coeff j x * coeff k x) *
                iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x) := by
  rw [diffOp_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [sq_last_sub_sq_sum_range_succ n (fun k ↦ coeff k x * iteratedDeriv k f x),
    show ∑ m ∈ Finset.range n, (coeff m x * iteratedDeriv m f x) ^ 2 =
      ∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have h_lucas := two_mul_mul_iteratedDeriv_eq_sum_lucasDerivCoeff_of_contDiffAt
    (𝕜 := ℝ) (n := k - j) (f := iteratedDeriv j f) (x := x)
    (((contDiff_infty_iteratedDeriv hf j).of_le (by simp)).contDiffAt)
  rw [iteratedDeriv_add_eq, show k - j + j = k by omega] at h_lucas
  rw [show 2 * (coeff j x * iteratedDeriv j f x) * (coeff k x * iteratedDeriv k f x) =
    (coeff j x * coeff k x) * (2 * iteratedDeriv j f x * iteratedDeriv k f x) by ring,
    h_lucas, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [iteratedDeriv_add_eq, add_comm ℓ j]; ring

private lemma intervalIntegral_lucas_cross_eq {a b : EReal} {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {α β : ℝ} (hαβ : α ≤ β)
    (hIcc : Set.Icc α β ⊆ erealOpenInterval a b)
    (hzero : ∀ x, x ∉ Set.Ioo α β → f =ᶠ[𝓝 x] 0)
    (hint_ct : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.Icc (j + 1) n,
      ∀ ℓ ∈ Finset.range ((k - j) / 2 + 1),
        IntervalIntegrable
          (fun x ↦ (lucasDerivCoeff (k - j) ℓ : ℝ) *
            ((coeff j x * coeff k x) *
              iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x))
          volume α β) :
    (∫ x in α..β, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
          (lucasDerivCoeff (k - j) ℓ : ℝ) *
            ((coeff j x * coeff k x) *
              iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x)) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
        ∑ ℓ ∈ Finset.range ((k - j) / 2 + 1),
          ∫ x in α..β, (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (j + ℓ - j) : ℝ) *
            iteratedDeriv (k + j - 2 * (j + ℓ)) (fun y ↦ coeff j y * coeff k y) x *
            iteratedDeriv (j + ℓ) f x ^ 2 := by
  have hU := isOpen_erealOpenInterval a b
  rw [intervalIntegral.integral_finsetSum
    (fun j hj ↦ intervalIntegrable_finsetSum fun k hk ↦
      intervalIntegrable_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (fun k hk ↦ intervalIntegrable_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_range] at hj hℓ; rw [Finset.mem_Icc] at hk
  rw [intervalIntegral.integral_const_mul]
  have hu_cd : ContDiffOn ℝ (↑(k - j - 2 * ℓ)) (fun y ↦ coeff j y * coeff k y)
      (erealOpenInterval a b) :=
    (hprod j k (by omega) hk.2).of_le (Nat.cast_le.mpr (by omega : k - j - 2 * ℓ ≤ k - j))
  have hv_cd : ContDiffOn ℝ (↑(k - j - 2 * ℓ)) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2)
      (erealOpenInterval a b) :=
    (((contDiff_infty_iteratedDeriv hf (j + ℓ)).pow 2).contDiffOn.of_le (by simp))
  rw [intervalIntegral_mul_iteratedDeriv_eq hU hαβ hIcc hu_cd hv_cd]
  · have hpow_even : (-1 : ℝ) ^ (k - j - 2 * ℓ) = (-1 : ℝ) ^ (k - j) := by
      have hs : k - j = (k - j - 2 * ℓ) + 2 * ℓ := by omega
      nth_rw 2 [hs]; rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow_even, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      show j + ℓ - j = ℓ by omega, show k + j - 2 * (j + ℓ) = k - j - 2 * ℓ by omega]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · intro i _
    have hbd : ∀ c ∉ Set.Ioo α β,
        iteratedDeriv (k - j - 2 * ℓ - 1 - i) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) c = 0 := by
      intro c hc
      have heq : (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) =ᶠ[𝓝 c] 0 := by
        filter_upwards [(hzero c hc).iteratedDeriv (j + ℓ)] with y hy; simp [hy]
      simpa using heq.iteratedDeriv_eq _
    simp [hbd α (by simp), hbd β (by simp)]

private lemma integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq_real
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    (∫ x in erealOpenInterval a b, (coeff n x * iteratedDeriv n f x) ^ 2) -
        ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * iteratedDeriv m f x ^ 2 =
      ∫ x in erealOpenInterval a b, diffOp n coeff f x ^ 2 := by
  have hU := isOpen_erealOpenInterval a b
  obtain ⟨α, β, hαβ, hIcc, _, hzero⟩ :=
    exists_Icc_subset_erealOpenInterval_of_tsupport hab hsupp ht
  have hf_d0 : ∀ m x, x ∉ Set.Ioo α β → iteratedDeriv m f x = 0 :=
    fun m x hx ↦ by simpa using (hzero x hx).iteratedDeriv_eq m
  have hint_top : IntervalIntegrable (fun x ↦ (coeff n x * iteratedDeriv n f x) ^ 2) volume α β :=
    (((hcont n le_rfl).mono hIcc).mul
      (contDiff_infty_iteratedDeriv hf n).continuous.continuousOn
      |>.pow 2).intervalIntegrable_of_Icc hαβ.le
  have hint_op : IntervalIntegrable (fun x ↦ diffOp n coeff f x ^ 2) volume α β := by
    refine (ContinuousOn.pow ?_ 2).intervalIntegrable_of_Icc hαβ.le
    rw [diffOp_def]
    refine continuousOn_finsetSum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact ((hcont k (by omega)).mono hIcc).mul
      (contDiff_infty_iteratedDeriv hf k).continuous.continuousOn
  rw [setIntegral_erealOpenInterval_eq_intervalIntegral hαβ.le hIcc
      (fun x _ hx ↦ by simp [hf_d0 n x hx]),
    setIntegral_erealOpenInterval_eq_intervalIntegral hαβ.le hIcc (fun x _ hx ↦ by
      have hs : diffOp n coeff f x = 0 := by
        rw [diffOp_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hf_d0 k x hx]
      rw [hs]; simp),
    Finset.sum_congr rfl fun m _ ↦ setIntegral_erealOpenInterval_eq_intervalIntegral hαβ.le hIcc
      (fun x _ hx ↦ by simp [hf_d0 m x hx])]
  suffices hmain :
      (∫ x in α..β, (coeff n x * iteratedDeriv n f x) ^ 2 - diffOp n coeff f x ^ 2) =
        ∑ m ∈ Finset.range n,
          ∫ x in α..β, factorizationCoeff n coeff m x * iteratedDeriv m f x ^ 2 by
    rw [intervalIntegral.integral_sub hint_top hint_op] at hmain; linarith
  simp_rw [pointwise_sq_sub_diffOp_sq hf]
  have hint_sq : ∀ m ∈ Finset.range n,
      IntervalIntegrable (fun x ↦ coeff m x ^ 2 * iteratedDeriv m f x ^ 2) volume α β := by
    intro m hm; rw [Finset.mem_range] at hm
    exact ((((hcont m (by omega)).mono hIcc).pow 2).mul
      (((contDiff_infty_iteratedDeriv hf m).continuous.pow 2).continuousOn)
      ).intervalIntegrable_of_Icc hαβ.le
  have hint_ct : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.Icc (j + 1) n,
      ∀ ℓ ∈ Finset.range ((k - j) / 2 + 1),
        IntervalIntegrable
          (fun x ↦ (lucasDerivCoeff (k - j) ℓ : ℝ) *
            ((coeff j x * coeff k x) *
              iteratedDeriv (k - j - 2 * ℓ) (fun y ↦ iteratedDeriv (j + ℓ) f y ^ 2) x))
          volume α β := by
    intro j _ k hk ℓ _; rw [Finset.mem_Icc] at hk
    exact (continuousOn_const.mul <|
      ((hprod j k (by omega) hk.2).continuousOn.mono hIcc).mul <|
        (continuousOn_iteratedDeriv_of_isOpen isOpen_univ
          (((contDiff_infty_iteratedDeriv hf (j + ℓ)).pow 2).contDiffOn.of_le (by simp))
          le_rfl).mono (Set.subset_univ _)).intervalIntegrable_of_Icc hαβ.le
  have hint_sq_neg : IntervalIntegrable
      (fun x ↦ -∑ m ∈ Finset.range n, coeff m x ^ 2 * iteratedDeriv m f x ^ 2) volume α β :=
    (intervalIntegrable_finsetSum hint_sq).neg
  rw [intervalIntegral.integral_sub hint_sq_neg
      (intervalIntegrable_finsetSum fun j hj ↦ intervalIntegrable_finsetSum fun k hk ↦
        intervalIntegrable_finsetSum fun ℓ hℓ ↦ hint_ct j hj k hk ℓ hℓ),
    intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum hint_sq,
    intervalIntegral_lucas_cross_eq hprod hf hαβ.le hIcc hzero hint_ct,
    sum_lucas_reindexing n (fun j k m ↦
      ∫ x in α..β, (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
        iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x *
        iteratedDeriv m f x ^ 2),
    ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hint_in : ∀ j ∈ Finset.Iic m, ∀ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
      IntervalIntegrable
        (fun x ↦ (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x *
          iteratedDeriv m f x ^ 2) volume α β := by
    intro j hj k hk
    rw [Finset.mem_Iic] at hj; rw [Finset.mem_Icc] at hk
    have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (le_max_left _ _) hk.1)
    exact ((continuousOn_const.mul
      ((continuousOn_iteratedDeriv_of_isOpen hU (hprod j k hjk hk.2) (by omega)).mono hIcc)).mul
      (((contDiff_infty_iteratedDeriv hf m).continuous.pow 2).continuousOn)
      ).intervalIntegrable_of_Icc hαβ.le
  have hpull :
      -(∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
          ∫ x in α..β, (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
            iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x *
            iteratedDeriv m f x ^ 2) =
        ∫ x in α..β, -(∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
          (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
            iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x *
            iteratedDeriv m f x ^ 2) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum
      (fun j hj ↦ intervalIntegrable_finsetSum fun k hk ↦ hint_in j hj k hk)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      (intervalIntegral.integral_finsetSum fun k hk ↦ hint_in j hj k hk).symm
  have hint_m1 : IntervalIntegrable
      (fun x ↦ -(coeff m x ^ 2 * iteratedDeriv m f x ^ 2)) volume α β := (hint_sq m hm).neg
  have hint_m2 : IntervalIntegrable
      (fun x ↦ -∑ j ∈ Finset.Iic m, ∑ k ∈ Finset.Icc (max (j + 1) (2 * m - j)) n,
        (-1 : ℝ) ^ (k - j) * (lucasDerivCoeff (k - j) (m - j) : ℝ) *
          iteratedDeriv (k + j - 2 * m) (fun y ↦ coeff j y * coeff k y) x *
          iteratedDeriv m f x ^ 2) volume α β :=
    (intervalIntegrable_finsetSum fun j hj ↦
      intervalIntegrable_finsetSum fun k hk ↦ hint_in j hj k hk).neg
  rw [← intervalIntegral.integral_neg, hpull, ← intervalIntegral.integral_add hint_m1 hint_m2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [factorizationCoeff_def, sub_eq_add_neg, add_mul, neg_mul, neg_mul, Finset.sum_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact `L²` remainder identity: for `a < b`, real coefficients `coeff` with `coeff m` continuous
on `(a, b)` (`0 ≤ m ≤ n`) and `coeff j * coeff k ∈ C^{k - j}((a, b))` (`0 ≤ j < k ≤ n`), and smooth
compactly supported `f : ℝ → 𝕜` (`tsupport f ⊆ (a, b)`),
`∫_{(a, b)} ‖a_n f^{(n)}‖^2 - ∑_{m = 0}^{n - 1} ∫_{(a, b)} c_{n, m} ‖f^{(m)}‖^2 =
∫_{(a, b)} ‖T f‖^2`. -/
theorem integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    (∫ x in erealOpenInterval a b, ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2) -
        ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * ‖iteratedDeriv m f x‖ ^ 2 =
      ∫ x in erealOpenInterval a b, ‖diffOp n coeff f x‖ ^ 2 := by
  let f₁ : ℝ → ℝ := fun x ↦ RCLike.re (f x)
  let f₂ : ℝ → ℝ := fun x ↦ RCLike.im (f x)
  have hf₁ : ContDiff ℝ ∞ f₁ := (RCLike.reCLM (K := 𝕜)).contDiff.comp hf
  have hf₂ : ContDiff ℝ ∞ f₂ := (RCLike.imCLM (K := 𝕜)).contDiff.comp hf
  have hsupp₁ : HasCompactSupport f₁ := hsupp.comp_left (map_zero (RCLike.reCLM (K := 𝕜)))
  have hsupp₂ : HasCompactSupport f₂ := hsupp.comp_left (map_zero (RCLike.imCLM (K := 𝕜)))
  have ht₁ : tsupport f₁ ⊆ erealOpenInterval a b :=
    (tsupport_comp_subset (map_zero (RCLike.reCLM (K := 𝕜))) f).trans ht
  have ht₂ : tsupport f₂ ⊆ erealOpenInterval a b :=
    (tsupport_comp_subset (map_zero (RCLike.imCLM (K := 𝕜))) f).trans ht
  have h_re := integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq_real hab hcont hprod
    hf₁ hsupp₁ ht₁
  have h_im := integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq_real hab hcont hprod
    hf₂ hsupp₂ ht₂
  have hderiv_re : ∀ k x, iteratedDeriv k f₁ x = RCLike.re (iteratedDeriv k f x) := fun k x ↦
    iteratedDeriv_comp_clm (RCLike.reCLM (K := 𝕜)) isOpen_univ
      (hf.contDiffOn.of_le (by simp)) (Set.mem_univ x) (k := k)
  have hderiv_im : ∀ k x, iteratedDeriv k f₂ x = RCLike.im (iteratedDeriv k f x) := fun k x ↦
    iteratedDeriv_comp_clm (RCLike.imCLM (K := 𝕜)) isOpen_univ
      (hf.contDiffOn.of_le (by simp)) (Set.mem_univ x) (k := k)
  have hnorm_deriv : ∀ m x, ‖iteratedDeriv m f x‖ ^ 2 =
      iteratedDeriv m f₁ x ^ 2 + iteratedDeriv m f₂ x ^ 2 := fun m x ↦ by
    rw [hderiv_re, hderiv_im, RCLike.norm_sq_eq_def]; ring
  have hnorm_top : ∀ x, ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2 =
      (coeff n x * iteratedDeriv n f₁ x) ^ 2 + (coeff n x * iteratedDeriv n f₂ x) ^ 2 := fun x ↦ by
    rw [← RCLike.real_smul_eq_coe_mul, RCLike.norm_sq_eq_def, RCLike.smul_re, RCLike.smul_im,
      hderiv_re, hderiv_im]
    ring
  have hnorm_op : ∀ x, ‖diffOp n coeff f x‖ ^ 2 =
      diffOp n coeff f₁ x ^ 2 + diffOp n coeff f₂ x ^ 2 := fun x ↦ by
    have hre_op : RCLike.re (diffOp n coeff f x) = diffOp n coeff f₁ x := by
      rw [diffOp_apply, diffOp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, hderiv_re]; simp
    have him_op : RCLike.im (diffOp n coeff f x) = diffOp n coeff f₂ x := by
      rw [diffOp_apply, diffOp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_im, hderiv_im]; simp
    rw [RCLike.norm_sq_eq_def, ← sq, ← sq, hre_op, him_op]
  have hint_top₁ : IntegrableOn (fun x ↦ (coeff n x * iteratedDeriv n f₁ x) ^ 2)
      (erealOpenInterval a b) := by
    simpa [Real.norm_eq_abs, ← abs_mul, sq_abs] using
      integrableOn_mul_iteratedDeriv_norm_sq (𝕜 := ℝ) (hcont n le_rfl) n hf₁ hsupp₁ ht₁
  have hint_top₂ : IntegrableOn (fun x ↦ (coeff n x * iteratedDeriv n f₂ x) ^ 2)
      (erealOpenInterval a b) := by
    simpa [Real.norm_eq_abs, ← abs_mul, sq_abs] using
      integrableOn_mul_iteratedDeriv_norm_sq (𝕜 := ℝ) (hcont n le_rfl) n hf₂ hsupp₂ ht₂
  have hint_op₁ : IntegrableOn (fun x ↦ diffOp n coeff f₁ x ^ 2) (erealOpenInterval a b) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      integrableOn_diffOp_norm_sq (𝕜 := ℝ) hcont hf₁ hsupp₁ ht₁
  have hint_op₂ : IntegrableOn (fun x ↦ diffOp n coeff f₂ x ^ 2) (erealOpenInterval a b) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      integrableOn_diffOp_norm_sq (𝕜 := ℝ) hcont hf₂ hsupp₂ ht₂
  simp_rw [hnorm_top, hnorm_deriv, hnorm_op, mul_add]
  rw [integral_add hint_top₁ hint_top₂, integral_add hint_op₁ hint_op₂]
  have hsum_split :
      (∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * iteratedDeriv m f₁ x ^ 2 +
              factorizationCoeff n coeff m x * iteratedDeriv m f₂ x ^ 2) =
        (∑ m ∈ Finset.range n,
            ∫ x in erealOpenInterval a b,
              factorizationCoeff n coeff m x * iteratedDeriv m f₁ x ^ 2) +
          ∑ m ∈ Finset.range n,
            ∫ x in erealOpenInterval a b,
              factorizationCoeff n coeff m x * iteratedDeriv m f₂ x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hm1 : IntegrableOn
        (fun x ↦ factorizationCoeff n coeff m x * iteratedDeriv m f₁ x ^ 2)
        (erealOpenInterval a b) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq (𝕜 := ℝ)
          (by omega) hcont hprod hf₁ hsupp₁ ht₁
    have hm2 : IntegrableOn
        (fun x ↦ factorizationCoeff n coeff m x * iteratedDeriv m f₂ x ^ 2)
        (erealOpenInterval a b) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq (𝕜 := ℝ)
          (by omega) hcont hprod hf₂ hsupp₂ ht₂
    exact integral_add hm1 hm2
  rw [hsum_split]; linarith

/-- Higher-order integral inequality for `[RCLike 𝕜]`-valued smooth compactly supported functions:
if `a < b`, `coeff m` is continuous on `(a, b)` for `0 ≤ m ≤ n`, and `coeff j * coeff k` is
`C^{k - j}` on `(a, b)` for `0 ≤ j < k ≤ n`, then every smooth compactly supported `f : ℝ → 𝕜`
with `tsupport f ⊆ (a, b)` satisfies
`∑_{m = 0}^{n - 1} ∫_{(a, b)} c_{n, m} ‖f^{(m)}‖^2 ≤ ∫_{(a, b)} ‖a_n f^{(n)}‖^2`. -/
theorem integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    ∑ m ∈ Finset.range n,
        ∫ x in erealOpenInterval a b,
          factorizationCoeff n coeff m x * ‖iteratedDeriv m f x‖ ^ 2 ≤
      ∫ x in erealOpenInterval a b,
        ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2 := by
  have hrem := integral_mul_iteratedDeriv_sq_sub_sum_factorizationCoeff_eq hab hcont hprod
    hf hsupp ht
  have hnn := integral_diffOp_norm_sq_nonneg a b n coeff f
  linarith

/-- Higher-order integral inequality on bundled complex test functions `f ∈ 𝓓(erealOpens a b, ℂ)`:
for `a < b`, real coefficients `coeff m ∈ C((a, b))` (`0 ≤ m ≤ n`) with products
`coeff j * coeff k ∈ C^{k - j}((a, b))` (`0 ≤ j < k ≤ n`),
`∑_{m = 0}^{n - 1} ∫_{(a, b)} c_{n, m} ‖f^{(m)}‖^2 ≤ ∫_{(a, b)} ‖a_n f^{(n)}‖^2`. -/
theorem integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff_testFunction
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    (f : 𝓓(erealOpens a b, ℂ)) :
    ∑ m ∈ Finset.range n,
        ∫ x in erealOpenInterval a b,
          factorizationCoeff n coeff m x * ‖iteratedDeriv m (f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in erealOpenInterval a b,
        ‖(coeff n x : ℂ) * iteratedDeriv n (f : ℝ → ℂ) x‖ ^ 2 :=
  integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff hab hcont hprod
    f.contDiff f.hasCompactSupport f.tsupport_subset

/-! ### Nonnegative refinement criterion -/

/-- Refinement criterion for `[RCLike 𝕜]`-valued smooth compactly supported functions: when
`0 ≤ c_{n, m}(x)` on `(a, b)` for all `0 ≤ m < n`, the lower-order sum is nonnegative and bounds
`∫_{(a, b)} ‖a_n(x) f^{(n)}(x)‖^2 dx` from below. -/
theorem sum_integral_factorizationCoeff_nonneg_and_le
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    (hnonneg : ∀ m < n, ∀ x ∈ erealOpenInterval a b, 0 ≤ factorizationCoeff n coeff m x)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    0 ≤ ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * ‖iteratedDeriv m f x‖ ^ 2 ∧
      ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * ‖iteratedDeriv m f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b,
          ‖(coeff n x : 𝕜) * iteratedDeriv n f x‖ ^ 2 := by
  refine ⟨Finset.sum_nonneg fun m hm ↦ ?_,
    integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff hab hcont hprod hf hsupp ht⟩
  exact setIntegral_nonneg (measurableSet_erealOpenInterval a b) fun x hx ↦
    mul_nonneg (hnonneg m (Finset.mem_range.mp hm) x hx) (sq_nonneg _)

/-- Refinement criterion for bundled test functions `f ∈ 𝓓(erealOpens a b, ℂ)`: when
`0 ≤ c_{n, m}(x)` on `(a, b)` for all `0 ≤ m < n`, the lower-order sum is nonnegative and bounds
`∫_{(a, b)} ‖a_n(x) f^{(n)}(x)‖^2 dx` from below. -/
theorem sum_integral_factorizationCoeff_nonneg_and_le_testFunction
    {a b : EReal} (hab : a < b) {n : ℕ} {coeff : ℕ → ℝ → ℝ}
    (hcont : ∀ m ≤ n, ContinuousOn (coeff m) (erealOpenInterval a b))
    (hprod : ∀ j k, j < k → k ≤ n →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b))
    (hnonneg : ∀ m < n, ∀ x ∈ erealOpenInterval a b, 0 ≤ factorizationCoeff n coeff m x)
    (f : 𝓓(erealOpens a b, ℂ)) :
    0 ≤ ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * ‖iteratedDeriv m (f : ℝ → ℂ) x‖ ^ 2 ∧
      ∑ m ∈ Finset.range n,
          ∫ x in erealOpenInterval a b,
            factorizationCoeff n coeff m x * ‖iteratedDeriv m (f : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b,
          ‖(coeff n x : ℂ) * iteratedDeriv n (f : ℝ → ℂ) x‖ ^ 2 :=
  sum_integral_factorizationCoeff_nonneg_and_le hab hcont hprod hnonneg
    f.contDiff f.hasCompactSupport f.tsupport_subset

/-! ### First-order (`n = 1`), Cole–Hopf Sturm–Liouville, and second-order (`n = 2`) entrypoints -/

/-- First-order (`n = 1`) factorization inequality on `erealOpenInterval a b`: if `a_0` and `a_1`
are continuous on `(a, b)` and `a_0 a_1 ∈ C^1((a, b))`, then for every smooth compactly supported
`f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)`, both integrals are finite and
`∫_{(a, b)} (-a_0(x)^2 + (a_0 a_1)'(x)) ‖f(x)‖^2 dx ≤ ∫_{(a, b)} a_1(x)^2 ‖f'(x)‖^2 dx`. -/
theorem integral_first_order_factorization_le
    {a b : EReal} (hab : a < b) {a₀ a₁ : ℝ → ℝ}
    (ha₀ : ContinuousOn a₀ (erealOpenInterval a b))
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (hprod : ContDiffOn ℝ 1 (fun x ↦ a₀ x * a₁ x) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn
        (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2)
        (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b,
          (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  let coeff : ℕ → ℝ → ℝ := fun m ↦ if m = 0 then a₀ else a₁
  have hcont : ∀ m ≤ 1, ContinuousOn (coeff m) (erealOpenInterval a b) := fun m hm ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> assumption
  have hprod' : ∀ (j k : ℕ), j < k → k ≤ 1 →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b) := by
    intro j k hjk hk
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 1 := by omega
    exact hprod
  have hnorm_rhs : (fun x ↦ ‖(coeff 1 x : 𝕜) * iteratedDeriv 1 f x‖ ^ 2) =
      fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
    ext x; simp [coeff, iteratedDeriv_one, norm_mul, mul_pow, sq_abs]
  have h_lhs_eq : (fun x ↦ factorizationCoeff 1 coeff 0 x * ‖iteratedDeriv 0 f x‖ ^ 2) =
      fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2 := by ext x; simp [coeff]
  have hint0 := integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq (n := 1) (m := 0)
    (by omega) hcont hprod' hf hsupp ht
  have hint1 := integrableOn_mul_iteratedDeriv_norm_sq (c := coeff 1) (hcont 1 le_rfl) 1
    hf hsupp ht
  have hineq := integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff hab hcont hprod'
    hf hsupp ht
  rw [Finset.sum_range_one, h_lhs_eq, hnorm_rhs] at hineq
  rw [h_lhs_eq] at hint0; rw [hnorm_rhs] at hint1
  exact ⟨hint0, hint1, hineq⟩

/-- Cole–Hopf transformation from a nonvanishing Sturm–Liouville solution `-(a_1^2 u')' - g u = 0`
on `erealOpenInterval a b` to the first-order Riccati equation `-a_0^2 + (a_0 a_1)' = g`: defining
`a_0(x) = -a_1(x) (u'(x) / u(x))` yields `a_0` continuous on `(a, b)`, `a_0 a_1 ∈ C^1((a, b))`, and
`-a_0(x)^2 + (a_0 a_1)'(x) = g(x)` at every `x ∈ (a, b)`. -/
theorem coleHopf_sturmLiouville_riccati
    {a b : EReal} {a₁ g u : ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (hg : ContinuousOn g (erealOpenInterval a b))
    (hu : ContDiffOn ℝ 1 u (erealOpenInterval a b))
    (hu_ne : ∀ x ∈ erealOpenInterval a b, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (erealOpenInterval a b))
    (hode : ∀ x ∈ erealOpenInterval a b,
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0) :
    ContinuousOn (fun x ↦ -a₁ x * (deriv u x / u x)) (erealOpenInterval a b) ∧
      ContDiffOn ℝ 1 (fun x ↦ (-a₁ x * (deriv u x / u x)) * a₁ x) (erealOpenInterval a b) ∧
      ∀ x ∈ erealOpenInterval a b,
        -(-a₁ x * (deriv u x / u x)) ^ 2 +
          deriv (fun y ↦ (-a₁ y * (deriv u y / u y)) * a₁ y) x = g x := by
  have hU := isOpen_erealOpenInterval a b
  let w : ℝ → ℝ := fun x ↦ a₁ x ^ 2 * deriv u x
  have ha₀_cont : ContinuousOn (fun x ↦ -a₁ x * (deriv u x / u x)) (erealOpenInterval a b) :=
    ha₁.neg.mul ((hu.continuousOn_deriv_of_isOpen hU le_rfl).div hu.continuousOn hu_ne)
  have hdw_eq : ∀ x ∈ erealOpenInterval a b, deriv w x = -g x * u x := fun x hx ↦ by
    linarith [hode x hx]
  have hw_cd : ContDiffOn ℝ 1 w (erealOpenInterval a b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr ((hg.neg.mul hu.continuousOn).congr hdw_eq)⟩
  have hprod_eq : (fun x ↦ (-a₁ x * (deriv u x / u x)) * a₁ x) = fun x ↦ -w x / u x := by
    ext x; dsimp [w]; ring
  refine ⟨ha₀_cont, hprod_eq ▸ hw_cd.neg.div hu hu_ne, fun x hx ↦ ?_⟩
  have hnhds := hU.mem_nhds hx
  have hw_has : HasDerivAt w (deriv w x) x := ((hdiff x hx).differentiableAt hnhds).hasDerivAt
  have hu_has : HasDerivAt u (deriv u x) x :=
    ((hu.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hquot : deriv (fun y ↦ (-a₁ y * (deriv u y / u y)) * a₁ y) x =
      (-deriv w x * u x - -w x * deriv u x) / u x ^ 2 := by
    rw [hprod_eq]; exact (hw_has.neg.div hu_has (hu_ne x hx)).deriv
  rw [hquot, hdw_eq x hx]
  have hux : u x ≠ 0 := hu_ne x hx
  dsimp [w]; field_simp [hux]; ring

/-- First-order Sturm–Liouville integral inequality via the Cole–Hopf reduction: if `u` is a
nonvanishing `C^1` solution of `-(a_1^2 u')' - g u = 0` on `erealOpenInterval a b` (`a < b`) with
`a_1, g` continuous on `(a, b)` and `a_1^2 u'` differentiable on `(a, b)`, then every smooth
compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)` satisfies
`∫_{(a, b)} g(x) ‖f(x)‖^2 dx ≤ ∫_{(a, b)} a_1(x)^2 ‖f'(x)‖^2 dx` with both integrals finite. -/
theorem integral_first_order_of_sturmLiouville
    {a b : EReal} (hab : a < b) {a₁ g u : ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (hg : ContinuousOn g (erealOpenInterval a b))
    (hu : ContDiffOn ℝ 1 u (erealOpenInterval a b))
    (hu_ne : ∀ x ∈ erealOpenInterval a b, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (erealOpenInterval a b))
    (hode : ∀ x ∈ erealOpenInterval a b,
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, g x * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  obtain ⟨ha₀_cont, hprod_cd, hriccati⟩ :=
    coleHopf_sturmLiouville_riccati ha₁ hg hu hu_ne hdiff hode
  obtain ⟨hint_lhs, hint_rhs, hineq⟩ :=
    integral_first_order_factorization_le hab ha₀_cont ha₁ hprod_cd hf hsupp ht
  have hcongr_fun : Set.EqOn
      (fun x ↦ (-(-a₁ x * (deriv u x / u x)) ^ 2 +
        deriv (fun y ↦ (-a₁ y * (deriv u y / u y)) * a₁ y) x) * ‖f x‖ ^ 2)
      (fun x ↦ g x * ‖f x‖ ^ 2)
      (erealOpenInterval a b) := fun x hx ↦ by dsimp only; rw [hriccati x hx]
  refine ⟨hint_lhs.congr_fun hcongr_fun (measurableSet_erealOpenInterval a b), hint_rhs, ?_⟩
  rwa [setIntegral_congr_fun (measurableSet_erealOpenInterval a b) hcongr_fun] at hineq

/-- Second-order (`n = 2`) factorization inequality on `erealOpenInterval a b`: if `a_0, a_1, a_2`
are continuous on `(a, b)` with `a_0 a_1, a_1 a_2 ∈ C^1((a, b))` and `a_0 a_2 ∈ C^2((a, b))`, then
for every smooth compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)`, all three integrals
are finite and
`∫_{(a, b)} (-a_1^2 + (a_1 a_2)' + 2 a_0 a_2) ‖f'‖^2 +
∫_{(a, b)} (-a_0^2 + (a_0 a_1)' - (a_0 a_2)'') ‖f‖^2 ≤ ∫_{(a, b)} a_2^2 ‖f''‖^2`. -/
theorem integral_second_order_factorization_le
    {a b : EReal} (hab : a < b) {a₀ a₁ a₂ : ℝ → ℝ}
    (ha₀ : ContinuousOn a₀ (erealOpenInterval a b))
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (ha₂ : ContinuousOn a₂ (erealOpenInterval a b))
    (h01 : ContDiffOn ℝ 1 (fun x ↦ a₀ x * a₁ x) (erealOpenInterval a b))
    (h12 : ContDiffOn ℝ 1 (fun x ↦ a₁ x * a₂ x) (erealOpenInterval a b))
    (h02 : ContDiffOn ℝ 2 (fun x ↦ a₀ x * a₂ x) (erealOpenInterval a b))
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn
        (fun x ↦ (-a₁ x ^ 2 + deriv (fun y ↦ a₁ y * a₂ y) x + 2 * a₀ x * a₂ x) * ‖deriv f x‖ ^ 2)
        (erealOpenInterval a b) ∧
      IntegrableOn
        (fun x ↦
          (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x - iteratedDeriv 2 (fun y ↦ a₀ y * a₂ y) x) *
            ‖f x‖ ^ 2)
        (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₂ x ^ 2 * ‖iteratedDeriv 2 f x‖ ^ 2) (erealOpenInterval a b) ∧
      (∫ x in erealOpenInterval a b,
          (-a₁ x ^ 2 + deriv (fun y ↦ a₁ y * a₂ y) x + 2 * a₀ x * a₂ x) * ‖deriv f x‖ ^ 2) +
        (∫ x in erealOpenInterval a b,
          (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x - iteratedDeriv 2 (fun y ↦ a₀ y * a₂ y) x) *
            ‖f x‖ ^ 2) ≤
        ∫ x in erealOpenInterval a b, a₂ x ^ 2 * ‖iteratedDeriv 2 f x‖ ^ 2 := by
  let coeff : ℕ → ℝ → ℝ := fun m ↦ match m with | 0 => a₀ | 1 => a₁ | _ => a₂
  have hcont : ∀ m ≤ 2, ContinuousOn (coeff m) (erealOpenInterval a b) := by
    intro m hm
    match m with
    | 0 => exact ha₀
    | 1 => exact ha₁
    | 2 => exact ha₂
    | m + 3 => omega
  have hprod : ∀ (j k : ℕ), j < k → k ≤ 2 →
      ContDiffOn ℝ (k - j) (fun x ↦ coeff j x * coeff k x) (erealOpenInterval a b) := by
    intro j k hjk hk
    match j, k with
    | 0, 1 => exact h01
    | 1, 2 => exact h12
    | 0, 2 => exact h02
    | _, 0 => omega
    | j + 1, 1 => omega
    | j + 2, 2 => omega
    | _, k + 3 => omega
  have hc0 : (fun x ↦ factorizationCoeff 2 coeff 0 x * ‖iteratedDeriv 0 f x‖ ^ 2) =
      fun x ↦
        (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x - iteratedDeriv 2 (fun y ↦ a₀ y * a₂ y) x) *
          ‖f x‖ ^ 2 := by ext x; simp [coeff]
  have hc1 : (fun x ↦ factorizationCoeff 2 coeff 1 x * ‖iteratedDeriv 1 f x‖ ^ 2) =
      fun x ↦
        (-a₁ x ^ 2 + deriv (fun y ↦ a₁ y * a₂ y) x + 2 * a₀ x * a₂ x) * ‖deriv f x‖ ^ 2 := by
    ext x; simp only [factorizationCoeff_two_one, iteratedDeriv_one, coeff]; ring
  have hnorm_rhs : (fun x ↦ ‖(coeff 2 x : 𝕜) * iteratedDeriv 2 f x‖ ^ 2) =
      fun x ↦ a₂ x ^ 2 * ‖iteratedDeriv 2 f x‖ ^ 2 := by
    ext x; simp [coeff, norm_mul, mul_pow, sq_abs]
  have hint0 := integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq (n := 2) (m := 0)
    (by omega) hcont hprod hf hsupp ht
  have hint1 := integrableOn_factorizationCoeff_mul_iteratedDeriv_norm_sq (n := 2) (m := 1)
    (by omega) hcont hprod hf hsupp ht
  have hint2 := integrableOn_mul_iteratedDeriv_norm_sq (c := coeff 2) (hcont 2 le_rfl) 2
    hf hsupp ht
  have hineq := integral_mul_iteratedDeriv_sq_ge_sum_factorizationCoeff hab hcont hprod
    hf hsupp ht
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hnorm_rhs] at hineq
  rw [hc0] at hint0; rw [hc1] at hint1; rw [hnorm_rhs] at hint2
  exact ⟨hint1, hint0, hint2, by linarith⟩

end Papers.arxiv_2509_14513
