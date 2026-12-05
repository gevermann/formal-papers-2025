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

public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_06028.AsymptoticCoeff
public import Papers.arxiv_2505_06028.AsymptoticCoeffOne
public import Papers.arxiv_2505_06028.AsymptoticExpansion
public import Papers.arxiv_2505_06028.CultureApplications
public import Papers.arxiv_2505_06028.Defs
public import Papers.arxiv_2505_06028.GICAsymptotics
public import Papers.arxiv_2505_06028.ImpartialProps
public import Papers.arxiv_2505_06028.SaddlePointExistence
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General Asymptotic Expansions and Impartial Culture Error Term (`arXiv:2505.06028`, Section 8)

Formalizes Section 8 (`\label{sec_error-terms}`, `arxiv.tex` lines 1497–1545) and Appendix C.1
(`arxiv.tex` lines 4649–4653):

- `Culture.alphaWinnerProb_asymptExpansion`: the all-orders $n^{-k/2}$ asymptotic expansion for
  `C.alphaWinnerProb α n` whenever $\bm{\alpha} \in (0, 1)^{m-1}$ and the saddle point satisfies
  $\zeta_j \le 1$ for all $j$, with bounded coefficients $a_{k,n}$ depending on $n$ only through
  the bounded deviation $\lceil \bm{\beta} n \rceil - \bm{1} - \bm{\beta} n$, and odd-$k$
  vanishing in the subcritical regime $\mathcal{C} = \emptyset$.
- `impartialCulture_condorcetWinnerProb_asymptExpansion_one`
  (Theorem 10): under Impartial Culture with $m \ge 1$ candidates,
  $\mathbb{P}_{\mathrm{IC}}(m\text{ is CW}) = a_0 + a_{1,n} n^{-1/2} + \mathcal{O}(n^{-1})$,
  where $a_{1,n} = 0$ if $n$ is odd and
  $a_{1,n} = -\frac{6}{m+1} \frac{1}{\sqrt{(2\pi)^{m-1}\det\mathcal{H}_K(\bm{0})}}
  \int_{(0,+\infty)^{m-1}} (\bm{1}^{\mathsf{T}}\bm{u})
  e^{-\bm{u}^{\mathsf{T}}\mathcal{H}_K(\bm{0})^{-1}\bm{u}/2}\,d\bm{u}$ if $n$ is even.
- Non-vacuity witness `nonvacuous_generic_culture_and_boundary_saddle`: witnesses that `Culture m`
  with `[C.IsGeneric]` and `DoesNotTendToInfOnBoundary` is inhabited by a non-trivial $m = 3$
  culture with strict interior saddle point $\bm{\zeta} \in (0, 1]^2$.

## Main declarations

- `Culture.alphaWinnerProb_asymptExpansion`: Section 8 general GIC asymptotic expansion
  (`arxiv.tex`, lines 1497–1511).
- `impartialCulture_errorCoeff_odd`, `impartialCulture_errorCoeff_even`: parity formulas for the
  first-order error coefficient $a_{1,n}$ under Impartial Culture.
- `impartialCulture_condorcetWinnerProb_asymptExpansion_one`: Theorem 10
  (`\label{th_IC_error_term}`, `arxiv.tex`, lines 1516–1545).
- `nonvacuous_generic_culture_and_boundary_saddle`: joint non-vacuity witness.

## Source correspondence

- `arxiv.tex`:
  - Section 8 (`\label{sec_error-terms}`, lines 1497–1545).
  - Appendix C.1 (`\label{sec_constants_IC}`, lines 4649–4653).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 1. General GIC Asymptotic Expansion (Section 8, `arxiv.tex` lines 1497–1511) -/

private lemma isBigO_alphaThresholdIndex_one {m : ℕ} (α : Fin (m - 1) → ℝ)
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) (j : Fin (m - 1)) :
    (fun n : ℕ ↦ (alphaThresholdIndex α n j : ℝ) - complementThreshold α j * (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < complementThreshold α j * (n : ℝ) :=
    mul_pos (by rw [complementThreshold_apply]; linarith [(hα j).2]) hn_pos
  have hceil_pos : 0 < ⌈complementThreshold α j * (n : ℝ)⌉ := Int.ceil_pos.mpr hx_pos
  have hcast : (alphaThresholdIndex α n j : ℝ) =
      (⌈complementThreshold α j * (n : ℝ)⌉ : ℝ) - 1 := by
    rw [alphaThresholdIndex_apply]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Int.le_ceil (complementThreshold α j * (n : ℝ))],
    by linarith [Int.ceil_lt_add_one (complementThreshold α j * (n : ℝ))]⟩

private lemma mem_logConvDomain_charSeries {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) : t ∈ C.charSeries.logConvDomain := by
  rw [Culture.charSeries_def, MvPowerSeries.logConvDomain_coe_mvPolynomial]
  exact Set.mem_univ t

namespace Culture

/-- Section 8 general GIC asymptotic expansion (`arxiv.tex`, lines 1497–1511): for any generic
culture $C$, $\bm{\alpha} \in (0, 1)^{m-1}$ with saddle point $\bm{\zeta} \le \bm{1}$, and
$r \ge 1$, `C.alphaWinnerProb α n` admits an order-$r$ expansion in powers of $n^{-1/2}$ with
explicit bounded coefficients $a_{k,n}$ depending on $n$ only through the bounded deviation vector
$\lceil \bm{\beta} n \rceil - \bm{1} - \bm{\beta} n$, vanishing for odd $k$ whenever
$\mathcal{C} = \emptyset$. -/
theorem alphaWinnerProb_asymptExpansion {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    let S := MvPowerSeries.subcriticalSet τ
    let H := C.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    let dvec : ℕ → Fin (m - 1) → ℝ := fun n j ↦
      (alphaThresholdIndex α n j : ℝ) - complementThreshold α j * (n : ℝ)
    ∃ a : ℕ → (Fin (m - 1) → ℝ) → ℝ,
      (∀ k : ℕ, ∃ C_k ≥ 0, ∀ᶠ n : ℕ in atTop, |a k (dvec n)| ≤ C_k) ∧
      (∀ d : Fin (m - 1) → ℝ, a 0 d =
        (1 / ∏ j ∈ S, (1 - ζ j)) *
          (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
          MvPowerSeries.gaussianOrthantIntegral M) ∧
      (MvPowerSeries.criticalSet τ = ∅ → ∀ k : ℕ, Odd k → ∀ d : Fin (m - 1) → ℝ, a k d = 0) ∧
      ((fun n : ℕ ↦
        C.alphaWinnerProb α n -
          (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (alphaThresholdIndex α n j)) *
            (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) *
            ∑ k ∈ Finset.range r, a k (dvec n) * (n : ℝ) ^ (-(k : ℝ) / 2)) =O[atTop]
        (fun n : ℕ ↦
          (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (alphaThresholdIndex α n j)) *
            (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2))) := by
  intro τ ζ S H M dvec
  have hτ_mem : τ ∈ C.charSeries.logConvDomain := mem_logConvDomain_charSeries C τ
  have hτ_grad : C.charSeries.cumulantGrad τ = complementThreshold α := by
    rw [← Culture.cumulantGrad_def]
    exact C.cumulantGrad_logSaddlePoint hα
  have hζ_le : ∀ j : Fin (m - 1), Real.exp (τ j) ≤ 1 := fun j ↦ by
    simpa [τ, Culture.saddlePoint_apply] using hle j
  have h1_conv : (1 : MvPowerSeries (Fin (m - 1)) ℝ).ConvergesNear (Real.expVec τ) := by
    rw [← MvPolynomial.coe_one]
    exact MvPowerSeries.convergesNear_coe_mvPolynomial 1 _
  have h1_eval : (1 : MvPowerSeries (Fin (m - 1)) ℝ).evalReal (Real.expVec τ) = 1 := by
    rw [← MvPolynomial.coe_one, MvPowerSeries.evalReal_coe_mvPolynomial, map_one]
  obtain ⟨a, ha_bd, ha0, ha_odd, hexp⟩ := asymptExpansion_exists
    (B := C.charSeries) (A := (1 : MvPowerSeries (Fin (m - 1)) ℝ))
    C.hasFullRank_charSeries C.isAperiodic_charSeries hτ_mem hτ_grad hζ_le h1_conv hr
    (isBigO_alphaThresholdIndex_one α hα)
  have ha0' : ∀ d : Fin (m - 1) → ℝ, a 0 d =
      (1 / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M := fun d ↦ by
    simpa [ζ, S, H, M, Culture.saddlePoint_def, Culture.cumulantHessian_def, h1_eval] using ha0 d
  have hprod_eq : ∀ n : ℕ,
      (∏ j : Fin (m - 1), Real.expVec τ j ^ (alphaThresholdIndex α n j)) =
        ∏ j ∈ S, ζ j ^ (alphaThresholdIndex α n j) := fun n ↦ by
    rw [← Culture.saddlePoint_def]
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have hj_not : ¬ Real.exp (τ j) < 1 := by
      simpa [S, MvPowerSeries.mem_subcriticalSet_iff] using hjS
    have hj_eq : C.saddlePoint α j = 1 :=
      le_antisymm (hle j) (not_lt.mp (by simpa [τ, Culture.saddlePoint_apply] using hj_not))
    dsimp only [ζ]
    rw [hj_eq, one_pow]
  refine ⟨a, ha_bd, ha0', ha_odd, ?_⟩
  refine hexp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  · dsimp only
    rw [C.alphaWinnerProb_eq_coeff_divProdOneSub hα hn, one_mul, hprod_eq n,
      ← Culture.saddlePoint_def]
  · dsimp only
    rw [hprod_eq n, ← Culture.saddlePoint_def]

end Culture

/-! ### 2. Impartial Culture First-Order Error Term (Theorem 10) -/

private lemma padFromCritical_univ_eq {d : ℕ} (τ : Fin d → ℝ)
    (hC : ∀ j : Fin d, j ∈ MvPowerSeries.criticalSet τ) (u : Fin d → ℝ) :
    MvPowerSeries.padFromCritical τ (fun x : MvPowerSeries.criticalSet τ ↦ u x.1) = u := by
  ext j
  exact MvPowerSeries.padFromCritical_of_mem τ _ (hC j)

private lemma impartialCulture_dvec_odd {m n : ℕ} (hn_odd : Odd n) (j : Fin (m - 1)) :
    (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
      complementThreshold (condorcetThreshold m) j * (n : ℝ) = -(1 / 2 : ℝ) := by
  rcases hn_odd with ⟨q, rfl⟩
  have hpos : (0 : ℝ) < (2 * q + 1 : ℕ) / 2 := by positivity
  have hval : complementThreshold (condorcetThreshold m) j * ((2 * q + 1 : ℕ) : ℝ) =
      ((2 * q + 1 : ℕ) : ℝ) / 2 := by
    rw [complementThreshold_condorcetThreshold, condorcetThreshold_apply]; ring
  have hceil : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉ = (q + 1 : ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have htoNat : Int.toNat (⌈complementThreshold (condorcetThreshold m) j *
      ((2 * q + 1 : ℕ) : ℝ)⌉ - 1) = q := by
    rw [hval, hceil]
    omega
  rw [alphaThresholdIndex_apply, htoNat, hval]
  push_cast
  ring

private lemma impartialCulture_dvec_even {m k : ℕ} (hk : 1 ≤ 2 * k) (j : Fin (m - 1)) :
    (alphaThresholdIndex (condorcetThreshold m) (2 * k) j : ℝ) -
      complementThreshold (condorcetThreshold m) j * ((2 * k : ℕ) : ℝ) = -1 := by
  have hk_pos : 1 ≤ k := by omega
  have hval : complementThreshold (condorcetThreshold m) j * ((2 * k : ℕ) : ℝ) = (k : ℝ) := by
    rw [complementThreshold_condorcetThreshold, condorcetThreshold_apply]
    push_cast; ring
  have hceil : ⌈(k : ℝ)⌉ = (k : ℤ) := Int.ceil_natCast k
  have htoNat : Int.toNat (⌈complementThreshold (condorcetThreshold m) j *
      ((2 * k : ℕ) : ℝ)⌉ - 1) = k - 1 := by
    rw [hval, hceil]
    omega
  rw [alphaThresholdIndex_apply, htoNat, hval]
  rw [Nat.cast_sub hk_pos, Nat.cast_one]
  ring

/-- Odd-$n$ vanishing of the first-order asymptotic error coefficient $a_{1,n}$ under Impartial
Culture (`\label{th_IC_error_term}`, `arxiv.tex` line 1533). -/
theorem impartialCulture_errorCoeff_odd (m : ℕ) [NeZero m] {n : ℕ} (hn_odd : Odd n) :
    asymptCoeff (impartialCulture m).charSeries 1 0 1
      (fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
        complementThreshold (condorcetThreshold m) j * (n : ℝ)) = 0 := by
  let B := (impartialCulture m).charSeries
  let A : MvPowerSeries (Fin (m - 1)) ℝ := 1
  have hrank : B.HasFullRank := (impartialCulture m).hasFullRank_charSeries
  have hτ_mem : (0 : Fin (m - 1) → ℝ) ∈ B.logConvDomain :=
    mem_logConvDomain_charSeries (impartialCulture m) 0
  have hτ_grad : B.cumulantGrad 0 = condorcetThreshold m := by
    rw [← Culture.cumulantGrad_def]
    exact impartialCulture_cumulantGrad_zero m
  have hζ_le : ∀ j : Fin (m - 1), Real.exp ((0 : Fin (m - 1) → ℝ) j) ≤ 1 := fun _ ↦ by simp
  rw [asymptCoeff_one hrank hτ_mem hτ_grad hζ_le]
  have hgradA : ∀ j : Fin (m - 1), A.evalRealGrad (Real.expVec 0) j = 0 := fun j ↦ by
    rw [show A = ((1 : MvPolynomial (Fin (m - 1)) ℝ) : MvPowerSeries (Fin (m - 1)) ℝ) by
      simp [A], MvPowerSeries.evalRealGrad_coe_mvPolynomial]
    simp
  let w : Fin (m - 1) → ℝ := fun j ↦
    A.evalReal (Real.expVec 0) * (singularityShiftVec 0 j -
      ((alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
        complementThreshold (condorcetThreshold m) j * (n : ℝ))) +
    Real.expVec 0 j * A.evalRealGrad (Real.expVec 0) j
  have hw0 : w = 0 := by
    ext j
    have hjC : j ∈ MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) :=
      MvPowerSeries.mem_criticalSet_iff.mpr (by simp)
    dsimp only [w]
    rw [singularityShiftVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hjC h),
      impartialCulture_dvec_odd hn_odd j, hgradA j]
    simp only [Pi.zero_apply]
    ring
  have hcw0 : ∀ u : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ,
      cubicWickTransform B 0 u = 0 := fun u ↦ by
    rw [cubicWickTransform_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [impartialCulture_cumulantThirdMoment_zero m j k l, zero_mul]
  have hint0 : (∫ u : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ in
      Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
        (A.evalReal (Real.expVec 0) * cubicWickTransform B 0 u -
          dotProduct w ((B.cumulantHessian 0)⁻¹.mulVec
            (MvPowerSeries.padFromCritical 0 u))) *
          Real.exp (-(dotProduct u
            ((MvPowerSeries.criticalInvSubmatrix (B.cumulantHessian 0) 0).mulVec u)) / 2)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
    rw [hcw0 u, hw0, zero_dotProduct, mul_zero, sub_zero, zero_mul]
  change _ * _ * (∫ u : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ in
      Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
        (A.evalReal (Real.expVec 0) * cubicWickTransform B 0 u -
          dotProduct w ((B.cumulantHessian 0)⁻¹.mulVec
            (MvPowerSeries.padFromCritical 0 u))) *
          Real.exp (-(dotProduct u
            ((MvPowerSeries.criticalInvSubmatrix (B.cumulantHessian 0) 0).mulVec u)) / 2)) = 0
  rw [hint0, mul_zero]

/-- Even-$n$ formula for the first-order asymptotic error coefficient $a_{1,n}$ under Impartial
Culture (`\label{th_IC_error_term}`, `arxiv.tex` lines 1535–1541). -/
theorem impartialCulture_errorCoeff_even (m : ℕ) [NeZero m] {n : ℕ} (hn_pos : 1 ≤ n)
    (hn_even : Even n) :
    let H := (impartialCulture m).cumulantHessian 0
    asymptCoeff (impartialCulture m).charSeries 1 0 1
      (fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
        complementThreshold (condorcetThreshold m) j * (n : ℝ)) =
      -(6 / ((m : ℝ) + 1)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        ∫ u : Fin (m - 1) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          (∑ j : Fin (m - 1), u j) * Real.exp (-(dotProduct u (H⁻¹.mulVec u)) / 2) := by
  intro H
  rcases hn_even with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring] at hn_pos ⊢
  let B := (impartialCulture m).charSeries
  let A : MvPowerSeries (Fin (m - 1)) ℝ := 1
  have hrank : B.HasFullRank := (impartialCulture m).hasFullRank_charSeries
  have hτ_mem : (0 : Fin (m - 1) → ℝ) ∈ B.logConvDomain :=
    mem_logConvDomain_charSeries (impartialCulture m) 0
  have hτ_grad : B.cumulantGrad 0 = condorcetThreshold m := by
    rw [← Culture.cumulantGrad_def]
    exact impartialCulture_cumulantGrad_zero m
  have hζ_le : ∀ j : Fin (m - 1), Real.exp ((0 : Fin (m - 1) → ℝ) j) ≤ 1 := fun _ ↦ by simp
  rw [asymptCoeff_one hrank hτ_mem hτ_grad hζ_le]
  have hS : MvPowerSeries.subcriticalSet (0 : Fin (m - 1) → ℝ) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j hj ↦ by
      have := MvPowerSeries.mem_subcriticalSet_iff.mp hj
      simp at this
  have hC_mem : ∀ j : Fin (m - 1), j ∈ MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) :=
    fun j ↦ MvPowerSeries.mem_criticalSet_iff.mpr (by simp)
  have hA1 : A.evalReal (Real.expVec 0) = 1 := by
    rw [show A = ((1 : MvPolynomial (Fin (m - 1)) ℝ) : MvPowerSeries (Fin (m - 1)) ℝ) by
      simp [A], MvPowerSeries.evalReal_coe_mvPolynomial, map_one]
  have hgradA : ∀ j : Fin (m - 1), A.evalRealGrad (Real.expVec 0) j = 0 := fun j ↦ by
    rw [show A = ((1 : MvPolynomial (Fin (m - 1)) ℝ) : MvPowerSeries (Fin (m - 1)) ℝ) by
      simp [A], MvPowerSeries.evalRealGrad_coe_mvPolynomial]
    simp
  have hw_half : (fun j : Fin (m - 1) ↦
      A.evalReal (Real.expVec 0) * (singularityShiftVec 0 j -
        ((alphaThresholdIndex (condorcetThreshold m) (2 * k) j : ℝ) -
          complementThreshold (condorcetThreshold m) j * ((2 * k : ℕ) : ℝ))) +
      Real.expVec 0 j * A.evalRealGrad (Real.expVec 0) j) = fun _ ↦ (1 / 2 : ℝ) := by
    ext j
    rw [singularityShiftVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hC_mem j) h),
      impartialCulture_dvec_even hn_pos j, hA1, hgradA j]
    ring
  have hcw0 : ∀ u : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ,
      cubicWickTransform B 0 u = 0 := fun u ↦ by
    rw [cubicWickTransform_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k' _ ↦
      Finset.sum_eq_zero fun l _ ↦ ?_
    rw [impartialCulture_cumulantThirdMoment_zero m j k' l, zero_mul]
  let e : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) ≃ Fin (m - 1) :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, hC_mem j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let pe : (MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ) ≃ᵐ (Fin (m - 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m - 1) ↦ ℝ) e
  have hmp : MeasurePreserving pe volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (m - 1) ↦ ℝ) e
  have hpre : pe ⁻¹' (Set.pi Set.univ fun _ : Fin (m - 1) ↦ Set.Ioi (0 : ℝ)) =
      Set.pi Set.univ fun _ : MvPowerSeries.criticalSet (0 : Fin (m - 1) →
        ℝ) ↦ Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, pe,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    exact ⟨fun h x ↦ h x.1, fun h i ↦ h (e.symm i)⟩
  have hH_symm : Hᵀ = H := by
    dsimp only [H]
    rw [impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov]
    exact Matrix.isSymm_equicorrelatedCov (m - 1)
  have hHinv_symm : (H⁻¹)ᵀ = H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH_symm]
  have hinv_ones : H⁻¹.mulVec (fun _ : Fin (m - 1) ↦ (1 : ℝ)) =
      fun _ ↦ 12 / ((m : ℝ) + 1) := by
    dsimp only [H]
    rw [impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov, Matrix.inv_equicorrelatedCov,
      Matrix.equicorrelatedInv_mulVec_ones]
    have hm : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
      rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]; ring
    rw [hm]
  have hHB : B.cumulantHessian 0 = H := (Culture.cumulantHessian_def (impartialCulture m) 0).symm
  have hint_eq :
      (∫ u : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) → ℝ in
          Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
        (A.evalReal (Real.expVec 0) * cubicWickTransform B 0 u -
          dotProduct (fun _ ↦ (1 / 2 : ℝ))
            ((B.cumulantHessian 0)⁻¹.mulVec (MvPowerSeries.padFromCritical 0 u))) *
          Real.exp (-(dotProduct u
            ((MvPowerSeries.criticalInvSubmatrix (B.cumulantHessian 0) 0).mulVec u)) / 2)) =
      -(6 / ((m : ℝ) + 1)) *
        ∫ u : Fin (m - 1) → ℝ in Set.pi Set.univ (fun _ : Fin (m - 1) ↦ Set.Ioi (0 : ℝ)),
          (∑ j : Fin (m - 1), u j) * Real.exp (-(dotProduct u (H⁻¹.mulVec u)) / 2) := by
    rw [hHB, ← hmp.setIntegral_preimage_emb pe.measurableEmbedding
      (fun v : Fin (m - 1) → ℝ ↦
        (∑ j : Fin (m - 1), v j) * Real.exp (-(dotProduct v (H⁻¹.mulVec v)) / 2))
      (Set.pi Set.univ fun _ : Fin (m - 1) ↦ Set.Ioi (0 : ℝ)), hpre, ← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ ?_
    have hpad : MvPowerSeries.padFromCritical 0 u = pe u := by
      ext j
      rw [MvPowerSeries.padFromCritical_of_mem 0 u (hC_mem j)]
      simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e]
    have hquad : dotProduct u ((MvPowerSeries.criticalInvSubmatrix H 0).mulVec u) =
        dotProduct (pe u) (H⁻¹.mulVec (pe u)) := by
      simp only [dotProduct, Matrix.mulVec, MvPowerSeries.criticalInvSubmatrix_apply, pe,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      change ∑ i : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ), u i *
          ∑ j : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ), H⁻¹ i.1 j.1 * u j = _
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← Equiv.sum_comp e.symm]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    have hdot_lin : dotProduct (fun _ : Fin (m - 1) ↦ (1 / 2 : ℝ))
        (H⁻¹.mulVec (MvPowerSeries.padFromCritical 0 u)) =
        (6 / ((m : ℝ) + 1)) * ∑ j : Fin (m - 1), (pe u) j := by
      rw [hpad]
      change dotProduct (fun _ ↦ (1 / 2 : ℝ)) (H⁻¹.mulVec (pe u)) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHinv_symm,
        show (fun _ : Fin (m - 1) ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • fun _ ↦ (1 : ℝ) by
          ext _; simp,
        Matrix.mulVec_smul, hinv_ones, smul_dotProduct, smul_eq_mul, dotProduct]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hcw0 u, mul_zero, zero_sub, hdot_lin, hquad]
    ring
  rw [hw_half, hS, Finset.prod_empty, div_one, one_mul, hint_eq, hHB]
  ring

/-- **Theorem 10 (`\label{th_IC_error_term}`, `arxiv.tex` lines 1516–1545)**:
Under Impartial Culture with $m \ge 1$ candidates, the probability that candidate $m$ is the
Condorcet winner has asymptotic expansion
$\mathbb{P}_{\mathrm{IC}}(m\text{ is CW}) = a_0 + a_{1,n} n^{-1/2} + \mathcal{O}(n^{-1})$,
where $a_0$ is the critical orthant integral from Theorem 4 and $a_{1,n} = 0$ if $n$ is odd while
$a_{1,n} = -\frac{6}{m+1} \frac{1}{\sqrt{(2\pi)^{m-1}\det \mathcal{H}_K(\bm{0})}}
\int_{(0,+\infty)^{m-1}} (\bm{1}^{\mathsf{T}}\bm{u})
e^{-\bm{u}^{\mathsf{T}}\mathcal{H}_K(\bm{0})^{-1}\bm{u}/2}\,d\bm{u}$ if $n$ is even. -/
theorem impartialCulture_condorcetWinnerProb_asymptExpansion_one (m : ℕ) [NeZero m] :
    let H := (impartialCulture m).cumulantHessian 0
    let a₀ : ℝ := (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
      ∫ u : Fin (m - 1) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
        Real.exp (-(dotProduct u (H⁻¹.mulVec u)) / 2)
    let a₁ : ℕ → ℝ := fun n ↦ if Odd n then 0 else
      -(6 / ((m : ℝ) + 1)) * (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        ∫ u : Fin (m - 1) → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          (∑ j : Fin (m - 1), u j) * Real.exp (-(dotProduct u (H⁻¹.mulVec u)) / 2)
    (fun n : ℕ ↦
      (impartialCulture m).condorcetWinnerProb n - (a₀ + a₁ n * (n : ℝ) ^ (-(1 / 2 : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  intro H a₀ a₁
  have hα : ∀ j : Fin (m - 1), condorcetThreshold m j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    rw [condorcetThreshold_apply]; exact ⟨by norm_num, by norm_num⟩
  have hS0 : MvPowerSeries.subcriticalSet (0 : Fin (m - 1) → ℝ) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j hj ↦ by
      have := MvPowerSeries.mem_subcriticalSet_iff.mp hj
      simp at this
  have h_asympt := asymptExpansion_asymptCoeff
    (B := (impartialCulture m).charSeries) (A := (1 : MvPowerSeries (Fin (m - 1)) ℝ))
    (impartialCulture m).hasFullRank_charSeries (impartialCulture m).isAperiodic_charSeries
    (mem_logConvDomain_charSeries (impartialCulture m) 0)
    (lam := condorcetThreshold m)
    (by rw [← Culture.cumulantGrad_def]; exact impartialCulture_cumulantGrad_zero m)
    (fun _ ↦ by simp)
    (by rw [← MvPolynomial.coe_one]; exact MvPowerSeries.convergesNear_coe_mvPolynomial 1 _)
    (r := 2) (by decide)
    (κ := fun n ↦ alphaThresholdIndex (condorcetThreshold m) n)
    (fun j ↦ by
      simpa only [complementThreshold_condorcetThreshold] using
        isBigO_alphaThresholdIndex_one (condorcetThreshold m) hα j)
  refine h_asympt.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  · dsimp only
    rw [Culture.condorcetWinnerProb_def,
      (impartialCulture m).alphaWinnerProb_eq_coeff_divProdOneSub hα hn, one_mul]
    have hζ0 : Real.expVec (0 : Fin (m - 1) → ℝ) = fun _ ↦ 1 := Real.expVec_zero
    have hZ0 : (impartialCulture m).charSeries.evalReal (Real.expVec 0) = 1 := by
      rw [hζ0]; exact (impartialCulture m).evalReal_one_charSeries
    rw [hZ0, one_pow, hζ0]
    simp only [one_pow, Finset.prod_const_one, div_one, hS0, Finset.card_empty, Nat.cast_zero,
      zero_div, Real.rpow_zero, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, Nat.cast_one]
    have hsub_eq :
        (fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
          condorcetThreshold m j * (n : ℝ)) =
        fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
          complementThreshold (condorcetThreshold m) j * (n : ℝ) :=
      funext fun j ↦ by rw [complementThreshold_condorcetThreshold]
    have h0_eq : asymptCoeff (impartialCulture m).charSeries 1 0 0
        (fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
          condorcetThreshold m j * (n : ℝ)) = a₀ := by
      have hH_pos : ((impartialCulture m).charSeries.cumulantHessian 0).PosDef := by
        rw [← Culture.cumulantHessian_def,
          impartialCulture_cumulantHessian_zero_eq_equicorrelatedCov]
        exact Matrix.posDef_equicorrelatedCov (m - 1)
      rw [asymptCoeff_zero hH_pos, hS0, Finset.prod_empty, div_one, hζ0,
        show (1 : MvPowerSeries (Fin (m - 1)) ℝ).evalReal (fun _ ↦ 1) = 1 by
          rw [← MvPolynomial.coe_one, MvPowerSeries.evalReal_coe_mvPolynomial, map_one],
        one_mul, MvPowerSeries.gaussianOrthantIntegral_def]
      dsimp only [a₀, H]
      rw [Culture.cumulantHessian_def]
      congr 1
      let e : MvPowerSeries.criticalSet (0 : Fin (m - 1) → ℝ) ≃ Fin (m - 1) :=
        { toFun := Subtype.val
          invFun := fun j ↦ ⟨j, MvPowerSeries.mem_criticalSet_iff.mpr (by simp)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hM_eq : MvPowerSeries.criticalInvSubmatrix
          ((impartialCulture m).charSeries.cumulantHessian 0) 0 =
          ((impartialCulture m).charSeries.cumulantHessian 0)⁻¹.submatrix e e := by
        ext i j; simp [MvPowerSeries.criticalInvSubmatrix_apply, e]
      rw [← MvPowerSeries.gaussianOrthantIntegral_def, hM_eq,
        ← MvPowerSeries.gaussianOrthantIntegral_def]
      exact gaussianOrthantIntegral_submatrix_equiv e _
    have h1_eq : asymptCoeff (impartialCulture m).charSeries 1 0 1
        (fun j ↦ (alphaThresholdIndex (condorcetThreshold m) n j : ℝ) -
          condorcetThreshold m j * (n : ℝ)) = a₁ n := by
      rw [hsub_eq]
      by_cases hodd : Odd n
      · rw [impartialCulture_errorCoeff_odd m hodd]
        dsimp only [a₁]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
      · have hev : Even n := Nat.not_odd_iff_even.mp hodd
        rw [impartialCulture_errorCoeff_even m hn hev]
        dsimp only [a₁]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    rw [h0_eq, h1_eq]
    have hr1 : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [hr1]
  · dsimp only
    have hζ0 : Real.expVec (0 : Fin (m - 1) → ℝ) = fun _ ↦ 1 := Real.expVec_zero
    have hZ0 : (impartialCulture m).charSeries.evalReal (Real.expVec 0) = 1 := by
      rw [hζ0]; exact (impartialCulture m).evalReal_one_charSeries
    rw [hZ0, one_pow, hζ0]
    simp only [one_pow, Finset.prod_const_one, div_one, hS0, Finset.card_empty, Nat.cast_zero,
      zero_div, Real.rpow_zero, one_mul, Nat.cast_ofNat]
    norm_num

/-! ### 3. Joint Non-Vacuity Witness for Standing Hypotheses -/

/-- Unconditional non-vacuity witness showing that the standing hypotheses of the generic
asymptotic framework (`Culture m` with `[C.IsGeneric]`, $m \ge 3$, $\bm{\alpha} \in (0, 1)^{m-1}$,
`HasFullRank`, `IsAperiodic`, `DoesNotTendToInfOnBoundary`, and a non-trivial mixture of subcritical
and critical saddle-point coordinates) are simultaneously realized without degeneracy. -/
theorem nonvacuous_generic_culture_and_boundary_saddle :
    let C := impartialCulture 3
    let B := C.charSeries
    let τ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 0
    let lam := B.cumulantGrad τ
    let α : Fin 2 → ℝ := complementThreshold lam
    C.IsGeneric ∧ B.HasFullRank ∧ B.IsAperiodic ∧
      (∀ j : Fin 2, α j ∈ Set.Ioo (0 : ℝ) 1) ∧
      DoesNotTendToInfOnBoundary B.logConvDomain
        (fun t ↦ B.cumulantGF t - ∑ j : Fin 2, lam j * t j) ∧
      C.logSaddlePoint α = τ ∧
      MvPowerSeries.subcriticalSet τ = {0} ∧
      MvPowerSeries.criticalSet τ = {1} := by
  intro C B τ lam α
  have hgen : C.IsGeneric := instIsGenericImpartialCulture 3
  have hrank : B.HasFullRank := C.hasFullRank_charSeries
  have haper : B.IsAperiodic := C.isAperiodic_charSeries
  have hlam' : ∀ j : Fin 2, C.cumulantGrad τ j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨C.cumulantGrad_pos τ j, C.cumulantGrad_lt_one τ j⟩
  have hlam : ∀ j : Fin 2, lam j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    dsimp only [lam, B]
    rw [← Culture.cumulantGrad_def]
    exact hlam' j
  have hα : ∀ j : Fin 2, α j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    dsimp only [α]
    rw [complementThreshold_apply]
    exact ⟨sub_pos.mpr (hlam j).2, sub_lt_self 1 (hlam j).1⟩
  have hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin 2, lam j * t j) := by
    dsimp only [B, lam]
    rw [← Culture.cumulantGrad_def]
    exact C.doesNotTendToInfOnBoundary_charSeries hlam'
  have hτ_eq : C.logSaddlePoint α = τ := by
    symm
    refine C.eq_logSaddlePoint_of_isLogSaddlePoint ?_
    rw [isLogSaddlePoint_iff, Culture.cumulantGrad_def]
    ext j
    dsimp only [α, lam, B]
    rw [complementThreshold_apply, complementThreshold_apply]
    ring
  have hS : MvPowerSeries.subcriticalSet τ = {0} := by
    ext j; fin_cases j <;> simp [τ, Real.exp_lt_one_iff]
  have hC : MvPowerSeries.criticalSet τ = {1} := by
    ext j; fin_cases j <;> simp [τ, Real.exp_eq_one_iff]
  exact ⟨hgen, hrank, haper, hα, hbnd, hτ_eq, hS, hC⟩

end Papers.arxiv_2505_06028

end
