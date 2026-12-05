module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2506_16253.CharacteristicPoly
public import Papers.arxiv_2506_16253.HermiteRoots

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Form Small-$K$ Roots, Shifted and Scaled Regret Polynomials, and Hermite Limit

This module formalizes the closed-form small-$K$ root formulas, the shifted and $\sqrt{T}$-scaled
regret polynomials $\widehat{\mathcal{P}}_{T,K}$ and $\widetilde{\mathcal{P}}_{T,K}$, the horizon
exponent bound for $\widetilde{c}_{T,m}$, and the convergence of the normalized scaled regret
polynomial to the probabilists' Hermite polynomial $\mathrm{He}_K$ under standard Lean axioms:

1. **Closed-form roots for $K = 1, 2, 3$**: expansions of $\mathcal{P}_{T,K}(x)$, largest real
   roots $T$, $T + \sqrt{T}$, and $T + 2\sqrt{T}\cos(\frac{1}{3}\arccos(T^{-1/2}))$, and
   $\lim_{T \to \infty} (\arg\max\mathrm{Roots}(\mathcal{P}_{T,3}) - T)/\sqrt{T} = \sqrt{3}$.
2. **Shifted and scaled regret polynomials**: root-scaling equivalences and signed-Stirling
   expansions for $\widehat{\mathcal{P}}_{T,K}(x) = \mathcal{P}_{T,K}(x + T)$,
   $\widetilde{\mathcal{P}}_{T,K}(x) = \widehat{\mathcal{P}}_{T,K}(\sqrt{T}\,x)$, and
   $\widetilde{c}_{T,m}$.
3. **Horizon-exponent bound and Hermite limit**: vanishing of inner alternating Stirling sums for
   $2n < m$, restriction of $\widetilde{c}_{T,m}$ to nonpositive powers of $T$, convergence of
   $T^{-K/2}\widetilde{\mathcal{P}}_{T,K}$ to $\mathrm{He}_K$, divergence of
   $\widetilde{\mathcal{P}}_{T,2}(2) = 3T$, and
   $\lim_{T \to \infty} \arg\max\mathrm{Roots}(\widetilde{\mathcal{P}}_{T,K}) = \beta_K$.

## Main declarations

- `Papers.arxiv_2506_16253.eval_optimalCostPoly_one`,
  `Papers.arxiv_2506_16253.largestRealRoot_optimalCostPoly_one`,
  `Papers.arxiv_2506_16253.eval_optimalCostPoly_two`,
  `Papers.arxiv_2506_16253.largestRealRoot_optimalCostPoly_two`,
  `Papers.arxiv_2506_16253.eval_optimalCostPoly_three`,
  `Papers.arxiv_2506_16253.largestRealRoot_optimalCostPoly_three`,
  `Papers.arxiv_2506_16253.tendsto_regret_three_div_sqrt`.
- `Papers.arxiv_2506_16253.regretPoly`, `Papers.arxiv_2506_16253.scaledRegretPoly`,
  `Papers.arxiv_2506_16253.scaledRegretCoeff`,
  `Papers.arxiv_2506_16253.eval_regretPoly_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2506_16253.eval_scaledRegretPoly_eq_sum_scaledRegretCoeff`.
- `Papers.arxiv_2506_16253.alternating_sum_signedStirlingFirst_eq_zero`,
  `Papers.arxiv_2506_16253.scaledRegretCoeff_eq_sum_filter`,
  `Papers.arxiv_2506_16253.normalizedScaledRegretPoly`,
  `Papers.arxiv_2506_16253.tendsto_coeff_normalizedScaledRegretPoly`,
  `Papers.arxiv_2506_16253.tendsto_normalizedScaledRegretPoly_eval`,
  `Papers.arxiv_2506_16253.unnormalized_scaledRegretPoly_diverges_example`,
  `Papers.arxiv_2506_16253.tendsto_largestRealRoot_scaledRegretPoly`,
  `Papers.arxiv_2506_16253.tendsto_largestRealRoot_optimalCostPoly_sub_div_sqrt`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)
- Section 3.
- Appendix D.1.
- Appendix E.4.

## Formalization Notes

In Appendix D.1 (`main.tex`, line 2728, display `(D.8)`), the
LHS omits the factor $T^{-K/2}$, writing
$\lim_{T \to \infty} \widetilde{\mathcal{P}}_{T,K}(x) = \mathrm{He}_K(x)$. By
`\label{eq:expnasion_of_betapoly}`, $\widetilde{\mathcal{P}}_{T,K}(x)$ scales as
$T^{K/2}\mathrm{He}_K(x)$ (e.g. $\widetilde{\mathcal{P}}_{T,2}(2) = 3T \to +\infty \ne 3$,
`unnormalized_scaledRegretPoly_diverges_example`). Multiplying by $T^{-K/2}$ gives
`normalizedScaledRegretPoly T K` with
$\lim_{T \to \infty} T^{-K/2}\widetilde{\mathcal{P}}_{T,K}(x) = \mathrm{He}_K(x)$
(`tendsto_normalizedScaledRegretPoly_eval`), while $T^{-K/2} > 0$ ($T \ge 1$) preserves real roots
(`realRoots_normalizedScaledRegretPoly`) so
$\lim_{T \to \infty} \arg\max\mathrm{Roots}(\widetilde{\mathcal{P}}_{T,K}) = \beta_K$ holds
unaltered (`tendsto_largestRealRoot_scaledRegretPoly`).
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Filter Polynomial Topology

/-! ### 1. Closed-Form Polynomials and Largest Real Roots for $K = 1, 2, 3$ -/

private theorem risingFactorial_two (y : ℝ) : risingFactorial y 2 = y * (y + 1) := by
  simpa using risingFactorial_succ y 1

private theorem risingFactorial_three (y : ℝ) : risingFactorial y 3 = y * (y + 1) * (y + 2) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, risingFactorial_succ, risingFactorial_two]; push_cast; rfl

/-- Closed-form evaluation of $\mathcal{P}_{T,1}(x) = x - T$. -/
theorem eval_optimalCostPoly_one (T : ℕ) (x : ℝ) :
    (optimalCostPoly T 1).eval x = x - (T : ℝ) := by
  rw [optimalCostPoly_def, eval_finsetSum, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, risingFactorial_one, risingFactorial_zero, eval_mul,
    eval_C, eval_pow, eval_X]
  norm_num; ring

/-- For $K = 1$, $T$ is the largest real root of $\mathcal{P}_{T,1}$. -/
theorem isLargestRealRoot_optimalCostPoly_one (T : ℕ) :
    IsLargestRealRoot (optimalCostPoly T 1) (T : ℝ) := by
  rw [isLargestRealRoot_iff]; simp only [eval_optimalCostPoly_one]
  exact ⟨by ring, fun _ hx ↦ by linarith⟩

/-- Closed form $\arg\max\mathrm{Roots}(\mathcal{P}_{T,1}) = T$. -/
@[simp]
theorem largestRealRoot_optimalCostPoly_one (T : ℕ) :
    largestRealRoot (optimalCostPoly T 1) = (T : ℝ) :=
  (isLargestRealRoot_optimalCostPoly_one T).largestRealRoot_eq

/-- Closed-form evaluation of $\mathcal{P}_{T,2}(x) = x^2 - 2Tx + T(T - 1)$. -/
theorem eval_optimalCostPoly_two (T : ℕ) (x : ℝ) :
    (optimalCostPoly T 2).eval x = x ^ 2 - 2 * (T : ℝ) * x + (T : ℝ) * ((T : ℝ) - 1) := by
  rw [optimalCostPoly_def, eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, risingFactorial_two,
    risingFactorial_one, risingFactorial_zero, eval_mul, eval_C, eval_pow, eval_X]
  norm_num; ring

/-- For $K = 2$ and all $T \in \mathbb{N}$, $T + \sqrt{T}$ is the largest real root of
$\mathcal{P}_{T,2}$. -/
theorem isLargestRealRoot_optimalCostPoly_two (T : ℕ) :
    IsLargestRealRoot (optimalCostPoly T 2) ((T : ℝ) + Real.sqrt (T : ℝ)) := by
  rw [isLargestRealRoot_iff]; simp only [eval_optimalCostPoly_two]
  refine ⟨by linear_combination Real.sq_sqrt (Nat.cast_nonneg T), fun x hx ↦ ?_⟩
  have habs : |x - (T : ℝ)| = Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, show (x - (T : ℝ)) ^ 2 = (T : ℝ) by linarith]
  linarith [le_abs_self (x - (T : ℝ))]

/-- Closed form $\arg\max\mathrm{Roots}(\mathcal{P}_{T,2}) = T + \sqrt{T}$. -/
@[simp]
theorem largestRealRoot_optimalCostPoly_two (T : ℕ) :
    largestRealRoot (optimalCostPoly T 2) = (T : ℝ) + Real.sqrt (T : ℝ) :=
  (isLargestRealRoot_optimalCostPoly_two T).largestRealRoot_eq

/-- Closed-form evaluation $\mathcal{P}_{T,3}(x) = x^3 - 3Tx^2 + 3T(T - 1)x - T(T - 1)(T - 2)$. -/
theorem eval_optimalCostPoly_three (T : ℕ) (x : ℝ) :
    (optimalCostPoly T 3).eval x = x ^ 3 - 3 * (T : ℝ) * x ^ 2 +
      3 * (T : ℝ) * ((T : ℝ) - 1) * x - (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) := by
  rw [optimalCostPoly_def, eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
    risingFactorial_three, risingFactorial_two, risingFactorial_one, risingFactorial_zero,
    eval_mul, eval_C, eval_pow, eval_X]
  norm_num; ring

private theorem eval_optimalCostPoly_three_add (T : ℕ) (y : ℝ) :
    (optimalCostPoly T 3).eval ((T : ℝ) + y) = y ^ 3 - 3 * (T : ℝ) * y - 2 * (T : ℝ) := by
  rw [eval_optimalCostPoly_three]; ring

/-- Trigonometric closed form for the largest real root of $\mathcal{P}_{T,3}$ ($T \ge 1$):
$T + 2\sqrt{T}\cos(\frac{1}{3}\arccos(T^{-1/2}))$. -/
theorem isLargestRealRoot_optimalCostPoly_three {T : ℕ} (hT : 1 ≤ T) :
    IsLargestRealRoot (optimalCostPoly T 3) ((T : ℝ) + 2 * Real.sqrt (T : ℝ) *
      Real.cos ((1 / 3 : ℝ) * Real.arccos ((T : ℝ) ^ (-(1 : ℝ) / 2)))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  set u : ℝ := (T : ℝ) ^ (-(1 : ℝ) / 2)
  have hu_eq : u = (Real.sqrt (T : ℝ))⁻¹ := by
    dsimp [u]
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
  have hu_pos : 0 < u := hu_eq ▸ inv_pos.mpr hsqrt_pos
  have hu_le1 : u ≤ 1 := hu_eq ▸ inv_le_one_of_one_le₀
    (by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hT))
  set θ : ℝ := (1 / 3 : ℝ) * Real.arccos u
  have hθ_nonneg : 0 ≤ θ := mul_nonneg (by positivity) (Real.arccos_nonneg u)
  have hθ_le : θ ≤ Real.pi / 6 := by
    have harc := Real.arccos_le_pi_div_two.mpr hu_pos.le; dsimp [θ]; linarith
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set r : ℝ := 2 * Real.sqrt (T : ℝ) * Real.cos θ
  have hr_pos : 0 < r := mul_pos (mul_pos two_pos hsqrt_pos) hcos_pos
  have hr_cubic : r ^ 3 - 3 * (T : ℝ) * r - 2 * (T : ℝ) = 0 := by
    have h1 : r ^ 3 - 3 * (T : ℝ) * r =
        2 * (T : ℝ) * Real.sqrt (T : ℝ) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) := by
      dsimp [r]
      linear_combination (8 * Real.sqrt (T : ℝ) * Real.cos θ ^ 3) * Real.sq_sqrt hT_pos.le
    rw [h1, ← Real.cos_three_mul, show 3 * θ = Real.arccos u by dsimp [θ]; ring,
      Real.cos_arccos (by linarith) hu_le1, hu_eq]
    have hne : Real.sqrt (T : ℝ) ≠ 0 := hsqrt_pos.ne'
    field_simp; ring
  rw [isLargestRealRoot_iff]
  refine ⟨by rw [eval_optimalCostPoly_three_add]; exact hr_cubic, fun x hx ↦ ?_⟩
  set y : ℝ := x - (T : ℝ)
  rw [show x = (T : ℝ) + y by dsimp [y]; ring, eval_optimalCostPoly_three_add] at hx
  rcases mul_eq_zero.mp (show (y - r) * (y ^ 2 + r * y + r ^ 2 - 3 * (T : ℝ)) = 0 by
      linarith [hr_cubic, hx]) with hyr | hquad
  · linarith
  · have hr2_gt : 3 * (T : ℝ) < r ^ 2 := by nlinarith [hr_cubic, hT_pos, hr_pos]
    linarith [show y < 0 by nlinarith [sq_nonneg y, hr2_gt, hr_pos, hquad]]

/-- Closed form $\arg\max\mathrm{Roots}(\mathcal{P}_{T,3}) =
T + 2\sqrt{T}\cos(\frac{1}{3}\arccos(T^{-1/2}))$ for $T \ge 1$. -/
theorem largestRealRoot_optimalCostPoly_three {T : ℕ} (hT : 1 ≤ T) :
    largestRealRoot (optimalCostPoly T 3) = (T : ℝ) + 2 * Real.sqrt (T : ℝ) *
      Real.cos ((1 / 3 : ℝ) * Real.arccos ((T : ℝ) ^ (-(1 : ℝ) / 2))) :=
  (isLargestRealRoot_optimalCostPoly_three hT).largestRealRoot_eq

private theorem tendsto_natCast_rpow_of_neg {p : ℝ} (hp : p < 0) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ p) atTop (nhds 0) :=
  (by simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp) :
    Tendsto (fun x : ℝ ↦ x ^ p) atTop (nhds 0)).comp tendsto_natCast_atTop_atTop

/-- Asymptotic scaling limit $\lim_{T \to \infty}
\frac{\arg\max\mathrm{Roots}(\mathcal{P}_{T,3}) - T}{\sqrt{T}} = \sqrt{3}$. -/
theorem tendsto_regret_three_div_sqrt :
    Tendsto (fun T : ℕ ↦ (largestRealRoot (optimalCostPoly T 3) - (T : ℝ)) / Real.sqrt (T : ℝ))
      atTop (nhds (Real.sqrt 3)) := by
  have hu : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
    tendsto_natCast_rpow_of_neg (by norm_num)
  have hcos : Tendsto
      (fun T : ℕ ↦ 2 * Real.cos ((1 / 3 : ℝ) * Real.arccos ((T : ℝ) ^ (-(1 : ℝ) / 2))))
      atTop (nhds (2 * Real.cos ((1 / 3 : ℝ) * Real.arccos 0))) :=
    ((Real.continuous_cos.tendsto _).comp (hu.arccos.const_mul (1 / 3 : ℝ))).const_mul 2
  rw [Real.arccos_zero, show (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 by ring,
    Real.cos_pi_div_six, show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring] at hcos
  refine hcos.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [largestRealRoot_optimalCostPoly_three hT, add_sub_cancel_left]; field_simp

/-! ### 2. Shifted Regret Polynomial $\widehat{\mathcal{P}}_{T,K}$ and Scaled Regret Polynomial -/

/-- Monicity of the optimal cost polynomial $\mathcal{P}_{T,K}$. -/
theorem monic_optimalCostPoly (T K : ℕ) : (optimalCostPoly T K).Monic := by
  rw [← biasedDenomPoly_zero_eq_optimalCostPoly]; exact (monic_biasedDenomPoly T (0 : Fin K → ℝ)).1

/-- Degree identity $\mathrm{natDegree}(\mathcal{P}_{T,K}) = K$. -/
@[simp]
theorem natDegree_optimalCostPoly (T K : ℕ) : (optimalCostPoly T K).natDegree = K := by
  rw [← biasedDenomPoly_zero_eq_optimalCostPoly]; exact (monic_biasedDenomPoly T (0 : Fin K → ℝ)).2

private theorem bddAbove_realRoots_optimalCostPoly (T K : ℕ) :
    BddAbove (realRoots (optimalCostPoly T K)) := by
  have hP := (monic_optimalCostPoly T K).ne_zero
  refine (optimalCostPoly T K).roots.toFinset.bddAbove.mono fun x hx ↦ ?_
  rw [mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]; exact mem_realRoots_iff.mp hx

private theorem affine_realRoots_props {P Q : ℝ[X]} {a b : ℝ} (ha : 0 < a)
    (heval : ∀ z : ℝ, Q.eval z = P.eval (a * z + b)) :
    ((realRoots Q).Nonempty ↔ (realRoots P).Nonempty) ∧
      (∀ r : ℝ, IsLargestRealRoot P (a * r + b) ↔ IsLargestRealRoot Q r) ∧
      (BddAbove (realRoots P) → (realRoots P).Nonempty →
        BddAbove (realRoots Q) ∧ largestRealRoot P = a * largestRealRoot Q + b) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hmem : ∀ z : ℝ, z ∈ realRoots Q ↔ a * z + b ∈ realRoots P := fun z ↦ by
    rw [mem_realRoots_iff, mem_realRoots_iff, heval]
  have hinv : ∀ x : ℝ, x ∈ realRoots P → (x - b) / a ∈ realRoots Q := fun x hx ↦ by
    rw [hmem, mul_div_cancel₀ _ ha_ne, sub_add_cancel]; exact hx
  have hne_iff : (realRoots Q).Nonempty ↔ (realRoots P).Nonempty :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨a * z + b, (hmem z).mp hz⟩, fun ⟨x, hx⟩ ↦ ⟨(x - b) / a, hinv x hx⟩⟩
  refine ⟨hne_iff, fun r ↦ ?_, fun ⟨B, hB⟩ hneP ↦ ?_⟩
  · rw [isLargestRealRoot_iff, isLargestRealRoot_iff, ← heval r]
    refine ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, fun z hz ↦ ?_⟩, fun ⟨h0, hle⟩ ↦ ⟨h0, fun x hx ↦ ?_⟩⟩
    · exact le_of_mul_le_mul_left (by linarith [hle (a * z + b) (heval z ▸ hz)]) ha
    · linarith [(div_le_iff₀' ha).mp
        (hle ((x - b) / a) (mem_realRoots_iff.mp (hinv x (mem_realRoots_iff.mpr hx))))]
  · have hbddQ : BddAbove (realRoots Q) :=
      ⟨(B - b) / a, fun z hz ↦ (le_div_iff₀' ha).mpr (by linarith [hB ((hmem z).mp hz)])⟩
    refine ⟨hbddQ, ?_⟩
    rw [largestRealRoot_def, largestRealRoot_def]
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hneP (fun x hx ↦ ?_) (fun w hw ↦ ?_)
    · linarith [(div_le_iff₀' ha).mp (le_csSup hbddQ (hinv x hx))]
    · have hw' : (w - b) / a < sSup (realRoots Q) := (div_lt_iff₀' ha).mpr (by linarith)
      rcases exists_lt_of_lt_csSup (hne_iff.mpr hneP) hw' with ⟨z, hz, hwz⟩
      exact ⟨a * z + b, (hmem z).mp hz, by linarith [(div_lt_iff₀' ha).mp hwz]⟩

/-- The shifted regret polynomial $\widehat{\mathcal{P}}_{T,K}(x) = \mathcal{P}_{T,K}(x + T)$. -/
noncomputable def regretPoly (T K : ℕ) : ℝ[X] := (optimalCostPoly T K).comp (X + C (T : ℝ))

theorem regretPoly_def (T K : ℕ) :
    regretPoly T K = (optimalCostPoly T K).comp (X + C (T : ℝ)) := by rfl

@[simp]
theorem eval_regretPoly (T K : ℕ) (x : ℝ) :
    (regretPoly T K).eval x = (optimalCostPoly T K).eval (x + (T : ℝ)) := by
  rw [regretPoly_def, eval_comp, eval_add, eval_X, eval_C]

/-- Root-shift equivalence between $\mathcal{P}_{T,K}$ and $\widehat{\mathcal{P}}_{T,K}$. -/
theorem isLargestRealRoot_optimalCostPoly_iff_regretPoly (T K : ℕ) (r : ℝ) :
    IsLargestRealRoot (optimalCostPoly T K) ((T : ℝ) + r) ↔
      IsLargestRealRoot (regretPoly T K) r := by
  rw [show (T : ℝ) + r = 1 * r + (T : ℝ) by ring]
  exact (affine_realRoots_props (P := optimalCostPoly T K) (Q := regretPoly T K) (b := (T : ℝ))
    zero_lt_one (fun z ↦ by simp)).2.1 r

/-- Nonemptiness equivalence for real roots of $\widehat{\mathcal{P}}_{T,K}$ and
$\mathcal{P}_{T,K}$. -/
theorem realRoots_regretPoly_nonempty_iff (T K : ℕ) :
    (realRoots (regretPoly T K)).Nonempty ↔ (realRoots (optimalCostPoly T K)).Nonempty :=
  (affine_realRoots_props (P := optimalCostPoly T K) (Q := regretPoly T K) (b := (T : ℝ))
    zero_lt_one (fun z ↦ by simp)).1

/-- Decomposition $\arg\max\mathrm{Roots}(\mathcal{P}_{T,K}) =
T + \arg\max\mathrm{Roots}(\widehat{\mathcal{P}}_{T,K})$ when $\mathcal{P}_{T,K}$ has a real
root. -/
theorem largestRealRoot_optimalCostPoly_eq_add_regretPoly {T K : ℕ}
    (hne : (realRoots (optimalCostPoly T K)).Nonempty) :
    largestRealRoot (optimalCostPoly T K) = (T : ℝ) + largestRealRoot (regretPoly T K) := by
  have h := (affine_realRoots_props (P := optimalCostPoly T K) (Q := regretPoly T K) (b := (T : ℝ))
    zero_lt_one (fun z ↦ by simp)).2.2 (bddAbove_realRoots_optimalCostPoly T K) hne
  linarith [h.2]

/-- The $\sqrt{T}$-scaled regret polynomial $\widetilde{\mathcal{P}}_{T,K}(x) =
\widehat{\mathcal{P}}_{T,K}(\sqrt{T}\, x)$. -/
noncomputable def scaledRegretPoly (T K : ℕ) : ℝ[X] :=
  (regretPoly T K).comp (C (Real.sqrt (T : ℝ)) * X)

theorem scaledRegretPoly_def (T K : ℕ) :
    scaledRegretPoly T K = (regretPoly T K).comp (C (Real.sqrt (T : ℝ)) * X) := by rfl

theorem eval_scaledRegretPoly (T K : ℕ) (x : ℝ) :
    (scaledRegretPoly T K).eval x = (regretPoly T K).eval (Real.sqrt (T : ℝ) * x) := by
  rw [scaledRegretPoly_def, eval_comp, eval_mul, eval_C, eval_X]

/-- Root-scaling equivalence between $\widehat{\mathcal{P}}_{T,K}$ and
$\widetilde{\mathcal{P}}_{T,K}$ ($T \ge 1$). -/
theorem isLargestRealRoot_regretPoly_iff_scaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K : ℕ) (r : ℝ) :
    IsLargestRealRoot (regretPoly T K) (Real.sqrt (T : ℝ) * r) ↔
      IsLargestRealRoot (scaledRegretPoly T K) r := by
  rw [← add_zero (Real.sqrt (T : ℝ) * r)]
  exact (affine_realRoots_props (P := regretPoly T K) (Q := scaledRegretPoly T K) (b := 0)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (fun z ↦ by rw [eval_scaledRegretPoly, add_zero])).2.1 r

/-- Nonemptiness equivalence for real roots of $\widetilde{\mathcal{P}}_{T,K}$ and
$\widehat{\mathcal{P}}_{T,K}$ ($T \ge 1$). -/
theorem realRoots_scaledRegretPoly_nonempty_iff {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    (realRoots (scaledRegretPoly T K)).Nonempty ↔ (realRoots (regretPoly T K)).Nonempty :=
  (affine_realRoots_props (P := regretPoly T K) (Q := scaledRegretPoly T K) (b := 0)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)) (fun z ↦ by rw [eval_scaledRegretPoly, add_zero])).1

/-- Scaling identity $\arg\max\mathrm{Roots}(\widehat{\mathcal{P}}_{T,K}) =
\sqrt{T}\,\arg\max\mathrm{Roots}(\widetilde{\mathcal{P}}_{T,K})$ for $T \ge 1$ when
$\widehat{\mathcal{P}}_{T,K}$ has a real root. -/
theorem largestRealRoot_regretPoly_eq_mul_scaledRegretPoly {T K : ℕ} (hT : 1 ≤ T)
    (hne : (realRoots (regretPoly T K)).Nonempty) :
    largestRealRoot (regretPoly T K) =
      Real.sqrt (T : ℝ) * largestRealRoot (scaledRegretPoly T K) := by
  have hbddR := ((affine_realRoots_props (P := optimalCostPoly T K) (Q := regretPoly T K)
    (b := (T : ℝ)) zero_lt_one (fun z ↦ by simp)).2.2 (bddAbove_realRoots_optimalCostPoly T K)
    ((realRoots_regretPoly_nonempty_iff T K).mp hne)).1
  have h := (affine_realRoots_props (P := regretPoly T K) (Q := scaledRegretPoly T K) (b := 0)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (fun z ↦ by rw [eval_scaledRegretPoly, add_zero])).2.2 hbddR hne
  linarith [h.2]

/-- Explicit signed-Stirling expansion of the shifted regret polynomial:
$\widehat{\mathcal{P}}_{T,K}(x) = \sum_{m=0}^K x^{K-m} \binom{K}{m}
\sum_{d=0}^m \sum_{i=0}^d (-1)^d \binom{m}{d} \mathrm{s}(d, i) T^{m - (d - i)}$. -/
theorem eval_regretPoly_eq_sum_signedStirlingFirst (T K : ℕ) (x : ℝ) :
    (regretPoly T K).eval x = ∑ m ∈ range (K + 1), x ^ (K - m) * (K.choose m : ℝ) *
      ∑ d ∈ range (m + 1), ∑ i ∈ range (d + 1),
        (-1 : ℝ) ^ d * (m.choose d : ℝ) * (signedStirlingFirst d i : ℝ) *
          (T : ℝ) ^ (m - (d - i)) := by
  have hstep1 : (regretPoly T K).eval x = ∑ n ∈ range (K + 1), ∑ j ∈ range (n + 1),
      x ^ j * (T : ℝ) ^ (n - j) * (n.choose j : ℝ) * (K.choose n : ℝ) *
        (-1 : ℝ) ^ (K - n) * fallingFactorial (T : ℝ) (K - n) := by
    rw [eval_regretPoly, optimalCostPoly_def, eval_finsetSum]; refine sum_congr rfl fun n _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [risingFactorial_neg_eq_neg_one_pow_mul_fallingFactorial, add_pow, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hstep2 : (regretPoly T K).eval x = ∑ m ∈ range (K + 1), ∑ d ∈ range (m + 1),
      x ^ (K - m) * (K.choose m : ℝ) *
        ((-1 : ℝ) ^ d * (m.choose d : ℝ) * (T : ℝ) ^ (m - d) * fallingFactorial (T : ℝ) d) := by
    rw [hstep1, sum_sigma', sum_sigma']; refine sum_bij (fun p _ ↦ ⟨K - p.2, K - p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨n₁, j₁⟩ hp₁ ⟨n₂, j₂⟩ hp₂ heq
      simp only [mem_sigma, mem_range] at hp₁ hp₂; dsimp at heq
      rw [Sigma.mk.injEq, heq_eq_eq] at heq ⊢; omega
    · rintro ⟨m, d⟩ hp; simp only [mem_sigma, mem_range] at hp
      exact ⟨⟨K - d, K - m⟩, by simp only [mem_sigma, mem_range]; omega,
        by rw [Sigma.mk.injEq, heq_eq_eq]; dsimp; omega⟩
    · rintro ⟨n, j⟩ hp; simp only [mem_sigma, mem_range] at hp
      have hchoose : K.choose n * n.choose j = K.choose (K - j) * (K - j).choose (K - n) := by
        rw [Nat.choose_mul (n := K) (k := n) (s := j) (by omega),
          Nat.choose_symm (by omega : j ≤ K), ← show (K - j) - (n - j) = K - n by omega,
          Nat.choose_symm (by omega : n - j ≤ K - j)]
      have hchooseℝ : (K.choose n : ℝ) * (n.choose j : ℝ) =
          (K.choose (K - j) : ℝ) * ((K - j).choose (K - n) : ℝ) := by exact_mod_cast hchoose
      dsimp; rw [Nat.sub_sub_self (by omega : j ≤ K), show n - j = (K - j) - (K - n) by omega]
      linear_combination (x ^ j * (T : ℝ) ^ (K - j - (K - n)) * (-1 : ℝ) ^ (K - n) *
        fallingFactorial (T : ℝ) (K - n)) * hchooseℝ
  rw [hstep2]; refine sum_congr rfl fun m _ ↦ ?_
  rw [← mul_sum]; congr 1; refine sum_congr rfl fun d hd ↦ ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [fallingFactorial_eq_sum_signedStirlingFirst, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (T : ℝ) ^ (m - d) * (T : ℝ) ^ i = (T : ℝ) ^ (m - (d - i)) := by
    rw [← pow_add, show m - d + i = m - (d - i) by omega]
  linear_combination ((-1 : ℝ) ^ d * (m.choose d : ℝ) * (signedStirlingFirst d i : ℝ)) * hpow

/-- Auxiliary horizon-scaling coefficient $\widetilde{c}_{T,m} = \sum_{n=0}^m T^{m/2 - n}
\sum_{d=0}^m (-1)^d \binom{m}{d} \mathrm{s}(d, d - n)$, with $\mathrm{s}(d, d - n) = 0$ for
$d < n$. -/
noncomputable def scaledRegretCoeff (T m : ℕ) : ℝ :=
  ∑ n ∈ range (m + 1), (T : ℝ) ^ ((m : ℝ) / 2 - (n : ℝ)) *
    ∑ d ∈ range (m + 1), (-1 : ℝ) ^ d * (m.choose d : ℝ) *
      (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0)

theorem scaledRegretCoeff_def (T m : ℕ) :
    scaledRegretCoeff T m = ∑ n ∈ range (m + 1), (T : ℝ) ^ ((m : ℝ) / 2 - (n : ℝ)) *
      ∑ d ∈ range (m + 1), (-1 : ℝ) ^ d * (m.choose d : ℝ) *
        (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) := by rfl

@[simp]
theorem scaledRegretCoeff_zero (T : ℕ) : scaledRegretCoeff T 0 = 1 := by
  rw [scaledRegretCoeff_def, sum_range_one, sum_range_one]; simp

/-- Equivalent double-sum representation of $\widetilde{c}_{T,m}$ over $0 \le i \le d \le m$. -/
theorem scaledRegretCoeff_eq_sum_signedStirlingFirst (T m : ℕ) :
    scaledRegretCoeff T m = ∑ d ∈ range (m + 1), ∑ i ∈ range (d + 1),
      (-1 : ℝ) ^ d * (m.choose d : ℝ) * (signedStirlingFirst d i : ℝ) *
        (T : ℝ) ^ ((m : ℝ) / 2 - ((d - i : ℕ) : ℝ)) := by
  rw [scaledRegretCoeff_def]; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun d hd ↦ ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [show m + 1 = (d + 1) + (m - d) by omega, sum_range_add]
  have htail : ∑ k ∈ range (m - d), (T : ℝ) ^ ((m : ℝ) / 2 - ((d + 1 + k : ℕ) : ℝ)) *
      ((-1 : ℝ) ^ d * (m.choose d : ℝ) *
        (if d + 1 + k ≤ d then (signedStirlingFirst d (d - (d + 1 + k)) : ℝ) else 0)) = 0 :=
    sum_eq_zero fun k _ ↦ by simp [show ¬ (d + 1 + k ≤ d) by omega]
  rw [htail, add_zero, ← sum_range_reflect]; simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [Nat.sub_le d i, ↓reduceIte, Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  ring

/-- Expansion $\widetilde{\mathcal{P}}_{T,K}(x) = \sum_{m=0}^K x^{K-m} \binom{K}{m} T^{K/2}
\widetilde{c}_{T,m}$ for $T \ge 1$. -/
theorem eval_scaledRegretPoly_eq_sum_scaledRegretCoeff {T : ℕ} (hT : 1 ≤ T) (K : ℕ) (x : ℝ) :
    (scaledRegretPoly T K).eval x = ∑ m ∈ range (K + 1),
      x ^ (K - m) * (K.choose m : ℝ) * (T : ℝ) ^ ((K : ℝ) / 2) * scaledRegretCoeff T m := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [eval_scaledRegretPoly, eval_regretPoly_eq_sum_signedStirlingFirst]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
    scaledRegretCoeff_eq_sum_signedStirlingFirst, mul_sum, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (T : ℝ) ^ (1 / 2 * ((K - m : ℕ) : ℝ)) * (T : ℝ) ^ (m - (d - i)) =
      (T : ℝ) ^ ((K : ℝ) / 2) * (T : ℝ) ^ ((m : ℝ) / 2 - ((d - i : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (T : ℝ) (m - (d - i)), ← Real.rpow_add hT_pos,
      Nat.cast_sub hmK, Nat.cast_sub (by omega : d - i ≤ m),
      show 1 / 2 * ((K : ℝ) - (m : ℝ)) + ((m : ℝ) - ((d - i : ℕ) : ℝ)) =
        (K : ℝ) / 2 + ((m : ℝ) / 2 - ((d - i : ℕ) : ℝ)) by ring, Real.rpow_add hT_pos]
  linear_combination (x ^ (K - m) * (K.choose m : ℝ) * (-1 : ℝ) ^ d * (m.choose d : ℝ) *
    (signedStirlingFirst d i : ℝ)) * hpow

/-! ### 3. Horizon-Exponent Vanishing, Normalized Hermite Limit, and Largest-Root Convergence -/

private theorem signedStirlingFirst_sub_ite_eq (n d : ℕ) :
    (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) =
      (-1 : ℝ) ^ n * (stirlingDiagPoly n).eval (d : ℝ) := by
  rw [stirlingDiagPoly_eval_nat_ite]; split_ifs with hnd
  · rw [signedStirlingFirst_def, show d - (d - n) = n by omega]; push_cast; rfl
  · ring

/-- Vanishing of $\sum_{d=0}^m (-1)^d \binom{m}{d} \mathrm{s}(d, d - n) = 0$ for $2n < m$. -/
theorem alternating_sum_signedStirlingFirst_eq_zero {n m : ℕ} (hnm : 2 * n < m) :
    ∑ d ∈ range (m + 1), (-1 : ℝ) ^ d * (m.choose d : ℝ) *
      (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) = 0 := by
  have hrew : ∑ d ∈ range (m + 1), (-1 : ℝ) ^ d * (m.choose d : ℝ) *
      (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) =
    (-1 : ℝ) ^ n * ∑ d ∈ range (m + 1),
      (-1 : ℝ) ^ d * (m.choose d : ℝ) * (stirlingDiagPoly n).eval (d : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun d _ ↦ by rw [signedStirlingFirst_sub_ite_eq]; ring
  rw [hrew, alternating_binomial_sum_of_natDegree_lt
    (fun _ ↦ (stirlingDiagPoly_natDegree_le n).trans_lt hnm), mul_zero]

/-- All positive-$T$-exponent terms ($2n < m$) in $\widetilde{c}_{T,m}$ vanish identically. -/
theorem scaledRegretCoeff_eq_sum_filter (T m : ℕ) :
    scaledRegretCoeff T m = ∑ n ∈ (range (m + 1)).filter (fun n ↦ m ≤ 2 * n),
      (T : ℝ) ^ ((m : ℝ) / 2 - (n : ℝ)) * ∑ d ∈ range (m + 1),
        (-1 : ℝ) ^ d * (m.choose d : ℝ) *
          (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) := by
  rw [scaledRegretCoeff_def, sum_filter]; refine sum_congr rfl fun n _ ↦ ?_
  split_ifs with hle
  · rfl
  · rw [alternating_sum_signedStirlingFirst_eq_zero (not_le.mp hle), mul_zero]

/-- For $T \ge 1$, every active $T$-exponent $K/2 + (m/2 - n)$ in
$\widetilde{\mathcal{P}}_{T,K}(x)$ has $m \le 2n$, hence $K/2 + (m/2 - n) \le K/2$. -/
theorem eval_scaledRegretPoly_eq_sum_le_half {T : ℕ} (hT : 1 ≤ T) (K : ℕ) (x : ℝ) :
    (scaledRegretPoly T K).eval x = ∑ m ∈ range (K + 1),
      ∑ n ∈ (range (m + 1)).filter (fun n ↦ m ≤ 2 * n),
        x ^ (K - m) * (K.choose m : ℝ) * (T : ℝ) ^ ((K : ℝ) / 2 + ((m : ℝ) / 2 - (n : ℝ))) *
          ∑ d ∈ range (m + 1), (-1 : ℝ) ^ d * (m.choose d : ℝ) *
            (if n ≤ d then (signedStirlingFirst d (d - n) : ℝ) else 0) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [eval_scaledRegretPoly_eq_sum_scaledRegretCoeff hT K x]; refine sum_congr rfl fun m _ ↦ ?_
  rw [scaledRegretCoeff_eq_sum_filter, mul_sum]
  exact sum_congr rfl fun n _ ↦ by rw [Real.rpow_add hT_pos]; ring

private theorem tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun T : ℕ ↦ ∑ i ∈ s, f i T) atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp_rw [sum_cons]
    exact (hf i (mem_cons_self i s)).add (ih fun j hj ↦ hf j (mem_cons.mpr (.inr hj)))

/-- For odd $m$, $\lim_{T \to \infty} \widetilde{c}_{T,m} = 0$. -/
theorem tendsto_scaledRegretCoeff_of_odd {m : ℕ} (hm : Odd m) :
    Tendsto (fun T : ℕ ↦ scaledRegretCoeff T m) atTop (nhds 0) := by
  simp_rw [scaledRegretCoeff_eq_sum_filter]
  let S := (range (m + 1)).filter (fun n ↦ m ≤ 2 * n)
  rw [show (0 : ℝ) = ∑ _ ∈ S, (0 : ℝ) by simp]; refine tendsto_sum_atTop S fun n hn ↦ ?_
  have hlt : m < 2 * n := by have := (mem_filter.mp hn).2; rcases hm with ⟨k, rfl⟩; omega
  have hexp_neg : (m : ℝ) / 2 - (n : ℝ) < 0 := by
    have : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hlt
    linarith
  simpa using (tendsto_natCast_rpow_of_neg hexp_neg).mul_const _

/-- For even $m = 2n$, $\lim_{T \to \infty} \widetilde{c}_{T,2n} = \frac{(-1)^n (2n)!}{n!\,2^n}$. -/
theorem tendsto_scaledRegretCoeff_two_mul (n : ℕ) :
    Tendsto (fun T : ℕ ↦ scaledRegretCoeff T (2 * n)) atTop
      (nhds ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n))) := by
  simp_rw [scaledRegretCoeff_eq_sum_filter]
  let S := (range (2 * n + 1)).filter (fun j ↦ 2 * n ≤ 2 * j)
  let inner : ℕ → ℝ := fun j ↦ ∑ d ∈ range (2 * n + 1), (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) *
    (if j ≤ d then (signedStirlingFirst d (d - j) : ℝ) else 0)
  have hlim : Tendsto (fun T : ℕ ↦ ∑ j ∈ S, (T : ℝ) ^ (((2 * n : ℕ) : ℝ) / 2 - (j : ℝ)) * inner j)
      atTop (nhds (∑ j ∈ S, if j = n then inner j else 0)) := by
    refine tendsto_sum_atTop S fun j hj ↦ ?_
    rcases eq_or_ne j n with rfl | hjn
    · have hexp0 : ((2 * j : ℕ) : ℝ) / 2 - (j : ℝ) = 0 := by push_cast; ring
      simp only [↓reduceIte, hexp0, Real.rpow_zero, one_mul]; exact tendsto_const_nhds
    · simp only [hjn, ↓reduceIte]
      have hexp_neg : ((2 * n : ℕ) : ℝ) / 2 - (j : ℝ) < 0 := by
        have : (n : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (by have := (mem_filter.mp hj).2; omega)
        push_cast; linarith
      simpa using (tendsto_natCast_rpow_of_neg hexp_neg).mul_const (inner j)
  have hn_mem : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl⟩
  have hsum_eq : (∑ j ∈ S, if j = n then inner j else 0) = inner n := by
    simp [sum_ite_eq' S n inner, hn_mem]
  have hinner_eq : inner n =
      (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by
    have hrew : inner n = (-1 : ℝ) ^ n * ∑ d ∈ range (2 * n + 1),
        (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) *
          (if n ≤ d then (Nat.stirlingFirst d (d - n) : ℝ) else 0) := by
      dsimp [inner]; rw [mul_sum]; refine sum_congr rfl fun d _ ↦ ?_
      rw [signedStirlingFirst_sub_ite_eq, stirlingDiagPoly_eval_nat_ite]; ring
    rw [hrew, gould_stirling_identity, mul_div_assoc]
  rwa [hsum_eq, hinner_eq] at hlim

/-- The normalized scaled regret polynomial $T^{-K/2}\widetilde{\mathcal{P}}_{T,K}(x)$. -/
noncomputable def normalizedScaledRegretPoly (T K : ℕ) : ℝ[X] :=
  C ((T : ℝ) ^ (-(K : ℝ) / 2)) * scaledRegretPoly T K

theorem normalizedScaledRegretPoly_def (T K : ℕ) :
    normalizedScaledRegretPoly T K = C ((T : ℝ) ^ (-(K : ℝ) / 2)) * scaledRegretPoly T K := by rfl

@[simp]
theorem eval_normalizedScaledRegretPoly (T K : ℕ) (x : ℝ) :
    (normalizedScaledRegretPoly T K).eval x =
      (T : ℝ) ^ (-(K : ℝ) / 2) * (scaledRegretPoly T K).eval x := by
  rw [normalizedScaledRegretPoly_def, eval_mul, eval_C]

/-- Polynomial expansion $T^{-K/2}\widetilde{\mathcal{P}}_{T,K} =
\sum_{m=0}^K \binom{K}{m}\widetilde{c}_{T,m} X^{K-m}$ for $T \ge 1$. -/
theorem normalizedScaledRegretPoly_eq_sum {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    normalizedScaledRegretPoly T K =
      ∑ m ∈ range (K + 1), C ((K.choose m : ℝ) * scaledRegretCoeff T m) * X ^ (K - m) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  apply Polynomial.funext; intro x
  rw [eval_normalizedScaledRegretPoly, eval_scaledRegretPoly_eq_sum_scaledRegretCoeff hT K x,
    mul_sum, eval_finsetSum]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hcancel : (T : ℝ) ^ (-(K : ℝ) / 2) * (T : ℝ) ^ ((K : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hT_pos, show -(K : ℝ) / 2 + (K : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  linear_combination ((K.choose m : ℝ) * scaledRegretCoeff T m * x ^ (K - m)) * hcancel

/-- Explicit degree-$d$ coefficient of `normalizedScaledRegretPoly T K` for $T \ge 1$. -/
theorem coeff_normalizedScaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K d : ℕ) :
    (normalizedScaledRegretPoly T K).coeff d =
      if d ≤ K then (K.choose (K - d) : ℝ) * scaledRegretCoeff T (K - d) else 0 := by
  rw [normalizedScaledRegretPoly_eq_sum hT K, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow]
  split_ifs with hd
  · rw [sum_eq_single (K - d)]
    · simp [Nat.sub_sub_self hd]
    · intro m hm hne; have := Nat.lt_succ_iff.mp (mem_range.mp hm)
      simp [show ¬ (d = K - m) from fun heq ↦ hne (by omega)]
    · intro hnot; exact False.elim (hnot (mem_range.mpr (by omega)))
  · exact sum_eq_zero fun m _ ↦ by simp [show ¬ (d = K - m) by omega]

/-- For $T \ge 1$ and $m \le K$, $[X^{K-m}]\,T^{-K/2}\widetilde{\mathcal{P}}_{T,K} =
\binom{K}{m}\widetilde{c}_{T,m}$. -/
theorem coeff_normalizedScaledRegretPoly_sub {T K m : ℕ} (hT : 1 ≤ T) (hm : m ≤ K) :
    (normalizedScaledRegretPoly T K).coeff (K - m) = (K.choose m : ℝ) * scaledRegretCoeff T m := by
  rw [coeff_normalizedScaledRegretPoly hT K (K - m)]; simp [Nat.sub_le K m, Nat.sub_sub_self hm]

/-- Degree identity $\mathrm{natDegree}(T^{-K/2}\widetilde{\mathcal{P}}_{T,K}) = K$ ($T \ge 1$). -/
theorem natDegree_normalizedScaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    (normalizedScaledRegretPoly T K).natDegree = K := by
  have hle : (normalizedScaledRegretPoly T K).natDegree ≤ K :=
    natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by
      simp [coeff_normalizedScaledRegretPoly hT K d, not_le_of_gt hd]
  have hlead : (normalizedScaledRegretPoly T K).coeff K = 1 := by
    simp [coeff_normalizedScaledRegretPoly hT K K]
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))

/-- Monicity of `normalizedScaledRegretPoly T K` for $T \ge 1$. -/
theorem monic_normalizedScaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    (normalizedScaledRegretPoly T K).Monic := by
  rw [Monic, leadingCoeff, natDegree_normalizedScaledRegretPoly hT K]
  simp [coeff_normalizedScaledRegretPoly hT K K]

private theorem hermiteℝ_eq_sum_half_poly (K : ℕ) :
    TauCeti.hermiteℝ K = ∑ n ∈ range (K / 2 + 1), C ((K.choose (2 * n) : ℝ) *
      ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n))) *
        X ^ (K - 2 * n) := by
  apply Polynomial.funext; intro x
  rw [hermiteℝ_eval_eq_sum_half, mul_sum, eval_finsetSum]; refine sum_congr rfl fun n hn ↦ ?_
  have hnK : 2 * n ≤ K := by have := Nat.lt_succ_iff.mp (mem_range.mp hn); omega
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hchoose : (K.choose (2 * n) : ℝ) * ((2 * n).factorial : ℝ) * ((K - 2 * n).factorial : ℝ) =
      (K.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnK
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((K - 2 * n).factorial : ℝ) ≠ 0 := by positivity
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← hchoose]; field_simp

/-- Coefficientwise convergence of `normalizedScaledRegretPoly T K` to $\mathrm{He}_K$. -/
theorem tendsto_coeff_normalizedScaledRegretPoly (K d : ℕ) :
    Tendsto (fun T : ℕ ↦ (normalizedScaledRegretPoly T K).coeff d) atTop
      (nhds ((TauCeti.hermiteℝ K).coeff d)) := by
  by_cases hd : d ≤ K
  · rcases Nat.even_or_odd (K - d) with ⟨n, hn_eq⟩ | hodd
    · have h2n : K - d = 2 * n := by omega
      have hherm : (TauCeti.hermiteℝ K).coeff d = (K.choose (2 * n) : ℝ) *
          ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n)) := by
        rw [hermiteℝ_eq_sum_half_poly K, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow]
        rw [sum_eq_single n]
        · simp [show d = K - 2 * n by omega]
        · intro j hj _; have := Nat.lt_succ_iff.mp (mem_range.mp hj)
          simp [show ¬ (d = K - 2 * j) by omega]
        · intro hnot; exact False.elim (hnot (mem_range.mpr (by omega)))
      rw [hherm]
      refine ((tendsto_scaledRegretCoeff_two_mul n).const_mul (K.choose (2 * n) : ℝ)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      simp [coeff_normalizedScaledRegretPoly hT K d, hd, h2n]
    · have hherm : (TauCeti.hermiteℝ K).coeff d = 0 := by
        rw [hermiteℝ_eq_sum_half_poly K, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow]
        refine sum_eq_zero fun j hj ↦ ?_
        have := Nat.lt_succ_iff.mp (mem_range.mp hj); rcases hodd with ⟨k, hk⟩
        simp [show ¬ (d = K - 2 * j) by omega]
      rw [hherm]
      have h0 := (tendsto_scaledRegretCoeff_of_odd hodd).const_mul (K.choose (K - d) : ℝ)
      rw [mul_zero] at h0; refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      simp [coeff_normalizedScaledRegretPoly hT K d, hd]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteℝ]; omega)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    simp [coeff_normalizedScaledRegretPoly hT K d, hd]

/-- Pointwise convergence $\lim_{T \to \infty} T^{-K/2} \widetilde{\mathcal{P}}_{T,K}(x) =
\mathrm{He}_K(x)$ for every $K \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem tendsto_normalizedScaledRegretPoly_eval (K : ℕ) (x : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(K : ℝ) / 2) * (scaledRegretPoly T K).eval x) atTop
      (nhds ((TauCeti.hermiteℝ K).eval x)) := by
  have hsum := tendsto_sum_atTop (range (K + 1)) fun d _ ↦
    (tendsto_coeff_normalizedScaledRegretPoly K d).mul_const (x ^ d)
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (natDegree_hermiteℝ K))) x] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [← eval_eq_sum_range'
    (Nat.lt_succ_of_le (le_of_eq (natDegree_normalizedScaledRegretPoly hT K))) x,
    eval_normalizedScaledRegretPoly]

/-- Counterexample witnessing that unnormalized $\widetilde{\mathcal{P}}_{T,K}(x)$ diverges without
the $T^{-K/2}$ factor: at $K = 2, x = 2$, $\widetilde{\mathcal{P}}_{T,2}(2) = 3T \to +\infty$
rather than $\mathrm{He}_2(2) = 3$. -/
theorem unnormalized_scaledRegretPoly_diverges_example :
    (∀ T : ℕ, (scaledRegretPoly T 2).eval 2 = 3 * (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (scaledRegretPoly T 2).eval 2) atTop atTop ∧
      ¬ Tendsto (fun T : ℕ ↦ (scaledRegretPoly T 2).eval 2) atTop
          (nhds ((TauCeti.hermiteℝ 2).eval 2)) := by
  have heval : ∀ T : ℕ, (scaledRegretPoly T 2).eval 2 = 3 * (T : ℝ) := fun T ↦ by
    rw [eval_scaledRegretPoly, eval_regretPoly, eval_optimalCostPoly_two]
    linear_combination 4 * Real.sq_sqrt (Nat.cast_nonneg T)
  have hatTop : Tendsto (fun T : ℕ ↦ (scaledRegretPoly T 2).eval 2) atTop atTop := by
    simp_rw [heval]; exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  refine ⟨heval, hatTop, fun hnhds ↦ ?_⟩
  let L : ℝ := (TauCeti.hermiteℝ 2).eval 2
  rcases ((hnhds.eventually (eventually_lt_nhds (by linarith : L < L + 1))).and
    (hatTop.eventually (eventually_ge_atTop (L + 1)))).exists with ⟨_, h1, h2⟩
  linarith

/-- For $T \ge 1$, normalizing by $T^{-K/2} > 0$ preserves real roots. -/
theorem realRoots_normalizedScaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    realRoots (normalizedScaledRegretPoly T K) = realRoots (scaledRegretPoly T K) := by
  have hne := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT) (-(K : ℝ) / 2)).ne'
  ext x; rw [mem_realRoots_iff, mem_realRoots_iff, eval_normalizedScaledRegretPoly, mul_eq_zero]
  simp [hne]

/-- For $T \ge 1$, normalizing by $T^{-K/2} > 0$ preserves the largest real root. -/
theorem largestRealRoot_normalizedScaledRegretPoly {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    largestRealRoot (normalizedScaledRegretPoly T K) = largestRealRoot (scaledRegretPoly T K) := by
  rw [largestRealRoot_def, largestRealRoot_def, realRoots_normalizedScaledRegretPoly hT K]

/-- Convergence of `largestRealRoot (normalizedScaledRegretPoly T K)` to $\beta_K$ for $K \ge 1$. -/
theorem tendsto_largestRealRoot_normalizedScaledRegretPoly {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun T : ℕ ↦ largestRealRoot (normalizedScaledRegretPoly T K)) atTop
      (nhds (hermiteLargestRoot K)) :=
  tendsto_largestRealRoot_of_tendsto_coeff_hermiteℝ hK
    (fun _ hT ↦ monic_normalizedScaledRegretPoly hT K)
    (fun _ hT ↦ natDegree_normalizedScaledRegretPoly hT K)
    (fun m _ ↦ tendsto_coeff_normalizedScaledRegretPoly K m)

/-- Convergence $\lim_{T \to \infty} \arg\max\mathrm{Roots}(\widetilde{\mathcal{P}}_{T,K}) =
\beta_K$ for $K \ge 1$. -/
theorem tendsto_largestRealRoot_scaledRegretPoly {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun T : ℕ ↦ largestRealRoot (scaledRegretPoly T K)) atTop
      (nhds (hermiteLargestRoot K)) :=
  (tendsto_largestRealRoot_normalizedScaledRegretPoly hK).congr'
    ((eventually_ge_atTop 1).mono fun _ hT ↦ largestRealRoot_normalizedScaledRegretPoly hT K)

/-- Asymptotic regret-factor limit $\lim_{T \to \infty}
\frac{\arg\max\mathrm{Roots}(\mathcal{P}_{T,K}) - T}{\sqrt{T}} = \beta_K$ for $K \ge 1$. -/
theorem tendsto_largestRealRoot_optimalCostPoly_sub_div_sqrt {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun T : ℕ ↦ (largestRealRoot (optimalCostPoly T K) - (T : ℝ)) / Real.sqrt (T : ℝ))
      atTop (nhds (hermiteLargestRoot K)) := by
  rcases exists_hermiteℝ_eval_neg_Ioo_hermiteLargestRoot hK zero_lt_one with ⟨x₁, hx₁_mem, hx₁_neg⟩
  let x₂ : ℝ := hermiteLargestRoot K + 1
  have hx₁_lt : x₁ ≤ x₂ := le_of_lt (lt_trans hx₁_mem.2 (by dsimp [x₂]; linarith))
  have hx₂_pos : 0 < (TauCeti.hermiteℝ K).eval x₂ :=
    hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK (by dsimp [x₂]; linarith)
  refine (tendsto_largestRealRoot_scaledRegretPoly hK).congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_normalizedScaledRegretPoly_eval K x₁).eventually (eventually_lt_nhds hx₁_neg),
    (tendsto_normalizedScaledRegretPoly_eval K x₂).eventually (eventually_gt_nhds hx₂_pos)]
    with T hT h₁ h₂
  rw [← eval_normalizedScaledRegretPoly] at h₁ h₂
  have hcont : ContinuousOn (fun x : ℝ ↦ (normalizedScaledRegretPoly T K).eval x)
      (Set.Icc x₁ x₂) := by
    have hpoly : (fun x : ℝ ↦ (normalizedScaledRegretPoly T K).eval x) =
        fun x : ℝ ↦ ∑ d ∈ range (K + 1), (normalizedScaledRegretPoly T K).coeff d * x ^ d := by
      ext x; exact eval_eq_sum_range'
        (Nat.lt_succ_of_le (le_of_eq (natDegree_normalizedScaledRegretPoly hT K))) x
    rw [hpoly]; fun_prop
  rcases intermediate_value_Icc hx₁_lt hcont ⟨h₁.le, h₂.le⟩ with ⟨z, _, hz⟩
  have hneS : (realRoots (scaledRegretPoly T K)).Nonempty := by
    rw [← realRoots_normalizedScaledRegretPoly hT K]; exact ⟨z, mem_realRoots_iff.mpr hz⟩
  have hneR := (realRoots_scaledRegretPoly_nonempty_iff hT K).mp hneS
  have hs_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [largestRealRoot_optimalCostPoly_eq_add_regretPoly
      ((realRoots_regretPoly_nonempty_iff T K).mp hneR),
    largestRealRoot_regretPoly_eq_mul_scaledRegretPoly hT hneR, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hs_ne]

end Papers.arxiv_2506_16253
