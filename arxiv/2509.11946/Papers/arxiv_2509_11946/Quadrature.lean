module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Gauss--Chebyshev Quadrature for Chebyshev--Ritz Spectral Integration

This module formalizes the Gauss--Chebyshev quadrature prescription of Section 3.6 in
`arXiv:2509.11946v1`, together with node
and weight properties, discrete Chebyshev orthogonality at the Chebyshev roots, exact polynomial
integration up to degree $2 N_q - 1$, and the change-of-variables bridge to unweighted integrals
on $[-1, 1]$.

## Main declarations

* Quadrature order, nodes, weights, and rule:
  `gaussChebyshevOrder`, `twenty_le_gaussChebyshevOrder`, `add_five_le_gaussChebyshevOrder`,
  `gaussChebyshevOrder_pos`, `gaussChebyshevNode`, `gaussChebyshevWeight`, `gaussChebyshevSum`.
* Node geometry, weight sum, and root property:
  `gaussChebyshevWeight_pos`, `sum_gaussChebyshevWeight`, `gaussChebyshevNode_mem_Ioo`,
  `gaussChebyshevNode_strictAnti`, `gaussChebyshevNode_injective`, `gaussChebyshevNode_rev`,
  `eval_chebyshevT_gaussChebyshevNode`.
* Discrete Chebyshev orthogonality and exact Gauss--Chebyshev polynomial quadrature:
  `sum_eval_chebyshevT_gaussChebyshevNode_eq_zero`,
  `gaussChebyshevSum_chebyshevT_mul_eq_zero`, `gaussChebyshevSum_chebyshevT_eq_integral`,
  `gaussChebyshevSum_poly_eq_integral`.
* Bridge to unweighted integrals on $[-1, 1]$:
  `integral_Icc_eq_integral_cos_mul_sin`, `sqrt_one_sub_gaussChebyshevNode_sq`,
  `gaussChebyshevSum_sqrt_mul_eq_sum_sin`, `integral_Icc_sqrt_mul_poly_eq_gaussChebyshevSum`.

## Source correspondence

`15-sep-PAPER__1_.tex` (`arXiv:2509.11946v1`):
* Section 3.6:
  $N_q = \max(20, N + 5)$ (`gaussChebyshevOrder`),
  $\xi_k = \cos\!\left(\frac{2(k+1)-1}{2N_q}\pi\right) = \cos\!\left(\frac{2k+1}{2N_q}\pi\right)$
  for $k \in \mathrm{Fin} N_q$ (`gaussChebyshevNode`),
  $w_k = \pi / N_q$ (`gaussChebyshevWeight`), and
  $\sum_{k=0}^{N_q - 1} w_k f(\xi_k)$ (`gaussChebyshevSum`).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2509_11946

/-! ### Gauss--Chebyshev quadrature order, nodes, weights, and sum -/

/-- Number of Gauss--Chebyshev quadrature nodes $N_q = \max(20, N + 5)$ prescribed in Section 3.6
for a Chebyshev--Ritz expansion of order $N$. -/
@[expose] def gaussChebyshevOrder (N : ℕ) : ℕ :=
  max 20 (N + 5)

theorem gaussChebyshevOrder_def (N : ℕ) :
    gaussChebyshevOrder N = max 20 (N + 5) := rfl

/-- The prescribed quadrature order satisfies $20 \le N_q$. -/
theorem twenty_le_gaussChebyshevOrder (N : ℕ) :
    20 ≤ gaussChebyshevOrder N :=
  Nat.le_max_left 20 (N + 5)

/-- The prescribed quadrature order satisfies $N + 5 \le N_q$. -/
theorem add_five_le_gaussChebyshevOrder (N : ℕ) :
    N + 5 ≤ gaussChebyshevOrder N :=
  Nat.le_max_right 20 (N + 5)

/-- The prescribed quadrature order $N_q = \max(20, N + 5)$ is strictly positive for all $N$. -/
theorem gaussChebyshevOrder_pos (N : ℕ) :
    0 < gaussChebyshevOrder N :=
  Nat.lt_of_lt_of_le (by decide) (twenty_le_gaussChebyshevOrder N)

/-- Angular coordinate $\theta_k = \frac{2k + 1}{2 N_q} \pi$ associated with the $k$-th
zero-indexed Gauss--Chebyshev node. -/
private noncomputable def gaussChebyshevAngle (Nq : ℕ) (k : Fin Nq) : ℝ :=
  ((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi

private theorem gaussChebyshevAngle_pos {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    0 < gaussChebyshevAngle Nq k := by
  unfold gaussChebyshevAngle
  have hnum : (0 : ℝ) < ((2 * k.1 + 1 : ℕ) : ℝ) := by positivity
  have hden : (0 : ℝ) < 2 * (Nq : ℝ) := by positivity
  exact mul_pos (div_pos hnum hden) Real.pi_pos

private theorem gaussChebyshevAngle_lt_pi {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    gaussChebyshevAngle Nq k < Real.pi := by
  unfold gaussChebyshevAngle
  have hden : (0 : ℝ) < 2 * (Nq : ℝ) := by positivity
  have hk_lt : ((2 * k.1 + 1 : ℕ) : ℝ) < 2 * (Nq : ℝ) := by
    exact_mod_cast (show 2 * k.1 + 1 < 2 * Nq by omega)
  have hfrac : ((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) < 1 :=
    (div_lt_one hden).mpr hk_lt
  simpa using mul_lt_mul_of_pos_right hfrac Real.pi_pos

private theorem gaussChebyshevAngle_mem_Icc {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    gaussChebyshevAngle Nq k ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨(gaussChebyshevAngle_pos hNq k).le, (gaussChebyshevAngle_lt_pi hNq k).le⟩

/-- Zero-indexed Gauss--Chebyshev quadrature node
$\xi_k = \cos\!\left(\frac{2k + 1}{2 N_q}\pi\right)$ for $k \in \mathrm{Fin} N_q$,
corresponding to the 1-indexed formula $\cos\!\left(\frac{2(k+1) - 1}{2 N_q}\pi\right)$
for $k + 1 \in \{1, \dots, N_q\}$. -/
@[expose] noncomputable def gaussChebyshevNode (Nq : ℕ) (k : Fin Nq) : ℝ :=
  Real.cos (((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi)

theorem gaussChebyshevNode_def (Nq : ℕ) (k : Fin Nq) :
    gaussChebyshevNode Nq k =
      Real.cos (((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi) := rfl

private theorem gaussChebyshevNode_eq_cos_angle (Nq : ℕ) (k : Fin Nq) :
    gaussChebyshevNode Nq k = Real.cos (gaussChebyshevAngle Nq k) := rfl

/-- Constant Gauss--Chebyshev quadrature weight $w_k = \pi / N_q$. -/
@[expose] noncomputable def gaussChebyshevWeight (Nq : ℕ) : ℝ :=
  Real.pi / (Nq : ℝ)

theorem gaussChebyshevWeight_def (Nq : ℕ) :
    gaussChebyshevWeight Nq = Real.pi / (Nq : ℝ) := rfl

/-- $N_q$-point Gauss--Chebyshev quadrature rule
$\sum_{k=0}^{N_q - 1} w_k f(\xi_k) = \sum_{k=0}^{N_q - 1} \frac{\pi}{N_q} f(\xi_k)$. -/
@[expose] noncomputable def gaussChebyshevSum (Nq : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k : Fin Nq, gaussChebyshevWeight Nq * f (gaussChebyshevNode Nq k)

theorem gaussChebyshevSum_def (Nq : ℕ) (f : ℝ → ℝ) :
    gaussChebyshevSum Nq f =
      ∑ k : Fin Nq, gaussChebyshevWeight Nq * f (gaussChebyshevNode Nq k) := rfl

theorem gaussChebyshevSum_eq_mul_sum (Nq : ℕ) (f : ℝ → ℝ) :
    gaussChebyshevSum Nq f =
      gaussChebyshevWeight Nq * ∑ k : Fin Nq, f (gaussChebyshevNode Nq k) := by
  rw [gaussChebyshevSum_def, Finset.mul_sum]

theorem gaussChebyshevSum_add (Nq : ℕ) (f g : ℝ → ℝ) :
    gaussChebyshevSum Nq (fun ξ ↦ f ξ + g ξ) =
      gaussChebyshevSum Nq f + gaussChebyshevSum Nq g := by
  simp only [gaussChebyshevSum_def, mul_add, Finset.sum_add_distrib]

theorem gaussChebyshevSum_const_mul (Nq : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    gaussChebyshevSum Nq (fun ξ ↦ c * f ξ) = c * gaussChebyshevSum Nq f := by
  simp only [gaussChebyshevSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem gaussChebyshevSum_finset_sum {ι : Type*} (s : Finset ι) (Nq : ℕ) (f : ι → ℝ → ℝ) :
    gaussChebyshevSum Nq (fun ξ ↦ ∑ i ∈ s, f i ξ) =
      ∑ i ∈ s, gaussChebyshevSum Nq (f i) := by
  simp only [gaussChebyshevSum_def, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Weight positivity, node ordering, symmetry, and Chebyshev root property -/

/-- Each Gauss--Chebyshev weight $w_k = \pi / N_q$ is strictly positive when $0 < N_q$. -/
theorem gaussChebyshevWeight_pos {Nq : ℕ} (hNq : 0 < Nq) :
    0 < gaussChebyshevWeight Nq := by
  rw [gaussChebyshevWeight_def]
  exact div_pos Real.pi_pos (Nat.cast_pos.mpr hNq)

/-- The Gauss--Chebyshev weights sum to $\pi$ whenever $0 < N_q$. -/
theorem sum_gaussChebyshevWeight {Nq : ℕ} (hNq : 0 < Nq) :
    ∑ _k : Fin Nq, gaussChebyshevWeight Nq = Real.pi := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    gaussChebyshevWeight_def]
  have hNq_ne : (Nq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNq.ne'
  exact mul_div_cancel₀ Real.pi hNq_ne

/-- Evaluating the Gauss--Chebyshev rule on the constant function $1$ gives $\pi$ when
$0 < N_q$. -/
theorem gaussChebyshevSum_one {Nq : ℕ} (hNq : 0 < Nq) :
    gaussChebyshevSum Nq (fun _ ↦ 1) = Real.pi := by
  simp only [gaussChebyshevSum_def, mul_one]
  exact sum_gaussChebyshevWeight hNq

/-- Every Gauss--Chebyshev node $\xi_k$ lies strictly inside $(-1, 1)$ when $0 < N_q$. -/
theorem gaussChebyshevNode_mem_Ioo {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    gaussChebyshevNode Nq k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gaussChebyshevNode_eq_cos_angle, Set.mem_Ioo]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hk_mem := gaussChebyshevAngle_mem_Icc hNq k
  refine ⟨?_, ?_⟩
  · simpa using Real.strictAntiOn_cos hk_mem hpi_mem (gaussChebyshevAngle_lt_pi hNq k)
  · simpa using Real.strictAntiOn_cos h0_mem hk_mem (gaussChebyshevAngle_pos hNq k)

/-- The Gauss--Chebyshev nodes $\xi_0 > \xi_1 > \dots > \xi_{N_q - 1}$ are strictly decreasing
with respect to the node index $k$. -/
theorem gaussChebyshevNode_strictAnti (Nq : ℕ) :
    StrictAnti (gaussChebyshevNode Nq) := by
  intro j k hjk
  have hNq : 0 < Nq := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  rw [gaussChebyshevNode_eq_cos_angle, gaussChebyshevNode_eq_cos_angle]
  refine Real.strictAntiOn_cos (gaussChebyshevAngle_mem_Icc hNq j)
    (gaussChebyshevAngle_mem_Icc hNq k) ?_
  unfold gaussChebyshevAngle
  have hden : (0 : ℝ) < 2 * (Nq : ℝ) := by positivity
  have hnum : ((2 * j.1 + 1 : ℕ) : ℝ) < ((2 * k.1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * j.1 + 1 < 2 * k.1 + 1 by omega)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hnum hden) Real.pi_pos

/-- Distinct indices $j \neq k$ yield distinct Gauss--Chebyshev nodes $\xi_j \neq \xi_k$. -/
theorem gaussChebyshevNode_injective (Nq : ℕ) :
    Function.Injective (gaussChebyshevNode Nq) :=
  (gaussChebyshevNode_strictAnti Nq).injective

/-- Spatial reflection symmetry $\xi_{N_q - 1 - k} = -\xi_k$ of the Gauss--Chebyshev nodes. -/
theorem gaussChebyshevNode_rev (Nq : ℕ) (k : Fin Nq) :
    gaussChebyshevNode Nq ⟨Nq - 1 - k.1, by omega⟩ = -gaussChebyshevNode Nq k := by
  have hNq : 0 < Nq := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  have hNq_ne : (Nq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNq.ne'
  rw [gaussChebyshevNode_eq_cos_angle, gaussChebyshevNode_eq_cos_angle]
  have hang : gaussChebyshevAngle Nq ⟨Nq - 1 - k.1, by omega⟩ =
      Real.pi - gaussChebyshevAngle Nq k := by
    unfold gaussChebyshevAngle
    have hnum : ((2 * (Nq - 1 - k.1) + 1 : ℕ) : ℝ) =
        2 * (Nq : ℝ) - ((2 * k.1 + 1 : ℕ) : ℝ) := by
      have hnat : 2 * (Nq - 1 - k.1) + 1 + (2 * k.1 + 1) = 2 * Nq := by omega
      have hcast : ((2 * (Nq - 1 - k.1) + 1 : ℕ) : ℝ) + ((2 * k.1 + 1 : ℕ) : ℝ) =
          2 * (Nq : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hnum]
    field_simp [hNq_ne]
  rw [hang, Real.cos_pi_sub]

/-- Every Gauss--Chebyshev node $\xi_k$ is a root of the degree-$N_q$ first-kind Chebyshev
polynomial $T_{N_q}$. -/
theorem eval_chebyshevT_gaussChebyshevNode {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    (Polynomial.Chebyshev.T ℝ Nq).eval (gaussChebyshevNode Nq k) = 0 := by
  have hNq_ne : (Nq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNq.ne'
  rw [gaussChebyshevNode_eq_cos_angle, Polynomial.Chebyshev.T_real_cos]
  have hang : (Nq : ℤ) * gaussChebyshevAngle Nq k = (k.1 : ℝ) * Real.pi + Real.pi / 2 := by
    unfold gaussChebyshevAngle
    push_cast
    field_simp [hNq_ne]
  rw [hang, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-! ### Discrete Chebyshev orthogonality and exact polynomial quadrature -/

/-- Discrete Chebyshev orthogonality at the Gauss--Chebyshev nodes: for every $1 \le m < 2 N_q$,
$\sum_{k=0}^{N_q - 1} (T_m)_{\mathbb{R}}(\xi_k) = 0$. -/
theorem sum_eval_chebyshevT_gaussChebyshevNode_eq_zero {Nq m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < 2 * Nq) :
    ∑ k : Fin Nq, (Polynomial.Chebyshev.T ℝ m).eval (gaussChebyshevNode Nq k) = 0 := by
  have hNq : 0 < Nq := by omega
  have hNq_ne : (Nq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNq.ne'
  let a : ℝ := (m : ℝ) * Real.pi / (Nq : ℝ)
  let b : ℝ := (m : ℝ) * Real.pi / (2 * (Nq : ℝ))
  have hsum_eq :
      (∑ k : Fin Nq, (Polynomial.Chebyshev.T ℝ m).eval (gaussChebyshevNode Nq k)) =
        ∑ k ∈ Finset.range Nq, Real.cos (a * (k : ℝ) + b) := by
    have hterm :
        (∑ k : Fin Nq, (Polynomial.Chebyshev.T ℝ m).eval (gaussChebyshevNode Nq k)) =
          ∑ k : Fin Nq, Real.cos (a * (k.1 : ℝ) + b) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gaussChebyshevNode_def, Polynomial.Chebyshev.T_real_cos]
      congr 1
      dsimp [a, b]
      push_cast
      field_simp [hNq_ne]
    rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.cos (a * (k : ℝ) + b)) Nq
  have htrig := Real.sin_mul_sum_cos Nq a b
  have ha_half : a / 2 = (m : ℝ) * Real.pi / (2 * (Nq : ℝ)) := by
    dsimp [a]
    ring
  have hsin_ne : Real.sin (a / 2) ≠ 0 := by
    rw [ha_half]
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · positivity
    · have hden : (0 : ℝ) < 2 * (Nq : ℝ) := by positivity
      have hm_lt : (m : ℝ) < 2 * (Nq : ℝ) := by exact_mod_cast hm2
      have hfrac : (m : ℝ) / (2 * (Nq : ℝ)) < 1 := (div_lt_one hden).mpr hm_lt
      have hmul := mul_lt_mul_of_pos_right hfrac Real.pi_pos
      simpa [mul_div_right_comm] using hmul
  have hrhs : Real.sin ((Nq : ℝ) * a / 2) * Real.cos (((Nq : ℝ) - 1) * a / 2 + b) = 0 := by
    have h1 : (Nq : ℝ) * a / 2 = (m : ℝ) * Real.pi / 2 := by
      dsimp [a]
      field_simp [hNq_ne]
    have h2 : ((Nq : ℝ) - 1) * a / 2 + b = (m : ℝ) * Real.pi / 2 := by
      dsimp [a, b]
      field_simp [hNq_ne]
      ring
    rw [h1, h2]
    have hdbl := Real.sin_two_mul ((m : ℝ) * Real.pi / 2)
    have htwo_mul : 2 * ((m : ℝ) * Real.pi / 2) = (m : ℝ) * Real.pi := by ring
    rw [htwo_mul, Real.sin_nat_mul_pi] at hdbl
    linarith
  rw [hsum_eq]
  exact (mul_eq_zero.mp (htrig.trans hrhs)).resolve_left hsin_ne

/-- Discrete orthogonality of distinct first-kind Chebyshev polynomials under the
Gauss--Chebyshev rule: for $m \neq n$ with $m + n < 2 N_q$,
$\sum_{k=0}^{N_q - 1} w_k (T_m)_{\mathbb{R}}(\xi_k) (T_n)_{\mathbb{R}}(\xi_k) = 0$. -/
theorem gaussChebyshevSum_chebyshevT_mul_eq_zero {Nq m n : ℕ}
    (hmn : m ≠ n) (hdeg : m + n < 2 * Nq) :
    gaussChebyshevSum Nq
      (fun ξ ↦ (Polynomial.Chebyshev.T ℝ m).eval ξ * (Polynomial.Chebyshev.T ℝ n).eval ξ) = 0 := by
  rw [gaussChebyshevSum_eq_mul_sum]
  suffices h :
      ∑ k : Fin Nq,
        (Polynomial.Chebyshev.T ℝ m).eval (gaussChebyshevNode Nq k) *
          (Polynomial.Chebyshev.T ℝ n).eval (gaussChebyshevNode Nq k) = 0 by
    rw [h, mul_zero]
  simp_rw [Polynomial.Chebyshev.eval_T_mul_eval_T_nat_real, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have h1 : 1 ≤ m + n := by omega
  have h2 : 1 ≤ Int.natAbs ((m : ℤ) - n) := by omega
  have h3 : Int.natAbs ((m : ℤ) - n) < 2 * Nq := by omega
  have hs1 := sum_eval_chebyshevT_gaussChebyshevNode_eq_zero h1 hdeg
  have hs2 := sum_eval_chebyshevT_gaussChebyshevNode_eq_zero h2 h3
  push_cast at hs1
  rw [hs1, hs2, add_zero, mul_zero]

/-- Exactness of $N_q$-point Gauss--Chebyshev quadrature on every Chebyshev basis polynomial
$T_m$ of degree $m < 2 N_q$. -/
theorem gaussChebyshevSum_chebyshevT_eq_integral {Nq m : ℕ} (hm : m < 2 * Nq) :
    gaussChebyshevSum Nq (fun ξ ↦ (Polynomial.Chebyshev.T ℝ m).eval ξ) =
      ∫ θ in (0 : ℝ)..Real.pi, (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) := by
  have hNq : 0 < Nq := by omega
  simp_rw [Polynomial.Chebyshev.T_real_cos]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [gaussChebyshevSum_def]
    simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]
    exact sum_gaussChebyshevWeight hNq
  · have hint :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℤ) * θ)) =
          if (m : ℤ) = 0 then Real.pi else 0 :=
      TauCeti.integral_cos_int_mul (m : ℤ)
    have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
    simp only [hm_ne, ↓reduceIte] at hint
    rw [hint, gaussChebyshevSum_eq_mul_sum,
      sum_eval_chebyshevT_gaussChebyshevNode_eq_zero hm_pos hm, mul_zero]

private theorem continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    have h1 : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    exact h1.add h2

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hcont_j : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have hcont_s : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      continuous_finset_sum_fun s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hcont_j.intervalIntegrable a b)
      (hcont_s.intervalIntegrable a b), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact Gauss--Chebyshev polynomial quadrature: for every real polynomial $P \in \mathbb{R}[X]$
with $\deg P < 2 N_q$,
$\sum_{k=0}^{N_q - 1} w_k P(\xi_k) = \int_0^\pi P(\cos\theta)\,d\theta$. -/
theorem gaussChebyshevSum_poly_eq_integral (Nq : ℕ) (P : ℝ[X])
    (hP : P.degree < ((2 * Nq : ℕ) : WithBot ℕ)) :
    gaussChebyshevSum Nq (fun ξ ↦ P.eval ξ) =
      ∫ θ in (0 : ℝ)..Real.pi, P.eval (Real.cos θ) := by
  rcases Nat.eq_zero_or_pos Nq with rfl | hNq
  · have hP0 : P = 0 := by
      cases hdeg : P.degree with
      | bot => exact Polynomial.degree_eq_bot.mp hdeg
      | coe n =>
        rw [hdeg] at hP
        exfalso
        exact Nat.not_lt_zero n (Nat.cast_lt.mp hP)
    subst hP0
    simp [gaussChebyshevSum_def]
  · set d : ℕ := 2 * Nq - 1
    have hd_succ : d + 1 = 2 * Nq := by omega
    have hP_mem : P ∈ Polynomial.degreeLE ℝ d := by
      rw [Polynomial.mem_degreeLE]
      cases hdeg : P.degree with
      | bot => simp
      | coe n =>
        rw [hdeg] at hP
        have hn : n < 2 * Nq := Nat.cast_lt.mp hP
        exact Nat.cast_le.mpr (by omega)
    have hP_eval :
        ∀ ξ : ℝ,
          P.eval ξ =
            ∑ i : Fin (d + 1),
              Polynomial.Chebyshev.chebyshevReprCoeff d P hP_mem i *
                (Polynomial.Chebyshev.T ℝ i).eval ξ :=
      Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hP_mem
    have hlhs :
        gaussChebyshevSum Nq (fun ξ ↦ P.eval ξ) =
          ∑ i : Fin (d + 1),
            Polynomial.Chebyshev.chebyshevReprCoeff d P hP_mem i *
              gaussChebyshevSum Nq (fun ξ ↦ (Polynomial.Chebyshev.T ℝ i).eval ξ) := by
      have hfun :
          (fun ξ ↦ P.eval ξ) =
            fun ξ ↦
              ∑ i : Fin (d + 1),
                Polynomial.Chebyshev.chebyshevReprCoeff d P hP_mem i *
                  (Polynomial.Chebyshev.T ℝ i).eval ξ :=
        funext hP_eval
      rw [hfun, gaussChebyshevSum_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact gaussChebyshevSum_const_mul Nq _ _
    have hrhs :
        (∫ θ in (0 : ℝ)..Real.pi, P.eval (Real.cos θ)) =
          ∑ i : Fin (d + 1),
            Polynomial.Chebyshev.chebyshevReprCoeff d P hP_mem i *
              ∫ θ in (0 : ℝ)..Real.pi, (Polynomial.Chebyshev.T ℝ i).eval (Real.cos θ) := by
      simp_rw [hP_eval (Real.cos _)]
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact intervalIntegral.integral_const_mul _ _
      · intro i _
        exact continuous_const.mul
          ((Polynomial.Chebyshev.T ℝ i).continuous.comp Real.continuous_cos)
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaussChebyshevSum_chebyshevT_eq_integral (by omega)]

/-! ### Change-of-variables bridge to unweighted integrals on $[-1, 1]$ -/

/-- Trigonometric substitution $\xi = \cos\theta$ relating unweighted integrals on $[-1, 1]$ to
weighted integrals on $[0, \pi]$:
$$\int_{-1}^1 f(\xi)\,d\xi = \int_0^\pi f(\cos\theta)\sin\theta\,d\theta.$$
Because $\sin\theta_k = \sqrt{1 - \xi_k^2}$ at each node $\xi_k = \cos\theta_k$ with
$\theta_k \in (0, \pi)$, multiplying the Gauss--Chebyshev weights $w_k = \pi / N_q$ by the
Chebyshev weight factor $\sqrt{1 - \xi_k^2}$ converts weighted Gauss--Chebyshev quadrature
$\sum_{k=0}^{N_q - 1} w_k g(\xi_k) \approx \int_{-1}^1 \frac{g(\xi)}{\sqrt{1 - \xi^2}}\,d\xi$
into the unweighted quadrature rule $\sum_{k=0}^{N_q - 1} w_k \sqrt{1 - \xi_k^2}\,f(\xi_k)
\approx \int_{-1}^1 f(\xi)\,d\xi$ used for the Galerkin--Ritz stiffness, mass, and nonlinear
integrals in Section 3.6. -/
theorem integral_Icc_eq_integral_cos_mul_sin {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ξ in (-1 : ℝ)..1, f ξ = ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ := by
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := f)
      (fun θ _ ↦ Real.hasDerivAt_cos θ)
      Real.continuous_sin.neg.continuousOn hf
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg,
    Real.cos_zero, Real.cos_pi] at hsub
  rw [intervalIntegral.integral_symm (-1) 1] at hsub
  exact neg_inj.mp hsub.symm

/-- At every Gauss--Chebyshev node $\xi_k = \cos\theta_k$ ($0 < N_q$), the Chebyshev weight factor
$\sqrt{1 - \xi_k^2}$ equals $\sin\theta_k$. -/
theorem sqrt_one_sub_gaussChebyshevNode_sq {Nq : ℕ} (hNq : 0 < Nq) (k : Fin Nq) :
    Real.sqrt (1 - gaussChebyshevNode Nq k ^ 2) =
      Real.sin (((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi) := by
  change Real.sqrt (1 - Real.cos (gaussChebyshevAngle Nq k) ^ 2) =
    Real.sin (gaussChebyshevAngle Nq k)
  rw [← Real.sin_sq]
  exact Real.sqrt_sq
    (Real.sin_pos_of_pos_of_lt_pi (gaussChebyshevAngle_pos hNq k)
      (gaussChebyshevAngle_lt_pi hNq k)).le

/-- Multiplying the Gauss--Chebyshev weights $w_k$ by $\sqrt{1 - \xi_k^2}$ evaluates
$f(\cos\theta_k)\sin\theta_k$ at the midpoint angles $\theta_k = \frac{2k + 1}{2 N_q}\pi$,
matching the integrand $f(\cos\theta)\sin\theta$ in `integral_Icc_eq_integral_cos_mul_sin`. -/
theorem gaussChebyshevSum_sqrt_mul_eq_sum_sin {Nq : ℕ} (hNq : 0 < Nq) (f : ℝ → ℝ) :
    gaussChebyshevSum Nq (fun ξ ↦ Real.sqrt (1 - ξ ^ 2) * f ξ) =
      ∑ k : Fin Nq,
        gaussChebyshevWeight Nq *
          (f (Real.cos (((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi)) *
            Real.sin (((2 * k.1 + 1 : ℕ) : ℝ) / (2 * (Nq : ℝ)) * Real.pi)) := by
  simp only [gaussChebyshevSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sqrt_one_sub_gaussChebyshevNode_sq hNq k, gaussChebyshevNode_def]
  ring

/-- Exact Gauss--Chebyshev evaluation of weighted integrals
$\int_{-1}^1 \sqrt{1 - \xi^2}\,P(\xi)\,d\xi = \sum_{k=0}^{N_q - 1} w_k (1 - \xi_k^2) P(\xi_k)$
for every real polynomial $P \in \mathbb{R}[X]$ with $\deg P < 2 N_q - 2$. -/
theorem integral_Icc_sqrt_mul_poly_eq_gaussChebyshevSum {Nq : ℕ} (hNq : 0 < Nq) (P : ℝ[X])
    (hP : P.degree < ((2 * Nq - 2 : ℕ) : WithBot ℕ)) :
    ∫ ξ in (-1 : ℝ)..1, Real.sqrt (1 - ξ ^ 2) * P.eval ξ =
      gaussChebyshevSum Nq (fun ξ ↦ (1 - ξ ^ 2) * P.eval ξ) := by
  have hcont : Continuous (fun ξ ↦ Real.sqrt (1 - ξ ^ 2) * P.eval ξ) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul P.continuous
  rw [integral_Icc_eq_integral_cos_mul_sin hcont]
  let Q : ℝ[X] := (1 - Polynomial.X ^ 2) * P
  have hQ_deg : Q.degree < ((2 * Nq : ℕ) : WithBot ℕ) := by
    have h1x : ((1 : ℝ[X]) - Polynomial.X ^ 2).degree ≤ (2 : WithBot ℕ) := by
      compute_degree!
    cases hdeg : P.degree with
    | bot =>
      have hP0 : P = 0 := Polynomial.degree_eq_bot.mp hdeg
      have hQ0 : Q = 0 := by simp [Q, hP0]
      rw [hQ0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (2 * Nq)
    | coe n =>
      rw [hdeg] at hP
      have hn : n < 2 * Nq - 2 := Nat.cast_lt.mp hP
      calc
        Q.degree ≤ ((1 : ℝ[X]) - Polynomial.X ^ 2).degree + P.degree :=
          Polynomial.degree_mul_le _ _
        _ ≤ (2 : WithBot ℕ) + (n : WithBot ℕ) := by
          rw [hdeg]
          exact add_le_add_left h1x _
        _ = ((2 + n : ℕ) : WithBot ℕ) := by norm_cast
        _ < ((2 * Nq : ℕ) : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
  have hquad := gaussChebyshevSum_poly_eq_integral Nq Q hQ_deg
  have hint_eq :
      (∫ θ in (0 : ℝ)..Real.pi,
        (Real.sqrt (1 - Real.cos θ ^ 2) * P.eval (Real.cos θ)) * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Q.eval (Real.cos θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [hsc]
      exact Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)
    rw [hsqrt]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, hsc]
    ring
  rw [hint_eq, ← hquad]
  simp only [gaussChebyshevSum_def, Q, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]

end Papers.arxiv_2509_11946
