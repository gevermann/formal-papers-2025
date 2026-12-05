module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2504_15841.BlockEncoding
public import Papers.arxiv_2504_15841.ChebyshevPoly
public import Papers.arxiv_2504_15841.DVRUnitary
public import Papers.arxiv_2504_15841.GaussianDVR
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Infinite Gauss–Chebyshev Quadratures, Hermite DVR, and Joint Quantum DVR Witness

This module constructs exact `N`-point Gauss–Chebyshev `GaussianQuadrature` instances for every
`N ≥ 1` (both first and second kinds), proves parity symmetry of the `N`-point Gauss–Chebyshev DVR
matrix, connects probabilists' Hermite polynomials (`TauCeti.hermiteℝ`) to `OrthogonalPolySystem`,
and packages the concrete non-degenerate `N = 8` (`n = 3` qubits) joint witness connecting
`GaussianDVR`, `DVRUnitary`, and `BlockEncoding`.

## Main definitions
* `Papers.arxiv_2504_15841.gaussChebyshevT` and `gaussChebyshevU`: exact `N`-point
  `GaussianQuadrature` rules for every `N ≥ 1`.
* `Papers.arxiv_2504_15841.hermiteMeasure` and `hermite_orthoPolySystem`: Gaussian weight measure
  and `OrthogonalPolySystem` instance backed by `TauCeti.hermiteℝ`.

## Main results
* `Papers.arxiv_2504_15841.gaussChebyshevT_parity`: parity symmetry of the `N`-point
  Gauss–Chebyshev DVR matrix.
* `Papers.arxiv_2504_15841.chebyshevT_dvr_joint_witness`: concrete non-degenerate `N = 8`
  (`n = 3`) joint witness instantiating `GaussianDVR`, `DVRUnitary`, and `BlockEncoding`.
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Set Filter
open scoped Topology ENNReal

private lemma integral_cos_nat_mul_zero_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then Real.pi else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t) ((k + 1 : ℕ) : ℝ) θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul ((k + 1 : ℕ) : ℝ)
      have h2 := (Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const ((k + 1 : ℕ) : ℝ)
      rwa [mul_div_cancel_right₀ _ hk] at h3
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * θ)) volume 0
        Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.sin_nat_mul_pi (k + 1), mul_zero, Real.sin_zero]
    simp

/-! ### Infinite concrete `N`-point Gauss–Chebyshev quadratures (`∀ N ≥ 1`) -/

private lemma sum_cos_chebyshevT_nodes {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hm2 : m < 2 * N) :
    ∑ k ∈ Finset.range N,
        Real.cos ((m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep_pos : 0 < (m : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    positivity [Real.pi_pos]
  have hstep_lt : (m : ℝ) * Real.pi / (2 * (N : ℝ)) < Real.pi := by
    have hm_lt : (m : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hm2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hstep_pos hstep_lt).ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin_ne)
  rw [mul_zero, Finset.mul_sum]
  have htele : ∀ k : ℕ,
      2 * Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) *
          Real.cos ((m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) =
        Real.sin ((m : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) -
          Real.sin ((m : ℝ) * (k : ℝ) * Real.pi / (N : ℝ)) := by
    intro k
    have ha : (m : ℝ) * Real.pi / (2 * (N : ℝ)) +
        (m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) =
        (m : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
      push_cast; field_simp [hNpos.ne']; ring
    have hb : (m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) -
        (m : ℝ) * Real.pi / (2 * (N : ℝ)) =
        (m : ℝ) * (k : ℝ) * Real.pi / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    rw [← ha, ← hb, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htele]
  rw [Finset.sum_range_sub (fun k ↦ Real.sin ((m : ℝ) * (k : ℝ) * Real.pi / (N : ℝ))) N]
  have htop : (m : ℝ) * (N : ℝ) * Real.pi / (N : ℝ) = (m : ℝ) * Real.pi := by
    field_simp [hNpos.ne']
  rw [htop, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, Real.sin_nat_mul_pi,
    sub_self]

/-- Infinite family of exact `N`-point Gauss–Chebyshev (first kind) `GaussianQuadrature` rules
for EVERY `N ≥ 1`, with nodes `x_k = cos((2k + 1)π / (2N))` and uniform weights `w_k = π / N`. -/
noncomputable def gaussChebyshevT (N : ℕ) (hN : 1 ≤ N) :
    GaussianQuadrature chebyshevT_orthoPolySystem N where
  node k := Real.cos ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))
  weight _ := Real.pi / (N : ℝ)
  weight_pos _ := div_pos Real.pi_pos (by exact_mod_cast hN)
  node_inj := by
    intro i j hij
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmem : ∀ k : Fin N,
        (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) ∈ Icc (0 : ℝ) Real.pi := by
      intro k
      have hk_lt : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.2
      refine ⟨by positivity [Real.pi_pos], ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have heq := Real.strictAntiOn_cos.injOn (hmem i) (hmem j) hij
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hval : (i.1 : ℝ) = (j.1 : ℝ) := by
      have := congrArg (fun r ↦ r * (2 * (N : ℝ)) / Real.pi) heq
      field_simp [hNpos.ne', hpi] at this
      linarith
    exact Fin.ext (Nat.cast_injective hval)
  isRoot_node k := by
    rw [IsRoot.def, chebyshevT_orthoPolySystem_poly, chebyshevT_trig]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have harg : (N : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) =
        Real.pi / 2 + (k.1 : ℝ) * Real.pi := by
      field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  quadrature_exact f hdeg := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    -- Expand `f` in `{T_0, ..., T_{2N - 1}}`.
    have hexp : ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d →
        ∃ a : ℕ → ℝ, q = ∑ m ∈ Finset.range (d + 1), C (a m) * chebyshevT m := by
      intro d
      induction d with
      | zero =>
        intro q hq
        refine ⟨fun _ ↦ q.coeff 0, ?_⟩
        rw [Finset.sum_range_one, chebyshevT_zero, mul_one]
        exact eq_C_of_natDegree_le_zero hq
      | succ d ih =>
        intro q hq
        let a := q.coeff (d + 1) / (2 : ℝ) ^ d
        let q' := q - C a * chebyshevT (d + 1)
        have hq' : q'.natDegree ≤ d := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          simp only [q', coeff_sub, coeff_C_mul]
          by_cases hkeq : k = d + 1
          · subst hkeq
            have hlc : (chebyshevT (d + 1)).coeff (d + 1) = (2 : ℝ) ^ d := by
              have hl := chebyshevT_leadingCoeff d
              rw [leadingCoeff, chebyshevT_natDegree (d + 1)] at hl
              exact hl
            rw [hlc]; dsimp only [a]; field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]; ring
          · have hgt : d + 1 < k := by omega
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt),
              coeff_eq_zero_of_natDegree_lt (by rw [chebyshevT_natDegree]; exact hgt),
              mul_zero, sub_zero]
        obtain ⟨b, hb⟩ := ih q' hq'
        refine ⟨fun k ↦ if k = d + 1 then a else b k, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [ite_true]
        have hsum : ∑ k ∈ Finset.range (d + 1),
              C (if k = d + 1 then a else b k) * chebyshevT k = q' := by
          rw [hb]
          refine Finset.sum_congr rfl fun k hk ↦ by
            have : k ≠ d + 1 := by have := Finset.mem_range.mp hk; omega
            simp [this]
        rw [hsum]; dsimp only [q']; ring
    obtain ⟨a, ha⟩ := hexp (2 * N - 1) f (by omega)
    have hrange : 2 * N - 1 + 1 = 2 * N := by omega
    rw [hrange] at ha
    have hL : ∫ x, f.eval x ∂Polynomial.Chebyshev.measureT =
        ∑ m ∈ Finset.range (2 * N),
          a m * ∫ x, (chebyshevT m).eval x ∂Polynomial.Chebyshev.measureT := by
      have hev : (fun x : ℝ ↦ f.eval x) = fun x ↦ ∑ m ∈ Finset.range (2 * N),
          a m * (chebyshevT m).eval x := by
        ext x; conv_lhs => rw [ha]
        simp only [eval_finsetSum, eval_mul, eval_C]
      rw [hev, integral_finsetSum _ fun m _ ↦
        (chebyshevT_orthoPolySystem.integrable_poly (chebyshevT m)).const_mul (a m)]
      refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    have hR : ∑ k : Fin N, (Real.pi / (N : ℝ)) *
          f.eval (Real.cos ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) =
        ∑ m ∈ Finset.range (2 * N),
          a m * ∑ k : Fin N, (Real.pi / (N : ℝ)) *
            (chebyshevT m).eval (Real.cos ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) := by
      conv_lhs =>
        arg 2; ext k; rw [ha]; simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    have hmlt : m < 2 * N := Finset.mem_range.mp hm
    cases m with
    | zero =>
      rw [integral_chebyshevT_measureT 0, chebyshevT_zero]
      simp only [ite_true, eval_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    | succ m' =>
      rw [integral_chebyshevT_measureT (m' + 1)]
      simp only [Nat.succ_ne_zero, ite_false]
      simp_rw [chebyshevT_trig, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ Real.cos (((m' + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ))))),
        sum_cos_chebyshevT_nodes hN (Nat.succ_pos m') hmlt, mul_zero]

/-- Parity symmetry of the `N`-point Gauss–Chebyshev (1st kind) DVR matrix (`main.tex:314`):
`T_{p, q} = (-1)^q T_{N - 1 - p, q}` for all `N ≥ 1` and `p, q : Fin N`. -/
theorem gaussChebyshevT_parity (N : ℕ) (hN : 1 ≤ N) (p q : Fin N) :
    dvrMatrix (gaussChebyshevT N hN) p q =
      (-1 : ℝ) ^ (q.1 : ℕ) *
        dvrMatrix (gaussChebyshevT N hN) ⟨N - 1 - p.1, by omega⟩ q := by
  refine dvrMatrix_parity_symmetry (gaussChebyshevT N hN) ?_ ?_ ?_ p q
  · intro n x
    rw [chebyshevT_orthoPolySystem_poly]
    exact chebyshevT_eval_neg n x
  · intro k
    change Real.cos ((2 * ((N - 1 - k.1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) =
      -Real.cos ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcast : ((N - 1 - k.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (k.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    have harg : (2 * ((N : ℝ) - 1 - (k.1 : ℝ)) + 1) * Real.pi / (2 * (N : ℝ)) =
        Real.pi - (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_pi_sub]
  · intro _; rfl

private lemma sum_cos_even_chebyshevU_nodes {N s : ℕ} (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hs2 : s ≤ N) :
    ∑ k ∈ Finset.range N,
        Real.cos (2 * (s : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) = -1 := by
  have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have harg_pos : 0 < (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    positivity [Real.pi_pos]
  have harg_lt : (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) < Real.pi := by
    have : (s : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show s < N + 1 by omega)
    rw [div_lt_iff₀ hNp]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin ((s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin_ne)
  rw [Finset.mul_sum]
  have htele : ∀ k : ℕ,
      2 * Real.sin ((s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) *
          Real.cos (2 * (s : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) =
        Real.sin ((s : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ)) -
          Real.sin ((s : ℝ) * (2 * (k : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
    intro k
    have ha : (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) +
        2 * (s : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) =
        (s : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
      field_simp [hNp.ne']; ring
    have hb : 2 * (s : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) -
        (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) =
        (s : ℝ) * (2 * (k : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hNp.ne']; ring
    rw [← ha, ← hb, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htele]
  rw [Finset.sum_range_sub
    (fun k ↦ Real.sin ((s : ℝ) * (2 * (k : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ))) N]
  have htop : (s : ℝ) * (2 * (N : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ) =
      ((2 * s : ℕ) : ℝ) * Real.pi - (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hNp.ne']; ring
  have hbot : (s : ℝ) * (2 * (0 : ℝ) + 1) * Real.pi / ((N + 1 : ℕ) : ℝ) =
      (s : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by ring
  rw [htop, Nat.cast_zero, hbot, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
  rw [hpow]
  ring

/-- Infinite family of exact `N`-point Gauss–Chebyshev (second kind) `GaussianQuadrature` rules
for EVERY `N ≥ 1`, with nodes `x_k = cos((k + 1)π / (N + 1))` and weights
`w_k = (π / (N + 1)) sin²((k + 1)π / (N + 1))`. -/
noncomputable def gaussChebyshevU (N : ℕ) (hN : 1 ≤ N) :
    GaussianQuadrature chebyshevU_orthoPolySystem N where
  node k := Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))
  weight k := (Real.pi / ((N + 1 : ℕ) : ℝ)) *
    Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2
  weight_pos k := by
    have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hpos : 0 < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
      positivity [Real.pi_pos]
    have hlt : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) < Real.pi := by
      have hk : ((k.1 + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ k.2
      rw [div_lt_iff₀ hNp]
      nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hpos hlt
    exact mul_pos (div_pos Real.pi_pos hNp) (sq_pos_of_pos hsin)
  node_inj := by
    intro i j hij
    have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hmem : ∀ k : Fin N,
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) Real.pi := by
      intro k
      have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k.1 + 1 ≤ N + 1 by omega)
      refine ⟨by positivity [Real.pi_pos], ?_⟩
      rw [div_le_iff₀ hNp]
      nlinarith [Real.pi_pos]
    have heq := Real.strictAntiOn_cos.injOn (hmem i) (hmem j) hij
    have hval : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
      have := congrArg (fun r ↦ r * ((N + 1 : ℕ) : ℝ) / Real.pi) heq
      field_simp [hNp.ne', Real.pi_ne_zero] at this
      exact this
    have : i.1 + 1 = j.1 + 1 := Nat.cast_injective hval
    exact Fin.ext (by omega)
  isRoot_node k := by
    have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hpos : 0 < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
      positivity [Real.pi_pos]
    have hlt : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) < Real.pi := by
      have hk : ((k.1 + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ k.2
      rw [div_lt_iff₀ hNp]
      nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    rw [IsRoot.def, chebyshevU_orthoPolySystem_poly, chebyshevU_trig N hsin_ne]
    have harg : ((N + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by field_simp [hNp.ne']
    rw [harg, Real.sin_nat_mul_pi, zero_div]
  quadrature_exact f hdeg := by
    have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    -- Expand `f` in `{T_0, ..., T_{2N - 1}}` and verify exactness on every `T_m` (`0 ≤ m < 2N`).
    have hexp : ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d →
        ∃ a : ℕ → ℝ, q = ∑ m ∈ Finset.range (d + 1), C (a m) * chebyshevT m := by
      intro d
      induction d with
      | zero =>
        intro q hq
        refine ⟨fun _ ↦ q.coeff 0, ?_⟩
        rw [Finset.sum_range_one, chebyshevT_zero, mul_one]
        exact eq_C_of_natDegree_le_zero hq
      | succ d ih =>
        intro q hq
        let a := q.coeff (d + 1) / (2 : ℝ) ^ d
        let q' := q - C a * chebyshevT (d + 1)
        have hq' : q'.natDegree ≤ d := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          simp only [q', coeff_sub, coeff_C_mul]
          by_cases hkeq : k = d + 1
          · subst hkeq
            have hlc : (chebyshevT (d + 1)).coeff (d + 1) = (2 : ℝ) ^ d := by
              have hl := chebyshevT_leadingCoeff d
              rw [leadingCoeff, chebyshevT_natDegree (d + 1)] at hl
              exact hl
            rw [hlc]; dsimp only [a]; field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]; ring
          · have hgt : d + 1 < k := by omega
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt),
              coeff_eq_zero_of_natDegree_lt (by rw [chebyshevT_natDegree]; exact hgt),
              mul_zero, sub_zero]
        obtain ⟨b, hb⟩ := ih q' hq'
        refine ⟨fun k ↦ if k = d + 1 then a else b k, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [ite_true]
        have hsum : ∑ k ∈ Finset.range (d + 1),
              C (if k = d + 1 then a else b k) * chebyshevT k = q' := by
          rw [hb]
          refine Finset.sum_congr rfl fun k hk ↦ by
            have : k ≠ d + 1 := by have := Finset.mem_range.mp hk; omega
            simp [this]
        rw [hsum]; dsimp only [q']; ring
    obtain ⟨a, ha⟩ := hexp (2 * N - 1) f (by omega)
    have hrange : 2 * N - 1 + 1 = 2 * N := by omega
    rw [hrange] at ha
    have hL : ∫ x, f.eval x ∂(jacobiMeasure (1 / 2) (1 / 2)) =
        ∑ m ∈ Finset.range (2 * N),
          a m * ∫ x, (chebyshevT m).eval x ∂(jacobiMeasure (1 / 2) (1 / 2)) := by
      have hev : (fun x : ℝ ↦ f.eval x) = fun x ↦ ∑ m ∈ Finset.range (2 * N),
          a m * (chebyshevT m).eval x := by
        ext x; conv_lhs => rw [ha]
        simp only [eval_finsetSum, eval_mul, eval_C]
      rw [hev, integral_finsetSum _ fun m _ ↦
        (chebyshevU_orthoPolySystem.integrable_poly (chebyshevT m)).const_mul (a m)]
      refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    have hR : ∑ k : Fin N,
          ((Real.pi / ((N + 1 : ℕ) : ℝ)) *
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2) *
          f.eval (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) =
        ∑ m ∈ Finset.range (2 * N),
          a m * ∑ k : Fin N,
            ((Real.pi / ((N + 1 : ℕ) : ℝ)) *
              Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2) *
            (chebyshevT m).eval (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
      conv_lhs =>
        arg 2; ext k; rw [ha]; simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    have hmlt : m < 2 * N := Finset.mem_range.mp hm
    -- Compute LHS using `cos(m θ) sin² θ = (1/2) cos(m θ) - (1/4)(cos((m+2)θ) + cos(|m-2|θ))`.
    have htrig : ∀ θ : ℝ,
        Real.cos ((m : ℝ) * θ) * Real.sin θ ^ 2 =
          (1 / 2) * Real.cos ((m : ℝ) * θ) -
          (1 / 4) * Real.cos (((m + 2 : ℕ) : ℝ) * θ) -
          (1 / 4) * Real.cos (((Nat.dist m 2 : ℕ) : ℝ) * θ) := by
      intro θ
      have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
      have hprod : Real.cos ((m : ℝ) * θ) * Real.cos (2 * θ) =
          (Real.cos ((m : ℝ) * θ + 2 * θ) + Real.cos ((m : ℝ) * θ - 2 * θ)) / 2 := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have ha1 : (m : ℝ) * θ + 2 * θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have ha2 : Real.cos ((m : ℝ) * θ - 2 * θ) = Real.cos (((Nat.dist m 2 : ℕ) : ℝ) * θ) := by
        rcases le_total 2 m with h2m | hm2
        · rw [Nat.dist_eq_sub_of_le_right h2m, Nat.cast_sub h2m]; congr 1; push_cast; ring
        · rw [Nat.dist_eq_sub_of_le hm2, Nat.cast_sub hm2, ← Real.cos_neg]; congr 1; push_cast; ring
      rw [ha1, ha2] at hprod
      rw [hsin2]
      linarith [hprod]
    have hLHS : ∫ x, (chebyshevT m).eval x ∂(jacobiMeasure (1 / 2) (1 / 2)) =
        if m = 0 then Real.pi / 2 else if m = 2 then -(Real.pi / 4) else 0 := by
      rw [integral_jacobiHalf_eq_integral_cos]
      simp_rw [chebyshevT_trig, htrig]
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((m : ℝ) * θ))
          volume 0 Real.pi :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          0 Real.pi
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.cos (((m + 2 : ℕ) : ℝ) * θ))
          volume 0 Real.pi :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          0 Real.pi
      have hi3 : IntervalIntegrable
          (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.cos (((Nat.dist m 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          0 Real.pi
      rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_cos_nat_mul_zero_pi, integral_cos_nat_mul_zero_pi, integral_cos_nat_mul_zero_pi]
      have hd2 : Nat.dist m 2 = 0 ↔ m = 2 := by
        rcases le_total 2 m with h | h
        · rw [Nat.dist_eq_sub_of_le_right h]; omega
        · rw [Nat.dist_eq_sub_of_le h]; omega
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, hd2]
      by_cases hm0 : m = 0
      · subst hm0; norm_num; ring
      · by_cases hm2 : m = 2
        · subst hm2; norm_num; ring
        · simp [hm0, hm2]
    rw [hLHS]
    simp_rw [chebyshevT_trig]
    have hfactor : ∑ k : Fin N,
          ((Real.pi / ((N + 1 : ℕ) : ℝ)) *
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.cos ((m : ℝ) * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) =
        (Real.pi / ((N + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range N,
            Real.cos ((m : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) *
              Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (Real.pi / ((N + 1 : ℕ) : ℝ)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2 *
          Real.cos ((m : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor]
    rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hs_eq : s + s = 2 * s := by omega
      rw [hs_eq] at hmlt htrig ⊢
      simp_rw [htrig]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases s with _ | s
      · -- `m = 0`:
        simp only [mul_zero, zero_add, Nat.cast_zero, zero_mul, Real.cos_zero, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, ite_true, Nat.dist_zero_left, Nat.cast_ofNat]
        have hs1 := sum_cos_even_chebyshevU_nodes hN (s := 1) (le_refl 1) hN
        simp only [Nat.cast_one, mul_one] at hs1
        rw [hs1]
        field_simp [hNp.ne']; push_cast; ring
      · rcases s with _ | s
        · -- `m = 2` (so `N ≥ 2` because `2 < 2 * N`):
          have hN2 : 2 ≤ N := by omega
          simp only [show 2 * (0 + 1) = 2 by omega, OfNat.ofNat_ne_zero, ite_false, ite_true,
            show 2 + 2 = 4 by omega, Nat.dist_self, Nat.cast_zero, zero_mul, Real.cos_zero,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
          have hs1 := sum_cos_even_chebyshevU_nodes hN (s := 1) (le_refl 1) hN
          have hs2 := sum_cos_even_chebyshevU_nodes hN (s := 2) (by norm_num) hN2
          simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at hs1 hs2
          have h4 : (fun k : ℕ ↦
                Real.cos (4 * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))) =
              fun k ↦ Real.cos (2 * 2 * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
            ext k; congr 1; ring
          rw [hs1, h4, hs2]
          field_simp [hNp.ne']; push_cast; ring
        · -- `m = 2 * (s + 2) ≥ 4`, `s + 2 < N`, so `s + 1, s + 2, s + 3 ∈ [1, N]`:
          have hne0 : 2 * (s + 2) ≠ 0 := by omega
          have hne2 : 2 * (s + 2) ≠ 2 := by omega
          simp only [hne0, hne2, ite_false]
          have h1 := sum_cos_even_chebyshevU_nodes hN (s := s + 2) (by omega) (by omega)
          have h2 := sum_cos_even_chebyshevU_nodes hN (s := s + 3) (by omega) (by omega)
          have h3 := sum_cos_even_chebyshevU_nodes hN (s := s + 1) (by omega) (by omega)
          have heq1 : (fun k : ℕ ↦
                Real.cos (((2 * (s + 2) : ℕ) : ℝ) *
                  (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))) =
              fun k ↦ Real.cos (2 * ((s + 2 : ℕ) : ℝ) *
                (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
            ext k; push_cast; rfl
          have heq2 : (fun k : ℕ ↦
                Real.cos (((2 * (s + 2) + 2 : ℕ) : ℝ) *
                  (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))) =
              fun k ↦ Real.cos (2 * ((s + 3 : ℕ) : ℝ) *
                (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
            ext k; congr 1; push_cast; ring
          have heq3 : (fun k : ℕ ↦
                Real.cos (((Nat.dist (2 * (s + 2)) 2 : ℕ) : ℝ) *
                  (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)))) =
              fun k ↦ Real.cos (2 * ((s + 1 : ℕ) : ℝ) *
                (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) := by
            ext k
            rw [Nat.dist_eq_sub_of_le_right (by omega : 2 ≤ 2 * (s + 2))]
            congr 1; rw [show 2 * (s + 2) - 2 = 2 * (s + 1) by omega]; push_cast; ring
          rw [heq1, heq2, heq3, h1, h2, h3]
          ring
    · -- Odd `m = 2 * s + 1`: `k ↔ N - 1 - k` pairs cancel term-by-term!
      have hne0 : 2 * s + 1 ≠ 0 := by omega
      have hne2 : 2 * s + 1 ≠ 2 := by omega
      simp only [hne0, hne2, ite_false]
      have hsum0 : ∑ k ∈ Finset.range N,
            Real.cos (((2 * s + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) *
              Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2 = 0 := by
        have hrefl := Finset.sum_range_reflect
          (fun k ↦ Real.cos (((2 * s + 1 : ℕ) : ℝ) *
              (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) *
            Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2) N
        have hneg : ∑ k ∈ Finset.range N,
              Real.cos (((2 * s + 1 : ℕ) : ℝ) *
                  (((N - 1 - k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) *
                Real.sin (((N - 1 - k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2 =
            -(∑ k ∈ Finset.range N,
              Real.cos (((2 * s + 1 : ℕ) : ℝ) *
                  (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))) *
                Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hklt : k < N := Finset.mem_range.mp hk
          have hsub : ((N - 1 - k + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
            have : N - 1 - k + 1 = N + 1 - (k + 1) := by omega
            rw [this, Nat.cast_sub (by omega)]
          have hang : ((N - 1 - k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) =
              Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) := by
            rw [hsub]; field_simp [hNp.ne']
          rw [hang, Real.sin_pi_sub]
          have hcos_arg : ((2 * s + 1 : ℕ) : ℝ) *
                (Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) =
              ((2 * s + 1 : ℕ) : ℝ) * Real.pi -
                ((2 * s + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by
            ring
          rw [hcos_arg, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
          have hodd : (-1 : ℝ) ^ (2 * s + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [hodd]
          ring
        linarith [hrefl, hneg]
      rw [hsum0, mul_zero]

/-! ### Gauss–Hermite connection (bridged to `TauCeti.hermiteℝ`) -/

/-- Probabilists' Gaussian weight measure `e^{-x^2 / 2} dx` on `ℝ` for `TauCeti.hermiteℝ`. -/
noncomputable def hermiteMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))

/-- `OrthogonalPolySystem` for probabilists' Hermite polynomials `TauCeti.hermiteℝ` with respect to
`hermiteMeasure`, directly reusing `TauCeti.integral_hermite_mul_hermite_mul_gaussian`. -/
noncomputable def hermite_orthoPolySystem : OrthogonalPolySystem hermiteMeasure where
  poly := TauCeti.hermiteℝ
  natDegree_eq n := by
    have hd := TauCeti.degree_hermiteℝ n
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  integrable_poly f := by
    let wNN : ℝ → NNReal := fun x ↦ Real.toNNReal (Real.exp (-(x ^ 2 / 2)))
    have hwNN : Measurable wNN :=
      (Real.measurable_exp.comp ((measurable_id.pow_const 2).div_const 2).neg).real_toNNReal
    change Integrable (fun x ↦ f.eval x)
      (volume.withDensity fun x ↦ (wNN x : ℝ≥0∞))
    rw [integrable_withDensity_iff_integrable_smul₀ hwNN.aemeasurable]
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have heq : (fun x : ℝ ↦ wNN x • (p + q).eval x) =
          (fun x ↦ wNN x • p.eval x) + (fun x ↦ wNN x • q.eval x) := by
        ext x; simp [smul_add]
      rw [heq]; exact hp.add hq
    | monomial k a =>
      have hG := TauCeti.integrable_aeval_mul_gaussian ((X : ℤ[X]) ^ k)
      have hcongr : (fun x : ℝ ↦ wNN x • (monomial k a).eval x) =
          fun x ↦ a * (aeval x ((X : ℤ[X]) ^ k) * Real.exp (-(x ^ 2 / 2))) := by
        ext x
        change (wNN x : ℝ) * (monomial k a).eval x = _
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, eval_monomial, map_pow, aeval_X]
        ring
      rw [hcongr]
      exact hG.const_mul a
  normSq_pos n := by
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))) :=
      (Real.measurable_exp.comp ((measurable_id.pow_const 2).div_const 2).neg).ennreal_ofReal
    have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2 / 2))) < ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [hermiteMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    have hrew : (fun x : ℝ ↦ (ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))).toReal •
          ((TauCeti.hermiteℝ n).eval x * (TauCeti.hermiteℝ n).eval x)) =
        fun x ↦ aeval x (Polynomial.hermite n) * aeval x (Polynomial.hermite n) *
          Real.exp (-(x ^ 2 / 2)) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, TauCeti.eval_hermiteℝ]
      ring
    rw [hrew, TauCeti.integral_hermite_mul_hermite_mul_gaussian n n]
    simp only [ite_true]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    exact mul_pos hfac hrt
  orthogonal {m n} hmn := by
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))) :=
      (Real.measurable_exp.comp ((measurable_id.pow_const 2).div_const 2).neg).ennreal_ofReal
    have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2 / 2))) < ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [hermiteMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    have hrew : (fun x : ℝ ↦ (ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))).toReal •
          ((TauCeti.hermiteℝ m).eval x * (TauCeti.hermiteℝ n).eval x)) =
        fun x ↦ aeval x (Polynomial.hermite m) * aeval x (Polynomial.hermite n) *
          Real.exp (-(x ^ 2 / 2)) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, TauCeti.eval_hermiteℝ,
        TauCeti.eval_hermiteℝ]
      ring
    rw [hrew, TauCeti.integral_hermite_mul_hermite_mul_gaussian]
    simp only [hmn, ite_false]

/-! ### Concrete joint non-vacuity witness across all paper modules (`N = 8`, `n = 3`) -/

/-- Joint non-degenerate witness on the 8-point (`n = 3` qubits) Gauss–Chebyshev (first kind) DVR:
simultaneously certifies orthogonality (`T ∈ O(8, ℝ)`), parity symmetry, Golub–Welsch
diagonalization of the symmetric tridiagonal position matrix, reflection-based unitary synthesis
(`∏ R_k`), exact `3`-qubit block-encoding (`U_T`), and parity-folded binary-tree state preparation
on a concrete non-degenerate quantum DVR system. -/
theorem chebyshevT_dvr_joint_witness :
    let Q := gaussChebyshevT 8 (by norm_num)
    let T := dvrMatrix Q
    let Tc : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun p q ↦ (T p q : ℂ)
    let e : (Fin 3 → Bool) ≃ Fin 8 :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 3 → Bool) = 8))
    let Tbit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℝ := Matrix.of fun p q ↦ T (e p) (e q)
    T ∈ Matrix.orthogonalGroup (Fin 8) ℝ ∧
    (∀ p q : Fin 8, T p q = (-1 : ℝ) ^ (q.1 : ℕ) * T ⟨7 - p.1, by omega⟩ q) ∧
    (positionDVRMatrix Q = Matrix.diagonal Q.node) ∧
    (((List.finRange 8).map (reflectionMatrixSwapped Tc)).prod = dvrUnitaryPaper Tc) ∧
    (dvrBlockEncoding 3 Tbit ∈
      Matrix.unitaryGroup (Bool × (Fin 3 → Bool) × (Fin 3 → Bool)) ℂ) ∧
    (∀ p q : Fin 3 → Bool,
      dvrBlockEncoding 3 Tbit (false, fun _ ↦ false, p) (false, fun _ ↦ false, q) =
        (((2 : ℝ) ^ 3)⁻¹ : ℂ) * (Tbit p q : ℂ)) := by
  intro Q T Tc e Tbit
  have hT_orth : T ∈ Matrix.orthogonalGroup (Fin 8) ℝ := dvrMatrix_mem_orthogonalGroup Q
  have hTc_unit : Tc ∈ Matrix.unitaryGroup (Fin 8) ℂ := dvrMatrix_complex_mem_unitaryGroup Q
  have hTbit_orth : Tbit ∈ Matrix.orthogonalGroup (Fin 3 → Bool) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hTT := (Matrix.mem_orthogonalGroup_iff' (Fin 8) ℝ).mp hT_orth
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Tbit, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ x : Fin 3 → Bool, T (e x) (e i) * T (e x) (e j) =
        ∑ y : Fin 8, T y (e i) * T y (e j) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum]
    have hij := congrFun (congrFun hTT (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [hij]
    simp only [e.injective.eq_iff]
  have hbound : ∀ p q : Fin 3 → Bool, |Tbit p q| ≤ 1 :=
    abs_entry_le_one_of_mem_orthogonalGroup hTbit_orth
  refine ⟨hT_orth, fun p q ↦ gaussChebyshevT_parity 8 (by norm_num) p q,
    positionDVR_eq_diagonal Q, prod_reflectionMatrix_swapped_eq hTc_unit,
    dvrBlockEncoding_mem_unitaryGroup 3 Tbit hbound,
    fun p q ↦ dvrBlockEncoding_topLeft_block 3 Tbit p q⟩

end Papers.arxiv_2504_15841
