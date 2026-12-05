module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2502_08470.GoursatBessel
public import Papers.arxiv_2502_08470.GoursatDoubleSeries
public import Papers.arxiv_2502_08470.PowerSeriesPropagator
public import Papers.arxiv_2502_08470.RiemannKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomial Interpolation Numerical Scheme for the Signature Kernel PDE

This module formalizes the confluent hypergeometric formula for the Goursat problem with
polynomial boundary data, the boundary-evolution operators $\Phi$ and $\Phi^N$, the rescaled
Chebyshev extrema and Chebyshev interpolation operator $\Omega^N$, and the recursive polynomial
interpolation numerical scheme for the signature kernel PDE, together with smoothness and
corner-consistency theorems, under standard Lean axioms.

## Main declarations

* `polyGoursatSol`, `hypergeometric0F1_nat_succ_hasSum`, `goursat_poly_interp_formula`,
  `goursat_poly_interp_formula_besselI`, `hypergeometric0F1_one_eq_besselI`,
  `contDiff_polyGoursatSol`, `polyGoursatSol_left`, `polyGoursatSol_bottom`: exact solution of
  the constant-coefficient Goursat problem with polynomial boundary conditions in terms of the
  confluent hypergeometric limit function ${}_0 F_1$.
* `goursatBoundaryOp`, `polyShiftCoeff`, `goursatPolyBoundaryOp`,
  `goursatPolyBoundaryOp_eq_goursatBoundaryOp`, `contDiff_goursatPolyBoundaryOp_fst`,
  `contDiff_goursatPolyBoundaryOp_snd`, `goursatPolyBoundaryOp_corner_topRight`,
  `goursatPolyBoundaryOp_corner_topLeft`, `goursatPolyBoundaryOp_corner_bottomRight`: boundary
  evolution operators $\Phi_{C;[a,b]\times[c,d]}$ and $\Phi^N_{C;[a,b]\times[c,d]}$.
* `chebyshevExtrema`, `chebyshevInterp`, `chebyshevInterp_eval_node`,
  `chebyshevInterp_eval_left`, `chebyshevInterp_eval_right`, `chebyshevInterp_unique`,
  `chebyshevInterp_toContinuousMapOn_eq_nodalProjector`: rescaled Chebyshev extrema and the
  Chebyshev interpolation operator $\Omega^N_{[a,b]}$.
* `pathGridSlope`, `polyInterpSigma`, `polyInterpTau`, `polyInterpSigmaCh`, `polyInterpTauCh`,
  `polyInterpEndpoint`, `contDiff_polyInterpSigma`, `contDiff_polyInterpTau`,
  `polyInterp_corner_match`, `polyInterp_endpoint_symm`: the order-$N$ polynomial interpolation
  numerical scheme and its smoothness and corner-consistency properties.

## Source correspondence

Formalizes Section 3.3 (Proposition 3.5; Remark
3.7; Definition 3.5; Eq. (3.22); Definition 3.6; Definition 3.7) and Appendix A.3
(Proposition A.3) from *Numerical Schemes for
Signature Kernels* (`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter Polynomial Set Topology
open scoped ContDiff Nat

/-! ### Confluent hypergeometric polynomial formula -/

/-- Exact Goursat solution formula for polynomial boundary data of degree at most $N$, expressed
via the Riemann kernel and the confluent hypergeometric limit function ${}_0 F_1$. -/
noncomputable def polyGoursatSol (C a c : ℝ) (N : ℕ) (g h : ℕ → ℝ) (s t : ℝ) : ℝ :=
  g 0 * riemannKernel C (s - a) (t - c) +
    ∑ n ∈ Finset.Icc 1 N, (g n * (s - a) ^ n + h n * (t - c) ^ n) *
      (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) ((C * (s - a) * (t - c) : ℝ) : ℂ)).re

/-- Definitional unfolding of `polyGoursatSol`. -/
theorem polyGoursatSol_def (C a c : ℝ) (N : ℕ) (g h : ℕ → ℝ) (s t : ℝ) :
    polyGoursatSol C a c N g h s t =
      g 0 * riemannKernel C (s - a) (t - c) +
        ∑ n ∈ Finset.Icc 1 N, (g n * (s - a) ^ n + h n * (t - c) ^ n) *
          (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) ((C * (s - a) * (t - c) : ℝ) : ℂ)).re := by
  rw [polyGoursatSol]

private lemma ascPochhammer_eval_nat_succ_real (n m : ℕ) :
    (ascPochhammer ℝ m).eval ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) = ((n + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show n + (k + 1) = (n + k) + 1 by omega,
      Nat.factorial_succ (n + k), Nat.cast_mul, ← ih]
    push_cast
    ring

/-- Power-series expansion of $\mathrm{Re}\,{}_0 F_1(; n + 1; x)$ with rising factorials expressed
as factorial ratios $(n + m)! / n!$. -/
theorem hypergeometric0F1_nat_succ_hasSum (n : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / ((m ! : ℝ) * (((n + m)! : ℝ) / (n ! : ℝ))))
      (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) (x : ℂ)).re := by
  have hb : ∀ m : ℕ, ((n + 1 : ℕ) : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by
    exact_mod_cast (show n + 1 + m ≠ 0 by omega)
  have h0 := Complex.hasSum_hypergeometric0F1_ofReal hb x
  have hcast : (((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by norm_cast
  rw [hcast] at h0
  refine h0.congr_fun fun m ↦ ?_
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch : (ascPochhammer ℝ m).eval ((n + 1 : ℕ) : ℝ) = ((n + m)! : ℝ) / (n ! : ℝ) := by
    rw [eq_div_iff hfac, ascPochhammer_eval_nat_succ_real]
  rw [hpoch, mul_comm]

private lemma contDiff_hypergeometric0F1_nat_succ_re (n : ℕ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) (u : ℂ)).re) := by
  have hbC : ∀ m : ℕ, ((n + 1 : ℕ) : ℂ) + m ≠ 0 := fun m ↦ by
    exact_mod_cast (show n + 1 + m ≠ 0 by omega)
  have ha : ContDiff ℂ ∞ (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ)) :=
    contDiffOn_univ.mp ((Complex.analyticOnNhd_hypergeometric0F1 hbC).contDiffOn uniqueDiffOn_univ)
  exact Complex.reCLM.contDiff.comp ((ha.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- Smoothness ($C^\infty$) of `polyGoursatSol` on $\mathbb{R}^2$. -/
theorem contDiff_polyGoursatSol (C a c : ℝ) (N : ℕ) (g h : ℕ → ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ polyGoursatSol C a c N g h p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ polyGoursatSol C a c N g h p.1 p.2) =
      fun p : ℝ × ℝ ↦
        g 0 * riemannKernel C (p.1 - a) (p.2 - c) +
          ∑ n ∈ Finset.Icc 1 N, (g n * (p.1 - a) ^ n + h n * (p.2 - c) ^ n) *
            (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ)
              ((C * (p.1 - a) * (p.2 - c) : ℝ) : ℂ)).re :=
    funext fun p ↦ polyGoursatSol_def C a c N g h p.1 p.2
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 - a) := contDiff_fst.sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - c) := contDiff_snd.sub contDiff_const
  refine (contDiff_const.mul ((contDiff_riemannKernel C).comp (h1.prodMk h2))).add
    (ContDiff.sum fun n _ ↦ ?_)
  exact ((contDiff_const.mul (h1.pow n)).add (contDiff_const.mul (h2.pow n))).mul
    ((contDiff_hypergeometric0F1_nat_succ_re n).comp ((contDiff_const.mul h1).mul h2))

/-- For $z \ge 0$, the confluent hypergeometric limit function satisfies
$\mathrm{Re}\,{}_0 F_1(; 1; z) = I_0(2\sqrt{z})$. -/
theorem hypergeometric0F1_one_eq_besselI {z : ℝ} (hz : 0 ≤ z) :
    (Complex.hypergeometric0F1 1 (z : ℂ)).re = Real.besselI 0 (2 * Real.sqrt z) := by
  have h1 := riemannKernel_eq_hypergeometric0F1 1 1 z
  have h2 := riemannKernel_eq_besselI_of_nonneg (C := 1) (w := 1) (z := z) (by linarith)
  simpa only [one_mul] using h1.symm.trans h2

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1)
    (fun n hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
    (fun _ _ ↦ by omega)
    (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; congr 1; omega)

private lemma hasSum_trunc_poly (N : ℕ) (c : ℕ → ℝ) (a r : ℝ) :
    HasSum (fun n : ℕ ↦ (if n ≤ N then c n else 0) * (r - a) ^ n)
      (∑ n ∈ Finset.range (N + 1), c n * (r - a) ^ n) := by
  have hsum : HasSum (fun n : ℕ ↦ (if n ≤ N then c n else 0) * (r - a) ^ n)
      (∑ n ∈ Finset.range (N + 1), (if n ≤ N then c n else 0) * (r - a) ^ n) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hn
    simp [show ¬ n ≤ N by omega]
  have heq : (∑ n ∈ Finset.range (N + 1), (if n ≤ N then c n else 0) * (r - a) ^ n) =
      ∑ n ∈ Finset.range (N + 1), c n * (r - a) ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp [show n ≤ N by omega]
  rwa [← heq]

/-- Exact confluent hypergeometric solution formula for the Goursat problem when the bottom and
left boundary profiles are polynomials of degree at most $N$ matching at $(a, c)$. -/
theorem goursat_poly_interp_formula {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (N : ℕ) {g h : ℕ → ℝ} (h0 : g 0 = h 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c
        (fun r ↦ ∑ n ∈ Finset.range (N + 1), g n * (r - a) ^ n)
        (fun r ↦ ∑ n ∈ Finset.range (N + 1), h n * (r - c) ^ n) s t =
      polyGoursatSol C a c N g h s t := by
  let p : ℕ → ℝ := fun n ↦ if n ≤ N then g n else 0
  let q : ℕ → ℝ := fun n ↦ if n ≤ N then h n else 0
  have hσ_cd : ContDiffOn ℝ 1
      (fun r ↦ ∑ n ∈ Finset.range (N + 1), g n * (r - a) ^ n) (Icc a b) :=
    (ContDiff.sum fun n _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)).contDiffOn
  have hτ_cd : ContDiffOn ℝ 1
      (fun r ↦ ∑ n ∈ Finset.range (N + 1), h n * (r - c) ^ n) (Icc c d) :=
    (ContDiff.sum fun n _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)).contDiffOn
  have hmatch : (∑ n ∈ Finset.range (N + 1), g n * (a - a) ^ n) =
      ∑ n ∈ Finset.range (N + 1), h n * (c - c) ^ n := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [h0]
  rw [goursat_double_series_eq_two hab hcd hσ_cd hτ_cd hmatch
    (hasSum_trunc_poly N g a b).summable (hasSum_trunc_poly N h c d).summable
    (fun r _ ↦ hasSum_trunc_poly N g a r) (fun r _ ↦ hasSum_trunc_poly N h c r) hs ht]
  have hterm : ∀ (c0 : ℝ) (n : ℕ) (w z : ℝ),
      (∑' m : ℕ, c0 * ((C * z) ^ m * w ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))) =
        c0 * w ^ n *
          (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) ((C * w * z : ℝ) : ℂ)).re := by
    intro c0 n w z
    have hhs := (hypergeometric0F1_nat_succ_hasSum n (C * w * z)).mul_left (c0 * w ^ n)
    refine (hhs.congr_fun fun m ↦ ?_).tsum_eq
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [pow_add, mul_pow, mul_pow, mul_pow]
    field_simp [hfac]
  have htsum1 : (∑' n : ℕ,
        ∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))) =
      ∑ n ∈ Finset.range (N + 1), g n * (s - a) ^ n *
        (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ) ((C * (s - a) * (t - c) : ℝ) : ℂ)).re := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      simpa [p, show n ≤ N by omega] using hterm (p n) n (s - a) (t - c)
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      simp [p, show ¬ n ≤ N by omega]
  have htsum2 : (∑' n : ℕ,
        ∑' m : ℕ, q (n + 1) * ((C * (s - a)) ^ m * (t - c) ^ (n + 1 + m) / (m ! : ℝ)) *
          (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))) =
      ∑ k ∈ Finset.range N, h (k + 1) * (t - c) ^ (k + 1) *
        (Complex.hypergeometric0F1 ((k + 1 + 1 : ℕ) : ℂ)
          ((C * (s - a) * (t - c) : ℝ) : ℂ)).re := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hcomm : C * (t - c) * (s - a) = C * (s - a) * (t - c) := by ring
      simpa [q, show k + 1 ≤ N by omega, hcomm] using hterm (q (k + 1)) (k + 1) (t - c) (s - a)
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [q, show ¬ k + 1 ≤ N by omega]
  rw [htsum1, htsum2, Finset.sum_range_succ', polyGoursatSol_def, sum_Icc_one_eq_sum_range]
  have hR0 : (Complex.hypergeometric0F1 ((0 + 1 : ℕ) : ℂ) ((C * (s - a) * (t - c) : ℝ) : ℂ)).re =
      riemannKernel C (s - a) (t - c) := by
    simpa using (riemannKernel_eq_hypergeometric0F1 C (s - a) (t - c)).symm
  rw [pow_zero, mul_one, hR0, add_assoc, add_comm (g 0 * riemannKernel C (s - a) (t - c)),
    ← add_assoc, ← Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact polynomial Goursat solution formula in modified Bessel $I_0$ form when $C \ge 0$. -/
theorem goursat_poly_interp_formula_besselI {C a b c d : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    (hcd : c ≤ d) (N : ℕ) {g h : ℕ → ℝ} (h0 : g 0 = h 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c
        (fun r ↦ ∑ n ∈ Finset.range (N + 1), g n * (r - a) ^ n)
        (fun r ↦ ∑ n ∈ Finset.range (N + 1), h n * (r - c) ^ n) s t =
      g 0 * Real.besselI 0 (2 * Real.sqrt (C * (s - a) * (t - c))) +
        ∑ n ∈ Finset.Icc 1 N, (g n * (s - a) ^ n + h n * (t - c) ^ n) *
          (Complex.hypergeometric0F1 ((n + 1 : ℕ) : ℂ)
            ((C * (s - a) * (t - c) : ℝ) : ℂ)).re := by
  have hnonneg : 0 ≤ C * (s - a) * (t - c) :=
    mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hs.1)) (sub_nonneg.mpr ht.1)
  rw [goursat_poly_interp_formula hab hcd N h0 hs ht, polyGoursatSol_def,
    riemannKernel_eq_besselI_of_nonneg hnonneg]

/-- Left boundary evaluation of `polyGoursatSol` at $s = a$ when $g_0 = h_0$. -/
theorem polyGoursatSol_left {C a c : ℝ} {N : ℕ} {g h : ℕ → ℝ} (h0 : g 0 = h 0) (t : ℝ) :
    polyGoursatSol C a c N g h a t = ∑ n ∈ Finset.range (N + 1), h n * (t - c) ^ n := by
  rw [polyGoursatSol_def, sub_self, riemannKernel_zero_left, mul_one, mul_zero, zero_mul,
    Complex.ofReal_zero, sum_Icc_one_eq_sum_range, Finset.sum_range_succ', h0, pow_zero, mul_one,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.hypergeometric0F1_zero_right, Complex.one_re, mul_one,
    zero_pow (Nat.succ_ne_zero k), mul_zero, zero_add]

/-- Bottom boundary evaluation of `polyGoursatSol` at $t = c$. -/
theorem polyGoursatSol_bottom (C a c : ℝ) (N : ℕ) (g h : ℕ → ℝ) (s : ℝ) :
    polyGoursatSol C a c N g h s c = ∑ n ∈ Finset.range (N + 1), g n * (s - a) ^ n := by
  rw [polyGoursatSol_def, sub_self, riemannKernel_zero_right, mul_one, mul_zero,
    Complex.ofReal_zero, sum_Icc_one_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.hypergeometric0F1_zero_right, Complex.one_re, mul_one,
    zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]

/-! ### Boundary-evolution operators $\Phi$ and $\Phi^N$ -/

/-- Exact Goursat boundary-evolution operator $\Phi_{C;[a,b]\times[c,d]}$ mapping bottom and left
boundary profiles $(\sigma, \tau)$ to the top and right boundary profiles
$(k(\cdot, d), k(b, \cdot))$. -/
noncomputable def goursatBoundaryOp (C a b c d : ℝ) (σ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ goursatRiemannSol C a c σ τ s d, fun t ↦ goursatRiemannSol C a c σ τ b t)

/-- Definitional unfolding of `goursatBoundaryOp`. -/
theorem goursatBoundaryOp_def (C a b c d : ℝ) (σ τ : ℝ → ℝ) :
    goursatBoundaryOp C a b c d σ τ =
      (fun s ↦ goursatRiemannSol C a c σ τ s d, fun t ↦ goursatRiemannSol C a c σ τ b t) := by
  rw [goursatBoundaryOp]

/-- First (top-edge) component of `goursatBoundaryOp`. -/
@[simp]
theorem goursatBoundaryOp_fst (C a b c d : ℝ) (σ τ : ℝ → ℝ) (s : ℝ) :
    (goursatBoundaryOp C a b c d σ τ).1 s = goursatRiemannSol C a c σ τ s d := by
  rw [goursatBoundaryOp_def]

/-- Second (right-edge) component of `goursatBoundaryOp`. -/
@[simp]
theorem goursatBoundaryOp_snd (C a b c d : ℝ) (σ τ : ℝ → ℝ) (t : ℝ) :
    (goursatBoundaryOp C a b c d σ τ).2 t = goursatRiemannSol C a c σ τ b t := by
  rw [goursatBoundaryOp_def]

/-- The $n$-th Taylor coefficient of a polynomial $P \in \mathbb{R}[X]$ expanded around $a$, i.e.
the $n$-th coefficient of $P(X + a)$. -/
noncomputable def polyShiftCoeff (a : ℝ) (P : ℝ[X]) (n : ℕ) : ℝ :=
  (P.comp (Polynomial.X + Polynomial.C a)).coeff n

/-- Definitional unfolding of `polyShiftCoeff`. -/
theorem polyShiftCoeff_def (a : ℝ) (P : ℝ[X]) (n : ℕ) :
    polyShiftCoeff a P n = (P.comp (Polynomial.X + Polynomial.C a)).coeff n := by
  rw [polyShiftCoeff]

/-- The zeroth shifted Taylor coefficient of $P$ around $a$ is $P(a)$. -/
@[simp]
theorem polyShiftCoeff_zero (a : ℝ) (P : ℝ[X]) : polyShiftCoeff a P 0 = P.eval a := by
  rw [polyShiftCoeff_def, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]

/-- Expansion of any polynomial $P \in P_N(\mathbb{R})$ in powers of $(s - a)$ using
`polyShiftCoeff`. -/
theorem eval_eq_sum_polyShiftCoeff {N : ℕ} {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ N)
    (a s : ℝ) :
    P.eval s = ∑ n ∈ Finset.range (N + 1), polyShiftCoeff a P n * (s - a) ^ n := by
  set Q : ℝ[X] := P.comp (Polynomial.X + Polynomial.C a)
  have hQ_eval : Q.eval (s - a) = P.eval s := by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      sub_add_cancel]
  have hP_deg : P.natDegree ≤ N :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP)
  have hQ_deg : Q.natDegree < N + 1 := by
    have h1 : Q.natDegree ≤ P.natDegree * (Polynomial.X + Polynomial.C a).natDegree :=
      Polynomial.natDegree_comp_le
    rw [Polynomial.natDegree_X_add_C, mul_one] at h1
    omega
  rw [← hQ_eval, Polynomial.eval_eq_sum_range' hQ_deg]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [polyShiftCoeff_def]

/-- Polynomial boundary-evolution operator $\Phi^N_{C;[a,b]\times[c,d]}$ acting on pairs of
polynomials in $P_N(\mathbb{R})$ via `polyGoursatSol`. -/
noncomputable def goursatPolyBoundaryOp (C a b c d : ℝ) (N : ℕ)
    (P Q : Polynomial.degreeLE ℝ N) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) s d,
   fun t ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) b t)

/-- Definitional unfolding of `goursatPolyBoundaryOp`. -/
theorem goursatPolyBoundaryOp_def (C a b c d : ℝ) (N : ℕ) (P Q : Polynomial.degreeLE ℝ N) :
    goursatPolyBoundaryOp C a b c d N P Q =
      (fun s ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) s d,
       fun t ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) b t) := by
  rw [goursatPolyBoundaryOp]

/-- First (top-edge) component of `goursatPolyBoundaryOp`. -/
@[simp]
theorem goursatPolyBoundaryOp_fst (C a b c d : ℝ) (N : ℕ) (P Q : Polynomial.degreeLE ℝ N)
    (s : ℝ) :
    (goursatPolyBoundaryOp C a b c d N P Q).1 s =
      polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) s d := by
  rw [goursatPolyBoundaryOp_def]

/-- Second (right-edge) component of `goursatPolyBoundaryOp`. -/
@[simp]
theorem goursatPolyBoundaryOp_snd (C a b c d : ℝ) (N : ℕ) (P Q : Polynomial.degreeLE ℝ N)
    (t : ℝ) :
    (goursatPolyBoundaryOp C a b c d N P Q).2 t =
      polyGoursatSol C a c N (polyShiftCoeff a P.1) (polyShiftCoeff c Q.1) b t := by
  rw [goursatPolyBoundaryOp_def]

/-- The top-edge output of `goursatPolyBoundaryOp` is $C^\infty$. -/
theorem contDiff_goursatPolyBoundaryOp_fst (C a b c d : ℝ) (N : ℕ)
    (P Q : Polynomial.degreeLE ℝ N) :
    ContDiff ℝ ∞ (goursatPolyBoundaryOp C a b c d N P Q).1 := by
  have heq : (goursatPolyBoundaryOp C a b c d N P Q).1 =
      (fun p : ℝ × ℝ ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1)
        (polyShiftCoeff c Q.1) p.1 p.2) ∘ (fun s : ℝ ↦ (s, d)) :=
    funext fun s ↦ goursatPolyBoundaryOp_fst C a b c d N P Q s
  rw [heq]
  exact (contDiff_polyGoursatSol C a c N _ _).comp (contDiff_id.prodMk contDiff_const)

/-- The right-edge output of `goursatPolyBoundaryOp` is $C^\infty$. -/
theorem contDiff_goursatPolyBoundaryOp_snd (C a b c d : ℝ) (N : ℕ)
    (P Q : Polynomial.degreeLE ℝ N) :
    ContDiff ℝ ∞ (goursatPolyBoundaryOp C a b c d N P Q).2 := by
  have heq : (goursatPolyBoundaryOp C a b c d N P Q).2 =
      (fun p : ℝ × ℝ ↦ polyGoursatSol C a c N (polyShiftCoeff a P.1)
        (polyShiftCoeff c Q.1) p.1 p.2) ∘ (fun t : ℝ ↦ (b, t)) :=
    funext fun t ↦ goursatPolyBoundaryOp_snd C a b c d N P Q t
  rw [heq]
  exact (contDiff_polyGoursatSol C a c N _ _).comp (contDiff_const.prodMk contDiff_id)

/-- On matching polynomial boundary data $P(a) = Q(c)$, `goursatPolyBoundaryOp` agrees with the
exact Goursat boundary operator `goursatBoundaryOp` on $[a, b]$ and $[c, d]$. -/
theorem goursatPolyBoundaryOp_eq_goursatBoundaryOp {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (N : ℕ) {P Q : Polynomial.degreeLE ℝ N} (hmatch : P.1.eval a = Q.1.eval c) :
    (∀ s ∈ Icc a b, (goursatPolyBoundaryOp C a b c d N P Q).1 s =
        (goursatBoundaryOp C a b c d P.1.eval Q.1.eval).1 s) ∧
      (∀ t ∈ Icc c d, (goursatPolyBoundaryOp C a b c d N P Q).2 t =
        (goursatBoundaryOp C a b c d P.1.eval Q.1.eval).2 t) := by
  have hP : P.1.eval = fun r ↦ ∑ n ∈ Finset.range (N + 1), polyShiftCoeff a P.1 n * (r - a) ^ n :=
    funext fun r ↦ eval_eq_sum_polyShiftCoeff P.2 a r
  have hQ : Q.1.eval = fun r ↦ ∑ n ∈ Finset.range (N + 1), polyShiftCoeff c Q.1 n * (r - c) ^ n :=
    funext fun r ↦ eval_eq_sum_polyShiftCoeff Q.2 c r
  have h0 : polyShiftCoeff a P.1 0 = polyShiftCoeff c Q.1 0 := by
    simpa only [polyShiftCoeff_zero] using hmatch
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [goursatPolyBoundaryOp_fst, goursatBoundaryOp_fst, hP, hQ]
    exact (goursat_poly_interp_formula hab hcd N h0 hs ⟨hcd, le_rfl⟩).symm
  · rw [goursatPolyBoundaryOp_snd, goursatBoundaryOp_snd, hP, hQ]
    exact (goursat_poly_interp_formula hab hcd N h0 ⟨hab, le_rfl⟩ ht).symm

/-- Top-right corner consistency of `goursatPolyBoundaryOp`: both output edges agree at $(b, d)$.
-/
theorem goursatPolyBoundaryOp_corner_topRight (C a b c d : ℝ) (N : ℕ)
    (P Q : Polynomial.degreeLE ℝ N) :
    (goursatPolyBoundaryOp C a b c d N P Q).1 b =
      (goursatPolyBoundaryOp C a b c d N P Q).2 d := by
  rw [goursatPolyBoundaryOp_fst, goursatPolyBoundaryOp_snd]

/-- Top-left corner consistency of `goursatPolyBoundaryOp`: when $P(a) = Q(c)$, the top edge
evaluates to $Q(d)$ at $s = a$. -/
theorem goursatPolyBoundaryOp_corner_topLeft (C a b c d : ℝ) (N : ℕ)
    {P Q : Polynomial.degreeLE ℝ N} (hmatch : P.1.eval a = Q.1.eval c) :
    (goursatPolyBoundaryOp C a b c d N P Q).1 a = Q.1.eval d := by
  have h0 : polyShiftCoeff a P.1 0 = polyShiftCoeff c Q.1 0 := by
    simpa only [polyShiftCoeff_zero] using hmatch
  rw [goursatPolyBoundaryOp_fst, polyGoursatSol_left h0 d,
    ← eval_eq_sum_polyShiftCoeff Q.2 c d]

/-- Bottom-right corner consistency of `goursatPolyBoundaryOp`: the right edge evaluates to
$P(b)$ at $t = c$. -/
theorem goursatPolyBoundaryOp_corner_bottomRight (C a b c d : ℝ) (N : ℕ)
    (P Q : Polynomial.degreeLE ℝ N) :
    (goursatPolyBoundaryOp C a b c d N P Q).2 c = P.1.eval b := by
  rw [goursatPolyBoundaryOp_snd, polyGoursatSol_bottom, ← eval_eq_sum_polyShiftCoeff P.2 a b]

/-- Remark 3.6: when the initial boundary conditions $\sigma$ and $\tau$ admit convergent power
series with coefficients $(p, q)$, evaluating $\Phi_{C;[a,b]\times[c,d]}(\sigma, \tau)$ agrees
pointwise on $[a, b]$ and $[c, d]$ with summing the power series produced by the coefficient
propagator $\Lambda_{C;[a,b]\times[c,d]}(p, q)$. -/
theorem goursatBoundaryOp_eq_tsum_goursatPropagator {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp_sum : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hq_sum : Summable (fun n : ℕ ↦ q n * (d - c) ^ n))
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r)) :
    (∀ s ∈ Icc a b, (goursatBoundaryOp C a b c d σ τ).1 s =
        ∑' n : ℕ, (goursatPropagator C (b - a) (d - c) (p, q)).1 n * (s - a) ^ n) ∧
      (∀ t ∈ Icc c d, (goursatBoundaryOp C a b c d σ τ).2 t =
        ∑' n : ℕ, (goursatPropagator C (b - a) (d - c) (p, q)).2 n * (t - c) ^ n) := by
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [goursatBoundaryOp_fst, goursatPropagator_fst]
    exact (hasSum_goursatTopCoeff hab hcd hσ hτ hmatch hp_sum hq_sum hσ_eq hτ_eq hs).tsum_eq.symm
  · rw [goursatBoundaryOp_snd, goursatPropagator_snd]
    exact (hasSum_goursatRightCoeff hab hcd hσ hτ hmatch hp_sum hq_sum hσ_eq hτ_eq ht).tsum_eq.symm

/-! ### Chebyshev extrema and interpolation operator $\Omega^N$ -/

/-- The $N + 1$ Chebyshev extrema (Clenshaw–Curtis nodes) rescaled to $[a, b]$. -/
noncomputable def chebyshevExtrema (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) : ℝ :=
  (b - a) / 2 * Polynomial.Chebyshev.clenshawCurtisNode N m + (a + b) / 2

/-- Definitional unfolding of `chebyshevExtrema`. -/
theorem chebyshevExtrema_def (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) :
    chebyshevExtrema a b N m =
      (b - a) / 2 * Polynomial.Chebyshev.clenshawCurtisNode N m + (a + b) / 2 := by
  rw [chebyshevExtrema]

/-- Cosine formula for `chebyshevExtrema`:
$\omega_{m;[a,b]} = \frac{b-a}{2} \cos(\pi m / N) + \frac{a+b}{2}$. -/
theorem chebyshevExtrema_eq_cos (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) :
    chebyshevExtrema a b N m =
      (b - a) / 2 * Real.cos ((m : ℝ) * Real.pi / N) + (a + b) / 2 := by
  rw [chebyshevExtrema_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]

/-- The $m = 0$ Chebyshev extremum on $[a, b]$ is the right endpoint $b$. -/
@[simp]
theorem chebyshevExtrema_zero (a b : ℝ) (N : ℕ) : chebyshevExtrema a b N 0 = b := by
  rw [chebyshevExtrema_def, Polynomial.Chebyshev.clenshawCurtisNode_zero]
  ring

/-- For $N \ge 1$, the $m = N$ Chebyshev extremum on $[a, b]$ is the left endpoint $a$. -/
theorem chebyshevExtrema_last (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    chebyshevExtrema a b N (Fin.last N) = a := by
  rw [chebyshevExtrema_eq_cos]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : ((Fin.last N : Fin (N + 1)) : ℝ) * Real.pi / N = Real.pi := by
    simp only [Fin.val_last]
    field_simp [hN0]
  rw [hdiv, Real.cos_pi]
  ring

/-- Every rescaled Chebyshev extremum on $[a, b]$ lies in $[a, b]$ when $a \le b$. -/
theorem chebyshevExtrema_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) (m : Fin (N + 1)) :
    chebyshevExtrema a b N m ∈ Icc a b := by
  rw [chebyshevExtrema_def]
  have hcc := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N m
  exact ⟨by nlinarith [hcc.1, hcc.2], by nlinarith [hcc.1, hcc.2]⟩

/-- When $a < b$, the $N + 1$ rescaled Chebyshev extrema on $[a, b]$ are pairwise distinct. -/
theorem injective_chebyshevExtrema {a b : ℝ} (hab : a < b) (N : ℕ) :
    Function.Injective (chebyshevExtrema a b N) := by
  intro m₁ m₂ h
  simp only [chebyshevExtrema_def] at h
  have hpos : (b - a) / 2 ≠ 0 := by linarith
  exact Polynomial.Chebyshev.injective_clenshawCurtisNode N
    (mul_left_cancel₀ hpos (add_right_cancel h))

private lemma degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [Polynomial.degree_C_mul hc]

private lemma degree_lagrange_interpolate_le {N : ℕ} (v r : Fin (N + 1) → ℝ) :
    (Lagrange.interpolate Finset.univ v r).degree ≤ (N : WithBot ℕ) := by
  rw [Lagrange.interpolate_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degree_C_mul_le' _ _).trans ?_
  rw [Lagrange.basis]
  refine (Polynomial.degree_prod_le _ _).trans ?_
  have hbd : ∀ j ∈ Finset.univ.erase i,
      (Lagrange.basisDivisor (v i) (v j)).degree ≤ (1 : WithBot ℕ) := fun j _ ↦ by
    rw [Lagrange.basisDivisor]
    exact (degree_C_mul_le' _ _).trans (by rw [Polynomial.degree_X_sub_C])
  calc ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (v i) (v j)).degree
      ≤ ∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := Finset.sum_le_sum hbd
    _ = (((Finset.univ.erase i).card : ℕ) : WithBot ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (N : WithBot ℕ) := by simp

/-- The Chebyshev interpolation operator $\Omega^N_{[a,b]}$ mapping $f : \mathbb{R} \to \mathbb{R}$
to the degree-$\le N$ Lagrange interpolant at the $N + 1$ rescaled Chebyshev extrema on $[a, b]$.
-/
noncomputable def chebyshevInterp (a b : ℝ) (N : ℕ) (f : ℝ → ℝ) : Polynomial.degreeLE ℝ N :=
  ⟨Lagrange.interpolate Finset.univ (chebyshevExtrema a b N)
      (fun m ↦ f (chebyshevExtrema a b N m)),
    Polynomial.mem_degreeLE.mpr (degree_lagrange_interpolate_le _ _)⟩

/-- Underlying polynomial of `chebyshevInterp`. -/
theorem chebyshevInterp_val (a b : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    (chebyshevInterp a b N f).1 =
      Lagrange.interpolate Finset.univ (chebyshevExtrema a b N)
        (fun m ↦ f (chebyshevExtrema a b N m)) := by
  rw [chebyshevInterp]

/-- When $a < b$, `chebyshevInterp` interpolates $f$ at every rescaled Chebyshev extremum. -/
theorem chebyshevInterp_eval_node {a b : ℝ} (hab : a < b) (N : ℕ) (f : ℝ → ℝ)
    (m : Fin (N + 1)) :
    (chebyshevInterp a b N f).1.eval (chebyshevExtrema a b N m) =
      f (chebyshevExtrema a b N m) := by
  rw [chebyshevInterp_val]
  exact Lagrange.eval_interpolate_at_node (fun k ↦ f (chebyshevExtrema a b N k))
    (injective_chebyshevExtrema hab N).injOn (Finset.mem_univ m)

/-- When $a < b$ and $N \ge 1$, `chebyshevInterp` agrees with $f$ at the left endpoint $a$. -/
theorem chebyshevInterp_eval_left {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ) :
    (chebyshevInterp a b N f).1.eval a = f a := by
  simpa only [chebyshevExtrema_last a b hN] using chebyshevInterp_eval_node hab N f (Fin.last N)

/-- When $a < b$, `chebyshevInterp` agrees with $f$ at the right endpoint $b$. -/
theorem chebyshevInterp_eval_right {a b : ℝ} (hab : a < b) (N : ℕ) (f : ℝ → ℝ) :
    (chebyshevInterp a b N f).1.eval b = f b := by
  simpa only [chebyshevExtrema_zero a b N] using chebyshevInterp_eval_node hab N f 0

/-- Uniqueness of the Chebyshev interpolant: any polynomial of degree at most $N$ agreeing with $f$
at all $N + 1$ rescaled Chebyshev extrema equals `chebyshevInterp a b N f`. -/
theorem chebyshevInterp_unique {a b : ℝ} (hab : a < b) (N : ℕ) (f : ℝ → ℝ)
    {P : Polynomial.degreeLE ℝ N}
    (hP : ∀ m : Fin (N + 1), P.1.eval (chebyshevExtrema a b N m) =
      f (chebyshevExtrema a b N m)) :
    P = chebyshevInterp a b N f := by
  ext1
  rw [chebyshevInterp_val]
  have hdeg : P.1.degree < ((Finset.univ : Finset (Fin (N + 1))).card : WithBot ℕ) := by
    have hle : P.1.degree ≤ (N : WithBot ℕ) := Polynomial.mem_degreeLE.mp P.2
    have hlt : (N : WithBot ℕ) < ((N + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_self N
    simpa only [Finset.card_univ, Fintype.card_fin] using hle.trans_lt hlt
  exact Lagrange.eq_interpolate_of_eval_eq (fun k ↦ f (chebyshevExtrema a b N k))
    (injective_chebyshevExtrema hab N).injOn hdeg fun m _ ↦ hP m

/-- Agreement of `chebyshevInterp` (restricted to $[a, b]$) with `Lagrange.nodalProjector` at the
rescaled Chebyshev extrema. -/
theorem chebyshevInterp_toContinuousMapOn_eq_nodalProjector {a b : ℝ} (hab : a ≤ b) (N : ℕ)
    (f : C(Icc a b, ℝ)) {g : ℝ → ℝ} (hg : ∀ x : Icc a b, g x.1 = f x) :
    (chebyshevInterp a b N g).1.toContinuousMapOn (Icc a b) =
      Lagrange.nodalProjector a b (chebyshevExtrema a b N) (chebyshevExtrema_mem_Icc hab N) f := by
  rw [Lagrange.nodalProjector_def, chebyshevInterp_val]
  congr 1; congr 1; funext m
  exact hg ⟨chebyshevExtrema a b N m, chebyshevExtrema_mem_Icc hab N m⟩

/-! ### Polynomial interpolation numerical scheme -/

section PolyInterpScheme

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u u' v v' : ℝ}

/-- Cell slope constant $C_{ij}$ on rectangle $[s_i, s_{i+1}] \times [t_j, t_{j+1}]$, defined as
the inner product of path increments divided by the rectangle area
$(s_{i+1} - s_i)(t_{j+1} - t_j)$. -/
noncomputable def pathGridSlope (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (i : Fin P_I.n) (j : Fin P_J.n) : ℝ :=
  inner ℝ (x (P_I.pts i.succ) - x (P_I.pts i.castSucc))
    (y (P_J.pts j.succ) - y (P_J.pts j.castSucc)) /
    ((P_I.pts i.succ - P_I.pts i.castSucc) * (P_J.pts j.succ - P_J.pts j.castSucc))

/-- Definitional unfolding of `pathGridSlope`. -/
theorem pathGridSlope_def (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (i : Fin P_I.n) (j : Fin P_J.n) :
    pathGridSlope P_I P_J x y i j =
      inner ℝ (x (P_I.pts i.succ) - x (P_I.pts i.castSucc))
        (y (P_J.pts j.succ) - y (P_J.pts j.castSucc)) /
        ((P_I.pts i.succ - P_I.pts i.castSucc) * (P_J.pts j.succ - P_J.pts j.castSucc)) := by
  rw [pathGridSlope]

private noncomputable def polyInterpStep (P_I : IntervalSubdivision u u')
    (P_J : IntervalSubdivision v v') (x y : ℝ → V) (N i j : ℕ)
    (st : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : i < P_I.n ∧ j < P_J.n then
    let ii : Fin P_I.n := ⟨i, h.1⟩; let jj : Fin P_J.n := ⟨j, h.2⟩
    goursatPolyBoundaryOp (pathGridSlope P_I P_J x y ii jj)
      (P_I.pts ii.castSucc) (P_I.pts ii.succ) (P_J.pts jj.castSucc) (P_J.pts jj.succ) N
      (chebyshevInterp (P_I.pts ii.castSucc) (P_I.pts ii.succ) N st.1)
      (chebyshevInterp (P_J.pts jj.castSucc) (P_J.pts jj.succ) N st.2)
  else (fun _ ↦ 1, fun _ ↦ 1)

private noncomputable def polyInterpState (P_I : IntervalSubdivision u u')
    (P_J : IntervalSubdivision v v') (x y : ℝ → V) (N : ℕ) : ℕ → ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0, 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | 0, j + 1 => ((polyInterpStep P_I P_J x y N 0 j (polyInterpState P_I P_J x y N 0 j)).1,
      fun _ ↦ 1)
  | i + 1, 0 => (fun _ ↦ 1,
      (polyInterpStep P_I P_J x y N i 0 (polyInterpState P_I P_J x y N i 0)).2)
  | i + 1, j + 1 =>
      ((polyInterpStep P_I P_J x y N (i + 1) j (polyInterpState P_I P_J x y N (i + 1) j)).1,
       (polyInterpStep P_I P_J x y N i (j + 1) (polyInterpState P_I P_J x y N i (j + 1))).2)
termination_by i j => i + j

/-- Horizontal edge profile $\hat{\sigma}_{i,j}$ on $[s_i, s_{i+1}]$ produced by the order-$N$
polynomial interpolation numerical scheme. -/
noncomputable def polyInterpSigma (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i j : ℕ) : ℝ → ℝ :=
  (polyInterpState P_I P_J x y N i j).1

/-- Vertical edge profile $\hat{\tau}_{i,j}$ on $[t_j, t_{j+1}]$ produced by the order-$N$
polynomial interpolation numerical scheme. -/
noncomputable def polyInterpTau (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i j : ℕ) : ℝ → ℝ :=
  (polyInterpState P_I P_J x y N i j).2

/-- Chebyshev polynomial interpolant
$\hat{\sigma}^{\mathrm{ch}}_{i,j} = \Omega^N_{[s_i, s_{i+1}]}(\hat{\sigma}_{i,j})$. -/
noncomputable def polyInterpSigmaCh (P_I : IntervalSubdivision u u')
    (P_J : IntervalSubdivision v v') (x y : ℝ → V) (N : ℕ) (i : Fin P_I.n) (j : ℕ) :
    Polynomial.degreeLE ℝ N :=
  chebyshevInterp (P_I.pts i.castSucc) (P_I.pts i.succ) N (polyInterpSigma P_I P_J x y N i.1 j)

/-- Definitional unfolding of `polyInterpSigmaCh`. -/
theorem polyInterpSigmaCh_def (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N : ℕ) (i : Fin P_I.n) (j : ℕ) :
    polyInterpSigmaCh P_I P_J x y N i j =
      chebyshevInterp (P_I.pts i.castSucc) (P_I.pts i.succ) N
        (polyInterpSigma P_I P_J x y N i.1 j) := by
  rw [polyInterpSigmaCh]

/-- Chebyshev polynomial interpolant
$\hat{\tau}^{\mathrm{ch}}_{i,j} = \Omega^N_{[t_j, t_{j+1}]}(\hat{\tau}_{i,j})$. -/
noncomputable def polyInterpTauCh (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i : ℕ) (j : Fin P_J.n) : Polynomial.degreeLE ℝ N :=
  chebyshevInterp (P_J.pts j.castSucc) (P_J.pts j.succ) N (polyInterpTau P_I P_J x y N i j.1)

/-- Definitional unfolding of `polyInterpTauCh`. -/
theorem polyInterpTauCh_def (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i : ℕ) (j : Fin P_J.n) :
    polyInterpTauCh P_I P_J x y N i j =
      chebyshevInterp (P_J.pts j.castSucc) (P_J.pts j.succ) N
        (polyInterpTau P_I P_J x y N i j.1) := by
  rw [polyInterpTauCh]

/-- Initial condition $\hat{\sigma}_{i, 0} \equiv 1$ of the polynomial interpolation scheme. -/
@[simp]
theorem polyInterpSigma_zero (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i : ℕ) :
    polyInterpSigma P_I P_J x y N i 0 = fun _ ↦ 1 := by
  cases i <;> simp [polyInterpSigma, polyInterpState]

/-- Initial condition $\hat{\tau}_{0, j} \equiv 1$ of the polynomial interpolation scheme. -/
@[simp]
theorem polyInterpTau_zero (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N j : ℕ) :
    polyInterpTau P_I P_J x y N 0 j = fun _ ↦ 1 := by
  cases j <;> simp [polyInterpTau, polyInterpState]

/-- Recurrence relation for $\hat{\sigma}_{i, j + 1}$ on cell $(i, j)$. -/
theorem polyInterpSigma_succ (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N : ℕ) (i : Fin P_I.n) (j : Fin P_J.n) :
    polyInterpSigma P_I P_J x y N i.1 (j.1 + 1) =
      (goursatPolyBoundaryOp (pathGridSlope P_I P_J x y i j)
        (P_I.pts i.castSucc) (P_I.pts i.succ) (P_J.pts j.castSucc) (P_J.pts j.succ) N
        (polyInterpSigmaCh P_I P_J x y N i j.1) (polyInterpTauCh P_I P_J x y N i.1 j)).1 := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases i <;> simp [polyInterpSigma, polyInterpState, polyInterpStep, polyInterpSigmaCh,
    polyInterpTauCh, polyInterpTau, hi, hj]

/-- Recurrence relation for $\hat{\tau}_{i + 1, j}$ on cell $(i, j)$. -/
theorem polyInterpTau_succ (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N : ℕ) (i : Fin P_I.n) (j : Fin P_J.n) :
    polyInterpTau P_I P_J x y N (i.1 + 1) j.1 =
      (goursatPolyBoundaryOp (pathGridSlope P_I P_J x y i j)
        (P_I.pts i.castSucc) (P_I.pts i.succ) (P_J.pts j.castSucc) (P_J.pts j.succ) N
        (polyInterpSigmaCh P_I P_J x y N i j.1) (polyInterpTauCh P_I P_J x y N i.1 j)).2 := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases j <;> simp [polyInterpTau, polyInterpState, polyInterpStep, polyInterpSigmaCh,
    polyInterpTauCh, polyInterpSigma, hi, hj]

/-- Endpoint approximation of the polynomial interpolation scheme, averaging the final horizontal
and vertical edge profiles at $(s_{\ell_x}, t_{\ell_y})$. -/
noncomputable def polyInterpEndpoint (P_I : IntervalSubdivision u u')
    (P_J : IntervalSubdivision v v') (x y : ℝ → V) (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    (polyInterpSigma P_I P_J x y N (P_I.n - 1) P_J.n (P_I.pts (Fin.last P_I.n)) +
      polyInterpTau P_I P_J x y N P_I.n (P_J.n - 1) (P_J.pts (Fin.last P_J.n)))

/-- Definitional unfolding of `polyInterpEndpoint`. -/
theorem polyInterpEndpoint_def (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N : ℕ) :
    polyInterpEndpoint P_I P_J x y N =
      (1 / 2 : ℝ) *
        (polyInterpSigma P_I P_J x y N (P_I.n - 1) P_J.n (P_I.pts (Fin.last P_I.n)) +
          polyInterpTau P_I P_J x y N P_I.n (P_J.n - 1) (P_J.pts (Fin.last P_J.n))) := by
  rw [polyInterpEndpoint]

/-- Every horizontal edge profile $\hat{\sigma}_{i,j}$ of the polynomial interpolation scheme is
$C^\infty$. -/
theorem contDiff_polyInterpSigma (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i j : ℕ) :
    ContDiff ℝ ∞ (polyInterpSigma P_I P_J x y N i j) := by
  cases j with
  | zero => rw [polyInterpSigma_zero]; exact contDiff_const
  | succ j' =>
    by_cases h : i < P_I.n ∧ j' < P_J.n
    · rw [polyInterpSigma_succ P_I P_J x y N ⟨i, h.1⟩ ⟨j', h.2⟩]
      exact contDiff_goursatPolyBoundaryOp_fst _ _ _ _ _ _ _ _
    · cases i <;> simp [polyInterpSigma, polyInterpState, polyInterpStep, h, contDiff_const]

/-- Every vertical edge profile $\hat{\tau}_{i,j}$ of the polynomial interpolation scheme is
$C^\infty$. -/
theorem contDiff_polyInterpTau (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N i j : ℕ) :
    ContDiff ℝ ∞ (polyInterpTau P_I P_J x y N i j) := by
  cases i with
  | zero => rw [polyInterpTau_zero]; exact contDiff_const
  | succ i' =>
    by_cases h : i' < P_I.n ∧ j < P_J.n
    · rw [polyInterpTau_succ P_I P_J x y N ⟨i', h.1⟩ ⟨j, h.2⟩]
      exact contDiff_goursatPolyBoundaryOp_snd _ _ _ _ _ _ _ _
    · cases j <;> simp [polyInterpTau, polyInterpState, polyInterpStep, h, contDiff_const]

/-- Corner consistency of the polynomial interpolation scheme: on strictly increasing grids with
$N \ge 1$, the edge profiles and their Chebyshev interpolants match at the bottom-left corner
$(s_i, t_j)$ of every cell $(i, j)$. -/
theorem polyInterp_corner_match {P_I : IntervalSubdivision u u'} {P_J : IntervalSubdivision v v'}
    (hI : StrictMono P_I.pts) (hJ : StrictMono P_J.pts)
    (x y : ℝ → V) {N : ℕ} (hN : 1 ≤ N) (i : Fin P_I.n) (j : Fin P_J.n) :
    polyInterpSigma P_I P_J x y N i.1 j.1 (P_I.pts i.castSucc) =
        polyInterpTau P_I P_J x y N i.1 j.1 (P_J.pts j.castSucc) ∧
      (polyInterpSigmaCh P_I P_J x y N i j.1).1.eval (P_I.pts i.castSucc) =
        (polyInterpTauCh P_I P_J x y N i.1 j).1.eval (P_J.pts j.castSucc) := by
  have hsi : ∀ a : Fin P_I.n, P_I.pts a.castSucc < P_I.pts a.succ := fun _ ↦ hI Fin.castSucc_lt_succ
  have hsj : ∀ b : Fin P_J.n, P_J.pts b.castSucc < P_J.pts b.succ := fun _ ↦ hJ Fin.castSucc_lt_succ
  have hch_of : ∀ (a : Fin P_I.n) (b : Fin P_J.n),
      polyInterpSigma P_I P_J x y N a.1 b.1 (P_I.pts a.castSucc) =
        polyInterpTau P_I P_J x y N a.1 b.1 (P_J.pts b.castSucc) →
      (polyInterpSigmaCh P_I P_J x y N a b.1).1.eval (P_I.pts a.castSucc) =
        (polyInterpTauCh P_I P_J x y N a.1 b).1.eval (P_J.pts b.castSucc) := fun a b h ↦ by
    rw [polyInterpSigmaCh_def, polyInterpTauCh_def,
      chebyshevInterp_eval_left (hsi a) hN, chebyshevInterp_eval_left (hsj b) hN]; exact h
  have hmain : ∀ k : ℕ, ∀ (a : Fin P_I.n) (b : Fin P_J.n), a.1 + b.1 = k →
      polyInterpSigma P_I P_J x y N a.1 b.1 (P_I.pts a.castSucc) =
        polyInterpTau P_I P_J x y N a.1 b.1 (P_J.pts b.castSucc) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hsum; simp only at hsum
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b' =>
          let a0 : Fin P_I.n := ⟨0, ha⟩; let bb' : Fin P_J.n := ⟨b', Nat.lt_of_succ_lt hb⟩
          have hch := hch_of a0 bb' (ih b' (by omega) a0 bb' (Nat.zero_add b'))
          rw [polyInterpSigma_succ P_I P_J x y N a0 bb',
            goursatPolyBoundaryOp_corner_topLeft _ _ _ _ _ _ hch,
            polyInterpTauCh_def, chebyshevInterp_eval_right (hsj bb')]
          simp [a0]
      | succ a' =>
        cases b with
        | zero =>
          let aa' : Fin P_I.n := ⟨a', Nat.lt_of_succ_lt ha⟩; let b0 : Fin P_J.n := ⟨0, hb⟩
          rw [polyInterpSigma_zero, polyInterpTau_succ P_I P_J x y N aa' b0,
            goursatPolyBoundaryOp_corner_bottomRight, polyInterpSigmaCh_def,
            chebyshevInterp_eval_right (hsi aa')]
          simp [b0]
        | succ b' =>
          let aa' : Fin P_I.n := ⟨a', Nat.lt_of_succ_lt ha⟩; let aa : Fin P_I.n := ⟨a' + 1, ha⟩
          let bb' : Fin P_J.n := ⟨b', Nat.lt_of_succ_lt hb⟩; let bb : Fin P_J.n := ⟨b' + 1, hb⟩
          have hch := hch_of aa bb' (ih (a' + 1 + b') (by omega) aa bb' rfl)
          rw [polyInterpSigma_succ P_I P_J x y N aa bb',
            goursatPolyBoundaryOp_corner_topLeft _ _ _ _ _ _ hch, polyInterpTauCh_def,
            chebyshevInterp_eval_right (hsj bb'), polyInterpTau_succ P_I P_J x y N aa' bb,
            goursatPolyBoundaryOp_corner_bottomRight, polyInterpSigmaCh_def,
            chebyshevInterp_eval_right (hsi aa'), polyInterpSigma_succ P_I P_J x y N aa' bb',
            polyInterpTau_succ P_I P_J x y N aa' bb']
          exact (goursatPolyBoundaryOp_corner_topRight _ _ _ _ _ _ _ _).symm
  have hbase := hmain (i.1 + j.1) i j rfl
  exact ⟨hbase, hch_of i j hbase⟩

/-- Endpoint symmetry of the polynomial interpolation scheme: the top-right corner values produced
by the final horizontal and vertical edge profiles agree, and both equal `polyInterpEndpoint`. -/
theorem polyInterp_endpoint_symm (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (x y : ℝ → V) (N : ℕ) :
    polyInterpSigma P_I P_J x y N (P_I.n - 1) P_J.n (P_I.pts (Fin.last P_I.n)) =
        polyInterpTau P_I P_J x y N P_I.n (P_J.n - 1) (P_J.pts (Fin.last P_J.n)) ∧
      polyInterpSigma P_I P_J x y N (P_I.n - 1) P_J.n (P_I.pts (Fin.last P_I.n)) =
        polyInterpEndpoint P_I P_J x y N := by
  let iLast : Fin P_I.n := ⟨P_I.n - 1, Nat.sub_lt P_I.hn Nat.one_pos⟩
  let jLast : Fin P_J.n := ⟨P_J.n - 1, Nat.sub_lt P_J.hn Nat.one_pos⟩
  have hIeq : P_I.n - 1 + 1 = P_I.n := Nat.sub_add_cancel P_I.hn
  have hJeq : P_J.n - 1 + 1 = P_J.n := Nat.sub_add_cancel P_J.hn
  have hptsI : Fin.last P_I.n = iLast.succ := Fin.ext (by simp [iLast, hIeq])
  have hptsJ : Fin.last P_J.n = jLast.succ := Fin.ext (by simp [jLast, hJeq])
  have hsym : polyInterpSigma P_I P_J x y N (P_I.n - 1) P_J.n (P_I.pts (Fin.last P_I.n)) =
      polyInterpTau P_I P_J x y N P_I.n (P_J.n - 1) (P_J.pts (Fin.last P_J.n)) := by
    rw [hptsI, hptsJ]
    conv_lhs => rw [← hJeq]
    conv_rhs => rw [← hIeq]
    rw [polyInterpSigma_succ P_I P_J x y N iLast jLast,
      polyInterpTau_succ P_I P_J x y N iLast jLast]
    exact goursatPolyBoundaryOp_corner_topRight _ _ _ _ _ _ _ _
  refine ⟨hsym, ?_⟩
  rw [polyInterpEndpoint_def, ← hsym]
  ring

end PolyInterpScheme

end Papers.arxiv_2502_08470
