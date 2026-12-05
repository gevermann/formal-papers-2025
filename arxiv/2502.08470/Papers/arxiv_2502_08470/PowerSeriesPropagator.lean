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

public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2502_08470.GoursatBessel
public import Papers.arxiv_2502_08470.GoursatDoubleSeries
public import Papers.arxiv_2502_08470.RiemannKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Power-Series Propagator and One-Step Estimate

Formalizes the analytical power-series propagator $\Lambda_{C;\,[a,b]\times[c,d]}$ for the linear
Goursat PDE on a rectangle, the weighted sequence norm $\|\cdot\|_\gamma$ and normed space
`WeightedPair`, analyticity from weighted-norm bounds, the one-step operator-norm bound by
$I_0(2\sqrt{\gamma |C|}\Delta)$, and the constant-one boundary sequence `unitSeq`, under standard
Lean axioms.

## Source correspondence

Formalizes Section 3.1 (Propositions 3.1 and 3.2, Remark 3.2; `\label{approxsolution}`) and
Appendix A.2 (Proposition A.2) from
*Numerical Schemes for Signature Kernels* (`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

/-! ### Auxiliary combinatorial and infinite-sum helpers -/

private lemma factorial_mul_factorial_le_add (n m : ℕ) : n ! * m ! ≤ (n + m)! := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc n ! * ((k + 1) * k !) = (k + 1) * (n ! * k !) := by ring
      _ ≤ (n + k + 1) * (n + k)! := Nat.mul_le_mul (by omega) ih

private lemma summable_prod_mul_of_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ m, 0 ≤ g m)
    (hsf : Summable f) (hsg : Summable g) : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf p.1) (hg p.2))).mpr
    ⟨fun a ↦ hsg.mul_left (f a), ?_⟩
  simp_rw [tsum_mul_left]
  exact hsf.mul_right (∑' b : ℕ, g b)

private lemma hasSum_iterated_of_prod {A : ℕ → ℕ → ℝ}
    (hA : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2)) :
    HasSum (fun n : ℕ ↦ ∑' m : ℕ, A n m) (∑' p : ℕ × ℕ, A p.1 p.2) :=
  ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hA.hasSum).sigma fun n ↦
    (hA.comp_injective (Prod.mk_right_injective n)).hasSum

private lemma hasSum_sum_antidiagonal_of_summable {A : ℕ → ℕ → ℝ}
    (hA : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2)) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ Finset.antidiagonal n, A x.1 x.2) (∑' n : ℕ, ∑' m : ℕ, A n m) := by
  let e : (Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun z ↦ z.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
        have hEq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        subst hEq; rfl
      right_inv := fun _ ↦ rfl }
  rw [(hasSum_iterated_of_prod hA).tsum_eq]
  refine (e.hasSum_iff.mpr hA.hasSum).sigma fun n ↦ ?_
  have hfin := hasSum_fintype (fun x : {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} ↦ A x.1.1 x.1.2)
  have hsum : (∑ x : {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}, A x.1.1 x.1.2) =
      ∑ x ∈ Finset.antidiagonal n, A x.1 x.2 := by
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun x ↦ A x.1 x.2)]
  rw [hsum] at hfin
  exact hfin

private lemma hasSum_swap_iterated_of_prod {B : ℕ → ℕ → ℝ}
    (hB : Summable (fun p : ℕ × ℕ ↦ B p.1 p.2)) :
    HasSum (fun n : ℕ ↦ ∑' k : ℕ, B k n) (∑' k : ℕ, ∑' n : ℕ, B k n) := by
  have hswap : Summable (fun p : ℕ × ℕ ↦ B p.2 p.1) := hB.comp_injective Prod.swap_injective
  have hEq : (∑' p : ℕ × ℕ, B p.2 p.1) = ∑' p : ℕ × ℕ, B p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ B p.1 p.2)
  rw [(hasSum_iterated_of_prod hB).tsum_eq, ← hEq]
  exact hasSum_iterated_of_prod hswap

/-! ### Section 1: Analytical propagator (Propositions 3.1 and A.2) -/

/-- Top-edge power-series coefficient $\tilde{p}_n$ produced by the Goursat propagator on a
rectangle of vertical side length `Δcd` with coupling constant `C` and boundary coefficients
`p` and `q`. -/
noncomputable def goursatTopCoeff (C Δcd : ℝ) (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1),
    p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) +
  (∑' k : ℕ,
    q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
      (((n + (k + 1))! : ℝ) * (n ! : ℝ))))

/-- Definitional unfolding of `goursatTopCoeff`. -/
theorem goursatTopCoeff_def (C Δcd : ℝ) (p q : ℕ → ℝ) (n : ℕ) :
    goursatTopCoeff C Δcd p q n =
      (∑ k ∈ Finset.range (n + 1),
        p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) +
      (∑' k : ℕ,
        q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) := by
  rw [goursatTopCoeff]

/-- The analytical boundary propagator $\Lambda_{C;\,[a,b]\times[c,d]}(p, q) = (\tilde{p},
\tilde{q})$ parameterized by side lengths `Δab` and `Δcd`. -/
noncomputable def goursatPropagator (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    (ℕ → ℝ) × (ℕ → ℝ) :=
  (goursatTopCoeff C Δcd pq.1 pq.2, goursatTopCoeff C Δab pq.2 pq.1)

/-- Definitional unfolding of `goursatPropagator`. -/
theorem goursatPropagator_def (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    goursatPropagator C Δab Δcd pq =
      (goursatTopCoeff C Δcd pq.1 pq.2, goursatTopCoeff C Δab pq.2 pq.1) := by
  rw [goursatPropagator]

/-- First component of `goursatPropagator`. -/
@[simp] theorem goursatPropagator_fst (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    (goursatPropagator C Δab Δcd pq).1 = goursatTopCoeff C Δcd pq.1 pq.2 := by
  rw [goursatPropagator_def]

/-- Second component of `goursatPropagator`. -/
@[simp] theorem goursatPropagator_snd (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    (goursatPropagator C Δab Δcd pq).2 = goursatTopCoeff C Δab pq.2 pq.1 := by
  rw [goursatPropagator_def]

/-- Summability of the infinite `q`-series inside `goursatTopCoeff` whenever `q` converges at
`Δcd`. -/
theorem summable_goursatTopCoeff_tail {C Δcd : ℝ} {q : ℕ → ℝ}
    (hq : Summable (fun k : ℕ ↦ q k * Δcd ^ k)) (n : ℕ) :
    Summable (fun k : ℕ ↦
      q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℕ ↦ |q (k + 1) * Δcd ^ (k + 1)| * (|C * Δcd| ^ n / (n ! : ℝ)))
    ((hq.abs.comp_injective Nat.succ_injective).mul_right _) fun k ↦ ?_
  have hfac : ((k + 1)! : ℝ) ≤ ((n + (k + 1))! : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_left (k + 1) n)
  have hdiv : ((k + 1)! : ℝ) / (((n + (k + 1))! : ℝ) * (n ! : ℝ)) ≤ 1 / (n ! : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (n ! : ℝ) by positivity]
  rw [pow_add Δcd n (k + 1)]
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow]
  calc |q (k + 1)| * (|C| ^ n * (|Δcd| ^ n * |Δcd| ^ (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))
      = |q (k + 1)| * |Δcd| ^ (k + 1) * (|C| ^ n * |Δcd| ^ n) *
        (((k + 1)! : ℝ) / (((n + (k + 1))! : ℝ) * (n ! : ℝ))) := by ring
    _ ≤ |q (k + 1)| * |Δcd| ^ (k + 1) * (|C| ^ n * |Δcd| ^ n) * (1 / (n ! : ℝ)) := by gcongr
    _ = |q (k + 1)| * |Δcd| ^ (k + 1) * (|C| ^ n * |Δcd| ^ n / (n ! : ℝ)) := by ring

/-- Zero inputs give zero output for `goursatTopCoeff`. -/
@[simp] theorem goursatTopCoeff_zero (C Δcd : ℝ) (n : ℕ) : goursatTopCoeff C Δcd 0 0 n = 0 := by
  simp [goursatTopCoeff_def]

/-- Additivity of `goursatTopCoeff` under summability of the `q`-tails. -/
theorem goursatTopCoeff_add {C Δcd : ℝ} {p₁ p₂ q₁ q₂ : ℕ → ℝ} {n : ℕ}
    (hq₁ : Summable (fun k : ℕ ↦
      q₁ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))))
    (hq₂ : Summable (fun k : ℕ ↦
      q₂ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ))))) :
    goursatTopCoeff C Δcd (p₁ + p₂) (q₁ + q₂) n =
      goursatTopCoeff C Δcd p₁ q₁ n + goursatTopCoeff C Δcd p₂ q₂ n := by
  rw [goursatTopCoeff_def, goursatTopCoeff_def, goursatTopCoeff_def]
  have hfin : (∑ k ∈ Finset.range (n + 1),
      (p₁ + p₂) k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) =
      (∑ k ∈ Finset.range (n + 1),
        p₁ k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) +
      (∑ k ∈ Finset.range (n + 1),
        p₂ k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.add_apply, add_mul]
  have hinf : (∑' k : ℕ, (q₁ + q₂) (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) =
      (∑' k : ℕ, q₁ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) +
      (∑' k : ℕ, q₂ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) := by
    rw [← hq₁.tsum_add hq₂]
    exact tsum_congr fun k ↦ by simp [Pi.add_apply, add_mul]
  rw [hfin, hinf]; ring

/-- Scalar homogeneity of `goursatTopCoeff`. -/
theorem goursatTopCoeff_smul (C Δcd c : ℝ) (p q : ℕ → ℝ) (n : ℕ) :
    goursatTopCoeff C Δcd (c • p) (c • q) n = c * goursatTopCoeff C Δcd p q n := by
  rw [goursatTopCoeff_def, goursatTopCoeff_def, mul_add, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · exact tsum_congr fun k ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Negation equivariance of `goursatTopCoeff`. -/
theorem goursatTopCoeff_neg (C Δcd : ℝ) (p q : ℕ → ℝ) (n : ℕ) :
    goursatTopCoeff C Δcd (-p) (-q) n = -goursatTopCoeff C Δcd p q n := by
  simpa [neg_one_smul] using goursatTopCoeff_smul C Δcd (-1) p q n

/-- Subtraction linearity of `goursatTopCoeff` under summability of the `q`-tails. -/
theorem goursatTopCoeff_sub {C Δcd : ℝ} {p₁ p₂ q₁ q₂ : ℕ → ℝ} {n : ℕ}
    (hq₁ : Summable (fun k : ℕ ↦
      q₁ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))))
    (hq₂ : Summable (fun k : ℕ ↦
      q₂ (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ))))) :
    goursatTopCoeff C Δcd (p₁ - p₂) (q₁ - q₂) n =
      goursatTopCoeff C Δcd p₁ q₁ n - goursatTopCoeff C Δcd p₂ q₂ n := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    goursatTopCoeff_add hq₁ (by simpa [Pi.neg_apply, neg_mul] using hq₂.neg),
    goursatTopCoeff_neg]

/-- Proposition 3.1 / A.2 (top edge): for convergent power-series boundary data on
$[a, b] \times [c, d]$, the propagated coefficients `goursatTopCoeff C (d - c) p q` form the
exact power series of `goursatRiemannSol C a c σ τ s d` for every $s \in [a, b]$. -/
theorem hasSum_goursatTopCoeff {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp_sum : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hq_sum : Summable (fun n : ℕ ↦ q n * (d - c) ^ n))
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r))
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasSum (fun n : ℕ ↦ goursatTopCoeff C (d - c) p q n * (s - a) ^ n)
      (goursatRiemannSol C a c σ τ s d) := by
  rw [goursat_double_series_eq_two (C := C) hab hcd hσ hτ hmatch hp_sum hq_sum hσ_eq hτ_eq hs
    ⟨hcd, le_rfl⟩]
  let A : ℕ → ℕ → ℝ := fun k m ↦
    p k * ((C * (d - c)) ^ m * (s - a) ^ (k + m) / (m ! : ℝ)) * ((k ! : ℝ) / ((k + m)! : ℝ))
  let B : ℕ → ℕ → ℝ := fun k n ↦
    q (k + 1) * ((C * (s - a)) ^ n * (d - c) ^ (k + 1 + n) / (n ! : ℝ)) *
      (((k + 1)! : ℝ) / ((k + 1 + n)! : ℝ))
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdc0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hsa0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have hsa_le : s - a ≤ b - a := sub_le_sub_right hs.2 a
  have hK0 : ∀ m : ℕ, 0 ≤ (|C| * (b - a) * (d - c)) ^ m / ((m ! : ℝ) ^ 2) := fun m ↦ by
    have : 0 ≤ |C| * (b - a) * (d - c) := mul_nonneg (mul_nonneg (abs_nonneg _) hba0) hdc0
    positivity
  have hA_sum : Summable (fun x : ℕ × ℕ ↦ A x.1 x.2) := by
    refine Summable.of_norm_bounded (summable_prod_mul_of_nonneg (fun _ ↦ abs_nonneg _) hK0
      hp_sum.abs (hasSum_riemannKernel |C| (b - a) (d - c)).summable) fun ⟨k, m⟩ ↦ ?_
    have hfac : (k ! : ℝ) * (m ! : ℝ) ≤ ((k + m)! : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_add k m
    have hdiv : (k ! : ℝ) / ((m ! : ℝ) * ((k + m)! : ℝ)) ≤ 1 / ((m ! : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), sq]
      nlinarith [show (0 : ℝ) < (m ! : ℝ) by positivity]
    dsimp only [A]; rw [pow_add (s - a) k m]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      abs_of_nonneg hsa0, abs_of_nonneg hdc0, abs_of_nonneg hba0, mul_pow]
    calc |p k| * (|C| ^ m * (d - c) ^ m * ((s - a) ^ k * (s - a) ^ m) / (m ! : ℝ)) *
          ((k ! : ℝ) / ((k + m)! : ℝ))
        = |p k| * (s - a) ^ k * (|C| ^ m * (s - a) ^ m * (d - c) ^ m) *
          ((k ! : ℝ) / ((m ! : ℝ) * ((k + m)! : ℝ))) := by ring
      _ ≤ |p k| * (b - a) ^ k * (|C| ^ m * (b - a) ^ m * (d - c) ^ m) *
          (1 / ((m ! : ℝ) ^ 2)) := by gcongr
      _ = |p k| * (b - a) ^ k * (|C| ^ m * (b - a) ^ m * (d - c) ^ m / ((m ! : ℝ) ^ 2)) := by
          ring
  have hB_sum : Summable (fun x : ℕ × ℕ ↦ B x.1 x.2) := by
    refine Summable.of_norm_bounded (summable_prod_mul_of_nonneg (fun _ ↦ abs_nonneg _) hK0
      (hq_sum.abs.comp_injective Nat.succ_injective)
      (hasSum_riemannKernel |C| (b - a) (d - c)).summable) fun ⟨k, n⟩ ↦ ?_
    have hfac : ((k + 1)! : ℝ) * (n ! : ℝ) ≤ ((k + 1 + n)! : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_add (k + 1) n
    have hdiv : ((k + 1)! : ℝ) / ((n ! : ℝ) * ((k + 1 + n)! : ℝ)) ≤ 1 / ((n ! : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), sq]
      nlinarith [show (0 : ℝ) < (n ! : ℝ) by positivity]
    dsimp only [B]; rw [pow_add (d - c) (k + 1) n]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      abs_of_nonneg hsa0, abs_of_nonneg hdc0, mul_pow]
    calc |q (k + 1)| * (|C| ^ n * (s - a) ^ n * ((d - c) ^ (k + 1) * (d - c) ^ n) / (n ! : ℝ)) *
          (((k + 1)! : ℝ) / ((k + 1 + n)! : ℝ))
        = |q (k + 1)| * (d - c) ^ (k + 1) * (|C| ^ n * (s - a) ^ n * (d - c) ^ n) *
          (((k + 1)! : ℝ) / ((n ! : ℝ) * ((k + 1 + n)! : ℝ))) := by ring
      _ ≤ |q (k + 1)| * (d - c) ^ (k + 1) * (|C| ^ n * (b - a) ^ n * (d - c) ^ n) *
          (1 / ((n ! : ℝ) ^ 2)) := by gcongr
      _ = |q (k + 1)| * (d - c) ^ (k + 1) *
          (|C| ^ n * (b - a) ^ n * (d - c) ^ n / ((n ! : ℝ) ^ 2)) := by ring
  refine ((hasSum_sum_antidiagonal_of_summable hA_sum).add
    (hasSum_swap_iterated_of_prod hB_sum)).congr_fun fun n ↦ ?_
  rw [goursatTopCoeff_def, add_mul, Finset.sum_mul, ← tsum_mul_right]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ A k m)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [A, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  · refine tsum_congr fun k ↦ ?_
    simp only [B, show k + 1 + n = n + (k + 1) by omega, mul_pow]; ring

/-- Proposition 3.1 / A.2 (right edge): symmetric power-series convergence to
`goursatRiemannSol C a c σ τ b t` for every $t \in [c, d]$. -/
theorem hasSum_goursatRightCoeff {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp_sum : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hq_sum : Summable (fun n : ℕ ↦ q n * (d - c) ^ n))
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r))
    {t : ℝ} (ht : t ∈ Icc c d) :
    HasSum (fun n : ℕ ↦ goursatTopCoeff C (b - a) q p n * (t - c) ^ n)
      (goursatRiemannSol C a c σ τ b t) := by
  rw [← goursatRiemannSol_symm hmatch]
  exact hasSum_goursatTopCoeff hcd hab hτ hσ hmatch.symm hq_sum hp_sum hτ_eq hσ_eq ht

/-! ### Section 2: Weighted sequence norm, Remark 3.2, and `WeightedPair` -/

/-- Weighted term $|(n!)^2 p_n / r^n|$ in the sequence norm. -/
noncomputable def weightedSeqTerm (r : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  |((n ! : ℝ) ^ 2) * p n / r ^ n|

/-- Definitional unfolding of `weightedSeqTerm`. -/
theorem weightedSeqTerm_def (r : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    weightedSeqTerm r p n = |((n ! : ℝ) ^ 2) * p n / r ^ n| := by rw [weightedSeqTerm]

/-- Boundedness predicate for the weighted sequence norm with scale `r`. -/
def IsWeightedBounded (r : ℝ) (p : ℕ → ℝ) : Prop :=
  BddAbove (Set.range (weightedSeqTerm r p))

/-- Definitional unfolding of `IsWeightedBounded`. -/
theorem isWeightedBounded_def (r : ℝ) (p : ℕ → ℝ) :
    IsWeightedBounded r p ↔ BddAbove (Set.range (weightedSeqTerm r p)) := by rw [IsWeightedBounded]

/-- Weighted supremum norm $\sup_{n \in \mathbb{N}} |(n!)^2 p_n / r^n|$ on sequences. -/
noncomputable def weightedSeqNorm (r : ℝ) (p : ℕ → ℝ) : ℝ := ⨆ n : ℕ, weightedSeqTerm r p n

/-- Definitional unfolding of `weightedSeqNorm`. -/
theorem weightedSeqNorm_def (r : ℝ) (p : ℕ → ℝ) :
    weightedSeqNorm r p = ⨆ n : ℕ, weightedSeqTerm r p n := by rw [weightedSeqNorm]

/-- Weighted supremum norm $\max(\|p\|_r, \|q\|_r)$ on pairs of sequences. -/
noncomputable def weightedPairNorm (r : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  max (weightedSeqNorm r pq.1) (weightedSeqNorm r pq.2)

/-- Definitional unfolding of `weightedPairNorm`. -/
theorem weightedPairNorm_def (r : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    weightedPairNorm r pq = max (weightedSeqNorm r pq.1) (weightedSeqNorm r pq.2) := by
  rw [weightedPairNorm]

/-- Each weighted term is nonnegative. -/
theorem weightedSeqTerm_nonneg (r : ℝ) (p : ℕ → ℝ) (n : ℕ) : 0 ≤ weightedSeqTerm r p n := by
  rw [weightedSeqTerm_def]; exact abs_nonneg _

/-- The weighted sequence norm is nonnegative. -/
theorem weightedSeqNorm_nonneg (r : ℝ) (p : ℕ → ℝ) : 0 ≤ weightedSeqNorm r p := by
  rw [weightedSeqNorm_def]; exact Real.iSup_nonneg (weightedSeqTerm_nonneg r p)

/-- The weighted pair norm is nonnegative. -/
theorem weightedPairNorm_nonneg (r : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) : 0 ≤ weightedPairNorm r pq := by
  rw [weightedPairNorm_def]; exact le_max_of_le_left (weightedSeqNorm_nonneg r pq.1)

/-- Each weighted term is bounded above by `weightedSeqNorm`. -/
theorem weightedSeqTerm_le_weightedSeqNorm {r : ℝ} {p : ℕ → ℝ} (hp : IsWeightedBounded r p)
    (n : ℕ) : weightedSeqTerm r p n ≤ weightedSeqNorm r p := by
  rw [weightedSeqNorm_def]; exact le_ciSup hp n

/-- Coefficient decay estimate $|p_n| \le \|p\|_r r^n / (n!)^2$. -/
theorem abs_le_weightedSeqNorm {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ} (hp : IsWeightedBounded r p)
    (n : ℕ) : |p n| ≤ weightedSeqNorm r p * r ^ n / ((n ! : ℝ) ^ 2) := by
  have h := weightedSeqTerm_le_weightedSeqNorm hp n
  simp only [weightedSeqTerm_def, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hr] at h
  rw [div_le_iff₀ (pow_pos hr n)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Characterization of `IsWeightedBounded r p ∧ weightedSeqNorm r p ≤ M`. -/
theorem weightedSeqNorm_le_iff {r M : ℝ} {p : ℕ → ℝ} :
    (IsWeightedBounded r p ∧ weightedSeqNorm r p ≤ M) ↔ ∀ n : ℕ, weightedSeqTerm r p n ≤ M :=
  ⟨fun ⟨hp, hle⟩ n ↦ (weightedSeqTerm_le_weightedSeqNorm hp n).trans hle, fun hall ↦
    ⟨by rw [isWeightedBounded_def]; exact ⟨M, Set.forall_mem_range.mpr hall⟩,
      by rw [weightedSeqNorm_def]; exact ciSup_le hall⟩⟩

private lemma weightedSeqTerm_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (p : ℕ → ℝ)
    (n : ℕ) : weightedSeqTerm r₂ p n ≤ weightedSeqTerm r₁ p n := by
  rw [weightedSeqTerm_def, weightedSeqTerm_def, abs_div, abs_div,
    abs_of_pos (pow_pos (lt_of_lt_of_le hr₁ hle) n), abs_of_pos (pow_pos hr₁ n)]
  gcongr

/-- Monotonicity of `IsWeightedBounded` in the scale parameter $0 < r_1 \le r_2$. -/
theorem isWeightedBounded_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r₁ p) : IsWeightedBounded r₂ p :=
  (weightedSeqNorm_le_iff.mpr fun n ↦
    (weightedSeqTerm_mono hr₁ hle p n).trans (weightedSeqTerm_le_weightedSeqNorm hp n)).1

/-- Monotonicity of `weightedSeqNorm` in the scale parameter $0 < r_1 \le r_2$. -/
theorem weightedSeqNorm_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r₁ p) : weightedSeqNorm r₂ p ≤ weightedSeqNorm r₁ p :=
  (weightedSeqNorm_le_iff.mpr fun n ↦
    (weightedSeqTerm_mono hr₁ hle p n).trans (weightedSeqTerm_le_weightedSeqNorm hp n)).2

/-- The zero sequence is weighted-bounded. -/
theorem isWeightedBounded_zero (r : ℝ) : IsWeightedBounded r 0 :=
  ((weightedSeqNorm_le_iff (M := 0)).mpr fun n ↦ by simp [weightedSeqTerm_def]).1

/-- The weighted norm of the zero sequence is zero. -/
@[simp] theorem weightedSeqNorm_zero (r : ℝ) : weightedSeqNorm r 0 = 0 := by
  simp [weightedSeqNorm_def, weightedSeqTerm_def]

/-- Negation preserves `IsWeightedBounded`. -/
theorem isWeightedBounded_neg {r : ℝ} {p : ℕ → ℝ} (hp : IsWeightedBounded r p) :
    IsWeightedBounded r (-p) := by
  have h : weightedSeqTerm r (-p) = weightedSeqTerm r p :=
    funext fun n ↦ by simp [weightedSeqTerm_def, Pi.neg_apply, neg_div]
  rwa [isWeightedBounded_def, h]

/-- Negation preserves `weightedSeqNorm`. -/
@[simp] theorem weightedSeqNorm_neg (r : ℝ) (p : ℕ → ℝ) :
    weightedSeqNorm r (-p) = weightedSeqNorm r p := by
  rw [weightedSeqNorm_def, weightedSeqNorm_def]
  exact iSup_congr fun n ↦ by simp [weightedSeqTerm_def, Pi.neg_apply, neg_div]

/-- Addition preserves `IsWeightedBounded`. -/
theorem isWeightedBounded_add {r : ℝ} {p q : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (hq : IsWeightedBounded r q) : IsWeightedBounded r (p + q) :=
  (weightedSeqNorm_le_iff.mpr fun n ↦ by
    rw [weightedSeqTerm_def, Pi.add_apply, mul_add, add_div]
    exact (abs_add_le _ _).trans (add_le_add
      (weightedSeqTerm_le_weightedSeqNorm hp n) (weightedSeqTerm_le_weightedSeqNorm hq n))).1

/-- Triangle inequality for `weightedSeqNorm`. -/
theorem weightedSeqNorm_add_le {r : ℝ} {p q : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (hq : IsWeightedBounded r q) :
    weightedSeqNorm r (p + q) ≤ weightedSeqNorm r p + weightedSeqNorm r q :=
  (weightedSeqNorm_le_iff.mpr fun n ↦ by
    rw [weightedSeqTerm_def, Pi.add_apply, mul_add, add_div]
    exact (abs_add_le _ _).trans (add_le_add
      (weightedSeqTerm_le_weightedSeqNorm hp n) (weightedSeqTerm_le_weightedSeqNorm hq n))).2

/-- Subtraction preserves `IsWeightedBounded`. -/
theorem isWeightedBounded_sub {r : ℝ} {p q : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (hq : IsWeightedBounded r q) : IsWeightedBounded r (p - q) := by
  rw [sub_eq_add_neg]; exact isWeightedBounded_add hp (isWeightedBounded_neg hq)

/-- Triangle inequality for subtraction under `weightedSeqNorm`. -/
theorem weightedSeqNorm_sub_le {r : ℝ} {p q : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (hq : IsWeightedBounded r q) :
    weightedSeqNorm r (p - q) ≤ weightedSeqNorm r p + weightedSeqNorm r q := by
  rw [sub_eq_add_neg]
  exact (weightedSeqNorm_add_le hp (isWeightedBounded_neg hq)).trans (by simp)

private lemma weightedSeqTerm_smul (r c : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    weightedSeqTerm r (c • p) n = |c| * weightedSeqTerm r p n := by
  rw [weightedSeqTerm_def, weightedSeqTerm_def, Pi.smul_apply, smul_eq_mul,
    show ((n ! : ℝ) ^ 2) * (c * p n) / r ^ n = c * (((n ! : ℝ) ^ 2) * p n / r ^ n) by ring,
    abs_mul]

/-- Scalar multiplication preserves `IsWeightedBounded`. -/
theorem isWeightedBounded_smul (r c : ℝ) {p : ℕ → ℝ} (hp : IsWeightedBounded r p) :
    IsWeightedBounded r (c • p) :=
  (weightedSeqNorm_le_iff.mpr fun n ↦ by
    rw [weightedSeqTerm_smul]
    exact mul_le_mul_of_nonneg_left (weightedSeqTerm_le_weightedSeqNorm hp n) (abs_nonneg c)).1

/-- Homogeneity of `weightedSeqNorm` under scalar multiplication. -/
theorem weightedSeqNorm_smul (r c : ℝ) (p : ℕ → ℝ) :
    weightedSeqNorm r (c • p) = |c| * weightedSeqNorm r p := by
  rw [weightedSeqNorm_def, weightedSeqNorm_def]
  simp_rw [weightedSeqTerm_smul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (weightedSeqTerm r p)).symm

/-- Definiteness of `weightedSeqNorm` for `r > 0`. -/
theorem weightedSeqNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r p) : weightedSeqNorm r p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ funext fun n ↦ ?_, fun h ↦ by subst h; exact weightedSeqNorm_zero r⟩
  have hle := abs_le_weightedSeqNorm hr hp n
  rw [h0, zero_mul, zero_div] at hle
  exact abs_nonpos_iff.mp hle

/-- Remark 3.2 (absolute summability): any weighted-bounded sequence defines an entire power
series, summable for every $R \in \mathbb{R}$. -/
theorem summable_pow_of_isWeightedBounded {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (R : ℝ) : Summable (fun n : ℕ ↦ p n * R ^ n) := by
  refine Summable.of_norm_bounded
    ((hasSum_riemannKernel r |R| 1).summable.mul_left (weightedSeqNorm r p)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hle := abs_le_weightedSeqNorm hr hp n
  calc |p n| * |R| ^ n ≤ (weightedSeqNorm r p * r ^ n / ((n ! : ℝ) ^ 2)) * |R| ^ n := by gcongr
    _ = weightedSeqNorm r p * ((r * |R| * 1) ^ n / ((n ! : ℝ) ^ 2)) := by
        rw [mul_one, mul_pow]; ring

/-- Remark 3.2 (uniform convergence): the power series of a weighted-bounded sequence converges
uniformly on every compact interval $[a, b]$. -/
theorem tendstoUniformlyOn_pow_of_isWeightedBounded {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (a b : ℝ) :
    TendstoUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, p n * (s - a) ^ n)
      (fun s ↦ ∑' n : ℕ, p n * (s - a) ^ n) atTop (Icc a b) := by
  set R : ℝ := |b - a|
  have hR0 : 0 ≤ R := abs_nonneg _
  have hsum : Summable (fun n : ℕ ↦ |p n| * R ^ n) := by
    simpa only [abs_mul, abs_pow, abs_of_nonneg hR0] using
      (summable_pow_of_isWeightedBounded hr hp R).abs
  refine tendstoUniformlyOn_tsum_nat hsum fun n s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hs_le : |s - a| ≤ R := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact (sub_le_sub_right hs.2 a).trans (le_abs_self _)
  gcongr

/-- Remark 3.2 (smoothness): the power series of a weighted-bounded sequence defines a $C^\infty$
(indeed entire) function on $\mathbb{R}$. -/
theorem contDiff_tsum_pow_of_isWeightedBounded {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (a : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ ∑' n : ℕ, p n * (s - a) ^ n) := by
  let S : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ p
  have hrad : S.radius = ⊤ := by
    refine le_antisymm le_top (ENNReal.le_of_forall_nnreal_lt fun R _ ↦ ?_)
    have htend : Tendsto (fun n : ℕ ↦ |p n * (R : ℝ) ^ n|) atTop (𝓝 0) := by
      have h0 := (summable_pow_of_isWeightedBounded hr hp (R : ℝ)).abs.tendsto_cofinite_zero
      rwa [Nat.cofinite_eq_atTop] at h0
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    refine S.le_radius_of_bound C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hEq : |p n * (R : ℝ) ^ n| = |p n| * (R : ℝ) ^ n := by
      rw [abs_mul, abs_pow, abs_of_nonneg R.coe_nonneg]
    rw [← hEq]; exact hC ⟨n, rfl⟩
  have h0 := S.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at h0
  have han0 : AnalyticOnNhd ℝ S.sum univ := by simpa [Metric.eball_top] using h0.analyticOnNhd
  have han : AnalyticOnNhd ℝ (fun s : ℝ ↦ S.sum (s - a)) univ :=
    han0.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
  have hEq : (fun s : ℝ ↦ S.sum (s - a)) = fun s : ℝ ↦ ∑' n : ℕ, p n * (s - a) ^ n := by
    funext s
    simp only [FormalMultilinearSeries.sum, S, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hEq]
  exact contDiffOn_univ.mp (han.contDiffOn_of_completeSpace (n := ∞))

/-- A weighted-bounded power series is $C^1$ on any set `s`. -/
theorem contDiffOn_one_tsum_pow {r : ℝ} (hr : 0 < r) {p : ℕ → ℝ}
    (hp : IsWeightedBounded r p) (a : ℝ) (s : Set ℝ) :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ ∑' n : ℕ, p n * (x - a) ^ n) s :=
  ((contDiff_tsum_pow_of_isWeightedBounded hr hp a).of_le (by simp)).contDiffOn

/-- Normed vector space of pairs of coefficient sequences with finite weighted norm at scale
`r > 0`. -/
@[ext]
structure WeightedPair (r : {x : ℝ // 0 < x}) where
  /-- First coefficient sequence (bottom/top edge). -/
  p : ℕ → ℝ
  /-- Second coefficient sequence (left/right edge). -/
  q : ℕ → ℝ
  /-- Weighted boundedness of the first sequence. -/
  hp : IsWeightedBounded r.1 p
  /-- Weighted boundedness of the second sequence. -/
  hq : IsWeightedBounded r.1 q

namespace WeightedPair

variable {r : {x : ℝ // 0 < x}}

instance : Zero (WeightedPair r) where
  zero := ⟨0, 0, isWeightedBounded_zero r.1, isWeightedBounded_zero r.1⟩

instance : Add (WeightedPair r) where
  add x y :=
    ⟨x.p + y.p, x.q + y.q, isWeightedBounded_add x.hp y.hp, isWeightedBounded_add x.hq y.hq⟩

instance : Neg (WeightedPair r) where
  neg x := ⟨-x.p, -x.q, isWeightedBounded_neg x.hp, isWeightedBounded_neg x.hq⟩

instance : Sub (WeightedPair r) where
  sub x y :=
    ⟨x.p - y.p, x.q - y.q, isWeightedBounded_sub x.hp y.hp, isWeightedBounded_sub x.hq y.hq⟩

instance : SMul ℝ (WeightedPair r) where
  smul c x :=
    ⟨c • x.p, c • x.q, isWeightedBounded_smul r.1 c x.hp, isWeightedBounded_smul r.1 c x.hq⟩

instance : SMul ℕ (WeightedPair r) where smul n x := (n : ℝ) • x
instance : SMul ℤ (WeightedPair r) where smul n x := (n : ℝ) • x

/-- First sequence of `0 : WeightedPair r`. -/
@[simp] theorem zero_p : (0 : WeightedPair r).p = 0 := by rfl
/-- Second sequence of `0 : WeightedPair r`. -/
@[simp] theorem zero_q : (0 : WeightedPair r).q = 0 := by rfl
/-- First sequence of `x + y`. -/
@[simp] theorem add_p (x y : WeightedPair r) : (x + y).p = x.p + y.p := by rfl
/-- Second sequence of `x + y`. -/
@[simp] theorem add_q (x y : WeightedPair r) : (x + y).q = x.q + y.q := by rfl
/-- First sequence of `-x`. -/
@[simp] theorem neg_p (x : WeightedPair r) : (-x).p = -x.p := by rfl
/-- Second sequence of `-x`. -/
@[simp] theorem neg_q (x : WeightedPair r) : (-x).q = -x.q := by rfl
/-- First sequence of `x - y`. -/
@[simp] theorem sub_p (x y : WeightedPair r) : (x - y).p = x.p - y.p := by rfl
/-- Second sequence of `x - y`. -/
@[simp] theorem sub_q (x y : WeightedPair r) : (x - y).q = x.q - y.q := by rfl
/-- First sequence of `c • x`. -/
@[simp] theorem smul_p (c : ℝ) (x : WeightedPair r) : (c • x).p = c • x.p := by rfl
/-- Second sequence of `c • x`. -/
@[simp] theorem smul_q (c : ℝ) (x : WeightedPair r) : (c • x).q = c • x.q := by rfl

instance : AddCommGroup (WeightedPair r) :=
  Function.Injective.addCommGroup (fun x : WeightedPair r ↦ (x.p, x.q))
    (fun _ _ h ↦ WeightedPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x n ↦ Prod.ext (funext fun k ↦ (nsmul_eq_mul n (x.p k)).symm)
      (funext fun k ↦ (nsmul_eq_mul n (x.q k)).symm))
    (fun x n ↦ Prod.ext (funext fun k ↦ by change (n : ℝ) * x.p k = n • x.p k; rw [zsmul_eq_mul])
      (funext fun k ↦ by change (n : ℝ) * x.q k = n • x.q k; rw [zsmul_eq_mul]))

instance : Module ℝ (WeightedPair r) :=
  Function.Injective.module ℝ
    { toFun := fun x : WeightedPair r ↦ (x.p, x.q), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

noncomputable instance : Norm (WeightedPair r) where norm x := weightedPairNorm r.1 (x.p, x.q)

/-- Norm formula on `WeightedPair r`. -/
theorem norm_def (x : WeightedPair r) : ‖x‖ = weightedPairNorm r.1 (x.p, x.q) := by rfl

/-- Core normed-space axioms for `WeightedPair r`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedPair r) where
  norm_nonneg x := weightedPairNorm_nonneg r.1 (x.p, x.q)
  norm_eq_zero_iff x := by
    rw [norm_def, weightedPairNorm_def]
    refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
    have hp0 : weightedSeqNorm r.1 x.p = 0 :=
      le_antisymm (le_trans (le_max_left _ _) h0.le) (weightedSeqNorm_nonneg _ _)
    have hq0 : weightedSeqNorm r.1 x.q = 0 :=
      le_antisymm (le_trans (le_max_right _ _) h0.le) (weightedSeqNorm_nonneg _ _)
    exact WeightedPair.ext ((weightedSeqNorm_eq_zero_iff r.2 x.hp).mp hp0)
      ((weightedSeqNorm_eq_zero_iff r.2 x.hq).mp hq0)
  norm_smul c x := by
    rw [norm_def, norm_def, weightedPairNorm_def, weightedPairNorm_def]
    simp only [smul_p, smul_q, weightedSeqNorm_smul, Real.norm_eq_abs,
      mul_max_of_nonneg _ _ (abs_nonneg c)]
  norm_triangle x y := by
    rw [norm_def, norm_def, norm_def, weightedPairNorm_def, weightedPairNorm_def,
      weightedPairNorm_def]
    simp only [add_p, add_q]
    exact max_le
      ((weightedSeqNorm_add_le x.hp y.hp).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((weightedSeqNorm_add_le x.hq y.hq).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

noncomputable instance : NormedAddCommGroup (WeightedPair r) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance : NormedSpace ℝ (WeightedPair r) :=
  NormedSpace.ofCore normedSpaceCore

end WeightedPair

/-! ### Section 3: One-step estimate (Proposition 3.2) -/

/-- Power-series expansion of $I_0(2\sqrt{\alpha}\,\Delta)$ for $\alpha \ge 0$. -/
theorem hasSum_besselI_zero_two_sqrt {α : ℝ} (hα : 0 ≤ α) (Δ : ℝ) :
    HasSum (fun k : ℕ ↦ (α * Δ ^ 2) ^ k / ((k ! : ℝ) ^ 2))
      (Real.besselI 0 (2 * Real.sqrt α * Δ)) := by
  have h := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt α * Δ)
  rw [Nat.cast_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show 2 * Real.sqrt α * Δ / 2 = Real.sqrt α * Δ by ring, Nat.add_zero, Nat.add_zero,
    pow_mul, mul_pow (Real.sqrt α) Δ 2, Real.sq_sqrt hα]
  ring

section OneStep

variable {C K Δ Δab Δcd : ℝ} {γ : ℕ}

private lemma weightedSeqTerm_goursatTopCoeff_le (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ) {p q : ℕ → ℝ}
    (hp : IsWeightedBounded ((γ : ℝ) * K * Δ) p)
    (hq : IsWeightedBounded ((γ : ℝ) * K * Δ) q) (n : ℕ) :
    weightedSeqTerm (((γ + 1 : ℕ) : ℝ) * K * Δ) (goursatTopCoeff C Δcd p q) n ≤
      weightedPairNorm ((γ : ℝ) * K * Δ) (p, q) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) := by
  set r₁ : ℝ := (γ : ℝ) * K * Δ
  set r₂ : ℝ := ((γ + 1 : ℕ) : ℝ) * K * Δ
  set M : ℝ := weightedPairNorm r₁ (p, q)
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hM0 : 0 ≤ M := weightedPairNorm_nonneg r₁ (p, q)
  have hMp : weightedSeqNorm r₁ p ≤ M := le_max_left _ _
  have hMq : weightedSeqNorm r₁ q ≤ M := le_max_right _ _
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hS1 : |((n ! : ℝ) ^ 2) * ∑ k ∈ Finset.range (n + 1),
      p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))| ≤ M * r₂ ^ n := by
    rw [Finset.mul_sum]
    calc |∑ k ∈ Finset.range (n + 1), ((n ! : ℝ) ^ 2) *
            (p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ))))|
        ≤ ∑ k ∈ Finset.range (n + 1), |((n ! : ℝ) ^ 2) *
            (p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            M * (K * Δ) ^ n * ((γ : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpk : |p k| * ((k ! : ℝ) ^ 2) ≤ M * r₁ ^ k :=
            ((le_div_iff₀ (by positivity)).mp (abs_le_weightedSeqNorm hr₁ hp k)).trans
              (mul_le_mul_of_nonneg_right hMp (pow_nonneg hr₁.le k))
          have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
          have hfac_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hfac_nk : ((n - k)! : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
          have hrew : |((n ! : ℝ) ^ 2) *
              (p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ))))| =
              (n.choose k : ℝ) * (|p k| * ((k ! : ℝ) ^ 2)) * (|C| * Δcd) ^ (n - k) := by
            simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hΔcd0]
            field_simp [hfac_n, hfac_k, hfac_nk]
            rw [← hchoose]; ring
          rw [hrew]
          have hCΔ : (|C| * Δcd) ^ (n - k) ≤ (K * Δ) ^ (n - k) := by gcongr
          calc (n.choose k : ℝ) * (|p k| * ((k ! : ℝ) ^ 2)) * (|C| * Δcd) ^ (n - k)
              ≤ (n.choose k : ℝ) * (M * r₁ ^ k) * (K * Δ) ^ (n - k) := by
                have : 0 ≤ (|C| * Δcd) ^ (n - k) := by positivity
                have : 0 ≤ M * r₁ ^ k := by positivity
                gcongr
            _ = M * ((K * Δ) ^ k * (K * Δ) ^ (n - k)) *
                ((γ : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) := by
                simp only [r₁, mul_assoc, mul_pow, one_pow, mul_one]; ring
            _ = M * (K * Δ) ^ n * ((γ : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) := by
                rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = M * (K * Δ) ^ n * ((γ : ℝ) + 1) ^ n := by rw [← Finset.mul_sum, add_pow]
      _ = M * r₂ ^ n := by
          simp only [r₂, Nat.cast_add, Nat.cast_one]
          rw [mul_assoc M, ← mul_pow, show K * Δ * ((γ : ℝ) + 1) = ((γ : ℝ) + 1) * K * Δ by ring]
  have hshift_bessel : HasSum (fun k : ℕ ↦
      (((γ : ℝ) * K * Δ ^ 2) ^ (k + 1) / (((k + 1)! : ℝ) ^ 2)))
      (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr
        (hasSum_besselI_zero_two_sqrt (α := (γ : ℝ) * K) (by positivity) Δ)
  have hS2 : |((n ! : ℝ) ^ 2) * ∑' k : ℕ,
      q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))| ≤
      M * (K * Δ) ^ n * (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1) := by
    rw [← tsum_mul_left]
    have hterm_le : ∀ k : ℕ,
        |((n ! : ℝ) ^ 2) * (q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ))))| ≤
        M * (K * Δ) ^ n * ((((γ : ℝ) * K * Δ ^ 2) ^ (k + 1)) / (((k + 1)! : ℝ) ^ 2)) := by
      intro k
      have hqk : |q (k + 1)| * (((k + 1)! : ℝ) ^ 2) ≤ M * r₁ ^ (k + 1) :=
        ((le_div_iff₀ (by positivity)).mp (abs_le_weightedSeqNorm hr₁ hq (k + 1))).trans
          (mul_le_mul_of_nonneg_right hMq (pow_nonneg hr₁.le (k + 1)))
      have hfac_le : (n ! : ℝ) * ((k + 1)! : ℝ) ≤ ((n + (k + 1))! : ℝ) := by
        exact_mod_cast factorial_mul_factorial_le_add n (k + 1)
      have hfac_k : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hfac_nk : ((n + (k + 1))! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + (k + 1)))
      have hdiv : (n ! : ℝ) / ((n + (k + 1))! : ℝ) ≤ 1 / ((k + 1)! : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [pow_add Δcd n (k + 1)]
      simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hΔcd0]
      calc ((n ! : ℝ) ^ 2) *
            (|q (k + 1)| * (|C| ^ n * (Δcd ^ n * Δcd ^ (k + 1)) * ((k + 1)! : ℝ) /
              (((n + (k + 1))! : ℝ) * (n ! : ℝ))))
          = (|C| ^ n * Δcd ^ n) * (|q (k + 1)| * ((k + 1)! : ℝ) ^ 2) * Δcd ^ (k + 1) *
            ((n ! : ℝ) / ((n + (k + 1))! : ℝ)) / ((k + 1)! : ℝ) := by
            field_simp [hfac_n, hfac_k, hfac_nk]
        _ ≤ (K ^ n * Δ ^ n) * (M * r₁ ^ (k + 1)) * Δ ^ (k + 1) *
            (1 / ((k + 1)! : ℝ)) / ((k + 1)! : ℝ) := by gcongr
        _ = M * (K * Δ) ^ n * ((((γ : ℝ) * K * Δ ^ 2) ^ (k + 1)) / (((k + 1)! : ℝ) ^ 2)) := by
            simp only [r₁, mul_pow, sq Δ]; field_simp [hfac_k]
    have hnorm_sum : Summable (fun k : ℕ ↦
        ‖((n ! : ℝ) ^ 2) * (q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ))))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm_le k)
        (hshift_bessel.summable.mul_left (M * (K * Δ) ^ n))
    have habs_sum : Summable (fun k : ℕ ↦
        |((n ! : ℝ) ^ 2) * (q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ))))|) := by
      simpa only [Real.norm_eq_abs] using hnorm_sum
    calc |∑' k : ℕ, ((n ! : ℝ) ^ 2) * (q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ))))|
        ≤ ∑' k : ℕ, |((n ! : ℝ) ^ 2) * (q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ))))| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, M * (K * Δ) ^ n *
            ((((γ : ℝ) * K * Δ ^ 2) ^ (k + 1)) / (((k + 1)! : ℝ) ^ 2)) :=
          habs_sum.tsum_le_tsum hterm_le (hshift_bessel.summable.mul_left _)
      _ = M * (K * Δ) ^ n * (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1) := by
          rw [tsum_mul_left, hshift_bessel.tsum_eq]
  rw [weightedSeqTerm_def, abs_div, abs_of_pos (pow_pos hr₂ n), goursatTopCoeff_def, mul_add]
  have hge1 : (1 : ℝ) ≤ ((γ + 1 : ℕ) : ℝ) ^ n :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ γ + 1 by omega))
  have hsub0 : 0 ≤ Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1 :=
    sub_nonneg.mpr (Real.one_le_besselI_zero_left _)
  have hKD_le : (K * Δ) ^ n ≤ r₂ ^ n := by
    have hr2 : r₂ ^ n = ((γ + 1 : ℕ) : ℝ) ^ n * (K * Δ) ^ n := by
      simp only [r₂, mul_assoc, mul_pow]
    rw [hr2]
    nlinarith [hge1, pow_nonneg (mul_nonneg hK.le hΔ.le) n]
  calc |((n ! : ℝ) ^ 2) * _ + ((n ! : ℝ) ^ 2) * _| / r₂ ^ n
      ≤ (M * r₂ ^ n + M * (K * Δ) ^ n *
          (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1)) / r₂ ^ n := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hS1 hS2)
    _ ≤ (M * r₂ ^ n + M * r₂ ^ n *
          (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) - 1)) / r₂ ^ n := by gcongr
    _ = M * Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) := by
        have hr₂ne : r₂ ^ n ≠ 0 := (pow_pos hr₂ n).ne'
        field_simp [hr₂ne]; ring

/-- Weighted boundedness of the propagated top coefficients at scale $(\gamma + 1) K \Delta$. -/
theorem isWeightedBounded_goursatTopCoeff (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ) {p q : ℕ → ℝ}
    (hp : IsWeightedBounded ((γ : ℝ) * K * Δ) p) (hq : IsWeightedBounded ((γ : ℝ) * K * Δ) q) :
    IsWeightedBounded (((γ + 1 : ℕ) : ℝ) * K * Δ) (goursatTopCoeff C Δcd p q) :=
  (weightedSeqNorm_le_iff.mpr
    (weightedSeqTerm_goursatTopCoeff_le hK hΔ hγ hC hΔcd0 hΔcd hp hq)).1

/-- One-step weighted sequence norm estimate for `goursatTopCoeff`. -/
theorem weightedSeqNorm_goursatTopCoeff_le (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ) {p q : ℕ → ℝ}
    (hp : IsWeightedBounded ((γ : ℝ) * K * Δ) p) (hq : IsWeightedBounded ((γ : ℝ) * K * Δ) q) :
    weightedSeqNorm (((γ + 1 : ℕ) : ℝ) * K * Δ) (goursatTopCoeff C Δcd p q) ≤
      weightedPairNorm ((γ : ℝ) * K * Δ) (p, q) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) :=
  (weightedSeqNorm_le_iff.mpr
    (weightedSeqTerm_goursatTopCoeff_le hK hΔ hγ hC hΔcd0 hΔcd hp hq)).2

/-- The Goursat propagator as a bounded linear operator between `WeightedPair` spaces for general
bounds $|C| \le K$ and $0 \le \Delta_{a,b}, \Delta_{c,d} \le \Delta$. -/
noncomputable def goursatPropagatorCLMOfBound (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔab0 : 0 ≤ Δab) (hΔab : Δab ≤ Δ) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ) :
    WeightedPair ⟨(γ : ℝ) * K * Δ, by positivity⟩ →L[ℝ]
      WeightedPair ⟨((γ + 1 : ℕ) : ℝ) * K * Δ, by positivity⟩ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨goursatTopCoeff C Δcd x.p x.q, goursatTopCoeff C Δab x.q x.p,
          isWeightedBounded_goursatTopCoeff hK hΔ hγ hC hΔcd0 hΔcd x.hp x.hq,
          isWeightedBounded_goursatTopCoeff hK hΔ hγ hC hΔab0 hΔab x.hq x.hp⟩
      map_add' := fun x y ↦ by
        have hr₁ : 0 < (γ : ℝ) * K * Δ := by positivity
        ext n
        · simp only [WeightedPair.add_p, WeightedPair.add_q, Pi.add_apply]
          exact goursatTopCoeff_add
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ x.hq Δcd) n)
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ y.hq Δcd) n)
        · simp only [WeightedPair.add_p, WeightedPair.add_q, Pi.add_apply]
          exact goursatTopCoeff_add
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ x.hp Δab) n)
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ y.hp Δab) n)
      map_smul' := fun c x ↦ by
        ext n
        · simp only [RingHom.id_apply, WeightedPair.smul_p, WeightedPair.smul_q, Pi.smul_apply,
            smul_eq_mul]
          exact goursatTopCoeff_smul C Δcd c x.p x.q n
        · simp only [RingHom.id_apply, WeightedPair.smul_p, WeightedPair.smul_q, Pi.smul_apply,
            smul_eq_mul]
          exact goursatTopCoeff_smul C Δab c x.q x.p n }
    (Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ))
    fun x ↦ by
      rw [WeightedPair.norm_def, WeightedPair.norm_def, weightedPairNorm_def,
        mul_comm (Real.besselI 0 _)]
      refine max_le ?_ ?_
      · exact weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ hC hΔcd0 hΔcd x.hp x.hq
      · simpa [weightedPairNorm_def, max_comm] using
          weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ hC hΔab0 hΔab x.hq x.hp

/-- First component of `goursatPropagatorCLMOfBound`. -/
@[simp] theorem goursatPropagatorCLMOfBound_apply_p (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔab0 : 0 ≤ Δab) (hΔab : Δab ≤ Δ) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ)
    (x : WeightedPair ⟨(γ : ℝ) * K * Δ, by positivity⟩) :
    (goursatPropagatorCLMOfBound hK hΔ hγ hC hΔab0 hΔab hΔcd0 hΔcd x).p =
      goursatTopCoeff C Δcd x.p x.q := by
  rw [goursatPropagatorCLMOfBound]; rfl

/-- Second component of `goursatPropagatorCLMOfBound`. -/
@[simp] theorem goursatPropagatorCLMOfBound_apply_q (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔab0 : 0 ≤ Δab) (hΔab : Δab ≤ Δ) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ)
    (x : WeightedPair ⟨(γ : ℝ) * K * Δ, by positivity⟩) :
    (goursatPropagatorCLMOfBound hK hΔ hγ hC hΔab0 hΔab hΔcd0 hΔcd x).q =
      goursatTopCoeff C Δab x.q x.p := by
  rw [goursatPropagatorCLMOfBound]; rfl

/-- Operator-norm bound for `goursatPropagatorCLMOfBound`. -/
theorem opNorm_goursatPropagatorCLMOfBound_le (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ)
    (hC : |C| ≤ K) (hΔab0 : 0 ≤ Δab) (hΔab : Δab ≤ Δ) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ) :
    ‖goursatPropagatorCLMOfBound hK hΔ hγ hC hΔab0 hΔab hΔcd0 hΔcd‖ ≤
      Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) :=
  LinearMap.mkContinuous_norm_le _ (Real.besselI_zero_left_pos _).le _

/-- Proposition 3.2: the one-step Goursat propagator $\Lambda_{C;\,[a,b]\times[c,d]}$ as a
continuous linear map between weighted sequence spaces at levels $\gamma$ and $\gamma + 1$. -/
noncomputable def goursatPropagatorCLM {a b c d : ℝ}
    (hC : C ≠ 0) (hab : a ≤ b) (hcd : c ≤ d) (hΔ : 0 < max (b - a) (d - c)) (hγ : 1 ≤ γ) :
    WeightedPair ⟨(γ : ℝ) * |C| * max (b - a) (d - c),
        mul_pos (mul_pos (by positivity) (abs_pos.mpr hC)) hΔ⟩ →L[ℝ]
      WeightedPair ⟨((γ + 1 : ℕ) : ℝ) * |C| * max (b - a) (d - c),
        mul_pos (mul_pos (by positivity) (abs_pos.mpr hC)) hΔ⟩ :=
  goursatPropagatorCLMOfBound (abs_pos.mpr hC) hΔ hγ le_rfl (sub_nonneg.mpr hab)
    (le_max_left _ _) (sub_nonneg.mpr hcd) (le_max_right _ _)

/-- Proposition 3.2 (operator-norm estimate):
$\|\Lambda_{C;\,[a,b]\times[c,d]}\|_{\mathrm{op}} \le I_0(2\sqrt{\gamma |C|}\Delta)$. -/
theorem opNorm_goursatPropagatorCLM_le {a b c d : ℝ}
    (hC : C ≠ 0) (hab : a ≤ b) (hcd : c ≤ d) (hΔ : 0 < max (b - a) (d - c)) (hγ : 1 ≤ γ) :
    ‖goursatPropagatorCLM hC hab hcd hΔ hγ‖ ≤
      Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * |C|) * max (b - a) (d - c)) :=
  opNorm_goursatPropagatorCLMOfBound_le (abs_pos.mpr hC) hΔ hγ le_rfl (sub_nonneg.mpr hab)
    (le_max_left _ _) (sub_nonneg.mpr hcd) (le_max_right _ _)

end OneStep

/-! ### Section 4: Constant-one boundary sequence and modified Bessel expansion -/

/-- Constant-one boundary coefficient sequence $(1, 0, 0, \dots)$. -/
def unitSeq (n : ℕ) : ℝ := if n = 0 then 1 else 0

/-- Definitional unfolding of `unitSeq`. -/
theorem unitSeq_def (n : ℕ) : unitSeq n = if n = 0 then 1 else 0 := by rw [unitSeq]

/-- Zeroth entry of `unitSeq`. -/
@[simp] theorem unitSeq_zero : unitSeq 0 = 1 := by simp [unitSeq_def]

/-- Positive-index entries of `unitSeq` vanish. -/
@[simp] theorem unitSeq_succ (n : ℕ) : unitSeq (n + 1) = 0 := by simp [unitSeq_def]

/-- `unitSeq` is weighted-bounded for every scale `r`. -/
theorem isWeightedBounded_unitSeq (r : ℝ) : IsWeightedBounded r unitSeq :=
  ((weightedSeqNorm_le_iff (M := 1)).mpr fun n ↦ by cases n <;> simp [weightedSeqTerm_def]).1

/-- The weighted norm of `unitSeq` equals $1$ for every scale `r`. -/
@[simp] theorem weightedSeqNorm_unitSeq (r : ℝ) : weightedSeqNorm r unitSeq = 1 := by
  refine le_antisymm
    ((weightedSeqNorm_le_iff (M := 1)).mpr fun n ↦ by cases n <;> simp [weightedSeqTerm_def]).2 ?_
  simpa [weightedSeqTerm_def] using
    weightedSeqTerm_le_weightedSeqNorm (isWeightedBounded_unitSeq r) 0

/-- Power series of `unitSeq` sums to $1$ everywhere. -/
theorem hasSum_unitSeq_pow (x : ℝ) : HasSum (fun n : ℕ ↦ unitSeq n * x ^ n) 1 :=
  (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp

/-- Explicit propagated coefficients when both inputs are `unitSeq`. -/
theorem goursatTopCoeff_unitSeq (C Δcd : ℝ) (n : ℕ) :
    goursatTopCoeff C Δcd unitSeq unitSeq n = (C * Δcd) ^ n / ((n ! : ℝ) ^ 2) := by
  rw [goursatTopCoeff_def]
  have hts : (∑' k : ℕ,
      unitSeq (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
        (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) = 0 := by simp
  rw [hts, add_zero, Finset.sum_eq_single 0]
  · simp [sq]
  · intro k _ hk0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; simp
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

end Papers.arxiv_2502_08470
