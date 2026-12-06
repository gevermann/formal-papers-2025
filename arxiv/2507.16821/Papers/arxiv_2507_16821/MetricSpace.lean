module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Imbalance Prime
   Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction", arXiv:2507.16821
   (v1), https://arxiv.org/abs/2507.16821v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import PaperLib.Geometry.MetricMagnitude.HeineBorel
public import Papers.arxiv_2507_16821.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Metric Space Structure of the Imbalance Function (`arXiv:2507.16821v1`)

Proof of Theorem 1 and Example 1 from Section 2 of Bilokon (2025): the hyperbolic pullback
identity $\delta(x, y) = \tanh(|\ln x - \ln y| / 2)$ on $(0, \infty)$, the induced `MetricSpace`
structure on $\mathbb{R}_{>0}$ and on $\mathbb{P}$ (`Nat.Primes`), and the non-closure of
$\mathbb{P}^2$ under scalar multiplication.

## Main declarations

- `Papers.arxiv_2507_16821.tanhHalfDist`: the hyperbolic distance
  $\tilde{\delta}(u, v) = \tanh(|u - v| / 2)$ on $\mathbb{R}$.
- `Papers.arxiv_2507_16821.tanhHalfMetricSpace`: `MetricSpace ℝ` induced by `tanhHalfDist`.
- `Papers.arxiv_2507_16821.imbalanceReal_eq_tanh_half_abs_log`: identity
  $\delta(x, y) = \tanh(|\ln x - \ln y| / 2)$ for $x, y > 0$.
- `Papers.arxiv_2507_16821.imbalancePosRealMetricSpace`: `MetricSpace (Set.Ioi (0 : ℝ))` with
  distance $\delta(x, y) = |x - y| / (x + y)$.
- `Papers.arxiv_2507_16821.imbalancePrimesMetricSpace`: `MetricSpace Nat.Primes` with distance
  $\delta_{\mathbb{P}}(p, q) = |p - q| / (p + q)$.
- `Papers.arxiv_2507_16821.example_prime_pair_not_closed`: Example 1 showing
  $5 \cdot (11, 5) = (55, 25) \notin \mathbb{P}^2$.
- `Papers.arxiv_2507_16821.imbalancePrimesProdMetricSpace`: product metric on
  $\mathbb{P} \times \mathbb{P}$.

## Source correspondence

- Theorem 1 (`main.tex:58-75`): `tanhHalfMetricSpace`, `imbalanceReal_eq_tanh_half_abs_log`,
  `imbalancePosRealMetricSpace`, `imbalancePrimesMetricSpace`.
- Example 1 (`main.tex:79-81`): `example_prime_pair_not_closed`.
- Product metric on $\mathbb{P}^2$ (repairing `main.tex:85-91`): `imbalancePrimesProdMetricSpace`.

## Formalization Notes

In `main.tex:85-91`, it is claimed that $\|(x, y)\| = |x - y| / (x + y)$ is a norm on
$\mathbb{R}^2$ and that $d(x, y) = \|y - x\|$ defines a metric on $\mathbb{P}^2$. Both claims fail
(see `Papers/arxiv_2507_16821/Errata.lean` and `README.md#formalization-notes`);
`imbalancePrimesProdMetricSpace` instead equips $\mathbb{P}^2 = \mathbb{P} \times \mathbb{P}$
with the genuine product metric induced by `imbalancePrimesMetricSpace`.
-/

namespace Papers.arxiv_2507_16821

public section

/-! ### Hyperbolic metric $\tilde{\delta}(u, v) = \tanh(|u - v| / 2)$ on $\mathbb{R}$ -/

/-- The bounded hyperbolic distance $\tilde{\delta}(u, v) = \tanh(|u - v| / 2)$ on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def tanhHalfDist (u v : ℝ) : ℝ :=
  Real.tanh (|u - v| / 2)

theorem tanhHalfDist_def (u v : ℝ) :
    tanhHalfDist u v = Real.tanh (|u - v| / 2) := by
  simp [tanhHalfDist]

@[simp]
theorem tanhHalfDist_self (u : ℝ) : tanhHalfDist u u = 0 := by
  simp [tanhHalfDist]

theorem tanhHalfDist_comm (u v : ℝ) : tanhHalfDist u v = tanhHalfDist v u := by
  simp [tanhHalfDist, abs_sub_comm]

theorem tanhHalfDist_nonneg (u v : ℝ) : 0 ≤ tanhHalfDist u v := by
  rw [tanhHalfDist_def]
  exact Real.tanh_nonneg (by positivity)

theorem tanhHalfDist_eq_zero_iff (u v : ℝ) : tanhHalfDist u v = 0 ↔ u = v := by
  rw [tanhHalfDist_def]
  constructor
  · intro h
    have h0 : Real.tanh (|u - v| / 2) = Real.tanh 0 := by simpa using h
    have habs : |u - v| / 2 = 0 := Real.tanh_injective h0
    have habs' : |u - v| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs')
  · rintro rfl
    simp

theorem tanhHalfDist_triangle (u v w : ℝ) :
    tanhHalfDist u w ≤ tanhHalfDist u v + tanhHalfDist v w := by
  rw [tanhHalfDist_def, tanhHalfDist_def, tanhHalfDist_def]
  have h1 : |u - w| / 2 ≤ |u - v| / 2 + |v - w| / 2 := by
    have := abs_sub_le u v w
    linarith
  have hmono : Real.tanh (|u - w| / 2) ≤ Real.tanh (|u - v| / 2 + |v - w| / 2) :=
    Real.tanh_strictMono.monotone h1
  have hsub : Real.tanh (|u - v| / 2 + |v - w| / 2) ≤
      Real.tanh (|u - v| / 2) + Real.tanh (|v - w| / 2) :=
    Real.tanh_add_le (by positivity) (by positivity)
  exact hmono.trans hsub

/-- `MetricSpace ℝ` equipped with the hyperbolic distance
$\tilde{\delta}(u, v) = \tanh(|u - v| / 2)$ (inducing the standard Euclidean topology on
$\mathbb{R}$). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def tanhHalfMetricSpace : MetricSpace ℝ :=
  MetricSpace.ofDistTopology tanhHalfDist tanhHalfDist_self tanhHalfDist_comm
    tanhHalfDist_triangle
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      refine ⟨fun hs x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := hs x hx
        have hpos : 0 < Real.tanh (ε / 2) := by
          have := Real.tanh_lt_tanh_iff.mpr (half_pos hε)
          simpa using this
        refine ⟨Real.tanh (ε / 2), hpos, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        change tanhHalfDist x y < Real.tanh (ε / 2) at hy
        rw [tanhHalfDist_def, Real.tanh_lt_tanh_iff, abs_sub_comm] at hy
        linarith
      · obtain ⟨r, hr, hball⟩ := h x hx
        let ε := min r (1 / 2 : ℝ)
        have hε_pos : 0 < ε := lt_min hr (by norm_num)
        refine ⟨ε, hε_pos, fun y hy ↦ hball y (by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
          have hle1 : tanhHalfDist x y ≤ |x - y| / 2 := by
            rw [tanhHalfDist_def]
            exact Real.tanh_le_self (by positivity)
          have hle2 : ε ≤ r := min_le_left _ _
          linarith)⟩)
    (fun x y ↦ (tanhHalfDist_eq_zero_iff x y).mp)

theorem tanhHalfMetricSpace_dist (u v : ℝ) :
    @dist ℝ tanhHalfMetricSpace.toDist u v = tanhHalfDist u v :=
  rfl

/-! ### Pullback identity $\delta(x, y) = \tanh(|\ln x - \ln y| / 2)$ and Theorem 1 -/

/-- Hyperbolic pullback identity: for all $x, y > 0$,
$\delta(x, y) = |x - y| / (x + y) = \tanh(|\ln x - \ln y| / 2)$. -/
theorem imbalanceReal_eq_tanh_half_abs_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    imbalanceReal x y = Real.tanh (|Real.log x - Real.log y| / 2) := by
  have hlog : Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx.ne' hy.ne').symm
  rw [hlog, Real.tanh_eq]
  rcases le_total y x with hyx | hxy
  · have hratio : 1 ≤ x / y := (one_le_div hy).mpr hyx
    have hlog_nonneg : 0 ≤ Real.log (x / y) := Real.log_nonneg hratio
    rw [abs_of_nonneg hlog_nonneg, imbalanceReal_of_le hyx]
    have hhalf : Real.log (x / y) / 2 = Real.log (Real.sqrt (x / y)) :=
      (Real.log_sqrt (div_nonneg hx.le hy.le)).symm
    have hpos_sqrt : 0 < Real.sqrt (x / y) := Real.sqrt_pos.mpr (div_pos hx hy)
    rw [hhalf, Real.exp_neg, Real.exp_log hpos_sqrt]
    have hsq : Real.sqrt (x / y) ^ 2 = x / y := Real.sq_sqrt (div_nonneg hx.le hy.le)
    have hy_ne : y ≠ 0 := hy.ne'
    have hxy_ne : x + y ≠ 0 := by linarith
    have hs_ne : Real.sqrt (x / y) ≠ 0 := hpos_sqrt.ne'
    have hden : Real.sqrt (x / y) + (Real.sqrt (x / y))⁻¹ ≠ 0 := by positivity
    calc
      (x - y) / (x + y) = (x / y - 1) / (x / y + 1) := by field_simp
      _ = (Real.sqrt (x / y) ^ 2 - 1) / (Real.sqrt (x / y) ^ 2 + 1) := by rw [hsq]
      _ = (Real.sqrt (x / y) - (Real.sqrt (x / y))⁻¹) /
            (Real.sqrt (x / y) + (Real.sqrt (x / y))⁻¹) := by field_simp
  · have hratio : x / y ≤ 1 := (div_le_one hy).mpr hxy
    have hlog_nonpos : Real.log (x / y) ≤ 0 := Real.log_nonpos (div_nonneg hx.le hy.le) hratio
    rw [abs_of_nonpos hlog_nonpos, imbalanceReal_comm, imbalanceReal_of_le hxy]
    have hneg_log : -Real.log (x / y) = Real.log (y / x) := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']
      ring
    rw [hneg_log]
    have hhalf : Real.log (y / x) / 2 = Real.log (Real.sqrt (y / x)) :=
      (Real.log_sqrt (div_nonneg hy.le hx.le)).symm
    have hpos_sqrt : 0 < Real.sqrt (y / x) := Real.sqrt_pos.mpr (div_pos hy hx)
    rw [hhalf, Real.exp_neg, Real.exp_log hpos_sqrt]
    have hsq : Real.sqrt (y / x) ^ 2 = y / x := Real.sq_sqrt (div_nonneg hy.le hx.le)
    have hx_ne : x ≠ 0 := hx.ne'
    have hyx_ne : y + x ≠ 0 := by linarith
    have hs_ne : Real.sqrt (y / x) ≠ 0 := hpos_sqrt.ne'
    have hden : Real.sqrt (y / x) + (Real.sqrt (y / x))⁻¹ ≠ 0 := by positivity
    calc
      (y - x) / (y + x) = (y / x - 1) / (y / x + 1) := by field_simp
      _ = (Real.sqrt (y / x) ^ 2 - 1) / (Real.sqrt (y / x) ^ 2 + 1) := by rw [hsq]
      _ = (Real.sqrt (y / x) - (Real.sqrt (y / x))⁻¹) /
            (Real.sqrt (y / x) + (Real.sqrt (y / x))⁻¹) := by field_simp

/-- `MetricSpace (Set.Ioi (0 : ℝ))` equipped with the imbalance metric
$\delta(x, y) = |x - y| / (x + y)$ (Theorem 1 on $(0, \infty)$). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def imbalancePosRealMetricSpace : MetricSpace (Set.Ioi (0 : ℝ)) :=
  @MetricSpace.induced (Set.Ioi (0 : ℝ)) ℝ (fun x ↦ Real.log x.1)
    (fun x y hxy ↦ Subtype.ext (Real.log_injOn_pos x.2 y.2 hxy))
    tanhHalfMetricSpace

theorem imbalancePosRealMetricSpace_dist (x y : Set.Ioi (0 : ℝ)) :
    @dist (Set.Ioi (0 : ℝ)) imbalancePosRealMetricSpace.toDist x y =
      imbalanceReal x.1 y.1 := by
  change tanhHalfDist (Real.log x.1) (Real.log y.1) = imbalanceReal x.1 y.1
  rw [tanhHalfDist_def, imbalanceReal_eq_tanh_half_abs_log x.2 y.2]

/-- `MetricSpace Nat.Primes` equipped with the imbalance metric
$\delta_{\mathbb{P}}(p, q) = |p - q| / (p + q)$ (Theorem 1 on $\mathbb{P}$). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def imbalancePrimesMetricSpace : MetricSpace Nat.Primes :=
  @MetricSpace.induced Nat.Primes (Set.Ioi (0 : ℝ))
    (fun p ↦ ⟨(p.1 : ℝ), Nat.cast_pos.mpr p.2.pos⟩)
    (fun p q hpq ↦ by
      have hcast : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Subtype.val hpq
      exact Subtype.ext (Nat.cast_injective hcast))
    imbalancePosRealMetricSpace

theorem imbalancePrimesMetricSpace_dist (p q : Nat.Primes) :
    @dist Nat.Primes imbalancePrimesMetricSpace.toDist p q =
      (imbalancePrime p q : ℝ) := by
  change tanhHalfDist (Real.log (p.1 : ℝ)) (Real.log (q.1 : ℝ)) = (imbalancePrime p q : ℝ)
  rw [tanhHalfDist_def,
    ← imbalanceReal_eq_tanh_half_abs_log (Nat.cast_pos.mpr p.2.pos) (Nat.cast_pos.mpr q.2.pos),
    imbalancePrime_def, imbalanceNat_def, imbalanceReal_def]
  simp

/-! ### Example 1 and product metric on $\mathbb{P}^2$ -/

/-- Example 1 (`main.tex:79-81`): multiplying the prime pair $(11, 5)$ by $5$ produces
$(55, 25)$, which is not a pair of primes. -/
theorem example_prime_pair_not_closed :
    Nat.Prime 11 ∧ Nat.Prime 5 ∧ ¬ Nat.Prime (5 * 11) ∧ ¬ Nat.Prime (5 * 5) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Product metric on $\mathbb{P}^2 = \mathbb{P} \times \mathbb{P}$ induced by the imbalance
metric on each factor (`main.tex:89-91`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def imbalancePrimesProdMetricSpace : MetricSpace (Nat.Primes × Nat.Primes) :=
  @Prod.metricSpaceMax Nat.Primes Nat.Primes imbalancePrimesMetricSpace imbalancePrimesMetricSpace

end

end Papers.arxiv_2507_16821
