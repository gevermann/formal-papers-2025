module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Power-Transform Invariance (Appendix A)

Formalizes the power-transform invariance propositions from Appendix A of Galise–Ishii
(`arXiv:2501.08657`): `Proposition \ref{PropS}` for positive supersolutions and
`Proposition \ref{PropS2}` for nonnegative supersolutions.

## Main declarations

* `Papers.«arxiv-2501.08657».powTransformExp`,
  `Papers.«arxiv-2501.08657».powTransformScale`,
  `Papers.«arxiv-2501.08657».powTransform`: power transformation
  $v(x) = \left(\frac{p-1}{q-1}\right)^{1/(q-1)} u(x)^{(p-1)/(q-1)}$.
* `Papers.«arxiv-2501.08657».propS`: preservation of positive viscosity supersolutions under
  `powTransform` for $1 < p < q$ or $q < p < 1$.
* `Papers.«arxiv-2501.08657».propS2`: preservation of nonnegative viscosity supersolutions under
  `powTransform` for $1 < p < q$ or $0 < q < p < 1$.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Appendix A (`Proposition \ref{PropS}` and
`Proposition \ref{PropS2}`).

## Notes

Proposition `propS2` is proved directly via the Young-type inequality `rpow_le_add_mul_of_mem_Ioo`
and splitting the fractional integral at a small radius $r'$, without requiring
`LowerSemicontinuous u` outside $\mathbb{R}^N_+$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Power transformation parameters and elementary inequalities -/

section PowerTransform

/-- Exponent $\beta = \frac{p - 1}{q - 1}$ in the power transformation `powTransform`. -/
def powTransformExp (p q : ℝ) : ℝ :=
  (p - 1) / (q - 1)

theorem powTransformExp_def (p q : ℝ) :
    powTransformExp p q = (p - 1) / (q - 1) := rfl

/-- Scale factor $\alpha = \left(\frac{p - 1}{q - 1}\right)^{\frac{1}{q - 1}}$ in
`powTransform`. -/
def powTransformScale (p q : ℝ) : ℝ :=
  ((p - 1) / (q - 1)) ^ (1 / (q - 1))

theorem powTransformScale_def (p q : ℝ) :
    powTransformScale p q = ((p - 1) / (q - 1)) ^ (1 / (q - 1)) := rfl

/-- Power transformation $v(x) = \alpha\, u(x)^\beta$ mapping $u^p$ supersolutions to $v^q$. -/
def powTransform {N : ℕ} (p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  powTransformScale p q * (u x) ^ (powTransformExp p q)

theorem powTransform_def {N : ℕ} (p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    powTransform p q u x = powTransformScale p q * (u x) ^ (powTransformExp p q) := rfl

@[simp]
theorem powTransform_apply {N : ℕ} (p q : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    powTransform p q u x = powTransformScale p q * (u x) ^ (powTransformExp p q) := rfl

theorem powTransformExp_mem_Ioo {p q : ℝ} (h : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1)) :
    powTransformExp p q ∈ Set.Ioo 0 1 := by
  rw [powTransformExp_def, Set.mem_Ioo]
  rcases h with ⟨hp, hpq⟩ | ⟨hqp, hp⟩
  · have hq : 0 < q - 1 := by linarith
    refine ⟨div_pos (by linarith) hq, ?_⟩
    rw [div_lt_one hq]
    linarith
  · have hq : q - 1 < 0 := by linarith
    have hneg : 0 < (1 - p) / (1 - q) := div_pos (by linarith) (by linarith)
    have heq : (p - 1) / (q - 1) = (1 - p) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring
    rw [heq]
    refine ⟨hneg, ?_⟩
    rw [div_lt_one (by linarith)]
    linarith

theorem powTransformScale_pos {p q : ℝ} (h : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1)) :
    0 < powTransformScale p q := by
  rw [powTransformScale_def]
  exact Real.rpow_pos_of_pos (powTransformExp_mem_Ioo h).1 _

theorem powTransform_exp_rel {p q : ℝ} (hq : q ≠ 1) :
    powTransformExp p q - 1 + p = powTransformExp p q * q := by
  rw [powTransformExp_def]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp [hq1]
  ring

theorem powTransform_scale_rel {p q : ℝ} (h : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1)) :
    powTransformScale p q * powTransformExp p q = (powTransformScale p q) ^ q := by
  have hβ := (powTransformExp_mem_Ioo h).1
  have hq1 : q - 1 ≠ 0 := by
    rcases h with ⟨hp, hpq⟩ | ⟨hqp, hp⟩ <;> linarith
  rw [powTransformScale_def, ← powTransformExp_def]
  set β := powTransformExp p q
  calc β ^ (1 / (q - 1)) * β
      = β ^ (1 / (q - 1)) * β ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = β ^ (1 / (q - 1) + 1) := (Real.rpow_add hβ _ _).symm
    _ = β ^ ((1 / (q - 1)) * q) := by
        congr 1
        field_simp [hq1]
        ring
    _ = (β ^ (1 / (q - 1))) ^ q := Real.rpow_mul hβ.le _ q

/-- Elementary convexity inequality `\eqref{109eq8}`: for $a > 0$, $b \ge 0$, $\beta \in (0, 1)$,
$b - a \le \beta a^{(\beta - 1)/\beta} (b^{1/\beta} - a^{1/\beta})$. -/
theorem rpow_sub_le_mul_inv_rpow {a b β : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    b - a ≤ β * a ^ ((β - 1) / β) * (b ^ (1 / β) - a ^ (1 / β)) := by
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ₀
  have hexp_pos : 0 < 1 / β - 1 := by
    rw [sub_pos, one_lt_div hβ₀]
    exact hβ₁
  have hcoef : β * a ^ ((β - 1) / β) * ((1 / β) * a ^ (1 / β - 1)) = 1 := by
    have h1 : (β - 1) / β + (1 / β - 1) = 0 := by
      field_simp [hβ₀.ne']
      ring
    calc β * a ^ ((β - 1) / β) * ((1 / β) * a ^ (1 / β - 1))
        = (β * (1 / β)) * (a ^ ((β - 1) / β) * a ^ (1 / β - 1)) := by ring
      _ = 1 * a ^ ((β - 1) / β + (1 / β - 1)) := by
          rw [mul_one_div_cancel hβ₀.ne', ← Real.rpow_add ha]
      _ = 1 := by rw [h1, Real.rpow_zero, one_mul]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [Real.zero_rpow hinv_pos.ne', zero_sub, zero_sub, mul_neg]
    have hpow : a ^ ((β - 1) / β) * a ^ (1 / β) = a := by
      have h1 : (β - 1) / β + 1 / β = 1 := by
        field_simp [hβ₀.ne']
        ring
      rw [← Real.rpow_add ha, h1, Real.rpow_one]
    calc -a ≤ -(β * a) := by nlinarith
      _ = -(β * (a ^ ((β - 1) / β) * a ^ (1 / β))) := by rw [hpow]
      _ = -(β * a ^ ((β - 1) / β) * a ^ (1 / β)) := by ring
  · have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 / β)) ((1 / β) * t ^ (1 / β - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    rcases le_total a b with hab | hba
    · rcases eq_or_lt_of_le hab with rfl | hab'
      · simp
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β))
          (fun x ↦ (1 / β) * x ^ (1 / β - 1)) hab'
          (fun t ht ↦ (Real.continuousAt_rpow_const t _
            (Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))).continuousWithinAt)
          (fun t ht ↦ hderiv t (lt_trans ha ht.1))
        have hslope : (1 / β) * a ^ (1 / β - 1) ≤ (b ^ (1 / β) - a ^ (1 / β)) / (b - a) := by
          rw [← hc_eq]
          refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
          exact Real.rpow_le_rpow ha.le hc_mem.1.le hexp_pos.le
        have hmul : (1 / β) * a ^ (1 / β - 1) * (b - a) ≤ b ^ (1 / β) - a ^ (1 / β) :=
          (le_div_iff₀ (sub_pos.mpr hab')).mp hslope
        have hpos_coef : 0 ≤ β * a ^ ((β - 1) / β) :=
          mul_nonneg hβ₀.le (Real.rpow_nonneg ha.le _)
        calc b - a = β * a ^ ((β - 1) / β) * ((1 / β) * a ^ (1 / β - 1) * (b - a)) := by
              rw [← mul_assoc, hcoef, one_mul]
          _ ≤ β * a ^ ((β - 1) / β) * (b ^ (1 / β) - a ^ (1 / β)) :=
              mul_le_mul_of_nonneg_left hmul hpos_coef
    · rcases eq_or_lt_of_le hba with rfl | hba'
      · simp
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β))
          (fun x ↦ (1 / β) * x ^ (1 / β - 1)) hba'
          (fun t ht ↦ (Real.continuousAt_rpow_const t _
            (Or.inl (ne_of_gt (lt_of_lt_of_le hb_pos ht.1)))).continuousWithinAt)
          (fun t ht ↦ hderiv t (lt_trans hb_pos ht.1))
        have hslope : (a ^ (1 / β) - b ^ (1 / β)) / (a - b) ≤ (1 / β) * a ^ (1 / β - 1) := by
          rw [← hc_eq]
          refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
          exact Real.rpow_le_rpow (lt_trans hb_pos hc_mem.1).le hc_mem.2.le hexp_pos.le
        have hmul : a ^ (1 / β) - b ^ (1 / β) ≤ (1 / β) * a ^ (1 / β - 1) * (a - b) :=
          (div_le_iff₀ (sub_pos.mpr hba')).mp hslope
        have hneg_mul : (1 / β) * a ^ (1 / β - 1) * (b - a) ≤ b ^ (1 / β) - a ^ (1 / β) := by
          linarith
        have hpos_coef : 0 ≤ β * a ^ ((β - 1) / β) :=
          mul_nonneg hβ₀.le (Real.rpow_nonneg ha.le _)
        calc b - a = β * a ^ ((β - 1) / β) * ((1 / β) * a ^ (1 / β - 1) * (b - a)) := by
              rw [← mul_assoc, hcoef, one_mul]
          _ ≤ β * a ^ ((β - 1) / β) * (b ^ (1 / β) - a ^ (1 / β)) :=
              mul_le_mul_of_nonneg_left hneg_mul hpos_coef

/-- Young-type linear upper bound for concave powers $t^\beta$ with $\beta \in (0, 1)$. -/
theorem rpow_le_add_mul_of_mem_Ioo {t β η : ℝ} (ht : 0 ≤ t) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hη : 0 < η) :
    t ^ β ≤ η + η ^ ((β - 1) / β) * t := by
  by_cases hle : t ≤ η ^ (1 / β)
  · have h1 : t ^ β ≤ (η ^ (1 / β)) ^ β := Real.rpow_le_rpow ht hle hβ₀.le
    have h2 : (η ^ (1 / β)) ^ β = η := by
      rw [← Real.rpow_mul hη.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have h3 : 0 ≤ η ^ ((β - 1) / β) * t := mul_nonneg (Real.rpow_nonneg hη.le _) ht
    linarith
  · have hlt : η ^ (1 / β) < t := lt_of_not_ge hle
    have ht_pos : 0 < t := lt_of_le_of_lt (Real.rpow_nonneg hη.le _) hlt
    have hbm : t ^ (β - 1) ≤ (η ^ (1 / β)) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hη _) hlt.le (by linarith)
    have heq : (η ^ (1 / β)) ^ (β - 1) = η ^ ((β - 1) / β) := by
      rw [← Real.rpow_mul hη.le]
      congr 1
      ring
    rw [heq] at hbm
    have hpow : t ^ β = t ^ (β - 1) * t := by
      calc t ^ β = t ^ ((β - 1) + 1) := by congr 1; ring
        _ = t ^ (β - 1) * t ^ (1 : ℝ) := Real.rpow_add ht_pos _ _
        _ = t ^ (β - 1) * t := by rw [Real.rpow_one]
    calc t ^ β = t ^ (β - 1) * t := hpow
      _ ≤ η ^ ((β - 1) / β) * t := mul_le_mul_of_nonneg_right hbm ht
      _ ≤ η + η ^ ((β - 1) / β) * t := le_add_of_nonneg_left hη.le

theorem memGrowthSpaceOn_powTransform {N : ℕ} {s p q : ℝ}
    (hpq : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hunonneg : ∀ x, 0 ≤ u x) :
    MemGrowthSpaceOn s Ω (powTransform p q u) := by
  have hβ := powTransformExp_mem_Ioo hpq
  have hα := powTransformScale_pos hpq
  set α := powTransformScale p q
  set β := powTransformExp p q
  refine ⟨fun x hx ξ hξ ↦ ?_, ?_⟩
  · have hm : Measurable (fun τ : ℝ ↦ (u (x + τ • ξ)) ^ β) :=
      (hu.1 x hx ξ hξ).pow_const β
    exact hm.const_mul α
  · rcases hu.2 with ⟨γ, hγ, C, hC, hbd⟩
    refine ⟨β * γ, ⟨mul_nonneg hβ.1.le hγ.1, ?_⟩, α * C ^ β,
      mul_pos hα (Real.rpow_pos_of_pos hC _), fun x ↦ ?_⟩
    · calc β * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right hβ.2.le hγ.1
        _ = γ := one_mul γ
        _ < 2 * s := hγ.2
    · have hux : u x ≤ C * (1 + ‖x‖) ^ γ := by
        simpa [abs_of_nonneg (hunonneg x)] using hbd x
      have hpow : (u x) ^ β ≤ (C * (1 + ‖x‖) ^ γ) ^ β :=
        Real.rpow_le_rpow (hunonneg x) hux hβ.1.le
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (by linarith [norm_nonneg x]) _),
        ← Real.rpow_mul (by linarith [norm_nonneg x]), mul_comm γ β] at hpow
      have hv_nn : 0 ≤ powTransform p q u x :=
        mul_nonneg hα.le (Real.rpow_nonneg (hunonneg x) _)
      rw [abs_of_nonneg hv_nn, powTransform_apply]
      calc α * (u x) ^ β ≤ α * (C ^ β * (1 + ‖x‖) ^ (β * γ)) :=
            mul_le_mul_of_nonneg_left hpow hα.le
        _ = α * C ^ β * (1 + ‖x‖) ^ (β * γ) := by ring

theorem lowerSemicontinuousOn_powTransform {N : ℕ} {p q : ℝ}
    (hpq : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huLSC : LowerSemicontinuousOn u Ω) (hunonneg : ∀ x, 0 ≤ u x) :
    LowerSemicontinuousOn (powTransform p q u) Ω := by
  have hβ := powTransformExp_mem_Ioo hpq
  have hα := powTransformScale_pos hpq
  set α := powTransformScale p q
  set β := powTransformExp p q
  intro x hx y hy
  have hle : ∀ z, powTransform p q u z = α * (max (u z) 0) ^ β := fun z ↦ by
    rw [powTransform_apply, max_eq_left (hunonneg z)]
  simp_rw [hle] at hy ⊢
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy0
  · refine Eventually.of_forall fun z ↦ ?_
    have hz_nn : 0 ≤ α * (max (u z) 0) ^ β :=
      mul_nonneg hα.le (Real.rpow_nonneg (le_max_right _ _) _)
    exact lt_of_lt_of_le hy_neg hz_nn
  · have hux_pos : 0 < u x := by
      by_contra hle0
      have h0 : max (u x) 0 = 0 := max_eq_right (not_lt.mp hle0)
      rw [h0, Real.zero_rpow hβ.1.ne', mul_zero] at hy
      exact lt_irrefl 0 hy
    filter_upwards [huLSC x hx 0 hux_pos] with z hz
    exact mul_pos hα (Real.rpow_pos_of_pos (lt_of_lt_of_le hz (le_max_left _ _)) _)
  · have hy_div : 0 < y / α := div_pos hy0 hα
    have hy_pow : (y / α) ^ (1 / β) < u x := by
      have h1 : (y / α) ^ (1 / β) < ((max (u x) 0) ^ β) ^ (1 / β) := by
        refine Real.rpow_lt_rpow (div_nonneg hy0.le hα.le) ?_ (one_div_pos.mpr hβ.1)
        exact (div_lt_iff₀' hα).mpr hy
      rwa [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hβ.1.ne', Real.rpow_one,
        max_eq_left (hunonneg x)] at h1
    filter_upwards [huLSC x hx ((y / α) ^ (1 / β)) hy_pow] with z hz
    have h1 : y / α = ((y / α) ^ (1 / β)) ^ β := by
      rw [← Real.rpow_mul hy_div.le, one_div_mul_cancel hβ.1.ne', Real.rpow_one]
    have h2 : y / α < (max (u z) 0) ^ β := by
      rw [h1]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hy_div.le _)
        (lt_of_lt_of_le hz (le_max_left _ _)) hβ.1
    exact (div_lt_iff₀' hα).mp h2

private lemma hasQuadDiffAt_patchOnBall {N : ℕ} {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) :
    ∃ r₁ M₁, HasQuadDiffAt (patchOnBall u φ x₀ r) x₀ r₁ M₁ := by
  have hcont_φ : ContDiffAt ℝ 2 φ x₀ :=
    (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
      (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)
  have hψ_at : ContDiffAt ℝ 2 (patchOnBall u φ x₀ r) x₀ := by
    refine hcont_φ.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact patchOnBall_of_mem u φ hy
  exact hasQuadDiffAt_of_contDiffAt hψ_at

/-- Pointwise viscosity test-function verification for `powTransform p q u` at a point $x_0$
where $u(x_0) > 0$. Shared by `propS` and the positive case of `propS2`. -/
private theorem powTransform_viscosity_at_pos {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpq : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huS : MemGrowthSpace s u)
    (huVis : ∀ x₀ ∈ halfSpacePos N, ∀ r > 0, Metric.ball x₀ r ⊆ halfSpacePos N →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
        φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
        truncFracOp op s (patchOnBall u φ x₀ r) x₀ + (u x₀) ^ p ≤ 0)
    (hunonneg : ∀ x, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ halfSpacePos N) (hux₀ : 0 < u x₀)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ halfSpacePos N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r))
    (hφ0 : φ x₀ = powTransform p q u x₀)
    (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ powTransform p q u x) :
    truncFracOp op s (patchOnBall (powTransform p q u) φ x₀ r) x₀ +
      (powTransform p q u x₀) ^ q ≤ 0 := by
  have hβ := powTransformExp_mem_Ioo hpq
  have hα := powTransformScale_pos hpq
  set α := powTransformScale p q
  set β := powTransformExp p q
  set v := powTransform p q u
  have hvS : MemGrowthSpace s v := memGrowthSpaceOn_powTransform hpq huS hunonneg
  have hvx₀_pos : 0 < v x₀ := by
    dsimp only [v]
    rw [powTransform_apply]
    exact mul_pos hα (Real.rpow_pos_of_pos hux₀ _)
  have hφ_cont : ContinuousWithinAt φ (Metric.closedBall x₀ r) x₀ :=
    (hφ.continuousOn x₀ (mem_closedBall_self hr.le))
  have hφ_nhds : ∀ᶠ y in 𝓝[Metric.closedBall x₀ r] x₀, 0 < φ y :=
    hφ_cont.eventually (Ioi_mem_nhds (by rw [hφ0]; exact hvx₀_pos))
  obtain ⟨δ₀, hδ₀, hφ_pos0⟩ := Metric.mem_nhdsWithin_iff.mp hφ_nhds
  set δ := min r (δ₀ / 2)
  have hδ : 0 < δ := lt_min hr (half_pos hδ₀)
  have hδ_le : δ ≤ r := min_le_left r (δ₀ / 2)
  have hcb_sub : Metric.closedBall x₀ δ ⊆ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall hδ_le
  have hφ_pos : ∀ y ∈ Metric.closedBall x₀ δ, 0 < φ y := fun y hy ↦ by
    have hyr : y ∈ Metric.closedBall x₀ r := hcb_sub hy
    have hyd : y ∈ Metric.ball x₀ δ₀ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hy).trans_lt
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀))
    exact hφ_pos0 ⟨hyd, hyr⟩
  let ψr := patchOnBall v φ x₀ r
  let ψδ := patchOnBall v φ x₀ δ
  have hψrS : MemGrowthSpace s ψr := hvS.patchOnBall hr hφ.continuousOn
  have hψδS : MemGrowthSpace s ψδ := hvS.patchOnBall hδ (hφ.mono hcb_sub).continuousOn
  obtain ⟨r₁, M₁, hqψr⟩ := hasQuadDiffAt_patchOnBall hr hφ
  obtain ⟨r₂, M₂, hqψδ⟩ := hasQuadDiffAt_patchOnBall hδ (hφ.mono hcb_sub)
  have hψ_mono : truncFracOp op s ψr x₀ ≤ truncFracOp op s ψδ x₀ := by
    refine truncFracOp_mono_at op hkN hs₀ hs₁ hψrS hψδS hx₀ hqψr hqψδ (fun y ↦ ?_) ?_
    · dsimp only [ψr, ψδ]
      by_cases hyδ : y ∈ Metric.ball x₀ δ
      · have hyr : y ∈ Metric.ball x₀ r := Metric.ball_subset_ball hδ_le hyδ
        rw [patchOnBall_of_mem v φ hyr, patchOnBall_of_mem v φ hyδ]
      · by_cases hyr : y ∈ Metric.ball x₀ r
        · rw [patchOnBall_of_mem v φ hyr, patchOnBall_of_notMem v φ hyδ]
          exact hφle y hyr
        · rw [patchOnBall_of_notMem v φ hyr, patchOnBall_of_notMem v φ hyδ]
    · dsimp only [ψr, ψδ]
      rw [patchOnBall_of_mem v φ (mem_ball_self hr), patchOnBall_of_mem v φ (mem_ball_self hδ)]
  let φt : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (φ x / α) ^ (1 / β)
  have hφt_cd : ContDiffOn ℝ 2 φt (Metric.closedBall x₀ δ) := by
    refine ContDiffOn.rpow_const_of_ne ((hφ.mono hcb_sub).div_const α) (fun x hx ↦ ?_)
    exact (div_pos (hφ_pos x hx) hα).ne'
  have hφt_0 : φt x₀ = u x₀ := by
    dsimp only [φt]
    rw [hφ0]
    dsimp only [v]
    rw [powTransform_apply, mul_div_cancel_left₀ _ hα.ne',
      ← Real.rpow_mul (hunonneg x₀), mul_one_div_cancel hβ.1.ne', Real.rpow_one]
  have hφt_le : ∀ x ∈ Metric.ball x₀ δ, φt x ≤ u x := fun x hx ↦ by
    dsimp only [φt]
    have hx_le : φ x ≤ v x := hφle x (Metric.ball_subset_ball hδ_le hx)
    have hx_div : φ x / α ≤ (u x) ^ β := by
      dsimp only [v] at hx_le
      rw [powTransform_apply] at hx_le
      exact (div_le_iff₀' hα).mpr hx_le
    have hpow := Real.rpow_le_rpow (div_pos (hφ_pos x (ball_subset_closedBall hx)) hα).le
      hx_div (one_div_pos.mpr hβ.1).le
    rwa [← Real.rpow_mul (hunonneg x), mul_one_div_cancel hβ.1.ne', Real.rpow_one] at hpow
  let w := patchOnBall u φt x₀ δ
  have hwS : MemGrowthSpace s w := huS.patchOnBall hδ hφt_cd.continuousOn
  obtain ⟨r₃, M₃, hqw⟩ := hasQuadDiffAt_patchOnBall (u := u) hδ hφt_cd
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y ↦ by
    dsimp only [w]
    by_cases hy : y ∈ Metric.ball x₀ δ
    · rw [patchOnBall_of_mem u φt hy]
      exact Real.rpow_nonneg (div_pos (hφ_pos y (ball_subset_closedBall hy)) hα).le _
    · rw [patchOnBall_of_notMem u φt hy]
      exact hunonneg y
  have hψδ_eq : ∀ y, ψδ y = α * (w y) ^ β := fun y ↦ by
    dsimp only [ψδ, w]
    by_cases hy : y ∈ Metric.ball x₀ δ
    · rw [patchOnBall_of_mem v φ hy, patchOnBall_of_mem u φt hy]
      dsimp only [φt]
      have hpos := div_pos (hφ_pos y (ball_subset_closedBall hy)) hα
      rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hβ.1.ne', Real.rpow_one,
        mul_div_cancel₀ _ hα.ne']
    · rw [patchOnBall_of_notMem v φ hy, patchOnBall_of_notMem u φt hy]
      dsimp only [v]
      rw [powTransform_apply]
  have hψδ_x₀_pos : 0 < ψδ x₀ := by
    dsimp only [ψδ]
    rw [patchOnBall_of_mem v φ (mem_ball_self hδ), hφ0]
    exact hvx₀_pos
  have hψδ_nonneg : ∀ y, 0 ≤ ψδ y := fun y ↦ by
    rw [hψδ_eq y]
    exact mul_nonneg hα.le (Real.rpow_nonneg (hw_nonneg y) _)
  have hcoef_eq : β * (ψδ x₀) ^ ((β - 1) / β) * α ^ (1 / β) =
      β * α * (u x₀) ^ (β - 1) := by
    have hψ_at_x₀ : ψδ x₀ = α * (u x₀) ^ β := by
      dsimp only [ψδ]
      rw [patchOnBall_of_mem v φ (mem_ball_self hδ), hφ0]
      dsimp only [v]
      rw [powTransform_apply]
    rw [hψ_at_x₀, Real.mul_rpow hα.le (Real.rpow_nonneg hux₀.le _),
      ← Real.rpow_mul hux₀.le, mul_div_cancel₀ _ hβ.1.ne']
    have hexp : (β - 1) / β + 1 / β = 1 := by
      field_simp [hβ.1.ne']
      ring
    calc β * (α ^ ((β - 1) / β) * (u x₀) ^ (β - 1)) * α ^ (1 / β)
        = β * (α ^ ((β - 1) / β) * α ^ (1 / β)) * (u x₀) ^ (β - 1) := by ring
      _ = β * α ^ ((β - 1) / β + 1 / β) * (u x₀) ^ (β - 1) := by
          rw [← Real.rpow_add hα]
      _ = β * α * (u x₀) ^ (β - 1) := by rw [hexp, Real.rpow_one]
  have hdir_le : ∀ {ξ : EuclideanSpace ℝ (Fin N)}, ‖ξ‖ = 1 →
      dirFracOp s ξ ψδ x₀ ≤ β * α * (u x₀) ^ (β - 1) * dirFracOp s ξ w x₀ := by
    intro ξ hξ
    have hiψ := integrableOn_secondDiffIntegrand hs₀ hs₁ hψδS hx₀ hqψδ hξ
    have hiw := integrableOn_secondDiffIntegrand hs₀ hs₁ hwS hx₀ hqw hξ
    have hiw_mul := hiw.const_mul (β * α * (u x₀) ^ (β - 1))
    rw [dirFracOp_def, dirFracOp_def]
    have hmul : β * α * (u x₀) ^ (β - 1) *
        (fracConst s * ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ w x₀ τ) =
        fracConst s * ∫ τ in Set.Ioi (0 : ℝ),
          (β * α * (u x₀) ^ (β - 1)) * secondDiffIntegrand s ξ w x₀ τ := by
      rw [integral_const_mul]
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (fracConst_pos hs₀ hs₁).le
    refine setIntegral_mono_on hiψ hiw_mul measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [secondDiffIntegrand_def, secondDiffIntegrand_def, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
    have h1 := rpow_sub_le_mul_inv_rpow hψδ_x₀_pos (hψδ_nonneg (x₀ + τ • ξ)) hβ.1 hβ.2
    have h2 := rpow_sub_le_mul_inv_rpow hψδ_x₀_pos (hψδ_nonneg (x₀ - τ • ξ)) hβ.1 hβ.2
    have hinv_eq : ∀ y, (ψδ y) ^ (1 / β) = α ^ (1 / β) * w y := fun y ↦ by
      rw [hψδ_eq y, Real.mul_rpow hα.le (Real.rpow_nonneg (hw_nonneg y) _),
        ← Real.rpow_mul (hw_nonneg y), mul_one_div_cancel hβ.1.ne', Real.rpow_one]
    rw [hinv_eq (x₀ + τ • ξ), hinv_eq x₀] at h1
    rw [hinv_eq (x₀ - τ • ξ), hinv_eq x₀] at h2
    have hw_x₀ : w x₀ = u x₀ := by
      dsimp only [w]
      rw [patchOnBall_of_mem u φt (mem_ball_self hδ), hφt_0]
    have hsum : ψδ (x₀ + τ • ξ) + ψδ (x₀ - τ • ξ) - 2 * ψδ x₀ ≤
        β * (ψδ x₀) ^ ((β - 1) / β) * α ^ (1 / β) *
          (w (x₀ + τ • ξ) + w (x₀ - τ • ξ) - 2 * w x₀) := by
      linarith
    rwa [hcoef_eq] at hsum
  have hop_le : truncFracOp op s ψδ x₀ ≤
      β * α * (u x₀) ^ (β - 1) * truncFracOp op s w x₀ := by
    have hcoef_nn : 0 ≤ β * α * (u x₀) ^ (β - 1) :=
      mul_nonneg (mul_nonneg hβ.1.le hα.le) (Real.rpow_nonneg hux₀.le _)
    rw [← truncFracOp_smul_nonneg op hkN hcoef_nn]
    cases op with
    | min k =>
      refine le_truncFracOpMin hkN fun ξ ↦ ?_
      refine (truncFracOpMin_le_frameSumOp hs₀ hs₁ hψδS hx₀ hqψδ ξ).trans ?_
      simp only [frameSumOp_def, dirFracOp_smul]
      exact Finset.sum_le_sum fun i _ ↦ hdir_le (norm_frameVec ξ i)
    | max k =>
      refine truncFracOpMax_le hkN fun ξ ↦ ?_
      have hsum : frameSumOp s ξ ψδ x₀ ≤
          frameSumOp s ξ (fun y ↦ β * α * (u x₀) ^ (β - 1) * w y) x₀ := by
        simp only [frameSumOp_def, dirFracOp_smul]
        exact Finset.sum_le_sum fun i _ ↦ hdir_le (norm_frameVec ξ i)
      have hq_smul : HasQuadDiffAt ((β * α * (u x₀) ^ (β - 1)) • w) x₀ r₃
          (β * α * (u x₀) ^ (β - 1) * M₃) := by
        refine ⟨hqw.1, mul_nonneg hcoef_nn hqw.2.1, fun h hh ↦ ?_⟩
        have heq : β * α * (u x₀) ^ (β - 1) * w (x₀ + h) +
            β * α * (u x₀) ^ (β - 1) * w (x₀ - h) -
            2 * (β * α * (u x₀) ^ (β - 1) * w x₀) =
            (β * α * (u x₀) ^ (β - 1)) * (w (x₀ + h) + w (x₀ - h) - 2 * w x₀) := by ring
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [heq, abs_mul, abs_of_nonneg hcoef_nn]
        exact (mul_le_mul_of_nonneg_left (hqw.2.2 h hh) hcoef_nn).trans_eq (by ring)
      exact hsum.trans (frameSumOp_le_truncFracOpMax hs₀ hs₁
        (hwS.smul (β * α * (u x₀) ^ (β - 1))) hx₀ hq_smul ξ)
  have hu_ineq := huVis x₀ hx₀ δ hδ (Subset.trans (Metric.ball_subset_ball hδ_le) hball)
    φt hφt_cd hφt_0 hφt_le
  have hcoef_nn : 0 ≤ β * α * (u x₀) ^ (β - 1) :=
    mul_nonneg (mul_nonneg hβ.1.le hα.le) (Real.rpow_nonneg hux₀.le _)
  have hop_u : truncFracOp op s ψδ x₀ ≤
      -(β * α * (u x₀) ^ (β - 1) * (u x₀) ^ p) := by
    have hmul := mul_le_mul_of_nonneg_left hu_ineq hcoef_nn
    linarith
  have hq1 : q ≠ 1 := by
    rcases hpq with ⟨_, hpq'⟩ | ⟨hqp, _⟩ <;> linarith
  have hpow_eq : β * α * (u x₀) ^ (β - 1) * (u x₀) ^ p = (v x₀) ^ q := by
    have hexp := powTransform_exp_rel (p := p) hq1
    have hsc := powTransform_scale_rel hpq
    calc β * α * (u x₀) ^ (β - 1) * (u x₀) ^ p
        = (α * β) * ((u x₀) ^ (β - 1) * (u x₀) ^ p) := by ring
      _ = α ^ q * (u x₀) ^ (β - 1 + p) := by rw [hsc, Real.rpow_add hux₀]
      _ = α ^ q * (u x₀) ^ (β * q) := by rw [← hexp]
      _ = α ^ q * ((u x₀) ^ β) ^ q := by rw [Real.rpow_mul hux₀.le]
      _ = (α * (u x₀) ^ β) ^ q := (Real.mul_rpow hα.le (Real.rpow_nonneg hux₀.le _)).symm
      _ = (v x₀) ^ q := by
          rw [show v x₀ = α * (u x₀) ^ β from powTransform_apply p q u x₀]
  rw [hpow_eq] at hop_u
  linarith [hψ_mono]

/-- **Proposition `PropS`** (`main.tex:1809-1822`, `\label{PropS}`): if $1 < p < q$ or
$q < p < 1$, and $u \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$ is a nonnegative viscosity
supersolution of $\mathcal{I} u + u^p = 0$ in $\mathbb{R}^N_+$ that is positive in
$\mathbb{R}^N_+$, then $v = \mathrm{powTransform}\,p\,q\,u$ is a positive viscosity supersolution
of $\mathcal{I} v + v^q = 0$ in $\mathbb{R}^N_+$. -/
theorem propS {N : ℕ} (op : TruncLapKind) (_hkN₀ : 1 ≤ op.rank) (hkN : op.rank ≤ N)
    {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hpq : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u)
    (hupos : ∀ x ∈ halfSpacePos N, 0 < u x) (hunonneg : ∀ x, 0 ≤ u x) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) (powTransform p q u) ∧
    (∀ x ∈ halfSpacePos N, 0 < powTransform p q u x) ∧
    (∀ x, 0 ≤ powTransform p q u x) ∧
    (∀ x, u x = 0 → powTransform p q u x = 0) := by
  have hβ := powTransformExp_mem_Ioo hpq
  have hα := powTransformScale_pos hpq
  refine ⟨⟨memGrowthSpaceOn_powTransform hpq hu.1 hunonneg,
    lowerSemicontinuousOn_powTransform hpq hu.2.1 hunonneg, ?_⟩, ?_, ?_, ?_⟩
  · intro x₀ hx₀ r hr hball φ hφ hφ0 hφle
    exact powTransform_viscosity_at_pos op hkN hs₀ hs₁ hpq hu.1 hu.2.2 hunonneg
      hx₀ (hupos x₀ hx₀) hr hball hφ hφ0 hφle
  · intro x hx
    rw [powTransform_apply]
    exact mul_pos hα (Real.rpow_pos_of_pos (hupos x hx) _)
  · intro x
    rw [powTransform_apply]
    exact mul_nonneg hα.le (Real.rpow_nonneg (hunonneg x) _)
  · intro x hx
    rw [powTransform_apply, hx, Real.zero_rpow hβ.1.ne', mul_zero]

/-- Pointwise viscosity test-function verification for `powTransform p q u` at a point $x_0$
where $u(x_0) = 0$ (assuming $p, q > 0$ and $u \ge 0$). -/
private theorem powTransform_viscosity_at_zero {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpq : (1 < p ∧ p < q) ∨ (0 < q ∧ q < p ∧ p < 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huS : MemGrowthSpace s u)
    (huVis : ∀ x₀ ∈ halfSpacePos N, ∀ r > 0, Metric.ball x₀ r ⊆ halfSpacePos N →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
        φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
        truncFracOp op s (patchOnBall u φ x₀ r) x₀ + (u x₀) ^ p ≤ 0)
    (hunonneg : ∀ x, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ halfSpacePos N) (hux₀ : u x₀ = 0)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ halfSpacePos N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r))
    (hφ0 : φ x₀ = powTransform p q u x₀)
    (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ powTransform p q u x) :
    truncFracOp op s (patchOnBall (powTransform p q u) φ x₀ r) x₀ +
      (powTransform p q u x₀) ^ q ≤ 0 := by
  have hpq' : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1) := by
    rcases hpq with h | ⟨_, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hp_pos : 0 < p := by
    rcases hpq with ⟨h1, _⟩ | ⟨h0, h1, _⟩ <;> linarith
  have hq_pos : 0 < q := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h0, _⟩ <;> linarith
  have hβ := powTransformExp_mem_Ioo hpq'
  have hα := powTransformScale_pos hpq'
  set α := powTransformScale p q
  set β := powTransformExp p q
  set v := powTransform p q u
  have hvS : MemGrowthSpace s v := memGrowthSpaceOn_powTransform hpq' huS hunonneg
  have hvx₀ : v x₀ = 0 := by
    dsimp only [v]
    rw [powTransform_apply, hux₀, Real.zero_rpow hβ.1.ne', mul_zero]
  rw [hvx₀, Real.zero_rpow hq_pos.ne', add_zero]
  have hφ_at : ContDiffAt ℝ 2 φ x₀ :=
    (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
      (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)
  obtain ⟨r₀, M₀, hqφ⟩ := hasQuadDiffAt_of_contDiffAt hφ_at
  let v₀ := patchOnBall v φ x₀ r
  have hv₀S : MemGrowthSpace s v₀ := hvS.patchOnBall hr hφ.continuousOn
  obtain ⟨r₁, M₁, hqv₀⟩ := hasQuadDiffAt_patchOnBall (u := v) hr hφ
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  have h2s_pos : 0 < 2 - 2 * s := by linarith
  let C₁ : ℝ := ((op.rank : ℝ) + 1) * fracConst s * (M₀ + 1) / (2 - 2 * s)
  have hC₁ : 0 < C₁ := by
    have hf := fracConst_pos hs₀ hs₁
    have hM := hqφ.2.1
    positivity
  let r' : ℝ := min (min r r₀) (((δ / 3) / C₁) ^ (1 / (2 - 2 * s)))
  have hr' : 0 < r' := by
    refine lt_min (lt_min hr hqφ.1) ?_
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hC₁) _
  have hr'_le_r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr'_le_r₀ : r' ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr'_bd : (op.rank : ℝ) * fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s)) ≤ δ / 3 := by
    have hr'_pow : r' ^ (2 - 2 * s) ≤ (δ / 3) / C₁ := by
      have h1 := Real.rpow_le_rpow hr'.le (min_le_right (min r r₀) _) h2s_pos.le
      rwa [← Real.rpow_mul (div_pos (by linarith) hC₁).le, one_div_mul_cancel h2s_pos.ne',
        Real.rpow_one] at h1
    have hM₀ : M₀ ≤ M₀ + 1 := by linarith
    have hk : (op.rank : ℝ) ≤ (op.rank : ℝ) + 1 := by linarith
    have hf := (fracConst_pos hs₀ hs₁).le
    have hp := Real.rpow_nonneg hr'.le (2 - 2 * s)
    have hM₀_nn := hqφ.2.1
    have hterm_nn : 0 ≤ M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s) :=
      div_nonneg (mul_nonneg hM₀_nn hp) h2s_pos.le
    calc (op.rank : ℝ) * fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s))
        ≤ ((op.rank : ℝ) + 1) * fracConst s * ((M₀ + 1) * r' ^ (2 - 2 * s) / (2 - 2 * s)) := by
          gcongr
      _ = C₁ * r' ^ (2 - 2 * s) := by dsimp only [C₁]; ring
      _ ≤ C₁ * ((δ / 3) / C₁) := mul_le_mul_of_nonneg_left hr'_pow hC₁.le
      _ = δ / 3 := mul_div_cancel₀ _ hC₁.ne'
  let C₂ : ℝ := ((op.rank : ℝ) + 1) * fracConst s * (2 * α) * r' ^ (-(2 * s)) / (2 * s)
  have hC₂ : 0 < C₂ := by
    have hf := fracConst_pos hs₀ hs₁
    have hrp := Real.rpow_pos_of_pos hr' (-(2 * s))
    positivity
  let η : ℝ := (δ / 3) / C₂
  have hη : 0 < η := div_pos (by linarith) hC₂
  have hη_bd : (op.rank : ℝ) * fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s))) ≤
      δ / 3 := by
    have hk : (op.rank : ℝ) ≤ (op.rank : ℝ) + 1 := by linarith
    have hf := (fracConst_pos hs₀ hs₁).le
    have hrp := (Real.rpow_pos_of_pos hr' (-(2 * s))).le
    calc (op.rank : ℝ) * fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s)))
        ≤ ((op.rank : ℝ) + 1) * fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s))) := by
          gcongr
      _ = C₂ * η := by dsimp only [C₂]; ring
      _ = δ / 3 := by dsimp only [η]; exact mul_div_cancel₀ _ hC₂.ne'
  let u₀ := patchOnBall u (fun _ ↦ 0) x₀ r'
  have hu₀S : MemGrowthSpace s u₀ := huS.patchOnBall hr' continuousOn_const
  have hqu₀ : HasQuadDiffAt u₀ x₀ r' 0 := by
    refine ⟨hr', le_rfl, fun h hh ↦ ?_⟩
    have hh_mem : x₀ + h ∈ Metric.ball x₀ r' := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hh_neg : x₀ - h ∈ Metric.ball x₀ r' := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hh
    have h0_mem : x₀ ∈ Metric.ball x₀ r' := mem_ball_self hr'
    dsimp only [u₀]
    rw [patchOnBall_of_mem u _ hh_mem, patchOnBall_of_mem u _ hh_neg,
      patchOnBall_of_mem u _ h0_mem]
    simp
  have hu₀_nn : ∀ y, 0 ≤ u₀ y := fun y ↦ by
    dsimp only [u₀]
    by_cases hy : y ∈ Metric.ball x₀ r'
    · rw [patchOnBall_of_mem u _ hy]
    · rw [patchOnBall_of_notMem u _ hy]; exact hunonneg y
  have hu₀_x₀ : u₀ x₀ = 0 := by
    dsimp only [u₀]
    rw [patchOnBall_of_mem u _ (mem_ball_self hr')]
  have hdir_bound : ∀ {e : EuclideanSpace ℝ (Fin N)}, ‖e‖ = 1 →
      dirFracOp s e v₀ x₀ ≤
        fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s)) +
        fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s))) +
        (α * η ^ ((β - 1) / β)) * dirFracOp s e u₀ x₀ := by
    intro e he
    have hiv₀ := integrableOn_secondDiffIntegrand hs₀ hs₁ hv₀S hx₀ hqv₀ he
    have hiu₀ := integrableOn_secondDiffIntegrand hs₀ hs₁ hu₀S hx₀ hqu₀ he
    have hIoi_eq : Set.Ioi (0 : ℝ) = Set.Ioo 0 r' ∪ Set.Ici r' := by
      ext τ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hτ ↦ lt_or_ge τ r' |>.imp (fun h ↦ ⟨hτ, h⟩) id,
        fun h ↦ h.elim And.left (lt_of_lt_of_le hr')⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) r') (Set.Ici r') :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    have hiv₀_1 : IntegrableOn (secondDiffIntegrand s e v₀ x₀) (Set.Ioo 0 r') :=
      hiv₀.mono_set (fun _ h ↦ h.1)
    have hiv₀_2 : IntegrableOn (secondDiffIntegrand s e v₀ x₀) (Set.Ici r') :=
      hiv₀.mono_set (fun _ h ↦ lt_of_lt_of_le hr' h)
    have hiu₀_1 : IntegrableOn (secondDiffIntegrand s e u₀ x₀) (Set.Ioo 0 r') :=
      hiu₀.mono_set (fun _ h ↦ h.1)
    have hiu₀_2 : IntegrableOn (secondDiffIntegrand s e u₀ x₀) (Set.Ici r') :=
      hiu₀.mono_set (fun _ h ↦ lt_of_lt_of_le hr' h)
    have hsplit_v₀ : ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s e v₀ x₀ τ =
        (∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e v₀ x₀ τ) +
        (∫ τ in Set.Ici r', secondDiffIntegrand s e v₀ x₀ τ) := by
      rw [hIoi_eq]
      exact setIntegral_union hdisj measurableSet_Ici hiv₀_1 hiv₀_2
    have hsplit_u₀ : ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s e u₀ x₀ τ =
        (∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e u₀ x₀ τ) +
        (∫ τ in Set.Ici r', secondDiffIntegrand s e u₀ x₀ τ) := by
      rw [hIoi_eq]
      exact setIntegral_union hdisj measurableSet_Ici hiu₀_1 hiu₀_2
    have hu₀_zero_1 : ∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e u₀ x₀ τ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      have hp : x₀ + τ • e ∈ Metric.ball x₀ r' := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ.1.le, he, mul_one]
        exact hτ.2
      have hm : x₀ - τ • e ∈ Metric.ball x₀ r' := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hτ.1.le, he, mul_one]
        exact hτ.2
      rw [secondDiffIntegrand_def]
      dsimp only [u₀]
      rw [patchOnBall_of_mem u _ hp, patchOnBall_of_mem u _ hm,
        patchOnBall_of_mem u _ (mem_ball_self hr')]
      ring
    have hpart1 : ∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e v₀ x₀ τ ≤
        M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s) := by
      have hi_pow : IntegrableOn (fun τ : ℝ ↦ M₀ * τ ^ (1 - 2 * s)) (Set.Ioo 0 r') := by
        have h1 : IntegrableOn (fun τ : ℝ ↦ τ ^ (1 - 2 * s)) (Set.Ioc 0 r') :=
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r') (by linarith)).1
        exact (h1.mono_set Ioo_subset_Ioc_self).const_mul M₀
      have h_le : ∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e v₀ x₀ τ ≤
          ∫ τ in Set.Ioo (0 : ℝ) r', M₀ * τ ^ (1 - 2 * s) := by
        refine setIntegral_mono_on hiv₀_1 hi_pow measurableSet_Ioo fun τ hτ ↦ ?_
        have hp : x₀ + τ • e ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hτ.1.le, he, mul_one]
          exact lt_of_lt_of_le hτ.2 hr'_le_r
        have hm : x₀ - τ • e ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hτ.1.le, he, mul_one]
          exact lt_of_lt_of_le hτ.2 hr'_le_r
        have hnorm : ‖τ • e‖ < r₀ := by
          rw [norm_smul, Real.norm_of_nonneg hτ.1.le, he, mul_one]
          exact lt_of_lt_of_le hτ.2 hr'_le_r₀
        have hqd := (le_abs_self _).trans (hqφ.2.2 (τ • e) hnorm)
        rw [norm_smul, Real.norm_of_nonneg hτ.1.le, he, mul_one] at hqd
        rw [secondDiffIntegrand_def]
        dsimp only [v₀]
        rw [patchOnBall_of_mem v φ hp, patchOnBall_of_mem v φ hm,
          patchOnBall_of_mem v φ (mem_ball_self hr)]
        calc (φ (x₀ + τ • e) + φ (x₀ - τ • e) - 2 * φ x₀) / τ ^ (1 + 2 * s)
            ≤ (M₀ * τ ^ 2) / τ ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hqd (Real.rpow_nonneg hτ.1.le _)
          _ = M₀ * τ ^ (1 - 2 * s) := by
              rw [mul_div_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ.1]
              congr 2; ring
      have heval : ∫ τ in Set.Ioo (0 : ℝ) r', M₀ * τ ^ (1 - 2 * s) =
          M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hr'.le,
          integral_rpow (Or.inl (by linarith))]
        have heq1 : 1 - 2 * s + 1 = 2 - 2 * s := by ring
        rw [heq1, Real.zero_rpow h2s_pos.ne', sub_zero, mul_div_assoc]
      exact h_le.trans_eq heval
    have hpart2 : ∫ τ in Set.Ici r', secondDiffIntegrand s e v₀ x₀ τ ≤
        (2 * α * η) * (r' ^ (-(2 * s)) / (2 * s)) +
        (α * η ^ ((β - 1) / β)) * ∫ τ in Set.Ici r', secondDiffIntegrand s e u₀ x₀ τ := by
      have hi_tail : IntegrableOn (fun τ : ℝ ↦ τ ^ (-(1 + 2 * s))) (Set.Ici r') :=
        (integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) hr').congr_set_ae
          Ioi_ae_eq_Ici.symm
      have hi_rhs : IntegrableOn (fun τ : ℝ ↦ (2 * α * η) * τ ^ (-(1 + 2 * s)) +
          (α * η ^ ((β - 1) / β)) * secondDiffIntegrand s e u₀ x₀ τ) (Set.Ici r') :=
        (hi_tail.const_mul (2 * α * η)).add (hiu₀_2.const_mul _)
      have h_le : ∫ τ in Set.Ici r', secondDiffIntegrand s e v₀ x₀ τ ≤
          ∫ τ in Set.Ici r', ((2 * α * η) * τ ^ (-(1 + 2 * s)) +
            (α * η ^ ((β - 1) / β)) * secondDiffIntegrand s e u₀ x₀ τ) := by
        refine setIntegral_mono_on hiv₀_2 hi_rhs measurableSet_Ici fun τ (hτ : r' ≤ τ) ↦ ?_
        have hτ_pos : 0 < τ := lt_of_lt_of_le hr' hτ
        have hp_nmem : x₀ + τ • e ∉ Metric.ball x₀ r' := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hτ_pos.le, he, mul_one]
          exact not_lt_of_ge hτ
        have hm_nmem : x₀ - τ • e ∉ Metric.ball x₀ r' := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hτ_pos.le, he, mul_one]
          exact not_lt_of_ge hτ
        have hv₀_le_v : ∀ y, v₀ y ≤ v y := fun y ↦ by
          dsimp only [v₀]
          by_cases hy : y ∈ Metric.ball x₀ r
          · rw [patchOnBall_of_mem v φ hy]; exact hφle y hy
          · rw [patchOnBall_of_notMem v φ hy]
        have hv₀_x₀ : v₀ x₀ = 0 := by
          dsimp only [v₀]
          rw [patchOnBall_of_mem v φ (mem_ball_self hr), hφ0, hvx₀]
        have hp_eq : u (x₀ + τ • e) = u₀ (x₀ + τ • e) := by
          dsimp only [u₀]; rw [patchOnBall_of_notMem u _ hp_nmem]
        have hm_eq : u (x₀ - τ • e) = u₀ (x₀ - τ • e) := by
          dsimp only [u₀]; rw [patchOnBall_of_notMem u _ hm_nmem]
        have hnum1 : v₀ (x₀ + τ • e) ≤
            α * η + α * η ^ ((β - 1) / β) * u₀ (x₀ + τ • e) := by
          have h1 := hv₀_le_v (x₀ + τ • e)
          dsimp only [v] at h1
          rw [powTransform_apply, hp_eq] at h1
          have h2 := rpow_le_add_mul_of_mem_Ioo (hu₀_nn (x₀ + τ • e)) hβ.1 hβ.2 hη
          nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
        have hnum2 : v₀ (x₀ - τ • e) ≤
            α * η + α * η ^ ((β - 1) / β) * u₀ (x₀ - τ • e) := by
          have h1 := hv₀_le_v (x₀ - τ • e)
          dsimp only [v] at h1
          rw [powTransform_apply, hm_eq] at h1
          have h2 := rpow_le_add_mul_of_mem_Ioo (hu₀_nn (x₀ - τ • e)) hβ.1 hβ.2 hη
          nlinarith [mul_le_mul_of_nonneg_left h2 hα.le]
        rw [secondDiffIntegrand_def, secondDiffIntegrand_def, hv₀_x₀, hu₀_x₀]
        have hnum : v₀ (x₀ + τ • e) + v₀ (x₀ - τ • e) - 2 * 0 ≤
            2 * α * η + (α * η ^ ((β - 1) / β)) *
              (u₀ (x₀ + τ • e) + u₀ (x₀ - τ • e) - 2 * 0) := by
          linarith
        calc (v₀ (x₀ + τ • e) + v₀ (x₀ - τ • e) - 2 * 0) / τ ^ (1 + 2 * s)
            ≤ (2 * α * η + (α * η ^ ((β - 1) / β)) *
                (u₀ (x₀ + τ • e) + u₀ (x₀ - τ • e) - 2 * 0)) / τ ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ_pos.le _)
          _ = (2 * α * η) * τ ^ (-(1 + 2 * s)) + (α * η ^ ((β - 1) / β)) *
                ((u₀ (x₀ + τ • e) + u₀ (x₀ - τ • e) - 2 * 0) / τ ^ (1 + 2 * s)) := by
              rw [add_div, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
              ring
      have heval_tail : ∫ τ in Set.Ici r', τ ^ (-(1 + 2 * s)) = r' ^ (-(2 * s)) / (2 * s) := by
        rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
          integral_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) hr']
        have heq1 : -(1 + 2 * s) + 1 = -(2 * s) := by ring
        rw [heq1]
        ring
      have h_add : ∫ τ in Set.Ici r', ((2 * α * η) * τ ^ (-(1 + 2 * s)) +
            (α * η ^ ((β - 1) / β)) * secondDiffIntegrand s e u₀ x₀ τ) =
          (2 * α * η) * (r' ^ (-(2 * s)) / (2 * s)) +
          (α * η ^ ((β - 1) / β)) * ∫ τ in Set.Ici r', secondDiffIntegrand s e u₀ x₀ τ := by
        rw [integral_add (hi_tail.const_mul (2 * α * η)) (hiu₀_2.const_mul _),
          integral_const_mul, integral_const_mul, heval_tail]
      exact h_le.trans_eq h_add
    rw [dirFracOp_def, dirFracOp_def, hsplit_v₀, hsplit_u₀, hu₀_zero_1, zero_add]
    have hf_pos := (fracConst_pos hs₀ hs₁).le
    have hmul : fracConst s *
        ((∫ τ in Set.Ioo (0 : ℝ) r', secondDiffIntegrand s e v₀ x₀ τ) +
        (∫ τ in Set.Ici r', secondDiffIntegrand s e v₀ x₀ τ)) ≤
        fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s) +
          ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s)) +
          (α * η ^ ((β - 1) / β)) * ∫ τ in Set.Ici r', secondDiffIntegrand s e u₀ x₀ τ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hf_pos
    linarith
  have hsum_bound : ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ op.rank N,
      frameSumOp s ξ v₀ x₀ ≤
        2 * δ / 3 + (α * η ^ ((β - 1) / β)) * frameSumOp s ξ u₀ x₀ := fun ξ ↦ by
    simp only [frameSumOp_def]
    calc ∑ i : Fin op.rank, dirFracOp s (frameVec ξ i) v₀ x₀
        ≤ ∑ i : Fin op.rank,
            (fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s)) +
            fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s))) +
            (α * η ^ ((β - 1) / β)) * dirFracOp s (frameVec ξ i) u₀ x₀) :=
          Finset.sum_le_sum fun i _ ↦ hdir_bound (norm_frameVec ξ i)
      _ = (op.rank : ℝ) * fracConst s * (M₀ * r' ^ (2 - 2 * s) / (2 - 2 * s)) +
          (op.rank : ℝ) * fracConst s * ((2 * α * η) * (r' ^ (-(2 * s)) / (2 * s))) +
          (α * η ^ ((β - 1) / β)) * ∑ i : Fin op.rank, dirFracOp s (frameVec ξ i) u₀ x₀ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ δ / 3 + δ / 3 + (α * η ^ ((β - 1) / β)) *
            ∑ i : Fin op.rank, dirFracOp s (frameVec ξ i) u₀ x₀ := by
          gcongr
      _ = 2 * δ / 3 + (α * η ^ ((β - 1) / β)) *
            ∑ i : Fin op.rank, dirFracOp s (frameVec ξ i) u₀ x₀ := by ring
  have hu_ineq := huVis x₀ hx₀ r' hr'
    (Subset.trans (Metric.ball_subset_ball hr'_le_r) hball)
    (fun _ ↦ 0) contDiffOn_const hux₀.symm (fun y _ ↦ hunonneg y)
  rw [hux₀, Real.zero_rpow hp_pos.ne', add_zero] at hu_ineq
  have hc_pos : 0 < α * η ^ ((β - 1) / β) := mul_pos hα (Real.rpow_pos_of_pos hη _)
  cases op with
  | min k =>
    have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
      ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
    have hbdd := bdd_range_frameSumOp (k := k) hs₀ hs₁ hu₀S hx₀ hqu₀
    have hlt : truncFracOpMin k s u₀ x₀ < (δ / 3) / (α * η ^ ((β - 1) / β)) :=
      lt_of_le_of_lt hu_ineq (div_pos (by linarith) hc_pos)
    obtain ⟨_, ⟨ξ, rfl⟩, hξ⟩ := (csInf_lt_iff hbdd.1 (Set.range_nonempty _)).mp hlt
    have hsb : frameSumOp s ξ v₀ x₀ ≤
        2 * δ / 3 + (α * η ^ ((β - 1) / β)) * frameSumOp s ξ u₀ x₀ := hsum_bound ξ
    have h1 := (truncFracOpMin_le_frameSumOp hs₀ hs₁ hv₀S hx₀ hqv₀ ξ).trans hsb
    have h2 : (α * η ^ ((β - 1) / β)) * frameSumOp s ξ u₀ x₀ < δ / 3 :=
      (lt_div_iff₀' hc_pos).mp hξ
    rw [truncFracOp_min]
    change truncFracOpMin k s v₀ x₀ ≤ δ
    linarith
  | max k =>
    rw [truncFracOp_max]
    refine truncFracOpMax_le hkN fun ξ ↦ ?_
    have h1 := frameSumOp_le_truncFracOpMax hs₀ hs₁ hu₀S hx₀ hqu₀ ξ
    have h2 : frameSumOp s ξ u₀ x₀ ≤ 0 := h1.trans hu_ineq
    have h3 : (α * η ^ ((β - 1) / β)) * frameSumOp s ξ u₀ x₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_pos.le h2
    have hsb : frameSumOp s ξ v₀ x₀ ≤
        2 * δ / 3 + (α * η ^ ((β - 1) / β)) * frameSumOp s ξ u₀ x₀ := hsum_bound ξ
    change frameSumOp s ξ v₀ x₀ ≤ δ
    linarith [hsb]

/-- **Proposition `PropS2`** (`main.tex:1901-1914`, `\label{PropS2}`): if $1 < p < q$ or
$0 < q < p < 1$, and $u \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$ is a nonnegative viscosity
supersolution of $\mathcal{I} u + u^p = 0$ in $\mathbb{R}^N_+$, then
$v = \mathrm{powTransform}\,p\,q\,u$ is a nonnegative viscosity supersolution of
$\mathcal{I} v + v^q = 0$ in $\mathbb{R}^N_+$. -/
theorem propS2 {N : ℕ} (op : TruncLapKind) (_hkN₀ : 1 ≤ op.rank) (hkN : op.rank ≤ N)
    {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpq : (1 < p ∧ p < q) ∨ (0 < q ∧ q < p ∧ p < 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u)
    (hunonneg : ∀ x, 0 ≤ u x) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) (powTransform p q u) ∧
    (∀ x, 0 ≤ powTransform p q u x) ∧
    (∀ x, u x = 0 → powTransform p q u x = 0) := by
  have hpq' : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1) := by
    rcases hpq with h | ⟨_, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hβ := powTransformExp_mem_Ioo hpq'
  have hα := powTransformScale_pos hpq'
  refine ⟨⟨memGrowthSpaceOn_powTransform hpq' hu.1 hunonneg,
    lowerSemicontinuousOn_powTransform hpq' hu.2.1 hunonneg, ?_⟩, ?_, ?_⟩
  · intro x₀ hx₀ r hr hball φ hφ hφ0 hφle
    rcases eq_or_lt_of_le (hunonneg x₀) with hux₀ | hux₀
    · exact powTransform_viscosity_at_zero op hkN hs₀ hs₁ hpq hu.1 hu.2.2 hunonneg
        hx₀ hux₀.symm hr hball hφ hφ0 hφle
    · exact powTransform_viscosity_at_pos op hkN hs₀ hs₁ hpq' hu.1 hu.2.2 hunonneg
        hx₀ hux₀ hr hball hφ hφ0 hφle
  · intro x
    rw [powTransform_apply]
    exact mul_nonneg hα.le (Real.rpow_nonneg (hunonneg x) _)
  · intro x hx
    rw [powTransform_apply, hx, Real.zero_rpow hβ.1.ne', mul_zero]

end PowerTransform

end Papers.arxiv_2501_08657
