module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.TacklindUniqueness
public import Papers.arxiv_2501_18721.BlackScholesTacklind

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# CEV Tikhonov--Täcklind Uniqueness Classes (`α < 1` at `∞` and `α > 1` at `0⁺`)

Formalization of Sections 5.1 and 5.2 (Eq. (15) and the Section 5.2 growth bound) of Ekaterina A.
Ladykova and Olga S. Rozanova, *On non-uniqueness in the option valuation problem*
(`arXiv:2501.18721v1`), together with their cross-links to Section 6
(`Papers.arxiv_2501_18721.BlackScholesTacklind`):

1. **Kamynin--Khimchenko weight integral Eq. (15) (`cevTacklindG`)**:
   - Evaluation of $G(x) = \int_{s_0}^x s^{-\alpha}\,ds$ for $\alpha \ne 1$ and $\alpha = 1$, and
     exact divergence criterion $\lim_{x \to \infty} G(x) = \infty \iff \alpha \le 1$.
   - General Kamynin--Khimchenko weight uniqueness theorem (`cev_eq_of_kamynin_weight`) deriving
     $\alpha \le 1$ and uniqueness for arbitrary weights $g(s)^2 \ge s^{2\alpha}$ with
     $\int_{s_0}^\infty g(s)^{-1}\,ds = \infty$.
2. **CEV Täcklind uniqueness for $\alpha < 1$ as $x \to \infty$ (Section 5.1, Eq. (15))**:
   - Direct parabolic barrier comparison using
     $W(s, x) = \exp(A \lambda^2 s + \lambda x^{1-\alpha})$ and `tacklind_iter_abs_le` on
     `[x₀, ∞)`, yielding uniqueness for the First BVP on `[x₀, ∞)`, half-line uniform-$0^+$
     solutions, closed Cauchy solutions (`IsCEVClosedCauchySol`), and linear/polynomial payoffs.
3. **CEV Täcklind uniqueness for $\alpha > 1$ as $x \to 0^+$ (Section 5.2, `main.tex` L371--373)**:
   - Projective Kelvin inversion (`kelvinInvert`) reducing $\alpha > 1$ near $x = 0^+$ to
     dual exponent $2 - \alpha < 1$ near $+\infty$, yielding uniqueness on `(0, R]` for the First
     BVP and uniqueness on `(0, ∞)` when combined with sublinear growth as $x \to \infty$.

## Main declarations

- `Papers.arxiv_2501_18721.cevTacklindG`,
  `Papers.arxiv_2501_18721.cevTacklindG_eq_of_ne_one`,
  `Papers.arxiv_2501_18721.cevTacklindG_eq_one`,
  `Papers.arxiv_2501_18721.tendsto_cevTacklindG_atTop_iff`.
- `Papers.arxiv_2501_18721.HasCEVTacklindGrowthAtTopOn`,
  `Papers.arxiv_2501_18721.hasCEVTacklindGrowthAtTopOn_of_rpow_growth`,
  `Papers.arxiv_2501_18721.hasCEVTacklindGrowthAtTopOn_inv`,
  `Papers.arxiv_2501_18721.cev_abs_le_of_hasCEVTacklindGrowthAtTopOn`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_boundaryEq`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_tendsto_zero`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_closedCauchySol`,
  `Papers.arxiv_2501_18721.cev_eq_of_kamynin_weight`.
- `Papers.arxiv_2501_18721.HasCEVTacklindGrowthAtZeroOn`,
  `Papers.arxiv_2501_18721.hasCEVTacklindGrowthAtZeroOn_of_linearGrowth`,
  `Papers.arxiv_2501_18721.hasCEVTacklindGrowthAtZeroOn_self`,
  `Papers.arxiv_2501_18721.cev_abs_le_of_hasCEVTacklindGrowthAtZeroOn`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_boundaryEq`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_sublinear`.

## Source correspondence

- **Section 5.1** (Eq. (15), `main.tex` lines 348--364):
  `Papers.arxiv_2501_18721.cevTacklindG`,
  `Papers.arxiv_2501_18721.tendsto_cevTacklindG_atTop_iff`,
  `Papers.arxiv_2501_18721.HasCEVTacklindGrowthAtTopOn`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_boundaryEq`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_closedCauchySol`,
  `Papers.arxiv_2501_18721.cev_eq_of_kamynin_weight`.
- **Section 5.2** (growth bound at `main.tex` lines 368--373):
  `Papers.arxiv_2501_18721.HasCEVTacklindGrowthAtZeroOn`,
  `Papers.arxiv_2501_18721.cev_abs_le_of_hasCEVTacklindGrowthAtZeroOn`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_boundaryEq`,
  `Papers.arxiv_2501_18721.cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_sublinear`.

## Formalization Notes

None (see `NonUniqueness.lean` for counterexamples showing that the Section 5.2 bound near $x = 0^+$
alone requires right-endpoint or infinity-growth control for global uniqueness on $(0, \infty)$,
and that Eq. (15) for $\alpha < 1$ requires boundary data at $x = 0$).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory ParabolicPDE Set

/-! ### 1. Kamynin--Khimchenko Weight Integral Eq. (15) -/

/-- Kamynin--Khimchenko canonical integral weight $G(x) = \int_{s_0}^x s^{-\alpha}\,ds$ for
$g(s) = s^\alpha$ (`main.tex` lines 354, 359). -/
def cevTacklindG (α s₀ x : ℝ) : ℝ := ∫ s in s₀..x, s ^ (-α)

/-- Unfolding formula for `cevTacklindG`. -/
theorem cevTacklindG_def (α s₀ x : ℝ) :
    cevTacklindG α s₀ x = ∫ s in s₀..x, s ^ (-α) := by rfl

/-- Simp/grind unfolding formula for `cevTacklindG`. -/
@[simp, grind =]
theorem cevTacklindG_apply (α s₀ x : ℝ) :
    cevTacklindG α s₀ x = ∫ s in s₀..x, s ^ (-α) := by rfl

/-- Closed-form evaluation of `cevTacklindG` for $\alpha \ne 1$ and $0 < s_0 \le x$:
$\int_{s_0}^x s^{-\alpha}\,ds = \frac{x^{1 - \alpha} - s_0^{1 - \alpha}}{1 - \alpha}$. -/
theorem cevTacklindG_eq_of_ne_one {α s₀ x : ℝ} (hs₀ : 0 < s₀) (hx : s₀ ≤ x) (hα : α ≠ 1) :
    cevTacklindG α s₀ x = (x ^ (1 - α) - s₀ ^ (1 - α)) / (1 - α) := by
  have hnot : (0 : ℝ) ∉ uIcc s₀ x := by
    rw [uIcc_of_le hx]; exact fun h ↦ not_lt_of_ge h.1 hs₀
  have hne : -α ≠ -1 := fun h ↦ hα (by linarith)
  rw [cevTacklindG_def, integral_rpow (Or.inr ⟨hne, hnot⟩),
    show -α + 1 = 1 - α by ring]

/-- Closed-form evaluation of `cevTacklindG` for $\alpha = 1$ and $0 < s_0 \le x$:
$\int_{s_0}^x s^{-1}\,ds = \ln x - \ln s_0$. -/
theorem cevTacklindG_eq_one {s₀ x : ℝ} (hs₀ : 0 < s₀) (hx : s₀ ≤ x) :
    cevTacklindG 1 s₀ x = Real.log x - Real.log s₀ := by
  rw [cevTacklindG_def]
  have heq : EqOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (fun s : ℝ ↦ s⁻¹) (uIcc s₀ x) := fun s hs ↦ by
    rw [uIcc_of_le hx] at hs
    exact Real.rpow_neg_one s
  rw [intervalIntegral.integral_congr heq, integral_inv_of_pos hs₀ (hs₀.trans_le hx),
    Real.log_div (hs₀.trans_le hx).ne' hs₀.ne']

/-- Exact divergence criterion for `cevTacklindG`: for $s_0 > 0$,
$\int_{s_0}^x s^{-\alpha}\,ds \to +\infty$ as $x \to +\infty$ if and only if $\alpha \le 1$
(`main.tex` line 359). -/
theorem tendsto_cevTacklindG_atTop_iff {α s₀ : ℝ} (hs₀ : 0 < s₀) :
    Tendsto (cevTacklindG α s₀) atTop atTop ↔ α ≤ 1 := by
  constructor
  · intro htend
    by_contra! hgt
    set M : ℝ := s₀ ^ (1 - α) / (α - 1)
    have hle : ∀ᶠ x in atTop, cevTacklindG α s₀ x ≤ M := by
      filter_upwards [eventually_ge_atTop s₀] with x hx
      rw [cevTacklindG_eq_of_ne_one hs₀ hx hgt.ne']
      have hden : 0 < α - 1 := sub_pos.mpr hgt
      have hpos : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg (hs₀.trans_le hx).le _
      rw [show (x ^ (1 - α) - s₀ ^ (1 - α)) / (1 - α) =
          (s₀ ^ (1 - α) - x ^ (1 - α)) / (α - 1) by
        have h1 : 1 - α ≠ 0 := by linarith
        have h2 : α - 1 ≠ 0 := by linarith
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    obtain ⟨x, hx1, hx2⟩ := (hle.and (htend.eventually_gt_atTop M)).exists
    exact not_lt_of_ge hx1 hx2
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · refine ((Real.tendsto_log_atTop.atTop_add
        (tendsto_const_nhds (x := -Real.log s₀))).congr fun x ↦ ?_).congr'
        ((eventually_ge_atTop s₀).mono fun x hx ↦ (cevTacklindG_eq_one hs₀ hx).symm)
      exact (sub_eq_add_neg _ _).symm
    · have h1α : 0 < 1 - α := sub_pos.mpr hlt
      have ht := ((tendsto_rpow_atTop h1α).atTop_add
        (tendsto_const_nhds (x := -(s₀ ^ (1 - α))))).atTop_div_const h1α
      refine (ht.congr fun x ↦ ?_).congr'
        ((eventually_ge_atTop s₀).mono fun x hx ↦ (cevTacklindG_eq_of_ne_one hs₀ hx hlt.ne).symm)
      ring

/-! ### 2. Section 5.1: CEV Täcklind Uniqueness Class at $x \to \infty$ ($\alpha < 1$) -/

/-- Subcritical CEV Täcklind growth class as $x \to +\infty$ on $[0, T]$ (Eq. (15)):
$|U(t, x)| \le B \exp(x^{1-\alpha} h(x^{1-\alpha}))$ for $t \in [0, T]$ and $x \ge 1$. -/
def HasCEVTacklindGrowthAtTopOn (α : ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ),
    |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))

/-- Unfolding formula for `HasCEVTacklindGrowthAtTopOn`. -/
theorem hasCEVTacklindGrowthAtTopOn_def (α : ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasCEVTacklindGrowthAtTopOn α U T h =
      (∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ),
        |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) := by rfl

/-- Characterization of `HasCEVTacklindGrowthAtTopOn`. -/
@[simp, grind =]
theorem hasCEVTacklindGrowthAtTopOn_iff {α : ℝ} {U : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasCEVTacklindGrowthAtTopOn α U T h ↔
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ),
        |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) := Iff.rfl

/-- Difference of two functions in `HasCEVTacklindGrowthAtTopOn α · T h` lies in the same class. -/
theorem HasCEVTacklindGrowthAtTopOn.sub {α : ℝ} {U V : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hU : HasCEVTacklindGrowthAtTopOn α U T h) (hV : HasCEVTacklindGrowthAtTopOn α V T h) :
    HasCEVTacklindGrowthAtTopOn α (fun t x ↦ U t x - V t x) T h := by
  obtain ⟨B₁, hB₁, h1⟩ := hU; obtain ⟨B₂, hB₂, h2⟩ := hV
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun t ht x hx ↦ ?_⟩
  rw [add_mul]
  exact (abs_sub (U t x) (V t x)).trans (add_le_add (h1 t ht x hx) (h2 t ht x hx))

/-- Non-vacuity witness for `HasCEVTacklindGrowthAtTopOn`: the inverse profile `(t, x) ↦ x⁻¹`
belongs to `HasCEVTacklindGrowthAtTopOn α · T (fun _ ↦ 1)` even though it blows up as
`x → 0⁺`, showing the `[1, ∞)` growth class decouples from behavior near `0⁺`. -/
theorem hasCEVTacklindGrowthAtTopOn_inv (α T : ℝ) :
    HasCEVTacklindGrowthAtTopOn α (fun _ x ↦ x⁻¹) T (fun _ ↦ (1 : ℝ)) := by
  refine ⟨1, zero_le_one, fun _ _ x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hexp : 1 ≤ Real.exp (x ^ (1 - α) * (1 : ℝ)) :=
    Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hx_pos.le _) zero_le_one)
  rw [abs_of_pos (inv_pos.mpr hx_pos), one_mul]
  exact (inv_le_one_of_one_le₀ hx).trans hexp

private lemma rpow_le_factorial_mul_exp (p : ℝ) (hp : 0 < p) :
    ∀ x > 0, x ≤ ((Nat.ceil p⁻¹).factorial : ℝ) * Real.exp (x ^ p) := by
  intro x hx
  set u : ℝ := x ^ p
  have hu : 0 ≤ u := Real.rpow_nonneg hx.le p
  set n : ℕ := Nat.ceil p⁻¹
  have hfac_ge : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rcases le_or_gt u 1 with hu1 | hu1
  · have hx1 : x ≤ 1 := by
      have h1 : x = u ^ p⁻¹ := by
        rw [show u ^ p⁻¹ = (x ^ p) ^ p⁻¹ from rfl, ← Real.rpow_mul hx.le,
          mul_inv_cancel₀ hp.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_one hu hu1 (by positivity)
    exact hx1.trans (one_le_mul_of_one_le_of_one_le hfac_ge (Real.one_le_exp hu))
  · have hx_le : x ≤ u ^ n := by
      have h1 : x = u ^ p⁻¹ := by
        rw [show u ^ p⁻¹ = (x ^ p) ^ p⁻¹ from rfl, ← Real.rpow_mul hx.le,
          mul_inv_cancel₀ hp.ne', Real.rpow_one]
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil p⁻¹)
    have hpow : u ^ n / (n.factorial : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu n
    exact hx_le.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp hpow |>.trans_eq
      (mul_comm _ _))

/-- Any polynomial growth bound `A + B * x ^ k` ($k \ge 0$) on $[1, \infty)$ belongs to
`HasCEVTacklindGrowthAtTopOn α · T (fun _ ↦ 1)` whenever $\alpha < 1$. -/
theorem hasCEVTacklindGrowthAtTopOn_of_rpow_growth {α T A B k : ℝ} {U : ℝ → ℝ → ℝ}
    (hα : α < 1) (hk : 0 ≤ k)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ), |U t x| ≤ A + B * x ^ k) :
    HasCEVTacklindGrowthAtTopOn α U T (fun _ ↦ (1 : ℝ)) := by
  have hp : 0 < 1 - α := sub_pos.mpr hα
  have hA : 0 ≤ max A 0 := le_max_right _ _
  have hB : 0 ≤ max B 0 := le_max_right _ _
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · refine ⟨max A 0 + max B 0, by positivity, fun t ht x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hUtx : |U t x| ≤ A + B := by
      have hU' := hU t ht x hx
      rwa [Real.rpow_zero, mul_one] at hU'
    have h1 := hUtx.trans (add_le_add (le_max_left A 0) (le_max_left B 0))
    have hexp : 1 ≤ Real.exp (x ^ (1 - α) * 1) :=
      Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hx_pos.le _) zero_le_one)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hexp)
  · set q : ℝ := (1 - α) / k
    have hq : 0 < q := div_pos hp hk_pos
    set Cfac : ℝ := ((Nat.ceil q⁻¹).factorial : ℝ)
    refine ⟨max A 0 + max B 0 * Cfac, by positivity, fun t ht x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hxk : x ^ k ≤ Cfac * Real.exp (x ^ (1 - α)) := by
      have h := rpow_le_factorial_mul_exp q hq (x ^ k) (Real.rpow_pos_of_pos hx_pos k)
      rwa [← Real.rpow_mul hx_pos.le,
        show k * ((1 - α) / k) = 1 - α by field_simp [hk_pos.ne']] at h
    have hexp1 : 1 ≤ Real.exp (x ^ (1 - α) * 1) :=
      Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hx_pos.le _) zero_le_one)
    calc |U t x| ≤ max A 0 + max B 0 * x ^ k :=
          (hU t ht x hx).trans (add_le_add (le_max_left _ _)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx_pos k).le))
      _ ≤ max A 0 * Real.exp (x ^ (1 - α) * 1) +
            max B 0 * (Cfac * Real.exp (x ^ (1 - α) * 1)) := by
          refine add_le_add (le_mul_of_one_le_right hA hexp1)
            (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hxk) hB)
      _ = (max A 0 + max B 0 * Cfac) * Real.exp (x ^ (1 - α) * 1) := by ring

private def cevRpowBarrier (A lam p s x : ℝ) : ℝ :=
  Real.exp (A * lam ^ 2 * s + lam * x ^ p)

private lemma hasDerivAt_cevRpowBarrier_time (A lam p s x : ℝ) :
    HasDerivAt (fun τ ↦ cevRpowBarrier A lam p τ x)
      (A * lam ^ 2 * cevRpowBarrier A lam p s x) s :=
  (((Real.hasDerivAt_exp _).comp s (by
    simpa using ((hasDerivAt_id' s).const_mul (A * lam ^ 2)).add_const
      (lam * x ^ p))).congr_deriv (by simp only [cevRpowBarrier]; ring))

private lemma hasDerivAt_cevRpowBarrier_space {A lam p s x : ℝ} (hx : 0 < x) :
    HasDerivAt (cevRpowBarrier A lam p s)
      (cevRpowBarrier A lam p s x * (lam * p * x ^ (p - 1))) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ A * lam ^ 2 * s + lam * y ^ p)
      (lam * p * x ^ (p - 1)) x := by
    simpa [mul_assoc] using
      (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul lam).const_add
        (A * lam ^ 2 * s))
  exact ((Real.hasDerivAt_exp _).comp x hp).congr_deriv (by simp only [cevRpowBarrier])

private lemma hasDerivAt_deriv_cevRpowBarrier_space {A lam p s x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (cevRpowBarrier A lam p s))
      (cevRpowBarrier A lam p s x *
        ((lam * p * x ^ (p - 1)) ^ 2 + lam * p * (p - 1) * x ^ (p - 2))) x := by
  have hev : deriv (cevRpowBarrier A lam p s) =ᶠ[𝓝 x]
      fun y ↦ cevRpowBarrier A lam p s y * (lam * p * y ^ (p - 1)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      (hasDerivAt_cevRpowBarrier_space hy).deriv
  have h1 := hasDerivAt_cevRpowBarrier_space (A := A) (lam := lam) (p := p) (s := s) hx
  have h2 : HasDerivAt (fun y : ℝ ↦ lam * p * y ^ (p - 1))
      (lam * p * (p - 1) * x ^ (p - 2)) x := by
    have hpow := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul (lam * p)
    refine hpow.congr_deriv ?_
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  exact ((h1.mul h2).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma cevRpowBarrier_pde_le {σ α lam s x x₀ : ℝ}
    (hα : α < 1) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hlam : 1 ≤ lam) :
    let p : ℝ := 1 - α
    let A : ℝ := (1 / 2 : ℝ) * σ ^ 2 * (p ^ 2 + p * max (p - 1) 0 * x₀ ^ (-p))
    (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * α) * deriv (deriv (cevRpowBarrier A lam p s)) x ≤
      deriv (fun τ ↦ cevRpowBarrier A lam p τ x) s := by
  intro p A
  have hp : 0 < p := sub_pos.mpr hα
  have hx_pos : 0 < x := hx₀.trans_le hx
  rw [(hasDerivAt_cevRpowBarrier_time A lam p s x).deriv,
    (hasDerivAt_deriv_cevRpowBarrier_space hx_pos).deriv]
  have hpow1 : x ^ (2 * α) * (x ^ (p - 1)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (x ^ (p - 1)) 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    have hexp : 2 * α + (p - 1) * ↑(2 : ℕ) = 0 := by simp only [p]; norm_num; ring
    rw [hexp, Real.rpow_zero]
  have hpow2 : x ^ (2 * α) * x ^ (p - 2) = x ^ (-p) := by
    rw [← Real.rpow_add hx_pos]; congr 1; simp only [p]; ring
  have hxp_le : x ^ (-p) ≤ x₀ ^ (-p) := by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hx₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx₀ p) (Real.rpow_le_rpow hx₀.le hx hp.le)
  have hterm : lam * p * (p - 1) * x ^ (-p) ≤ lam ^ 2 * (p * max (p - 1) 0 * x₀ ^ (-p)) := by
    calc lam * p * (p - 1) * x ^ (-p)
        ≤ lam * p * max (p - 1) 0 * x ^ (-p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by linarith) hp.le))
            (Real.rpow_nonneg hx_pos.le _)
      _ ≤ lam * p * max (p - 1) 0 * x₀ ^ (-p) :=
          mul_le_mul_of_nonneg_left hxp_le
            (mul_nonneg (mul_nonneg (by linarith) hp.le) (le_max_right _ _))
      _ ≤ lam ^ 2 * (p * max (p - 1) 0 * x₀ ^ (-p)) := by
          have hlam2 : lam ≤ lam ^ 2 := by nlinarith
          have hnn : 0 ≤ p * max (p - 1) 0 * x₀ ^ (-p) := by positivity
          calc lam * p * max (p - 1) 0 * x₀ ^ (-p)
              = lam * (p * max (p - 1) 0 * x₀ ^ (-p)) := by ring
            _ ≤ lam ^ 2 * (p * max (p - 1) 0 * x₀ ^ (-p)) :=
                mul_le_mul_of_nonneg_right hlam2 hnn
  have hlhs_eq : (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * α) *
      (cevRpowBarrier A lam p s x *
        ((lam * p * x ^ (p - 1)) ^ 2 + lam * p * (p - 1) * x ^ (p - 2))) =
      cevRpowBarrier A lam p s x *
        ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p))) := by
    calc (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * α) *
          (cevRpowBarrier A lam p s x *
            ((lam * p * x ^ (p - 1)) ^ 2 + lam * p * (p - 1) * x ^ (p - 2)))
        = cevRpowBarrier A lam p s x * ((1 / 2 : ℝ) * σ ^ 2 *
            (lam ^ 2 * p ^ 2 * (x ^ (2 * α) * (x ^ (p - 1)) ^ 2) +
              lam * p * (p - 1) * (x ^ (2 * α) * x ^ (p - 2)))) := by ring
      _ = cevRpowBarrier A lam p s x *
            ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p))) := by
          rw [hpow1, hpow2, mul_one]
  rw [hlhs_eq]
  have hbar_nn : 0 ≤ cevRpowBarrier A lam p s x := (Real.exp_pos _).le
  have hineq : (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p)) ≤
      A * lam ^ 2 := by
    have h1 : lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p) ≤
        lam ^ 2 * p ^ 2 + lam ^ 2 * (p * max (p - 1) 0 * x₀ ^ (-p)) := add_le_add le_rfl hterm
    calc (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p))
        ≤ (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam ^ 2 * (p * max (p - 1) 0 * x₀ ^ (-p))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A * lam ^ 2 := by dsimp only [A]; ring
  calc cevRpowBarrier A lam p s x *
        ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 * p ^ 2 + lam * p * (p - 1) * x ^ (-p)))
      ≤ cevRpowBarrier A lam p s x * (A * lam ^ 2) := mul_le_mul_of_nonneg_left hineq hbar_nn
    _ = A * lam ^ 2 * cevRpowBarrier A lam p s x := by ring

/-- **Unified Section 5.1 barrier bound (`α < 1`, `x ≥ x₀ > 0`)**: if `w` solves the
zero-initial-data CEV Cauchy problem on `[0, T] × (0, ∞)` with `|w(t, x₀)| ≤ M_init` along
`x = x₀` and exponential growth `|w(t, x)| ≤ B exp(x^(1-α) h(x^(1-α)))` for `x ≥ x₀` with a
Täcklind function `h`, then `|w(t, x)| ≤ M_init` on `[0, T] × [x₀, ∞)`. -/
theorem cev_abs_le_of_hasCEVTacklindGrowthAtTopOn {σ α T x₀ M_init B : ℝ}
    {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hx₀ : 0 < x₀) (hB : 0 ≤ B)
    (hh : IsTacklindFunction h) (hw : IsCEVCauchySol σ α T (fun _ ↦ 0) w)
    (hleft : ∀ t ∈ Set.Icc 0 T, |w t x₀| ≤ M_init)
    (hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ x₀,
      |w t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ x₀, |w t x| ≤ M_init := by
  obtain ⟨hw_cont, hw_pde, hw_init⟩ := isCEVCauchySol_iff.mp hw
  set p : ℝ := 1 - α
  have hp : 0 < p := sub_pos.mpr hα
  set A : ℝ := (1 / 2 : ℝ) * σ ^ 2 * (p ^ 2 + p * max (p - 1) 0 * x₀ ^ (-p))
  have hA : 0 < A := by positivity
  set rMin : ℝ := max 1 (x₀ ^ p + 1)
  have hrMin : 1 ≤ rMin := le_max_left _ _
  have hlt : ∀ t₀ ∈ Set.Ico 0 T, ∀ x ≥ x₀, |w t₀ x| ≤ M_init := by
    intro t₀ ht₀ x hx
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · have h0 : |w 0 x| = 0 := by rw [hw_init x (hx₀.trans_le hx), abs_zero]
      have hM : 0 ≤ M_init := (abs_nonneg _).trans (hleft 0 ⟨le_rfl, ht₀.2.le⟩)
      linarith
    refine tacklind_iter_abs_le (w := w) (h := h)
      (I := fun r ↦ Set.Icc x₀ ((max r 0) ^ (1 / p)))
      hh ht₀_pos hrMin (by positivity : 0 < 1 / (32 * A)) (by norm_num : (0 : ℝ) < 3 / 2) hB
      (fun r₁ r₂ hr y hy ↦ ⟨hy.1, hy.2.trans
        (Real.rpow_le_rpow (le_max_right r₁ 0) (max_le_max hr le_rfl) (by positivity))⟩)
      (fun r hr y hy ↦ by
        have hy0 : 0 < y := hx₀.trans_le hy.1
        have hM : 0 ≤ M_init := (abs_nonneg _).trans (hleft 0 ⟨le_rfl, ht₀.1.trans ht₀.2.le⟩)
        simpa [hw_init y hy0] using hM)
      ⟨max rMin (x ^ p), le_max_left _ _, hx, by
        calc x = (x ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (hx₀.trans_le hx).le, mul_one_div_cancel hp.ne', Real.rpow_one]
          _ ≤ (max rMin (x ^ p)) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (hx₀.trans_le hx).le _) (le_max_right _ _)
                (by positivity)
          _ = (max (max rMin (x ^ p)) 0) ^ (1 / p) := by
              rw [max_eq_left ((zero_le_one.trans hrMin).trans (le_max_left _ _))]⟩
      ?_
    intro r M₀ t_k δ hr hM₀ ht_k hδ_pos hδ_le htk_le hinit y hy
    have hr_pos : 0 < r := zero_lt_one.trans_le (hrMin.trans hr)
    have hrx₀ : x₀ ^ p < r := by
      have h1 : x₀ ^ p + 1 ≤ r := (le_max_right 1 (x₀ ^ p + 1)).trans hr
      linarith
    set R : ℝ := (2 * r) ^ (1 / p)
    have hRp : R ^ p = 2 * r := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have hx₀_lt_R : x₀ < R := by
      rw [← Real.rpow_lt_rpow_iff hx₀.le (Real.rpow_nonneg (by positivity) _) hp, hRp]
      linarith
    set lam : ℝ := 4 * max (h (2 * r)) 1
    have hM_ge : 1 ≤ max (h (2 * r)) 1 := le_max_right _ _
    have hlam_ge4 : 4 ≤ lam := by simp only [lam]; linarith
    set C : ℝ := B * Real.exp (-(3 / 4 : ℝ) * lam * (2 * r))
    have hC : 0 ≤ C := by positivity
    have hb_cont : ContinuousOn (Function.uncurry (cevRpowBarrier A lam p))
        (Set.Icc 0 δ ×ˢ Set.Icc x₀ R) :=
      Real.continuous_exp.continuousOn.comp
        ((continuousOn_const.mul continuousOn_fst).add
          (continuousOn_const.mul (continuousOn_snd.rpow_const fun _ hp' ↦
            Or.inl (hx₀.trans_le hp'.2.1).ne'))) (mapsTo_univ _ _)
    have hright : ∀ s ∈ Set.Icc 0 δ, |w (t_k + s) R| ≤ C * cevRpowBarrier A lam p s R + M₀ := by
      intro s hs
      have hts_mem : t_k + s ∈ Set.Icc 0 T :=
        ⟨by linarith [hs.1], (by linarith [hs.2] : t_k + s ≤ t₀).trans ht₀.2.le⟩
      have hM₀_nn : 0 ≤ M₀ :=
        ((abs_nonneg _).trans (hleft 0 ⟨le_rfl, ht₀.1.trans ht₀.2.le⟩)).trans hM₀
      have hbd := hgrowth _ hts_mem R hx₀_lt_R.le
      rw [hRp] at hbd
      have harg : (2 * r) * h (2 * r) ≤ (1 / 4 : ℝ) * lam * (2 * r) := by
        rw [mul_comm ((1 / 4 : ℝ) * lam) (2 * r),
          show (1 / 4 : ℝ) * lam = max (h (2 * r)) 1 by simp only [lam]; ring]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hbar_ge : Real.exp (lam * (2 * r)) ≤ cevRpowBarrier A lam p s R := by
        rw [cevRpowBarrier, hRp]
        exact Real.exp_le_exp.mpr (le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg hA.le (sq_nonneg _)) hs.1))
      have hCbar : B * Real.exp ((1 / 4 : ℝ) * lam * (2 * r)) ≤
          C * cevRpowBarrier A lam p s R := by
        have hid : B * Real.exp ((1 / 4 : ℝ) * lam * (2 * r)) = C * Real.exp (lam * (2 * r)) := by
          simp only [C, mul_assoc, ← Real.exp_add]; ring_nf
        exact hid ▸ mul_le_mul_of_nonneg_left hbar_ge hC
      linarith [hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hB)]
    have hside := cev_abs_le_barrier (w := w) (B_bar := cevRpowBarrier A lam p)
      hδ_pos hx₀_lt_R hx₀.le hC ht_k (htk_le.trans_lt ht₀.2)
      (hw_cont.mono (prod_mono le_rfl fun _ hx' ↦ hx₀.trans_le hx'.1)) hw_pde
      hb_cont
      (fun s _ z _ ↦ (hasDerivAt_cevRpowBarrier_time A lam p s z).differentiableAt)
      (fun s _ z hz ↦ (hasDerivAt_cevRpowBarrier_space (hx₀.trans hz.1)).differentiableAt)
      (fun s _ z hz ↦ (hasDerivAt_deriv_cevRpowBarrier_space (hx₀.trans hz.1)).differentiableAt)
      (fun _ _ z hz ↦ cevRpowBarrier_pde_le hα hx₀ hz.1.le (by linarith : 1 ≤ lam))
      (fun z hz ↦ hinit z ⟨hz.1, hz.2.trans_eq (by rw [max_eq_left (by linarith)])⟩)
      (fun z _ ↦ (Real.exp_pos _).le)
      (fun s hs ↦ by
        have hts_mem : t_k + s ∈ Set.Icc 0 T :=
          ⟨by linarith [hs.1], (by linarith [hs.2] : t_k + s ≤ t₀).trans ht₀.2.le⟩
        have hbar : 0 ≤ C * cevRpowBarrier A lam p s x₀ := mul_nonneg hC (Real.exp_pos _).le
        linarith [hleft _ hts_mem])
      hright
    have hy_le_rp : y ≤ r ^ (1 / p) := hy.2.trans_eq (by rw [max_eq_left hr_pos.le])
    have hy' : y ∈ Set.Icc x₀ R :=
      ⟨hy.1, hy_le_rp.trans (Real.rpow_le_rpow hr_pos.le (by linarith) (by positivity))⟩
    have hres := hside δ ⟨hδ_pos.le, le_rfl⟩ y hy'
    have htime_ineq : A * lam ^ 2 * δ ≤ (1 / 16 : ℝ) * lam * (2 * r) := by
      calc A * lam ^ 2 * δ
          ≤ A * lam ^ 2 * ((1 / (32 * A)) * (r / max (h (2 * r)) 1)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = (1 / 16 : ℝ) * lam * (2 * r) := by
            simp only [lam]; field_simp [hA.ne', (zero_lt_one.trans_le hM_ge).ne']; ring
    have hyp_le : lam * y ^ p ≤ (1 / 2 : ℝ) * lam * (2 * r) := by
      have h1 : y ^ p ≤ r := by
        calc y ^ p ≤ (r ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (hx₀.trans_le hy.1).le hy_le_rp hp.le
          _ = r := by rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      nlinarith
    have hCbar_y : C * cevRpowBarrier A lam p δ y ≤ 2 * B * Real.exp (-(3 / 2 : ℝ) * r) := by
      have h1 : C * cevRpowBarrier A lam p δ y ≤
          B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r)) := by
        rw [cevRpowBarrier]
        calc C * Real.exp (A * lam ^ 2 * δ + lam * y ^ p)
            ≤ C * Real.exp ((1 / 16 : ℝ) * lam * (2 * r) + (1 / 2 : ℝ) * lam * (2 * r)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add htime_ineq hyp_le)) hC
          _ = B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r)) := by
              simp only [C, mul_assoc, ← Real.exp_add]; ring_nf
      have h2 : -(3 / 16 : ℝ) * lam * (2 * r) ≤ -(3 / 2 : ℝ) * r := by nlinarith
      exact h1.trans (by
        calc B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r))
            ≤ B * Real.exp (-(3 / 2 : ℝ) * r) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hB
          _ ≤ 2 * B * Real.exp (-(3 / 2 : ℝ) * r) := by
              have hexp := Real.exp_pos (-(3 / 2 : ℝ) * r); nlinarith)
    linarith
  intro t ht x hx
  rcases ht.2.lt_or_eq with ht_lt | rfl
  · exact hlt t ⟨ht.1, ht_lt⟩ x hx
  · rcases ht.1.eq_or_lt with h0 | hT
    · have hM : 0 ≤ M_init := (abs_nonneg _).trans (hleft 0 ⟨le_rfl, ht.1.trans ht.2⟩)
      rw [← h0, hw_init x (hx₀.trans_le hx), abs_zero]; exact hM
    have hcw : ContinuousWithinAt (fun s ↦ w s x) (Set.Ico 0 t) t :=
      (((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, hx₀.trans_le hx⟩)) t ht).mono Ico_subset_Icc_self
    have hle_c : w t x ≤ M_init := hcw.closure_le (by rw [closure_Ico hT.ne]; exact ht)
      continuousWithinAt_const fun s hs ↦ (abs_le.mp (hlt s hs x hx)).2
    have hge_c : -M_init ≤ w t x := (continuousWithinAt_const (x := t) (s := Set.Ico 0 t)
      (b := -M_init)).closure_le (by rw [closure_Ico hT.ne]; exact ht) hcw
      fun s hs ↦ (abs_le.mp (hlt s hs x hx)).1
    exact abs_le.mpr ⟨hge_c, hle_c⟩

private lemma exists_abs_le_on_Icc_prod {w : ℝ → ℝ → ℝ} {T a b : ℝ} (ha : 0 < a)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.Ioi 0)) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a b, |w t x| ≤ M := by
  have hsub : Set.Icc 0 T ×ˢ Set.Icc a b ⊆ Set.Icc 0 T ×ˢ Set.Ioi 0 :=
    Set.prod_mono_right fun _ hx ↦ ha.trans_le hx.1
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |w p.1 p.2|) (Set.Icc 0 T ×ˢ Set.Icc a b) :=
    (hw_cont.mono hsub).abs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht x hx ↦
    (hM₀ ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left _ _)⟩

private lemma hasCEVTacklindGrowthAtTopOn_extend {α T x₀ B : ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hB : 0 ≤ B) (hh : IsTacklindFunction h)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.Ioi 0))
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ),
      |w t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) :
    ∃ B', 0 ≤ B' ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ≥ x₀,
      |w t x| ≤ B' * Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) := by
  obtain ⟨M, _, hM_bd⟩ := exists_abs_le_on_Icc_prod (b := (1 : ℝ)) hx₀ hw_cont
  refine ⟨max B M, le_max_of_le_left hB, fun t ht x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hx_pos : 0 < x := hx₀.trans_le hx
    have hr_nn : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hx_pos.le _
    have hexp : 1 ≤ Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) :=
      Real.one_le_exp (mul_nonneg hr_nn ((isTacklindFunction_iff.mp hh).1 _ hr_nn))
    exact (hM_bd t ht x ⟨hx, hx1⟩).trans
      ((le_max_right B M).trans (le_mul_of_one_le_right (le_max_of_le_left hB) hexp))
  · exact (hbd t ht x hx1.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left B M) (Real.exp_pos _).le)

/-- **First BVP Täcklind uniqueness on `[x₀, ∞)` for `α < 1`** (Section 5.1, Eq. (15)): two
classical CEV Cauchy solutions coinciding along `x = x₀` (`0 < x₀`) and belonging to
`HasCEVTacklindGrowthAtTopOn α · T h` coincide on `[0, T] × [x₀, ∞)`. -/
theorem cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_boundaryEq {σ α T x₀ : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hx₀ : 0 < x₀) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtTopOn α U T h) (hVg : HasCEVTacklindGrowthAtTopOn α V T h)
    (hbdry : ∀ t ∈ Set.Icc 0 T, U t x₀ = V t x₀) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ x₀, U t x = V t x := by
  have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  obtain ⟨B, hB, hbd⟩ := hUg.sub hVg
  obtain ⟨B', hB', hbd'⟩ :=
    hasCEVTacklindGrowthAtTopOn_extend hx₀ hB hh (isCEVCauchySol_iff.mp hdiff).1 hbd
  have hzero := cev_abs_le_of_hasCEVTacklindGrowthAtTopOn hσ hα hx₀ hB' hh hdiff
    (fun t ht ↦ by rw [hbdry t ht, sub_self, abs_zero]) hbd'
  exact fun t ht x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hzero t ht x hx))

/-- **Half-line Täcklind uniqueness for `α < 1` under uniform-$0^+$ boundary equality**: two
classical CEV Cauchy solutions in `HasCEVTacklindGrowthAtTopOn α · T h` whose difference vanishes
uniformly in `t ∈ [0, T]` as `x → 0⁺` coincide on `[0, T] × (0, ∞)`. -/
theorem cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_tendsto_zero {σ α T : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtTopOn α U T h) (hVg : HasCEVTacklindGrowthAtTopOn α V T h)
    (hzero : ∀ ε > 0, ∃ x₀ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₀, |U t x - V t x| ≤ ε) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  obtain ⟨B, hB, hbd⟩ := hUg.sub hVg
  intro t ht x hx
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (abs_nonneg _)))
  obtain ⟨x₁, hx₁, hx₁_bd⟩ := hzero ε hε
  set x₀ : ℝ := min (x₁ / 2) x
  have hx₀ : 0 < x₀ := lt_min (half_pos hx₁) hx
  have hx₀_lt : x₀ ∈ Set.Ioo 0 x₁ :=
    ⟨hx₀, (min_le_left _ _).trans_lt (half_lt_self hx₁)⟩
  obtain ⟨B', hB', hbd'⟩ :=
    hasCEVTacklindGrowthAtTopOn_extend hx₀ hB hh (isCEVCauchySol_iff.mp hdiff).1 hbd
  have hstep := cev_abs_le_of_hasCEVTacklindGrowthAtTopOn hσ hα hx₀ hB' hh hdiff
    (fun s hs ↦ hx₁_bd s hs x₀ hx₀_lt) hbd'
  linarith [hstep t ht x (min_le_right _ _)]

/-- **Closed half-line Täcklind uniqueness for `α < 1` (Eq. (15))**: two closed-half-line
classical CEV Cauchy solutions coinciding at `x = 0` and belonging to
`HasCEVTacklindGrowthAtTopOn α · T h` coincide on `[0, T] × [0, ∞)`. -/
theorem cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_closedCauchySol {σ α T : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hh : IsTacklindFunction h)
    (hU : IsCEVClosedCauchySol σ α T Φ U) (hV : IsCEVClosedCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtTopOn α U T h) (hVg : HasCEVTacklindGrowthAtTopOn α V T h)
    (hbdry : ∀ t ∈ Set.Icc 0 T, U t 0 = V t 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ 0, U t x = V t x := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht; linarith [ht.1, ht.2]
  have hzero : ∀ ε > 0, ∃ x₀ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₀, |U t x - V t x| ≤ ε := by
    intro ε hε
    have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2 - V p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
      ((isCEVClosedCauchySol_iff.mp hU).1.sub (isCEVClosedCauchySol_iff.mp hV).1).mono
        (prod_mono le_rfl (Icc_subset_Ici_self))
    have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2 - V p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_sub
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht x hx ↦ ?_⟩
    have hx_mem : (t, x) ∈ Set.Icc 0 T ×ˢ Set.Icc 0 1 :=
      ⟨ht, hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
    have h0_mem : (t, (0 : ℝ)) ∈ Set.Icc 0 T ×ˢ Set.Icc 0 1 := ⟨ht, le_rfl, zero_le_one⟩
    have hdist : dist (t, x) (t, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hx.1, max_eq_right hx.1.le]
      exact hx.2.trans_le (min_le_left _ _)
    have hdiff := hδ_le (t, x) hx_mem (t, (0 : ℝ)) h0_mem hdist
    rw [Real.dist_eq, hbdry t ht, sub_self, sub_zero] at hdiff
    exact hdiff.le
  have hpos := cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_tendsto_zero hσ hα hh
    hU.toIsCEVCauchySol hV.toIsCEVCauchySol hUg hVg hzero
  intro t ht x hx
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact hbdry t ht
  · exact hpos t ht x hx_pos

private lemma isTacklindFunction_add_const {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {c : ℝ} (hc : 0 ≤ c) :
    IsTacklindFunction (fun r ↦ h r + c) := by
  obtain ⟨hh_nn, hh_mono, hh_tend⟩ := isTacklindFunction_iff.mp hh
  have hnonneg : ∀ r, 0 ≤ r → 0 ≤ h r + c := fun r hr ↦ add_nonneg (hh_nn r hr) hc
  have hmono : MonotoneOn (fun r ↦ h r + c) (Set.Ici 0) :=
    fun _ hx _ hy hxy ↦ by linarith [hh_mono hx hy hxy]
  refine isTacklindFunction_of_tendsto_integral hnonneg hmono zero_le_one ?_
  set g : ℝ → ℝ := fun r ↦ (max (h r) 1)⁻¹
  set g₁ : ℝ → ℝ := fun r ↦ (max (h r + c) 1)⁻¹
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    inv_anti₀ (by positivity : 0 < max (h x) 1) (max_le_max (hh_mono hx hy hxy) le_rfl)
  have hg₁_anti : AntitoneOn g₁ (Set.Ici 0) := fun x hx y hy hxy ↦
    inv_anti₀ (by positivity : 0 < max (h x + c) 1) (max_le_max (hmono hx hy hxy) le_rfl)
  refine tendsto_atTop_mono' atTop ?_
    (hh_tend.const_mul_atTop (inv_pos.mpr (by linarith : 0 < 1 + c)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hint_l : IntervalIntegrable (fun r ↦ (1 + c)⁻¹ * g r) MeasureTheory.volume 1 R :=
    ((hg_anti.mono fun r hr ↦ by
      rw [uIcc_of_le hR] at hr; exact zero_le_one.trans hr.1).intervalIntegrable).const_mul _
  have hint_r : IntervalIntegrable g₁ MeasureTheory.volume 1 R :=
    (hg₁_anti.mono fun r hr ↦ by
      rw [uIcc_of_le hR] at hr; exact zero_le_one.trans hr.1).intervalIntegrable
  have hmono_int : ∫ r in (1 : ℝ)..R, (1 + c)⁻¹ * g r ≤ ∫ r in (1 : ℝ)..R, g₁ r := by
    refine intervalIntegral.integral_mono_on hR hint_l hint_r fun r hr ↦ ?_
    have hr0 : 0 ≤ r := zero_le_one.trans hr.1
    have hmax_le : max (h r + c) 1 ≤ (1 + c) * max (h r) 1 := by
      have h1 : 1 ≤ max (h r) 1 := le_max_right _ _
      have h2 : h r ≤ max (h r) 1 := le_max_left _ _
      exact max_le (by nlinarith) (by nlinarith)
    rw [← mul_inv]
    exact inv_anti₀ (by positivity : 0 < max (h r + c) 1) hmax_le
  rwa [intervalIntegral.integral_const_mul] at hmono_int

private lemma isTacklindFunction_const_mul_comp {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {c : ℝ} (hc : 0 < c) :
    IsTacklindFunction (fun r ↦ c * h (c * r)) := by
  obtain ⟨hh_nn, hh_mono, hh_tend⟩ := isTacklindFunction_iff.mp hh
  have hnonneg : ∀ r, 0 ≤ r → 0 ≤ c * h (c * r) := fun r hr ↦
    mul_nonneg hc.le (hh_nn _ (by positivity))
  have hmono : MonotoneOn (fun r ↦ c * h (c * r)) (Set.Ici 0) := fun x hx y hy hxy ↦
    mul_le_mul_of_nonneg_left (hh_mono (mul_nonneg hc.le hx) (mul_nonneg hc.le hy)
      (mul_le_mul_of_nonneg_left hxy hc.le)) hc.le
  refine isTacklindFunction_of_tendsto_integral hnonneg hmono zero_le_one ?_
  set g : ℝ → ℝ := fun u ↦ (max (h u) 1)⁻¹
  set g₁ : ℝ → ℝ := fun r ↦ (max (c * h (c * r)) 1)⁻¹
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    inv_anti₀ (by positivity : 0 < max (h x) 1) (max_le_max (hh_mono hx hy hxy) le_rfl)
  have hg₁_anti : AntitoneOn g₁ (Set.Ici 0) := fun x hx y hy hxy ↦
    inv_anti₀ (by positivity : 0 < max (c * h (c * x)) 1) (max_le_max (hmono hx hy hxy) le_rfl)
  have hg_comp_anti : AntitoneOn (fun r ↦ (max c 1)⁻¹ * g (c * r)) (Set.Ici 0) :=
    fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
      (hg_anti (mul_nonneg hc.le hx) (mul_nonneg hc.le hy) (mul_le_mul_of_nonneg_left hxy hc.le))
      (by positivity)
  have hcomp_tend : Tendsto (fun R : ℝ ↦
      (max c 1)⁻¹ * c⁻¹ * ((∫ u in c..1, g u) + ∫ u in (1 : ℝ)..(c * R), g u)) atTop atTop :=
    (((tendsto_const_nhds (x := ∫ u in c..1, g u)).add_atTop
        (hh_tend.comp (tendsto_id.const_mul_atTop hc))).const_mul_atTop
      (by positivity : 0 < (max c 1)⁻¹ * c⁻¹))
  refine tendsto_atTop_mono' atTop ?_ hcomp_tend
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) c⁻¹)] with R hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hcR1 : 1 ≤ c * R := by
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * R := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR) hc.le
  have hint_l : IntervalIntegrable (fun r ↦ (max c 1)⁻¹ * g (c * r)) MeasureTheory.volume 1 R :=
    (hg_comp_anti.mono fun r hr ↦ by
      rw [uIcc_of_le hR1] at hr; exact zero_le_one.trans hr.1).intervalIntegrable
  have hint_r : IntervalIntegrable g₁ MeasureTheory.volume 1 R :=
    (hg₁_anti.mono fun r hr ↦ by
      rw [uIcc_of_le hR1] at hr; exact zero_le_one.trans hr.1).intervalIntegrable
  have hmono_int : ∫ r in (1 : ℝ)..R, (max c 1)⁻¹ * g (c * r) ≤ ∫ r in (1 : ℝ)..R, g₁ r := by
    refine intervalIntegral.integral_mono_on hR1 hint_l hint_r fun r hr ↦ ?_
    have hnn : 0 ≤ h (c * r) := hh_nn _ (mul_nonneg hc.le (zero_le_one.trans hr.1))
    have hmax_le : max (c * h (c * r)) 1 ≤ max c 1 * max (h (c * r)) 1 :=
      max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) hnn (by positivity))
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
    rw [← mul_inv]
    exact inv_anti₀ (by positivity : 0 < max (c * h (c * r)) 1) hmax_le
  have hg_c1 : IntervalIntegrable g MeasureTheory.volume c 1 :=
    (hg_anti.mono fun u hu ↦ by
      rcases Set.mem_uIcc.mp hu with ⟨hcu, _⟩ | ⟨h1u, _⟩
      · exact hc.le.trans hcu
      · exact zero_le_one.trans h1u).intervalIntegrable
  have hg_1cR : IntervalIntegrable g MeasureTheory.volume 1 (c * R) :=
    (hg_anti.mono fun u hu ↦ by
      rw [uIcc_of_le hcR1] at hu; exact zero_le_one.trans hu.1).intervalIntegrable
  have hlhs_eq : ∫ r in (1 : ℝ)..R, (max c 1)⁻¹ * g (c * r) =
      (max c 1)⁻¹ * c⁻¹ * ((∫ u in c..1, g u) + ∫ u in (1 : ℝ)..(c * R), g u) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hc.ne',
      smul_eq_mul, mul_one, ← intervalIntegral.integral_add_adjacent_intervals hg_c1 hg_1cR,
      mul_assoc]
  exact hlhs_eq ▸ hmono_int

private def bsHalfLineBarrier (σ s₀ lam s x : ℝ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * s + lam * Real.log (x / s₀))

private lemma hasDerivAt_bsHalfLineBarrier_time (σ s₀ lam s x : ℝ) :
    HasDerivAt (fun τ ↦ bsHalfLineBarrier σ s₀ lam τ x)
      ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * bsHalfLineBarrier σ s₀ lam s x) s :=
  (((Real.hasDerivAt_exp _).comp s (by
    simpa using ((hasDerivAt_id' s).const_mul ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2)).add_const
      (lam * Real.log (x / s₀)))).congr_deriv (by simp only [bsHalfLineBarrier]; ring))

private lemma hasDerivAt_bsHalfLineBarrier_space {σ s₀ lam s x : ℝ} (hs₀ : 0 < s₀) (hx : 0 < x) :
    HasDerivAt (bsHalfLineBarrier σ s₀ lam s)
      (bsHalfLineBarrier σ s₀ lam s x * (lam * x⁻¹)) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / s₀)) x⁻¹ x := by
    refine ((Real.hasDerivAt_log (div_pos hx hs₀).ne').comp x
      ((hasDerivAt_id' x).div_const s₀)).congr_deriv ?_
    have hne1 : x ≠ 0 := hx.ne'
    have hne2 : s₀ ≠ 0 := hs₀.ne'
    field_simp
  have harg : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * s + lam * Real.log (y / s₀))
      (lam * x⁻¹) x := by
    simpa using (hlog.const_mul lam).const_add ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * s)
  exact ((Real.hasDerivAt_exp _).comp x harg).congr_deriv (by simp only [bsHalfLineBarrier])

private lemma hasDerivAt_deriv_bsHalfLineBarrier_space {σ s₀ lam s x : ℝ}
    (hs₀ : 0 < s₀) (hx : 0 < x) :
    HasDerivAt (deriv (bsHalfLineBarrier σ s₀ lam s))
      (bsHalfLineBarrier σ s₀ lam s x * ((lam ^ 2 - lam) * (x ^ 2)⁻¹)) x := by
  have hev : deriv (bsHalfLineBarrier σ s₀ lam s) =ᶠ[𝓝 x]
      fun y ↦ bsHalfLineBarrier σ s₀ lam s y * (lam * y⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      (hasDerivAt_bsHalfLineBarrier_space hs₀ hy).deriv
  have h1 := hasDerivAt_bsHalfLineBarrier_space (σ := σ) (s₀ := s₀) (lam := lam) (s := s) hs₀ hx
  have h2 : HasDerivAt (fun y : ℝ ↦ lam * y⁻¹) (-(lam * (x ^ 2)⁻¹)) x := by
    simpa [mul_neg] using (hasDerivAt_inv hx.ne').const_mul lam
  refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq hev
  have hxne : x ≠ 0 := hx.ne'; field_simp; ring

private lemma bsHalfLineBarrier_pde_le {σ s₀ lam s x : ℝ} (hlam : 0 ≤ lam)
    (hs₀ : 0 < s₀) (hx : 0 < x) :
    (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * (1 : ℝ)) * deriv (deriv (bsHalfLineBarrier σ s₀ lam s)) x ≤
      deriv (fun τ ↦ bsHalfLineBarrier σ s₀ lam τ x) s := by
  rw [(hasDerivAt_bsHalfLineBarrier_time σ s₀ lam s x).deriv,
    (hasDerivAt_deriv_bsHalfLineBarrier_space hs₀ hx).deriv,
    show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hxne : x ≠ 0 := hx.ne'
  have hid : (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 *
      (bsHalfLineBarrier σ s₀ lam s x * ((lam ^ 2 - lam) * (x ^ 2)⁻¹)) =
      ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * bsHalfLineBarrier σ s₀ lam s x) -
        ((1 / 2 : ℝ) * σ ^ 2 * lam * bsHalfLineBarrier σ s₀ lam s x) := by
    field_simp
  have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * lam * bsHalfLineBarrier σ s₀ lam s x := by
    have hexp : 0 ≤ bsHalfLineBarrier σ s₀ lam s x := (Real.exp_pos _).le
    positivity
  linarith

private lemma bs_eq_zero_on_Ici_of_tacklind {σ T s₀ B : ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hs₀ : 0 < s₀) (hB : 0 ≤ B) (hh : IsTacklindFunction h)
    (hw : IsCEVCauchySol σ 1 T (fun _ ↦ 0) w)
    (hleft : ∀ t ∈ Set.Icc 0 T, w t s₀ = 0)
    (hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀,
      |w t x| ≤ B * Real.exp (Real.log (x / s₀) * h (Real.log (x / s₀)))) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀, w t x = 0 := by
  obtain ⟨hw_cont, hw_pde, hw_init⟩ := isCEVCauchySol_iff.mp hw
  have hlt : ∀ t₀ ∈ Set.Ico 0 T, ∀ x ≥ s₀, w t₀ x = 0 := by
    intro t₀ ht₀ x hx
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · exact hw_init x (hs₀.trans_le hx)
    refine tacklind_iter_abs_le_zero (w := w) (h := h) (I := fun r ↦ Set.Icc s₀ (s₀ * Real.exp r))
      hh ht₀_pos le_rfl (by positivity : 0 < 1 / (16 * σ ^ 2)) (by norm_num : (0 : ℝ) < 3 / 2) hB
      (fun _ _ hr _ hy ↦ ⟨hy.1, hy.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr)
        hs₀.le)⟩)
      (fun _ _ y hy ↦ hw_init y (hs₀.trans_le hy.1))
      ⟨max 1 (Real.log (x / s₀)), le_max_left _ _, hx, by
        calc x = s₀ * (x / s₀) := (mul_div_cancel₀ x hs₀.ne').symm
          _ = s₀ * Real.exp (Real.log (x / s₀)) := by
              rw [Real.exp_log (div_pos (hs₀.trans_le hx) hs₀)]
          _ ≤ s₀ * Real.exp (max 1 (Real.log (x / s₀))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right _ _)) hs₀.le⟩
      ?_
    intro r M₀ t_k δ hr hM₀ ht_k hδ_pos hδ_le htk_le hinit y hy
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    set R : ℝ := s₀ * Real.exp (2 * r)
    have hs₀_lt_R : s₀ < R := lt_mul_of_one_lt_right hs₀ (Real.one_lt_exp_iff.mpr (by linarith))
    have hlogR : Real.log (R / s₀) = 2 * r := by
      simp only [R, mul_div_cancel_left₀ _ hs₀.ne', Real.log_exp]
    set lam : ℝ := 4 * max (h (2 * r)) 1
    have hM_ge : 1 ≤ max (h (2 * r)) 1 := le_max_right _ _
    set C : ℝ := B * Real.exp (-(3 / 4 : ℝ) * lam * (2 * r))
    have hC : 0 ≤ C := by positivity
    have hb_cont : ContinuousOn (Function.uncurry (bsHalfLineBarrier σ s₀ lam))
        (Set.Icc 0 δ ×ˢ Set.Icc s₀ R) :=
      Real.continuous_exp.continuousOn.comp
        ((continuousOn_const.mul continuousOn_fst).add
          (continuousOn_const.mul ((continuousOn_snd.div_const s₀).log
            fun _ hp ↦ (div_pos (hs₀.trans_le hp.2.1) hs₀).ne'))) (mapsTo_univ _ _)
    have hright : ∀ s ∈ Set.Icc 0 δ,
        |w (t_k + s) R| ≤ C * bsHalfLineBarrier σ s₀ lam s R + M₀ := by
      intro s hs
      have hts_mem : t_k + s ∈ Set.Icc 0 T :=
        ⟨by linarith [hs.1], (by linarith [hs.2] : t_k + s ≤ t₀).trans ht₀.2.le⟩
      have hbd := hgrowth _ hts_mem R hs₀_lt_R.le
      rw [hlogR] at hbd
      have harg : (2 * r) * h (2 * r) ≤ (1 / 4 : ℝ) * lam * (2 * r) := by
        rw [mul_comm ((1 / 4 : ℝ) * lam) (2 * r),
          show (1 / 4 : ℝ) * lam = max (h (2 * r)) 1 by simp only [lam]; ring]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hbar_ge : Real.exp (lam * (2 * r)) ≤ bsHalfLineBarrier σ s₀ lam s R := by
        rw [bsHalfLineBarrier, hlogR]
        exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg (by positivity) hs.1))
      have hCbar : B * Real.exp ((1 / 4 : ℝ) * lam * (2 * r)) ≤
          C * bsHalfLineBarrier σ s₀ lam s R := by
        have hid : B * Real.exp ((1 / 4 : ℝ) * lam * (2 * r)) = C * Real.exp (lam * (2 * r)) := by
          simp only [C, mul_assoc, ← Real.exp_add]; ring_nf
        exact hid ▸ mul_le_mul_of_nonneg_left hbar_ge hC
      linarith [hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hB)]
    have hside := cev_abs_le_barrier (w := w) (B_bar := bsHalfLineBarrier σ s₀ lam)
      hδ_pos hs₀_lt_R hs₀.le hC ht_k (htk_le.trans_lt ht₀.2)
      (hw_cont.mono (prod_mono le_rfl fun _ hx' ↦ hs₀.trans_le hx'.1)) hw_pde hb_cont
      (fun s _ z _ ↦ (hasDerivAt_bsHalfLineBarrier_time σ s₀ lam s z).differentiableAt)
      (fun s _ z hz ↦ (hasDerivAt_bsHalfLineBarrier_space hs₀ (hs₀.trans hz.1)).differentiableAt)
      (fun s _ z hz ↦
        (hasDerivAt_deriv_bsHalfLineBarrier_space hs₀ (hs₀.trans hz.1)).differentiableAt)
      (fun _ _ z hz ↦ bsHalfLineBarrier_pde_le (by positivity) hs₀ (hs₀.trans hz.1))
      hinit (fun _ _ ↦ (Real.exp_pos _).le)
      (fun s hs ↦ by
        have hts_mem : t_k + s ∈ Set.Icc 0 T :=
          ⟨by linarith [hs.1], (by linarith [hs.2] : t_k + s ≤ t₀).trans ht₀.2.le⟩
        have hbar : 0 ≤ C * bsHalfLineBarrier σ s₀ lam s s₀ := mul_nonneg hC (Real.exp_pos _).le
        rw [hleft _ hts_mem, abs_zero]; linarith)
      hright
    have hy' : y ∈ Set.Icc s₀ R :=
      ⟨hy.1, hy.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs₀.le)⟩
    have hres := hside δ ⟨hδ_pos.le, le_rfl⟩ y hy'
    have htime_ineq : (1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * δ ≤ (1 / 16 : ℝ) * lam * (2 * r) := by
      calc (1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * δ
          ≤ (1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * ((1 / (16 * σ ^ 2)) * (r / max (h (2 * r)) 1)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = (1 / 16 : ℝ) * lam * (2 * r) := by
            simp only [lam]; field_simp [hσ.ne', (zero_lt_one.trans_le hM_ge).ne']; ring
    have hlogy_le : lam * Real.log (y / s₀) ≤ (1 / 2 : ℝ) * lam * (2 * r) := by
      have h1 : Real.log (y / s₀) ≤ r := by
        rw [← Real.log_exp r]
        exact Real.log_le_log (div_pos (hs₀.trans_le hy.1) hs₀)
          ((div_le_iff₀' hs₀).mpr hy.2)
      nlinarith
    have hCbar_y : C * bsHalfLineBarrier σ s₀ lam δ y ≤ 2 * B * Real.exp (-(3 / 2 : ℝ) * r) := by
      have h1 : C * bsHalfLineBarrier σ s₀ lam δ y ≤
          B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r)) := by
        rw [bsHalfLineBarrier]
        calc C * Real.exp ((1 / 2 : ℝ) * σ ^ 2 * lam ^ 2 * δ + lam * Real.log (y / s₀))
            ≤ C * Real.exp ((1 / 16 : ℝ) * lam * (2 * r) + (1 / 2 : ℝ) * lam * (2 * r)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add htime_ineq hlogy_le)) hC
          _ = B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r)) := by
              simp only [C, mul_assoc, ← Real.exp_add]; ring_nf
      have h2 : -(3 / 16 : ℝ) * lam * (2 * r) ≤ -(3 / 2 : ℝ) * r := by
        have : 4 ≤ lam := by simp only [lam]; linarith
        nlinarith
      exact h1.trans (by
        calc B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * r))
            ≤ B * Real.exp (-(3 / 2 : ℝ) * r) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hB
          _ ≤ 2 * B * Real.exp (-(3 / 2 : ℝ) * r) := by
              have hexp := Real.exp_pos (-(3 / 2 : ℝ) * r); nlinarith)
    linarith
  intro t ht x hx
  rcases ht.2.lt_or_eq with ht_lt | rfl
  · exact hlt t ⟨ht.1, ht_lt⟩ x hx
  · rcases ht.1.eq_or_lt with h0 | hT
    · rw [← h0]; exact hw_init x (hs₀.trans_le hx)
    have hcw : ContinuousWithinAt (fun s ↦ w s x) (Set.Ico 0 t) t :=
      (((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, hs₀.trans_le hx⟩)) t ht).mono Ico_subset_Icc_self
    have hle0 : w t x ≤ 0 := hcw.closure_le (by rw [closure_Ico hT.ne]; exact ht)
      continuousWithinAt_const fun s hs ↦ (hlt s hs x hx).le
    have hge0 : 0 ≤ w t x := (continuousWithinAt_const (x := t) (s := Set.Ico 0 t)
      (b := (0 : ℝ))).closure_le (by rw [closure_Ico hT.ne]; exact ht) hcw
      fun s hs ↦ (hlt s hs x hx).ge
    linarith

/-- **Section 5.1 Ekström--Tysk Theorem 4.3 overlap for $\alpha < 1$ (First BVP on
`[x₀, ∞)`, `main.tex` lines 361--364)**: any two classical CEV Cauchy solutions with $\alpha < 1$
coinciding at $x = x_0 > 0$ and growing at most linearly or polynomially (`|U t x| ≤ A + B x^k`
for $x \ge 1$, $k \ge 0$) coincide on $[0, T] \times [x_0, \infty)$. -/
theorem cev_eq_of_rpow_growth_of_lt_one_of_boundaryEq {σ α T x₀ A B k : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hx₀ : 0 < x₀) (hk : 0 ≤ k)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ), |U t x| ≤ A + B * x ^ k)
    (hVg : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ), |V t x| ≤ A + B * x ^ k)
    (hbdry : ∀ t ∈ Set.Icc 0 T, U t x₀ = V t x₀) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ x₀, U t x = V t x :=
  cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_boundaryEq hσ hα hx₀
    (isTacklindFunction_const zero_le_one) hU hV
    (hasCEVTacklindGrowthAtTopOn_of_rpow_growth hα hk hUg)
    (hasCEVTacklindGrowthAtTopOn_of_rpow_growth hα hk hVg) hbdry

/-- **Section 5.1 Ekström--Tysk Theorem 4.3 overlap for $\alpha < 1$ (closed half-line)**:
two closed-half-line classical CEV Cauchy solutions with $\alpha < 1$ coinciding at $x = 0$ and
satisfying polynomial growth $|U(t, x)|, |V(t, x)| \le A + B x^k$ for $x \ge 1$ ($k \ge 0$)
coincide on $[0, T] \times [0, \infty)$. -/
theorem cev_eq_of_rpow_growth_of_lt_one_of_closedCauchySol {σ α T A B k : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hk : 0 ≤ k)
    (hU : IsCEVClosedCauchySol σ α T Φ U) (hV : IsCEVClosedCauchySol σ α T Φ V)
    (hUg : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ), |U t x| ≤ A + B * x ^ k)
    (hVg : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ (1 : ℝ), |V t x| ≤ A + B * x ^ k)
    (hbdry : ∀ t ∈ Set.Icc 0 T, U t 0 = V t 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ 0, U t x = V t x :=
  cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_closedCauchySol hσ hα
    (isTacklindFunction_const zero_le_one) hU hV
    (hasCEVTacklindGrowthAtTopOn_of_rpow_growth hα hk hUg)
    (hasCEVTacklindGrowthAtTopOn_of_rpow_growth hα hk hVg) hbdry

/-- **General Kamynin--Khimchenko weight theorem Eq. (15) (`main.tex` lines 350--360)**:
if $g$ satisfies $g(s) > 0$ and $s^{2\alpha} \le g(s)^2$ for $s > s_0 > 0$, $(g(s))^{-1}$ is
interval-integrable on $[s_0, x]$, and $G_g(x) = \int_{s_0}^x g(s)^{-1}\,ds \to +\infty$ as
$x \to +\infty$, then necessarily $\alpha \le 1$, and any two classical CEV Cauchy solutions
coinciding at $x = s_0$ and satisfying $|U(t, x)| \le B \exp(G_g(x) h(G_g(x)))$ for $x \ge s_0$
coincide on $[0, T] \times [s_0, \infty)$. -/
theorem cev_eq_of_kamynin_weight {σ α T s₀ : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    {g h : ℝ → ℝ}
    (hσ : 0 < σ) (hs₀ : 0 < s₀) (hh : IsTacklindFunction h)
    (hg_pos : ∀ s > s₀, 0 < g s) (hg_lb : ∀ s > s₀, s ^ (2 * α) ≤ g s ^ 2)
    (hg_int : ∀ x ≥ s₀, IntervalIntegrable (fun s ↦ (g s)⁻¹) MeasureTheory.volume s₀ x)
    (hg_div : Tendsto (fun x ↦ ∫ s in s₀..x, (g s)⁻¹) atTop atTop)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : ∃ B ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀,
      |U t x| ≤ B * Real.exp ((∫ s in s₀..x, (g s)⁻¹) * h (∫ s in s₀..x, (g s)⁻¹)))
    (hVg : ∃ B ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀,
      |V t x| ≤ B * Real.exp ((∫ s in s₀..x, (g s)⁻¹) * h (∫ s in s₀..x, (g s)⁻¹)))
    (hleft : ∀ t ∈ Set.Icc 0 T, U t s₀ = V t s₀) :
    α ≤ 1 ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀, U t x = V t x := by
  have hle_G : ∀ x ≥ s₀, ∫ s in s₀..x, (g s)⁻¹ ≤ cevTacklindG α s₀ x := by
    intro x hx
    rw [cevTacklindG_def, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    have hnot0 : (0 : ℝ) ∉ uIcc s₀ x := by
      rw [uIcc_of_le hx]; exact fun h0 ↦ not_lt_of_ge h0.1 hs₀
    refine setIntegral_mono_on (hg_int x hx).1
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)).1 measurableSet_Ioc ?_
    intro s hs
    have hs_pos : 0 < s := hs₀.trans hs.1
    have hsq : (s ^ α) ^ 2 = s ^ (2 * α) := by
      rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs_pos.le, Nat.cast_ofNat, mul_comm α 2]
    have hs_le : s ^ α ≤ g s := by
      nlinarith [hg_pos s hs.1, Real.rpow_pos_of_pos hs_pos α, hsq, hg_lb s hs.1]
    exact (inv_anti₀ (Real.rpow_pos_of_pos hs_pos α) hs_le).trans_eq
      (Real.rpow_neg hs_pos.le α).symm
  have hG_div : Tendsto (cevTacklindG α s₀) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop s₀ |>.mono fun x hx ↦ hle_G x hx) hg_div
  have hα_le : α ≤ 1 := (tendsto_cevTacklindG_atTop_iff hs₀).mp hG_div
  refine ⟨hα_le, ?_⟩
  obtain ⟨hh_nn, hh_mono, _⟩ := isTacklindFunction_iff.mp hh
  have hG_nn : ∀ x ≥ s₀, 0 ≤ ∫ s in s₀..x, (g s)⁻¹ := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ inv_nonneg.mpr (hg_pos s hs.1).le
  have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  obtain ⟨B₁, hB₁, hU_bd⟩ := hUg
  obtain ⟨B₂, hB₂, hV_bd⟩ := hVg
  rcases hα_le.eq_or_lt with rfl | hα_lt
  · have hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀,
        |U t x - V t x| ≤ (B₁ + B₂) * Real.exp (Real.log (x / s₀) * h (Real.log (x / s₀))) := by
      intro t ht x hx
      have hGx : ∫ s in s₀..x, (g s)⁻¹ ≤ Real.log (x / s₀) := by
        calc ∫ s in s₀..x, (g s)⁻¹ ≤ cevTacklindG 1 s₀ x := hle_G x hx
          _ = Real.log x - Real.log s₀ := cevTacklindG_eq_one hs₀ hx
          _ = Real.log (x / s₀) := (Real.log_div (hs₀.trans_le hx).ne' hs₀.ne').symm
      have hG0 : 0 ≤ ∫ s in s₀..x, (g s)⁻¹ := hG_nn x hx
      have hlog0 : 0 ≤ Real.log (x / s₀) := Real.log_nonneg ((one_le_div hs₀).mpr hx)
      have hmono_gh : (∫ s in s₀..x, (g s)⁻¹) * h (∫ s in s₀..x, (g s)⁻¹) ≤
          Real.log (x / s₀) * h (Real.log (x / s₀)) :=
        mul_le_mul hGx (hh_mono hG0 hlog0 hGx) (hh_nn _ hG0) hlog0
      have hexp := Real.exp_le_exp.mpr hmono_gh
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add ((hU_bd t ht x hx).trans (by gcongr))
        ((hV_bd t ht x hx).trans (by gcongr)))
    have hzero := bs_eq_zero_on_Ici_of_tacklind hσ hs₀ (add_nonneg hB₁ hB₂) hh hdiff
      (fun t ht ↦ by rw [hleft t ht, sub_self]) hgrowth
    exact fun t ht x hx ↦ sub_eq_zero.mp (hzero t ht x hx)
  · set c : ℝ := (1 - α)⁻¹
    have hc : 0 < c := inv_pos.mpr (sub_pos.mpr hα_lt)
    set h₁ : ℝ → ℝ := fun r ↦ c * h (c * r)
    have hh₁ : IsTacklindFunction h₁ := isTacklindFunction_const_mul_comp hh hc
    have hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ s₀,
        |U t x - V t x| ≤
          (B₁ + B₂) * Real.exp (x ^ (1 - α) * h₁ (x ^ (1 - α))) := by
      intro t ht x hx
      have hx_pos : 0 < x := hs₀.trans_le hx
      have hGx : ∫ s in s₀..x, (g s)⁻¹ ≤ c * x ^ (1 - α) := by
        calc ∫ s in s₀..x, (g s)⁻¹ ≤ cevTacklindG α s₀ x := hle_G x hx
          _ = (x ^ (1 - α) - s₀ ^ (1 - α)) / (1 - α) := cevTacklindG_eq_of_ne_one hs₀ hx hα_lt.ne
          _ ≤ x ^ (1 - α) / (1 - α) :=
              div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hs₀.le _))
                (sub_pos.mpr hα_lt).le
          _ = c * x ^ (1 - α) := by simp only [c]; ring
      have hG0 : 0 ≤ ∫ s in s₀..x, (g s)⁻¹ := hG_nn x hx
      have hcx0 : 0 ≤ c * x ^ (1 - α) := mul_nonneg hc.le (Real.rpow_nonneg hx_pos.le _)
      have hmono_gh : (∫ s in s₀..x, (g s)⁻¹) * h (∫ s in s₀..x, (g s)⁻¹) ≤
          x ^ (1 - α) * h₁ (x ^ (1 - α)) := by
        have h1 : (∫ s in s₀..x, (g s)⁻¹) * h (∫ s in s₀..x, (g s)⁻¹) ≤
            (c * x ^ (1 - α)) * h (c * x ^ (1 - α)) :=
          mul_le_mul hGx (hh_mono hG0 hcx0 hGx) (hh_nn _ hG0) hcx0
        exact h1.trans_eq (by dsimp only [h₁]; ring)
      have hexp := Real.exp_le_exp.mpr hmono_gh
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add ((hU_bd t ht x hx).trans (by gcongr))
        ((hV_bd t ht x hx).trans (by gcongr)))
    have hzero := cev_abs_le_of_hasCEVTacklindGrowthAtTopOn hσ hα_lt hs₀ (add_nonneg hB₁ hB₂)
      hh₁ hdiff (fun t ht ↦ by rw [hleft t ht, sub_self, abs_zero]) hgrowth
    exact fun t ht x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hzero t ht x hx))

/-! ### 3. Section 5.2: CEV Täcklind Uniqueness Class at $x \to 0^+$ ($\alpha > 1$) -/

/-- Supercritical CEV Täcklind growth class as $x \to 0^+$ on $[0, T]$ (Section 5.2):
$|U(t, x)| \le B \exp(x^{1-\alpha} h(x^{1-\alpha}))$ for $t \in [0, T]$ and $x \in (0, 1]$. -/
def HasCEVTacklindGrowthAtZeroOn (α : ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))

/-- Unfolding formula for `HasCEVTacklindGrowthAtZeroOn`. -/
theorem hasCEVTacklindGrowthAtZeroOn_def (α : ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasCEVTacklindGrowthAtZeroOn α U T h =
      (∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) := by rfl

/-- Characterization of `HasCEVTacklindGrowthAtZeroOn`. -/
@[simp, grind =]
theorem hasCEVTacklindGrowthAtZeroOn_iff {α : ℝ} {U : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasCEVTacklindGrowthAtZeroOn α U T h ↔
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        |U t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) := Iff.rfl

/-- Difference of two functions in `HasCEVTacklindGrowthAtZeroOn α · T h` lies in the same
class. -/
theorem HasCEVTacklindGrowthAtZeroOn.sub {α : ℝ} {U V : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hU : HasCEVTacklindGrowthAtZeroOn α U T h) (hV : HasCEVTacklindGrowthAtZeroOn α V T h) :
    HasCEVTacklindGrowthAtZeroOn α (fun t x ↦ U t x - V t x) T h := by
  obtain ⟨B₁, hB₁, h1⟩ := hU; obtain ⟨B₂, hB₂, h2⟩ := hV
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun t ht x hx ↦ ?_⟩
  rw [add_mul]
  exact (abs_sub (U t x) (V t x)).trans (add_le_add (h1 t ht x hx) (h2 t ht x hx))

/-- Any function with at most linear growth on `[0, T] × (0, 1]` belongs to
`HasCEVTacklindGrowthAtZeroOn α · T (fun _ ↦ 1)`. -/
theorem hasCEVTacklindGrowthAtZeroOn_of_linearGrowth {α T A B : ℝ} {U : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc (0 : ℝ) 1, |U t x| ≤ A + B * x) :
    HasCEVTacklindGrowthAtZeroOn α U T (fun _ ↦ (1 : ℝ)) := by
  refine ⟨max A 0 + B, add_nonneg (le_max_right A 0) hB, fun t ht x hx ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (x ^ (1 - α) * (1 : ℝ)) :=
    Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hx.1.le _) zero_le_one)
  calc |U t x| ≤ A + B * x := hU t ht x hx
    _ ≤ max A 0 + B * 1 :=
        add_le_add (le_max_left A 0) (mul_le_mul_of_nonneg_left hx.2 hB)
    _ = max A 0 + B := by rw [mul_one]
    _ ≤ (max A 0 + B) * Real.exp (x ^ (1 - α) * 1) :=
        le_mul_of_one_le_right (add_nonneg (le_max_right A 0) hB) hexp

/-- Non-vacuity witness for `HasCEVTacklindGrowthAtZeroOn`: the stationary linear CEV solution
`(t, x) ↦ x` belongs to `HasCEVTacklindGrowthAtZeroOn α · T (fun _ ↦ 1)`, decoupling behavior near
`0⁺` from growth as `x → +∞`. -/
theorem hasCEVTacklindGrowthAtZeroOn_self (α T : ℝ) :
    HasCEVTacklindGrowthAtZeroOn α (fun _ x ↦ x) T (fun _ ↦ (1 : ℝ)) :=
  hasCEVTacklindGrowthAtZeroOn_of_linearGrowth (A := 0) (B := 1) zero_le_one
    fun _ _ x hx ↦ by rw [zero_add, one_mul, abs_of_pos hx.1]

/-- **Section 5.2 barrier bound on `(0, R₀]` for `α > 1` (`main.tex` L371--373)**: via projective
Kelvin inversion `z = 1/x` (dual exponent `2 - α < 1`), any zero-initial-data CEV Cauchy solution
satisfying the Section 5.2 Täcklind growth bound on `(0, R₀]` and `|w(t, R₀)| ≤ M_right` satisfies
`|w(t, x)| ≤ (M_right / R₀) * x` for all `t ∈ [0, T]` and `x ∈ (0, R₀]`. -/
theorem cev_abs_le_of_hasCEVTacklindGrowthAtZeroOn {σ α T R₀ M_right B : ℝ}
    {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hR₀ : 0 < R₀) (hB : 0 ≤ B)
    (hh : IsTacklindFunction h) (hw : IsCEVCauchySol σ α T (fun _ ↦ 0) w)
    (hright : ∀ t ∈ Set.Icc 0 T, |w t R₀| ≤ M_right)
    (hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc 0 R₀,
      |w t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc 0 R₀, |w t x| ≤ (M_right / R₀) * x := by
  set α' : ℝ := 2 - α
  have hα' : α' < 1 := by dsimp only [α']; linarith
  have hp : 0 < 1 - α' := by dsimp only [α']; linarith
  set W : ℝ → ℝ → ℝ := kelvinInvert w
  have hW : IsCEVCauchySol σ α' T (fun _ ↦ 0) W := by
    have h1 := isCEVCauchySol_kelvinInvert_iff (σ := σ) (α := α) (T := T)
      (Φ := fun _ ↦ (0 : ℝ)) (U := w)
    simpa only [mul_zero] using h1.mpr hw
  set h₁ : ℝ → ℝ := fun r ↦ h r + 1
  have hh₁ : IsTacklindFunction h₁ := isTacklindFunction_add_const hh zero_le_one
  set Cfac : ℝ := ((Nat.ceil (1 - α')⁻¹).factorial : ℝ)
  set B' : ℝ := B * Cfac
  have hB' : 0 ≤ B' := by positivity
  have hgrowth_W : ∀ t ∈ Set.Icc 0 T, ∀ z ≥ R₀⁻¹,
      |W t z| ≤ B' * Real.exp (z ^ (1 - α') * h₁ (z ^ (1 - α'))) := by
    intro t ht z hz
    have hz_pos : 0 < z := (inv_pos.mpr hR₀).trans_le hz
    have hinv_mem : z⁻¹ ∈ Set.Ioc 0 R₀ :=
      ⟨inv_pos.mpr hz_pos, (inv_le_comm₀ hz_pos hR₀).mpr hz⟩
    have hbd := hgrowth t ht z⁻¹ hinv_mem
    have hzp : (z⁻¹) ^ (1 - α) = z ^ (1 - α') := by
      rw [Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le]
      congr 1; simp only [α']; ring
    have hz_le := rpow_le_factorial_mul_exp (1 - α') hp z hz_pos
    dsimp only [W]
    rw [kelvinInvert_apply, abs_mul, abs_of_pos hz_pos]
    calc z * |w t z⁻¹| ≤ (Cfac * Real.exp (z ^ (1 - α'))) *
          (B * Real.exp (z ^ (1 - α') * h (z ^ (1 - α')))) := by
          gcongr; rwa [hzp] at hbd
      _ = B' * (Real.exp (z ^ (1 - α')) * Real.exp (z ^ (1 - α') * h (z ^ (1 - α')))) := by
          dsimp only [B']; ring
      _ = B' * Real.exp (z ^ (1 - α') * h₁ (z ^ (1 - α'))) := by
          rw [← Real.exp_add]; congr 2; simp only [h₁]; ring
  have hleft_W : ∀ t ∈ Set.Icc 0 T, |W t R₀⁻¹| ≤ M_right / R₀ := fun t ht ↦ by
    dsimp only [W]
    rw [kelvinInvert_apply, inv_inv, abs_mul, abs_of_pos (inv_pos.mpr hR₀), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hright t ht) hR₀.le
  have hres := cev_abs_le_of_hasCEVTacklindGrowthAtTopOn hσ hα' (inv_pos.mpr hR₀) hB' hh₁ hW
    hleft_W hgrowth_W
  intro t ht x hx
  have hres' := hres t ht x⁻¹ (inv_le_inv₀ hR₀ hx.1 |>.mpr hx.2)
  dsimp only [W] at hres'
  rw [kelvinInvert_apply, inv_inv, abs_mul, abs_of_pos (inv_pos.mpr hx.1)] at hres'
  have hmul := mul_le_mul_of_nonneg_left hres' hx.1.le
  rwa [← mul_assoc, mul_inv_cancel₀ hx.1.ne', one_mul, mul_comm x] at hmul

private lemma hasCEVTacklindGrowthAtZeroOn_extend {α T R₀ B : ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hB : 0 ≤ B) (hh : IsTacklindFunction h)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.Ioi 0))
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |w t x| ≤ B * Real.exp (x ^ (1 - α) * h (x ^ (1 - α)))) :
    ∃ B', 0 ≤ B' ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc 0 R₀,
      |w t x| ≤ B' * Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) := by
  obtain ⟨M, _, hM_bd⟩ := exists_abs_le_on_Icc_prod (a := (1 : ℝ)) (b := R₀) zero_lt_one hw_cont
  refine ⟨max B M, le_max_of_le_left hB, fun t ht x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (hbd t ht x ⟨hx.1, hx1⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left B M) (Real.exp_pos _).le)
  · have hr_nn : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hx.1.le _
    have hexp : 1 ≤ Real.exp (x ^ (1 - α) * h (x ^ (1 - α))) :=
      Real.one_le_exp (mul_nonneg hr_nn ((isTacklindFunction_iff.mp hh).1 _ hr_nn))
    exact (hM_bd t ht x ⟨hx1.le, hx.2⟩).trans
      ((le_max_right B M).trans (le_mul_of_one_le_right (le_max_of_le_left hB) hexp))

/-- **First BVP Täcklind uniqueness on `(0, R₀]` for `α > 1`** (Section 5.2, `main.tex` L371--373):
two classical CEV Cauchy solutions coinciding at `x = R₀` and satisfying
`HasCEVTacklindGrowthAtZeroOn α · T h` coincide on `[0, T] × (0, R₀]`. -/
theorem cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_boundaryEq {σ α T R₀ : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hR₀ : 0 < R₀) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtZeroOn α U T h) (hVg : HasCEVTacklindGrowthAtZeroOn α V T h)
    (hbdry : ∀ t ∈ Set.Icc 0 T, U t R₀ = V t R₀) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioc 0 R₀, U t x = V t x := by
  have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  obtain ⟨B, hB, hbd⟩ := hUg.sub hVg
  obtain ⟨B', hB', hbd'⟩ :=
    hasCEVTacklindGrowthAtZeroOn_extend (R₀ := R₀) hB hh (isCEVCauchySol_iff.mp hdiff).1 hbd
  have hzero := cev_abs_le_of_hasCEVTacklindGrowthAtZeroOn hσ hα hR₀ hB' hh hdiff
    (fun t ht ↦ by rw [hbdry t ht, sub_self, abs_zero]) hbd'
  intro t ht x hx
  have hle := hzero t ht x hx
  rw [zero_div, zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Global half-line uniqueness for `α > 1` combining the Section 5.2 bound at `0⁺` with
sublinear growth at `∞`**: two classical CEV Cauchy solutions in
`HasCEVTacklindGrowthAtZeroOn α · T h` whose difference satisfies `|U t x - V t x| ≤ f x` with
`f x / x → 0` as `x → ∞` coincide on all of `[0, T] × (0, ∞)` (generalizing Ekström--Tysk Theorem
4.3 from boundedness near `0⁺` to the Section 5.2 Täcklind class). -/
theorem cev_eq_of_hasCEVTacklindGrowthAtZeroOn_of_sublinear {σ α T : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h f : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtZeroOn α U T h) (hVg : HasCEVTacklindGrowthAtZeroOn α V T h)
    (hsub_bd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x - V t x| ≤ f x)
    (hsub_lim : Tendsto (fun x ↦ f x / x) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  obtain ⟨B, hB, hbd⟩ := hUg.sub hVg
  intro t ht x hx
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (abs_nonneg _)))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsub_lim (ε / x) (div_pos hε hx)
  set R₀ : ℝ := max (max x 1) N₀
  have hR₀_ge : max x 1 ≤ R₀ := le_max_left _ _
  have hR₀_lt : dist (f R₀ / R₀) 0 < ε / x := hN₀ R₀ (le_max_right _ _)
  have hR₀ : 0 < R₀ := (zero_lt_one.trans_le (le_max_right x 1)).trans_le hR₀_ge
  have hxR₀ : x ∈ Set.Ioc 0 R₀ := ⟨hx, (le_max_left x 1).trans hR₀_ge⟩
  obtain ⟨B', hB', hbd'⟩ :=
    hasCEVTacklindGrowthAtZeroOn_extend (R₀ := R₀) hB hh (isCEVCauchySol_iff.mp hdiff).1 hbd
  have hbound := cev_abs_le_of_hasCEVTacklindGrowthAtZeroOn hσ hα hR₀ hB' hh hdiff
    (fun s hs ↦ hsub_bd s hs R₀ hR₀) hbd' t ht x hxR₀
  have hdiv : f R₀ / R₀ < ε / x := by
    have habs : |f R₀ / R₀| < ε / x := by simpa only [Real.dist_eq, sub_zero] using hR₀_lt
    exact (abs_lt.mp habs).2
  have hmul : (f R₀ / R₀) * x < ε := by
    calc (f R₀ / R₀) * x < (ε / x) * x := mul_lt_mul_of_pos_right hdiv hx
      _ = ε := div_mul_cancel₀ ε hx.ne'
  linarith

end Papers.arxiv_2501_18721

end
