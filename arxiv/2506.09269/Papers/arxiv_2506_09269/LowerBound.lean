module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.Sym12Reduction
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound `Ω(n^{1.031})` for Subtree-Separated Orthogonal Drawings

Formalizes Section 4 (`main.tex:397-591`) and the limiting-curve conjecture of Section 5
(`main.tex:673-687`) of `arXiv:2506.09269`:

* `lemma_advance_lower_bound` (`main.tex:440-444`): `N(S) ≥ N^∞(S)`
  (i.e. `advanceInf S ≤ advance S`).
* `advance_shift_backward` (`main.tex:412-414`): backward shift inequality for `d ≤ 0`.
* `f0`, `f1`, `f2` and their exact global minima (`main.tex:545-575`).
* `lemma_lower_bound` (`main.tex:468-472`): for `δ = 0.5667`, `ε = 0.10995`, `σ = 2.01979`,
  `N^∞(S) ≥ Δ(S, δ)`.
* `lower_bound_treeFits_area`, `lower_bound_area_isBigO` (`main.tex:475-479`):
  `w * h = Ω(n^{2δ/log 3})`
  and `w * h = Ω(n^{1.031})`, plus `lower_bound_general_subtreeSep_isBigO` for arbitrary
  subtree-separated straight-line orthogonal drawings without middle-line or empty-top-ray
  restrictions.
* `iterOp`, `iterOp_mono`, `LimitingCurveConjecture` (`main.tex:677-687`), and
  `not_literal_limiting_curve_asymptotic` witnessing the missing `log` in the literal asymptotic
  of `main.tex:683-684`.
-/

public section

namespace Papers.arxiv_2506_09269

/-! ## Advance Lower Bound and Backward Shift (`main.tex:412-444`) -/

/-- Lemma `lemma_advance_lower_bound` (`main.tex:440-444`): `N(S) ≥ N^∞(S)` (in Mathlib's
`UpperSet` order, `advanceInf S ≤ advance S`). -/
theorem lemma_advance_lower_bound (S : UpperSet (ℝ × ℝ)) : advanceInf S ≤ advance S := by
  intro r hr
  rcases mem_advance_iff.1 hr with ⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩
  · refine mem_advanceInf_iff.2 (Or.inl ⟨p, hp, q, hq, le_trans ?_ hle⟩)
    constructor
    · simp only [c1InfMap_fst, c1Map_fst]; linarith
    · simp only [c1InfMap_snd, c1Map_snd]
      have hm : max (p.1 / 2) q.2 ≤ max (p.1 / 2) (q.2 + 1 / 2) :=
        max_le_max le_rfl (by linarith)
      linarith
  · refine mem_advanceInf_iff.2 (Or.inr ⟨p, hp, q, hq, le_trans ?_ hle⟩)
    constructor
    · simp only [c2InfMap_fst, c2Map_fst]; exact max_le_max (by linarith) le_rfl
    · simp only [c2InfMap_snd, c2Map_snd]; linarith

/-- Consequence of `lemma_advance_lower_bound` (`main.tex:443`): if `N^∞(S) ≥ U`, then
`N(S) ≥ U`. -/
theorem advance_ge_of_advanceInf_ge {S U : UpperSet (ℝ × ℝ)} (h : U ≤ advanceInf S) :
    U ≤ advance S :=
  h.trans (lemma_advance_lower_bound S)

/-- Backward shift inequality (`main.tex:412-414`): for `d ≤ 0`, if `N(S) ≥ U` then
`N(Δ(S, d)) ≥ Δ(U, d)`. -/
theorem advance_shift_backward {S U : UpperSet (ℝ × ℝ)} {d : ℝ} (hd : d ≤ 0)
    (h : U ≤ advance S) : shift U d ≤ advance (shift S d) := by
  have hexp_pos : 0 < Real.exp d := Real.exp_pos d
  have hexp_le : Real.exp d ≤ 1 := Real.exp_le_one_iff.2 hd
  have hexp_inv_pos : 0 < Real.exp (-d) := Real.exp_pos (-d)
  intro r hr
  rcases mem_advance_iff.1 hr with ⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩
  · have hp' := mem_shift_iff.1 hp
    have hq' := mem_shift_iff.1 hq
    apply mem_shift_iff.2
    apply h
    refine mem_advance_iff.2 (Or.inl ⟨_, hp', _, hq', ?_⟩)
    have hmul : ∀ a b : ℝ, a ≤ b → a * Real.exp (-d) ≤ b * Real.exp (-d) := fun a b hab =>
      mul_le_mul_of_nonneg_right hab hexp_inv_pos.le
    have h1 := hmul _ _ hle.1
    have h2 := hmul _ _ hle.2
    have h1_le : (c1Map (p.1 * Real.exp (-d), p.2 * Real.exp (-d))
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d))).1 ≤ (c1Map p q).1 * Real.exp (-d) := by
      simp only [c1Map_fst]; linarith
    have h2_le : (c1Map (p.1 * Real.exp (-d), p.2 * Real.exp (-d))
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d))).2 ≤ (c1Map p q).2 * Real.exp (-d) := by
      simp only [c1Map_snd]
      have hge1 : (1 : ℝ) ≤ Real.exp (-d) := Real.one_le_exp (by linarith)
      rw [add_mul, max_mul_of_nonneg _ _ hexp_inv_pos.le]
      have hm : max (p.1 * Real.exp (-d) / 2) (q.2 * Real.exp (-d) + 1 / 2) ≤
          max (p.1 / 2 * Real.exp (-d)) ((q.2 + 1 / 2) * Real.exp (-d)) := by
        apply max_le_max
        · rw [mul_div_right_comm]
        · nlinarith
      linarith [mul_div_right_comm p.1 (Real.exp (-d)) 2]
    exact ⟨h1_le.trans h1, h2_le.trans h2⟩
  · have hp' := mem_shift_iff.1 hp
    have hq' := mem_shift_iff.1 hq
    apply mem_shift_iff.2
    apply h
    refine mem_advance_iff.2 (Or.inr ⟨_, hp', _, hq', ?_⟩)
    have hmul : ∀ a b : ℝ, a ≤ b → a * Real.exp (-d) ≤ b * Real.exp (-d) := fun a b hab =>
      mul_le_mul_of_nonneg_right hab hexp_inv_pos.le
    have h1 := hmul _ _ hle.1
    have h2 := hmul _ _ hle.2
    have h1_le : (c2Map (p.1 * Real.exp (-d), p.2 * Real.exp (-d))
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d))).1 ≤ (c2Map p q).1 * Real.exp (-d) := by
      simp only [c2Map_fst]
      have hge1 : (1 : ℝ) ≤ Real.exp (-d) := Real.one_le_exp (by linarith)
      rw [max_mul_of_nonneg _ _ hexp_inv_pos.le]
      exact max_le_max (by nlinarith) le_rfl
    have h2_le : (c2Map (p.1 * Real.exp (-d), p.2 * Real.exp (-d))
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d))).2 ≤ (c2Map p q).2 * Real.exp (-d) := by
      simp only [c2Map_snd]; linarith
    exact ⟨h1_le.trans h1, h2_le.trans h2⟩

/-! ## Section 4 Functions `f_{0,τ}`, `f_{1,τ}`, `f_{2,τ}` and Global Minima (`main.tex:545-576`) -/

/-- The Construction-1 objective function `f_{0,τ}(φ)` (`main.tex:542-545`). -/
noncomputable def f0 (ε τ φ : ℝ) : ℝ :=
  (softmax ((ε - φ) * τ - Real.log 2) ε - ε + softmax (φ + Real.log 2) 0 * τ) / (1 + τ)

/-- The first Construction-2 objective function `f_{1,τ}(φ)` (`main.tex:569`). -/
noncomputable def f1 (ε τ φ : ℝ) : ℝ :=
  softmax 0 ((τ - 1) * ε - φ * τ) / (1 + τ)

/-- The second Construction-2 objective function `f_{2,τ}(φ)` (`main.tex:570`). -/
noncomputable def f2 (ε τ φ : ℝ) : ℝ :=
  (softmax 0 ((τ - 1) * ε - φ * τ) + (φ + Real.log 2) * τ) / (1 + τ)

/-- Closed-form minimum value of `f0 ε τ`: `log(1 + exp((τ - 1)(ε + log 2) / (1 + τ)))`. -/
noncomputable def f0MinVal (ε τ : ℝ) : ℝ :=
  Real.log (1 + Real.exp ((τ - 1) * (ε + Real.log 2) / (1 + τ)))

/-- Closed-form minimum value of `max (f1 ε τ) (f2 ε τ)`: `f1 ε τ (-log 2)`. -/
noncomputable def f1MinVal (ε τ : ℝ) : ℝ :=
  softmax 0 ((τ - 1) * ε + τ * Real.log 2) / (1 + τ)

/-- Evaluation of `f0 ε τ` at its minimizer `φ₀ = ((τ - 1) ε - log 4) / (1 + τ)`
(`main.tex:548`). -/
theorem f0_at_minimizer {ε τ : ℝ} (hτ : 0 < τ) :
    f0 ε τ (((τ - 1) * ε - Real.log 4) / (1 + τ)) = f0MinVal ε τ := by
  have h1τ : 0 < 1 + τ := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  set φ₀ := ((τ - 1) * ε - Real.log 4) / (1 + τ)
  have hA : (ε - φ₀) * τ - Real.log 2 - ε = (τ - 1) * (ε + Real.log 2) / (1 + τ) := by
    dsimp [φ₀]; rw [hlog4]; field_simp [h1τ.ne']; ring
  have hB : φ₀ + Real.log 2 = (τ - 1) * (ε + Real.log 2) / (1 + τ) := by
    dsimp [φ₀]; rw [hlog4]; field_simp [h1τ.ne']; ring
  have hsm1 : softmax ((ε - φ₀) * τ - Real.log 2) ε - ε =
      softmax ((ε - φ₀) * τ - Real.log 2 - ε) 0 := by
    have := softmax_add_right ((ε - φ₀) * τ - Real.log 2 - ε) 0 ε
    rw [sub_add_cancel, zero_add] at this
    linarith
  dsimp [f0, f0MinVal]
  rw [hsm1, hA, hB]
  have hsm_eq : softmax ((τ - 1) * (ε + Real.log 2) / (1 + τ)) 0 =
      Real.log (1 + Real.exp ((τ - 1) * (ε + Real.log 2) / (1 + τ))) := by
    rw [softmax_zero_right, add_comm]
  rw [hsm_eq]
  field_simp [h1τ.ne']

/-- Global minimum bound for `f0 ε τ` (`main.tex:547-550`), proved via `softmax_convex`. -/
theorem f0MinVal_le_f0 {ε τ : ℝ} (hτ : 0 < τ) (φ : ℝ) : f0MinVal ε τ ≤ f0 ε τ φ := by
  have h1τ : 0 < 1 + τ := by linarith
  have hsm1 : softmax ((ε - φ) * τ - Real.log 2) ε - ε =
      softmax ((ε - φ) * τ - Real.log 2 - ε) 0 := by
    have := softmax_add_right ((ε - φ) * τ - Real.log 2 - ε) 0 ε
    rw [sub_add_cancel, zero_add] at this
    linarith
  have hp : 0 ≤ 1 / (1 + τ) := by positivity
  have hq : 0 ≤ τ / (1 + τ) := by positivity
  have hpq : 1 / (1 + τ) + τ / (1 + τ) = 1 := by field_simp [h1τ.ne']
  have hconv := softmax_convex hp hq hpq
    (a₁ := (ε - φ) * τ - Real.log 2 - ε) (a₂ := φ + Real.log 2) (b₁ := 0) (b₂ := 0)
  have ha_eq : 1 / (1 + τ) * ((ε - φ) * τ - Real.log 2 - ε) + τ / (1 + τ) * (φ + Real.log 2) =
      (τ - 1) * (ε + Real.log 2) / (1 + τ) := by
    field_simp [h1τ.ne']; ring
  have hb_eq : 1 / (1 + τ) * (0 : ℝ) + τ / (1 + τ) * 0 = 0 := by ring
  rw [ha_eq, hb_eq] at hconv
  have hlhs : softmax ((τ - 1) * (ε + Real.log 2) / (1 + τ)) 0 = f0MinVal ε τ := by
    rw [softmax_zero_right, add_comm]; rfl
  have hrhs : 1 / (1 + τ) * softmax ((ε - φ) * τ - Real.log 2 - ε) 0 +
      τ / (1 + τ) * softmax (φ + Real.log 2) 0 = f0 ε τ φ := by
    dsimp [f0]; rw [hsm1]; ring
  rw [hlhs, hrhs] at hconv
  exact hconv

/-- Evaluation of `f1` and `f2` at their crossing point `φ = -log 2` (`main.tex:572-574`). -/
theorem f1_eq_f2_at_neg_log_two (ε τ : ℝ) :
    f1 ε τ (-Real.log 2) = f1MinVal ε τ ∧ f2 ε τ (-Real.log 2) = f1MinVal ε τ := by
  have h1 : (τ - 1) * ε - -Real.log 2 * τ = (τ - 1) * ε + τ * Real.log 2 := by ring
  constructor
  · dsimp [f1, f1MinVal]; rw [h1]
  · dsimp [f2, f1MinVal]; rw [h1]; simp

/-- Global minimum bound for `max (f1 ε τ φ) (f2 ε τ φ)` (`main.tex:571-575`). -/
theorem f1MinVal_le_max_f1_f2 {ε τ : ℝ} (hτ : 0 < τ) (φ : ℝ) :
    f1MinVal ε τ ≤ max (f1 ε τ φ) (f2 ε τ φ) := by
  have h1τ : 0 < 1 + τ := by linarith
  rcases le_total φ (-Real.log 2) with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    dsimp [f1MinVal, f1]
    apply div_le_div_of_nonneg_right _ h1τ.le
    apply softmax_mono le_rfl
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    dsimp [f1MinVal, f2]
    apply div_le_div_of_nonneg_right _ h1τ.le
    have hshift := softmax_add_right 0 ((τ - 1) * ε - φ * τ) ((φ + Real.log 2) * τ)
    rw [zero_add] at hshift
    have heq : (τ - 1) * ε - φ * τ + (φ + Real.log 2) * τ = (τ - 1) * ε + τ * Real.log 2 := by
      ring
    rw [heq] at hshift
    rw [← hshift]
    apply softmax_mono (by nlinarith) le_rfl

/-- General sufficient criterion for `N^∞(S(σ, ε)) ≥ Δ(S(σ, ε), δ)` (`main.tex:496-577`):
if `δ` is at most the four global minima `f0MinVal` and `f1MinVal` at `τ ∈ {σ, 1/σ}`, then
`shift (lowerBoundSet σ ε) δ ≤ advanceInf (lowerBoundSet σ ε)`. -/
theorem shift_lowerBoundSet_le_advanceInf_of_bounds {σ ε δ : ℝ} (hσ : 0 < σ)
    (h0s : δ ≤ f0MinVal ε σ) (h0i : δ ≤ f0MinVal ε σ⁻¹)
    (h1s : δ ≤ f1MinVal ε σ) (h1i : δ ≤ f1MinVal ε σ⁻¹) :
    shift (lowerBoundSet σ ε) δ ≤ advanceInf (lowerBoundSet σ ε) := by
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  -- Step for a single τ ∈ {σ, σ⁻¹}
  have check_tau : ∀ (τ : ℝ) (hτ : 0 < τ) (h0 : δ ≤ f0MinVal ε τ) (h1 : δ ≤ f1MinVal ε τ)
      (wl hl wb hb : ℝ) (hwl : 0 < wl) (hhl : 0 < hl) (hwb : 0 < wb) (hhb : 0 < hb),
      (ε - Real.log wl * τ ≤ Real.log hl) →
      (ε - Real.log wl / τ ≤ Real.log hl) →
      (ε - Real.log wb * τ ≤ Real.log hb) →
      (ε - Real.log wb / τ ≤ Real.log hb) →
      (δ + ε + (δ - Real.log (2 * hl + wb)) * τ ≤ Real.log (wl / 2 + max (wl / 2) hb)) ∧
      (δ + ε + (δ - Real.log (max (2 * hl) wb)) * τ ≤ Real.log (wl + hb)) := by
    intro τ hτ h0 h1 wl hl wb hb hwl hhl hwb hhb hl_mul hl_div hb_mul hb_div
    set ωl := Real.log wl; set ηl := Real.log hl
    set ωb := Real.log wb; set ηb := Real.log hb
    set φ := ηl - ωb
    have h1τ : 0 < 1 + τ := by linarith
    have hωl_ge : (ε - ηl) * τ ≤ ωl := by
      have := mul_le_mul_of_nonneg_right hl_div hτ.le
      rw [sub_mul, div_mul_cancel₀ _ hτ.ne'] at this
      linarith
    have hηb_ge : ε - ωb * τ ≤ ηb := hb_mul
    have hlog2hl : Real.log (2 * hl + wb) = softmax (ηl + Real.log 2) ωb := by
      rw [softmax_eq_log]; dsimp [ηl, ωb]
      rw [Real.exp_add, Real.exp_log hhl, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log hwb, mul_comm]
    constructor
    · -- Construction 1 (`main.tex:512-551`)
      have hlhs_ge : softmax (ωl - Real.log 2) ηb ≤ Real.log (wl / 2 + max (wl / 2) hb) := by
        have heq : softmax (ωl - Real.log 2) ηb = Real.log (wl / 2 + hb) := by
          rw [softmax_eq_log]; dsimp [ωl, ηb]
          rw [Real.exp_sub, Real.exp_log hwl, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.exp_log hhb]
        rw [heq]
        exact Real.log_le_log (by positivity) (by linarith [le_max_right (wl / 2) hb])
      have hsm_mono : softmax ((ε - ηl) * τ - Real.log 2) (ε - ωb * τ) ≤
          softmax (ωl - Real.log 2) ηb :=
        softmax_mono (by linarith) hηb_ge
      have hshift1 : softmax ((ε - ηl) * τ - Real.log 2) (ε - ωb * τ) =
          softmax ((ε - φ) * τ - Real.log 2) ε - ωb * τ := by
        have := softmax_add_right ((ε - φ) * τ - Real.log 2) ε (-ωb * τ)
        have ha : (ε - φ) * τ - Real.log 2 + -ωb * τ = (ε - ηl) * τ - Real.log 2 := by
          dsimp [φ]; ring
        have hb : ε + -ωb * τ = ε - ωb * τ := by ring
        rw [ha, hb] at this; linarith
      have hshift2 : softmax (ηl + Real.log 2) ωb = softmax (φ + Real.log 2) 0 + ωb := by
        have := softmax_add_right (φ + Real.log 2) 0 ωb
        have ha : φ + Real.log 2 + ωb = ηl + Real.log 2 := by dsimp [φ]; ring
        rw [ha, zero_add] at this; exact this
      have hf0_ge : δ ≤ f0 ε τ φ := h0.trans (f0MinVal_le_f0 hτ φ)
      rw [f0, le_div_iff₀ h1τ] at hf0_ge
      rw [hlog2hl, hshift2]
      linarith
    · -- Construction 2 (`main.tex:553-576`)
      have hlhs_eq : Real.log (wl + hb) = softmax ωl ηb := by
        rw [softmax_eq_log]; dsimp [ωl, ηb]; rw [Real.exp_log hwl, Real.exp_log hhb]
      have hmax_eq : Real.log (max (2 * hl) wb) = max (ηl + Real.log 2) ωb := by
        rcases le_total (2 * hl) wb with hle | hle
        · rw [max_eq_right hle]
          have hlogle : ηl + Real.log 2 ≤ ωb := by
            have := Real.log_le_log (by positivity) hle
            rw [Real.log_mul (by norm_num) hhl.ne'] at this
            dsimp [ηl, ωb]; linarith
          rw [max_eq_right hlogle]
        · rw [max_eq_left hle]
          have hlogle : ωb ≤ ηl + Real.log 2 := by
            have := Real.log_le_log hwb hle
            rw [Real.log_mul (by norm_num) hhl.ne'] at this
            dsimp [ηl, ωb]; linarith
          rw [max_eq_left hlogle, Real.log_mul (by norm_num) hhl.ne']; dsimp [ηl]; ring
      have hsm_mono : softmax ((ε - ηl) * τ) (ε - ωb * τ) ≤ softmax ωl ηb :=
        softmax_mono hωl_ge hηb_ge
      have hshift1 : softmax ((ε - ηl) * τ) (ε - ωb * τ) =
          softmax 0 ((τ - 1) * ε - φ * τ) + ε - ωb * τ := by
        rw [softmax_comm]
        have := softmax_add_right 0 ((τ - 1) * ε - φ * τ) (ε - ωb * τ)
        have ha : (τ - 1) * ε - φ * τ + (ε - ωb * τ) = (ε - ηl) * τ := by dsimp [φ]; ring
        rw [zero_add, ha] at this; linarith
      have hmax_shift : max (ηl + Real.log 2) ωb = max 0 (φ + Real.log 2) + ωb := by
        rw [← max_add_add_right, zero_add, max_comm]; congr 1; dsimp [φ]; ring
      have hmf : δ ≤ max (f1 ε τ φ) (f2 ε τ φ) := h1.trans (f1MinVal_le_max_f1_f2 hτ φ)
      have hbound : δ * (1 + τ) ≤
          softmax 0 ((τ - 1) * ε - φ * τ) + max 0 (φ + Real.log 2) * τ := by
        rcases le_max_iff.1 hmf with hle1 | hle2
        · rw [f1, le_div_iff₀ h1τ] at hle1
          have hnn : 0 ≤ max 0 (φ + Real.log 2) * τ :=
            mul_nonneg (le_max_left _ _) hτ.le
          linarith
        · rw [f2, le_div_iff₀ h1τ] at hle2
          have hle_m : (φ + Real.log 2) * τ ≤ max 0 (φ + Real.log 2) * τ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le
          linarith
      rw [hlhs_eq, hmax_eq, hmax_shift]
      linarith
  intro r hr
  have check_goal : ∀ (w h : ℝ), 0 < w → 0 < h →
      (δ + ε + (δ - Real.log w) * σ ≤ Real.log h) →
      (δ + ε + (δ - Real.log w) * σ⁻¹ ≤ Real.log h) →
      (w, h) ∈ shift (lowerBoundSet σ ε) δ := by
    intro w h hw hh hgs hgi
    rw [mem_shift_iff, mem_lowerBoundSet_iff hσ]
    have hwe : 0 < w * Real.exp (-δ) := by positivity
    have hhe : 0 < h * Real.exp (-δ) := by positivity
    refine ⟨hwe, hhe, ?_, ?_⟩
    · rw [Real.log_mul hw.ne' (Real.exp_pos (-δ)).ne',
        Real.log_mul hh.ne' (Real.exp_pos (-δ)).ne', Real.log_exp]
      linarith
    · rw [Real.log_mul hw.ne' (Real.exp_pos (-δ)).ne',
        Real.log_mul hh.ne' (Real.exp_pos (-δ)).ne', Real.log_exp, div_eq_mul_inv]
      linarith
  rcases mem_advanceInf_iff.1 hr with ⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩
  · obtain ⟨hp1, hp2, hps, hpi⟩ := (mem_lowerBoundSet_iff hσ).1 hp
    obtain ⟨hq1, hq2, hqs, hqi⟩ := (mem_lowerBoundSet_iff hσ).1 hq
    have hpi' : ε - Real.log p.1 * σ⁻¹ ≤ Real.log p.2 := by rwa [← div_eq_mul_inv]
    have hps' : ε - Real.log p.1 / σ⁻¹ ≤ Real.log p.2 := by rwa [div_inv_eq_mul]
    have hqi' : ε - Real.log q.1 * σ⁻¹ ≤ Real.log q.2 := by rwa [← div_eq_mul_inv]
    have hqs' : ε - Real.log q.1 / σ⁻¹ ≤ Real.log q.2 := by rwa [div_inv_eq_mul]
    have hs := (check_tau σ hσ h0s h1s p.1 p.2 q.1 q.2 hp1 hp2 hq1 hq2 hps hpi hqs hqi).1
    have hi := (check_tau σ⁻¹ hσi h0i h1i p.1 p.2 q.1 q.2 hp1 hp2 hq1 hq2 hpi' hps' hqi' hqs').1
    have hmem : c1InfMap p q ∈ shift (lowerBoundSet σ ε) δ :=
      check_goal (c1InfMap p q).1 (c1InfMap p q).2 (by simp only [c1InfMap_fst]; positivity)
        (by simp only [c1InfMap_snd]; linarith [le_max_left (p.1 / 2) q.2]) hs hi
    exact (shift (lowerBoundSet σ ε) δ).upper hle hmem
  · obtain ⟨hp1, hp2, hps, hpi⟩ := (mem_lowerBoundSet_iff hσ).1 hp
    obtain ⟨hq1, hq2, hqs, hqi⟩ := (mem_lowerBoundSet_iff hσ).1 hq
    have hpi' : ε - Real.log p.1 * σ⁻¹ ≤ Real.log p.2 := by rwa [← div_eq_mul_inv]
    have hps' : ε - Real.log p.1 / σ⁻¹ ≤ Real.log p.2 := by rwa [div_inv_eq_mul]
    have hqi' : ε - Real.log q.1 * σ⁻¹ ≤ Real.log q.2 := by rwa [← div_eq_mul_inv]
    have hqs' : ε - Real.log q.1 / σ⁻¹ ≤ Real.log q.2 := by rwa [div_inv_eq_mul]
    have hs := (check_tau σ hσ h0s h1s p.1 p.2 q.1 q.2 hp1 hp2 hq1 hq2 hps hpi hqs hqi).2
    have hi := (check_tau σ⁻¹ hσi h0i h1i p.1 p.2 q.1 q.2 hp1 hp2 hq1 hq2 hpi' hps' hqi' hqs').2
    have hmem : c2InfMap p q ∈ shift (lowerBoundSet σ ε) δ :=
      check_goal (c2InfMap p q).1 (c2InfMap p q).2
        (by simp only [c2InfMap_fst]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _))
        (by simp only [c2InfMap_snd]; positivity) hs hi
    exact (shift (lowerBoundSet σ ε) δ).upper hle hmem

/-! ## Concrete Lower-Bound Constants and Verification (`main.tex:468-479`) -/

/-- Lower-bound shift constant `δ = 0.5667` (`main.tex:470`). -/
@[expose] noncomputable def deltaLB : ℝ := 5667 / 10000

/-- Lower-bound offset constant `ε = 0.10995` (`main.tex:470`). -/
@[expose] noncomputable def epsLB : ℝ := 10995 / 100000

/-- Lower-bound slope constant `σ = 2.01979` (`main.tex:470`). -/
@[expose] noncomputable def sigmaLB : ℝ := 201979 / 100000

private theorem exp_le_taylor_ub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial) +
      x ^ n * ((n : ℝ) + 1) / (n.factorial * (n : ℝ)) :=
  Real.exp_bound' hx0 hx1 hn

private theorem taylor_lb_le_exp {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    (∑ m ∈ Finset.range n, x ^ m / m.factorial) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx0 n

private theorem f0MinVal_sigmaLB_ge : deltaLB ≤ f0MinVal epsLB sigmaLB := by
  dsimp [deltaLB, f0MinVal, epsLB, sigmaLB]
  have hlog2 := Real.log_two_gt_d9
  have hx : (0.2712 : ℝ) ≤ (201979 / 100000 - 1) * (10995 / 100000 + Real.log 2) /
      (1 + 201979 / 100000) := by
    have hcoef : (201979 / 100000 - 1) * (10995 / 100000 + Real.log 2) /
        (1 + 201979 / 100000 : ℝ) =
        (101979 / 301979 : ℝ) * (10995 / 100000 + Real.log 2) := by ring
    rw [hcoef]; linarith
  have hlb : (1.31 : ℝ) ≤ Real.exp 0.2712 := by
    have h := taylor_lb_le_exp (x := (0.2712 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    linarith [h]
  have hub : Real.exp (5667 / 10000 : ℝ) ≤ 1.77 := by
    have h := exp_le_taylor_ub (x := (5667 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 5)
      (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp_le : Real.exp (5667 / 10000 : ℝ) ≤
      1 + Real.exp ((201979 / 100000 - 1) * (10995 / 100000 + Real.log 2) /
        (1 + 201979 / 100000)) := by
    have h1 : Real.exp 0.2712 ≤
        Real.exp ((201979 / 100000 - 1) * (10995 / 100000 + Real.log 2) /
          (1 + 201979 / 100000)) := Real.exp_le_exp.2 hx
    linarith
  rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
  exact hexp_le

private theorem f0MinVal_inv_sigmaLB_ge : deltaLB ≤ f0MinVal epsLB sigmaLB⁻¹ := by
  dsimp [deltaLB, f0MinVal, epsLB, sigmaLB]
  have hlog2 := Real.log_two_lt_d9
  have harg : ((201979 / 100000 : ℝ)⁻¹ - 1) * (10995 / 100000 + Real.log 2) /
      (1 + (201979 / 100000)⁻¹) =
      -((101979 / 301979 : ℝ) * (10995 / 100000 + Real.log 2)) := by
    norm_num; ring
  rw [harg]
  set x := (101979 / 301979 : ℝ) * (10995 / 100000 + Real.log 2)
  set xHi : ℝ := (101979 / 301979 : ℝ) * (10995 / 100000 + 0.6931471808)
  have hx_le : x ≤ xHi := by dsimp [x, xHi]; linarith
  have hδ_ub : Real.exp (5667 / 10000 : ℝ) ≤ 176244139 / 100000000 := by
    have h := exp_le_taylor_ub (x := (5667 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 10)
      (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hx_ub : Real.exp xHi ≤ 131154753 / 100000000 := by
    have h := exp_le_taylor_ub (x := xHi) (by dsimp [xHi]; norm_num) (by dsimp [xHi]; norm_num)
      (n := 8) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp [xHi] at h
    norm_num at h
    linarith
  have hexp_x : Real.exp x ≤ 131154753 / 100000000 := (Real.exp_le_exp.2 hx_le).trans hx_ub
  have hprod : (Real.exp (5667 / 10000 : ℝ) - 1) * Real.exp x ≤ 1 := by
    have h1 : 0 ≤ Real.exp (5667 / 10000 : ℝ) - 1 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 5667 / 10000)]
    have h2 : (Real.exp (5667 / 10000 : ℝ) - 1) * Real.exp x ≤
        (176244139 / 100000000 - 1) * (131154753 / 100000000) := by nlinarith
    linarith [h2, (by norm_num : ((176244139 / 100000000 : ℝ) - 1) * (131154753 / 100000000) ≤ 1)]
  have hexp_le : Real.exp (5667 / 10000 : ℝ) ≤ 1 + Real.exp (-x) := by
    rw [Real.exp_neg]
    have hp := Real.exp_pos x
    have hdiv := (le_div_iff₀ hp).2 hprod
    rw [one_div] at hdiv
    linarith
  rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
  exact hexp_le

private theorem f1MinVal_sigmaLB_ge : deltaLB ≤ f1MinVal epsLB sigmaLB := by
  dsimp [deltaLB, f1MinVal, epsLB, sigmaLB]
  rw [softmax_zero_left]
  have h1s : (0 : ℝ) < 1 + 201979 / 100000 := by norm_num
  rw [le_div_iff₀ h1s, ← Real.exp_le_exp, Real.exp_log (by positivity)]
  have hlog2 := Real.log_two_gt_d9
  set y : ℝ := (5667 / 10000) * (1 + 201979 / 100000)
  set zLo : ℝ := (201979 / 100000 - 1) * (10995 / 100000) + 201979 / 100000 * 0.6931471803
  have hz_le : zLo ≤ (201979 / 100000 - 1) * (10995 / 100000) +
      201979 / 100000 * Real.log 2 := by dsimp [zLo]; linarith
  have hy_half : Real.exp (y / 2) ≤ 235292092 / 100000000 := by
    have h := exp_le_taylor_ub (x := y / 2) (by dsimp [y]; norm_num) (by dsimp [y]; norm_num)
      (n := 10) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp [y] at h; norm_num at h; linarith
  have hy_ub : Real.exp y ≤ (235292092 / 100000000 : ℝ) ^ 2 := by
    have hsq : Real.exp y = (Real.exp (y / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    have hnn : 0 ≤ Real.exp (y / 2) := (Real.exp_pos _).le
    nlinarith
  have hz_half : (212988676 / 100000000 : ℝ) ≤ Real.exp (zLo / 2) := by
    have h := taylor_lb_le_exp (x := zLo / 2) (by dsimp [zLo]; norm_num) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp [zLo] at h; norm_num at h; linarith
  have hz_lb : (212988676 / 100000000 : ℝ) ^ 2 ≤ Real.exp zLo := by
    have hsq : Real.exp zLo = (Real.exp (zLo / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]; nlinarith
  have hz_exp := hz_lb.trans (Real.exp_le_exp.2 hz_le)
  have hnum : (235292092 / 100000000 : ℝ) ^ 2 ≤ 1 + (212988676 / 100000000 : ℝ) ^ 2 := by
    norm_num
  exact hy_ub.trans (hnum.trans (by linarith))

private theorem f1MinVal_inv_sigmaLB_ge : deltaLB ≤ f1MinVal epsLB sigmaLB⁻¹ := by
  dsimp [deltaLB, f1MinVal, epsLB, sigmaLB]
  rw [softmax_zero_left]
  have h1s : (0 : ℝ) < 1 + (201979 / 100000 : ℝ)⁻¹ := by norm_num
  rw [le_div_iff₀ h1s, ← Real.exp_le_exp, Real.exp_log (by positivity)]
  have hlog2 := Real.log_two_gt_d9
  set y : ℝ := (5667 / 10000) * (1 + (201979 / 100000 : ℝ)⁻¹)
  set zLo : ℝ := ((201979 / 100000 : ℝ)⁻¹ - 1) * (10995 / 100000) +
      (201979 / 100000 : ℝ)⁻¹ * 0.6931471803
  have hz_le : zLo ≤ ((201979 / 100000 : ℝ)⁻¹ - 1) * (10995 / 100000) +
      (201979 / 100000 : ℝ)⁻¹ * Real.log 2 := by
    dsimp [zLo]
    have hpos : (0 : ℝ) < (201979 / 100000 : ℝ)⁻¹ := by norm_num
    nlinarith
  have hy_ub : Real.exp y ≤ 2333278 / 1000000 := by
    have h := exp_le_taylor_ub (x := y) (by dsimp [y]; norm_num) (by dsimp [y]; norm_num)
      (n := 10) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp [y] at h; norm_num at h; linarith
  have hz_lb : (1333309 / 1000000 : ℝ) ≤ Real.exp zLo := by
    have h := taylor_lb_le_exp (x := zLo) (by dsimp [zLo]; norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp [zLo] at h; norm_num at h; linarith
  have hz_exp := hz_lb.trans (Real.exp_le_exp.2 hz_le)
  linarith

/-- Lemma `lemma_lower_bound` (`main.tex:468-472`): for `δ = 0.5667`, `ε = 0.10995`, and
`σ = 2.01979`, `N^∞(S) ≥ Δ(S, δ)`. -/
theorem lemma_lower_bound :
    shift (lowerBoundSet sigmaLB epsLB) deltaLB ≤ advanceInf (lowerBoundSet sigmaLB epsLB) :=
  shift_lowerBoundSet_le_advanceInf_of_bounds (by dsimp [sigmaLB]; norm_num)
    f0MinVal_sigmaLB_ge f0MinVal_inv_sigmaLB_ge f1MinVal_sigmaLB_ge f1MinVal_inv_sigmaLB_ge

/-- Base case `S_2 ≥ S(σ, ε)` (`main.tex:484`). -/
theorem lowerBoundSet_le_upperGridSet_two :
    lowerBoundSet sigmaLB epsLB ≤ upperGridSet 2 := by
  rw [upperGridSet_two]
  intro p hp
  rcases mem_upperClosure.1 hp with ⟨_, rfl, hw, hh⟩
  have hmem32 : ((3 : ℝ), (2 : ℝ)) ∈ lowerBoundSet sigmaLB epsLB := by
    rw [mem_lowerBoundSet_iff (by dsimp [sigmaLB]; norm_num)]
    have hlog2 := Real.log_two_gt_d9
    have hlog3 := Real.log_three_gt_d9
    dsimp [sigmaLB, epsLB]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  exact (lowerBoundSet sigmaLB epsLB).upper ⟨hw, hh⟩ hmem32

/-- Inductive lower bound `S_l ≥ Δ(S, (l - 2) * δ)` for all `l ≥ 2` (`main.tex:486-487`). -/
theorem shift_lowerBoundSet_le_upperGridSet {l : ℕ} (hl : 2 ≤ l) :
    shift (lowerBoundSet sigmaLB epsLB) (((l - 2 : ℕ) : ℝ) * deltaLB) ≤ upperGridSet l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction k with
  | zero =>
    simp only [zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, shift_zero]
    exact lowerBoundSet_le_upperGridSet_two
  | succ k ih =>
    have hstep1 : shift (lowerBoundSet sigmaLB epsLB)
        ((((k + 1 + 2 - 2 : ℕ) : ℝ)) * deltaLB) ≤
        advance (shift (lowerBoundSet sigmaLB epsLB) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB)) := by
      have heq : ((((k + 1 + 2 - 2 : ℕ) : ℝ)) * deltaLB) =
          deltaLB + (((k + 2 - 2 : ℕ) : ℝ) * deltaLB) := by
        have h1 : k + 1 + 2 - 2 = k + 1 := by omega
        have h2 : k + 2 - 2 = k := by omega
        rw [h1, h2]; push_cast; ring
      rw [heq, ← shift_shift]
      calc shift (shift (lowerBoundSet sigmaLB epsLB) deltaLB) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB)
          ≤ shift (advanceInf (lowerBoundSet sigmaLB epsLB)) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB) :=
            shift_mono lemma_lower_bound _
        _ = advanceInf (shift (lowerBoundSet sigmaLB epsLB) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB)) :=
            (advanceInf_shift _ _).symm
        _ ≤ advance (shift (lowerBoundSet sigmaLB epsLB) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB)) :=
            lemma_advance_lower_bound _
    have hstep2 : advance (shift (lowerBoundSet sigmaLB epsLB) (((k + 2 - 2 : ℕ) : ℝ) * deltaLB)) ≤
        upperGridSet (k + 1 + 2) := by
      have hN := lemma_N_advance_S (l := k + 2) (by omega)
      have heq : k + 2 + 1 = k + 1 + 2 := by omega
      rw [heq] at hN
      rw [← hN]
      exact advance_mono (ih (by omega))
    exact hstep1.trans hstep2

/-- Every point `(w, h) ∈ S(σ, ε)` satisfies `w * h ≥ exp ε` (`main.tex:489`). -/
theorem exp_eps_le_mul_of_mem_lowerBoundSet {σ ε : ℝ} (hσ : 1 < σ) {p : ℝ × ℝ}
    (hp : p ∈ lowerBoundSet σ ε) : Real.exp ε ≤ p.1 * p.2 := by
  obtain ⟨hp1, hp2, h1, h2⟩ := (mem_lowerBoundSet_iff (by linarith)).1 hp
  have hlog : ε ≤ Real.log (p.1 * p.2) := by
    rw [Real.log_mul hp1.ne' hp2.ne']
    rcases le_total 0 (Real.log p.1) with hnn | hnp
    · have hdiv : Real.log p.1 / σ ≤ Real.log p.1 := div_le_self hnn hσ.le
      linarith
    · have hmul : Real.log p.1 * σ ≤ Real.log p.1 := by nlinarith
      linarith
  rw [← Real.exp_log (mul_pos hp1 hp2)]
  exact Real.exp_le_exp.2 hlog

/-- Numerical exponent comparison `2 * deltaLB / log 3 > 1.031` (`main.tex:477`). -/
theorem lower_bound_exponent_gt : (1031 / 1000 : ℝ) < 2 * deltaLB / Real.log 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_lt := Real.log_three_lt_d9
  rw [lt_div_iff₀ hlog3_pos]
  dsimp [deltaLB]
  linarith

/-- Explicit area lower bound for every `T_l ≤ (w, h)` (`main.tex:475-493`):
for all `l ≥ 2` and `T_l ≤ (w, h)`, `exp(2 * (l - 2) * deltaLB + epsLB) ≤ w * h`. -/
theorem lower_bound_treeFits_exp {l w h : ℕ} (hl : 2 ≤ l) (hfit : TreeFits l w h) :
    Real.exp (2 * ((l - 2 : ℕ) : ℝ) * deltaLB + epsLB) ≤ (w : ℝ) * (h : ℝ) := by
  have hmem : ((w : ℝ), (h : ℝ)) ∈ upperGridSet l :=
    mem_upperGridSet_iff.2 ⟨w, h, hfit, le_rfl, le_rfl⟩
  have hsh := shift_lowerBoundSet_le_upperGridSet hl hmem
  obtain ⟨q, hq, hqeq⟩ := mem_shift_iff_exists.1 hsh
  have hw : (w : ℝ) = q.1 * Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB) := congrArg Prod.fst hqeq
  have hh : (h : ℝ) = q.2 * Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB) := congrArg Prod.snd hqeq
  have hmul_q : Real.exp epsLB ≤ q.1 * q.2 :=
    exp_eps_le_mul_of_mem_lowerBoundSet (by dsimp [sigmaLB]; norm_num) hq
  rw [hw, hh]
  calc Real.exp (2 * ((l - 2 : ℕ) : ℝ) * deltaLB + epsLB)
      = Real.exp epsLB * (Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB) *
          Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ (q.1 * q.2) * (Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB) *
          Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB)) :=
        mul_le_mul_of_nonneg_right hmul_q (by positivity)
    _ = (q.1 * Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB)) *
          (q.2 * Real.exp (((l - 2 : ℕ) : ℝ) * deltaLB)) := by ring

/-- Explicit multiplicative-constant lower bound in terms of `n = numNodes l` (`main.tex:475-479`):
there exists `c > 0` such that for every `l ≥ 1` and every `T_l ≤ (w, h)`,
`c * n ^ (2 * deltaLB / log 3) ≤ w * h` and `c * n ^ 1.031 ≤ w * h`. -/
theorem lower_bound_treeFits_area :
    ∃ c > 0, ∀ {l w h : ℕ}, 1 ≤ l → TreeFits l w h →
      c * (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) ≤ (w : ℝ) * (h : ℝ) ∧
      c * (numNodes l : ℝ) ^ (1031 / 1000 : ℝ) ≤ (w : ℝ) * (h : ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp_pos : 0 < 2 * deltaLB / Real.log 3 := by dsimp [deltaLB]; positivity
  let c : ℝ := min 1 (Real.exp (epsLB - 4 * deltaLB))
  refine ⟨c, by positivity, ?_⟩
  intro l w h hl hfit
  have hn1 : (1 : ℝ) ≤ (numNodes l : ℝ) := by exact_mod_cast numNodes_pos hl
  have hpow_cmp : (numNodes l : ℝ) ^ (1031 / 1000 : ℝ) ≤
      (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) :=
    Real.rpow_le_rpow_of_exponent_le hn1 lower_bound_exponent_gt.le
  have hmain : c * (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) ≤ (w : ℝ) * (h : ℝ) := by
    by_cases hl2 : 2 ≤ l
    · have hexp_lb := lower_bound_treeFits_exp hl2 hfit
      have hn_le : (numNodes l : ℝ) ≤ (3 : ℝ) ^ l := by exact_mod_cast numNodes_le_pow l
      have hrpow_le : (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) ≤
          Real.exp (2 * (l : ℝ) * deltaLB) := by
        calc (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3)
            ≤ ((3 : ℝ) ^ l) ^ (2 * deltaLB / Real.log 3) :=
              Real.rpow_le_rpow (by positivity) hn_le hexp_pos.le
          _ = Real.exp (Real.log ((3 : ℝ) ^ l) * (2 * deltaLB / Real.log 3)) := by
              rw [Real.rpow_def_of_pos (by positivity)]
          _ = Real.exp (2 * (l : ℝ) * deltaLB) := by
              rw [Real.log_pow]; congr 1; field_simp [hlog3.ne']
      have hcast : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
        rw [Nat.cast_sub hl2]; norm_num
      have hmul : Real.exp (epsLB - 4 * deltaLB) * Real.exp (2 * (l : ℝ) * deltaLB) =
          Real.exp (2 * ((l - 2 : ℕ) : ℝ) * deltaLB + epsLB) := by
        rw [← Real.exp_add, hcast]; congr 1; ring
      calc c * (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3)
          ≤ Real.exp (epsLB - 4 * deltaLB) * Real.exp (2 * (l : ℝ) * deltaLB) :=
            mul_le_mul (min_le_right _ _) hrpow_le (by positivity) (by positivity)
        _ = Real.exp (2 * ((l - 2 : ℕ) : ℝ) * deltaLB + epsLB) := hmul
        _ ≤ (w : ℝ) * (h : ℝ) := hexp_lb
    · have hl1 : l = 1 := by omega
      subst hl1
      obtain ⟨_, _, hw1, hh1⟩ := treeFits_odd_pos hfit
      have hwh : (1 : ℝ) ≤ (w : ℝ) * (h : ℝ) := by
        have : 1 ≤ w * h := Nat.mul_pos hw1 hh1
        exact_mod_cast this
      have hn : (numNodes 1 : ℝ) = 1 := by simp [numNodes]
      rw [hn, Real.one_rpow, mul_one]
      exact (min_le_left _ _).trans hwh
  exact ⟨hmain, (mul_le_mul_of_nonneg_left hpow_cmp (by positivity)).trans hmain⟩

/-- Main Lower Bound Theorem (`main.tex:475-479`):
`n ^ (2 * deltaLB / log 3) = O(minSubtreeSepArea l)` and `n ^ 1.031 = O(minSubtreeSepArea l)`
(i.e. `minSubtreeSepArea l = Ω(n^{2δ / log 3}) ≥ Ω(n^{1.031})`). -/
theorem lower_bound_area_isBigO :
    (fun l => (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3)) =O[Filter.atTop]
      (fun l => (minSubtreeSepArea l : ℝ)) ∧
    (fun l => (numNodes l : ℝ) ^ (1031 / 1000 : ℝ)) =O[Filter.atTop]
      (fun l => (minSubtreeSepArea l : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := lower_bound_treeFits_area
  have hmin_ge : ∀ l ≥ 1,
      c * (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) ≤ (minSubtreeSepArea l : ℝ) ∧
      c * (numNodes l : ℝ) ^ (1031 / 1000 : ℝ) ≤ (minSubtreeSepArea l : ℝ) := by
    intro l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
    -- The set of valid areas at level k + 1 is nonempty (witnessed by a Sym12Plan)
    have hplan : ∃ p : Sym12Plan (k + 1), True := by
      clear hl; induction k with
      | zero => exact ⟨.base, trivial⟩
      | succ k ih => rcases ih with ⟨p, _⟩; exact ⟨.c1 p p, trivial⟩
    rcases hplan with ⟨p₀, _⟩
    obtain ⟨w, h, hfit, heq⟩ := minSubtreeSepArea_mem ⟨p₀.width, p₀.height, p₀.treeFits⟩
    rw [heq]; push_cast
    exact hbound (by omega) hfit
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, Filter.eventually_atTop.2 ⟨1, fun l hl => ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := (hmin_ge l hl).1
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, Filter.eventually_atTop.2 ⟨1, fun l hl => ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := (hmin_ge l hl).2
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1

/-- Abstract / general subtree-separation lower bound: EVERY straight-line orthogonal drawing of
`T_l` satisfying the subtree separation property (without requiring middle vertical line or empty
top ray) has area `Ω(n^{2 * deltaLB / log 3}) ≥ Ω(n^{1.031})`. -/
theorem lower_bound_general_subtreeSep_isBigO :
    (fun l => (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3)) =O[Filter.atTop]
      (fun l => (minGeneralSubtreeSepArea l : ℝ)) ∧
    (fun l => (numNodes l : ℝ) ^ (1031 / 1000 : ℝ)) =O[Filter.atTop]
      (fun l => (minGeneralSubtreeSepArea l : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := lower_bound_treeFits_area
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp_pos : 0 < 2 * deltaLB / Real.log 3 := by dsimp [deltaLB]; positivity
  -- Compare numNodes (k + 2) ≤ 4 * numNodes (k + 1)
  have hratio : ∀ k : ℕ, (numNodes (k + 2) : ℝ) ≤ 4 * (numNodes (k + 1) : ℝ) := by
    intro k
    have h1 : numNodes (k + 2) = 1 + 3 * numNodes (k + 1) := rfl
    have hpos : 1 ≤ numNodes (k + 1) := numNodes_pos (by omega)
    have : numNodes (k + 2) ≤ 4 * numNodes (k + 1) := by omega
    exact_mod_cast this
  have hmin_ge : ∀ l ≥ 2,
      (c / 4 ^ (2 * deltaLB / Real.log 3)) * (numNodes l : ℝ) ^ (2 * deltaLB / Real.log 3) ≤
        (minGeneralSubtreeSepArea l : ℝ) := by
    intro l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hplan : ∃ p : Sym12Plan (k + 2), True := by
      clear hl; induction k with
      | zero => exact ⟨.c1 .base .base, trivial⟩
      | succ k ih => rcases ih with ⟨p, _⟩; exact ⟨.c1 p p, trivial⟩
    rcases hplan with ⟨p₀, _⟩
    obtain ⟨w, h, _, _, D, hsep, heq⟩ := minGeneralSubtreeSepArea_mem
      ⟨p₀.width, p₀.height, p₀.width_pos,
        p₀.height_pos, p₀.toDrawing, p₀.toDrawing_subtreeSeparation⟩
    obtain ⟨p, hparea⟩ := exists_sym12_pred_area_le_of_subtreeSep D hsep
    have hpb := (hbound (l := k + 1) (by omega) p.treeFits).1
    have hpa : ((p.width : ℝ) * (p.height : ℝ)) ≤ (minGeneralSubtreeSepArea (k + 2) : ℝ) := by
      rw [heq]; exact_mod_cast hparea
    have hpow : (numNodes (k + 2) : ℝ) ^ (2 * deltaLB / Real.log 3) ≤
        4 ^ (2 * deltaLB / Real.log 3) * (numNodes (k + 1) : ℝ) ^ (2 * deltaLB / Real.log 3) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hratio k) hexp_pos.le
    have h4pos : (0 : ℝ) < 4 ^ (2 * deltaLB / Real.log 3) := by positivity
    calc (c / 4 ^ (2 * deltaLB / Real.log 3)) *
            (numNodes (k + 2) : ℝ) ^ (2 * deltaLB / Real.log 3)
        ≤ (c / 4 ^ (2 * deltaLB / Real.log 3)) *
            (4 ^ (2 * deltaLB / Real.log 3) *
              (numNodes (k + 1) : ℝ) ^ (2 * deltaLB / Real.log 3)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = c * (numNodes (k + 1) : ℝ) ^ (2 * deltaLB / Real.log 3) := by
          field_simp [h4pos.ne']
      _ ≤ (p.width : ℝ) * (p.height : ℝ) := hpb
      _ ≤ (minGeneralSubtreeSepArea (k + 2) : ℝ) := hpa
  let c' : ℝ := c / 4 ^ (2 * deltaLB / Real.log 3)
  have hc' : 0 < c' := by dsimp [c']; positivity
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c'⁻¹, Filter.eventually_atTop.2 ⟨2, fun l hl => ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left (hmin_ge l hl) (inv_pos.2 hc').le
    rwa [← mul_assoc, inv_mul_cancel₀ hc'.ne', one_mul] at h1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c'⁻¹, Filter.eventually_atTop.2 ⟨2, fun l hl => ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hn1 : (1 : ℝ) ≤ (numNodes l : ℝ) := by exact_mod_cast numNodes_pos (by omega)
    have hcmp := Real.rpow_le_rpow_of_exponent_le hn1 lower_bound_exponent_gt.le
    have h1 := mul_le_mul_of_nonneg_left (hmin_ge l hl) (inv_pos.2 hc').le
    rw [← mul_assoc, inv_mul_cancel₀ hc'.ne', one_mul] at h1
    exact hcmp.trans h1

/-! ## Operator `P(S) = Δ(N^∞(S), -δ)` and the Limiting-Curve Conjecture (`main.tex:673-687`) -/

/-- Exact-constants system (`main.tex:583-590`, `equation_for_exact_constants`):
`δ = f_{1,σ}(-log 2) = f_{1,1/σ}(-log 2) = f_{0,1/σ}(φ₀)` and `f_{0,σ}(φ₀) > δ`. -/
def SatisfiesExactConstants (σ ε δ : ℝ) : Prop :=
  1 < σ ∧
  δ = f1 ε σ (-Real.log 2) ∧
  δ = f1 ε σ⁻¹ (-Real.log 2) ∧
  δ = f0 ε σ⁻¹ (((σ⁻¹ - 1) * ε - Real.log 4) / (1 + σ⁻¹)) ∧
  δ < f0 ε σ (((σ - 1) * ε - Real.log 4) / (1 + σ))

private noncomputable def exactG1 (σ ε : ℝ) : ℝ :=
  f1MinVal ε σ - f1MinVal ε σ⁻¹

private theorem exactG1_strictMono_eps {σ : ℝ} (hσ : 1 < σ) : StrictMono (exactG1 σ) := by
  intro ε₁ ε₂ hlt
  have hσpos : 0 < σ := by linarith
  have h1s : 0 < 1 + σ := by linarith
  have h1i : 0 < 1 + σ⁻¹ := by positivity
  have hinv_lt : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hσ
  have ha : f1MinVal ε₁ σ < f1MinVal ε₂ σ := by
    dsimp [f1MinVal]; rw [softmax_zero_left, softmax_zero_left]
    apply div_lt_div_of_pos_right _ h1s
    apply Real.log_lt_log (by positivity)
    linarith [Real.exp_lt_exp.2 (show (σ - 1) * ε₁ + σ * Real.log 2 <
      (σ - 1) * ε₂ + σ * Real.log 2 by nlinarith)]
  have hb : f1MinVal ε₂ σ⁻¹ < f1MinVal ε₁ σ⁻¹ := by
    dsimp [f1MinVal]; rw [softmax_zero_left, softmax_zero_left]
    apply div_lt_div_of_pos_right _ h1i
    apply Real.log_lt_log (by positivity)
    linarith [Real.exp_lt_exp.2 (show (σ⁻¹ - 1) * ε₂ + σ⁻¹ * Real.log 2 <
      (σ⁻¹ - 1) * ε₁ + σ⁻¹ * Real.log 2 by nlinarith)]
  dsimp [exactG1]; linarith

private theorem f1MinVal_strictMono_eps {τ : ℝ} (hτ : 1 < τ) :
    StrictMono (fun ε => f1MinVal ε τ) := by
  intro ε₁ ε₂ hlt
  dsimp [f1MinVal]; rw [softmax_zero_left, softmax_zero_left]
  apply div_lt_div_of_pos_right _ (by linarith)
  apply Real.log_lt_log (by positivity)
  linarith [Real.exp_lt_exp.2 (show (τ - 1) * ε₁ + τ * Real.log 2 <
    (τ - 1) * ε₂ + τ * Real.log 2 by nlinarith)]

private theorem f0MinVal_strictAnti_eps {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    StrictAnti (fun ε => f0MinVal ε τ) := by
  intro ε₁ ε₂ hlt
  dsimp [f0MinVal]
  apply Real.log_lt_log (by positivity)
  have h1τ : 0 < 1 + τ := by linarith
  have hexp : (τ - 1) * (ε₂ + Real.log 2) / (1 + τ) <
      (τ - 1) * (ε₁ + Real.log 2) / (1 + τ) := by
    apply div_lt_div_of_pos_right _ h1τ
    nlinarith
  linarith [Real.exp_lt_exp.2 hexp]

private theorem exactG1_zero_neg {σ : ℝ} (hσ : (3 / 2 : ℝ) ≤ σ) : exactG1 σ 0 < 0 := by
  have hσpos : 0 < σ := by linarith
  have h1s : 0 < 1 + σ := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp [exactG1, f1MinVal]
  simp only [softmax_zero_left, mul_zero, zero_add]
  have h1i : 1 + σ⁻¹ = (1 + σ) / σ := by field_simp [hσpos.ne']; ring
  rw [h1i, div_div_eq_mul_div, sub_lt_zero]
  apply div_lt_div_of_pos_right _ h1s
  -- Lower bound: σ * log(1 + exp(σ⁻¹ * log 2)) ≥ (σ + 1/2) * log 2 via (1 - √a)^2 ≥ 0
  have hsq : 2 * Real.exp (σ⁻¹ * Real.log 2 / 2) ≤ 1 + Real.exp (σ⁻¹ * Real.log 2) := by
    have he : Real.exp (σ⁻¹ * Real.log 2 / 2) * Real.exp (σ⁻¹ * Real.log 2 / 2) =
        Real.exp (σ⁻¹ * Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (1 - Real.exp (σ⁻¹ * Real.log 2 / 2))]
  have hlb : (σ + 1 / 2) * Real.log 2 ≤ Real.log (1 + Real.exp (σ⁻¹ * Real.log 2)) * σ := by
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog hσpos.le
    have hsimp : (Real.log 2 + σ⁻¹ * Real.log 2 / 2) * σ = (σ + 1 / 2) * Real.log 2 := by
      field_simp [hσpos.ne']
    linarith
  -- Upper bound: log(1 + exp(σ * log 2)) < (σ + 1/2) * log 2 for σ ≥ 3/2
  have hsqrt2 : (7 / 5 : ℝ) < Real.exp (Real.log 2 / 2) := by
    have hsq2 : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_log (by norm_num)
    nlinarith [Real.exp_pos (Real.log 2 / 2)]
  have h2_32 : (141 / 50 : ℝ) < Real.exp ((3 / 2 : ℝ) * Real.log 2) := by
    have hsq8 : Real.exp ((3 / 2 : ℝ) * Real.log 2) * Real.exp ((3 / 2 : ℝ) * Real.log 2) = 8 := by
      rw [← Real.exp_add]
      have : (3 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.log 2 = Real.log (2 ^ (3 : ℕ)) := by
        rw [Real.log_pow]; norm_num; ring
      rw [this, Real.exp_log (by norm_num)]; norm_num
    nlinarith [Real.exp_pos ((3 / 2 : ℝ) * Real.log 2)]
  have hx : (141 / 50 : ℝ) < Real.exp (σ * Real.log 2) :=
    h2_32.trans_le (Real.exp_le_exp.2 (by nlinarith))
  have hub_exp : 1 + Real.exp (σ * Real.log 2) <
      Real.exp (Real.log 2 / 2) * Real.exp (σ * Real.log 2) := by nlinarith
  have hub : Real.log (1 + Real.exp (σ * Real.log 2)) < (σ + 1 / 2) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) hub_exp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    linarith
  exact hub.trans_le hlb

private theorem exactG1_two_pos {σ : ℝ} (hσlo : (3 / 2 : ℝ) ≤ σ) : 0 < exactG1 σ 2 := by
  have hσpos : 0 < σ := by linarith
  have h1s : 0 < 1 + σ := by linarith
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hinv_le : σ⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ hσpos (by norm_num)]; linarith
  dsimp [exactG1, f1MinVal]; rw [softmax_zero_left, softmax_zero_left, sub_pos]
  have hhi : Real.log (1 + Real.exp ((σ⁻¹ - 1) * 2 + σ⁻¹ * Real.log 2)) / (1 + σ⁻¹) < 7 / 10 := by
    have hneg : (σ⁻¹ - 1) * 2 + σ⁻¹ * Real.log 2 < 0 := by nlinarith
    have hexp1 : Real.exp ((σ⁻¹ - 1) * 2 + σ⁻¹ * Real.log 2) < 1 := Real.exp_lt_one_iff.2 hneg
    have hlog_lt : Real.log (1 + Real.exp ((σ⁻¹ - 1) * 2 + σ⁻¹ * Real.log 2)) < Real.log 2 :=
      Real.log_lt_log (by positivity) (by linarith)
    have hden : (1 : ℝ) < 1 + σ⁻¹ := by linarith [inv_pos.2 hσpos]
    have hdiv : Real.log (1 + Real.exp ((σ⁻¹ - 1) * 2 + σ⁻¹ * Real.log 2)) / (1 + σ⁻¹) <
        Real.log 2 / 1 := by
      rw [div_one, div_lt_iff₀ (by linarith)]
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    linarith
  have hlo : (4 / 5 : ℝ) < Real.log (1 + Real.exp ((σ - 1) * 2 + σ * Real.log 2)) / (1 + σ) := by
    have h1 : (σ - 1) * 2 + σ * Real.log 2 <
        Real.log (1 + Real.exp ((σ - 1) * 2 + σ * Real.log 2)) :=
      calc (σ - 1) * 2 + σ * Real.log 2
          = Real.log (Real.exp ((σ - 1) * 2 + σ * Real.log 2)) := (Real.log_exp _).symm
        _ < Real.log (1 + Real.exp ((σ - 1) * 2 + σ * Real.log 2)) :=
            Real.log_lt_log (Real.exp_pos _) (by linarith)
    rw [lt_div_iff₀ h1s]
    nlinarith
  linarith

/-- Existence of exact constants `(σ, ε, δ)` satisfying `equation_for_exact_constants`
(`main.tex:583-590`), proving non-vacuity of `SatisfiesExactConstants`, `LimitingCurveConjecture`,
and `not_literal_limiting_curve_asymptotic`. -/
theorem exists_exact_constants : ∃ σ ε δ : ℝ, SatisfiesExactConstants σ ε δ := by
  have hg1_cont_eps : ∀ σ : ℝ, Continuous (exactG1 σ) := fun σ => by
    unfold exactG1 f1MinVal
    simp_rw [softmax_zero_left]
    apply Continuous.sub
    · apply Continuous.div_const
      exact (continuous_const.add (Real.continuous_exp.comp (by fun_prop))).log
        (fun _ => (add_pos one_pos (Real.exp_pos _)).ne')
    · apply Continuous.div_const
      exact (continuous_const.add (Real.continuous_exp.comp (by fun_prop))).log
        (fun _ => (add_pos one_pos (Real.exp_pos _)).ne')
  have hg1_cont_sig : ∀ ε : ℝ, ContinuousOn (fun σ => exactG1 σ ε) (Set.Icc (3 / 2) 3) := by
    intro ε
    have hne : ∀ σ ∈ Set.Icc (3 / 2 : ℝ) 3, σ ≠ 0 ∧ 1 + σ ≠ 0 ∧ 1 + σ⁻¹ ≠ 0 := by
      intro σ hσ; refine ⟨by linarith [hσ.1], by linarith [hσ.1], ?_⟩
      have : 0 < σ⁻¹ := inv_pos.2 (by linarith [hσ.1]); linarith
    have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (3 / 2) 3) :=
      continuousOn_inv₀.mono (fun x hx => (hne x hx).1)
    unfold exactG1 f1MinVal
    simp_rw [softmax_zero_left]
    apply ContinuousOn.sub
    · apply ContinuousOn.div
      · apply ContinuousOn.log
        · exact continuousOn_const.add (Real.continuous_exp.comp_continuousOn (by fun_prop))
        · intro x _; positivity
      · fun_prop
      · intro x hx; exact (hne x hx).2.1
    · apply ContinuousOn.div
      · apply ContinuousOn.log
        · exact continuousOn_const.add (Real.continuous_exp.comp_continuousOn
            (((hinv.sub continuousOn_const).mul continuousOn_const).add
              (hinv.mul continuousOn_const)))
        · intro x _; positivity
      · exact continuousOn_const.add hinv
      · intro x hx; exact (hne x hx).2.2
  have hex_eps : ∀ σ : ℝ, σ ∈ Set.Icc (3 / 2 : ℝ) 3 →
      ∃ ε ∈ Set.Icc (0 : ℝ) 2, exactG1 σ ε = 0 := by
    intro σ hσ
    have h0 := (exactG1_zero_neg hσ.1).le
    have h2 := (exactG1_two_pos hσ.1).le
    exact intermediate_value_Icc (by norm_num) (hg1_cont_eps σ).continuousOn ⟨h0, h2⟩
  let epsFn (σ : ℝ) : ℝ :=
    if h : σ ∈ Set.Icc (3 / 2 : ℝ) 3 then (hex_eps σ h).choose else 0
  have heps_mem : ∀ σ ∈ Set.Icc (3 / 2 : ℝ) 3, epsFn σ ∈ Set.Icc (0 : ℝ) 2 := by
    intro σ hσ; simp only [epsFn, hσ, ↓reduceDIte]; exact (hex_eps σ hσ).choose_spec.1
  have heps_eq : ∀ σ ∈ Set.Icc (3 / 2 : ℝ) 3, exactG1 σ (epsFn σ) = 0 := by
    intro σ hσ; simp only [epsFn, hσ, ↓reduceDIte]; exact (hex_eps σ hσ).choose_spec.2
  -- Continuity of epsFn on [3/2, 3] from strict monotonicity in ε
  have heps_cont : ContinuousOn epsFn (Set.Icc (3 / 2) 3) := by
    rw [Metric.continuousOn_iff]
    intro σ₀ hσ₀ r hr
    have hmono := exactG1_strictMono_eps (σ := σ₀) (by linarith [hσ₀.1])
    have hlo : exactG1 σ₀ (epsFn σ₀ - r / 2) < 0 := by
      rw [← heps_eq σ₀ hσ₀]; exact hmono (by linarith)
    have hhi : 0 < exactG1 σ₀ (epsFn σ₀ + r / 2) := by
      rw [← heps_eq σ₀ hσ₀]; exact hmono (by linarith)
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.1 (hg1_cont_sig (epsFn σ₀ - r / 2)) σ₀ hσ₀
      (-exactG1 σ₀ (epsFn σ₀ - r / 2)) (by linarith)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.1 (hg1_cont_sig (epsFn σ₀ + r / 2)) σ₀ hσ₀
      (exactG1 σ₀ (epsFn σ₀ + r / 2)) hhi
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun σ hσ hdist => ?_⟩
    have h1' := h1 σ hσ (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2' := h2 σ hσ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq] at h1' h2' ⊢
    have hglo : exactG1 σ (epsFn σ₀ - r / 2) < 0 := by linarith [(abs_lt.1 h1').2]
    have hghi : 0 < exactG1 σ (epsFn σ₀ + r / 2) := by linarith [(abs_lt.1 h2').1]
    have hmono' := exactG1_strictMono_eps (σ := σ) (by linarith [hσ.1])
    have heq := heps_eq σ hσ
    have hgt : epsFn σ₀ - r / 2 < epsFn σ := hmono'.lt_iff_lt.1 (by linarith)
    have hlt : epsFn σ < epsFn σ₀ + r / 2 := hmono'.lt_iff_lt.1 (by linarith)
    rw [abs_lt]; constructor <;> linarith
  -- Define G(σ) = f1MinVal (epsFn σ) σ - f0MinVal (epsFn σ) σ⁻¹
  let G (σ : ℝ) : ℝ := f1MinVal (epsFn σ) σ - f0MinVal (epsFn σ) σ⁻¹
  have hG_cont : ContinuousOn G (Set.Icc (3 / 2) 3) := by
    have hne : ∀ σ ∈ Set.Icc (3 / 2 : ℝ) 3, σ ≠ 0 ∧ 1 + σ ≠ 0 ∧ 1 + σ⁻¹ ≠ 0 := by
      intro σ hσ; refine ⟨by linarith [hσ.1], by linarith [hσ.1], ?_⟩
      have : 0 < σ⁻¹ := inv_pos.2 (by linarith [hσ.1]); linarith
    have hinv : ContinuousOn (fun σ : ℝ => σ⁻¹) (Set.Icc (3 / 2) 3) :=
      continuousOn_inv₀.mono (fun x hx => (hne x hx).1)
    unfold G f1MinVal f0MinVal
    simp_rw [softmax_zero_left]
    apply ContinuousOn.sub
    · apply ContinuousOn.div
      · apply ContinuousOn.log
        · exact continuousOn_const.add (Real.continuous_exp.comp_continuousOn
            (((continuousOn_id.sub continuousOn_const).mul heps_cont).add
              (continuousOn_id.mul continuousOn_const)))
        · intro x _; positivity
      · fun_prop
      · intro x hx; exact (hne x hx).2.1
    · apply ContinuousOn.log
      · exact continuousOn_const.add (Real.continuous_exp.comp_continuousOn
          (((hinv.sub continuousOn_const).mul (heps_cont.add continuousOn_const)).div
            (continuousOn_const.add hinv) (fun x hx => (hne x hx).2.2)))
      · intro x _; positivity
  -- Sign at σ = 3/2: G(3/2) < 0
  have hG_lo : G (3 / 2) ≤ 0 := by
    have hlog2_gt := Real.log_two_gt_d9
    have hlog2_lt := Real.log_two_lt_d9
    have hu1_gt : (1139 / 1000 : ℝ) < ((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2 := by
      linarith
    have hu1_lt : ((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2 < 57 / 50 := by linarith
    have hu2_lt : ((3 / 2 : ℝ)⁻¹ - 1) * (1 / 5) + (3 / 2)⁻¹ * Real.log 2 < 2 / 5 := by
      norm_num; linarith
    have hu3_gt : (-18 / 100 : ℝ) <
        ((3 / 2 : ℝ)⁻¹ - 1) * ((1 / 5 : ℝ) + Real.log 2) / (1 + (3 / 2 : ℝ)⁻¹) := by
      norm_num; linarith
    have hexp_u1_lb : (31 / 10 : ℝ) < Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) +
        (3 / 2) * Real.log 2) := by
      have h := taylor_lb_le_exp (x := (1139 / 1000 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      exact lt_of_lt_of_le (by linarith) (h.trans (Real.exp_le_exp.2 hu1_gt.le))
    have hexp_u1_ub : Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2) <
        32 / 10 := by
      have hhalf := exp_le_taylor_ub (x := (57 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 6)
        (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hhalf
      norm_num at hhalf
      have hsq : Real.exp (57 / 50 : ℝ) = Real.exp (57 / 100 : ℝ) * Real.exp (57 / 100 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have h57 : Real.exp (57 / 50 : ℝ) < 32 / 10 := by
        rw [hsq]; nlinarith [Real.exp_pos (57 / 100 : ℝ)]
      exact (Real.exp_le_exp.2 hu1_lt.le).trans_lt h57
    have hexp_u2_ub : Real.exp (((3 / 2 : ℝ)⁻¹ - 1) * (1 / 5) + (3 / 2)⁻¹ * Real.log 2) <
        3 / 2 := by
      have h := exp_le_taylor_ub (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 5)
        (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      exact lt_of_le_of_lt ((Real.exp_le_exp.2 hu2_lt.le).trans h) (by linarith)
    have hexp_u3_lb : (4 / 5 : ℝ) < Real.exp (((3 / 2 : ℝ)⁻¹ - 1) *
        ((1 / 5 : ℝ) + Real.log 2) / (1 + (3 / 2 : ℝ)⁻¹)) := by
      have h := exp_le_taylor_ub (x := (9 / 50 : ℝ)) (by norm_num) (by norm_num) (n := 4)
        (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      have hinv_exp : (4 / 5 : ℝ) < Real.exp (-18 / 100 : ℝ) := by
        rw [show (-18 / 100 : ℝ) = -(9 / 50 : ℝ) by norm_num, Real.exp_neg,
          lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      exact hinv_exp.trans (Real.exp_lt_exp.2 hu3_gt)
    have hg1_pos : 0 < exactG1 (3 / 2) (1 / 5) := by
      dsimp [exactG1, f1MinVal]; rw [softmax_zero_left, softmax_zero_left, sub_pos]
      have h52 : (1 + (3 / 2 : ℝ)) = 5 / 2 := by norm_num
      have h53 : (1 + (3 / 2 : ℝ)⁻¹) = 5 / 3 := by norm_num
      rw [h52, h53]
      have hpow : (1 + Real.exp (((3 / 2 : ℝ)⁻¹ - 1) * (1 / 5) + (3 / 2)⁻¹ * Real.log 2)) ^ 3 <
          (1 + Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2)) ^ 2 := by
        have h1 : (1 + Real.exp (((3 / 2 : ℝ)⁻¹ - 1) * (1 / 5) + (3 / 2)⁻¹ * Real.log 2)) ^ 3 <
            (5 / 2 : ℝ) ^ 3 := by gcongr; linarith
        have h2 : (41 / 10 : ℝ) ^ 2 <
            (1 + Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2)) ^ 2 := by
          gcongr; linarith
        have hnum : (5 / 2 : ℝ) ^ 3 < (41 / 10 : ℝ) ^ 2 := by norm_num
        exact h1.trans (hnum.trans h2)
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog; linarith
    have heps_lt : epsFn (3 / 2) < 1 / 5 := by
      have hmono := exactG1_strictMono_eps (σ := 3 / 2) (by norm_num)
      have heq := heps_eq (3 / 2) ⟨le_rfl, by norm_num⟩
      exact hmono.lt_iff_lt.1 (by linarith)
    have hf1_lt : f1MinVal (epsFn (3 / 2)) (3 / 2) < f1MinVal (1 / 5) (3 / 2) :=
      f1MinVal_strictMono_eps (by norm_num) heps_lt
    have hf0_lt : f0MinVal (1 / 5) (3 / 2)⁻¹ < f0MinVal (epsFn (3 / 2)) (3 / 2)⁻¹ :=
      f0MinVal_strictAnti_eps (by norm_num) (by norm_num) heps_lt
    have hcmp : f1MinVal (1 / 5) (3 / 2) < f0MinVal (1 / 5) (3 / 2)⁻¹ := by
      dsimp [f1MinVal, f0MinVal]; rw [softmax_zero_left]
      have h52 : (1 + (3 / 2 : ℝ)) = 5 / 2 := by norm_num
      rw [h52]
      have hpow : (1 + Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2)) ^ 2 <
          (1 + Real.exp (((3 / 2 : ℝ)⁻¹ - 1) * ((1 / 5 : ℝ) + Real.log 2) /
            (1 + (3 / 2 : ℝ)⁻¹))) ^ 5 := by
        have h1 : (1 + Real.exp (((3 / 2 : ℝ) - 1) * (1 / 5) + (3 / 2) * Real.log 2)) ^ 2 <
            (42 / 10 : ℝ) ^ 2 := by gcongr; linarith
        have h2 : (9 / 5 : ℝ) ^ 5 <
            (1 + Real.exp (((3 / 2 : ℝ)⁻¹ - 1) * ((1 / 5 : ℝ) + Real.log 2) /
              (1 + (3 / 2 : ℝ)⁻¹))) ^ 5 := by gcongr; linarith
        have hnum : (42 / 10 : ℝ) ^ 2 < (9 / 5 : ℝ) ^ 5 := by norm_num
        exact h1.trans (hnum.trans h2)
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog; linarith
    dsimp [G]; linarith
  -- Sign at σ = 3: G(3) > 0
  have hG_hi : 0 ≤ G 3 := by
    have heps_pos : 0 < epsFn 3 := by
      have hmono := exactG1_strictMono_eps (σ := 3) (by norm_num)
      have heq := heps_eq 3 ⟨by norm_num, le_rfl⟩
      have h0 := exactG1_zero_neg (σ := 3) (by norm_num)
      exact hmono.lt_iff_lt.1 (by linarith)
    have hf1_gt : f1MinVal 0 3 < f1MinVal (epsFn 3) 3 :=
      f1MinVal_strictMono_eps (by norm_num) heps_pos
    have hf0_lt : f0MinVal (epsFn 3) 3⁻¹ < f0MinVal 0 3⁻¹ :=
      f0MinVal_strictAnti_eps (by norm_num) (by norm_num) heps_pos
    have hcmp : f0MinVal 0 3⁻¹ < f1MinVal 0 3 := by
      dsimp [f0MinVal, f1MinVal]; simp only [softmax_zero_left, mul_zero, zero_add]
      have h3log : Real.exp (3 * Real.log 2) = 8 := by
        have : (3 : ℝ) * Real.log 2 = Real.log (2 ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
        rw [this, Real.exp_log (by norm_num)]; norm_num
      rw [h3log]
      have hlog9 : Real.log (1 + 8 : ℝ) / (1 + 3) = Real.log 3 / 2 := by
        have : (1 + 8 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      rw [hlog9]
      have hhalf : ((3 : ℝ)⁻¹ - 1) * Real.log 2 / (1 + (3 : ℝ)⁻¹) = -(Real.log 2 / 2) := by
        norm_num; ring
      rw [hhalf, Real.exp_neg]
      have hsq2 : (100 / 71 : ℝ) < Real.exp (Real.log 2 / 2) := by
        have hsq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_log (by norm_num)
        nlinarith [Real.exp_pos (Real.log 2 / 2)]
      have hinv2 : (Real.exp (Real.log 2 / 2))⁻¹ < 71 / 100 := by
        rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact hsq2
      have hpow : (1 + (Real.exp (Real.log 2 / 2))⁻¹) ^ 2 < 3 := by
        have h1 : (1 + (Real.exp (Real.log 2 / 2))⁻¹) ^ 2 < (171 / 100 : ℝ) ^ 2 := by
          gcongr; linarith
        norm_num at h1; linarith
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    dsimp [G]; linarith
  -- Apply IVT to G on [3/2, 3]
  obtain ⟨σ, hσ, hG0⟩ := intermediate_value_Icc (by norm_num) hG_cont ⟨hG_lo, hG_hi⟩
  let ε := epsFn σ
  let δ := f1MinVal ε σ
  refine ⟨σ, ε, δ, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hσ.1]
  · exact (f1_eq_f2_at_neg_log_two ε σ).1.symm
  · have h1 : f1MinVal ε σ = f1MinVal ε σ⁻¹ := sub_eq_zero.1 (heps_eq σ hσ)
    dsimp [δ]; rw [h1]; exact (f1_eq_f2_at_neg_log_two ε σ⁻¹).1.symm
  · have h2 : f1MinVal ε σ = f0MinVal ε σ⁻¹ := sub_eq_zero.1 hG0
    have hσpos : 0 < σ := by linarith [hσ.1]
    dsimp [δ]; rw [f0_at_minimizer (inv_pos.2 hσpos)]; exact h2
  · have hσpos : 0 < σ := by linarith [hσ.1]
    have h2 : f1MinVal ε σ = f0MinVal ε σ⁻¹ := sub_eq_zero.1 hG0
    rw [f0_at_minimizer hσpos]; dsimp [δ]; rw [h2]; dsimp [f0MinVal]
    apply Real.log_lt_log (by positivity)
    have hε0 : 0 ≤ ε := (heps_mem σ hσ).1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos_r : 0 < (σ - 1) * (ε + Real.log 2) / (1 + σ) := by
      have : 0 < σ - 1 := by linarith [hσ.1]
      positivity
    have hneg_l : (σ⁻¹ - 1) * (ε + Real.log 2) / (1 + σ⁻¹) < 0 := by
      have hinv1 : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [hσ.1])
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (by positivity)
    linarith [Real.exp_lt_exp.2 (hneg_l.trans hpos_r)]

/-- The shifted advance-at-infinity operator `P_δ(A) = Δ(N^∞(A), -δ)` (`main.tex:677`). -/
noncomputable def iterOp (δ : ℝ) (A : UpperSet (ℝ × ℝ)) : UpperSet (ℝ × ℝ) :=
  shift (advanceInf A) (-δ)

/-- Monotonicity of `iterOp δ` (`main.tex:679`). -/
@[gcongr]
theorem iterOp_mono (δ : ℝ) {A B : UpperSet (ℝ × ℝ)} (hAB : A ≤ B) :
    iterOp δ A ≤ iterOp δ B :=
  shift_mono (advanceInf_mono hAB) (-δ)

/-- Whenever `(σ, ε, δ)` satisfies `SatisfiesExactConstants`, `S ≤ P_δ(S)` (`main.tex:676`). -/
theorem lowerBoundSet_le_iterOp_of_exact {σ ε δ : ℝ} (h : SatisfiesExactConstants σ ε δ) :
    lowerBoundSet σ ε ≤ iterOp δ (lowerBoundSet σ ε) := by
  rcases h with ⟨hσ, h1s, h1i, h0i, h0s⟩
  have hσpos : 0 < σ := by linarith
  have hinvpos : 0 < σ⁻¹ := inv_pos.2 hσpos
  rw [(f1_eq_f2_at_neg_log_two ε σ).1] at h1s
  rw [(f1_eq_f2_at_neg_log_two ε σ⁻¹).1] at h1i
  rw [f0_at_minimizer hinvpos] at h0i
  rw [f0_at_minimizer hσpos] at h0s
  have hadv := shift_lowerBoundSet_le_advanceInf_of_bounds hσpos h0s.le h0i.le h1s.le h1i.le
  have hsh := shift_mono hadv (-δ)
  rwa [shift_shift, add_neg_cancel, shift_zero] at hsh

/-- Monotone chain `P_δ^k(S) ≤ P_δ^{k+1}(S)` for all `k` (`main.tex:679`). -/
theorem iterOp_iterate_mono {δ : ℝ} {S : UpperSet (ℝ × ℝ)} (hS : S ≤ iterOp δ S) (k : ℕ) :
    (iterOp δ)^[k] S ≤ (iterOp δ)^[k + 1] S := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact iterOp_mono δ ih

/-- The limiting set `P^∞(S) = ⨆ k, P_δ^k(S)` (decreasing intersection of upper-closed sets). -/
noncomputable def limitingSet (σ ε δ : ℝ) : UpperSet (ℝ × ℝ) :=
  ⨆ k : ℕ, (iterOp δ)^[k] (lowerBoundSet σ ε)

/-- Conjecture (`main.tex:681-687`, mathematically intended logarithmic form; see
`README.md` `## Formalization Notes`): for exact constants `(σ, ε, δ)`, the limiting set
`P^∞(S)` is the epigraph `{(w, h) | w > 0 ∧ h ≥ f(w)}` of an analytic function `f` on `(0, ∞)`
with `log(f(exp ω)) - (ε - ω * σ) → 0` as `ω → -∞` and `log(f(exp ω)) - (ε - ω / σ) → 0` as
`ω → +∞`, and `P_δ(P^∞(S)) = P^∞(S)`. -/
def LimitingCurveConjecture (σ ε δ : ℝ) : Prop :=
  SatisfiesExactConstants σ ε δ →
    (∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
      (limitingSet σ ε δ : Set (ℝ × ℝ)) = { p : ℝ × ℝ | 0 < p.1 ∧ f p.1 ≤ p.2 } ∧
      Filter.Tendsto (fun ω => Real.log (f (Real.exp ω)) - (ε - ω * σ))
        Filter.atBot (nhds 0) ∧
      Filter.Tendsto (fun ω => Real.log (f (Real.exp ω)) - (ε - ω / σ))
        Filter.atTop (nhds 0)) ∧
    iterOp δ (limitingSet σ ε δ) = limitingSet σ ε δ

/-- Witness to the missing `log` in the literal wording of `main.tex:683-684`:
since `P^∞(S) ⊆ S ⊆ (0, ∞)²`, any function `f` whose epigraph equals `P^∞(S)` satisfies
`f(exp ω) > 0` for all `ω`, so `f(exp ω) - (ε - ω / σ)` diverges to `+∞` and cannot converge to
`0` as `ω → +∞`. -/
theorem not_literal_limiting_curve_asymptotic {σ ε δ : ℝ} (h : SatisfiesExactConstants σ ε δ)
    (f : ℝ → ℝ)
    (hepi : (limitingSet σ ε δ : Set (ℝ × ℝ)) = { p : ℝ × ℝ | 0 < p.1 ∧ f p.1 ≤ p.2 }) :
    ¬Filter.Tendsto (fun ω => f (Real.exp ω) - (ε - ω / σ)) Filter.atTop (nhds 0) := by
  have hσ : 1 < σ := h.1
  have hσpos : 0 < σ := by linarith
  have hS_le : lowerBoundSet σ ε ≤ limitingSet σ ε δ := by
    have h0 : (iterOp δ)^[0] (lowerBoundSet σ ε) ≤ limitingSet σ ε δ :=
      le_iSup (fun k => (iterOp δ)^[k] (lowerBoundSet σ ε)) 0
    simpa using h0
  have hf_pos : ∀ ω : ℝ, 0 < f (Real.exp ω) := by
    intro ω
    have hmem : (Real.exp ω, f (Real.exp ω)) ∈ (limitingSet σ ε δ : Set (ℝ × ℝ)) := by
      rw [hepi]; exact ⟨Real.exp_pos ω, le_rfl⟩
    exact ((mem_lowerBoundSet_iff hσpos).1 (hS_le hmem)).2.1
  intro htend
  have hev : ∀ᶠ ω in Filter.atTop, f (Real.exp ω) - (ε - ω / σ) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  let ω₀ : ℝ := max M (σ * (ε + 1))
  have h1 := hM ω₀ (le_max_left _ _)
  have h2 : ε + 1 ≤ ω₀ / σ := by
    rw [le_div_iff₀ hσpos]
    calc (ε + 1) * σ = σ * (ε + 1) := mul_comm _ _
      _ ≤ ω₀ := le_max_right _ _
  linarith [hf_pos ω₀]

end Papers.arxiv_2506_09269
