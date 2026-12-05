module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2510_27216.FixedPointFreeBV
public import Papers.arxiv_2510_27216.RescaledDefs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Time Discretization and Hamming Ball Volume Asymptotics

This module formalizes Lemma 4.3 (time discretization of upper and lower metric pressure) and
Lemma 4.5 (exact cardinality and exponential growth rate of normalized Hamming balls) of
Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for Singular Flows*
(`arXiv:2510.27216`).

## Main declarations

- `Papers.arxiv_2510_27216.time_discretization_monotone_log`: general discretization identity
  for `limsup` and `liminf` of `(1/t) log N(t)` along integer multiples `n * τ`.
- `Papers.arxiv_2510_27216.lemma_4_3_time_discretization`: Lemma 4.3, time discretization for
  `rescaledMetricSumInf` with `B_1^*`.
- `Papers.arxiv_2510_27216.classical_time_discretization`: time discretization for
  `classicalMetricSumInf` (used in Appendix A).
- `Papers.arxiv_2510_27216.normHammingDist`, `Papers.arxiv_2510_27216.normHammingBall`:
  normalized Hamming distance `ρ_{N, n}` and closed Hamming ball `B(w₀, r; N, n)`.
- `Papers.arxiv_2510_27216.lemma_4_5_hamming_ball_card`: Lemma 4.5(1), exact cardinality
  `#B(w₀, r; N, n) = ∑_{k=0}^{⌊nr⌋} C_n^k (N - 1)^k`.
- `Papers.arxiv_2510_27216.lemma_4_5_hamming_ball_growth`: Lemma 4.5(2), exponential growth
  rate `lim_{n → ∞} (log P(N, n, r)) / n = r log(N - 1) - r log r - (1 - r) log(1 - r)` for
  `N ≥ 3` and `0 ≤ r < (N - 2) / N`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Section 4:
Lemma 4.3 (lines 826–900) and Lemma 4.5 (lines 1029–1060).

## Formalization Notes

None in Lemmas 4.3 and 4.5.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### Time Discretization of Upper and Lower Metric Pressure (Lemma 4.3) -/

section TimeDiscretization

private lemma ereal_limsup_nonneg_mul_le {a b : ℝ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c)
    (hb : ∀ᶠ t : ℝ in atTop, 0 ≤ b t) :
    limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop ≤
      (c : EReal) * limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop := by
  have h1 : ∀ ε > 0,
      limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop ≤
        ((c + ε : ℝ) : EReal) * limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop := by
    intro ε hε
    have hev : ∀ᶠ t : ℝ in atTop, ((a t * b t : ℝ) : EReal) ≤
        ((c + ε : ℝ) : EReal) * ((b t : ℝ) : EReal) := by
      filter_upwards [(Metric.tendsto_nhds.1 ha) ε hε, hb] with t ht hbt
      rw [Real.dist_eq] at ht
      have hlt : a t ≤ c + ε := by linarith [(abs_lt.1 ht).2]
      rw [← EReal.coe_mul]
      exact_mod_cast mul_le_mul_of_nonneg_right hlt hbt
    calc limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop
        ≤ limsup (fun t : ℝ ↦ ((c + ε : ℝ) : EReal) * ((b t : ℝ) : EReal)) atTop :=
          Filter.limsup_le_limsup hev
      _ = ((c + ε : ℝ) : EReal) * limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop :=
          ereal_limsup_pos_mul (fun t ↦ ((b t : ℝ) : EReal)) (by linarith)
  set L : EReal := limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop
  rcases eq_or_ne L ⊤ with hL | hLtop
  · rw [hL, EReal.mul_top_of_pos (by exact_mod_cast hc)]
    exact le_top
  have hL0 : (0 : EReal) ≤ L := by
    calc (0 : EReal) = limsup (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
      _ ≤ L := Filter.limsup_le_limsup (hb.mono fun t ht ↦ by exact_mod_cast ht)
  have hLbot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hL0)
  rw [← EReal.coe_toReal hLtop hLbot] at h1 ⊢
  rw [← EReal.coe_mul]
  have hLnn : 0 ≤ L.toReal := EReal.toReal_nonneg hL0
  have hle_real : ∀ ε > 0,
      limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop ≤
        ((c * L.toReal + ε * L.toReal : ℝ) : EReal) := by
    intro ε hε
    have := h1 ε hε
    rw [← EReal.coe_mul] at this
    simpa [add_mul] using this
  by_contra hgt
  push Not at hgt
  set S : EReal := limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop
  have hSbot : S ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hgt)
  have hStop : S ≠ ⊤ := by
    intro htop
    have := hle_real 1 one_pos
    rw [htop] at this
    exact not_le_of_gt (EReal.coe_lt_top _) this
  have hreal : c * L.toReal < S.toReal := by
    rw [← EReal.coe_toReal hStop hSbot] at hgt
    exact_mod_cast hgt
  rcases eq_or_lt_of_le hLnn with hL0' | hLpos
  · have h := hle_real 1 one_pos
    rw [← EReal.coe_toReal hStop hSbot, ← hL0'] at h
    have hS0 : S.toReal ≤ 0 := by simpa using EReal.coe_le_coe_iff.1 h
    rw [← hL0', mul_zero] at hreal
    linarith
  · set ε : ℝ := (S.toReal - c * L.toReal) / (2 * L.toReal)
    have hε : 0 < ε := div_pos (sub_pos.2 hreal) (by positivity)
    have h := hle_real ε hε
    rw [← EReal.coe_toReal hStop hSbot] at h
    have h' : S.toReal ≤ c * L.toReal + ε * L.toReal := EReal.coe_le_coe_iff.1 h
    have heq : ε * L.toReal = (S.toReal - c * L.toReal) / 2 := by
      simp only [ε]; field_simp [hLpos.ne']
    linarith

private lemma ereal_liminf_nonneg_mul_ge {a b : ℝ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c)
    (hb : ∀ᶠ t : ℝ in atTop, 0 ≤ b t) :
    (c : EReal) * liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop ≤
      liminf (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop := by
  have h1 : ∀ ε ∈ Ioo 0 c,
      ((c - ε : ℝ) : EReal) * liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop ≤
        liminf (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop := by
    intro ε hε
    have hev : ∀ᶠ t : ℝ in atTop,
        ((c - ε : ℝ) : EReal) * ((b t : ℝ) : EReal) ≤ ((a t * b t : ℝ) : EReal) := by
      filter_upwards [(Metric.tendsto_nhds.1 ha) ε hε.1, hb] with t ht hbt
      rw [Real.dist_eq] at ht
      have hgt : c - ε ≤ a t := by linarith [(abs_lt.1 ht).1]
      rw [← EReal.coe_mul]
      exact_mod_cast mul_le_mul_of_nonneg_right hgt hbt
    calc ((c - ε : ℝ) : EReal) * liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop
        = liminf (fun t : ℝ ↦ ((c - ε : ℝ) : EReal) * ((b t : ℝ) : EReal)) atTop :=
          (ereal_liminf_pos_mul (fun t ↦ ((b t : ℝ) : EReal)) (sub_pos.2 hε.2)).symm
      _ ≤ liminf (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop := Filter.liminf_le_liminf hev
  set L : EReal := liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop
  rcases eq_or_ne L ⊤ with hL | hLtop
  · rw [hL, EReal.mul_top_of_pos (by exact_mod_cast hc)]
    have h := h1 (c / 2) ⟨half_pos hc, half_lt_self hc⟩
    have hpos : (0 : EReal) < ((c - c / 2 : ℝ) : EReal) := by
      exact_mod_cast (by linarith : 0 < c - c / 2)
    rw [hL, EReal.mul_top_of_pos hpos] at h
    exact h
  have hL0 : (0 : EReal) ≤ L := by
    calc (0 : EReal) = liminf (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
      _ ≤ L := Filter.liminf_le_liminf (hb.mono fun t ht ↦ by exact_mod_cast ht)
  have hLbot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hL0)
  rw [← EReal.coe_toReal hLtop hLbot] at h1 ⊢
  rw [← EReal.coe_mul]
  have hLnn : 0 ≤ L.toReal := EReal.toReal_nonneg hL0
  set S : EReal := liminf (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop
  rcases eq_or_ne S ⊤ with hStop | hStop
  · rw [hStop]; exact le_top
  have hS0 : (0 : EReal) ≤ S := by
    have hev : ∀ᶠ t : ℝ in atTop, (0 : EReal) ≤ ((a t * b t : ℝ) : EReal) := by
      filter_upwards [(Metric.tendsto_nhds.1 ha) (c / 2) (half_pos hc), hb] with t ht hbt
      rw [Real.dist_eq] at ht
      have hpos : 0 ≤ a t := by linarith [(abs_lt.1 ht).1]
      exact_mod_cast mul_nonneg hpos hbt
    calc (0 : EReal) = liminf (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
      _ ≤ S := Filter.liminf_le_liminf hev
  have hSbot : S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hS0)
  rw [← EReal.coe_toReal hStop hSbot] at h1 ⊢
  refine EReal.coe_le_coe_iff.2 ?_
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hLnn with hL0' | hLpos
  · have hSnn : 0 ≤ S.toReal := EReal.toReal_nonneg hS0
    rw [← hL0', mul_zero] at hlt
    linarith
  · set ε : ℝ := min (c / 2) ((c * L.toReal - S.toReal) / (2 * L.toReal))
    have hε0 : 0 < ε := lt_min (half_pos hc) (div_pos (sub_pos.2 hlt) (by positivity))
    have hεc : ε < c := (min_le_left _ _).trans_lt (half_lt_self hc)
    have h := h1 ε ⟨hε0, hεc⟩
    rw [← EReal.coe_mul] at h
    have h' : (c - ε) * L.toReal ≤ S.toReal := EReal.coe_le_coe_iff.1 h
    have hεL : ε * L.toReal ≤ (c * L.toReal - S.toReal) / 2 := by
      have hmin : ε ≤ (c * L.toReal - S.toReal) / (2 * L.toReal) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hmin hLpos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hLpos.ne'] at this
    linarith

private lemma ereal_limsup_comp_le {α β : Type*} {la : Filter α} {lb : Filter β}
    {f : α → β} (hf : Tendsto f la lb) (u : β → EReal) :
    limsup (fun x ↦ u (f x)) la ≤ limsup u lb := by
  change limsup u (Filter.map f la) ≤ limsup u lb
  exact Filter.limsup_le_limsup_of_le hf

private lemma ereal_liminf_le_comp {α β : Type*} {la : Filter α} {lb : Filter β}
    {f : α → β} (hf : Tendsto f la lb) (u : β → EReal) :
    liminf u lb ≤ liminf (fun x ↦ u (f x)) la := by
  change liminf u lb ≤ liminf u (Filter.map f la)
  exact Filter.liminf_le_liminf_of_le hf

/-- General time discretization for a positive function `N : ℝ → ℝ` satisfying the exponential
monotonicity bound `N t₁ ≤ exp (C * (t₂ - t₁)) * N t₂` and lower bound `exp (-C * t) ≤ N t`:
both `limsup` and `liminf` of `(1/t) log N(t)` coincide with the discrete limits along `n * τ`. -/
theorem time_discretization_monotone_log {N : ℝ → ℝ} {C τ : ℝ} (hτ : 0 < τ)
    (hlo : ∀ t ≥ 0, Real.exp (-C * t) ≤ N t)
    (hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → N t₁ ≤ Real.exp (C * (t₂ - t₁)) * N t₂) :
    limsup (fun t : ℝ ↦ (((1 / t) * Real.log (N t) : ℝ) : EReal)) atTop =
      limsup (fun n : ℕ ↦ (((1 / ((n : ℝ) * τ)) * Real.log (N ((n : ℝ) * τ)) : ℝ) : EReal))
        atTop ∧
    liminf (fun t : ℝ ↦ (((1 / t) * Real.log (N t) : ℝ) : EReal)) atTop =
      liminf (fun n : ℕ ↦ (((1 / ((n : ℝ) * τ)) * Real.log (N ((n : ℝ) * τ)) : ℝ) : EReal))
        atTop := by
  let Φ : ℝ → ℝ := fun t ↦ Real.log (N t) + C * t
  have hΦ_nonneg : ∀ t ≥ 0, 0 ≤ Φ t := by
    intro t ht
    have h1 := Real.log_le_log (Real.exp_pos _) (hlo t ht)
    rw [Real.log_exp] at h1
    simp only [Φ]; linarith
  have hΦ_mono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → Φ t₁ ≤ Φ t₂ := by
    intro t₁ t₂ ht₁ h12
    have hpos1 : 0 < N t₁ := (Real.exp_pos _).trans_le (hlo t₁ ht₁)
    have hpos2 : 0 < N t₂ := (Real.exp_pos _).trans_le (hlo t₂ (ht₁.trans h12))
    have h1 := Real.log_le_log hpos1 (hmono t₁ t₂ ht₁ h12)
    rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at h1
    simp only [Φ]; linarith
  have hseq_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ) atTop atTop :=
    Tendsto.atTop_mul_const hτ tendsto_natCast_atTop_atTop
  have hshift_eq : ∀ t : ℝ, 0 < t → (1 / t) * Real.log (N t) + C = Φ t / t := by
    intro t ht
    simp only [Φ]; field_simp [ht.ne']
  have hΦ_up : limsup (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal)) atTop =
      limsup (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal)) atTop := by
    apply le_antisymm
    · let a : ℝ → ℝ := fun t ↦ ((((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ) / t)
      let b : ℝ → ℝ := fun t ↦
        Φ (((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ) / (((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ)
      have ha_lim : Tendsto a atTop (𝓝 1) := by
        have hhi : Tendsto (fun t : ℝ ↦ 1 + τ / t) atTop (𝓝 1) := by
          have h0 : Tendsto (fun t : ℝ ↦ τ / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp only [a]
          rw [one_le_div ht]
          have := Nat.lt_floor_add_one (t / τ)
          have h' := (div_lt_iff₀ hτ).1 this
          push_cast; linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp only [a]
          have hfl := Nat.floor_le (div_nonneg ht.le hτ.le)
          have h1 : (Nat.floor (t / τ) : ℝ) * τ ≤ t := (le_div_iff₀ hτ).1 hfl
          have h2 : (((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ) ≤ t + τ := by
            push_cast; linarith
          have h3 : (t + τ) / t = 1 + τ / t := by field_simp [ht.ne']
          rw [← h3]
          exact div_le_div_of_nonneg_right h2 ht.le
      have hb_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ b t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        exact div_nonneg (hΦ_nonneg _ (by positivity)) (by positivity)
      have hle_ab : ∀ᶠ t : ℝ in atTop, ((Φ t / t : ℝ) : EReal) ≤ ((a t * b t : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hlt : t ≤ ((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ := by
          have := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / τ))
          push_cast; linarith
        have hpos : 0 < ((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ := by positivity
        have hab : a t * b t = Φ (((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ) / t := by
          simp only [a, b]; field_simp [hpos.ne', ht.ne']
        rw [hab]
        exact_mod_cast div_le_div_of_nonneg_right (hΦ_mono t _ ht.le hlt) ht.le
      have hfl_atTop : Tendsto (fun t : ℝ ↦ Nat.floor (t / τ) + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro N
        refine ⟨(N : ℝ) * τ, fun t ht ↦ ?_⟩
        have h1 : (N : ℝ) ≤ t / τ := (le_div_iff₀ hτ).2 ht
        have h2 : N ≤ Nat.floor (t / τ) := Nat.le_floor h1
        omega
      calc limsup (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal)) atTop
          ≤ limsup (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop :=
            Filter.limsup_le_limsup hle_ab
        _ ≤ (1 : EReal) * limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop :=
            ereal_limsup_nonneg_mul_le ha_lim one_pos hb_nn
        _ = limsup (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop := one_mul _
        _ ≤ limsup (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal)) atTop :=
            ereal_limsup_comp_le hfl_atTop
              (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal))
    · exact ereal_limsup_comp_le hseq_atTop (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal))
  have hΦ_lo : liminf (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal)) atTop =
      liminf (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal)) atTop := by
    apply le_antisymm
    · exact ereal_liminf_le_comp hseq_atTop (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal))
    · let a : ℝ → ℝ := fun t ↦ ((Nat.floor (t / τ) : ℝ) * τ) / t
      let b : ℝ → ℝ := fun t ↦
        Φ ((Nat.floor (t / τ) : ℝ) * τ) / ((Nat.floor (t / τ) : ℝ) * τ)
      have ha_lim : Tendsto a atTop (𝓝 1) := by
        have hlo' : Tendsto (fun t : ℝ ↦ 1 - τ / t) atTop (𝓝 1) := by
          have h0 : Tendsto (fun t : ℝ ↦ τ / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp only [a]
          have h1 : t - τ ≤ (Nat.floor (t / τ) : ℝ) * τ := by
            have := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / τ))
            linarith
          have h2 : (t - τ) / t = 1 - τ / t := by field_simp [ht.ne']
          rw [← h2]
          exact div_le_div_of_nonneg_right h1 ht.le
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp only [a]
          rw [div_le_one ht]
          exact (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg ht.le hτ.le))
      have hb_nn : ∀ᶠ t : ℝ in atTop, 0 ≤ b t := by
        filter_upwards [eventually_gt_atTop τ] with t _
        exact div_nonneg (hΦ_nonneg _ (by positivity)) (by positivity)
      have hge_ab : ∀ᶠ t : ℝ in atTop, ((a t * b t : ℝ) : EReal) ≤ ((Φ t / t : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop τ] with t ht
        have ht0 : 0 < t := hτ.trans ht
        have hn1 : 1 ≤ Nat.floor (t / τ) := Nat.le_floor (by simpa using (one_le_div hτ).2 ht.le)
        have hpos : 0 < (Nat.floor (t / τ) : ℝ) * τ := by
          have : (1 : ℝ) ≤ (Nat.floor (t / τ) : ℝ) := by exact_mod_cast hn1
          nlinarith
        have hle : (Nat.floor (t / τ) : ℝ) * τ ≤ t :=
          (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg ht0.le hτ.le))
        have hab : a t * b t = Φ ((Nat.floor (t / τ) : ℝ) * τ) / t := by
          simp only [a, b]; field_simp [hpos.ne', ht0.ne']
        rw [hab]
        exact_mod_cast div_le_div_of_nonneg_right (hΦ_mono _ t hpos.le hle) ht0.le
      have hfl_atTop : Tendsto (fun t : ℝ ↦ Nat.floor (t / τ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro N
        exact ⟨(N : ℝ) * τ, fun t ht ↦ Nat.le_floor ((le_div_iff₀ hτ).2 ht)⟩
      calc liminf (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal)) atTop
          ≤ liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop :=
            ereal_liminf_le_comp hfl_atTop
              (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal))
        _ = (1 : EReal) * liminf (fun t : ℝ ↦ ((b t : ℝ) : EReal)) atTop := (one_mul _).symm
        _ ≤ liminf (fun t : ℝ ↦ ((a t * b t : ℝ) : EReal)) atTop :=
            ereal_liminf_nonneg_mul_ge ha_lim one_pos hb_nn
        _ ≤ liminf (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal)) atTop :=
            Filter.liminf_le_liminf hge_ab
  have hev_cont : (fun t : ℝ ↦ ((Φ t / t : ℝ) : EReal)) =ᶠ[atTop]
      (fun t : ℝ ↦ (((1 / t) * Real.log (N t) : ℝ) : EReal) + (C : EReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← EReal.coe_add, hshift_eq t ht]
  have hev_disc : (fun n : ℕ ↦ ((Φ ((n : ℝ) * τ) / ((n : ℝ) * τ) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ (((1 / ((n : ℝ) * τ)) * Real.log (N ((n : ℝ) * τ)) : ℝ) : EReal) +
        (C : EReal)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnt : 0 < (n : ℝ) * τ := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [← EReal.coe_add, hshift_eq ((n : ℝ) * τ) hnt]
  have hup_add :
      limsup (fun t : ℝ ↦ (((1 / t) * Real.log (N t) : ℝ) : EReal)) atTop + (C : EReal) =
      limsup (fun n : ℕ ↦ (((1 / ((n : ℝ) * τ)) * Real.log (N ((n : ℝ) * τ)) : ℝ) : EReal))
        atTop + (C : EReal) := by
    rw [← ereal_limsup_add_const _ C, ← ereal_limsup_add_const _ C,
      ← Filter.limsup_congr hev_cont, ← Filter.limsup_congr hev_disc]
    exact hΦ_up
  have hlo_add :
      liminf (fun t : ℝ ↦ (((1 / t) * Real.log (N t) : ℝ) : EReal)) atTop + (C : EReal) =
      liminf (fun n : ℕ ↦ (((1 / ((n : ℝ) * τ)) * Real.log (N ((n : ℝ) * τ)) : ℝ) : EReal))
        atTop + (C : EReal) := by
    rw [← ereal_liminf_add_const _ C, ← ereal_liminf_add_const _ C,
      ← Filter.liminf_congr hev_cont, ← Filter.liminf_congr hev_disc]
    exact hΦ_lo
  have hcancel : ∀ {x y : EReal}, x + (C : EReal) = y + (C : EReal) → x = y := by
    intro x y hxy
    have h' := congrArg (fun z : EReal ↦ z + ((-C : ℝ) : EReal)) hxy
    have hinv : ∀ z : EReal, z + (C : EReal) + ((-C : ℝ) : EReal) = z := by
      intro z
      induction z using EReal.rec with
      | bot => simp
      | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
    rwa [hinv x, hinv y] at h'
  exact ⟨hcancel hup_add, hcancel hlo_add⟩

/-- **Lemma 4.3**: For any `τ > 0`, `ε > 0`, `δ > 0`, Borel probability measure `μ` with
`μ (singSet X) = 0`, and `f : C(M, ℝ)`, the continuous-time `limsup` and `liminf` of
`(1/t) log N_1^μ(δ, t, ε, X, f)` coincide with the discrete-time limits along `t = n * τ`. -/
theorem lemma_4_3_time_discretization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) {δ τ ε : ℝ} (hδ0 : 0 < δ) (hτ : 0 < τ) (hε : 0 < ε) :
    upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
          (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε' f) ε =
      limsup (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log
          (rescaledMetricSumInf X (vectorFieldFlow I X hX)
            (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal))
        atTop ∧
    lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
          (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε' f) ε =
      liminf (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log
          (rescaledMetricSumInf X (vectorFieldFlow I X hX)
            (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal))
        atTop := by
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  rw [upperPressureAt_def, lowerPressureAt_def]
  refine time_discretization_monotone_log (C := ‖f‖) hτ ?_ ?_
  · intro t ht
    exact exp_neg_norm_le_rescaledMetricSumInf ht
      (rescaledCoverFamily_ball1_nonempty hX hμsing hδ0 t hε) f
  · intro t₁ t₂ _ h12
    have hcoeff : 0 < Real.exp (‖f‖ * (t₂ - t₁)) := Real.exp_pos _
    rw [← div_le_iff₀' hcoeff]
    nth_rw 2 [rescaledMetricSumInf_def]
    refine le_csInf ((rescaledCoverFamily_ball1_nonempty hX hμsing hδ0 t₂ hε).image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [div_le_iff₀' hcoeff]
    have hF1 : F ∈ rescaledCoverFamily X (rescaledBall1 X ϕ) μ δ t₁ ε := by
      rw [mem_rescaledCoverFamily_iff] at hF ⊢
      refine ⟨hF.1, hF.2.trans_le (measure_mono (iUnion₂_mono fun x _ ↦ ?_))⟩
      exact rescaledBall1_anti_time X ϕ x h12 ε
    have hcs : rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t₁ ε f ≤
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t₁, f (ϕ s x)) := by
      rw [rescaledMetricSumInf_def]
      refine csInf_le ⟨0, ?_⟩ ⟨F, hF1, rfl⟩
      rintro _ ⟨H, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    refine hcs.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_sub_le ϕ f x t₁ t₂
    rw [abs_of_nonneg (sub_nonneg.2 h12)] at hb
    linarith [(abs_le.1 hb).1]

/-- Time discretization for classical Bowen-ball metric pressure `classicalMetricSumInf`. -/
theorem classical_time_discretization {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : C(M, ℝ)) {δ τ ε : ℝ} (hδ0 : 0 < δ) (hτ : 0 < τ) (hε : 0 < ε) :
    upperPressureAt (fun t ε' ↦ classicalMetricSumInf ϕ μ δ t ε' f) ε =
      limsup (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f) : ℝ) :
          EReal)) atTop ∧
    lowerPressureAt (fun t ε' ↦ classicalMetricSumInf ϕ μ δ t ε' f) ε =
      liminf (fun n : ℕ ↦
        (((1 / ((n : ℝ) * τ)) * Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f) : ℝ) :
          EReal)) atTop := by
  rw [upperPressureAt_def, lowerPressureAt_def]
  refine time_discretization_monotone_log (C := ‖f‖) hτ ?_ ?_
  · intro t ht
    exact exp_neg_norm_le_classicalMetricSumInf ϕ μ hδ0 ht hε f
  · intro t₁ t₂ _ h12
    have hcoeff : 0 < Real.exp (‖f‖ * (t₂ - t₁)) := Real.exp_pos _
    rw [← div_le_iff₀' hcoeff]
    nth_rw 2 [classicalMetricSumInf_def]
    refine le_csInf ((classicalMetricCoverFamily_nonempty ϕ μ hδ0 t₂ hε).image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [div_le_iff₀' hcoeff]
    have hF1 : F ∈ metricCoverFamily (classicalBowenBall ϕ) μ δ t₁ ε := by
      rw [mem_metricCoverFamily_iff] at hF ⊢
      refine hF.trans_le (measure_mono (iUnion₂_mono fun x _ ↦ ?_))
      exact classicalBowenBall_anti_time ϕ x h12 ε
    have hcs : classicalMetricSumInf ϕ μ δ t₁ ε f ≤
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t₁, f (ϕ s x)) := by
      rw [classicalMetricSumInf_def]
      refine csInf_le ⟨0, ?_⟩ ⟨F, hF1, rfl⟩
      rintro _ ⟨H, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    refine hcs.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_sub_le ϕ f x t₁ t₂
    rw [abs_of_nonneg (sub_nonneg.2 h12)] at hb
    linarith [(abs_le.1 hb).1]

end TimeDiscretization

/-! ### Hamming Ball Cardinality and Exponential Growth Rate (Lemma 4.5) -/

section HammingBallAsymptotics

/-- Normalized Hamming distance `ρ_{N, n}(w, w̄) = (1/n) d_H(w, w̄)` on `Fin n → Fin N`. -/
def normHammingDist {N n : ℕ} (w₁ w₂ : Fin n → Fin N) : ℝ :=
  (hammingDist w₁ w₂ : ℝ) / (n : ℝ)

/-- Definitional expansion of `normHammingDist`. -/
lemma normHammingDist_def {N n : ℕ} (w₁ w₂ : Fin n → Fin N) :
    normHammingDist w₁ w₂ = (hammingDist w₁ w₂ : ℝ) / (n : ℝ) := by rfl

/-- Closed normalized Hamming ball `B(w₀, r; N, n) = {w : Fin n → Fin N | ρ_{N, n}(w, w₀) ≤ r}`. -/
def normHammingBall {N n : ℕ} (w₀ : Fin n → Fin N) (r : ℝ) : Finset (Fin n → Fin N) :=
  Finset.univ.filter fun w ↦ normHammingDist w w₀ ≤ r

/-- Definitional expansion of `normHammingBall`. -/
lemma normHammingBall_def {N n : ℕ} (w₀ : Fin n → Fin N) (r : ℝ) :
    normHammingBall w₀ r = Finset.univ.filter fun w ↦ normHammingDist w w₀ ≤ r := by rfl

/-- Membership characterization for `normHammingBall`. -/
@[simp]
lemma mem_normHammingBall_iff {N n : ℕ} {w₀ w : Fin n → Fin N} {r : ℝ} :
    w ∈ normHammingBall w₀ r ↔ normHammingDist w w₀ ≤ r := by
  simp [normHammingBall_def]

/-- For `n ≥ 1` and `r ≥ 0`, `normHammingBall w₀ r` coincides with
`TauCeti.hammingBall w₀ ⌊n * r⌋₊`. -/
theorem normHammingBall_eq_hammingBall {N n : ℕ} (hn : 0 < n) (w₀ : Fin n → Fin N)
    {r : ℝ} (hr : 0 ≤ r) :
    normHammingBall w₀ r = TauCeti.hammingBall w₀ (Nat.floor ((n : ℝ) * r)) := by
  ext w
  rw [mem_normHammingBall_iff, TauCeti.mem_hammingBall, normHammingDist_def, hammingDist_comm]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn', mul_comm r (n : ℝ), Nat.le_floor_iff (mul_nonneg hn'.le hr)]

/-- **Lemma 4.5(1)**: For `n ≥ 1` and `r ≥ 0`, the cardinality of `B(w₀, r; N, n)` equals
`∑_{k=0}^{⌊nr⌋} C_n^k (N - 1)^k = TauCeti.hammingBallVolume N n ⌊n * r⌋₊`. -/
theorem lemma_4_5_hamming_ball_card {N n : ℕ} (hn : 0 < n) (w₀ : Fin n → Fin N)
    {r : ℝ} (hr : 0 ≤ r) :
    (normHammingBall w₀ r).card =
      ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * r) + 1), n.choose k * (N - 1) ^ k := by
  rw [normHammingBall_eq_hammingBall hn w₀ hr, TauCeti.card_hammingBall]
  simp [TauCeti.hammingBallVolume_def]

private lemma le_of_step_up {α : Type*} [Preorder α] {f : ℕ → α} {a b : ℕ}
    (hab : a ≤ b) (hstep : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) : f a ≤ f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) fun j hj1 hj2 ↦ hstep j hj1 (by omega)).trans
      (hstep (a + d) (by omega) (by omega))

private lemma le_of_step_down {α : Type*} [Preorder α] {f : ℕ → α} {a b : ℕ}
    (hab : a ≤ b) (hstep : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j) : f b ≤ f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (hstep (a + d) (by omega) (by omega)).trans
      (ih (by omega) fun j hj1 hj2 ↦ hstep j hj1 (by omega))

private lemma choose_log_bounds {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    -Real.log ((n : ℝ) + 1) - (k : ℝ) * Real.log ((k : ℝ) / (n : ℝ)) -
        ((n : ℝ) - (k : ℝ)) * Real.log (1 - (k : ℝ) / (n : ℝ)) ≤
      Real.log (n.choose k : ℝ) ∧
    Real.log (n.choose k : ℝ) ≤
      -(k : ℝ) * Real.log ((k : ℝ) / (n : ℝ)) -
        ((n : ℝ) - (k : ℝ)) * Real.log (1 - (k : ℝ) / (n : ℝ)) := by
  have hn0 : 0 < n := hk0.trans hkn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos hk' hn'
  have hp1 : p < 1 := (div_lt_one hn').2 (by exact_mod_cast hkn)
  have h1p0 : 0 < 1 - p := sub_pos.2 hp1
  let b : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  have hb_nn : ∀ j : ℕ, 0 ≤ b j := fun j ↦ by positivity
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), b j = 1 := by
    have hbin := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b]; ring
  have hbk_pos : 0 < b k := by
    have hch : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    exact mul_pos (mul_pos hch (pow_pos hp0 k)) (pow_pos h1p0 (n - k))
  have hbk_le_one : b k ≤ 1 := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (fun j _ ↦ hb_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_lt hkn))
  have hchoose_step : ∀ j : ℕ,
      ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
    intro j
    have h := Nat.choose_succ_right_eq n j
    have h' : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
      simpa [mul_comm] using h
    exact_mod_cast h'
  have hstep_up : ∀ j : ℕ, j < k → b j ≤ b (j + 1) := by
    intro j hjk
    have hjn : j < n := hjk.trans hkn
    have hpow1 : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
    have hpow2 : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have h1p_eq : 1 - p = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
      simp only [p]; field_simp [hn'.ne']
    have hrat : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
      rw [h1p_eq]
      simp only [p]
      rw [Nat.cast_sub hjn.le, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc]
      have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
      have hn_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      have hnum : ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) ≤ ((n : ℝ) - (j : ℝ)) * (k : ℝ) := by
        nlinarith
      exact div_le_div_of_nonneg_right hnum hn'.le
    have hkey : ((j + 1 : ℕ) : ℝ) * b j ≤ ((j + 1 : ℕ) : ℝ) * b (j + 1) := by
      simp only [b]
      rw [hpow1, hpow2]
      calc ((j + 1 : ℕ) : ℝ) * ((n.choose j : ℝ) * p ^ j * ((1 - p) * (1 - p) ^ (n - (j + 1))))
          = (((j + 1 : ℕ) : ℝ) * (1 - p)) *
              ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        _ ≤ (((n - j : ℕ) : ℝ) * p) *
              ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) *
              (p * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) *
              (p * p ^ j * (1 - p) ^ (n - (j + 1))) := by rw [← hchoose_step j]
        _ = ((j + 1 : ℕ) : ℝ) *
              ((n.choose (j + 1) : ℝ) * (p * p ^ j) * (1 - p) ^ (n - (j + 1))) := by ring
    exact le_of_mul_le_mul_left hkey (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
  have hstep_dn : ∀ j : ℕ, k ≤ j → j < n → b (j + 1) ≤ b j := by
    intro j hkj hjn
    have hpow1 : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
    have hpow2 : (1 - p) ^ (n - j) = (1 - p) * (1 - p) ^ (n - (j + 1)) := by
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have h1p_eq : 1 - p = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
      simp only [p]; field_simp [hn'.ne']
    have hrat : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1p_eq]
      simp only [p]
      rw [Nat.cast_sub hjn.le, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc]
      have hkj' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      have hnum : ((n : ℝ) - (j : ℝ)) * (k : ℝ) ≤ ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by
        nlinarith
      exact div_le_div_of_nonneg_right hnum hn'.le
    have hkey : ((j + 1 : ℕ) : ℝ) * b (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * b j := by
      simp only [b]
      rw [hpow1, hpow2]
      calc ((j + 1 : ℕ) : ℝ) *
              ((n.choose (j + 1) : ℝ) * (p * p ^ j) * (1 - p) ^ (n - (j + 1)))
          = (((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ)) *
              (p * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        _ = (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) *
              (p * p ^ j * (1 - p) ^ (n - (j + 1))) := by rw [hchoose_step j]
        _ = (((n - j : ℕ) : ℝ) * p) *
              ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        _ ≤ (((j + 1 : ℕ) : ℝ) * (1 - p)) *
              ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) *
              ((n.choose j : ℝ) * p ^ j * ((1 - p) * (1 - p) ^ (n - (j + 1)))) := by ring
    exact le_of_mul_le_mul_left hkey (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
  have hmax : ∀ j ∈ Finset.range (n + 1), b j ≤ b k := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases hjk : j ≤ k
    · exact le_of_step_up hjk fun m _ hm ↦ hstep_up m hm
    · exact le_of_step_down (le_of_not_ge hjk) fun m hm1 hm2 ↦ hstep_dn m hm1 (hm2.trans_le hjn)
  have hone_le : 1 ≤ ((n : ℝ) + 1) * b k := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), b j := hsum_eq.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), b k := Finset.sum_le_sum hmax
      _ = ((n : ℝ) + 1) * b k := by simp [Nat.cast_add, Nat.cast_one]
  have hlog_bk : Real.log (b k) = Real.log (n.choose k : ℝ) +
      (k : ℝ) * Real.log p + ((n : ℝ) - (k : ℝ)) * Real.log (1 - p) := by
    have hch : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    simp only [b]
    rw [Real.log_mul (mul_pos hch (pow_pos hp0 k)).ne' (pow_pos h1p0 (n - k)).ne',
      Real.log_mul hch.ne' (pow_pos hp0 k).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hkn.le]
  constructor
  · have h := Real.log_le_log one_pos hone_le
    rw [Real.log_one, Real.log_mul (by positivity) hbk_pos.ne', hlog_bk] at h
    linarith
  · have h := Real.log_le_log hbk_pos hbk_le_one
    rw [Real.log_one, hlog_bk] at h
    linarith

/-- **Lemma 4.5(2)**: For `N ≥ 3` and `0 ≤ r < (N - 2) / N`, the normalized Hamming ball volume
`P(N, n, r) = TauCeti.hammingBallVolume N n ⌊n * r⌋₊` satisfies
`lim_{n → ∞} (log P(N, n, r)) / n = r * log(N - 1) - r * log r - (1 - r) * log(1 - r)`. -/
theorem lemma_4_5_hamming_ball_growth {N : ℕ} (hN : 3 ≤ N) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < ((N : ℝ) - 2) / (N : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ Real.log (TauCeti.hammingBallVolume N n (Nat.floor ((n : ℝ) * r)) : ℝ) /
        (n : ℝ))
      atTop (𝓝 (r * Real.log ((N : ℝ) - 1) - r * Real.log r - (1 - r) * Real.log (1 - r))) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp only [mul_zero, Nat.floor_zero, TauCeti.hammingBallVolume_zero_right, Nat.cast_one,
      Real.log_one, zero_div, zero_mul, sub_zero]
    exact tendsto_const_nhds
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hr_lt_one : r < 1 := by
    have : ((N : ℝ) - 2) / (N : ℝ) < 1 := (div_lt_one hN_pos).2 (by linarith)
    exact hr1.trans this
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * r)
  have hinv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hk_div : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 r) := by
    have hlo' : Tendsto (fun n : ℕ ↦ r - (1 : ℝ) / (n : ℝ)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub hinv_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1 := Nat.lt_floor_add_one ((n : ℝ) * r)
      have h2 : (n : ℝ) * r - 1 ≤ (k n : ℝ) := by simp only [k]; linarith
      have h3 : ((n : ℝ) * r - 1) / (n : ℝ) = r - 1 / (n : ℝ) := by field_simp [hn'.ne']
      rw [← h3]
      exact div_le_div_of_nonneg_right h2 hn'.le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn', mul_comm r (n : ℝ)]
      exact Nat.floor_le (mul_nonneg hn'.le hrpos.le)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        field_simp [hn']
      refine Tendsto.congr' heq.symm ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_nat
    have hprod : Tendsto
        (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using h2.mul h3
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    have h1n : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1n]
  let H : ℝ → ℝ := fun t ↦ t * Real.log ((N : ℝ) - 1) - t * Real.log t - (1 - t) * Real.log (1 - t)
  have hH_cont : ContinuousAt H r := by
    have h1 : ContinuousAt (fun t : ℝ ↦ t * Real.log ((N : ℝ) - 1)) r :=
      continuousAt_id.mul continuousAt_const
    have h2 : ContinuousAt (fun t : ℝ ↦ t * Real.log t) r :=
      continuousAt_id.mul (Real.continuousAt_log hrpos.ne')
    have h3 : ContinuousAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) r :=
      (continuousAt_const.sub continuousAt_id).mul
        ((Real.continuousAt_log h1r_pos.ne').comp (continuousAt_const.sub continuousAt_id))
    exact (h1.sub h2).sub h3
  have hH_lim : Tendsto (fun n : ℕ ↦ H ((k n : ℝ) / (n : ℝ))) atTop (𝓝 (H r)) :=
    hH_cont.tendsto.comp hk_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ ↦ H ((k n : ℝ) / (n : ℝ)) - Real.log ((n : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (H r)) by simpa using hH_lim.sub hlog_div)
    (show Tendsto (fun n : ℕ ↦ H ((k n : ℝ) / (n : ℝ)) + Real.log ((n : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (H r)) by simpa using hH_lim.add hlog_div) ?_ ?_
  · have hev : ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (1 / r) + 1),
        eventually_ge_atTop (Nat.ceil (1 / (1 - r)) + 1)] with n hn1 hn2
      have hn1' : 1 / r ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_succ_self _)).trans hn1)
      have hnr1 : 1 ≤ (n : ℝ) * r := by
        have := (div_le_iff₀ hrpos).1 hn1'
        linarith
      have hkpos : 0 < k n :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by simpa using hnr1))
      have hnr2 : (n : ℝ) * r < (n : ℝ) := by
        have hpos : (0 : ℝ) < (n : ℝ) := by
          have : (0 : ℝ) < 1 / r := div_pos one_pos hrpos
          linarith
        nlinarith
      have hkn : k n < n := by
        have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hrpos.le)
        exact_mod_cast (hfl.trans_lt hnr2)
      exact ⟨hkpos, hkn⟩
    filter_upwards [hev] with n ⟨hkpos, hkn⟩
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hkpos.trans hkn)
    have hterm_le : ((n.choose (k n) * (N - 1) ^ (k n) : ℕ) : ℝ) ≤
        (TauCeti.hammingBallVolume N n (k n) : ℝ) := by
      rw [TauCeti.hammingBallVolume_def]
      exact_mod_cast Finset.single_le_sum
        (f := fun j ↦ n.choose j * (N - 1) ^ j)
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_self _))
    have hch_pos : (0 : ℝ) < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    have hN1_nat : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hterm_pos : (0 : ℝ) < ((n.choose (k n) * (N - 1) ^ (k n) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, hN1_nat]
      exact mul_pos hch_pos (pow_pos hN1_pos _)
    have hlog_ge := Real.log_le_log hterm_pos hterm_le
    rw [Nat.cast_mul, Nat.cast_pow, hN1_nat,
      Real.log_mul hch_pos.ne' (pow_pos hN1_pos _).ne', Real.log_pow] at hlog_ge
    have hch_lo := (choose_log_bounds hkpos hkn).1
    have halg : H ((k n : ℝ) / (n : ℝ)) - Real.log ((n : ℝ) + 1) / (n : ℝ) =
        ((k n : ℝ) * Real.log ((N : ℝ) - 1) - Real.log ((n : ℝ) + 1) -
          (k n : ℝ) * Real.log ((k n : ℝ) / (n : ℝ)) -
          ((n : ℝ) - (k n : ℝ)) * Real.log (1 - (k n : ℝ) / (n : ℝ))) / (n : ℝ) := by
      simp only [H]
      field_simp [hn'.ne']
      ring
    rw [halg]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · have hev : ∀ᶠ n : ℕ in atTop,
        0 < k n ∧ k n < n ∧ (k n : ℝ) * (N : ℝ) ≤ (n : ℝ) * ((N : ℝ) - 1) - 1 := by
      have hgap : 0 < ((N : ℝ) - 1) / (N : ℝ) - r := by
        have : ((N : ℝ) - 2) / (N : ℝ) < ((N : ℝ) - 1) / (N : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hN_pos
        linarith
      filter_upwards [eventually_ge_atTop (Nat.ceil (1 / r) + 1),
        eventually_ge_atTop (Nat.ceil (1 / ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) - r))) + 1)] with
          n hn1 hn3
      have hn1' : 1 / r ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_succ_self _)).trans hn1)
      have hnr1 : 1 ≤ (n : ℝ) * r := by
        have := (div_le_iff₀ hrpos).1 hn1'
        linarith
      have hkpos : 0 < k n :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by simpa using hnr1))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) < 1 / r := div_pos one_pos hrpos
        linarith
      have hkn : k n < n := by
        have hfl := Nat.floor_le (mul_nonneg hn_pos.le hrpos.le)
        exact_mod_cast (hfl.trans_lt (by nlinarith : (n : ℝ) * r < (n : ℝ)))
      have hn3' : 1 / ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) - r)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_succ_self _)).trans hn3)
      have hmul3 : 1 ≤ (n : ℝ) * ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) - r)) := by
        have := (div_le_iff₀ (mul_pos hN_pos hgap)).1 hn3'
        linarith
      have hsimp : (n : ℝ) * ((N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) - r)) =
          (n : ℝ) * ((N : ℝ) - 1) - (n : ℝ) * r * (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [hsimp] at hmul3
      have hfl : (k n : ℝ) ≤ (n : ℝ) * r := Nat.floor_le (mul_nonneg hn_pos.le hrpos.le)
      have hknN : (k n : ℝ) * (N : ℝ) ≤ (n : ℝ) * r * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hfl hN_pos.le
      exact ⟨hkpos, hkn, by linarith⟩
    filter_upwards [hev] with n ⟨hkpos, hkn, hinc_lim⟩
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hkpos.trans hkn)
    have hN1_nat : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmono_term : ∀ j : ℕ, j < k n →
        n.choose j * (N - 1) ^ j ≤ n.choose (j + 1) * (N - 1) ^ (j + 1) := by
      intro j hjk
      have hjn : j < n := hjk.trans hkn
      have hmul : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
        simpa [mul_comm] using Nat.choose_succ_right_eq n j
      have hrat_real : ((j : ℝ) + 1) ≤ ((n : ℝ) - (j : ℝ)) * ((N : ℝ) - 1) := by
        have hj_le : (j : ℝ) + 1 ≤ (k n : ℝ) := by exact_mod_cast hjk
        nlinarith
      have hrat : j + 1 ≤ (n - j) * (N - 1) := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ (((n - j) * (N - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hjn.le, hN1_nat, Nat.cast_add, Nat.cast_one]
          exact hrat_real
        exact_mod_cast h1
      have hstep : (j + 1) * (n.choose j * (N - 1) ^ j) ≤
          (j + 1) * (n.choose (j + 1) * (N - 1) ^ (j + 1)) := by
        calc (j + 1) * (n.choose j * (N - 1) ^ j)
            = (j + 1) * n.choose j * (N - 1) ^ j := by ring
          _ ≤ (n - j) * (N - 1) * n.choose j * (N - 1) ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrat)
          _ = ((n - j) * n.choose j) * ((N - 1) ^ j * (N - 1)) := by ring
          _ = ((j + 1) * n.choose (j + 1)) * (N - 1) ^ (j + 1) := by
              rw [← hmul, pow_succ]
          _ = (j + 1) * (n.choose (j + 1) * (N - 1) ^ (j + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos j)
    have hterm_max : ∀ j ∈ Finset.range (k n + 1),
        n.choose j * (N - 1) ^ j ≤ n.choose (k n) * (N - 1) ^ (k n) := by
      intro j hj
      exact le_of_step_up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        fun m _ hm ↦ hmono_term m hm
    have hvol_le : TauCeti.hammingBallVolume N n (k n) ≤
        (n + 1) * (n.choose (k n) * (N - 1) ^ (k n)) := by
      rw [TauCeti.hammingBallVolume_def]
      calc ∑ j ∈ Finset.range (k n + 1), n.choose j * (N - 1) ^ j
          ≤ ∑ _j ∈ Finset.range (k n + 1), n.choose (k n) * (N - 1) ^ (k n) :=
            Finset.sum_le_sum hterm_max
        _ = (k n + 1) * (n.choose (k n) * (N - 1) ^ (k n)) := by simp
        _ ≤ (n + 1) * (n.choose (k n) * (N - 1) ^ (k n)) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right hkn.le 1)
    have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume N n (k n) : ℝ) := by
      exact_mod_cast TauCeti.hammingBallVolume_pos N n (k n)
    have hch_pos : (0 : ℝ) < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    have hvol_le' : (TauCeti.hammingBallVolume N n (k n) : ℝ) ≤
        ((n : ℝ) + 1) * ((n.choose (k n) : ℝ) * ((N : ℝ) - 1) ^ (k n)) := by
      have : (TauCeti.hammingBallVolume N n (k n) : ℝ) ≤
          (((n + 1) * (n.choose (k n) * (N - 1) ^ (k n)) : ℕ) : ℝ) := by
        exact_mod_cast hvol_le
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, hN1_nat] using this
    have hlog_le := Real.log_le_log hvol_pos hvol_le'
    rw [Real.log_mul (by positivity) (mul_pos hch_pos (pow_pos hN1_pos _)).ne',
      Real.log_mul hch_pos.ne' (pow_pos hN1_pos _).ne', Real.log_pow] at hlog_le
    have hch_hi := (choose_log_bounds hkpos hkn).2
    have halg : H ((k n : ℝ) / (n : ℝ)) + Real.log ((n : ℝ) + 1) / (n : ℝ) =
        (Real.log ((n : ℝ) + 1) + (k n : ℝ) * Real.log ((N : ℝ) - 1) -
          (k n : ℝ) * Real.log ((k n : ℝ) / (n : ℝ)) -
          ((n : ℝ) - (k n : ℝ)) * Real.log (1 - (k n : ℝ) / (n : ℝ))) / (n : ℝ) := by
      simp only [H]
      field_simp [hn'.ne']
      ring
    rw [halg]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le

end HammingBallAsymptotics

end Papers.arxiv_2510_27216
