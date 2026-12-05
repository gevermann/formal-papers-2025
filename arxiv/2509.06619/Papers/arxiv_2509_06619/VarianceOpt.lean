module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Analytic Optimization of the Variance Worst-Case Competitive Ratio

Formalizes under standard Lean axioms the closed-form optimization of the worst-case competitive
ratio `R(p, σ)` for the mean-variance-support ambiguity set: the signed real cube root and
Cardano depressed-cubic solver, the low- and high-regime ratio branches with boundary matching at
`τ₁`, candidate optimal prices `p_l^*` and `p_h^* = max {p_{h1}^*, p_{h2}^*}`, restriction of
global maximizers to `{p_l^*, p_h^*}`, monotonicity and continuity of the two regime maxima, the
unique dispersion threshold `σ^*`, and global optimality on `σ ≤ σ^*` and `σ ≥ σ^*`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:var`
  (Theorem `th:optimal_price_variance`) and Appendix `appendix_variance` (Lemma `lemma:price1`
  and the subsequent threshold-switching lemma).

## Formalization Notes

In `Theorem th:optimal_price_variance` of `arXiv:2509.06619`, the Cardano expression for `p_l^*`
writes `√(8/27 + μ / (2σ))` without squaring `μ / (2σ)` inside the radical; solving the
depressed cubic `t^3 + 2t = μ / σ` requires `√(8/27 + (μ / (2σ))^2)`, which is used in
`varLowParam`.
-/

public section

namespace Papers.arxiv_2509_06619

open Set

private lemma uniqueMax_of_strict {f : ℝ → ℝ} {s : Set ℝ} {m : ℝ}
    (h : ∀ x ∈ s, x ≠ m → f x < f m) : IsMaxOn f s m ∧ ∀ x ∈ s, x ≠ m → f x < f m :=
  ⟨fun x hx ↦ if hxm : x = m then hxm ▸ le_rfl else (h x hx hxm).le, h⟩
private lemma strictMonoOn_sub_anti {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictAntiOn g s) : StrictMonoOn (fun x ↦ f x - g x) s :=
  fun _ ha _ hb h ↦ sub_lt_sub (hf ha hb h) (hg ha hb h)
private lemma strictMono_cube : StrictMono (fun t : ℝ ↦ t ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)
private lemma strictMono_cubic2 : StrictMono (fun t : ℝ ↦ t ^ 3 + 2 * t) :=
  strictMono_cube.add (strictMono_mul_left_of_pos (by norm_num))
private lemma div_add_self_lt {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a < b) :
    a / (c + a) < b / (c + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! ### Real Cube Root and Cardano Depressed Cubic Solver -/

/-- Signed real cube root `x ↦ sgn(x) * |x| ^ (1 / 3)`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))
lemma realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := by rfl

/-- The signed real cube root of `0` is `0`. -/
@[simp] theorem realCbrt_zero : realCbrt 0 = 0 := by
  rw [realCbrt_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; exact Real.zero_rpow (by norm_num)

/-- Cubing `realCbrt x` recovers `x` for every real number `x`. -/
@[simp] theorem realCbrt_cube (x : ℝ) : (realCbrt x) ^ 3 = x := by
  rw [realCbrt_def]; split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · have hpow : ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -x)]; norm_num
    linear_combination -hpow

/-- `realCbrt` is an odd function. -/
theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x :=
  strictMono_cube.injective (by rw [realCbrt_cube]; linear_combination realCbrt_cube x)

/-- `realCbrt` is strictly increasing on `ℝ`. -/
theorem strictMono_realCbrt : StrictMono realCbrt := fun _ _ hxy ↦ lt_of_not_ge fun h ↦ by
  have hcube := strictMono_cube.monotone h; rw [realCbrt_cube, realCbrt_cube] at hcube; linarith

/-- `realCbrt` is continuous on `ℝ`. -/
theorem continuous_realCbrt : Continuous realCbrt := by
  have h1 : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) := Real.continuous_rpow_const (by norm_num)
  exact Continuous.if_le h1 (h1.comp continuous_neg).neg continuous_const continuous_id
    fun x hx ↦ by rw [← hx]; simp

/-- Cardano's formula gives the unique real root of `t ^ 3 + a * t = b` whenever `a > 0`. -/
theorem cardano_depressed_cubic_unique {a b : ℝ} (ha : 0 < a) (t : ℝ) :
    t ^ 3 + a * t = b ↔
      t = realCbrt (b / 2 + Real.sqrt ((a / 3) ^ 3 + (b / 2) ^ 2)) +
        realCbrt (b / 2 - Real.sqrt ((a / 3) ^ 3 + (b / 2) ^ 2)) := by
  set D := (a / 3) ^ 3 + (b / 2) ^ 2
  set u := realCbrt (b / 2 + Real.sqrt D); set v := realCbrt (b / 2 - Real.sqrt D)
  have huv : u * v = -a / 3 := strictMono_cube.injective <| by
    have hD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (by positivity)
    rw [mul_pow, realCbrt_cube, realCbrt_cube]; linear_combination -hD
  have hsol : (u + v) ^ 3 + a * (u + v) = b := by
    have hu := realCbrt_cube (b / 2 + Real.sqrt D); have hv := realCbrt_cube (b / 2 - Real.sqrt D)
    linear_combination hu + hv + 3 * (u + v) * huv
  exact ⟨fun ht ↦ (strictMono_cube.add (strictMono_mul_left_of_pos ha)).injective
    (ht.trans hsol.symm), fun ht ↦ by rwa [ht]⟩

/-! ### Variance Thresholds and Worst-Case Competitive Ratio Closed Forms -/

/-- Lower regime transition threshold `τ₁ = μ - σ ^ 2 / (β - μ)`. -/
noncomputable def varTau1 (μ σ β : ℝ) : ℝ := μ - σ ^ 2 / (β - μ)
lemma varTau1_def (μ σ β : ℝ) : varTau1 μ σ β = μ - σ ^ 2 / (β - μ) := by rfl

/-- Upper regime transition threshold `τ₂ = μ + σ ^ 2 / μ`. -/
noncomputable def varTau2 (μ σ : ℝ) : ℝ := μ + σ ^ 2 / μ
lemma varTau2_def (μ σ : ℝ) : varTau2 μ σ = μ + σ ^ 2 / μ := by rfl

/-- First low-regime branch `f_{1a}(p) = (μ - p)^2 / ((μ - p)^2 + σ^2)`. -/
noncomputable def varF1a (μ σ p : ℝ) : ℝ := (μ - p) ^ 2 / ((μ - p) ^ 2 + σ ^ 2)
lemma varF1a_def (μ σ p : ℝ) : varF1a μ σ p = (μ - p) ^ 2 / ((μ - p) ^ 2 + σ ^ 2) := by rfl

/-- Second low-regime branch `f_{1b}(p) = p * (μ - p) / (μ * (μ - p) + σ^2)`. -/
noncomputable def varF1b (μ σ p : ℝ) : ℝ := p * (μ - p) / (μ * (μ - p) + σ ^ 2)
lemma varF1b_def (μ σ p : ℝ) : varF1b μ σ p = p * (μ - p) / (μ * (μ - p) + σ ^ 2) := by rfl

/-- First high-regime branch
`f_{2a}(p) = p * (μ^2 + σ^2 - p * μ) / ((β - p) * (μ * (β + p - μ) - σ^2))`. -/
noncomputable def varF2a (μ σ β p : ℝ) : ℝ :=
  p * (μ ^ 2 + σ ^ 2 - p * μ) / ((β - p) * (μ * (β + p - μ) - σ ^ 2))
lemma varF2a_def (μ σ β p : ℝ) :
    varF2a μ σ β p = p * (μ ^ 2 + σ ^ 2 - p * μ) / ((β - p) * (μ * (β + p - μ) - σ ^ 2)) := by
  rfl

/-- Second high-regime branch `f_{2b}(p) = p / β`. -/
noncomputable def varF2b (β p : ℝ) : ℝ := p / β
lemma varF2b_def (β p : ℝ) : varF2b β p = p / β := by rfl

/-- Piecewise worst-case competitive ratio `R(p, σ)` under mean `μ`, standard deviation `σ`,
and support upper bound `β`. -/
noncomputable def varCompRatio (μ σ β p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p ≤ varTau1 μ σ β then min (varF1a μ σ p) (varF1b μ σ p)
  else if p ≤ varTau2 μ σ then min (varF2a μ σ β p) (varF2b β p)
  else 0
lemma varCompRatio_def (μ σ β p : ℝ) :
    varCompRatio μ σ β p =
      if p ≤ 0 then 0
      else if p ≤ varTau1 μ σ β then min (varF1a μ σ p) (varF1b μ σ p)
      else if p ≤ varTau2 μ σ then min (varF2a μ σ β p) (varF2b β p)
      else 0 := by rfl

/-- Positivity of `varTau1` under `μ < β` and `σ ^ 2 < μ * (β - μ)`. -/
theorem varTau1_pos {μ σ β : ℝ} (hμβ : μ < β) (hσ2 : σ ^ 2 < μ * (β - μ)) :
    0 < varTau1 μ σ β := by rw [varTau1_def, sub_pos, div_lt_iff₀ (sub_pos.mpr hμβ)]; exact hσ2

/-- `varTau1 μ σ β < μ` whenever `μ < β` and `0 < σ`. -/
theorem varTau1_lt_mu {μ σ β : ℝ} (hμβ : μ < β) (hσ : 0 < σ) : varTau1 μ σ β < μ := by
  rw [varTau1_def, sub_lt_self_iff]; exact div_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμβ)

/-- `μ < varTau2 μ σ` whenever `0 < μ` and `0 < σ`. -/
theorem mu_lt_varTau2 {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) : μ < varTau2 μ σ := by
  rw [varTau2_def, lt_add_iff_pos_right]; exact div_pos (sq_pos_of_pos hσ) hμ

/-- `varTau2 μ σ < β` whenever `0 < μ` and `σ ^ 2 < μ * (β - μ)`. -/
theorem varTau2_lt_beta {μ σ β : ℝ} (hμ : 0 < μ) (hσ2 : σ ^ 2 < μ * (β - μ)) :
    varTau2 μ σ < β := by
  rw [varTau2_def]; linarith [(div_lt_iff₀ hμ).mpr (by linarith : σ ^ 2 < (β - μ) * μ)]

private lemma varTau2_lt_varTau2 {μ σ₁ σ₂ : ℝ} (hμ : 0 < μ) (hσ₁ : 0 < σ₁) (hlt : σ₁ < σ₂) :
    varTau2 μ σ₁ < varTau2 μ σ₂ := by
  rw [varTau2_def, varTau2_def]
  linarith [div_lt_div_of_pos_right (show σ₁ ^ 2 < σ₂ ^ 2 by nlinarith) hμ]

/-- Cancellation of `μ` in `varF2a`, expressing it purely in terms of `varTau2 μ σ` and `β`. -/
theorem varF2a_eq_tau2 {μ σ β p : ℝ} (hμ : μ ≠ 0) :
    varF2a μ σ β p =
      p * (varTau2 μ σ - p) / (β * (β - varTau2 μ σ) + p * (varTau2 μ σ - p)) := by
  rw [varF2a_def, varTau2_def,
    show p * (μ ^ 2 + σ ^ 2 - p * μ) = μ * (p * (μ + σ ^ 2 / μ - p)) by field_simp,
    show (β - p) * (μ * (β + p - μ) - σ ^ 2) =
      μ * (β * (β - (μ + σ ^ 2 / μ)) + p * (μ + σ ^ 2 / μ - p)) by field_simp; ring,
    mul_div_mul_left _ _ hμ]

/-- Boundary agreement `varF1a = varF2a` at `p = varTau1 μ σ β`. -/
theorem varF1a_varTau1_eq_varF2a {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    varF1a μ σ (varTau1 μ σ β) = varF2a μ σ β (varTau1 μ σ β) := by
  have hβ := hμ.trans hμβ; have hbm := (sub_pos.mpr hμβ).ne'
  set τ₁ := varTau1 μ σ β
  have hτ₁ : τ₁ = (μ * (β - μ) - σ ^ 2) / (β - μ) := by dsimp [τ₁]; rw [varTau1_def]; field_simp
  have hsum : (β - μ) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h1 : varF1a μ σ τ₁ = σ ^ 2 / ((β - μ) ^ 2 + σ ^ 2) := by
    rw [varF1a_def, show μ - τ₁ = σ ^ 2 / (β - μ) by dsimp [τ₁]; rw [varTau1_def]; ring]
    field_simp [hσ.ne', hsum]; ring
  rw [h1, varF2a_def,
    show μ ^ 2 + σ ^ 2 - τ₁ * μ = β * σ ^ 2 / (β - μ) by rw [hτ₁]; field_simp; ring,
    show β - τ₁ = ((β - μ) ^ 2 + σ ^ 2) / (β - μ) by
      dsimp [τ₁]; rw [varTau1_def]; field_simp; ring,
    show μ * (β + τ₁ - μ) - σ ^ 2 = β * (μ * (β - μ) - σ ^ 2) / (β - μ) by
      rw [hτ₁]; field_simp; ring, hτ₁]
  field_simp [hβ.ne', (sub_pos.mpr hσ2).ne', hsum]

/-- Boundary agreement `varF1b = varF2b` at `p = varTau1 μ σ β`. -/
theorem varF1b_varTau1_eq_varF2b {μ σ β : ℝ} (hμβ : μ < β) (hσ : 0 < σ) :
    varF1b μ σ (varTau1 μ σ β) = varF2b β (varTau1 μ σ β) := by
  have hbm := sub_pos.mpr hμβ
  rw [varF1b_def, varF2b_def, show μ - varTau1 μ σ β = σ ^ 2 / (β - μ) by rw [varTau1_def]; ring,
    show μ * (σ ^ 2 / (β - μ)) + σ ^ 2 = β * (σ ^ 2 / (β - μ)) by field_simp [hbm.ne']; ring,
    mul_div_mul_right _ _ (div_pos (sq_pos_of_pos hσ) hbm).ne']

/-- Non-negativity of `varCompRatio μ σ β p` for every price `p : ℝ`. -/
theorem varCompRatio_nonneg {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (p : ℝ) : 0 ≤ varCompRatio μ σ β p := by
  rw [varCompRatio_def]; split_ifs with hp0 hp1 hp2
  · exact le_rfl
  · have hp := lt_of_not_ge hp0; have hμp : 0 < μ - p := by linarith [varTau1_lt_mu hμβ hσ]
    exact le_min (by rw [varF1a_def]; positivity) (by rw [varF1b_def]; positivity)
  · have hp := lt_of_not_ge hp0; have hβ := hμ.trans hμβ
    rw [varF2a_eq_tau2 hμ.ne', varF2b_def]
    exact le_min (div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hp2))
      (by linarith [mul_pos hβ (sub_pos.mpr (varTau2_lt_beta hμ hσ2)),
        mul_nonneg hp.le (sub_nonneg.mpr hp2)])) (by positivity)
  · exact le_rfl

/-- Agreement of `varCompRatio` with the low-regime minimum on `Ioc 0 (varTau1 μ σ β)`. -/
theorem varCompRatio_eq_min_regime1 {μ σ β p : ℝ} (hp : p ∈ Ioc 0 (varTau1 μ σ β)) :
    varCompRatio μ σ β p = min (varF1a μ σ p) (varF1b μ σ p) := by
  rw [varCompRatio_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp.1 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim]

/-- Agreement of `varCompRatio` with the high-regime minimum on
`Icc (varTau1 μ σ β) (varTau2 μ σ)`. -/
theorem varCompRatio_eq_min_regime2 {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ)) :
    varCompRatio μ σ β p = min (varF2a μ σ β p) (varF2b β p) := by
  rw [varCompRatio_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ((varTau1_pos hμβ hσ2).trans_le hp.1) h).elim]
  by_cases hle : p ≤ varTau1 μ σ β
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, le_antisymm hle hp.1,
      varF1a_varTau1_eq_varF2a hμ hμβ hσ hσ2, varF1b_varTau1_eq_varF2b hμβ hσ]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim]

private lemma varCompRatio_eq_zero_of_gt {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hp : varTau2 μ σ < p) : varCompRatio μ σ β p = 0 := by
  have hτ1_lt2 := (varTau1_lt_mu hμβ hσ).trans (mu_lt_varTau2 hμ hσ)
  rw [varCompRatio_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ((hμ.trans (mu_lt_varTau2 hμ hσ)).trans hp) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (hτ1_lt2.trans hp) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp h).elim]

/-! ### Candidate Prices and Regime-Wise Unique Maxima -/

/-- Dimensionless Cardano parameter `t = (μ - p_l^*) / σ` solving `t^3 + 2t = μ / σ`. -/
noncomputable def varLowParam (μ σ : ℝ) : ℝ :=
  realCbrt (μ / (2 * σ) + Real.sqrt (8 / 27 + (μ / (2 * σ)) ^ 2)) +
    realCbrt (μ / (2 * σ) - Real.sqrt (8 / 27 + (μ / (2 * σ)) ^ 2))
lemma varLowParam_def (μ σ : ℝ) :
    varLowParam μ σ =
      realCbrt (μ / (2 * σ) + Real.sqrt (8 / 27 + (μ / (2 * σ)) ^ 2)) +
        realCbrt (μ / (2 * σ) - Real.sqrt (8 / 27 + (μ / (2 * σ)) ^ 2)) := by rfl

/-- Low-regime optimal candidate price `p_l^* = μ - σ * varLowParam μ σ`. -/
noncomputable def varLowPrice (μ σ : ℝ) : ℝ := μ - σ * varLowParam μ σ
lemma varLowPrice_def (μ σ : ℝ) : varLowPrice μ σ = μ - σ * varLowParam μ σ := by rfl

/-- First high-regime candidate price `p_{h1}^*`, the intersection of `varF2a` and `varF2b`. -/
noncomputable def varHighPrice1 (μ σ β : ℝ) : ℝ :=
  (1 / 2) * (β + varTau2 μ σ - Real.sqrt ((3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2))
lemma varHighPrice1_def (μ σ β : ℝ) :
    varHighPrice1 μ σ β =
      (1 / 2) * (β + varTau2 μ σ - Real.sqrt ((3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2)) := by rfl

/-- Second high-regime candidate price `p_{h2}^* = τ₂ / 2`, the maximizer of `varF2a`. -/
noncomputable def varHighPrice2 (μ σ : ℝ) : ℝ := varTau2 μ σ / 2
lemma varHighPrice2_def (μ σ : ℝ) : varHighPrice2 μ σ = varTau2 μ σ / 2 := by rfl

/-- High-regime optimal candidate price `p_h^* = max {p_{h1}^*, p_{h2}^*}`. -/
noncomputable def varHighPrice (μ σ β : ℝ) : ℝ := max (varHighPrice1 μ σ β) (varHighPrice2 μ σ)
lemma varHighPrice_def (μ σ β : ℝ) :
    varHighPrice μ σ β = max (varHighPrice1 μ σ β) (varHighPrice2 μ σ) := by rfl

/-- `varLowParam μ σ` solves the depressed cubic `t ^ 3 + 2 * t = μ / σ`. -/
theorem varLowParam_cubic {μ σ : ℝ} : (varLowParam μ σ) ^ 3 + 2 * varLowParam μ σ = μ / σ := by
  refine (cardano_depressed_cubic_unique (a := 2) (b := μ / σ) (by norm_num) _).mpr ?_
  rw [varLowParam_def, show μ / σ / 2 = μ / (2 * σ) by ring,
    show ((2 : ℝ) / 3) ^ 3 = 8 / 27 by norm_num]

private lemma varLowParam_mul_eq {μ σ : ℝ} (hσ : 0 < σ) :
    σ * ((varLowParam μ σ) ^ 3 + 2 * varLowParam μ σ) = μ := by
  rw [varLowParam_cubic, mul_div_cancel₀ _ hσ.ne']

/-- Positivity of `varLowParam μ σ` when `0 < μ` and `0 < σ`. -/
theorem varLowParam_pos {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) : 0 < varLowParam μ σ :=
  lt_of_not_ge fun h ↦ by
    have : (varLowParam μ σ) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (varLowParam μ σ)]
    linarith [varLowParam_cubic (μ := μ) (σ := σ), div_pos hμ hσ]

/-- `varLowPrice μ σ` lies in the open interval `(0, μ)` for `0 < μ` and `0 < σ`. -/
theorem varLowPrice_mem_Ioo {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    varLowPrice μ σ ∈ Ioo 0 μ := by
  have ht := varLowParam_pos hμ hσ; have hμeq := varLowParam_mul_eq (μ := μ) hσ
  rw [mem_Ioo, varLowPrice_def]
  exact ⟨by rw [show μ - σ * varLowParam μ σ = σ * ((varLowParam μ σ) ^ 3 + varLowParam μ σ) by
              linarith]; positivity, by linarith [mul_pos hσ ht]⟩

/-- Both low-regime branches agree at `p_l^* = varLowPrice μ σ`. -/
theorem varF1a_eq_varF1b_at_varLowPrice {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    varF1a μ σ (varLowPrice μ σ) = varF1b μ σ (varLowPrice μ σ) := by
  set t := varLowParam μ σ; have ht := varLowParam_pos hμ hσ
  have hμeq : μ = σ * (t ^ 3 + 2 * t) := (varLowParam_mul_eq hσ).symm
  have hdiff : μ - varLowPrice μ σ = σ * t := by rw [varLowPrice_def]; ring
  rw [varF1a_def, varF1b_def, hdiff, show varLowPrice μ σ = σ * (t ^ 3 + t) by linarith]
  have hd1 : (σ * t) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd2 : μ * (σ * t) + σ ^ 2 ≠ 0 := by positivity
  rw [hμeq] at hd2 ⊢; field_simp; ring

private lemma varF1a_sub_varF1b_sign {μ σ p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hpμ : p < μ) :
    varF1a μ σ p - varF1b μ σ p =
      (μ - p) * σ ^ 3 *
        (((μ - p) / σ) ^ 3 + 2 * ((μ - p) / σ) -
          ((varLowParam μ σ) ^ 3 + 2 * varLowParam μ σ)) /
      (((μ - p) ^ 2 + σ ^ 2) * (μ * (μ - p) + σ ^ 2)) := by
  have hμp := sub_pos.mpr hpμ
  have hd1 : (μ - p) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd2 : μ * (μ - p) + σ ^ 2 ≠ 0 := by positivity
  rw [varF1a_def, varF1b_def, varLowParam_cubic]; field_simp [hσ.ne']; ring

private lemma strictAntiOn_varF1a {μ σ : ℝ} (hσ : 0 < σ) : StrictAntiOn (varF1a μ σ) (Iic μ) := by
  intro p₁ _ p₂ hp₂ hlt
  rw [varF1a_def, varF1a_def, add_comm ((μ - p₂) ^ 2), add_comm ((μ - p₁) ^ 2)]
  exact div_add_self_lt (sq_pos_of_pos hσ) (sq_nonneg _)
    (by nlinarith [sub_nonneg.mpr hp₂, sub_lt_sub_left hlt μ])

private lemma strictMonoOn_varF1b_left {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    StrictMonoOn (varF1b μ σ) (Icc 0 (varLowPrice μ σ)) := by
  set t := varLowParam μ σ; have ht := varLowParam_pos hμ hσ
  have hμeq : μ = σ * (t ^ 3 + 2 * t) := (varLowParam_mul_eq hσ).symm
  have hpl_lt := (varLowPrice_mem_Ioo hμ hσ).2
  intro p₁ hp₁ p₂ hp₂ hlt
  have hd1 : σ * t ≤ μ - p₁ := by linarith [hp₁.2, varLowPrice_def μ σ]
  have hd2 : σ * t ≤ μ - p₂ := by linarith [hp₂.2, varLowPrice_def μ σ]
  have hμp1 : 0 < μ - p₁ := by linarith [hp₁.2]
  have hμp2 : 0 < μ - p₂ := by linarith [hp₂.2]
  rw [varF1b_def, varF1b_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod := mul_le_mul hd1 hd2 (by positivity) (by linarith [mul_pos hσ ht])
  have hinner : 0 < μ * (σ * t) * (σ * t) + σ ^ 2 * (σ * t + σ * t - μ) := by
    rw [show μ * (σ * t) * (σ * t) + σ ^ 2 * (σ * t + σ * t - μ) = σ ^ 3 * (t ^ 5 + t ^ 3) by
      rw [hμeq]; ring]; positivity
  linarith [mul_pos (sub_pos.mpr hlt) (by nlinarith [sq_nonneg σ] :
    0 < μ * (μ - p₁) * (μ - p₂) + σ ^ 2 * ((μ - p₁) + (μ - p₂) - μ)),
    show p₂ * (μ - p₂) * (μ * (μ - p₁) + σ ^ 2) - p₁ * (μ - p₁) * (μ * (μ - p₂) + σ ^ 2) =
      (p₂ - p₁) * (μ * (μ - p₁) * (μ - p₂) + σ ^ 2 * ((μ - p₁) + (μ - p₂) - μ)) by ring]
private lemma varF1b_lt_varF1a_of_lt_varLowPrice {μ σ p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hp : p < varLowPrice μ σ) : varF1b μ σ p < varF1a μ σ p := by
  have hpμ := hp.trans (varLowPrice_mem_Ioo hμ hσ).2
  rw [← sub_pos, varF1a_sub_varF1b_sign hμ hσ hpμ]
  have hx := (lt_div_iff₀ hσ).mpr (by linarith [varLowPrice_def μ σ] : varLowParam μ σ * σ < μ - p)
  have hcub := sub_pos.mpr (strictMono_cubic2 hx); have hμp := sub_pos.mpr hpμ; positivity
private lemma varF1a_lt_varF1b_of_varLowPrice_lt {μ σ p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hp1 : varLowPrice μ σ < p) (hp2 : p < μ) : varF1a μ σ p < varF1b μ σ p := by
  rw [← sub_neg, varF1a_sub_varF1b_sign hμ hσ hp2]
  have hx := (div_lt_iff₀ hσ).mpr (by linarith [varLowPrice_def μ σ] : μ - p < varLowParam μ σ * σ)
  have hcub := sub_neg.mpr (strictMono_cubic2 hx); have hμp := sub_pos.mpr hp2
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hcub) (by positivity)
private lemma strictMonoOn_min_varF1_left {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    StrictMonoOn (fun p ↦ min (varF1a μ σ p) (varF1b μ σ p)) (Ioc 0 (varLowPrice μ σ)) := by
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  rw [min_eq_right (varF1b_lt_varF1a_of_lt_varLowPrice hμ hσ (hlt.trans_le hp₂.2)).le,
    min_eq_right (hp₂.2.lt_or_eq.elim (fun h ↦ (varF1b_lt_varF1a_of_lt_varLowPrice hμ hσ h).le)
      (fun h ↦ h ▸ (varF1a_eq_varF1b_at_varLowPrice hμ hσ).symm.le))]
  exact strictMonoOn_varF1b_left hμ hσ ⟨hp₁.1.le, hp₁.2⟩ ⟨hp₂.1.le, hp₂.2⟩ hlt
private lemma strictAntiOn_min_varF1_right {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    StrictAntiOn (fun p ↦ min (varF1a μ σ p) (varF1b μ σ p)) (Ico (varLowPrice μ σ) μ) := by
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  rw [min_eq_left (varF1a_lt_varF1b_of_varLowPrice_lt hμ hσ (hp₁.1.trans_lt hlt) hp₂.2).le,
    min_eq_left (hp₁.1.lt_or_eq.elim
      (fun h ↦ (varF1a_lt_varF1b_of_varLowPrice_lt hμ hσ h hp₁.2).le)
      (fun h ↦ h ▸ (varF1a_eq_varF1b_at_varLowPrice hμ hσ).le))]
  exact strictAntiOn_varF1a hσ hp₁.2.le hp₂.2.le hlt

/-- On `(0, μ)`, `p ↦ min (varF1a μ σ p) (varF1b μ σ p)` has a unique global maximum at
`varLowPrice μ σ`. -/
theorem varLowPrice_isUniqueMax_regime1 {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    IsMaxOn (fun p ↦ min (varF1a μ σ p) (varF1b μ σ p)) (Ioo 0 μ) (varLowPrice μ σ) ∧
      ∀ p ∈ Ioo 0 μ, p ≠ varLowPrice μ σ →
        min (varF1a μ σ p) (varF1b μ σ p) <
          min (varF1a μ σ (varLowPrice μ σ)) (varF1b μ σ (varLowPrice μ σ)) :=
  uniqueMax_of_strict fun _ hp hne ↦
    have hmem := varLowPrice_mem_Ioo hμ hσ
    hne.lt_or_gt.elim
      (fun hlt ↦ strictMonoOn_min_varF1_left hμ hσ ⟨hp.1, hlt.le⟩ ⟨hmem.1, le_rfl⟩ hlt)
      (fun hgt ↦ strictAntiOn_min_varF1_right hμ hσ ⟨le_rfl, hmem.2⟩ ⟨hgt.le, hp.2⟩ hgt)

private lemma high_discrim_gt_sq {τ₂ β : ℝ} (hτ₂ : 0 < τ₂) (hτ₂β : τ₂ < β) :
    (β - τ₂) ^ 2 < (3 * β - τ₂) ^ 2 - 4 * β ^ 2 := by nlinarith [hτ₂.trans hτ₂β]
private lemma varHighPrice1_lt_of_lt {τ₂ β : ℝ} (hτ₂ : 0 < τ₂) (hτ₂β : τ₂ < β) :
    (1 / 2) * (β + τ₂ - Real.sqrt ((3 * β - τ₂) ^ 2 - 4 * β ^ 2)) < τ₂ := by
  linarith [(Real.lt_sqrt (sub_nonneg.mpr hτ₂β.le)).mpr (high_discrim_gt_sq hτ₂ hτ₂β)]

/-- `varHighPrice1 μ σ β < varTau2 μ σ` whenever `0 < μ`, `0 < σ`, and `σ ^ 2 < μ * (β - μ)`. -/
theorem varHighPrice1_lt_varTau2 {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : varHighPrice1 μ σ β < varTau2 μ σ :=
  varHighPrice1_lt_of_lt (hμ.trans (mu_lt_varTau2 hμ hσ)) (varTau2_lt_beta hμ hσ2)

/-- `varHighPrice μ σ β` lies in `(0, varTau2 μ σ)` whenever `0 < μ`, `0 < σ`, and
`σ ^ 2 < μ * (β - μ)`. -/
theorem varHighPrice_mem_Ioo {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : varHighPrice μ σ β ∈ Ioo 0 (varTau2 μ σ) :=
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  ⟨lt_of_lt_of_le (by rw [varHighPrice2_def]; positivity) (le_max_right _ _),
    max_lt (varHighPrice1_lt_varTau2 hμ hσ hσ2) (by rw [varHighPrice2_def]; linarith)⟩

private lemma strictMonoOn_varF2a_left {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictMonoOn (varF2a μ σ β) (Icc 0 (varHighPrice2 μ σ)) := fun p₁ hp₁ p₂ hp₂ hlt ↦ by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ); have hτ₂β := varTau2_lt_beta hμ hσ2
  rw [varF2a_eq_tau2 hμ.ne', varF2a_eq_tau2 hμ.ne']
  have h1 : p₁ ≤ varTau2 μ σ / 2 := hp₁.2; have h2 : p₂ ≤ varTau2 μ σ / 2 := hp₂.2
  exact div_add_self_lt (mul_pos (hτ₂.trans hτ₂β) (sub_pos.mpr hτ₂β))
    (mul_nonneg hp₁.1 (by linarith)) (by nlinarith)
private lemma strictAntiOn_varF2a_right {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictAntiOn (varF2a μ σ β) (Icc (varHighPrice2 μ σ) (varTau2 μ σ)) :=
  fun p₁ hp₁ p₂ hp₂ hlt ↦ by
    have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ); have hτ₂β := varTau2_lt_beta hμ hσ2
    rw [varF2a_eq_tau2 hμ.ne', varF2a_eq_tau2 hμ.ne']
    have h1 : varTau2 μ σ / 2 ≤ p₁ := hp₁.1; have h2 : varTau2 μ σ / 2 ≤ p₂ := hp₂.1
    exact div_add_self_lt (mul_pos (hτ₂.trans hτ₂β) (sub_pos.mpr hτ₂β))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hp₂.2)) (by nlinarith)
private lemma varF2a_sub_varF2b_eq {μ σ β p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Icc 0 (varTau2 μ σ)) :
    varF2a μ σ β p - varF2b β p =
      p * (varHighPrice1 μ σ β - p) *
        ((1 / 2) * (β + varTau2 μ σ + Real.sqrt ((3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2)) - p) /
      (β * (β * (β - varTau2 μ σ) + p * (varTau2 μ σ - p))) := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ); have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := hτ₂.trans hτ₂β
  have hden : 0 < β * (β - varTau2 μ σ) + p * (varTau2 μ σ - p) := by
    linarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2), mul_pos hβ (sub_pos.mpr hτ₂β)]
  rw [varF2a_eq_tau2 hμ.ne', varF2b_def, varHighPrice1_def]
  set s := Real.sqrt ((3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2)
  have hsq : s ^ 2 = (3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2 :=
    Real.sq_sqrt ((sq_nonneg _).trans (high_discrim_gt_sq hτ₂ hτ₂β).le)
  have hfact : (β + varTau2 μ σ - s - 2 * p) * (β + varTau2 μ σ + s - 2 * p) =
      (β + varTau2 μ σ - 2 * p) ^ 2 - s ^ 2 := by ring
  field_simp [hden.ne', hβ.ne']; linear_combination -p * hfact + p * hsq
private lemma varHighPlus_gt_varTau2 {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    varTau2 μ σ <
      (1 / 2) * (β + varTau2 μ σ + Real.sqrt ((3 * β - varTau2 μ σ) ^ 2 - 4 * β ^ 2)) := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ); have hτ₂β := varTau2_lt_beta hμ hσ2
  linarith [(Real.lt_sqrt (sub_nonneg.mpr hτ₂β.le)).mpr (high_discrim_gt_sq hτ₂ hτ₂β)]
private lemma varF2b_lt_varF2a_of_lt_varHighPrice1 {μ σ β p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioo 0 (varTau2 μ σ))
    (hlt : p < varHighPrice1 μ σ β) : varF2b β p < varF2a μ σ β p := by
  have hτ₂β := varTau2_lt_beta hμ hσ2; have hβ := (hμ.trans (mu_lt_varTau2 hμ hσ)).trans hτ₂β
  rw [← sub_pos, varF2a_sub_varF2b_eq hμ hσ hσ2 ⟨hp.1.le, hp.2.le⟩]
  exact div_pos (mul_pos (mul_pos hp.1 (sub_pos.mpr hlt))
    (sub_pos.mpr (hp.2.trans (varHighPlus_gt_varTau2 hμ hσ hσ2))))
    (mul_pos hβ (by linarith [mul_pos hp.1 (sub_pos.mpr hp.2), mul_pos hβ (sub_pos.mpr hτ₂β)]))
private lemma varF2a_lt_varF2b_of_varHighPrice1_lt {μ σ β p : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioc 0 (varTau2 μ σ))
    (hgt : varHighPrice1 μ σ β < p) : varF2a μ σ β p < varF2b β p := by
  have hτ₂β := varTau2_lt_beta hμ hσ2; have hβ := (hμ.trans (mu_lt_varTau2 hμ hσ)).trans hτ₂β
  rw [← sub_neg, varF2a_sub_varF2b_eq hμ hσ hσ2 ⟨hp.1.le, hp.2⟩]
  have hden : 0 < β * (β - varTau2 μ σ) + p * (varTau2 μ σ - p) := by
    linarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp.2), mul_pos hβ (sub_pos.mpr hτ₂β)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp.1 (sub_neg.mpr hgt))
    (sub_pos.mpr (hp.2.trans_lt (varHighPlus_gt_varTau2 hμ hσ hσ2)))) (mul_pos hβ hden)
private lemma varF2a_eq_varF2b_at_varHighPrice1 {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hpos : 0 ≤ varHighPrice1 μ σ β) :
    varF2a μ σ β (varHighPrice1 μ σ β) = varF2b β (varHighPrice1 μ σ β) := by
  have hsub := varF2a_sub_varF2b_eq hμ hσ hσ2 ⟨hpos, (varHighPrice1_lt_varTau2 hμ hσ hσ2).le⟩
  simp only [sub_self, mul_zero, zero_mul, zero_div] at hsub; exact sub_eq_zero.mp hsub
private lemma strictMonoOn_min_varF2_left {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictMonoOn (fun p ↦ min (varF2a μ σ β p) (varF2b β p)) (Ioc 0 (varHighPrice μ σ β)) := by
  have hβ := (hμ.trans (mu_lt_varTau2 hμ hσ)).trans (varTau2_lt_beta hμ hσ2)
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  by_cases hcase : varHighPrice1 μ σ β ≤ varHighPrice2 μ σ
  · have hph : varHighPrice μ σ β = varHighPrice2 μ σ := max_eq_right hcase
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (strictMonoOn_varF2a_left hμ hσ hσ2
        ⟨hp₁.1.le, hph ▸ hp₁.2⟩ ⟨hp₂.1.le, hph ▸ hp₂.2⟩ hlt))
      (lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_right hlt hβ))
  · have hph : varHighPrice μ σ β = varHighPrice1 μ σ β := max_eq_left (le_of_not_ge hcase)
    have hph_lt := varHighPrice1_lt_varTau2 hμ hσ hσ2
    rw [min_eq_right (varF2b_lt_varF2a_of_lt_varHighPrice1 hμ hσ hσ2
          ⟨hp₁.1, (hlt.trans_le (hph ▸ hp₂.2)).trans hph_lt⟩ (hlt.trans_le (hph ▸ hp₂.2))).le,
      min_eq_right ((hph ▸ hp₂.2).lt_or_eq.elim
        (fun h ↦ (varF2b_lt_varF2a_of_lt_varHighPrice1 hμ hσ hσ2 ⟨hp₂.1, h.trans hph_lt⟩ h).le)
        (fun h ↦ h ▸ (varF2a_eq_varF2b_at_varHighPrice1 hμ hσ hσ2 (h ▸ hp₂.1.le)).symm.le))]
    exact div_lt_div_of_pos_right hlt hβ
private lemma strictAntiOn_min_varF2_right {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictAntiOn (fun p ↦ min (varF2a μ σ β p) (varF2b β p))
      (Icc (varHighPrice μ σ β) (varTau2 μ σ)) := by
  have hph_mem := varHighPrice_mem_Ioo hμ hσ hσ2
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  have hp₁_pos := hph_mem.1.trans_le hp₁.1
  have h1le : varHighPrice1 μ σ β ≤ p₁ := le_trans (le_max_left _ _) hp₁.1
  rw [min_eq_left (varF2a_lt_varF2b_of_varHighPrice1_lt hμ hσ hσ2 ⟨hp₁_pos.trans hlt, hp₂.2⟩
        (h1le.trans_lt hlt)).le,
    min_eq_left (h1le.lt_or_eq.elim
      (fun h ↦ (varF2a_lt_varF2b_of_varHighPrice1_lt hμ hσ hσ2 ⟨hp₁_pos, hp₁.2⟩ h).le)
      (fun h ↦ h ▸ (varF2a_eq_varF2b_at_varHighPrice1 hμ hσ hσ2 (h ▸ hp₁_pos.le)).le))]
  exact strictAntiOn_varF2a_right hμ hσ hσ2
    ⟨le_trans (le_max_right _ _) hp₁.1, hp₁.2⟩ ⟨le_trans (le_max_right _ _) hp₂.1, hp₂.2⟩ hlt
private lemma varHighPrice_isUniqueMax_regime2_Ioc {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (fun p ↦ min (varF2a μ σ β p) (varF2b β p))
        (Ioc 0 (varTau2 μ σ)) (varHighPrice μ σ β) ∧
      ∀ p ∈ Ioc 0 (varTau2 μ σ), p ≠ varHighPrice μ σ β →
        min (varF2a μ σ β p) (varF2b β p) <
          min (varF2a μ σ β (varHighPrice μ σ β)) (varF2b β (varHighPrice μ σ β)) :=
  uniqueMax_of_strict fun _ hp hne ↦
    have hmem := varHighPrice_mem_Ioo hμ hσ hσ2
    hne.lt_or_gt.elim
      (fun hlt ↦ strictMonoOn_min_varF2_left hμ hσ hσ2 ⟨hp.1, hlt.le⟩ ⟨hmem.1, le_rfl⟩ hlt)
      (fun hgt ↦ strictAntiOn_min_varF2_right hμ hσ hσ2 ⟨le_rfl, hmem.2.le⟩ ⟨hgt.le, hp.2⟩ hgt)

/-- On `(0, varTau2 μ σ)`, `p ↦ min (varF2a μ σ β p) (varF2b β p)` has a unique global maximum
at `varHighPrice μ σ β`. -/
theorem varHighPrice_isUniqueMax_regime2 {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (fun p ↦ min (varF2a μ σ β p) (varF2b β p))
        (Ioo 0 (varTau2 μ σ)) (varHighPrice μ σ β) ∧
      ∀ p ∈ Ioo 0 (varTau2 μ σ), p ≠ varHighPrice μ σ β →
        min (varF2a μ σ β p) (varF2b β p) <
          min (varF2a μ σ β (varHighPrice μ σ β)) (varF2b β (varHighPrice μ σ β)) :=
  have hIoc := varHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2
  ⟨fun _ hp ↦ hIoc.1 ⟨hp.1, hp.2.le⟩, fun p hp hne ↦ hIoc.2 p ⟨hp.1, hp.2.le⟩ hne⟩

/-! ### Restriction of Global Maximizers to `{p_l^*, p_h^*}` -/

/-- On `(0, τ₁]`, `varCompRatio μ σ β` attains its unique maximum at
`min (varLowPrice μ σ) (varTau1 μ σ β)`. -/
theorem varCompRatio_max_on_low_regime {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (varCompRatio μ σ β) (Ioc 0 (varTau1 μ σ β))
        (min (varLowPrice μ σ) (varTau1 μ σ β)) ∧
      ∀ p ∈ Ioc 0 (varTau1 μ σ β), p ≠ min (varLowPrice μ σ) (varTau1 μ σ β) →
        varCompRatio μ σ β p <
          varCompRatio μ σ β (min (varLowPrice μ σ) (varTau1 μ σ β)) := by
  refine uniqueMax_of_strict fun p hp hne ↦ ?_
  have hτ1_pos := varTau1_pos hμβ hσ2
  have hm_mem : min (varLowPrice μ σ) (varTau1 μ σ β) ∈ Ioc 0 (varTau1 μ σ β) :=
    ⟨lt_min (varLowPrice_mem_Ioo hμ hσ).1 hτ1_pos, min_le_right _ _⟩
  rw [varCompRatio_eq_min_regime1 hp, varCompRatio_eq_min_regime1 hm_mem]
  by_cases hle : varLowPrice μ σ ≤ varTau1 μ σ β
  · rw [min_eq_left hle] at hne ⊢
    exact (varLowPrice_isUniqueMax_regime1 hμ hσ).2 p
      ⟨hp.1, hp.2.trans_lt (varTau1_lt_mu hμβ hσ)⟩ hne
  · have hgt := lt_of_not_ge hle; rw [min_eq_right hgt.le] at hne ⊢
    have hplt := lt_of_le_of_ne hp.2 hne
    exact strictMonoOn_min_varF1_left hμ hσ ⟨hp.1, (hplt.trans hgt).le⟩ ⟨hτ1_pos, hgt.le⟩ hplt

/-- On `[τ₁, τ₂]`, `varCompRatio μ σ β` attains its unique maximum at
`max (varTau1 μ σ β) (varHighPrice μ σ β)`. -/
theorem varCompRatio_max_on_high_regime {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (varCompRatio μ σ β) (Icc (varTau1 μ σ β) (varTau2 μ σ))
        (max (varTau1 μ σ β) (varHighPrice μ σ β)) ∧
      ∀ p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ), p ≠ max (varTau1 μ σ β) (varHighPrice μ σ β) →
        varCompRatio μ σ β p <
          varCompRatio μ σ β (max (varTau1 μ σ β) (varHighPrice μ σ β)) := by
  refine uniqueMax_of_strict fun p hp hne ↦ ?_
  have hτ1_pos := varTau1_pos hμβ hσ2
  have hτ1_lt2 := (varTau1_lt_mu hμβ hσ).trans (mu_lt_varTau2 hμ hσ)
  have hm_mem : max (varTau1 μ σ β) (varHighPrice μ σ β) ∈ Icc (varTau1 μ σ β) (varTau2 μ σ) :=
    ⟨le_max_left _ _, max_le hτ1_lt2.le (varHighPrice_mem_Ioo hμ hσ hσ2).2.le⟩
  rw [varCompRatio_eq_min_regime2 hμ hμβ hσ hσ2 hp,
    varCompRatio_eq_min_regime2 hμ hμβ hσ hσ2 hm_mem]
  by_cases hle : varTau1 μ σ β ≤ varHighPrice μ σ β
  · rw [max_eq_right hle] at hne ⊢
    exact (varHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2).2 p ⟨hτ1_pos.trans_le hp.1, hp.2⟩ hne
  · have hgt := lt_of_not_ge hle; rw [max_eq_left hgt.le] at hne ⊢
    have hplt := lt_of_le_of_ne hp.1 (Ne.symm hne)
    exact strictAntiOn_min_varF2_right hμ hσ hσ2
      ⟨hgt.le, hτ1_lt2.le⟩ ⟨(hgt.trans hplt).le, hp.2⟩ hplt

/-- The transition threshold `τ₁` cannot lie strictly between `p_h^*` and `p_l^*`. -/
theorem not_varHighPrice_lt_varTau1_lt_varLowPrice {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 < μ * (β - μ)) :
    ¬ (varHighPrice μ σ β < varTau1 μ σ β ∧ varTau1 μ σ β < varLowPrice μ σ) := by
  rintro ⟨h1, h2⟩
  have h1a := varF1b_lt_varF1a_of_lt_varLowPrice hμ hσ h2
  have h2a := varF2a_lt_varF2b_of_varHighPrice1_lt hμ hσ hσ2
    ⟨varTau1_pos hμβ hσ2, ((varTau1_lt_mu hμβ hσ).trans (mu_lt_varTau2 hμ hσ)).le⟩
    (lt_of_le_of_lt (le_max_left _ _) h1)
  rw [varF1a_varTau1_eq_varF2a hμ hμβ hσ hσ2, varF1b_varTau1_eq_varF2b hμβ hσ] at h1a; linarith

/-- Every global maximizer of `varCompRatio μ σ β` on `(0, ∞)` belongs to `{p_l^*, p_h^*}`. -/
theorem varCompRatio_isMaxOn_mem_pair {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hmax : IsMaxOn (varCompRatio μ σ β) (Ioi 0) p) :
    p = varLowPrice μ σ ∨ p = varHighPrice μ σ β := by
  have hτ1_pos := varTau1_pos hμβ hσ2
  have hRp_pos : 0 < varCompRatio μ σ β p := lt_of_lt_of_le (by
    rw [varCompRatio_eq_min_regime1 ⟨hτ1_pos, le_rfl⟩]
    have := sub_pos.mpr (varTau1_lt_mu hμβ hσ)
    exact lt_min (by rw [varF1a_def]; positivity) (by rw [varF1b_def]; positivity)) (hmax hτ1_pos)
  have hp_pos : 0 < p := lt_of_not_ge fun h ↦ lt_irrefl (0 : ℝ) <| by
    rwa [varCompRatio_def, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim] at hRp_pos
  have hp_le2 : p ≤ varTau2 μ σ := le_of_not_gt fun h ↦ lt_irrefl (0 : ℝ) <| by
    rwa [varCompRatio_eq_zero_of_gt hμ hμβ hσ h] at hRp_pos
  have hmax_hi : p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ) →
      p = max (varTau1 μ σ β) (varHighPrice μ σ β) := fun hp ↦ by
    by_contra hne
    have hge : varCompRatio μ σ β (max (varTau1 μ σ β) (varHighPrice μ σ β)) ≤
        varCompRatio μ σ β p := hmax (lt_max_of_lt_left hτ1_pos)
    linarith [(varCompRatio_max_on_high_regime hμ hμβ hσ hσ2).2 p hp hne]
  by_cases hp1 : p ≤ varTau1 μ σ β
  · have hpeq : p = min (varLowPrice μ σ) (varTau1 μ σ β) := by
      by_contra hne
      have hge : varCompRatio μ σ β (min (varLowPrice μ σ) (varTau1 μ σ β)) ≤
          varCompRatio μ σ β p := hmax (lt_min (varLowPrice_mem_Ioo hμ hσ).1 hτ1_pos)
      linarith [(varCompRatio_max_on_low_regime hμ hμβ hσ hσ2).2 p ⟨hp_pos, hp1⟩ hne]
    by_cases hpl1 : varLowPrice μ σ ≤ varTau1 μ σ β
    · exact Or.inl (by rwa [min_eq_left hpl1] at hpeq)
    · have hτ1_lt_pl := lt_of_not_ge hpl1; rw [min_eq_right hτ1_lt_pl.le] at hpeq
      have hτ1_le_ph : varTau1 μ σ β ≤ varHighPrice μ σ β := le_of_not_gt fun hlt ↦
        not_varHighPrice_lt_varTau1_lt_varLowPrice hμ hμβ hσ hσ2 ⟨hlt, hτ1_lt_pl⟩
      exact Or.inr (by rw [← max_eq_right hτ1_le_ph]; exact hmax_hi ⟨hpeq ▸ le_rfl, hp_le2⟩)
  · have hpeq := hmax_hi ⟨(lt_of_not_ge hp1).le, hp_le2⟩
    have hτ1_lt_ph : varTau1 μ σ β < varHighPrice μ σ β := lt_of_not_ge fun hle ↦ by
      rw [max_eq_left hle] at hpeq; linarith
    exact Or.inr (by rwa [max_eq_right hτ1_lt_ph.le] at hpeq)

/-! ### Regime Optima, Unique Threshold `σ^*`, and Global Optimality -/

/-- Unconstrained low-regime maximum value `M₁(σ) = f_{1a}(p_l^*)`. -/
noncomputable def varRegime1Max (μ σ : ℝ) : ℝ := varF1a μ σ (varLowPrice μ σ)
lemma varRegime1Max_def (μ σ : ℝ) : varRegime1Max μ σ = varF1a μ σ (varLowPrice μ σ) := by rfl

/-- Unconstrained high-regime maximum value `M₂(σ) = min (f_{2a}(p_h^*)) (f_{2b}(p_h^*))`. -/
noncomputable def varRegime2Max (μ σ β : ℝ) : ℝ :=
  min (varF2a μ σ β (varHighPrice μ σ β)) (varF2b β (varHighPrice μ σ β))
lemma varRegime2Max_def (μ σ β : ℝ) :
    varRegime2Max μ σ β =
      min (varF2a μ σ β (varHighPrice μ σ β)) (varF2b β (varHighPrice μ σ β)) := by rfl

private lemma sq_lt_of_mem_Ioo_sqrt {μ σ β : ℝ}
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) : σ ^ 2 < μ * (β - μ) := by
  have hprod : 0 < μ * (β - μ) := lt_of_not_ge fun h ↦ by
    linarith [Real.sqrt_eq_zero_of_nonpos h, hσ.1, hσ.2]
  have hsq : σ ^ 2 < (Real.sqrt (μ * (β - μ))) ^ 2 := by nlinarith [hσ.1, hσ.2]
  rwa [Real.sq_sqrt hprod.le] at hsq

/-- Closed form `varRegime1Max μ σ = t ^ 2 / (t ^ 2 + 1)` where `t = varLowParam μ σ`. -/
theorem varRegime1Max_eq_param {μ σ : ℝ} (hσ : 0 < σ) :
    varRegime1Max μ σ = (varLowParam μ σ) ^ 2 / ((varLowParam μ σ) ^ 2 + 1) := by
  rw [varRegime1Max_def, varF1a_def, varLowPrice_def,
    show μ - (μ - σ * varLowParam μ σ) = σ * varLowParam μ σ by ring]
  field_simp [show (σ * varLowParam μ σ) ^ 2 + σ ^ 2 ≠ 0 by positivity,
    show (varLowParam μ σ) ^ 2 + 1 ≠ 0 by positivity]

private lemma strictAntiOn_varLowParam {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (varLowParam μ) (Ioi 0) := fun σ₁ hσ₁ _ _ hlt ↦ lt_of_not_ge fun h ↦ by
  have hcub := strictMono_cubic2.monotone h
  rw [varLowParam_cubic, varLowParam_cubic] at hcub; linarith [div_lt_div_of_pos_left hμ hσ₁ hlt]

/-- `varRegime1Max μ` is strictly decreasing on `(0, √(μ(β - μ)))`. -/
theorem strictAntiOn_varRegime1Max {μ β : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (varRegime1Max μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) := fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
  rw [varRegime1Max_eq_param hσ₁.1, varRegime1Max_eq_param hσ₂.1,
    add_comm ((varLowParam μ σ₂) ^ 2), add_comm ((varLowParam μ σ₁) ^ 2)]
  exact div_add_self_lt zero_lt_one (sq_nonneg _)
    (by nlinarith [varLowParam_pos hμ hσ₂.1, strictAntiOn_varLowParam hμ hσ₁.1 hσ₂.1 hlt])

private lemma varF2a_strictMono_sigma {μ σ₁ σ₂ β p : ℝ} (hμ : 0 < μ) (hσ₁ : 0 < σ₁)
    (hσlt : σ₁ < σ₂) (hσ₂2 : σ₂ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioo 0 (varTau2 μ σ₁)) :
    varF2a μ σ₁ β p < varF2a μ σ₂ β p := by
  have hτ_lt := varTau2_lt_varTau2 hμ hσ₁ hσlt; have hτ₂β := varTau2_lt_beta hμ hσ₂2
  have hβ := (hμ.trans (mu_lt_varTau2 hμ (hσ₁.trans hσlt))).trans hτ₂β
  rw [varF2a_eq_tau2 hμ.ne', varF2a_eq_tau2 hμ.ne']
  have hN1 := mul_pos hp.1 (sub_pos.mpr hp.2); have hc2 := mul_pos hβ (sub_pos.mpr hτ₂β)
  have hNlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hτ_lt p) hp.1
  have hclt := mul_lt_mul_of_pos_left (sub_lt_sub_left hτ_lt β) hβ
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma strictMonoOn_varHighPrice {μ β : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun σ ↦ varHighPrice μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
    dsimp only
    have hσ₁2 := sq_lt_of_mem_Ioo_sqrt hσ₁; have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂
    have hτ_lt := varTau2_lt_varTau2 hμ hσ₁.1 hlt
    by_cases hcase : varHighPrice1 μ σ₁ β ≤ varHighPrice2 μ σ₁
    · rw [varHighPrice_def, max_eq_right hcase]
      exact (by rw [varHighPrice2_def, varHighPrice2_def]; linarith :
        varHighPrice2 μ σ₁ < varHighPrice2 μ σ₂).trans_le (le_max_right _ _)
    · have hph1 : varHighPrice μ σ₁ β = varHighPrice1 μ σ₁ β := max_eq_left (le_of_not_ge hcase)
      have hp₁_mem := varHighPrice_mem_Ioo hμ hσ₁.1 hσ₁2
      have hlt_f2a := varF2a_strictMono_sigma hμ hσ₁.1 hlt hσ₂2 hp₁_mem
      have heq_f2 : varF2a μ σ₁ β (varHighPrice μ σ₁ β) = varF2b β (varHighPrice μ σ₁ β) := by
        rw [hph1]; exact varF2a_eq_varF2b_at_varHighPrice1 hμ hσ₁.1 hσ₁2 (hph1 ▸ hp₁_mem.1.le)
      refine (lt_of_not_ge fun hge ↦ ?_).trans_le (le_max_left _ _)
      rcases lt_or_eq_of_le hge with hgt | heq
      · linarith [varF2a_lt_varF2b_of_varHighPrice1_lt hμ hσ₂.1 hσ₂2
          ⟨hp₁_mem.1, (hp₁_mem.2.trans hτ_lt).le⟩ hgt]
      · have h2 := varF2a_eq_varF2b_at_varHighPrice1 hμ hσ₂.1 hσ₂2 (heq ▸ hp₁_mem.1.le)
        rw [heq] at h2; linarith

/-- `varRegime2Max μ · β` is strictly increasing on `(0, √(μ(β - μ)))`. -/
theorem strictMonoOn_varRegime2Max {μ β : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun σ ↦ varRegime2Max μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
    dsimp only
    have hσ₁2 := sq_lt_of_mem_Ioo_sqrt hσ₁; have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂
    have hp₁_mem := varHighPrice_mem_Ioo hμ hσ₁.1 hσ₁2
    exact lt_of_le_of_lt
      (min_le_min (varF2a_strictMono_sigma hμ hσ₁.1 hlt hσ₂2 hp₁_mem).le le_rfl)
      ((varHighPrice_isUniqueMax_regime2 hμ hσ₂.1 hσ₂2).2 _
        ⟨hp₁_mem.1, hp₁_mem.2.trans (varTau2_lt_varTau2 hμ hσ₁.1 hlt)⟩
        (strictMonoOn_varHighPrice hμ hσ₁ hσ₂ hlt).ne)

private lemma strictMonoOn_regimeGap {μ β : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun σ ↦ varRegime2Max μ σ β - varRegime1Max μ σ)
      (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  strictMonoOn_sub_anti (strictMonoOn_varRegime2Max hμ) (strictAntiOn_varRegime1Max hμ)
private lemma continuousOn_varLowParam {μ : ℝ} : ContinuousOn (varLowParam μ) (Ioi 0) :=
  have hq : ContinuousOn (fun σ : ℝ ↦ μ / (2 * σ)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun _ hσ ↦
      (mul_pos (by norm_num) hσ).ne'
  have hrad := Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const (c := (8 / 27 : ℝ))).add (hq.pow 2))
  (continuous_realCbrt.comp_continuousOn (hq.add hrad)).add
    (continuous_realCbrt.comp_continuousOn (hq.sub hrad))

/-- `varRegime1Max μ` is continuous on `(0, √(μ(β - μ)))`. -/
theorem continuousOn_varRegime1Max {μ β : ℝ} :
    ContinuousOn (varRegime1Max μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  have ht : ContinuousOn (varLowParam μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
    continuousOn_varLowParam.mono fun _ h ↦ h.1
  have hden : ContinuousOn (fun σ ↦ (varLowParam μ σ) ^ 2 + 1)
      (Ioo 0 (Real.sqrt (μ * (β - μ)))) := (ht.pow 2).add continuousOn_const
  ((ht.pow 2).div hden fun _ _ ↦ by positivity).congr fun _ hσ ↦ varRegime1Max_eq_param hσ.1

private lemma continuous_varTau2 {μ : ℝ} : Continuous (fun σ : ℝ ↦ varTau2 μ σ) :=
  continuous_const.add ((continuous_pow 2).div_const μ)
private lemma continuous_varHighPrice {μ β : ℝ} : Continuous (fun σ : ℝ ↦ varHighPrice μ σ β) :=
  (continuous_const.mul ((continuous_const.add continuous_varTau2).sub
    (Real.continuous_sqrt.comp
      (((continuous_const.sub continuous_varTau2).pow 2).sub continuous_const)))).max
    (continuous_varTau2.div_const 2)

/-- `varRegime2Max μ · β` is continuous on `(0, √(μ(β - μ)))`. -/
theorem continuousOn_varRegime2Max {μ β : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun σ ↦ varRegime2Max μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) := by
  set S := Ioo 0 (Real.sqrt (μ * (β - μ)))
  have hp : ContinuousOn (fun σ : ℝ ↦ varHighPrice μ σ β) S := continuous_varHighPrice.continuousOn
  have hτ₂ : ContinuousOn (fun σ : ℝ ↦ varTau2 μ σ) S := continuous_varTau2.continuousOn
  have hnum : ContinuousOn (fun σ ↦ varHighPrice μ σ β * (varTau2 μ σ - varHighPrice μ σ β)) S :=
    hp.mul (hτ₂.sub hp)
  have hden : ContinuousOn (fun σ ↦ β * (β - varTau2 μ σ) +
      varHighPrice μ σ β * (varTau2 μ σ - varHighPrice μ σ β)) S :=
    (continuousOn_const.mul (continuousOn_const.sub hτ₂)).add hnum
  refine ((hnum.div hden fun σ hσ ↦ ?_).congr fun _ _ ↦ varF2a_eq_tau2 hμ.ne').inf (hp.div_const β)
  have hσ2 := sq_lt_of_mem_Ioo_sqrt hσ; have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := (hμ.trans (mu_lt_varTau2 hμ hσ.1)).trans hτ₂β
  have hp_mem := varHighPrice_mem_Ioo hμ hσ.1 hσ2
  linarith [mul_pos hβ (sub_pos.mpr hτ₂β), mul_pos hp_mem.1 (sub_pos.mpr hp_mem.2)]

/-- For sufficiently small `σ ∈ (0, √(μ(β - μ)))`, `varRegime2Max μ σ β < varRegime1Max μ σ`. -/
theorem exists_varRegime2Max_lt_varRegime1Max {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))), varRegime2Max μ σ β < varRegime1Max μ σ := by
  have hβ := hμ.trans hμβ; have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ)); have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  set T := 1 + (μ + β) / (β - μ)
  have hT_gt : 1 < T := by dsimp [T]; linarith [div_pos (add_pos hμ hβ) hbm]
  set σ := min (σmax / 2) (μ / (T ^ 3 + 2 * T))
  have hσ_pos : 0 < σ := lt_min (half_pos hσmax) (div_pos hμ (by positivity))
  have hσ_lt : σ < σmax := (min_le_left _ _).trans_lt (half_lt_self hσmax)
  have hσ2_half : σ ^ 2 ≤ μ * (β - μ) / 2 := by
    nlinarith [min_le_left (σmax / 2) (μ / (T ^ 3 + 2 * T)),
      Real.sq_sqrt (mul_pos hμ hbm).le, mul_pos hμ hbm]
  have hσ2 : σ ^ 2 < μ * (β - μ) := hσ2_half.trans_lt (by linarith [mul_pos hμ hbm])
  have hM2_lt : varRegime2Max μ σ β < (μ + β) / (2 * β) := by
    calc varRegime2Max μ σ β ≤ varHighPrice μ σ β / β := min_le_right _ _
      _ < varTau2 μ σ / β := div_lt_div_of_pos_right (varHighPrice_mem_Ioo hμ hσ_pos hσ2).2 hβ
      _ ≤ (μ + β) / (2 * β) := by
        rw [varTau2_def, div_le_div_iff₀ hβ (by positivity)]
        nlinarith [(div_le_iff₀ hμ).mpr (by linarith : σ ^ 2 ≤ (β - μ) / 2 * μ)]
  have ht_ge : T ≤ varLowParam μ σ := le_of_not_gt fun hlt ↦ not_lt.mpr (by
    dsimp only; rw [varLowParam_cubic, le_div_iff₀ hσ_pos]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (σmax / 2) (μ / (T ^ 3 + 2 * T)))
      (by positivity : 0 ≤ T ^ 3 + 2 * T)
    rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith) (strictMono_cubic2 hlt)
  have hM1_ge : (μ + β) / (2 * β) ≤ varRegime1Max μ σ := by
    rw [varRegime1Max_eq_param hσ_pos, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT2 : (μ + β) / (β - μ) ≤ (varLowParam μ σ) ^ 2 := by
      have : (μ + β) / (β - μ) ≤ T := by dsimp [T]; linarith
      nlinarith
    nlinarith [(div_le_iff₀ hbm).mp hT2]
  exact ⟨σ, ⟨hσ_pos, hσ_lt⟩, hM2_lt.trans_le hM1_ge⟩

/-- For `σ ∈ (0, √(μ(β - μ)))` close to the upper bound,
`varRegime1Max μ σ < varRegime2Max μ σ β`. -/
theorem exists_varRegime1Max_lt_varRegime2Max {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))), varRegime1Max μ σ < varRegime2Max μ σ β := by
  have hβ := hμ.trans hμβ; have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ)); have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  set σmid := σmax / 2; have hσmid_pos := half_pos hσmax; set m := varRegime1Max μ σmid
  have hm_pos : 0 < m := by
    rw [show m = _ from varRegime1Max_eq_param hσmid_pos]
    have := varLowParam_pos hμ hσmid_pos; positivity
  have hm_lt1 : m < 1 := by
    rw [show m = _ from varRegime1Max_eq_param hσmid_pos, div_lt_one (by positivity)]; linarith
  have h1m := sub_pos.mpr hm_lt1
  set ε := min ((β - μ) / 2) ((1 - m) ^ 2 * β / 16)
  have hε_pos : 0 < ε := lt_min (half_pos hbm) (by positivity)
  have hε_le1 : ε ≤ (β - μ) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - m) ^ 2 * β / 16 := min_le_right _ _
  set σ := Real.sqrt (μ * (β - μ - ε))
  have hσ_sq : σ ^ 2 = μ * (β - μ - ε) := Real.sq_sqrt (mul_pos hμ (by linarith)).le
  have hσ_pos := Real.sqrt_pos.mpr (mul_pos hμ (by linarith : 0 < β - μ - ε))
  have hσ2 : σ ^ 2 < μ * (β - μ) := by rw [hσ_sq]; nlinarith
  have hσ_mem : σ ∈ Ioo 0 σmax := ⟨hσ_pos, Real.lt_sqrt_of_sq_lt hσ2⟩
  have hσmid_lt : σmid < σ := by
    have hsq := Real.sq_sqrt (mul_pos hμ hbm).le
    have : σmid ^ 2 < σ ^ 2 := by rw [hσ_sq]; dsimp [σmid]; nlinarith
    nlinarith
  have hτ₂ : varTau2 μ σ = β - ε := by rw [varTau2_def, hσ_sq]; field_simp [hμ.ne']; ring
  set p₀ := ((1 + m) / 2) * β; have hp₀_pos : 0 < p₀ := by dsimp [p₀]; nlinarith
  have hε_lt : ε < (1 - m) * β / 4 := by nlinarith
  have hp₀_lt : p₀ < varTau2 μ σ := by rw [hτ₂]; dsimp [p₀]; nlinarith
  have hf2a_gt : m < varF2a μ σ β p₀ := by
    rw [varF2a_eq_tau2 hμ.ne', hτ₂]
    have hN_ge : (1 - m) * β ^ 2 / 8 < p₀ * (β - ε - p₀) := by
      linarith [mul_lt_mul (show β / 2 < p₀ by dsimp [p₀]; nlinarith)
        (show (1 - m) * β / 4 ≤ β - ε - p₀ by dsimp [p₀]; linarith) (by positivity) hp₀_pos.le]
    have hβε : m * (β * ε) < (1 - m) ^ 2 * β ^ 2 / 16 := by nlinarith [mul_pos hβ hε_pos]
    rw [show β * (β - (β - ε)) = β * ε by ring,
      lt_div_iff₀ (by linarith [mul_pos hβ hε_pos, show 0 < (1 - m) * β ^ 2 / 8 by positivity])]
    nlinarith [mul_lt_mul_of_pos_left hN_ge h1m]
  have hf2b_gt : m < varF2b β p₀ := by
    rw [varF2b_def]; dsimp [p₀]; rw [mul_div_cancel_right₀ _ hβ.ne']; linarith
  exact ⟨σ, hσ_mem, (strictAntiOn_varRegime1Max hμ ⟨hσmid_pos, half_lt_self hσmax⟩ hσ_mem
    hσmid_lt).trans ((lt_min hf2a_gt hf2b_gt).trans_le
      ((varHighPrice_isUniqueMax_regime2 hμ hσ_pos hσ2).1 ⟨hp₀_pos, hp₀_lt⟩))⟩

/-- Unique dispersion threshold `σ^* ∈ (0, √(μ(β - μ)))` solving `M₁(σ^*) = M₂(σ^*)`. -/
noncomputable def varThreshold (μ β : ℝ) : ℝ :=
  Classical.epsilon (fun σ ↦
    σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ varRegime1Max μ σ = varRegime2Max μ σ β)
lemma varThreshold_def (μ β : ℝ) :
    varThreshold μ β =
      Classical.epsilon (fun σ ↦
        σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ varRegime1Max μ σ = varRegime2Max μ σ β) := by rfl
private lemma exists_varThreshold {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ σ, σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ varRegime1Max μ σ = varRegime2Max μ σ β := by
  obtain ⟨σ₁, hσ₁, hlt₁⟩ := exists_varRegime2Max_lt_varRegime1Max hμ hμβ
  obtain ⟨σ₂, hσ₂, hlt₂⟩ := exists_varRegime1Max_lt_varRegime2Max hμ hμβ
  have hσ₁₂ : σ₁ < σ₂ := lt_of_not_ge fun hge ↦ by
    linarith [(strictMonoOn_regimeGap (β := β) hμ).monotoneOn hσ₂ hσ₁ hge]
  have hsub : Icc σ₁ σ₂ ⊆ Ioo 0 (Real.sqrt (μ * (β - μ))) := fun _ h ↦
    ⟨hσ₁.1.trans_le h.1, h.2.trans_lt hσ₂.2⟩
  have hg_cont : ContinuousOn (fun σ ↦ varRegime2Max μ σ β - varRegime1Max μ σ) (Icc σ₁ σ₂) :=
    ((continuousOn_varRegime2Max (β := β) hμ).sub continuousOn_varRegime1Max).mono hsub
  obtain ⟨σ, hσ_Icc, hσ_eq⟩ := intermediate_value_Icc hσ₁₂.le hg_cont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  exact ⟨σ, hsub hσ_Icc, (sub_eq_zero.mp hσ_eq).symm⟩

/-- `varThreshold μ β` belongs to the open interval `(0, √(μ(β - μ)))`. -/
theorem varThreshold_mem_Ioo {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    varThreshold μ β ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
  (Classical.epsilon_spec (exists_varThreshold hμ hμβ)).1

/-- At `σ = varThreshold μ β`, the two unconstrained regime maxima are equal. -/
theorem varThreshold_eq {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    varRegime1Max μ (varThreshold μ β) = varRegime2Max μ (varThreshold μ β) β :=
  (Classical.epsilon_spec (exists_varThreshold hμ hμβ)).2

/-- `varThreshold μ β` is the unique point in `(0, √(μ(β - μ)))` where `M₁(σ) = M₂(σ)`. -/
theorem varThreshold_unique {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))))
    (heq : varRegime1Max μ σ = varRegime2Max μ σ β) : σ = varThreshold μ β :=
  (strictMonoOn_regimeGap (β := β) hμ).injOn hσ (varThreshold_mem_Ioo hμ hμβ)
    (by rw [heq, varThreshold_eq hμ hμβ, sub_self, sub_self])

private lemma varRegime2Max_lt_of_lt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) (hlt : σ < varThreshold μ β) :
    varRegime2Max μ σ β < varRegime1Max μ σ := by
  have h := strictMonoOn_regimeGap (β := β) hμ hσ (varThreshold_mem_Ioo hμ hμβ) hlt
  dsimp only at h; rw [varThreshold_eq hμ hμβ] at h; linarith
private lemma varRegime1Max_lt_of_gt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) (hgt : varThreshold μ β < σ) :
    varRegime1Max μ σ < varRegime2Max μ σ β := by
  have h := strictMonoOn_regimeGap (β := β) hμ (varThreshold_mem_Ioo hμ hμβ) hσ hgt
  dsimp only at h; rw [varThreshold_eq hμ hμβ] at h; linarith

/-- For every `0 < σ ≤ varThreshold μ β`, `varLowPrice μ σ ≤ varTau1 μ σ β`. -/
theorem varLowPrice_le_varTau1_of_le_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ varThreshold μ β) : varLowPrice μ σ ≤ varTau1 μ σ β := by
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ)); have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  have hσmax_sq : σmax ^ 2 = μ * (β - μ) := Real.sq_sqrt (mul_pos hμ hbm).le
  let g₁ : ℝ → ℝ := fun s ↦ s / (β - μ) - varLowParam μ s
  have hg₁_mono : StrictMonoOn g₁ (Ioi 0) := strictMonoOn_sub_anti
    (fun _ _ _ _ h ↦ div_lt_div_of_pos_right h hbm) (strictAntiOn_varLowParam hμ)
  have hg₁_cont : ContinuousOn g₁ (Ioi 0) :=
    (continuousOn_id.div_const (β - μ)).sub continuousOn_varLowParam
  set σa := min (σmax / 2) (min (β - μ) (μ / 4))
  have hσa_pos : 0 < σa := lt_min (half_pos hσmax) (lt_min hbm (by positivity))
  have hσa_lt : σa < σmax := (min_le_left _ _).trans_lt (half_lt_self hσmax)
  have hg₁_a : g₁ σa < 0 := sub_neg.mpr <| lt_of_not_ge fun h ↦ by
    have hq_le1 : σa / (β - μ) ≤ 1 :=
      (div_le_one hbm).mpr ((min_le_right _ _).trans (min_le_left _ _))
    have hcub := strictMono_cubic2.monotone h; rw [varLowParam_cubic] at hcub
    have h1 : (σa / (β - μ)) ^ 3 + 2 * (σa / (β - μ)) ≤ 3 := by
      linarith [pow_le_one₀ (n := 3) (div_nonneg hσa_pos.le hbm.le) hq_le1]
    have h2 : 3 < μ / σa := (lt_div_iff₀ hσa_pos).mpr
      (by linarith [(min_le_right (σmax / 2) _).trans (min_le_right (β - μ) (μ / 4))])
    linarith
  have hg₁_max : 0 < g₁ σmax := sub_pos.mpr <| by
    have hpl_pos := (varLowPrice_mem_Ioo hμ hσmax).1; rw [varLowPrice_def] at hpl_pos
    have hdiv : σmax * (σmax / (β - μ)) = μ := by field_simp [hbm.ne']; nlinarith [hσmax_sq]
    exact lt_of_mul_lt_mul_left (by linarith :
      σmax * varLowParam μ σmax < σmax * (σmax / (β - μ))) hσmax.le
  obtain ⟨σ₁, hσ₁_Icc, hσ₁_eq⟩ := intermediate_value_Icc hσa_lt.le
    (hg₁_cont.mono fun _ hs ↦ hσa_pos.trans_le hs.1) ⟨hg₁_a.le, hg₁_max.le⟩
  have hσ₁_pos := hσa_pos.trans_le hσ₁_Icc.1
  have hσ₁_mem : σ₁ ∈ Ioo 0 σmax :=
    ⟨hσ₁_pos, lt_of_le_of_ne hσ₁_Icc.2 fun h ↦ by linarith [h ▸ hσ₁_eq]⟩
  have hσ₁2 := sq_lt_of_mem_Ioo_sqrt hσ₁_mem
  have hpl_eq_τ1 : varLowPrice μ σ₁ = varTau1 μ σ₁ β := by
    rw [varLowPrice_def, varTau1_def, (sub_eq_zero.mp hσ₁_eq).symm]; ring
  have hM1_le_M2 : varRegime1Max μ σ₁ ≤ varRegime2Max μ σ₁ β := by
    rw [varRegime1Max_def, ← min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ₁_pos).le,
      hpl_eq_τ1, varF1a_varTau1_eq_varF2a hμ hμβ hσ₁_pos hσ₁2,
      varF1b_varTau1_eq_varF2b hμβ hσ₁_pos]
    exact (varHighPrice_isUniqueMax_regime2 hμ hσ₁_pos hσ₁2).1
      ⟨varTau1_pos hμβ hσ₁2, (varTau1_lt_mu hμβ hσ₁_pos).trans (mu_lt_varTau2 hμ hσ₁_pos)⟩
  have hth_le : varThreshold μ β ≤ σ₁ := le_of_not_gt fun hlt ↦ by
    linarith [varRegime2Max_lt_of_lt_threshold hμ hμβ hσ₁_mem hlt]
  have hg₁_le : g₁ σ ≤ 0 := hσ₁_eq ▸ hg₁_mono.monotoneOn hσ hσ₁_pos (hle.trans hth_le)
  rw [varLowPrice_def, varTau1_def]
  linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp hg₁_le) hσ.le,
    show σ * (σ / (β - μ)) = σ ^ 2 / (β - μ) by ring]

/-- For every `varThreshold μ β ≤ σ < √(μ(β - μ))`, `varTau1 μ σ β ≤ varHighPrice μ σ β`. -/
theorem varTau1_le_varHighPrice_of_ge_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : varThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    varTau1 μ σ β ≤ varHighPrice μ σ β := by
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ)); have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  have hσmax_sq : σmax ^ 2 = μ * (β - μ) := Real.sq_sqrt (mul_pos hμ hbm).le
  let g₂ : ℝ → ℝ := fun s ↦ varHighPrice μ s β - varTau1 μ s β
  have hg₂_cont : Continuous g₂ :=
    continuous_varHighPrice.sub (continuous_const.sub ((continuous_pow 2).div_const (β - μ)))
  have hg₂_0 : g₂ 0 < 0 := sub_neg.mpr <| by
    have hτ2 : varTau2 μ 0 = μ := by rw [varTau2_def]; simp
    have hτ1 : varTau1 μ 0 β = μ := by rw [varTau1_def]; simp
    rw [varHighPrice_def, hτ1]
    exact max_lt (by rw [varHighPrice1_def, hτ2]; exact varHighPrice1_lt_of_lt hμ hμβ)
      (by rw [varHighPrice2_def, hτ2]; linarith)
  have hg₂_max : 0 < g₂ σmax := sub_pos.mpr <| by
    have hτ1 : varTau1 μ σmax β = 0 := by
      rw [varTau1_def, hσmax_sq, mul_div_cancel_right₀ _ hbm.ne', sub_self]
    have hτ2 : varTau2 μ σmax = β := by
      rw [varTau2_def, hσmax_sq, mul_div_cancel_left₀ _ hμ.ne']; ring
    have hle : β / 2 ≤ varHighPrice μ σmax β :=
      (show varHighPrice2 μ σmax = β / 2 by rw [varHighPrice2_def, hτ2]) ▸ le_max_right _ _
    linarith [hμ.trans hμβ]
  obtain ⟨σ₂, hσ₂_Icc, hσ₂_eq⟩ := intermediate_value_Icc hσmax.le hg₂_cont.continuousOn
    ⟨hg₂_0.le, hg₂_max.le⟩
  have hσ₂_pos : 0 < σ₂ := lt_of_le_of_ne hσ₂_Icc.1 fun h ↦ by linarith [h ▸ hg₂_0]
  have hσ₂_mem : σ₂ ∈ Ioo 0 σmax :=
    ⟨hσ₂_pos, lt_of_le_of_ne hσ₂_Icc.2 fun h ↦ by linarith [h ▸ hσ₂_eq]⟩
  have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂_mem
  have hM2_le_M1 : varRegime2Max μ σ₂ β ≤ varRegime1Max μ σ₂ := by
    rw [varRegime2Max_def, sub_eq_zero.mp hσ₂_eq,
      ← varF1a_varTau1_eq_varF2a hμ hμβ hσ₂_pos hσ₂2, ← varF1b_varTau1_eq_varF2b hμβ hσ₂_pos,
      varRegime1Max_def, ← min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ₂_pos).le]
    exact (varLowPrice_isUniqueMax_regime1 hμ hσ₂_pos).1
      ⟨varTau1_pos hμβ hσ₂2, varTau1_lt_mu hμβ hσ₂_pos⟩
  have hσ₂_le_th : σ₂ ≤ varThreshold μ β := le_of_not_gt fun hlt ↦ by
    linarith [varRegime1Max_lt_of_gt_threshold hμ hμβ hσ₂_mem hlt]
  have hτ1_anti : StrictAntiOn (fun s ↦ varTau1 μ s β) (Ioo 0 σmax) := fun s₁ hs₁ s₂ _ hs ↦ by
    dsimp only; rw [varTau1_def, varTau1_def]
    linarith [div_lt_div_of_pos_right (show s₁ ^ 2 < s₂ ^ 2 by nlinarith [hs₁.1]) hbm]
  exact sub_nonneg.mp (hσ₂_eq ▸ (strictMonoOn_sub_anti (strictMonoOn_varHighPrice hμ)
    hτ1_anti).monotoneOn hσ₂_mem ⟨(varThreshold_mem_Ioo hμ hμβ).1.trans_le hge, hlt⟩
    (hσ₂_le_th.trans hge))

private lemma varCompRatio_varLowPrice_eq {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ varThreshold μ β) :
    varCompRatio μ σ β (varLowPrice μ σ) = varRegime1Max μ σ := by
  rw [varCompRatio_eq_min_regime1
        ⟨(varLowPrice_mem_Ioo hμ hσ).1, varLowPrice_le_varTau1_of_le_threshold hμ hμβ hσ hle⟩,
    min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ).le]; rfl
private lemma varCompRatio_varHighPrice_eq {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : varThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    varCompRatio μ σ β (varHighPrice μ σ β) = varRegime2Max μ σ β := by
  have hσ_pos := (varThreshold_mem_Ioo hμ hμβ).1.trans_le hge
  have hσ2 := sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩
  exact varCompRatio_eq_min_regime2 hμ hμβ hσ_pos hσ2
    ⟨varTau1_le_varHighPrice_of_ge_threshold hμ hμβ hge hlt,
      (varHighPrice_mem_Ioo hμ hσ_pos hσ2).2.le⟩

/-- At `σ^* = varThreshold μ β`, `p_l^*` and `p_h^*` achieve the exact same ratio. -/
theorem varCompRatio_eq_at_varThreshold {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    varCompRatio μ (varThreshold μ β) β (varLowPrice μ (varThreshold μ β)) =
      varCompRatio μ (varThreshold μ β) β (varHighPrice μ (varThreshold μ β) β) := by
  have hth := varThreshold_mem_Ioo hμ hμβ
  rw [varCompRatio_varLowPrice_eq hμ hμβ hth.1 le_rfl,
    varCompRatio_varHighPrice_eq hμ hμβ le_rfl hth.2, varThreshold_eq hμ hμβ]

private lemma varCompRatio_le_max_regimes {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioi 0) :
    varCompRatio μ σ β p ≤ max (varRegime1Max μ σ) (varRegime2Max μ σ β) := by
  by_cases hp1 : p ≤ varTau1 μ σ β
  · rw [varCompRatio_eq_min_regime1 ⟨hp, hp1⟩]
    have h1 := (varLowPrice_isUniqueMax_regime1 hμ hσ).1 ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ)⟩
    dsimp only [mem_ofPred_eq] at h1
    rw [min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ).le] at h1
    exact h1.trans (le_max_left _ _)
  · by_cases hp2 : p ≤ varTau2 μ σ
    · rw [varCompRatio_eq_min_regime2 hμ hμβ hσ hσ2 ⟨le_of_not_ge hp1, hp2⟩]
      exact ((varHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2).1 ⟨hp, hp2⟩).trans (le_max_right _ _)
    · rw [varCompRatio_eq_zero_of_gt hμ hμβ hσ (lt_of_not_ge hp2)]
      exact (by rw [varRegime1Max_eq_param hσ]; positivity : 0 ≤ varRegime1Max μ σ).trans
        (le_max_left _ _)

/-- For `0 < σ ≤ varThreshold μ β`, `varLowPrice μ σ` globally maximizes `varCompRatio μ σ β`
on `(0, ∞)`. -/
theorem varLowPrice_isMaxOn_of_le_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ varThreshold μ β) :
    IsMaxOn (varCompRatio μ σ β) (Ioi 0) (varLowPrice μ σ) := fun p hp ↦ by
  have hσ_mem : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
    ⟨hσ, hle.trans_lt (varThreshold_mem_Ioo hμ hμβ).2⟩
  have hM2_le : varRegime2Max μ σ β ≤ varRegime1Max μ σ := hle.lt_or_eq.elim
    (fun h ↦ (varRegime2Max_lt_of_lt_threshold hμ hμβ hσ_mem h).le)
    (fun h ↦ h ▸ (varThreshold_eq hμ hμβ).symm.le)
  exact (varCompRatio_le_max_regimes hμ hμβ hσ (sq_lt_of_mem_Ioo_sqrt hσ_mem) hp).trans_eq
    (by rw [max_eq_left hM2_le, varCompRatio_varLowPrice_eq hμ hμβ hσ hle])

/-- For `0 < σ < varThreshold μ β`, `varLowPrice μ σ` is the strict unique global maximizer of
`varCompRatio μ σ β` on `(0, ∞)`. -/
theorem varLowPrice_isUniqueMax_of_lt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hlt : σ < varThreshold μ β) :
    ∀ p ∈ Ioi 0, p ≠ varLowPrice μ σ →
      varCompRatio μ σ β p < varCompRatio μ σ β (varLowPrice μ σ) := fun p hp hne ↦ by
  have hσ_mem : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
    ⟨hσ, hlt.trans (varThreshold_mem_Ioo hμ hμβ).2⟩
  have hσ2 := sq_lt_of_mem_Ioo_sqrt hσ_mem
  rw [varCompRatio_varLowPrice_eq hμ hμβ hσ hlt.le]
  by_cases hp1 : p ≤ varTau1 μ σ β
  · rw [varCompRatio_eq_min_regime1 ⟨hp, hp1⟩, varRegime1Max_def,
      ← min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ).le]
    exact (varLowPrice_isUniqueMax_regime1 hμ hσ).2 p ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ)⟩ hne
  · by_cases hp2 : p ≤ varTau2 μ σ
    · rw [varCompRatio_eq_min_regime2 hμ hμβ hσ hσ2 ⟨le_of_not_ge hp1, hp2⟩]
      exact ((varHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2).1 ⟨hp, hp2⟩).trans_lt
        (varRegime2Max_lt_of_lt_threshold hμ hμβ hσ_mem hlt)
    · rw [varCompRatio_eq_zero_of_gt hμ hμβ hσ (lt_of_not_ge hp2), varRegime1Max_eq_param hσ]
      have := varLowParam_pos hμ hσ; positivity

/-- For `varThreshold μ β ≤ σ < √(μ(β - μ))`, `varHighPrice μ σ β` globally maximizes
`varCompRatio μ σ β` on `(0, ∞)`. -/
theorem varHighPrice_isMaxOn_of_ge_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : varThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    IsMaxOn (varCompRatio μ σ β) (Ioi 0) (varHighPrice μ σ β) := fun p hp ↦ by
  have hσ_pos := (varThreshold_mem_Ioo hμ hμβ).1.trans_le hge
  have hM1_le : varRegime1Max μ σ ≤ varRegime2Max μ σ β := hge.lt_or_eq.elim
    (fun h ↦ (varRegime1Max_lt_of_gt_threshold hμ hμβ ⟨hσ_pos, hlt⟩ h).le)
    (fun h ↦ h ▸ (varThreshold_eq hμ hμβ).le)
  exact (varCompRatio_le_max_regimes hμ hμβ hσ_pos (sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩)
    hp).trans_eq (by rw [max_eq_right hM1_le, varCompRatio_varHighPrice_eq hμ hμβ hge hlt])

/-- For `varThreshold μ β < σ < √(μ(β - μ))`, `varHighPrice μ σ β` is the strict unique global
maximizer of `varCompRatio μ σ β` on `(0, ∞)`. -/
theorem varHighPrice_isUniqueMax_of_gt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hgt : varThreshold μ β < σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    ∀ p ∈ Ioi 0, p ≠ varHighPrice μ σ β →
      varCompRatio μ σ β p < varCompRatio μ σ β (varHighPrice μ σ β) := fun p hp hne ↦ by
  have hσ_pos := (varThreshold_mem_Ioo hμ hμβ).1.trans hgt
  have hσ2 := sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩
  have hM1_lt := varRegime1Max_lt_of_gt_threshold hμ hμβ ⟨hσ_pos, hlt⟩ hgt
  rw [varCompRatio_varHighPrice_eq hμ hμβ hgt.le hlt]
  by_cases hp1 : p ≤ varTau1 μ σ β
  · rw [varCompRatio_eq_min_regime1 ⟨hp, hp1⟩]
    have h1 := (varLowPrice_isUniqueMax_regime1 hμ hσ_pos).1
      ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ_pos)⟩
    dsimp only [mem_ofPred_eq] at h1
    rw [min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ_pos).le] at h1
    exact h1.trans_lt hM1_lt
  · by_cases hp2 : p ≤ varTau2 μ σ
    · rw [varCompRatio_eq_min_regime2 hμ hμβ hσ_pos hσ2 ⟨le_of_not_ge hp1, hp2⟩]
      exact (varHighPrice_isUniqueMax_regime2_Ioc hμ hσ_pos hσ2).2 p ⟨hp, hp2⟩ hne
    · rw [varCompRatio_eq_zero_of_gt hμ hμβ hσ_pos (lt_of_not_ge hp2)]
      exact lt_of_le_of_lt (by rw [varRegime1Max_eq_param hσ_pos]; positivity) hM1_lt

end Papers.arxiv_2509_06619
