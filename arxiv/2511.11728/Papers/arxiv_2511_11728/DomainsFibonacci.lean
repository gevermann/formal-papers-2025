module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Goto, Genki Shibukawa,
   "Monotonicity of solutions to second order linear difference equations with constant
   coefficients", arXiv:2511.11728 (v1), https://arxiv.org/abs/2511.11728. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11728.MonotoneOne
public import Papers.arxiv_2511_11728.MonotoneTwoThree
public import Mathlib.Topology.Basic

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Monotonicity Domains and Characterization of the Fibonacci Numbers

Formalizes Remarks 3.2, 3.4, 3.8, Remark 3.6 on monotone properties 1 and 3
implying monotone property 2, Proposition 4.1 (`prop:domains`), Lemma 4.2 (`eq:irr cond`),
and the topological boundary characterization of the Fibonacci recurrence in Section 4 of
Goto and Shibukawa (`arXiv:2511.11728v1`, `GS_monotone.tex`).

## Main declarations

* Monotonicity domains in root and coefficient coordinates: `domainD1`, `domainD1Prime`,
  `mem_domainD1Prime_iff_explicit`, `vieta_mem_domainD1Prime_iff`, `domainD2`, `domainD2Prime`,
  `mem_domainD2Prime_iff_explicit`, `vieta_mem_domainD2Prime_iff`, `domainD3`, `domainD3Prime`,
  `mem_domainD3Prime_iff_explicit`, `vieta_mem_domainD3Prime_iff`, `domainD`, `domainDPrime`.
* Intersection of domains and simultaneous monotonicity (Proposition 4.1):
  `domainD1_inter_domainD2_inter_domainD3`, `domainD1Prime_inter_domainD2Prime_inter_domainD3Prime`,
  `monotone_prop1_and_prop3_imp_prop2_step`, `monotone_prop1_and_prop3_imp_prop2_of_init`,
  `all_monotone_props_iff_mem_domainDPrime`.
* Irreducibility in `ℤ² ∩ D'` (Lemma 4.2) and Fibonacci boundary characterization:
  `int_mem_domainDPrime_irreducible_iff`, `int_mem_domainDPrime_irreducible_a_one_iff`,
  `int_mem_domainDPrime_irreducible_a_two_iff`, `int_mem_domainDPrime_irreducible_a_three_iff`,
  `isClosed_domainDPrime`, `interior_domainDPrime_eq`, `frontier_domainDPrime_eq`,
  `frontier_domainDPrime_int_irreducible_eq`, `seq_one_neg_one_eq_fib_succ`.

## Source correspondence

* `GS_monotone.tex` (`arXiv:2511.11728v1`, Sections 3 and 4):
  `\label{rmk:domain D1}`, `\label{eq:irr cond}`.
-/

public section

namespace Papers.arxiv_2511_11728

/-! ### Monotonicity domains `D₁`, `D₂`, `D₃` and `D₁'`, `D₂'`, `D₃'` -/

/-- Root-coordinate domain `D₁ := {(α, β) ∈ ℝ² | α + β ≥ 1, α ≥ 1, |α| ≥ |β|}`
(Remark 3.2). -/
def domainD1 : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 + p.2 ∧ 1 ≤ p.1 ∧ |p.2| ≤ |p.1|}

/-- Membership characterization for `domainD1`. -/
theorem mem_domainD1_iff (α β : ℝ) :
    (α, β) ∈ domainD1 ↔ 1 ≤ α + β ∧ 1 ≤ α ∧ |β| ≤ |α| :=
  Iff.rfl

/-- Coefficient-coordinate domain `D₁'` corresponding to Corollary 1.6
(Remark 3.2). -/
noncomputable def domainD1Prime : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ^ 2 - 4 * p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ domRootR p.1 p.2 ∧
    |subRootR p.1 p.2| ≤ |domRootR p.1 p.2|}

/-- Membership characterization for `domainD1Prime`. -/
theorem mem_domainD1Prime_iff (a b : ℝ) :
    (a, b) ∈ domainD1Prime ↔
      0 ≤ a ^ 2 - 4 * b ∧ 1 ≤ a ∧ 1 ≤ domRootR a b ∧ |subRootR a b| ≤ |domRootR a b| :=
  Iff.rfl

/-- Explicit geometric description of `domainD1Prime`:
`1 ≤ a`, `0 ≤ a ^ 2 - 4 * b`, and `b ≤ a - 1` when `a ≤ 2`. -/
theorem mem_domainD1Prime_iff_explicit (a b : ℝ) :
    (a, b) ∈ domainD1Prime ↔ 1 ≤ a ∧ 0 ≤ a ^ 2 - 4 * b ∧ (a ≤ 2 → b ≤ a - 1) := by
  rw [mem_domainD1Prime_iff]
  constructor
  · rintro ⟨hΔ, ha1, hdom1, _⟩
    refine ⟨ha1, hΔ, fun ha2 ↦ ?_⟩
    rw [domRootR_eq_alphaPlus_of_pos (by linarith) hΔ, alphaPlus_def] at hdom1
    have hsqrt : 2 - a ≤ Real.sqrt (a ^ 2 - 4 * b) := by linarith
    have hsq : (2 - a) ^ 2 ≤ Real.sqrt (a ^ 2 - 4 * b) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsqrt 2
    rw [Real.sq_sqrt hΔ] at hsq
    linarith
  · rintro ⟨ha1, hΔ, hlin⟩
    refine ⟨hΔ, ha1, ?_, abs_subRootR_le_abs_domRootR a b⟩
    rw [domRootR_eq_alphaPlus_of_pos (by linarith) hΔ, alphaPlus_def]
    rcases le_total a 2 with ha2 | ha2
    · have hb := hlin ha2
      have hsqrt : 2 - a ≤ Real.sqrt (a ^ 2 - 4 * b) := by
        have hle := Real.sqrt_le_sqrt (show (2 - a) ^ 2 ≤ a ^ 2 - 4 * b by linarith)
        rwa [Real.sqrt_sq (by linarith)] at hle
      linarith
    · linarith [Real.sqrt_nonneg (a ^ 2 - 4 * b)]

private lemma vieta_disc_and_roots {α β : ℝ} (hord : |β| ≤ |α|) :
    0 ≤ (α + β) ^ 2 - 4 * (α * β) ∧
      ((β ≤ α ∨ |β| < |α|) →
        domRootR (α + β) (α * β) = α ∧ subRootR (α + β) (α * β) = β) ∧
      ((α < β ∧ |β| = |α|) →
        domRootR (α + β) (α * β) = β ∧ subRootR (α + β) (α * β) = α) := by
  have hΔ : 0 ≤ (α + β) ^ 2 - 4 * (α * β) := by
    have : (α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hsqrt : Real.sqrt ((α + β) ^ 2 - 4 * (α * β)) = |α - β| := by
    have : (α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2 := by ring
    rw [this, Real.sqrt_sq_eq_abs]
  rcases le_total β α with hβα | hαβ
  · have hp : alphaPlus (α + β) (α * β) = α := by
      rw [alphaPlus_def, hsqrt, abs_of_nonneg (sub_nonneg.mpr hβα)]; ring
    have hm : alphaMinus (α + β) (α * β) = β := by
      rw [alphaMinus_def, hsqrt, abs_of_nonneg (sub_nonneg.mpr hβα)]; ring
    refine ⟨hΔ, fun _ ↦ ?_, fun ⟨hlt, _⟩ ↦ absurd hβα (not_le_of_gt hlt)⟩
    exact ⟨by simp only [domRootR_def, hp, hm, hord, ↓reduceIte],
      by simp only [subRootR_def, hp, hm, hord, ↓reduceIte]⟩
  · have hp : alphaPlus (α + β) (α * β) = β := by
      rw [alphaPlus_def, hsqrt, abs_of_nonpos (sub_nonpos.mpr hαβ)]; ring
    have hm : alphaMinus (α + β) (α * β) = α := by
      rw [alphaMinus_def, hsqrt, abs_of_nonpos (sub_nonpos.mpr hαβ)]; ring
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · refine ⟨hΔ, fun _ ↦ ?_, fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl _)⟩
      exact ⟨by rw [domRootR_def, hp, hm, ite_self], by rw [subRootR_def, hp, hm, ite_self]⟩
    · rcases hord.eq_or_lt with heq_abs | hlt_abs
      · refine ⟨hΔ, fun hcase ↦ ?_, fun _ ↦ ?_⟩
        · rcases hcase with hβα | hlt_abs
          · exact absurd hβα (not_le_of_gt hlt)
          · exact absurd heq_abs (ne_of_lt hlt_abs)
        · exact ⟨by simp only [domRootR_def, hp, hm, le_of_eq heq_abs.symm, ↓reduceIte],
            by simp only [subRootR_def, hp, hm, le_of_eq heq_abs.symm, ↓reduceIte]⟩
      · refine ⟨hΔ, fun _ ↦ ?_, fun ⟨_, heq_abs⟩ ↦ absurd heq_abs (ne_of_lt hlt_abs)⟩
        exact ⟨by simp only [domRootR_def, hp, hm, not_le_of_gt hlt_abs, ↓reduceIte],
          by simp only [subRootR_def, hp, hm, not_le_of_gt hlt_abs, ↓reduceIte]⟩

/-- Vieta correspondence between `domainD1` and `domainD1Prime` for `|β| ≤ |α|`. -/
theorem vieta_mem_domainD1Prime_iff {α β : ℝ} (hord : |β| ≤ |α|) :
    (α + β, α * β) ∈ domainD1Prime ↔ (α, β) ∈ domainD1 := by
  obtain ⟨hΔ, hmain, _⟩ := vieta_disc_and_roots hord
  rcases eq_or_lt_of_le hord with heq_abs | hlt_abs
  · rcases abs_eq_abs.mp heq_abs with h1 | h2
    · obtain ⟨hdom, hsub⟩ := hmain (Or.inl (le_of_eq h1))
      rw [mem_domainD1Prime_iff, mem_domainD1_iff, hdom, hsub]
      exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hΔ, h1, h2, h3⟩⟩
    · constructor
      · rintro ⟨_, ha1, _, _⟩
        rw [h2] at ha1
        linarith
      · rintro ⟨h1, _, _⟩
        rw [h2] at h1
        linarith
  · obtain ⟨hdom, hsub⟩ := hmain (Or.inr hlt_abs)
    rw [mem_domainD1Prime_iff, mem_domainD1_iff, hdom, hsub]
    exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hΔ, h1, h2, h3⟩⟩

/-- Root-coordinate domain `D₂ := {(α, β) ∈ ℝ² | |α + β| ≥ |β|, |α| ≥ |β|}`
(Remark 3.4). -/
def domainD2 : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ |p.1 + p.2| ∧ |p.2| ≤ |p.1|}

/-- Membership characterization for `domainD2`. -/
theorem mem_domainD2_iff (α β : ℝ) :
    (α, β) ∈ domainD2 ↔ |β| ≤ |α + β| ∧ |β| ≤ |α| :=
  Iff.rfl

/-- Coefficient-coordinate domain `D₂'` corresponding to Theorem 1.7
(Remark 3.4). -/
noncomputable def domainD2Prime : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ^ 2 - 4 * p.2 ∧ |subRootR p.1 p.2| ≤ |p.1| ∧
    |subRootR p.1 p.2| ≤ |domRootR p.1 p.2|}

/-- Membership characterization for `domainD2Prime`. -/
theorem mem_domainD2Prime_iff (a b : ℝ) :
    (a, b) ∈ domainD2Prime ↔
      0 ≤ a ^ 2 - 4 * b ∧ |subRootR a b| ≤ |a| ∧ |subRootR a b| ≤ |domRootR a b| :=
  Iff.rfl

/-- Explicit geometric description of `domainD2Prime`:
`-2 * a ^ 2 ≤ b` and `0 ≤ a ^ 2 - 4 * b`. -/
theorem mem_domainD2Prime_iff_explicit (a b : ℝ) :
    (a, b) ∈ domainD2Prime ↔ 0 ≤ a ^ 2 - 4 * b ∧ 0 ≤ 2 * a ^ 2 + b := by
  rw [mem_domainD2Prime_iff]
  constructor
  · rintro ⟨hΔ, hβa, _⟩
    refine ⟨hΔ, ?_⟩
    set α := domRootR a b
    set β := subRootR a b
    have hsum : α + β = a := domRootR_add_subRootR a b
    have hmul : α * β = b := domRootR_mul_subRootR hΔ
    have hord : |β| ≤ |α| := abs_subRootR_le_abs_domRootR a b
    rcases lt_or_ge b 0 with hb_neg | hb_nonneg
    · have hprod_neg : α * β < 0 := by linarith
      have habs_sub : |α| - |β| = |a| := by
        rw [← hsum, ← sq_eq_sq₀ (sub_nonneg.mpr hord) (abs_nonneg _), sq_abs]
        have habs_mul : |α| * |β| = -(α * β) := by
          rw [← abs_mul, abs_of_neg hprod_neg]
        nlinarith [sq_abs α, sq_abs β]
      have hprod_abs : |α| * |β| = -b := by
        rw [← abs_mul, hmul, abs_of_neg hb_neg]
      have hβ_sq_le : |β| ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg _) hβa 2
      have haβ_le : |a| * |β| ≤ a ^ 2 := by
        rw [← sq_abs a, sq]
        exact mul_le_mul_of_nonneg_left hβa (abs_nonneg _)
      nlinarith
    · nlinarith [sq_nonneg a]
  · rintro ⟨hΔ, h2a⟩
    refine ⟨hΔ, ?_, abs_subRootR_le_abs_domRootR a b⟩
    set α := domRootR a b
    set β := subRootR a b
    have hsum : α + β = a := domRootR_add_subRootR a b
    have hmul : α * β = b := domRootR_mul_subRootR hΔ
    have hord : |β| ≤ |α| := abs_subRootR_le_abs_domRootR a b
    rcases lt_or_ge b 0 with hb_neg | hb_nonneg
    · have ha_ne : a ≠ 0 := by
        intro ha0
        simp only [ha0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at h2a
        linarith
      have hα_pos : 0 < |α| := by
        by_contra! h0
        have hα0 : α = 0 := abs_nonpos_iff.mp h0
        rw [hα0, zero_mul] at hmul
        linarith
      have habs_sub : |α| - |β| = |a| := by
        have hprod_neg : α * β < 0 := by linarith
        rw [← hsum, ← sq_eq_sq₀ (sub_nonneg.mpr hord) (abs_nonneg _), sq_abs]
        have habs_mul : |α| * |β| = -(α * β) := by
          rw [← abs_mul, abs_of_neg hprod_neg]
        nlinarith [sq_abs α, sq_abs β]
      have hsum_sq : |α| ^ 2 + |β| ^ 2 = a ^ 2 - 2 * b := by
        rw [sq_abs, sq_abs]
        linear_combination (α + β + a) * hsum - 2 * hmul
      have hprod_abs : |α| * |β| = -b := by
        rw [← abs_mul, hmul, abs_of_neg hb_neg]
      have hsum_abs_sq : (|α| + |β|) ^ 2 = a ^ 2 - 4 * b := by linarith
      have hle_3a : (|α| + |β|) ^ 2 ≤ (3 * |a|) ^ 2 := by
        rw [hsum_abs_sq]
        nlinarith [sq_abs a]
      have habs_sum_le : |α| + |β| ≤ 3 * |a| := by
        nlinarith [abs_nonneg α, abs_nonneg β, abs_nonneg a]
      linarith
    · have hprod_nonneg : 0 ≤ α * β := by linarith
      have habs_add : |α + β| = |α| + |β| := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs]
        have habs_mul : |α| * |β| = α * β := by
          rw [← abs_mul, abs_of_nonneg hprod_nonneg]
        nlinarith [sq_abs α, sq_abs β]
      rw [← hsum, habs_add]
      linarith [abs_nonneg α]

/-- Vieta correspondence between `domainD2` and `domainD2Prime` for `|β| ≤ |α|`. -/
theorem vieta_mem_domainD2Prime_iff {α β : ℝ} (hord : |β| ≤ |α|) :
    (α + β, α * β) ∈ domainD2Prime ↔ (α, β) ∈ domainD2 := by
  obtain ⟨hΔ, hmain, _⟩ := vieta_disc_and_roots hord
  rcases eq_or_lt_of_le hord with heq_abs | hlt_abs
  · rcases abs_eq_abs.mp heq_abs with h1 | h2
    · obtain ⟨hdom, hsub⟩ := hmain (Or.inl (le_of_eq h1))
      rw [mem_domainD2Prime_iff, mem_domainD2_iff, hdom, hsub]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩
    · rw [mem_domainD2Prime_iff, mem_domainD2_iff]
      constructor
      · rintro ⟨_, hsub_le, _⟩
        rw [h2, add_neg_cancel, abs_zero] at hsub_le
        have hsub0 : subRootR 0 (α * -α) = 0 := abs_nonpos_iff.mp hsub_le
        have hmul0 := domRootR_mul_subRootR hΔ
        rw [h2, add_neg_cancel, hsub0, mul_zero] at hmul0
        have hα0 : α = 0 := by nlinarith
        subst hα0
        simp [h2]
      · rintro ⟨hβ_le, _⟩
        rw [h2, add_neg_cancel, abs_zero] at hβ_le
        have hnegα0 : -α = 0 := abs_nonpos_iff.mp hβ_le
        have hα0 : α = 0 := by linarith
        subst hα0
        have hβ0 : β = 0 := by linarith
        subst hβ0
        obtain ⟨hdom, hsub⟩ := hmain (Or.inl le_rfl)
        rw [hdom, hsub]
        exact ⟨hΔ, by simp, by simp⟩
  · obtain ⟨hdom, hsub⟩ := hmain (Or.inr hlt_abs)
    rw [mem_domainD2Prime_iff, mem_domainD2_iff, hdom, hsub]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩

/-- Root-coordinate domain `D₃ := {(α, β) ∈ ℝ² | |β| ≤ 1, |α| ≥ |β|}`
(Remark 3.8). -/
def domainD3 : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ |p.2| ≤ |p.1|}

/-- Membership characterization for `domainD3`. -/
theorem mem_domainD3_iff (α β : ℝ) :
    (α, β) ∈ domainD3 ↔ |β| ≤ 1 ∧ |β| ≤ |α| :=
  Iff.rfl

/-- Coefficient-coordinate domain `D₃'` corresponding to Theorem 1.8
(Remark 3.8). -/
noncomputable def domainD3Prime : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ^ 2 - 4 * p.2 ∧ |subRootR p.1 p.2| ≤ 1 ∧
    |subRootR p.1 p.2| ≤ |domRootR p.1 p.2|}

/-- Membership characterization for `domainD3Prime`. -/
theorem mem_domainD3Prime_iff (a b : ℝ) :
    (a, b) ∈ domainD3Prime ↔
      0 ≤ a ^ 2 - 4 * b ∧ |subRootR a b| ≤ 1 ∧ |subRootR a b| ≤ |domRootR a b| :=
  Iff.rfl

/-- Explicit geometric description of `domainD3Prime`:
`0 ≤ a ^ 2 - 4 * b`, `-|a| - 1 ≤ b`, and `b ≤ |a| - 1` when `2 ≤ |a|`. -/
theorem mem_domainD3Prime_iff_explicit (a b : ℝ) :
    (a, b) ∈ domainD3Prime ↔
      0 ≤ a ^ 2 - 4 * b ∧ -|a| - 1 ≤ b ∧ (2 ≤ |a| → b ≤ |a| - 1) := by
  rw [mem_domainD3Prime_iff]
  constructor
  · rintro ⟨hΔ, hβ1, _⟩
    refine ⟨hΔ, ?_, fun ha2 ↦ ?_⟩
    · set α := domRootR a b
      set β := subRootR a b
      have hsum : α + β = a := domRootR_add_subRootR a b
      have hmul : α * β = b := domRootR_mul_subRootR hΔ
      have hβ_bounds := abs_le.mp hβ1
      have h1 : 0 ≤ |α| - |α| * |β| + 1 - |β| := by
        have hmul_nn : 0 ≤ (|α| + 1) * (1 - |β|) :=
          mul_nonneg (by linarith [abs_nonneg α]) (by linarith)
        linarith
      have habs_mul : |α| * |β| = |b| := by rw [← abs_mul, hmul]
      have habs_α : |α| ≤ |a| + |β| := by
        rw [show α = a - β by linarith]
        exact abs_sub a β
      have hneg_b : -b ≤ |b| := neg_le_abs b
      linarith
    · rcases le_total 0 a with ha_nonneg | ha_neg
      · have ha_ge2 : 2 ≤ a := by rwa [abs_of_nonneg ha_nonneg] at ha2
        rw [abs_of_nonneg ha_nonneg]
        rcases eq_or_lt_of_le ha_nonneg with rfl | ha_pos
        · norm_num at ha_ge2
        · rw [subRootR_eq_alphaMinus_of_pos ha_pos hΔ, alphaMinus_def] at hβ1
          have hsqrt : a - 2 ≤ Real.sqrt (a ^ 2 - 4 * b) :=
            (abs_le.mp hβ1).2 |> fun h ↦ by linarith
          have hsq : (a - 2) ^ 2 ≤ Real.sqrt (a ^ 2 - 4 * b) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hsqrt 2
          rw [Real.sq_sqrt hΔ] at hsq
          linarith
      · have ha_le_neg2 : a ≤ -2 := by
          have := ha2; rw [abs_of_nonpos ha_neg] at this; linarith
        rw [abs_of_nonpos ha_neg]
        rcases lt_or_eq_of_le ha_neg with ha_lt | rfl
        · rw [subRootR_eq_alphaPlus_of_neg ha_lt hΔ, alphaPlus_def] at hβ1
          have hsqrt : -a - 2 ≤ Real.sqrt (a ^ 2 - 4 * b) :=
            (abs_le.mp hβ1).1 |> fun h ↦ by linarith
          have hsq : (-a - 2) ^ 2 ≤ Real.sqrt (a ^ 2 - 4 * b) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hsqrt 2
          rw [Real.sq_sqrt hΔ] at hsq
          linarith
        · norm_num at ha_le_neg2
  · rintro ⟨hΔ, hb_low, hb_high⟩
    refine ⟨hΔ, ?_, abs_subRootR_le_abs_domRootR a b⟩
    rcases le_total 0 a with ha_nonneg | ha_neg
    · have habs_a : |a| = a := abs_of_nonneg ha_nonneg
      rw [habs_a] at hb_low hb_high
      rcases eq_or_lt_of_le ha_nonneg with rfl | ha_pos
      · have hb0 : b ≤ 0 := by linarith
        have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 - 4 * b) = 2 * Real.sqrt (-b) := by
          have : (0 : ℝ) ^ 2 - 4 * b = 2 ^ 2 * (-b) := by ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [subRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]
        have hsqrt_le : Real.sqrt (-b) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Real.sqrt_nonneg (-b)]
      · rw [subRootR_eq_alphaMinus_of_pos ha_pos hΔ, alphaMinus_def, abs_le]
        have hupper : Real.sqrt (a ^ 2 - 4 * b) ≤ a + 2 := by
          have hle := Real.sqrt_le_sqrt (show a ^ 2 - 4 * b ≤ (a + 2) ^ 2 by linarith)
          rwa [Real.sqrt_sq (by linarith)] at hle
        have hlower : a - 2 ≤ Real.sqrt (a ^ 2 - 4 * b) := by
          rcases le_total 2 a with ha2 | ha2
          · have hle := Real.sqrt_le_sqrt
              (show (a - 2) ^ 2 ≤ a ^ 2 - 4 * b by linarith [hb_high ha2])
            rwa [Real.sqrt_sq (by linarith)] at hle
          · linarith [Real.sqrt_nonneg (a ^ 2 - 4 * b)]
        constructor <;> linarith
    · have habs_a : |a| = -a := abs_of_nonpos ha_neg
      rw [habs_a] at hb_low hb_high
      rcases lt_or_eq_of_le ha_neg with ha_lt | ha_zero
      · rw [subRootR_eq_alphaPlus_of_neg ha_lt hΔ, alphaPlus_def, abs_le]
        have hupper : Real.sqrt (a ^ 2 - 4 * b) ≤ -a + 2 := by
          have hle := Real.sqrt_le_sqrt (show a ^ 2 - 4 * b ≤ (-a + 2) ^ 2 by linarith)
          rwa [Real.sqrt_sq (by linarith)] at hle
        have hlower : -a - 2 ≤ Real.sqrt (a ^ 2 - 4 * b) := by
          rcases le_total 2 (-a) with ha2 | ha2
          · have hle := Real.sqrt_le_sqrt
              (show (-a - 2) ^ 2 ≤ a ^ 2 - 4 * b by linarith [hb_high ha2])
            rwa [Real.sqrt_sq (by linarith)] at hle
          · linarith [Real.sqrt_nonneg (a ^ 2 - 4 * b)]
        constructor <;> linarith
      · subst ha_zero
        have hb0 : b ≤ 0 := by linarith
        have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 - 4 * b) = 2 * Real.sqrt (-b) := by
          have : (0 : ℝ) ^ 2 - 4 * b = 2 ^ 2 * (-b) := by ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [subRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]
        have hsqrt_le : Real.sqrt (-b) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Real.sqrt_nonneg (-b)]

/-- Vieta correspondence between `domainD3` and `domainD3Prime` for `|β| ≤ |α|`. -/
theorem vieta_mem_domainD3Prime_iff {α β : ℝ} (hord : |β| ≤ |α|) :
    (α + β, α * β) ∈ domainD3Prime ↔ (α, β) ∈ domainD3 := by
  obtain ⟨hΔ, hmain, halt⟩ := vieta_disc_and_roots hord
  rcases le_total β α with hβα | hαβ
  · obtain ⟨hdom, hsub⟩ := hmain (Or.inl hβα)
    rw [mem_domainD3Prime_iff, mem_domainD3_iff, hdom, hsub]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩
  · rcases eq_or_lt_of_le hαβ with rfl | hlt
    · obtain ⟨hdom, hsub⟩ := hmain (Or.inl le_rfl)
      rw [mem_domainD3Prime_iff, mem_domainD3_iff, hdom, hsub]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩
    · rcases hord.eq_or_lt with heq | hlt2
      · obtain ⟨hdom, hsub⟩ := halt ⟨hlt, heq⟩
        rw [mem_domainD3Prime_iff, mem_domainD3_iff, hdom, hsub, heq]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩
      · obtain ⟨hdom, hsub⟩ := hmain (Or.inr hlt2)
        rw [mem_domainD3Prime_iff, mem_domainD3_iff, hdom, hsub]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hΔ, h1, h2⟩⟩

/-! ### Proposition 4.1 (`prop:domains`) and combined monotonicity -/

/-- Joint root-coordinate monotonicity domain `D := {(α, β) ∈ ℝ² | α + β ≥ 1, α ≥ 1, |β| ≤ 1}`
(Proposition 4.1). -/
def domainD : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 + p.2 ∧ 1 ≤ p.1 ∧ |p.2| ≤ 1}

/-- Membership characterization for `domainD`. -/
theorem mem_domainD_iff (α β : ℝ) :
    (α, β) ∈ domainD ↔ 1 ≤ α + β ∧ 1 ≤ α ∧ |β| ≤ 1 :=
  Iff.rfl

/-- Joint coefficient-coordinate monotonicity domain
`D' := {(a, b) ∈ ℝ² | a ≥ 1, a - 1 ≥ b ≥ -a - 1}` (Proposition 4.1). -/
def domainDPrime : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ -p.1 - 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1}

/-- Membership characterization for `domainDPrime`. -/
theorem mem_domainDPrime_iff (a b : ℝ) :
    (a, b) ∈ domainDPrime ↔ 1 ≤ a ∧ -a - 1 ≤ b ∧ b ≤ a - 1 :=
  Iff.rfl

/-- Proposition 4.1 (`\label{prop:domains}`, root coordinates): `D₁ ∩ D₂ ∩ D₃ = D`. -/
theorem domainD1_inter_domainD2_inter_domainD3 :
    domainD1 ∩ domainD2 ∩ domainD3 = domainD := by
  ext ⟨α, β⟩
  simp only [Set.mem_inter_iff, mem_domainD1_iff, mem_domainD2_iff, mem_domainD3_iff,
    mem_domainD_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2, _⟩, _⟩, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have habs_α : |α| = α := abs_of_pos (by linarith)
    have habs_sum : |α + β| = α + β := abs_of_pos (by linarith)
    refine ⟨⟨⟨h1, h2, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h3, by linarith⟩

/-- Proposition 4.1 (`\label{prop:domains}`, coefficient coordinates):
`D₁' ∩ D₂' ∩ D₃' = D'`. -/
theorem domainD1Prime_inter_domainD2Prime_inter_domainD3Prime :
    domainD1Prime ∩ domainD2Prime ∩ domainD3Prime = domainDPrime := by
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, mem_domainD1Prime_iff_explicit, mem_domainD2Prime_iff_explicit,
    mem_domainD3Prime_iff_explicit, mem_domainDPrime_iff]
  constructor
  · rintro ⟨⟨⟨ha1, hΔ, hlin1⟩, _⟩, _, hb_low, hb_high⟩
    have habs_a : |a| = a := abs_of_pos (by linarith)
    rw [habs_a] at hb_low hb_high
    refine ⟨ha1, hb_low, ?_⟩
    rcases le_total a 2 with ha2 | ha2
    · exact hlin1 ha2
    · exact hb_high ha2
  · rintro ⟨ha1, hb_low, hb_high⟩
    have habs_a : |a| = a := abs_of_pos (by linarith)
    have hΔ : 0 ≤ a ^ 2 - 4 * b := by nlinarith [sq_nonneg (a - 2)]
    have h2a : 0 ≤ 2 * a ^ 2 + b := by nlinarith [sq_nonneg (a - 1)]
    refine ⟨⟨⟨ha1, hΔ, fun _ ↦ hb_high⟩, ⟨hΔ, h2a⟩⟩, hΔ, ?_, fun _ ↦ ?_⟩ <;> linarith

/-- Direct step inequality in Section 3 (Remark 3.6, lines 1242--1244): when `0 < a_n ≤ a_{n+1}` and
`|a_{n+1} * α - a_{n+2}| ≤ |a_n * α - a_{n+1}|`, dividing by `a_{n+1}` gives
`|α - a_{n+2}/a_{n+1}| ≤ |a_n/a_{n+1}| * |α - a_{n+1}/a_n| ≤ |α - a_{n+1}/a_n|`. -/
theorem monotone_prop1_and_prop3_imp_prop2_step {α x₀ x₁ x₂ : ℝ}
    (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁) (h3 : |x₁ * α - x₂| ≤ |x₀ * α - x₁|) :
    |α - x₂ / x₁| ≤ |x₀ / x₁| * |α - x₁ / x₀| ∧
      |x₀ / x₁| * |α - x₁ / x₀| ≤ |α - x₁ / x₀| := by
  have hx₁ : 0 < x₁ := lt_of_lt_of_le hx₀ hx₀₁
  have hlhs : |α - x₂ / x₁| = |x₁ * α - x₂| / x₁ := by
    have heq : α - x₂ / x₁ = (x₁ * α - x₂) / x₁ := by field_simp [hx₁.ne']
    rw [heq, abs_div, abs_of_pos hx₁]
  have hrhs : |x₀ / x₁| * |α - x₁ / x₀| = |x₀ * α - x₁| / x₁ := by
    have heq : α - x₁ / x₀ = (x₀ * α - x₁) / x₀ := by field_simp [hx₀.ne']
    rw [heq, abs_div, abs_div, abs_of_pos hx₀, abs_of_pos hx₁]
    field_simp [hx₀.ne', hx₁.ne']
  refine ⟨?_, ?_⟩
  · rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right h3 hx₁.le
  · have hrat : |x₀ / x₁| ≤ 1 := by
      rw [abs_div, abs_of_pos hx₀, abs_of_pos hx₁]
      exact (div_le_one hx₁).mpr hx₀₁
    exact mul_le_of_le_one_left (abs_nonneg _) hrat

/-- Section 3 (Remark 3.6, lines 1238--1245) & Proposition 4.1: for `a * b ≠ 0`, `c₀ ≠ 0`, and
`c₁ = a * c₀` (`a_{-1} = 0`), if monotone properties 1 and 3 hold, then `(a, b) ∈ domainDPrime`
and monotone property 2 holds for all `n : ℕ`. -/
theorem monotone_prop1_and_prop3_imp_prop2_of_init {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0)
    (h1 : ∀ n : ℕ, 0 < c₀ ∧ c₀ ≤ seq a b c₀ (a * c₀) n ∧
      seq a b c₀ (a * c₀) n ≤ seq a b c₀ (a * c₀) (n + 1))
    (h3 : ∀ n : ℕ,
      ‖(seq a b c₀ (a * c₀) n : ℂ) * domRoot a b - (seq a b c₀ (a * c₀) (n + 1) : ℂ)‖ ≥
        ‖(seq a b c₀ (a * c₀) (n + 1) : ℂ) * domRoot a b -
          (seq a b c₀ (a * c₀) (n + 2) : ℂ)‖) :
    (a, b) ∈ domainDPrime ∧
      ∀ n : ℕ, seq a b c₀ (a * c₀) n ≠ 0 ∧ seq a b c₀ (a * c₀) (n + 1) ≠ 0 ∧
        ‖domRoot a b - (seq a b c₀ (a * c₀) (n + 1) : ℂ) / (seq a b c₀ (a * c₀) n : ℂ)‖ ≥
          ‖domRoot a b -
            (seq a b c₀ (a * c₀) (n + 2) : ℂ) / (seq a b c₀ (a * c₀) (n + 1) : ℂ)‖ := by
  obtain ⟨hΔ, hc₀_pos, ha_ge1, hp_ge1⟩ := (cor_monot1_iff hab hc₀).mp h1
  have hdom_eq : domRootR a b = alphaPlus a b :=
    domRootR_eq_alphaPlus_of_pos (by linarith) hΔ
  have hD1 : (a, b) ∈ domainD1Prime :=
    ⟨hΔ, ha_ge1, by rwa [hdom_eq], abs_subRootR_le_abs_domRootR a b⟩
  have hc : c₀ ≠ 0 ∨ a * c₀ ≠ 0 := Or.inl hc₀
  rcases (monotone_prop3_iff (c₀ := c₀) (c₁ := a * c₀) hab hc).mp h3 with heig | hβ1
  · exfalso
    rw [domRoot_of_nonneg hΔ] at heig
    have heigR : a * c₀ = c₀ * domRootR a b := by
      exact_mod_cast heig
    have h0_eq : c₀ * subRootR a b = 0 := by
      linear_combination c₀ * (domRootR_add_subRootR a b) + heigR
    have hβ_ne : subRootR a b ≠ 0 := by
      have h0 := subRoot_ne_zero hab
      rwa [subRoot_of_nonneg hΔ, Complex.ofReal_ne_zero] at h0
    exact mul_ne_zero hc₀ hβ_ne h0_eq
  · rw [subRoot_of_nonneg hΔ, Complex.norm_real, Real.norm_eq_abs] at hβ1
    have hD3 : (a, b) ∈ domainD3Prime := ⟨hΔ, hβ1, abs_subRootR_le_abs_domRootR a b⟩
    have hD2 : (a, b) ∈ domainD2Prime := by
      have hmem : (a, b) ∈ domainDPrime := by
        rw [← domainD1Prime_inter_domainD2Prime_inter_domainD3Prime]
        have : (a, b) ∈ domainD1Prime ∩ domainD2Prime ∩ domainD3Prime := by
          have : (a, b) ∈ domainD2Prime := by
            rw [mem_domainD2Prime_iff_explicit]
            refine ⟨hΔ, ?_⟩
            have hD3' := (mem_domainD3Prime_iff_explicit a b).mp hD3
            have habs_a : |a| = a := abs_of_pos (by linarith)
            rw [habs_a] at hD3'
            nlinarith [sq_nonneg (a - 1), hD3'.2.1]
          exact ⟨⟨hD1, this⟩, hD3⟩
        exact this
      rw [← domainD1Prime_inter_domainD2Prime_inter_domainD3Prime] at hmem
      exact hmem.1.2
    refine ⟨?_, (monotone_prop2_iff hab hc₀).mpr ⟨hΔ, hD2.2.1⟩⟩
    rw [← domainD1Prime_inter_domainD2Prime_inter_domainD3Prime]
    exact ⟨⟨hD1, hD2⟩, hD3⟩

/-- Section 4 (lines 1306--1315) & Proposition 4.1: for `a * b ≠ 0` and `c₀ ≠ 0`, the solution
`seq a b c₀ (a * c₀)` satisfies monotone properties 1, 2, and 3 simultaneously if and only if
`0 < c₀` and `(a, b) ∈ domainDPrime`. -/
theorem all_monotone_props_iff_mem_domainDPrime {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0) :
    ((∀ n : ℕ, 0 < c₀ ∧ c₀ ≤ seq a b c₀ (a * c₀) n ∧
        seq a b c₀ (a * c₀) n ≤ seq a b c₀ (a * c₀) (n + 1)) ∧
      (∀ n : ℕ, seq a b c₀ (a * c₀) n ≠ 0 ∧ seq a b c₀ (a * c₀) (n + 1) ≠ 0 ∧
        ‖domRoot a b - (seq a b c₀ (a * c₀) (n + 1) : ℂ) / (seq a b c₀ (a * c₀) n : ℂ)‖ ≥
          ‖domRoot a b - (seq a b c₀ (a * c₀) (n + 2) : ℂ) / (seq a b c₀ (a * c₀) (n + 1) : ℂ)‖) ∧
      (∀ n : ℕ,
        ‖(seq a b c₀ (a * c₀) n : ℂ) * domRoot a b - (seq a b c₀ (a * c₀) (n + 1) : ℂ)‖ ≥
          ‖(seq a b c₀ (a * c₀) (n + 1) : ℂ) * domRoot a b -
            (seq a b c₀ (a * c₀) (n + 2) : ℂ)‖)) ↔
      0 < c₀ ∧ (a, b) ∈ domainDPrime := by
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨(h1 0).1, (monotone_prop1_and_prop3_imp_prop2_of_init hab hc₀ h1 h3).1⟩
  · rintro ⟨hc₀_pos, hD⟩
    have hmem : (a, b) ∈ domainD1Prime ∩ domainD2Prime ∩ domainD3Prime := by
      rwa [domainD1Prime_inter_domainD2Prime_inter_domainD3Prime]
    obtain ⟨⟨hD1, hD2⟩, hD3⟩ := hmem
    obtain ⟨hΔ, ha1, hp1, _⟩ := hD1
    have hdom_eq : domRootR a b = alphaPlus a b :=
      domRootR_eq_alphaPlus_of_pos (by linarith) hΔ
    rw [hdom_eq] at hp1
    have h1 := (cor_monot1_iff hab hc₀).mpr ⟨hΔ, hc₀_pos, ha1, hp1⟩
    have h2 := (monotone_prop2_iff hab hc₀).mpr ⟨hΔ, hD2.2.1⟩
    have h3 := (monotone_prop3_iff (c₀ := c₀) (c₁ := a * c₀) hab (Or.inl hc₀)).mpr
      (Or.inr (by rw [subRoot_of_nonneg hΔ, Complex.norm_real, Real.norm_eq_abs]; exact hD3.2.1))
    exact ⟨h1, h2, h3⟩

/-! ### Lemma 4.2 (`eq:irr cond`) and topological boundary characterization of Fibonacci numbers -/

private lemma irreducible_quad_int_iff_no_root (a b : ℤ) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ) ↔
      ∀ k : ℤ, k * (a - k) ≠ b := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg, add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  constructor
  · intro hirr k hk
    have hroot : Polynomial.IsRoot P k := by
      rw [Polynomial.IsRoot]; dsimp [P]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination -hk
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hmon.ne_zero)
    have hdeg_sum : (Polynomial.X - Polynomial.C k).natDegree + Q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero k) hQ0, ← hPQ, hdeg]
    rw [Polynomial.natDegree_X_sub_C] at hdeg_sum
    rcases hirr.isUnit_or_isUnit hPQ with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · intro hnoroot
    refine ⟨fun hu ↦ by
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hdeg] at hd
      omega, fun f g hfg ↦ ?_⟩
    have hfg' : P = f * g := hfg
    have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg' ▸ hmon.ne_zero)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg' ▸ hmon.ne_zero)
    have hdeg_sum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg', hdeg]
    have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg', hmon.leadingCoeff]
    rcases Nat.eq_zero_or_pos f.natDegree with hf_deg | hf_pos
    · left
      have hlc : f.leadingCoeff = f.coeff 0 := by rw [← hf_deg, Polynomial.coeff_natDegree]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg, Polynomial.isUnit_C]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [h0]; exact isUnit_one
      · rw [h0]; exact isUnit_one.neg
    · rcases Nat.eq_zero_or_pos g.natDegree with hg_deg | hg_pos
      · right
        have hlc : g.leadingCoeff = g.coeff 0 := by rw [← hg_deg, Polynomial.coeff_natDegree]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, Polynomial.isUnit_C]
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨_, h0⟩ | ⟨_, h0⟩
        · rw [h0]; exact isUnit_one
        · rw [h0]; exact isUnit_one.neg
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        have hlc : f.leadingCoeff = f.coeff 1 := by rw [← hf1, Polynomial.coeff_natDegree]
        have feq := Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
        have heval_zero (k : ℤ) (hk : Polynomial.eval k P = 0) : k * (a - k) = b := by
          dsimp [P] at hk
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hk
          linarith
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨hc1, _⟩ | ⟨hc1, _⟩
        · have hroot : f.eval (-f.coeff 0) = 0 := by conv_lhs => rw [feq]; simp [hc1]
          exact hnoroot (-f.coeff 0)
            (heval_zero (-f.coeff 0) (by rw [hfg', Polynomial.eval_mul, hroot, zero_mul]))
        · have hroot : f.eval (f.coeff 0) = 0 := by conv_lhs => rw [feq]; simp [hc1]
          exact hnoroot (f.coeff 0)
            (heval_zero (f.coeff 0) (by rw [hfg', Polynomial.eval_mul, hroot, zero_mul]))

/-- Lemma 4.2: for `(a, b) ∈ ℤ² ∩ D'`, the characteristic polynomial
`X ^ 2 - a * X + b` is irreducible over `ℤ` if and only if `b ≠ -a - 1`, `b ≠ 0`, and
`b ≠ a - 1`. -/
theorem int_mem_domainDPrime_irreducible_iff {a b : ℤ}
    (hD : ((a : ℝ), (b : ℝ)) ∈ domainDPrime) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ) ↔
      b ≠ -a - 1 ∧ b ≠ 0 ∧ b ≠ a - 1 := by
  rw [mem_domainDPrime_iff] at hD
  have ha1 : 1 ≤ a := by exact_mod_cast hD.1
  have hb_low : -a - 1 ≤ b := by exact_mod_cast hD.2.1
  have hb_high : b ≤ a - 1 := by exact_mod_cast hD.2.2
  rw [irreducible_quad_int_iff_no_root]
  constructor
  · intro hno
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hno (-1) (by linarith)
    · intro h; exact hno 0 (by linarith)
    · intro h; exact hno 1 (by linarith)
  · rintro ⟨h1, h2, h3⟩ k hk
    have hk_low : -a - 1 ≤ k * (a - k) := hk.symm ▸ hb_low
    have hk_high : k * (a - k) ≤ a - 1 := hk.symm ▸ hb_high
    have hcase : k ≤ 1 ∨ a - 1 ≤ k := by
      by_contra! hmid
      nlinarith
    rcases hcase with hk_le1 | hk_ge
    · have hk_ge_neg1 : -1 ≤ k := by nlinarith
      interval_cases k
      · apply h1; linarith
      · apply h2; linarith
      · apply h3; linarith
    · have hk_le : k ≤ a + 1 := by nlinarith
      have hd : 0 ≤ k - (a - 1) ∧ k - (a - 1) ≤ 2 := by omega
      obtain ⟨j, hj_eq⟩ : ∃ j : ℤ, k = a - 1 + j := ⟨k - (a - 1), by ring⟩
      have hj_bounds : 0 ≤ j ∧ j ≤ 2 := by omega
      rcases hj_bounds with ⟨hj0, hj2⟩
      interval_cases j
      · apply h3; rw [hj_eq] at hk; linarith
      · apply h2; rw [hj_eq] at hk; linarith
      · apply h1; rw [hj_eq] at hk; linarith

/-- Section 4 table (`a = 1`): `b = -1` is the unique integer with `(1, b) ∈ D'` and
`X ^ 2 - X + b` irreducible over `ℤ`. -/
theorem int_mem_domainDPrime_irreducible_a_one_iff (b : ℤ) :
    (((1 : ℤ) : ℝ), (b : ℝ)) ∈ domainDPrime ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) ↔ b = -1 := by
  constructor
  · rintro ⟨hD, hirr⟩
    have hcond := (int_mem_domainDPrime_irreducible_iff hD).mp hirr
    rw [mem_domainDPrime_iff] at hD
    have hb_low : (-2 : ℤ) ≤ b := by exact_mod_cast hD.2.1
    have hb_high : b ≤ 0 := by exact_mod_cast hD.2.2
    omega
  · rintro rfl
    have hD : (((1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)) ∈ domainDPrime := by
      rw [mem_domainDPrime_iff]; norm_num
    exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩

/-- Section 4 table (`a = 2`): `b ∈ {-2, -1}` are the exact integers with `(2, b) ∈ D'` and
`X ^ 2 - 2 * X + b` irreducible over `ℤ`. -/
theorem int_mem_domainDPrime_irreducible_a_two_iff (b : ℤ) :
    (((2 : ℤ) : ℝ), (b : ℝ)) ∈ domainDPrime ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) ↔ b = -2 ∨ b = -1 := by
  constructor
  · rintro ⟨hD, hirr⟩
    have hcond := (int_mem_domainDPrime_irreducible_iff hD).mp hirr
    rw [mem_domainDPrime_iff] at hD
    have hb_low : (-3 : ℤ) ≤ b := by exact_mod_cast hD.2.1
    have hb_high : b ≤ 1 := by exact_mod_cast hD.2.2
    omega
  · rintro (rfl | rfl)
    · have hD : (((2 : ℤ) : ℝ), ((-2 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩
    · have hD : (((2 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩

/-- Section 4 table (`a = 3`): `b ∈ {-3, -2, -1, 1}` are the exact integers with `(3, b) ∈ D'`
and `X ^ 2 - 3 * X + b` irreducible over `ℤ`. -/
theorem int_mem_domainDPrime_irreducible_a_three_iff (b : ℤ) :
    (((3 : ℤ) : ℝ), (b : ℝ)) ∈ domainDPrime ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) ↔ b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 1 := by
  constructor
  · rintro ⟨hD, hirr⟩
    have hcond := (int_mem_domainDPrime_irreducible_iff hD).mp hirr
    rw [mem_domainDPrime_iff] at hD
    have hb_low : (-4 : ℤ) ≤ b := by exact_mod_cast hD.2.1
    have hb_high : b ≤ 2 := by exact_mod_cast hD.2.2
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · have hD : (((3 : ℤ) : ℝ), ((-3 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩
    · have hD : (((3 : ℤ) : ℝ), ((-2 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩
    · have hD : (((3 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩
    · have hD : (((3 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) ∈ domainDPrime := by
        rw [mem_domainDPrime_iff]; norm_num
      exact ⟨hD, (int_mem_domainDPrime_irreducible_iff hD).mpr (by omega)⟩

/-- `domainDPrime` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_domainDPrime : IsClosed domainDPrime := by
  have h1 : IsClosed {p : ℝ × ℝ | 1 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | -p.1 - 1 ≤ p.2} :=
    isClosed_le ((continuous_fst.neg).sub continuous_const) continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1 - 1} :=
    isClosed_le continuous_snd (continuous_fst.sub continuous_const)
  have heq : domainDPrime =
      {p : ℝ × ℝ | 1 ≤ p.1} ∩ ({p : ℝ × ℝ | -p.1 - 1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1 - 1}) := by
    ext p; rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- The topological interior of `domainDPrime` in `ℝ × ℝ` is
`{(a, b) ∈ ℝ² | 1 < a ∧ -a - 1 < b ∧ b < a - 1}`. -/
theorem interior_domainDPrime_eq :
    interior domainDPrime = {p : ℝ × ℝ | 1 < p.1 ∧ -p.1 - 1 < p.2 ∧ p.2 < p.1 - 1} := by
  let U : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ -p.1 - 1 < p.2 ∧ p.2 < p.1 - 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ | 1 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | -p.1 - 1 < p.2} :=
      isOpen_lt ((continuous_fst.neg).sub continuous_const) continuous_snd
    have h3 : IsOpen {p : ℝ × ℝ | p.2 < p.1 - 1} :=
      isOpen_lt continuous_snd (continuous_fst.sub continuous_const)
    have heq : U =
        {p : ℝ × ℝ | 1 < p.1} ∩ ({p : ℝ × ℝ | -p.1 - 1 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1 - 1}) := by
      ext p; rfl
    rw [heq]
    exact h1.inter (h2.inter h3)
  apply Set.Subset.antisymm
  · rintro ⟨a, b⟩ hab
    have hmem_D : (a, b) ∈ domainDPrime := interior_subset hab
    obtain ⟨ha1, hb_low, hb_high⟩ := hmem_D
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hab
    obtain ⟨ε, hε, hball⟩ := hab
    have h_left : (a - ε / 2, b) ∈ domainDPrime := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, sub_self, abs_zero]
      rw [abs_of_pos (half_pos hε)]
      exact max_lt (half_lt_self hε) hε
    have h_down : (a, b - ε / 2) ∈ domainDPrime := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg]
      rw [abs_of_pos (half_pos hε)]
      exact max_lt hε (half_lt_self hε)
    have h_up : (a, b + ε / 2) ∈ domainDPrime := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]
      exact max_lt hε (half_lt_self hε)
    exact ⟨by linarith [h_left.1], by linarith [h_down.2.1], by linarith [h_up.2.2]⟩
  · exact interior_maximal (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) hU_open

/-- The topological boundary `frontier domainDPrime` in `ℝ × ℝ` consists of points in
`domainDPrime` lying on at least one bounding line `a = 1`, `b = -a - 1`, or `b = a - 1`. -/
theorem frontier_domainDPrime_eq :
    frontier domainDPrime =
      {p : ℝ × ℝ | p ∈ domainDPrime ∧ (p.1 = 1 ∨ p.2 = -p.1 - 1 ∨ p.2 = p.1 - 1)} := by
  rw [frontier_eq_closure_inter_closure, isClosed_domainDPrime.closure_eq,
    closure_compl, interior_domainDPrime_eq]
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_domainDPrime_iff]
  constructor
  · rintro ⟨⟨ha1, hb_low, hb_high⟩, hnot⟩
    refine ⟨⟨ha1, hb_low, hb_high⟩, ?_⟩
    by_contra! hstrict
    exact hnot ⟨lt_of_le_of_ne ha1 (Ne.symm hstrict.1),
      lt_of_le_of_ne hb_low (Ne.symm hstrict.2.1),
      lt_of_le_of_ne hb_high hstrict.2.2⟩
  · rintro ⟨⟨ha1, hb_low, hb_high⟩, hbnd⟩
    refine ⟨⟨ha1, hb_low, hb_high⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    rcases hbnd with rfl | rfl | rfl <;> linarith

/-- Section 4 topological boundary characterization of the Fibonacci recurrence (lines 1378--1381):
`{(a, b) ∈ ℤ² ∩ ∂D' | X ^ 2 - a * X + b is irreducible over ℤ} = {(1, -1)}`. -/
theorem frontier_domainDPrime_int_irreducible_eq :
    {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ frontier domainDPrime ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2 :
        Polynomial ℤ)} = {(1, -1)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, frontier_domainDPrime_eq]
  constructor
  · rintro ⟨⟨hD, hbnd⟩, hirr⟩
    obtain ⟨h1, _, h3⟩ := (int_mem_domainDPrime_irreducible_iff hD).mp hirr
    have ha_eq : a = 1 := by
      rcases hbnd with ha1 | hb1 | hb2
      · exact_mod_cast ha1
      · exfalso; apply h1; exact_mod_cast hb1
      · exfalso; apply h3; exact_mod_cast hb2
    subst ha_eq
    exact ⟨rfl, (int_mem_domainDPrime_irreducible_a_one_iff b).mp ⟨hD, hirr⟩⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hD, hirr⟩ := (int_mem_domainDPrime_irreducible_a_one_iff (-1)).mpr rfl
    exact ⟨⟨hD, Or.inl (by norm_num)⟩, hirr⟩

/-- The unique boundary recurrence `(a, b) = (1, -1)` with initial values `a_{-1} = 0`, `a_0 = 1`
(`c₀ = 1, c₁ = 1`) produces the Fibonacci sequence `a_n = F_{n + 1}`. -/
theorem seq_one_neg_one_eq_fib_succ (n : ℕ) :
    seq 1 (-1) 1 1 n = (Nat.fib (n + 1) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hfib : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := by
      rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]
    rw [seq_add_two_eq, ih1, ih0, hfib]
    push_cast; ring

end Papers.arxiv_2511_11728
