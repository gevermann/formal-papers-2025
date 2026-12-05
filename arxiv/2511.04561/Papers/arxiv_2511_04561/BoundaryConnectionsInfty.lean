module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.BoundaryConnectionsZero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Boundary Connections on `Q¹`, `B_∞⁰`, `B_∞^∞`, and `A_∞` (`Section 4.3`, Part 2)

Formalization of Section 4.3 (`\label{cononbou}`, lines 1226–1392) of Mattia Morbello's paper
`arXiv:2511.04561`: boundary limit connections, nodal spectral data, coordinate relations, and
verified errata on `Q¹`, `B_∞⁰`, `B_∞^∞`, and `A_∞` under standard Lean axioms.
-/

public section

open Complex Filter Function Matrix Set Topology

namespace Papers.arxiv_2511_04561

/-! ### 5. Connections on `Q¹` (`main.tex`, lines 1226–1275) -/

/-- Vertical coordinate `P¹ = -pHat / (q t)` on `Q¹` (and reused on `A_∞` via `h_{A_∞}`,
`main.tex`, lines 1229 & 1372). -/
noncomputable def coordP1 (t q pHat : ℂ) : ℂ := -pHat / (q * t)

/-- Pullback limit connection on `Q¹` (`main.tex`, lines 1233–1237 verbatim). -/
noncomputable def omegaQ1Pullback (P1 X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 2;
     P1 * ((P1 + 2) * X - 1) / ((X - 1) ^ 2 * X),
     1 / (X - 1) ^ 2 - 1 / X + 1 / (X - 1)]

theorem fQ1_eq_mobiusEval (t q x : ℂ) :
    fQ1 t q x = mobiusEval t (-t * q) (q - 1 + t) (-q * t - q + 1) x := by
  rw [fQ1_def, mobiusEval_def]; congr 1; ring

/-- **Lemma (`\label{tildeP}`, `Q¹` pullback limit, `main.tex`, lines 1228–1240).** Under
`G(t) = diag(1, t)` and `pHat = -q t P¹`, `lim_{q → 1} diagConj t (f_{Q¹}^* Ω₀)` equals the
spectral-parameter-independent matrix on lines 1233–1237 verbatim. -/
theorem tendsto_omegaQ1Pullback (κ : SpectralData) {t X : ℂ} (ht : t ≠ 0)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (P1 : ℂ) :
    Tendsto
      (fun q : ℂ ↦ diagConj t
        (pullbackEval (mobiusInvEval t (-t * q) (q - 1 + t) (-q * t - q + 1))
          (mobiusInvDeriv t (-t * q) (q - 1 + t) (-q * t - q + 1))
          (pvOmegaRaw κ t q (-q * t * P1)) X))
      (𝓝[≠] 1) (𝓝 (omegaQ1Pullback P1 X)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  have ht1X : t * (1 - X) ≠ 0 := mul_ne_zero ht h1X
  have hD0' : t - t * X ≠ 0 := by rw [show t - t * X = t * (1 - X) by ring]; exact ht1X
  have hN0' : -(t * X) + t ≠ 0 := by rw [show -(t * X) + t = t * (1 - X) by ring]; exact ht1X
  have hD : ∀ᶠ q : ℂ in 𝓝[≠] 1, t - (q - 1 + t) * X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hD0')
  have hN : ∀ᶠ q : ℂ in 𝓝[≠] 1, (-q * t - q + 1) * X - -t * q ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hN0')
  have hq0 : ∀ᶠ q : ℂ in 𝓝[≠] 1, q ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) one_ne_zero
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun q ↦ by
      simp [diagConj_def, pullbackEval_def, pvOmegaRaw_def, omegaQ1Pullback])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ (t - (q - 1 + t) * X) /
        (((-q * t - q + 1) * X - -t * q) * (1 - X) ^ 2))
      (by fun_prop (disch := simp [hN0', h1X]))
      (by
        simp only [omegaQ1Pullback, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, zero_add, neg_mul, one_mul,
          sub_add_cancel, mul_one, sub_neg_eq_add]
        rw [show t - t * X = -(t * X) + t by ring,
            show (1 - X) ^ 2 = (X - 1) ^ 2 by ring, ← div_div, div_self hN0']) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hN] with q hq1' hDq hNq
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDq (c := t * (q - 1) * (1 - X)) (by ring)]
    field_simp [ht, hq1', hDq, hNq, h1X]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ ((q - 1) ^ 2 / (t - (q - 1 + t) * X) ^ 2) *
          (-κ.rhoV * (((-q * t - q + 1) * X - -t * q) / (t - (q - 1 + t) * X))) -
        q * t * P1 / (X * (t - (q - 1 + t) * X)) +
        (q * t ^ 2 * P1 ^ 2 - (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * t * P1 +
          κ.rhoV * q * (q - 1) ^ 2) / (t - (q - 1 + t) * X) ^ 2)
      (by fun_prop (disch := simp [hD0', hX0]))
      (by
        simp [omegaQ1Pullback]
        field_simp [hD0', hX0, hX1']; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hq0] with q hq1' hDq hq0'
    rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDq (c := (q - 1) ^ 2 * X) (by ring)]
    field_simp [ht, hq0', hq1', hDq, hX0]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ 1 / (1 - X) ^ 2 - κ.κ₁ * (q - 1) / ((1 - X) * (t - (q - 1 + t) * X)) -
        κ.κ₀ * t * (q - 1) ^ 2 / (((-q * t - q + 1) * X - -t * q) * (t - (q - 1 + t) * X)) -
        t / (X * (t - (q - 1 + t) * X)))
      (by fun_prop (disch := simp [hD0', hN0', hX0, h1X]))
      (by
        simp [omegaQ1Pullback]
        field_simp [hD0', hX0, hX1', h1X]; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hN] with q hq1' hDq hNq
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDq (c := t * (q - 1) * (1 - X)) (by ring)]
    rw [div_sub_eq_div hDq (c := (q - 1) ^ 2 * X) (by ring)]
    field_simp [ht, hq1', hDq, hNq, hX0, h1X]; ring

/-- **Lemma (`\label{invq1P}`, `main.tex`, lines 1242–1248).** Under `P¹ = -pHat / (q t)`, the two
invariant curves at `x = 1`, `pHat = 0` and `pHat = t + (t - κ₁)(q - 1) + c (q - 1)²`, transform
respectively into `P¹ = 0` and `P¹ = (κ₁ / t)(q - 1) - 1 + O((q - 1)²)`. -/
theorem coordP1_invariant_curves (κ : SpectralData) {t : ℂ} (ht : t ≠ 0) (c : ℂ) :
    (∀ q : ℂ, coordP1 t q 0 = 0) ∧
    (∀ q : ℂ, q ≠ 0 →
      coordP1 t q (t + (t - κ.κ₁) * (q - 1) + c * (q - 1) ^ 2) =
        (κ.κ₁ / t) * (q - 1) - 1 - (κ.κ₁ + c) / (q * t) * (q - 1) ^ 2) ∧
    Tendsto
      (fun q : ℂ ↦
        (coordP1 t q (t + (t - κ.κ₁) * (q - 1) + c * (q - 1) ^ 2) -
          ((κ.κ₁ / t) * (q - 1) - 1)) / (q - 1))
      (𝓝[≠] 1) (𝓝 0) := by
  have hid : ∀ q : ℂ, q ≠ 0 →
      coordP1 t q (t + (t - κ.κ₁) * (q - 1) + c * (q - 1) ^ 2) =
        (κ.κ₁ / t) * (q - 1) - 1 - (κ.κ₁ + c) / (q * t) * (q - 1) ^ 2 := fun q hq0 ↦ by
    rw [coordP1]; field_simp [ht, hq0]; ring
  refine ⟨fun q ↦ by simp [coordP1], hid, ?_⟩
  refine tendsto_nhdsNE_one_of_continuousAt
    (g := fun q ↦ -(κ.κ₁ + c) / (q * t) * (q - 1))
    (by fun_prop (disch := simp [ht])) (by simp) fun q hq0 hq1' ↦ ?_
  rw [hid q hq0]
  field_simp [ht, hq0, hq1']; ring

/-- Direct limit connection on `Q¹` along the `(`0`, `0`)` branch `P¹ = (α₁⁻ / t²)(q - 1)²`
(`main.tex`, lines 1257–1261 verbatim). -/
noncomputable def omegaQ1DirectMinus (κ : SpectralData) (t α₁m x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     -κ.rhoV * (x - 1) + α₁m,
     (-κ.κ₁ - 1) / (x - 1) - κ.κ₀ / x + t / (x - 1) ^ 2]

/-- Direct limit connection on `Q¹` along the `(κ₁ / t, -1)` branch
`P¹ = (α₁⁺ / t²)(q - 1)² + (κ₁ / t)(q - 1) - 1` (`main.tex`, lines 1264–1268 verbatim, correcting
the line-1264 misprint `\lim_{q → 0}` to `\lim_{q → 1}`). -/
noncomputable def omegaQ1DirectPlus (κ : SpectralData) (t α₁p x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     (κ.κ₀ + 1 / (x - 1)) * t - (x - 1) * κ.rhoV - α₁p,
     t / (x - 1) ^ 2 + (-κ.κ₁ - 1) / (x - 1) - κ.κ₀ / x]

/-- **Lemma (`\label{Q1}`, `β = 0, γ = 0` branch, `main.tex`, lines 1257–1261).** -/
theorem tendsto_omegaQ1DirectMinus (κ : SpectralData) {t x : ℂ} (ht : t ≠ 0) (hx1 : x ≠ 1)
    (α₁m : ℂ) :
    Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q (-q * t * (α₁m / t ^ 2 * (q - 1) ^ 2)) x) (𝓝[≠] 1)
      (𝓝 (omegaQ1DirectMinus κ t α₁m x)) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [tendsto_matrix2_iff]
  refine ⟨by simp [pvOmegaRaw_def, omegaQ1DirectMinus],
    by simp [pvOmegaRaw_apply_01, omegaQ1DirectMinus], ?_, ?_⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun q ↦ -κ.rhoV * x + (-q * t * (α₁m / t ^ 2 * (q - 1) ^ 2)) / (x - q) +
        (q * (α₁m / t) ^ 2 * (q - 1) ^ 2 -
          (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * (α₁m / t)) + κ.rhoV * q)
      (by fun_prop (disch := simp [hx1']))
      (by simp [omegaQ1DirectMinus]; field_simp [ht]; ring) fun q hq0 hq1' ↦ ?_
    rw [pvOmegaRaw_apply_10, hatKRaw_def]
    field_simp [ht, hq0, hq1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q))
      (by fun_prop (disch := simp [hx1']))
      (by
        simp only [omegaQ1DirectMinus, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring) (Filter.Eventually.of_forall fun _ ↦ pvOmegaRaw_apply_11 ..)

/-- **Lemma (`\label{Q1}`, `β = κ₁ / t, γ = -1` branch, `main.tex`, lines 1264–1268).** -/
theorem tendsto_omegaQ1DirectPlus (κ : SpectralData) {t x : ℂ} (ht : t ≠ 0) (hx1 : x ≠ 1)
    (α₁p : ℂ) :
    Tendsto
      (fun q : ℂ ↦ pvOmegaRaw κ t q
        (-q * t * (α₁p / t ^ 2 * (q - 1) ^ 2 + (κ.κ₁ / t) * (q - 1) - 1)) x)
      (𝓝[≠] 1) (𝓝 (omegaQ1DirectPlus κ t α₁p x)) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [tendsto_matrix2_iff]
  refine ⟨by simp [pvOmegaRaw_def, omegaQ1DirectPlus],
    by simp [pvOmegaRaw_apply_01, omegaQ1DirectPlus], ?_, ?_⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun q ↦ -κ.rhoV * x +
        (-q * t * (α₁p / t ^ 2 * (q - 1) ^ 2 + (κ.κ₁ / t) * (q - 1) - 1)) / (x - q) +
        (t - (q - 1) * (α₁p / t * (q - 1) + κ.κ₁)) * (κ.κ₀ - q * α₁p / t) + κ.rhoV * q)
      (by fun_prop (disch := simp [hx1']))
      (by simp [omegaQ1DirectPlus]; field_simp [ht, hx1']; ring) fun q hq0 hq1' ↦ ?_
    rw [pvOmegaRaw_apply_10, hatKRaw_def]
    field_simp [ht, hq0, hq1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q))
      (by fun_prop (disch := simp [hx1']))
      (by
        simp only [omegaQ1DirectPlus, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring) (Filter.Eventually.of_forall fun _ ↦ pvOmegaRaw_apply_11 ..)

/-- **Lemma (`\label{Q1}`, existence criterion, `main.tex`, lines 1250–1270).** Along a quadratic
trajectory `P¹(q) = (α / t²)(q - 1)² + β (q - 1) + γ`, `lim_{q → 1} Ω₀(x; t, q, -q t P¹(q))`
exists if and only if `(β, γ) = (0, 0)` or `(β, γ) = (κ₁ / t, -1)`. -/
theorem exists_tendsto_omegaQ1Direct_iff (κ : SpectralData) {t x : ℂ} (ht : t ≠ 0) (hx1 : x ≠ 1)
    (α β γ : ℂ) :
    (∃ L : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q
          (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ)) x)
        (𝓝[≠] 1) (𝓝 L)) ↔
      (β = 0 ∧ γ = 0) ∨ (β = κ.κ₁ / t ∧ γ = -1) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  constructor
  · rintro ⟨L, hL⟩
    have h10 : Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q
        (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ)) x 1 0) (𝓝[≠] 1) (𝓝 (L 1 0)) :=
      (tendsto_matrix2_iff.mp hL).2.2.1
    have hmul2_0 := tendsto_mul_sub_sq_zero_of_tendsto h10
    have hmul2_val : Tendsto (fun q : ℂ ↦ (q - 1) ^ 2 * pvOmegaRaw κ t q
        (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ)) x 1 0) (𝓝[≠] 1)
        (𝓝 (t ^ 2 * γ * (γ + 1))) := by
      refine tendsto_nhdsNE_one_of_continuousAt
        (g := fun q ↦ (q - 1) ^ 2 * (-κ.rhoV * x +
            (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ)) / (x - q)) +
          q * t ^ 2 * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ) ^ 2 -
          (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * t *
            (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + γ) +
          κ.rhoV * q * (q - 1) ^ 2)
        (by fun_prop (disch := simp [hx1'])) (by simp; ring) fun q hq0 hq1' ↦ ?_
      rw [pvOmegaRaw_apply_10, hatKRaw_def]
      field_simp [ht, hq0, hq1']; ring
    have hγprod : t ^ 2 * γ * (γ + 1) = 0 := tendsto_nhds_unique hmul2_val hmul2_0
    have hγ01 : γ = 0 ∨ γ = -1 := by
      have : γ * (γ + 1) = 0 := by
        have h' : t ^ 2 * (γ * (γ + 1)) = 0 := by linear_combination hγprod
        exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 ht)
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    have hmul1_0 := tendsto_mul_sub_zero_of_tendsto h10
    rcases hγ01 with rfl | rfl
    · have hmul1_val : Tendsto (fun q : ℂ ↦ (q - 1) * pvOmegaRaw κ t q
          (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + 0)) x 1 0) (𝓝[≠] 1)
          (𝓝 (t ^ 2 * β)) := by
        refine tendsto_nhdsNE_one_of_continuousAt
          (g := fun q ↦ (q - 1) * (-κ.rhoV * x +
              (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1))) / (x - q)) +
            q * t ^ 2 * (q - 1) * (α / t ^ 2 * (q - 1) + β) ^ 2 -
            (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * t *
              (α / t ^ 2 * (q - 1) + β) +
            κ.rhoV * q * (q - 1))
          (by fun_prop (disch := simp [hx1'])) (by simp [pow_two, mul_assoc]) fun q hq0 hq1' ↦ ?_
        rw [pvOmegaRaw_apply_10, hatKRaw_def, add_zero]
        field_simp [ht, hq0, hq1']; ring
      have hβ : β = 0 := (mul_eq_zero.mp (tendsto_nhds_unique hmul1_val hmul1_0)).resolve_left
        (pow_ne_zero 2 ht)
      exact Or.inl ⟨hβ, rfl⟩
    · have hmul1_val : Tendsto (fun q : ℂ ↦ (q - 1) * pvOmegaRaw κ t q
          (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) + -1)) x 1 0) (𝓝[≠] 1)
          (𝓝 (t * (κ.κ₁ - t * β))) := by
        refine tendsto_nhdsNE_one_of_continuousAt
          (g := fun q ↦ (q - 1) * (-κ.rhoV * x +
              (-q * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) - 1)) / (x - q)) +
            q * t ^ 2 * ((α / t ^ 2 * (q - 1) + β) * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) - 1)) -
            (κ.κ₀ * (q - 1) + κ.κ₁ * q) * t * (α / t ^ 2 * (q - 1) ^ 2 + β * (q - 1) - 1) +
            κ.rhoV * q * (q - 1))
          (by fun_prop (disch := simp [hx1'])) (by simp; ring) fun q hq0 hq1' ↦ ?_
        rw [pvOmegaRaw_apply_10, hatKRaw_def]
        field_simp [ht, hq0, hq1']; ring
      have hβ0 : κ.κ₁ - t * β = 0 :=
        (mul_eq_zero.mp (tendsto_nhds_unique hmul1_val hmul1_0)).resolve_left ht
      exact Or.inr ⟨by field_simp [ht]; linear_combination -hβ0, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨omegaQ1DirectMinus κ t α x, by
        simpa using tendsto_omegaQ1DirectMinus κ ht hx1 α⟩
    · exact ⟨omegaQ1DirectPlus κ t α x, by
        simpa [sub_eq_add_neg] using tendsto_omegaQ1DirectPlus κ ht hx1 α⟩

/-- **Remark (`Q¹` double-pole nodal residual spectral data, `main.tex`, lines 1272–1274).** At the
node `1`: the pullback connection has `c₄ = (2 P¹ + 1)²`, `c₃ = 2 (2 P¹ + 1)` (residual datum `1`,
and `c₄ = 1, c₃ = ±2` at `P¹ = 0, -1`), while the two direct limits have `c₄ = t²` and
`-c₃ / (2 t) = κ₁ + 1` (minus branch) vs `κ₁ - 1` (plus branch). -/
theorem nodalSpectralDatum_Q1 (κ : SpectralData) (t P1 α₁m α₁p : ℂ) :
    HasDoublePoleDiscLaurent (omegaQ1Pullback P1) 1 ((2 * P1 + 1) ^ 2) (2 * (2 * P1 + 1)) ∧
    HasDoublePoleDiscLaurent (omegaQ1DirectMinus κ t α₁m) 1 (t ^ 2) (-2 * t * (κ.κ₁ + 1)) ∧
    HasDoublePoleDiscLaurent (omegaQ1DirectPlus κ t α₁p) 1 (t ^ 2) (-2 * t * (κ.κ₁ - 1)) := by
  simp only [hasDoublePoleDiscLaurent_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (1 - (X - 1) ^ 2 / X + (X - 1)) ^ 2 + 4 * P1 * ((P1 + 2) * X - 1) / X)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0 hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0, hX1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ 2 - (X - 1) + (X - 1) ^ 3 / X ^ 2 + 4 * P1 / X)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0 hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0, hX1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun x ↦ ((-κ.κ₁ - 1) * (x - 1) - κ.κ₀ * (x - 1) ^ 2 / x + t) ^ 2 +
        4 * (x - 1) ^ 2 * (-κ.rhoV * (x - 1) + α₁m) / x)
      (by fun_prop (disch := norm_num)) (by simp) fun x hx0 hx1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1DirectMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun x ↦ (x - 1) * ((-κ.κ₁ - 1) - κ.κ₀ * (x - 1) / x) ^ 2 +
        2 * t * ((-κ.κ₁ - 1) - κ.κ₀ * (x - 1) / x) +
        4 * (x - 1) * (-κ.rhoV * (x - 1) + α₁m) / x)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun x hx0 hx1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1DirectMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun x ↦ (t + (-κ.κ₁ - 1) * (x - 1) - κ.κ₀ * (x - 1) ^ 2 / x) ^ 2 +
        4 * (x - 1) * (t + (x - 1) * (κ.κ₀ * t - (x - 1) * κ.rhoV - α₁p)) / x)
      (by fun_prop (disch := norm_num)) (by simp) fun x hx0 hx1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1DirectPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun x ↦ (x - 1) * ((-κ.κ₁ - 1) - κ.κ₀ * (x - 1) / x) ^ 2 +
        2 * t * ((-κ.κ₁ - 1) - κ.κ₀ * (x - 1) / x) +
        4 * (t + (x - 1) * (κ.κ₀ * t - (x - 1) * κ.rhoV - α₁p)) / x)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun x hx0 hx1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ1DirectPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring

/-! ### 6. Connections on `B_∞⁰` and `B_∞^∞` (`main.tex`, lines 1279–1315) -/

/-- Vertical coordinate `P_∞⁰ = -pHat / (R T - 1)²` on `B_∞⁰` (`q = R T`, `t = 1 / T`,
`main.tex`, line 1282). -/
noncomputable def coordPInf0 (R T pHat : ℂ) : ℂ := -pHat / (R * T - 1) ^ 2

/-- First pullback limit connection on `B_∞⁰` (`main.tex`, lines 1286–1290 verbatim). -/
noncomputable def omegaBInf0F (κ : SpectralData) (R Pinf0 X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / ((X - 1) * X);
     -Pinf0 * (R + 1) / (R * X - R + X) + Pinf0 / (X - 1) +
       Pinf0 * (Pinf0 + R - κ.κ₀) / ((X - 1) ^ 2 * R),
     (-R - 1) / (R * X - R + X) + (κ.κ₀ + 1) / (X - 1) + 1 / (X - 1) ^ 2 - κ.κ₀ / X]

theorem fBInf0_eq_mobiusEval {T : ℂ} (hT : T ≠ 0) (x : ℂ) :
    fBInf0 (1 / T) x = mobiusEval (1 + T) 0 1 T x := by
  rw [fBInf0_def, mobiusEval_def]
  have hden1 : (1 / T * x + 1) * T = x + T := by field_simp [hT]
  by_cases hxT : x + T = 0
  · have h0 : 1 / T * x + 1 = 0 := by
      apply mul_right_cancel₀ hT; rw [hden1, zero_mul]; exact hxT
    simp only [one_mul]; rw [h0, hxT]; simp
  · have h1 : 1 / T * x + 1 ≠ 0 := fun h0 ↦ hxT (by rw [← hden1, h0, zero_mul])
    field_simp [hT, h1, hxT]; ring

private theorem hatKRaw_BInf0 (κ : SpectralData) {R T : ℂ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hRT1 : R * T - 1 ≠ 0) (Pinf0 : ℂ) :
    hatKRaw κ (1 / T) (R * T) (-Pinf0 * (R * T - 1) ^ 2) =
      ((Pinf0 ^ 2 * (R * T - 1) ^ 2 -
        (κ.κ₀ * (R * T - 1) ^ 2 + κ.κ₁ * R * T * (R * T - 1) - R) * Pinf0) / R +
        κ.rhoV * R * T ^ 2) / T := by
  rw [hatKRaw_def]
  have h1 : (1 / T) * (R * T) = R := by field_simp [hT]
  rw [h1]
  field_simp [hR, hT, hRT1]; ring

/-- **Lemma (`B_∞⁰` first pullback limit, `main.tex`, lines 1281–1292).** Here `s = 1`. -/
theorem tendsto_omegaBInf0F (κ : SpectralData) {R X : ℂ} (hR : R ≠ 0) (hX0 : X ≠ 0)
    (hX1 : X ≠ 1) (hRX : R * X - R + X ≠ 0) (Pinf0 : ℂ) :
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval (1 + T) 0 1 T) (mobiusInvDeriv (1 + T) 0 1 T)
        (pvOmegaRaw κ (1 / T) (R * T) (-Pinf0 * (R * T - 1) ^ 2)) X)
      (𝓝[≠] 0) (𝓝 (omegaBInf0F κ R Pinf0 X)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  have hQ0' : (R + 1) * X - R ≠ 0 := by
    rw [show (R + 1) * X - R = R * X - R + X by ring]; exact hRX
  have hD : ∀ᶠ T : ℂ in 𝓝[≠] 0, (1 + T) - X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h1X)
  have h1T : ∀ᶠ T : ℂ in 𝓝[≠] 0, (1 : ℂ) + T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by norm_num)
  have hRT1 : ∀ᶠ T : ℂ in 𝓝[≠] 0, R * T - 1 ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by norm_num)
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0, (R + 1) * X - R - R * T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hQ0')
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ by
      simp [pullbackEval_def, pvOmegaRaw_def, omegaBInf0F])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ (1 + T - X) / (X * (1 + T) * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX0, hX1']))
      (by simp [omegaBInf0F]; field_simp [hX0, hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, h1T] with T hT hDT h1T'
    rw [pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDT (c := (1 + T) * (X - 1)) (by ring)]
    field_simp [hT, hDT, h1T', hX0, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ (T * (1 + T) / (1 + T - X) ^ 2) * (-κ.rhoV * (T * X / (1 + T - X))) -
        (1 + T) * Pinf0 * (R * T - 1) ^ 2 / ((1 + T - X) * ((R + 1) * X - R - R * T)) +
        ((1 + T) / (1 + T - X) ^ 2) *
          ((Pinf0 ^ 2 * (R * T - 1) ^ 2 -
            (κ.κ₀ * (R * T - 1) ^ 2 + κ.κ₁ * R * T * (R * T - 1) - R) * Pinf0) / R +
            κ.rhoV * R * T ^ 2))
      (by fun_prop (disch := simp [h1X, hQ0']))
      (by
        have hpf : Pinf0 / ((1 - X) * (R * X - R + X)) =
            Pinf0 * (R + 1) / (R * X - R + X) - Pinf0 / (X - 1) := by
          rw [div_sub_div _ _ hRX hX1',
            div_eq_div_iff (mul_ne_zero h1X hRX) (mul_ne_zero hRX hX1')]
          ring
        have hrest : (1 : ℂ) / (1 - X) ^ 2 * ((Pinf0 ^ 2 - (κ.κ₀ - R) * Pinf0) / R) =
            Pinf0 * (Pinf0 + R - κ.κ₀) / ((X - 1) ^ 2 * R) := by
          rw [show (1 - X) ^ 2 = (X - 1) ^ 2 by ring]
          field_simp [hR, hX1']; ring
        have hneg : -(Pinf0 * (R + 1) / (R * X - R + X)) =
            -Pinf0 * (R + 1) / (R * X - R + X) := by rw [← neg_div, neg_mul]
        simp only [omegaBInf0F, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, sub_zero,
          zero_sub, neg_sq, one_pow, mul_one, one_mul, zero_pow two_ne_zero, zero_div]
        rw [show (R + 1) * X - R = R * X - R + X by ring, hpf, hrest]
        linear_combination hneg) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hRT1, hQ] with T hT hDT hRT1' hQT
    rw [pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_BInf0 κ hR hT hRT1' Pinf0,
      mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDT (c := T * ((R + 1) * X - R - R * T)) (by ring)]
    field_simp [hT, hR, hDT, hQT]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / ((1 + T) * (X - 1) ^ 2) - κ.κ₁ * T / ((1 + T - X) * (X - 1)) -
        κ.κ₀ * (1 + T) / (X * (1 + T - X)) -
        (1 + T) / ((1 + T - X) * ((R + 1) * X - R - R * T)))
      (by fun_prop (disch := simp [hX0, hX1', h1X, hQ0']))
      (by
        have hpf : (1 : ℂ) / ((1 - X) * (R * X - R + X)) =
            (R + 1) / (R * X - R + X) - 1 / (X - 1) := by
          rw [div_sub_div _ _ hRX hX1',
            div_eq_div_iff (mul_ne_zero h1X hRX) (mul_ne_zero hRX hX1')]
          ring
        have hneg : -((R + 1) / (R * X - R + X)) = (-R - 1) / (R * X - R + X) := by
          rw [← neg_div]; congr 1; ring
        have hrest : -(κ.κ₀ / (X * (1 - X))) = κ.κ₀ / (X - 1) - κ.κ₀ / X := by
          rw [div_sub_div _ _ hX1' hX0, ← neg_div,
            div_eq_div_iff (mul_ne_zero hX0 h1X) (mul_ne_zero hX1' hX0)]
          ring
        have hsplit : (κ.κ₀ + 1) / (X - 1) = κ.κ₀ / (X - 1) + 1 / (X - 1) := add_div _ _ _
        simp only [omegaBInf0F, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero, sub_zero, mul_one, one_mul, zero_div]
        rw [show (R + 1) * X - R = R * X - R + X by ring, hpf, hsplit]
        linear_combination hneg + hrest) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, h1T, hQ] with T hT hDT h1T' hQT
    rw [pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDT (c := (1 + T) * (X - 1)) (by ring)]
    rw [div_sub_eq_div hDT (c := T * ((R + 1) * X - R - R * T)) (by ring)]
    field_simp [hT, hDT, h1T', hQT, hX0, hX1']; ring

/-- Second pullback limit connection on `B_∞⁰` (`main.tex`, lines 1299–1303 verbatim). -/
noncomputable def omegaBInf0G (κ : SpectralData) (R Pinf0 X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 3;
     -κ.rhoV * (X - 1) + Pinf0 + Pinf0 * (Pinf0 - κ.κ₀) / R,
     1 / (X - 1) ^ 2 + (-κ.κ₀ - κ.κ₁ - 1) / (X - 1)]

theorem gBInf0_eq_mobiusEval {T : ℂ} (hT : T ≠ 0) (x : ℂ) :
    gBInf0 (1 / T) x = mobiusEval T (1 - T) 0 1 x := by
  rw [gBInf0_def, mobiusEval_def]; field_simp [hT]; ring

/-- **Lemma (`B_∞⁰` second pullback limit, `main.tex`, lines 1294–1305).** Under
`G(1 / T²) = diag(1, 1 / T²)`, `lim_{T → 0} diagConj (1 / T²) (g_{B_∞⁰}^* Ω₀)` equals lines
1299–1303 verbatim. -/
theorem tendsto_omegaBInf0G (κ : SpectralData) {R X : ℂ} (hR : R ≠ 0) (hX1 : X ≠ 1) (Pinf0 : ℂ) :
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) (R * T) (-Pinf0 * (R * T - 1) ^ 2)) X))
      (𝓝[≠] 0) (𝓝 (omegaBInf0G κ R Pinf0 X)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hXT : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + T - R * T ^ 2 ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hRT1 : ∀ᶠ T : ℂ in 𝓝[≠] 0, R * T - 1 ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by norm_num)
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ by
      simp [diagConj_def, pullbackEval_def, pvOmegaRaw_def, omegaBInf0G])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / ((X - 1 + T) * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX1']))
      (by simp [omegaBInf0G]; field_simp [hX1']) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hXT] with T hT hXT'
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
    rw [div_sub_eq_div hT (c := X - 1) (by ring)]
    have hxn : X - (1 - T) = X - 1 + T := by ring
    rw [hxn]
    field_simp [hT, hXT', hX1']
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ -κ.rhoV * (X - 1 + T) -
        T ^ 2 * Pinf0 * (R * T - 1) ^ 2 / (X - 1 + T - R * T ^ 2) +
        (Pinf0 ^ 2 * (R * T - 1) ^ 2 -
          (κ.κ₀ * (R * T - 1) ^ 2 + κ.κ₁ * R * T * (R * T - 1) - R) * Pinf0) / R +
        κ.rhoV * R * T ^ 2)
      (by fun_prop (disch := simp [hX1']))
      (by simp [omegaBInf0G]; field_simp [hR]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hQ, hRT1] with T hT hQT hRT1'
    rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10,
      hatKRaw_BInf0 κ hR hT hRT1' Pinf0, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
    rw [div_sub_eq_div hT (c := X - 1 + T - R * T ^ 2) (by ring)]
    field_simp [hT, hR, hQT]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / (X - 1) ^ 2 - κ.κ₁ / (X - 1) - κ.κ₀ / (X - 1 + T) -
        1 / (X - 1 + T - R * T ^ 2))
      (by fun_prop (disch := simp [hX1']))
      (by simp [omegaBInf0G]; field_simp [hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hXT, hQ] with T hT hXT' hQT
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
    rw [div_sub_eq_div hT (c := X - 1) (by ring)]
    rw [div_sub_eq_div hT (c := X - 1 + T - R * T ^ 2) (by ring)]
    have hxn : X - (1 - T) = X - 1 + T := by ring
    rw [hxn]
    field_simp [hT, hXT', hQT, hX1']

/-- **Remark (`B_∞⁰` double-pole nodal residual spectral data, `main.tex`, lines 1306–1309).** At
`X = 1`, both `omegaBInf0F` and `omegaBInf0G` have `c₄ = 1`, with `-c₃ / 2` equal respectively to
`2 P_∞⁰ - κ₀ - 1 + 2 P_∞⁰ (P_∞⁰ - κ₀) / R` and `-2 P_∞⁰ + κ₀ + κ₁ + 1 - 2 P_∞⁰ (P_∞⁰ - κ₀) / R`. -/
theorem nodalSpectralDatum_BInf0 (κ : SpectralData) {R : ℂ} (hR : R ≠ 0) (Pinf0 : ℂ) :
    HasDoublePoleDiscLaurent (omegaBInf0F κ R Pinf0) 1 1
      (-2 * (2 * Pinf0 - κ.κ₀ - 1 + 2 * Pinf0 * (Pinf0 - κ.κ₀) / R)) ∧
    HasDoublePoleDiscLaurent (omegaBInf0G κ R Pinf0) 1 1
      (-2 * (-2 * Pinf0 + κ.κ₀ + κ.κ₁ + 1 - 2 * Pinf0 * (Pinf0 - κ.κ₀) / R)) := by
  have hRX1 : R * (1 : ℂ) - R + 1 ≠ 0 := by norm_num
  have hRX : ∀ᶠ X : ℂ in 𝓝[≠] 1, R * X - R + X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) hRX1
  have hX0 : ∀ᶠ X : ℂ in 𝓝[≠] 1, X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) one_ne_zero
  simp only [hasDoublePoleDiscLaurent_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ ((-R - 1) * (X - 1) ^ 2 / (R * X - R + X) + (κ.κ₀ + 1) * (X - 1) + 1 -
          κ.κ₀ * (X - 1) ^ 2 / X) ^ 2 -
        4 * (X - 1) * (-Pinf0 * (R + 1) * (X - 1) ^ 2 / (R * X - R + X) + Pinf0 * (X - 1) +
          Pinf0 * (Pinf0 + R - κ.κ₀) / R) / X)
      (by fun_prop (disch := simp)) (by simp) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hX0, hRX] with X hX1' hX0' hRX'
    rw [connDiscriminant_fin_two]
    simp only [omegaBInf0F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hR, hX0', hX1', hRX']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ (X - 1) * ((-R - 1) * (X - 1) / (R * X - R + X) + (κ.κ₀ + 1) -
          κ.κ₀ * (X - 1) / X) ^ 2 +
        2 * ((-R - 1) * (X - 1) / (R * X - R + X) + (κ.κ₀ + 1) - κ.κ₀ * (X - 1) / X) -
        4 * (-Pinf0 * (R + 1) * (X - 1) ^ 2 / (R * X - R + X) + Pinf0 * (X - 1) +
          Pinf0 * (Pinf0 + R - κ.κ₀) / R) / X)
      (by fun_prop (disch := simp)) (by simp; field_simp [hR]; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hX0, hRX] with X hX1' hX0' hRX'
    rw [connDiscriminant_fin_two]
    simp only [omegaBInf0F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hR, hX0', hX1', hRX']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ (1 + (-κ.κ₀ - κ.κ₁ - 1) * (X - 1)) ^ 2 +
        4 * (X - 1) * (-κ.rhoV * (X - 1) + Pinf0 + Pinf0 * (Pinf0 - κ.κ₀) / R))
      (by fun_prop) (by simp) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaBInf0G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hR, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ - κ.κ₁ - 1) ^ 2 * (X - 1) + 2 * (-κ.κ₀ - κ.κ₁ - 1) +
        4 * (-κ.rhoV * (X - 1) + Pinf0 + Pinf0 * (Pinf0 - κ.κ₀) / R))
      (by fun_prop) (by simp; field_simp [hR]; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaBInf0G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hR, hX1']; ring

/-- Vertical coordinate `P_∞^∞ = -pHat / (1 / (S T) - 1)²` on `B_∞^∞` (`S = Q / T`, `Q = 1 / q`,
`T = 1 / t`, `main.tex`, line 1314). -/
noncomputable def coordPInfInf (S T pHat : ℂ) : ℂ := -pHat / (1 / (S * T) - 1) ^ 2

theorem pHat_eq_of_coordPInfInf {S T : ℂ} (hST0 : S * T ≠ 0) (hST1 : S * T ≠ 1) (pHat : ℂ) :
    pHat = -coordPInfInf S T pHat * (1 / (S * T) - 1) ^ 2 := by
  have h1ST : (1 : ℂ) / (S * T) - 1 ≠ 0 := by
    intro h
    exact hST1 ((div_eq_one_iff_eq hST0).mp (sub_eq_zero.mp h)).symm
  rw [coordPInfInf, neg_div, neg_neg, div_mul_cancel₀ _ (pow_ne_zero 2 h1ST)]

/-! ### 7. Connections on `A_∞` (`main.tex`, lines 1318–1391) -/

/-- Vertical coordinate `P_∞⁺ = -pHat / (q - 1)²` on the `+` branch of `A_∞` (`main.tex`,
line 1322). -/
noncomputable def coordPInfPlus (q pHat : ℂ) : ℂ := -pHat / (q - 1) ^ 2

/-- Repaired vertical coordinate
`P_∞⁻ = -pHat / (q - 1)² + (q - T κ₁ (q - 1)) / (T (q - 1)²)` on the `-` branch of `A_∞`
(correcting the inverted sign on `main.tex`, lines 1323 & 1389). -/
noncomputable def coordPInfMinus (κ : SpectralData) (T q pHat : ℂ) : ℂ :=
  -pHat / (q - 1) ^ 2 + (q - T * κ.κ₁ * (q - 1)) / (T * (q - 1) ^ 2)

/-- Misprinted coordinate `-pHat / (q - 1)² + (T κ₁ (q - 1) - q) / (T (q - 1)²)` appearing on
`main.tex`, lines 1323 & 1389 (refuted in `aInf_minus_paper_typo_counterexample`). -/
noncomputable def coordPInfMinusPaperTypo (κ : SpectralData) (T q pHat : ℂ) : ℂ :=
  -pHat / (q - 1) ^ 2 + (T * κ.κ₁ * (q - 1) - q) / (T * (q - 1) ^ 2)

/-- First pullback limit connection on `A_∞`, `+` branch (`main.tex`, lines 1327–1331 verbatim). -/
noncomputable def omegaAInfFPlus (κ : SpectralData) (Pinfp X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / (X * (X - 1));
     Pinfp / (X - 1) ^ 2,
     -κ.κ₀ / X + κ.κ₀ / (X - 1) + 1 / (X - 1) ^ 2]

/-- First pullback limit connection on `A_∞`, `-` branch (`main.tex`, lines 1334–1339 verbatim). -/
noncomputable def omegaAInfFMinus (κ : SpectralData) (Pinfm X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / (X * (X - 1));
     (-Pinfm + κ.κ₀ + κ.κ₁ - 1) / (X - 1) ^ 2,
     -κ.κ₀ / X + κ.κ₀ / (X - 1) + 1 / (X - 1) ^ 2]

theorem fAInf_eq_mobiusEval {T : ℂ} (hT : T ≠ 0) (x : ℂ) :
    fAInf (1 / T) x = mobiusEval 1 0 (1 - T) T x := by
  rw [fAInf_def, mobiusEval_def]
  have hden1 : ((1 / T - 1) * x + 1) * T = (1 - T) * x + T := by field_simp [hT]
  by_cases hxT : (1 - T) * x + T = 0
  · have h0 : (1 / T - 1) * x + 1 = 0 := by
      apply mul_right_cancel₀ hT; rw [hden1, zero_mul]; exact hxT
    rw [h0, hxT]; simp
  · have h1 : (1 / T - 1) * x + 1 ≠ 0 := fun h0 ↦ hxT (by rw [← hden1, h0, zero_mul])
    field_simp [hT, h1, hxT]; ring

private theorem eventually_fAInf_denoms {q X : ℂ} (hq0 : q ≠ 0) (hX1 : X ≠ 1) :
    (∀ᶠ T : ℂ in 𝓝[≠] 0, 1 - (1 - T) * X ≠ 0) ∧
    (∀ᶠ T : ℂ in 𝓝[≠] 0, T * X - q * (1 - (1 - T) * X) ≠ 0) := by
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  exact ⟨eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h1X),
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using mul_ne_zero hq0 h1X)⟩

private theorem tendsto_fAInf_common (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (pFun : ℂ → ℂ) :
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (pFun T)) X 0 0)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (pFun T)) X 0 1)
      (𝓝[≠] 0) (𝓝 (-1 / (X * (X - 1)))) ∧
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (pFun T)) X 1 1)
      (𝓝[≠] 0) (𝓝 (-κ.κ₀ / X + κ.κ₀ / (X - 1) + 1 / (X - 1) ^ 2)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  obtain ⟨hD, hQ⟩ := eventually_fAInf_denoms hq0 hX1
  refine ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ by
      simp [pullbackEval_def, pvOmegaRaw_def]), ?_, ?_⟩
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ (1 - (1 - T) * X) / (X * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX0, hX1']))
      (by simp; field_simp [hX0, hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD] with T hT hDT
    rw [pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDT (c := X - 1) (by ring)]
    field_simp [hT, hDT, hX0, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / (X - 1) ^ 2 - κ.κ₁ * T / ((1 - (1 - T) * X) * (X - 1)) -
        κ.κ₀ / (X * (1 - (1 - T) * X)) -
        T / ((1 - (1 - T) * X) * (T * X - q * (1 - (1 - T) * X))))
      (by fun_prop (disch := simp [hX0, hX1', h1X, hq0]))
      (by simp; field_simp [hX0, hX1', h1X]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with T hT hDT hQT
    rw [pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDT (c := X - 1) (by ring)]
    rw [div_sub_eq_div hDT (c := T * X - q * (1 - (1 - T) * X)) (by ring)]
    field_simp [hT, hDT, hQT, hX0, hX1']; ring

/-- **Lemma (`A_∞` first pullback limit, `+` branch, `main.tex`, lines 1320–1332).**
Here `s = 1`. -/
theorem tendsto_omegaAInfFPlus (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (Pinfp : ℂ) :
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (-Pinfp * (q - 1) ^ 2)) X)
      (𝓝[≠] 0) (𝓝 (omegaAInfFPlus κ Pinfp X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  obtain ⟨hD, hQ⟩ := eventually_fAInf_denoms hq0 hX1
  have hc := tendsto_fAInf_common κ hq0 hX0 hX1 (fun _ ↦ -Pinfp * (q - 1) ^ 2)
  rw [tendsto_matrix2_iff]
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2⟩
  refine tendsto_nhdsNE_of_continuousAt
    (g := fun T ↦ (T / (1 - (1 - T) * X) ^ 2) * (-κ.rhoV * (T * X / (1 - (1 - T) * X))) +
      T * (-Pinfp * (q - 1) ^ 2) / ((1 - (1 - T) * X) * (T * X - q * (1 - (1 - T) * X))) +
      (1 / (1 - (1 - T) * X) ^ 2) *
        (T * (Pinfp ^ 2 * (q - 1) ^ 2 / q -
            (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1)) * Pinfp / q + κ.rhoV * q) + Pinfp))
    (by fun_prop (disch := simp [h1X, hq0]))
    (by
      simp [omegaAInfFPlus]
      field_simp [hX1', h1X]; ring) ?_
  filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with T hT hDT hQT
  rw [pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq, mobiusInvDeriv_eq]
  simp only [one_mul, sub_zero]
  rw [div_sub_eq_div hDT (c := T * X - q * (1 - (1 - T) * X)) (by ring)]
  field_simp [hT, hq0, hq1', hDT, hQT]; ring

/-- **Lemma (`A_∞` first pullback limit, `-` branch, `main.tex`, lines 1320–1341, repaired sign).**
With `pHat = -P_∞⁻ (q - 1)² + q / T - κ₁ (q - 1)` (from the repaired `coordPInfMinus`),
`lim_{T → 0} f_{A_∞}^* Ω₀` equals lines 1334–1339 verbatim. -/
theorem tendsto_omegaAInfFMinus (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (Pinfm : ℂ) :
    Tendsto
      (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (-Pinfm * (q - 1) ^ 2 + q / T - κ.κ₁ * (q - 1))) X)
      (𝓝[≠] 0) (𝓝 (omegaAInfFMinus κ Pinfm X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  obtain ⟨hD, hQ⟩ := eventually_fAInf_denoms hq0 hX1
  have hc := tendsto_fAInf_common κ hq0 hX0 hX1
    (fun T ↦ -Pinfm * (q - 1) ^ 2 + q / T - κ.κ₁ * (q - 1))
  rw [tendsto_matrix2_iff]
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2⟩
  let A : ℂ := -Pinfm * (q - 1) ^ 2 - κ.κ₁ * (q - 1)
  refine tendsto_nhdsNE_of_continuousAt
    (g := fun T ↦ (T / (1 - (1 - T) * X) ^ 2) * (-κ.rhoV * (T * X / (1 - (1 - T) * X))) +
      (q + T * A) / ((1 - (1 - T) * X) * (T * X - q * (1 - (1 - T) * X))) +
      (1 / (1 - (1 - T) * X) ^ 2) *
        ((q * A + T * A ^ 2 + (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1)) * (q + T * A)) /
          (q * (q - 1) ^ 2) + κ.rhoV * q * T))
    (by fun_prop (disch := simp [h1X, hq0]))
    (by
      simp [omegaAInfFMinus, A]
      field_simp [hq0, hq1', hX1', h1X]; ring) ?_
  filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with T hT hDT hQT
  rw [pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq, mobiusInvDeriv_eq]
  simp only [one_mul, sub_zero, A]
  rw [div_sub_eq_div hDT (c := T * X - q * (1 - (1 - T) * X)) (by ring)]
  field_simp [hT, hq0, hq1', hDT, hQT]; ring

/-- **Refutation of the misprinted sign on `main.tex`, lines 1323 & 1389 (`A_∞`, `-` branch).**
Under the paper's misprinted formula `coordPInfMinusPaperTypo`, i.e.
`pHat = -P_∞⁻ (q - 1)² + κ₁ (q - 1) - q / T`, the `(1, 0)` entry of `f_{A_∞}^* Ω₀` satisfies
`T · (f_{A_∞}^* Ω₀)_{1,0} → 2 q / ((q - 1)² (X - 1)²) ≠ 0` as `T → 0`, so no limit exists. -/
theorem aInf_minus_paper_typo_counterexample (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hX1 : X ≠ 1) (Pinfm : ℂ) :
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto
        (fun T : ℂ ↦ pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
          (pvOmegaRaw κ (1 / T) q (-Pinfm * (q - 1) ^ 2 + κ.κ₁ * (q - 1) - q / T)) X)
        (𝓝[≠] 0) (𝓝 L) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  obtain ⟨hD, hQ⟩ := eventually_fAInf_denoms hq0 hX1
  rintro ⟨L, hL⟩
  have h10 := (tendsto_matrix2_iff.mp hL).2.2.1
  have hmul0 : Tendsto (fun T : ℂ ↦ T *
      pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (-Pinfm * (q - 1) ^ 2 + κ.κ₁ * (q - 1) - q / T)) X 1 0)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_mul_sub_zero_of_tendsto h10
  let B : ℂ := -Pinfm * (q - 1) ^ 2 + κ.κ₁ * (q - 1)
  have hmul_val : Tendsto (fun T : ℂ ↦ T *
      pullbackEval (mobiusInvEval 1 0 (1 - T) T) (mobiusInvDeriv 1 0 (1 - T) T)
        (pvOmegaRaw κ (1 / T) q (-Pinfm * (q - 1) ^ 2 + κ.κ₁ * (q - 1) - q / T)) X 1 0)
      (𝓝[≠] 0) (𝓝 (2 * q / ((q - 1) ^ 2 * (X - 1) ^ 2))) := by
    refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ (T ^ 2 / (1 - (1 - T) * X) ^ 2) * (-κ.rhoV * (T * X / (1 - (1 - T) * X))) +
        T * (T * B - q) / ((1 - (1 - T) * X) * (T * X - q * (1 - (1 - T) * X))) +
        (1 / (1 - (1 - T) * X) ^ 2) *
          (((T * B - q) ^ 2 +
            (κ.κ₀ * (q - 1) ^ 2 * T + κ.κ₁ * q * (q - 1) * T - q) * (T * B - q)) /
            (q * (q - 1) ^ 2) + κ.rhoV * q * T ^ 2))
      (by fun_prop (disch := simp [h1X, hq0]))
      (by simp; field_simp [hq0, hq1', hX1', h1X]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with T hT hDT hQT
    rw [pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero, B]
    rw [div_sub_eq_div hDT (c := T * X - q * (1 - (1 - T) * X)) (by ring)]
    field_simp [hT, hq0, hq1', hDT, hQT]; ring
  have hnz : 2 * q / ((q - 1) ^ 2 * (X - 1) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hq0)
      (mul_ne_zero (pow_ne_zero 2 hq1') (pow_ne_zero 2 hX1'))
  exact hnz (tendsto_nhds_unique hmul_val hmul0)

/-- Second pullback limit connection on `A_∞`, `+` branch (`main.tex`, lines 1348–1351 verbatim). -/
noncomputable def omegaAInfGPlus (κ : SpectralData) (Pinfp X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 3;
     -κ.rhoV * (X - 1) + Pinfp,
     (-κ.κ₀ - κ.κ₁ - 1) / (X - 1) + 1 / (X - 1) ^ 2]

/-- Second pullback limit connection on `A_∞`, `-` branch (`main.tex`, lines 1354–1359, with `κ₁`
correcting the line-1358 misprint `κ`). -/
noncomputable def omegaAInfGMinus (κ : SpectralData) (Pinfm X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 3;
     -κ.rhoV * (X - 1) - Pinfm + κ.κ₀ + κ.κ₁,
     (-κ.κ₀ - κ.κ₁ - 1) / (X - 1) + 1 / (X - 1) ^ 2]

theorem gAInf_eq_mobiusEval {T : ℂ} (hT : T ≠ 0) (x : ℂ) :
    gAInf (1 / T) x = mobiusEval T (1 - T) 0 1 x := by
  rw [gAInf_def, mobiusEval_def]; field_simp [hT]; ring

private theorem tendsto_gAInf_common (κ : SpectralData) (q : ℂ) {X : ℂ} (hX1 : X ≠ 1)
    (pFun : ℂ → ℂ) :
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) q (pFun T)) X) 0 0)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) q (pFun T)) X) 0 1)
      (𝓝[≠] 0) (𝓝 (1 / (X - 1) ^ 3)) ∧
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) q (pFun T)) X) 1 1)
      (𝓝[≠] 0) (𝓝 ((-κ.κ₀ - κ.κ₁ - 1) / (X - 1) + 1 / (X - 1) ^ 2)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hXT : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + (1 - q) * T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  refine ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ by
      simp [diagConj_def, pullbackEval_def, pvOmegaRaw_def]), ?_, ?_⟩
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / ((X - 1 + T) * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX1'])) (by field_simp [hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hXT] with T hT hXT'
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
    rw [div_sub_eq_div hT (c := X - 1) (by ring)]
    have hxn : X - (1 - T) = X - 1 + T := by ring
    rw [hxn]
    field_simp [hT, hXT', hX1']
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / (X - 1) ^ 2 - κ.κ₁ / (X - 1) - κ.κ₀ / (X - 1 + T) -
        1 / (X - 1 + (1 - q) * T))
      (by fun_prop (disch := simp [hX1'])) (by field_simp [hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hXT, hQ] with T hT hXT' hQT
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
    rw [div_sub_eq_div hT (c := X - 1) (by ring)]
    rw [div_sub_eq_div hT (c := X - 1 + (1 - q) * T) (by ring)]
    have hxn : X - (1 - T) = X - 1 + T := by ring
    rw [hxn]
    field_simp [hT, hXT', hQT, hX1']

/-- **Lemma (`\label{Ppm}`, `A_∞` second pullback limit, `+` branch, `main.tex`, lines 1342–1352).**
Under `G(1 / T²) = diag(1, 1 / T²)` (matching the paper's constant diagonal normalization, with no
extra elementary transformation needed), `lim_{T → 0} diagConj (1 / T²) (g_{A_∞}^* Ω₀)` equals
lines 1348–1351 verbatim. -/
theorem tendsto_omegaAInfGPlus (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hX1 : X ≠ 1) (Pinfp : ℂ) :
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) q (-Pinfp * (q - 1) ^ 2)) X))
      (𝓝[≠] 0) (𝓝 (omegaAInfGPlus κ Pinfp X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + (1 - q) * T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hc := tendsto_gAInf_common κ q hX1 (fun _ ↦ -Pinfp * (q - 1) ^ 2)
  rw [tendsto_matrix2_iff]
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2⟩
  refine tendsto_nhdsNE_of_continuousAt
    (g := fun T ↦ -κ.rhoV * (X - 1 + T) +
      T ^ 2 * (-Pinfp * (q - 1) ^ 2) / (X - 1 + (1 - q) * T) +
      T * (Pinfp ^ 2 * (q - 1) ^ 2 / q -
        (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1)) * Pinfp / q + κ.rhoV * q) + Pinfp)
    (by fun_prop (disch := simp [hX1']))
    (by simp [omegaAInfGPlus]) ?_
  filter_upwards [eventually_ne_self_nhdsNE 0, hQ] with T hT hQT
  rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq,
    mobiusInvDeriv_eq]
  simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero]
  rw [div_sub_eq_div hT (c := X - 1 + (1 - q) * T) (by ring)]
  field_simp [hT, hq0, hq1', hQT]; ring

/-- **Lemma (`\label{Ppm}`, `A_∞` second pullback limit, `-` branch, `main.tex`, lines 1342–1360).**
Using the repaired `coordPInfMinus` (`pHat = -P_∞⁻ (q - 1)² + q / T - κ₁ (q - 1)`),
`lim_{T → 0} diagConj (1 / T²) (g_{A_∞}^* Ω₀)` equals lines 1354–1359 verbatim (with `κ₁` for
the line-1358 typo `κ`). -/
theorem tendsto_omegaAInfGMinus (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hX1 : X ≠ 1) (Pinfm : ℂ) :
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T ^ 2)
        (pullbackEval (mobiusInvEval T (1 - T) 0 1) (mobiusInvDeriv T (1 - T) 0 1)
          (pvOmegaRaw κ (1 / T) q (-Pinfm * (q - 1) ^ 2 + q / T - κ.κ₁ * (q - 1))) X))
      (𝓝[≠] 0) (𝓝 (omegaAInfGMinus κ Pinfm X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0, X - 1 + (1 - q) * T ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hc := tendsto_gAInf_common κ q hX1
    (fun T ↦ -Pinfm * (q - 1) ^ 2 + q / T - κ.κ₁ * (q - 1))
  rw [tendsto_matrix2_iff]
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2⟩
  let A : ℂ := -Pinfm * (q - 1) ^ 2 - κ.κ₁ * (q - 1)
  refine tendsto_nhdsNE_of_continuousAt
    (g := fun T ↦ -κ.rhoV * (X - 1 + T) + T * (q + T * A) / (X - 1 + (1 - q) * T) +
      (q * A + T * A ^ 2 + (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1)) * (q + T * A)) /
        (q * (q - 1) ^ 2) + κ.rhoV * q * T)
    (by fun_prop (disch := simp [hX1', hq0, hq1']))
    (by
      simp [omegaAInfGMinus, A]
      field_simp [hq0, hq1']; ring) ?_
  filter_upwards [eventually_ne_self_nhdsNE 0, hQ] with T hT hQT
  rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq,
    mobiusInvDeriv_eq]
  simp only [one_mul, zero_mul, sub_zero, mul_one, mul_zero, A]
  rw [div_sub_eq_div hT (c := X - 1 + (1 - q) * T) (by ring)]
  field_simp [hT, hq0, hq1', hQT]; ring

/-- **Remark (`A_∞` `+`-branch double-pole nodal residual spectral data, `main.tex`,
lines 1362–1364).** At `X = 1`, `c₄ = 1` for both `f` and `g`, with `-c₃ / 2` equal respectively
to `2 P_∞⁺ - κ₀` and `-2 P_∞⁺ + κ₀ + κ₁ + 1`. -/
theorem nodalSpectralDatum_AInf_plus (κ : SpectralData) (Pinfp : ℂ) :
    HasDoublePoleDiscLaurent (omegaAInfFPlus κ Pinfp) 1 1 (-2 * (2 * Pinfp - κ.κ₀)) ∧
    HasDoublePoleDiscLaurent (omegaAInfGPlus κ Pinfp) 1 1
      (-2 * (-2 * Pinfp + κ.κ₀ + κ.κ₁ + 1)) := by
  simp only [hasDoublePoleDiscLaurent_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ * (X - 1) ^ 2 / X + κ.κ₀ * (X - 1) + 1) ^ 2 -
        4 * Pinfp * (X - 1) / X)
      (by fun_prop (disch := norm_num)) (by simp) fun X hX0' hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfFPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0', hX1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (X - 1) * (-κ.κ₀ * (X - 1) / X + κ.κ₀) ^ 2 +
        2 * (-κ.κ₀ * (X - 1) / X + κ.κ₀) - 4 * Pinfp / X)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0' hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfFPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0', hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ ((-κ.κ₀ - κ.κ₁ - 1) * (X - 1) + 1) ^ 2 +
        4 * (X - 1) * (-κ.rhoV * (X - 1) + Pinfp))
      (by fun_prop) (by simp) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfGPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ - κ.κ₁ - 1) ^ 2 * (X - 1) + 2 * (-κ.κ₀ - κ.κ₁ - 1) +
        4 * (-κ.rhoV * (X - 1) + Pinfp))
      (by fun_prop) (by simp; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfGPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX1']; ring

/-- **Remark (`A_∞` `-`-branch double-pole nodal residual spectral data, `main.tex`,
lines 1365–1366).** At `X = 1`, `c₄ = 1` for both `omegaAInfFMinus` and `omegaAInfGMinus`, with
`-c₃ / 2` equal respectively to `-2 P_∞⁻ + κ₀ + 2 κ₁ - 2` and `2 P_∞⁻ - κ₀ - κ₁ + 1`. Substituting
the unshifted line-1343 variable `P_∞⁻ = P_{1343} - κ₁ / (q - 1)` recovers the first expression
`2 P_{1343} - κ₀ - κ₁ + 1 - 2 κ₁ / (q - 1)` on line 1366 and corrects the misprinted second
expression `-1\frac{\kappa_1}{q-1}` to `-2 P_{1343} + κ₀ + 2 (κ₁ - 1 + κ₁ / (q - 1))`. -/
theorem nodalSpectralDatum_AInf_minus (κ : SpectralData) (Pinfm : ℂ) :
    HasDoublePoleDiscLaurent (omegaAInfFMinus κ Pinfm) 1 1
      (-2 * (-2 * Pinfm + κ.κ₀ + 2 * κ.κ₁ - 2)) ∧
    HasDoublePoleDiscLaurent (omegaAInfGMinus κ Pinfm) 1 1
      (-2 * (2 * Pinfm - κ.κ₀ - κ.κ₁ + 1)) ∧
    (∀ q P1343 : ℂ,
      2 * (P1343 - κ.κ₁ / (q - 1)) - κ.κ₀ - κ.κ₁ + 1 =
        2 * P1343 - κ.κ₀ - κ.κ₁ + 1 - 2 * κ.κ₁ / (q - 1) ∧
      -2 * (P1343 - κ.κ₁ / (q - 1)) + κ.κ₀ + 2 * κ.κ₁ - 2 =
        -2 * P1343 + κ.κ₀ + 2 * (κ.κ₁ - 1 + κ.κ₁ / (q - 1))) := by
  simp only [hasDoublePoleDiscLaurent_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun q P1343 ↦ ⟨by ring, by ring⟩⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ * (X - 1) ^ 2 / X + κ.κ₀ * (X - 1) + 1) ^ 2 -
        4 * (-Pinfm + κ.κ₀ + κ.κ₁ - 1) * (X - 1) / X)
      (by fun_prop (disch := norm_num)) (by simp) fun X hX0' hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfFMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0', hX1']; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (X - 1) * (-κ.κ₀ * (X - 1) / X + κ.κ₀) ^ 2 +
        2 * (-κ.κ₀ * (X - 1) / X + κ.κ₀) - 4 * (-Pinfm + κ.κ₀ + κ.κ₁ - 1) / X)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0' hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfFMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0', hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ ((-κ.κ₀ - κ.κ₁ - 1) * (X - 1) + 1) ^ 2 +
        4 * (X - 1) * (-κ.rhoV * (X - 1) - Pinfm + κ.κ₀ + κ.κ₁))
      (by fun_prop) (by simp) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfGMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ - κ.κ₁ - 1) ^ 2 * (X - 1) + 2 * (-κ.κ₀ - κ.κ₁ - 1) +
        4 * (-κ.rhoV * (X - 1) - Pinfm + κ.κ₀ + κ.κ₁))
      (by fun_prop) (by simp; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1] with X hX1'
    rw [connDiscriminant_fin_two]
    simp only [omegaAInfGMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX1']; ring

/-- Möbius transformation `h_{A_∞}(x) = ((t + 1) x + t - 1) / ((t - 1) x + t + 1)` fixing `1` and
`-1` with `h'_{A_∞}(1) · t = 1` (`main.tex`, Proposition `\label{Ainfp}`, line 1371). -/
noncomputable def hAInf (t x : ℂ) : ℂ := ((t + 1) * x + (t - 1)) / ((t - 1) * x + (t + 1))

theorem hAInf_eq_mobiusEval {T : ℂ} (hT : T ≠ 0) (x : ℂ) :
    hAInf (1 / T) x = mobiusEval (1 + T) (1 - T) (1 - T) (1 + T) x := by
  rw [hAInf, mobiusEval_def]
  have hden1 : ((1 / T - 1) * x + (1 / T + 1)) * T = (1 - T) * x + (1 + T) := by
    field_simp [hT]
  by_cases hxT : (1 - T) * x + (1 + T) = 0
  · have h0 : (1 / T - 1) * x + (1 / T + 1) = 0 := by
      apply mul_right_cancel₀ hT; rw [hden1, zero_mul]; exact hxT
    rw [h0, hxT]; simp
  · have h1 : (1 / T - 1) * x + (1 / T + 1) ≠ 0 := fun h0 ↦ hxT (by rw [← hden1, h0, zero_mul])
    field_simp [hT, h1, hxT]

/-- Pullback limit connection `Ω₀^{h_{A_∞}}` (`main.tex`, lines 1377–1381 verbatim). -/
noncomputable def omegaAInfH (q P1 X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / (X - 1) ^ 2;
     4 * q * P1 * (P1 + 1) / ((q - 1) ^ 2 * (X - 1) ^ 2),
     1 / (X - 1) ^ 2]

/-- **Proposition (`\label{Ainfp}`, `main.tex`, lines 1369–1383).** With `P¹ = -pHat T / q`
(`pHat = -P¹ q / T`), `q ≠ 0, 1, -1` (since `h_{A_∞}` fixes `-1 ≠ q`, line 1368), and
`G(1 / T) = diag(1, 1 / T)`, `lim_{T → 0} diagConj (1 / T) (h_{A_∞}^* Ω₀)` equals lines 1377–1381
verbatim. -/
theorem tendsto_omegaAInfH (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (hX1 : X ≠ 1) (P1 : ℂ) :
    Tendsto
      (fun T : ℂ ↦ diagConj (1 / T)
        (pullbackEval (mobiusInvEval (1 + T) (1 - T) (1 - T) (1 + T))
          (mobiusInvDeriv (1 + T) (1 - T) (1 - T) (1 + T))
          (pvOmegaRaw κ (1 / T) q (-P1 * q / T)) X))
      (𝓝[≠] 0) (𝓝 (omegaAInfH q P1 X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hqp1 : q + 1 ≠ 0 := fun h ↦ hqm1 (eq_neg_of_add_eq_zero_left h)
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  have hQ0' : X - 1 - q * (1 - X) ≠ 0 := by
    rw [show X - 1 - q * (1 - X) = (q + 1) * (X - 1) by ring]
    exact mul_ne_zero hqp1 hX1'
  have hD : ∀ᶠ T : ℂ in 𝓝[≠] 0, (1 + T) - (1 - T) * X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h1X)
  have hN : ∀ᶠ T : ℂ in 𝓝[≠] 0, (1 + T) * X - (1 - T) ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hX1')
  have hQ : ∀ᶠ T : ℂ in 𝓝[≠] 0,
      ((1 + T) * X - (1 - T)) - q * ((1 + T) - (1 - T) * X) ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using hQ0')
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ by
      simp [diagConj_def, pullbackEval_def, pvOmegaRaw_def, omegaAInfH])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ ((1 + T) - (1 - T) * X) / (((1 + T) * X - (1 - T)) * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX1']))
      (by
        simp [omegaAInfH]
        field_simp [hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hN] with T hT hDT hNT
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDT (c := 2 * (X - 1)) (by ring)]
    field_simp [hT, hDT, hNT, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ (4 * T ^ 2 / ((1 + T) - (1 - T) * X) ^ 2) *
          (-κ.rhoV * (((1 + T) * X - (1 - T)) / ((1 + T) - (1 - T) * X))) +
        4 * T * (-P1 * q) /
          (((1 + T) - (1 - T) * X) *
            (((1 + T) * X - (1 - T)) - q * ((1 + T) - (1 - T) * X))) +
        (4 / ((1 + T) - (1 - T) * X) ^ 2) *
          ((q * P1 ^ 2 - (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1)) * P1 * T + q * P1) /
              (q - 1) ^ 2 + κ.rhoV * q * T ^ 2))
      (by fun_prop (disch := simp [h1X, hQ0', hq1']))
      (by
        simp [omegaAInfH]
        field_simp [hq1', hX1', h1X]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with T hT hDT hQT
    rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw_def, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDT (c := ((1 + T) * X - (1 - T)) - q * ((1 + T) - (1 - T) * X)) (by ring)]
    field_simp [hT, hq0, hq1', hDT, hQT]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun T ↦ 1 / (X - 1) ^ 2 - 2 * κ.κ₁ * T / (((1 + T) - (1 - T) * X) * (X - 1)) -
        4 * κ.κ₀ * T / (((1 + T) - (1 - T) * X) * ((1 + T) * X - (1 - T))) -
        4 * T / (((1 + T) - (1 - T) * X) *
          (((1 + T) * X - (1 - T)) - q * ((1 + T) - (1 - T) * X))))
      (by fun_prop (disch := simp [h1X, hX1', hQ0']))
      (by simp [omegaAInfH]) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hN, hQ] with T hT hDT hNT hQT
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDT (c := 2 * (X - 1)) (by ring)]
    rw [div_sub_eq_div hDT (c := ((1 + T) * X - (1 - T)) - q * ((1 + T) - (1 - T) * X)) (by ring)]
    field_simp [hT, hDT, hNT, hQT, hX1']; ring

/-- **Remark (`A_∞` coordinate relations, `main.tex`, lines 1387–1391).** Exact algebraic relations
linking `P_∞⁺`, the repaired `P_∞⁻`, and `P¹ = -pHat T / q` (`t = 1 / T`). -/
theorem coord_relations_AInf (κ : SpectralData) {T q : ℂ} (hT : T ≠ 0) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (pHat : ℂ) :
    coordPInfPlus q pHat = coordP1 (1 / T) q pHat * q / (T * (q - 1) ^ 2) ∧
    coordPInfMinus κ T q pHat =
      q * (coordP1 (1 / T) q pHat + 1) / (T * (q - 1) ^ 2) - κ.κ₁ / (q - 1) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  constructor
  · rw [coordPInfPlus, coordP1]; field_simp [hT, hq0, hq1']
  · rw [coordPInfMinus, coordP1]; field_simp [hT, hq0, hq1']; ring

end Papers.arxiv_2511_04561
