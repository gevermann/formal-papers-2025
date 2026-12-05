module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avatar Tulsi, "Sandwich test for Quantum
   Phase Estimation", arXiv:2507.23716, https://arxiv.org/abs/2507.23716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23716.SandwichTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Sandwich Tests and `2^t`-Term Expansion

This module formalizes the two-layer and general `t`-layer Sandwich operators from Section I
(`main.tex:91`) and the Appendix (`main.tex:202-210`, Eqs. 206–208) of Avatar Tulsi,
*"Sandwich test for Quantum Phase Estimation"* (`arXiv:2507.23716`), including the exact 4-term
two-layer amplitude identity, the shunting error bound when an intermediate overlap `r_{b+c}` is
small, and the exact `2^t`-term combinatorial expansion of a general `t`-layer Sandwich operator.

## Main definitions

* `Papers.arxiv_2507_23716.twoLayerSandwichOp`,
  `Papers.arxiv_2507_23716.twoLayerSandwichPowOp`:
  the two-layer Sandwich operators `V₀ R_ψ^{φ₁} V₁ R_ψ^{φ₂} V₂` and
  `U^a R_ψ^{φ₁} U^b R_ψ^{φ₂} U^c` (`main.tex:91, 204`).
* `Papers.arxiv_2507_23716.multiLayerSandwichOp`: the general `t`-layer Sandwich operator
  `V₀ R_ψ^{φ₀} V₁ ⋯ R_ψ^{φ_{t-1}} V_t` (`main.tex:210`).
* `Papers.arxiv_2507_23716.multiLayerTerm`: the individual summand indexed by `b : Fin t → Bool`
  selecting either the identity or the rank-one projection `Φ(φ_j) |ψ⟩⟨ψ|` at each layer.

## Main results

* `Papers.arxiv_2507_23716.inner_twoLayerSandwichOp` and
  `Papers.arxiv_2507_23716.norm_inner_twoLayerSandwichPowOp`: exact 4-term amplitude expansion
  (`main.tex:206-208`).
* `Papers.arxiv_2507_23716.twoLayerSandwich_shunt_bound`: quantitative shunting bound showing
  that when `r_{b+c} ≤ δ`, dropping the `r_{b+c}` term alters the amplitude by at most
  `2 |sin φ₁| r_a δ ≤ 2 δ` (`main.tex:210`).
* `Papers.arxiv_2507_23716.inner_multiLayerSandwichOp` and
  `Papers.arxiv_2507_23716.card_multiLayerIndex`: exact expansion of any `t`-layer Sandwich
  operator into `2^t` terms (`main.tex:210`).
-/

public section

namespace Papers.arxiv_2507_23716

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Two-Layer Sandwich Operator (`main.tex:91, 204-210`) -/

/-- The general two-layer Sandwich operator `V₀ R_ψ^{φ₁} V₁ R_ψ^{φ₂} V₂` (`main.tex:204`). -/
noncomputable def twoLayerSandwichOp (V₀ V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1)
    (φ₁ φ₂ : ℝ) : H ≃ₗᵢ[ℂ] H :=
  V₂.trans ((sprotisOp ψ hψ φ₂).trans (V₁.trans ((sprotisOp ψ hψ φ₁).trans V₀)))

/-- Action of `twoLayerSandwichOp`. -/
theorem twoLayerSandwichOp_apply (V₀ V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1)
    (φ₁ φ₂ : ℝ) (v : H) :
    twoLayerSandwichOp V₀ V₁ V₂ ψ hψ φ₁ φ₂ v =
      V₀ (sprotisOp ψ hψ φ₁ (V₁ (sprotisOp ψ hψ φ₂ (V₂ v)))) := by
  rfl

/-- Power two-layer Sandwich operator `U^a R_ψ^{φ₁} U^b R_ψ^{φ₂} U^c` (`main.tex:91, 204`). -/
noncomputable def twoLayerSandwichPowOp (U : H ≃ₗᵢ[ℂ] H) (a b c : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1)
    (φ₁ φ₂ : ℝ) : H ≃ₗᵢ[ℂ] H :=
  twoLayerSandwichOp (U ^ a) (U ^ b) (U ^ c) ψ hψ φ₁ φ₂

/-- Exact 4-term inner product expansion of the general two-layer Sandwich operator
(`main.tex:206-208`). -/
theorem inner_twoLayerSandwichOp (V₀ V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ₁ φ₂ : ℝ) :
    ⟪ψ, twoLayerSandwichOp V₀ V₁ V₂ ψ hψ φ₁ φ₂ ψ⟫_ℂ =
      ⟪ψ, V₀ (V₁ (V₂ ψ))⟫_ℂ +
        sprotisPhase φ₁ * ⟪ψ, V₀ ψ⟫_ℂ * ⟪ψ, V₁ (V₂ ψ)⟫_ℂ +
        sprotisPhase φ₂ * ⟪ψ, V₀ (V₁ ψ)⟫_ℂ * ⟪ψ, V₂ ψ⟫_ℂ +
        sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, V₀ ψ⟫_ℂ * ⟪ψ, V₁ ψ⟫_ℂ * ⟪ψ, V₂ ψ⟫_ℂ := by
  simp only [twoLayerSandwichOp_apply, sprotisOp_apply, map_add, map_smul, inner_add_right,
    inner_smul_right]
  ring

/-- Polar 4-term amplitude expansion of `U^a R_ψ^{φ₁} U^b R_ψ^{φ₂} U^c` (`main.tex:206-208`,
Eq. 208):
`|⟨ψ | U^a R_ψ^{φ₁} U^b R_ψ^{φ₂} U^c | ψ⟩| =
 |r_{a+b+c} e^{i θ_{a+b+c}} + Φ₁ r_a r_{b+c} e^{i(θ_a + θ_{b+c})}
  + Φ₂ r_{a+b} r_c e^{i(θ_{a+b} + θ_c)} + Φ₁ Φ₂ r_a r_b r_c e^{i(θ_a + θ_b + θ_c)}|`. -/
theorem norm_inner_twoLayerSandwichPowOp (U : H ≃ₗᵢ[ℂ] H) (a b c : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1)
    (φ₁ φ₂ : ℝ) :
    ‖⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ‖ =
      ‖(overlapMod U ψ (a + b + c) : ℂ) *
            Complex.exp (Complex.I * (overlapArg U ψ (a + b + c) : ℂ)) +
          sprotisPhase φ₁ * (overlapMod U ψ a : ℂ) * (overlapMod U ψ (b + c) : ℂ) *
            Complex.exp (Complex.I * ((overlapArg U ψ a + overlapArg U ψ (b + c) : ℝ) : ℂ)) +
          sprotisPhase φ₂ * (overlapMod U ψ (a + b) : ℂ) * (overlapMod U ψ c : ℂ) *
            Complex.exp (Complex.I * ((overlapArg U ψ (a + b) + overlapArg U ψ c : ℝ) : ℂ)) +
          sprotisPhase φ₁ * sprotisPhase φ₂ * (overlapMod U ψ a : ℂ) * (overlapMod U ψ b : ℂ) *
            (overlapMod U ψ c : ℂ) *
            Complex.exp
              (Complex.I *
                ((overlapArg U ψ a + overlapArg U ψ b + overlapArg U ψ c : ℝ) : ℂ))‖ := by
  have h1 : ⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ =
      ⟪ψ, (U ^ (a + b + c)) ψ⟫_ℂ +
        sprotisPhase φ₁ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ (b + c)) ψ⟫_ℂ +
        sprotisPhase φ₂ * ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ * ⟪ψ, (U ^ c) ψ⟫_ℂ +
        sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ *
          ⟪ψ, (U ^ c) ψ⟫_ℂ := by
    rw [twoLayerSandwichPowOp, inner_twoLayerSandwichOp]
    have hab : (U ^ a) ((U ^ b) ψ) = (U ^ (a + b)) ψ := by rw [pow_add]; rfl
    have hbc : (U ^ b) ((U ^ c) ψ) = (U ^ (b + c)) ψ := by rw [pow_add]; rfl
    have habc : (U ^ a) ((U ^ b) ((U ^ c) ψ)) = (U ^ (a + b + c)) ψ := by
      rw [pow_add, pow_add]; rfl
    rw [habc, hab, hbc]
  rw [h1]
  congr 1
  simp only [← overlapMod_mul_exp_arg]
  have he1 :
      Complex.exp (Complex.I * ((overlapArg U ψ a + overlapArg U ψ (b + c) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (overlapArg U ψ a : ℂ)) *
          Complex.exp (Complex.I * (overlapArg U ψ (b + c) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 :
      Complex.exp (Complex.I * ((overlapArg U ψ (a + b) + overlapArg U ψ c : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (overlapArg U ψ (a + b) : ℂ)) *
          Complex.exp (Complex.I * (overlapArg U ψ c : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he3 :
      Complex.exp
          (Complex.I * ((overlapArg U ψ a + overlapArg U ψ b + overlapArg U ψ c : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (overlapArg U ψ a : ℂ)) *
          Complex.exp (Complex.I * (overlapArg U ψ b : ℂ)) *
          Complex.exp (Complex.I * (overlapArg U ψ c : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [he1, he2, he3]
  ring

/-- Shunting bound for the two-layer Sandwich test (`main.tex:210`):
if the intermediate overlap `r_{b+c} = |⟨ψ | U^{b+c} | ψ⟩|` satisfies `r_{b+c} ≤ δ`, then
omitting the `r_{b+c}` term changes the measured two-layer amplitude by at most
`2 |sin φ₁| r_a δ ≤ 2 δ`, eliminating sensitivity to the ill-conditioned phase `θ_{b+c}`. -/
theorem twoLayerSandwich_shunt_bound (U : H ≃ₗᵢ[ℂ] H) (a b c : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1)
    (φ₁ φ₂ : ℝ) {δ : ℝ} (hδ : overlapMod U ψ (b + c) ≤ δ) :
    |‖⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ‖ -
        ‖⟪ψ, (U ^ (a + b + c)) ψ⟫_ℂ +
          sprotisPhase φ₂ * ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ * ⟪ψ, (U ^ c) ψ⟫_ℂ +
          sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ *
            ⟪ψ, (U ^ c) ψ⟫_ℂ‖| ≤
      2 * |Real.sin φ₁| * overlapMod U ψ a * δ ∧
      2 * |Real.sin φ₁| * overlapMod U ψ a * δ ≤ 2 * δ := by
  have hexpand : ⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ -
      (⟪ψ, (U ^ (a + b + c)) ψ⟫_ℂ +
        sprotisPhase φ₂ * ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ * ⟪ψ, (U ^ c) ψ⟫_ℂ +
        sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ *
          ⟪ψ, (U ^ c) ψ⟫_ℂ) =
      sprotisPhase φ₁ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ (b + c)) ψ⟫_ℂ := by
    rw [twoLayerSandwichPowOp, inner_twoLayerSandwichOp]
    have hab : (U ^ a) ((U ^ b) ψ) = (U ^ (a + b)) ψ := by rw [pow_add]; rfl
    have hbc : (U ^ b) ((U ^ c) ψ) = (U ^ (b + c)) ψ := by rw [pow_add]; rfl
    have habc : (U ^ a) ((U ^ b) ((U ^ c) ψ)) = (U ^ (a + b + c)) ψ := by
      rw [pow_add, pow_add]; rfl
    rw [habc, hab, hbc]
    ring
  have h1 :
      |‖⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ‖ -
          ‖⟪ψ, (U ^ (a + b + c)) ψ⟫_ℂ +
            sprotisPhase φ₂ * ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ * ⟪ψ, (U ^ c) ψ⟫_ℂ +
            sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ *
              ⟪ψ, (U ^ c) ψ⟫_ℂ‖| ≤
        2 * |Real.sin φ₁| * overlapMod U ψ a * δ := by
    calc
      _ ≤ ‖⟪ψ, twoLayerSandwichPowOp U a b c ψ hψ φ₁ φ₂ ψ⟫_ℂ -
            (⟪ψ, (U ^ (a + b + c)) ψ⟫_ℂ +
              sprotisPhase φ₂ * ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ * ⟪ψ, (U ^ c) ψ⟫_ℂ +
              sprotisPhase φ₁ * sprotisPhase φ₂ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ *
                ⟪ψ, (U ^ c) ψ⟫_ℂ)‖ := abs_norm_sub_norm_le _ _
      _ = ‖sprotisPhase φ₁ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ (b + c)) ψ⟫_ℂ‖ := by rw [hexpand]
      _ = 2 * |Real.sin φ₁| * overlapMod U ψ a * overlapMod U ψ (b + c) := by
          have hnorm : ∀ m, ‖⟪ψ, (U ^ m) ψ⟫_ℂ‖ = overlapMod U ψ m := fun m ↦ by
            rw [← overlapMod_mul_exp_arg U ψ m, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (overlapMod_nonneg U ψ m), mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [norm_mul, norm_mul, norm_sprotisPhase, hnorm a, hnorm (b + c)]
      _ ≤ 2 * |Real.sin φ₁| * overlapMod U ψ a * δ := by
          exact mul_le_mul_of_nonneg_left hδ
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (overlapMod_nonneg U ψ a))
  have h2 : 2 * |Real.sin φ₁| * overlapMod U ψ a * δ ≤ 2 * δ := by
    have hδ0 : 0 ≤ δ := le_trans (overlapMod_nonneg U ψ (b + c)) hδ
    have hsin : |Real.sin φ₁| ≤ 1 := Real.abs_sin_le_one φ₁
    have hra : overlapMod U ψ a ≤ 1 := overlapMod_le_one U hψ a
    have hra0 : 0 ≤ overlapMod U ψ a := overlapMod_nonneg U ψ a
    have hprod : |Real.sin φ₁| * overlapMod U ψ a ≤ 1 := by nlinarith [abs_nonneg (Real.sin φ₁)]
    nlinarith
  exact ⟨h1, h2⟩

/-! ### General `t`-Layer Sandwich Operator and Exact `2^t`-Term Expansion (`main.tex:210`) -/

/-- General `t`-layer Sandwich operator `V₀ R_ψ^{φ₀} V₁ ⋯ R_ψ^{φ_{t-1}} V_t` (`main.tex:210`). -/
noncomputable def multiLayerSandwichOp :
    (t : ℕ) → (Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) → (Fin t → ℝ) → (ψ : H) → ‖ψ‖ = 1 → (H ≃ₗᵢ[ℂ] H)
  | 0, V, _, _, _ => V 0
  | t + 1, V, φ, ψ, hψ =>
    (multiLayerSandwichOp t (fun i ↦ V i.succ) (fun i ↦ φ i.succ) ψ hψ).trans
      ((sprotisOp ψ hψ (φ 0)).trans (V 0))

private theorem multiLayerSandwichOp_comp_left (U₀ : H ≃ₗᵢ[ℂ] H) (t : ℕ)
    (V : Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) (φ : Fin t → ℝ) (ψ : H) (hψ : ‖ψ‖ = 1) :
    (multiLayerSandwichOp t V φ ψ hψ).trans U₀ =
      multiLayerSandwichOp t (Fin.cons ((V 0).trans U₀) (fun i ↦ V i.succ)) φ ψ hψ := by
  cases t with
  | zero =>
    ext v; simp [multiLayerSandwichOp]
  | succ t =>
    ext v
    simp only [multiLayerSandwichOp, LinearIsometryEquiv.trans_apply, Fin.cons_zero, Fin.cons_succ]

/-- The `b`-th summand (`b : Fin t → Bool`) in the `2^t`-term expansion of a `t`-layer Sandwich
operator: `b j = true` selects `Φ(φ_j) |ψ⟩⟨ψ|` at layer `j`, while `b j = false` selects the
identity `I` and composes the adjacent unitaries. -/
noncomputable def multiLayerTerm :
    (t : ℕ) → (Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) → (Fin t → ℝ) → H → (Fin t → Bool) → ℂ
  | 0, V, _, ψ, _ => ⟪ψ, V 0 ψ⟫_ℂ
  | t + 1, V, φ, ψ, b =>
    if b 0 then
      sprotisPhase (φ 0) * ⟪ψ, V 0 ψ⟫_ℂ *
        multiLayerTerm t (fun i ↦ V i.succ) (fun i ↦ φ i.succ) ψ (Fin.tail b)
    else
      multiLayerTerm t (Fin.cons ((V 1).trans (V 0)) (fun i ↦ V i.succ.succ))
        (fun i ↦ φ i.succ) ψ (Fin.tail b)

/-- The index set `Fin t → Bool` of the `t`-layer expansion has cardinality `2^t`
(`main.tex:210`). -/
theorem card_multiLayerIndex (t : ℕ) : Fintype.card (Fin t → Bool) = 2 ^ t := by
  simp

/-- Exact `2^t`-term expansion of any `t`-layer Sandwich operator (`main.tex:210`):
`⟨ψ | V₀ R_ψ^{φ₀} V₁ ⋯ R_ψ^{φ_{t-1}} V_t | ψ⟩ = ∑_{b : Fin t → Bool} multiLayerTerm t V φ ψ b`. -/
theorem inner_multiLayerSandwichOp (t : ℕ) (V : Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) (φ : Fin t → ℝ)
    (ψ : H) (hψ : ‖ψ‖ = 1) :
    ⟪ψ, multiLayerSandwichOp t V φ ψ hψ ψ⟫_ℂ =
      ∑ b : Fin t → Bool, multiLayerTerm t V φ ψ b := by
  induction t with
  | zero =>
    simp [multiLayerSandwichOp, multiLayerTerm]
  | succ t ih =>
    let W := multiLayerSandwichOp t (fun i ↦ V i.succ) (fun i ↦ φ i.succ) ψ hψ
    have hsplit :
        ⟪ψ, multiLayerSandwichOp (t + 1) V φ ψ hψ ψ⟫_ℂ =
          ⟪ψ, (W.trans (V 0)) ψ⟫_ℂ + sprotisPhase (φ 0) * ⟪ψ, V 0 ψ⟫_ℂ * ⟪ψ, W ψ⟫_ℂ := by
      have hop : multiLayerSandwichOp (t + 1) V φ ψ hψ = sandwichOp (V 0) W ψ hψ (φ 0) := by
        rw [sandwichOp_eq_trans]; rfl
      rw [hop]
      exact inner_sandwichOp (V 0) W ψ hψ (φ 0)
    have hleft :
        ⟪ψ, (W.trans (V 0)) ψ⟫_ℂ =
          ∑ b' : Fin t → Bool,
            multiLayerTerm t (Fin.cons ((V 1).trans (V 0)) (fun i ↦ V i.succ.succ))
              (fun i ↦ φ i.succ) ψ b' := by
      have hcomp := multiLayerSandwichOp_comp_left (V 0) t (fun i ↦ V i.succ) (fun i ↦ φ i.succ)
        ψ hψ
      change ⟪ψ, ((multiLayerSandwichOp t (fun i ↦ V i.succ) (fun i ↦ φ i.succ) ψ hψ).trans
        (V 0)) ψ⟫_ℂ = _
      rw [hcomp]
      simpa [Fin.succ_zero_eq_one] using
        ih (Fin.cons ((V 1).trans (V 0)) (fun i ↦ V i.succ.succ)) (fun i ↦ φ i.succ)
    have hright :
        sprotisPhase (φ 0) * ⟪ψ, V 0 ψ⟫_ℂ * ⟪ψ, W ψ⟫_ℂ =
          ∑ b' : Fin t → Bool,
            sprotisPhase (φ 0) * ⟪ψ, V 0 ψ⟫_ℂ *
              multiLayerTerm t (fun i ↦ V i.succ) (fun i ↦ φ i.succ) ψ b' := by
      rw [ih (fun i ↦ V i.succ) (fun i ↦ φ i.succ), Finset.mul_sum]
    rw [hsplit, hleft, hright]
    let e : (Bool × (Fin t → Bool)) ≃ (Fin (t + 1) → Bool) :=
      { toFun p := Fin.cons (α := fun _ ↦ Bool) p.1 p.2
        invFun k := (k 0, Fin.tail k)
        left_inv p := by ext <;> simp
        right_inv k := by ext i; exact Fin.cons_self_tail k ▸ rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Equiv.coe_fn_mk, multiLayerTerm, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      Bool.false_eq_true]
    ring

end Papers.arxiv_2507_23716

end
