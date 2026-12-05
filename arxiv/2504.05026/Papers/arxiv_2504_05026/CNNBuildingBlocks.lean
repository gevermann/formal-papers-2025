module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.CNNArchitecture

import Mathlib.Analysis.Calculus.Taylor

/-!
# CNN Expressivity Building Blocks: Identity, Maximum, Multiplication, and Linear Composition

This module formalizes the universal approximation building blocks from Appendix A of
Martin Eigel, Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for
high-dimensional parametric obstacle problems* (`arXiv:2504.05026v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `exists_cnn_approx_id`: fixed-size `1 × 1` CNN approximation of the identity map on
  `GridTensor C H W` via `x = max x 0 - max (-x) 0`.
* `exists_cnn_approx_max`: 9-parameter `1 × 1` CNN
  approximation of `(u, φ) ↦ max u φ` on `[-M, M]^{2 × n × n}` using 2 hidden channels.
* `exists_cnn_approx_mul`: 17-parameter `1 × 1` CNN approximation of `(u, v) ↦ u * v` on
  `[-M, M]^{2 × H × W}` via symmetric second-order finite differences around `x₀`.
* `exists_cnn_approx_comp`: compact-box composition lemma (`[JMLR:v24:23-0421, Lemma 20]`).
* `exists_cnn_approx_iter`: **linear-complexity** `m`-fold iterated composition via boundary
  `lastLayerParamCount` splicing, yielding `Ψ.paramCount ≤ 4 * C_step * m` (`1 ≤ m`) with
  `C_step` independent of `M, ε, m`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05026

/-! ### 1. Identity, Maximum, and Multiplication Building Blocks -/

section BasicBuildingBlocks

private def idLeftLayer (C : ℕ) (α₁ β₁ : ℝ) : Conv2DLayer C (C + C) 1 1 1 0 where
  weight co ci _ _ :=
    Fin.addCases (fun co₁ ↦ if co₁ = ci then α₁ else 0)
      (fun co₂ ↦ if co₂ = ci then -α₁ else 0) co
  bias _ := β₁

private def idRightLayer (C : ℕ) (α₂ : ℝ) : Conv2DLayer (C + C) C 1 1 1 0 where
  weight co ci _ _ :=
    Fin.addCases (fun ci₁ ↦ if co = ci₁ then α₂ else 0)
      (fun ci₂ ↦ if co = ci₂ then -α₂ else 0) ci
  bias _ := 0

private lemma idRightLayer_bias_zero (C : ℕ) (α₂ : ℝ) (c : Fin C) :
    (idRightLayer C α₂).bias c = 0 := rfl

/-- Explicit 2-layer `1 × 1` network approximating the identity map on `C` channels using
`t = max t 0 - max (-t) 0`. -/
private def idApproxNet (C : ℕ) (α₁ β₁ α₂ : ℝ) : Conv2DNet C C :=
  .cons (idLeftLayer C α₁ β₁) (.linear (idRightLayer C α₂))

private lemma paramCount_idApproxNet (C : ℕ) (α₁ β₁ α₂ : ℝ) :
    (idApproxNet C α₁ β₁ α₂).paramCount = 4 * C ^ 2 + 3 * C := by
  simp only [idApproxNet, Conv2DNet.paramCount_cons, Conv2DNet.paramCount_linear,
    Conv2DLayer.paramCount_eq]
  ring

private lemma realize_idApproxNet (τ : ℝ → ℝ) {C H W : ℕ} (α₁ β₁ α₂ : ℝ)
    (x : GridTensor C H W) (c : Fin C) (i : Fin H) (j : Fin W) :
    (idApproxNet C α₁ β₁ α₂).realize τ x c i j =
      α₂ * τ (α₁ * x c i j + β₁) - α₂ * τ (α₁ * (-x c i j) + β₁) := by
  simp only [idApproxNet, idLeftLayer, idRightLayer, Conv2DNet.realize_cons,
    Conv2DNet.realize_linear, Conv2DLayer.eval_1x1, GridTensor.actTensor_apply,
    Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_add]
  have h1 : (∑ ci₁ : Fin C, (if c = ci₁ then α₂ else 0) *
      τ (β₁ + ∑ ci : Fin C, (if ci₁ = ci then α₁ else 0) * x ci i j)) =
      α₂ * τ (α₁ * x c i j + β₁) := by
    rw [Finset.sum_eq_single c]
    · simp [add_comm]
    · intro b _ hb; simp [hb.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have h2 : (∑ ci₂ : Fin C, (if c = ci₂ then -α₂ else 0) *
      τ (β₁ + ∑ ci : Fin C, (if ci₂ = ci then -α₁ else 0) * x ci i j)) =
      -(α₂ * τ (α₁ * (-x c i j) + β₁)) := by
    rw [Finset.sum_eq_single c]
    · simp [add_comm]
    · intro b _ hb; simp [hb.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [h1, h2, sub_eq_add_neg]

private lemma idApprox_supNorm_sub_le {τ : ℝ → ℝ} {α₁ β₁ α₂ β₂ δ : ℝ}
    (happrox : ∀ t : ℝ, |α₂ * τ (α₁ * t + β₁) + β₂ - max t 0| ≤ δ / 2)
    {C H W : ℕ} (hδ : 0 ≤ δ) (x : GridTensor C H W) :
    ((idApproxNet C α₁ β₁ α₂).realize τ x - x).supNorm ≤ δ := by
  rw [GridTensor.supNorm_sub_le_iff hδ]
  intro c i j
  rw [realize_idApproxNet]
  have hid : x c i j = max (x c i j) 0 - max (-x c i j) 0 := by
    rcases le_total 0 (x c i j) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have h1 := happrox (x c i j)
  have h2 := happrox (-x c i j)
  have hdiff : α₂ * τ (α₁ * x c i j + β₁) - α₂ * τ (α₁ * (-x c i j) + β₁) - x c i j =
      (α₂ * τ (α₁ * x c i j + β₁) + β₂ - max (x c i j) 0) -
        (α₂ * τ (α₁ * (-x c i j) + β₁) + β₂ - max (-x c i j) 0) := by
    linarith [hid]
  rw [hdiff]
  calc
    |(α₂ * τ (α₁ * x c i j + β₁) + β₂ - max (x c i j) 0) -
        (α₂ * τ (α₁ * (-x c i j) + β₁) + β₂ - max (-x c i j) 0)|
      ≤ |α₂ * τ (α₁ * x c i j + β₁) + β₂ - max (x c i j) 0| +
          |α₂ * τ (α₁ * (-x c i j) + β₁) + β₂ - max (-x c i j) 0| := abs_sub _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := add_halves δ

/-- Fixed-size `1 × 1` CNN approximation of the identity map on `GridTensor C H W`. -/
theorem exists_cnn_approx_id {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) (C : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : Conv2DNet C C,
      Ψ.paramCount = 4 * C ^ 2 + 3 * C ∧
      Ψ.IsPointwise ∧
      Ψ.depth = 2 ∧
      ∀ {H W : ℕ} (x : GridTensor C H W), (Ψ.realize τ x - x).supNorm ≤ ε := by
  obtain ⟨α₁, β₁, α₂, β₂, happrox⟩ := hτ.2 (ε / 2) (half_pos hε)
  refine ⟨idApproxNet C α₁ β₁ α₂, paramCount_idApproxNet C α₁ β₁ α₂, ?_, rfl,
    fun x ↦ idApprox_supNorm_sub_le happrox hε.le x⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- First `1 × 1` layer `(2 → 2)` mapping `(u, φ) ↦ (α₁ (u - φ) + β₁, α₁ (φ + M) + β₁)`. -/
private def maxApproxLayer1 (α₁ β₁ M : ℝ) : Conv2DLayer 2 2 1 1 1 0 where
  weight co ci _ _ :=
    match co.1, ci.1 with
    | 0, 0 => α₁
    | 0, 1 => -α₁
    | 1, 1 => α₁
    | _, _ => 0
  bias co := if co.1 = 0 then β₁ else α₁ * M + β₁

/-- Second `1 × 1` layer `(2 → 1)` summing both hidden channels with bias `2 * β₂ - M`. -/
private def maxApproxLayer2 (α₂ β₂ M : ℝ) : Conv2DLayer 2 1 1 1 1 0 where
  weight _ _ _ _ := α₂
  bias _ := 2 * β₂ - M

/-- Explicit 2-layer `1 × 1` network with 2 hidden channels and 9 parameters approximating
`(u, φ) ↦ max u φ` on `[-M, M]^{2 × n × n}` via
`max u φ = max (u - φ) 0 + max (φ + M) 0 - M`. -/
private def maxApproxNet (α₁ β₁ α₂ β₂ M : ℝ) : Conv2DNet 2 1 :=
  .cons (maxApproxLayer1 α₁ β₁ M) (.linear (maxApproxLayer2 α₂ β₂ M))

private lemma realize_maxApproxNet (τ : ℝ → ℝ) {n : ℕ} (α₁ β₁ α₂ β₂ M : ℝ)
    (u φ : GridTensor 1 n n) (i j : Fin n) :
    (maxApproxNet α₁ β₁ α₂ β₂ M).realize τ (u.concat φ) 0 i j =
      (α₂ * τ (α₁ * (u 0 i j - φ 0 i j) + β₁) + β₂) +
      (α₂ * τ (α₁ * (φ 0 i j + M) + β₁) + β₂) - M := by
  simp only [maxApproxNet, maxApproxLayer1, maxApproxLayer2, Conv2DNet.realize_cons,
    Conv2DNet.realize_linear, Conv2DLayer.eval_1x1, GridTensor.actTensor_apply, Fin.sum_univ_two,
    Fin.isValue, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  have hc0 : (u.concat φ) (0 : Fin 2) i j = u 0 i j := u.concat_inl φ 0 i j
  have hc1 : (u.concat φ) (1 : Fin 2) i j = φ 0 i j := u.concat_inr φ 0 i j
  rw [hc0, hc1]
  ring_nf

private lemma maxApproxNet_supNorm_sub_le {τ : ℝ → ℝ} {α₁ β₁ α₂ β₂ M ε : ℝ}
    (hε : 0 < ε) (hM : 0 < M)
    (happrox : ∀ t : ℝ, |α₂ * τ (α₁ * t + β₁) + β₂ - max t 0| ≤ ε / 2)
    {n : ℕ} (u φ : GridTensor 1 n n) (hφ : φ.inBox M) :
    (((maxApproxNet α₁ β₁ α₂ β₂ M).realize τ (u.concat φ)) -
      (fun (_ : Fin 1) i j ↦ max (u 0 i j) (φ 0 i j))).supNorm ≤ ε := by
  have hsup : φ.supNorm ≤ M := (GridTensor.inBox_iff_supNorm_le hM.le φ).mp hφ
  rw [GridTensor.supNorm_sub_le_iff hε.le]
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [realize_maxApproxNet]
  have hφ_abs : |φ 0 i j| ≤ M := (GridTensor.abs_le_supNorm φ 0 i j).trans hsup
  have hφ_nonneg : 0 ≤ φ 0 i j + M := by
    have hbox := abs_le.mp hφ_abs
    linarith
  have hid : max (u 0 i j) (φ 0 i j) =
      max (u 0 i j - φ 0 i j) 0 + max (φ 0 i j + M) 0 - M := by
    rw [max_eq_left hφ_nonneg]
    rcases le_total (φ 0 i j) (u 0 i j) with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  have e1 := happrox (u 0 i j - φ 0 i j)
  have e2 := happrox (φ 0 i j + M)
  set a1 := α₂ * τ (α₁ * (u 0 i j - φ 0 i j) + β₁) + β₂ - max (u 0 i j - φ 0 i j) 0
  set a2 := α₂ * τ (α₁ * (φ 0 i j + M) + β₁) + β₂ - max (φ 0 i j + M) 0
  have hdiff :
      (α₂ * τ (α₁ * (u 0 i j - φ 0 i j) + β₁) + β₂) +
      (α₂ * τ (α₁ * (φ 0 i j + M) + β₁) + β₂) - M - max (u 0 i j) (φ 0 i j) = a1 + a2 := by
    dsimp only [a1, a2]
    rw [hid]
    ring
  rw [hdiff]
  calc
    |a1 + a2| ≤ |a1| + |a2| := abs_add_le a1 a2
    _ ≤ ε / 2 + ε / 2 := add_le_add e1 e2
    _ = ε := add_halves ε

/-- **Lemma 3**: For any `ε, M > 0` and `n ∈ ℕ`, there
exists a 2-layer `1 × 1` `Conv2DNet` with 2 hidden channels and 9 trainable parameters
approximating `(u, φ) ↦ max u φ` within `ε` in `supNorm` on `[-M, M]^{2 × n × n}`. -/
theorem exists_cnn_approx_max {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (n : ℕ) :
    ∃ Ψ : Conv2DNet 2 1,
      Ψ.paramCount = 9 ∧
      Ψ.IsPointwise ∧
      Ψ.depth = 2 ∧
      ∀ (u φ : GridTensor 1 n n), u.inBox M → φ.inBox M →
        ((Ψ.realize τ (u.concat φ)) -
          (fun (_ : Fin 1) i j ↦ max (u 0 i j) (φ 0 i j))).supNorm ≤ ε := by
  obtain ⟨α₁, β₁, α₂, β₂, happrox⟩ := hτ.2 (ε / 2) (half_pos hε)
  have hparam : (maxApproxNet α₁ β₁ α₂ β₂ M).paramCount = 9 := by
    simp [maxApproxNet, Conv2DNet.paramCount_cons, Conv2DNet.paramCount_linear,
      Conv2DLayer.paramCount_eq]
  have hpt : (maxApproxNet α₁ β₁ α₂ β₂ M).IsPointwise := by
    dsimp only [maxApproxNet]
    simp only [Conv2DNet.isPointwise_cons, Conv2DNet.isPointwise_linear, and_self]
  refine ⟨maxApproxNet α₁ β₁ α₂ β₂ M, hparam, hpt, rfl, fun u φ _ hφ ↦ ?_⟩
  exact maxApproxNet_supNorm_sub_le hε hM happrox u φ hφ

/-- Explicit two-layer kernel formulation of Lemma `\ref{lemma: CNN max approximation}` with
`L₁ : Conv2DLayer 2 2 1 1 1 0` (`2` hidden channels) and `L₂ : Conv2DLayer 2 1 1 1 1 0`
(`9` parameters total). -/
theorem exists_cnn_approx_max_layers {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (n : ℕ) :
    ∃ (L₁ : Conv2DLayer 2 2 1 1 1 0) (L₂ : Conv2DLayer 2 1 1 1 1 0),
      (Conv2DNet.cons L₁ (.linear L₂)).paramCount = 9 ∧
      ∀ (u φ : GridTensor 1 n n), u.inBox M → φ.inBox M →
        (((Conv2DNet.cons L₁ (.linear L₂)).realize τ (u.concat φ)) -
          (fun (_ : Fin 1) i j ↦ max (u 0 i j) (φ 0 i j))).supNorm ≤ ε := by
  obtain ⟨α₁, β₁, α₂, β₂, happrox⟩ := hτ.2 (ε / 2) (half_pos hε)
  refine ⟨maxApproxLayer1 α₁ β₁ M, maxApproxLayer2 α₂ β₂ M, ?_, fun u φ _ hφ ↦ ?_⟩
  · simp [Conv2DNet.paramCount_cons, Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq]
  · exact maxApproxNet_supNorm_sub_le hε hM happrox u φ hφ

/-- Explicit 2-layer `1 × 1` network with 17 parameters approximating `(u, v) ↦ u * v` via the
symmetric second-order finite difference around `x₀`. -/
private noncomputable def mulApproxNet (x₀ h d₂ : ℝ) : Conv2DNet 2 1 :=
  let L₁ : Conv2DLayer 2 4 1 1 1 0 := {
    weight := fun co ci _ _ ↦
      match co, ci with
      | 0, 0 => h
      | 0, 1 => h
      | 1, 0 => h
      | 1, 1 => -h
      | 2, 0 => -h
      | 2, 1 => h
      | 3, 0 => -h
      | 3, 1 => -h
    bias := fun _ ↦ x₀
  }
  let L₂ : Conv2DLayer 4 1 1 1 1 0 := {
    weight := fun _ ci _ _ ↦
      let c := (4 * h ^ 2 * d₂)⁻¹
      match ci with
      | 0 => c
      | 1 => -c
      | 2 => -c
      | 3 => c
    bias := fun _ ↦ 0
  }
  .cons L₁ (.linear L₂)

private lemma realize_mulApproxNet (τ : ℝ → ℝ) {H W : ℕ} (x₀ h d₂ : ℝ)
    (u v : GridTensor 1 H W) (i : Fin H) (j : Fin W) :
    (mulApproxNet x₀ h d₂).realize τ (u.concat v) 0 i j =
      (τ (x₀ + h * (u 0 i j + v 0 i j)) - τ (x₀ + h * (u 0 i j - v 0 i j)) -
       τ (x₀ + h * (-u 0 i j + v 0 i j)) + τ (x₀ + h * (-u 0 i j - v 0 i j))) /
      (4 * h ^ 2 * d₂) := by
  simp only [mulApproxNet, Conv2DNet.realize_cons, Conv2DNet.realize_linear,
    Conv2DLayer.eval_1x1, GridTensor.actTensor_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    Fin.isValue]
  have hc0 : (u.concat v) (0 : Fin 2) i j = u 0 i j := u.concat_inl v 0 i j
  have hc1 : (u.concat v) (1 : Fin 2) i j = v 0 i j := u.concat_inr v 0 i j
  rw [hc0, hc1]
  have ha0 : x₀ + (h * u 0 i j + h * v 0 i j) = x₀ + h * (u 0 i j + v 0 i j) := by ring
  have ha1 : x₀ + (h * u 0 i j + -h * v 0 i j) = x₀ + h * (u 0 i j - v 0 i j) := by ring
  have ha2 : x₀ + (-h * u 0 i j + h * v 0 i j) = x₀ + h * (-u 0 i j + v 0 i j) := by ring
  have ha3 : x₀ + (-h * u 0 i j + -h * v 0 i j) = x₀ + h * (-u 0 i j - v 0 i j) := by ring
  rw [ha0, ha1, ha2, ha3]
  ring

private lemma taylor2_rem_bound {τ : ℝ → ℝ} {x₀ a b : ℝ} (ha : a < x₀) (hb : x₀ < b)
    (hτ : ContDiffOn ℝ 3 τ (Set.Ioo a b)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z : ℝ, |z| < δ →
      |τ (x₀ + z) - (τ x₀ + z * iteratedDeriv 1 τ x₀ + 2⁻¹ * z ^ 2 * iteratedDeriv 2 τ x₀)| ≤
        η * z ^ 2 := by
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨ha, hb⟩
  have hcd2 : ContDiffOn ℝ 2 τ (Set.Ioo a b) := hτ.of_le (by norm_num)
  have hlo := taylor_isLittleO (convex_Ioo a b) hx₀ hcd2
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀)] at hlo
  have hbound := hlo.bound hη
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hball⟩ := hbound
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hmem : dist (x₀ + z) x₀ < δ := by simpa [Real.dist_eq] using hz
  have h1 := hball hmem
  have htay : taylorWithinEval τ 2 (Set.Ioo a b) x₀ (x₀ + z) =
      τ x₀ + z * iteratedDeriv 1 τ x₀ + 2⁻¹ * z ^ 2 * iteratedDeriv 2 τ x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hcd2At : ContDiffAt ℝ 2 τ x₀ := hcd2.contDiffAt (isOpen_Ioo.mem_nhds hx₀)
    have hd1 : iteratedDerivWithin 1 τ (Set.Ioo a b) x₀ = iteratedDeriv 1 τ x₀ :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        (hcd2At.of_le (by norm_num)) hx₀
    have hd2 : iteratedDerivWithin 2 τ (Set.Ioo a b) x₀ = iteratedDeriv 2 τ x₀ :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hcd2At hx₀
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, add_sub_cancel_left, smul_eq_mul, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat, hd1, hd2]
    ring
  rw [htay] at h1
  simpa [Real.norm_eq_abs, abs_sq] using h1

/-- Fixed-size `1 × 1` CNN approximation of scalar multiplication `(u, v) ↦ u * v` on
`[-M, M]^{2 × H × W}` using `τ''(x₀) ≠ 0` from Assumption `\label{ass: sigma}`. -/
theorem exists_cnn_approx_mul {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (H W : ℕ),
      ∃ Ψ : Conv2DNet 2 1,
        Ψ.paramCount ≤ C ∧
        Ψ.IsPointwise ∧
        Ψ.depth = 2 ∧
        ∀ (u v : GridTensor 1 H W), u.inBox M → v.inBox M →
          ((Ψ.realize τ (u.concat v)) -
            (fun (_ : Fin 1) i j ↦ u 0 i j * v 0 i j)).supNorm ≤ ε := by
  obtain ⟨⟨x₀, a, b, ha, hb, hcd, hd2⟩, _⟩ := hτ
  refine ⟨17, fun M ε hM hε H W ↦ ?_⟩
  set d₂ := iteratedDeriv 2 τ x₀
  have hd2_abs : 0 < |d₂| := abs_pos.mpr hd2
  let η : ℝ := ε * |d₂| / (4 * M ^ 2 + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hrem⟩ := taylor2_rem_bound ha hb hcd hη
  let h : ℝ := min (δ / (4 * M + 1)) 1
  have hh_pos : 0 < h := lt_min (by positivity) zero_lt_one
  have hh_le : h ≤ δ / (4 * M + 1) := min_le_left _ _
  have hparam : (mulApproxNet x₀ h d₂).paramCount ≤ 17 := by
    simp [mulApproxNet, Conv2DNet.paramCount_cons, Conv2DNet.paramCount_linear,
      Conv2DLayer.paramCount_eq]
  have hpt : (mulApproxNet x₀ h d₂).IsPointwise := by
    dsimp only [mulApproxNet]
    simp only [Conv2DNet.isPointwise_cons, Conv2DNet.isPointwise_linear, and_self]
  refine ⟨mulApproxNet x₀ h d₂, hparam, hpt, rfl, fun u v hu hv ↦ ?_⟩
  rw [GridTensor.supNorm_sub_le_iff hε.le]
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [realize_mulApproxNet]
  set u₀ := u 0 i j
  set v₀ := v 0 i j
  have hu₀ : |u₀| ≤ M := hu 0 i j
  have hv₀ : |v₀| ≤ M := hv 0 i j
  have hstep : ∀ s : ℝ, |s| ≤ 2 * M →
      |τ (x₀ + h * s) - (τ x₀ + (h * s) * iteratedDeriv 1 τ x₀ +
        2⁻¹ * (h * s) ^ 2 * d₂)| ≤ η * (2 * M) ^ 2 * h ^ 2 := by
    intro s hs
    have hzs : |h * s| ≤ 2 * M * h := by
      rw [abs_mul, abs_of_pos hh_pos]
      nlinarith
    have hlt : |h * s| < δ := by
      calc
        |h * s| ≤ 2 * M * h := hzs
        _ ≤ 2 * M * (δ / (4 * M + 1)) := by gcongr
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    calc
      |τ (x₀ + h * s) - (τ x₀ + (h * s) * iteratedDeriv 1 τ x₀ + 2⁻¹ * (h * s) ^ 2 * d₂)|
        ≤ η * (h * s) ^ 2 := hrem (h * s) hlt
      _ = η * |h * s| ^ 2 := by rw [sq_abs]
      _ ≤ η * (2 * M * h) ^ 2 := by gcongr
      _ = η * (2 * M) ^ 2 * h ^ 2 := by ring
  have r1 := hstep (u₀ + v₀) (by
    calc |u₀ + v₀| ≤ |u₀| + |v₀| := abs_add_le _ _
      _ ≤ 2 * M := by linarith)
  have r2 := hstep (u₀ - v₀) (by
    calc |u₀ - v₀| ≤ |u₀| + |v₀| := abs_sub _ _
      _ ≤ 2 * M := by linarith)
  have r3 := hstep (-u₀ + v₀) (by
    calc |-u₀ + v₀| ≤ |-u₀| + |v₀| := abs_add_le _ _
      _ = |u₀| + |v₀| := by rw [abs_neg]
      _ ≤ 2 * M := by linarith)
  have r4 := hstep (-u₀ - v₀) (by
    calc |-u₀ - v₀| ≤ |-u₀| + |v₀| := abs_sub _ _
      _ = |u₀| + |v₀| := by rw [abs_neg]
      _ ≤ 2 * M := by linarith)
  set P := fun s : ℝ ↦ τ x₀ + (h * s) * iteratedDeriv 1 τ x₀ + 2⁻¹ * (h * s) ^ 2 * d₂
  have hpoly : P (u₀ + v₀) - P (u₀ - v₀) - P (-u₀ + v₀) + P (-u₀ - v₀) =
      4 * h ^ 2 * d₂ * (u₀ * v₀) := by
    dsimp only [P]
    ring
  set num := (τ (x₀ + h * (u₀ + v₀)) - P (u₀ + v₀)) -
    (τ (x₀ + h * (u₀ - v₀)) - P (u₀ - v₀)) -
    (τ (x₀ + h * (-u₀ + v₀)) - P (-u₀ + v₀)) +
    (τ (x₀ + h * (-u₀ - v₀)) - P (-u₀ - v₀))
  have hnum_eq : τ (x₀ + h * (u₀ + v₀)) - τ (x₀ + h * (u₀ - v₀)) -
      τ (x₀ + h * (-u₀ + v₀)) + τ (x₀ + h * (-u₀ - v₀)) - 4 * h ^ 2 * d₂ * (u₀ * v₀) = num := by
    dsimp only [num]
    linarith [hpoly]
  have hnum_le : |num| ≤ 4 * (η * (2 * M) ^ 2 * h ^ 2) := by
    dsimp only [num]
    set e1 := τ (x₀ + h * (u₀ + v₀)) - P (u₀ + v₀)
    set e2 := τ (x₀ + h * (u₀ - v₀)) - P (u₀ - v₀)
    set e3 := τ (x₀ + h * (-u₀ + v₀)) - P (-u₀ + v₀)
    set e4 := τ (x₀ + h * (-u₀ - v₀)) - P (-u₀ - v₀)
    calc
      |e1 - e2 - e3 + e4| ≤ |e1 - e2 - e3| + |e4| := abs_add_le _ _
      _ ≤ |e1 - e2| + |e3| + |e4| := by gcongr; exact abs_sub _ _
      _ ≤ |e1| + |e2| + |e3| + |e4| := by gcongr; exact abs_sub _ _
      _ ≤ 4 * (η * (2 * M) ^ 2 * h ^ 2) := by linarith
  have hden_ne : 4 * h ^ 2 * d₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh_pos.ne')) hd2
  have hdiv : (τ (x₀ + h * (u₀ + v₀)) - τ (x₀ + h * (u₀ - v₀)) -
      τ (x₀ + h * (-u₀ + v₀)) + τ (x₀ + h * (-u₀ - v₀))) / (4 * h ^ 2 * d₂) - u₀ * v₀ =
      num / (4 * h ^ 2 * d₂) := by
    rw [div_sub' hden_ne, hnum_eq]
  rw [hdiv, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
    abs_of_pos (sq_pos_of_pos hh_pos)]
  calc
    |num| / (4 * h ^ 2 * |d₂|) ≤ (4 * (η * (2 * M) ^ 2 * h ^ 2)) / (4 * h ^ 2 * |d₂|) := by
      gcongr
    _ = η * (4 * M ^ 2) / |d₂| := by
      have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh_pos).ne'
      field_simp [hh2, hd2_abs.ne']
      ring
    _ ≤ ε := by
      rw [div_le_iff₀ hd2_abs]
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε hd2_abs]

end BasicBuildingBlocks

/-! ### 2. Compact Composition and Linear-Complexity Iterated Splicing -/

section CompositionAndIteration

private lemma realize_spliceIdPrepend (τ : ℝ → ℝ) {a cMid cOut H W : ℕ}
    (α₁ β₁ α₂ : ℝ) (Ψ_f : Conv2DNet a cMid) (Ψ_g : Conv2DNet cMid cOut)
    (x : GridTensor a H W) :
    (Conv2DNet.spliceLeft1x1 (idLeftLayer cMid α₁ β₁)
      (Conv2DNet.prependRight1x1ZeroBias (idRightLayer cMid α₂) Ψ_g) Ψ_f).realize τ x =
      Ψ_g.realize τ ((idApproxNet cMid α₁ β₁ α₂).realize τ (Ψ_f.realize τ x)) := by
  rw [Conv2DNet.realize_spliceLeft1x1,
    Conv2DNet.realize_prependRight1x1ZeroBias _ _ (idRightLayer_bias_zero cMid α₂)]
  rfl

/-- **Compact composition approximation with explicit bound (`[JMLR:v24:23-0421, Lemma 20]`)**:
gives `Ψ.paramCount ≤ C_g + (C_g + C_f) + C_f` directly, independent of `M, M_f, ε, H, W`. -/
theorem exists_cnn_approx_comp_le {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ)
    {cIn cMid cOut H W : ℕ} {M M_f : ℝ} (_hM : 0 < M) (_hMf : 0 < M_f)
    {f : GridTensor cIn H W → GridTensor cMid H W}
    {g : GridTensor cMid H W → GridTensor cOut H W}
    (hf_box : ∀ x, x.inBox M → (f x).inBox M_f)
    (hg_cont : ContinuousOn g {y : GridTensor cMid H W | y.inBox (M_f + 1)})
    {C_f C_g : ℕ}
    (hf_approx : ∀ δ > 0, ∃ Ψ_f : Conv2DNet cIn cMid, Ψ_f.paramCount ≤ C_f ∧
      ∀ x, x.inBox M → (Ψ_f.realize τ x - f x).supNorm ≤ δ)
    (hg_approx : ∀ δ > 0, ∃ Ψ_g : Conv2DNet cMid cOut, Ψ_g.paramCount ≤ C_g ∧
      ∀ y, y.inBox (M_f + 1) → (Ψ_g.realize τ y - g y).supNorm ≤ δ) :
    ∀ ε > 0, ∃ Ψ : Conv2DNet cIn cOut,
      Ψ.paramCount ≤ C_g + (C_g + C_f) + C_f ∧
      ∀ x, x.inBox M → (Ψ.realize τ x - g (f x)).supNorm ≤ ε := by
  let K : Set (GridTensor cMid H W) := {y | y.inBox (M_f + 1)}
  have hK_comp : IsCompact K := GridTensor.isCompact_inBox (M_f + 1)
  have hg_uc : UniformContinuousOn g K := hK_comp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := hg_uc (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ₀ / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨Ψ_f, hCf, hΨ_f⟩ := hf_approx δ hδ
  obtain ⟨α₁, β₁, α₂, β₂, happrox_id⟩ := hτ.2 (δ / 2) (half_pos hδ)
  obtain ⟨Ψ_g, hCg, hΨ_g⟩ := hg_approx (ε / 2) (half_pos hε)
  let L_id₁ := idLeftLayer cMid α₁ β₁
  let L_id₂ := idRightLayer cMid α₂
  let Ψ_mid := Conv2DNet.prependRight1x1ZeroBias L_id₂ Ψ_g
  let Ψ := Conv2DNet.spliceLeft1x1 L_id₁ Ψ_mid Ψ_f
  have hΨ_param : Ψ.paramCount ≤ C_g + (C_g + C_f) + C_f := by
    have h1 : Ψ.paramCount ≤ Ψ_f.paramCount + Ψ_f.lastLayerParamCount + Ψ_mid.paramCount :=
      Conv2DNet.paramCount_spliceLeft1x1_le L_id₁ Ψ_mid Ψ_f
    have h2 : Ψ_mid.paramCount ≤ 2 * Ψ_g.paramCount :=
      Conv2DNet.paramCount_prependRight1x1ZeroBias_le L_id₂ Ψ_g
    have h3 := Ψ_f.lastLayerParamCount_le_paramCount
    omega
  refine ⟨Ψ, hΨ_param, fun x hx ↦ ?_⟩
  change ((Conv2DNet.spliceLeft1x1 (idLeftLayer cMid α₁ β₁)
      (Conv2DNet.prependRight1x1ZeroBias (idRightLayer cMid α₂) Ψ_g) Ψ_f).realize τ x -
    g (f x)).supNorm ≤ ε
  rw [realize_spliceIdPrepend]
  set y_f := Ψ_f.realize τ x
  set y_id := (idApproxNet cMid α₁ β₁ α₂).realize τ y_f
  have hyf_close : (y_f - f x).supNorm ≤ δ := hΨ_f x hx
  have hfx_box : (f x).inBox M_f := hf_box x hx
  have hyf_box : y_f.inBox (M_f + 1) := by
    intro c i j
    have h1 : |y_f c i j - f x c i j| ≤ δ :=
      (GridTensor.supNorm_sub_le_iff hδ.le y_f (f x)).mp hyf_close c i j
    have h2 : |f x c i j| ≤ M_f := hfx_box c i j
    have h3 : δ ≤ 1 / 2 := min_le_right _ _
    calc
      |y_f c i j| = |(y_f c i j - f x c i j) + f x c i j| := by ring_nf
      _ ≤ |y_f c i j - f x c i j| + |f x c i j| := abs_add_le _ _
      _ ≤ δ + M_f := add_le_add h1 h2
      _ ≤ M_f + 1 := by linarith
  have hyid_close : (y_id - y_f).supNorm ≤ δ :=
    idApprox_supNorm_sub_le happrox_id hδ.le y_f
  have hyid_box : y_id.inBox (M_f + 1) := by
    intro c i j
    have h1 : |y_id c i j - y_f c i j| ≤ δ :=
      (GridTensor.supNorm_sub_le_iff hδ.le y_id y_f).mp hyid_close c i j
    have h2 : |f x c i j| ≤ M_f := hfx_box c i j
    have h3 : |y_f c i j - f x c i j| ≤ δ :=
      (GridTensor.supNorm_sub_le_iff hδ.le y_f (f x)).mp hyf_close c i j
    have h4 : δ ≤ 1 / 2 := min_le_right _ _
    calc
      |y_id c i j| = |(y_id c i j - y_f c i j) + (y_f c i j - f x c i j) + f x c i j| := by ring_nf
      _ ≤ |(y_id c i j - y_f c i j) + (y_f c i j - f x c i j)| + |f x c i j| := abs_add_le _ _
      _ ≤ |y_id c i j - y_f c i j| + |y_f c i j - f x c i j| + |f x c i j| := by
          gcongr; exact abs_add_le _ _
      _ ≤ δ + δ + M_f := add_le_add (add_le_add h1 h3) h2
      _ ≤ M_f + 1 := by linarith
  have hfx_box1 : (f x).inBox (M_f + 1) := fun c i j ↦ (hfx_box c i j).trans (by linarith)
  have hdist_lt : dist y_id (f x) < δ₀ := by
    rw [dist_eq_norm]
    have htri : ‖y_id - f x‖ ≤ ‖y_id - y_f‖ + ‖y_f - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2δ : δ ≤ δ₀ / 3 := min_le_left _ _
    calc
      ‖y_id - f x‖ ≤ (y_id - y_f).supNorm + (y_f - f x).supNorm := htri
      _ ≤ δ + δ := add_le_add hyid_close hyf_close
      _ ≤ δ₀ / 3 + δ₀ / 3 := add_le_add h2δ h2δ
      _ < δ₀ := by linarith
  have hg_uc_bound : (g y_id - g (f x)).supNorm ≤ ε / 2 := by
    have h := huc y_id hyid_box (f x) hfx_box1 hdist_lt
    rw [dist_eq_norm] at h
    exact h.le
  have hg_approx_bound : (Ψ_g.realize τ y_id - g y_id).supNorm ≤ ε / 2 := hΨ_g y_id hyid_box
  calc
    (Ψ_g.realize τ y_id - g (f x)).supNorm
      = ((Ψ_g.realize τ y_id - g y_id) + (g y_id - g (f x))).supNorm := by ring_nf
    _ ≤ (Ψ_g.realize τ y_id - g y_id).supNorm + (g y_id - g (f x)).supNorm :=
        GridTensor.supNorm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hg_approx_bound hg_uc_bound
    _ = ε := add_halves ε

/-- **Compact composition approximation (`[JMLR:v24:23-0421, Lemma 20]`)**: if `f` and `g` on
compact hypercubes are approximated arbitrarily closely by `Conv2DNet`s of bounded parameter
counts, then `g ∘ f` is approximated within `ε` by a `Conv2DNet` with parameter count bounded
independently of `ε`. -/
theorem exists_cnn_approx_comp {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ)
    {cIn cMid cOut H W : ℕ} {M M_f : ℝ} (hM : 0 < M) (hMf : 0 < M_f)
    {f : GridTensor cIn H W → GridTensor cMid H W}
    {g : GridTensor cMid H W → GridTensor cOut H W}
    (hf_box : ∀ x, x.inBox M → (f x).inBox M_f)
    (hg_cont : ContinuousOn g {y : GridTensor cMid H W | y.inBox (M_f + 1)})
    {C_f C_g : ℕ}
    (hf_approx : ∀ δ > 0, ∃ Ψ_f : Conv2DNet cIn cMid, Ψ_f.paramCount ≤ C_f ∧
      ∀ x, x.inBox M → (Ψ_f.realize τ x - f x).supNorm ≤ δ)
    (hg_approx : ∀ δ > 0, ∃ Ψ_g : Conv2DNet cMid cOut, Ψ_g.paramCount ≤ C_g ∧
      ∀ y, y.inBox (M_f + 1) → (Ψ_g.realize τ y - g y).supNorm ≤ δ) :
    ∃ C_id : ℕ, ∀ ε > 0, ∃ Ψ : Conv2DNet cIn cOut,
      Ψ.paramCount ≤ C_g + C_id + C_f ∧
      ∀ x, x.inBox M → (Ψ.realize τ x - g (f x)).supNorm ≤ ε :=
  ⟨C_g + C_f, exists_cnn_approx_comp_le hτ hM hMf hf_box hg_cont hf_approx hg_approx⟩

/-- **Linear-complexity `m`-fold iteration approximation** (`1 ≤ m`): composing `m` steps of a
continuous map `g` on compact hypercubes yields an approximation CNN `Ψ` whose parameter count
grows **linearly** (`Ψ.paramCount ≤ 4 * C_step * m`), keeping `lastLayerParamCount ≤ 2 * C_step`
via boundary splicing without duplicating earlier layers. -/
theorem exists_cnn_approx_iter {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ)
    {c H W : ℕ} {g : GridTensor c H W → GridTensor c H W} (hg_cont : Continuous g)
    {C_step : ℕ}
    (hg_approx : ∀ (R δ : ℝ), 0 < R → 0 < δ → ∃ Ψ_step : Conv2DNet c c,
      Ψ_step.paramCount ≤ C_step ∧
      ∀ y : GridTensor c H W, y.inBox R → (Ψ_step.realize τ y - g y).supNorm ≤ δ)
    (M_bound : ℕ → ℝ) (hM_pos : ∀ k, 0 < M_bound k)
    (hstep_box : ∀ k (x : GridTensor c H W), x.inBox (M_bound 0) →
      (g^[k] x).inBox (M_bound k)) :
    ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ Ψ : Conv2DNet c c,
      Ψ.paramCount ≤ 4 * C_step * m ∧
      Ψ.lastLayerParamCount ≤ 2 * C_step ∧
      ∀ x : GridTensor c H W, x.inBox (M_bound 0) →
        (Ψ.realize τ x - g^[m] x).supNorm ≤ ε := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro ε hε
      obtain ⟨Ψ₁, hparam, happrox⟩ := hg_approx (M_bound 0) ε (hM_pos 0) hε
      refine ⟨Ψ₁, by omega, (Ψ₁.lastLayerParamCount_le_paramCount.trans hparam).trans (by omega),
        fun x hx ↦ ?_⟩
      simpa only [Nat.zero_add, Function.iterate_one] using happrox x hx
    | succ k' =>
      intro ε hε
      let R_next : ℝ := M_bound (k' + 1) + 1
      have hR_next : 0 < R_next := by linarith [hM_pos (k' + 1)]
      have hK_comp : IsCompact {y : GridTensor c H W | y.inBox R_next} :=
        GridTensor.isCompact_inBox R_next
      have hg_uc : UniformContinuousOn g {y : GridTensor c H W | y.inBox R_next} :=
        hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hg_uc
      obtain ⟨δ₀, hδ₀, huc⟩ := hg_uc (ε / 2) (half_pos hε)
      let δ : ℝ := min (δ₀ / 3) (1 / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
      obtain ⟨Ψ_f, hf_param, hf_last, hΨ_f⟩ := ih (Nat.succ_le_succ (Nat.zero_le _)) δ hδ
      obtain ⟨α₁, β₁, α₂, β₂, happrox_id⟩ := hτ.2 (δ / 2) (half_pos hδ)
      obtain ⟨Ψ_g, hg_param, hΨ_g⟩ := hg_approx R_next (ε / 2) hR_next (half_pos hε)
      let L_id₁ := idLeftLayer c α₁ β₁
      let L_id₂ := idRightLayer c α₂
      let Ψ_mid := Conv2DNet.prependRight1x1ZeroBias L_id₂ Ψ_g
      let Ψ := Conv2DNet.spliceLeft1x1 L_id₁ Ψ_mid Ψ_f
      have hΨ_param : Ψ.paramCount ≤ 4 * C_step * (k' + 1 + 1) := by
        have h1 : Ψ.paramCount ≤ Ψ_f.paramCount + Ψ_f.lastLayerParamCount + Ψ_mid.paramCount :=
          Conv2DNet.paramCount_spliceLeft1x1_le L_id₁ Ψ_mid Ψ_f
        have h2 : Ψ_mid.paramCount ≤ 2 * Ψ_g.paramCount :=
          Conv2DNet.paramCount_prependRight1x1ZeroBias_le L_id₂ Ψ_g
        have hmul : 4 * C_step * (k' + 1 + 1) = 4 * C_step * (k' + 1) + 4 * C_step := by ring
        omega
      have hΨ_last : Ψ.lastLayerParamCount ≤ 2 * C_step := by
        have h1 : Ψ.lastLayerParamCount = Ψ_mid.lastLayerParamCount :=
          Conv2DNet.lastLayerParamCount_spliceLeft1x1 L_id₁ Ψ_mid Ψ_f
        have h2 : Ψ_mid.lastLayerParamCount ≤ 2 * Ψ_g.lastLayerParamCount :=
          Conv2DNet.lastLayerParamCount_prependRight1x1ZeroBias_le L_id₂ Ψ_g
        have h3 := Ψ_g.lastLayerParamCount_le_paramCount
        omega
      refine ⟨Ψ, hΨ_param, hΨ_last, fun x hx ↦ ?_⟩
      change ((Conv2DNet.spliceLeft1x1 (idLeftLayer c α₁ β₁)
          (Conv2DNet.prependRight1x1ZeroBias (idRightLayer c α₂) Ψ_g) Ψ_f).realize τ x -
        g^[k' + 1 + 1] x).supNorm ≤ ε
      rw [realize_spliceIdPrepend, Function.iterate_succ_apply']
      set fx := g^[k' + 1] x
      set y_f := Ψ_f.realize τ x
      set y_id := (idApproxNet c α₁ β₁ α₂).realize τ y_f
      have hyf_close : (y_f - fx).supNorm ≤ δ := hΨ_f x hx
      have hfx_box : fx.inBox (M_bound (k' + 1)) := hstep_box (k' + 1) x hx
      have hyf_box : y_f.inBox R_next := by
        intro ch i j
        have h1 : |y_f ch i j - fx ch i j| ≤ δ :=
          (GridTensor.supNorm_sub_le_iff hδ.le y_f fx).mp hyf_close ch i j
        have h2 : |fx ch i j| ≤ M_bound (k' + 1) := hfx_box ch i j
        have h3 : δ ≤ 1 / 2 := min_le_right _ _
        calc
          |y_f ch i j| = |(y_f ch i j - fx ch i j) + fx ch i j| := by ring_nf
          _ ≤ |y_f ch i j - fx ch i j| + |fx ch i j| := abs_add_le _ _
          _ ≤ δ + M_bound (k' + 1) := add_le_add h1 h2
          _ ≤ R_next := by dsimp [R_next]; linarith
      have hyid_close : (y_id - y_f).supNorm ≤ δ :=
        idApprox_supNorm_sub_le happrox_id hδ.le y_f
      have hyid_box : y_id.inBox R_next := by
        intro ch i j
        have h1 : |y_id ch i j - y_f ch i j| ≤ δ :=
          (GridTensor.supNorm_sub_le_iff hδ.le y_id y_f).mp hyid_close ch i j
        have h2 : |fx ch i j| ≤ M_bound (k' + 1) := hfx_box ch i j
        have h3 : |y_f ch i j - fx ch i j| ≤ δ :=
          (GridTensor.supNorm_sub_le_iff hδ.le y_f fx).mp hyf_close ch i j
        have h4 : δ ≤ 1 / 2 := min_le_right _ _
        calc
          |y_id ch i j| = |(y_id ch i j - y_f ch i j) + (y_f ch i j - fx ch i j) + fx ch i j| := by
              ring_nf
          _ ≤ |(y_id ch i j - y_f ch i j) + (y_f ch i j - fx ch i j)| + |fx ch i j| :=
              abs_add_le _ _
          _ ≤ |y_id ch i j - y_f ch i j| + |y_f ch i j - fx ch i j| + |fx ch i j| := by
              gcongr; exact abs_add_le _ _
          _ ≤ δ + δ + M_bound (k' + 1) := add_le_add (add_le_add h1 h3) h2
          _ ≤ R_next := by dsimp [R_next]; linarith
      have hfx_box1 : fx.inBox R_next :=
        fun ch i j ↦ (hfx_box ch i j).trans (by dsimp [R_next]; linarith)
      have hdist_lt : dist y_id fx < δ₀ := by
        rw [dist_eq_norm]
        have htri : ‖y_id - fx‖ ≤ ‖y_id - y_f‖ + ‖y_f - fx‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2δ : δ ≤ δ₀ / 3 := min_le_left _ _
        calc
          ‖y_id - fx‖ ≤ (y_id - y_f).supNorm + (y_f - fx).supNorm := htri
          _ ≤ δ + δ := add_le_add hyid_close hyf_close
          _ ≤ δ₀ / 3 + δ₀ / 3 := add_le_add h2δ h2δ
          _ < δ₀ := by linarith
      have hg_uc_bound : (g y_id - g fx).supNorm ≤ ε / 2 := by
        have h := huc y_id hyid_box fx hfx_box1 hdist_lt
        rw [dist_eq_norm] at h
        exact h.le
      have hg_approx_bound : (Ψ_g.realize τ y_id - g y_id).supNorm ≤ ε / 2 :=
        hΨ_g y_id hyid_box
      calc
        (Ψ_g.realize τ y_id - g fx).supNorm
          = ((Ψ_g.realize τ y_id - g y_id) + (g y_id - g fx)).supNorm := by ring_nf
        _ ≤ (Ψ_g.realize τ y_id - g y_id).supNorm + (g y_id - g fx).supNorm :=
            GridTensor.supNorm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hg_approx_bound hg_uc_bound
        _ = ε := add_halves ε

end CompositionAndIteration

end Papers.arxiv_2504_05026
