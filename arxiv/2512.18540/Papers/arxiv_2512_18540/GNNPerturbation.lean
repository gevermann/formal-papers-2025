module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18540.GraphNeuralNetwork
public import Papers.arxiv_2512_18540.MatrixElemNorm

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GNN Perturbation Robustness (Lemma 1)

Formalizes the layerwise perturbation factors `gnnLayerDelta`, `gnnLayerRho`, `gnnLayerZeta`,
the multilayer perturbation sum `gnnPerturbSum`, output norm bounds `elemNorm_gnnForward_le`,
the repaired perturbation bound `lemma_1_repaired` for `1 ≤ p ≤ 2` and Lipschitz activation with
`σ 0 = 0`, the 1-layer specialization `lemma_1_one_layer`, and a two-layer non-vacuity witness
from `arXiv:2512.18540v2` (Section 3.2).

## Main declarations

- **Layer perturbation factors**: `gnnLayerDelta`, `gnnLayerDelta_def`, `gnnLayerDelta_nonneg`,
  `gnnLayerRho`, `gnnLayerRho_def`, `gnnLayerRho_nonneg`, `gnnLayerZeta`, `gnnLayerZeta_def`,
  `gnnLayerZeta_nonneg`, `gnnZetaProd`, `gnnZetaProd_def`, `gnnZetaProd_nonneg`, `gnnRhoProd`,
  `gnnRhoProd_def`, `gnnRhoProd_nonneg`, `gnnPerturbSum`, `gnnPerturbSum_def`,
  `gnnPerturbSum_nonneg`.
- **Perturbation bounds**: `gnnLayer_sub_norm_le`, `elemNorm_gnnForward_le`, `lemma_1_repaired`,
  `lemma_1_one_layer`, `fin1Matrix`, `lemma_1_repaired_two_layer_witness`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.2 (Lemma 1 `lemma_1` and its proof): `gnnLayerDelta`,
  `gnnLayerRho`, `gnnLayerZeta`, `gnnPerturbSum`, `elemNorm_gnnForward_le`, `lemma_1_repaired`,
  `lemma_1_one_layer`.
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

open Finset Matrix

/-! ### Perturbation factors and bounds for L-layer GNNs -/

section PerturbationBounds

/-- Single-layer parameter and topology perturbation factor
`Δ_i = ‖ΔS‖ ‖ΔW‖ + ‖ΔS‖ ‖W‖ + ‖ΔB‖ + ‖S‖ ‖ΔW‖`. -/
noncomputable def gnnLayerDelta {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S ΔS : Matrix V V ℝ) (W ΔW ΔB : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  elemNorm p ΔS * elemNorm p ΔW + elemNorm p ΔS * elemNorm p W +
    elemNorm p ΔB + elemNorm p S * elemNorm p ΔW

/-- Definitional equation for `gnnLayerDelta`. -/
theorem gnnLayerDelta_def {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S ΔS : Matrix V V ℝ) (W ΔW ΔB : Matrix (Fin d₁) (Fin d₂) ℝ) :
    gnnLayerDelta p S ΔS W ΔW ΔB =
      elemNorm p ΔS * elemNorm p ΔW + elemNorm p ΔS * elemNorm p W +
        elemNorm p ΔB + elemNorm p S * elemNorm p ΔW := rfl

/-- Nonnegativity of `gnnLayerDelta`. -/
theorem gnnLayerDelta_nonneg {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S ΔS : Matrix V V ℝ) (W ΔW ΔB : Matrix (Fin d₁) (Fin d₂) ℝ) :
    0 ≤ gnnLayerDelta p S ΔS W ΔW ΔB := by
  have h1 := elemNorm_nonneg p S
  have h2 := elemNorm_nonneg p ΔS
  have h3 := elemNorm_nonneg p W
  have h4 := elemNorm_nonneg p ΔW
  have h5 := elemNorm_nonneg p ΔB
  rw [gnnLayerDelta_def]
  positivity

/-- Nominal layer amplification factor `ρ_j = ‖S‖ ‖W‖ + ‖B‖`. -/
noncomputable def gnnLayerRho {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S : Matrix V V ℝ) (W B : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  elemNorm p S * elemNorm p W + elemNorm p B

/-- Definitional equation for `gnnLayerRho`. -/
theorem gnnLayerRho_def {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S : Matrix V V ℝ) (W B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    gnnLayerRho p S W B = elemNorm p S * elemNorm p W + elemNorm p B := rfl

/-- Nonnegativity of `gnnLayerRho`. -/
theorem gnnLayerRho_nonneg {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S : Matrix V V ℝ) (W B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    0 ≤ gnnLayerRho p S W B := by
  have h1 := elemNorm_nonneg p S
  have h2 := elemNorm_nonneg p W
  have h3 := elemNorm_nonneg p B
  rw [gnnLayerRho_def]
  positivity

/-- Perturbed layer amplification factor `ζ_v = ‖S_hat‖ ‖W_hat‖ + ‖B_hat‖`. -/
noncomputable def gnnLayerZeta {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S_hat : Matrix V V ℝ) (W_hat B_hat : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  elemNorm p S_hat * elemNorm p W_hat + elemNorm p B_hat

/-- Definitional equation for `gnnLayerZeta`. -/
theorem gnnLayerZeta_def {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S_hat : Matrix V V ℝ) (W_hat B_hat : Matrix (Fin d₁) (Fin d₂) ℝ) :
    gnnLayerZeta p S_hat W_hat B_hat = elemNorm p S_hat * elemNorm p W_hat + elemNorm p B_hat := rfl

/-- Nonnegativity of `gnnLayerZeta`. -/
theorem gnnLayerZeta_nonneg {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (p : ℝ)
    (S_hat : Matrix V V ℝ) (W_hat B_hat : Matrix (Fin d₁) (Fin d₂) ℝ) :
    0 ≤ gnnLayerZeta p S_hat W_hat B_hat := by
  have h1 := elemNorm_nonneg p S_hat
  have h2 := elemNorm_nonneg p W_hat
  have h3 := elemNorm_nonneg p B_hat
  rw [gnnLayerZeta_def]
  positivity

/-- Product of perturbed layer amplification factors `∏_{k=0}^{L-1} ζ_k`. -/
noncomputable def gnnZetaProd {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F) : ℝ :=
  ∏ k : Fin L, gnnLayerZeta p S_hat (θ_hat.weights k) (θ_hat.biases k)

/-- Definitional equation for `gnnZetaProd`. -/
theorem gnnZetaProd_def {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F) :
    gnnZetaProd p S_hat θ_hat =
      ∏ k : Fin L, gnnLayerZeta p S_hat (θ_hat.weights k) (θ_hat.biases k) := rfl

/-- Nonnegativity of `gnnZetaProd`. -/
theorem gnnZetaProd_nonneg {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F) :
    0 ≤ gnnZetaProd p S_hat θ_hat :=
  Finset.prod_nonneg fun k _ ↦ gnnLayerZeta_nonneg p S_hat (θ_hat.weights k) (θ_hat.biases k)

/-- Product of nominal layer amplification factors `∏_{k=0}^{L-1} ρ_k`. -/
noncomputable def gnnRhoProd {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S : Matrix V V ℝ) (θ : GNNParams L F) : ℝ :=
  ∏ k : Fin L, gnnLayerRho p S (θ.weights k) (θ.biases k)

/-- Definitional equation for `gnnRhoProd`. -/
theorem gnnRhoProd_def {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S : Matrix V V ℝ) (θ : GNNParams L F) :
    gnnRhoProd p S θ =
      ∏ k : Fin L, gnnLayerRho p S (θ.weights k) (θ.biases k) := rfl

/-- Nonnegativity of `gnnRhoProd`. -/
theorem gnnRhoProd_nonneg {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S : Matrix V V ℝ) (θ : GNNParams L F) :
    0 ≤ gnnRhoProd p S θ :=
  Finset.prod_nonneg fun k _ ↦ gnnLayerRho_nonneg p S (θ.weights k) (θ.biases k)

/-- On unperturbed parameters (`S_hat = S`, `θ_hat = θ`), `gnnZetaProd` equals `gnnRhoProd`. -/
theorem gnnZetaProd_eq_gnnRhoProd {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S : Matrix V V ℝ) (θ : GNNParams L F) :
    gnnZetaProd p S θ = gnnRhoProd p S θ := by
  rw [gnnZetaProd_def, gnnRhoProd_def]
  exact Finset.prod_congr rfl fun v _ ↦ by rw [gnnLayerZeta_def, gnnLayerRho_def]

/-- Multilayer perturbation accumulation sum
`∑_{i=0}^{L-1} Δ_i * (∏_{j > i} ρ_j) * (∏_{v < i} ζ_v)`. -/
noncomputable def gnnPerturbSum {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S ΔS S_hat : Matrix V V ℝ) (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ) : ℝ :=
  ∑ i : Fin L,
    gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
      (∏ j : Fin L,
        if i.val < j.val then gnnLayerRho p S (θ.weights j) (θ.biases j) else 1) *
      (∏ v : Fin L,
        if v.val < i.val then
          gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
        else 1)

/-- Definitional equation for `gnnPerturbSum`. -/
theorem gnnPerturbSum_def {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S ΔS S_hat : Matrix V V ℝ) (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ) :
    gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB =
      ∑ i : Fin L,
        gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
          (∏ j : Fin L,
            if i.val < j.val then gnnLayerRho p S (θ.weights j) (θ.biases j) else 1) *
          (∏ v : Fin L,
            if v.val < i.val then
              gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
            else 1) := rfl

/-- Nonnegativity of `gnnPerturbSum`. -/
theorem gnnPerturbSum_nonneg {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (p : ℝ) (S ΔS S_hat : Matrix V V ℝ) (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ) :
    0 ≤ gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB := by
  rw [gnnPerturbSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  refine mul_nonneg (mul_nonneg (gnnLayerDelta_nonneg p _ _ _ _ _)
    (Finset.prod_nonneg fun j _ ↦ ?_)) (Finset.prod_nonneg fun v _ ↦ ?_)
  · split_ifs
    · exact gnnLayerRho_nonneg p _ _ _
    · exact zero_le_one
  · split_ifs
    · exact gnnLayerZeta_nonneg p _ _ _
    · exact zero_le_one

private theorem elemNorm_mul₃_le {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (M₁ : Matrix a b ℝ) (M₂ : Matrix b c ℝ) (M₃ : Matrix c d ℝ) :
    elemNorm p (M₁ * M₂ * M₃) ≤ elemNorm p M₁ * elemNorm p M₂ * elemNorm p M₃ := by
  calc
    elemNorm p (M₁ * M₂ * M₃) ≤ elemNorm p (M₁ * M₂) * elemNorm p M₃ :=
      elemNorm_mul_le_of_le_two hp1 hp2 (M₁ * M₂) M₃
    _ ≤ (elemNorm p M₁ * elemNorm p M₂) * elemNorm p M₃ :=
      mul_le_mul_of_nonneg_right (elemNorm_mul_le_of_le_two hp1 hp2 M₁ M₂)
        (elemNorm_nonneg p M₃)

/-- Single-layer perturbation recurrence for `1 ≤ p ≤ 2`. -/
theorem gnnLayer_sub_norm_le {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ)
    {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (W ΔW W_hat B ΔB B_hat : Matrix (Fin d₁) (Fin d₂) ℝ)
    (hW : W_hat = W + ΔW) (hB : B_hat = B + ΔB)
    (H H_hat : Matrix V (Fin d₁) ℝ) :
    elemNorm p (gnnLayer σ S W B H - gnnLayer σ S_hat W_hat B_hat H_hat) ≤
      L_σ * (gnnLayerRho p S W B * elemNorm p (H - H_hat) +
        gnnLayerDelta p S ΔS W ΔW ΔB * elemNorm p H_hat) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hdiff : (S * H * W + H * B) - (S_hat * H_hat * W_hat + H_hat * B_hat) =
      S * (H - H_hat) * W + (H - H_hat) * B +
        (-(ΔS * H_hat * ΔW) + -(ΔS * H_hat * W) + -(H_hat * ΔB) + -(S * H_hat * ΔW)) := by
    subst hS hW hB
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hinner : elemNorm p ((S * H * W + H * B) - (S_hat * H_hat * W_hat + H_hat * B_hat)) ≤
      gnnLayerRho p S W B * elemNorm p (H - H_hat) +
        gnnLayerDelta p S ΔS W ΔW ΔB * elemNorm p H_hat := by
    rw [hdiff]
    have htri1 := elemNorm_add_le hp1 (S * (H - H_hat) * W + (H - H_hat) * B)
      (-(ΔS * H_hat * ΔW) + -(ΔS * H_hat * W) + -(H_hat * ΔB) + -(S * H_hat * ΔW))
    have htri2 := elemNorm_add_le hp1 (S * (H - H_hat) * W) ((H - H_hat) * B)
    have htri3 := elemNorm_add_le hp1
      (-(ΔS * H_hat * ΔW) + -(ΔS * H_hat * W) + -(H_hat * ΔB)) (-(S * H_hat * ΔW))
    have htri4 := elemNorm_add_le hp1
      (-(ΔS * H_hat * ΔW) + -(ΔS * H_hat * W)) (-(H_hat * ΔB))
    have htri5 := elemNorm_add_le hp1 (-(ΔS * H_hat * ΔW)) (-(ΔS * H_hat * W))
    simp only [elemNorm_neg] at htri1 htri3 htri4 htri5
    have t1 := elemNorm_mul₃_le hp1 hp2 S (H - H_hat) W
    have t2 := elemNorm_mul_le_of_le_two hp1 hp2 (H - H_hat) B
    have t3 := elemNorm_mul₃_le hp1 hp2 ΔS H_hat ΔW
    have t4 := elemNorm_mul₃_le hp1 hp2 ΔS H_hat W
    have t5 := elemNorm_mul_le_of_le_two hp1 hp2 H_hat ΔB
    have t6 := elemNorm_mul₃_le hp1 hp2 S H_hat ΔW
    rw [gnnLayerRho_def, gnnLayerDelta_def]
    linarith
  calc
    elemNorm p (gnnLayer σ S W B H - gnnLayer σ S_hat W_hat B_hat H_hat)
        = elemNorm p ((S * H * W + H * B).map σ - (S_hat * H_hat * W_hat + H_hat * B_hat).map σ) :=
      rfl
    _ ≤ L_σ * elemNorm p ((S * H * W + H * B) - (S_hat * H_hat * W_hat + H_hat * B_hat)) :=
      elemNorm_map_sub_le_of_lipschitz hσ hL hp_pos _ _
    _ ≤ L_σ * (gnnLayerRho p S W B * elemNorm p (H - H_hat) +
          gnnLayerDelta p S ΔS W ΔW ΔB * elemNorm p H_hat) :=
      mul_le_mul_of_nonneg_left hinner hL

private theorem elemNorm_gnnHidden_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ)
    (l : Fin (L + 1)) :
    elemNorm p (gnnHidden σ S_hat θ_hat X l) ≤
      L_σ ^ l.val * elemNorm p X *
        ∏ v : Fin L,
          if v.val < l.val then gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v) else 1 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hσ_abs : ∀ x, |σ x| ≤ L_σ * |x| := fun x ↦ by simpa [hσ0] using hσ x 0
  induction l using Fin.induction with
  | zero => simp
  | succ k ih =>
      rw [gnnHidden_succ]
      set H_hat := gnnHidden σ S_hat θ_hat X k.castSucc
      set W_hat := θ_hat.weights k
      set B_hat := θ_hat.biases k
      have hlayer : elemNorm p (gnnLayer σ S_hat W_hat B_hat H_hat) ≤
          L_σ * gnnLayerZeta p S_hat W_hat B_hat * elemNorm p H_hat := by
        have h1 : elemNorm p (gnnLayer σ S_hat W_hat B_hat H_hat) ≤
            L_σ * elemNorm p (S_hat * H_hat * W_hat + H_hat * B_hat) :=
          elemNorm_map_le_of_abs_le hσ_abs hL hp_pos _
        have h2 : elemNorm p (S_hat * H_hat * W_hat + H_hat * B_hat) ≤
            gnnLayerZeta p S_hat W_hat B_hat * elemNorm p H_hat := by
          have ha := elemNorm_add_le hp1 (S_hat * H_hat * W_hat) (H_hat * B_hat)
          have hb := elemNorm_mul₃_le hp1 hp2 S_hat H_hat W_hat
          have hc := elemNorm_mul_le_of_le_two hp1 hp2 H_hat B_hat
          rw [gnnLayerZeta_def]
          linarith
        calc
          elemNorm p (gnnLayer σ S_hat W_hat B_hat H_hat)
              ≤ L_σ * elemNorm p (S_hat * H_hat * W_hat + H_hat * B_hat) := h1
          _ ≤ L_σ * (gnnLayerZeta p S_hat W_hat B_hat * elemNorm p H_hat) :=
            mul_le_mul_of_nonneg_left h2 hL
          _ = L_σ * gnnLayerZeta p S_hat W_hat B_hat * elemNorm p H_hat := by ring
      have hprod : (∏ v : Fin L,
          if v.val < k.succ.val then
            gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
          else 1) =
          (∏ v : Fin L,
            if v.val < k.castSucc.val then
              gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
            else 1) * gnnLayerZeta p S_hat W_hat B_hat := by
        have hsplit : ∀ v : Fin L,
            (if v.val < k.succ.val then
              gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
            else 1) =
            (if v.val < k.castSucc.val then
              gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
            else 1) *
            (if v = k then gnnLayerZeta p S_hat W_hat B_hat else 1) := by
          intro v
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq,
            Fin.val_fin_lt, Fin.val_inj]
          rcases lt_trichotomy v k with hlt | rfl | hgt
          · have hne : v ≠ k := hlt.ne
            simp [hlt, hne]
          · simp [W_hat, B_hat]
          · have hne : v ≠ k := hgt.ne'
            have hnot : ¬ (v < k) := not_lt_of_gt hgt
            simp [hnot, hne]
        simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, reduceIte]
      have hfactor_nonneg : 0 ≤ L_σ * gnnLayerZeta p S_hat W_hat B_hat :=
        mul_nonneg hL (gnnLayerZeta_nonneg p S_hat W_hat B_hat)
      calc
        elemNorm p (gnnLayer σ S_hat W_hat B_hat H_hat)
            ≤ L_σ * gnnLayerZeta p S_hat W_hat B_hat * elemNorm p H_hat := hlayer
        _ ≤ L_σ * gnnLayerZeta p S_hat W_hat B_hat *
              (L_σ ^ k.castSucc.val * elemNorm p X *
                ∏ v : Fin L,
                  if v.val < k.castSucc.val then
                    gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                  else 1) :=
          mul_le_mul_of_nonneg_left ih hfactor_nonneg
        _ = L_σ ^ k.succ.val * elemNorm p X *
              ((∏ v : Fin L,
                if v.val < k.castSucc.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1) * gnnLayerZeta p S_hat W_hat B_hat) := by
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
          ring
        _ = L_σ ^ k.succ.val * elemNorm p X *
              ∏ v : Fin L,
                if v.val < k.succ.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1 := by
          rw [hprod]

/-- Layerwise norm growth bound for an `L`-layer GNN when `σ 0 = 0` and `1 ≤ p ≤ 2`. -/
theorem elemNorm_gnnForward_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    elemNorm p (gnnForward σ S_hat θ_hat X) ≤
      L_σ ^ L * elemNorm p X * gnnZetaProd p S_hat θ_hat := by
  have h := elemNorm_gnnHidden_le σ hp1 hp2 hL hσ0 hσ S_hat θ_hat X (Fin.last L)
  simpa [gnnForward_def, gnnZetaProd_def] using h

private theorem gnnHidden_sub_norm_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (X : Matrix V (Fin (F 0)) ℝ) (l : Fin (L + 1)) :
    elemNorm p (gnnHidden σ S θ X l - gnnHidden σ S_hat θ_hat X l) ≤
      L_σ ^ l.val * elemNorm p X *
        ∑ i : Fin L,
          if i.val < l.val then
            gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
              (∏ j : Fin L,
                if i.val < j.val ∧ j.val < l.val then
                  gnnLayerRho p S (θ.weights j) (θ.biases j)
                else 1) *
              (∏ v : Fin L,
                if v.val < i.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1)
          else 0 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  induction l using Fin.induction with
  | zero =>
      simp [elemNorm_zero hp_pos.ne']
  | succ k ih =>
      rw [gnnHidden_succ, gnnHidden_succ]
      have hlayer := gnnLayer_sub_norm_le σ hp1 hp2 hL hσ S ΔS S_hat hS
        (θ.weights k) (ΔW k) (θ_hat.weights k)
        (θ.biases k) (ΔB k) (θ_hat.biases k) (hW k) (hB k)
        (gnnHidden σ S θ X k.castSucc) (gnnHidden σ S_hat θ_hat X k.castSucc)
      have hhat := elemNorm_gnnHidden_le σ hp1 hp2 hL hσ0 hσ S_hat θ_hat X k.castSucc
      set ρ_k := gnnLayerRho p S (θ.weights k) (θ.biases k)
      set Δ_k := gnnLayerDelta p S ΔS (θ.weights k) (ΔW k) (ΔB k)
      have hcomb : elemNorm p
          (gnnLayer σ S (θ.weights k) (θ.biases k) (gnnHidden σ S θ X k.castSucc) -
            gnnLayer σ S_hat (θ_hat.weights k) (θ_hat.biases k)
              (gnnHidden σ S_hat θ_hat X k.castSucc)) ≤
          L_σ * (ρ_k * (L_σ ^ k.val * elemNorm p X *
            ∑ i : Fin L,
              if i.val < k.val then
                gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
                  (∏ j : Fin L,
                    if i.val < j.val ∧ j.val < k.val then
                      gnnLayerRho p S (θ.weights j) (θ.biases j)
                    else 1) *
                  (∏ v : Fin L,
                    if v.val < i.val then
                      gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                    else 1)
              else 0) +
            Δ_k * (L_σ ^ k.val * elemNorm p X *
              ∏ v : Fin L,
                if v.val < k.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1)) := by
        simp only [Fin.val_castSucc] at ih hhat
        refine hlayer.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL)
        · exact mul_le_mul_of_nonneg_left ih (gnnLayerRho_nonneg p _ _ _)
        · exact mul_le_mul_of_nonneg_left hhat (gnnLayerDelta_nonneg p _ _ _ _ _)
      refine hcomb.trans_eq ?_
      set term : Fin L → ℝ := fun i ↦
        gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
          (∏ j : Fin L,
            if i.val < j.val ∧ j.val < k.val then
              gnnLayerRho p S (θ.weights j) (θ.biases j)
            else 1) *
          (∏ v : Fin L,
            if v.val < i.val then
              gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
            else 1)
      have hterm_succ : ∀ i : Fin L,
          (if i.val < k.succ.val then
            gnnLayerDelta p S ΔS (θ.weights i) (ΔW i) (ΔB i) *
              (∏ j : Fin L,
                if i.val < j.val ∧ j.val < k.succ.val then
                  gnnLayerRho p S (θ.weights j) (θ.biases j)
                else 1) *
              (∏ v : Fin L,
                if v.val < i.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1)
          else 0) =
          (if i.val < k.val then term i * ρ_k else 0) +
            (if i = k then
              Δ_k * ∏ v : Fin L,
                if v.val < k.val then
                  gnnLayerZeta p S_hat (θ_hat.weights v) (θ_hat.biases v)
                else 1
            else 0) := by
        intro i
        simp only [Fin.val_succ, Nat.lt_succ_iff_lt_or_eq, Fin.val_fin_lt, Fin.val_inj]
        rcases lt_trichotomy i k with hlt | rfl | hgt
        · have hik : i ≠ k := hlt.ne
          have hprod_j : (∏ j : Fin L,
              if i < j ∧ (j < k ∨ j = k) then
                gnnLayerRho p S (θ.weights j) (θ.biases j)
              else 1) =
              (∏ j : Fin L,
                if i < j ∧ j < k then
                  gnnLayerRho p S (θ.weights j) (θ.biases j)
                else 1) * ρ_k := by
            have hj_split : ∀ j : Fin L,
                (if i < j ∧ (j < k ∨ j = k) then
                  gnnLayerRho p S (θ.weights j) (θ.biases j)
                else 1) =
                (if i < j ∧ j < k then
                  gnnLayerRho p S (θ.weights j) (θ.biases j)
                else 1) *
                (if j = k then ρ_k else 1) := by
              intro j
              rcases lt_trichotomy j k with hjlt | rfl | hjgt
              · have hjne : j ≠ k := hjlt.ne
                simp [hjlt, hjne]
              · simp [hlt, ρ_k]
              · have hjne : j ≠ k := hjgt.ne'
                have hjnot : ¬ (j < k) := not_lt_of_gt hjgt
                simp [hjnot, hjne]
            simp_rw [hj_split, Finset.prod_mul_distrib, Finset.prod_ite_eq',
              Finset.mem_univ, reduceIte]
          simp only [hlt, true_or, reduceIte, hik, add_zero, term, Fin.val_fin_lt]
          rw [hprod_j]
          ring
        · have hprod_j : (∏ j : Fin L,
              if i < j ∧ (j < i ∨ j = i) then
                gnnLayerRho p S (θ.weights j) (θ.biases j)
              else 1) = 1 := by
            refine Finset.prod_eq_one fun j _ ↦ ?_
            have hnot : ¬ (i < j ∧ (j < i ∨ j = i)) := by
              rintro ⟨h1, h2 | rfl⟩
              · exact absurd h1 (lt_asymm h2)
              · exact lt_irrefl _ h1
            simp [hnot]
          simp [hprod_j, Δ_k]
        · have hik : i ≠ k := hgt.ne'
          have hnot : ¬ (i < k) := not_lt_of_gt hgt
          simp [hnot, hik]
      simp_rw [hterm_succ, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, reduceIte]
      have hmul_sum : (∑ x : Fin L, if x.val < k.val then term x * ρ_k else 0) =
          ρ_k * ∑ x : Fin L, if x.val < k.val then term x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring
      rw [hmul_sum]
      simp only [Fin.val_succ, pow_succ, term]
      ring

/-- Repaired perturbation bound for an `L`-layer GNN under topology and parameter perturbations
for element-wise matrix $p$-norms with `1 ≤ p ≤ 2` and activation satisfying `σ 0 = 0`. -/
theorem lemma_1_repaired {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (X : Matrix V (Fin (F 0)) ℝ) :
    elemNorm p (gnnForward σ S θ X - gnnForward σ S_hat θ_hat X) ≤
      L_σ ^ L * elemNorm p X * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB := by
  have h := gnnHidden_sub_norm_le σ hp1 hp2 hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB X
    (Fin.last L)
  simpa [gnnForward_def, gnnPerturbSum_def] using h

/-- One-layer perturbation bound (`L = 1`) for `1 ≤ p ≤ 2`, holding without requiring `σ 0 = 0`. -/
theorem lemma_1_one_layer {V : Type*} [Fintype V] {F : Fin 2 → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams 1 F)
    (ΔW : (i : Fin 1) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin 1) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (X : Matrix V (Fin (F 0)) ℝ) :
    elemNorm p (gnnForward σ S θ X - gnnForward σ S_hat θ_hat X) ≤
      L_σ ^ 1 * elemNorm p X *
        gnnLayerDelta p S ΔS (θ.weights 0) (ΔW 0) (ΔB 0) := by
  have hlayer := gnnLayer_sub_norm_le σ hp1 hp2 hL hσ S ΔS S_hat hS
    (θ.weights 0) (ΔW 0) (θ_hat.weights 0)
    (θ.biases 0) (ΔB 0) (θ_hat.biases 0) (hW 0) (hB 0) X X
  have hfwd : gnnForward σ S θ X = gnnLayer σ S (θ.weights 0) (θ.biases 0) X := by
    rw [gnnForward_def]
    exact gnnHidden_succ σ S θ X 0
  have hfwd_hat : gnnForward σ S_hat θ_hat X =
      gnnLayer σ S_hat (θ_hat.weights 0) (θ_hat.biases 0) X := by
    rw [gnnForward_def]
    exact gnnHidden_succ σ S_hat θ_hat X 0
  rw [hfwd, hfwd_hat]
  refine hlayer.trans_eq ?_
  rw [sub_self, elemNorm_zero (lt_of_lt_of_le zero_lt_one hp1).ne']
  ring

/-- Cast a `2 × 2` matrix to the layer-`0` weight/bias matrix type of a `1`-layer GNN with
width sequence `F`. -/
def fin1Matrix {F : Fin 2 → ℕ} (h0 : F 0 = 2) (h1 : F 1 = 2)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 1) :
    Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ :=
  have hc : F i.castSucc = 2 := by fin_cases i; exact h0
  have hs : F i.succ = 2 := by fin_cases i; exact h1
  hc ▸ hs ▸ M

/-- Non-vacuity witness instantiating `lemma_1_repaired` on a `2`-layer GNN over `Fin 2` with
Frobenius norm `p = 2` and non-zero weight, bias, and topology perturbations. -/
theorem lemma_1_repaired_two_layer_witness :
    let F : Fin 3 → ℕ := fun _ ↦ 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    let ΔS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let ΔW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 8
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1 / 2
    let ΔB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1 / 8
    let θ : GNNParams 2 F := ⟨fun _ ↦ W, fun _ ↦ B⟩
    let θ_hat : GNNParams 2 F := ⟨fun _ ↦ W + ΔW, fun _ ↦ B + ΔB⟩
    let X : Matrix (Fin 2) (Fin (F 0)) ℝ := 1
    elemNorm 2 (gnnForward id S θ X - gnnForward id (S + ΔS) θ_hat X) ≤
      (1 : ℝ) ^ 2 * elemNorm 2 X *
        gnnPerturbSum 2 S ΔS (S + ΔS) θ θ_hat (fun _ ↦ ΔW) (fun _ ↦ ΔB) := by
  intro F S ΔS W ΔW B ΔB θ θ_hat X
  exact lemma_1_repaired id (by norm_num) (by norm_num) (by norm_num) rfl
    (fun x y ↦ by simp) S ΔS (S + ΔS) rfl θ θ_hat (fun _ ↦ ΔW) (fun _ ↦ ΔB)
    (fun _ ↦ rfl) (fun _ ↦ rfl) X

end PerturbationBounds

end Papers.arxiv_2512_18540
