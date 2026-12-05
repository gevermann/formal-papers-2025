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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2512_18540.GNNSequenceOperator
public import Papers.arxiv_2512_18540.MatrixElemNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Perceptron Lipschitz Stability on `PiLp`

Formalizes bias-free $L$-layer Multi-Layer Perceptrons (`MLPConfig`, `mlpLayer`, `mlpHidden`,
`mlpForward`) on `PiLp (ENNReal.ofReal p)`, zero-preservation when `σ_NN 0 = 0`, and global
Lipschitz constants `mlpLipBound` (for `1 ≤ p ≤ 2`) and `mlpGeneralLipBound` (for all `1 ≤ p`)
used in the Linear Recurrent Unit readout of `arXiv:2512.18540v2` (Section 3.1, eq. (15)).

## Main declarations

- **Architecture and forward pass**: `MLPConfig`, `mlpLayer`, `mlpLayer_def`, `mlpLayer_apply`,
  `mlpHidden`, `mlpHidden_def`, `mlpHidden_zero`, `mlpHidden_succ`, `mlpForward`,
  `mlpForward_def`, `mlpForward_zero_layers`, `mlpForward_zero`.
- **`PiLp` norm helpers**: `norm_piLp_le_of_abs_le`, `norm_piLp_le_sum_abs`.
- **Lipschitz constants and bounds**: `mlpLipBound`, `mlpLipBound_def`, `mlpLipBound_nonneg`,
  `mlpGeneralLipBound`, `mlpGeneralLipBound_eq_of_le_two`, `mlpGeneralLipBound_nonneg`,
  `norm_mlpLayer_sub_le`, `mlpForward_lipschitz_of_one_le`, `mlpForward_lipschitz`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.1 (*Separating Magnitude and Direction*, eq. (15) and Proof of
  Corollary 1): `MLPConfig`, `mlpForward`, `mlpLipBound`, `mlpGeneralLipBound`,
  `mlpForward_lipschitz_of_one_le`, `mlpForward_lipschitz`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_18540

open Matrix

section MLPStability

/-- Learnable weight matrices of a bias-free `L`-layer Multi-Layer Perceptron (MLP) with layer
widths `dim : Fin (L + 1) → ℕ`. -/
@[ext]
structure MLPConfig (L : ℕ) (dim : Fin (L + 1) → ℕ) where
  /-- Layer weight matrices `W^l : Matrix (Fin (dim l.succ)) (Fin (dim l.castSucc)) ℝ`. -/
  weights : (l : Fin L) → Matrix (Fin (dim l.succ)) (Fin (dim l.castSucc)) ℝ

/-- Single bias-free MLP layer `h ↦ σ_NN (W *ᵥ h)` on `PiLp (ENNReal.ofReal p)`. -/
def mlpLayer {p : ℝ} {d_in d_out : ℕ} (σ_NN : ℝ → ℝ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (h : PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ)) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d_out ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦ σ_NN ((W *ᵥ h.ofLp) i)

/-- Definitional equation for `mlpLayer`. -/
theorem mlpLayer_def {p : ℝ} {d_in d_out : ℕ} (σ_NN : ℝ → ℝ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (h : PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ)) :
    mlpLayer σ_NN W h = WithLp.toLp (ENNReal.ofReal p) fun i ↦ σ_NN ((W *ᵥ h.ofLp) i) := rfl

/-- Coordinatewise evaluation of `mlpLayer`. -/
@[simp, grind =]
lemma mlpLayer_apply {p : ℝ} {d_in d_out : ℕ} (σ_NN : ℝ → ℝ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (h : PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ)) (i : Fin d_out) :
    mlpLayer σ_NN W h i = σ_NN ((W *ᵥ h.ofLp) i) := rfl

/-- Hidden representations across layers `l = 0, ..., L` of a bias-free `L`-layer MLP. -/
def mlpHidden {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    (l : Fin (L + 1)) → PiLp (ENNReal.ofReal p) (fun _ : Fin (dim l) ↦ ℝ) :=
  Fin.induction x (fun l h ↦ mlpLayer σ_NN (nn.weights l) h)

/-- Definitional equation for `mlpHidden`. -/
theorem mlpHidden_def {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    mlpHidden σ_NN nn x = Fin.induction x (fun l h ↦ mlpLayer σ_NN (nn.weights l) h) := rfl

/-- Base case `l = 0` of `mlpHidden`. -/
@[simp]
theorem mlpHidden_zero {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    mlpHidden σ_NN nn x 0 = x :=
  Fin.induction_zero _ _

/-- Inductive step `l.succ` of `mlpHidden`. -/
@[simp]
theorem mlpHidden_succ {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) (l : Fin L) :
    mlpHidden σ_NN nn x l.succ =
      mlpLayer σ_NN (nn.weights l) (mlpHidden σ_NN nn x l.castSucc) :=
  Fin.induction_succ _ _ l

/-- Forward pass of a bias-free `L`-layer MLP on `PiLp (ENNReal.ofReal p)`. -/
def mlpForward {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin (dim (Fin.last L)) ↦ ℝ) :=
  mlpHidden σ_NN nn x (Fin.last L)

/-- Definitional equation for `mlpForward`. -/
theorem mlpForward_def {p : ℝ} (σ_NN : ℝ → ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    mlpForward σ_NN nn x = mlpHidden σ_NN nn x (Fin.last L) := rfl

/-- Zero-layer MLP forward pass is the identity. -/
@[simp]
theorem mlpForward_zero_layers {p : ℝ} (σ_NN : ℝ → ℝ) {dim : Fin 1 → ℕ}
    (nn : MLPConfig 0 dim) (x : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    mlpForward σ_NN nn x = x := by
  rw [mlpForward_def]
  exact mlpHidden_zero σ_NN nn x

/-- When `σ_NN 0 = 0`, `mlpForward σ_NN nn 0 = 0`. -/
theorem mlpForward_zero {p : ℝ} {σ_NN : ℝ → ℝ} (hσ0 : σ_NN 0 = 0)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim) :
    mlpForward (p := p) σ_NN nn 0 = 0 := by
  have hhid : ∀ l : Fin (L + 1), mlpHidden (p := p) σ_NN nn 0 l = 0 := by
    intro l
    induction l using Fin.induction with
    | zero => simp only [mlpHidden_zero]
    | succ k ih =>
      rw [mlpHidden_succ, ih]
      ext i
      simp only [mlpLayer_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, hσ0,
        PiLp.zero_apply]
  exact hhid (Fin.last L)

/-- Global Lipschitz bound `L_NN ^ L * ∏ l, ‖W^l‖_p` for a bias-free `L`-layer MLP when
`1 ≤ p ≤ 2`. -/
noncomputable def mlpLipBound (p L_NN : ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) : ℝ :=
  L_NN ^ L * ∏ l : Fin L, elemNorm p (nn.weights l)

/-- Definitional equation for `mlpLipBound`. -/
theorem mlpLipBound_def (p L_NN : ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) :
    mlpLipBound p L_NN nn = L_NN ^ L * ∏ l : Fin L, elemNorm p (nn.weights l) := rfl

/-- Nonnegativity of `mlpLipBound` whenever `0 ≤ L_NN`. -/
theorem mlpLipBound_nonneg (p : ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim) :
    0 ≤ mlpLipBound p L_NN nn :=
  mul_nonneg (pow_nonneg hL L) (Finset.prod_nonneg fun l _ ↦ elemNorm_nonneg p (nn.weights l))

/-- General global Lipschitz bound for a bias-free `L`-layer MLP valid for all `1 ≤ p`
(coinciding with `mlpLipBound` for `1 ≤ p ≤ 2` and incorporating `d_in ^ (1 - 2 / p)` for
`p > 2`). -/
noncomputable def mlpGeneralLipBound (p L_NN : ℝ) {L : ℕ} {dim : Fin (L + 1) → ℕ}
    (nn : MLPConfig L dim) : ℝ :=
  L_NN ^ L * ∏ l : Fin L,
    if p ≤ 2 then elemNorm p (nn.weights l)
    else (dim l.castSucc : ℝ) ^ (1 - 2 / p) * elemNorm p (nn.weights l)

/-- For `p ≤ 2`, `mlpGeneralLipBound` coincides with `mlpLipBound`. -/
theorem mlpGeneralLipBound_eq_of_le_two {p : ℝ} (hp2 : p ≤ 2) (L_NN : ℝ)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim) :
    mlpGeneralLipBound p L_NN nn = mlpLipBound p L_NN nn := by
  simp only [mlpGeneralLipBound, mlpLipBound, hp2, reduceIte]

/-- Nonnegativity of `mlpGeneralLipBound` whenever `0 ≤ L_NN`. -/
theorem mlpGeneralLipBound_nonneg (p : ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim) :
    0 ≤ mlpGeneralLipBound p L_NN nn := by
  refine mul_nonneg (pow_nonneg hL L) (Finset.prod_nonneg fun l _ ↦ ?_)
  split_ifs
  · exact elemNorm_nonneg p _
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (elemNorm_nonneg p _)

private lemma elemNorm_replicateCol {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (v : Fin m → ℝ) :
    elemNorm p (Matrix.replicateCol Unit v) = ‖WithLp.toLp (ENNReal.ofReal p) v‖ := by
  rw [elemNorm_def, piLp_norm_eq_sum_ofReal (zero_lt_one.trans_le hp)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_unique, Matrix.replicateCol_apply, Real.norm_eq_abs]

private lemma norm_piLp_mulVec_le {p : ℝ} (hp1 : 1 ≤ p) {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :
    ‖WithLp.toLp (ENNReal.ofReal p) (W *ᵥ v.ofLp)‖ ≤
      (if p ≤ 2 then elemNorm p W else (n : ℝ) ^ (1 - 2 / p) * elemNorm p W) * ‖v‖ := by
  have hrep : W * Matrix.replicateCol Unit v.ofLp =
      Matrix.replicateCol Unit (W *ᵥ v.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct]
  rw [← elemNorm_replicateCol hp1 (W *ᵥ v.ofLp), ← hrep]
  have hv_norm : elemNorm p (Matrix.replicateCol Unit v.ofLp) = ‖v‖ :=
    elemNorm_replicateCol hp1 v.ofLp
  split_ifs with hp2
  · exact (elemNorm_mul_le_of_le_two hp1 hp2 W _).trans_eq (by rw [hv_norm])
  · have hmul := elemNorm_mul_le_of_two_lt (lt_of_not_ge hp2) W (Matrix.replicateCol Unit v.ofLp)
    simpa only [Fintype.card_fin, hv_norm, mul_assoc] using hmul

/-- Coordinatewise domination `|u i| ≤ C * |v i|` implies `‖toLp u‖ ≤ C * ‖toLp v‖` on `PiLp`. -/
theorem norm_piLp_le_of_abs_le {p : ℝ} (hp1 : 1 ≤ p) {ι : Type*} [Fintype ι]
    {C : ℝ} (hC : 0 ≤ C) (u v : ι → ℝ) (huv : ∀ i, |u i| ≤ C * |v i|) :
    ‖WithLp.toLp (ENNReal.ofReal p) u‖ ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) v‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [piLp_norm_eq_sum_ofReal hp_pos, piLp_norm_eq_sum_ofReal hp_pos]
  simp only [Real.norm_eq_abs]
  have hsum : ∑ i : ι, |u i| ^ p ≤ C ^ p * ∑ i : ι, |v i| ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (Real.rpow_le_rpow (abs_nonneg _) (huv i) hp_pos.le).trans_eq
        (Real.mul_rpow hC (abs_nonneg _))
  calc
    (∑ i : ι, |u i| ^ p) ^ (1 / p) ≤ (C ^ p * ∑ i : ι, |v i| ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum (one_div_nonneg.mpr hp_pos.le)
    _ = (C ^ p) ^ (1 / p) * (∑ i : ι, |v i| ^ p) ^ (1 / p) :=
      Real.mul_rpow (Real.rpow_nonneg hC p)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    _ = C * (∑ i : ι, |v i| ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- On `PiLp (ENNReal.ofReal p)` with `1 ≤ p`, the `ℓ_p` norm is bounded by the `ℓ_1` sum of
absolute entries. -/
theorem norm_piLp_le_sum_abs {p : ℝ} (hp1 : 1 ≤ p) {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) w‖ ≤ ∑ i : ι, |w i| := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [piLp_norm_eq_sum_ofReal hp_pos]
  simp only [Real.norm_eq_abs]
  set S : ℝ := ∑ i : ι, |w i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum : ∑ i : ι, |w i| ^ p ≤ S ^ p := by
    have hterm : ∀ i : ι, |w i| ^ p ≤ S ^ (p - 1) * |w i| := fun i ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (w i)) with hi0 | hipos
      · simp [← hi0, hp_pos.ne']
      · have hrpow : |w i| ^ (p - 1) ≤ S ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg _)
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i))
            (sub_nonneg.mpr hp1)
        calc
          |w i| ^ p = |w i| ^ (p - 1 + 1) := by ring_nf
          _ = |w i| ^ (p - 1) * |w i| := Real.rpow_add_one hipos.ne' (p - 1)
          _ ≤ S ^ (p - 1) * |w i| := mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)
    calc
      ∑ i : ι, |w i| ^ p ≤ ∑ i : ι, S ^ (p - 1) * |w i| := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = S ^ (p - 1) * S := (Finset.mul_sum _ _ _).symm
      _ = S ^ p := by
        rcases eq_or_lt_of_le hS with hS0 | hSpos
        · simp [← hS0, hp_pos.ne']
        · rw [← Real.rpow_add_one hSpos.ne', sub_add_cancel]
  calc
    (∑ i : ι, |w i| ^ p) ^ (1 / p) ≤ (S ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum (one_div_nonneg.mpr hp_pos.le)
    _ = S := by rw [← Real.rpow_mul hS, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Single-layer Lipschitz bound for `mlpLayer` on `PiLp (ENNReal.ofReal p)` for all `1 ≤ p`. -/
theorem norm_mlpLayer_sub_le {p : ℝ} (hp1 : 1 ≤ p) {d_in d_out : ℕ}
    {σ_NN : ℝ → ℝ} {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ)) :
    ‖mlpLayer σ_NN W x - mlpLayer σ_NN W y‖ ≤
      L_NN * (if p ≤ 2 then elemNorm p W else (d_in : ℝ) ^ (1 - 2 / p) * elemNorm p W) *
        ‖x - y‖ := by
  have h1 : ‖WithLp.toLp (ENNReal.ofReal p)
        fun i ↦ σ_NN ((W *ᵥ x.ofLp) i) - σ_NN ((W *ᵥ y.ofLp) i)‖ ≤
      L_NN * ‖WithLp.toLp (ENNReal.ofReal p) (W *ᵥ (x - y).ofLp)‖ := by
    refine norm_piLp_le_of_abs_le hp1 hL _ _ fun i ↦ ?_
    have hmul : (W *ᵥ x.ofLp) i - (W *ᵥ y.ofLp) i = (W *ᵥ (x - y).ofLp) i := by
      simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [← hmul]
    exact hσ _ _
  exact h1.trans ((mul_le_mul_of_nonneg_left (norm_piLp_mulVec_le hp1 W (x - y)) hL).trans_eq
    (by ring))

/-- Global Lipschitz bound for `mlpForward` on `PiLp (ENNReal.ofReal p)` valid for all `1 ≤ p`. -/
theorem mlpForward_lipschitz_of_one_le (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    ‖mlpForward σ_NN nn x - mlpForward σ_NN nn y‖ ≤
      mlpGeneralLipBound p L_NN nn * ‖x - y‖ := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  let wgt : Fin L → ℝ := fun k ↦
    if p ≤ 2 then elemNorm p (nn.weights k)
    else (dim k.castSucc : ℝ) ^ (1 - 2 / p) * elemNorm p (nn.weights k)
  have hwgt_nn : ∀ k, 0 ≤ wgt k := fun k ↦ by
    dsimp only [wgt]
    split_ifs
    · exact elemNorm_nonneg p _
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (elemNorm_nonneg p _)
  have hhid : ∀ l : Fin (L + 1),
      ‖mlpHidden σ_NN nn x l - mlpHidden σ_NN nn y l‖ ≤
        (L_NN ^ l.val * ∏ k : Fin L, if k.val < l.val then wgt k else 1) * ‖x - y‖ := by
    intro l
    induction l using Fin.induction with
    | zero => simp only [mlpHidden_zero, Fin.val_zero, pow_zero, Nat.not_lt_zero, reduceIte,
        Finset.prod_const_one, mul_one, one_mul, le_rfl]
    | succ k ih =>
      rw [mlpHidden_succ, mlpHidden_succ]
      have hlayer := norm_mlpLayer_sub_le hp1 hL hσ (nn.weights k)
        (mlpHidden σ_NN nn x k.castSucc) (mlpHidden σ_NN nn y k.castSucc)
      have hprod : (∏ j : Fin L, if j.val < k.succ.val then wgt j else 1) =
          (∏ j : Fin L, if j.val < k.castSucc.val then wgt j else 1) * wgt k := by
        have hsplit : ∀ j : Fin L,
            (if j.val < k.succ.val then wgt j else 1) =
            (if j.val < k.castSucc.val then wgt j else 1) * (if j = k then wgt k else 1) := by
          intro j
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq,
            Fin.val_fin_lt, Fin.val_inj]
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · simp [hlt, hlt.ne]
          · simp
          · simp [not_lt_of_gt hgt, hgt.ne']
        simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, reduceIte]
      calc
        ‖mlpLayer σ_NN (nn.weights k) (mlpHidden σ_NN nn x k.castSucc) -
            mlpLayer σ_NN (nn.weights k) (mlpHidden σ_NN nn y k.castSucc)‖
            ≤ L_NN * wgt k *
                ‖mlpHidden σ_NN nn x k.castSucc - mlpHidden σ_NN nn y k.castSucc‖ := hlayer
        _ ≤ L_NN * wgt k *
              ((L_NN ^ k.castSucc.val *
                ∏ j : Fin L, if j.val < k.castSucc.val then wgt j else 1) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hL (hwgt_nn k))
        _ = (L_NN ^ k.succ.val *
              ∏ j : Fin L, if j.val < k.succ.val then wgt j else 1) * ‖x - y‖ := by
          rw [hprod]
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
          ring
  simpa only [mlpForward_def, mlpGeneralLipBound, Fin.val_last, Fin.is_lt, reduceIte, wgt] using
    hhid (Fin.last L)

/-- Global Lipschitz bound `‖mlpForward σ_NN nn x - mlpForward σ_NN nn y‖ ≤ mlpLipBound p L_NN nn *
‖x - y‖` on `PiLp (ENNReal.ofReal p)` for `1 ≤ p ≤ 2`. -/
theorem mlpForward_lipschitz (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp2 : p ≤ 2) (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    {L : ℕ} {dim : Fin (L + 1) → ℕ} (nn : MLPConfig L dim)
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim 0) ↦ ℝ)) :
    ‖mlpForward σ_NN nn x - mlpForward σ_NN nn y‖ ≤
      mlpLipBound p L_NN nn * ‖x - y‖ := by
  rw [← mlpGeneralLipBound_eq_of_le_two hp2]
  exact mlpForward_lipschitz_of_one_le p σ_NN hL hσ nn x y

end MLPStability

end Papers.arxiv_2512_18540
