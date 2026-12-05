module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gated Linear Attention as Weighted Preconditioned Gradient Descent

This file formalizes the equivalence between Gated Linear Attention (GLA) and data-dependent
Weighted Preconditioned Gradient Descent (WPGD) from Sections 1–3 and Appendix B of
`arXiv:2504.04308v1`, under standard Lean axioms.

## Main declarations

- `glaState`, `glaOutput`, `glaMatrix`, `gateMatProd`, `glaState_eq_sum`:
  the GLA 2D state recurrence, token outputs, stacked output matrix, cumulative Hadamard gate
  products, and closed-form state expansion.
- `inputPrompt`, `wpgdFeaturePred`, `sampleWpgdPred`, `wpgdFeaturePred_replicateCol`:
  in-context prompt encoding, feature-weighted and sample-weighted one-step PGD predictors, and
  reduction of column-constant weights to sample-wise WPGD.
- `padZeroMatrix`, `unitLastMatrix`, `colLastMatrix`, `gateCumProd`, `gateWeightMatrix`:
  restricted weight matrix constructions and cumulative vector gate weights.
- `gla_eq_wpgd`, `gla_construction2_coord`, `gla_construction2_eq_wpgd`,
  `gla_scalarGating_eq_sampleWpgd`: single-layer GLA equivalence with feature-wise and sample-wise
  WPGD under both last-coordinate and general linear-head constructions.
- `multiLayerGLA`, `thetaTraj`, `thetaHat`, `glaGrad`, `thetaTrajDiv`,
  `multiLayerGLA_repaired_divFree`, `multiLayerGLA_repaired`,
  `multiLayerLinearAttention_repaired`: multi-layer GLA with residual connections and causal
  masking, together with the repaired multi-layer WPGD (`-P_{q,ℓ}`) and causal linear-attention
  recurrences (see `GlaMultiLayer.lean` for the Appendix B.2 `+P_{q,ℓ}` variant and multi-layer
  source-discrepancy counterexamples).

## Source correspondence

- Section 1 (`eq:GLA`) & Appendix B.1: `glaStateAux`, `glaState`, `glaOutput`, `glaMatrix`,
  `gateMatProd`, `glaState_eq_sum`.
- Section 2 (`input`, `PGD pred`): `inputPrompt`.
- Section 3.1 (`eq:wpgd:pred`, `eqn:gd:wpgd-basic`, `att mtx res`, `thm:gla=wpgd`, `weighting`):
  `wpgdFeaturePred`, `sampleWpgdPred`, `padZeroMatrix`, `unitLastMatrix`, `gateCumProd`,
  `gateWeightMatrix`, `gla_eq_wpgd`.
- Appendix B.1 Construction 2 (`eqn:allrow`, `pred d dim`, `gate d dim`):
  `colLastMatrix`, `gla_construction2_coord`, `gla_construction2_eq_wpgd`.
- Section 3.3 (`wpgd y`): `gla_scalarGating_eq_sampleWpgd`.
- Section 3.2 (`gla multi`, `lemma:multi layer`, `corol multi`):
  `multiLayerGLA`, `hadamardDiv`, `causalMask`, `thetaTraj`, `thetaHat`, `glaGrad`, `thetaTrajDiv`,
  `multiLayerGLA_repaired_divFree`, `multiLayerGLA_repaired`,
  `multiLayerLinearAttention_repaired`.

## Formalization Notes

In `arXiv:2504.04308v1` (Section 3.2 and Appendix B.2):
1. The last-token parameter update spuriously divides `∇_{n,ℓ}` by `g_{n+1}` even though the
   cumulative gate matrix `Ω` already incorporates `g_{n+1}` (counterexample in
   `GlaMultiLayer.lean`).
2. The multi-layer GLA theorems (`lemma:multi layer` and Appendix B.2) and causal linear-attention
   corollary (`corol multi`) evaluate the gradient residual using `y_ℓ = diag(X B_ℓᵀ)` rather than
   the previous-layer residual `y_{ℓ-1}` (counterexamples in `GlaMultiLayer.lean`).
-/

namespace Papers.arxiv_2504_04308

@[expose] public section

open scoped Matrix

/-! ### Private Fin and Matrix helpers -/

private lemma fin_Iic_zero {m : ℕ} (h : 0 < m) :
    Finset.Iic (⟨0, h⟩ : Fin m) = {⟨0, h⟩} := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega

private lemma fin_Iic_succ {m : ℕ} {k : ℕ} (hk : k < m) (hk' : k + 1 < m) :
    Finset.Iic (⟨k + 1, hk'⟩ : Fin m) =
      insert ⟨k + 1, hk'⟩ (Finset.Iic (⟨k, hk⟩ : Fin m)) := by
  ext j; simp only [Finset.mem_insert, Finset.mem_Iic, Fin.ext_iff, Fin.le_def]; omega

private lemma fin_not_mem_Iic_pred {m : ℕ} {k : ℕ} (hk : k < m) (hk' : k + 1 < m) :
    (⟨k + 1, hk'⟩ : Fin m) ∉ Finset.Iic (⟨k, hk⟩ : Fin m) := by
  simp only [Finset.mem_Iic, Fin.le_def]; omega

private lemma fin_Ioc_succ_of_le {m : ℕ} {k : ℕ} (hk : k < m) (hk' : k + 1 < m)
    {j : Fin m} (hj : j ≤ ⟨k, hk⟩) :
    Finset.Ioc j (⟨k + 1, hk'⟩ : Fin m) =
      insert ⟨k + 1, hk'⟩ (Finset.Ioc j (⟨k, hk⟩ : Fin m)) := by
  ext t; have hj' : j.val ≤ k := hj
  simp only [Finset.mem_insert, Finset.mem_Ioc, Fin.ext_iff, Fin.lt_def, Fin.le_def]; omega

private lemma fin_not_mem_Ioc_pred {m : ℕ} {k : ℕ} (hk : k < m) (hk' : k + 1 < m)
    (j : Fin m) :
    (⟨k + 1, hk'⟩ : Fin m) ∉ Finset.Ioc j (⟨k, hk⟩ : Fin m) := by
  simp only [Finset.mem_Ioc, Fin.le_def]; omega

private lemma fin_Ioc_union_Ioc {m : ℕ} {j i l : Fin m} (hji : j ≤ i) (hil : i ≤ l) :
    Finset.Ioc j l = Finset.Ioc j i ∪ Finset.Ioc i l := by
  ext t; have hji' : j.val ≤ i.val := hji; have hil' : i.val ≤ l.val := hil
  simp only [Finset.mem_union, Finset.mem_Ioc, Fin.lt_def, Fin.le_def]; omega

private lemma fin_Ioc_disjoint_Ioc {m : ℕ} (j i l : Fin m) :
    Disjoint (Finset.Ioc j i) (Finset.Ioc i l) :=
  Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    simp only [Finset.mem_Ioc, Fin.lt_def, Fin.le_def] at h1 h2; omega

private lemma fin_Iic_last {n : ℕ} : Finset.Iic (Fin.last n) = Finset.univ := by
  ext j; simp [Fin.le_last]

private lemma fin_filter_le_eq_Iic {n : ℕ} (i : Fin n) :
    Finset.univ.filter (· ≤ i) = Finset.Iic i := by ext j; simp

private lemma fin2_Ioc_zero_last :
    Finset.Ioc (0 : Fin 2) (Fin.last 1) = {Fin.last 1} := by decide

private lemma fin1_Iic_zero : Finset.Iic (0 : Fin 1) = {0} :=
  fin_Iic_zero Nat.one_pos

private lemma sum_Iic_castSucc {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin (n + 1) → M) :
    ∑ j ∈ Finset.Iic i.castSucc, f j = ∑ j₀ ∈ Finset.Iic i, f j₀.castSucc := by
  rw [show i.castSucc = Fin.castLE (Nat.le_succ n) i from rfl,
    ← Fin.map_castLEEmb_Iic i (Nat.le_succ n), Finset.sum_map]; rfl

private lemma hadamard_sum {α m n ι : Type*} [NonUnitalNonAssocSemiring α]
    (A : Matrix m n α) (s : Finset ι) (B : ι → Matrix m n α) :
    A ⊙ ∑ j ∈ s, B j = ∑ j ∈ s, A ⊙ B j := by
  ext a b; simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_mulVec {m n ι : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix m n ℝ)
    (v : n → ℝ) :
    (∑ j ∈ s, A j) *ᵥ v = ∑ j ∈ s, A j *ᵥ v := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
  simp_rw [Finset.sum_mul]; exact Finset.sum_comm

private lemma hadamard_mulVec_of_eq_zero {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin d → ℝ) (a : Fin (d + 1)) :
    (M *ᵥ Fin.snoc v 0) a = ∑ s : Fin d, M a s.castSucc * v s := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

private lemma dotProduct_mulVec_comm {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → ℝ) :
    v ⬝ᵥ (P *ᵥ w) = ∑ s : Fin d, w s * (Pᵀ *ᵥ v) s := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp [dotProduct, mul_comm]

/-! ### 1. GLA Recurrence and Closed-Form State -/

/-- Auxiliary `ℕ`-indexed GLA 2D state recurrence with `S 0 = 0` and
`S (i + 1) = G (z i) ⊙ S i + (W_vᵀ z i) (W_kᵀ z i)ᵀ` for `i < m`. -/
def glaStateAux {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    ℕ → Matrix (Fin D) (Fin D) ℝ
  | 0 => 0
  | i + 1 =>
    if h : i < m then
      let idx : Fin m := ⟨i, h⟩
      G (z idx) ⊙ glaStateAux W_k W_v G z i +
        Matrix.vecMulVec (W_vᵀ *ᵥ z idx) (W_kᵀ *ᵥ z idx)
    else 0

lemma glaStateAux_def {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    glaStateAux W_k W_v G z 0 = 0 ∧
      ∀ i, glaStateAux W_k W_v G z (i + 1) =
        if h : i < m then
          let idx : Fin m := ⟨i, h⟩
          G (z idx) ⊙ glaStateAux W_k W_v G z i +
            Matrix.vecMulVec (W_vᵀ *ᵥ z idx) (W_kᵀ *ᵥ z idx)
        else 0 := ⟨rfl, fun _ ↦ rfl⟩

@[simp]
lemma glaStateAux_zero {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    glaStateAux W_k W_v G z 0 = 0 := rfl

@[simp]
lemma glaStateAux_succ_of_lt {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    {i : ℕ} (h : i < m) :
    glaStateAux W_k W_v G z (i + 1) =
      G (z ⟨i, h⟩) ⊙ glaStateAux W_k W_v G z i +
        Matrix.vecMulVec (W_vᵀ *ᵥ z ⟨i, h⟩) (W_kᵀ *ᵥ z ⟨i, h⟩) := by
  dsimp only [glaStateAux]; split_ifs; rfl

@[simp]
lemma glaStateAux_succ_of_ge {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    {i : ℕ} (h : m ≤ i) :
    glaStateAux W_k W_v G z (i + 1) = 0 := by
  dsimp only [glaStateAux]
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr h)
  · rfl

/-- The GLA 2D state `S_i ∈ ℝ^{D × D}` at token position `i : Fin m`. -/
def glaState {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) : Matrix (Fin D) (Fin D) ℝ :=
  glaStateAux W_k W_v G z (i.val + 1)

lemma glaState_def {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) :
    glaState W_k W_v G z i = glaStateAux W_k W_v G z (i.val + 1) := rfl

@[simp]
lemma glaState_zero {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin (m + 1) → Fin D → ℝ) :
    glaState W_k W_v G z 0 = Matrix.vecMulVec (W_vᵀ *ᵥ z 0) (W_kᵀ *ᵥ z 0) := by
  simp [glaState]

@[simp]
lemma glaState_succ {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin (m + 1) → Fin D → ℝ)
    (i : Fin m) :
    glaState W_k W_v G z i.succ =
      G (z i.succ) ⊙ glaState W_k W_v G z i.castSucc +
        Matrix.vecMulVec (W_vᵀ *ᵥ z i.succ) (W_kᵀ *ᵥ z i.succ) := by
  simp only [glaState, Fin.val_succ, Fin.val_castSucc]
  rw [glaStateAux_succ_of_lt _ _ _ _ (Nat.succ_lt_succ i.isLt)]; rfl

/-- The GLA output token `o_i = S_i (W_qᵀ z_i) ∈ ℝ^D` at token position `i : Fin m`. -/
def glaOutput {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) : Fin D → ℝ :=
  glaState W_k W_v G z i *ᵥ (W_qᵀ *ᵥ z i)

lemma glaOutput_def {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) :
    glaOutput W_k W_q W_v G z i = glaState W_k W_v G z i *ᵥ (W_qᵀ *ᵥ z i) := rfl

@[simp]
lemma glaOutput_apply {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) (r : Fin D) :
    glaOutput W_k W_q W_v G z i r = (glaState W_k W_v G z i *ᵥ (W_qᵀ *ᵥ z i)) r := rfl

/-- The full GLA output matrix stacking row tokens `o_i` for `i : Fin m`. -/
def glaMatrix {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    Matrix (Fin m) (Fin D) ℝ :=
  Matrix.of fun i ↦ glaOutput W_k W_q W_v G z i

lemma glaMatrix_def {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    glaMatrix W_k W_q W_v G z = Matrix.of fun i ↦ glaOutput W_k W_q W_v G z i := rfl

@[simp]
lemma glaMatrix_apply {m D : ℕ} (W_k W_q W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ)
    (i : Fin m) (r : Fin D) :
    glaMatrix W_k W_q W_v G z i r = glaOutput W_k W_q W_v G z i r := rfl

/-- Entrywise cumulative Hadamard product of gate matrices `G (z k)` over `k ∈ (j, i]`,
taking the all-ones matrix when `j ≥ i`. -/
def gateMatProd {m D : ℕ} (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (z : Fin m → Fin D → ℝ) (j i : Fin m) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b ↦ ∏ k ∈ Finset.Ioc j i, G (z k) a b

lemma gateMatProd_def {m D : ℕ} (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (z : Fin m → Fin D → ℝ) (j i : Fin m) :
    gateMatProd G z j i = Matrix.of fun a b ↦ ∏ k ∈ Finset.Ioc j i, G (z k) a b := rfl

@[simp]
lemma gateMatProd_apply {m D : ℕ} (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (z : Fin m → Fin D → ℝ) (j i : Fin m) (a b : Fin D) :
    gateMatProd G z j i a b = ∏ k ∈ Finset.Ioc j i, G (z k) a b := rfl

@[simp]
lemma gateMatProd_self {m D : ℕ} (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (z : Fin m → Fin D → ℝ) (i : Fin m) :
    gateMatProd G z i i = Matrix.of 1 := by ext a b; simp

private lemma glaStateAux_eq_sum {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) :
    ∀ (k : ℕ) (hk : k < m),
      glaStateAux W_k W_v G z (k + 1) =
        ∑ j ∈ Finset.Iic (⟨k, hk⟩ : Fin m),
          gateMatProd G z j ⟨k, hk⟩ ⊙ Matrix.vecMulVec (W_vᵀ *ᵥ z j) (W_kᵀ *ᵥ z j)
  | 0, hk => by
    rw [glaStateAux_succ_of_lt _ _ _ _ hk, glaStateAux_zero, Matrix.hadamard_zero, zero_add,
      fin_Iic_zero hk, Finset.sum_singleton, gateMatProd_self, Matrix.of_one_hadamard]
  | k + 1, hk' => by
    have hk : k < m := Nat.lt_of_succ_lt hk'
    have ih := glaStateAux_eq_sum W_k W_v G z k hk
    let i : Fin m := ⟨k, hk⟩
    rw [glaStateAux_succ_of_lt _ _ _ _ hk', ih, hadamard_sum, fin_Iic_succ hk hk',
      Finset.sum_insert (fin_not_mem_Iic_pred hk hk'), gateMatProd_self, Matrix.of_one_hadamard,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Matrix.hadamard_assoc]
    congr 1
    ext a b
    have hj' : j ≤ i := Finset.mem_Iic.mp hj
    simp only [Matrix.hadamard_apply, gateMatProd_apply, fin_Ioc_succ_of_le hk hk' hj',
      Finset.prod_insert (fin_not_mem_Ioc_pred hk hk' j)]

/-- Closed-form expansion of the GLA 2D state as a causally gated sum of rank-one outer products
`G_{j:i} ⊙ (v_j k_jᵀ)`. -/
theorem glaState_eq_sum {m D : ℕ} (W_k W_v : Matrix (Fin D) (Fin D) ℝ)
    (G : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (z : Fin m → Fin D → ℝ) (i : Fin m) :
    glaState W_k W_v G z i =
      ∑ j ∈ Finset.Iic i,
        gateMatProd G z j i ⊙ Matrix.vecMulVec (W_vᵀ *ᵥ z j) (W_kᵀ *ᵥ z j) :=
  glaStateAux_eq_sum W_k W_v G z i.val i.isLt

/-! ### 2. Input Prompt, WPGD Predictors, and Restricted Weights -/

/-- The `(n + 1) × (d + 1)` in-context prompt matrix `Z` encoding demonstration pairs `(X i, y i)`
followed by the query `(x, 0)`. -/
def inputPrompt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    Fin (n + 1) → Fin (d + 1) → ℝ :=
  Fin.snoc (fun i ↦ Fin.snoc (X i) (y i)) (Fin.snoc x 0)

lemma inputPrompt_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    inputPrompt X y x = Fin.snoc (fun i ↦ Fin.snoc (X i) (y i)) (Fin.snoc x 0) := rfl

@[simp]
lemma inputPrompt_castSucc {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (i : Fin n) :
    inputPrompt X y x i.castSucc = Fin.snoc (X i) (y i) := Fin.snoc_castSucc _ _ i

@[simp]
lemma inputPrompt_last {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    inputPrompt X y x (Fin.last n) = Fin.snoc x 0 := Fin.snoc_last _ _

/-- One-step generalized (feature-weighted) WPGD parameter estimate
`β₁ = P₂ ((X P₁) ⊙ Ω)ᵀ y`. -/
def wpgdFeaturePred {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    Fin d → ℝ :=
  P₂ *ᵥ (((X * P₁) ⊙ Ω)ᵀ *ᵥ y)

lemma wpgdFeaturePred_def {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    wpgdFeaturePred P₁ P₂ Ω X y = P₂ *ᵥ (((X * P₁) ⊙ Ω)ᵀ *ᵥ y) := rfl

@[simp]
lemma wpgdFeaturePred_apply {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (Ω : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (r : Fin d) :
    wpgdFeaturePred P₁ P₂ Ω X y r = (P₂ *ᵥ (((X * P₁) ⊙ Ω)ᵀ *ᵥ y)) r := rfl

lemma wpgdFeaturePred_smul {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (Ω : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    wpgdFeaturePred P₁ P₂ (c • Ω) X y = c • wpgdFeaturePred P₁ P₂ Ω X y := by
  simp [wpgdFeaturePred, Matrix.hadamard_smul, Matrix.transpose_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul]

lemma wpgdFeaturePred_add {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (Ω₁ Ω₂ : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    wpgdFeaturePred P₁ P₂ (Ω₁ + Ω₂) X y =
      wpgdFeaturePred P₁ P₂ Ω₁ X y + wpgdFeaturePred P₁ P₂ Ω₂ X y := by
  simp [wpgdFeaturePred, Matrix.hadamard_add, Matrix.transpose_add, Matrix.add_mulVec,
    Matrix.mulVec_add]

lemma wpgdFeaturePred_sum {n d : ℕ} {ι : Type*} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (Ω : ι → Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    wpgdFeaturePred P₁ P₂ (∑ i ∈ s, Ω i) X y =
      ∑ i ∈ s, wpgdFeaturePred P₁ P₂ (Ω i) X y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wpgdFeaturePred]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wpgdFeaturePred_add, ih, Finset.sum_insert ha]

/-- One-step sample-wise WPGD parameter estimate `β̂ = P Xᵀ (ω ⊙ y)`. -/
def sampleWpgdPred {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  P *ᵥ (Xᵀ *ᵥ (ω * y))

lemma sampleWpgdPred_def {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    sampleWpgdPred P ω X y = P *ᵥ (Xᵀ *ᵥ (ω * y)) := rfl

@[simp]
lemma sampleWpgdPred_apply {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (r : Fin d) :
    sampleWpgdPred P ω X y r = (P *ᵥ (Xᵀ *ᵥ (ω * y))) r := rfl

/-- When the weight matrix `Ω` is constant across columns (`Ω i r = ω i`), generalized WPGD
reduces to sample-wise WPGD with preconditioner `P₂ * P₁ᵀ`. -/
theorem wpgdFeaturePred_replicateCol {n d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    wpgdFeaturePred P₁ P₂ (Matrix.of fun i _ ↦ ω i) X y =
      sampleWpgdPred (P₂ * P₁ᵀ) ω X y := by
  rw [wpgdFeaturePred_def, sampleWpgdPred_def, ← Matrix.mulVec_mulVec]
  congr 1; ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.hadamard_apply,
    Matrix.of_apply, Matrix.mul_apply, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Pads a `d × d` matrix `P` into a `(d + 1) × (d + 1)` matrix with zero last row and column. -/
def padZeroMatrix {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun r ↦ Fin.snoc (P r) 0) 0)

lemma padZeroMatrix_def {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    padZeroMatrix P = Matrix.of (Fin.snoc (fun r ↦ Fin.snoc (P r) 0) 0) := rfl

@[simp]
lemma padZeroMatrix_castSucc_castSucc {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (r s : Fin d) :
    padZeroMatrix P r.castSucc s.castSucc = P r s := by simp [padZeroMatrix]

@[simp]
lemma padZeroMatrix_last_left {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (j : Fin (d + 1)) :
    padZeroMatrix P (Fin.last d) j = 0 := by simp [padZeroMatrix]

@[simp]
lemma padZeroMatrix_last_right {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin (d + 1)) :
    padZeroMatrix P i (Fin.last d) = 0 := by
  refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [padZeroMatrix]

@[simp]
lemma padZeroMatrix_transpose_mulVec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin (d + 1) → ℝ) :
    (padZeroMatrix P)ᵀ *ᵥ z = Fin.snoc (Pᵀ *ᵥ Fin.init z) 0 := by
  ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]

@[simp]
lemma padZeroMatrix_mulVec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (z : Fin (d + 1) → ℝ) :
    padZeroMatrix P *ᵥ z = Fin.snoc (P *ᵥ Fin.init z) 0 := by
  ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]

lemma padZeroMatrix_neg {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    padZeroMatrix (-P) = -padZeroMatrix P := by
  ext i j
  refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun s ↦ ?_) j <;> simp

/-- The `(d + 1) × (d + 1)` matrix with `1` in the bottom-right `(last d, last d)` entry and `0`
elsewhere. -/
def unitLastMatrix {d : ℕ} : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.last d ∧ j = Fin.last d then 1 else 0

lemma unitLastMatrix_def {d : ℕ} :
    unitLastMatrix (d := d) =
      Matrix.of fun i j ↦ if i = Fin.last d ∧ j = Fin.last d then 1 else 0 := rfl

@[simp]
lemma unitLastMatrix_apply {d : ℕ} (i j : Fin (d + 1)) :
    (unitLastMatrix (d := d)) i j = if i = Fin.last d ∧ j = Fin.last d then 1 else 0 := rfl

@[simp]
lemma unitLastMatrix_transpose_mulVec {d : ℕ} (z : Fin (d + 1) → ℝ) :
    (unitLastMatrix (d := d))ᵀ *ᵥ z = Fin.snoc 0 (z (Fin.last d)) := by
  ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [Matrix.mulVec, dotProduct, Fin.ne_of_lt]

/-- The `(d + 1) × (d + 1)` value matrix `[0; u]` whose transpose satisfies
`(colLastMatrix u)ᵀ *ᵥ z = z (last d) • u`. -/
def colLastMatrix {d : ℕ} (u : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.last d then u j else 0

lemma colLastMatrix_def {d : ℕ} (u : Fin (d + 1) → ℝ) :
    colLastMatrix u = Matrix.of fun i j ↦ if i = Fin.last d then u j else 0 := rfl

@[simp]
lemma colLastMatrix_apply {d : ℕ} (u : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) :
    colLastMatrix u i j = if i = Fin.last d then u j else 0 := rfl

@[simp]
lemma colLastMatrix_transpose_mulVec {d : ℕ} (u z : Fin (d + 1) → ℝ) :
    (colLastMatrix u)ᵀ *ᵥ z = z (Fin.last d) • u := by
  ext j; simp [Matrix.mulVec, dotProduct, mul_comm]

lemma unitLastMatrix_eq_colLastMatrix {d : ℕ} :
    unitLastMatrix (d := d) = colLastMatrix (Fin.snoc (0 : Fin d → ℝ) 1) := by
  ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun s ↦ ?_) j <;>
    simp [Fin.ne_of_lt]

/-- Entrywise cumulative product `g_{j:i} = ∏_{k ∈ (j, i]} g_k` of vector-valued gates. -/
def gateCumProd {m d : ℕ} (g : Fin m → Fin d → ℝ) (j i : Fin m) : Fin d → ℝ :=
  fun r ↦ ∏ k ∈ Finset.Ioc j i, g k r

lemma gateCumProd_def {m d : ℕ} (g : Fin m → Fin d → ℝ) (j i : Fin m) :
    gateCumProd g j i = fun r ↦ ∏ k ∈ Finset.Ioc j i, g k r := rfl

@[simp]
lemma gateCumProd_apply {m d : ℕ} (g : Fin m → Fin d → ℝ) (j i : Fin m) (r : Fin d) :
    gateCumProd g j i r = ∏ k ∈ Finset.Ioc j i, g k r := rfl

@[simp]
lemma gateCumProd_self {m d : ℕ} (g : Fin m → Fin d → ℝ) (i : Fin m) :
    gateCumProd g i i = 1 := by ext r; simp

lemma gateCumProd_mul_eq {m d : ℕ} (g : Fin m → Fin d → ℝ) {j i l : Fin m}
    (hji : j ≤ i) (hil : i ≤ l) :
    gateCumProd g j i * gateCumProd g i l = gateCumProd g j l := by
  ext r; simp only [Pi.mul_apply, gateCumProd_apply]
  rw [fin_Ioc_union_Ioc hji hil, Finset.prod_union (fin_Ioc_disjoint_Ioc j i l)]

/-- The `n × d` weighting matrix `Ω` with rows `g_{i:n+1}` induced by gate vectors `g`. -/
def gateWeightMatrix {n d : ℕ} (g : Fin (n + 1) → Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i r ↦ gateCumProd g i.castSucc (Fin.last n) r

lemma gateWeightMatrix_def {n d : ℕ} (g : Fin (n + 1) → Fin d → ℝ) :
    gateWeightMatrix g = Matrix.of fun i r ↦ gateCumProd g i.castSucc (Fin.last n) r := rfl

@[simp]
lemma gateWeightMatrix_apply {n d : ℕ} (g : Fin (n + 1) → Fin d → ℝ) (i : Fin n)
    (r : Fin d) :
    gateWeightMatrix g i r = gateCumProd g i.castSucc (Fin.last n) r := rfl

private lemma gateWeightMatrix_fin1 (g : Fin 2 → Fin 1 → ℝ) :
    gateWeightMatrix g 0 0 = g (Fin.last 1) 0 := by
  rw [gateWeightMatrix_apply, gateCumProd_apply, Fin.castSucc_zero, fin2_Ioc_zero_last,
    Finset.prod_singleton]

/-! ### 3. Single-Layer GLA Equivalence with WPGD -/

private lemma glaOutput_padZero_colLast {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin (d + 1) → ℝ) (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z : Fin (n + 1) → Fin (d + 1) → ℝ) (i : Fin (n + 1)) (a : Fin (d + 1)) :
    glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) (colLastMatrix u) G Z i a =
      u a *
        (Fin.init (Z i) ⬝ᵥ
          P_q *ᵥ fun s : Fin d ↦
            ∑ j ∈ Finset.Iic i,
              gateMatProd G Z j i a s.castSucc * Z j (Fin.last d) *
                (P_kᵀ *ᵥ Fin.init (Z j)) s) := by
  rw [glaOutput_apply, glaState_eq_sum, padZeroMatrix_transpose_mulVec, sum_mulVec,
    Finset.sum_apply]
  simp only [hadamard_mulVec_of_eq_zero, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    colLastMatrix_transpose_mulVec, Pi.smul_apply, smul_eq_mul, padZeroMatrix_transpose_mulVec,
    Fin.snoc_castSucc, dotProduct_mulVec_comm]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma glaOutput_inputPrompt_colLast_coord {n d : ℕ}
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin (d + 1) → ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (i' : Fin (d + 1)) :
    glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) (colLastMatrix u) G
        (inputPrompt X y x) (Fin.last n) i' =
      x ⬝ᵥ
        wpgdFeaturePred P_k P_q
          (u i' • gateWeightMatrix fun j r ↦ G (inputPrompt X y x j) i' r.castSucc) X y := by
  rw [glaOutput_padZero_colLast, wpgdFeaturePred_smul, dotProduct_smul, smul_eq_mul,
    inputPrompt_last, Fin.init_snoc]
  refine congrArg (fun v ↦ u i' * (x ⬝ᵥ P_q *ᵥ v)) ?_
  ext s
  rw [fin_Iic_last, Fin.sum_univ_castSucc]
  simp only [inputPrompt_last, Fin.snoc_last, mul_zero, zero_mul, add_zero,
    inputPrompt_castSucc, Fin.init_snoc, gateMatProd_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.hadamard_apply,
    gateWeightMatrix_apply, gateCumProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_pkx : (∑ t : Fin d, P_k t s * X j t) = ∑ t : Fin d, X j t * P_k t s :=
    Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [h_pkx]; ring

/-- Single-layer GLA with restricted attention matrices and last-coordinate readout implements
one-step feature-weighted WPGD with weights induced by the last row of the gate matrices. -/
theorem gla_eq_wpgd {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    (glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) unitLastMatrix G
      (inputPrompt X y x) (Fin.last n)) (Fin.last d) =
      x ⬝ᵥ wpgdFeaturePred P_k P_q
        (gateWeightMatrix fun i r ↦ G (inputPrompt X y x i) (Fin.last d) r.castSucc) X y := by
  rw [unitLastMatrix_eq_colLastMatrix, glaOutput_inputPrompt_colLast_coord]; simp

/-- Coordinatewise equivalence for Construction 2: each entry `i'` of the `(d + 1)`-dimensional
GLA output implements one-step WPGD using row `i'` of the gating matrices scaled by `u i'`. -/
theorem gla_construction2_coord {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin (d + 1) → ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (i' : Fin (d + 1)) :
    (glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) (colLastMatrix u) G
      (inputPrompt X y x) (Fin.last n)) i' =
      x ⬝ᵥ wpgdFeaturePred P_k P_q
        (u i' • gateWeightMatrix fun j r ↦ G (inputPrompt X y x j) i' r.castSucc) X y :=
  glaOutput_inputPrompt_colLast_coord P_k P_q u G X y x i'

/-- With value matrix `colLastMatrix u` and linear prediction head `h`, single-layer GLA
implements one-step feature-weighted WPGD with combined weighting matrix
`∑ i', (h i' * u i') • Ω_{i'}`. -/
theorem gla_construction2_eq_wpgd {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (u h : Fin (d + 1) → ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    h ⬝ᵥ glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) (colLastMatrix u) G
      (inputPrompt X y x) (Fin.last n) =
      x ⬝ᵥ wpgdFeaturePred P_k P_q
        (∑ i' : Fin (d + 1),
          (h i' * u i') •
            gateWeightMatrix fun j r ↦ G (inputPrompt X y x j) i' r.castSucc)
        X y := by
  rw [wpgdFeaturePred_sum, dotProduct_sum]
  change (∑ i' : Fin (d + 1), h i' *
      glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) (colLastMatrix u) G
        (inputPrompt X y x) (Fin.last n) i') = _
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [gla_construction2_coord, wpgdFeaturePred_smul, wpgdFeaturePred_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- When the last-row gate vectors are coordinate-independent (`gs j`), single-layer GLA reduces
to sample-wise WPGD with preconditioner `P_q * P_kᵀ` and cumulative scalar weights. -/
theorem gla_scalarGating_eq_sampleWpgd {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ)
    (gs : Fin (n + 1) → ℝ)
    (hG : ∀ (j : Fin (n + 1)) (r : Fin d), G (inputPrompt X y x j) (Fin.last d) r.castSucc = gs j) :
    (glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) unitLastMatrix G
      (inputPrompt X y x) (Fin.last n)) (Fin.last d) =
      x ⬝ᵥ sampleWpgdPred (P_q * P_kᵀ)
        (fun i ↦ ∏ k ∈ Finset.Ioc i.castSucc (Fin.last n), gs k) X y := by
  rw [gla_eq_wpgd]
  have hΩ :
      gateWeightMatrix (fun i r ↦ G (inputPrompt X y x i) (Fin.last d) r.castSucc) =
        Matrix.of fun i _ ↦ ∏ k ∈ Finset.Ioc i.castSucc (Fin.last n), gs k := by
    ext i r; simp [hG]
  rw [hΩ, wpgdFeaturePred_replicateCol]

/-! ### 4. Multi-Layer GLA and Repaired WPGD Recurrences -/

/-- Multi-layer GLA with residual connections, layer-wise key/query matrices `P_k ℓ`, `-(P_q ℓ)`,
and shared value matrix `unitLastMatrix`, starting from `Z₀`. -/
def multiLayerGLA {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    ℕ → Fin (n + 1) → Fin (d + 1) → ℝ
  | 0 => Z₀
  | ℓ + 1 =>
    let Z := multiLayerGLA P_k P_q G Z₀ ℓ
    fun i ↦
      Z i +
        glaOutput (padZeroMatrix (P_k ℓ)) (padZeroMatrix (-(P_q ℓ))) unitLastMatrix G Z i

lemma multiLayerGLA_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    multiLayerGLA P_k P_q G Z₀ 0 = Z₀ ∧
      ∀ ℓ i,
        multiLayerGLA P_k P_q G Z₀ (ℓ + 1) i =
          multiLayerGLA P_k P_q G Z₀ ℓ i +
            glaOutput (padZeroMatrix (P_k ℓ)) (padZeroMatrix (-(P_q ℓ))) unitLastMatrix G
              (multiLayerGLA P_k P_q G Z₀ ℓ) i := ⟨rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma multiLayerGLA_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    multiLayerGLA P_k P_q G Z₀ 0 = Z₀ := rfl

@[simp]
lemma multiLayerGLA_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) (ℓ : ℕ) (i : Fin (n + 1)) :
    multiLayerGLA P_k P_q G Z₀ (ℓ + 1) i =
      multiLayerGLA P_k P_q G Z₀ ℓ i +
        glaOutput (padZeroMatrix (P_k ℓ)) (padZeroMatrix (-(P_q ℓ))) unitLastMatrix G
          (multiLayerGLA P_k P_q G Z₀ ℓ) i := rfl

/-- Elementwise Hadamard division `u ⊘ v` of two vectors in `ℝ^d`. -/
noncomputable def hadamardDiv {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ := fun r ↦ u r / v r

lemma hadamardDiv_def {d : ℕ} (u v : Fin d → ℝ) : hadamardDiv u v = fun r ↦ u r / v r := rfl

@[simp]
lemma hadamardDiv_apply {d : ℕ} (u v : Fin d → ℝ) (r : Fin d) : hadamardDiv u v r = u r / v r := rfl

/-- Causal prefix mask `M_i ∈ ℝ^{n × n}` selecting rows `j ≤ i`. -/
def causalMask {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ if j ≤ i then 1 else 0

lemma causalMask_def {n : ℕ} (i : Fin n) :
    causalMask i = Matrix.diagonal fun j ↦ if j ≤ i then 1 else 0 := rfl

@[simp]
lemma causalMask_apply {n : ℕ} (i a b : Fin n) :
    causalMask i a b = if a = b then (if a ≤ i then 1 else 0) else 0 :=
  Matrix.diagonal_apply (fun j ↦ if j ≤ i then 1 else 0) a b

@[simp]
lemma causalMask_mulVec {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (j : Fin n) :
    (causalMask i *ᵥ v) j = if j ≤ i then v j else 0 := by simp [causalMask, Matrix.mulVec_diagonal]

/-- Division-free coupled WPGD demonstration trajectories `θ_{i,ℓ}` across layers `ℓ`. -/
def thetaTraj {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) : Fin d → ℝ :=
  Nat.rec (fun _ ↦ 0)
    (fun l prev j ↦
      prev j -
        P_q l *ᵥ
          ∑ r ∈ Finset.Iic j,
            (X r ⬝ᵥ prev r - y r) •
              ((P_k l)ᵀ *ᵥ X r * gateCumProd g r.castSucc j.castSucc))
    ℓ i

lemma thetaTraj_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (∀ i, thetaTraj P_k P_q g X y i 0 = 0) ∧
      ∀ i ℓ,
        thetaTraj P_k P_q g X y i (ℓ + 1) =
          thetaTraj P_k P_q g X y i ℓ -
            P_q ℓ *ᵥ
              ∑ j ∈ Finset.Iic i,
                (X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ - y j) •
                  ((P_k ℓ)ᵀ *ᵥ X j * gateCumProd g j.castSucc i.castSucc) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma thetaTraj_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : thetaTraj P_k P_q g X y i 0 = 0 := rfl

@[simp]
lemma thetaTraj_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) :
    thetaTraj P_k P_q g X y i (ℓ + 1) =
      thetaTraj P_k P_q g X y i ℓ -
        P_q ℓ *ᵥ
          ∑ j ∈ Finset.Iic i,
            (X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ - y j) •
              ((P_k ℓ)ᵀ *ᵥ X j * gateCumProd g j.castSucc i.castSucc) := rfl

/-- Division-free multi-layer WPGD query parameter trajectory `θ̂_ℓ` without spurious `⊘ g_{n+1}`
and using the previous-layer residuals `y_{ℓ-1}`. -/
def thetaHat {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | ℓ + 1 =>
    let α := x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x
    let X_ℓ := (X * P_k ℓ) ⊙ gateWeightMatrix g
    let y_prev := fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ
    (1 - α) • thetaHat P_k P_q g X y x ℓ - P_q ℓ *ᵥ (X_ℓᵀ *ᵥ (y_prev - y))

lemma thetaHat_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    thetaHat P_k P_q g X y x 0 = 0 ∧
      ∀ ℓ,
        thetaHat P_k P_q g X y x (ℓ + 1) =
          (1 - x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • thetaHat P_k P_q g X y x ℓ -
            P_q ℓ *ᵥ
              (((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
                ((fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ) - y)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
lemma thetaHat_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) : thetaHat P_k P_q g X y x 0 = 0 := rfl

@[simp]
lemma thetaHat_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (ℓ : ℕ) :
    thetaHat P_k P_q g X y x (ℓ + 1) =
      (1 - x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • thetaHat P_k P_q g X y x ℓ -
        P_q ℓ *ᵥ
          (((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
            ((fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ) - y)) := rfl

/-- Masked weighted gradient vector `∇_i = ((X P_k) ⊙ Ω)ᵀ M_i (diag(X Bᵀ) - y)`. -/
def glaGrad {n d : ℕ} (P_k : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (B : Fin n → Fin d → ℝ) (i : Fin n) : Fin d → ℝ :=
  let X_g := (X * P_k) ⊙ gateWeightMatrix g
  let y_pred := fun j ↦ X j ⬝ᵥ B j
  X_gᵀ *ᵥ (causalMask i *ᵥ (y_pred - y))

lemma glaGrad_def {n d : ℕ} (P_k : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (B : Fin n → Fin d → ℝ) (i : Fin n) :
    glaGrad P_k g X y B i =
      ((X * P_k) ⊙ gateWeightMatrix g)ᵀ *ᵥ
        (causalMask i *ᵥ ((fun j ↦ X j ⬝ᵥ B j) - y)) := rfl

@[simp]
lemma glaGrad_apply {n d : ℕ} (P_k : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (B : Fin n → Fin d → ℝ) (i : Fin n) (r : Fin d) :
    glaGrad P_k g X y B i r =
      (((X * P_k) ⊙ gateWeightMatrix g)ᵀ *ᵥ
        (causalMask i *ᵥ ((fun j ↦ X j ⬝ᵥ B j) - y))) r := rfl

/-- Repaired Hadamard-division demonstration trajectories `θ_{i,ℓ}` using `∇_{i,ℓ}` evaluated on
previous-layer parameters `B_{ℓ-1}`. -/
noncomputable def thetaTrajDiv {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) : Fin d → ℝ :=
  Nat.rec (fun _ ↦ 0)
    (fun l prev j ↦
      prev j -
        P_q l *ᵥ
          hadamardDiv (glaGrad (P_k l) g X y prev j)
            (gateCumProd g j.castSucc (Fin.last n)))
    ℓ i

lemma thetaTrajDiv_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (∀ i, thetaTrajDiv P_k P_q g X y i 0 = 0) ∧
      ∀ i ℓ,
        thetaTrajDiv P_k P_q g X y i (ℓ + 1) =
          thetaTrajDiv P_k P_q g X y i ℓ -
            P_q ℓ *ᵥ
              hadamardDiv
                (glaGrad (P_k ℓ) g X y (fun j ↦ thetaTrajDiv P_k P_q g X y j ℓ) i)
                (gateCumProd g i.castSucc (Fin.last n)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma thetaTrajDiv_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : thetaTrajDiv P_k P_q g X y i 0 = 0 := rfl

@[simp]
lemma thetaTrajDiv_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) :
    thetaTrajDiv P_k P_q g X y i (ℓ + 1) =
      thetaTrajDiv P_k P_q g X y i ℓ -
        P_q ℓ *ᵥ
          hadamardDiv
            (glaGrad (P_k ℓ) g X y (fun j ↦ thetaTrajDiv P_k P_q g X y j ℓ) i)
            (gateCumProd g i.castSucc (Fin.last n)) := rfl

/-- Causal linear-attention demonstration trajectories `θ_{i,ℓ}` (unit gates). -/
def linAttnThetaTraj {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (i : Fin n) (ℓ : ℕ) : Fin d → ℝ :=
  Nat.rec (fun _ ↦ 0)
    (fun l prev j ↦
      prev j -
        (P_q l * (P_k l)ᵀ) *ᵥ
          (Xᵀ *ᵥ (causalMask j *ᵥ ((fun r ↦ X r ⬝ᵥ prev r) - y))))
    ℓ i

lemma linAttnThetaTraj_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (∀ i, linAttnThetaTraj P_k P_q X y i 0 = 0) ∧
      ∀ i ℓ,
        linAttnThetaTraj P_k P_q X y i (ℓ + 1) =
          linAttnThetaTraj P_k P_q X y i ℓ -
            (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
              (Xᵀ *ᵥ (causalMask i *ᵥ
                ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y))) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma linAttnThetaTraj_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (i : Fin n) :
    linAttnThetaTraj P_k P_q X y i 0 = 0 := rfl

@[simp]
lemma linAttnThetaTraj_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (i : Fin n) (ℓ : ℕ) :
    linAttnThetaTraj P_k P_q X y i (ℓ + 1) =
      linAttnThetaTraj P_k P_q X y i ℓ -
        (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
          (Xᵀ *ᵥ (causalMask i *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y))) := rfl

/-- Causal linear-attention query parameter trajectory `θ̂_ℓ` using previous-layer residuals
`y_{ℓ-1}`. -/
def linAttnThetaHat {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | ℓ + 1 =>
    let α := x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x
    (1 - α) • linAttnThetaHat P_k P_q X y x ℓ -
      (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
        (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y))

lemma linAttnThetaHat_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    linAttnThetaHat P_k P_q X y x 0 = 0 ∧
      ∀ ℓ,
        linAttnThetaHat P_k P_q X y x (ℓ + 1) =
          (1 - x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • linAttnThetaHat P_k P_q X y x ℓ -
            (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
              (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
lemma linAttnThetaHat_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    linAttnThetaHat P_k P_q X y x 0 = 0 := rfl

@[simp]
lemma linAttnThetaHat_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (ℓ : ℕ) :
    linAttnThetaHat P_k P_q X y x (ℓ + 1) =
      (1 - x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • linAttnThetaHat P_k P_q X y x ℓ -
        (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
          (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y)) := rfl

private lemma glaOutput_unitLast_init_zero {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z : Fin (n + 1) → Fin (d + 1) → ℝ) (i : Fin (n + 1)) :
    Fin.init (glaOutput (padZeroMatrix P_k) (padZeroMatrix P_q) unitLastMatrix G Z i) = 0 := by
  ext r; simp only [Fin.init, Pi.zero_apply]
  rw [unitLastMatrix_eq_colLastMatrix, glaOutput_padZero_colLast]; simp

private lemma glaOutput_unitLast_last {n d : ℕ} (P_k P_q : Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z : Fin (n + 1) → Fin (d + 1) → ℝ) (i : Fin (n + 1)) :
    glaOutput (padZeroMatrix P_k) (padZeroMatrix (-P_q)) unitLastMatrix G Z i (Fin.last d) =
      -(Fin.init (Z i) ⬝ᵥ
          P_q *ᵥ fun s : Fin d ↦
            ∑ j ∈ Finset.Iic i,
              gateMatProd G Z j i (Fin.last d) s.castSucc * Z j (Fin.last d) *
                (P_kᵀ *ᵥ Fin.init (Z j)) s) := by
  rw [unitLastMatrix_eq_colLastMatrix, glaOutput_padZero_colLast]
  simp [Matrix.neg_mulVec, dotProduct_neg]

private lemma multiLayerGLA_repaired_divFree_aux {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (G_feat : (Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : ∀ z, G z = G_feat (Fin.init z))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    ∀ ℓ : ℕ,
      (∀ i : Fin (n + 1),
        Fin.init (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ i) =
          Fin.init (inputPrompt X y x i)) ∧
      (∀ i : Fin n,
        multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ i.castSucc (Fin.last d) =
          y i -
            X i ⬝ᵥ
              thetaTraj P_k P_q
                (fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc) X y i ℓ) ∧
      multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ (Fin.last n) (Fin.last d) =
        -(x ⬝ᵥ
            thetaHat P_k P_q
              (fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc) X y x ℓ) := by
  let g : Fin (n + 1) → Fin d → ℝ :=
    fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc
  intro ℓ
  induction ℓ with
  | zero => refine ⟨fun _ ↦ rfl, fun i ↦ ?_, ?_⟩ <;> simp
  | succ ℓ ih =>
    rcases ih with ⟨ih_init, ih_demo, ih_last⟩
    have hG_eq : ∀ k : Fin (n + 1),
        G (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ k) = G (inputPrompt X y x k) := by
      intro k; rw [hG, ih_init k, ← hG]
    have h_gate : ∀ (j i : Fin (n + 1)) (s : Fin d),
        gateMatProd G (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ) j i (Fin.last d) s.castSucc =
          gateCumProd g j i s := by
      intro j i s; simp only [gateMatProd_apply, gateCumProd_apply, g]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [hG_eq k]
    have h_init : ∀ i : Fin (n + 1),
        Fin.init (multiLayerGLA P_k P_q G (inputPrompt X y x) (ℓ + 1) i) =
          Fin.init (inputPrompt X y x i) := by
      intro i; ext r
      have h0 := congr_fun (glaOutput_unitLast_init_zero (P_k ℓ) (-(P_q ℓ)) G
        (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ) i) r
      simp only [Fin.init, Pi.zero_apply] at h0 ⊢
      rw [multiLayerGLA_succ, Pi.add_apply, h0, add_zero]; exact congr_fun (ih_init i) r
    refine ⟨h_init, fun i ↦ ?_, ?_⟩
    · rw [multiLayerGLA_succ, Pi.add_apply, ih_demo i, glaOutput_unitLast_last, ih_init i.castSucc,
        inputPrompt_castSucc, Fin.init_snoc, thetaTraj_succ, dotProduct_sub]
      have h_vec :
          (fun s : Fin d ↦
            ∑ j ∈ Finset.Iic i.castSucc,
              gateMatProd G (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ) j i.castSucc
                  (Fin.last d) s.castSucc *
                multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j (Fin.last d) *
                ((P_k ℓ)ᵀ *ᵥ Fin.init (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j)) s) =
            -(∑ j ∈ Finset.Iic i,
              (X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ - y j) •
                ((P_k ℓ)ᵀ *ᵥ X j * gateCumProd g j.castSucc i.castSucc)) := by
        ext s; rw [sum_Iic_castSucc, Pi.neg_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h_gate, ih_demo j, ih_init j.castSucc, inputPrompt_castSucc, Fin.init_snoc]
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
      rw [h_vec, Matrix.mulVec_neg, dotProduct_neg]; ring
    · rw [multiLayerGLA_succ, Pi.add_apply, ih_last, glaOutput_unitLast_last,
        ih_init (Fin.last n), inputPrompt_last, Fin.init_snoc, thetaHat_succ]
      have h_vec :
          (fun s : Fin d ↦
            ∑ j ∈ Finset.Iic (Fin.last n),
              gateMatProd G (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ) j (Fin.last n)
                  (Fin.last d) s.castSucc *
                multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j (Fin.last d) *
                ((P_k ℓ)ᵀ *ᵥ Fin.init (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j)) s) =
            -((x ⬝ᵥ thetaHat P_k P_q g X y x ℓ) • ((P_k ℓ)ᵀ *ᵥ x) +
              ((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
                ((fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ) - y)) := by
        ext s; rw [fin_Iic_last, Fin.sum_univ_castSucc, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [h_gate (Fin.last n), gateCumProd_self, Pi.one_apply, one_mul, ih_last,
          ih_init (Fin.last n), inputPrompt_last, Fin.init_snoc]
        have h_demo_sum :
            (∑ j : Fin n,
              gateMatProd G (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ) j.castSucc
                  (Fin.last n) (Fin.last d) s.castSucc *
                multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j.castSucc (Fin.last d) *
                ((P_k ℓ)ᵀ *ᵥ Fin.init
                  (multiLayerGLA P_k P_q G (inputPrompt X y x) ℓ j.castSucc)) s) =
              -(((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
                ((fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ) - y)) s := by
          rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h_gate j.castSucc, ih_demo j, ih_init j.castSucc, inputPrompt_castSucc,
            Fin.init_snoc]
          simp only [Matrix.transpose_apply, Matrix.hadamard_apply, gateWeightMatrix_apply,
            Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
          have h_pkx : ∑ i : Fin d, P_k ℓ i s * X j i = ∑ k : Fin d, X j k * P_k ℓ k s :=
            Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
          rw [h_pkx]; ring
        rw [h_demo_sum]; ring
      rw [h_vec, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        dotProduct_neg, neg_neg, dotProduct_add, dotProduct_smul,
        smul_eq_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring

/-- Unconditional division-free multi-layer GLA equivalence: when `G` depends only on the first `d`
feature coordinates, every layer preserves the feature coordinates and tracks the exact
division-free coupled WPGD trajectories `thetaTraj` and `thetaHat` without any nonzero-gate
assumption or spurious `⊘ g_{n+1}` division. -/
theorem multiLayerGLA_repaired_divFree {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (G_feat : (Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : ∀ z, G z = G_feat (Fin.init z))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (ℓ : ℕ) :
    let Z := multiLayerGLA P_k P_q G (inputPrompt X y x)
    let g : Fin (n + 1) → Fin d → ℝ :=
      fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc
    (∀ i : Fin (n + 1), Fin.init (Z ℓ i) = Fin.init (inputPrompt X y x i)) ∧
      (∀ i : Fin n, Z ℓ i.castSucc (Fin.last d) = y i - X i ⬝ᵥ thetaTraj P_k P_q g X y i ℓ) ∧
      Z ℓ (Fin.last n) (Fin.last d) = -(x ⬝ᵥ thetaHat P_k P_q g X y x ℓ) :=
  multiLayerGLA_repaired_divFree_aux P_k P_q G G_feat hG X y x ℓ

/-- Under non-vanishing post-initial gates (`g k r ≠ 0` for `0 < k.val`), `thetaTrajDiv` equals
the division-free trajectory `thetaTraj`. -/
theorem thetaTrajDiv_eq_thetaTraj {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (hg : ∀ (k : Fin (n + 1)) (r : Fin d), 0 < k.val → g k r ≠ 0) :
    thetaTrajDiv P_k P_q g X y = thetaTraj P_k P_q g X y := by
  funext i ℓ
  induction ℓ generalizing i with
  | zero => rfl
  | succ ℓ ih =>
    rw [thetaTrajDiv_succ, thetaTraj_succ, ih i]
    refine congrArg (_ - ·) (congrArg (P_q ℓ *ᵥ ·) ?_)
    ext r
    have h_nz : gateCumProd g i.castSucc (Fin.last n) r ≠ 0 := by
      rw [gateCumProd_apply, Finset.prod_ne_zero_iff]
      intro k hk
      exact hg k r (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1)
    have h_prev :
        (fun j₀ ↦ X j₀ ⬝ᵥ thetaTrajDiv P_k P_q g X y j₀ ℓ) =
          fun j₀ ↦ X j₀ ⬝ᵥ thetaTraj P_k P_q g X y j₀ ℓ :=
      funext fun j₀ ↦ by rw [ih j₀]
    rw [hadamardDiv_apply, glaGrad_apply, h_prev, Matrix.mulVec, dotProduct]
    have h_sum :
        (∑ j : Fin n,
          ((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ r j *
            (causalMask i *ᵥ ((fun j₀ ↦ X j₀ ⬝ᵥ thetaTraj P_k P_q g X y j₀ ℓ) - y)) j) =
          ∑ j ∈ Finset.Iic i,
            (X j ⬝ᵥ thetaTraj P_k P_q g X y j ℓ - y j) *
              (((P_k ℓ)ᵀ *ᵥ X j) r * gateCumProd g j.castSucc i.castSucc r) *
                gateCumProd g i.castSucc (Fin.last n) r := by
      simp only [causalMask_mulVec, mul_ite, mul_zero, ← Finset.sum_filter, fin_filter_le_eq_Iic]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j.castSucc ≤ i.castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hj)
      have h_mul := congr_fun (gateCumProd_mul_eq g hj_le (Fin.le_last i.castSucc)) r
      simp only [Pi.mul_apply] at h_mul
      simp only [Matrix.transpose_apply, Matrix.hadamard_apply, gateWeightMatrix_apply,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, ← h_mul]
      have h_pkx : ∑ k : Fin d, P_k ℓ k r * X j k = ∑ k : Fin d, X j k * P_k ℓ k r :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [h_pkx]; ring
    rw [h_sum, ← Finset.sum_mul, mul_div_cancel_right₀ _ h_nz]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]

/-- Repaired multi-layer GLA theorem (division form): when `G` depends only on the first `d`
feature coordinates and `g k r ≠ 0` for `0 < k.val`, the GLA layer outputs track `thetaTrajDiv`
(with `∇_{i,ℓ}` evaluated on previous-layer parameters `B_{ℓ-1}`) and `thetaHat` (without
spurious `⊘ g_{n+1}`). -/
theorem multiLayerGLA_repaired {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (G_feat : (Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : ∀ z, G z = G_feat (Fin.init z))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ)
    (hg : ∀ (k : Fin (n + 1)) (r : Fin d), 0 < k.val →
      G (inputPrompt X y x k) (Fin.last d) r.castSucc ≠ 0)
    (ℓ : ℕ) :
    let Z := multiLayerGLA P_k P_q G (inputPrompt X y x)
    let g : Fin (n + 1) → Fin d → ℝ :=
      fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc
    (∀ i : Fin n,
      Z ℓ i.castSucc (Fin.last d) = y i - X i ⬝ᵥ thetaTrajDiv P_k P_q g X y i ℓ) ∧
      Z ℓ (Fin.last n) (Fin.last d) = -(x ⬝ᵥ thetaHat P_k P_q g X y x ℓ) := by
  have hdf := multiLayerGLA_repaired_divFree P_k P_q G G_feat hG X y x ℓ
  have hdiv := thetaTrajDiv_eq_thetaTraj P_k P_q
    (fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc) X y hg
  exact ⟨fun i ↦ by rw [hdiv]; exact hdf.2.1 i, hdf.2.2⟩

private lemma linAttnThetaTraj_eq_thetaTraj {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    linAttnThetaTraj P_k P_q X y =
      thetaTraj P_k P_q (fun _ _ ↦ 1) X y := by
  funext i ℓ
  induction ℓ generalizing i with
  | zero => rfl
  | succ ℓ ih =>
    rw [linAttnThetaTraj_succ, thetaTraj_succ, ih i, ← Matrix.mulVec_mulVec]
    refine congrArg (_ - ·) (congrArg (P_q ℓ *ᵥ ·) ?_)
    have hc : ∀ v : Fin n → ℝ, causalMask i *ᵥ v = fun j ↦ if j ≤ i then v j else 0 :=
      fun v ↦ funext (causalMask_mulVec i v)
    rw [hc]
    ext r
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, ← Finset.sum_filter,
      fin_filter_le_eq_Iic, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, gateCumProd_apply,
      Finset.prod_const_one, mul_one, smul_eq_mul, Pi.sub_apply, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring

private lemma linAttnThetaHat_eq_thetaHat {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    linAttnThetaHat P_k P_q X y x =
      thetaHat P_k P_q (fun _ _ ↦ 1) X y x := by
  funext ℓ
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [linAttnThetaHat_succ, thetaHat_succ, ih]
    have hPQ :
        (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ
            (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y)) =
          P_q ℓ *ᵥ
            ((P_k ℓ)ᵀ *ᵥ (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ linAttnThetaTraj P_k P_q X y j ℓ) - y))) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    rw [hPQ]
    refine congrArg (_ - ·) (congrArg (P_q ℓ *ᵥ ·) ?_)
    have h_gate_one : gateWeightMatrix (fun (_ : Fin (n + 1)) (_ : Fin d) ↦ (1 : ℝ)) =
        Matrix.of 1 := by ext i r; simp
    rw [h_gate_one, Matrix.hadamard_of_one, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    refine congrArg (fun v ↦ (P_k ℓ)ᵀ *ᵥ (Xᵀ *ᵥ v)) ?_
    ext j; simp [linAttnThetaTraj_eq_thetaTraj]

/-- Repaired causal linear-attention corollary: when `G` is identically the all-ones matrix,
multi-layer GLA implements causal preconditioned GD with weight decay `α_ℓ` and gradient evaluated
at the previous-layer predictions `y_{ℓ-1}` (not `y_ℓ`). -/
theorem multiLayerLinearAttention_repaired {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (ℓ : ℕ) :
    let G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let Z := multiLayerGLA P_k P_q G (inputPrompt X y x)
    (∀ i : Fin n,
      Z ℓ i.castSucc (Fin.last d) = y i - X i ⬝ᵥ linAttnThetaTraj P_k P_q X y i ℓ) ∧
      Z ℓ (Fin.last n) (Fin.last d) = -(x ⬝ᵥ linAttnThetaHat P_k P_q X y x ℓ) := by
  let G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hdf := multiLayerGLA_repaired_divFree P_k P_q G (fun _ ↦ Matrix.of fun _ _ ↦ 1)
    (fun _ ↦ rfl) X y x ℓ
  have h_traj : (fun (j : Fin (n + 1)) (r : Fin d) ↦ G (inputPrompt X y x j) (Fin.last d)
      r.castSucc) = fun _ _ ↦ 1 := rfl
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [linAttnThetaTraj_eq_thetaTraj]; simpa [G, h_traj] using hdf.2.1 i
  · rw [linAttnThetaHat_eq_thetaHat]; simpa [G, h_traj] using hdf.2.2

end

end Papers.arxiv_2504_04308
