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

public import Papers.arxiv_2504_04308.GlaWpgd

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Layer GLA (`+P_{q,ℓ}`) and Multi-Layer Source Discrepancy Counterexamples

This module formalizes the Appendix B.2 (`+P_{q,ℓ}`) multi-layer Gated Linear Attention theorem
together with the explicit `n = 1, d = 1` counterexamples for the Section 3.2 and Appendix B.2
multi-layer GLA and causal linear-attention source discrepancies of `arXiv:2504.04308v1`, under
standard Lean axioms.

## Main declarations

- `multiLayerGLAPos`, `thetaTrajPos`, `thetaHatPos`, `thetaTrajDivPos`,
  `multiLayerGLA_pos_repaired_divFree`, `multiLayerGLA_pos_repaired`:
  multi-layer GLA with `+P_{q,ℓ}` parameterization and coupled division-free / division-form WPGD
  trajectories (`(1 + α_ℓ)` and previous-layer residuals `y_{ℓ-1}`).
- `multiLayerGLA_paper_spurious_div_gn1`, `multiLayerGLA_paper_off_by_one_y_ell`,
  `multiLayerLinearAttention_paper_off_by_one_y_ell`:
  explicit `n = 1, d = 1` counterexamples witnessing the spurious `⊘ g_{n+1}` division and
  off-by-one `y_ℓ` gradient evaluation in the multi-layer GLA theorems and causal linear-attention
  corollary.

## Source correspondence

- Section 3.2 (`lemma:multi layer`, `corol multi`) & Appendix B.2 (`supp/multi_layer.tex`):
  `multiLayerGLAPos`, `thetaTrajPos`, `thetaHatPos`, `thetaTrajDivPos`,
  `multiLayerGLA_pos_repaired_divFree`, `multiLayerGLA_pos_repaired`, and the three multi-layer
  counterexamples.

## Formalization Notes

In `arXiv:2504.04308v1` (Section 3.2 and Appendix B.2):
1. The last-token parameter update spuriously divides `∇_{n,ℓ}` by `g_{n+1}` even though the
   cumulative gate matrix `Ω` already incorporates `g_{n+1}`
   (`multiLayerGLA_paper_spurious_div_gn1`).
2. The multi-layer GLA theorems (`lemma:multi layer` and Appendix B.2) and causal linear-attention
   corollary (`corol multi`) evaluate the gradient residual using `y_ℓ = diag(X B_ℓᵀ)` rather than
   the previous-layer residual `y_{ℓ-1}` (`multiLayerGLA_paper_off_by_one_y_ell`,
   `multiLayerLinearAttention_paper_off_by_one_y_ell`).
-/

namespace Papers.arxiv_2504_04308

public section

open scoped Matrix

private lemma fin1_Iic_zero : Finset.Iic (0 : Fin 1) = {0} := by decide

/-- Multi-layer GLA with residual connections for Appendix B.2 (`+P_{q,ℓ}` parameterization),
equal to `multiLayerGLA` with `fun ℓ ↦ -(P_q ℓ)`. -/
def multiLayerGLAPos {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    ℕ → Fin (n + 1) → Fin (d + 1) → ℝ :=
  multiLayerGLA P_k (fun ℓ ↦ -(P_q ℓ)) G Z₀

lemma multiLayerGLAPos_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    multiLayerGLAPos P_k P_q G Z₀ = multiLayerGLA P_k (fun ℓ ↦ -(P_q ℓ)) G Z₀ := by
  unfold multiLayerGLAPos; rfl

@[simp]
lemma multiLayerGLAPos_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) :
    multiLayerGLAPos P_k P_q G Z₀ 0 = Z₀ := by
  rw [multiLayerGLAPos_def, multiLayerGLA_zero]

@[simp]
lemma multiLayerGLAPos_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Z₀ : Fin (n + 1) → Fin (d + 1) → ℝ) (ℓ : ℕ) (i : Fin (n + 1)) :
    multiLayerGLAPos P_k P_q G Z₀ (ℓ + 1) i =
      multiLayerGLAPos P_k P_q G Z₀ ℓ i +
        glaOutput (padZeroMatrix (P_k ℓ)) (padZeroMatrix (P_q ℓ)) unitLastMatrix G
          (multiLayerGLAPos P_k P_q G Z₀ ℓ) i := by
  simp [multiLayerGLAPos_def]

/-- Division-free coupled WPGD demonstration trajectories for Appendix B.2 (`+P_{q,ℓ}`):
`θ_{i,ℓ} = θ_{i,ℓ-1} + P_{q,ℓ} ∑_{j ≤ i} (x_jᵀ θ_{j,ℓ-1} - y_j) (P_{k,ℓ}ᵀ x_j ⊙ g_{j:i})`. -/
def thetaTrajPos {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) : Fin d → ℝ :=
  Nat.rec (fun _ ↦ 0)
    (fun l prev j ↦
      prev j +
        P_q l *ᵥ
          ∑ r ∈ Finset.Iic j,
            (X r ⬝ᵥ prev r - y r) •
              ((P_k l)ᵀ *ᵥ X r * gateCumProd g r.castSucc j.castSucc))
    ℓ i

lemma thetaTrajPos_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (∀ i, thetaTrajPos P_k P_q g X y i 0 = 0) ∧
      ∀ i ℓ,
        thetaTrajPos P_k P_q g X y i (ℓ + 1) =
          thetaTrajPos P_k P_q g X y i ℓ +
            P_q ℓ *ᵥ
              ∑ j ∈ Finset.Iic i,
                (X j ⬝ᵥ thetaTrajPos P_k P_q g X y j ℓ - y j) •
                  ((P_k ℓ)ᵀ *ᵥ X j * gateCumProd g j.castSucc i.castSucc) := by
  unfold thetaTrajPos; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma thetaTrajPos_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : thetaTrajPos P_k P_q g X y i 0 = 0 := by
  exact (thetaTrajPos_def P_k P_q g X y).1 i

@[simp]
lemma thetaTrajPos_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) :
    thetaTrajPos P_k P_q g X y i (ℓ + 1) =
      thetaTrajPos P_k P_q g X y i ℓ +
        P_q ℓ *ᵥ
          ∑ j ∈ Finset.Iic i,
            (X j ⬝ᵥ thetaTrajPos P_k P_q g X y j ℓ - y j) •
              ((P_k ℓ)ᵀ *ᵥ X j * gateCumProd g j.castSucc i.castSucc) := by
  exact (thetaTrajPos_def P_k P_q g X y).2 i ℓ

/-- Division-free query parameter trajectory `θ̂_ℓ` for Appendix B.2 (`+P_{q,ℓ}`):
`θ̂_ℓ = (1 + α_ℓ) θ̂_{ℓ-1} + P_{q,ℓ} X_ℓᵀ (y_{ℓ-1} - y)`. -/
def thetaHatPos {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) : ℕ → Fin d → ℝ :=
  Nat.rec 0 fun ℓ prev ↦
    let α := x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x
    let X_ℓ := (X * P_k ℓ) ⊙ gateWeightMatrix g
    let y_prev := fun j ↦ X j ⬝ᵥ thetaTrajPos P_k P_q g X y j ℓ
    (1 + α) • prev + P_q ℓ *ᵥ (X_ℓᵀ *ᵥ (y_prev - y))

lemma thetaHatPos_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    thetaHatPos P_k P_q g X y x 0 = 0 ∧
      ∀ ℓ,
        thetaHatPos P_k P_q g X y x (ℓ + 1) =
          (1 + x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • thetaHatPos P_k P_q g X y x ℓ +
            P_q ℓ *ᵥ
              (((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
                ((fun j ↦ X j ⬝ᵥ thetaTrajPos P_k P_q g X y j ℓ) - y)) := by
  unfold thetaHatPos; exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
lemma thetaHatPos_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) : thetaHatPos P_k P_q g X y x 0 = 0 := by
  exact (thetaHatPos_def P_k P_q g X y x).1

@[simp]
lemma thetaHatPos_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (x : Fin d → ℝ) (ℓ : ℕ) :
    thetaHatPos P_k P_q g X y x (ℓ + 1) =
      (1 + x ⬝ᵥ (P_q ℓ * (P_k ℓ)ᵀ) *ᵥ x) • thetaHatPos P_k P_q g X y x ℓ +
        P_q ℓ *ᵥ
          (((X * P_k ℓ) ⊙ gateWeightMatrix g)ᵀ *ᵥ
            ((fun j ↦ X j ⬝ᵥ thetaTrajPos P_k P_q g X y j ℓ) - y)) := by
  exact (thetaHatPos_def P_k P_q g X y x).2 ℓ

/-- Repaired Hadamard-division demonstration trajectories for Appendix B.2 (`+P_{q,ℓ}`) using
`∇_{i,ℓ}` evaluated on previous-layer parameters `B_{ℓ-1}`. -/
noncomputable def thetaTrajDivPos {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) : Fin d → ℝ :=
  Nat.rec (fun _ ↦ 0)
    (fun l prev j ↦
      prev j +
        P_q l *ᵥ
          hadamardDiv (glaGrad (P_k l) g X y prev j)
            (gateCumProd g j.castSucc (Fin.last n)))
    ℓ i

lemma thetaTrajDivPos_def {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (∀ i, thetaTrajDivPos P_k P_q g X y i 0 = 0) ∧
      ∀ i ℓ,
        thetaTrajDivPos P_k P_q g X y i (ℓ + 1) =
          thetaTrajDivPos P_k P_q g X y i ℓ +
            P_q ℓ *ᵥ
              hadamardDiv
                (glaGrad (P_k ℓ) g X y (fun j ↦ thetaTrajDivPos P_k P_q g X y j ℓ) i)
                (gateCumProd g i.castSucc (Fin.last n)) := by
  unfold thetaTrajDivPos; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp]
lemma thetaTrajDivPos_zero {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) : thetaTrajDivPos P_k P_q g X y i 0 = 0 := by
  exact (thetaTrajDivPos_def P_k P_q g X y).1 i

@[simp]
lemma thetaTrajDivPos_succ {n d : ℕ} (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (g : Fin (n + 1) → Fin d → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (ℓ : ℕ) :
    thetaTrajDivPos P_k P_q g X y i (ℓ + 1) =
      thetaTrajDivPos P_k P_q g X y i ℓ +
        P_q ℓ *ᵥ
          hadamardDiv
            (glaGrad (P_k ℓ) g X y (fun j ↦ thetaTrajDivPos P_k P_q g X y j ℓ) i)
            (gateCumProd g i.castSucc (Fin.last n)) := by
  exact (thetaTrajDivPos_def P_k P_q g X y).2 i ℓ

private lemma thetaTrajPos_eq_thetaTraj_neg {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (g : Fin (n + 1) → Fin d → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    thetaTrajPos P_k P_q g X y = thetaTraj P_k (fun ℓ ↦ -(P_q ℓ)) g X y := by
  funext i ℓ
  induction ℓ generalizing i with
  | zero => rw [thetaTrajPos_zero, thetaTraj_zero]
  | succ ℓ ih =>
    rw [thetaTrajPos_succ, thetaTraj_succ, ih i, Matrix.neg_mulVec, sub_neg_eq_add]
    simp_rw [ih]

private lemma thetaHatPos_eq_thetaHat_neg {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (g : Fin (n + 1) → Fin d → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    thetaHatPos P_k P_q g X y x = thetaHat P_k (fun ℓ ↦ -(P_q ℓ)) g X y x := by
  funext ℓ
  induction ℓ with
  | zero => rw [thetaHatPos_zero, thetaHat_zero]
  | succ ℓ ih =>
    rw [thetaHatPos_succ, thetaHat_succ, ih, thetaTrajPos_eq_thetaTraj_neg, Matrix.neg_mul,
      Matrix.neg_mulVec, dotProduct_neg, sub_neg_eq_add, Matrix.neg_mulVec, sub_neg_eq_add]

private lemma thetaTrajDivPos_eq_thetaTrajDiv_neg {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ) (g : Fin (n + 1) → Fin d → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    thetaTrajDivPos P_k P_q g X y = thetaTrajDiv P_k (fun ℓ ↦ -(P_q ℓ)) g X y := by
  funext i ℓ
  induction ℓ generalizing i with
  | zero => rw [thetaTrajDivPos_zero, thetaTrajDiv_zero]
  | succ ℓ ih =>
    rw [thetaTrajDivPos_succ, thetaTrajDiv_succ, ih i, Matrix.neg_mulVec, sub_neg_eq_add]
    simp_rw [ih]

/-- Appendix B.2 multi-layer GLA theorem (unconditional division-free form, `+P_{q,ℓ}`):
when `W_{q,ℓ}` uses `+P_{q,ℓ}` and `G` depends only on the first `d` coordinates, the outputs
track `thetaTrajPos` and `thetaHatPos` (with `(1 + α_ℓ)` and previous-layer `y_{ℓ-1}`). -/
theorem multiLayerGLA_pos_repaired_divFree {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (G_feat : (Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : ∀ z, G z = G_feat (Fin.init z))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (ℓ : ℕ) :
    let Z := multiLayerGLAPos P_k P_q G (inputPrompt X y x)
    let g : Fin (n + 1) → Fin d → ℝ :=
      fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc
    (∀ i : Fin (n + 1), Fin.init (Z ℓ i) = Fin.init (inputPrompt X y x i)) ∧
      (∀ i : Fin n, Z ℓ i.castSucc (Fin.last d) = y i - X i ⬝ᵥ thetaTrajPos P_k P_q g X y i ℓ) ∧
      Z ℓ (Fin.last n) (Fin.last d) = -(x ⬝ᵥ thetaHatPos P_k P_q g X y x ℓ) := by
  intro Z g
  have h := multiLayerGLA_repaired_divFree P_k (fun ℓ ↦ -(P_q ℓ)) G G_feat hG X y x ℓ
  simpa only [Z, g, multiLayerGLAPos_def, thetaTrajPos_eq_thetaTraj_neg,
    thetaHatPos_eq_thetaHat_neg] using h

/-- Appendix B.2 multi-layer GLA theorem (repaired division form, `+P_{q,ℓ}`): when `W_{q,ℓ}`
uses `+P_{q,ℓ}`, `G` depends only on the first `d` feature coordinates, and `g k r ≠ 0` for
`0 < k.val`, the GLA layer outputs track `thetaTrajDivPos` and `thetaHatPos`. -/
theorem multiLayerGLA_pos_repaired {n d : ℕ}
    (P_k P_q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (G : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (G_feat : (Fin d → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hG : ∀ z, G z = G_feat (Fin.init z))
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ)
    (hg : ∀ (k : Fin (n + 1)) (r : Fin d), 0 < k.val →
      G (inputPrompt X y x k) (Fin.last d) r.castSucc ≠ 0)
    (ℓ : ℕ) :
    let Z := multiLayerGLAPos P_k P_q G (inputPrompt X y x)
    let g : Fin (n + 1) → Fin d → ℝ :=
      fun j r ↦ G (inputPrompt X y x j) (Fin.last d) r.castSucc
    (∀ i : Fin n,
      Z ℓ i.castSucc (Fin.last d) = y i - X i ⬝ᵥ thetaTrajDivPos P_k P_q g X y i ℓ) ∧
      Z ℓ (Fin.last n) (Fin.last d) = -(x ⬝ᵥ thetaHatPos P_k P_q g X y x ℓ) := by
  intro Z g
  have h := multiLayerGLA_repaired P_k (fun ℓ ↦ -(P_q ℓ)) G G_feat hG X y x hg ℓ
  simpa only [Z, g, multiLayerGLAPos_def, thetaTrajDivPos_eq_thetaTrajDiv_neg,
    thetaHatPos_eq_thetaHat_neg] using h

/-! ### Counterexamples for Multi-Layer GLA Source Discrepancies -/

/-- Counterexample (`n = 1, d = 1, L = 1`) for the spurious `⊘ g_{n+1}` division in the
last-token update of the multi-layer GLA theorem: with constant gate `G ≡ 2` (so `g_{n+1} = 2 ≠ 0`),
true GLA outputs `-2`, whereas dividing `∇_{0,1}` by `g_{n+1}` gives `θ̂_1 = 1` and output `-1`. -/
theorem multiLayerGLA_paper_spurious_div_gn1 :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 1
    let x : Fin 1 → ℝ := 1
    let P_k : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P_q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 2
    let g : Fin 2 → Fin 1 → ℝ := fun j r ↦ G (inputPrompt X y x j) (Fin.last 1) r.castSucc
    let α := x ⬝ᵥ (P_q 0 * (P_k 0)ᵀ) *ᵥ x
    let grad := glaGrad (P_k 0) g X y (fun j ↦ thetaTraj P_k P_q g X y j 0) 0
    let thetaHatPaper := (1 - α) • (0 : Fin 1 → ℝ) - P_q 0 *ᵥ hadamardDiv grad (g (Fin.last 1))
    (∀ k r, 0 < k.val → g k r ≠ 0) ∧
      multiLayerGLA P_k P_q G (inputPrompt X y x) 1 (Fin.last 1) (Fin.last 1) = -2 ∧
      -(x ⬝ᵥ thetaHatPaper) = -1 ∧
      multiLayerGLA P_k P_q G (inputPrompt X y x) 1 (Fin.last 1) (Fin.last 1) ≠
        -(x ⬝ᵥ thetaHatPaper) := by
  intro X y x P_k P_q G g α grad thetaHatPaper
  have h_nz : ∀ k r, 0 < k.val → g k r ≠ 0 := fun k r _ ↦ by simp [g, G]
  have h_df := (multiLayerGLA_repaired_divFree P_k P_q G (fun _ ↦ Matrix.of fun _ _ ↦ 2)
    (fun _ ↦ rfl) X y x 1).2.2
  have h_true : multiLayerGLA P_k P_q G (inputPrompt X y x) 1 (Fin.last 1) (Fin.last 1) = -2 := by
    rw [h_df]
    simp [X, y, x, P_k, P_q, G, Matrix.mulVec, dotProduct]
  have h_paper : -(x ⬝ᵥ thetaHatPaper) = -1 := by
    simp only [thetaHatPaper, grad, α, smul_zero, zero_sub, dotProduct_neg]
    simp [X, y, x, P_k, P_q, G, g, glaGrad_def, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  refine ⟨h_nz, h_true, h_paper, ?_⟩
  rw [h_true, h_paper]; norm_num

/-- Counterexample (`n = 1, d = 1, L = 1`) for the off-by-one `y_ℓ` error in the multi-layer GLA
theorem: even with unit gates `G ≡ 1`, evaluating `∇_{0,1}` at the layer-1 parameter `B_1` (where
`Z 1 0 1 = y 0 - x_0 ⬝ᵥ B_1 0`) makes `∇_{0,1} = 0` and predicts `0 ≠ -1`; moreover, no pair
`(B_1, thetaHat1)` satisfies the paper's literal layer-1 system of equations. -/
theorem multiLayerGLA_paper_off_by_one_y_ell :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 1
    let x : Fin 1 → ℝ := 1
    let P_k : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P_q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let g : Fin 2 → Fin 1 → ℝ := fun j r ↦ G (inputPrompt X y x j) (Fin.last 1) r.castSucc
    let Z := multiLayerGLA P_k P_q G (inputPrompt X y x)
    let α := x ⬝ᵥ (P_q 0 * (P_k 0)ᵀ) *ᵥ x
    Z 1 0 (Fin.last 1) = 0 ∧
      Z 1 (Fin.last 1) (Fin.last 1) = -1 ∧
      (∀ B₁ : Fin 1 → Fin 1 → ℝ,
        Z 1 0 (Fin.last 1) = y 0 - X 0 ⬝ᵥ B₁ 0 →
        glaGrad (P_k 0) g X y B₁ 0 = 0 ∧
          -(x ⬝ᵥ ((1 - α) • (0 : Fin 1 → ℝ) -
            P_q 0 *ᵥ hadamardDiv (glaGrad (P_k 0) g X y B₁ 0) (g (Fin.last 1)))) = 0) ∧
      ¬ ∃ (B₁ : Fin 1 → Fin 1 → ℝ) (thetaHat1 : Fin 1 → ℝ),
          Z 1 0 (Fin.last 1) = y 0 - X 0 ⬝ᵥ B₁ 0 ∧
          B₁ 0 = (0 : Fin 1 → ℝ) -
            P_q 0 *ᵥ hadamardDiv (glaGrad (P_k 0) g X y B₁ 0)
              (gateCumProd g 0 (Fin.last 1)) ∧
          thetaHat1 = (1 - α) • (0 : Fin 1 → ℝ) -
            P_q 0 *ᵥ hadamardDiv (glaGrad (P_k 0) g X y B₁ 0) (g (Fin.last 1)) ∧
          Z 1 (Fin.last 1) (Fin.last 1) = -(x ⬝ᵥ thetaHat1) := by
  intro X y x P_k P_q G g Z α
  have h_df := multiLayerGLA_repaired_divFree P_k P_q G (fun _ ↦ Matrix.of fun _ _ ↦ 1)
    (fun _ ↦ rfl) X y x 1
  have h_demo : Z 1 0 (Fin.last 1) = 0 := by
    have h0 := h_df.2.1 0; change Z 1 0 (Fin.last 1) = _ at h0; rw [h0]
    simp [X, y, P_k, P_q, G, dotProduct]
  have h_last : Z 1 (Fin.last 1) (Fin.last 1) = -1 := by
    have h1 := h_df.2.2; change Z 1 (Fin.last 1) (Fin.last 1) = _ at h1; rw [h1]
    simp [X, y, x, P_k, P_q, G, Matrix.mulVec, dotProduct]
  refine ⟨h_demo, h_last, ?_, ?_⟩
  · intro B₁ hB₁; rw [h_demo] at hB₁
    have hb : B₁ 0 0 = 1 := by simp [X, y, dotProduct] at hB₁; linarith
    refine ⟨?_, ?_⟩
    · ext r; fin_cases r
      simp [X, y, P_k, G, g, Matrix.mulVec, dotProduct, hb]
    · simp [X, y, x, P_k, P_q, G, g, α, Matrix.mulVec, dotProduct, hb]
  · rintro ⟨B₁, thetaHat1, hB₁, hB₁_eq, _, _⟩
    rw [h_demo] at hB₁
    have hb1 : B₁ 0 0 = 1 := by simp [X, y, dotProduct] at hB₁; linarith
    have hb2 := congr_fun hB₁_eq 0
    simp [X, y, P_k, P_q, G, g, glaGrad_def, hadamardDiv_def, Matrix.mulVec, dotProduct,
      hb1] at hb2

/-- Counterexample (`n = 1, d = 1, L = 1`) for the off-by-one `y_ℓ` error in the multi-layer
causal linear-attention corollary: evaluating `Xᵀ (y_1 - y)` at `y_1 = diag(X B_1ᵀ)` yields
`θ̂_1 = 0` and prediction `0 ≠ -1`. -/
theorem multiLayerLinearAttention_paper_off_by_one_y_ell :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 1
    let x : Fin 1 → ℝ := 1
    let P_k : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P_q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let Z := multiLayerGLA P_k P_q G (inputPrompt X y x)
    let α := x ⬝ᵥ (P_q 0 * (P_k 0)ᵀ) *ᵥ x
    Z 1 (Fin.last 1) (Fin.last 1) = -1 ∧
      (∀ B₁ : Fin 1 → Fin 1 → ℝ,
        Z 1 0 (Fin.last 1) = y 0 - X 0 ⬝ᵥ B₁ 0 →
        let y₁ : Fin 1 → ℝ := fun j ↦ X j ⬝ᵥ B₁ j;
        let thetaHat1Paper :=
          (1 - α) • (0 : Fin 1 → ℝ) - (P_q 0 * (P_k 0)ᵀ) *ᵥ (Xᵀ *ᵥ (y₁ - y));
        -(x ⬝ᵥ thetaHat1Paper) = 0 ∧ Z 1 (Fin.last 1) (Fin.last 1) ≠ -(x ⬝ᵥ thetaHat1Paper)) := by
  intro X y x P_k P_q G Z α
  have hla := multiLayerLinearAttention_repaired P_k P_q X y x 1
  have h_demo : Z 1 0 (Fin.last 1) = 0 := by
    have h0 := hla.1 0; change Z 1 0 (Fin.last 1) = _ at h0; rw [h0]
    simp [X, y, P_k, P_q, Matrix.mulVec, dotProduct]
  have h_last : Z 1 (Fin.last 1) (Fin.last 1) = -1 := by
    have h1 := hla.2; change Z 1 (Fin.last 1) (Fin.last 1) = _ at h1; rw [h1]
    simp [X, y, x, P_k, P_q, Matrix.mulVec, dotProduct]
  refine ⟨h_last, fun B₁ hB₁ ↦ ?_⟩
  rw [h_demo] at hB₁
  have hb : B₁ 0 0 = 1 := by simp [X, y, dotProduct] at hB₁; linarith
  have h_paper :
      -(x ⬝ᵥ ((1 - α) • (0 : Fin 1 → ℝ) -
        (P_q 0 * (P_k 0)ᵀ) *ᵥ (Xᵀ *ᵥ ((fun j ↦ X j ⬝ᵥ B₁ j) - y)))) = 0 := by
    simp [X, y, x, P_k, P_q, α, Matrix.mulVec, dotProduct, hb]
  refine ⟨h_paper, ?_⟩
  rw [h_last, h_paper]; norm_num

end

end Papers.arxiv_2504_04308
