module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.DepolarizingPosterior
public import Papers.arxiv_2506_15636.PermutationMatrix

/-!
# Finite-Field Joint Belief Propagation Decoding and Error-Floor Diagnostics

Formalizes the finite-field Joint Belief Propagation message-passing equations, hard-decision
estimates, syndrome stopping criterion, concrete $J = 2, L = 6, P = 8$ factor-graph example
(Section VI.D), and the error-floor diagnostic sets $K_{\mathrm{err}}^{(\ell)}$,
$I_{\mathrm{err}}^{(\ell)}$, $K_d^{(\ell)}$, $I_d^{(\ell)}$ (Section VI.E) of Kenta Kasai,
*Quantum Error Correction Exploiting Degeneracy to Approach the Hashing Bound* (`arXiv:2506.15636`).

## Main declarations

- `jointBPExampleF`, `jointBPExampleG`, `jointBPExamplePermX`, `jointBPExamplePermZ`,
  `jointBPExample_factorGraph_params`
- `normalizeProbVec`, `JointBPState`, `JointBPState.uniformInit`, `JointBPState.IsProbState`,
  `rawKappaX`, `kappaX`, `rawKappaZ`, `kappaZ`, `rawMuX`, `muX`, `rawMuZ`, `muZ`,
  `jointBPBeliefX`, `jointBPBeliefZ`, `rawNuNextX`, `nuNextX`, `rawNuNextZ`, `nuNextZ`,
  `rawLambdaNextX`, `lambdaNextX`, `rawLambdaNextZ`, `lambdaNextZ`, `jointBPStep`,
  `jointBPRound`, `jointBPRound_all_messages_probDist`,
  `jointBPRound_depolarizingFieldPairPrior_probDist`
- `argmaxFinType`, `argmaxFinType_spec`, `jointBPXiHat`, `jointBPZetaHat`, `IsJointBPConverged`,
  `IsJointBPConverged.binary_css_syndromes`, `IsJointBPConverged.binary_add_mem_checkedBy`
- `errorVarSet`, `recentChangedVarSet`, `unsatCheckSet`, `rowSupport_inter_errorVarSet_nonempty`,
  `recentUnsatCheckSet`, `isJointBPConverged_iff_unsatCheckSet_eq_empty`,
  `mulVec_sub_mulVec_eq_sum_rowSupport_inter_errorVarSet`

## Source correspondence

- `main.tex` Section VI.D (`\label{sec:143825_6Jun25}`,
  `\eqref{013318_27May25}`–`\eqref{parity_check_Z}`,
  `factor_graph.tex`, `main.tex:1909–2054`) and Section VI.E (`\label{150214_6Jun25}`,
  `\eqref{022343_27May25}`, `\eqref{022915_27May25}`, `main.tex:2056–2085`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix

/-! ### 1. Factor-Graph Example ($J = 2, L = 6, P = 8$, `16` Check Nodes, `48` Variable Nodes) -/

section FactorGraphExample
/-- Left-half affine permutation triple $\underline{f} = (5X + 7, 5X + 3, X + 6)$ over `ZMod 8`. -/
def jointBPExampleF (k : ZMod 3) : Equiv.Perm (ZMod 8) :=
  match k.val with
  | 0 => affinePerm ⟨5, 5, by decide, by decide⟩ 7
  | 1 => affinePerm ⟨5, 5, by decide, by decide⟩ 3
  | _ => affinePerm 1 6
/-- Right-half affine permutation triple $\underline{g} = (5X + 7, 5X + 5, 5X + 7)$ on `ZMod 8`. -/
def jointBPExampleG (k : ZMod 3) : Equiv.Perm (ZMod 8) :=
  if k.val = 1 then affinePerm ⟨5, 5, by decide, by decide⟩ 5
  else affinePerm ⟨5, 5, by decide, by decide⟩ 7

private lemma commute_jointBPExampleF_jointBPExampleG (a b : ZMod 3) :
    Commute (jointBPExampleF a) (jointBPExampleG b) := by
  rw [Commute, SemiconjBy]; fin_cases a <;> fin_cases b <;>
    (dsimp only [jointBPExampleF, jointBPExampleG, ZMod.val_zero, ZMod.val_one]
     first
     | rfl
     | (change affinePerm _ _ * affinePerm _ _ = affinePerm _ _ * affinePerm _ _
        rw [affinePerm_mul, affinePerm_mul]
        exact congrArg₂ affinePerm (by decide) (by decide)))

/-- $2 \times 6$ affine permutation array over `ZMod 8` for the $16 \times 48$ $X$-side graph. -/
def jointBPExamplePermX (i : Fin 2) : (ZMod 3 ⊕ ZMod 3) → Equiv.Perm (ZMod 8)
  | Sum.inl l => jointBPExampleF (l - (i.val : ZMod 3))
  | Sum.inr l => jointBPExampleG (l - (i.val : ZMod 3))
@[simp, grind =] lemma jointBPExamplePermX_inl (i : Fin 2) (l : ZMod 3) :
    jointBPExamplePermX i (Sum.inl l) = jointBPExampleF (l - (i.val : ZMod 3)) := by rfl
@[simp, grind =] lemma jointBPExamplePermX_inr (i : Fin 2) (l : ZMod 3) :
    jointBPExamplePermX i (Sum.inr l) = jointBPExampleG (l - (i.val : ZMod 3)) := by rfl
/-- $2 \times 6$ affine permutation array over `ZMod 8` for the $16 \times 48$ $Z$-side graph. -/
def jointBPExamplePermZ (i : Fin 2) : (ZMod 3 ⊕ ZMod 3) → Equiv.Perm (ZMod 8)
  | Sum.inl l => (jointBPExampleG ((i.val : ZMod 3) - l))⁻¹
  | Sum.inr l => (jointBPExampleF ((i.val : ZMod 3) - l))⁻¹
@[simp, grind =] lemma jointBPExamplePermZ_inl (i : Fin 2) (l : ZMod 3) :
    jointBPExamplePermZ i (Sum.inl l) = (jointBPExampleG ((i.val : ZMod 3) - l))⁻¹ := by rfl
@[simp, grind =] lemma jointBPExamplePermZ_inr (i : Fin 2) (l : ZMod 3) :
    jointBPExamplePermZ i (Sum.inr l) = (jointBPExampleF ((i.val : ZMod 3) - l))⁻¹ := by rfl

/-- Concrete instantiation of the $J = 2, L = 6, P = 8$ factor-graph example (`16` check nodes,
`48` variable nodes per side, orthogonal base matrices, check degree `6`, variable degree `2`). -/
theorem jointBPExample_factorGraph_params {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    (H_Γ H_Δ : Matrix (Fin 2 × ZMod 8) ((ZMod 3 ⊕ ZMod 3) × ZMod 8) Fq)
    (hΓ : ∀ p q, H_Γ p q ≠ 0 ↔ expandPermArray jointBPExamplePermX p q ≠ 0)
    (hΔ : ∀ p q, H_Δ p q ≠ 0 ↔ expandPermArray jointBPExamplePermZ p q ≠ 0) :
    Fintype.card (Fin 2 × ZMod 8) = 16 ∧ Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod 8) = 48 ∧
      expandPermArray jointBPExamplePermX * (expandPermArray jointBPExamplePermZ)ᵀ = 0 ∧
      (∀ p, (rowSupport H_Γ p).card = 6 ∧ (rowSupport H_Δ p).card = 6) ∧
      (∀ q, (colSupport H_Γ q).card = 2 ∧ (colSupport H_Δ q).card = 2) := by
  have horth : expandPermArray jointBPExamplePermX *
      (expandPermArray jointBPExamplePermZ)ᵀ = 0 := by
    rw [expandPermArray_mul_transpose_eq_zero_iff]; intro j₁ j₂; rw [Fintype.sum_sum_type]
    let e : ZMod 3 ≃ ZMod 3 := ⟨fun l ↦ ((j₁.val : ZMod 3) + (j₂.val : ZMod 3)) - l,
      fun l ↦ ((j₁.val : ZMod 3) + (j₂.val : ZMod 3)) - l, fun _ ↦ by ring, fun _ ↦ by ring⟩
    have hswap : (∑ l : ZMod 3, Matrix.permMatrixHom (R := ZMod 2)
          (jointBPExamplePermX j₁ (Sum.inr l) * (jointBPExamplePermZ j₂ (Sum.inr l))⁻¹)) =
        ∑ l : ZMod 3, Matrix.permMatrixHom (R := ZMod 2)
          (jointBPExamplePermX j₁ (Sum.inl l) * (jointBPExamplePermZ j₂ (Sum.inl l))⁻¹) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (Matrix.permMatrixHom (R := ZMod 2)) ?_
      change jointBPExampleG (((j₁.val : ZMod 3) + (j₂.val : ZMod 3) - l) - (j₁.val : ZMod 3)) *
          ((jointBPExampleF ((j₂.val : ZMod 3) - ((j₁.val : ZMod 3) + (j₂.val : ZMod 3) - l)))⁻¹)⁻¹
        = jointBPExampleF (l - (j₁.val : ZMod 3)) * ((jointBPExampleG ((j₂.val : ZMod 3) - l))⁻¹)⁻¹
      rw [inv_inv, inv_inv, show (j₁.val : ZMod 3) + (j₂.val : ZMod 3) - l - (j₁.val : ZMod 3) =
        (j₂.val : ZMod 3) - l by ring, show (j₂.val : ZMod 3) - ((j₁.val : ZMod 3) +
        (j₂.val : ZMod 3) - l) = l - (j₁.val : ZMod 3) by ring]
      exact (commute_jointBPExampleF_jointBPExampleG _ _).symm.eq
    rw [hswap]; ext r₁ r₂; rw [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  refine ⟨by decide, by decide, horth, fun p ↦ ?_, fun q ↦ ?_⟩
  · rw [card_rowSupport_of_iff_expandPermArray jointBPExamplePermX H_Γ hΓ p,
      card_rowSupport_of_iff_expandPermArray jointBPExamplePermZ H_Δ hΔ p]; decide
  · rw [card_colSupport_of_iff_expandPermArray jointBPExamplePermX H_Γ hΓ q,
      card_colSupport_of_iff_expandPermArray jointBPExamplePermZ H_Δ hΔ q]; decide
end FactorGraphExample

/-! ### 2. Safe Probability Normalization and 8-Message Joint BP Updates -/

section NormalizeProbVec
variable {α : Type*} [Fintype α]
/-- Safe probability-vector normalization mapping $w : \alpha \to \mathbb{R}$ to $w / \sum_b w(b)$
when $\sum_b w(b) \ne 0$, and to the uniform distribution $1 / |\alpha|$ when $\sum_b w(b) = 0$. -/
noncomputable def normalizeProbVec (w : α → ℝ) : α → ℝ :=
  let Z := ∑ a : α, w a
  if Z = 0 then fun _ ↦ (1 : ℝ) / (Fintype.card α : ℝ) else fun a ↦ w a / Z
lemma normalizeProbVec_def (w : α → ℝ) : normalizeProbVec w =
    let Z := ∑ a : α, w a
    if Z = 0 then fun _ ↦ (1 : ℝ) / (Fintype.card α : ℝ) else fun a ↦ w a / Z := by rfl
/-- When $\sum_b w(b) = 0$, `normalizeProbVec w` falls back to the uniform value $1 / |\alpha|$. -/
theorem normalizeProbVec_of_sum_eq_zero {w : α → ℝ} (hZ : ∑ b : α, w b = 0) (a : α) :
    normalizeProbVec w a = (1 : ℝ) / (Fintype.card α : ℝ) := by simp [normalizeProbVec_def, hZ]
/-- When $\sum_b w(b) \ne 0$, `normalizeProbVec w a = w a / ∑ b, w b`. -/
theorem normalizeProbVec_of_sum_ne_zero {w : α → ℝ} (hZ : ∑ b : α, w b ≠ 0) (a : α) :
    normalizeProbVec w a = w a / ∑ b : α, w b := by simp [normalizeProbVec_def, hZ]
/-- When $0 < \sum_b w(b)$, `normalizeProbVec w a = w a / ∑ b, w b`. -/
theorem normalizeProbVec_of_sum_pos {w : α → ℝ} (hZ : 0 < ∑ b : α, w b) (a : α) :
    normalizeProbVec w a = w a / ∑ b : α, w b := normalizeProbVec_of_sum_ne_zero hZ.ne' a
/-- Nonnegativity of `normalizeProbVec w` for any componentwise nonnegative weight vector `w`. -/
theorem normalizeProbVec_nonneg {w : α → ℝ} (hw : ∀ a : α, 0 ≤ w a) (a : α) :
    0 ≤ normalizeProbVec w a := by
  rw [normalizeProbVec_def]; dsimp only; split_ifs with hZ
  · positivity
  · exact div_nonneg (hw a) (Finset.sum_nonneg fun b _ ↦ hw b)
/-- Over any nonempty finite type $\alpha$, `normalizeProbVec w` sums to $1$. -/
@[simp] theorem sum_normalizeProbVec [Nonempty α] (w : α → ℝ) :
    ∑ a : α, normalizeProbVec w a = 1 := by
  rw [normalizeProbVec_def]; dsimp only; split_ifs with hZ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  · rw [← Finset.sum_div, div_self hZ]
/-- Componentwise nonnegativity and unit-sum normalization of `normalizeProbVec w`. -/
theorem normalizeProbVec_nonneg_and_sum_eq_one [Nonempty α] {w : α → ℝ} (hw : ∀ a : α, 0 ≤ w a) :
    (∀ a : α, 0 ≤ normalizeProbVec w a) ∧ ∑ a : α, normalizeProbVec w a = 1 :=
  ⟨normalizeProbVec_nonneg hw, sum_normalizeProbVec w⟩
end NormalizeProbVec

/-- Persistent round-$\ell$ state of the finite-field Joint BP decoder. -/
@[ext] structure JointBPState (M N Fq : Type*) where
  /-- Variable-to-channel $X$-message $\lambda_j^{(\ell),X}(\xi_j)$. -/
  lambdaX : N → Fq → ℝ
  /-- Variable-to-channel $Z$-message $\lambda_j^{(\ell),Z}(\zeta_j)$. -/
  lambdaZ : N → Fq → ℝ
  /-- Check-to-variable $X$-message $\nu_{ij}^{(\ell),X}(\xi_j)$. -/
  nuX : M → N → Fq → ℝ
  /-- Check-to-variable $Z$-message $\nu_{ij}^{(\ell),Z}(\zeta_j)$. -/
  nuZ : M → N → Fq → ℝ

namespace JointBPState
/-- Uniform round-$0$ initialization setting all messages to $1 / |\mathbb{F}_q|$. -/
noncomputable def uniformInit (M N Fq : Type*) [Fintype Fq] : JointBPState M N Fq :=
  ⟨fun _ _ ↦ (1 : ℝ) / (Fintype.card Fq : ℝ), fun _ _ ↦ (1 : ℝ) / (Fintype.card Fq : ℝ),
    fun _ _ _ ↦ (1 : ℝ) / (Fintype.card Fq : ℝ), fun _ _ _ ↦ (1 : ℝ) / (Fintype.card Fq : ℝ)⟩
@[simp, grind =] lemma uniformInit_lambdaX (M N Fq : Type*) [Fintype Fq] (j : N) (ξ_j : Fq) :
    (uniformInit M N Fq).lambdaX j ξ_j = (1 : ℝ) / (Fintype.card Fq : ℝ) := by rfl
@[simp, grind =] lemma uniformInit_lambdaZ (M N Fq : Type*) [Fintype Fq] (j : N) (ζ_j : Fq) :
    (uniformInit M N Fq).lambdaZ j ζ_j = (1 : ℝ) / (Fintype.card Fq : ℝ) := by rfl
@[simp, grind =] lemma uniformInit_nuX (M N Fq : Type*) [Fintype Fq] (i : M) (j : N) (ξ_j : Fq) :
    (uniformInit M N Fq).nuX i j ξ_j = (1 : ℝ) / (Fintype.card Fq : ℝ) := by rfl
@[simp, grind =] lemma uniformInit_nuZ (M N Fq : Type*) [Fintype Fq] (i : M) (j : N) (ζ_j : Fq) :
    (uniformInit M N Fq).nuZ i j ζ_j = (1 : ℝ) / (Fintype.card Fq : ℝ) := by rfl
/-- Predicate asserting that all four message families in `state` are probability distributions. -/
def IsProbState {M N Fq : Type*} [Fintype Fq] (state : JointBPState M N Fq) : Prop :=
  (∀ j ξ_j, 0 ≤ state.lambdaX j ξ_j) ∧ (∀ j, ∑ ξ_j : Fq, state.lambdaX j ξ_j = 1) ∧
  (∀ j ζ_j, 0 ≤ state.lambdaZ j ζ_j) ∧ (∀ j, ∑ ζ_j : Fq, state.lambdaZ j ζ_j = 1) ∧
  (∀ i j ξ_j, 0 ≤ state.nuX i j ξ_j) ∧ (∀ i j, ∑ ξ_j : Fq, state.nuX i j ξ_j = 1) ∧
  (∀ i j ζ_j, 0 ≤ state.nuZ i j ζ_j) ∧ (∀ i j, ∑ ζ_j : Fq, state.nuZ i j ζ_j = 1)
lemma isProbState_def {M N Fq : Type*} [Fintype Fq] (state : JointBPState M N Fq) :
    state.IsProbState ↔
      (∀ j ξ_j, 0 ≤ state.lambdaX j ξ_j) ∧ (∀ j, ∑ ξ_j : Fq, state.lambdaX j ξ_j = 1) ∧
      (∀ j ζ_j, 0 ≤ state.lambdaZ j ζ_j) ∧ (∀ j, ∑ ζ_j : Fq, state.lambdaZ j ζ_j = 1) ∧
      (∀ i j ξ_j, 0 ≤ state.nuX i j ξ_j) ∧ (∀ i j, ∑ ξ_j : Fq, state.nuX i j ξ_j = 1) ∧
      (∀ i j ζ_j, 0 ≤ state.nuZ i j ζ_j) ∧ (∀ i j, ∑ ζ_j : Fq, state.nuZ i j ζ_j = 1) := by rfl
/-- Over `[Nonempty Fq]`, `JointBPState.uniformInit M N Fq` is a valid probability state. -/
theorem isProbState_uniformInit (M N Fq : Type*) [Fintype Fq] [Nonempty Fq] :
    (uniformInit M N Fq).IsProbState := by
  rw [isProbState_def]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card Fq : ℝ) := by positivity
  have hsum : ∑ _ : Fq, (1 : ℝ) / (Fintype.card Fq : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card Fq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  exact ⟨fun _ _ ↦ hnn, fun _ ↦ hsum, fun _ _ ↦ hnn, fun _ ↦ hsum,
    fun _ _ _ ↦ hnn, fun _ _ ↦ hsum, fun _ _ _ ↦ hnn, fun _ _ ↦ hsum⟩
end JointBPState

section JointBPMessages
variable {M N Fq : Type*}

section KappaMessages
variable [Fintype Fq] (prior : Fq → Fq → ℝ) (state : JointBPState M N Fq) (j : N)
/-- Unnormalized channel-to-variable $X$-message $\tilde{\kappa}_j^{(\ell),X}(\xi_j)$. -/
noncomputable def rawKappaX (ξ_j : Fq) : ℝ := ∑ ζ_j : Fq, prior ξ_j ζ_j * state.lambdaZ j ζ_j
lemma rawKappaX_def (ξ_j : Fq) :
    rawKappaX prior state j ξ_j = ∑ ζ_j : Fq, prior ξ_j ζ_j * state.lambdaZ j ζ_j := by rfl
/-- Normalized channel-to-variable $X$-message $\kappa_j^{(\ell),X}(\xi_j)$. -/
noncomputable def kappaX : Fq → ℝ := normalizeProbVec (rawKappaX prior state j)
lemma kappaX_def : kappaX prior state j = normalizeProbVec (rawKappaX prior state j) := by rfl
/-- Unnormalized channel-to-variable $Z$-message $\tilde{\kappa}_j^{(\ell),Z}(\zeta_j)$. -/
noncomputable def rawKappaZ (ζ_j : Fq) : ℝ := ∑ ξ_j : Fq, prior ξ_j ζ_j * state.lambdaX j ξ_j
lemma rawKappaZ_def (ζ_j : Fq) :
    rawKappaZ prior state j ζ_j = ∑ ξ_j : Fq, prior ξ_j ζ_j * state.lambdaX j ξ_j := by rfl
/-- Normalized channel-to-variable $Z$-message $\kappa_j^{(\ell),Z}(\zeta_j)$. -/
noncomputable def kappaZ : Fq → ℝ := normalizeProbVec (rawKappaZ prior state j)
lemma kappaZ_def : kappaZ prior state j = normalizeProbVec (rawKappaZ prior state j) := by rfl
end KappaMessages

section MuMessages
variable [Fintype M] [DecidableEq M] [Fintype Fq] [Zero Fq] [DecidableEq Fq] (prior : Fq → Fq → ℝ)
/-- Unnormalized variable-to-check $X$-message $\tilde{\mu}_{ji}^{(\ell),X}(\xi_j)$. -/
noncomputable def rawMuX (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq)
    (j : N) (i : M) (ξ_j : Fq) : ℝ :=
  kappaX prior state j ξ_j * ∏ i' ∈ colSupport H_Δ j \ {i}, state.nuX i' j ξ_j
lemma rawMuX_def (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) (ξ_j : Fq) :
    rawMuX prior H_Δ state j i ξ_j =
      kappaX prior state j ξ_j * ∏ i' ∈ colSupport H_Δ j \ {i}, state.nuX i' j ξ_j := by rfl
/-- Normalized variable-to-check $X$-message $\mu_{ji}^{(\ell),X}(\xi_j)$. -/
noncomputable def muX (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) :
    Fq → ℝ := normalizeProbVec (rawMuX prior H_Δ state j i)
lemma muX_def (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) :
    muX prior H_Δ state j i = normalizeProbVec (rawMuX prior H_Δ state j i) := by rfl
/-- Unnormalized variable-to-check $Z$-message $\tilde{\mu}_{ji}^{(\ell),Z}(\zeta_j)$. -/
noncomputable def rawMuZ (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq)
    (j : N) (i : M) (ζ_j : Fq) : ℝ :=
  kappaZ prior state j ζ_j * ∏ i' ∈ colSupport H_Γ j \ {i}, state.nuZ i' j ζ_j
lemma rawMuZ_def (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) (ζ_j : Fq) :
    rawMuZ prior H_Γ state j i ζ_j =
      kappaZ prior state j ζ_j * ∏ i' ∈ colSupport H_Γ j \ {i}, state.nuZ i' j ζ_j := by rfl
/-- Normalized variable-to-check $Z$-message $\mu_{ji}^{(\ell),Z}(\zeta_j)$. -/
noncomputable def muZ (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) :
    Fq → ℝ := normalizeProbVec (rawMuZ prior H_Γ state j i)
lemma muZ_def (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (i : M) :
    muZ prior H_Γ state j i = normalizeProbVec (rawMuZ prior H_Γ state j i) := by rfl

private lemma kappa_mu_nonneg_of_state_nonneg {prior : Fq → Fq → ℝ}
    (hprior : ∀ a b : Fq, 0 ≤ prior a b) {state : JointBPState M N Fq}
    (hLX : ∀ j ξ_j, 0 ≤ state.lambdaX j ξ_j) (hLZ : ∀ j ζ_j, 0 ≤ state.lambdaZ j ζ_j)
    (hNX : ∀ i j ξ_j, 0 ≤ state.nuX i j ξ_j) (hNZ : ∀ i j ζ_j, 0 ≤ state.nuZ i j ζ_j)
    (H_Γ H_Δ : Matrix M N Fq) :
    (∀ j ξ_j, 0 ≤ kappaX prior state j ξ_j) ∧ (∀ j ζ_j, 0 ≤ kappaZ prior state j ζ_j) ∧
      (∀ j i ξ_j, 0 ≤ muX prior H_Δ state j i ξ_j) ∧
      (∀ j i ζ_j, 0 ≤ muZ prior H_Γ state j i ζ_j) := by
  have hkX : ∀ j ξ_j, 0 ≤ kappaX prior state j ξ_j := fun j ↦ normalizeProbVec_nonneg fun ξ_j ↦
    Finset.sum_nonneg fun ζ_j _ ↦ mul_nonneg (hprior ξ_j ζ_j) (hLZ j ζ_j)
  have hkZ : ∀ j ζ_j, 0 ≤ kappaZ prior state j ζ_j := fun j ↦ normalizeProbVec_nonneg fun ζ_j ↦
    Finset.sum_nonneg fun ξ_j _ ↦ mul_nonneg (hprior ξ_j ζ_j) (hLX j ξ_j)
  exact ⟨hkX, hkZ, fun j i ↦ normalizeProbVec_nonneg fun ξ_j ↦
    mul_nonneg (hkX j ξ_j) (Finset.prod_nonneg fun i' _ ↦ hNX i' j ξ_j),
    fun j i ↦ normalizeProbVec_nonneg fun ζ_j ↦
      mul_nonneg (hkZ j ζ_j) (Finset.prod_nonneg fun i' _ ↦ hNZ i' j ζ_j)⟩
end MuMessages

section BeliefMessages
variable [Fintype M] [Fintype Fq] [Zero Fq] [DecidableEq Fq] (prior : Fq → Fq → ℝ)
/-- Unnormalized marginal $X$-belief $\kappa_j^{(\ell),X}(\xi_j) \prod_{i \in \partial_Z(j)}
\nu_{ij}^{(\ell),X}(\xi_j)$. -/
noncomputable def jointBPBeliefX (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq)
    (j : N) (ξ_j : Fq) : ℝ :=
  kappaX prior state j ξ_j * ∏ i ∈ colSupport H_Δ j, state.nuX i j ξ_j
lemma jointBPBeliefX_def (H_Δ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (ξ_j : Fq) :
    jointBPBeliefX prior H_Δ state j ξ_j =
      kappaX prior state j ξ_j * ∏ i ∈ colSupport H_Δ j, state.nuX i j ξ_j := by rfl
/-- Unnormalized marginal $Z$-belief $\kappa_j^{(\ell),Z}(\zeta_j) \prod_{i \in \partial_X(j)}
\nu_{ij}^{(\ell),Z}(\zeta_j)$. -/
noncomputable def jointBPBeliefZ (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq)
    (j : N) (ζ_j : Fq) : ℝ :=
  kappaZ prior state j ζ_j * ∏ i ∈ colSupport H_Γ j, state.nuZ i j ζ_j
lemma jointBPBeliefZ_def (H_Γ : Matrix M N Fq) (state : JointBPState M N Fq) (j : N) (ζ_j : Fq) :
    jointBPBeliefZ prior H_Γ state j ζ_j =
      kappaZ prior state j ζ_j * ∏ i ∈ colSupport H_Γ j, state.nuZ i j ζ_j := by rfl
end BeliefMessages

section RowCheckSum
variable [Fintype N] [DecidableEq N] [Semiring Fq] [DecidableEq Fq]
/-- When $j \in \partial_Z(i)$, the check sum inside `rawNuNextX` equals
$\delta_{ij} \xi_j + \sum_{j' \in \partial_Z(i) \setminus \{j\}} \delta_{ij'} \xi_{j'}$. -/
theorem checkSum_rowSupport_of_mem (H_Δ : Matrix M N Fq) {i : M} {j : N}
    (hj : j ∈ rowSupport H_Δ i) (ξ_j : Fq) (f : ↥(rowSupport H_Δ i \ {j}) → Fq) :
    (if j ∈ rowSupport H_Δ i then H_Δ i j * ξ_j else 0) +
        ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * f j' =
      H_Δ i j * ξ_j + ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * f j' := by rw [ite_eq_left hj]
/-- Decomposition of $\sum_{k \in \partial_Z(i)} \delta_{ik} \xi_k$ into $j \in \partial_Z(i)$ and
$\partial_Z(i) \setminus \{j\}$. -/
theorem sum_rowSupport_eq_add_sum_sdiff_singleton (H_Δ : Matrix M N Fq) {i : M} {j : N}
    (hj : j ∈ rowSupport H_Δ i) (ξ : N → Fq) :
    ∑ k ∈ rowSupport H_Δ i, H_Δ i k * ξ k =
      H_Δ i j * ξ j + ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * ξ j'.1 := by
  rw [← Finset.add_sum_erase _ _ hj, Finset.erase_eq]
  exact congrArg (H_Δ i j * ξ j + ·)
    (Finset.sum_coe_sort (rowSupport H_Δ i \ {j}) (fun k ↦ H_Δ i k * ξ k)).symm
end RowCheckSum

section SemiringMessages
variable [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Semiring Fq] [Fintype Fq] [DecidableEq Fq]

section PriorSemiringMessages
variable (prior : Fq → Fq → ℝ)
/-- Unnormalized check-to-variable $X$-message $\tilde{\nu}_{ij}^{(\ell+1),X}(\xi_j)$. -/
noncomputable def rawNuNextX (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (state : JointBPState M N Fq) (i : M) (j : N) (ξ_j : Fq) : ℝ :=
  ∑ f : (↥(rowSupport H_Δ i \ {j}) → Fq),
    (if (if j ∈ rowSupport H_Δ i then H_Δ i j * ξ_j else 0) +
        ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * f j' = σ i then (1 : ℝ) else 0) *
      ∏ j' : ↥(rowSupport H_Δ i \ {j}), muX prior H_Δ state j'.1 i (f j')
lemma rawNuNextX_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) (ξ_j : Fq) : rawNuNextX prior H_Δ σ state i j ξ_j =
      ∑ f : (↥(rowSupport H_Δ i \ {j}) → Fq),
        (if (if j ∈ rowSupport H_Δ i then H_Δ i j * ξ_j else 0) +
            ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * f j' = σ i then (1 : ℝ) else 0) *
          ∏ j' : ↥(rowSupport H_Δ i \ {j}), muX prior H_Δ state j'.1 i (f j') := by rfl
/-- Simplification of `rawNuNextX` when $j \in \partial_Z(i)$. -/
theorem rawNuNextX_of_mem_rowSupport (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (state : JointBPState M N Fq) {i : M} {j : N} (hj : j ∈ rowSupport H_Δ i) (ξ_j : Fq) :
    rawNuNextX prior H_Δ σ state i j ξ_j = ∑ f : (↥(rowSupport H_Δ i \ {j}) → Fq),
      (if H_Δ i j * ξ_j + ∑ j' : ↥(rowSupport H_Δ i \ {j}), H_Δ i j'.1 * f j' = σ i
        then (1 : ℝ) else 0) *
        ∏ j' : ↥(rowSupport H_Δ i \ {j}), muX prior H_Δ state j'.1 i (f j') := by
  rw [rawNuNextX_def]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [checkSum_rowSupport_of_mem H_Δ hj ξ_j f]
/-- Normalized check-to-variable $X$-message $\nu_{ij}^{(\ell+1),X}(\xi_j)$. -/
noncomputable def nuNextX (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) : Fq → ℝ := normalizeProbVec (rawNuNextX prior H_Δ σ state i j)
lemma nuNextX_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) : nuNextX prior H_Δ σ state i j =
      normalizeProbVec (rawNuNextX prior H_Δ σ state i j) := by rfl
/-- Unnormalized check-to-variable $Z$-message $\tilde{\nu}_{ij}^{(\ell+1),Z}(\zeta_j)$. -/
noncomputable def rawNuNextZ (H_Γ : Matrix M N Fq) (τ : M → Fq)
    (state : JointBPState M N Fq) (i : M) (j : N) (ζ_j : Fq) : ℝ :=
  ∑ f : (↥(rowSupport H_Γ i \ {j}) → Fq),
    (if (if j ∈ rowSupport H_Γ i then H_Γ i j * ζ_j else 0) +
        ∑ j' : ↥(rowSupport H_Γ i \ {j}), H_Γ i j'.1 * f j' = τ i then (1 : ℝ) else 0) *
      ∏ j' : ↥(rowSupport H_Γ i \ {j}), muZ prior H_Γ state j'.1 i (f j')
lemma rawNuNextZ_def (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) (ζ_j : Fq) : rawNuNextZ prior H_Γ τ state i j ζ_j =
      ∑ f : (↥(rowSupport H_Γ i \ {j}) → Fq),
        (if (if j ∈ rowSupport H_Γ i then H_Γ i j * ζ_j else 0) +
            ∑ j' : ↥(rowSupport H_Γ i \ {j}), H_Γ i j'.1 * f j' = τ i then (1 : ℝ) else 0) *
          ∏ j' : ↥(rowSupport H_Γ i \ {j}), muZ prior H_Γ state j'.1 i (f j') := by rfl
/-- Simplification of `rawNuNextZ` when $j \in \partial_X(i)$. -/
theorem rawNuNextZ_of_mem_rowSupport (H_Γ : Matrix M N Fq) (τ : M → Fq)
    (state : JointBPState M N Fq) {i : M} {j : N} (hj : j ∈ rowSupport H_Γ i) (ζ_j : Fq) :
    rawNuNextZ prior H_Γ τ state i j ζ_j = ∑ f : (↥(rowSupport H_Γ i \ {j}) → Fq),
      (if H_Γ i j * ζ_j + ∑ j' : ↥(rowSupport H_Γ i \ {j}), H_Γ i j'.1 * f j' = τ i
        then (1 : ℝ) else 0) *
        ∏ j' : ↥(rowSupport H_Γ i \ {j}), muZ prior H_Γ state j'.1 i (f j') := by
  rw [rawNuNextZ_def]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [checkSum_rowSupport_of_mem H_Γ hj ζ_j f]
/-- Normalized check-to-variable $Z$-message $\nu_{ij}^{(\ell+1),Z}(\zeta_j)$. -/
noncomputable def nuNextZ (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) : Fq → ℝ := normalizeProbVec (rawNuNextZ prior H_Γ τ state i j)
lemma nuNextZ_def (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq)
    (i : M) (j : N) : nuNextZ prior H_Γ τ state i j =
      normalizeProbVec (rawNuNextZ prior H_Γ τ state i j) := by rfl
/-- Unnormalized variable-to-channel $X$-message $\tilde{\lambda}_j^{(\ell+1),X}(\xi_j)$. -/
noncomputable def rawLambdaNextX (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (state : JointBPState M N Fq) (j : N) (ξ_j : Fq) : ℝ :=
  ∏ i ∈ colSupport H_Δ j, nuNextX prior H_Δ σ state i j ξ_j
lemma rawLambdaNextX_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq)
    (j : N) (ξ_j : Fq) : rawLambdaNextX prior H_Δ σ state j ξ_j =
      ∏ i ∈ colSupport H_Δ j, nuNextX prior H_Δ σ state i j ξ_j := by rfl
/-- Normalized variable-to-channel $X$-message $\lambda_j^{(\ell+1),X}(\xi_j)$. -/
noncomputable def lambdaNextX (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq)
    (j : N) : Fq → ℝ := normalizeProbVec (rawLambdaNextX prior H_Δ σ state j)
lemma lambdaNextX_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (state : JointBPState M N Fq) (j : N) :
    lambdaNextX prior H_Δ σ state j =
      normalizeProbVec (rawLambdaNextX prior H_Δ σ state j) := by rfl
/-- Unnormalized variable-to-channel $Z$-message $\tilde{\lambda}_j^{(\ell+1),Z}(\zeta_j)$. -/
noncomputable def rawLambdaNextZ (H_Γ : Matrix M N Fq) (τ : M → Fq)
    (state : JointBPState M N Fq) (j : N) (ζ_j : Fq) : ℝ :=
  ∏ i ∈ colSupport H_Γ j, nuNextZ prior H_Γ τ state i j ζ_j
lemma rawLambdaNextZ_def (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq)
    (j : N) (ζ_j : Fq) : rawLambdaNextZ prior H_Γ τ state j ζ_j =
      ∏ i ∈ colSupport H_Γ j, nuNextZ prior H_Γ τ state i j ζ_j := by rfl
/-- Normalized variable-to-channel $Z$-message $\lambda_j^{(\ell+1),Z}(\zeta_j)$. -/
noncomputable def lambdaNextZ (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq)
    (j : N) : Fq → ℝ := normalizeProbVec (rawLambdaNextZ prior H_Γ τ state j)
lemma lambdaNextZ_def (H_Γ : Matrix M N Fq) (τ : M → Fq) (state : JointBPState M N Fq) (j : N) :
    lambdaNextZ prior H_Γ τ state j =
      normalizeProbVec (rawLambdaNextZ prior H_Γ τ state j) := by rfl
end PriorSemiringMessages
/-- Single Joint BP state-update step $(\lambda^{(\ell)}, \nu^{(\ell)}) \mapsto
(\lambda^{(\ell+1)}, \nu^{(\ell+1)})$. -/
noncomputable def jointBPStep (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ) (σ τ : M → Fq)
    (state : JointBPState M N Fq) : JointBPState M N Fq :=
  ⟨lambdaNextX prior H_Δ σ state, lambdaNextZ prior H_Γ τ state,
    nuNextX prior H_Δ σ state, nuNextZ prior H_Γ τ state⟩
lemma jointBPStep_def (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ) (σ τ : M → Fq)
    (state : JointBPState M N Fq) : jointBPStep H_Γ H_Δ prior σ τ state =
      ⟨lambdaNextX prior H_Δ σ state, lambdaNextZ prior H_Γ τ state,
        nuNextX prior H_Δ σ state, nuNextZ prior H_Γ τ state⟩ := by rfl
@[simp, grind =] lemma jointBPStep_lambdaX (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (st : JointBPState M N Fq) :
    (jointBPStep H_Γ H_Δ prior σ τ st).lambdaX = lambdaNextX prior H_Δ σ st := by rfl
@[simp, grind =] lemma jointBPStep_lambdaZ (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (st : JointBPState M N Fq) :
    (jointBPStep H_Γ H_Δ prior σ τ st).lambdaZ = lambdaNextZ prior H_Γ τ st := by rfl
@[simp, grind =] lemma jointBPStep_nuX (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (st : JointBPState M N Fq) :
    (jointBPStep H_Γ H_Δ prior σ τ st).nuX = nuNextX prior H_Δ σ st := by rfl
@[simp, grind =] lemma jointBPStep_nuZ (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (st : JointBPState M N Fq) :
    (jointBPStep H_Γ H_Δ prior σ τ st).nuZ = nuNextZ prior H_Γ τ st := by rfl
/-- Round-$\ell$ Joint BP state initialized at `JointBPState.uniformInit` and iterated via
`jointBPStep`. -/
noncomputable def jointBPRound (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ) (σ τ : M → Fq) :
    ℕ → JointBPState M N Fq
  | 0 => JointBPState.uniformInit M N Fq
  | ℓ + 1 => jointBPStep H_Γ H_Δ prior σ τ (jointBPRound H_Γ H_Δ prior σ τ ℓ)
@[simp, grind =] lemma jointBPRound_zero (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) : jointBPRound H_Γ H_Δ prior σ τ 0 = JointBPState.uniformInit M N Fq := by rfl
@[simp, grind =] lemma jointBPRound_succ (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (ℓ : ℕ) : jointBPRound H_Γ H_Δ prior σ τ (ℓ + 1) =
      jointBPStep H_Γ H_Δ prior σ τ (jointBPRound H_Γ H_Δ prior σ τ ℓ) := by rfl
/-- Single-step preservation of `JointBPState.IsProbState` under any nonnegative pairwise prior. -/
theorem isProbState_jointBPStep [Nonempty Fq] (H_Γ H_Δ : Matrix M N Fq) {prior : Fq → Fq → ℝ}
    (hprior : ∀ a b : Fq, 0 ≤ prior a b) (σ τ : M → Fq) {state : JointBPState M N Fq}
    (hstate : state.IsProbState) : (jointBPStep H_Γ H_Δ prior σ τ state).IsProbState := by
  rw [JointBPState.isProbState_def] at hstate ⊢
  obtain ⟨hLX, _, hLZ, _, hNX, _, hNZ, _⟩ := hstate
  obtain ⟨_, _, hmX, hmZ⟩ := kappa_mu_nonneg_of_state_nonneg hprior hLX hLZ hNX hNZ H_Γ H_Δ
  have hnuX : ∀ i j ξ_j, 0 ≤ nuNextX prior H_Δ σ state i j ξ_j := fun i j ↦
    normalizeProbVec_nonneg fun _ ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun j' _ ↦ hmX j'.1 i (f j'))
  have hnuZ : ∀ i j ζ_j, 0 ≤ nuNextZ prior H_Γ τ state i j ζ_j := fun i j ↦
    normalizeProbVec_nonneg fun _ ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun j' _ ↦ hmZ j'.1 i (f j'))
  exact ⟨fun j ↦ normalizeProbVec_nonneg fun ξ_j ↦ Finset.prod_nonneg fun i _ ↦ hnuX i j ξ_j,
    fun j ↦ sum_normalizeProbVec _,
    fun j ↦ normalizeProbVec_nonneg fun ζ_j ↦ Finset.prod_nonneg fun i _ ↦ hnuZ i j ζ_j,
    fun j ↦ sum_normalizeProbVec _,
    hnuX, fun i j ↦ sum_normalizeProbVec _, hnuZ, fun i j ↦ sum_normalizeProbVec _⟩
/-- At every iteration $\ell \in \mathbb{N}$, `jointBPRound H_Γ H_Δ prior σ τ ℓ` satisfies
`IsProbState`. -/
theorem isProbState_jointBPRound [Nonempty Fq] (H_Γ H_Δ : Matrix M N Fq) {prior : Fq → Fq → ℝ}
    (hprior : ∀ a b : Fq, 0 ≤ prior a b) (σ τ : M → Fq) (ℓ : ℕ) :
    (jointBPRound H_Γ H_Δ prior σ τ ℓ).IsProbState := by
  induction ℓ with
  | zero => exact JointBPState.isProbState_uniformInit M N Fq
  | succ _ ih => exact isProbState_jointBPStep H_Γ H_Δ hprior σ τ ih
/-- Eight-message probability-distribution invariance: for any nonnegative channel prior `prior`,
at every round $\ell \in \mathbb{N}$, all eight normalized Joint BP messages (`kappaX`, `kappaZ`,
`muX`, `muZ`, `nuX`, `nuZ`, `lambdaX`, `lambdaZ`) are nonnegative and sum over `Fq` to $1$. -/
theorem jointBPRound_all_messages_probDist [Nonempty Fq] (H_Γ H_Δ : Matrix M N Fq)
    {prior : Fq → Fq → ℝ} (hprior : ∀ a b : Fq, 0 ≤ prior a b) (σ τ : M → Fq) (ℓ : ℕ) :
    let st := jointBPRound H_Γ H_Δ prior σ τ ℓ
    ((∀ j ξ_j, 0 ≤ kappaX prior st j ξ_j) ∧ (∀ j, ∑ ξ_j : Fq, kappaX prior st j ξ_j = 1)) ∧
    ((∀ j ζ_j, 0 ≤ kappaZ prior st j ζ_j) ∧ (∀ j, ∑ ζ_j : Fq, kappaZ prior st j ζ_j = 1)) ∧
    ((∀ j i ξ_j, 0 ≤ muX prior H_Δ st j i ξ_j) ∧
      (∀ j i, ∑ ξ_j : Fq, muX prior H_Δ st j i ξ_j = 1)) ∧
    ((∀ j i ζ_j, 0 ≤ muZ prior H_Γ st j i ζ_j) ∧
      (∀ j i, ∑ ζ_j : Fq, muZ prior H_Γ st j i ζ_j = 1)) ∧ st.IsProbState := by
  dsimp only; set st := jointBPRound H_Γ H_Δ prior σ τ ℓ
  have hst : st.IsProbState := isProbState_jointBPRound H_Γ H_Δ hprior σ τ ℓ
  have ⟨hLX, _, hLZ, _, hNX, _, hNZ, _⟩ := (JointBPState.isProbState_def st).mp hst
  obtain ⟨hkX, hkZ, hmX, hmZ⟩ := kappa_mu_nonneg_of_state_nonneg hprior hLX hLZ hNX hNZ H_Γ H_Δ
  exact ⟨⟨hkX, fun j ↦ sum_normalizeProbVec _⟩, ⟨hkZ, fun j ↦ sum_normalizeProbVec _⟩,
    ⟨hmX, fun j i ↦ sum_normalizeProbVec _⟩, ⟨hmZ, fun j i ↦ sum_normalizeProbVec _⟩, hst⟩
end SemiringMessages
/-- Specialization of `jointBPRound_all_messages_probDist` to `depolarizingFieldPairPrior pb p_D`
for $0 \le p_D \le 1$. -/
theorem jointBPRound_depolarizingFieldPairPrior_probDist
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Field Fq] [Algebra (ZMod 2) Fq] [Fintype Fq] [DecidableEq Fq]
    (pb : PowerBasis (ZMod 2) Fq) (H_Γ H_Δ : Matrix M N Fq)
    {p_D : ℝ} (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1) (σ τ : M → Fq) (ℓ : ℕ) :
    let prior := depolarizingFieldPairPrior pb p_D
    let st := jointBPRound H_Γ H_Δ prior σ τ ℓ
    ((∀ j ξ_j, 0 ≤ kappaX prior st j ξ_j) ∧ (∀ j, ∑ ξ_j : Fq, kappaX prior st j ξ_j = 1)) ∧
    ((∀ j ζ_j, 0 ≤ kappaZ prior st j ζ_j) ∧ (∀ j, ∑ ζ_j : Fq, kappaZ prior st j ζ_j = 1)) ∧
    ((∀ j i ξ_j, 0 ≤ muX prior H_Δ st j i ξ_j) ∧
      (∀ j i, ∑ ξ_j : Fq, muX prior H_Δ st j i ξ_j = 1)) ∧
    ((∀ j i ζ_j, 0 ≤ muZ prior H_Γ st j i ζ_j) ∧
      (∀ j i, ∑ ζ_j : Fq, muZ prior H_Γ st j i ζ_j = 1)) ∧ st.IsProbState :=
  jointBPRound_all_messages_probDist H_Γ H_Δ (depolarizingFieldPairPrior_nonneg pb hp0 hp1) σ τ ℓ
end JointBPMessages

/-! ### 3. Hard-Decision Estimates and Syndrome Stopping Criterion -/

section ArgmaxAndHardDecision
/-- Attained maximizer $\arg\max_{a \in \alpha} f(a)$ on a nonempty finite type $\alpha$. -/
noncomputable def argmaxFinType {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : α :=
  Classical.choose (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)
/-- Specification of `argmaxFinType`: $f(a) \le f(\mathrm{argmaxFinType}\,f)$ for all $a$. -/
theorem argmaxFinType_spec {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α) :
    f a ≤ f (argmaxFinType f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2 a
    (Finset.mem_univ a)
/-- Uniqueness of `argmaxFinType f` when $a_0$ strictly dominates all other elements. -/
theorem argmaxFinType_eq_of_gt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {a₀ : α}
    (hgt : ∀ b : α, b ≠ a₀ → f b < f a₀) : argmaxFinType f = a₀ := by
  by_contra hne; exact (hgt (argmaxFinType f) hne).not_ge (argmaxFinType_spec f a₀)

section HardDecisions
variable {M N Fq : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Semiring Fq] [Fintype Fq] [DecidableEq Fq] [Nonempty Fq]
  (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ) (σ τ : M → Fq) (ℓ : ℕ)
/-- Hard-decision $X$-noise estimate $\hat{\xi}_j^{(\ell)}$ at iteration $\ell$. -/
noncomputable def jointBPXiHat (j : N) : Fq :=
  argmaxFinType (jointBPBeliefX prior H_Δ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j)
lemma jointBPXiHat_def (j : N) : jointBPXiHat H_Γ H_Δ prior σ τ ℓ j =
    argmaxFinType (jointBPBeliefX prior H_Δ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j) := by rfl
/-- Hard-decision $Z$-noise estimate $\hat{\zeta}_j^{(\ell)}$ at iteration $\ell$. -/
noncomputable def jointBPZetaHat (j : N) : Fq :=
  argmaxFinType (jointBPBeliefZ prior H_Γ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j)
lemma jointBPZetaHat_def (j : N) : jointBPZetaHat H_Γ H_Δ prior σ τ ℓ j =
    argmaxFinType (jointBPBeliefZ prior H_Γ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j) := by rfl
/-- Optimality of $\hat{\xi}_j^{(\ell)}$ with respect to `jointBPBeliefX`. -/
theorem jointBPBeliefX_le_jointBPXiHat (j : N) (ξ_j : Fq) :
    jointBPBeliefX prior H_Δ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j ξ_j ≤
      jointBPBeliefX prior H_Δ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j
        (jointBPXiHat H_Γ H_Δ prior σ τ ℓ j) := argmaxFinType_spec _ ξ_j
/-- Optimality of $\hat{\zeta}_j^{(\ell)}$ with respect to `jointBPBeliefZ`. -/
theorem jointBPBeliefZ_le_jointBPZetaHat (j : N) (ζ_j : Fq) :
    jointBPBeliefZ prior H_Γ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j ζ_j ≤
      jointBPBeliefZ prior H_Γ (jointBPRound H_Γ H_Δ prior σ τ ℓ) j
        (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ j) := argmaxFinType_spec _ ζ_j
/-- Syndrome stopping predicate $H_\Delta \hat{\underline{\xi}}^{(\ell)} = \underline{\sigma} \land
H_\Gamma \hat{\underline{\zeta}}^{(\ell)} = \underline{\tau}$. -/
def IsJointBPConverged : Prop := H_Δ.mulVec (jointBPXiHat H_Γ H_Δ prior σ τ ℓ) = σ ∧
    H_Γ.mulVec (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ) = τ
@[simp, grind =] theorem isJointBPConverged_iff : IsJointBPConverged H_Γ H_Δ prior σ τ ℓ ↔
    H_Δ.mulVec (jointBPXiHat H_Γ H_Δ prior σ τ ℓ) = σ ∧
      H_Γ.mulVec (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ) = τ := by rfl
end HardDecisions

/-- Joint BP stopping syndrome guarantee: convergence at round $\ell$ guarantees valid binary CSS
syndromes $H_Z \underline{w}(\hat{\xi}^{(\ell)}) = \underline{w}(\sigma)$ and
$H_X \underline{v}(\hat{\zeta}^{(\ell)}) = \underline{v}(\tau)$. -/
theorem IsJointBPConverged.binary_css_syndromes {M N Fq : Type*}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Field Fq] [Algebra (ZMod 2) Fq] [Fintype Fq] [DecidableEq Fq]
    (pb : PowerBasis (ZMod 2) Fq) (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    {σ τ : M → Fq} {ℓ : ℕ} (hconv : IsJointBPConverged H_Γ H_Δ prior σ τ ℓ) :
    (expandCompanionZ pb H_Δ).mulVec (expandVecW pb N (jointBPXiHat H_Γ H_Δ prior σ τ ℓ)) =
        expandVecW pb M σ ∧
      (expandCompanionX pb H_Γ).mulVec (expandVecV pb N (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ)) =
        expandVecV pb M τ :=
  (binary_nonbinary_syndrome_equiv pb H_Γ H_Δ _ _ σ τ).mp
    ((isJointBPConverged_iff _ _ _ _ _ _).mp hconv)
/-- When `σ = H_Δ.mulVec ξ` and `τ = H_Γ.mulVec ζ`, convergence places $x + \hat{x}^{(\ell)}$ in
$C_Z$ and $z + \hat{z}^{(\ell)}$ in $C_X$. -/
theorem IsJointBPConverged.binary_add_mem_checkedBy {M N Fq : Type*}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Field Fq] [Algebra (ZMod 2) Fq] [Fintype Fq] [DecidableEq Fq]
    (pb : PowerBasis (ZMod 2) Fq) (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    {ξ ζ : N → Fq} {ℓ : ℕ}
    (hconv : IsJointBPConverged H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ) :
    expandVecW pb N ξ +
          expandVecW pb N (jointBPXiHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ)
        ∈ (expandCompanionZ pb H_Δ).checkedBy ∧
      expandVecV pb N ζ +
          expandVecV pb N (jointBPZetaHat H_Γ H_Δ prior (H_Δ.mulVec ξ) (H_Γ.mulVec ζ) ℓ)
        ∈ (expandCompanionX pb H_Γ).checkedBy := by
  obtain ⟨hZ, hX⟩ := hconv.binary_css_syndromes pb H_Γ H_Δ prior
  rw [← expandCompanionZ_mulVec_expandVecW] at hZ; rw [← expandCompanionX_mulVec_expandVecV] at hX
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_add, hZ]; ext; exact CharTwo.add_self_eq_zero _
  · rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_add, hX]; ext; exact CharTwo.add_self_eq_zero _
end ArgmaxAndHardDecision

/-! ### 4. Error-Floor Diagnostic Sets ($K_{\mathrm{err}}^{(\ell)}, I_{\mathrm{err}}^{(\ell)},
K_d^{(\ell)}, I_d^{(\ell)}$) -/
section ErrorFloorDiagnostics
section ErrorVarSet
variable {N Fq : Type*} [Fintype N] [DecidableEq Fq]
/-- Set $K_{\mathrm{err}}^{(\ell)} = \{j \in N \mid \hat{\xi}_j \ne \xi_j\}$ of misestimated
variable indices. -/
def errorVarSet (ξ ξ_hat : N → Fq) : Finset N := Finset.univ.filter (fun j ↦ ξ_hat j ≠ ξ j)
lemma errorVarSet_def (ξ ξ_hat : N → Fq) :
    errorVarSet ξ ξ_hat = Finset.univ.filter (fun j ↦ ξ_hat j ≠ ξ j) := by rfl
@[simp, grind =] theorem mem_errorVarSet_iff {ξ ξ_hat : N → Fq} {j : N} :
    j ∈ errorVarSet ξ ξ_hat ↔ ξ_hat j ≠ ξ j := by
  rw [errorVarSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
theorem notMem_errorVarSet_iff {ξ ξ_hat : N → Fq} {j : N} :
    j ∉ errorVarSet ξ ξ_hat ↔ ξ_hat j = ξ j := by rw [mem_errorVarSet_iff, not_not]
/-- Exact vanishing criterion $K_{\mathrm{err}} = \emptyset \iff \hat{\xi} = \xi$. -/
@[simp, grind =] theorem errorVarSet_eq_empty_iff (ξ ξ_hat : N → Fq) :
    errorVarSet ξ ξ_hat = ∅ ↔ ξ_hat = ξ := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff]; simp only [mem_errorVarSet_iff, not_not]
@[simp] theorem errorVarSet_self (ξ : N → Fq) : errorVarSet ξ ξ = ∅ :=
  (errorVarSet_eq_empty_iff ξ ξ).mpr rfl
theorem errorVarSet_comm (ξ ξ_hat : N → Fq) : errorVarSet ξ ξ_hat = errorVarSet ξ_hat ξ := by
  ext j; simp [ne_comm]

/-- Set $K_d^{(\ell)}$ of variables whose estimate changed over $[\ell - d, \ell]$ (`1 ≤ ℓ'`). -/
def recentChangedVarSet (ξ_hist : ℕ → N → Fq) (d ℓ : ℕ) : Finset N := Finset.univ.filter
    (fun j ↦ ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, 1 ≤ ℓ' ∧ ξ_hist (ℓ' - 1) j ≠ ξ_hist ℓ' j)
lemma recentChangedVarSet_def (ξ_hist : ℕ → N → Fq) (d ℓ : ℕ) : recentChangedVarSet ξ_hist d ℓ =
    Finset.univ.filter
      (fun j ↦ ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, 1 ≤ ℓ' ∧ ξ_hist (ℓ' - 1) j ≠ ξ_hist ℓ' j) := by rfl
@[simp, grind =] theorem mem_recentChangedVarSet_iff {ξ_hist : ℕ → N → Fq} {d ℓ : ℕ} {j : N} :
    j ∈ recentChangedVarSet ξ_hist d ℓ ↔
      ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, 1 ≤ ℓ' ∧ ξ_hist (ℓ' - 1) j ≠ ξ_hist ℓ' j := by
  rw [recentChangedVarSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
/-- When $d < \ell$, the `1 ≤ ℓ'` guard in `recentChangedVarSet` is redundant. -/
theorem mem_recentChangedVarSet_iff_of_lt {ξ_hist : ℕ → N → Fq} {d ℓ : ℕ} (h : d < ℓ) {j : N} :
    j ∈ recentChangedVarSet ξ_hist d ℓ ↔
      ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, ξ_hist (ℓ' - 1) j ≠ ξ_hist ℓ' j := by
  rw [mem_recentChangedVarSet_iff]; refine exists_congr fun _ ↦ and_congr_right fun hmem ↦ ?_
  rw [Finset.mem_Icc] at hmem; exact and_iff_right (by omega)
/-- Set-equality form of `mem_recentChangedVarSet_iff_of_lt` when $d < \ell$. -/
theorem recentChangedVarSet_eq_of_lt (ξ_hist : ℕ → N → Fq) {d ℓ : ℕ} (h : d < ℓ) :
    recentChangedVarSet ξ_hist d ℓ = Finset.univ.filter
      (fun j ↦ ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, ξ_hist (ℓ' - 1) j ≠ ξ_hist ℓ' j) := by
  ext j
  rw [mem_recentChangedVarSet_iff_of_lt h, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
@[simp] theorem recentChangedVarSet_zero (ξ_hist : ℕ → N → Fq) (d : ℕ) :
    recentChangedVarSet ξ_hist d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; rintro j hmem
  obtain ⟨ℓ', hIcc, h1, _⟩ := mem_recentChangedVarSet_iff.mp hmem
  rw [Finset.mem_Icc] at hIcc; omega
/-- Window monotonicity $d_1 \le d_2 \implies K_{d_1}^{(\ell)} \subseteq K_{d_2}^{(\ell)}$. -/
theorem recentChangedVarSet_mono (ξ_hist : ℕ → N → Fq) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (ℓ : ℕ) :
    recentChangedVarSet ξ_hist d₁ ℓ ⊆ recentChangedVarSet ξ_hist d₂ ℓ := by
  intro j hj; obtain ⟨ℓ', hIcc, h1, hne⟩ := mem_recentChangedVarSet_iff.mp hj
  rw [Finset.mem_Icc] at hIcc
  exact mem_recentChangedVarSet_iff.mpr ⟨ℓ', Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩, h1, hne⟩
end ErrorVarSet

section UnsatCheckSet
variable {M N Fq : Type*} [Fintype M] [Fintype N] [Semiring Fq] [DecidableEq Fq]
/-- Set $I_{\mathrm{err}}^{(\ell)} = \{i \in M \mid (H_\Delta \hat{\xi})_i \ne \sigma_i\}$. -/
def unsatCheckSet (H_Δ : Matrix M N Fq) (σ : M → Fq) (ξ_hat : N → Fq) : Finset M :=
  Finset.univ.filter (fun i ↦ H_Δ.mulVec ξ_hat i ≠ σ i)
lemma unsatCheckSet_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (ξ_hat : N → Fq) :
    unsatCheckSet H_Δ σ ξ_hat = Finset.univ.filter (fun i ↦ H_Δ.mulVec ξ_hat i ≠ σ i) := by rfl
@[simp, grind =] theorem mem_unsatCheckSet_iff {H_Δ : Matrix M N Fq} {σ : M → Fq}
    {ξ_hat : N → Fq} {i : M} : i ∈ unsatCheckSet H_Δ σ ξ_hat ↔ H_Δ.mulVec ξ_hat i ≠ σ i := by
  rw [unsatCheckSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
theorem notMem_unsatCheckSet_iff {H_Δ : Matrix M N Fq} {σ : M → Fq}
    {ξ_hat : N → Fq} {i : M} : i ∉ unsatCheckSet H_Δ σ ξ_hat ↔ H_Δ.mulVec ξ_hat i = σ i := by
  rw [mem_unsatCheckSet_iff, not_not]
/-- Exact vanishing criterion $I_{\mathrm{err}} = \emptyset \iff H_\Delta \hat{\xi} = \sigma$. -/
@[simp, grind =] theorem unsatCheckSet_eq_empty_iff (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (ξ_hat : N → Fq) : unsatCheckSet H_Δ σ ξ_hat = ∅ ↔ H_Δ.mulVec ξ_hat = σ := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff]; simp only [mem_unsatCheckSet_iff, not_not]
@[simp] theorem unsatCheckSet_mulVec_self (H_Δ : Matrix M N Fq) (ξ : N → Fq) :
    unsatCheckSet H_Δ (H_Δ.mulVec ξ) ξ = ∅ := (unsatCheckSet_eq_empty_iff _ _ _).mpr rfl

/-- Unsatisfied check error-support intersection: if $\sigma = H_\Delta \xi$, every
$i \in I_{\mathrm{err}}$ satisfies $(\partial_Z(i) \cap K_{\mathrm{err}}).\mathrm{Nonempty}$. -/
theorem rowSupport_inter_errorVarSet_nonempty [DecidableEq N] {H_Δ : Matrix M N Fq}
    {σ : M → Fq} {ξ ξ_hat : N → Fq} (hσ : σ = H_Δ.mulVec ξ) {i : M}
    (hi : i ∈ unsatCheckSet H_Δ σ ξ_hat) : (rowSupport H_Δ i ∩ errorVarSet ξ ξ_hat).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  refine (mem_unsatCheckSet_iff.mp hi) ?_
  rw [hσ, mulVec_apply_eq_sum_rowSupport, mulVec_apply_eq_sum_rowSupport]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact congrArg (H_Δ i j * ·) (notMem_errorVarSet_iff.mp fun hmem ↦
    Finset.notMem_empty j (hemp ▸ Finset.mem_inter.mpr ⟨hj, hmem⟩))

/-- Set $I_d^{(\ell)}$ of check nodes unsatisfied at least once over $[\ell - d, \ell]$. -/
def recentUnsatCheckSet (H_Δ : Matrix M N Fq) (σ : M → Fq) (ξ_hist : ℕ → N → Fq) (d ℓ : ℕ) :
    Finset M := Finset.univ.filter
      (fun i ↦ ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, H_Δ.mulVec (ξ_hist ℓ') i ≠ σ i)
lemma recentUnsatCheckSet_def (H_Δ : Matrix M N Fq) (σ : M → Fq) (ξ_hist : ℕ → N → Fq) (d ℓ : ℕ) :
    recentUnsatCheckSet H_Δ σ ξ_hist d ℓ = Finset.univ.filter
      (fun i ↦ ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, H_Δ.mulVec (ξ_hist ℓ') i ≠ σ i) := by rfl
@[simp, grind =] theorem mem_recentUnsatCheckSet_iff {H_Δ : Matrix M N Fq} {σ : M → Fq}
    {ξ_hist : ℕ → N → Fq} {d ℓ : ℕ} {i : M} :
    i ∈ recentUnsatCheckSet H_Δ σ ξ_hist d ℓ ↔
      ∃ ℓ' ∈ Finset.Icc (ℓ - d) ℓ, H_Δ.mulVec (ξ_hist ℓ') i ≠ σ i := by
  rw [recentUnsatCheckSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
@[simp] theorem recentUnsatCheckSet_zero_left (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (ξ_hist : ℕ → N → Fq) (ℓ : ℕ) :
    recentUnsatCheckSet H_Δ σ ξ_hist 0 ℓ = unsatCheckSet H_Δ σ (ξ_hist ℓ) := by ext i; simp
/-- Inclusion $I_{\mathrm{err}}^{(\ell)} \subseteq I_d^{(\ell)}$ in the window-$d$ set. -/
theorem unsatCheckSet_subset_recentUnsatCheckSet (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (ξ_hist : ℕ → N → Fq) (d ℓ : ℕ) :
    unsatCheckSet H_Δ σ (ξ_hist ℓ) ⊆ recentUnsatCheckSet H_Δ σ ξ_hist d ℓ := fun _ hi ↦
  mem_recentUnsatCheckSet_iff.mpr
    ⟨ℓ, Finset.mem_Icc.mpr ⟨Nat.sub_le ℓ d, le_rfl⟩, mem_unsatCheckSet_iff.mp hi⟩
/-- Window monotonicity $d_1 \le d_2 \implies I_{d_1}^{(\ell)} \subseteq I_{d_2}^{(\ell)}$. -/
theorem recentUnsatCheckSet_mono (H_Δ : Matrix M N Fq) (σ : M → Fq)
    (ξ_hist : ℕ → N → Fq) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (ℓ : ℕ) :
    recentUnsatCheckSet H_Δ σ ξ_hist d₁ ℓ ⊆ recentUnsatCheckSet H_Δ σ ξ_hist d₂ ℓ := by
  intro i hi; obtain ⟨ℓ', hIcc, hne⟩ := mem_recentUnsatCheckSet_iff.mp hi
  rw [Finset.mem_Icc] at hIcc
  exact mem_recentUnsatCheckSet_iff.mpr ⟨ℓ', Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩, hne⟩

/-- Characterization of `IsJointBPConverged` via vanishing unsatisfied check sets on both sides. -/
theorem isJointBPConverged_iff_unsatCheckSet_eq_empty [DecidableEq M] [DecidableEq N]
    [Fintype Fq] [Nonempty Fq] (H_Γ H_Δ : Matrix M N Fq) (prior : Fq → Fq → ℝ)
    (σ τ : M → Fq) (ℓ : ℕ) : IsJointBPConverged H_Γ H_Δ prior σ τ ℓ ↔
      unsatCheckSet H_Δ σ (jointBPXiHat H_Γ H_Δ prior σ τ ℓ) = ∅ ∧
        unsatCheckSet H_Γ τ (jointBPZetaHat H_Γ H_Δ prior σ τ ℓ) = ∅ := by
  rw [isJointBPConverged_iff, unsatCheckSet_eq_empty_iff, unsatCheckSet_eq_empty_iff]
end UnsatCheckSet

/-- Over `[Ring Fq]`, $(H_\Delta \hat{\xi})_i - (H_\Delta \xi)_i$ equals the sparse sum over
$\partial_Z(i) \cap K_{\mathrm{err}}$. -/
theorem mulVec_sub_mulVec_eq_sum_rowSupport_inter_errorVarSet {M N Fq : Type*}
    [Fintype N] [DecidableEq N] [Ring Fq] [DecidableEq Fq]
    (H_Δ : Matrix M N Fq) (ξ ξ_hat : N → Fq) (i : M) : H_Δ.mulVec ξ_hat i - H_Δ.mulVec ξ i =
      ∑ j ∈ rowSupport H_Δ i ∩ errorVarSet ξ ξ_hat, H_Δ i j * (ξ_hat j - ξ j) := by
  rw [mulVec_apply_eq_sum_rowSupport, mulVec_apply_eq_sum_rowSupport,
    ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  refine (Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ ?_).symm
  rw [Finset.mem_inter, and_iff_right hj, mem_errorVarSet_iff, not_not] at hnot
  rw [hnot, sub_self, mul_zero]
end ErrorFloorDiagnostics

end Papers.arxiv_2506_15636
