module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.Defs

/-!
# High-Order Explicit Runge–Kutta BUG Integrator (Algorithm 2 & Appendix A)

Formalization of Section 2.2, Algorithm 2,
Section 2.4 augmented-basis rank bounds (`2ri` and `2rs`), full-rank recovery, and Appendix A of
*High-order BUG dynamical low-rank integrators based on explicit
Runge--Kutta methods* (`arXiv:2502.07040v7`).

## Main declarations

- `alphaInd`, `betaInd`, `rkBugStagesFactored`, `rkBugStages`, `rkBugAugmentedStage`,
  `rkBugAugmentedStep`, `rkBugStepFactored`, `rkBugStep`, `rkBugRollout`.
- `rkBugStep_forwardEulerTableau_eq_eulerBugStep` (Algorithm 1 = Algorithm 2 for forward Euler).
- `rank_rkBugAugmentedStep_le`, `rank_rkBugAugmentedStage_le` (Section 2.4: `2rs` and `2ri` rank
  bounds).
- `rkBugStages_eq_explicitStagesNonauto_of_min_le`, `rkBugStep_eq_explicitStepNonauto_of_min_le`,
  `rkBugRollout_eq_explicitRollout_of_min_le` (full-rank recovery at `r = min(|ι|, |κ|)`).
- `rkBugForwardEuler`, `rkBugExplicitMidpoint`, `rkBugHeun`, `rkBugSSPRK3`, `rkBugHeunRK3`,
  `rkBugClassicRK4`, `appendixA_tableaus_orders` (Appendix A).

## Source correspondence

- `main.tex` (`arXiv:2502.07040v7`):
  - Section 2.2, Algorithm 2:
    `alphaInd`, `betaInd`, `rkBugStagesFactored`, `rkBugStages`, `rkBugAugmentedStage`,
    `rkBugAugmentedStep`, `rkBugStepFactored`, `rkBugStep`, `rkBugRollout`,
    `rkBugStep_forwardEulerTableau_eq_eulerBugStep`.
  - Section 2.4 (*Computational cost*, `main.tex:507`): `rank_rkBugAugmentedStep_le`,
    `rank_rkBugAugmentedStage_le`, `rank_rkBugAugmentedStage_le_of_ne_zero`.
  - Theorem 2 (`\label{theo:T2}`, full-rank vanishing):
    `rkBugStages_eq_explicitStagesNonauto_of_min_le`,
    `rkBugStep_eq_explicitStepNonauto_of_min_le`, `rkBugRollout_eq_explicitRollout_of_min_le`.
  - Appendix A: `rkBugForwardEuler`, `rkBugExplicitMidpoint`, `rkBugHeun`,
    `rkBugSSPRK3`, `rkBugHeunRK3`, `rkBugClassicRK4`, `appendixA_tableaus_orders`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2502_07040

/-! ### 1. High-Order Explicit Runge–Kutta BUG Integrator (Algorithm 2) -/

section ExplicitRKBUG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Support indicator `α_{i,j} ∈ {0, 1}` of the Runge–Kutta matrix entry `a_{i,j}`. -/
noncomputable def alphaInd {s : ℕ} (T : ButcherTableau s) (i j : Fin s) : ℝ := by
  classical exact if T.matrix i j ≠ 0 then 1 else 0

lemma alphaInd_def {s : ℕ} (T : ButcherTableau s) (i j : Fin s) :
    alphaInd T i j = (by classical exact if T.matrix i j ≠ 0 then 1 else 0) := by
  rfl

lemma alphaInd_mul_eq_zero_of_eq_zero {s : ℕ} (T : ButcherTableau s) {i j : Fin s}
    (h : T.matrix i j = 0) {p q : Type*} (M : Matrix p q ℝ) :
    alphaInd T i j • M = 0 := by
  classical simp [alphaInd_def, h]

lemma alphaInd_mul_eq_self_of_ne_zero {s : ℕ} (T : ButcherTableau s) {i j : Fin s}
    (h : T.matrix i j ≠ 0) {p q : Type*} (M : Matrix p q ℝ) :
    alphaInd T i j • M = M := by
  classical simp [alphaInd_def, h]

/-- Support indicator `β_i ∈ {0, 1}` of the Runge–Kutta weight `b_i`. -/
noncomputable def betaInd {s : ℕ} (T : ButcherTableau s) (i : Fin s) : ℝ := by
  classical exact if T.weights i ≠ 0 then 1 else 0

lemma betaInd_def {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    betaInd T i = (by classical exact if T.weights i ≠ 0 then 1 else 0) := by
  rfl

lemma betaInd_mul_eq_zero_of_eq_zero {s : ℕ} (T : ButcherTableau s) {i : Fin s}
    (h : T.weights i = 0) {p q : Type*} (M : Matrix p q ℝ) :
    betaInd T i • M = 0 := by
  classical simp [betaInd_def, h]

lemma betaInd_mul_eq_self_of_ne_zero {s : ℕ} (T : ButcherTableau s) {i : Fin s}
    (h : T.weights i ≠ 0) {p q : Type*} (M : Matrix p q ℝ) :
    betaInd T i • M = M := by
  classical simp [betaInd_def, h]

/-- Assembled left block matrix for internal stage `i : Fin s` of Algorithm 2:
`[U_k, α_{i,1} U_{(1)}, α_{i,1} F_{(1)} V_{(1)}, ...,`
`α_{i,i-1} U_{(i-1)}, α_{i,i-1} F_{(i-1)} V_{(i-1)}]` (Algorithm 2, line 6). -/
noncomputable def rkBugStageKMat {s r : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s)
    (prev : ∀ j : Fin s, j.1 < i.1 → FactoredState ι κ r) :
    Matrix ι (Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦
    match col with
    | Sum.inl c => X.U row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).U) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
        let Yj := prev ⟨j, hj.trans i.2⟩ hj
        let Fj := F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) Yj.toMatrix
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (Fj * Yj.V)) row c

/-- Assembled right block matrix for internal stage `i : Fin s` of Algorithm 2:
`[V_k, α_{i,1} V_{(1)}, α_{i,1} F_{(1)}ᵀ U_{(1)}, ...,`
`α_{i,i-1} V_{(i-1)}, α_{i,i-1} F_{(i-1)}ᵀ U_{(i-1)}]` (Algorithm 2, line 7). -/
noncomputable def rkBugStageLMat {s r : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s)
    (prev : ∀ j : Fin s, j.1 < i.1 → FactoredState ι κ r) :
    Matrix κ (Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦
    match col with
    | Sum.inl c => X.V row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (prev ⟨j, hj.trans i.2⟩ hj).V) row c
    | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
        let Yj := prev ⟨j, hj.trans i.2⟩ hj
        let Fj := F (t_k + h * T.nodes ⟨j, hj.trans i.2⟩) Yj.toMatrix
        (alphaInd T i ⟨j, hj.trans i.2⟩ • (Fjᵀ * Yj.U)) row c

/-- Untruncated augmented stage matrix `Ŷ_{(i)}` for stage `i : Fin s` (`i = 0` gives `X.toMatrix`,
and `i > 0` gives `P_{K_{(i)}} [Y_k + h ∑_{j < i} a_{i,j} F_{(j)}] P_{L_{(i)}}`, Algorithm 2,
lines 6–9). -/
noncomputable def rkBugStageAugFromPrev {s r : ℕ} (T : ButcherTableau s)
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s)
    (prev : ∀ j : Fin s, j.1 < i.1 → FactoredState ι κ r) : Matrix ι κ ℝ :=
  if i.1 = 0 then
    X.toMatrix
  else
    let Uhat := (rkBugStageKMat T F t_k h X i prev).orthoCols
    let Vhat := (rkBugStageLMat T F t_k h X i prev).orthoCols
    let rhs : Matrix ι κ ℝ := X.toMatrix + h • ∑ j : Fin s,
      if hj : j.1 < i.1 then
        T.matrix i j • F (t_k + h * T.nodes j) (prev j hj).toMatrix
      else 0
    let Shat := Uhatᵀ * rhs * Vhat
    Uhat * Shat * Vhatᵀ

/-- Factored stage states `i ↦ (U_{(i)}, S_{(i)}, V_{(i)})` of Algorithm 2. -/
noncomputable def rkBugStagesFactored [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : Fin s → FactoredState ι κ r
  | ⟨0, _⟩ => X
  | ⟨n + 1, hn⟩ =>
    truncFactoredState
      (rkBugStageAugFromPrev T F t_k h X ⟨n + 1, hn⟩
        (fun j _hj ↦ rkBugStagesFactored T hr F t_k h X j)) hr
termination_by i => i.1
decreasing_by
  omega

/-- Stage matrices `Y_{(i)} = (rkBugStagesFactored ... i).toMatrix` of Algorithm 2. -/
noncomputable def rkBugStages [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) : Matrix ι κ ℝ :=
  (rkBugStagesFactored T hr F t_k h X i).toMatrix

lemma rkBugStages_def [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) :
    rkBugStages T hr F t_k h X i = (rkBugStagesFactored T hr F t_k h X i).toMatrix := by
  rfl

/-- Untruncated augmented stage matrix `Ŷ_{(i)}` at stage `i : Fin s` of Algorithm 2. -/
noncomputable def rkBugAugmentedStage [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) : Matrix ι κ ℝ :=
  rkBugStageAugFromPrev T F t_k h X i (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)

@[simp]
lemma rkBugAugmentedStage_zero [DecidableEq κ] {s r : ℕ} [NeZero s]
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    rkBugAugmentedStage T hr F t_k h X 0 = X.toMatrix := by
  unfold rkBugAugmentedStage rkBugStageAugFromPrev
  simp

@[simp]
lemma rkBugStagesFactored_zero [DecidableEq κ] {s r : ℕ} [NeZero s]
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    rkBugStagesFactored T hr F t_k h X 0 = X := by
  rw [rkBugStagesFactored.eq_def]; rfl

@[simp]
lemma rkBugStages_zero [DecidableEq κ] {s r : ℕ} [NeZero s]
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    rkBugStages T hr F t_k h X 0 = X.toMatrix := by
  simp [rkBugStages]

lemma rkBugStagesFactored_of_ne_zero [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r)
    {i : Fin s} (hi : i.1 ≠ 0) :
    rkBugStagesFactored T hr F t_k h X i =
      truncFactoredState (rkBugAugmentedStage T hr F t_k h X i) hr := by
  rcases i with ⟨_ | n, hn⟩
  · exact (hi rfl).elim
  · rw [rkBugStagesFactored]; rfl

lemma rkBugStages_of_ne_zero [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r)
    {i : Fin s} (hi : i.1 ≠ 0) :
    rkBugStages T hr F t_k h X i = (rkBugAugmentedStage T hr F t_k h X i).truncatedSVD r := by
  rw [rkBugStages, rkBugStagesFactored_of_ne_zero T hr F t_k h X hi, toMatrix_truncFactoredState]

/-- Assembled left block matrix for the final update `k → k+1` of Algorithm 2:
`[U_k, β_1 U_{(1)}, β_1 F_{(1)} V_{(1)}, ..., β_s U_{(s)}, β_s F_{(s)} V_{(s)}]`
(Algorithm 2, line 14). -/
noncomputable def rkBugFinalKMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : Matrix ι (Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦
    match col with
    | Sum.inl c => X.U row c
    | Sum.inr ⟨j, Sum.inl c⟩ =>
        (betaInd T j • (rkBugStagesFactored T hr F t_k h X j).U) row c
    | Sum.inr ⟨j, Sum.inr c⟩ =>
        let Yj := rkBugStagesFactored T hr F t_k h X j
        let Fj := F (t_k + h * T.nodes j) Yj.toMatrix
        (betaInd T j • (Fj * Yj.V)) row c

/-- Assembled right block matrix for the final update `k → k+1` of Algorithm 2:
`[V_k, β_1 V_{(1)}, β_1 F_{(1)}ᵀ U_{(1)}, ..., β_s V_{(s)}, β_s F_{(s)}ᵀ U_{(s)}]`
(Algorithm 2, line 15). -/
noncomputable def rkBugFinalLMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : Matrix κ (Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ℝ :=
  Matrix.of fun row col ↦
    match col with
    | Sum.inl c => X.V row c
    | Sum.inr ⟨j, Sum.inl c⟩ =>
        (betaInd T j • (rkBugStagesFactored T hr F t_k h X j).V) row c
    | Sum.inr ⟨j, Sum.inr c⟩ =>
        let Yj := rkBugStagesFactored T hr F t_k h X j
        let Fj := F (t_k + h * T.nodes j) Yj.toMatrix
        (betaInd T j • (Fjᵀ * Yj.U)) row c

/-- Orthonormal augmented left basis `Û_{k+1}` for the final step of Algorithm 2. -/
noncomputable def rkBugFinalLeftBasis [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    Matrix ι (Fin (rkBugFinalKMat T hr F t_k h X).rank) ℝ :=
  (rkBugFinalKMat T hr F t_k h X).orthoCols

lemma rkBugFinalLeftBasis_def [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    rkBugFinalLeftBasis T hr F t_k h X = (rkBugFinalKMat T hr F t_k h X).orthoCols := by
  rfl

/-- Orthonormal augmented right basis `V̂_{k+1}` for the final step of Algorithm 2. -/
noncomputable def rkBugFinalRightBasis [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    Matrix κ (Fin (rkBugFinalLMat T hr F t_k h X).rank) ℝ :=
  (rkBugFinalLMat T hr F t_k h X).orthoCols

lemma rkBugFinalRightBasis_def [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    rkBugFinalRightBasis T hr F t_k h X = (rkBugFinalLMat T hr F t_k h X).orthoCols := by
  rfl

/-- Untruncated augmented solution `Ŷ_{k+1} = Û_{k+1} Ŝ_{k+1} V̂_{k+1}ᵀ` of Algorithm 2
(Algorithm 2, lines 16–17). -/
noncomputable def rkBugAugmentedStep [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  let Uhat := rkBugFinalLeftBasis T hr F t_k h X
  let Vhat := rkBugFinalRightBasis T hr F t_k h X
  let rhs : Matrix ι κ ℝ := X.toMatrix + h • ∑ i : Fin s,
    T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)
  let Shat := Uhatᵀ * rhs * Vhat
  Uhat * Shat * Vhatᵀ

/-- Projector form of `rkBugAugmentedStep`:
`Ŷ_{k+1} = P_{K_{k+1}} (Y_k + h ∑_{i=1}^s b_i F_{(i)}) P_{L_{k+1}}`. -/
theorem rkBugAugmentedStep_eq_rangeProjector [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    rkBugAugmentedStep T hr F t_k h X =
      (rkBugFinalKMat T hr F t_k h X).rangeProjector *
        (X.toMatrix + h • ∑ i : Fin s,
          T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)) *
        (rkBugFinalLMat T hr F t_k h X).rangeProjector := by
  unfold rkBugAugmentedStep rkBugFinalLeftBasis rkBugFinalRightBasis
  dsimp only
  calc (rkBugFinalKMat T hr F t_k h X).orthoCols *
        ((rkBugFinalKMat T hr F t_k h X).orthoColsᵀ *
          (X.toMatrix + h • ∑ i : Fin s,
            T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)) *
          (rkBugFinalLMat T hr F t_k h X).orthoCols) *
        (rkBugFinalLMat T hr F t_k h X).orthoColsᵀ
      = ((rkBugFinalKMat T hr F t_k h X).orthoCols *
          (rkBugFinalKMat T hr F t_k h X).orthoColsᵀ) *
          (X.toMatrix + h • ∑ i : Fin s,
            T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)) *
          ((rkBugFinalLMat T hr F t_k h X).orthoCols *
            (rkBugFinalLMat T hr F t_k h X).orthoColsᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (rkBugFinalKMat T hr F t_k h X).rangeProjector *
          (X.toMatrix + h • ∑ i : Fin s,
            T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i)) *
          (rkBugFinalLMat T hr F t_k h X).rangeProjector := by
          rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]

/-- Projector form of `rkBugAugmentedStage` for `i.1 ≠ 0`. -/
theorem rkBugAugmentedStage_eq_rangeProjector [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i : Fin s} (hi : i.1 ≠ 0) :
    rkBugAugmentedStage T hr F t_k h X i =
      (rkBugStageKMat T F t_k h X i
          (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector *
        (X.toMatrix + h • ∑ j : Fin s,
          if j.1 < i.1 then T.matrix i j • F (t_k + h * T.nodes j) (rkBugStages T hr F t_k h X j)
          else 0) *
        (rkBugStageLMat T F t_k h X i
          (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector := by
  unfold rkBugAugmentedStage rkBugStageAugFromPrev
  simp only [hi, ↓reduceIte, rkBugStages]
  calc (rkBugStageKMat T F t_k h X i (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoCols *
        ((rkBugStageKMat T F t_k h X i
            (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoColsᵀ *
          (X.toMatrix + h • ∑ j : Fin s,
            if j.1 < i.1 then
              T.matrix i j •
                F (t_k + h * T.nodes j) (rkBugStagesFactored T hr F t_k h X j).toMatrix
            else 0) *
          (rkBugStageLMat T F t_k h X i
            (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoCols) *
        (rkBugStageLMat T F t_k h X i
          (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoColsᵀ
      = ((rkBugStageKMat T F t_k h X i
            (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoCols *
          (rkBugStageKMat T F t_k h X i
            (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoColsᵀ) *
          (X.toMatrix + h • ∑ j : Fin s,
            if j.1 < i.1 then
              T.matrix i j •
                F (t_k + h * T.nodes j) (rkBugStagesFactored T hr F t_k h X j).toMatrix
            else 0) *
          ((rkBugStageLMat T F t_k h X i
              (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoCols *
            (rkBugStageLMat T F t_k h X i
              (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).orthoColsᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (rkBugStageKMat T F t_k h X i
          (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector *
          (X.toMatrix + h • ∑ j : Fin s,
            if j.1 < i.1 then
              T.matrix i j •
                F (t_k + h * T.nodes j) (rkBugStagesFactored T hr F t_k h X j).toMatrix
            else 0) *
          (rkBugStageLMat T F t_k h X i
            (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector := by
          rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]

/-- One factored step `(U_{k+1}, S_{k+1}, V_{k+1})` of the high-order explicit Runge–Kutta BUG
integrator (Algorithm 2). -/
noncomputable def rkBugStepFactored [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : FactoredState ι κ r :=
  truncFactoredState (rkBugAugmentedStep T hr F t_k h X) hr

/-- One matrix step `Y_{k+1} = ⟦Ŷ_{k+1}⟧_r` of the high-order explicit Runge–Kutta BUG
integrator (Algorithm 2). -/
noncomputable def rkBugStep [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  (rkBugStepFactored T hr F t_k h X).toMatrix

lemma rkBugStep_def [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    rkBugStep T hr F t_k h X = (rkBugStepFactored T hr F t_k h X).toMatrix := by
  rfl

lemma rkBugStep_eq_truncatedSVD [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    rkBugStep T hr F t_k h X = (rkBugAugmentedStep T hr F t_k h X).truncatedSVD r := by
  unfold rkBugStep rkBugStepFactored
  exact toMatrix_truncFactoredState _ hr

/-- Multi-step rollout `k ↦ X_k` of the high-order explicit Runge–Kutta BUG integrator starting
from `X₀` at `t₀ = 0` with fixed step size `h` (Algorithm 2). -/
noncomputable def rkBugRollout [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) :
    ℕ → FactoredState ι κ r
  | 0 => X₀
  | k + 1 => rkBugStepFactored T hr F ((k : ℝ) * h) h (rkBugRollout T hr F h X₀ k)

@[simp]
lemma rkBugRollout_zero [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) :
    rkBugRollout T hr F h X₀ 0 = X₀ := by
  rfl

lemma rkBugRollout_succ [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) (k : ℕ) :
    rkBugRollout T hr F h X₀ (k + 1) =
      rkBugStepFactored T hr F ((k : ℝ) * h) h (rkBugRollout T hr F h X₀ k) := by
  rfl

/-! #### Range-Containment Lemmas for Augmented Stage and Final Bases -/

private lemma range_mulVecLin_le_of_col_map {m p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (idx : p → q) (w : p → ℝ)
    (hcol : ∀ row c, A row c = w c * B row (idx c)) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  classical
  rintro _ ⟨v, rfl⟩
  refine ⟨fun col ↦ ∑ c : p with idx c = col, w c * v c, ?_⟩
  ext row
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := idx) (f := fun c ↦ A row c * v c)]
  refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  rw [← hc.2, hcol row c]
  ring

/-- Column range of `X.U` is contained in `rkBugFinalKMat`. -/
theorem range_U_le_rkBugFinalKMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    LinearMap.range X.U.mulVecLin ≤ LinearMap.range (rkBugFinalKMat T hr F t_k h X).mulVecLin := by
  exact range_mulVecLin_le_of_col_map X.U (rkBugFinalKMat T hr F t_k h X) Sum.inl (fun _ ↦ 1)
    fun _ _ ↦ by simp [rkBugFinalKMat]

/-- Column range of `X.V` is contained in `rkBugFinalLMat`. -/
theorem range_V_le_rkBugFinalLMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    LinearMap.range X.V.mulVecLin ≤ LinearMap.range (rkBugFinalLMat T hr F t_k h X).mulVecLin := by
  exact range_mulVecLin_le_of_col_map X.V (rkBugFinalLMat T hr F t_k h X) Sum.inl (fun _ ↦ 1)
    fun _ _ ↦ by simp [rkBugFinalLMat]

/-- For every stage `i` with `T.weights i ≠ 0`, `U_{(i)}` and `F_{(i)} V_{(i)}` lie in the
column range of `rkBugFinalKMat`. -/
theorem range_stage_le_rkBugFinalKMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i : Fin s} (hb : T.weights i ≠ 0) :
    LinearMap.range (rkBugStagesFactored T hr F t_k h X i).U.mulVecLin ≤
        LinearMap.range (rkBugFinalKMat T hr F t_k h X).mulVecLin ∧
      LinearMap.range
          (F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i) *
            (rkBugStagesFactored T hr F t_k h X i).V).mulVecLin ≤
        LinearMap.range (rkBugFinalKMat T hr F t_k h X).mulVecLin := by
  exact
    ⟨range_mulVecLin_le_of_col_map _ (rkBugFinalKMat T hr F t_k h X)
        (fun c ↦ Sum.inr (i, Sum.inl c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugFinalKMat, betaInd_def, hb],
     range_mulVecLin_le_of_col_map _ (rkBugFinalKMat T hr F t_k h X)
        (fun c ↦ Sum.inr (i, Sum.inr c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugFinalKMat, rkBugStages, betaInd_def, hb]⟩

/-- For every stage `i` with `T.weights i ≠ 0`, `V_{(i)}` and `F_{(i)}ᵀ U_{(i)}` lie in the
column range of `rkBugFinalLMat`. -/
theorem range_stage_le_rkBugFinalLMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i : Fin s} (hb : T.weights i ≠ 0) :
    LinearMap.range (rkBugStagesFactored T hr F t_k h X i).V.mulVecLin ≤
        LinearMap.range (rkBugFinalLMat T hr F t_k h X).mulVecLin ∧
      LinearMap.range
          ((F (t_k + h * T.nodes i) (rkBugStages T hr F t_k h X i))ᵀ *
            (rkBugStagesFactored T hr F t_k h X i).U).mulVecLin ≤
        LinearMap.range (rkBugFinalLMat T hr F t_k h X).mulVecLin := by
  exact
    ⟨range_mulVecLin_le_of_col_map _ (rkBugFinalLMat T hr F t_k h X)
        (fun c ↦ Sum.inr (i, Sum.inl c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugFinalLMat, betaInd_def, hb],
     range_mulVecLin_le_of_col_map _ (rkBugFinalLMat T hr F t_k h X)
        (fun c ↦ Sum.inr (i, Sum.inr c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugFinalLMat, rkBugStages, betaInd_def, hb]⟩

/-- Column range of `X.U` is contained in `rkBugStageKMat` at any stage `i`. -/
theorem range_U_le_rkBugStageKMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) :
    LinearMap.range X.U.mulVecLin ≤
      LinearMap.range (rkBugStageKMat T F t_k h X i
        (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).mulVecLin := by
  exact range_mulVecLin_le_of_col_map X.U _ Sum.inl (fun _ ↦ 1) fun _ _ ↦ by simp [rkBugStageKMat]

/-- Column range of `X.V` is contained in `rkBugStageLMat` at any stage `i`. -/
theorem range_V_le_rkBugStageLMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) :
    LinearMap.range X.V.mulVecLin ≤
      LinearMap.range (rkBugStageLMat T F t_k h X i
        (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).mulVecLin := by
  exact range_mulVecLin_le_of_col_map X.V _ Sum.inl (fun _ ↦ 1) fun _ _ ↦ by simp [rkBugStageLMat]

/-- For every `j < i` with `T.matrix i j ≠ 0`, `U_{(j)}` and `F_{(j)} V_{(j)}` lie in the
column range of `rkBugStageKMat` at stage `i`. -/
theorem range_prev_le_rkBugStageKMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i j : Fin s} (hj : j.1 < i.1) (ha : T.matrix i j ≠ 0) :
    LinearMap.range (rkBugStagesFactored T hr F t_k h X j).U.mulVecLin ≤
        LinearMap.range (rkBugStageKMat T F t_k h X i
          (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).mulVecLin ∧
      LinearMap.range
          (F (t_k + h * T.nodes j) (rkBugStages T hr F t_k h X j) *
            (rkBugStagesFactored T hr F t_k h X j).V).mulVecLin ≤
        LinearMap.range (rkBugStageKMat T F t_k h X i
          (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).mulVecLin := by
  exact
    ⟨range_mulVecLin_le_of_col_map _ _ (fun c ↦ Sum.inr (⟨j.1, hj⟩, Sum.inl c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugStageKMat, alphaInd_def, ha],
     range_mulVecLin_le_of_col_map _ _ (fun c ↦ Sum.inr (⟨j.1, hj⟩, Sum.inr c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugStageKMat, rkBugStages, alphaInd_def, ha]⟩

/-- For every `j < i` with `T.matrix i j ≠ 0`, `V_{(j)}` and `F_{(j)}ᵀ U_{(j)}` lie in the
column range of `rkBugStageLMat` at stage `i`. -/
theorem range_prev_le_rkBugStageLMat [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) {i j : Fin s} (hj : j.1 < i.1) (ha : T.matrix i j ≠ 0) :
    LinearMap.range (rkBugStagesFactored T hr F t_k h X j).V.mulVecLin ≤
        LinearMap.range (rkBugStageLMat T F t_k h X i
          (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).mulVecLin ∧
      LinearMap.range
          ((F (t_k + h * T.nodes j) (rkBugStages T hr F t_k h X j))ᵀ *
            (rkBugStagesFactored T hr F t_k h X j).U).mulVecLin ≤
        LinearMap.range (rkBugStageLMat T F t_k h X i
          (fun l _ ↦ rkBugStagesFactored T hr F t_k h X l)).mulVecLin := by
  exact
    ⟨range_mulVecLin_le_of_col_map _ _ (fun c ↦ Sum.inr (⟨j.1, hj⟩, Sum.inl c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugStageLMat, alphaInd_def, ha],
     range_mulVecLin_le_of_col_map _ _ (fun c ↦ Sum.inr (⟨j.1, hj⟩, Sum.inr c)) (fun _ ↦ 1)
        fun _ _ ↦ by classical simp [rkBugStageLMat, rkBugStages, alphaInd_def, ha]⟩

/-- Replacing `alphaInd T i j` by `T.matrix i j` in `rkBugStageKMat` leaves its orthogonal
column range projector unchanged. -/
theorem rkBugStageKMat_rangeProjector_eq_coeff [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) :
    (rkBugStageKMat T F t_k h X i
        (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector =
      (Matrix.of fun row (col : Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ↦
        match col with
        | Sum.inl c => X.U row c
        | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
            let idx : Fin s := ⟨j, hj.trans i.2⟩
            (T.matrix i idx • (rkBugStagesFactored T hr F t_k h X idx).U) row c
        | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
            let idx : Fin s := ⟨j, hj.trans i.2⟩
            let Yj := rkBugStagesFactored T hr F t_k h X idx
            let Fj := F (t_k + h * T.nodes idx) Yj.toMatrix
            (T.matrix i idx • (Fj * Yj.V)) row c).rangeProjector := by
  classical
  refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, hj⟩, _⟩ =>
            let a := T.matrix i ⟨j, hj.trans i.2⟩
            if a = 0 then 0 else a⁻¹) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugStageKMat]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageKMat, alphaInd_def, ha]
      · simp [rkBugStageKMat, alphaInd_def, ha]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageKMat, alphaInd_def, ha]
      · simp [rkBugStageKMat, alphaInd_def, ha]
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, hj⟩, _⟩ => T.matrix i ⟨j, hj.trans i.2⟩) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugStageKMat]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageKMat, alphaInd_def, ha]
      · simp [rkBugStageKMat, alphaInd_def, ha]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageKMat, alphaInd_def, ha]
      · simp [rkBugStageKMat, alphaInd_def, ha]

/-- Replacing `alphaInd T i j` by `T.matrix i j` in `rkBugStageLMat` leaves its orthogonal
column range projector unchanged. -/
theorem rkBugStageLMat_rangeProjector_eq_coeff [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) (i : Fin s) :
    (rkBugStageLMat T F t_k h X i
        (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).rangeProjector =
      (Matrix.of fun row (col : Fin r ⊕ (Fin i.1 × (Fin r ⊕ Fin r))) ↦
        match col with
        | Sum.inl c => X.V row c
        | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
            let idx : Fin s := ⟨j, hj.trans i.2⟩
            (T.matrix i idx • (rkBugStagesFactored T hr F t_k h X idx).V) row c
        | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
            let idx : Fin s := ⟨j, hj.trans i.2⟩
            let Yj := rkBugStagesFactored T hr F t_k h X idx
            let Fj := F (t_k + h * T.nodes idx) Yj.toMatrix
            (T.matrix i idx • (Fjᵀ * Yj.U)) row c).rangeProjector := by
  classical
  refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, hj⟩, _⟩ =>
            let a := T.matrix i ⟨j, hj.trans i.2⟩
            if a = 0 then 0 else a⁻¹) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugStageLMat]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageLMat, alphaInd_def, ha]
      · simp [rkBugStageLMat, alphaInd_def, ha]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageLMat, alphaInd_def, ha]
      · simp [rkBugStageLMat, alphaInd_def, ha]
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, hj⟩, _⟩ => T.matrix i ⟨j, hj.trans i.2⟩) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugStageLMat]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageLMat, alphaInd_def, ha]
      · simp [rkBugStageLMat, alphaInd_def, ha]
    · by_cases ha : T.matrix i ⟨j, hj.trans i.2⟩ = 0
      · simp [rkBugStageLMat, alphaInd_def, ha]
      · simp [rkBugStageLMat, alphaInd_def, ha]

/-- Replacing `betaInd T j` by `T.weights j` in `rkBugFinalKMat` leaves its orthogonal column
range projector unchanged. -/
theorem rkBugFinalKMat_rangeProjector_eq_coeff [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    (rkBugFinalKMat T hr F t_k h X).rangeProjector =
      (Matrix.of fun row (col : Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ↦
        match col with
        | Sum.inl c => X.U row c
        | Sum.inr ⟨j, Sum.inl c⟩ =>
            (T.weights j • (rkBugStagesFactored T hr F t_k h X j).U) row c
        | Sum.inr ⟨j, Sum.inr c⟩ =>
            let Yj := rkBugStagesFactored T hr F t_k h X j
            let Fj := F (t_k + h * T.nodes j) Yj.toMatrix
            (T.weights j • (Fj * Yj.V)) row c).rangeProjector := by
  classical
  refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨j, _⟩ => if T.weights j = 0 then 0 else (T.weights j)⁻¹) ?_
    intro row col
    rcases col with c | ⟨j, c | c⟩
    · simp [rkBugFinalKMat]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalKMat, betaInd_def, hb]
      · simp [rkBugFinalKMat, betaInd_def, hb]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalKMat, betaInd_def, hb]
      · simp [rkBugFinalKMat, betaInd_def, hb]
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨j, _⟩ => T.weights j) ?_
    intro row col
    rcases col with c | ⟨j, c | c⟩
    · simp [rkBugFinalKMat]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalKMat, betaInd_def, hb]
      · simp [rkBugFinalKMat, betaInd_def, hb]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalKMat, betaInd_def, hb]
      · simp [rkBugFinalKMat, betaInd_def, hb]

/-- Replacing `betaInd T j` by `T.weights j` in `rkBugFinalLMat` leaves its orthogonal column
range projector unchanged. -/
theorem rkBugFinalLMat_rangeProjector_eq_coeff [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ)
    (X : FactoredState ι κ r) :
    (rkBugFinalLMat T hr F t_k h X).rangeProjector =
      (Matrix.of fun row (col : Fin r ⊕ (Fin s × (Fin r ⊕ Fin r))) ↦
        match col with
        | Sum.inl c => X.V row c
        | Sum.inr ⟨j, Sum.inl c⟩ =>
            (T.weights j • (rkBugStagesFactored T hr F t_k h X j).V) row c
        | Sum.inr ⟨j, Sum.inr c⟩ =>
            let Yj := rkBugStagesFactored T hr F t_k h X j
            let Fj := F (t_k + h * T.nodes j) Yj.toMatrix
            (T.weights j • (Fjᵀ * Yj.U)) row c).rangeProjector := by
  classical
  refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨j, _⟩ => if T.weights j = 0 then 0 else (T.weights j)⁻¹) ?_
    intro row col
    rcases col with c | ⟨j, c | c⟩
    · simp [rkBugFinalLMat]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalLMat, betaInd_def, hb]
      · simp [rkBugFinalLMat, betaInd_def, hb]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalLMat, betaInd_def, hb]
      · simp [rkBugFinalLMat, betaInd_def, hb]
  · refine range_mulVecLin_le_of_col_map _ _ id
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨j, _⟩ => T.weights j) ?_
    intro row col
    rcases col with c | ⟨j, c | c⟩
    · simp [rkBugFinalLMat]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalLMat, betaInd_def, hb]
      · simp [rkBugFinalLMat, betaInd_def, hb]
    · by_cases hb : T.weights j = 0
      · simp [rkBugFinalLMat, betaInd_def, hb]
      · simp [rkBugFinalLMat, betaInd_def, hb]

/-! #### Equivalence of Algorithm 1 and Algorithm 2 for Forward Euler -/

/-- For the 1-stage forward Euler tableau `forwardEulerTableau`, Algorithm 2 (`rkBugStep`)
coincides identically with Algorithm 1 (`eulerBugStep`). -/
theorem rkBugStep_forwardEulerTableau_eq_eulerBugStep [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    rkBugStep forwardEulerTableau hr F t_k h X = eulerBugStep hr F t_k h X := by
  rw [rkBugStep_eq_truncatedSVD, eulerBugStep_eq_truncatedSVD]
  congr 1
  rw [rkBugAugmentedStep_eq_rangeProjector, eulerBugAugmentedMatrix_eq_rangeProjector]
  have hrhs : X.toMatrix + h • ∑ i : Fin 1, forwardEulerTableau.weights i •
      F (t_k + h * forwardEulerTableau.nodes i)
        (rkBugStages forwardEulerTableau hr F t_k h X i) =
      X.toMatrix + h • F t_k X.toMatrix := by
    simp
  have hK_eq : (rkBugFinalKMat forwardEulerTableau hr F t_k h X).rangeProjector =
      (eulerBugKMat F t_k X).rangeProjector := by
    refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
    · refine range_mulVecLin_le_of_col_map _ _
        (fun col ↦ match col with
          | Sum.inl c => Sum.inl c
          | Sum.inr ⟨_, Sum.inl c⟩ => Sum.inl c
          | Sum.inr ⟨_, Sum.inr c⟩ => Sum.inr c) (fun _ ↦ 1) ?_
      intro row col
      rw [eulerBugKMat_def]
      rcases col with c | ⟨⟨j, hj⟩, c | c⟩
      · simp [rkBugFinalKMat]
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        classical simp [rkBugFinalKMat, betaInd_def]
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        classical simp [rkBugFinalKMat, betaInd_def]
    · refine range_mulVecLin_le_of_col_map _ _
        (fun col ↦ match col with
          | Sum.inl c => Sum.inl c
          | Sum.inr c => Sum.inr (0, Sum.inr c)) (fun _ ↦ 1) ?_
      intro row col
      rw [eulerBugKMat_def]
      rcases col with c | c
      · simp [rkBugFinalKMat]
      · classical simp [rkBugFinalKMat, betaInd_def]
  have hL_eq : (rkBugFinalLMat forwardEulerTableau hr F t_k h X).rangeProjector =
      (eulerBugLMat F t_k X).rangeProjector := by
    refine Matrix.rangeProjector_eq_of_range_eq (le_antisymm ?_ ?_)
    · refine range_mulVecLin_le_of_col_map _ _
        (fun col ↦ match col with
          | Sum.inl c => Sum.inl c
          | Sum.inr ⟨_, Sum.inl c⟩ => Sum.inl c
          | Sum.inr ⟨_, Sum.inr c⟩ => Sum.inr c) (fun _ ↦ 1) ?_
      intro row col
      rw [eulerBugLMat_def]
      rcases col with c | ⟨⟨j, hj⟩, c | c⟩
      · simp [rkBugFinalLMat]
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        classical simp [rkBugFinalLMat, betaInd_def]
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        classical simp [rkBugFinalLMat, betaInd_def]
    · refine range_mulVecLin_le_of_col_map _ _
        (fun col ↦ match col with
          | Sum.inl c => Sum.inl c
          | Sum.inr c => Sum.inr (0, Sum.inr c)) (fun _ ↦ 1) ?_
      intro row col
      rw [eulerBugLMat_def]
      rcases col with c | c
      · simp [rkBugFinalLMat]
      · classical simp [rkBugFinalLMat, betaInd_def]
  rw [hrhs, hK_eq, hL_eq]

/-! ### 2. Section 2.4: Augmented-Solution Rank Bounds (`2rs` and `2ri`) -/

private lemma rank_rangeProjector_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (K : Matrix m p ℝ) (M : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    (K.rangeProjector * M * Q).rank ≤ K.rank := by
  have h1 : (K.rangeProjector * M * Q).rank ≤ (K.rangeProjector * M).rank :=
    Matrix.rank_mul_le_left _ _
  have h2 : (K.rangeProjector * M).rank ≤ K.rangeProjector.rank :=
    Matrix.rank_mul_le_left _ _
  have h3 : K.rangeProjector.rank ≤ K.rank := by
    rw [← Matrix.orthoCols_mul_transpose K]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using K.orthoCols.rank_le_card_width)
  exact h1.trans (h2.trans h3)

/-- **Section 2.4 (final-step rank bound)**: the rank of the augmented solution
`Ŷ_{k+1}` is at most `2 * r * s` (`s ≥ 1`). -/
theorem rank_rkBugAugmentedStep_le [DecidableEq κ] {s r : ℕ} [NeZero s]
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    (rkBugAugmentedStep T hr F t_k h X).rank ≤ 2 * r * s := by
  rw [rkBugAugmentedStep_eq_rangeProjector]
  refine (rank_rangeProjector_mul_le _ _ _).trans ?_
  let K_red : Matrix ι ((Fin r ⊕ Fin r) ⊕ (Fin (s - 1) × (Fin r ⊕ Fin r))) ℝ :=
    Matrix.of fun row col ↦
      match col with
      | Sum.inl (Sum.inl c) => X.U row c
      | Sum.inl (Sum.inr c) =>
          let F0 := F (t_k + h * T.nodes 0) X.toMatrix
          (betaInd T 0 • (F0 * X.V)) row c
      | Sum.inr ⟨⟨j, hj⟩, side⟩ =>
          let idx : Fin s := ⟨j + 1, Nat.add_lt_of_lt_sub hj⟩
          match side with
          | Sum.inl c => (betaInd T idx • (rkBugStagesFactored T hr F t_k h X idx).U) row c
          | Sum.inr c =>
              let Yj := rkBugStagesFactored T hr F t_k h X idx
              let Fj := F (t_k + h * T.nodes idx) Yj.toMatrix
              (betaInd T idx • (Fj * Yj.V)) row c
  have hrange_le : LinearMap.range (rkBugFinalKMat T hr F t_k h X).mulVecLin ≤
      LinearMap.range K_red.mulVecLin := by
    refine range_mulVecLin_le_of_col_map _ K_red
      (fun col ↦ match col with
        | Sum.inl c => Sum.inl (Sum.inl c)
        | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
            if h0 : j = 0 then Sum.inl (Sum.inl c)
            else Sum.inr (⟨j - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h0) hj⟩,
              Sum.inl c)
        | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
            if h0 : j = 0 then Sum.inl (Sum.inr c)
            else Sum.inr (⟨j - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h0) hj⟩,
              Sum.inr c))
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, _⟩, Sum.inl _⟩ => if j = 0 then betaInd T 0 else 1
        | Sum.inr ⟨⟨j, _⟩, Sum.inr _⟩ => 1) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugFinalKMat, K_red]
    · by_cases hj0 : j = 0
      · subst hj0
        have hfin0 : (⟨0, hj⟩ : Fin s) = 0 := rfl
        simp [rkBugFinalKMat, K_red, hfin0]
      · have hidx : (⟨j - 1 + 1,
            Nat.add_lt_of_lt_sub (Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj0) hj)⟩ :
            Fin s) = ⟨j, hj⟩ := by ext; dsimp; omega
        simp [rkBugFinalKMat, K_red, hj0, hidx]
    · by_cases hj0 : j = 0
      · subst hj0
        have hfin0 : (⟨0, hj⟩ : Fin s) = 0 := rfl
        simp [rkBugFinalKMat, K_red, hfin0]
      · have hidx : (⟨j - 1 + 1,
            Nat.add_lt_of_lt_sub (Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hj0) hj)⟩ :
            Fin s) = ⟨j, hj⟩ := by ext; dsimp; omega
        simp [rkBugFinalKMat, K_red, hj0, hidx]
  have hrank_K : (rkBugFinalKMat T hr F t_k h X).rank ≤ K_red.rank :=
    Submodule.finrank_mono hrange_le
  refine hrank_K.trans (K_red.rank_le_card_width.trans ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  have hcard : (r + r) + (s - 1) * (r + r) = s * (r + r) := by
    calc (r + r) + (s - 1) * (r + r) = 1 * (r + r) + (s - 1) * (r + r) := by rw [one_mul]
      _ = (1 + (s - 1)) * (r + r) := by rw [← add_mul]
      _ = s * (r + r) := by rw [Nat.add_sub_of_le hs_pos]
  rw [hcard]
  linarith

/-- **Section 2.4 (internal-stage rank bound)**: for every stage `i : Fin s`, the rank of
`Ŷ_{(i+1)}` (where `i.1 + 1` is the 1-based stage index) is at most `2 * r * (i.1 + 1)`. -/
theorem rank_rkBugAugmentedStage_le [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) (i : Fin s) :
    (rkBugAugmentedStage T hr F t_k h X i).rank ≤ 2 * r * (i.1 + 1) := by
  by_cases hi : i.1 = 0
  · have haug0 : rkBugAugmentedStage T hr F t_k h X i = X.toMatrix := by
      unfold rkBugAugmentedStage rkBugStageAugFromPrev; simp [hi]
    rw [haug0, hi]
    exact X.rank_toMatrix_le.trans (by omega)
  · rw [rkBugAugmentedStage_eq_rangeProjector T hr F t_k h X hi]
    refine (rank_rangeProjector_mul_le _ _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    linarith

/-- **Section 2.4 (sharp internal-stage rank bound)**: for every stage `i : Fin s` with
`i.1 ≠ 0`, deduplicating `U_{(0)} = U_k` gives the sharp bound
`(rkBugAugmentedStage T hr F t_k h X i).rank ≤ 2 * r * i.1` (matching `2ri` in 1-based paper
indexing for `Ŷ_{(i+1)}`). -/
theorem rank_rkBugAugmentedStage_le_of_ne_zero [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r)
    {i : Fin s} (hi : i.1 ≠ 0) :
    (rkBugAugmentedStage T hr F t_k h X i).rank ≤ 2 * r * i.1 := by
  have : NeZero s := ⟨fun hs ↦ by subst hs; exact Fin.elim0 i⟩
  rw [rkBugAugmentedStage_eq_rangeProjector T hr F t_k h X hi]
  refine (rank_rangeProjector_mul_le _ _ _).trans ?_
  let K_red : Matrix ι ((Fin r ⊕ Fin r) ⊕ (Fin (i.1 - 1) × (Fin r ⊕ Fin r))) ℝ :=
    Matrix.of fun row col ↦
      match col with
      | Sum.inl (Sum.inl c) => X.U row c
      | Sum.inl (Sum.inr c) =>
          let F0 := F (t_k + h * T.nodes 0) X.toMatrix
          (alphaInd T i 0 • (F0 * X.V)) row c
      | Sum.inr ⟨⟨j, hj⟩, side⟩ =>
          let idx : Fin s := ⟨j + 1, by omega⟩
          match side with
          | Sum.inl c =>
              (alphaInd T i idx • (rkBugStagesFactored T hr F t_k h X idx).U) row c
          | Sum.inr c =>
              let Yj := rkBugStagesFactored T hr F t_k h X idx
              let Fj := F (t_k + h * T.nodes idx) Yj.toMatrix
              (alphaInd T i idx • (Fj * Yj.V)) row c
  have hrange_le :
      LinearMap.range (rkBugStageKMat T F t_k h X i
        (fun j _ ↦ rkBugStagesFactored T hr F t_k h X j)).mulVecLin ≤
        LinearMap.range K_red.mulVecLin := by
    refine range_mulVecLin_le_of_col_map _ K_red
      (fun col ↦ match col with
        | Sum.inl c => Sum.inl (Sum.inl c)
        | Sum.inr ⟨⟨j, hj⟩, Sum.inl c⟩ =>
            if h0 : j = 0 then Sum.inl (Sum.inl c)
            else Sum.inr (⟨j - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h0) hj⟩,
              Sum.inl c)
        | Sum.inr ⟨⟨j, hj⟩, Sum.inr c⟩ =>
            if h0 : j = 0 then Sum.inl (Sum.inr c)
            else Sum.inr (⟨j - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h0) hj⟩,
              Sum.inr c))
      (fun col ↦ match col with
        | Sum.inl _ => 1
        | Sum.inr ⟨⟨j, _⟩, Sum.inl _⟩ => if j = 0 then alphaInd T i 0 else 1
        | Sum.inr ⟨⟨j, _⟩, Sum.inr _⟩ => 1) ?_
    intro row col
    rcases col with c | ⟨⟨j, hj⟩, c | c⟩
    · simp [rkBugStageKMat, K_red]
    · by_cases hj0 : j = 0
      · subst hj0
        have hfin0 : (⟨0, hj.trans i.2⟩ : Fin s) = 0 := rfl
        simp [rkBugStageKMat, K_red, hfin0]
      · have hidx : (⟨j - 1 + 1, by omega⟩ : Fin s) = ⟨j, hj.trans i.2⟩ := by
          ext; dsimp; omega
        simp [rkBugStageKMat, K_red, hj0, hidx]
    · by_cases hj0 : j = 0
      · subst hj0
        have hfin0 : (⟨0, hj.trans i.2⟩ : Fin s) = 0 := rfl
        simp [rkBugStageKMat, K_red, hfin0]
      · have hidx : (⟨j - 1 + 1, by omega⟩ : Fin s) = ⟨j, hj.trans i.2⟩ := by
          ext; dsimp; omega
        simp [rkBugStageKMat, K_red, hj0, hidx]
  have hrank_K := Submodule.finrank_mono hrange_le
  refine hrank_K.trans (K_red.rank_le_card_width.trans ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hi_pos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi
  have hcard : (r + r) + (i.1 - 1) * (r + r) = i.1 * (r + r) := by
    calc (r + r) + (i.1 - 1) * (r + r) = 1 * (r + r) + (i.1 - 1) * (r + r) := by rw [one_mul]
      _ = (1 + (i.1 - 1)) * (r + r) := by rw [← add_mul]
      _ = i.1 * (r + r) := by rw [Nat.add_sub_of_le hi_pos]
  rw [hcard]
  linarith

/-! ### 3. Full-Rank Exact Recovery (`r = min(|ι|, |κ|)`) -/

private lemma exists_unitaryCols_mul_eq_of_card_eq {m : Type*} {r : ℕ} [Fintype m]
    (hm : Fintype.card m = r) {U : Matrix m (Fin r) ℝ} (hU : U.IsUnitaryCols)
    (y : m → ℝ) : ∃ w : Fin r → ℝ, U *ᵥ w = y := by
  classical
  let e : m ≃ Fin r := Fintype.equivFinOfCardEq hm
  let U_sq : Matrix m m ℝ := Matrix.of fun row (col : m) ↦ U row (e col)
  have hU_sq : U_sq.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff] at hU ⊢
    ext a b
    have hab := congr_fun₂ hU (e a) (e b)
    simpa [U_sq, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
  refine ⟨fun k ↦ (U_sqᵀ *ᵥ y) (e.symm k), ?_⟩
  have h1 : U *ᵥ (fun k ↦ (U_sqᵀ *ᵥ y) (e.symm k)) = U_sq *ᵥ (U_sqᵀ *ᵥ y) := by
    ext row
    simpa only [U_sq, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply] using
      (Equiv.sum_comp e (fun k ↦ U row k * (U_sqᵀ *ᵥ y) (e.symm k))).symm
  rw [h1, Matrix.mulVec_mulVec, hU_sq.mul_transpose_self, Matrix.one_mulVec]

private lemma rangeProjector_mul_eq_self_of_min_le {r : ℕ}
    (hmin : min (Fintype.card ι) (Fintype.card κ) ≤ r)
    {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    {p q : Type*} [Fintype p] [Fintype q]
    {K : Matrix ι p ℝ} {L : Matrix κ q ℝ}
    (hUK : LinearMap.range U.mulVecLin ≤ LinearMap.range K.mulVecLin)
    (hVL : LinearMap.range V.mulVecLin ≤ LinearMap.range L.mulVecLin)
    (Y : Matrix ι κ ℝ)
    (hYU : LinearMap.range Y.mulVecLin ≤ LinearMap.range U.mulVecLin)
    (hYV : LinearMap.range Yᵀ.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (W : Matrix ι κ ℝ)
    (hWU : Fintype.card ι = r → LinearMap.range (Wᵀ * U).mulVecLin ≤ LinearMap.range L.mulVecLin)
    (hWV : Fintype.card κ = r → LinearMap.range (W * V).mulVecLin ≤ LinearMap.range K.mulVecLin) :
    K.rangeProjector * (Y + W) * L.rangeProjector = Y + W := by
  classical
  have hY_left : K.rangeProjector * Y = Y :=
    Matrix.rangeProjector_mul_of_range_le (hYU.trans hUK)
  have hY_right : Y * L.rangeProjector = Y :=
    Matrix.mul_rangeProjector_of_range_transpose_le (hYV.trans hVL)
  have hY : K.rangeProjector * Y * L.rangeProjector = Y := by
    rw [hY_left, hY_right]
  have hW : K.rangeProjector * W * L.rangeProjector = W := by
    rcases min_le_iff.mp hmin with hι | hκ
    · have hcard : r = U.rank := by
        simpa using Matrix.IsOrthonormalRangeBasis.card_eq_rank ⟨hU, rfl⟩
      have hrι : Fintype.card ι = r := le_antisymm hι (hcard ▸ U.rank_le_card_height)
      have hU_top : LinearMap.range U.mulVecLin = ⊤ := by
        rw [eq_top_iff]; intro y _
        exact exists_unitaryCols_mul_eq_of_card_eq hrι hU y
      have hK_top : LinearMap.range K.mulVecLin = ⊤ := eq_top_iff.mpr (hU_top ▸ hUK)
      have hPK : K.rangeProjector = 1 := by
        rw [Matrix.rangeProjector_eq_of_range_eq (hK_top.trans
          (by rw [Matrix.mulVecLin_one, LinearMap.range_id])), Matrix.rangeProjector_one]
      have hW_range : LinearMap.range Wᵀ.mulVecLin ≤ LinearMap.range L.mulVecLin := by
        rintro _ ⟨y, rfl⟩
        obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrι hU y
        rw [← hw]
        exact hWU hrι ⟨w, (Matrix.mulVec_mulVec w Wᵀ U).symm⟩
      rw [hPK, Matrix.one_mul, Matrix.mul_rangeProjector_of_range_transpose_le hW_range]
    · have hcard : r = V.rank := by
        simpa using Matrix.IsOrthonormalRangeBasis.card_eq_rank ⟨hV, rfl⟩
      have hrκ : Fintype.card κ = r := le_antisymm hκ (hcard ▸ V.rank_le_card_height)
      have hV_top : LinearMap.range V.mulVecLin = ⊤ := by
        rw [eq_top_iff]; intro y _
        exact exists_unitaryCols_mul_eq_of_card_eq hrκ hV y
      have hL_top : LinearMap.range L.mulVecLin = ⊤ := eq_top_iff.mpr (hV_top ▸ hVL)
      have hPL : L.rangeProjector = 1 := by
        rw [Matrix.rangeProjector_eq_of_range_eq (hL_top.trans
          (by rw [Matrix.mulVecLin_one, LinearMap.range_id])), Matrix.rangeProjector_one]
      have hW_range : LinearMap.range W.mulVecLin ≤ LinearMap.range K.mulVecLin := by
        rintro _ ⟨y, rfl⟩
        obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrκ hV y
        rw [← hw]
        exact hWV hrκ ⟨w, (Matrix.mulVec_mulVec w W V).symm⟩
      rw [hPL, Matrix.mul_one, Matrix.rangeProjector_mul_of_range_le hW_range]
  rw [Matrix.mul_add, Matrix.add_mul, hY, hW]

private lemma range_toMatrix_le_U {r : ℕ} (X : FactoredState ι κ r) :
    LinearMap.range X.toMatrix.mulVecLin ≤ LinearMap.range X.U.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  refine ⟨(X.S * X.Vᵀ) *ᵥ v, ?_⟩
  rw [FactoredState.toMatrix_def, Matrix.mul_assoc, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

private lemma range_toMatrix_transpose_le_V {r : ℕ} (X : FactoredState ι κ r) :
    LinearMap.range X.toMatrixᵀ.mulVecLin ≤ LinearMap.range X.V.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  refine ⟨(X.Sᵀ * X.Uᵀ) *ᵥ v, ?_⟩
  rw [FactoredState.toMatrix_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Full-rank recovery (Section 2.2 / `\label{theo:T2}`, stage level)**: when
`r = min(|ι|, |κ|)`, every internal stage `Y_{(i)}` of the explicit Runge–Kutta BUG integrator
equals the unprojected Runge–Kutta stage `T.explicitStagesNonauto F t_k h X.toMatrix i`. -/
theorem rkBugStages_eq_explicitStagesNonauto_of_min_le [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r = min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) (i : Fin s) :
    rkBugStages T hr.le F t_k h X i = T.explicitStagesNonauto F t_k h X.toMatrix i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have : NeZero s := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
      have hfin0 : (⟨0, hn⟩ : Fin s) = 0 := rfl
      rw [hfin0, rkBugStages_zero, T.explicitStagesNonauto_zero]
    · rw [rkBugStages_of_ne_zero T hr.le F t_k h X hn0,
        Matrix.truncatedSVD_eq_self_of_min_le (hr := (min_comm _ _).trans_le hr.ge),
        rkBugAugmentedStage_eq_rangeProjector T hr.le F t_k h X hn0,
        T.explicitStagesNonauto_apply]
      have hsum :
          (∑ j : Fin s,
            if j.1 < n then
              T.matrix ⟨n, hn⟩ j • F (t_k + h * T.nodes j) (rkBugStages T hr.le F t_k h X j)
            else 0) =
          ∑ j : Fin s,
            if j.1 < n then
              T.matrix ⟨n, hn⟩ j • F (t_k + h * T.nodes j)
                (T.explicitStagesNonauto F t_k h X.toMatrix j)
            else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rw [ih j.1 hj j.2]
        · rfl
      rw [hsum]
      set W : Matrix ι κ ℝ := h • ∑ j : Fin s,
        if j.1 < n then
          T.matrix ⟨n, hn⟩ j •
            F (t_k + h * T.nodes j) (T.explicitStagesNonauto F t_k h X.toMatrix j)
        else 0
      refine rangeProjector_mul_eq_self_of_min_le hr.ge X.U_unitary X.V_unitary
        (range_U_le_rkBugStageKMat T hr.le F t_k h X ⟨n, hn⟩)
        (range_V_le_rkBugStageLMat T hr.le F t_k h X ⟨n, hn⟩)
        X.toMatrix (range_toMatrix_le_U X) (range_toMatrix_transpose_le_V X) W ?_ ?_
      · intro hrι
        rintro _ ⟨v, rfl⟩
        dsimp only [W]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        refine Submodule.smul_mem _ _ ?_
        rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.sum_mulVec]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs with hj
        · by_cases ha : T.matrix ⟨n, hn⟩ j = 0
          · simp [ha]
          · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mulVec]
            refine Submodule.smul_mem _ _ ?_
            have hcol := (range_prev_le_rkBugStageLMat T hr.le F t_k h X (i := ⟨n, hn⟩) hj ha).2
            rw [ih j.1 hj j.2] at hcol
            obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrι
              (rkBugStagesFactored T hr.le F t_k h X j).U_unitary (X.U *ᵥ v)
            rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
            exact hcol ⟨w, rfl⟩
        · simp
      · intro hrκ
        rintro _ ⟨v, rfl⟩
        dsimp only [W]
        rw [Matrix.smul_mul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        refine Submodule.smul_mem _ _ ?_
        rw [Matrix.sum_mul, Matrix.sum_mulVec]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs with hj
        · by_cases ha : T.matrix ⟨n, hn⟩ j = 0
          · simp [ha]
          · rw [Matrix.smul_mul, Matrix.smul_mulVec]
            refine Submodule.smul_mem _ _ ?_
            have hcol := (range_prev_le_rkBugStageKMat T hr.le F t_k h X (i := ⟨n, hn⟩) hj ha).2
            rw [ih j.1 hj j.2] at hcol
            obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrκ
              (rkBugStagesFactored T hr.le F t_k h X j).V_unitary (X.V *ᵥ v)
            rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
            exact hcol ⟨w, rfl⟩
        · simp

/-- **Full-rank recovery (Section 2.2 / `\label{theo:T2}`, one-step level)**: when
`r = min(|ι|, |κ|)`, one step of the explicit Runge–Kutta BUG integrator coincides identically with
the standard explicit Runge–Kutta step `T.explicitStepNonauto F t_k h X.toMatrix`. -/
theorem rkBugStep_eq_explicitStepNonauto_of_min_le [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r = min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    rkBugStep T hr.le F t_k h X = T.explicitStepNonauto F t_k h X.toMatrix := by
  rw [rkBugStep_eq_truncatedSVD T hr.le F t_k h X,
    Matrix.truncatedSVD_eq_self_of_min_le (hr := (min_comm _ _).trans_le hr.ge),
    rkBugAugmentedStep_eq_rangeProjector, T.explicitStepNonauto_eq_add_smul]
  have hstages :
      (∑ i : Fin s, T.weights i • F (t_k + h * T.nodes i) (rkBugStages T hr.le F t_k h X i)) =
      ∑ i : Fin s, T.weights i •
        F (t_k + h * T.nodes i) (T.explicitStagesNonauto F t_k h X.toMatrix i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [rkBugStages_eq_explicitStagesNonauto_of_min_le T hr F t_k h X i]
  rw [hstages]
  set W : Matrix ι κ ℝ := h • ∑ i : Fin s,
    T.weights i • F (t_k + h * T.nodes i) (T.explicitStagesNonauto F t_k h X.toMatrix i)
  refine rangeProjector_mul_eq_self_of_min_le hr.ge X.U_unitary X.V_unitary
    (range_U_le_rkBugFinalKMat T hr.le F t_k h X)
    (range_V_le_rkBugFinalLMat T hr.le F t_k h X)
    X.toMatrix (range_toMatrix_le_U X) (range_toMatrix_transpose_le_V X) W ?_ ?_
  · intro hrι
    rintro _ ⟨v, rfl⟩
    dsimp only [W]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hb : T.weights i = 0
    · simp [hb]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mulVec]
      refine Submodule.smul_mem _ _ ?_
      have hcol := (range_stage_le_rkBugFinalLMat T hr.le F t_k h X hb).2
      rw [rkBugStages_eq_explicitStagesNonauto_of_min_le T hr F t_k h X i] at hcol
      obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrι
        (rkBugStagesFactored T hr.le F t_k h X i).U_unitary (X.U *ᵥ v)
      rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
      exact hcol ⟨w, rfl⟩
  · intro hrκ
    rintro _ ⟨v, rfl⟩
    dsimp only [W]
    rw [Matrix.smul_mul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    rw [Matrix.sum_mul, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hb : T.weights i = 0
    · simp [hb]
    · rw [Matrix.smul_mul, Matrix.smul_mulVec]
      refine Submodule.smul_mem _ _ ?_
      have hcol := (range_stage_le_rkBugFinalKMat T hr.le F t_k h X hb).2
      rw [rkBugStages_eq_explicitStagesNonauto_of_min_le T hr F t_k h X i] at hcol
      obtain ⟨w, hw⟩ := exists_unitaryCols_mul_eq_of_card_eq hrκ
        (rkBugStagesFactored T hr.le F t_k h X i).V_unitary (X.V *ᵥ v)
      rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
      exact hcol ⟨w, rfl⟩

/-- **Full-rank recovery (Section 2.2 / `\label{theo:T2}`, multi-step rollout)**: when
`r = min(|ι|, |κ|)`, the `k`-th iterate of the Runge–Kutta BUG rollout equals the `k`-th iterate of
the standard explicit Runge–Kutta method. -/
theorem rkBugRollout_eq_explicitRollout_of_min_le [DecidableEq κ] {s r : ℕ}
    (T : ButcherTableau s) (hr : r = min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) (k : ℕ) :
    (rkBugRollout T hr.le F h X₀ k).toMatrix =
      Nat.rec X₀.toMatrix (fun j prev ↦ T.explicitStepNonauto F ((j : ℝ) * h) h prev) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rkBugRollout_succ]
    change rkBugStep T hr.le F ((k : ℝ) * h) h (rkBugRollout T hr.le F h X₀ k) = _
    rw [rkBugStep_eq_explicitStepNonauto_of_min_le T hr, ih]

end ExplicitRKBUG

/-! ### 4. Appendix A: Canonical Explicit Runge–Kutta BUG Methods -/

section AppendixA

open NumericalAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Appendix A.1: Forward Euler BUG step (order `p = 1`). -/
noncomputable def rkBugForwardEuler {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep forwardEulerTableau hr F t_k h X

/-- Appendix A.2: Explicit midpoint BUG step (order `p = 2`). -/
noncomputable def rkBugExplicitMidpoint {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep explicitMidpointTableau hr F t_k h X

/-- Appendix A.3: Two-stage Heun BUG step (order `p = 2`). -/
noncomputable def rkBugHeun {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep heunTableau hr F t_k h X

/-- Appendix A.4: Third-order SSP Runge–Kutta BUG step (order `p = 3`). -/
noncomputable def rkBugSSPRK3 {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep shuOsherRK3Tableau hr F t_k h X

/-- Appendix A.5: Heun's third-order Runge–Kutta BUG step (order `p = 3`). -/
noncomputable def rkBugHeunRK3 {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep heunRK3Tableau hr F t_k h X

/-- Appendix A.6: Classic four-stage Runge–Kutta BUG step (order `p = 4`). -/
noncomputable def rkBugClassicRK4 {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  rkBugStep classicRK4Tableau hr F t_k h X

/-- Summary of explicitness, stage-abscissa bounds in `[0, 1]`, and exact Butcher orders `1..4`
for the six canonical Runge–Kutta methods in Appendix A. -/
theorem appendixA_tableaus_orders :
    (forwardEulerTableau.IsExplicit ∧ forwardEulerTableau.HasFaaButcherOrder 1 ∧
      ∀ i, forwardEulerTableau.nodes i ∈ Set.Icc 0 1) ∧
    (explicitMidpointTableau.IsExplicit ∧ explicitMidpointTableau.HasFaaButcherOrder 2 ∧
      ∀ i, explicitMidpointTableau.nodes i ∈ Set.Icc 0 1) ∧
    (heunTableau.IsExplicit ∧ heunTableau.HasFaaButcherOrder 2 ∧
      ∀ i, heunTableau.nodes i ∈ Set.Icc 0 1) ∧
    (shuOsherRK3Tableau.IsExplicit ∧ shuOsherRK3Tableau.HasFaaButcherOrder 3 ∧
      ∀ i, shuOsherRK3Tableau.nodes i ∈ Set.Icc 0 1) ∧
    (heunRK3Tableau.IsExplicit ∧ heunRK3Tableau.HasFaaButcherOrder 3 ∧
      ∀ i, heunRK3Tableau.nodes i ∈ Set.Icc 0 1) ∧
    (classicRK4Tableau.IsExplicit ∧ classicRK4Tableau.HasFaaButcherOrder 4 ∧
      ∀ i, classicRK4Tableau.nodes i ∈ Set.Icc 0 1) := by
  exact
    ⟨⟨forwardEulerTableau_isExplicit, forwardEulerTableau_hasFaaButcherOrder_one,
        forwardEulerTableau_nodes_mem_Icc⟩,
     ⟨explicitMidpointTableau_isExplicit, explicitMidpointTableau_hasFaaButcherOrder_two,
        explicitMidpointTableau_nodes_mem_Icc⟩,
     ⟨heunTableau_isExplicit, heunTableau_hasFaaButcherOrder_two,
        heunTableau_nodes_mem_Icc⟩,
     ⟨shuOsherRK3Tableau_isExplicit, shuOsherRK3Tableau_hasFaaButcherOrder_three,
        shuOsherRK3Tableau_nodes_mem_Icc⟩,
     ⟨heunRK3Tableau_isExplicit, heunRK3Tableau_hasFaaButcherOrder_three,
        heunRK3Tableau_nodes_mem_Icc⟩,
     ⟨classicRK4Tableau_isExplicit, classicRK4Tableau_hasFaaButcherOrder_four,
        classicRK4Tableau_nodes_mem_Icc⟩⟩

end AppendixA

end Papers.arxiv_2502_07040
