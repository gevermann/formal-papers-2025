module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.Riccati

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Convexity and Strict Coercivity for Discrete-Time LQ Optimal Control

Non-negativity of the zero-initial-state cost under open-loop solvability, convexity of the
cost functional $u \mapsto J(x_0, u)$, and unique regular Riccati solvability, existence of a
canonical closed-loop optimal strategy, and unique open-loop solvability under uniform coercivity
$J(0, u) \ge \alpha \sum_{t=0}^{N-1} |u_t|^2$ (`arXiv:2502.11415v1`, Section II, Lemma 3).

## Main declarations

- `LQSystem.zeroInit_cost_nonneg_of_openLoopSolvable`: Lemma 3 (1).
- `LQSystem.convexOn_cost_of_zeroInit_nonneg`: Lemma 3 (2).
- `LQSystem.coercive_riccati_unique_solvable`: Lemma 3 (3).

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section II:
- Lemma 3 (1)–(3): `LQSystem.zeroInit_cost_nonneg_of_openLoopSolvable`,
  `LQSystem.convexOn_cost_of_zeroInit_nonneg`, `LQSystem.coercive_riccati_unique_solvable`.

## Formalization notes

In Lemma 3 (3), discrete-time closed-loop optimal gains $K^*$ need not be unique when the state
transition collapses the state space; see `coercNonUniqueSys` in
`Papers/arxiv_2502_11415/Examples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section MatrixHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  exact ⟨Matrix.isHermitian_iff_isSymm.mpr hS, fun x hx ↦ by simpa using h x hx⟩

private lemma range_mulVecLin_le_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    {R : Matrix m m ℝ} (hR : R.PosDef) (M : Matrix m n ℝ) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range R.mulVecLin := by
  classical
  rintro _ ⟨x, rfl⟩
  refine ⟨(R⁻¹ * M) *ᵥ x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit), Matrix.one_mul]

end MatrixHelpers

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

private lemma costBilinear_smul_right (sys : LQSystem n m N) (x₀ : n → ℝ)
    (u w : ℕ → m → ℝ) (c : ℝ) :
    sys.costBilinear x₀ u (c • w) = c * sys.costBilinear x₀ u w := by
  have htr : ∀ t, sys.stateTraj 0 (c • w) t = c • sys.stateTraj 0 w t := by
    intro t
    have h := sys.stateTraj_smul c 0 w t
    simpa using h
  simp only [costBilinear_def, htr, Pi.smul_apply, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- **Lemma 3 (2)**: If $J(0, u) \ge 0$ for all $u$, then $u \mapsto J(x_0, u)$ is
convex on the space of controls for every initial state $x_0$. -/
theorem convexOn_cost_of_zeroInit_nonneg (sys : LQSystem n m N)
    (hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u) (x₀ : n → ℝ) :
    ConvexOn ℝ Set.univ (sys.cost x₀) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • u + b • v = v + a • (u - v) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ext t i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h1 := sys.cost_add_eq x₀ v (u - v)
  have hvu : v + (u - v) = u := add_sub_cancel v u
  rw [hvu] at h1
  rw [hcomb, sys.cost_add_eq, sys.costBilinear_smul_right, sys.cost_zero_smul]
  have hb_eq : b = 1 - a := by linarith
  have hquad_nonneg : 0 ≤ a * b * sys.cost 0 (u - v) :=
    mul_nonneg (mul_nonneg ha hb) (hnonneg (u - v))
  rw [hb_eq] at hquad_nonneg
  have ha1 := congrArg (a * ·) h1
  have hbv := congrArg (· * sys.cost x₀ v) hb_eq
  ring_nf at ha1 hbv hquad_nonneg
  simp only [smul_eq_mul]
  linarith

/-- **Lemma 3 (3)**: Under uniform coercivity
$J(0, u) \ge \alpha \sum_{t=0}^{N-1} |u_t|^2$ ($\alpha > 0$), the backward Riccati sequence
$P_t$ is the unique regular solution of the Riccati equation and satisfies $\hat{R}_t \ge \alpha I$,
the canonical feedback pair $(K^*, 0)$ with
$K^*_t = -\hat{R}_t^{-1}(B_t^\top P_{t+1} A_t + S_t)$ is closed-loop optimal, and Problem (LQ) is
uniquely open-loop solvable with unique open-loop optimal control $u^*_t = K^*_t x^*_t$. (In
discrete time, the closed-loop optimal gain $K^*$ itself need not be unique; see
`coercNonUniqueSys` in `Examples.lean`.) -/
theorem coercive_riccati_unique_solvable [DecidableEq m] (sys : LQSystem n m N) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ u : ℕ → m → ℝ, α * (∑ t ∈ Finset.range N, u t ⬝ᵥ u t) ≤ sys.cost 0 u) :
    sys.IsRegularRiccatiSol sys.riccatiBackwardSeq ∧
    (∀ t < N,
      (sys.riccatiRhat sys.riccatiBackwardSeq t - α • (1 : Matrix m m ℝ)).PosSemidef ∧
      (sys.riccatiRhat sys.riccatiBackwardSeq t).PosDef) ∧
    (∀ P' : ℕ → Matrix n n ℝ, sys.IsRegularRiccatiSol P' →
      ∀ t ≤ N, P' t = sys.riccatiBackwardSeq t) ∧
    (let Kstar : ℕ → Matrix m n ℝ := fun t ↦
      -(sys.riccatiRhat sys.riccatiBackwardSeq t)⁻¹ *
        sys.riccatiCross sys.riccatiBackwardSeq t
     sys.IsClosedLoopOptimal Kstar 0 ∧
     sys.IsUniquelyOpenLoopSolvable ∧
     ∀ x₀ : n → ℝ, sys.IsOpenLoopOptimal x₀ (sys.closedLoopControl Kstar 0 x₀)) := by
  classical
  set P := sys.riccatiBackwardSeq
  have hPsymm := sys.isSymm_riccatiBackwardSeq
  have hPstep : ∀ t < N, P t = sys.riccatiOp P t := fun t ht ↦ sys.riccatiBackwardSeq_step ht
  have hdown : ∀ k ≤ N, ∀ t, N - k ≤ t → t < N →
      (sys.riccatiRhat P t - α • (1 : Matrix m m ℝ)).PosSemidef ∧
      (sys.riccatiRhat P t).PosDef := by
    intro k hk
    induction k with
    | zero => intro t ht1 ht2; omega
    | succ k ih =>
      intro t ht1 ht2
      by_cases hteq : t = N - (k + 1)
      · subst hteq
        set t₀ := N - (k + 1)
        have hRhat_symm : (sys.riccatiRhat P t₀).IsSymm :=
          sys.isSymm_riccatiRhat ht2 (hPsymm (t₀ + 1) (by omega))
        have hdiff_symm : (sys.riccatiRhat P t₀ - α • (1 : Matrix m m ℝ)).IsSymm :=
          hRhat_symm.sub (Matrix.isSymm_one.smul α)
        have hquad_ge : ∀ w : m → ℝ, α * (w ⬝ᵥ w) ≤ w ⬝ᵥ (sys.riccatiRhat P t₀ *ᵥ w) := by
          intro w
          rcases sys.exists_single_step_riccati_cost hPsymm sys.riccatiBackwardSeq_end ht2
            (fun s hs1 hs2 ↦ ⟨hPstep s hs2,
              range_mulVecLin_le_of_posDef (ih (by omega) s (by omega) hs2).2 _⟩) w
            with ⟨u', _, hxu_at_u, hcost_u'⟩
          have hnorm_ge : w ⬝ᵥ w ≤ ∑ s ∈ Finset.range N, u' s ⬝ᵥ u' s := by
            have hmem : t₀ ∈ Finset.range N := Finset.mem_range.mpr ht2
            have hle := Finset.single_le_sum (f := fun s ↦ u' s ⬝ᵥ u' s)
              (fun s _ ↦ dotProduct_self_star_nonneg (u' s)) hmem
            simpa [hxu_at_u] using hle
          have hc := hcoerc u'
          rw [hcost_u'] at hc
          exact le_trans (mul_le_mul_of_nonneg_left hnorm_ge hα.le) hc
        refine ⟨?_, ?_⟩
        · refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg hdiff_symm fun w ↦ ?_
          rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul]
          linarith [hquad_ge w]
        · refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos hRhat_symm fun w hw ↦ ?_
          have hww : 0 < w ⬝ᵥ w := by
            by_contra hle
            push Not at hle
            have h0 : w ⬝ᵥ w = 0 := le_antisymm hle (dotProduct_self_star_nonneg w)
            exact hw ((dotProduct_self_eq_zero).mp h0)
          exact lt_of_lt_of_le (mul_pos hα hww) (hquad_ge w)
      · exact ih (by omega) t (by omega) ht2
  have hRhat_info : ∀ t < N,
      (sys.riccatiRhat P t - α • (1 : Matrix m m ℝ)).PosSemidef ∧
      (sys.riccatiRhat P t).PosDef := fun t ht ↦ hdown N (le_refl N) t (by omega) ht
  have hreg : sys.IsRegularRiccatiSol P := by
    refine ⟨hPsymm, sys.riccatiBackwardSeq_end, fun t ht ↦ ?_⟩
    have hpd := (hRhat_info t ht).2
    exact ⟨hPstep t ht, hpd.posSemidef, range_mulVecLin_le_of_posDef hpd _⟩
  have huniq_P : ∀ P' : ℕ → Matrix n n ℝ, sys.IsRegularRiccatiSol P' →
      ∀ t ≤ N, P' t = P t := by
    intro P' hreg' t ht
    have hdown' : ∀ k ≤ N, P' (N - k) = P (N - k) := by
      intro k hk
      induction k with
      | zero => simp [hreg'.2.1, P, sys.riccatiBackwardSeq_end]
      | succ k ih =>
        have hlt : N - (k + 1) < N := by omega
        have hsucc : N - (k + 1) + 1 = N - k := by omega
        rw [(hreg'.2.2 _ hlt).1, hPstep _ hlt, riccatiOp_def, riccatiOp_def,
          riccatiCross_def, riccatiCross_def, riccatiRhat_def, riccatiRhat_def, hsucc,
          ih (by omega)]
    have hsub : N - (N - t) = t := Nat.sub_sub_self ht
    rw [← hsub]
    exact hdown' (N - t) (Nat.sub_le N t)
  set Kstar : ℕ → Matrix m n ℝ := fun t ↦
    -(sys.riccatiRhat P t)⁻¹ * sys.riccatiCross P t
  have hKstar_eq : ∀ t < N, Kstar t = sys.riccatiKhat P t := by
    intro t ht
    simp [Kstar, riccatiKhat_def, Matrix.hermitianPseudoInverse_of_posDef (hRhat_info t ht).2]
  have hcl_res := sys.closedLoopSolvable_of_riccati hreg 0 0
  have hK_congr : ∀ x₀ : n → ℝ, ∀ t ≤ N,
      sys.closedLoopTraj Kstar 0 x₀ t = sys.closedLoopTraj (sys.riccatiKhat P) 0 x₀ t := by
    intro x₀ t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have htN : t < N := by omega
      simp [closedLoopTraj_succ, ih (by omega), hKstar_eq t htN]
  have hctrl_congr : ∀ x₀ : n → ℝ, ∀ t < N,
      sys.closedLoopControl Kstar 0 x₀ t =
        sys.closedLoopControl (sys.riccatiKhat P) 0 x₀ t := by
    intro x₀ t ht
    simp [closedLoopControl_def, hKstar_eq t ht, hK_congr x₀ t (by omega)]
  have hop_kstar : ∀ x₀ : n → ℝ,
      sys.IsOpenLoopOptimal x₀ (sys.closedLoopControl Kstar 0 x₀) := by
    intro x₀ u
    have hop_khat := (sys.isClosedLoopOptimal_iff_forall_control _ _).mp hcl_res.1 x₀ u
    have hcost_eq : sys.cost x₀ (sys.closedLoopControl Kstar 0 x₀) =
        sys.cost x₀ (sys.closedLoopControl (fun t ↦ sys.riccatiKhat P t +
          (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *
            (0 : Matrix m n ℝ))
          (fun t ↦ (1 - (sys.riccatiRhat P t).hermitianPseudoInverse *
            sys.riccatiRhat P t) *ᵥ (0 : m → ℝ)) x₀) := by
      refine sys.cost_congr x₀ fun t ht ↦ ?_
      simp only [Matrix.mul_zero, add_zero, Matrix.mulVec_zero]
      exact hctrl_congr x₀ t ht
    rw [hcost_eq]
    exact hop_khat
  have huniq_ol : sys.IsUniquelyOpenLoopSolvable := by
    refine ⟨fun x₀ ↦ ⟨sys.closedLoopControl Kstar 0 x₀, hop_kstar x₀⟩,
      fun x₀ u₁ u₂ hu₁ hu₂ t ht ↦ ?_⟩
    have h1 := hu₁ u₂
    have h2 := hu₂ u₁
    have hmid := hu₁ ((1 / 2 : ℝ) • (u₁ + u₂))
    have hquad := sys.cost_add_eq x₀ u₁ (u₂ - u₁)
    have hsum : u₁ + (u₂ - u₁) = u₂ := add_sub_cancel u₁ u₂
    rw [hsum] at hquad
    have hhalf : (1 / 2 : ℝ) • (u₁ + u₂) = u₁ + (1 / 2 : ℝ) • (u₂ - u₁) := by
      ext s j; simp [smul_eq_mul]; ring
    rw [hhalf, sys.cost_add_eq, sys.costBilinear_smul_right, sys.cost_zero_smul] at hmid
    have hcost0_le : sys.cost 0 (u₂ - u₁) ≤ 0 := by linarith
    have hc := hcoerc (u₂ - u₁)
    have hsum_le : ∑ s ∈ Finset.range N, (u₂ - u₁) s ⬝ᵥ (u₂ - u₁) s ≤ 0 := by
      nlinarith
    have hmem : t ∈ Finset.range N := Finset.mem_range.mpr ht
    have hterm_nonneg : ∀ s ∈ Finset.range N, 0 ≤ (u₂ - u₁) s ⬝ᵥ (u₂ - u₁) s :=
      fun s _ ↦ dotProduct_self_star_nonneg _
    have hterm0 : (u₂ - u₁) t ⬝ᵥ (u₂ - u₁) t = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum hterm_nonneg hmem) hsum_le)
        (dotProduct_self_star_nonneg _)
    have hdiff0 : u₂ t - u₁ t = 0 := (dotProduct_self_eq_zero).mp hterm0
    exact (sub_eq_zero.mp hdiff0).symm
  exact ⟨hreg, hRhat_info, huniq_P,
    (sys.isClosedLoopOptimal_iff_forall_control Kstar 0).mpr hop_kstar, huniq_ol, hop_kstar⟩

end LQSystem

end Papers.arxiv_2502_11415
