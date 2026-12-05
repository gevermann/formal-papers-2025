module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import Papers.arxiv_2511_19336.BoundaryLayer

/-!
# Reduced-System Stability and Closed-Loop Stability Theorem (`arXiv:2511.19336`)

Global exponential stability of the idealized reduced-order closed-loop system (Section 4.2) and
composite two-timescale Lyapunov analysis proving global exponential stability of the interconnected
plant–optimizer closed-loop system under convexity of `X` and Lipschitz regularity of `zStar`
(Theorem 1 and Section 4.3 of `arXiv:2511.19336`).

## Main declarations

- `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_reducedSystem`: discrete-time global
  exponential stability of `xStar` under the idealized reduced-order closed-loop map
  `x ↦ reducedMap f xiEq x (horizonProj (zStar x)) δ` for all `δ ∈ Ioo 0 δbar₃`.
- `Papers.arxiv_2511_19336.th_main`,
  `Papers.arxiv_2511_19336.th_main_univ`: global exponential stability of
  `closedLoopEquilibrium xiEq zStar xStar` under `closedLoopStep f g A δ` on
  `closedLoopDomain X Xi Z` for all sufficiently small `δ > 0`, assuming Lipschitz continuity of
  `zStar` on `X` and convexity of `X` (without assuming `gradG 0 = 0`).

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 4.2, `\eqref{eq:reduced_system}`:
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_reducedSystem`.
- Section 3.2, Theorem 1, and
  Section 4.3: `Papers.arxiv_2511_19336.th_main`,
  `Papers.arxiv_2511_19336.th_main_univ`.

## Formalization Notes

- Theorem 1 states global exponential stability under Assumptions 1–4 without
  requiring Lipschitz continuity of the MPC solution map `zStar` (mentioned qualitatively in
  Section 4.3) or convexity of the slow state domain `X`. Counterexamples demonstrating failure of
  closed-loop exponential stability without either hypothesis are formalized in
  `ClosedLoopWitnesses.lean`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

section ReducedSystemStability

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {W : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradW : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {xStar : EuclideanSpace ℝ (Fin n)}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ δbar₃ c₁ c₂ c₃ c₄ LfR : ℝ}

/-- Idealized reduced-order closed-loop map `x ↦ reducedMap f xiEq x (horizonProj (zStar x)) δ`
is discrete-time globally exponentially stable at `xStar` on `X` for every `δ ∈ Ioo 0 δbar₃`. -/
theorem isDiscreteGloballyExpStableIn_reducedSystem
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) δbar₃) :
    Dynamics.IsDiscreteGloballyExpStableIn
      (fun x ↦ reducedMap f xiEq x (horizonProj (zStar x)) δ) X xStar := by
  refine Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov (V := W)
    hRed.2.2.1 hRed.2.2.2.1 (mul_pos hδ.1 hRed.2.2.2.2.1) ?_
    (fun x hx ↦ (hRed.2.2.2.2.2.2.2.2.2.1 x hx).1)
    (fun x hx ↦ (hRed.2.2.2.2.2.2.2.2.2.1 x hx).2)
    (fun x hx ↦ by
      have hdec := hRed.2.2.2.2.2.2.2.2.2.2.1 δ hδ x hx
      simpa only [mul_assoc, neg_mul] using hdec)
  intro x hx
  have hz : zStar x ∈ Z := hOpt.2.2.2.2.2.2.1 x hx
  have hu : horizonProj (zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar x) hz
  have hxi : xiEq x (horizonProj (zStar x)) ∈ Xi := hFast.2.2.2.2.2.2.1 x hx _ hu
  rw [reducedMap_def]
  exact hPlant.2.2.2.1 x hx _ hxi _ hu δ hδ.1

end ReducedSystemStability

section MainTheorem

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {W : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradW : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {xStar : EuclideanSpace ℝ (Fin n)}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ δbar₃ c₁ c₂ c₃ c₄ LfR Lz : ℝ}

private noncomputable def errorCoord
    (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))
    (w : ClosedLoopState n p T m) : BoundaryLayerError p T m :=
  mkBoundaryLayerError (clFast w - xiEq (clSlow w) (horizonProj (clOpt w)))
    (clOpt w - zStar (clSlow w))

private lemma errorCoord_norm_sq
    (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))
    (w : ClosedLoopState n p T m) :
    ‖errorCoord xiEq zStar w‖ ^ 2 =
      ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 +
        ‖clOpt w - zStar (clSlow w)‖ ^ 2 := by
  dsimp [errorCoord]
  exact norm_sq_mkBoundaryLayerError _ _

private lemma closedLoopDomain_invariant
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {δ : ℝ} (hδ : 0 < δ) {w : ClosedLoopState n p T m}
    (hw : w ∈ closedLoopDomain X Xi Z) :
    closedLoopStep f g A δ w ∈ closedLoopDomain X Xi Z := by
  rw [mem_closedLoopDomain_iff] at hw ⊢
  obtain ⟨hx, hξ, hz⟩ := hw
  have hu : horizonProj (clOpt w) ∈ Uset := hOpt.2.2.2.2.2.1 (clOpt w) hz
  refine ⟨?_, ?_, ?_⟩
  · rw [clSlow_closedLoopStep]
    exact hPlant.2.2.2.1 (clSlow w) hx (clFast w) hξ (horizonProj (clOpt w)) hu δ hδ
  · rw [clFast_closedLoopStep]
    exact hPlant.2.2.2.2.1 (clFast w) hξ (clSlow w) hx (horizonProj (clOpt w)) hu δ hδ
  · rw [clOpt_closedLoopStep]
    exact hOpt.2.2.2.2.1 (clOpt w) hz (clSlow w) hx

private lemma errorCoord_mem_boundaryLayerSet
    (w : ClosedLoopState n p T m) (hw : w ∈ closedLoopDomain X Xi Z) :
    (clFast w - xiEq (clSlow w) (horizonProj (clOpt w)), clSlow w, clOpt w - zStar (clSlow w)) ∈
      boundaryLayerSet xiEq zStar X Xi Z := by
  rw [mem_closedLoopDomain_iff] at hw
  rw [mem_boundaryLayerSet_iff]
  simpa only [sub_add_cancel] using hw

private lemma sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma norm_sq_errorCoord_le
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    {Lz' : ℝ}
    (hLipZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz' * ‖x₁ - x₂‖)
    {w : ClosedLoopState n p T m} (hw : w ∈ closedLoopDomain X Xi Z) :
    let K_hi : ℝ := 1 + 3 * (1 + Lxi ^ 2 + Lxi ^ 2) + 2 * (1 + Lz' ^ 2)
    ‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2 ≤
      K_hi * ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 := by
  intro K_hi
  rw [mem_closedLoopDomain_iff] at hw
  obtain ⟨hx, _, hz⟩ := hw
  set wStar := closedLoopEquilibrium xiEq zStar xStar
  have hxStar : xStar ∈ X := hRed.1
  have hzStar : zStar xStar ∈ Z := hOpt.2.2.2.2.2.2.1 xStar hxStar
  have hu : horizonProj (clOpt w) ∈ Uset := hOpt.2.2.2.2.2.1 (clOpt w) hz
  have huStar : horizonProj (zStar xStar) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar xStar) hzStar
  have hw_norm :
      ‖w - wStar‖ ^ 2 =
        ‖clSlow w - xStar‖ ^ 2 +
          ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ ^ 2 +
          ‖clOpt w - zStar xStar‖ ^ 2 := by
    rw [norm_sq_closedLoopState (w - wStar), clSlow_sub, clFast_sub, clOpt_sub]
    simp only [wStar, clSlow_closedLoopEquilibrium, clFast_closedLoopEquilibrium,
      clOpt_closedLoopEquilibrium]
  have hz_tilde : ‖clOpt w - zStar (clSlow w)‖ ^ 2 ≤
      2 * (‖clOpt w - zStar xStar‖ ^ 2 + Lz' ^ 2 * ‖clSlow w - xStar‖ ^ 2) := by
    have h1 :
        ‖clOpt w - zStar (clSlow w)‖ ≤ ‖clOpt w - zStar xStar‖ + Lz' * ‖clSlow w - xStar‖ := by
      have htri : clOpt w - zStar (clSlow w) =
          (clOpt w - zStar xStar) + (zStar xStar - zStar (clSlow w)) := by abel
      have hlip := hLipZ xStar hxStar (clSlow w) hx
      rw [norm_sub_rev xStar (clSlow w)] at hlip
      calc
        ‖clOpt w - zStar (clSlow w)‖
            ≤ ‖clOpt w - zStar xStar‖ + ‖zStar xStar - zStar (clSlow w)‖ := by
              rw [htri]; exact norm_add_le _ _
        _ ≤ ‖clOpt w - zStar xStar‖ + Lz' * ‖clSlow w - xStar‖ := add_le_add_right hlip _
    have hsq : ‖clOpt w - zStar (clSlow w)‖ ^ 2 ≤
        (‖clOpt w - zStar xStar‖ + Lz' * ‖clSlow w - xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2 : (‖clOpt w - zStar xStar‖ + Lz' * ‖clSlow w - xStar‖) ^ 2 ≤
        2 * (‖clOpt w - zStar xStar‖ ^ 2 + Lz' ^ 2 * ‖clSlow w - xStar‖ ^ 2) := by
      nlinarith [sq_nonneg (‖clOpt w - zStar xStar‖ - Lz' * ‖clSlow w - xStar‖)]
    exact hsq.trans h2
  have hxi_tilde : ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 ≤
      3 * (‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ ^ 2 +
        Lxi ^ 2 * ‖clSlow w - xStar‖ ^ 2 + Lxi ^ 2 * ‖clOpt w - zStar xStar‖ ^ 2) := by
    have h1 : ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ≤
        ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ +
          Lxi * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar xStar‖ := by
      have htri : clFast w - xiEq (clSlow w) (horizonProj (clOpt w)) =
          (clFast w - xiEq xStar (horizonProj (zStar xStar))) +
            (xiEq xStar (horizonProj (zStar xStar)) - xiEq (clSlow w) (horizonProj (clOpt w))) := by
        abel
      have hlip := hFast.norm_xiEq_sub_le_add hxStar hx huStar hu
      have hproj : ‖horizonProj (zStar xStar) - horizonProj (clOpt w)‖ ≤
          ‖clOpt w - zStar xStar‖ := by
        rw [norm_sub_rev (horizonProj (zStar xStar)) (horizonProj (clOpt w))]
        exact norm_horizonProj_sub_le (clOpt w) (zStar xStar)
      rw [norm_sub_rev xStar (clSlow w)] at hlip
      have hcomb : ‖xiEq xStar (horizonProj (zStar xStar)) -
          xiEq (clSlow w) (horizonProj (clOpt w))‖ ≤
          Lxi * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar xStar‖ := by
        have hLxi0 : 0 ≤ Lxi := hFast.1
        have hm : Lxi * (‖clSlow w - xStar‖ + ‖horizonProj (zStar xStar) - horizonProj (clOpt w)‖) ≤
            Lxi * (‖clSlow w - xStar‖ + ‖clOpt w - zStar xStar‖) := by gcongr
        exact (hlip.trans hm).trans_eq (by ring)
      calc
        ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖
            ≤ ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ +
                ‖xiEq xStar (horizonProj (zStar xStar)) -
                  xiEq (clSlow w) (horizonProj (clOpt w))‖ := by
              rw [htri]; exact norm_add_le _ _
        _ ≤ ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ +
              (Lxi * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar xStar‖) :=
            add_le_add_right hcomb _
        _ = ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ +
              Lxi * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar xStar‖ := by ring
    have hsq : ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 ≤
        (‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ +
          Lxi * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_sum_three_le ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖
      (Lxi * ‖clSlow w - xStar‖) (Lxi * ‖clOpt w - zStar xStar‖)
    nlinarith [hsq, h3]
  rw [errorCoord_norm_sq, hw_norm]
  nlinarith [sq_nonneg ‖clSlow w - xStar‖,
    sq_nonneg ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖,
    sq_nonneg ‖clOpt w - zStar xStar‖, sq_nonneg Lxi, sq_nonneg Lz']

private lemma norm_sq_closedLoop_sub_le
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    {Lz' : ℝ}
    (hLipZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz' * ‖x₁ - x₂‖)
    {w : ClosedLoopState n p T m} (hw : w ∈ closedLoopDomain X Xi Z) :
    let K_lo_inv : ℝ := 1 + 2 * (1 + Lz' ^ 2) + 3 * (1 + Lxi ^ 2 * (1 + Lz') ^ 2 + Lxi ^ 2)
    ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 ≤
      K_lo_inv * (‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2) := by
  intro K_lo_inv
  rw [mem_closedLoopDomain_iff] at hw
  obtain ⟨hx, _, hz⟩ := hw
  set wStar := closedLoopEquilibrium xiEq zStar xStar
  have hxStar : xStar ∈ X := hRed.1
  have hzStar : zStar xStar ∈ Z := hOpt.2.2.2.2.2.2.1 xStar hxStar
  have hu : horizonProj (clOpt w) ∈ Uset := hOpt.2.2.2.2.2.1 (clOpt w) hz
  have huStar : horizonProj (zStar xStar) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar xStar) hzStar
  have hw_norm :
      ‖w - wStar‖ ^ 2 =
        ‖clSlow w - xStar‖ ^ 2 +
          ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ ^ 2 +
          ‖clOpt w - zStar xStar‖ ^ 2 := by
    rw [norm_sq_closedLoopState (w - wStar), clSlow_sub, clFast_sub, clOpt_sub]
    simp only [wStar, clSlow_closedLoopEquilibrium, clFast_closedLoopEquilibrium,
      clOpt_closedLoopEquilibrium]
  have hz_orig :
      ‖clOpt w - zStar xStar‖ ≤ ‖clOpt w - zStar (clSlow w)‖ + Lz' * ‖clSlow w - xStar‖ := by
    have htri : clOpt w - zStar xStar =
        (clOpt w - zStar (clSlow w)) + (zStar (clSlow w) - zStar xStar) := by abel
    have hlip := hLipZ (clSlow w) hx xStar hxStar
    calc
      ‖clOpt w - zStar xStar‖
          ≤ ‖clOpt w - zStar (clSlow w)‖ + ‖zStar (clSlow w) - zStar xStar‖ := by
            rw [htri]; exact norm_add_le _ _
      _ ≤ ‖clOpt w - zStar (clSlow w)‖ + Lz' * ‖clSlow w - xStar‖ := add_le_add_right hlip _
  have hz_orig_sq : ‖clOpt w - zStar xStar‖ ^ 2 ≤
      2 * (‖clOpt w - zStar (clSlow w)‖ ^ 2 + Lz' ^ 2 * ‖clSlow w - xStar‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz_orig 2
    have h2 : (‖clOpt w - zStar (clSlow w)‖ + Lz' * ‖clSlow w - xStar‖) ^ 2 ≤
        2 * (‖clOpt w - zStar (clSlow w)‖ ^ 2 + Lz' ^ 2 * ‖clSlow w - xStar‖ ^ 2) := by
      nlinarith [sq_nonneg (‖clOpt w - zStar (clSlow w)‖ - Lz' * ‖clSlow w - xStar‖)]
    exact hsq.trans h2
  have hxi_orig : ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ ^ 2 ≤
      3 * (‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 +
        (Lxi * (1 + Lz')) ^ 2 * ‖clSlow w - xStar‖ ^ 2 +
        Lxi ^ 2 * ‖clOpt w - zStar (clSlow w)‖ ^ 2) := by
    have h1 : ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖ ≤
        ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ +
          Lxi * (1 + Lz') * ‖clSlow w - xStar‖ +
          Lxi * ‖clOpt w - zStar (clSlow w)‖ := by
      have htri : clFast w - xiEq xStar (horizonProj (zStar xStar)) =
          (clFast w - xiEq (clSlow w) (horizonProj (clOpt w))) +
            (xiEq (clSlow w) (horizonProj (clOpt w)) - xiEq xStar (horizonProj (zStar xStar))) := by
        abel
      have hlip := hFast.norm_xiEq_sub_le_add hx hxStar hu huStar
      have hproj : ‖horizonProj (clOpt w) - horizonProj (zStar xStar)‖ ≤
          ‖clOpt w - zStar xStar‖ := norm_horizonProj_sub_le _ _
      have hcomb : ‖xiEq (clSlow w) (horizonProj (clOpt w)) -
          xiEq xStar (horizonProj (zStar xStar))‖ ≤
          Lxi * (1 + Lz') * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar (clSlow w)‖ := by
        have hLxi0 : 0 ≤ Lxi := hFast.1
        have hpo := hproj.trans hz_orig
        have hm : Lxi * (‖clSlow w - xStar‖ + ‖horizonProj (clOpt w) - horizonProj (zStar xStar)‖) ≤
            Lxi * (‖clSlow w - xStar‖ +
              (‖clOpt w - zStar (clSlow w)‖ + Lz' * ‖clSlow w - xStar‖)) := by
          gcongr
        exact (hlip.trans hm).trans_eq (by ring)
      calc
        ‖clFast w - xiEq xStar (horizonProj (zStar xStar))‖
            ≤ ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ +
                ‖xiEq (clSlow w) (horizonProj (clOpt w)) -
                  xiEq xStar (horizonProj (zStar xStar))‖ := by
              rw [htri]; exact norm_add_le _ _
        _ ≤ ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ +
              (Lxi * (1 + Lz') * ‖clSlow w - xStar‖ + Lxi * ‖clOpt w - zStar (clSlow w)‖) :=
            add_le_add_right hcomb _
        _ = ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ +
              Lxi * (1 + Lz') * ‖clSlow w - xStar‖ +
              Lxi * ‖clOpt w - zStar (clSlow w)‖ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_sum_three_le ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖
      (Lxi * (1 + Lz') * ‖clSlow w - xStar‖) (Lxi * ‖clOpt w - zStar (clSlow w)‖)
    nlinarith [hsq, h3]
  rw [hw_norm, errorCoord_norm_sq]
  nlinarith [sq_nonneg ‖clSlow w - xStar‖,
    sq_nonneg ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖,
    sq_nonneg ‖clOpt w - zStar (clSlow w)‖,
    sq_nonneg Lxi, sq_nonneg Lz', sq_nonneg (1 + Lz')]

omit [NeZero T] in
private lemma errorCoord_component_norms_le (e : BoundaryLayerError p T m) :
    ‖(WithLp.ofLp e).1‖ ≤ ‖e‖ ∧ ‖(WithLp.ofLp e).2‖ ≤ ‖e‖ := by
  have h1 : ‖(WithLp.ofLp e).1‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖(WithLp.ofLp e).2‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨le_of_sq_le_sq h1 (norm_nonneg _), le_of_sq_le_sq h2 (norm_nonneg _)⟩

private lemma slow_lyapunov_step_le
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    (hConvexX : Convex ℝ X)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (min δbar₁ (min δbar₂ δbar₃)))
    {w : ClosedLoopState n p T m} (hw : w ∈ closedLoopDomain X Xi Z) :
    let δmax := min δbar₁ (min δbar₂ δbar₃)
    let Ks := Lf * (2 + Lxi)
    let r := ‖clSlow w - xStar‖
    let s := ‖errorCoord xiEq zStar w‖
    ‖clSlow (closedLoopStep f g A δ w) - clSlow w‖ ≤ δ * (LfR * r + Ks * s) ∧
      W (clSlow (closedLoopStep f g A δ w)) - W (clSlow w) ≤
        (-δ * c₃) * r ^ 2 + δ * (c₄ * Ks * (1 + δmax * LfR)) * r * s +
          δ ^ 2 * ((c₄ / 2) * Ks ^ 2) * s ^ 2 := by
  intro δmax Ks r s
  rw [mem_closedLoopDomain_iff] at hw
  obtain ⟨hx, hξ, hz⟩ := hw
  have hδ₁ : δ ∈ Ioo (0 : ℝ) δbar₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ₃ : δ ∈ Ioo (0 : ℝ) δbar₃ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  set x := clSlow w
  set ξ := clFast w
  set z := clOpt w
  set xNext := clSlow (closedLoopStep f g A δ w)
  set xBar := reducedMap f xiEq x (horizonProj (zStar x)) δ
  have hzStar : zStar x ∈ Z := hOpt.2.2.2.2.2.2.1 x hx
  have hu : horizonProj z ∈ Uset := hOpt.2.2.2.2.2.1 z hz
  have huStar : horizonProj (zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zStar x) hzStar
  have hxiStar : xiEq x (horizonProj (zStar x)) ∈ Xi := hFast.2.2.2.2.2.2.1 x hx _ huStar
  have hxNext_mem : xNext ∈ X := by
    dsimp only [xNext]
    rw [clSlow_closedLoopStep]
    exact hPlant.2.2.2.1 x hx ξ hξ (horizonProj z) hu δ hδ.1
  have hxBar_mem : xBar ∈ X := by
    dsimp only [xBar]
    rw [reducedMap_def]
    exact hPlant.2.2.2.1 x hx _ hxiStar _ huStar δ hδ.1
  have hcomp := errorCoord_component_norms_le (errorCoord xiEq zStar w)
  have hξ_tilde_le : ‖ξ - xiEq x (horizonProj z)‖ ≤ s := hcomp.1
  have hz_tilde_le : ‖z - zStar x‖ ≤ s := hcomp.2
  have hdiff_bar : ‖xNext - xBar‖ ≤ δ * Ks * s := by
    have hf_lip := hPlant.2.2.2.2.2.1 δ hδ₁ x hx ξ hξ (xiEq x (horizonProj (zStar x))) hxiStar
      (horizonProj z) hu (horizonProj (zStar x)) huStar
    have hξ_diff : ‖ξ - xiEq x (horizonProj (zStar x))‖ ≤
        ‖ξ - xiEq x (horizonProj z)‖ + Lxi * ‖z - zStar x‖ := by
      have htri : ξ - xiEq x (horizonProj (zStar x)) =
          (ξ - xiEq x (horizonProj z)) +
            (xiEq x (horizonProj z) - xiEq x (horizonProj (zStar x))) := by abel
      have hxi_lip := hFast.norm_xiEq_sub_le_add hx hx hu huStar
      rw [sub_self, norm_zero, zero_add] at hxi_lip
      have hproj := norm_horizonProj_sub_le z (zStar x)
      calc
        ‖ξ - xiEq x (horizonProj (zStar x))‖
            ≤ ‖ξ - xiEq x (horizonProj z)‖ +
                ‖xiEq x (horizonProj z) - xiEq x (horizonProj (zStar x))‖ := by
              rw [htri]; exact norm_add_le _ _
        _ ≤ ‖ξ - xiEq x (horizonProj z)‖ +
              Lxi * ‖horizonProj z - horizonProj (zStar x)‖ := add_le_add_right hxi_lip _
        _ ≤ ‖ξ - xiEq x (horizonProj z)‖ + Lxi * ‖z - zStar x‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hproj hFast.1) _
    have hproj : ‖horizonProj z - horizonProj (zStar x)‖ ≤ ‖z - zStar x‖ :=
      norm_horizonProj_sub_le z (zStar x)
    have hsum : ‖ξ - xiEq x (horizonProj (zStar x))‖ +
        ‖horizonProj z - horizonProj (zStar x)‖ ≤ (2 + Lxi) * s := by
      nlinarith [hξ_diff, hproj, hξ_tilde_le, hz_tilde_le, hFast.1]
    have hle : ‖xNext - xBar‖ ≤ δ * Lf * ((2 + Lxi) * s) := by
      dsimp only [xNext, xBar]
      rw [clSlow_closedLoopStep, reducedMap_def]
      exact hf_lip.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hδ.1.le hPlant.2.1.le))
    linarith [show δ * Lf * ((2 + Lxi) * s) = δ * Ks * s by dsimp [Ks]; ring]
  have hdrift : ‖xBar - x‖ ≤ δ * LfR * r := hRed.2.2.2.2.2.2.2.2.2.2.2 δ hδ₃ x hx
  have hstep_norm : ‖xNext - x‖ ≤ δ * (LfR * r + Ks * s) := by
    have htri : xNext - x = (xNext - xBar) + (xBar - x) := by abel
    calc
      ‖xNext - x‖ ≤ ‖xNext - xBar‖ + ‖xBar - x‖ := by rw [htri]; exact norm_add_le _ _
      _ ≤ δ * Ks * s + δ * LfR * r := add_le_add hdiff_bar hdrift
      _ = δ * (LfR * r + Ks * s) := by ring
  refine ⟨hstep_norm, ?_⟩
  have hW_bar_dec : W xBar - W x ≤ (-δ * c₃) * r ^ 2 := by
    have hdec := hRed.2.2.2.2.2.2.2.2.2.2.1 δ hδ₃ x hx
    linarith
  have hW_var := Optimization.abs_sub_le_half_mul_norm_mul_add_on_convex
    hConvexX hRed.1 hRed.2.2.2.2.2.1.le hRed.2.2.2.2.2.2.2.1 hRed.2.2.2.2.2.2.2.2.1
    (fun y hy ↦ le_trans (mul_nonneg hRed.2.2.1.le (sq_nonneg _))
      (hRed.2.2.2.2.2.2.2.2.2.1 y hy).1)
    (fun y hy ↦ (hRed.2.2.2.2.2.2.2.2.2.1 y hy).2) hxNext_mem hxBar_mem
  have hxBar_star : ‖xBar - xStar‖ ≤ (1 + δ * LfR) * r := by
    have htri : xBar - xStar = (xBar - x) + (x - xStar) := by abel
    calc
      ‖xBar - xStar‖ ≤ ‖xBar - x‖ + ‖x - xStar‖ := by rw [htri]; exact norm_add_le _ _
      _ ≤ δ * LfR * r + r := add_le_add_left hdrift r
      _ = (1 + δ * LfR) * r := by ring
  have hxNext_star : ‖xNext - xStar‖ ≤ (1 + δ * LfR) * r + δ * Ks * s := by
    have htri : xNext - xStar = (xNext - xBar) + (xBar - xStar) := by abel
    calc
      ‖xNext - xStar‖ ≤ ‖xNext - xBar‖ + ‖xBar - xStar‖ := by rw [htri]; exact norm_add_le _ _
      _ ≤ δ * Ks * s + (1 + δ * LfR) * r := add_le_add hdiff_bar hxBar_star
      _ = (1 + δ * LfR) * r + δ * Ks * s := by ring
  have hsum_stars : ‖xNext - xStar‖ + ‖xBar - xStar‖ ≤ 2 * (1 + δmax * LfR) * r + δ * Ks * s := by
    have hδ_le : δ ≤ δmax := hδ.2.le
    have hr0 : 0 ≤ r := norm_nonneg _
    have hLfR0 : 0 ≤ LfR := hRed.2.2.2.2.2.2.1.le
    have hmul : (1 + δ * LfR) * r ≤ (1 + δmax * LfR) * r := by gcongr
    linarith [hxBar_star, hxNext_star, hmul]
  have hKs0 : 0 ≤ Ks := by dsimp [Ks]; exact mul_nonneg hPlant.2.1.le (by linarith [hFast.1])
  have hc₄0 : 0 ≤ c₄ := hRed.2.2.2.2.2.1.le
  have hW_pert : W xNext - W xBar ≤
      δ * (c₄ * Ks * (1 + δmax * LfR)) * r * s + δ ^ 2 * ((c₄ / 2) * Ks ^ 2) * s ^ 2 := by
    have hle := le_trans (le_abs_self _) hW_var
    have hmul : c₄ / 2 * ‖xNext - xBar‖ * (‖xNext - xStar‖ + ‖xBar - xStar‖) ≤
        c₄ / 2 * (δ * Ks * s) * (2 * (1 + δmax * LfR) * r + δ * Ks * s) := by
      have hpos : 0 ≤ c₄ / 2 * (δ * Ks * s) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hδ.1.le hKs0) (norm_nonneg _))
      gcongr
    have hid : c₄ / 2 * (δ * Ks * s) * (2 * (1 + δmax * LfR) * r + δ * Ks * s) =
        δ * (c₄ * Ks * (1 + δmax * LfR)) * r * s + δ ^ 2 * ((c₄ / 2) * Ks ^ 2) * s ^ 2 := by
      ring
    linarith
  linarith

private lemma errorCoord_step_diff
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {Lz' : ℝ} (hLz0 : 0 ≤ Lz')
    (hLipZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz' * ‖x₁ - x₂‖)
    {δ : ℝ} (hδ : 0 < δ) {w : ClosedLoopState n p T m} (hw : w ∈ closedLoopDomain X Xi Z)
    {LfR_eff : ℝ}
    (hdrift : ‖clSlow (closedLoopStep f g A δ w) - clSlow w‖ ≤
      δ * (LfR_eff * ‖clSlow w - xStar‖ + Lf * (2 + Lxi) * ‖errorCoord xiEq zStar w‖)) :
    let x := clSlow w
    let ξ := clFast w
    let z := clOpt w
    let xNext := clSlow (closedLoopStep f g A δ w)
    let zNext := clOpt (closedLoopStep f g A δ w)
    let e_bl := mkBoundaryLayerError
      (boundaryLayerNextXi g xiEq A zStar (ξ - xiEq x (horizonProj z)) x (z - zStar x) δ)
      (tildeMPC A zStar (z - zStar x) x)
    ((WithLp.ofLp (errorCoord xiEq zStar (closedLoopStep f g A δ w))).1 - (WithLp.ofLp e_bl).1 =
        xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext)) ∧
      ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ ≤
        δ * (Lxi + Lz') * (LfR_eff * ‖x - xStar‖ + Lf * (2 + Lxi) * ‖errorCoord xiEq zStar w‖) := by
  intro x ξ z xNext zNext e_bl
  have hw_next : closedLoopStep f g A δ w ∈ closedLoopDomain X Xi Z :=
    closedLoopDomain_invariant hPlant hOpt hδ hw
  rw [mem_closedLoopDomain_iff] at hw hw_next
  obtain ⟨hx, _, _⟩ := hw
  obtain ⟨hxNext, _, hzNext⟩ := hw_next
  set ξt := ξ - xiEq x (horizonProj z)
  set zt := z - zStar x
  have huNext : horizonProj zNext ∈ Uset := hOpt.2.2.2.2.2.1 zNext hzNext
  have heq : errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl =
      mkBoundaryLayerError
        (xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext))
        (zStar x - zStar xNext) := by
    dsimp only [errorCoord, e_bl]
    simp only [mkBoundaryLayerError_def, ← WithLp.toLp_sub]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · have hzt_eq : zt + zStar x = z := by dsimp only [zt]; abel
      have hξt_eq : ξt + xiEq x (horizonProj z) = ξ := by dsimp only [ξt]; abel
      have hξNext_eq : clFast (closedLoopStep f g A δ w) = g ξ x (horizonProj z) δ :=
        clFast_closedLoopStep f g A δ w
      have hzNext_eq : zNext = A z x := by
        dsimp only [zNext]
        exact clOpt_closedLoopStep f g A δ w
      rw [hξNext_eq, ← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi,
        boundaryLayerNextXiRaw_def, hzt_eq, hξt_eq, ← hzNext_eq]
      change (g ξ x (horizonProj z) δ - xiEq xNext (horizonProj zNext)) -
          (g ξ x (horizonProj z) δ - xiEq x (horizonProj zNext)) =
        xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext)
      abel
    · rw [tildeMPC_def]
      have hzt_eq : zt + zStar x = z := by dsimp only [zt]; abel
      have hzNext_eq : clOpt (closedLoopStep f g A δ w) = A z x :=
        clOpt_closedLoopStep f g A δ w
      rw [hzNext_eq, hzt_eq]
      change (A z x - zStar xNext) - (A z x - zStar x) = zStar x - zStar xNext
      abel
  have hfst : (WithLp.ofLp (errorCoord xiEq zStar (closedLoopStep f g A δ w))).1 -
      (WithLp.ofLp e_bl).1 =
      xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext) := by
    have h1 := congrArg (fun e : BoundaryLayerError p T m ↦ (WithLp.ofLp e).1) heq
    simpa [mkBoundaryLayerError_def] using h1
  refine ⟨hfst, ?_⟩
  have hnorm_sum : ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ ≤
      ‖xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext)‖ +
        ‖zStar x - zStar xNext‖ := by
    have hsq : ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ ^ 2 ≤
        (‖xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext)‖ +
          ‖zStar x - zStar xNext‖) ^ 2 := by
      rw [heq, norm_sq_mkBoundaryLayerError]
      nlinarith [norm_nonneg (xiEq x (horizonProj zNext) - xiEq xNext (horizonProj zNext)),
        norm_nonneg (zStar x - zStar xNext)]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hxi_lip := hFast.norm_xiEq_sub_le_add hx hxNext huNext huNext
  rw [sub_self, norm_zero, add_zero, norm_sub_rev x xNext] at hxi_lip
  have hz_lip := hLipZ x hx xNext hxNext
  rw [norm_sub_rev x xNext] at hz_lip
  have hKL_bound : ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ ≤
      (Lxi + Lz') * ‖xNext - x‖ := by
    calc
      ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖
          ≤ Lxi * ‖xNext - x‖ + Lz' * ‖xNext - x‖ := hnorm_sum.trans (add_le_add hxi_lip hz_lip)
      _ = (Lxi + Lz') * ‖xNext - x‖ := by ring
  have hKL0 : 0 ≤ Lxi + Lz' := add_nonneg hFast.1 hLz0
  exact hKL_bound.trans ((mul_le_mul_of_nonneg_left hdrift hKL0).trans_eq (by ring))

private lemma fast_lyapunov_step_le
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {Lz' d₁ d₂ d₃ d₄ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄)
    (hLz0 : 0 ≤ Lz') (hLipZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz' * ‖x₁ - x₂‖)
    {U : BoundaryLayerError p T m → ℝ}
    (hUvar : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
      ∀ e₁ e₂ : BoundaryLayerError p T m,
        (WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1 = xiEq x₁ u₁ - xiEq x₂ u₂ →
        |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖))
    (hUbl : ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
      (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
        (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
          U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
        U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
            (tildeMPC A zStar zt x)) -
          U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (min δbar₁ (min δbar₂ δbar₃)))
    {w : ClosedLoopState n p T m} (hw : w ∈ closedLoopDomain X Xi Z)
    {LfR_eff : ℝ} (hLfR0 : 0 ≤ LfR_eff)
    (hdrift : ‖clSlow (closedLoopStep f g A δ w) - clSlow w‖ ≤
      δ * (LfR_eff * ‖clSlow w - xStar‖ + Lf * (2 + Lxi) * ‖errorCoord xiEq zStar w‖)) :
    let Ks := Lf * (2 + Lxi)
    let KL := Lxi + Lz'
    let K_bl := Real.sqrt (d₂ / d₁)
    let r := ‖clSlow w - xStar‖
    let s := ‖errorCoord xiEq zStar w‖
    U (errorCoord xiEq zStar (closedLoopStep f g A δ w)) - U (errorCoord xiEq zStar w) ≤
      δ ^ 2 * (2 * d₄ * KL ^ 2 * LfR_eff ^ 2) * r ^ 2 +
        δ * (2 * d₄ * KL * K_bl * LfR_eff) * r * s +
        (-d₃ + δ * (2 * d₄ * KL * K_bl * Ks) + δ ^ 2 * (2 * d₄ * KL ^ 2 * Ks ^ 2)) * s ^ 2 := by
  intro Ks KL K_bl r s
  have hw_next : closedLoopStep f g A δ w ∈ closedLoopDomain X Xi Z :=
    closedLoopDomain_invariant hPlant hOpt hδ.1 hw
  have hmem_cur := hw
  rw [mem_closedLoopDomain_iff] at hw hw_next
  obtain ⟨hx, hξ, hz⟩ := hw
  obtain ⟨hxNext, hξNext, hzNext⟩ := hw_next
  set x := clSlow w
  set ξ := clFast w
  set z := clOpt w
  set xNext := clSlow (closedLoopStep f g A δ w)
  set ξNext := clFast (closedLoopStep f g A δ w)
  set zNext := clOpt (closedLoopStep f g A δ w)
  set ξt := ξ - xiEq x (horizonProj z)
  set zt := z - zStar x
  have hmem_bl : (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z :=
    errorCoord_mem_boundaryLayerSet w ⟨hx, hξ, hz⟩
  have hδ₁₂ : δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂) :=
    ⟨hδ.1, lt_min (hδ.2.trans_le (min_le_left _ _))
      (hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hbl_cur := hUbl δ hδ₁₂ ξt x zt hmem_bl
  have he_cur : errorCoord xiEq zStar w = mkBoundaryLayerError ξt zt := rfl
  have hs_sq : ‖ξt‖ ^ 2 + ‖zt‖ ^ 2 = s ^ 2 := by
    rw [← norm_sq_mkBoundaryLayerError ξt zt, ← he_cur]
  set ξ_bl := boundaryLayerNextXi g xiEq A zStar ξt x zt δ
  set z_bl := tildeMPC A zStar zt x
  set e_bl := mkBoundaryLayerError ξ_bl z_bl
  have hmem_bl_next : (ξ_bl, x, z_bl) ∈ boundaryLayerSet xiEq zStar X Xi Z := by
    rw [mem_boundaryLayerSet_iff]
    have hzbl : z_bl + zStar x = zNext := by
      dsimp only [z_bl, zNext]
      rw [tildeMPC_def, clOpt_closedLoopStep]
      have hzt_eq : zt + zStar x = z := by dsimp only [zt]; abel
      rw [hzt_eq]
      abel
    have hξbl : ξ_bl + xiEq x (horizonProj zNext) = ξNext := by
      dsimp only [ξ_bl, ξNext]
      rw [← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi, boundaryLayerNextXiRaw_def,
        clFast_closedLoopStep]
      have hzt_eq : zt + zStar x = z := by dsimp only [zt]; abel
      have hξt_eq : ξt + xiEq x (horizonProj z) = ξ := by dsimp only [ξt]; abel
      have hz_next_eq : zNext = A z x := by
        dsimp only [zNext]
        exact clOpt_closedLoopStep f g A δ w
      rw [hzt_eq, hξt_eq, ← hz_next_eq]
      abel
    rw [hzbl, hξbl]
    exact ⟨hx, hξNext, hzNext⟩
  have hbl_next := hUbl δ hδ₁₂ ξ_bl x z_bl hmem_bl_next
  have hU_dec : U e_bl - U (errorCoord xiEq zStar w) ≤ -d₃ * s ^ 2 := by
    rw [he_cur, ← hs_sq]; exact hbl_cur.2
  have he_bl_norm : ‖e_bl‖ ≤ K_bl * s := by
    have h1 : d₁ * ‖e_bl‖ ^ 2 ≤ U e_bl := by
      simpa [e_bl, norm_sq_mkBoundaryLayerError] using hbl_next.1.1
    have h2 : U (mkBoundaryLayerError ξt zt) ≤ d₂ * s ^ 2 := by
      simpa [hs_sq] using hbl_cur.1.2
    have h3 : U e_bl ≤ U (mkBoundaryLayerError ξt zt) := by
      linarith [hbl_cur.2, mul_nonneg hd₃.le (add_nonneg (sq_nonneg ‖ξt‖) (sq_nonneg ‖zt‖))]
    have hdiv : ‖e_bl‖ ^ 2 ≤ (d₂ / d₁) * s ^ 2 := by
      have hd := div_le_div_of_nonneg_right (h1.trans (h3.trans h2)) hd₁.le
      rw [mul_div_cancel_left₀ _ hd₁.ne'] at hd
      simpa [mul_div_right_comm] using hd
    calc
      ‖e_bl‖ = Real.sqrt (‖e_bl‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((d₂ / d₁) * s ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = K_bl * s := by
          rw [Real.sqrt_mul (div_pos hd₂ hd₁).le, Real.sqrt_sq (norm_nonneg _)]
  have huNext : horizonProj zNext ∈ Uset := hOpt.2.2.2.2.2.1 zNext hzNext
  obtain ⟨hdiff_fst, he_next_diff⟩ :=
    errorCoord_step_diff hPlant hFast hOpt hLz0 hLipZ hδ.1 hmem_cur hdrift
  have he_next_sum : ‖errorCoord xiEq zStar (closedLoopStep f g A δ w)‖ + ‖e_bl‖ ≤
      2 * K_bl * s + δ * KL * (LfR_eff * r + Ks * s) := by
    have htri : ‖errorCoord xiEq zStar (closedLoopStep f g A δ w)‖ ≤
        ‖e_bl‖ + ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ := by
      have hid : errorCoord xiEq zStar (closedLoopStep f g A δ w) =
          e_bl + (errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl) := by abel
      nth_rw 1 [hid]
      exact norm_add_le e_bl _
    linarith [htri, he_bl_norm, he_next_diff]
  have hKL0 : 0 ≤ KL := add_nonneg hFast.1 hLz0
  have hKs0 : 0 ≤ Ks := by dsimp [Ks]; exact mul_nonneg hPlant.2.1.le (by linarith [hFast.1])
  have hquad_pos : 0 ≤ δ * KL * (LfR_eff * r + Ks * s) :=
    mul_nonneg (mul_nonneg hδ.1.le hKL0)
      (add_nonneg (mul_nonneg hLfR0 (norm_nonneg _)) (mul_nonneg hKs0 (norm_nonneg _)))
  have hvar := le_trans (le_abs_self _)
    (hUvar x hx xNext hxNext (horizonProj zNext) huNext (horizonProj zNext) huNext
      (errorCoord xiEq zStar (closedLoopStep f g A δ w)) e_bl hdiff_fst)
  have hmul : d₄ * ‖errorCoord xiEq zStar (closedLoopStep f g A δ w) - e_bl‖ *
      (‖errorCoord xiEq zStar (closedLoopStep f g A δ w)‖ + ‖e_bl‖) ≤
      d₄ * (δ * KL * (LfR_eff * r + Ks * s)) *
        (2 * K_bl * s + δ * KL * (LfR_eff * r + Ks * s)) := by
    gcongr
  have hsq_half : (LfR_eff * r + Ks * s) ^ 2 ≤ 2 * LfR_eff ^ 2 * r ^ 2 + 2 * Ks ^ 2 * s ^ 2 := by
    nlinarith [sq_nonneg (LfR_eff * r - Ks * s)]
  have hid_exp :
      d₄ * (δ * KL * (LfR_eff * r + Ks * s)) *
          (2 * K_bl * s + δ * KL * (LfR_eff * r + Ks * s)) =
        δ * (2 * d₄ * KL * K_bl * LfR_eff) * r * s +
          δ * (2 * d₄ * KL * K_bl * Ks) * s ^ 2 +
          δ ^ 2 * (d₄ * KL ^ 2) * (LfR_eff * r + Ks * s) ^ 2 := by
    ring
  have hbound_quad :
      δ ^ 2 * (d₄ * KL ^ 2) * (LfR_eff * r + Ks * s) ^ 2 ≤
        δ ^ 2 * (2 * d₄ * KL ^ 2 * LfR_eff ^ 2) * r ^ 2 +
          δ ^ 2 * (2 * d₄ * KL ^ 2 * Ks ^ 2) * s ^ 2 := by
    have hcoeff : 0 ≤ δ ^ 2 * (d₄ * KL ^ 2) := by positivity
    calc
      δ ^ 2 * (d₄ * KL ^ 2) * (LfR_eff * r + Ks * s) ^ 2
          ≤ δ ^ 2 * (d₄ * KL ^ 2) * (2 * LfR_eff ^ 2 * r ^ 2 + 2 * Ks ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_half hcoeff
      _ = δ ^ 2 * (2 * d₄ * KL ^ 2 * LfR_eff ^ 2) * r ^ 2 +
            δ ^ 2 * (2 * d₄ * KL ^ 2 * Ks ^ 2) * s ^ 2 := by ring
  linarith [hU_dec, hvar, hmul, hid_exp, hbound_quad]

/-- **Closed-loop global exponential stability**: under `IsSlowFastPlant`,
`HasExpStableFastManifold`, `HasExpStableSuboptimalOptimizer`, `HasExpStableReducedSystem`,
convexity of `X`, and `Lz`-Lipschitz continuity of `zStar` on `X`, there exists
`δbar ∈ Ioo 0 (min δbar₁ (min δbar₂ δbar₃))` such that for all `δ ∈ Ioo 0 δbar`,
`closedLoopEquilibrium xiEq zStar xStar` is discrete-time globally exponentially stable in
`closedLoopDomain X Xi Z` under `closedLoopStep f g A δ`. -/
theorem th_main
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW X xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    (hConvexX : Convex ℝ X)
    (hLipZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz * ‖x₁ - x₂‖) :
    ∃ δbar ∈ Ioo (0 : ℝ) (min δbar₁ (min δbar₂ δbar₃)), ∀ δ ∈ Ioo (0 : ℝ) δbar,
      Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
        (closedLoopDomain X Xi Z) (closedLoopEquilibrium xiEq zStar xStar) := by
  let Lz' : ℝ := max Lz 0
  have hLz0 : 0 ≤ Lz' := le_max_right _ _
  have hLipZ' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ Lz' * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ ↦
      (hLipZ x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨U, _, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄, hUvar, hUbl⟩ :=
    lemma_bl_composite hPlant hFast hOpt
  let δmax : ℝ := min δbar₁ (min δbar₂ δbar₃)
  have hδmax : 0 < δmax := lt_min hPlant.1 (lt_min hFast.2.1 hRed.2.1)
  let Ks : ℝ := Lf * (2 + Lxi)
  let KL : ℝ := Lxi + Lz'
  let K_bl : ℝ := Real.sqrt (d₂ / d₁)
  let Ax : ℝ := 2 * d₄ * KL ^ 2 * LfR ^ 2
  let B : ℝ := c₄ * Ks * (1 + δmax * LfR) + 2 * d₄ * KL * K_bl * LfR
  let Ay : ℝ := 2 * d₄ * KL * K_bl * Ks
  let Cy : ℝ := (c₄ / 2) * Ks ^ 2 + 2 * d₄ * KL ^ 2 * Ks ^ 2
  have hKs0 : 0 ≤ Ks := by dsimp [Ks]; exact mul_nonneg hPlant.2.1.le (by linarith [hFast.1])
  have hKL0 : 0 ≤ KL := add_nonneg hFast.1 hLz0
  have hAx0 : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAy0 : 0 ≤ Ay := by dsimp [Ay]; positivity
  have hCy0 : 0 ≤ Cy := by dsimp [Cy]; have hc₄ : 0 ≤ c₄ := hRed.2.2.2.2.2.1.le; positivity
  obtain ⟨δbar, hδbar, hdescent⟩ := Dynamics.exists_delta_bar_two_timescale_quadratic_descent
    (B := B) hδmax hRed.2.2.2.2.1 hd₃ hAx0 hAy0 hCy0
  refine ⟨δbar, hδbar, fun δ hδ ↦ ?_⟩
  have hδmax_mem : δ ∈ Ioo (0 : ℝ) δmax := ⟨hδ.1, hδ.2.trans hδbar.2⟩
  obtain ⟨η, hη, hquad⟩ := hdescent δ hδ
  let K_hi : ℝ := 1 + 3 * (1 + Lxi ^ 2 + Lxi ^ 2) + 2 * (1 + Lz' ^ 2)
  let K_lo_inv : ℝ := 1 + 2 * (1 + Lz' ^ 2) + 3 * (1 + Lxi ^ 2 * (1 + Lz') ^ 2 + Lxi ^ 2)
  have hKhi_pos : 0 < K_hi := by dsimp [K_hi]; positivity
  have hKlo_pos : 0 < K_lo_inv := by dsimp [K_lo_inv]; positivity
  let v₁ : ℝ := min c₁ d₁ / K_lo_inv
  let v₂ : ℝ := max c₂ d₂ * K_hi
  let v₃ : ℝ := η / K_lo_inv
  have hv₁ : 0 < v₁ := div_pos (lt_min hRed.2.2.1 hd₁) hKlo_pos
  have hv₂ : 0 < v₂ := mul_pos (lt_max_of_lt_left hRed.2.2.2.1) hKhi_pos
  have hv₃ : 0 < v₃ := div_pos hη hKlo_pos
  let V : ClosedLoopState n p T m → ℝ := fun w ↦ W (clSlow w) + U (errorCoord xiEq zStar w)
  refine Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov (V := V)
    hv₁ hv₂ hv₃ (fun w hw ↦ closedLoopDomain_invariant hPlant hOpt hδ.1 hw)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hmem_bl := errorCoord_mem_boundaryLayerSet (xiEq := xiEq) (zStar := zStar) w hw
    have hδ₁₂ : δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂) :=
      ⟨hδ.1, lt_min (hδmax_mem.2.trans_le (min_le_left _ _))
        (hδmax_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hU := (hUbl δ hδ₁₂ _ _ _ hmem_bl).1.1
    have hW := (hRed.2.2.2.2.2.2.2.2.2.1 (clSlow w) hw.1).1
    have hK := norm_sq_closedLoop_sub_le hFast hOpt hRed hLipZ' hw
    have hs_eq : ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 +
        ‖clOpt w - zStar (clSlow w)‖ ^ 2 = ‖errorCoord xiEq zStar w‖ ^ 2 :=
      (errorCoord_norm_sq xiEq zStar w).symm
    rw [hs_eq] at hU
    have hmin_bd : min c₁ d₁ * (‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2) ≤
        V w := by
      have h1 : min c₁ d₁ * ‖clSlow w - xStar‖ ^ 2 ≤ W (clSlow w) :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hW
      have h2 : min c₁ d₁ * ‖errorCoord xiEq zStar w‖ ^ 2 ≤ U (errorCoord xiEq zStar w) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hU
      dsimp [V]; linarith
    have hdiv : min c₁ d₁ *
        (‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 / K_lo_inv) ≤
        min c₁ d₁ * (‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (lt_min hRed.2.2.1 hd₁).le
      exact (div_le_iff₀ hKlo_pos).mpr (hK.trans_eq (mul_comm K_lo_inv _))
    calc
      v₁ * ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2
          = min c₁ d₁ * (‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 / K_lo_inv) := by
            dsimp [v₁]; ring
      _ ≤ V w := hdiv.trans hmin_bd
  · have hmem_bl := errorCoord_mem_boundaryLayerSet (xiEq := xiEq) (zStar := zStar) w hw
    have hδ₁₂ : δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂) :=
      ⟨hδ.1, lt_min (hδmax_mem.2.trans_le (min_le_left _ _))
        (hδmax_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hU := (hUbl δ hδ₁₂ _ _ _ hmem_bl).1.2
    have hW := (hRed.2.2.2.2.2.2.2.2.2.1 (clSlow w) hw.1).2
    have hK := norm_sq_errorCoord_le hFast hOpt hRed hLipZ' hw
    have hs_eq : ‖clFast w - xiEq (clSlow w) (horizonProj (clOpt w))‖ ^ 2 +
        ‖clOpt w - zStar (clSlow w)‖ ^ 2 = ‖errorCoord xiEq zStar w‖ ^ 2 :=
      (errorCoord_norm_sq xiEq zStar w).symm
    rw [hs_eq] at hU
    have hmax_bd : V w ≤
        max c₂ d₂ * (‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2) := by
      have h1 : W (clSlow w) ≤ max c₂ d₂ * ‖clSlow w - xStar‖ ^ 2 :=
        hW.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have h2 : U (errorCoord xiEq zStar w) ≤ max c₂ d₂ * ‖errorCoord xiEq zStar w‖ ^ 2 :=
        hU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      dsimp [V]; linarith
    have hmul := mul_le_mul_of_nonneg_left hK (lt_max_of_lt_left (c := d₂) hRed.2.2.2.1).le
    calc
      V w ≤ max c₂ d₂ * (‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2) := hmax_bd
      _ ≤ max c₂ d₂ * (K_hi * ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2) := hmul
      _ = v₂ * ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 := by dsimp [v₂]; ring
  · obtain ⟨hdrift, hWstep⟩ := slow_lyapunov_step_le hPlant hFast hOpt hRed hConvexX hδmax_mem hw
    have hUstep := fast_lyapunov_step_le hPlant hFast hOpt hd₁ hd₂ hd₃ hd₄ hLz0 hLipZ'
      hUvar hUbl hδmax_mem hw hRed.2.2.2.2.2.2.1.le hdrift
    have hsum_V : V (closedLoopStep f g A δ w) - V w ≤
        (-δ * c₃ + δ ^ 2 * Ax) * ‖clSlow w - xStar‖ ^ 2 +
          δ * B * ‖clSlow w - xStar‖ * ‖errorCoord xiEq zStar w‖ +
          (-d₃ + δ * Ay + δ ^ 2 * Cy) * ‖errorCoord xiEq zStar w‖ ^ 2 := by
      dsimp [V, Ax, B, Ay, Cy] at hWstep hUstep ⊢
      linarith
    have hneg_η := hquad ‖clSlow w - xStar‖ ‖errorCoord xiEq zStar w‖
      (norm_nonneg _) (norm_nonneg _)
    have hK := norm_sq_closedLoop_sub_le hFast hOpt hRed hLipZ' hw
    have hdiv : ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 / K_lo_inv ≤
        ‖clSlow w - xStar‖ ^ 2 + ‖errorCoord xiEq zStar w‖ ^ 2 :=
      (div_le_iff₀ hKlo_pos).mpr (hK.trans_eq (mul_comm K_lo_inv _))
    have hmul_η := mul_le_mul_of_nonneg_left hdiv hη.le
    calc
      V (closedLoopStep f g A δ w) - V w ≤ -η * (‖clSlow w - xStar‖ ^ 2 +
          ‖errorCoord xiEq zStar w‖ ^ 2) := hsum_V.trans hneg_η
      _ ≤ -η * (‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 / K_lo_inv) := by linarith
      _ = -v₃ * ‖w - closedLoopEquilibrium xiEq zStar xStar‖ ^ 2 := by dsimp [v₃]; ring

/-- Unconstrained-plant specialization of `th_main` on `X = Set.univ` and `Xi = Set.univ`,
discharging convexity of `X` automatically. -/
theorem th_main_univ
    (hPlant : IsSlowFastPlant f g Set.univ Set.univ Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG Set.univ Set.univ Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL Set.univ Z Uset b₁ b₂ b₃ b₄)
    (hRed : HasExpStableReducedSystem f xiEq zStar W gradW Set.univ xStar δbar₃ c₁ c₂ c₃ c₄ LfR)
    (hLipZ : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n), ‖zStar x₁ - zStar x₂‖ ≤ Lz * ‖x₁ - x₂‖) :
    ∃ δbar ∈ Ioo (0 : ℝ) (min δbar₁ (min δbar₂ δbar₃)), ∀ δ ∈ Ioo (0 : ℝ) δbar,
      Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
        (closedLoopDomain Set.univ Set.univ Z) (closedLoopEquilibrium xiEq zStar xStar) :=
  th_main hPlant hFast hOpt hRed convex_univ fun x₁ _ x₂ _ ↦ hLipZ x₁ x₂

end MainTheorem

end Papers.arxiv_2511_19336
