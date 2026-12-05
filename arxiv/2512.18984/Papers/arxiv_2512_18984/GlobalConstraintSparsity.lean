module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ConstraintJacobian

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Global Constraint Jacobian Active-Stencil Block-Sparsity

Formalizes the exact total Fréchet derivatives (`HasFDerivAt`), directional kernel vanishing off
each active variable stencil, and partial-derivative vanishing on inactive coordinate blocks across
all NLP constraint classes on the full decision vector `NLPDecisionVec` from `arXiv:2512.18984v1`
(Section 5.3, `fig:jacobian_sparsity`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18984.hasFDerivAt_zRefInitialCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealInitialCon`.
* `Papers.arxiv_2512_18984.hasFDerivAt_zRefContinuityCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealContinuityCon`.
* `Papers.arxiv_2512_18984.hasFDerivAt_zRefTerminalCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealTerminalCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zMTEOutageCon`.
* `Papers.arxiv_2512_18984.hasFDerivAt_zRefObstacleCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealObstacleCon`.
* `Papers.arxiv_2512_18984.hasFDerivAt_zRefStateBoxCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealStateBoxCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRefCtrlBoxCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zRealCtrlBoxCon`.
* `Papers.arxiv_2512_18984.matrixMulVecCLM`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zLLStationarityCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zLLCostateRecursionCon`,
  `Papers.arxiv_2512_18984.hasFDerivAt_zLLTransversalityCon`.

## Source correspondence & errata

* `sections/experimental_results.tex` (Section 5.3, `fig:jacobian_sparsity`).
* Source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2512_18984

section GlobalBlockSparsity

private lemma fderiv_eq_zero_of_const_fn {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : G → F} (x : G) (h : ∀ y : G, g y = g x) : fderiv ℝ g x = 0 := by
  rw [show g = fun _ ↦ g x from funext h]; exact fderiv_const_apply (g x)

section NormedBlockSparsity

variable {Nref Nω : ℕ} {E U Λ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Exact Fréchet derivative and block-sparsity of `zRefInitialCon`: active exclusively on
`δX†_0`. -/
theorem hasFDerivAt_zRefInitialCon (x₀ : E) (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRefInitialCon x₀) (projXref 0) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.1 0 = 0 →
      fderiv ℝ (zRefInitialCon x₀) z δz = 0) ∧
    fderiv ℝ (fun t ↦ zRefInitialCon x₀ (updateTref z t)) z.1 = 0 ∧
    (∀ j : Fin (Nref + 1), j ≠ 0 →
      fderiv ℝ (fun xj ↦ zRefInitialCon x₀ (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zRefInitialCon x₀ (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    fderiv ℝ (fun t ↦ zRefInitialCon x₀ (updateTω z t)) z.2.2.2.1 = 0 ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zRefInitialCon x₀ (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zRefInitialCon x₀ (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun lj ↦ zRefInitialCon x₀ (updateΛω z j lj)) (z.2.2.2.2.2.2 j) = 0) := by
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXref 0
  have hd : HasFDerivAt (zRefInitialCon x₀) px z := by
    have hfn : zRefInitialCon x₀ = fun w ↦ px w - x₀ := funext fun w ↦ by simp [px]
    rw [hfn]; exact px.hasFDerivAt.sub_const x₀
  refine ⟨hd, fun δz h0 ↦ by rw [hd.fderiv]; simpa [px] using h0,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩

/-- Exact Fréchet derivative and block-sparsity of `zRealInitialCon`: active exclusively on
`(δT†, δU†, δXω_0)` and zero on all `(δX†, δTω, δXω_{j ≠ 0}, δUω, δΛω)`. -/
theorem hasFDerivAt_zRealInitialCon (Φinit : ℝ → E → (Fin Nref → U) → E) (x₀ : E)
    (z : NLPDecisionVec Nref Nω E U Λ) {DΦ : ℝ × (Fin Nref → U) →L[ℝ] E}
    (hΦ : HasFDerivAt (fun p : ℝ × (Fin Nref → U) ↦ Φinit p.1 x₀ p.2) DΦ (z.1, z.2.2.1)) :
    let S_init : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ × (Fin Nref → U) :=
      projTref.prod projUrefBlock
    HasFDerivAt (zRealInitialCon Φinit x₀) (projXω 0 - DΦ.comp S_init) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.1 = 0 → δz.2.2.1 = 0 → δz.2.2.2.2.1 0 = 0 →
      fderiv ℝ (zRealInitialCon Φinit x₀) z δz = 0) ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zRealInitialCon Φinit x₀ (updateXref z j xj)) (z.2.1 j) = 0) ∧
    fderiv ℝ (fun t ↦ zRealInitialCon Φinit x₀ (updateTω z t)) z.2.2.2.1 = 0 ∧
    (∀ j : Fin (Nω + 1), j ≠ 0 →
      fderiv ℝ (fun xj ↦ zRealInitialCon Φinit x₀ (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zRealInitialCon Φinit x₀ (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun lj ↦ zRealInitialCon Φinit x₀ (updateΛω z j lj)) (z.2.2.2.2.2.2 j) = 0) := by
  intro S_init
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXω 0
  have hSz : S_init z = (z.1, z.2.2.1) := by simp [S_init]
  have hd : HasFDerivAt (zRealInitialCon Φinit x₀) (px - DΦ.comp S_init) z := by
    have hfn : zRealInitialCon Φinit x₀ =
        ⇑px - (fun p : ℝ × (Fin Nref → U) ↦ Φinit p.1 x₀ p.2) ∘ ⇑S_init :=
      funext fun w ↦ by simp [px, S_init]
    rw [hfn]; exact px.hasFDerivAt.sub ((hSz ▸ hΦ).comp z S_init.hasFDerivAt)
  refine ⟨hd, fun δz ht hu hx ↦ ?_,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hS : S_init δz = 0 := by simp [S_init, Prod.ext_iff, ht, hu]
  have hX : px δz = 0 := by simpa [px] using hx
  simp [hS, hX]

/-- Exact Fréchet derivative and banded block-sparsity of leader continuity `zRefContinuityCon`:
active exclusively on `(δT†, δX†_{k.castSucc}, δX†_{k.succ}, δU†_k)` and zero on all follower
blocks `(δTω, δXω, δUω, δΛω)` and off-band nominal nodes. -/
theorem hasFDerivAt_zRefContinuityCon (Φref : Fin Nref → ℝ → E → U → E) (k : Fin Nref)
    (z : NLPDecisionVec Nref Nω E U Λ) {DΦ : ℝ × E × U →L[ℝ] E}
    (hΦ : HasFDerivAt (fun p : ℝ × E × U ↦ Φref k p.1 p.2.1 p.2.2) DΦ
      (z.1, z.2.1 k.castSucc, z.2.2.1 k)) :
    let S_ref : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ × E × U :=
      projTref.prod ((projXref k.castSucc).prod (projUref k))
    HasFDerivAt (zRefContinuityCon Φref k) (projXref k.succ - DΦ.comp S_ref) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ,
      δz.1 = 0 → δz.2.1 k.castSucc = 0 → δz.2.1 k.succ = 0 → δz.2.2.1 k = 0 →
      fderiv ℝ (zRefContinuityCon Φref k) z δz = 0) ∧
    (∀ j : Fin (Nref + 1), j ≠ k.castSucc → j ≠ k.succ →
      fderiv ℝ (fun xj ↦ zRefContinuityCon Φref k (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref, j ≠ k →
      fderiv ℝ (fun uj ↦ zRefContinuityCon Φref k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    fderiv ℝ (fun t ↦ zRefContinuityCon Φref k (updateTω z t)) z.2.2.2.1 = 0 ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zRefContinuityCon Φref k (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zRefContinuityCon Φref k (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun lj ↦ zRefContinuityCon Φref k (updateΛω z j lj)) (z.2.2.2.2.2.2 j) = 0) := by
  intro S_ref
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXref k.succ
  have hSz : S_ref z = (z.1, z.2.1 k.castSucc, z.2.2.1 k) := by simp [S_ref]
  have hd : HasFDerivAt (zRefContinuityCon Φref k) (px - DΦ.comp S_ref) z := by
    have hfn : zRefContinuityCon Φref k =
        ⇑px - (fun p : ℝ × E × U ↦ Φref k p.1 p.2.1 p.2.2) ∘ ⇑S_ref :=
      funext fun w ↦ by simp [px, S_ref]
    rw [hfn]; exact px.hasFDerivAt.sub ((hSz ▸ hΦ).comp z S_ref.hasFDerivAt)
  refine ⟨hd, fun δz ht hx0 hx1 hu ↦ ?_,
    fun j hj0 hj1 ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by
      simp [Function.update_of_ne hj0.symm, Function.update_of_ne hj1.symm],
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hS : S_ref δz = 0 := by simp [S_ref, Prod.ext_iff, ht, hx0, hu]
  have hX : px δz = 0 := by simpa [px] using hx1
  simp [hS, hX]

/-- Exact Fréchet derivative and banded block-sparsity of follower continuity
`zRealContinuityCon`: active exclusively on `(δTω, δXω_{k.castSucc}, δXω_{k.succ}, δUω_k)` and
zero on all leader variables `(δT†, δX†, δU†)`, costates `δΛω`, and off-band realization nodes. -/
theorem hasFDerivAt_zRealContinuityCon (Φω : Fin Nω → ℝ → E → U → E) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω E U Λ) {DΦ : ℝ × E × U →L[ℝ] E}
    (hΦ : HasFDerivAt (fun p : ℝ × E × U ↦ Φω k p.1 p.2.1 p.2.2) DΦ
      (z.2.2.2.1, z.2.2.2.2.1 k.castSucc, z.2.2.2.2.2.1 k)) :
    let S_ω : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ × E × U :=
      projTω.prod ((projXω k.castSucc).prod (projUω k))
    HasFDerivAt (zRealContinuityCon Φω k) (projXω k.succ - DΦ.comp S_ω) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ,
      δz.2.2.2.1 = 0 → δz.2.2.2.2.1 k.castSucc = 0 → δz.2.2.2.2.1 k.succ = 0 →
      δz.2.2.2.2.2.1 k = 0 → fderiv ℝ (zRealContinuityCon Φω k) z δz = 0) ∧
    fderiv ℝ (fun t ↦ zRealContinuityCon Φω k (updateTref z t)) z.1 = 0 ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zRealContinuityCon Φω k (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zRealContinuityCon Φω k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k.castSucc → j ≠ k.succ →
      fderiv ℝ (fun xj ↦ zRealContinuityCon Φω k (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω, j ≠ k →
      fderiv ℝ (fun uj ↦ zRealContinuityCon Φω k (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun lj ↦ zRealContinuityCon Φω k (updateΛω z j lj)) (z.2.2.2.2.2.2 j) = 0) := by
  intro S_ω
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXω k.succ
  have hSz : S_ω z = (z.2.2.2.1, z.2.2.2.2.1 k.castSucc, z.2.2.2.2.2.1 k) := by simp [S_ω]
  have hd : HasFDerivAt (zRealContinuityCon Φω k) (px - DΦ.comp S_ω) z := by
    have hfn : zRealContinuityCon Φω k =
        ⇑px - (fun p : ℝ × E × U ↦ Φω k p.1 p.2.1 p.2.2) ∘ ⇑S_ω :=
      funext fun w ↦ by simp [px, S_ω]
    rw [hfn]; exact px.hasFDerivAt.sub ((hSz ▸ hΦ).comp z S_ω.hasFDerivAt)
  refine ⟨hd, fun δz ht hx0 hx1 hu ↦ ?_,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj0 hj1 ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by
      simp [Function.update_of_ne hj0.symm, Function.update_of_ne hj1.symm],
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hS : S_ω δz = 0 := by simp [S_ω, Prod.ext_iff, ht, hx0, hu]
  have hX : px δz = 0 := by simpa [px] using hx1
  simp [hS, hX]

/-- Exact Fréchet derivative and block-sparsity of `zRefTerminalCon`: active exclusively on
`δX†_{Fin.last Nref}`. -/
theorem hasFDerivAt_zRefTerminalCon (x₁ : E) (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRefTerminalCon x₁) (projXref (Fin.last Nref)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.1 (Fin.last Nref) = 0 →
      fderiv ℝ (zRefTerminalCon x₁) z δz = 0) ∧
    (∀ j : Fin (Nref + 1), j ≠ Fin.last Nref →
      fderiv ℝ (fun xj ↦ zRefTerminalCon x₁ (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zRefTerminalCon x₁ (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) := by
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXref (Fin.last Nref)
  have hd : HasFDerivAt (zRefTerminalCon x₁) px z := by
    have hfn : zRefTerminalCon x₁ = fun w ↦ px w - x₁ := funext fun w ↦ by simp [px]
    rw [hfn]; exact px.hasFDerivAt.sub_const x₁
  refine ⟨hd, fun δz hN ↦ by rw [hd.fderiv]; simpa [px] using hN,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩

/-- Exact Fréchet derivative and block-sparsity of `zRealTerminalCon`: active exclusively on
`δXω_{Fin.last Nω}`. -/
theorem hasFDerivAt_zRealTerminalCon (x₁ : E) (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRealTerminalCon x₁) (projXω (Fin.last Nω)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.2.2.1 (Fin.last Nω) = 0 →
      fderiv ℝ (zRealTerminalCon x₁) z δz = 0) ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zRealTerminalCon x₁ (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ Fin.last Nω →
      fderiv ℝ (fun xj ↦ zRealTerminalCon x₁ (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) := by
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXω (Fin.last Nω)
  have hd : HasFDerivAt (zRealTerminalCon x₁) px z := by
    have hfn : zRealTerminalCon x₁ = fun w ↦ px w - x₁ := funext fun w ↦ by simp [px]
    rw [hfn]; exact px.hasFDerivAt.sub_const x₁
  refine ⟨hd, fun δz hN ↦ by rw [hd.fderiv]; simpa [px] using hN,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩

/-- Exact Fréchet derivative and block-sparsity of `zMTEOutageCon k`: active exclusively on
`δUω_k`. -/
theorem hasFDerivAt_zMTEOutageCon (k : Fin Nω) (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zMTEOutageCon k) (projUω k) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.2.2.2.1 k = 0 →
      fderiv ℝ (zMTEOutageCon k) z δz = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zMTEOutageCon k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω, j ≠ k →
      fderiv ℝ (fun uj ↦ zMTEOutageCon k (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun lj ↦ zMTEOutageCon k (updateΛω z j lj)) (z.2.2.2.2.2.2 j) = 0) := by
  let pu : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U := projUω k
  have hd : HasFDerivAt (zMTEOutageCon k) pu z := by
    have hfn : zMTEOutageCon k = ⇑pu := funext fun w ↦ by simp [pu]
    rw [hfn]; exact pu.hasFDerivAt
  refine ⟨hd, fun δz hu ↦ by rw [hd.fderiv]; simpa [pu] using hu,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩

/-- Exact Fréchet derivative and block-sparsity of nominal spherical obstacle avoidance
`zRefObstacleCon` away from `posProj (X†_k) ≠ rObs`: active exclusively on `δX†_k` with gradient
`-‖Δp‖⁻¹ • (innerSL ℝ Δp) ∘ posProj ∘ projXref k`. -/
theorem hasFDerivAt_zRefObstacleCon {np : ℕ}
    (posProj : E →L[ℝ] EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) (hne : posProj (z.2.1 k) ≠ rObs) :
    let Δp := posProj (z.2.1 k) - rObs
    let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXref k
    let Dobs : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ :=
      -(‖Δp‖⁻¹ • (innerSL ℝ Δp).comp (posProj.comp px))
    HasFDerivAt (zRefObstacleCon posProj rObs radObs k) Dobs z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.1 k = 0 →
      fderiv ℝ (zRefObstacleCon posProj rObs radObs k) z δz = 0) ∧
    (∀ j : Fin (Nref + 1), j ≠ k →
      fderiv ℝ (fun xj ↦ zRefObstacleCon posProj rObs radObs k (updateXref z j xj))
        (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zRefObstacleCon posProj rObs radObs k (updateXω z j xj))
        (z.2.2.2.2.1 j) = 0) := by
  intro Δp px Dobs
  have hpx : (posProj.comp px) z - rObs = Δp := by simp [px, Δp]
  have hne' : (posProj.comp px) z - rObs ≠ 0 := by rw [hpx]; exact sub_ne_zero.mpr hne
  have hnorm : HasFDerivAt (fun w ↦ ‖(posProj.comp px) w - rObs‖)
      ((‖Δp‖⁻¹ • innerSL ℝ Δp).comp (posProj.comp px)) z := by
    have h0 := (TauCeti.hasFDerivAt_norm_of_ne hne').comp z
      ((posProj.comp px).hasFDerivAt.sub_const rObs)
    rwa [hpx] at h0
  have hd : HasFDerivAt (zRefObstacleCon posProj rObs radObs k) Dobs z := by
    have hfn : zRefObstacleCon posProj rObs radObs k =
        fun w ↦ radObs - ‖(posProj.comp px) w - rObs‖ :=
      funext fun w ↦ by simp [px]
    have hder : (0 : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ) -
        (‖Δp‖⁻¹ • innerSL ℝ Δp).comp (posProj.comp px) = Dobs :=
      ContinuousLinearMap.ext fun v ↦ by simp [Dobs]
    rw [hfn, ← hder]; exact (hasFDerivAt_const radObs z).sub hnorm
  refine ⟨hd, fun δz hx ↦ ?_,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hX : px δz = 0 := by simpa [px] using hx
  simp [Dobs, hX]

/-- Exact Fréchet derivative and block-sparsity of realization spherical obstacle avoidance
`zRealObstacleCon` away from `posProj (Xω_k) ≠ rObs`: active exclusively on `δXω_k`. -/
theorem hasFDerivAt_zRealObstacleCon {np : ℕ}
    (posProj : E →L[ℝ] EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nω + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) (hne : posProj (z.2.2.2.2.1 k) ≠ rObs) :
    let Δp := posProj (z.2.2.2.2.1 k) - rObs
    let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXω k
    let Dobs : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ :=
      -(‖Δp‖⁻¹ • (innerSL ℝ Δp).comp (posProj.comp px))
    HasFDerivAt (zRealObstacleCon posProj rObs radObs k) Dobs z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.2.2.1 k = 0 →
      fderiv ℝ (zRealObstacleCon posProj rObs radObs k) z δz = 0) ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zRealObstacleCon posProj rObs radObs k (updateXref z j xj))
        (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k →
      fderiv ℝ (fun xj ↦ zRealObstacleCon posProj rObs radObs k (updateXω z j xj))
        (z.2.2.2.2.1 j) = 0) := by
  intro Δp px Dobs
  have hpx : (posProj.comp px) z - rObs = Δp := by simp [px, Δp]
  have hne' : (posProj.comp px) z - rObs ≠ 0 := by rw [hpx]; exact sub_ne_zero.mpr hne
  have hnorm : HasFDerivAt (fun w ↦ ‖(posProj.comp px) w - rObs‖)
      ((‖Δp‖⁻¹ • innerSL ℝ Δp).comp (posProj.comp px)) z := by
    have h0 := (TauCeti.hasFDerivAt_norm_of_ne hne').comp z
      ((posProj.comp px).hasFDerivAt.sub_const rObs)
    rwa [hpx] at h0
  have hd : HasFDerivAt (zRealObstacleCon posProj rObs radObs k) Dobs z := by
    have hfn : zRealObstacleCon posProj rObs radObs k =
        fun w ↦ radObs - ‖(posProj.comp px) w - rObs‖ :=
      funext fun w ↦ by simp [px]
    have hder : (0 : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ) -
        (‖Δp‖⁻¹ • innerSL ℝ Δp).comp (posProj.comp px) = Dobs :=
      ContinuousLinearMap.ext fun v ↦ by simp [Dobs]
    rw [hfn, ← hder]; exact (hasFDerivAt_const radObs z).sub hnorm
  refine ⟨hd, fun δz hx ↦ ?_,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩
  rw [hd.fderiv]
  have hX : px δz = 0 := by simpa [px] using hx
  simp [Dobs, hX]

/-- Exact Fréchet derivative and block-sparsity of nominal state box bounds `zRefStateBoxCon`:
active exclusively on `δX†_k`. -/
theorem hasFDerivAt_zRefStateBoxCon (lo hi : Fin (Nref + 1) → E) (k : Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRefStateBoxCon lo hi k) ((-(projXref k)).prod (projXref k)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.1 k = 0 →
      fderiv ℝ (zRefStateBoxCon lo hi k) z δz = 0) ∧
    (∀ j : Fin (Nref + 1), j ≠ k →
      fderiv ℝ (fun xj ↦ zRefStateBoxCon lo hi k (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zRefStateBoxCon lo hi k (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) := by
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXref k
  have h1 : HasFDerivAt (fun w ↦ lo k - px w) (-px) z := by
    have hfn : (fun w ↦ lo k - px w) = ((fun _ ↦ lo k) - ⇑px) := rfl
    have hder : -px = 0 - px := (zero_sub _).symm
    rw [hfn, hder]; exact (hasFDerivAt_const (lo k) z).sub px.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ px w - hi k) px z := px.hasFDerivAt.sub_const (hi k)
  have hd : HasFDerivAt (zRefStateBoxCon lo hi k) ((-px).prod px) z := by
    have hfn : zRefStateBoxCon lo hi k = fun w ↦ (lo k - px w, px w - hi k) :=
      funext fun w ↦ by simp [px]
    rw [hfn]; exact h1.prodMk h2
  refine ⟨hd, fun δz hx ↦ ?_,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hX : px δz = 0 := by simpa [px] using hx
  simp [hX]

/-- Exact Fréchet derivative and block-sparsity of realization state box bounds `zRealStateBoxCon`:
active exclusively on `δXω_k`. -/
theorem hasFDerivAt_zRealStateBoxCon (lo hi : Fin (Nω + 1) → E) (k : Fin (Nω + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRealStateBoxCon lo hi k) ((-(projXω k)).prod (projXω k)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.2.2.1 k = 0 →
      fderiv ℝ (zRealStateBoxCon lo hi k) z δz = 0) ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zRealStateBoxCon lo hi k (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k →
      fderiv ℝ (fun xj ↦ zRealStateBoxCon lo hi k (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) := by
  let px : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E := projXω k
  have h1 : HasFDerivAt (fun w ↦ lo k - px w) (-px) z := by
    have hfn : (fun w ↦ lo k - px w) = ((fun _ ↦ lo k) - ⇑px) := rfl
    have hder : -px = 0 - px := (zero_sub _).symm
    rw [hfn, hder]; exact (hasFDerivAt_const (lo k) z).sub px.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ px w - hi k) px z := px.hasFDerivAt.sub_const (hi k)
  have hd : HasFDerivAt (zRealStateBoxCon lo hi k) ((-px).prod px) z := by
    have hfn : zRealStateBoxCon lo hi k = fun w ↦ (lo k - px w, px w - hi k) :=
      funext fun w ↦ by simp [px]
    rw [hfn]; exact h1.prodMk h2
  refine ⟨hd, fun δz hx ↦ ?_,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩
  rw [hd.fderiv]
  have hX : px δz = 0 := by simpa [px] using hx
  simp [hX]

/-- Exact Fréchet derivative and block-sparsity of nominal control box bounds `zRefCtrlBoxCon`:
active exclusively on `δU†_k`. -/
theorem hasFDerivAt_zRefCtrlBoxCon (lo hi : Fin Nref → U) (k : Fin Nref)
    (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRefCtrlBoxCon lo hi k) ((-(projUref k)).prod (projUref k)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.1 k = 0 →
      fderiv ℝ (zRefCtrlBoxCon lo hi k) z δz = 0) ∧
    (∀ j : Fin Nref, j ≠ k →
      fderiv ℝ (fun uj ↦ zRefCtrlBoxCon lo hi k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zRefCtrlBoxCon lo hi k (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) := by
  let pu : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U := projUref k
  have h1 : HasFDerivAt (fun w ↦ lo k - pu w) (-pu) z := by
    have hfn : (fun w ↦ lo k - pu w) = ((fun _ ↦ lo k) - ⇑pu) := rfl
    have hder : -pu = 0 - pu := (zero_sub _).symm
    rw [hfn, hder]; exact (hasFDerivAt_const (lo k) z).sub pu.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ pu w - hi k) pu z := pu.hasFDerivAt.sub_const (hi k)
  have hd : HasFDerivAt (zRefCtrlBoxCon lo hi k) ((-pu).prod pu) z := by
    have hfn : zRefCtrlBoxCon lo hi k = fun w ↦ (lo k - pu w, pu w - hi k) :=
      funext fun w ↦ by simp [pu]
    rw [hfn]; exact h1.prodMk h2
  refine ⟨hd, fun δz hu ↦ ?_,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp⟩
  rw [hd.fderiv]
  have hU : pu δz = 0 := by simpa [pu] using hu
  simp [hU]

/-- Exact Fréchet derivative and block-sparsity of realization control box bounds
`zRealCtrlBoxCon`: active exclusively on `δUω_k`. -/
theorem hasFDerivAt_zRealCtrlBoxCon (lo hi : Fin Nω → U) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω E U Λ) :
    HasFDerivAt (zRealCtrlBoxCon lo hi k) ((-(projUω k)).prod (projUω k)) z ∧
    (∀ δz : NLPDecisionVec Nref Nω E U Λ, δz.2.2.2.2.2.1 k = 0 →
      fderiv ℝ (zRealCtrlBoxCon lo hi k) z δz = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zRealCtrlBoxCon lo hi k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω, j ≠ k →
      fderiv ℝ (fun uj ↦ zRealCtrlBoxCon lo hi k (updateUω z j uj)) (z.2.2.2.2.2.1 j) = 0) := by
  let pu : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U := projUω k
  have h1 : HasFDerivAt (fun w ↦ lo k - pu w) (-pu) z := by
    have hfn : (fun w ↦ lo k - pu w) = ((fun _ ↦ lo k) - ⇑pu) := rfl
    have hder : -pu = 0 - pu := (zero_sub _).symm
    rw [hfn, hder]; exact (hasFDerivAt_const (lo k) z).sub pu.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ pu w - hi k) pu z := pu.hasFDerivAt.sub_const (hi k)
  have hd : HasFDerivAt (zRealCtrlBoxCon lo hi k) ((-pu).prod pu) z := by
    have hfn : zRealCtrlBoxCon lo hi k = fun w ↦ (lo k - pu w, pu w - hi k) :=
      funext fun w ↦ by simp [pu]
    rw [hfn]; exact h1.prodMk h2
  refine ⟨hd, fun δz hu ↦ ?_,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩
  rw [hd.fderiv]
  have hU : pu δz = 0 := by simpa [pu] using hu
  simp [hU]

end NormedBlockSparsity

section LLKKTBlockSparsity

/-- Continuous linear map `v ↦ M *ᵥ v` on finite coordinate spaces without `[DecidableEq]`. -/
def matrixMulVecCLM {p q : Type*} [Fintype q] (M : Matrix p q ℝ) : (q → ℝ) →L[ℝ] (p → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : q, M i j • ContinuousLinearMap.proj j

@[simp, grind =] theorem matrixMulVecCLM_apply {p q : Type*} [Fintype q] (M : Matrix p q ℝ)
    (v : q → ℝ) : matrixMulVecCLM M v = M *ᵥ v := by
  ext i; simp [matrixMulVecCLM, Matrix.mulVec, dotProduct]

private def timeMatrixMulVecCLM {p q : Type*} [Fintype q]
    (M₀ M' : Matrix p q ℝ) (v₀ : q → ℝ) : (ℝ × (q → ℝ)) →L[ℝ] (p → ℝ) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (q → ℝ)) (M' *ᵥ v₀) +
    (matrixMulVecCLM M₀).comp (ContinuousLinearMap.snd ℝ ℝ (q → ℝ))

private lemma hasFDerivAt_timeMatrix_mulVec {p q : Type*} [Fintype q]
    (M : ℝ → Matrix p q ℝ) (M' : Matrix p q ℝ) (t₀ : ℝ) (v₀ : q → ℝ)
    (hM : ∀ i j, HasDerivAt (fun t : ℝ ↦ M t i j) (M' i j) t₀) :
    HasFDerivAt (fun tv : ℝ × (q → ℝ) ↦ M tv.1 *ᵥ tv.2)
      (timeMatrixMulVecCLM (M t₀) M' v₀) (t₀, v₀) := by
  let compD : p → (ℝ × (q → ℝ)) →L[ℝ] ℝ := fun i ↦
    ∑ j : q, (M t₀ i j • ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ _)) +
      v₀ j • ((ContinuousLinearMap.toSpanSingleton ℝ (M' i j)).comp
        (ContinuousLinearMap.fst ℝ ℝ (q → ℝ))))
  have hpi : timeMatrixMulVecCLM (M t₀) M' v₀ = ContinuousLinearMap.pi compD := by
    apply ContinuousLinearMap.ext; intro ⟨δt, δv⟩; ext i
    simp only [timeMatrixMulVecCLM, compD, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      matrixMulVecCLM_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpi, hasFDerivAt_pi]; intro i
  have hfn : (fun tv : ℝ × (q → ℝ) ↦ (M tv.1 *ᵥ tv.2) i) =
      ∑ j : q, (((fun t : ℝ ↦ M t i j) ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ (q → ℝ))) *
        ⇑((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (q → ℝ)))) := by
    funext tv; simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  have hs := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    ((hM i j).hasFDerivAt.comp (t₀, v₀)
      (ContinuousLinearMap.fst ℝ ℝ (q → ℝ)).hasFDerivAt).mul
    (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (q → ℝ))).hasFDerivAt)
  simpa only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply] using hs

variable {Nref Nω : ℕ} {n m : Type*} [Fintype n] [Fintype m]

/-- Exact Fréchet derivative and block-sparsity of lower-level stationarity `zLLStationarityCon`:
active exclusively on `(δTω, δU†_{πCtrl k}, δUω_k, δΛω_{k.castSucc})` and zero on `δT†`, all
states `(δX†, δXω)`, and all off-stencil controls and costates. -/
theorem hasFDerivAt_zLLStationarityCon
    (R : Matrix m m ℝ) (B : Fin Nω → ℝ → Matrix n m ℝ) (B' : Matrix n m ℝ)
    (πCtrl : Fin Nω → Fin Nref) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ))
    (hB : ∀ i j, HasDerivAt (fun t : ℝ ↦ B k t i j) (B' i j) z.2.2.2.1) :
    let L_ctrl : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (m → ℝ) :=
      (matrixMulVecCLM R).comp (projUω k - projUref (πCtrl k))
    let L_adj : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (m → ℝ) :=
      ContinuousLinearMap.smulRight projTω (B'ᵀ *ᵥ z.2.2.2.2.2.2 k.castSucc) +
        (matrixMulVecCLM (B k z.2.2.2.1)ᵀ).comp (projΛω k.castSucc)
    HasFDerivAt (zLLStationarityCon R B πCtrl k) (L_ctrl + L_adj) z ∧
    (∀ δz : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ),
      δz.2.2.2.1 = 0 → δz.2.2.1 (πCtrl k) = 0 → δz.2.2.2.2.2.1 k = 0 →
      δz.2.2.2.2.2.2 k.castSucc = 0 → fderiv ℝ (zLLStationarityCon R B πCtrl k) z δz = 0) ∧
    fderiv ℝ (fun t ↦ zLLStationarityCon R B πCtrl k (updateTref z t)) z.1 = 0 ∧
    (∀ j : Fin (Nref + 1),
      fderiv ℝ (fun xj ↦ zLLStationarityCon R B πCtrl k (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref, j ≠ πCtrl k →
      fderiv ℝ (fun uj ↦ zLLStationarityCon R B πCtrl k (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1),
      fderiv ℝ (fun xj ↦ zLLStationarityCon R B πCtrl k (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω, j ≠ k →
      fderiv ℝ (fun uj ↦ zLLStationarityCon R B πCtrl k (updateUω z j uj))
        (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k.castSucc →
      fderiv ℝ (fun lj ↦ zLLStationarityCon R B πCtrl k (updateΛω z j lj))
        (z.2.2.2.2.2.2 j) = 0) := by
  intro L_ctrl L_adj
  let S_adj : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (ℝ × (n → ℝ)) :=
    projTω.prod (projΛω k.castSucc)
  have hS_adj : S_adj z = (z.2.2.2.1, z.2.2.2.2.2.2 k.castSucc) := by simp [S_adj]
  have hbase := hasFDerivAt_timeMatrix_mulVec (fun t ↦ (B k t)ᵀ) B'ᵀ
    z.2.2.2.1 (z.2.2.2.2.2.2 k.castSucc) (fun i j ↦ hB j i)
  rw [← hS_adj] at hbase
  have hadj := hbase.comp z S_adj.hasFDerivAt
  have hd : HasFDerivAt (zLLStationarityCon R B πCtrl k) (L_ctrl + L_adj) z := by
    have hfn : zLLStationarityCon R B πCtrl k =
        ⇑L_ctrl + (fun tv : ℝ × (n → ℝ) ↦ (B k tv.1)ᵀ *ᵥ tv.2) ∘ ⇑S_adj := by
      funext w; simp [zLLStationarityCon_apply, L_ctrl, S_adj, Matrix.mulVec_sub]
    have hder : L_ctrl + (timeMatrixMulVecCLM (B k z.2.2.2.1)ᵀ B'ᵀ
        (z.2.2.2.2.2.2 k.castSucc)).comp S_adj = L_ctrl + L_adj := by
      apply ContinuousLinearMap.ext; intro δz; ext i
      simp [L_adj, S_adj, timeMatrixMulVecCLM]
    rw [hfn, ← hder]; exact L_ctrl.hasFDerivAt.add hadj
  refine ⟨hd, fun δz ht huref huω hlam ↦ ?_,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩
  rw [hd.fderiv]
  have h1 : projTω δz = 0 := by simpa using ht
  have h2 : projUref (πCtrl k) δz = 0 := by simpa using huref
  have h3 : projUω k δz = 0 := by simpa using huω
  have h4 : projΛω k.castSucc δz = 0 := by simpa using hlam
  simp [L_ctrl, L_adj, h1, h2, h3, h4]

/-- Exact Fréchet derivative and block-sparsity of lower-level costate recursion
`zLLCostateRecursionCon`: active exclusively on
`(δTω, δΛω_{k.castSucc}, δΛω_{k.succ}, δXω_{k.castSucc}, δX†_{πState k.castSucc})` and zero on
`δT†`, all controls `(δU†, δUω)`, and off-stencil state and costate nodes. -/
theorem hasFDerivAt_zLLCostateRecursionCon
    (Ψ Γ : Fin Nω → ℝ → Matrix n n ℝ) (Ψ' Γ' : Matrix n n ℝ)
    (πState : Fin (Nω + 1) → Fin (Nref + 1)) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ))
    (hΨ : ∀ i j, HasDerivAt (fun t : ℝ ↦ Ψ k t i j) (Ψ' i j) z.2.2.2.1)
    (hΓ : ∀ i j, HasDerivAt (fun t : ℝ ↦ Γ k t i j) (Γ' i j) z.2.2.2.1) :
    let eX := z.2.2.2.2.1 k.castSucc - z.2.1 (πState k.castSucc)
    let L_Ψ : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (n → ℝ) :=
      ContinuousLinearMap.smulRight projTω (Ψ' *ᵥ z.2.2.2.2.2.2 k.castSucc) +
        (matrixMulVecCLM (Ψ k z.2.2.2.1)).comp (projΛω k.castSucc)
    let L_Γ : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (n → ℝ) :=
      ContinuousLinearMap.smulRight projTω (Γ' *ᵥ eX) +
        (matrixMulVecCLM (Γ k z.2.2.2.1)).comp
          (projXω k.castSucc - projXref (πState k.castSucc))
    HasFDerivAt (zLLCostateRecursionCon Ψ Γ πState k) (-(projΛω k.succ) + L_Ψ + L_Γ) z ∧
    (∀ δz : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ),
      δz.2.2.2.1 = 0 → δz.2.2.2.2.2.2 k.castSucc = 0 → δz.2.2.2.2.2.2 k.succ = 0 →
      δz.2.2.2.2.1 k.castSucc = 0 → δz.2.1 (πState k.castSucc) = 0 →
      fderiv ℝ (zLLCostateRecursionCon Ψ Γ πState k) z δz = 0) ∧
    fderiv ℝ (fun t ↦ zLLCostateRecursionCon Ψ Γ πState k (updateTref z t)) z.1 = 0 ∧
    (∀ j : Fin (Nref + 1), j ≠ πState k.castSucc →
      fderiv ℝ (fun xj ↦ zLLCostateRecursionCon Ψ Γ πState k (updateXref z j xj))
        (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zLLCostateRecursionCon Ψ Γ πState k (updateUref z j uj))
        (z.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k.castSucc →
      fderiv ℝ (fun xj ↦ zLLCostateRecursionCon Ψ Γ πState k (updateXω z j xj))
        (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zLLCostateRecursionCon Ψ Γ πState k (updateUω z j uj))
        (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ k.castSucc → j ≠ k.succ →
      fderiv ℝ (fun lj ↦ zLLCostateRecursionCon Ψ Γ πState k (updateΛω z j lj))
        (z.2.2.2.2.2.2 j) = 0) := by
  intro eX L_Ψ L_Γ
  let pLam : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (n → ℝ) := projΛω k.succ
  let S₁ : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (ℝ × (n → ℝ)) :=
    projTω.prod (projΛω k.castSucc)
  let S₂ : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (ℝ × (n → ℝ)) :=
    projTω.prod (projXω k.castSucc - projXref (πState k.castSucc))
  have hS₁ : S₁ z = (z.2.2.2.1, z.2.2.2.2.2.2 k.castSucc) := by simp [S₁]
  have hS₂ : S₂ z = (z.2.2.2.1, eX) := by simp [S₂, eX]
  have hbase1 := hasFDerivAt_timeMatrix_mulVec (Ψ k) Ψ' z.2.2.2.1
    (z.2.2.2.2.2.2 k.castSucc) hΨ
  rw [← hS₁] at hbase1
  have h1 := hbase1.comp z S₁.hasFDerivAt
  have hbase2 := hasFDerivAt_timeMatrix_mulVec (Γ k) Γ' z.2.2.2.1 eX hΓ
  rw [← hS₂] at hbase2
  have h2 := hbase2.comp z S₂.hasFDerivAt
  have hd : HasFDerivAt (zLLCostateRecursionCon Ψ Γ πState k)
      (-pLam + L_Ψ + L_Γ) z := by
    have hfn : zLLCostateRecursionCon Ψ Γ πState k =
        ⇑(-pLam) + (fun tv : ℝ × (n → ℝ) ↦ Ψ k tv.1 *ᵥ tv.2) ∘ ⇑S₁ +
          (fun tv : ℝ × (n → ℝ) ↦ Γ k tv.1 *ᵥ tv.2) ∘ ⇑S₂ := by
      funext w; simp [zLLCostateRecursionCon_apply, pLam, S₁, S₂]
    have hder : -pLam +
        (timeMatrixMulVecCLM (Ψ k z.2.2.2.1) Ψ' (z.2.2.2.2.2.2 k.castSucc)).comp S₁ +
        (timeMatrixMulVecCLM (Γ k z.2.2.2.1) Γ' eX).comp S₂ =
        -pLam + L_Ψ + L_Γ := by
      apply ContinuousLinearMap.ext; intro δz; ext i
      simp [L_Ψ, L_Γ, S₁, S₂, eX, timeMatrixMulVecCLM, Matrix.mulVec_sub]
    rw [hfn, ← hder]; exact ((-pLam).hasFDerivAt.add h1).add h2
  refine ⟨hd, fun δz ht hl0 hl1 hxω hxref ↦ ?_,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj0 hj1 ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by
      simp [Function.update_of_ne hj0.symm, Function.update_of_ne hj1.symm]⟩
  rw [hd.fderiv]
  have h_t : projTω δz = 0 := by simpa using ht
  have h_l0 : projΛω k.castSucc δz = 0 := by simpa using hl0
  have h_l1 : pLam δz = 0 := by simpa [pLam] using hl1
  have h_xω : projXω k.castSucc δz = 0 := by simpa using hxω
  have h_xr : projXref (πState k.castSucc) δz = 0 := by simpa using hxref
  simp [L_Ψ, L_Γ, h_t, h_l0, h_l1, h_xω, h_xr]

/-- Exact Fréchet derivative and block-sparsity of lower-level transversality
`zLLTransversalityCon`: continuous linear and active exclusively on
`(δΛω_{Fin.last Nω}, δXω_{Fin.last Nω}, δX†_{πState (Fin.last Nω)})`. -/
theorem hasFDerivAt_zLLTransversalityCon
    (Qf : Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) :
    let L_trans : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) →L[ℝ] (n → ℝ) :=
      projΛω (Fin.last Nω) -
        (2 : ℝ) • (matrixMulVecCLM Qf).comp
          (projXω (Fin.last Nω) - projXref (πState (Fin.last Nω)))
    HasFDerivAt (zLLTransversalityCon Qf πState) L_trans z ∧
    (∀ δz : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ),
      δz.2.2.2.2.2.2 (Fin.last Nω) = 0 → δz.2.2.2.2.1 (Fin.last Nω) = 0 →
      δz.2.1 (πState (Fin.last Nω)) = 0 →
      fderiv ℝ (zLLTransversalityCon Qf πState) z δz = 0) ∧
    fderiv ℝ (fun t ↦ zLLTransversalityCon Qf πState (updateTref z t)) z.1 = 0 ∧
    (∀ j : Fin (Nref + 1), j ≠ πState (Fin.last Nω) →
      fderiv ℝ (fun xj ↦ zLLTransversalityCon Qf πState (updateXref z j xj)) (z.2.1 j) = 0) ∧
    (∀ j : Fin Nref,
      fderiv ℝ (fun uj ↦ zLLTransversalityCon Qf πState (updateUref z j uj)) (z.2.2.1 j) = 0) ∧
    fderiv ℝ (fun t ↦ zLLTransversalityCon Qf πState (updateTω z t)) z.2.2.2.1 = 0 ∧
    (∀ j : Fin (Nω + 1), j ≠ Fin.last Nω →
      fderiv ℝ (fun xj ↦ zLLTransversalityCon Qf πState (updateXω z j xj)) (z.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin Nω,
      fderiv ℝ (fun uj ↦ zLLTransversalityCon Qf πState (updateUω z j uj))
        (z.2.2.2.2.2.1 j) = 0) ∧
    (∀ j : Fin (Nω + 1), j ≠ Fin.last Nω →
      fderiv ℝ (fun lj ↦ zLLTransversalityCon Qf πState (updateΛω z j lj))
        (z.2.2.2.2.2.2 j) = 0) := by
  intro L_trans
  have hd : HasFDerivAt (zLLTransversalityCon Qf πState) L_trans z := by
    have hfn : zLLTransversalityCon Qf πState = ⇑L_trans :=
      funext fun w ↦ by simp [zLLTransversalityCon_apply, L_trans, Matrix.mulVec_sub]
    rw [hfn]; exact L_trans.hasFDerivAt
  refine ⟨hd, fun δz hl hxω hxref ↦ ?_,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm],
    fun _ ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp,
    fun j hj ↦ fderiv_eq_zero_of_const_fn _ fun _ ↦ by simp [Function.update_of_ne hj.symm]⟩
  rw [hd.fderiv]
  have h1 : projΛω (Fin.last Nω) δz = 0 := by simpa using hl
  have h2 : projXω (Fin.last Nω) δz = 0 := by simpa using hxω
  have h3 : projXref (πState (Fin.last Nω)) δz = 0 := by simpa using hxref
  simp [L_trans, h1, h2, h3]

end LLKKTBlockSparsity

end GlobalBlockSparsity

end Papers.arxiv_2512_18984
