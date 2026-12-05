module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2508_10540.BoundaryDivergence
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Section 2 (Part II): First Variation, Stationarity, and Noether's First and Second Theorems

This module proves the fundamental first-variation identity, action stationarity equivalence,
Noether's First Theorem, and Noether's Second Theorem from Section 2 of Nuno Barros e Sá,
*"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), verified under
standard Lean axioms.

## Main Definitions and Theorems

* `lagrangian_variation_eq_eulerLagrange_sub_div` and
  `hasDerivAt_transformedLagrangianDensity`: pointwise and Fréchet-derivative forms of the
  first-variation identity `δS = ∫ (∑_I (δL/δφ_I) δφ_I - ∂_μ B^μ) d^D x` (`\eqref{bum}`).
* `isOnShell_iff_stationary`: equivalence between `IsOnShell L φ` (`\eqref{eom}`) and
  vanishing of the action variation under compactly supported field variations.
* `localSymmetryVariation` and `noetherCurrent`: local parameter-derivative symmetry variation
  `\eqref{transf}` and Noether current `J^μ = B^μ + K^μ` (`\eqref{bumba}`).
* `noether_first_theorem` and `spacetimeDiv_noetherCurrent_eq_zero_onShell`: off-shell
  divergence identity and on-shell conservation of `J^μ` (`\eqref{bumbum}`).
* `noether_second_integral` and `noether_second_theorem`: integrated and pointwise `A`
  differential relations among the Euler–Lagrange expressions (`\eqref{bquatro}`).

## Source Correspondence

* `main.tex:58-78` (`\eqref{bum}`, `\eqref{cur}`): `lagrangian_variation_eq_eulerLagrange_sub_div`,
  `hasDerivAt_transformedLagrangianDensity`, `isOnShell_iff_stationary`.
* `main.tex:80-104` (`\eqref{transf}`, `\eqref{bumbum}`, `\eqref{bumba}`):
  `localSymmetryVariation`, `noetherCurrent`, `noether_first_theorem`,
  `spacetimeDiv_noetherCurrent_eq_zero_onShell`.
* `main.tex:106-118` (`\eqref{bquatro}`): `noether_second_integral`, `noether_second_theorem`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

/-! ### 1. Fundamental First-Variation Identity and Stationarity -/

/-- Pointwise fundamental first-variation identity:
`δL + ∂_μ(L δx^μ) = ∑_I (δL / δφ_I) δφ_I - ∂_μ B^μ`. -/
theorem lagrangian_variation_eq_eulerLagrange_sub_div {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {δx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (hδx : ∀ μ, ContDiff ℝ ∞ (δx μ)) (x : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ L (jetProlongation (n := n) φ x) (jetProlongation (n := n) δφ x) +
      spacetimeDiv (fun μ y ↦ L (jetProlongation (n := n) φ y) * δx μ y) x =
    ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
      spacetimeDiv (boundaryCurrentB L φ δφ δx) x := by
  have hdivB :
      spacetimeDiv (boundaryCurrentB L φ δφ δx) x =
      spacetimeDiv (boundaryCurrentBVert L φ δφ) x -
      spacetimeDiv (fun μ y ↦ L (jetProlongation (n := n) φ y) * δx μ y) x :=
    spacetimeDiv_sub
      (fun μ ↦ (contDiff_top_boundaryCurrentBVert hL hφ hδφ μ).differentiable (by simp) x)
      (fun μ ↦ ((hL.comp (contDiff_top_jetProlongation hφ)).mul (hδx μ)).differentiable
        (by simp) x)
  rw [hdivB]
  suffices hvert :
      fderiv ℝ L (jetProlongation (n := n) φ x) (jetProlongation (n := n) δφ x) =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
        spacetimeDiv (boundaryCurrentBVert L φ δφ) x by
    linarith
  rw [fderiv_lagrangian_jetProlongation L (jetProlongation φ x) hδφ x]
  have hdiv_vert :
      -spacetimeDiv (boundaryCurrentBVert L φ δφ) x =
      ∑ I : Fin N, ∑ j : Fin n,
        (∑ μ : Fin (j.1 + 1) → Fin D,
          lagrangianJetPartial L I j.succ μ (jetProlongation φ x) *
            iteratedPartial μ (δφ I) x -
         (-1 : ℝ) ^ (j.1 + 1) *
          (∑ μ : Fin (j.1 + 1) → Fin D,
            iteratedPartial μ (fun y ↦
              lagrangianJetPartial L I j.succ μ
                (jetProlongation φ y)) x) *
          δφ I x) := by
    have hsplit : spacetimeDiv (boundaryCurrentBVert L φ δφ) x =
        ∑ I : Fin N, ∑ j : Fin n,
          spacetimeDiv (fun μ₁ y ↦ ∑ i : Fin (j.1 + 1),
            (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
                iteratedPartial α (fun z ↦
                  lagrangianJetPartial L I j.succ
                    ((Fin.cons μ₁ (Fin.append α β)) ∘
                      finCongr (by
                        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                        change (j.succ : ℕ) = i.1 + (j.1 - i.1) + 1
                        simp only [Fin.val_succ]; omega))
                    (jetProlongation φ z) *
                  iteratedPartial β (δφ I) z) y) x := by
      simp only [spacetimeDiv_apply]
      have hB : ∀ μ₁ : Fin D,
          partialDeriv μ₁ (boundaryCurrentBVert L φ δφ μ₁) x =
          ∑ I : Fin N, ∑ j : Fin n,
            partialDeriv μ₁ (fun y ↦ ∑ i : Fin (j.1 + 1),
              (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
                ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
                  iteratedPartial α (fun z ↦
                    lagrangianJetPartial L I j.succ
                      ((Fin.cons μ₁ (Fin.append α β)) ∘
                        finCongr (by
                          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                          change (j.succ : ℕ) = i.1 + (j.1 - i.1) + 1
                          simp only [Fin.val_succ]; omega))
                      (jetProlongation φ z) *
                    iteratedPartial β (δφ I) z) y) x := by
        intro μ₁
        rw [show boundaryCurrentBVert L φ δφ μ₁ = fun y ↦ ∑ I : Fin N, ∑ j : Fin n,
          ∑ i : Fin (j.1 + 1),
            (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
                iteratedPartial α (fun z ↦
                  lagrangianJetPartial L I j.succ
                    ((Fin.cons μ₁ (Fin.append α β)) ∘
                      finCongr (by
                        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                        change (j.succ : ℕ) = i.1 + (j.1 - i.1) + 1
                        simp only [Fin.val_succ]; omega))
                    (jetProlongation φ z) *
                  iteratedPartial β (δφ I) z) y from
          funext fun y ↦ boundaryCurrentBVert_apply L φ δφ μ₁ y]
        rw [partialDeriv_sum μ₁ Finset.univ fun I _ ↦ (ContDiff.sum fun j _ ↦
          ContDiff.sum fun i _ ↦ contDiff_const.mul <| ContDiff.sum fun α _ ↦
            ContDiff.sum fun β _ ↦ contDiff_top_iteratedPartial α <|
              (contDiff_top_lagrangianJetPartial_comp hL hφ I j.succ _).mul
                (contDiff_top_iteratedPartial β (hδφ I))).differentiable (by simp) x]
        refine Finset.sum_congr rfl fun I _ ↦
          partialDeriv_sum μ₁ Finset.univ fun j _ ↦ (ContDiff.sum fun i _ ↦
            contDiff_const.mul <| ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦
              contDiff_top_iteratedPartial α <|
                (contDiff_top_lagrangianJetPartial_comp hL hφ I j.succ _).mul
                  (contDiff_top_iteratedPartial β (hδφ I))).differentiable (by simp) x
      simp_rw [hB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
    rw [hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      neg_div_boundaryCurrentBVert_order j.1
        (fun μ y ↦ lagrangianJetPartial L I j.succ μ (jetProlongation φ y))
        (δφ I)
        (fun μ ↦ contDiff_top_lagrangianJetPartial_comp hL hφ I j.succ μ)
        (fun y ↦ isTotallySymmetric_lagrangianJetPartial L I j.succ
          (jetProlongation φ y))
        (hδφ I) x
  rw [sub_eq_add_neg, hdiv_vert, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [eulerLagrangeExpr_apply, Fin.sum_univ_succ, Finset.sum_sub_distrib]
  have hzero_term :
      (∑ μ : Fin ((0 : Fin (n + 1)) : ℕ) → Fin D,
        lagrangianJetPartial L I 0 μ (jetProlongation φ x) * iteratedPartial μ (δφ I) x) =
      (∑ μ : Fin ((0 : Fin (n + 1)) : ℕ) → Fin D,
        iteratedPartial μ (fun y ↦ lagrangianJetPartial L I 0 μ (jetProlongation φ y)) x) *
        δφ I x := by
    rw [Finset.sum_mul]
    rfl
  have hzero_pow : (-1 : ℝ) ^ ((0 : Fin (n + 1)) : ℕ) = 1 := by simp
  have hmul :
      (∑ j : Fin n,
        (-1 : ℝ) ^ (j.succ : ℕ) * ∑ μ : Fin (j.succ : ℕ) → Fin D,
          iteratedPartial μ (fun y ↦
            lagrangianJetPartial L I j.succ μ (jetProlongation φ y)) x) * δφ I x =
      ∑ j : Fin n,
        ((-1 : ℝ) ^ (j.1 + 1) * ∑ μ : Fin (j.1 + 1) → Fin D,
          iteratedPartial μ (fun y ↦
            lagrangianJetPartial L I j.succ μ (jetProlongation φ y)) x) * δφ I x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ]
  rw [hzero_term, add_mul, hzero_pow, one_mul, hmul]
  ring_nf
  rfl

/-- Genuine Fréchet derivative of the transformed Lagrangian density
`t ↦ L(jet(φ + t δφ)(x + t δx(x))) * det(I + t D(δx)(x))` at `t = 0`, matching the integrand of
Eq. (60) (`\eqref{bum}`). -/
theorem hasDerivAt_transformedLagrangianDensity {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {δx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (hδx : ∀ μ, ContDiff ℝ ∞ (δx μ)) (x : EuclideanSpace ℝ (Fin D)) :
    HasDerivAt
      (fun t : ℝ ↦
        L (jetProlongation (n := n) (fun I y ↦ φ I y + t * δφ I y)
            (x + t • (WithLp.toLp 2 fun μ ↦ δx μ x))) *
        Matrix.det (1 + t • Matrix.of fun μ ν : Fin D ↦ partialDeriv ν (δx μ) x))
      (∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
        spacetimeDiv (boundaryCurrentB L φ δφ δx) x)
      0 := by
  let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun μ ↦ δx μ x
  let Bmat : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun μ ν ↦ partialDeriv ν (δx μ) x
  have hdet : HasDerivAt (fun t : ℝ ↦ Matrix.det (1 + t • Bmat)) (Matrix.trace Bmat) 0 :=
    Matrix.hasDerivAt_det_one_add_smul Bmat
  have htrace : Matrix.trace Bmat = spacetimeDiv δx x := rfl
  rw [htrace] at hdet
  have hjet : HasDerivAt
      (fun t : ℝ ↦ jetProlongation (n := n) (fun I y ↦ φ I y + t * δφ I y) (x + t • v))
      (fderiv ℝ (jetProlongation (n := n) φ) x v + jetProlongation (n := n) δφ x) 0 := by
    have hrew : (fun t : ℝ ↦ jetProlongation (n := n) (fun I y ↦ φ I y + t * δφ I y) (x + t • v)) =
        fun t : ℝ ↦ jetProlongation (n := n) φ (x + t • v) +
          t • jetProlongation (n := n) δφ (x + t • v) := by
      ext t I k μ
      have hsc :
          jetProlongation (n := n) (fun I y ↦ t * δφ I y) (x + t • v) =
            t • jetProlongation (n := n) δφ (x + t • v) :=
        jetProlongation_smul (n := n) t δφ (x + t • v)
      have hsc' : jetProlongation (n := n) (fun I y ↦ t * δφ I y) (x + t • v) I k μ =
          t * jetProlongation (n := n) δφ (x + t • v) I k μ :=
        congrFun (congrFun (congrFun hsc I) k) μ
      have had :
          jetProlongation (n := n) (fun I y ↦ φ I y + (fun I' y' ↦ t * δφ I' y') I y) (x + t • v) =
            jetProlongation (n := n) φ (x + t • v) +
              jetProlongation (n := n) (fun I' y' ↦ t * δφ I' y') (x + t • v) :=
        jetProlongation_add (n := n) hφ (fun I' ↦ contDiff_const.mul (hδφ I')) (x + t • v)
      have had' : jetProlongation (n := n) (fun I y ↦ φ I y + t * δφ I y) (x + t • v) I k μ =
          jetProlongation (n := n) φ (x + t • v) I k μ +
            jetProlongation (n := n) (fun I y ↦ t * δφ I y) (x + t • v) I k μ :=
        congrFun (congrFun (congrFun had I) k) μ
      simpa [hsc'] using had'
    rw [hrew]
    have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      have hsm : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at hsm
      exact hsm.const_add x
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have h1 : HasDerivAt (fun t : ℝ ↦ jetProlongation (n := n) φ (x + t • v))
        (fderiv ℝ (jetProlongation (n := n) φ) x v) 0 := by
      have hfd := ((contDiff_top_jetProlongation (n := n) hφ).differentiable
        (by simp) x).hasFDerivAt
      have hfd' : HasFDerivAt (jetProlongation (n := n) φ)
          (fderiv ℝ (jetProlongation (n := n) φ) x) (x + (0 : ℝ) • v) := by
        rwa [hx0]
      exact hfd'.comp_hasDerivAt 0 hcurve
    have h2 : HasDerivAt (fun t : ℝ ↦ t • jetProlongation (n := n) δφ (x + t • v))
        (jetProlongation (n := n) δφ x) 0 := by
      have hfd := ((contDiff_top_jetProlongation (n := n) hδφ).differentiable
        (by simp) x).hasFDerivAt
      have hfd' : HasFDerivAt (jetProlongation (n := n) δφ)
          (fderiv ℝ (jetProlongation (n := n) δφ) x) (x + (0 : ℝ) • v) := by
        rwa [hx0]
      have hc := hfd'.comp_hasDerivAt 0 hcurve
      have hsm : HasDerivAt (fun t : ℝ ↦ t • jetProlongation (n := n) δφ (x + t • v))
          (id (0 : ℝ) • fderiv ℝ (jetProlongation (n := n) δφ) x v +
            (1 : ℝ) • (jetProlongation (n := n) δφ ∘ fun t : ℝ ↦ x + t • v) 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul hc
      have hval : id (0 : ℝ) • fderiv ℝ (jetProlongation (n := n) δφ) x v +
          (1 : ℝ) • (jetProlongation (n := n) δφ ∘ fun t : ℝ ↦ x + t • v) 0 =
          jetProlongation (n := n) δφ x := by
        ext I k μ
        simp
      exact hval ▸ hsm
    exact h1.add h2
  have hL_comp : HasDerivAt
      (fun t : ℝ ↦ L (jetProlongation (n := n) (fun I y ↦ φ I y + t * δφ I y) (x + t • v)))
      (fderiv ℝ L (jetProlongation (n := n) φ x)
        (fderiv ℝ (jetProlongation (n := n) φ) x v + jetProlongation (n := n) δφ x)) 0 := by
    have h0 : jetProlongation (n := n) (fun I y ↦ φ I y + (0 : ℝ) * δφ I y) (x + (0 : ℝ) • v) =
        jetProlongation (n := n) φ x := by
      ext I k μ
      simp [jetProlongation_apply]
    have hfd := (hL.differentiable (by simp) (jetProlongation (n := n) φ x)).hasFDerivAt
    have hfd' : HasFDerivAt L (fderiv ℝ L (jetProlongation (n := n) φ x))
        (jetProlongation (n := n) (fun I y ↦ φ I y + (0 : ℝ) * δφ I y) (x + (0 : ℝ) • v)) := by
      rw [h0]
      exact hfd
    exact hfd'.comp_hasDerivAt 0 hjet
  have hprod := hL_comp.mul hdet
  have h0_val :
      L (jetProlongation (n := n) (fun I y ↦ φ I y + (0 : ℝ) * δφ I y) (x + (0 : ℝ) • v)) =
      L (jetProlongation (n := n) φ x) := by
    congr 1
    ext I k μ
    simp [jetProlongation_apply]
  have hdet0 : Matrix.det (1 + (0 : ℝ) • Bmat) = 1 := by simp
  rw [h0_val, hdet0, mul_one] at hprod
  have hdir : fderiv ℝ L (jetProlongation (n := n) φ x)
      (fderiv ℝ (jetProlongation (n := n) φ) x v) =
      ∑ μ : Fin D, partialDeriv μ (fun y ↦ L (jetProlongation (n := n) φ y)) x * δx μ x := by
    have hv_sum : v = ∑ μ : Fin D, δx μ x • EuclideanSpace.single μ (1 : ℝ) := by
      ext μ
      simp [v, Pi.single_apply]
    rw [hv_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [partialDeriv_apply,
      show (fun y ↦ L (jetProlongation (n := n) φ y)) = L ∘ jetProlongation (n := n) φ from rfl,
      fderiv_comp x (hL.differentiable (by simp) _)
      ((contDiff_top_jetProlongation hφ).differentiable (by simp) x),
      ContinuousLinearMap.comp_apply]
  have hdiv_prod :
      spacetimeDiv (fun μ y ↦ L (jetProlongation (n := n) φ y) * δx μ y) x =
      (∑ μ : Fin D, partialDeriv μ (fun y ↦ L (jetProlongation (n := n) φ y)) x * δx μ x) +
      L (jetProlongation (n := n) φ x) * spacetimeDiv δx x := by
    simp only [spacetimeDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦
      partialDeriv_mul μ
        ((hL.comp (contDiff_top_jetProlongation hφ)).differentiable (by simp) x)
        ((hδx μ).differentiable (by simp) x)
  have hval :
      fderiv ℝ L (jetProlongation (n := n) φ x)
          (fderiv ℝ (jetProlongation (n := n) φ) x v + jetProlongation (n := n) δφ x) +
        L (jetProlongation (n := n) φ x) * spacetimeDiv δx x =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
        spacetimeDiv (boundaryCurrentB L φ δφ δx) x := by
    rw [map_add, hdir, ← lagrangian_variation_eq_eulerLagrange_sub_div hL hφ hδφ hδx x, hdiv_prod]
    ring
  rwa [hval] at hprod

/-- Action stationarity equivalence (equations of motion): a smooth field configuration is
on-shell iff the first variation vanishes for all compactly supported `C^∞` field variations
with `δx = 0`. -/
theorem isOnShell_iff_stationary {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) :
    IsOnShell L φ ↔
      ∀ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ I, ContDiff ℝ ∞ (δφ I)) → (∀ I, HasCompactSupport (δφ I)) →
        ∫ x, (∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
          spacetimeDiv (boundaryCurrentBVert L φ δφ) x) = 0 := by
  constructor
  · intro hon δφ hδφ hsupp
    have hzero_el : ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x = 0 := fun x ↦
      Finset.sum_eq_zero fun I _ ↦ by rw [hon I x, zero_mul]
    simp only [hzero_el, zero_sub, integral_neg]
    rw [integral_spacetimeDiv_eq_zero_of_hasCompactSupport
      (fun μ ↦ (contDiff_top_boundaryCurrentBVert hL hφ hδφ μ).of_le (by simp))
      (fun μ ↦ hasCompactSupport_boundaryCurrentBVert L φ hsupp μ), neg_zero]
  · intro hstat I₀ x₀
    refine eq_zero_of_forall_integral_mul_compactSupport_eq_zero
      (contDiff_top_eulerLagrangeExpr hL hφ I₀).continuous (fun η hη_cd hη_supp ↦ ?_) x₀
    let δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ := fun I x ↦ if I = I₀ then η x else 0
    have hδφ_cd : ∀ I, ContDiff ℝ ∞ (δφ I) := fun I ↦ by
      by_cases hI : I = I₀
      · simp [δφ, hI, hη_cd]
      · simp [δφ, hI, contDiff_const]
    have hδφ_supp : ∀ I, HasCompactSupport (δφ I) := fun I ↦ by
      by_cases hI : I = I₀
      · simp [δφ, hI, hη_supp]
      · simp only [δφ, hI, ↓reduceIte]
        exact HasCompactSupport.zero
    have h0 := hstat δφ hδφ_cd hδφ_supp
    have hsum : ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x =
        eulerLagrangeExpr L φ I₀ x * η x := by
      intro x
      rw [Finset.sum_eq_single I₀ (fun I _ hI ↦ by simp [δφ, hI])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [δφ]
    simp_rw [hsum] at h0
    have hint1 : Integrable (fun x ↦ eulerLagrangeExpr L φ I₀ x * η x) :=
      ((contDiff_top_eulerLagrangeExpr hL hφ I₀).continuous.mul
        hη_cd.continuous).integrable_of_hasCompactSupport hη_supp.mul_left
    have hdiv_supp : HasCompactSupport (spacetimeDiv (boundaryCurrentBVert L φ δφ)) := by
      have heq : spacetimeDiv (boundaryCurrentBVert L φ δφ) =
          ∑ μ : Fin D, partialDeriv μ (boundaryCurrentBVert L φ δφ μ) := by
        ext y
        simp only [Finset.sum_apply, spacetimeDiv_apply]
      rw [heq]
      exact HasCompactSupport.finset_sum fun μ _ ↦
        hasCompactSupport_partialDeriv μ (hasCompactSupport_boundaryCurrentBVert L φ hδφ_supp μ)
    have hint2 : Integrable (spacetimeDiv (boundaryCurrentBVert L φ δφ)) :=
      ((contDiff_top_spacetimeDiv fun μ ↦ contDiff_top_boundaryCurrentBVert hL hφ hδφ_cd μ
        ).continuous).integrable_of_hasCompactSupport hdiv_supp
    rw [integral_sub hint1 hint2,
      integral_spacetimeDiv_eq_zero_of_hasCompactSupport
        (fun μ ↦ (contDiff_top_boundaryCurrentBVert hL hφ hδφ_cd μ).of_le (by simp))
        (fun μ ↦ hasCompactSupport_boundaryCurrentBVert L φ hδφ_supp μ), sub_zero] at h0
    exact h0

/-! ### 2. Local Symmetry Transformations and Noether's First and Second Theorems -/

/-- Infinitesimal local symmetry transformation of maximal parameter-derivative order `m`:
`δφ_I = ∑_{a=1}^A ∑_{k=0}^m f_{Ia}^{μ_k … μ_1} ∂_{μ_k} ⋯ ∂_{μ_1} ε^a`. -/
noncomputable def localSymmetryVariation {D N A m : ℕ}
    (f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
    f I a k μ x * iteratedPartial μ (ε a) x

/-- Pointwise evaluation equation for `localSymmetryVariation`. -/
theorem localSymmetryVariation_apply {D N A m : ℕ}
    (f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N) (x : EuclideanSpace ℝ (Fin D)) :
    localSymmetryVariation f ε I x =
      ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        f I a k μ x * iteratedPartial μ (ε a) x :=
  rfl

/-- `localSymmetryVariation` is `C^∞` for smooth coefficients `f` and smooth parameters `ε`. -/
theorem contDiff_top_localSymmetryVariation {D N A m : ℕ}
    {f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (I : Fin N) :
    ContDiff ℝ ∞ (localSymmetryVariation f ε I) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun k _ ↦ ContDiff.sum fun μ _ ↦
    (hf I a k μ).mul (contDiff_top_iteratedPartial μ (hε a))

/-- Compactly supported gauge parameters produce compactly supported field variations. -/
theorem hasCompactSupport_localSymmetryVariation {D N A m : ℕ}
    (f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hε_supp : ∀ a, HasCompactSupport (ε a)) (I : Fin N) :
    HasCompactSupport (localSymmetryVariation f ε I) := by
  have heq : localSymmetryVariation f ε I =
      ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        fun y ↦ f I a k μ y * iteratedPartial μ (ε a) y := by
    ext y
    simp only [Finset.sum_apply, localSymmetryVariation_apply]
  rw [heq]
  exact HasCompactSupport.finset_sum fun a _ ↦ HasCompactSupport.finset_sum fun k _ ↦
    HasCompactSupport.finset_sum fun μ _ ↦
      (hasCompactSupport_iteratedPartial μ (hε_supp a)).mul_left

/-- Total Noether current `J^μ = B^μ + K^μ` (Eq. `\eqref{bumba}`). -/
def noetherCurrent {D : ℕ}
    (B K : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  B μ x + K μ x

/-- Pointwise evaluation equation for `noetherCurrent`. -/
theorem noetherCurrent_apply {D : ℕ}
    (B K : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    noetherCurrent B K μ x = B μ x + K μ x :=
  rfl

/-- **Noether's First Theorem (off-shell divergence identity)**: if the symmetry invariance
integral Eq. `\eqref{bumbum}` vanishes over every open ball `Metric.ball x₀ r` (`r > 0`), then
`∂_μ J^μ = ∑_I (δL / δφ_I) δφ_I` holds pointwise everywhere. -/
theorem noether_first_theorem {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {δx K : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (hδx : ∀ μ, ContDiff ℝ ∞ (δx μ)) (hK : ∀ μ, ContDiff ℝ ∞ (K μ))
    (hinv : ∀ (x₀ : EuclideanSpace ℝ (Fin D)) (r : ℝ), 0 < r →
      ∫ x in Metric.ball x₀ r,
        (∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
          spacetimeDiv (noetherCurrent (boundaryCurrentB L φ δφ δx) K) x) = 0)
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (noetherCurrent (boundaryCurrentB L φ δφ δx) K) x =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x := by
  have hcont : Continuous (fun y ↦
      ∑ I : Fin N, eulerLagrangeExpr L φ I y * δφ I y -
        spacetimeDiv (noetherCurrent (boundaryCurrentB L φ δφ δx) K) y) :=
    ((ContDiff.sum fun I _ ↦
      (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hδφ I)).sub
      (contDiff_top_spacetimeDiv fun μ ↦
        (contDiff_top_boundaryCurrentB hL hφ hδφ hδx μ).add (hK μ))).continuous
  have h0 := eq_zero_of_forall_setIntegral_ball_eq_zero hcont hinv x
  linarith

/-- **Noether's First Theorem (on-shell conservation)**: when `φ` satisfies the equations of
motion (`IsOnShell L φ`), the Noether current `J^μ = B^μ + K^μ` is conserved (`∂_μ J^μ = 0`). -/
theorem spacetimeDiv_noetherCurrent_eq_zero_onShell {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {δx K : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (hδx : ∀ μ, ContDiff ℝ ∞ (δx μ)) (hK : ∀ μ, ContDiff ℝ ∞ (K μ))
    (hinv : ∀ (x₀ : EuclideanSpace ℝ (Fin D)) (r : ℝ), 0 < r →
      ∫ x in Metric.ball x₀ r,
        (∑ I : Fin N, eulerLagrangeExpr L φ I x * δφ I x -
          spacetimeDiv (noetherCurrent (boundaryCurrentB L φ δφ δx) K) x) = 0)
    (hon : IsOnShell L φ) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (noetherCurrent (boundaryCurrentB L φ δφ δx) K) x = 0 := by
  rw [noether_first_theorem hL hφ hδφ hδx hK hinv x]
  exact Finset.sum_eq_zero fun I _ ↦ by rw [hon I x, zero_mul]

/-- Integrated form of Noether's Second Theorem (Eq. (108)): integrating the off-shell identity
by parts against compactly supported smooth gauge parameters `ε`. -/
theorem noether_second_integral {D N A m n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {J : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (hε_supp : ∀ a, HasCompactSupport (ε a))
    (hJ : ∀ μ, ContDiff ℝ 1 (J μ)) (hJ_supp : ∀ μ, HasCompactSupport (J μ))
    (hid : ∀ x, spacetimeDiv J x =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x) :
    ∫ x, ∑ a : Fin A,
      (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D,
          iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x) *
        ε a x = 0 := by
  have hdiv0 : ∫ x, spacetimeDiv J x = 0 :=
    integral_spacetimeDiv_eq_zero_of_hasCompactSupport hJ hJ_supp
  simp_rw [hid, localSymmetryVariation_apply, Finset.mul_sum] at hdiv0
  have hterm_int : ∀ I a (k : Fin (m + 1)) (μ : Fin k → Fin D),
      Integrable (fun x ↦ eulerLagrangeExpr L φ I x * (f I a k μ x * iteratedPartial μ (ε a) x)) :=
    fun I a k μ ↦
      ((contDiff_top_eulerLagrangeExpr hL hφ I).continuous.mul
        ((hf I a k μ).continuous.mul
          (contDiff_top_iteratedPartial μ (hε a)).continuous)).integrable_of_hasCompactSupport
        ((hasCompactSupport_iteratedPartial μ (hε_supp a)).mul_left.mul_left)
  have hterm_int' : ∀ I a (k : Fin (m + 1)) (μ : Fin k → Fin D),
      Integrable (fun x ↦
        (-1 : ℝ) ^ (k : ℕ) *
          (iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x * ε a x)) :=
    fun I a k μ ↦
      (continuous_const.mul <|
        (contDiff_top_iteratedPartial μ
          ((contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a k μ))).continuous.mul
          (hε a).continuous).integrable_of_hasCompactSupport
        ((hε_supp a).mul_left.mul_left)
  have h1 :
      ∫ x, ∑ I : Fin N, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        eulerLagrangeExpr L φ I x * (f I a k μ x * iteratedPartial μ (ε a) x) =
      ∑ I : Fin N, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        ∫ x, (eulerLagrangeExpr L φ I x * f I a k μ x) * iteratedPartial μ (ε a) x := by
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int I a k μ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int I a k μ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int I a k μ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun μ _ ↦ hterm_int I a k μ]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1; ext x; ring
  rw [h1] at hdiv0
  have hibp : ∀ I a (k : Fin (m + 1)) (μ : Fin k → Fin D),
      ∫ x, (eulerLagrangeExpr L φ I x * f I a k μ x) * iteratedPartial μ (ε a) x =
      ∫ x, (-1 : ℝ) ^ (k : ℕ) *
        (iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x * ε a x) := by
    intro I a k μ
    rw [integral_mul_iteratedPartial_eq_signed μ
      ((contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a k μ)) (hε a) (hε_supp a),
      ← integral_const_mul]
  simp_rw [hibp] at hdiv0
  have h2 :
      ∫ x, ∑ a : Fin A,
        (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
          ∑ μ : Fin k → Fin D,
            iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x) *
          ε a x =
      ∑ I : Fin N, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        ∫ x, (-1 : ℝ) ^ (k : ℕ) *
          (iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x * ε a x) := by
    have hpt : ∀ x,
        ∑ a : Fin A,
          (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
            ∑ μ : Fin k → Fin D,
              iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x) *
            ε a x =
        ∑ I : Fin N, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
          (-1 : ℝ) ^ (k : ℕ) *
            (iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x * ε a x) := by
      intro x
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int' I a k μ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int' I a k μ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun μ _ ↦ hterm_int' I a k μ]
    refine Finset.sum_congr rfl fun k _ ↦
      integral_finsetSum Finset.univ fun μ _ ↦ hterm_int' I a k μ
  rw [h2]
  exact hdiv0

/-- **Noether's Second Theorem (Eq. `\eqref{bquatro}`)**: local symmetry invariance for arbitrary
compactly supported smooth parameters `ε` implies the `A` differential identities
`∑_I ∑_{k=0}^m (-1)^k ∂_{μ_k} ⋯ ∂_{μ_1} ((δL / δφ_I) f_{Ia}^{μ_k … μ_1}) = 0` off-shell. -/
theorem noether_second_theorem {D N A m n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hlocal : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∃ J : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ μ, ContDiff ℝ 1 (J μ)) ∧ (∀ μ, HasCompactSupport (J μ)) ∧
        ∀ x, spacetimeDiv J x =
          ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x)
    (a₀ : Fin A) (x₀ : EuclideanSpace ℝ (Fin D)) :
    ∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ∑ μ : Fin k → Fin D,
        iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a₀ k μ y) x₀ = 0 := by
  have hcont : Continuous (fun y ↦
      ∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D,
          iteratedPartial μ (fun z ↦ eulerLagrangeExpr L φ I z * f I a₀ k μ z) y) :=
    (ContDiff.sum fun I _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul <|
      ContDiff.sum fun μ _ ↦ contDiff_top_iteratedPartial μ
        ((contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a₀ k μ))).continuous
  refine eq_zero_of_forall_integral_mul_compactSupport_eq_zero hcont (fun η hη_cd hη_supp ↦ ?_) x₀
  let ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ := fun a y ↦ if a = a₀ then η y else 0
  have hε_cd : ∀ a, ContDiff ℝ ∞ (ε a) := fun a ↦ by
    by_cases ha : a = a₀
    · simp [ε, ha, hη_cd]
    · simp [ε, ha, contDiff_const]
  have hε_supp : ∀ a, HasCompactSupport (ε a) := fun a ↦ by
    by_cases ha : a = a₀
    · simp [ε, ha, hη_supp]
    · simp only [ε, ha, ↓reduceIte]
      exact HasCompactSupport.zero
  obtain ⟨J, hJ_cd, hJ_supp, hid⟩ := hlocal ε hε_cd hε_supp
  have hint := noether_second_integral hL hφ hf hε_cd hε_supp hJ_cd hJ_supp hid
  have hsingle : ∀ x,
      ∑ a : Fin A,
        (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
          ∑ μ : Fin k → Fin D,
            iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x) *
          ε a x =
      (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D,
          iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a₀ k μ y) x) *
        η x := by
    intro x
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ε, ha])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [ε]
  simp_rw [hsingle] at hint
  exact hint

end Papers.arxiv_2508_10540
