module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2507_14460.ContinuousDiagrams
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Critical Points, Boundary Fibers, and Sublevel Volumes of Continuous Diagrams

This module formalizes Section 8 (Open problems, Proposition 25, boundary fibers, and sublevel
volume bounds) of Rafael Díaz, *A Continuous Analogue for Young Diagrams* (`arXiv:2507.14460v1`,
`cafd.tex`, lines 960–1010) in Lean 4 with standard Lean axioms:

- **Unique critical point (Proposition 25)**: `fderiv_coordDiagramArea_eq_zero_iff`,
  `critPt_mem_diagramCoordPolytope`, `coordDiagramArea_critPt_eq_mul`, and
  `no_critical_point_of_area_lt`.
- **Boundary fibers**: `areaZeroPiece`, `mem_areaZeroPiece_iff`, `areaMaxPiece`, and
  `mem_areaMaxPiece_iff`.
- **Sublevel sets & volume bounds**: `sublevelDiagramPolytope`,
  `volume_sublevelDiagramPolytope_le`, `tsum_volume_sublevelDiagramPolytope_le_besselI`, and the
  explicit $n = 2, x = 3, y = 2, w = 4$ non-vacuity witness
  `nonvacuity_sublevel_and_critical_point`.

## Formalization Notes

- Section 8 (`cafd.tex`, lines 985–986): the paper asserts that the unique critical point
  $(x, \dots, x ; 0, \dots, 0)$ lies in $\mathrm{area}^{-1}(0)$; in fact its area is
  $x y \ne 0$ whenever $x > 0$, $y > 0$, and $n \ge 2$ (`erratum_sec8_critPt_not_in_areaZero`).
-/

public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval Pointwise

/-! ### Critical Points, Boundary Fibers, and Sublevel Volumes -/

private lemma sum_fin_diff (f : ℕ → ℝ) (m : ℕ) :
    (∑ j : Fin m, (f (j.val + 1) - f j.val)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private noncomputable def coordDiffX (n : ℕ) (k : ℕ) :
    ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) →L[ℝ] ℝ :=
  if k = 0 then 0
  else if h : k - 1 < n - 1 then
    (ContinuousLinearMap.proj ⟨k - 1, h⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  else 0

private noncomputable def coordDiffY (n : ℕ) (k : ℕ) :
    ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) →L[ℝ] ℝ :=
  if k = 0 then 0
  else if h : k - 1 < n - 1 then
    (ContinuousLinearMap.proj ⟨k - 1, h⟩).comp (ContinuousLinearMap.snd ℝ _ _)
  else 0

private lemma hasFDerivAt_coordExtX {n : ℕ} (x : ℝ) (k : ℕ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    HasFDerivAt (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordExtX x p.1 k)
      (coordDiffX n k) uv := by
  simp_rw [coordExtX_apply]
  dsimp only [coordDiffX]
  split_ifs with h0 h1
  · exact hasFDerivAt_const 0 uv
  · exact ((ContinuousLinearMap.proj ⟨k - 1, h1⟩).comp
      (ContinuousLinearMap.fst ℝ (Fin (n - 1) → ℝ) (Fin (n - 1) → ℝ))).hasFDerivAt
  · exact hasFDerivAt_const x uv

private lemma hasFDerivAt_coordExtY {n : ℕ} (y : ℝ) (k : ℕ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    HasFDerivAt (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordExtY y p.2 k)
      (coordDiffY n k) uv := by
  simp_rw [coordExtY_apply]
  dsimp only [coordDiffY]
  split_ifs with h0 h1
  · exact hasFDerivAt_const 0 uv
  · exact ((ContinuousLinearMap.proj ⟨k - 1, h1⟩).comp
      (ContinuousLinearMap.snd ℝ (Fin (n - 1) → ℝ) (Fin (n - 1) → ℝ))).hasFDerivAt
  · exact hasFDerivAt_const y uv

private lemma fderiv_coordDiagramArea_eq {n : ℕ} (x y : ℝ)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    fderiv ℝ (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordDiagramArea x y p.1 p.2) uv =
      ∑ i : Fin n,
        (coordExtX x uv.1 (i.val + 1) • (coordDiffY n (i.val + 1) - coordDiffY n i.val) +
          (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) • coordDiffX n (i.val + 1)) := by
  have hfn : (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordDiagramArea x y p.1 p.2) =
      ∑ i : Fin n,
        ((fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordExtX x p.1 (i.val + 1)) *
          ((fun p ↦ coordExtY y p.2 (i.val + 1)) - (fun p ↦ coordExtY y p.2 i.val))) := by
    ext p; simp [coordDiagramArea_def, Finset.sum_apply]
  rw [hfn]
  exact (HasFDerivAt.sum fun (i : Fin n) _ ↦
    (hasFDerivAt_coordExtX x (i.val + 1) uv).mul
      ((hasFDerivAt_coordExtY y (i.val + 1) uv).sub (hasFDerivAt_coordExtY y i.val uv))).fderiv

/-- The unique critical point of `coordDiagramArea x y` on
$\mathbb{R}^{n-1} \times \mathbb{R}^{n-1}$ is $(x, \dots, x ; 0, \dots, 0)$, holding
unconditionally for all $n \in \mathbb{N}$ and $x, y \in \mathbb{R}$ and specializing immediately
to $n \ge 2, x > 0, y > 0$ on $\Delta^{n-1}_x \times \Delta^{n-1}_y$. -/
theorem fderiv_coordDiagramArea_eq_zero_iff {n : ℕ} {x y : ℝ}
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    fderiv ℝ (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦ coordDiagramArea x y p.1 p.2) uv = 0 ↔
      uv = (fun _ ↦ x, fun _ ↦ 0) := by
  rw [fderiv_coordDiagramArea_eq]
  have hj_lt : ∀ j : Fin (n - 1), j.val < n - 1 := fun j ↦ j.isLt
  have hdx_single : ∀ (k : ℕ) (j : Fin (n - 1)),
      coordDiffX n k (Pi.single j 1, 0) = if k = j.val + 1 then 1 else 0 := by
    intro k j
    have hj := hj_lt j
    by_cases hk : k = j.val + 1
    · subst hk
      have hk1 : j.val + 1 - 1 < n - 1 := by omega
      dsimp only [coordDiffX]
      rw [ite_eq_right (by omega), dite_eq_left hk1, ite_eq_left rfl]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.proj_apply]
      have hfin : (⟨j.val + 1 - 1, hk1⟩ : Fin (n - 1)) = j :=
        Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hfin, Pi.single_eq_same]
    · rw [ite_eq_right hk]
      dsimp only [coordDiffX]
      split_ifs with h0 h1
      · rfl
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.proj_apply]
        have hne : (⟨k - 1, h1⟩ : Fin (n - 1)) ≠ j :=
          fun h ↦ hk (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hne]
      · rfl
  have hdy_single : ∀ (k : ℕ) (j : Fin (n - 1)),
      coordDiffY n k (0, Pi.single j 1) = if k = j.val + 1 then 1 else 0 := by
    intro k j
    have hj := hj_lt j
    by_cases hk : k = j.val + 1
    · subst hk
      have hk1 : j.val + 1 - 1 < n - 1 := by omega
      dsimp only [coordDiffY]
      rw [ite_eq_right (by omega), dite_eq_left hk1, ite_eq_left rfl]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply]
      have hfin : (⟨j.val + 1 - 1, hk1⟩ : Fin (n - 1)) = j :=
        Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hfin, Pi.single_eq_same]
    · rw [ite_eq_right hk]
      dsimp only [coordDiffY]
      split_ifs with h0 h1
      · rfl
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply]
        have hne : (⟨k - 1, h1⟩ : Fin (n - 1)) ≠ j :=
          fun h ↦ hk (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hne]
      · rfl
  constructor
  · intro hzero
    have hy_step : ∀ j : Fin (n - 1), coordExtY y uv.2 (j.val + 1) = coordExtY y uv.2 j.val := by
      intro j
      have heval := congrArg (fun L ↦ L (Pi.single j 1, 0)) hzero
      have hdy0 : ∀ k : ℕ, coordDiffY n k (Pi.single j 1, 0) = 0 := by
        intro k; dsimp only [coordDiffY]; split_ifs <;> simp
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, sub_apply, hdy0,
        zero_apply, smul_eq_mul, hdx_single, sub_self, mul_zero, zero_add] at heval
      let j₀ : Fin n := ⟨j.val, by omega⟩
      have hiff : ∀ i : Fin n, (if i.val + 1 = j.val + 1 then (1 : ℝ) else 0) =
          if i = j₀ then 1 else 0 := by
        intro i; by_cases hij : i = j₀
        · subst hij; simp [j₀]
        · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          simp [hij, hne]
      simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at heval
      exact sub_eq_zero.mp heval
    have hx_step : ∀ j : Fin (n - 1),
        coordExtX x uv.1 (j.val + 1) = coordExtX x uv.1 (j.val + 2) := by
      intro j
      have heval := congrArg (fun L ↦ L (0, Pi.single j 1)) hzero
      have hdx0 : ∀ k : ℕ, coordDiffX n k (0, Pi.single j 1) = 0 := by
        intro k; dsimp only [coordDiffX]; split_ifs <;> simp
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, sub_apply, hdx0,
        zero_apply, smul_eq_mul, hdy_single, mul_zero, add_zero] at heval
      let j₀ : Fin n := ⟨j.val, by omega⟩; let j₁ : Fin n := ⟨j.val + 1, by omega⟩
      have hiff0 : ∀ i : Fin n, (if i.val + 1 = j.val + 1 then (1 : ℝ) else 0) =
          if i = j₀ then 1 else 0 := by
        intro i; by_cases hij : i = j₀
        · subst hij; simp [j₀]
        · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          simp [hij, hne]
      have hiff1 : ∀ i : Fin n, (if i.val = j.val + 1 then (1 : ℝ) else 0) =
          if i = j₁ then 1 else 0 := by
        intro i; by_cases hij : i = j₁
        · subst hij; simp [j₁]
        · have hne : i.val ≠ j.val + 1 := fun h ↦ hij (Fin.ext h)
          simp [hij, hne]
      simp only [hiff0, hiff1, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
      exact sub_eq_zero.mp heval
    have hv_zero : ∀ (k : ℕ) (hk : k < n - 1), uv.2 ⟨k, hk⟩ = 0 := by
      intro k hk
      induction k with
      | zero => simpa [coordExtY_apply, hk] using hy_step ⟨0, hk⟩
      | succ m ih =>
        have h := hy_step ⟨m + 1, hk⟩
        have h1 : coordExtY y uv.2 (m + 2) = uv.2 ⟨m + 1, hk⟩ := by simp [coordExtY_apply, hk]
        have h2 : coordExtY y uv.2 (m + 1) = uv.2 ⟨m, by omega⟩ := by
          simp [coordExtY_apply, show m < n - 1 by omega]
        rw [h1, h2, ih (by omega)] at h; exact h
    have hu_x : ∀ (d : ℕ) (hd : d + 1 ≤ n - 1), uv.1 ⟨n - 1 - (d + 1), by omega⟩ = x := by
      intro d
      induction d with
      | zero =>
        intro hd
        have h := hx_step ⟨n - 1 - 1, by omega⟩
        rw [show n - 1 - 1 + 1 = n - 1 by omega, show n - 1 - 1 + 2 = n by omega,
          coordExtX_ge (by omega) x uv.1 le_rfl] at h
        simpa [coordExtX_apply, show n - 1 ≠ 0 by omega, show n - 1 - 1 < n - 1 by omega] using h
      | succ d ih =>
        intro hd
        have h := hx_step ⟨n - 1 - (d + 2), by omega⟩
        rw [show n - 1 - (d + 2) + 1 = n - 1 - (d + 1) by omega,
          show n - 1 - (d + 2) + 2 = n - 1 - d by omega] at h
        have hi1 : (⟨n - 1 - (d + 1) - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 1 - (d + 2), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨n - 1 - d - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 1 - (d + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h_lhs : coordExtX x uv.1 (n - 1 - (d + 1)) = uv.1 ⟨n - 1 - (d + 2), by omega⟩ := by
          simp [coordExtX_apply, show n - 1 - (d + 1) ≠ 0 by omega,
            show n - 1 - (d + 1) - 1 < n - 1 by omega, hi1]
        have h_rhs : coordExtX x uv.1 (n - 1 - d) = uv.1 ⟨n - 1 - (d + 1), by omega⟩ := by
          simp [coordExtX_apply, show n - 1 - d ≠ 0 by omega,
            show n - 1 - d - 1 < n - 1 by omega, hi2]
        rw [h_lhs, h_rhs, ih (by omega)] at h; exact h
    ext i
    · have hidx : (⟨n - 1 - (n - 2 - i.val + 1), by omega⟩ : Fin (n - 1)) = i :=
        Fin.ext (by dsimp; omega)
      rw [← hidx]; exact hu_x (n - 2 - i.val) (by omega)
    · exact hv_zero i.val i.isLt
  · rintro rfl
    refine ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, sub_apply, zero_apply,
      smul_eq_mul]
    have hsum_eq : (∑ i : Fin n,
        (coordExtX x (fun _ : Fin (n - 1) ↦ x) (i.val + 1) *
            (coordDiffY n (i.val + 1) (du, dv) - coordDiffY n i.val (du, dv)) +
          (coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) (i.val + 1) -
            coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) i.val) *
            coordDiffX n (i.val + 1) (du, dv))) =
        ∑ i : Fin n, x * (coordDiffY n (i.val + 1) (du, dv) - coordDiffY n i.val (du, dv)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.val < n := i.isLt
      have hx_eq : coordExtX x (fun _ : Fin (n - 1) ↦ x) (i.val + 1) = x := by
        rw [coordExtX_apply, ite_eq_right (by omega)]; split_ifs <;> rfl
      have hterm2 : (coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) (i.val + 1) -
          coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) i.val) *
          coordDiffX n (i.val + 1) (du, dv) = 0 := by
        by_cases hi1 : i.val < n - 1
        · have hy_diff : coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) (i.val + 1) -
              coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) i.val = 0 := by
            rw [coordExtY_apply, coordExtY_apply]; split_ifs <;> first | omega | ring
          rw [hy_diff, zero_mul]
        · have hdx : coordDiffX n (i.val + 1) (du, dv) = 0 := by
            dsimp only [coordDiffX]; split_ifs <;> first | omega | simp
          rw [hdx, mul_zero]
      rw [hx_eq, hterm2, add_zero]
    rw [hsum_eq, ← Finset.mul_sum, sum_fin_diff (fun k ↦ coordDiffY n k (du, dv)) n]
    have hdn : coordDiffY n n (du, dv) = 0 := by
      dsimp only [coordDiffY]; split_ifs <;> first | omega | simp
    have hd0 : coordDiffY n 0 (du, dv) = 0 := by simp [coordDiffY]
    rw [hdn, hd0]; ring

/-- The $l$-th zero-area boundary piece $\mathrm{area}_l^{-1}(0)$ ($0 \le l \le n - 1$). -/
def areaZeroPiece (n : ℕ) (x y : ℝ) (l : Fin n) :
    Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
  {uv ∈ diagramCoordPolytope n x y |
    coordExtY y uv.2 (n - 1) = y ∧
    (∀ i : Fin (n - 1), i.val + 1 ≤ l.val → uv.1 i = 0) ∧
    (∀ i : Fin (n - 1), l.val < i.val + 1 → uv.2 i = coordExtY y uv.2 i.val)}

/-- Definitional expansion of `areaZeroPiece`. -/
theorem areaZeroPiece_def (n : ℕ) (x y : ℝ) (l : Fin n) :
    areaZeroPiece n x y l =
      {uv ∈ diagramCoordPolytope n x y |
        coordExtY y uv.2 (n - 1) = y ∧
        (∀ i : Fin (n - 1), i.val + 1 ≤ l.val → uv.1 i = 0) ∧
        (∀ i : Fin (n - 1), l.val < i.val + 1 → uv.2 i = coordExtY y uv.2 i.val)} := by rfl

/-- Membership characterization for `areaZeroPiece`. -/
theorem mem_areaZeroPiece {n : ℕ} {x y : ℝ} {l : Fin n}
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} :
    uv ∈ areaZeroPiece n x y l ↔
      uv ∈ diagramCoordPolytope n x y ∧
        coordExtY y uv.2 (n - 1) = y ∧
        (∀ i : Fin (n - 1), i.val + 1 ≤ l.val → uv.1 i = 0) ∧
        (∀ i : Fin (n - 1), l.val < i.val + 1 → uv.2 i = coordExtY y uv.2 i.val) := by rfl

/-- Zero-area boundary fiber decomposition:
$\mathrm{area}^{-1}(0) = \bigcup_{l=0}^{n-1} \mathrm{area}_l^{-1}(0)$, holding for all
$y \in \mathbb{R}$ and specializing immediately to $y > 0$. -/
theorem mem_areaZeroPiece_iff {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 < x)
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    (uv ∈ diagramCoordPolytope n x y ∧ coordDiagramArea x y uv.1 uv.2 = 0) ↔
      ∃ l : Fin n, uv ∈ areaZeroPiece n x y l := by
  by_cases hn2 : 2 ≤ n
  · constructor
    · rintro ⟨hpoly, harea⟩
      have hy0 : 0 ≤ y := (hpoly.2.1 ⟨0, by omega⟩).trans (hpoly.2.2.2 ⟨0, by omega⟩)
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ coordExtX x uv.1 (i.val + 1) *
            (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) :=
        fun i _ ↦ mul_nonneg
          (coordExtX_zero x uv.1 ▸ coordExtX_mono_of_mem hx.le hpoly (Nat.zero_le _))
          (sub_nonneg.mpr (coordExtY_mono_of_mem hy0 hpoly (Nat.le_succ i.val)))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp harea
      have hyn1 : coordExtY y uv.2 (n - 1) = y := by
        have hlast := hterm ⟨n - 1, by omega⟩ (Finset.mem_univ _)
        rw [show n - 1 + 1 = n by omega, coordExtX_ge hn x uv.1 le_rfl,
          coordExtY_ge hn y uv.2 le_rfl] at hlast
        rcases mul_eq_zero.mp hlast with hx0 | hy0'
        · linarith
        · exact (sub_eq_zero.mp hy0').symm
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ coordExtX x uv.1 k.val = 0)
      have hS : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      refine ⟨S.max' hS, hpoly, hyn1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hl_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
        have hle : coordExtX x uv.1 (i.val + 1) ≤ 0 :=
          hl_mem.2 ▸ coordExtX_mono_of_mem hx.le hpoly hi
        have hge : 0 ≤ coordExtX x uv.1 (i.val + 1) :=
          coordExtX_zero x uv.1 ▸ coordExtX_mono_of_mem hx.le hpoly (Nat.zero_le _)
        simpa [coordExtX_apply, i.isLt] using le_antisymm hle hge
      · have hnot : ⟨i.val + 1, by omega⟩ ∉ S := fun hm ↦
          not_lt_of_ge (Finset.le_max' S _ hm) hi
        have hxne : coordExtX x uv.1 (i.val + 1) ≠ 0 := by simpa [S] using hnot
        rcases mul_eq_zero.mp (hterm ⟨i.val, by omega⟩ (Finset.mem_univ _)) with hx0 | hy0'
        · exact absurd hx0 hxne
        · simpa [coordExtY_apply, i.isLt] using sub_eq_zero.mp hy0'
    · rintro ⟨l, hpoly, hyn1, hx0, hy_eq⟩
      refine ⟨hpoly, Finset.sum_eq_zero fun i _ ↦ ?_⟩
      by_cases hil : i.val + 1 ≤ l.val
      · have hi_lt : i.val < n - 1 := by omega
        have hxi : coordExtX x uv.1 (i.val + 1) = 0 := by
          simpa [coordExtX_apply, hi_lt] using hx0 ⟨i.val, hi_lt⟩ hil
        rw [hxi, zero_mul]
      · push Not at hil
        by_cases hi_lt : i.val < n - 1
        · have hyi : coordExtY y uv.2 (i.val + 1) = coordExtY y uv.2 i.val := by
            simpa [coordExtY_apply, hi_lt] using hy_eq ⟨i.val, hi_lt⟩ hil
          rw [hyi, sub_self, mul_zero]
        · rw [show i.val + 1 = n by omega, show i.val = n - 1 by omega,
            coordExtY_ge hn y uv.2 le_rfl, hyn1, sub_self, mul_zero]
  · obtain rfl : n = 1 := by omega
    have harea1 : ∀ w : (Fin (1 - 1) → ℝ) × (Fin (1 - 1) → ℝ),
        coordDiagramArea x y w.1 w.2 = x * y := fun w ↦ by
      simp [coordDiagramArea_def, coordExtX_ge (le_refl 1), coordExtY_ge (le_refl 1),
        coordExtY_zero]
    simp only [areaZeroPiece, Set.mem_ofPred_eq, harea1, mul_eq_zero, hx.ne', false_or,
      Nat.sub_self]
    constructor
    · rintro ⟨hpoly, rfl⟩
      exact ⟨0, hpoly, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨_, hpoly, hy0, _, _⟩
      exact ⟨hpoly, hy0.symm⟩

/-- The $l$-th maximum-area boundary piece $\mathrm{area}_l^{-1}(xy)$ ($0$-indexed by `l : Fin n`).
-/
def areaMaxPiece (n : ℕ) (x y : ℝ) (l : Fin n) :
    Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
  {uv ∈ diagramCoordPolytope n x y |
    (∀ i : Fin (n - 1), l.val ≤ i.val → uv.1 i = x) ∧
    (∀ i : Fin (n - 1), i.val < l.val → uv.2 i = coordExtY y uv.2 i.val)}

/-- Definitional expansion of `areaMaxPiece`. -/
theorem areaMaxPiece_def (n : ℕ) (x y : ℝ) (l : Fin n) :
    areaMaxPiece n x y l =
      {uv ∈ diagramCoordPolytope n x y |
        (∀ i : Fin (n - 1), l.val ≤ i.val → uv.1 i = x) ∧
        (∀ i : Fin (n - 1), i.val < l.val → uv.2 i = coordExtY y uv.2 i.val)} := by rfl

/-- Membership characterization for `areaMaxPiece`. -/
theorem mem_areaMaxPiece {n : ℕ} {x y : ℝ} {l : Fin n}
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} :
    uv ∈ areaMaxPiece n x y l ↔
      uv ∈ diagramCoordPolytope n x y ∧
        (∀ i : Fin (n - 1), l.val ≤ i.val → uv.1 i = x) ∧
        (∀ i : Fin (n - 1), i.val < l.val → uv.2 i = coordExtY y uv.2 i.val) := by rfl

/-- Maximum-area boundary fiber decomposition:
$\mathrm{area}^{-1}(xy) = \bigcup_{l=1}^{n} \mathrm{area}_l^{-1}(xy)$, holding for all
$x, y \in \mathbb{R}$ and specializing immediately to $x > 0, y > 0$. -/
theorem mem_areaMaxPiece_iff {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    (uv ∈ diagramCoordPolytope n x y ∧ coordDiagramArea x y uv.1 uv.2 = x * y) ↔
      ∃ l : Fin n, uv ∈ areaMaxPiece n x y l := by
  by_cases hn2 : 2 ≤ n
  · have hdiff_id : x * y - coordDiagramArea x y uv.1 uv.2 =
        ∑ i : Fin n, (x - coordExtX x uv.1 (i.val + 1)) *
          (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) := by
      have hxy : ∑ i : Fin n,
          x * (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) = x * y := by
        rw [← Finset.mul_sum, sum_fin_diff (coordExtY y uv.2) n, coordExtY_zero,
          coordExtY_ge hn y uv.2 le_rfl, sub_zero]
      rw [coordDiagramArea_def]; rw [← hxy, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    constructor
    · rintro ⟨hpoly, harea⟩
      have hx0 : 0 ≤ x := (hpoly.1.1 ⟨0, by omega⟩).trans (hpoly.1.2.2 ⟨0, by omega⟩)
      have hy0 : 0 ≤ y := (hpoly.2.1 ⟨0, by omega⟩).trans (hpoly.2.2.2 ⟨0, by omega⟩)
      have hsum0 : ∑ i : Fin n, (x - coordExtX x uv.1 (i.val + 1)) *
          (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) = 0 := by linarith
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (x - coordExtX x uv.1 (i.val + 1)) *
            (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) := fun i _ ↦ by
        have hx_le : coordExtX x uv.1 (i.val + 1) ≤ x :=
          calc
            coordExtX x uv.1 (i.val + 1) ≤ coordExtX x uv.1 n :=
              coordExtX_mono_of_mem hx0 hpoly i.isLt
            _ = x := coordExtX_ge hn x uv.1 le_rfl
        exact mul_nonneg (sub_nonneg.mpr hx_le)
          (sub_nonneg.mpr (coordExtY_mono_of_mem hy0 hpoly (Nat.le_succ i.val)))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
      let S : Finset (Fin n) :=
        Finset.univ.filter (fun k : Fin n ↦ coordExtX x uv.1 (k.val + 1) = x)
      have hS : S.Nonempty := ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [show n - 1 + 1 = n by omega, coordExtX_ge hn x uv.1 le_rfl]⟩⟩
      refine ⟨S.min' hS, hpoly, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hl_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
        have hge : x ≤ coordExtX x uv.1 (i.val + 1) :=
          calc
            x = coordExtX x uv.1 ((S.min' hS).val + 1) := hl_mem.2.symm
            _ ≤ coordExtX x uv.1 (i.val + 1) :=
              coordExtX_mono_of_mem hx0 hpoly (Nat.succ_le_succ hi)
        have hle : coordExtX x uv.1 (i.val + 1) ≤ x :=
          calc
            coordExtX x uv.1 (i.val + 1) ≤ coordExtX x uv.1 n :=
              coordExtX_mono_of_mem hx0 hpoly (show i.val + 1 ≤ n by omega)
            _ = x := coordExtX_ge hn x uv.1 le_rfl
        simpa [coordExtX_apply, i.isLt] using le_antisymm hle hge
      · have hnot : ⟨i.val, by omega⟩ ∉ S := fun hm ↦ not_lt_of_ge (Finset.min'_le S _ hm) hi
        have hxne : x - coordExtX x uv.1 (i.val + 1) ≠ 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact sub_ne_zero.mpr (Ne.symm hnot)
        rcases mul_eq_zero.mp (hterm ⟨i.val, by omega⟩ (Finset.mem_univ _)) with hx0' | hy0'
        · exact absurd hx0' hxne
        · simpa [coordExtY_apply, i.isLt] using sub_eq_zero.mp hy0'
    · rintro ⟨l, hpoly, hxx, hy_eq⟩
      have hsum0 : ∑ i : Fin n, (x - coordExtX x uv.1 (i.val + 1)) *
          (coordExtY y uv.2 (i.val + 1) - coordExtY y uv.2 i.val) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hil : l.val ≤ i.val
        · by_cases hi_lt : i.val < n - 1
          · have hxi : coordExtX x uv.1 (i.val + 1) = x := by
              simpa [coordExtX_apply, hi_lt] using hxx ⟨i.val, hi_lt⟩ hil
            rw [hxi, sub_self, zero_mul]
          · rw [show i.val + 1 = n by omega, coordExtX_ge hn x uv.1 le_rfl, sub_self, zero_mul]
        · push Not at hil
          have hi_lt : i.val < n - 1 := by omega
          have hyi : coordExtY y uv.2 (i.val + 1) = coordExtY y uv.2 i.val := by
            simpa [coordExtY_apply, hi_lt] using hy_eq ⟨i.val, hi_lt⟩ hil
          rw [hyi, sub_self, mul_zero]
      exact ⟨hpoly, by linarith⟩
  · obtain rfl : n = 1 := by omega
    have harea1 : ∀ w : (Fin (1 - 1) → ℝ) × (Fin (1 - 1) → ℝ),
        coordDiagramArea x y w.1 w.2 = x * y := fun w ↦ by
      simp [coordDiagramArea_def, coordExtX_ge (le_refl 1), coordExtY_ge (le_refl 1),
        coordExtY_zero]
    simp only [areaMaxPiece, Set.mem_ofPred_eq, harea1, and_true]
    exact ⟨fun hpoly ↦ ⟨0, hpoly, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun ⟨_, hpoly, _, _⟩ ↦ hpoly⟩

/-- Sublevel set $\widehat{\mathrm{D}}_n(x, y, w) = \mathrm{area}^{-1}([0, w])$ inside the
coordinate polytope $\Delta^{n-1}_x \times \Delta^{n-1}_y$. -/
def sublevelDiagramPolytope (n : ℕ) (x y w : ℝ) :
    Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :=
  {uv ∈ diagramCoordPolytope n x y | coordDiagramArea x y uv.1 uv.2 ≤ w}

/-- Definitional expansion of `sublevelDiagramPolytope`. -/
theorem sublevelDiagramPolytope_def (n : ℕ) (x y w : ℝ) :
    sublevelDiagramPolytope n x y w =
      {uv ∈ diagramCoordPolytope n x y | coordDiagramArea x y uv.1 uv.2 ≤ w} := by rfl

/-- Membership characterization for `sublevelDiagramPolytope`. -/
theorem mem_sublevelDiagramPolytope {n : ℕ} {x y w : ℝ}
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} :
    uv ∈ sublevelDiagramPolytope n x y w ↔
      uv ∈ diagramCoordPolytope n x y ∧ coordDiagramArea x y uv.1 uv.2 ≤ w := by rfl

/-- Volume upper bound $\mathrm{vol}(\widehat{\mathrm{D}}_{n+1}(x, y, w)) \le \frac{x^n}{n!}
\frac{y^n}{n!}$. -/
theorem volume_sublevelDiagramPolytope_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w : ℝ) :
    volume (sublevelDiagramPolytope (n + 1) x y w) ≤
      ENNReal.ofReal (x ^ n / n.factorial * (y ^ n / n.factorial)) := by
  have hsub : sublevelDiagramPolytope (n + 1) x y w ⊆
      orderedSimplex n x ×ˢ orderedSimplex n y := fun _ huv ↦ huv.1
  refine (measure_mono hsub).trans ?_
  have hvolx : volume (orderedSimplex n x) = ENNReal.ofReal (x ^ n / n.factorial) := by
    rw [← volume_real_orderedSimplex n hx, MeasureTheory.Measure.real, ENNReal.ofReal_toReal
      (isCompact_orderedSimplex n x).measure_lt_top.ne]
  have hvoly : volume (orderedSimplex n y) = ENNReal.ofReal (y ^ n / n.factorial) := by
    rw [← volume_real_orderedSimplex n hy, MeasureTheory.Measure.real, ENNReal.ofReal_toReal
      (isCompact_orderedSimplex n y).measure_lt_top.ne]
  rw [Measure.volume_eq_prod, Measure.prod_prod, hvolx, hvoly,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))]

/-- Total sublevel volume upper bound $\sum_{n=0}^{\infty}
\mathrm{vol}(\widehat{\mathrm{D}}_{n+1}(x, y, w)) \le I_0(2 \sqrt{xy})$. -/
theorem tsum_volume_sublevelDiagramPolytope_le_besselI {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w : ℝ) :
    (∑' n : ℕ, (volume (sublevelDiagramPolytope (n + 1) x y w)).toReal) ≤
      Real.besselI 0 (2 * Real.sqrt (x * y)) := by
  have hbessel := Real.hasSum_besselI 0 (2 * Real.sqrt (x * y))
  have hterm_eq : (fun j : ℕ ↦ (2 * Real.sqrt (x * y) / 2) ^ ((2 * (j : ℝ) + 0)) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + 0 + 1))) =
      fun j : ℕ ↦ x ^ j / j.factorial * (y ^ j / j.factorial) := by
    ext j
    have h1 : 2 * Real.sqrt (x * y) / 2 = Real.sqrt (x * y) := by ring
    have h2 : (2 : ℝ) * (j : ℝ) + 0 = ((2 * j : ℕ) : ℝ) := by push_cast; ring
    have h3 : (Real.sqrt (x * y)) ^ (2 * j) = x ^ j * y ^ j := by
      rw [pow_mul, Real.sq_sqrt (mul_nonneg hx hy), mul_pow]
    have h4 : Real.Gamma ((j : ℝ) + 0 + 1) = (j.factorial : ℝ) := by
      rw [add_zero]; exact Real.Gamma_nat_eq_factorial j
    rw [h1, h2, Real.rpow_natCast, h3, h4]; ring
  rw [hterm_eq] at hbessel
  have hle : ∀ n : ℕ, (volume (sublevelDiagramPolytope (n + 1) x y w)).toReal ≤
      x ^ n / n.factorial * (y ^ n / n.factorial) := by
    intro n
    have hnn : 0 ≤ x ^ n / n.factorial * (y ^ n / n.factorial) :=
      mul_nonneg (div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg hy n) (Nat.cast_nonneg _))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (volume_sublevelDiagramPolytope_le n hx hy w)).trans (ENNReal.toReal_ofReal hnn).le
  rw [← hbessel.tsum_eq]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hle hbessel.summable)
    hbessel.summable

/-- The unique critical point $(x, \dots, x; 0, \dots, 0)$ lies in $\mathrm{D}_n(x, y)$ whenever
$0 \le x$ and $0 \le y$. -/
theorem critPt_mem_diagramCoordPolytope (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((fun _ : Fin (n - 1) ↦ x), (fun _ : Fin (n - 1) ↦ (0 : ℝ))) ∈
      diagramCoordPolytope n x y :=
  ⟨⟨fun _ ↦ hx, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
   ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ hy⟩⟩

/-- Area at the critical point $(x, \dots, x; 0, \dots, 0)$ equals $xy$. -/
theorem coordDiagramArea_critPt_eq_mul {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    coordDiagramArea x y (fun _ : Fin (n - 1) ↦ x) (fun _ : Fin (n - 1) ↦ (0 : ℝ)) = x * y := by
  have hdiff : ∑ i : Fin n,
      (coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) (i.val + 1) -
        coordExtY y (fun _ : Fin (n - 1) ↦ (0 : ℝ)) i.val) = y := by
    rw [sum_fin_diff, coordExtY_zero, coordExtY_ge hn y _ le_rfl, sub_zero]
  have hx_eq : ∀ i : Fin n, coordExtX x (fun _ : Fin (n - 1) ↦ x) (i.val + 1) = x := by
    intro i
    rw [coordExtX_apply, ite_eq_right (by omega)]
    split_ifs <;> rfl
  rw [coordDiagramArea_def]
  simp_rw [hx_eq, ← Finset.mul_sum, hdiff]

/-- On the fiber $\mathrm{area}^{-1}(a)$ with $a < x y$ (in particular $0 < a < x y$), there are
no critical points of `coordDiagramArea x y`. -/
theorem no_critical_point_of_area_lt {n : ℕ} (hn : 1 ≤ n) {x y a : ℝ} (ha : a < x * y)
    {uv : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)} (harea : coordDiagramArea x y uv.1 uv.2 = a) :
    fderiv ℝ (fun p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) ↦
      coordDiagramArea x y p.1 p.2) uv ≠ 0 := by
  intro hzero
  have hcrit := (fderiv_coordDiagramArea_eq_zero_iff uv).mp hzero
  rw [hcrit, coordDiagramArea_critPt_eq_mul hn] at harea
  linarith

/-- For $n \ge 2$, $x > 0$, and $y > 0$, $(x, \dots, x; 0, \dots, 0)$ belongs to
$\mathrm{D}_n(x, y)$ with $\mathrm{area}(x, \dots, x; 0, \dots, 0) = x y \ne 0$, refuting the
claim that this critical point lies in $\mathrm{area}^{-1}(0)$. -/
theorem erratum_sec8_critPt_not_in_areaZero {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ((fun _ : Fin (n - 1) ↦ x), (fun _ : Fin (n - 1) ↦ (0 : ℝ))) ∈
        diagramCoordPolytope n x y ∧
      coordDiagramArea x y (fun _ : Fin (n - 1) ↦ x) (fun _ : Fin (n - 1) ↦ (0 : ℝ)) ≠ 0 :=
  ⟨critPt_mem_diagramCoordPolytope n hx.le hy.le, by
    rw [coordDiagramArea_critPt_eq_mul (by omega : 1 ≤ n)]
    exact mul_ne_zero hx.ne' hy.ne'⟩

/-- Non-vacuity witness at $n = 2$, $x = 3$, $y = 2$, $w = 4$: the critical point $(3; 0)$ lies in
$\mathrm{D}_2(3, 2)$ but outside $\widehat{\mathrm{D}}_2(3, 2, 4)$, whereas $(1; 1)$ lies in
$\widehat{\mathrm{D}}_2(3, 2, 4)$ with $0 < \mathrm{area}(1; 1) < 6$ and non-vanishing
differential. -/
theorem nonvacuity_sublevel_and_critical_point :
    ((fun _ : Fin 1 ↦ (3 : ℝ)), (fun _ : Fin 1 ↦ (0 : ℝ))) ∈ diagramCoordPolytope 2 3 2 ∧
      ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
        sublevelDiagramPolytope 2 3 2 4 ∧
      0 < coordDiagramArea (n := 2) 3 2
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      coordDiagramArea (n := 2) 3 2
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) < 6 ∧
      fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ coordDiagramArea (n := 2) 3 2 p.1 p.2)
        ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (1 : ℝ))) ≠ 0 ∧
      ((fun _ : Fin 1 ↦ (3 : ℝ)), (fun _ : Fin 1 ↦ (0 : ℝ))) ∉
        sublevelDiagramPolytope 2 3 2 4 := by
  have hcrit_mem : ((fun _ : Fin 1 ↦ (3 : ℝ)), (fun _ : Fin 1 ↦ (0 : ℝ))) ∈
      diagramCoordPolytope 2 3 2 :=
    critPt_mem_diagramCoordPolytope 2 (by norm_num) (by norm_num)
  have hpt_poly : ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
      diagramCoordPolytope 2 3 2 :=
    ⟨⟨fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num⟩,
     ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num⟩⟩
  have hpt_area :
      coordDiagramArea (n := 2) 3 2
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) = 4 := by
    simp [coordDiagramArea_def, Fin.sum_univ_two, coordExtX_apply, coordExtY_apply]
    norm_num
  have hpt_sub : ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
      sublevelDiagramPolytope 2 3 2 4 :=
    ⟨hpt_poly, by norm_num [hpt_area]⟩
  have hpt_fderiv :
      fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ coordDiagramArea (n := 2) 3 2 p.1 p.2)
        ((fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (1 : ℝ))) ≠ 0 :=
    no_critical_point_of_area_lt (by omega : 1 ≤ 2) (by norm_num : (4 : ℝ) < 3 * 2) hpt_area
  have hcrit_not_sub : ((fun _ : Fin 1 ↦ (3 : ℝ)), (fun _ : Fin 1 ↦ (0 : ℝ))) ∉
      sublevelDiagramPolytope 2 3 2 4 := by
    intro hmem
    have hle :
        coordDiagramArea (n := 2) 3 2
          (fun _ : Fin 1 ↦ (3 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) ≤ 4 :=
      hmem.2
    rw [coordDiagramArea_critPt_eq_mul (by omega : 1 ≤ 2)] at hle
    norm_num at hle
  exact ⟨hcrit_mem, hpt_sub, by linarith [hpt_area], by linarith [hpt_area],
    hpt_fderiv, hcrit_not_sub⟩

end Papers.arxiv_2507_14460
