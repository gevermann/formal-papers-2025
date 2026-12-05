module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.NonVacuityProcess

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Real

/-!
# Primary `K = 2` Non-Vacuity Witness (`arxiv-2508.11619`)

This module constructs the concrete `K = 2, p = 1` approximate factor model witness
`exists_nontrivial_joint_model_k2` jointly satisfying `IsMarkovianSVineModel` (`Definition 1` /
`\label{as1}`), `Assumption1`, `Assumption2`, `Assumption3`, distinct population Gram
eigenvalues (`Assumption 1(vi)`), the spherical rotation
identity (`eq. (C.2)`), and the asymptotic rate regime $T^{4/\delta_\varepsilon + 1} \ll N \ll
\exp(T^{1/5})$.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Concrete `SVine 2 1` Window Structure -/

private def v200 : ℤ × Fin 2 := (0, 0)
private def v201 : ℤ × Fin 2 := (0, 1)
private def v210 : ℤ × Fin 2 := (1, 0)
private def v211 : ℤ × Fin 2 := (1, 1)
private def e201 : VNode (ℤ × Fin 2) 1 := s(v200, v201)
private def e212 : VNode (ℤ × Fin 2) 1 := s(v201, v210)
private def e223 : VNode (ℤ × Fin 2) 1 := s(v210, v211)
private def f2012 : VNode (ℤ × Fin 2) 2 := s(e201, e212)
private def f2123 : VNode (ℤ × Fin 2) 2 := s(e212, e223)

private def preVine21 : PreVine (ℤ × Fin 2) 3 where
  verts0 := windowVerts 2 1
  edges
    | ⟨0, _⟩ => {e201, e212, e223}
    | ⟨1, _⟩ => {f2012, f2123}
    | ⟨2, _⟩ => {s(f2012, f2123)}

private lemma svine21_tree0 : (preVine21.levelGraph 0).IsTree := by
  have hm (v : ℤ × Fin 2) (hv : v.1 = 0 ∨ v.1 = 1) : v ∈ preVine21.verts 0 := by
    rw [PreVine.verts_zero]; exact (mem_windowVerts_one_iff v).mpr hv
  let w0 : ↥(preVine21.verts 0) := ⟨v200, hm v200 (Or.inl rfl)⟩
  let w1 : ↥(preVine21.verts 0) := ⟨v201, hm v201 (Or.inl rfl)⟩
  let w2 : ↥(preVine21.verts 0) := ⟨v210, hm v210 (Or.inr rfl)⟩
  let w3 : ↥(preVine21.verts 0) := ⟨v211, hm v211 (Or.inr rfl)⟩
  let idx : ↥(preVine21.verts 0) → Fin 4 := fun v ↦
    if v.1.1 = 0 then (if v.1.2 = 0 then 0 else 1) else (if v.1.2 = 0 then 2 else 3)
  let inv : Fin 4 → ↥(preVine21.verts 0)
    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
  have hw_cases (v : ↥(preVine21.verts 0)) : v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 := by
    rcases v with ⟨⟨t, j⟩, hv⟩
    change (t, j) ∈ preVine21.verts 0 at hv; rw [PreVine.verts_zero] at hv
    have ht := (mem_windowVerts_one_iff (t, j)).mp hv
    fin_cases j <;> rcases ht with rfl | rfl <;>
      first | left; rfl | right; left; rfl | right; right; left; rfl | right; right; right; rfl
  let eqv : ↥(preVine21.verts 0) ≃ Fin 4 :=
    ⟨idx, inv, fun v ↦ by rcases hw_cases v with rfl | rfl | rfl | rfl <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩
  have heqv (v : ↥(preVine21.verts 0)) : eqv v = idx v := rfl
  have hiso : (preVine21.levelGraph 0) ≃g SimpleGraph.pathGraph 4 :=
    ⟨eqv, fun {a b} ↦ by
      rw [PreVine.levelGraph_adj, SimpleGraph.pathGraph_adj, heqv, heqv]
      rcases hw_cases a with rfl | rfl | rfl | rfl <;>
        rcases hw_cases b with rfl | rfl | rfl | rfl <;>
        simp [idx, w0, w1, w2, w3, preVine21, e201, e212, e223, v200, v201, v210, v211]⟩
  exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 3)

private lemma svine21_tree1 : (preVine21.levelGraph 1).IsTree := by
  have hv1 : preVine21.verts 1 = {e201, e212, e223} :=
    PreVine.verts_succ_of_lt preVine21 (by omega : 0 < 3)
  let x0 : ↥(preVine21.verts 1) := ⟨e201, by rw [hv1]; simp⟩
  let x1 : ↥(preVine21.verts 1) := ⟨e212, by rw [hv1]; simp⟩
  let x2 : ↥(preVine21.verts 1) := ⟨e223, by rw [hv1]; simp⟩
  have h01 : e201 ≠ e212 := by simp [e201, e212, v200, v201, v210]
  have h02 : e201 ≠ e223 := by simp [e201, e223, v200, v201, v210, v211]
  have h12 : e212 ≠ e223 := by simp [e212, e223, v201, v210, v211]
  let idx : ↥(preVine21.verts 1) → Fin 3 := fun e ↦
    if e.1 = e201 then 0 else if e.1 = e212 then 1 else 2
  let inv : Fin 3 → ↥(preVine21.verts 1)
    | 0 => x0 | 1 => x1 | 2 => x2
  have hx_cases (e : ↥(preVine21.verts 1)) : e = x0 ∨ e = x1 ∨ e = x2 := by
    rcases e with ⟨e, he⟩; change e ∈ preVine21.verts 1 at he; rw [hv1] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  let eqv : ↥(preVine21.verts 1) ≃ Fin 3 :=
    ⟨idx, inv, fun e ↦ by
      rcases hx_cases e with rfl | rfl | rfl <;>
        simp [idx, inv, x0, x1, x2, h01.symm, h02.symm, h12.symm],
      fun i ↦ by fin_cases i <;> simp [idx, inv, x0, x1, x2, h01.symm, h02.symm, h12.symm]⟩
  have heqv (e : ↥(preVine21.verts 1)) : eqv e = idx e := rfl
  have hiso : (preVine21.levelGraph 1) ≃g SimpleGraph.pathGraph 3 :=
    ⟨eqv, fun {a b} ↦ by
      rw [PreVine.levelGraph_adj, SimpleGraph.pathGraph_adj, heqv, heqv]
      rcases hx_cases a with rfl | rfl | rfl <;> rcases hx_cases b with rfl | rfl | rfl <;>
        simp [idx, x0, x1, x2, preVine21, f2012, f2123, h01, h02, h12, h01.symm, h02.symm,
          h12.symm]⟩
  exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 2)

private lemma svine21_tree2 : (preVine21.levelGraph 2).IsTree := by
  have hv2 : preVine21.verts 2 = {f2012, f2123} :=
    PreVine.verts_succ_of_lt preVine21 (by omega : 1 < 3)
  let y0 : ↥(preVine21.verts 2) := ⟨f2012, by rw [hv2]; simp⟩
  let y1 : ↥(preVine21.verts 2) := ⟨f2123, by rw [hv2]; simp⟩
  have hf01 : f2012 ≠ f2123 := by simp [f2012, f2123, e201, e212, e223, v200, v201, v210, v211]
  let idx : ↥(preVine21.verts 2) → Fin 2 := fun f ↦ if f.1 = f2012 then 0 else 1
  let inv : Fin 2 → ↥(preVine21.verts 2)
    | 0 => y0 | 1 => y1
  have hy_cases (f : ↥(preVine21.verts 2)) : f = y0 ∨ f = y1 := by
    rcases f with ⟨f, hf⟩; change f ∈ preVine21.verts 2 at hf; rw [hv2] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> [left; right] <;> rfl
  let eqv : ↥(preVine21.verts 2) ≃ Fin 2 :=
    ⟨idx, inv, fun f ↦ by rcases hy_cases f with rfl | rfl <;> simp [idx, inv, y0, y1, hf01.symm],
      fun i ↦ by fin_cases i <;> simp [idx, inv, y0, y1, hf01.symm]⟩
  have heqv (f : ↥(preVine21.verts 2)) : eqv f = idx f := rfl
  have hiso : (preVine21.levelGraph 2) ≃g SimpleGraph.pathGraph 2 :=
    ⟨eqv, fun {a b} ↦ by
      rw [PreVine.levelGraph_adj, SimpleGraph.pathGraph_adj, heqv, heqv]
      rcases hy_cases a with rfl | rfl <;> rcases hy_cases b with rfl | rfl <;>
        simp [idx, y0, y1, preVine21, hf01, hf01.symm]⟩
  exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 1)

private lemma svine21_isRVine : IsRVine preVine21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (windowVerts 2 1).card = 3 + 1; rw [card_windowVerts]
  · intro k e he
    fin_cases k <;> simp only [preVine21, Finset.mem_insert, Finset.mem_singleton] at he
    · rcases he with rfl | rfl | rfl <;>
        simp [e201, e212, e223, v200, v201, v210, v211, Sym2.mk_isDiag_iff]
    · rcases he with rfl | rfl <;>
        simp [f2012, f2123, e201, e212, e223, v200, v201, v210, v211, Sym2.mk_isDiag_iff]
    · rcases he with rfl
      simp [f2012, f2123, e201, e212, e223, v200, v201, v210, v211, Sym2.mk_isDiag_iff]
  · intro k e he u hu
    fin_cases k <;> simp only [preVine21, Finset.mem_insert, Finset.mem_singleton] at he
    · dsimp only; rw [PreVine.verts_zero]; change u ∈ windowVerts 2 1
      rw [mem_windowVerts_one_iff]
      rcases he with rfl | rfl | rfl <;> dsimp [e201, e212, e223] at hu <;>
        rw [Sym2.mem_iff] at hu <;> rcases hu with rfl | rfl <;>
        norm_num [v200, v201, v210, v211]
    · have hv1 : preVine21.verts 1 = {e201, e212, e223} :=
        PreVine.verts_succ_of_lt preVine21 (by omega : 0 < 3)
      change u ∈ preVine21.verts 1; rw [hv1]
      rcases he with rfl | rfl <;> dsimp [f2012, f2123] at hu <;>
        simp only [Sym2.mem_iff] at hu <;> rcases hu with rfl | rfl <;> simp
    · have hv2 : preVine21.verts 2 = {f2012, f2123} :=
        PreVine.verts_succ_of_lt preVine21 (by omega : 1 < 3)
      change u ∈ preVine21.verts 2; rw [hv2]
      rcases he with rfl; simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp
  · intro k; fin_cases k
    · exact svine21_tree0
    · exact svine21_tree1
    · exact svine21_tree2
  · intro k hk e he
    fin_cases k
    · simp at hk
    · dsimp; intro a b hab
      simp only [preVine21, Finset.mem_insert, Finset.mem_singleton] at he
      have hab' : e = s(a, b) := hab
      rcases he with rfl | rfl
      · dsimp [f2012] at hab'; rw [Sym2.eq_iff] at hab'
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨v201, by simp [e201], by simp [e212]⟩, ⟨v201, by simp [e212], by simp [e201]⟩]
      · dsimp [f2123] at hab'; rw [Sym2.eq_iff] at hab'
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨v210, by simp [e212], by simp [e223]⟩, ⟨v210, by simp [e223], by simp [e212]⟩]
    · dsimp; intro a b hab
      simp only [preVine21, Finset.mem_singleton] at he; subst he
      have hab' : s(f2012, f2123) = s(a, b) := hab; rw [Sym2.eq_iff] at hab'
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨e212, by simp [f2012], by simp [f2123]⟩, ⟨e212, by simp [f2123], by simp [f2012]⟩]

/-- Canonical first-order stationary 2-dimensional S-vine (`preVine21`). -/
def svine21 : SVine 2 1 where
  vine := preVine21
  verts0_eq := rfl
  isRVine := svine21_isRVine
  transInv := by
    rw [isWindowTranslationInvariant_def]
    intro k e he τ hτ
    have hwin (v : ℤ × Fin 2) (hv : v ∈ preVine21.verts0) : v.1 = 0 ∨ v.1 = 1 :=
      (mem_windowVerts_one_iff v).mp hv
    have tau0 {k' : ℕ} {e' : VNode (ℤ × Fin 2) k'} {u v : ℤ × Fin 2}
        (hu0 : u.1 = 0) (hv1 : v.1 = 1) (hu : u ∈ completeUnion k' e')
        (hv : v ∈ completeUnion k' e')
        (hsub : ∀ w ∈ completeUnion k' (timeShiftNode τ e'), w ∈ preVine21.verts0) : τ = 0 := by
      have h0 := hwin _ (hsub _ (shiftVertex_mem_completeUnion_shift hu))
      have h1 := hwin _ (hsub _ (shiftVertex_mem_completeUnion_shift hv))
      rw [shiftVertex_apply] at h0 h1; omega
    fin_cases k <;> simp only [preVine21, Finset.mem_insert, Finset.mem_singleton] at he
    · rcases he with rfl | rfl | rfl
      · have hm : shiftVertex τ v200 ∈ completeUnion 1 (timeShiftNode τ e201) :=
          shiftVertex_mem_completeUnion_shift
            (by rw [e201, completeUnion_succ, completeUnion_zero]; simp)
        rcases hwin _ (hτ _ hm) with h | h
        · have hτ0 : τ = 0 := by simp only [shiftVertex_apply, v200] at h; omega
          subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]
        · have hτ1 : τ = 1 := by simp only [shiftVertex_apply, v200] at h; omega
          subst hτ1
          have heq : timeShiftNode 1 e201 = e223 := by
            rw [e201, e223, timeShiftNode_succ, timeShiftNode_zero, timeShiftNode_zero]
            simp [shiftVertex_apply, v200, v201, v210, v211]
          rw [heq]; simp [preVine21]
      · have hm0 : v201 ∈ completeUnion 1 e212 := by
          rw [e212, completeUnion_succ, completeUnion_zero, completeUnion_zero]; simp
        have hm1 : v210 ∈ completeUnion 1 e212 := by
          rw [e212, completeUnion_succ, completeUnion_zero, completeUnion_zero]; simp
        have hτ0 := tau0 (by rfl : v201.1 = 0) (by rfl : v210.1 = 1) hm0 hm1 hτ
        subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]
      · have hm : shiftVertex τ v210 ∈ completeUnion 1 (timeShiftNode τ e223) :=
          shiftVertex_mem_completeUnion_shift
            (by rw [e223, completeUnion_succ, completeUnion_zero]; simp)
        rcases hwin _ (hτ _ hm) with h | h
        · have hm1 : τ = -1 := by simp only [shiftVertex_apply, v210] at h; omega
          subst hm1
          have heq : timeShiftNode (-1) e223 = e201 := by
            rw [e223, e201, timeShiftNode_succ, timeShiftNode_zero, timeShiftNode_zero]
            simp [shiftVertex_apply, v200, v201, v210, v211]
          rw [heq]; simp [preVine21]
        · have hτ0 : τ = 0 := by simp only [shiftVertex_apply, v210] at h; omega
          subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]
    · rcases he with rfl | rfl
      · have hm0 : v200 ∈ completeUnion 2 f2012 := by
          rw [f2012, e201, completeUnion_succ, completeUnion_succ, completeUnion_zero]; simp
        have hm1 : v210 ∈ completeUnion 2 f2012 := by
          rw [f2012, e212, completeUnion_succ, completeUnion_succ, completeUnion_zero]; simp
        have hτ0 := tau0 (by rfl : v200.1 = 0) (by rfl : v210.1 = 1) hm0 hm1 hτ
        subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]
      · have hm0 : v201 ∈ completeUnion 2 f2123 := by
          rw [f2123, e212, completeUnion_succ, completeUnion_succ, completeUnion_zero]; simp
        have hm1 : v210 ∈ completeUnion 2 f2123 := by
          rw [f2123, e212, completeUnion_succ, completeUnion_succ, completeUnion_zero]; simp
        have hτ0 := tau0 (by rfl : v201.1 = 0) (by rfl : v210.1 = 1) hm0 hm1 hτ
        subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]
    · rcases he with rfl
      have hm0 : v200 ∈ completeUnion 3 s(f2012, f2123) := by
        rw [completeUnion_succ, f2012, e201, completeUnion_succ, completeUnion_succ,
          completeUnion_zero]
        simp
      have hm1 : v210 ∈ completeUnion 3 s(f2012, f2123) := by
        rw [completeUnion_succ, f2012, e212, completeUnion_succ, completeUnion_succ,
          completeUnion_zero]
        simp
      have hτ0 := tau0 (by rfl : v200.1 = 0) (by rfl : v210.1 = 1) hm0 hm1 hτ
      subst hτ0; rw [timeShiftNode_zero_lag]; simp [preVine21]

/-! ### 2. Convolution Projection Density `gProj₂` and Regularity Bounds -/

/-- Dominant-coordinate reordering `(a, b)` of `h : Fin 2 → ℝ` for `gProj₂`. -/
def gProjParam (h : Fin 2 → ℝ) : ℝ × ℝ :=
  if |h 1| ≤ |h 0| then (h 0, h 1) else (h 1, h 0)

/-- Exact Lebesgue density of `h 0 * F_0 + h 1 * F_1` for `F_0, F_1 ~ nuBump`. -/
def gProj₂ (h : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  let p := gProjParam h
  |p.1|⁻¹ * ∫ y : ℝ, rhoBump ((x - p.2 * y) / p.1) * rhoBump y

theorem gProjParam_def (h : Fin 2 → ℝ) :
    gProjParam h = if |h 1| ≤ |h 0| then (h 0, h 1) else (h 1, h 0) := (rfl)

theorem gProj₂_def (h : Fin 2 → ℝ) (x : ℝ) :
    gProj₂ h x =
      let p := gProjParam h
      |p.1|⁻¹ * ∫ y : ℝ, rhoBump ((x - p.2 * y) / p.1) * rhoBump y := (rfl)

lemma gProjParam_spec {h : Fin 2 → ℝ} (hh : vecNorm h = 1) :
    let a := (gProjParam h).1
    let b := (gProjParam h).2
    a ^ 2 + b ^ 2 = 1 ∧ |b| ≤ |a| ∧ 1 / 2 ≤ a ^ 2 ∧
      |a| ≤ 1 ∧ |b| ≤ 1 ∧ a ≠ 0 ∧ 1 ≤ |a|⁻¹ ∧ |a|⁻¹ ≤ Real.sqrt 2 := by
  have hsq : (h 0) ^ 2 + (h 1) ^ 2 = 1 := by
    rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two] at hh
    have hnn : 0 ≤ (h 0) ^ 2 + (h 1) ^ 2 := by positivity
    have hh2 := congrArg (· ^ 2) hh
    rwa [Real.sq_sqrt hnn, one_pow] at hh2
  have hab : (gProjParam h).1 ^ 2 + (gProjParam h).2 ^ 2 = 1 ∧
      |(gProjParam h).2| ≤ |(gProjParam h).1| := by
    dsimp [gProjParam]
    split_ifs with hle
    · exact ⟨hsq, hle⟩
    · exact ⟨by linarith, (not_le.mp hle).le⟩
  rcases hab with ⟨hs, hle⟩
  have h2 : 1 / 2 ≤ (gProjParam h).1 ^ 2 := by
    have hb2 : (gProjParam h).2 ^ 2 ≤ (gProjParam h).1 ^ 2 := sq_le_sq.mpr hle
    linarith
  have ha1 : |(gProjParam h).1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg (gProjParam h).2]
  have hb1 : |(gProjParam h).2| ≤ 1 := hle.trans ha1
  have hane : (gProjParam h).1 ≠ 0 := fun h0 ↦ by rw [h0] at h2; norm_num at h2
  have ha_pos : 0 < |(gProjParam h).1| := abs_pos.mpr hane
  have hinv_ge : 1 ≤ |(gProjParam h).1|⁻¹ := (one_le_inv₀ ha_pos).mpr ha1
  have hinv_le : |(gProjParam h).1|⁻¹ ≤ Real.sqrt 2 := by
    have hsq2 : (|(gProjParam h).1|⁻¹) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [inv_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      exact (inv_le_comm₀ (by positivity : 0 < (gProjParam h).1 ^ 2) (by norm_num)).mpr
        (by norm_num; exact h2)
    nlinarith [inv_nonneg.mpr ha_pos.le, Real.sqrt_nonneg 2]
  exact ⟨hs, hle, h2, ha1, hb1, hane, hinv_ge, hinv_le⟩

private lemma integral_mul_rhoBump_eq_Icc (f : ℝ → ℝ) :
    ∫ y : ℝ, f y * rhoBump y = ∫ y in (-1 : ℝ)..1, f y * rhoBump y := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hy | hy
  · rcases eq_or_lt_of_le hy with rfl | hlt
    · norm_num [rhoBump_apply]
    · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
  · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inl hy)), mul_zero]

private lemma integrable_rhoBump : Integrable rhoBump volume :=
  continuous_rhoBump.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      support_rhoBump_subset)

private lemma integrable_conv_integrand (a b x : ℝ) :
    Integrable (fun y : ℝ ↦ rhoBump ((x - b * y) / a) * rhoBump y) volume := by
  refine (continuous_rhoBump.comp (by fun_prop) |>.mul
    continuous_rhoBump).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun y hy ↦ support_rhoBump_subset fun h0 ↦
          hy (show rhoBump ((x - b * y) / a) * rhoBump y = 0 by rw [h0, mul_zero]))

private lemma gProj₂_nonneg (h : Fin 2 → ℝ) (x : ℝ) : 0 ≤ gProj₂ h x :=
  mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (integral_nonneg fun _ ↦ mul_nonneg (rhoBump_nonneg _) (rhoBump_nonneg _))

lemma gProj₂_le_two {h : Fin 2 → ℝ} (hh : vecNorm h = 1) (x : ℝ) : gProj₂ h x ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, hinv_le⟩ := gProjParam_spec hh
  let a := (gProjParam h).1
  let b := (gProjParam h).2
  have hint : ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y ≤ 35 / 32 := by
    calc ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y
        ≤ ∫ y : ℝ, (35 / 32 : ℝ) * rhoBump y :=
          integral_mono (integrable_conv_integrand a b x) (integrable_rhoBump.const_mul _)
            fun y ↦ mul_le_mul_of_nonneg_right (rhoBump_le _) (rhoBump_nonneg _)
      _ = 35 / 32 := by rw [integral_const_mul, integral_rhoBump, mul_one]
  have hmul : |a|⁻¹ * ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y ≤ Real.sqrt 2 * (35 / 32) :=
    mul_le_mul hinv_le hint
      (integral_nonneg fun _ ↦ mul_nonneg (rhoBump_nonneg _) (rhoBump_nonneg _))
      (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 * (35 / 32 : ℝ) ≤ 2 := by
    have hsq : (Real.sqrt 2 * (35 / 32 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact hmul.trans h2

private lemma gProj₂_eq_zero_of_two_lt_abs {h : Fin 2 → ℝ} (hh : vecNorm h = 1) {x : ℝ}
    (hx : 2 < |x|) : gProj₂ h x = 0 := by
  obtain ⟨_, _, _, ha1, hb1, hane, _, _⟩ := gProjParam_spec hh
  have h0 : ∀ y : ℝ, rhoBump ((x - (gProjParam h).2 * y) / (gProjParam h).1) * rhoBump y = 0 := by
    intro y
    by_cases hy : |y| ≤ 1
    · have hby : |(gProjParam h).2 * y| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hb1 (abs_nonneg y)).trans (by linarith)
      have hnum : 1 < |x - (gProjParam h).2 * y| := by
        have htri := abs_sub_abs_le_abs_sub x ((gProjParam h).2 * y); linarith
      have hdiv : 1 < |(x - (gProjParam h).2 * y) / (gProjParam h).1| := by
        rw [abs_div, one_lt_div (abs_pos.mpr hane)]; exact ha1.trans_lt hnum
      rw [rhoBump_eq_zero_of_one_lt_abs hdiv, zero_mul]
    · rw [rhoBump_eq_zero_of_one_lt_abs (not_le.mp hy), mul_zero]
  dsimp only [gProj₂]
  simp_rw [h0, integral_zero, mul_zero]

private lemma gProj₂_zero_pos {h : Fin 2 → ℝ} (hh : vecNorm h = 1) :
    (35 / 32 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 6 ≤ gProj₂ h 0 := by
  obtain ⟨_, hle, _, _, _, hane, hinv_ge, _⟩ := gProjParam_spec hh
  let a := (gProjParam h).1
  let b := (gProjParam h).2
  let c : ℝ := (35 / 32 : ℝ) * (3 / 4 : ℝ) ^ 3
  have hc_pos : 0 < c := by positivity
  have hset : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      c * c ≤ rhoBump ((0 - b * y) / a) * rhoBump y := by
    intro y hy
    have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hlow_y : c ≤ rhoBump y := by
      have hy1 : |y| ≤ 1 := hy_abs.trans (by norm_num)
      have hsq : y ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hy1).elim]
      dsimp only [c]; gcongr; linarith
    have hby_abs : |(0 - b * y) / a| ≤ 1 / 2 := by
      rw [zero_sub, abs_div, abs_neg, abs_mul]
      calc (|b| * |y|) / |a| ≤ (|a| * (1 / 2)) / |a| := by gcongr
        _ = 1 / 2 := mul_div_cancel_left₀ (1 / 2) (abs_ne_zero.mpr hane)
    have hlow_by : c ≤ rhoBump ((0 - b * y) / a) := by
      have h1 : |(0 - b * y) / a| ≤ 1 := hby_abs.trans (by norm_num)
      have hsq : ((0 - b * y) / a) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((0 - b * y) / a)]
      rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim]
      dsimp only [c]; gcongr; linarith
    exact mul_le_mul hlow_by hlow_y hc_pos.le (rhoBump_nonneg _)
  have hint_set : c * c ≤ ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2),
      rhoBump ((0 - b * y) / a) * rhoBump y := by
    have hconst : ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), c * c = c * c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
    calc c * c = ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), c * c := hconst.symm
      _ ≤ ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), rhoBump ((0 - b * y) / a) * rhoBump y :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
            (integrable_conv_integrand a b 0).integrableOn measurableSet_Icc hset
  have hint_full : ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), rhoBump ((0 - b * y) / a) * rhoBump y ≤
      ∫ y : ℝ, rhoBump ((0 - b * y) / a) * rhoBump y :=
    setIntegral_le_integral (integrable_conv_integrand a b 0)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (rhoBump_nonneg _) (rhoBump_nonneg _))
  have hc2 : (35 / 32 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 6 = c * c := by dsimp [c]; ring
  rw [hc2]
  calc c * c = 1 * (c * c) := (one_mul _).symm
    _ ≤ |a|⁻¹ * ∫ y : ℝ, rhoBump ((0 - b * y) / a) * rhoBump y :=
        mul_le_mul hinv_ge (hint_set.trans hint_full) (by positivity)
          (inv_nonneg.mpr (abs_nonneg a))

private lemma gProj₂_contDiff_and_deriv {h : Fin 2 → ℝ} (hh : vecNorm h = 1) :
    ContDiff ℝ 1 (gProj₂ h) ∧ ∀ x : ℝ, |deriv (gProj₂ h) x| ≤ 105 / 8 := by
  obtain ⟨_, _, h2, _, _, _, _, _⟩ := gProjParam_spec hh
  let a := (gProjParam h).1
  let b := (gProjParam h).2
  have hg_eq : gProj₂ h = fun x ↦ |a|⁻¹ * ∫ y in (-1 : ℝ)..1,
      rhoBump ((x - b * y) / a) * rhoBump y := by
    ext x; dsimp [gProj₂]; rw [integral_mul_rhoBump_eq_Icc (fun y ↦ rhoBump ((x - b * y) / a))]
  have hrho1 : ContDiff ℝ (1 : ℕ∞) rhoBump := by
    simpa using contDiff_rhoBump.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hf_cd : ContDiff ℝ (1 : ℕ∞)
      (fun z : ℝ × ℝ ↦ rhoBump ((z.1 - b * z.2) / a) * rhoBump z.2) :=
    (hrho1.comp ((contDiff_fst.sub (contDiff_const.mul contDiff_snd)).div_const a)).mul
      (hrho1.comp contDiff_snd)
  have hcd : ContDiff ℝ 1 (gProj₂ h) := by
    rw [hg_eq]
    simpa using (ContDiff.parametric_intervalIntegral (a := -1) (b := 1) hf_cd).const_smul |a|⁻¹
  refine ⟨hcd, fun x₀ ↦ ?_⟩
  let F : ℝ → ℝ → ℝ := fun x y ↦ rhoBump ((x - b * y) / a) * rhoBump y
  let F' : ℝ → ℝ → ℝ := fun x y ↦ (deriv rhoBump ((x - b * y) / a) * a⁻¹) * rhoBump y
  let bound : ℝ → ℝ := fun y ↦ (|a|⁻¹ * (105 / 16)) * rhoBump y
  have hderiv_cont : Continuous (deriv rhoBump) := (contDiff_one_iff_deriv.mp hrho1).2
  have hderiv_at (u : ℝ) : HasDerivAt rhoBump (deriv rhoBump u) u :=
    ((contDiff_rhoBump.differentiable (by norm_num)).differentiableAt).hasDerivAt
  have hd_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (-1 : ℝ)) (b := 1) (x₀ := x₀) (s := Set.univ) (F := F) (F' := F') (bound := bound)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦
      ((continuous_rhoBump.comp (by fun_prop : Continuous fun y ↦ (x - b * y) / a)).mul
        continuous_rhoBump).aestronglyMeasurable)
    (((continuous_rhoBump.comp (by fun_prop : Continuous fun y ↦ (x₀ - b * y) / a)).mul
      continuous_rhoBump).intervalIntegrable _ _)
    (((hderiv_cont.comp (by fun_prop : Continuous fun y ↦ (x₀ - b * y) / a)).mul
      continuous_const).mul continuous_rhoBump).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y _ x _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (rhoBump_nonneg y),
        mul_comm _ |a|⁻¹]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_deriv_rhoBump_le _) (inv_nonneg.mpr (abs_nonneg a)))
        (rhoBump_nonneg y))
    ((continuous_const.mul continuous_rhoBump).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun y _ x _ ↦ by
      have hlin : HasDerivAt (fun t ↦ (t - b * y) / a) a⁻¹ x := by
        simpa [one_div] using ((hasDerivAt_id' x).sub_const (b * y)).div_const a
      exact ((hderiv_at ((x - b * y) / a)).comp x hlin).mul_const (rhoBump y))
  have hderiv_g : HasDerivAt (gProj₂ h) (|a|⁻¹ * ∫ y in (-1 : ℝ)..1, F' x₀ y) x₀ := by
    rw [hg_eq]; exact hd_int.2.const_smul |a|⁻¹
  rw [hderiv_g.deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg a))]
  have hle_int : |∫ y in (-1 : ℝ)..1, F' x₀ y| ≤ ∫ y in (-1 : ℝ)..1, bound y := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by
        change Continuous fun y ↦ ‖F' x₀ y‖
        exact ((hderiv_cont.comp (by fun_prop : Continuous fun y ↦ (x₀ - b * y) / a)).mul
          continuous_const).mul continuous_rhoBump |>.norm) _ _)
      ((continuous_const.mul continuous_rhoBump).intervalIntegrable _ _) fun y _ ↦ ?_
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (rhoBump_nonneg y),
      mul_comm _ |a|⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_deriv_rhoBump_le _) (inv_nonneg.mpr (abs_nonneg a)))
      (rhoBump_nonneg y)
  have hint_bound : ∫ y in (-1 : ℝ)..1, bound y = |a|⁻¹ * (105 / 16) := by
    dsimp only [bound]
    rw [intervalIntegral.integral_const_mul,
      show ∫ y in (-1 : ℝ)..1, rhoBump y = ∫ y : ℝ, 1 * rhoBump y by
        simpa using (integral_mul_rhoBump_eq_Icc (fun _ ↦ (1 : ℝ))).symm]
    simp_rw [one_mul]
    rw [integral_rhoBump, mul_one]
  have hinv_sq : (|a|⁻¹) ^ 2 ≤ 2 := by
    rw [inv_pow, sq_abs]
    exact (inv_le_comm₀ (by positivity : 0 < a ^ 2) (by norm_num)).mpr (by norm_num; exact h2)
  calc |a|⁻¹ * |∫ y in (-1 : ℝ)..1, F' x₀ y|
      ≤ |a|⁻¹ * (|a|⁻¹ * (105 / 16)) :=
        mul_le_mul_of_nonneg_left (hle_int.trans_eq hint_bound) (inv_nonneg.mpr (abs_nonneg a))
    _ = (|a|⁻¹) ^ 2 * (105 / 16) := by ring
    _ ≤ 2 * (105 / 16) := by gcongr
    _ = 105 / 8 := by norm_num

private lemma convDensity_eq_map (a b : ℝ) (ha : a ≠ 0) :
    (nuBump.prod nuBump).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (|a|⁻¹ * ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y)) := by
  ext s hs
  have hφm : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by fun_prop
  have hrho_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal (rhoBump x)) :=
    ENNReal.measurable_ofReal.comp continuous_rhoBump.measurable
  have hind_m : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have hfm (y : ℝ) : Measurable (fun x : ℝ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (rhoBump ((x - b * y) / a))) :=
    hind_m.mul (ENNReal.measurable_ofReal.comp (continuous_rhoBump.measurable.comp (by fun_prop)))
  have h1 : ∀ y : ℝ, ∫⁻ u : ℝ, s.indicator 1 (a * u + b * y) ∂nuBump =
      ENNReal.ofReal |a⁻¹| *
        ∫⁻ x : ℝ, s.indicator 1 x * ENNReal.ofReal (rhoBump ((x - b * y) / a)) ∂volume := by
    intro y
    rw [nuBump_def, lintegral_withDensity_eq_lintegral_mul volume hrho_m
      (g := fun u ↦ s.indicator (1 : ℝ → ℝ≥0∞) (a * u + b * y)) (hind_m.comp (by fun_prop))]
    simp only [Pi.mul_apply]
    have hcomp : ∫⁻ u : ℝ, ENNReal.ofReal (rhoBump u) * s.indicator (1 : ℝ → ℝ≥0∞) (a * u + b * y)
        ∂volume = ∫⁻ x : ℝ,
          s.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (rhoBump ((x - b * y) / a))
          ∂(volume.map (fun u ↦ a * u + b * y)) := by
      rw [lintegral_map (hfm y) (by fun_prop)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hdiv : ((a * u + b * y) - b * y) / a = u := by field_simp [ha]; ring
      dsimp only; rw [hdiv, mul_comm]
    rw [hcomp, TauCeti.map_volume_mul_add ha (b * y), lintegral_smul_measure, smul_eq_mul]
  have h2 : (nuBump.prod nuBump).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) s =
      ∫⁻ y : ℝ, ENNReal.ofReal (rhoBump y) *
        (ENNReal.ofReal |a⁻¹| *
          ∫⁻ x : ℝ, s.indicator 1 x * ENNReal.ofReal (rhoBump ((x - b * y) / a)) ∂volume)
        ∂volume := by
    have := isProbabilityMeasure_nuBump
    rw [Measure.map_apply hφm hs, ← lintegral_indicator_one (hs.preimage hφm)]
    have hind : (fun p : ℝ × ℝ ↦ ((fun q : ℝ × ℝ ↦ a * q.1 + b * q.2) ⁻¹' s).indicator
        (1 : ℝ × ℝ → ℝ≥0∞) p) =
        fun p ↦ s.indicator (1 : ℝ → ℝ≥0∞) (a * p.1 + b * p.2) := by
      ext p; by_cases hp : a * p.1 + b * p.2 ∈ s <;> simp [hp]
    have hind_comp :
        Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (a * p.1 + b * p.2)) :=
      hind_m.comp hφm
    simp_rw [hind]
    rw [lintegral_prod_symm _ hind_comp.aemeasurable]
    simp_rw [h1]
    have hg_m : Measurable (fun y : ℝ ↦ ENNReal.ofReal |a⁻¹| *
        ∫⁻ x : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal (rhoBump ((x - b * y) / a))
          ∂volume) :=
      Measurable.const_mul (Measurable.lintegral_prod_right' (ν := volume)
        (f := fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) p.2 *
          ENNReal.ofReal (rhoBump ((p.2 - b * p.1) / a)))
        ((hind_m.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp
            (continuous_rhoBump.measurable.comp (by fun_prop))))) _
    rw [nuBump_def, lintegral_withDensity_eq_lintegral_mul volume hrho_m hg_m]
    simp only [Pi.mul_apply]
  have hpull (y : ℝ) : ENNReal.ofReal (rhoBump y) *
      (ENNReal.ofReal |a⁻¹| *
        ∫⁻ x : ℝ, s.indicator 1 x * ENNReal.ofReal (rhoBump ((x - b * y) / a)) ∂volume) =
      ∫⁻ x : ℝ, s.indicator 1 x *
        ENNReal.ofReal (|a|⁻¹ * rhoBump ((x - b * y) / a) * rhoBump y) ∂volume := by
    rw [mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
      ← lintegral_const_mul _ (hfm y)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm (ENNReal.ofReal (|a|⁻¹ * rhoBump y)) (s.indicator 1 x),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (rhoBump_nonneg y))]
    congr 2; ring
  have h3 : (∫⁻ y : ℝ, ENNReal.ofReal (rhoBump y) *
      (ENNReal.ofReal |a⁻¹| *
        ∫⁻ x : ℝ, s.indicator 1 x * ENNReal.ofReal (rhoBump ((x - b * y) / a)) ∂volume) ∂volume) =
      ∫⁻ x : ℝ, s.indicator 1 x * ∫⁻ y : ℝ,
        ENNReal.ofReal (|a|⁻¹ * rhoBump ((x - b * y) / a) * rhoBump y) ∂volume ∂volume := by
    simp_rw [hpull]
    have hprod_m : AEMeasurable (Function.uncurry fun y x : ℝ ↦
        s.indicator (1 : ℝ → ℝ≥0∞) x *
          ENNReal.ofReal (|a|⁻¹ * rhoBump ((x - b * y) / a) * rhoBump y))
        (volume.prod volume) :=
      ((hind_m.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp ((continuous_const.mul
          (continuous_rhoBump.comp (by fun_prop))).mul
          (continuous_rhoBump.comp continuous_fst)).measurable)).aemeasurable
    rw [lintegral_lintegral_swap hprod_m]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    exact lintegral_const_mul (s.indicator 1 x) (ENNReal.measurable_ofReal.comp
      ((continuous_const.mul (continuous_rhoBump.comp
        (by fun_prop : Continuous fun y : ℝ ↦ (x - b * y) / a))).mul
        continuous_rhoBump).measurable)
  have h4 (x : ℝ) : ∫⁻ y : ℝ, ENNReal.ofReal (|a|⁻¹ * rhoBump ((x - b * y) / a) * rhoBump y)
      ∂volume =
      ENNReal.ofReal (|a|⁻¹ * ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y) := by
    have hint : Integrable (fun y : ℝ ↦ |a|⁻¹ * rhoBump ((x - b * y) / a) * rhoBump y) volume := by
      simpa only [mul_assoc] using (integrable_conv_integrand a b x).const_mul |a|⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (rhoBump_nonneg _))
        (rhoBump_nonneg _))]
    simp_rw [mul_assoc, integral_const_mul]
  rw [h2, h3]
  simp_rw [h4]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-! ### 3. `K = 2` Joint Model Witness (`exists_nontrivial_joint_model_k2`) -/

/-- Sample space `ℤ → (ℝ × ℝ) × (ℕ → Bool)` for the `K = 2` joint model witness. -/
abbrev Omega2 : Type :=
  ℤ → ((ℝ × ℝ) × (ℕ → Bool))

/-- Product probability measure for the `K = 2` i.i.d. bump/Rademacher joint model. -/
def mu2 : Measure Omega2 :=
  omegaProdMeasure (nuBump.prod nuBump)

lemma isProbabilityMeasure_mu2 : IsProbabilityMeasure mu2 :=
  let _ := isProbabilityMeasure_nuBump
  isProbabilityMeasure_omegaProdMeasure (nuBump.prod nuBump)

/-- Concrete `K = 2` approximate factor process on `Omega2` with diagonal loadings `2, 1`. -/
def model2 : ApproxFactorProcess Omega2 2 where
  F t ω := ![(ω t).1.1, (ω t).1.2]
  loadings i := if i % 2 = 0 then ![2, 0] else ![0, 1]
  eps t i ω := boolRad ((ω t).2 i)

lemma model2_F_meas (t : ℤ) (j : Fin 2) : Measurable (fun ω ↦ model2.F t ω j) := by
  fin_cases j <;> dsimp [model2] <;> fun_prop

lemma model2_map_F_pair (t : ℤ) :
    mu2.map (fun ω ↦ (model2.F t ω 0, model2.F t ω 1)) = nuBump.prod nuBump := by
  have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  dsimp only [mu2]; rw [omegaProdMeasure_def]
  change (Measure.infinitePi (fun _ : ℤ ↦ (nuBump.prod nuBump).prod nuBoolSeq)).map
    (Prod.fst ∘ fun ω ↦ ω t) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval]; simp

private lemma model2_map_F_coord (t : ℤ) (j : Fin 2) :
    mu2.map (fun ω ↦ model2.F t ω j) = nuBump := by
  have := isProbabilityMeasure_nuBump
  fin_cases j
  · change mu2.map (fun ω ↦ model2.F t ω 0) = nuBump
    have hcomp : (fun ω ↦ model2.F t ω 0) =
        Prod.fst ∘ fun ω ↦ (model2.F t ω 0, model2.F t ω 1) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst ((model2_F_meas t 0).prodMk (model2_F_meas t 1)),
      model2_map_F_pair t, Measure.map_fst_prod]
    simp
  · change mu2.map (fun ω ↦ model2.F t ω 1) = nuBump
    have hcomp : (fun ω ↦ model2.F t ω 1) =
        Prod.snd ∘ fun ω ↦ (model2.F t ω 0, model2.F t ω 1) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd ((model2_F_meas t 0).prodMk (model2_F_meas t 1)),
      model2_map_F_pair t, Measure.map_snd_prod]
    simp

private lemma model2_proj_map (h : Fin 2 → ℝ) (hh : vecNorm h = 1) :
    mu2.map (fun ω ↦ ∑ k : Fin 2, h k * model2.F 1 ω k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gProj₂ h x)) := by
  have := isProbabilityMeasure_nuBump
  obtain ⟨_, _, _, _, _, hane, _, _⟩ := gProjParam_spec hh
  have hcomp : (fun ω ↦ ∑ k : Fin 2, h k * model2.F 1 ω k) =
      (fun p : ℝ × ℝ ↦ h 0 * p.1 + h 1 * p.2) ∘ fun ω ↦ (model2.F 1 ω 0, model2.F 1 ω 1) := by
    ext ω; simp [Fin.sum_univ_two]
  rw [hcomp, ← Measure.map_map (by fun_prop) ((model2_F_meas 1 0).prodMk (model2_F_meas 1 1)),
    model2_map_F_pair 1]
  dsimp [gProj₂, gProjParam]
  by_cases hle : |h 1| ≤ |h 0|
  · simp only [hle, ↓reduceIte]
    exact convDensity_eq_map (h 0) (h 1) (by simpa [gProjParam, hle] using hane)
  · simp only [hle, ↓reduceIte]
    have hswap : (nuBump.prod nuBump).map (fun p : ℝ × ℝ ↦ h 0 * p.1 + h 1 * p.2) =
        (nuBump.prod nuBump).map (fun p : ℝ × ℝ ↦ h 1 * p.1 + h 0 * p.2) := by
      have hcomm : (fun p : ℝ × ℝ ↦ h 0 * p.1 + h 1 * p.2) =
          (fun p : ℝ × ℝ ↦ h 1 * p.1 + h 0 * p.2) ∘ Prod.swap := by ext p; simp [add_comm]
      rw [hcomm, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap]
    rw [hswap]
    exact convDensity_eq_map (h 1) (h 0) (by simpa [gProjParam, hle] using hane)

private lemma sum_outerProd_model2 (N : ℕ) :
    ∑ i : Fin N, outerProd (model2.loadings i.1) =
      Matrix.diagonal ![4 * (((N + 1) / 2 : ℕ) : ℝ), ((N / 2 : ℕ) : ℝ)] := by
  induction N with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    dsimp [model2]
    by_cases hn : n % 2 = 0
    · have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      ext i j; fin_cases i <;> fin_cases j <;> simp [hn, outerProd_apply, h1, h2]; ring
    · have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      ext i j; fin_cases i <;> fin_cases j <;> simp [hn, outerProd_apply, h1, h2]

/-- Population loading covariance matrix `diag(2, 1/2)` for `model2`. -/
def SigmaL₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
/-- Population factor covariance matrix `diag(1/9, 1/9)` for `model2`. -/
def SigmaF₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 9, 1 / 9]
/-- Distinct population eigenvalues `[2/9, 1/18]` for `model2`. -/
def v0₂ : Fin 2 → ℝ := ![2 / 9, 1 / 18]

lemma model2_covSqrt :
    Matrix.covSqrt SigmaL₂ = Matrix.diagonal ![Real.sqrt 2, Real.sqrt (1 / 2)] := by
  have hS : SigmaL₂.PosSemidef :=
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [SigmaL₂]).posSemidef
  have hB : (Matrix.diagonal ![Real.sqrt 2, Real.sqrt (1 / 2)]).PosSemidef :=
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> simp [Real.sqrt_pos]).posSemidef
  refine ((hS.eq_covSqrt_iff hB).mpr ?_).symm
  ext i j; fin_cases i <;> fin_cases j
  · simp [SigmaL₂]
  · simp [SigmaL₂]
  · simp [SigmaL₂]
  · simp only [SigmaL₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      ↓reduceIte, Fin.mk_one, one_ne_zero, zero_ne_one, mul_zero,
      zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, one_div, Real.sqrt_inv]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

lemma model2_popGramMat : popGramMat SigmaL₂ SigmaF₂ = limitEigMat v0₂ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j
  · simp only [popGramMat_def, model2_covSqrt, SigmaF₂, limitEigMat_def, v0₂,
      Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    calc Real.sqrt 2 * (1 / 9) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 9 := by ring
      _ = 2 / 9 := by rw [h2]
  · simp [popGramMat_def, model2_covSqrt, SigmaF₂, limitEigMat_def, v0₂]
  · simp [popGramMat_def, model2_covSqrt, SigmaF₂, limitEigMat_def, v0₂]
  · simp only [popGramMat_def, model2_covSqrt, SigmaF₂, limitEigMat_def, v0₂,
      Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    calc Real.sqrt (1 / 2) * (1 / 9) * Real.sqrt (1 / 2)
        = (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) / 9 := by ring
      _ = 1 / 18 := by rw [h12]; norm_num

open scoped Matrix.Norms.Frobenius in
private lemma spectralNorm_diag2_le {a b c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal ![a, b]) ≤ 2 * c := by
  refine (Matrix.spectralNorm_le_frobenius_norm _).trans ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne ![a, b] (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne ![a, b] (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  norm_num
  have ha2 : |a| ^ 2 ≤ c ^ 2 := by gcongr
  have hb2 : |b| ^ 2 ≤ c ^ 2 := by gcongr
  nlinarith [sq_abs a, sq_abs b]

lemma model2_F_mean (t : ℤ) (k : Fin 2) : ∫ ω, model2.F t ω k ∂mu2 = 0 := by
  have := isProbabilityMeasure_mu2; have := isProbabilityMeasure_nuBump
  change ∫ ω, id (model2.F t ω k) ∂mu2 = 0
  rw [← integral_map (model2_F_meas t k).aemeasurable measurable_id.aestronglyMeasurable,
    model2_map_F_coord t k]
  simpa using integral_id_nuBump

lemma model2_F_int (t : ℤ) (k : Fin 2) : Integrable (fun ω ↦ model2.F t ω k) mu2 := by
  have := isProbabilityMeasure_mu2
  exact (integrable_const 1).mono' (model2_F_meas t k).aestronglyMeasurable
    (ae_of_ae_map (model2_F_meas t k).aemeasurable
      (by rw [model2_map_F_coord t k]; exact nuBump_ae_abs_le_one))

lemma model2_assumption1 :
    Assumption1 mu2 model2 SigmaL₂ SigmaF₂ gProj₂ 4 := by
  have := isProbabilityMeasure_mu2
  have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  have hmu2 : mu2 = Measure.infinitePi (fun _ : ℤ ↦ (nuBump.prod nuBump).prod nuBoolSeq) :=
    omegaProdMeasure_def (nuBump.prod nuBump)
  have hstat := stationary_and_betaMixing_of_infinitePi ((nuBump.prod nuBump).prod nuBoolSeq)
    (fun (p : (ℝ × ℝ) × (ℕ → Bool)) ↦ (![p.1.1, p.1.2], fun i ↦ boolRad (p.2 i)))
    (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst)
      (measurable_pi_iff.mpr fun i ↦
        measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_snd)))
  refine
    { F_meas := fun t ↦ measurable_pi_iff.mpr (model2_F_meas t)
      eps_meas := fun t i ↦ measurable_boolRad_coord t i
      stationary := hmu2 ▸ hstat.1
      beta_mixing := hmu2 ▸ hstat.2
      sigmaL_posDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [SigmaL₂]
      lam_rate := ⟨4, by norm_num, fun N hN ↦ ?_⟩
      lam_unif_bound := ⟨2, by norm_num, fun i ↦ ?_⟩
      sigmaF_posDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [SigmaF₂]
      sigmaF_eq := fun j k ↦ ?_
      eps_mean_zero := fun t i ↦ boolRad_mean_zero (nuBump.prod nuBump) t i
      eps_F_uncorr := fun t i k ↦ by
        have hfst : Integrable Prod.fst (nuBump.prod nuBump) :=
          (integrable_const (1 : ℝ)).mono' measurable_fst.aestronglyMeasurable
            ((Measure.quasiMeasurePreserving_fst (μ := nuBump) (ν := nuBump)).ae
              nuBump_ae_abs_le_one)
        have hsnd : Integrable Prod.snd (nuBump.prod nuBump) :=
          (integrable_const (1 : ℝ)).mono' measurable_snd.aestronglyMeasurable
            ((Measure.quasiMeasurePreserving_snd (μ := nuBump) (ν := nuBump)).ae
              nuBump_ae_abs_le_one)
        fin_cases k
        · exact boolRad_F_uncorr (nuBump.prod nuBump) Prod.fst measurable_fst hfst t i
        · exact boolRad_F_uncorr (nuBump.prod nuBump) Prod.snd measurable_snd hsnd t i
      subgauss_moments := ?_
      deltaEps_gt_two := by norm_num
      lam_eps_moment := boolRad_lam_eps_moment (nuBump.prod nuBump) model2.loadings (B := 2)
        (by norm_num) fun i k ↦ by dsimp [model2]; split_ifs <;> fin_cases k <;> norm_num
      eps_quad_moment := boolRad_quad_moment (nuBump.prod nuBump)
      pop_eigs_distinct := fun hHerm ↦ ?_
      proj_density_nonneg := fun h _ x ↦ gProj₂_nonneg h x
      proj_density_eq := model2_proj_map
      proj_supp_bounded := ⟨2, fun h hh ↦
        closure_minimal (fun x hx ↦ by
          by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          exact hx (gProj₂_eq_zero_of_two_lt_abs hh
            (lt_abs.mpr (hnot.elim (fun hlt ↦ Or.inr (by linarith)) Or.inl)))) isClosed_Icc⟩
      proj_sup_pos := ⟨(35 / 32 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 6, by positivity, fun h hh ↦
        ⟨0, subset_closure (ne_of_gt (lt_of_lt_of_le (by positivity) (gProj₂_zero_pos hh))),
          gProj₂_zero_pos hh⟩⟩
      proj_deriv_bounded := ⟨105 / 8, fun h hh ↦
        ⟨(gProj₂_contDiff_and_deriv hh).1, fun x _ ↦ (gProj₂_contDiff_and_deriv hh).2 x⟩⟩
      proj_log_moment := ⟨1, 64, by norm_num, fun h hh ↦ ?_⟩ }
  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hD_eq : sampleLoadingsCov model2.loadings N - SigmaL₂ =
        Matrix.diagonal ![4 * (((N + 1) / 2 : ℕ) : ℝ) / N - 2,
          ((N / 2 : ℕ) : ℝ) / N - 1 / 2] := by
      rw [sampleLoadingsCov_def, sum_outerProd_model2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [SigmaL₂, div_eq_inv_mul]
    have hD0 : |4 * (((N + 1) / 2 : ℕ) : ℝ) / N - 2| ≤ 2 / N := by
      have h1 : (4 * ((N + 1) / 2 : ℕ) : ℤ) - 2 * (N : ℤ) = 0 ∨
          (4 * ((N + 1) / 2 : ℕ) : ℤ) - 2 * (N : ℤ) = 2 := by omega
      have h1r : |4 * (((N + 1) / 2 : ℕ) : ℝ) - 2 * (N : ℝ)| ≤ 2 := by
        have : |4 * (((N + 1) / 2 : ℕ) : ℝ) - 2 * (N : ℝ)| =
            |(((4 * ((N + 1) / 2 : ℕ) : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ)| := by push_cast; rfl
        rw [this]; rcases h1 with h | h <;> rw [h] <;> norm_num
      rw [show 4 * (((N + 1) / 2 : ℕ) : ℝ) / N - 2 =
        (4 * (((N + 1) / 2 : ℕ) : ℝ) - 2 * N) / N by field_simp [hNr.ne'],
        abs_div, abs_of_pos hNr]
      exact div_le_div_of_nonneg_right h1r hNr.le
    have hD1 : |((N / 2 : ℕ) : ℝ) / N - 1 / 2| ≤ 2 / N := by
      have h1 : (2 * (N / 2 : ℕ) : ℤ) - (N : ℤ) = 0 ∨
          (2 * (N / 2 : ℕ) : ℤ) - (N : ℤ) = -1 := by omega
      have h1r : |2 * (((N / 2 : ℕ) : ℝ)) - (N : ℝ)| ≤ 1 := by
        have : |2 * (((N / 2 : ℕ) : ℝ)) - (N : ℝ)| =
            |(((2 * (N / 2 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ)| := by push_cast; rfl
        rw [this]; rcases h1 with h | h <;> rw [h] <;> norm_num
      rw [show ((N / 2 : ℕ) : ℝ) / N - 1 / 2 =
        (2 * (((N / 2 : ℕ) : ℝ)) - N) / (2 * N) by field_simp [hNr.ne'],
        abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
      calc |2 * (((N / 2 : ℕ) : ℝ)) - (N : ℝ)| / (2 * N) ≤ 1 / (2 * N) := by gcongr
        _ = (1 / 2 : ℝ) / N := by ring
        _ ≤ 2 / N := by gcongr; norm_num
    have hpow : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
    rw [hD_eq]
    calc Matrix.spectralNorm (Matrix.diagonal ![4 * (((N + 1) / 2 : ℕ) : ℝ) / N - 2,
          ((N / 2 : ℕ) : ℝ) / N - 1 / 2])
        ≤ 2 * (2 / N) := spectralNorm_diag2_le (by positivity) hD0 hD1
      _ = 4 * (N : ℝ)⁻¹ := by ring
      _ ≤ 4 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
  · dsimp [model2]
    split_ifs <;> simp [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two]
  · have hmem (k : Fin 2) : MemLp (fun ω ↦ model2.F 1 ω k) 2 mu2 :=
      MemLp.of_bound (model2_F_meas 1 k).aestronglyMeasurable 1
        (ae_of_ae_map (model2_F_meas 1 k).aemeasurable
          (by rw [model2_map_F_coord 1 k]; exact nuBump_ae_abs_le_one))
    have hsq_int (k : Fin 2) : ∫ ω, model2.F 1 ω k * model2.F 1 ω k ∂mu2 = 1 / 9 := by
      rw [show (fun ω ↦ model2.F 1 ω k * model2.F 1 ω k) = fun ω ↦ (model2.F 1 ω k) ^ 2 from
        funext fun _ ↦ by ring]
      change ∫ ω, (fun x : ℝ ↦ x ^ 2) (model2.F 1 ω k) ∂mu2 = 1 / 9
      rw [← integral_map (model2_F_meas 1 k).aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable, model2_map_F_coord 1 k,
        integral_sq_nuBump]
    have hind : IndepFun (fun ω ↦ model2.F 1 ω 0) (fun ω ↦ model2.F 1 ω 1) mu2 := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (model2_F_meas 1 0).aemeasurable
        (model2_F_meas 1 1).aemeasurable, model2_map_F_pair 1,
        model2_map_F_coord 1 0, model2_map_F_coord 1 1]
    rw [covariance_eq_sub (hmem j) (hmem k), model2_F_mean 1 j, model2_F_mean 1 k,
      mul_zero, sub_zero]
    fin_cases j <;> fin_cases k
    · simpa [SigmaF₂] using hsq_int 0 |>.symm
    · simp [SigmaF₂, hind.integral_fun_mul_eq_mul_integral
        (model2_F_meas 1 0).aestronglyMeasurable (model2_F_meas 1 1).aestronglyMeasurable,
        model2_F_mean]
    · simp [SigmaF₂, hind.symm.integral_fun_mul_eq_mul_integral
        (model2_F_meas 1 1).aestronglyMeasurable (model2_F_meas 1 0).aestronglyMeasurable,
        model2_F_mean]
    · simpa [SigmaF₂] using hsq_int 1 |>.symm
  · refine ⟨1, Real.exp 1, by norm_num, ?_, fun t i ↦ ?_⟩
    · simp_rw [vecSqNorm_apply, Fin.sum_univ_two]
      refine (integrable_const (Real.exp 2)).mono'
        ((Real.measurable_exp.comp (measurable_const.mul (((model2_F_meas 1 0).pow_const 2).add
          ((model2_F_meas 1 1).pow_const 2)))).aestronglyMeasurable) ?_
      have h0 : ∀ᵐ ω ∂mu2, |model2.F 1 ω 0| ≤ 1 := ae_of_ae_map (model2_F_meas 1 0).aemeasurable
        (by rw [model2_map_F_coord 1 0]; exact nuBump_ae_abs_le_one)
      have h1 : ∀ᵐ ω ∂mu2, |model2.F 1 ω 1| ≤ 1 := ae_of_ae_map (model2_F_meas 1 1).aemeasurable
        (by rw [model2_map_F_coord 1 1]; exact nuBump_ae_abs_le_one)
      filter_upwards [h0, h1] with ω hω0 hω1
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [(sq_le_one_iff_abs_le_one _).mpr hω0,
        (sq_le_one_iff_abs_le_one _).mpr hω1])
    · have h1 : (fun ω ↦ Real.exp (1 * (model2.eps t i ω) ^ 2)) = fun _ ↦ Real.exp 1 := by
        ext ω; dsimp [model2]; cases (ω t).2 i <;> simp [boolRad_apply]
      rw [h1]; exact ⟨integrable_const _, by simp⟩
  · let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let lam0 := hHerm.eigenvalues₀ 0
    let lam1 := hHerm.eigenvalues₀ 1
    have htr : (popGramMat SigmaL₂ SigmaF₂).trace = lam0 + lam1 := by
      rw [hHerm.trace_eq_sum_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ hHerm.eigenvalues (e i))
        (fun i ↦ hHerm.eigenvalues i) (fun _ ↦ rfl)]
      simp_rw [e, hHerm.eigenvalues_apply_equivOfCardEq]
      exact Fin.sum_univ_two hHerm.eigenvalues₀
    have hdet : (popGramMat SigmaL₂ SigmaF₂).det = lam0 * lam1 := by
      rw [hHerm.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [← Fintype.prod_equiv e (fun i ↦ hHerm.eigenvalues (e i))
        (fun i ↦ hHerm.eigenvalues i) (fun _ ↦ rfl)]
      simp_rw [e, hHerm.eigenvalues_apply_equivOfCardEq]
      exact Fin.prod_univ_two hHerm.eigenvalues₀
    have htr_val : (popGramMat SigmaL₂ SigmaF₂).trace = 5 / 18 := by
      rw [model2_popGramMat, limitEigMat_def, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num [v0₂]
    have hdet_val : (popGramMat SigmaL₂ SigmaF₂).det = 1 / 81 := by
      rw [model2_popGramMat, limitEigMat_def, Matrix.det_diagonal, Fin.prod_univ_two]
      norm_num [v0₂]
    have hne : lam0 ≠ lam1 := fun h_eq ↦ by
      have h1 : lam0 + lam1 = 5 / 18 := htr.symm.trans htr_val
      have h2 : lam0 * lam1 = 1 / 81 := hdet.symm.trans hdet_val
      nlinarith
    have hlt : lam1 < lam0 := lt_of_le_of_ne (hHerm.eigenvalues₀_antitone (by decide)) hne.symm
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hlt
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · have hZ_meas : Measurable (fun ω ↦ ∑ k : Fin 2, h k * model2.F 1 ω k) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (model2_F_meas 1 k)
    have hg_meas : Measurable (gProj₂ h) := (gProj₂_contDiff_and_deriv hh).1.continuous.measurable
    have hm := proj_log_moment_of_density hZ_meas hg_meas (gProj₂_nonneg h) (gProj₂_le_two hh)
      (by norm_num) (fun _ hx ↦ gProj₂_eq_zero_of_two_lt_abs hh hx) (model2_proj_map h hh)
    exact ⟨hm.1, hm.2.trans (by norm_num)⟩

lemma model2_joint_props :
    let _ := isProbabilityMeasure_mu2
    ∃ (C : VineCopulaFamily (ℤ × Fin 2) svine21.vine)
      (thetaStar : (Fin 2 → Fin (2 - 1) → ℝ) × ℝ)
      (G : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ)
      (phi : (Fin 2 → Fin (2 - 1) → ℝ) × ℝ →
        ((Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ) →
        (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ)
      (psi : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 3 → ℝ),
      Nontrivial Omega2 ∧
      IsMarkovianSVineModel mu2 2 1 model2.F svine21 C ∧
      Assumption1 mu2 model2 SigmaL₂ SigmaF₂ gProj₂ 4 ∧
      Assumption2 atTop TSeq rhoBump bSeq ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * popGramMat SigmaL₂ SigmaF₂ * 1 = limitEigMat v0₂ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 ∧
      StrictAnti v0₂ ∧ (∀ i : Fin 2, 0 < v0₂ i) ∧
      sphericalRotMatrix 2 thetaStar.1 = 1 ∧
      Assumption3 mu2 model2.F (rotMatrix0 SigmaL₂ v0₂ 1) (Metric.closedBall 0 4)
        (Set.Icc (-1) 1) thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (TSeq m : ℝ) ^ (4 / (4 : ℝ) + 1)) (fun m ↦ (NSeq m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (NSeq m : ℝ)) (fun m ↦ Real.exp ((TSeq m : ℝ) ^ (1 / 5 : ℝ))) ∧
      rotMatrix0 SigmaL₂ v0₂ 1 = (3 : ℝ) • 1 := by
  have := isProbabilityMeasure_mu2
  have := isProbabilityMeasure_nuBump
  let PH₂ : Type := Fin 2 → Fin (2 - 1) → ℝ
  let U0₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R0₂ : Matrix (Fin 2) (Fin 2) ℝ := rotMatrix0 SigmaL₂ v0₂ U0₂
  let thetaStarH : PH₂ := ![ ![Real.pi / 2], ![0] ]
  let G₂ : PH₂ → Fin 2 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3)
  let phi₂ : PH₂ × ℝ → (PH₂ → Fin 2 → ℝ → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ :=
    fun θ ν x ↦ ![θ.2 + (ν θ.1 0 0 - G₂ θ.1 0 0) + x 0 0,
      θ.1 0 0 - Real.pi / 2 + x 0 1, θ.1 1 0 + x 1 0]
  let psi₂ : PH₂ → Fin 3 → ℝ := fun _ _ ↦ 0
  let C₂ : VineCopulaFamily (ℤ × Fin 2) svine21.vine :=
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩
  have hR0 : R0₂ = (3 : ℝ) • 1 := by
    have hsq0 : (Real.sqrt (2 / 9 : ℝ))⁻¹ * Real.sqrt 2 = 3 := by
      rw [show (2 / 9 : ℝ) = 2 * (1 / 3) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hsq1 : (Real.sqrt (1 / 18 : ℝ))⁻¹ * Real.sqrt (1 / 2) = 3 := by
      rw [show (1 / 18 : ℝ) = (1 / 2) * (1 / 3) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [R0₂, rotMatrix0_def, model2_covSqrt, v0₂, U0₂] using hsq0
    · simp [R0₂, rotMatrix0_def, model2_covSqrt, v0₂, U0₂]
    · simp [R0₂, rotMatrix0_def, model2_covSqrt, v0₂, U0₂]
    · simpa [R0₂, rotMatrix0_def, model2_covSqrt, v0₂, U0₂] using hsq1
  refine ⟨C₂, (thetaStarH, 0), G₂, phi₂, psi₂, ?_, ?_, model2_assumption1, assumption2_witness,
    ?_, by simp, by simp, ?_, ?_, ?_, ?_, rates_isMuchLess.1, rates_isMuchLess.2, hR0⟩
  · refine ⟨⟨fun _ ↦ ((0, 0), fun _ ↦ false), fun _ ↦ ((1, 0), fun _ ↦ false), fun h ↦ ?_⟩⟩
    have h0 : (0 : ℝ) = 1 := congrArg (fun f ↦ (f 0).1.1) h
    norm_num at h0
  · refine isMarkovianSVineModel_indep mu2 2 1 model2.F model2_F_meas ?_ (fun t j ↦ ?_) svine21
    · have hind_pair : iIndepFun (fun (t : ℤ) (ω : Omega2) ↦ (ω t).1) mu2 := by
        have hmu2 : mu2 = Measure.infinitePi (fun _ : ℤ ↦ (nuBump.prod nuBump).prod nuBoolSeq) :=
          omegaProdMeasure_def (nuBump.prod nuBump)
        rw [hmu2]; have := isProbabilityMeasure_nuBoolSeq
        exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ (nuBump.prod nuBump).prod nuBoolSeq)
          (X := fun _ (p : (ℝ × ℝ) × (ℕ → Bool)) ↦ p.1) (fun _ ↦ measurable_fst)
      let X : ℤ × Fin 2 → Omega2 → ℝ := fun v ω ↦ model2.F v.1 ω v.2
      have hXm : ∀ v, Measurable (X v) := fun v ↦ model2_F_meas v.1 v.2
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hXm]
      let M : Measure (ℤ × Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℤ × Fin 2 ↦ nuBump)
      let split : (ℤ × Fin 2 → ℝ) → (ℤ → ℝ) × (ℤ → ℝ) :=
        fun g ↦ (fun t ↦ g (t, 0), fun t ↦ g (t, 1))
      let join : (ℤ → ℝ) × (ℤ → ℝ) → (ℤ × Fin 2 → ℝ) :=
        fun p v ↦ if v.2 = 0 then p.1 v.1 else p.2 v.1
      have hsplit_m : Measurable split := by fun_prop
      have hjoin_m : Measurable join := measurable_pi_iff.mpr fun v ↦ by
        by_cases hv : v.2 = 0 <;> simp only [join, hv, ↓reduceIte] <;> fun_prop
      have hjoin_split : join ∘ split = id := by
        ext g ⟨t, j⟩; fin_cases j <;> rfl
      have hL_split : (mu2.map (fun ω v ↦ X v ω)).map split =
          (Measure.infinitePi (fun _ : ℤ ↦ nuBump)).prod
            (Measure.infinitePi (fun _ : ℤ ↦ nuBump)) := by
        rw [Measure.map_map hsplit_m (measurable_pi_iff.mpr hXm)]
        have hcomp : (split ∘ fun ω v ↦ X v ω) =
            (fun f : ℤ → ℝ × ℝ ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)) ∘
              fun ω t ↦ (ω t).1 := rfl
        have hm1 : ∀ t : ℤ, Measurable (fun ω : Omega2 ↦ (ω t).1) :=
          fun t ↦ measurable_fst.comp (measurable_pi_apply t)
        have hinf : mu2.map (fun ω t ↦ (ω t).1) =
            Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBump) := by
          have hinf_eq := (iIndepFun_iff_map_fun_eq_infinitePi_map hm1).mp hind_pair
          rw [hinf_eq]
          congrm Measure.infinitePi fun t ↦ ?_
          simpa [model2] using model2_map_F_pair t
        rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr hm1), hinf,
          infinitePi_prod_map_zip]
      have hM_ind : iIndepFun (fun (v : ℤ × Fin 2) (g : ℤ × Fin 2 → ℝ) ↦ g v) M :=
        iIndepFun_infinitePi (P := fun _ : ℤ × Fin 2 ↦ nuBump) (fun _ ↦ measurable_id)
      have hM_split : M.map split =
          (Measure.infinitePi (fun _ : ℤ ↦ nuBump)).prod
            (Measure.infinitePi (fun _ : ℤ ↦ nuBump)) := by
        have hdisj : Disjoint (Set.range fun t : ℤ ↦ (t, (0 : Fin 2)))
            (Set.range fun t : ℤ ↦ (t, (1 : Fin 2))) := by
          rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
          simp at hs
        have hind01 : IndepFun (fun (g : ℤ × Fin 2 → ℝ) t ↦ g (t, 0))
            (fun (g : ℤ × Fin 2 → ℝ) t ↦ g (t, 1)) M :=
          (hM_ind.indepFun_set _ _ hdisj (fun v ↦ measurable_pi_apply v)).comp
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply ⟨(t, 0), t, rfl⟩)
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply ⟨(t, 1), t, rfl⟩)
        have hmap_slice (j : Fin 2) :
            M.map (fun (g : ℤ × Fin 2 → ℝ) (t : ℤ) ↦ g (t, j)) =
              Measure.infinitePi (fun _ : ℤ ↦ nuBump) := by
          have hi := hM_ind.precomp (g := fun t : ℤ ↦ (t, j))
            (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
          have hi_eq := (iIndepFun_iff_map_fun_eq_infinitePi_map
            (fun t : ℤ ↦ measurable_pi_apply (t, j))).mp hi
          rw [hi_eq]
          congrm Measure.infinitePi fun t ↦ ?_
          exact Measure.infinitePi_map_eval _ (t, j)
        rw [show split = fun g ↦ (fun t ↦ g (t, 0), fun t ↦ g (t, 1)) from rfl,
          hind01.map_prod_eq_prod_map_map
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t, 0)).aemeasurable
            (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t, 1)).aemeasurable,
          hmap_slice 0, hmap_slice 1]
      have hEq : mu2.map (fun ω v ↦ X v ω) = M := by
        calc mu2.map (fun ω v ↦ X v ω)
            = (mu2.map (fun ω v ↦ X v ω)).map (join ∘ split) := by rw [hjoin_split, Measure.map_id]
          _ = ((mu2.map (fun ω v ↦ X v ω)).map split).map join :=
              (Measure.map_map hjoin_m hsplit_m).symm
          _ = (M.map split).map join := by rw [hL_split, hM_split]
          _ = M := by rw [Measure.map_map hjoin_m hsplit_m, hjoin_split, Measure.map_id]
      rw [hEq]
      congrm Measure.infinitePi fun v ↦ ?_
      exact (model2_map_F_coord v.1 v.2).symm
    · rw [model2_map_F_coord t j]; exact nullSingletonClass_nuBump
  · simp [model2_popGramMat]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; norm_num [v0₂]
  · intro i; fin_cases i <;> norm_num [v0₂]
  · ext r i; fin_cases r <;> fin_cases i <;>
      simp [sphericalRotMatrix_apply, sphericalUnitVec_def, thetaStarH]
  · have hproj (s k : Fin 2) (ω : Omega2) :
        (∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l) =
          3 * model2.F ((s.1 : ℤ) + 1) ω k := by
      change (∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l) = _
      rw [hR0]; fin_cases k <;> simp [Fin.sum_univ_two]
    have hp : Real.pi ≤ 4 := Real.pi_le_four
    have hp0 : 0 < Real.pi := Real.pi_pos
    let Lθ : (PH₂ × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun θ ↦ ![θ.2, θ.1 0 0, θ.1 1 0]
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        cont := continuous_pi_iff.mpr fun j ↦ by fin_cases j <;> dsimp <;> fun_prop }
    let Lx : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun x ↦ ![x 0 0, x 0 1, x 1 0]
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
        cont := continuous_pi_iff.mpr fun j ↦ by fin_cases j <;> dsimp <;> fun_prop }
    let L0 : ℝ →L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun t ↦ ![t, 0, 0]
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp
        cont := continuous_pi_iff.mpr fun j ↦ by fin_cases j <;> dsimp <;> fun_prop }
    let Lz : ((PH₂ × ℝ) × (Fin 2 → Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
      Lθ.comp (ContinuousLinearMap.fst ℝ (PH₂ × ℝ) (Fin 2 → Fin 2 → ℝ)) +
        Lx.comp (ContinuousLinearMap.snd ℝ (PH₂ × ℝ) (Fin 2 → Fin 2 → ℝ))
    let P1 : (PH₂ × ℝ) →L[ℝ] PH₂ := ContinuousLinearMap.fst ℝ PH₂ ℝ
    let cStar : Fin 3 → ℝ := ![0, Real.pi / 2, 0]
    have hL0_norm : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L0 (by norm_num) fun t ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg t)]
      intro j; fin_cases j
      · change ‖t‖ ≤ ‖t‖; exact le_rfl
      · change ‖(0 : ℝ)‖ ≤ ‖t‖; rw [norm_zero]; exact norm_nonneg t
      · change ‖(0 : ℝ)‖ ≤ ‖t‖; rw [norm_zero]; exact norm_nonneg t
    have hP1_norm : ‖P1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P1 (by norm_num) fun θ ↦ by
      rw [one_mul, Prod.norm_def]; exact le_max_left _ _
    have hphi_eq_z :
        (fun z : (PH₂ × ℝ) × (Fin 2 → Fin 2 → ℝ) ↦ phi₂ z.1 G₂ z.2) =
          fun z ↦ Lz z - cStar := by
      ext z j; fin_cases j
      · change z.1.2 + (G₂ z.1.1 0 0 - G₂ z.1.1 0 0) + z.2 0 0 = z.1.2 + z.2 0 0 - 0
        rw [sub_self, add_zero, sub_zero]
      · change z.1.1 0 0 - Real.pi / 2 + z.2 0 1 = z.1.1 0 0 + z.2 0 1 - Real.pi / 2
        ring
      · change z.1.1 1 0 + z.2 1 0 = z.1.1 1 0 + z.2 1 0 - 0
        rw [sub_zero]
    have hphi_G_fderiv_θ (x : Fin 2 → Fin 2 → ℝ) (θ : PH₂ × ℝ) :
        fderiv ℝ (fun θ' : PH₂ × ℝ ↦ phi₂ θ' G₂ x) θ = Lθ := by
      have heq : (fun θ' : PH₂ × ℝ ↦ phi₂ θ' G₂ x) = fun θ' ↦ Lθ θ' + (Lx x - cStar) := by
        ext θ' j; fin_cases j
        · change θ'.2 + (G₂ θ'.1 0 0 - G₂ θ'.1 0 0) + x 0 0 = θ'.2 + (x 0 0 - 0)
          rw [sub_self, add_zero, sub_zero]
        · change θ'.1 0 0 - Real.pi / 2 + x 0 1 = θ'.1 0 0 + (x 0 1 - Real.pi / 2)
          ring
        · change θ'.1 1 0 + x 1 0 = θ'.1 1 0 + (x 1 0 - 0)
          rw [sub_zero]
      rw [heq, fderiv_add_const]; exact Lθ.fderiv
    have hphi_fderiv_x (θ : PH₂ × ℝ) (x : Fin 2 → Fin 2 → ℝ) :
        fderiv ℝ (fun x' : Fin 2 → Fin 2 → ℝ ↦ phi₂ θ G₂ x') x = Lx := by
      have heq : (fun x' : Fin 2 → Fin 2 → ℝ ↦ phi₂ θ G₂ x') =
          fun x' ↦ (Lθ θ - cStar) + Lx x' := by
        ext x' j; fin_cases j
        · change θ.2 + (G₂ θ.1 0 0 - G₂ θ.1 0 0) + x' 0 0 = (θ.2 - 0) + x' 0 0
          rw [sub_self, add_zero, sub_zero]
        · change θ.1 0 0 - Real.pi / 2 + x' 0 1 = (θ.1 0 0 - Real.pi / 2) + x' 0 1
          rfl
        · change θ.1 1 0 + x' 1 0 = (θ.1 1 0 - 0) + x' 1 0
          rw [sub_zero]
      rw [heq, fderiv_const_add]; exact Lx.fderiv
    have hphi_nu_eq (ν : PH₂ → Fin 2 → ℝ → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
        (fun θ' : PH₂ × ℝ ↦ phi₂ θ' ν x) =
          fun θ' ↦ Lθ θ' + L0 (ν θ'.1 0 0) + (Lx x - cStar - L0 (G₂ 0 0 0)) := by
      ext θ' j; fin_cases j
      · change θ'.2 + (ν θ'.1 0 0 - G₂ θ'.1 0 0) + x 0 0 =
            θ'.2 + ν θ'.1 0 0 + (x 0 0 - 0 - G₂ 0 0 0)
        have hG : G₂ θ'.1 0 0 = G₂ 0 0 0 := rfl
        rw [hG]; ring
      · change θ'.1 0 0 - Real.pi / 2 + x 0 1 = θ'.1 0 0 + 0 + (x 0 1 - Real.pi / 2 - 0)
        ring
      · change θ'.1 1 0 + x 1 0 = θ'.1 1 0 + 0 + (x 1 0 - 0 - 0)
        ring
    have hphi_nu_fderiv (ν : PH₂ → Fin 2 → ℝ → ℝ)
        (hν : ∀ k x, Differentiable ℝ (fun θH ↦ ν θH k x))
        (x : Fin 2 → Fin 2 → ℝ) (θ : PH₂ × ℝ) :
        DifferentiableAt ℝ (fun θ' : PH₂ × ℝ ↦ phi₂ θ' ν x) θ ∧
          fderiv ℝ (fun θ' : PH₂ × ℝ ↦ phi₂ θ' ν x) θ =
            Lθ + L0 ∘L ((fderiv ℝ (fun θH : PH₂ ↦ ν θH 0 0) θ.1) ∘L P1) := by
      have hd : HasFDerivAt (fun θ' : PH₂ × ℝ ↦ phi₂ θ' ν x)
          (Lθ + L0 ∘L ((fderiv ℝ (fun θH : PH₂ ↦ ν θH 0 0) θ.1) ∘L P1)) θ := by
        rw [hphi_nu_eq ν x]
        exact (Lθ.hasFDerivAt.add
          (L0.comp_hasFDerivAt
            ((hν 0 0 θ.1).hasFDerivAt.comp_continuousLinearMap P1 θ))).add_const
          (Lx x - cStar - L0 (G₂ 0 0 0))
      exact ⟨hd.differentiableAt, hd.fderiv⟩
    refine
      { thetaH_compact := isCompact_closedBall 0 4
        thetaC_compact := isCompact_Icc
        thetaStar_interior := by
          rw [interior_prod_eq, interior_Icc]
          refine ⟨Metric.ball_subset_interior_closedBall ?_, by norm_num⟩
          rw [Metric.mem_ball, dist_zero_right]
          have hnorm_le : ‖thetaStarH‖ ≤ 2 := by
            rw [pi_norm_le_iff_of_nonneg (by norm_num)]
            intro i
            rw [pi_norm_le_iff_of_nonneg (by norm_num)]
            intro _
            fin_cases i <;> simp [thetaStarH, Real.norm_eq_abs, abs_of_pos hp0]; linarith
          linarith
        score_zero_at_star := fun j ↦ by
          fin_cases j
          · change ∫ ω, phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                  model2.F ((s.1 : ℤ) + 1) ω l) 0 + psi₂ thetaStarH 0 ∂mu2 = 0
            simp_rw [hproj]
            have heq : (fun ω : Omega2 ↦ phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 0 + psi₂ thetaStarH 0) =
                fun ω ↦ 3 * model2.F 1 ω 0 := by ext ω; simp [phi₂, psi₂]
            rw [heq, integral_const_mul, model2_F_mean 1 0, mul_zero]
          · change ∫ ω, phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                  model2.F ((s.1 : ℤ) + 1) ω l) 1 + psi₂ thetaStarH 1 ∂mu2 = 0
            simp_rw [hproj]
            have heq : (fun ω : Omega2 ↦ phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 1 + psi₂ thetaStarH 1) =
                fun ω ↦ 3 * model2.F 1 ω 1 := by ext ω; simp [phi₂, psi₂, thetaStarH]
            rw [heq, integral_const_mul, model2_F_mean 1 1, mul_zero]
          · change ∫ ω, phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                  model2.F ((s.1 : ℤ) + 1) ω l) 2 + psi₂ thetaStarH 2 ∂mu2 = 0
            simp_rw [hproj]
            have heq : (fun ω : Omega2 ↦ phi₂ (thetaStarH, 0) G₂
                (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 2 + psi₂ thetaStarH 2) =
                fun ω ↦ 3 * model2.F 2 ω 0 := by ext ω; simp [phi₂, psi₂, thetaStarH]
            rw [heq, integral_const_mul, model2_F_mean 2 0, mul_zero]
        identifiable := fun ε hε ↦ ⟨ε, hε, fun θ _ hnorm ↦ ?_⟩
        phi_contDiff := by
          rw [hphi_eq_z]
          exact Lz.contDiff.sub (contDiff_const (c := cStar))
        phi_envelope := ⟨fun ω ↦ 20 + 3 * (|model2.F 1 ω 0| + |model2.F 1 ω 1| + |model2.F 2 ω 0|),
          (integrable_const 20).add
            (((model2_F_int 1 0).abs.add (model2_F_int 1 1).abs).add
              (model2_F_int 2 0).abs |>.const_mul 3),
          fun θ hθ ω ↦ ?_⟩
        phi_theta_deriv_envelope := ⟨fun _ ↦ ‖Lθ‖, integrable_const _, fun θ _ ω ↦ by
          let xω : Fin 2 → Fin 2 → ℝ := fun s k ↦
            ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l
          exact (congrArg norm (hphi_G_fderiv_θ xω θ)).le⟩
        phi_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ supDiff hs ω ↦ ?_⟩
        phi_mixed_deriv_differentiable := fun x ↦ by
          rw [show (fun θ : PH₂ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₂ θ G₂ x') x) = fun _ ↦ Lx from
            funext fun θ ↦ hphi_fderiv_x θ x]
          exact differentiable_const Lx
        phi_mixed_deriv_continuous := fun θ _ ↦ by
          have hconst : (fun x : Fin 2 → Fin 2 → ℝ ↦
              fderiv ℝ (fun θ' : PH₂ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₂ θ' G₂ x') x) θ) =
              fun _ ↦ 0 := funext fun x ↦ by
            have hLx : (fun θ' : PH₂ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₂ θ' G₂ x') x) =
                fun _ ↦ Lx := funext fun θ' ↦ hphi_fderiv_x θ' x
            rw [hLx, fderiv_const_apply]
          rw [hconst]
          exact continuous_const
        phi_spatial_lip := ⟨1, by norm_num, 1, by norm_num, fun θ _ ν _ x y ↦ ?_⟩
        phi_theta_deriv_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ hν₁ hν₂ supDiff derivDiff hs hd ω ↦ ?_⟩ }
    · have hint_vec : (fun j : Fin 3 ↦ ∫ ω, (phi₂ θ G₂
          (fun s k ↦ ∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l) j +
          psi₂ θ.1 j) ∂mu2) = ![θ.2, θ.1 0 0 - Real.pi / 2, θ.1 1 0] := by
        ext j; fin_cases j
        · change ∫ ω, phi₂ θ G₂
              (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                model2.F ((s.1 : ℤ) + 1) ω l) 0 + psi₂ θ.1 0 ∂mu2 = θ.2
          simp_rw [hproj]
          have heq : (fun ω : Omega2 ↦ phi₂ θ G₂
              (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 0 + psi₂ θ.1 0) =
              fun ω ↦ θ.2 + 3 * model2.F 1 ω 0 := by ext ω; simp [phi₂, psi₂]
          rw [heq, integral_add (integrable_const _) ((model2_F_int 1 0).const_mul 3),
            integral_const, integral_const_mul, model2_F_mean 1 0, mul_zero, add_zero]
          simp
        · change ∫ ω, phi₂ θ G₂
              (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                model2.F ((s.1 : ℤ) + 1) ω l) 1 + psi₂ θ.1 1 ∂mu2 = θ.1 0 0 - Real.pi / 2
          simp_rw [hproj]
          have heq : (fun ω : Omega2 ↦ phi₂ θ G₂
              (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 1 + psi₂ θ.1 1) =
              fun ω ↦ (θ.1 0 0 - Real.pi / 2) + 3 * model2.F 1 ω 1 := by ext ω; simp [phi₂, psi₂]
          rw [heq, integral_add (integrable_const _) ((model2_F_int 1 1).const_mul 3),
            integral_const, integral_const_mul, model2_F_mean 1 1, mul_zero, add_zero]
          simp
        · change ∫ ω, phi₂ θ G₂
              (fun s k ↦ ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l *
                model2.F ((s.1 : ℤ) + 1) ω l) 2 + psi₂ θ.1 2 ∂mu2 = θ.1 1 0
          simp_rw [hproj]
          have heq : (fun ω : Omega2 ↦ phi₂ θ G₂
              (fun s k ↦ 3 * model2.F ((s.1 : ℤ) + 1) ω k) 2 + psi₂ θ.1 2) =
              fun ω ↦ θ.1 1 0 + 3 * model2.F 2 ω 0 := by ext ω; simp [phi₂, psi₂]
          rw [heq, integral_add (integrable_const _) ((model2_F_int 2 0).const_mul 3),
            integral_const, integral_const_mul, model2_F_mean 2 0, mul_zero, add_zero]
          simp
      rw [hint_vec]
      let w : Fin 3 → ℝ := ![θ.2, θ.1 0 0 - Real.pi / 2, θ.1 1 0]
      have hw_ge (j : Fin 3) : |w j| ≤ vecNorm w := by
        rw [vecNorm_apply, vecSqNorm_apply, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k : Fin 3 ↦ (w k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have hmax : ‖θ - (thetaStarH, (0 : ℝ))‖ ≤ vecNorm w := by
        rw [Prod.norm_def, max_le_iff]
        refine ⟨(pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).mpr fun j ↦ ?_,
          by simpa [Real.norm_eq_abs, w] using hw_ge 0⟩
        fin_cases i <;> fin_cases j
        · simpa [thetaStarH, Real.norm_eq_abs, w] using hw_ge 1
        · simpa [thetaStarH, Real.norm_eq_abs, w] using hw_ge 2
      exact hnorm.le.trans hmax
    · have hH : ‖θ.1‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ.1
      have hC : |θ.2| ≤ 1 := abs_le.mpr hθ.2
      have hH0 : |θ.1 0 0| ≤ 4 :=
        (norm_le_pi_norm (θ.1 0) 0).trans ((norm_le_pi_norm θ.1 0).trans hH)
      have hH1 : |θ.1 1 0| ≤ 4 :=
        (norm_le_pi_norm (θ.1 1) 0).trans ((norm_le_pi_norm θ.1 1).trans hH)
      have hle_sum : vecNorm (phi₂ θ G₂
          (fun s k ↦ ∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l)) ≤
          |θ.2 + 3 * model2.F 1 ω 0| + |θ.1 0 0 - Real.pi / 2 + 3 * model2.F 1 ω 1| +
            |θ.1 1 0 + 3 * model2.F 2 ω 0| := by
        rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_three]
        simp_rw [show R0₂ = rotMatrix0 SigmaL₂ v0₂ U0₂ from rfl, hproj, phi₂, sub_self, add_zero]
        dsimp
        have hsq : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ (|a| + |b| + |c|) ^ 2 := fun a b c ↦ by
          nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, sq_abs a, sq_abs b, sq_abs c]
        exact (Real.sqrt_le_sqrt (hsq _ _ _)).trans_eq (Real.sqrt_sq (by positivity))
      calc vecNorm (phi₂ θ G₂ (fun s k ↦ ∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l))
          ≤ |θ.2 + 3 * model2.F 1 ω 0| + |θ.1 0 0 - Real.pi / 2 + 3 * model2.F 1 ω 1| +
              |θ.1 1 0 + 3 * model2.F 2 ω 0| := hle_sum
        _ ≤ (|θ.2| + |3 * model2.F 1 ω 0|) + (|θ.1 0 0 - Real.pi / 2| + |3 * model2.F 1 ω 1|) +
              (|θ.1 1 0| + |3 * model2.F 2 ω 0|) := by gcongr <;> exact abs_add_le _ _
        _ ≤ (1 + 3 * |model2.F 1 ω 0|) + ((|θ.1 0 0| + |Real.pi / 2|) + 3 * |model2.F 1 ω 1|) +
              (4 + 3 * |model2.F 2 ω 0|) := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
            gcongr; exact abs_sub _ _
        _ ≤ 20 + 3 * (|model2.F 1 ω 0| + |model2.F 1 ω 1| + |model2.F 2 ω 0|) := by
            have := abs_of_pos (by linarith : 0 < Real.pi / 2); linarith
    · have hvec : (fun j : Fin 3 ↦
          phi₂ θ ν₁ (fun s k ↦ ∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l) j -
          phi₂ θ ν₂ (fun s k ↦ ∑ l : Fin 2, R0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l) j) =
          ![ν₁ θ.1 0 0 - ν₂ θ.1 0 0, 0, 0] := by
        ext j; fin_cases j <;> simp [phi₂]
      rw [hvec, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs, hs θ.1 0 0]
    · have hvec : (fun j : Fin 3 ↦ phi₂ θ ν x j - phi₂ θ ν y j) =
          ![x 0 0 - y 0 0, x 0 1 - y 0 1, x 1 0 - y 1 0] := by
        ext j; fin_cases j <;> simp [phi₂]
      rw [hvec, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_three, one_mul]
      refine Real.sqrt_le_sqrt ?_
      simp only [Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecSqNorm_apply, Fin.sum_univ_two, Fin.isValue]
      linarith [sq_nonneg (x 1 1 - y 1 1)]
    · let xω : Fin 2 → Fin 2 → ℝ := fun s k ↦
        ∑ l : Fin 2, rotMatrix0 SigmaL₂ v0₂ U0₂ k l * model2.F ((s.1 : ℤ) + 1) ω l
      have h1 := hphi_nu_fderiv ν₁ hν₁ xω θ
      have h2 := hphi_nu_fderiv ν₂ hν₂ xω θ
      refine ⟨h1.1, h2.1, ?_⟩
      rw [h1.2, h2.2, add_sub_add_left_eq_sub, ← L0.comp_sub, ← ContinuousLinearMap.sub_comp]
      let D₁ := fderiv ℝ (fun θH : PH₂ ↦ ν₁ θH 0 0) θ.1
      let D₂ := fderiv ℝ (fun θH : PH₂ ↦ ν₂ θH 0 0) θ.1
      have hsup0 : 0 ≤ supDiff := (abs_nonneg _).trans (hs 0 0 0)
      have hderiv0 : 0 ≤ derivDiff := (norm_nonneg _).trans (hd θ.1 0 0)
      have hD12 : ‖(D₁ - D₂).comp P1‖ ≤ derivDiff :=
        ((D₁ - D₂).opNorm_comp_le P1).trans <|
          (mul_le_mul (hd θ.1 0 0) hP1_norm (norm_nonneg P1) hderiv0).trans_eq (mul_one _)
      have hnorm : ‖L0.comp ((D₁ - D₂).comp P1)‖ ≤ derivDiff :=
        (L0.opNorm_comp_le _).trans <|
          (mul_le_mul hL0_norm hD12 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      exact hnorm.trans (show derivDiff ≤ 1 * (supDiff + derivDiff) by linarith)

/-- Concrete `K = 2, p = 1` non-vacuity witness jointly satisfying `IsMarkovianSVineModel`
(`Definition 1`), `Assumption1`, `Assumption2`, `Assumption3`, distinct population eigenvalues, the
spherical rotation identity (`eq. (C.2)`), and `T^{4/δ_ε + 1} ≪ N ≪ exp(T^{1/5})`. -/
theorem exists_nontrivial_joint_model_k2 :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 2) (SigmaL SigmaF : Matrix (Fin 2) (Fin 2) ℝ)
      (gProj : (Fin 2 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 2 1) (C : VineCopulaFamily (ℤ × Fin 2) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 2 → ℝ) (U0 : Matrix (Fin 2) (Fin 2) ℝ)
      (ThetaH : Set (Fin 2 → Fin (2 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 2 → Fin (2 - 1) → ℝ) × PC)
      (G : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ)
      (phi : (Fin 2 → Fin (2 - 1) → ℝ) × PC →
        ((Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ) →
        (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ)
      (psi : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 3 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 2 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧
      StrictAnti v0 ∧ (∀ i : Fin 2, 0 < v0 i) ∧
      sphericalRotMatrix 2 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) := by
  obtain ⟨C, thetaStar, G, phi, psi, h⟩ := model2_joint_props
  exact ⟨Omega2, ℝ, inferInstance, mu2, isProbabilityMeasure_mu2, inferInstance, inferInstance,
    model2, SigmaL₂, SigmaF₂, gProj₂, 4, svine21, C, TSeq, NSeq, rhoBump, bSeq, v0₂, 1,
    Metric.closedBall 0 4, Set.Icc (-1) 1, thetaStar, G, phi, psi,
    h.1, isProbabilityMeasure_mu2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_2508_11619
