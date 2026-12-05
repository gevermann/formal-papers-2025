module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.MatrixTraceAndDet
public import Papers.arxiv_2501_13695.MultivariateDiff
public import Papers.arxiv_2501_13695.OneVarCharacterizations
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complete Monotonicity on Cones and Strong Superadditivity (Section 4)

Formalization of Section 4 of Constantin P. Niculescu, *Old and New on Strongly
Subadditive/Superadditive Functions* (`arXiv:2501.13695`), under standard Lean axioms:

- **Definition 1**: complete monotonicity on cones and closures
  (`IsCompletelyMonotoneOnCone`, `IsCompletelyMonotoneOnClosureCone`), dual cones (`dualCone`),
  self-duality of `ℝ₊ⁿ` and `Sym⁺(n, ℝ)`, 1D bridges to `TauCeti`, and exponential/power examples.
- **Theorem 6**: 1D Bernstein–Hausdorff–Widder–Choquet characterization
  (`hausdorff_bernstein_widder_1d`), multidimensional Laplace transform sufficiency and
  2-monotonicity, and a counterexample to the claimed probability normalization (`Φ(x) = 2 e^{-x}`).
- **Corollary 6 & Examples 1–2**: strong superadditivity of
  `x ↦ Φ(x + x₀) - Φ(x₀)` on `ℝ₊` and closure cones, `(1 + a e^{-x})^β - (1 + a)^β` on `ℝ₊`,
  and `e₂(x + 1)^{-β} - e₂(1)^{-β}` on `ℝ₊⁴` for `β ∈ {0} ∪ [1, ∞)`.

## Formalization Notes

- In Section 4, Theorem 6 (`\label{thm_BHWCh}`, p. 11), the representing measure `μ` on `C*` is
  claimed to be a Borel *probability* measure for every continuous completely monotone
  `Φ : closure C → ℝ₊`. Since `Φ(0) = μ(C*)`, any nonzero scaling fails `μ(C*) = 1`; for
  `Φ(x) = 2 * exp (-x)` on `[0, ∞)`, every representing measure satisfies `μ(univ) = 2 ≠ 1`
  (`not_probability_measure_of_completelyMonotone_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology
open scoped ContDiff Matrix NNReal ENNReal MeasureTheory

/-! ### 1. Complete Monotonicity on Cones, Dual Cones, and Basic Examples (Definition 1) -/

section Definition1

/-- **Definition 1 (open-cone case)**: a function `f : V → ℝ` is
completely monotone on a convex cone `C` if it is nonnegative and `C^∞` on `C` and for every
`k ≥ 1`, every `x ∈ C`, and all directions `v₁, …, vₖ ∈ C`,
`0 ≤ (-1)^k * D^k f(x)(v₁, …, vₖ)`. -/
def IsCompletelyMonotoneOnCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) (f : V → ℝ) : Prop :=
  (∀ x ∈ (C : Set V), 0 ≤ f x) ∧
    ContDiffOn ℝ ∞ f (C : Set V) ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ x ∈ (C : Set V), ∀ v : Fin k → V,
      (∀ i, v i ∈ (C : Set V)) → 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x v

/-- **Definition 1 (closure-cone case)**: `f : V → ℝ` is completely
monotone on `closure C` if it is continuous on `closure C` and completely monotone on `C`. -/
def IsCompletelyMonotoneOnClosureCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) (f : V → ℝ) : Prop :=
  ContinuousOn f (closure (C : Set V)) ∧ IsCompletelyMonotoneOnCone C f

/-- A function completely monotone on `closure C` is nonnegative on `closure C`. -/
theorem IsCompletelyMonotoneOnClosureCone.nonneg_on_closure {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V} {f : V → ℝ}
    (hf : IsCompletelyMonotoneOnClosureCone C f) :
    ∀ x ∈ closure (C : Set V), 0 ≤ f x := by
  intro x hx
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
  have htend : Tendsto (fun n : ℕ ↦ f (u n)) atTop (𝓝 (f x)) :=
    (hf.1.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hu_lim, Eventually.of_forall fun n ↦ subset_closure (hu_mem n)⟩)
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hf.2.1 (u n) (hu_mem n))

/-- The topological closure of a convex cone `C`, viewed as a `ConvexCone ℝ V`. -/
def closureCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) : ConvexCone ℝ V where
  carrier := closure (C : Set V)
  smul_mem' c hc x hx := by
    have himg : ((Homeomorph.smulOfNeZero c hc.ne') : V → V) '' closure (C : Set V) =
        closure (((Homeomorph.smulOfNeZero c hc.ne') : V → V) '' (C : Set V)) :=
      (Homeomorph.smulOfNeZero c hc.ne').image_closure (C : Set V)
    have hmem : c • x ∈ closure (((Homeomorph.smulOfNeZero c hc.ne') : V → V) '' (C : Set V)) := by
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨y, hy, rfl⟩
    exact C.smul_mem hc hy
  add_mem' _ hx _ hy :=
    map_mem_closure₂ continuous_add hx hy fun _ ha _ hb ↦ C.add_mem ha hb

@[simp]
theorem mem_closureCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} {x : V} :
    x ∈ closureCone C ↔ x ∈ closure (C : Set V) :=
  Iff.rfl

theorem zero_mem_closureCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hne : (C : Set V).Nonempty) :
    (0 : V) ∈ closureCone C := by
  obtain ⟨x, hx⟩ := hne
  have ht0 : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • x)) :=
      (tendsto_id.smul_const x).mono_left nhdsWithin_le_nhds
    rwa [zero_smul] at h1
  exact isClosed_closure.mem_of_tendsto ht0
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
      subset_closure (C.smul_mem (mem_Ioi.mp ht) hx))

/-- The dual cone `C* = {ℓ ∈ V* | ∀ x ∈ C, 0 ≤ ℓ x}`. -/
def dualCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) : ConvexCone ℝ (V →L[ℝ] ℝ) where
  carrier := {ℓ | ∀ x ∈ (C : Set V), 0 ≤ ℓ x}
  smul_mem' _ hc _ hℓ x hx := mul_nonneg hc.le (hℓ x hx)
  add_mem' _ hℓ₁ _ hℓ₂ x hx := add_nonneg (hℓ₁ x hx) (hℓ₂ x hx)

@[simp]
theorem mem_dualCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} {ℓ : V →L[ℝ] ℝ} :
    ℓ ∈ dualCone C ↔ ∀ x ∈ (C : Set V), 0 ≤ ℓ x :=
  Iff.rfl

theorem isClosed_dualCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) : IsClosed (dualCone C : Set (V →L[ℝ] ℝ)) := by
  have heq : (dualCone C : Set (V →L[ℝ] ℝ)) =
      ⋂ x ∈ (C : Set V), {ℓ : V →L[ℝ] ℝ | 0 ≤ ℓ x} := by
    ext ℓ; simp only [SetLike.mem_coe, mem_dualCone, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x).continuous

theorem nonneg_on_closure_of_mem_dualCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} {ℓ : V →L[ℝ] ℝ} (hℓ : ℓ ∈ dualCone C)
    {x : V} (hx : x ∈ closure (C : Set V)) : 0 ≤ ℓ x :=
  closure_minimal (fun y hy ↦ hℓ y hy) (isClosed_le continuous_const ℓ.continuous) hx

/-- **Self-duality of `ℝ₊ⁿ`** (Boyd–Vandenberghe, Ex. 2.24): a continuous linear functional `ℓ`
lies in `(piNonnegCone n)*` if and only if its coordinate vector lies in `piNonnegCone n`, and
`(∀ x ∈ piNonnegCone n, 0 ≤ ∑ i, y i * x i) ↔ y ∈ piNonnegCone n`. -/
theorem piNonnegCone_self_dual (n : ℕ) :
    (∀ ℓ : (Fin n → ℝ) →L[ℝ] ℝ,
      ℓ ∈ dualCone (piNonnegCone n) ↔ (fun i : Fin n ↦ ℓ (Pi.single i 1)) ∈ piNonnegCone n) ∧
    (∀ y : Fin n → ℝ,
      (∀ x ∈ (piNonnegCone n : Set (Fin n → ℝ)), 0 ≤ ∑ i : Fin n, y i * x i) ↔
        y ∈ piNonnegCone n) := by
  refine ⟨fun ℓ ↦ ⟨fun hℓ i ↦ hℓ (Pi.single i 1) fun j ↦ ?_, fun hy x hx ↦ ?_⟩,
    fun y ↦ ⟨fun hy i ↦ ?_, fun hy x hx ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)⟩⟩
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · have hx_decomp : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_decomp, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg (hx i) (hy i)
  · have h := hy (Pi.single i 1) fun j ↦ by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    simpa [Pi.single_apply] using h

/-- **Self-duality of `Sym⁺(n, ℝ)`** (Boyd–Vandenberghe, Ex. 2.24): a real symmetric matrix `A`
is positive semidefinite if and only if `0 ≤ (A * B).trace` for every `B ∈ posSemidefCone n`. -/
theorem posSemidefCone_self_dual {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsHermitian) :
    (∀ B ∈ (posSemidefCone n : Set (Matrix (Fin n) (Fin n) ℝ)), 0 ≤ (A * B).trace) ↔
      A ∈ posSemidefCone n := by
  constructor
  · intro hdual
    rw [mem_posSemidefCone]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_symm fun v ↦ ?_
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
    have hB_psd : B.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
      · ext i j; simp [B, Matrix.vecMulVec_apply, mul_comm]
      · have hquad : star w ⬝ᵥ (B *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
          simp only [B, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
          calc ∑ i : Fin n, w i * ∑ j : Fin n, v i * v j * w j
              = ∑ i : Fin n, ∑ j : Fin n, (v i * w i) * (v j * w j) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ i : Fin n, v i * w i) * ∑ j : Fin n, v j * w j :=
                  (Finset.sum_mul_sum _ _ _ _).symm
        rw [hquad]; exact sq_nonneg _
    have htr : (A * B).trace = star v ⬝ᵥ (A *ᵥ v) := by
      simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        star_trivial, dotProduct, Matrix.mulVec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : A j i = A i j := by simpa using hA_symm.apply i j
      rw [hij]; ring
    rw [← htr]; exact hdual B hB_psd
  · intro hA B hB
    change A.PosSemidef at hA; change B.PosSemidef at hB
    let U : Matrix (Fin n) (Fin n) ℝ := hB.isHermitian.eigenvectorUnitary
    let ev : Fin n → ℝ := hB.isHermitian.eigenvalues
    have hstar_U : (star hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᴴ := by
      rw [Matrix.star_eq_conjTranspose]
    have hU_mul_star : U * Uᴴ = 1 := by
      have h1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
      rw [Unitary.coe_star, hstar_U] at h1; exact h1
    have hB_eq : B = U * Matrix.diagonal ev * Uᴴ := by
      have h1 := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, hstar_U] at h1
      simp only [RCLike.ofReal_real_eq_id] at h1
      calc B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U * Uᴴ) * B * (U * Uᴴ) := by rw [hU_mul_star]
        _ = U * (Uᴴ * B * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (id ∘ hB.isHermitian.eigenvalues) * Uᴴ := by rw [h1]
        _ = U * Matrix.diagonal ev * Uᴴ := rfl
    have htr : (A * B).trace = ∑ i : Fin n, (Uᴴ * A * U) i i * ev i := by
      calc (A * B).trace = (A * (U * Matrix.diagonal ev * Uᴴ)).trace := by rw [hB_eq]
        _ = ((A * U * Matrix.diagonal ev) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (A * U * Matrix.diagonal ev)).trace :=
              Matrix.trace_mul_comm (A * U * Matrix.diagonal ev) Uᴴ
        _ = ((Uᴴ * A * U) * Matrix.diagonal ev).trace := by simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin n, (Uᴴ * A * U) i i * ev i := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((hA.conjTranspose_mul_mul_same U).diag_nonneg) (hB.eigenvalues_nonneg i)

/-- Bridge between `IsCompletelyMonotoneOnCone posConeReal f` and
`TauCeti.IsCompletelyMonotoneOnIoi f`. -/
theorem isCompletelyMonotoneOnCone_posConeReal_iff {f : ℝ → ℝ} :
    TauCeti.IsCompletelyMonotoneOnIoi f ↔ IsCompletelyMonotoneOnCone posConeReal f := by
  have hset : (posConeReal : Set ℝ) = Ioi (0 : ℝ) := rfl
  rw [TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn,
    TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
      isOpen_Ioi.uniqueDiffOn,
    IsCompletelyMonotoneOnCone, hset]
  have hid : ∀ (k : ℕ) {x : ℝ}, x ∈ Ioi (0 : ℝ) →
      iteratedDerivWithin k f (Ioi 0) x = iteratedDeriv k f x := fun k _ hx ↦
    iteratedDerivWithin_of_isOpen isOpen_Ioi hx
  refine ⟨fun ⟨hcont, hsign⟩ ↦ ⟨fun x hx ↦ ?_, hcont, fun k _ x hx v hv ↦ ?_⟩,
    fun ⟨h0, hcont, hsign⟩ ↦ ⟨hcont, fun k x hx ↦ ?_⟩⟩
  · have h0 := hsign 0 x hx; rwa [hid 0 hx, iteratedDeriv_zero, pow_zero, one_mul] at h0
  · rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, ← mul_assoc,
      mul_comm _ (∏ i, v i), mul_assoc]
    have hk := hsign k x hx; rw [hid k hx] at hk
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hv i)) hk
  · rw [hid k hx]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [iteratedDeriv_zero] using h0 x hx
    · have h1 := hsign k hk x hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] using h1

/-- Bridge between `IsCompletelyMonotoneOnClosureCone posConeReal f` and
`TauCeti.IsContinuousCompletelyMonotoneOnIoi f`. -/
theorem isCompletelyMonotoneOnClosureCone_posConeReal_iff {f : ℝ → ℝ} :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi f ↔
      IsCompletelyMonotoneOnClosureCone posConeReal f := by
  have hcl : closure (posConeReal : Set ℝ) = Ici (0 : ℝ) := closure_Ioi (a := (0 : ℝ))
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff, IsCompletelyMonotoneOnClosureCone, hcl,
    isCompletelyMonotoneOnCone_posConeReal_iff]

private lemma contDiffOn_iteratedFDeriv_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    (k : ℕ) : ∀ {G : E → F}, ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k G) U := by
  induction k with
  | zero =>
    intro G hG
    have heq : iteratedFDeriv ℝ 0 G =
        fun x : E ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (G x) := by
      ext x v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hG
  | succ k ih =>
    intro G hG
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ E) F).symm.contDiff.comp_contDiffOn
      ((ih hG).fderiv_of_isOpen hU (m := ∞) (by simp))

private lemma eventuallyEq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    ∀ {f g : E → F} {x : E}, f =ᶠ[𝓝 x] g → iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  induction k with
  | zero =>
    intro f g x hfg
    ext v; simp [hfg.self_of_nhds]
  | succ k ih =>
    intro f g x hfg
    ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hfg
    have hfd : fderiv ℝ (iteratedFDeriv ℝ k f) x = fderiv ℝ (iteratedFDeriv ℝ k g) x :=
      Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [hU_open.mem_nhds hxU] with y hyU
        exact ih (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hyU) hU_sub))
    rw [hfd]

private lemma iteratedFDeriv_comp_continuousLinearMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : V) (v : Fin k → V) :
    iteratedFDeriv ℝ k (g ∘ L) x v = (∏ i : Fin k, L (v i)) * iteratedDeriv k g (L x) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedFDeriv_succ_apply_left]
    have hfun : (fun y : V ↦ iteratedFDeriv ℝ k (g ∘ L) y (Fin.tail v)) =
        fun y : V ↦ (∏ i : Fin k, L (Fin.tail v i)) * iteratedDeriv k g (L y) := by
      ext y; exact ih y (Fin.tail v)
    have hg_all : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m g) := by
      intro m
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hg
      | succ m ihm =>
        rw [iteratedDeriv_succ]
        exact contDiffOn_univ.mp
          ((contDiffOn_univ.mpr ihm).deriv_of_isOpen isOpen_univ (m := ∞) (by simp))
    have hg_iter : ContDiff ℝ ∞ (iteratedDeriv k g) := hg_all k
    have hdiff_at : DifferentiableAt ℝ (iteratedDeriv k g) (L x) :=
      (hg_iter.differentiable (by simp)).differentiableAt
    have hcomp : HasFDerivAt
        (fun y : V ↦ (∏ i : Fin k, L (Fin.tail v i)) * iteratedDeriv k g (L y))
        (((∏ i : Fin k, L (Fin.tail v i)) * iteratedDeriv (k + 1) g (L x)) • L) x := by
      rw [iteratedDeriv_succ]
      have h1 := (hdiff_at.hasDerivAt.hasFDerivAt.comp x L.hasFDerivAt).const_mul
        (∏ i : Fin k, L (Fin.tail v i))
      exact h1.congr_fderiv (by ext w; simp; ring)
    have hcd_comp : ContDiff ℝ ∞ (g ∘ L) := hg.comp L.contDiff
    have hfd_k : ContDiff ℝ ∞ (iteratedFDeriv ℝ k (g ∘ L)) :=
      contDiffOn_univ.mp (contDiffOn_iteratedFDeriv_of_isOpen isOpen_univ k hcd_comp.contDiffOn)
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k (g ∘ L)) x :=
      (hfd_k.differentiable (by simp)).differentiableAt
    have hev : HasFDerivAt (fun y : V ↦ iteratedFDeriv ℝ k (g ∘ L) y (Fin.tail v))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) ℝ (Fin.tail v)).comp
          (fderiv ℝ (iteratedFDeriv ℝ k (g ∘ L)) x)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) ℝ (Fin.tail v)).hasFDerivAt.comp
        x h1.hasFDerivAt
    have hfd : fderiv ℝ (iteratedFDeriv ℝ k (g ∘ L)) x (v 0) (Fin.tail v) =
        fderiv ℝ (fun y : V ↦ iteratedFDeriv ℝ k (g ∘ L) y (Fin.tail v)) x (v 0) := by
      rw [hev.fderiv]; rfl
    rw [hfd, hfun, hcomp.fderiv, smul_apply, smul_eq_mul, Fin.prod_univ_succ]
    change (∏ i : Fin k, L (Fin.tail v i)) * iteratedDeriv (k + 1) g (L x) * L (v 0) =
      (L (v 0) * ∏ i : Fin k, L (Fin.tail v i)) * iteratedDeriv (k + 1) g (L x)
    ring

private lemma iteratedDeriv_exp_eq (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

/-- **Section 4 exponential example**: for `α i ≥ 0`, `x ↦ Real.exp (-∑ i, α i * x i)` is
completely monotone on `closure (piNonnegCone n) = piNonnegCone n`. -/
theorem exp_neg_dot_isCompletelyMonotoneOnClosureCone {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i : Fin n, 0 ≤ α i) :
    IsCompletelyMonotoneOnClosureCone (piNonnegCone n)
      (fun x : Fin n → ℝ ↦ Real.exp (-∑ i : Fin n, α i * x i)) := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    -∑ i : Fin n, α i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hL_apply : ∀ x : Fin n → ℝ, L x = -∑ i : Fin n, α i * x i := fun x ↦ by
    simp [L, sum_apply, smul_eq_mul]
  have hfun : (fun x : Fin n → ℝ ↦ Real.exp (-∑ i : Fin n, α i * x i)) = Real.exp ∘ L := by
    ext x; simp [hL_apply]
  have hs : ContDiff ℝ ∞ (Real.exp ∘ L) := Real.contDiff_exp.comp L.contDiff
  rw [hfun]
  refine ⟨hs.continuous.continuousOn, fun x _ ↦ Real.exp_nonneg _, hs.contDiffOn,
    fun k _ x _ v hv ↦ ?_⟩
  rw [iteratedFDeriv_comp_continuousLinearMap L Real.contDiff_exp k x v, iteratedDeriv_exp_eq]
  have hneg : (-1 : ℝ) ^ k = ∏ _ : Fin k, (-1 : ℝ) := by simp
  have hprod : (-1 : ℝ) ^ k * (∏ i : Fin k, L (v i)) = ∏ i : Fin k, (-L (v i)) := by
    rw [hneg, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [← mul_assoc, hprod]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Real.exp_nonneg _)
  rw [hL_apply, neg_neg]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (hv i j)

private lemma iteratedDeriv_rpow_neg_sign {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      iteratedDeriv m (fun s : ℝ ↦ s ^ (-a)) t = (-1 : ℝ) ^ m * c * t ^ (-a - (m : ℝ)) := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun t _ ↦ by simp [iteratedDeriv_zero]⟩
  | succ m ih =>
    obtain ⟨c, hc, hformula⟩ := ih
    refine ⟨c * (a + (m : ℝ)), mul_nonneg hc (by positivity), fun t ht ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun s : ℝ ↦ s ^ (-a)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (-1 : ℝ) ^ m * c * s ^ (-a - (m : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hformula s hs
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ m * c * s ^ (-a - (m : ℝ)))
        ((-1 : ℝ) ^ m * c * ((-a - (m : ℝ)) * t ^ (-a - (m : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul ((-1 : ℝ) ^ m * c)
    rw [hd.deriv, pow_succ]
    push_cast
    have hexp : -a - (m : ℝ) - 1 = -a - ((m : ℝ) + 1) := by ring
    rw [hexp]; ring

private lemma contDiffOn_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x : E ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    have hfun : (fun x : E ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y : E ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    have hfun : (fun y : E ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; rw [Finset.prod_insert ha]
    rw [hfun, Finset.sum_insert ha, Finset.erase_insert ha]
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert hmul using 1
    rw [Finset.smul_sum]
    have hsum_eq : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j x) • f' i =
        ∑ i ∈ s, f a x • (∏ j ∈ s.erase i, f j x) • f' i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have ha_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_erase, smul_smul]
    rw [hsum_eq, add_comm]

private lemma iteratedFDeriv_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {G : E → E →L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G U) (k : ℕ) :
    ∀ {x : E}, x ∈ U → ∀ (u : Fin k → E) (w : E),
      iteratedFDeriv ℝ k G x u w = iteratedFDeriv ℝ k (fun y : E ↦ G y w) x u := by
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro x hx u w
    have hGk : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k G) U :=
      contDiffOn_iteratedFDeriv_of_isOpen hU k hG
    have hGw : ContDiffOn ℝ ∞ (fun y : E ↦ G y w) U :=
      (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp_contDiffOn hG
    have hGwk : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k (fun y : E ↦ G y w)) U :=
      contDiffOn_iteratedFDeriv_of_isOpen hU k hGw
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) x :=
      (hGk.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun y : E ↦ G y w)) x :=
      (hGwk.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    let ev1 : (E [×k]→L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) (E →L[ℝ] ℝ) (Fin.tail u))
    let ev2 : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (Fin.tail u)
    have h1 : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ k G y (Fin.tail u) w)
        (ev1.comp (fderiv ℝ (iteratedFDeriv ℝ k G) x)) x :=
      ev1.hasFDerivAt.comp x hd1.hasFDerivAt
    have h2 : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ k (fun z : E ↦ G z w) y (Fin.tail u))
        (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z : E ↦ G z w)) x)) x :=
      ev2.hasFDerivAt.comp x hd2.hasFDerivAt
    have hev_eq : (fun y : E ↦ iteratedFDeriv ℝ k G y (Fin.tail u) w) =ᶠ[𝓝 x]
        fun y : E ↦ iteratedFDeriv ℝ k (fun z : E ↦ G z w) y (Fin.tail u) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy (Fin.tail u) w
    have hf_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (u 0))
      ((h1.congr_of_eventuallyEq hev_eq.symm).unique h2)
    simpa [ev1, ev2] using hf_eq

private lemma prod_completelyMonotone_iteratedFDeriv_nonneg {n : ℕ} (k : ℕ) :
    ∀ (s : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
      (∀ i ∈ s, ContDiffOn ℝ ∞ (g i) (Ioi 0)) →
      (∀ i ∈ s, ∀ m : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (g i) t) →
      ∀ x ∈ (piPosCone n : Set (Fin n → ℝ)), ∀ v : Fin k → (Fin n → ℝ),
        (∀ r : Fin k, v r ∈ (piPosCone n : Set (Fin n → ℝ))) →
        0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦ ∏ i ∈ s, g i (y i)) x v := by
  induction k with
  | zero =>
    intro s g _ hsign x hx v _
    simp only [pow_zero, one_mul, iteratedFDeriv_zero_apply]
    refine Finset.prod_nonneg fun i hi ↦ ?_
    simpa [iteratedDeriv_zero] using hsign i hi 0 (x i) (hx i)
  | succ k ih =>
    intro s g hcd hsign x hx v hv
    have hopen : IsOpen (piPosCone n : Set (Fin n → ℝ)) := isOpen_piPosSet n
    have hcoord_cd : ∀ i ∈ s, ContDiffOn ℝ ∞ (fun y : Fin n → ℝ ↦ g i (y i))
        (piPosCone n : Set (Fin n → ℝ)) := fun i hi ↦
      (hcd i hi).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
        fun y hy ↦ hy i
    have hprod_cd : ContDiffOn ℝ ∞ (fun y : Fin n → ℝ ↦ ∏ i ∈ s, g i (y i))
        (piPosCone n : Set (Fin n → ℝ)) :=
      contDiffOn_finset_prod s hcoord_cd
    let w : Fin n → ℝ := v (Fin.last k)
    have hderiv_sum : ∀ y ∈ (piPosCone n : Set (Fin n → ℝ)),
        fderiv ℝ (fun z : Fin n → ℝ ↦ ∏ i ∈ s, g i (z i)) y w =
          -∑ i ∈ s, w i *
            (∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) := by
      intro y hy
      have hhas : ∀ i ∈ s, HasFDerivAt (fun z : Fin n → ℝ ↦ g i (z i))
          (deriv (g i) (y i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) y := by
        intro i hi
        have hgi : DifferentiableAt ℝ (g i) (y i) :=
          ((hcd i hi).differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds (hy i))
        have hc := hgi.hasDerivAt.hasFDerivAt.comp y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
        exact hc.congr_fderiv (by ext z; simp [mul_comm])
      rw [(hasFDerivAt_finset_prod s hhas).fderiv, sum_apply]
      have hterm : ∀ i ∈ s,
          (∏ j ∈ s.erase i, g j (y j)) *
              (deriv (g i) (y i) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) w =
            -(w i * ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) := by
        intro i hi
        simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
        have herase : ∏ j ∈ s.erase i, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j) =
            ∏ j ∈ s.erase i, g j (y j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [herase]; ring
      simp_rw [smul_apply, smul_eq_mul] at hterm ⊢
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hcd_upd : ∀ i ∈ s, ContDiffOn ℝ ∞
        (fun z : Fin n → ℝ ↦ ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (z j))
        (piPosCone n : Set (Fin n → ℝ)) := by
      intro i hi
      refine contDiffOn_finset_prod s fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        have hdi : ContDiffOn ℝ ∞ (fun t : ℝ ↦ -deriv (g j) t) (Ioi 0) :=
          ((hcd j hj).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).neg
        exact hdi.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffOn
          fun y hy ↦ hy j
      · simp only [Function.update_of_ne hji]
        exact hcoord_cd j hj
    have hsum_fn :
        (fun y : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin n → ℝ ↦ ∏ i ∈ s, g i (z i)) y w) =ᶠ[𝓝 x]
          fun y : Fin n → ℝ ↦ -∑ i ∈ s, w i *
            (∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hderiv_sum y hy
    rw [iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_clm_apply hopen (hprod_cd.fderiv_of_isOpen hopen (m := ∞) (by simp)) k hx,
      eventuallyEq_iteratedFDeriv k hsum_fn]
    have hcd_all : ∀ i ∈ s, ContDiffAt ℝ k
        (fun y : Fin n → ℝ ↦ w i *
          ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) x := by
      intro i hi
      have hcd_i : ContDiffAt ℝ k
          (fun y : Fin n → ℝ ↦
            ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) x :=
        ((hcd_upd i hi).contDiffAt (hopen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (contDiffAt_const (c := w i)).mul hcd_i
    have hneg_fn :
        (fun y : Fin n → ℝ ↦ -∑ i ∈ s, w i *
          ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) =
        -(∑ i ∈ s, fun y : Fin n → ℝ ↦ w i *
          ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) := by
      ext y; simp
    rw [hneg_fn, iteratedFDeriv_neg_apply, iteratedFDeriv_sum_apply hcd_all,
      neg_apply, sum_apply]
    have hneg_mul : (-1 : ℝ) ^ (k + 1) *
        -∑ i ∈ s,
          (iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ w i *
              ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) x)
            (Fin.init v) =
        ∑ i ∈ s, w i * ((-1 : ℝ) ^ k *
          iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j))
            x (Fin.init v)) := by
      rw [pow_succ, mul_neg_one, neg_mul, mul_neg, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hcd_i : ContDiffAt ℝ k
          (fun y : Fin n → ℝ ↦
            ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) x :=
        ((hcd_upd i hi).contDiffAt (hopen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsmul_fn :
          (fun y : Fin n → ℝ ↦ w i *
            ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) =
          (w i) • (fun y : Fin n → ℝ ↦
            ∏ j ∈ s, Function.update g i (fun t : ℝ ↦ -deriv (g i) t) j (y j)) := rfl
      rw [hsmul_fn, iteratedFDeriv_const_smul_apply hcd_i, smul_apply, smul_eq_mul]
      ring
    rw [hneg_mul]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (le_of_lt (hv (Fin.last k) i)) ?_
    refine ih s (Function.update g i (fun t : ℝ ↦ -deriv (g i) t)) ?_ ?_ x hx (Fin.init v)
      (fun r ↦ hv r.castSucc)
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]
        exact ((hcd j hj).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).neg
      · simp only [Function.update_of_ne hji]; exact hcd j hj
    · intro j hj m t ht
      by_cases hji : j = i
      · subst hji
        have h1 := hsign j hj (m + 1) t ht
        rw [pow_succ, iteratedDeriv_succ] at h1
        have hneg_fn' : (fun s : ℝ ↦ -deriv (g j) s) = -(deriv (g j)) := rfl
        have hcomm : iteratedDeriv m (deriv (g j)) = deriv (iteratedDeriv m (g j)) := by
          clear h1
          induction m with
          | zero => simp [iteratedDeriv_zero]
          | succ m ihm => rw [iteratedDeriv_succ, ihm, ← iteratedDeriv_succ]
        have heq_d : iteratedDeriv m (Function.update g j (fun s ↦ -deriv (g j) s) j) t =
            -deriv (iteratedDeriv m (g j)) t := by
          rw [Function.update_self, hneg_fn', iteratedDeriv_neg, hcomm]
        rw [heq_d]; linarith
      · simp only [Function.update_of_ne hji]; exact hsign j hj m t ht

/-- **Section 4 power-product example**: for `α i ≥ 0`, `x ↦ ∏ i, (x i) ^ (-α i)` is
completely monotone on `piPosCone n = (0, ∞)ⁿ`. -/
theorem prod_rpow_neg_isCompletelyMonotoneOnCone {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i : Fin n, 0 ≤ α i) :
    IsCompletelyMonotoneOnCone (piPosCone n)
      (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (-α i)) := by
  have hcd : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ (-α i)) (Ioi 0) := fun i t ht ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (mem_Ioi.mp ht))).contDiffWithinAt
  have hsign : ∀ i : Fin n, ∀ m : ℕ, ∀ t : ℝ, 0 < t →
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (fun s : ℝ ↦ s ^ (-α i)) t := by
    intro i m t ht
    obtain ⟨c, hc, hform⟩ := iteratedDeriv_rpow_neg_sign (hα i) m
    rw [hform t ht, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
    exact mul_nonneg hc (Real.rpow_nonneg ht.le _)
  refine ⟨fun x hx ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (hx i)) _,
    contDiffOn_finset_prod Finset.univ fun i _ ↦ (hcd i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
      (fun (x : Fin n → ℝ) (hx : x ∈ (piPosCone n : Set (Fin n → ℝ))) ↦ hx i),
    fun k _ x hx v hv ↦ ?_⟩
  exact prod_completelyMonotone_iteratedFDeriv_nonneg k Finset.univ (fun i t ↦ t ^ (-α i))
    (fun i _ ↦ hcd i) (fun i _ ↦ hsign i) x hx v hv

end Definition1

/-! ### 2. Bernstein–Hausdorff–Widder–Choquet Theorem and Laplace Transforms (Theorem 6) -/

section Theorem6BHWC

/-- **Theorem 6 (1D Bernstein–Hausdorff–Widder–Choquet theorem)**: a
function `Φ : ℝ → ℝ` is completely monotone on `[0, ∞)` if and only if it is the Laplace transform
of a unique finite positive Borel measure `μ` on `ℝ≥0`. -/
theorem hausdorff_bernstein_widder_1d (Φ : ℝ → ℝ) :
    IsCompletelyMonotoneOnClosureCone posConeReal Φ ↔
      ∃! μ : MeasureTheory.Measure NNReal, TauCeti.RepresentsLaplace μ Φ :=
  isCompletelyMonotoneOnClosureCone_posConeReal_iff.symm.trans
    (TauCeti.hausdorff_bernstein_widder_existsUnique Φ)

/-- **Erratum counterexample to Theorem 6 (`arXiv:2501.13695`, p. 11)**: Theorem 6 asserts that
every continuous completely monotone `Φ : closure C → ℝ₊` is represented by a Borel *probability*
measure on `C*`. For `Φ(x) = 2 * Real.exp (-x)` on `[0, ∞)`, `Φ` is completely monotone on
`closure posConeReal`, yet every representing measure `μ` has total mass `μ Set.univ = 2 ≠ 1`. -/
theorem not_probability_measure_of_completelyMonotone_counterexample :
    let Φ : ℝ → ℝ := fun x ↦ 2 * Real.exp (-x)
    IsCompletelyMonotoneOnClosureCone posConeReal Φ ∧
      (∃ μ : MeasureTheory.Measure NNReal, TauCeti.RepresentsLaplace μ Φ) ∧
      ∀ μ : MeasureTheory.Measure NNReal, TauCeti.RepresentsLaplace μ Φ →
        μ Set.univ = 2 ∧ ¬ MeasureTheory.IsProbabilityMeasure μ := by
  let Φ : ℝ → ℝ := fun x ↦ 2 * Real.exp (-x)
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi Φ := by
    have h1 := (TauCeti.isCompletelyMonotone_exp_neg_mul (x := 1) zero_le_one).smul
      (c := 2) (by norm_num)
    exact (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone h1).congr
      fun t _ ↦ by simp [Φ]
  refine ⟨isCompletelyMonotoneOnClosureCone_posConeReal_iff.mp hcm,
    (TauCeti.hausdorff_bernstein_widder Φ).mp hcm, fun μ hμ ↦ ?_⟩
  have hfin := hμ.isFiniteMeasure
  have hmass : μ.real Set.univ = 2 := by simpa [Φ] using hμ.apply_zero.symm
  have huniv : μ Set.univ = 2 := by
    rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ Set.univ),
      ← MeasureTheory.measureReal_def, hmass]; norm_num
  refine ⟨huniv, fun hprob ↦ ?_⟩
  have h1 : μ Set.univ = 1 := hprob.measure_univ
  rw [huniv] at h1; norm_num at h1

/-- Multidimensional Laplace transform `x ↦ ∫_{C*} exp (-y x) dμ(y)` over the dual cone `C*`. -/
def laplaceConeTransform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)]
    (C : ConvexCone ℝ V) (μ : MeasureTheory.Measure (V →L[ℝ] ℝ)) (x : V) : ℝ :=
  ∫ y in (dualCone C : Set (V →L[ℝ] ℝ)), Real.exp (-y x) ∂μ

theorem laplaceConeTransform_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)]
    (C : ConvexCone ℝ V) (μ : MeasureTheory.Measure (V →L[ℝ] ℝ)) (x : V) :
    laplaceConeTransform C μ x = ∫ y in (dualCone C : Set (V →L[ℝ] ℝ)), Real.exp (-y x) ∂μ := rfl

/-- **2-monotonicity of Laplace transforms on cones** (Corollary 6 proof core): whenever the
Laplace kernel `y ↦ Real.exp (-y w)` is integrable on `dualCone C` for `w ∈ {z, x+z, y+z, x+y+z}`
with `x, y, z ∈ closure C`, the second-order difference
`secondDiffOp x y (laplaceConeTransform C μ) z` is nonnegative. -/
theorem laplaceConeTransform_secondDiffOp_nonneg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)] [OpensMeasurableSpace (V →L[ℝ] ℝ)]
    (C : ConvexCone ℝ V) (μ : MeasureTheory.Measure (V →L[ℝ] ℝ))
    {x y z : V} (hx : x ∈ closure (C : Set V)) (hy : y ∈ closure (C : Set V))
    (hint_z : MeasureTheory.IntegrableOn (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u z))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ)
    (hint_xz : MeasureTheory.IntegrableOn (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u (x + z)))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ)
    (hint_yz : MeasureTheory.IntegrableOn (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u (y + z)))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ)
    (hint_xyz : MeasureTheory.IntegrableOn (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u (x + y + z)))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ) :
    0 ≤ secondDiffOp x y (laplaceConeTransform C μ) z := by
  have hint_sub1 : MeasureTheory.IntegrableOn
      (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u (x + y + z)) - Real.exp (-u (x + z)))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ := hint_xyz.sub hint_xz
  have hint_sub2 : MeasureTheory.IntegrableOn
      (fun u : V →L[ℝ] ℝ ↦
        Real.exp (-u (x + y + z)) - Real.exp (-u (x + z)) - Real.exp (-u (y + z)))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ := hint_sub1.sub hint_yz
  rw [secondDiffOp_eq]
  simp only [laplaceConeTransform]
  rw [← MeasureTheory.integral_sub hint_xyz hint_xz,
    ← MeasureTheory.integral_sub hint_sub1 hint_yz,
    ← MeasureTheory.integral_add hint_sub2 hint_z]
  refine MeasureTheory.setIntegral_nonneg (isClosed_dualCone C).measurableSet fun u hu ↦ ?_
  have hux : 0 ≤ u x := nonneg_on_closure_of_mem_dualCone hu hx
  have huy : 0 ≤ u y := nonneg_on_closure_of_mem_dualCone hu hy
  have hlin1 : -u (x + y + z) = -u z + -u x + -u y := by rw [map_add, map_add]; ring
  have hlin2 : -u (x + z) = -u z + -u x := by rw [map_add]; ring
  have hlin3 : -u (y + z) = -u z + -u y := by rw [map_add]; ring
  have hfactor : Real.exp (-u (x + y + z)) - Real.exp (-u (x + z)) -
      Real.exp (-u (y + z)) + Real.exp (-u z) =
      Real.exp (-u z) * (1 - Real.exp (-u x)) * (1 - Real.exp (-u y)) := by
    rw [hlin1, hlin2, hlin3, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [hfactor]
  have h1x : 0 ≤ 1 - Real.exp (-u x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1y : 0 ≤ 1 - Real.exp (-u y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) h1x) h1y

private lemma contDiffOn_of_iteratedFDeriv_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (hf0 : ContinuousOn f U)
    (hdiff : ∀ (m : ℕ) (x : E), x ∈ U →
      HasFDerivAt (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ (m + 1) f x).curryLeft x) :
    ContDiffOn ℝ ∞ f U := by
  let p : E → FormalMultilinearSeries ℝ E F := fun x m ↦ iteratedFDeriv ℝ m f x
  have htaylor : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f p U := by
    rw [hasFTaylorSeriesUpToOn_top_iff le_rfl]
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, hasFTaylorSeriesUpToOn_zero_iff]
      exact ⟨hf0, fun x _ ↦ by simp [p]⟩
    | succ n ih_n =>
      rw [Nat.cast_add_one, hasFTaylorSeriesUpToOn_succ_iff_left]
      exact ⟨ih_n, fun x hx ↦ (hdiff n x hx).hasFDerivWithinAt,
        fun x hx ↦ (hdiff (n + 1) x hx).continuousAt.continuousWithinAt⟩
  exact htaylor.contDiffOn

/-- **Sufficiency half of Theorem 6**: for any open convex cone `C` in a
finite-dimensional real normed space `V` and any finite Borel measure `μ` on `V →L[ℝ] ℝ`, the
Laplace transform `laplaceConeTransform C μ` is completely monotone on `closure C`. -/
theorem laplaceConeTransform_isCompletelyMonotoneOnClosureCone {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [OpensMeasurableSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC : IsOpen (C : Set V))
    (μ : MeasureTheory.Measure (V →L[ℝ] ℝ)) [MeasureTheory.IsFiniteMeasure μ] :
    IsCompletelyMonotoneOnClosureCone C (laplaceConeTransform C μ) := by
  let ν : MeasureTheory.Measure (V →L[ℝ] ℝ) :=
    μ.restrict (dualCone C : Set (V →L[ℝ] ℝ))
  have hν_fin : MeasureTheory.IsFiniteMeasure ν :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (MeasureTheory.measure_ne_top μ _)
  have hcont : ContinuousOn (laplaceConeTransform C μ) (closure (C : Set V)) := by
    refine MeasureTheory.continuousOn_of_dominated (μ := ν)
      (F := fun (x : V) (u : V →L[ℝ] ℝ) ↦ Real.exp (-u x))
      (bound := fun _ ↦ (1 : ℝ)) (s := closure (C : Set V))
      (fun x _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun x hx ↦ ?_)
      (MeasureTheory.integrable_const (1 : ℝ))
      (Eventually.of_forall fun u ↦
        (by fun_prop : Continuous fun x : V ↦ Real.exp (-u x)).continuousOn)
    filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg_on_closure_of_mem_dualCone hu hx))
  have hcoercive : ∀ x₀ ∈ (C : Set V), ∃ r > 0, Metric.ball x₀ r ⊆ (C : Set V) ∧
      ∀ y ∈ Metric.ball x₀ r, ∀ u ∈ dualCone C, r * ‖u‖ ≤ 2 * u y := by
    intro x₀ hx₀
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hC x₀ hx₀
    refine ⟨R / 4, by positivity, fun y hy ↦ hR_sub (Metric.mem_ball.mpr (by
      linarith [Metric.mem_ball.mp hy])), fun y hy u hu ↦ ?_⟩
    have hx₀_nonneg : 0 ≤ u x₀ := hu x₀ hx₀
    have hnorm_le : ‖u‖ ≤ u x₀ / (R / 4) := by
      refine ContinuousLinearMap.opNorm_le_bound u
        (div_nonneg hx₀_nonneg (by positivity)) fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let t : ℝ := (R / 4) / ‖w‖
        have ht_pos : 0 < t := by positivity
        have hball1 : x₀ - t • w ∈ Metric.ball x₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht_pos]
          dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne']; linarith
        have hball2 : x₀ + t • w ∈ Metric.ball x₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht_pos]
          dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne']; linarith
        have h1 : 0 ≤ u (x₀ - t • w) := hu _ (hR_sub hball1)
        have h2 : 0 ≤ u (x₀ + t • w) := hu _ (hR_sub hball2)
        rw [map_sub, map_smul, smul_eq_mul] at h1
        rw [map_add, map_smul, smul_eq_mul] at h2
        have habs : |u w| ≤ u x₀ / t := by
          rw [abs_le]
          constructor
          · rw [← neg_div, div_le_iff₀ ht_pos]; nlinarith
          · rw [le_div_iff₀ ht_pos]; nlinarith
        have heq : u x₀ / t = u x₀ / (R / 4) * ‖w‖ := by
          dsimp [t]; field_simp [hw_pos.ne', hR_pos.ne']
        rwa [heq] at habs
    have hball_y : x₀ + (2 : ℝ) • (y - x₀) ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos zero_lt_two]
      have hy_dist : ‖y - x₀‖ < R / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
      linarith
    have hy_ineq : 0 ≤ u (x₀ + (2 : ℝ) • (y - x₀)) := hu _ (hR_sub hball_y)
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hy_ineq
    have hr_mul : (R / 4) * ‖u‖ ≤ u x₀ := (le_div_iff₀' (by positivity)).mp hnorm_le
    linarith
  let K : (k : ℕ) → (V →L[ℝ] ℝ) → V → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ :=
    fun k u x ↦
      Real.exp (-u x) •
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
          (fun _ : Fin k ↦ -u)
  have hK_apply : ∀ (k : ℕ) (u : V →L[ℝ] ℝ) (x : V) (v : Fin k → V),
      K k u x v = Real.exp (-u x) * ∏ i : Fin k, (-u (v i)) := fun k u x v ↦ by
    simp [K, ContinuousMultilinearMap.mkPiRing_apply]
  have hK_norm : ∀ (k : ℕ) (u : V →L[ℝ] ℝ) (x : V),
      ‖K k u x‖ ≤ Real.exp (-u x) * ‖u‖ ^ k := by
    intro k u x
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [hK_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    calc Real.exp (-u x) * ∏ i : Fin k, |-u (v i)|
        = Real.exp (-u x) * ∏ i : Fin k, ‖u (v i)‖ := by
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp
      _ ≤ Real.exp (-u x) * ∏ i : Fin k, (‖u‖ * ‖v i‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ u.le_opNorm (v i))
            (Real.exp_nonneg _)
      _ = Real.exp (-u x) * ‖u‖ ^ k * ∏ i : Fin k, ‖v i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  let DK : (k : ℕ) → (V →L[ℝ] ℝ) → V →
      V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ :=
    fun k u x ↦ (K (k + 1) u x).curryLeft
  have hDK_norm : ∀ (k : ℕ) (u : V →L[ℝ] ℝ) (x : V),
      ‖DK k u x‖ ≤ Real.exp (-u x) * ‖u‖ ^ (k + 1) := by
    intro k u x
    refine ContinuousLinearMap.opNorm_le_bound (DK k u x)
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _)) fun w ↦ ?_
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _))
      fun v ↦ ?_
    let wv : Fin (k + 1) → V := Fin.cons w v
    change ‖K (k + 1) u x wv‖ ≤ Real.exp (-u x) * ‖u‖ ^ (k + 1) * ‖w‖ * ∏ i, ‖v i‖
    have hprod_cons : ∏ i : Fin (k + 1), ‖wv i‖ = ‖w‖ * ∏ i : Fin k, ‖v i‖ := by
      rw [Fin.prod_univ_succ]; simp [wv]
    calc ‖K (k + 1) u x wv‖
        ≤ ‖K (k + 1) u x‖ * ∏ i : Fin (k + 1), ‖wv i‖ := (K (k + 1) u x).le_opNorm wv
      _ ≤ (Real.exp (-u x) * ‖u‖ ^ (k + 1)) * (‖w‖ * ∏ i : Fin k, ‖v i‖) := by
          rw [hprod_cons]
          exact mul_le_mul_of_nonneg_right (hK_norm (k + 1) u x)
            (mul_nonneg (norm_nonneg w) (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i)))
      _ = Real.exp (-u x) * ‖u‖ ^ (k + 1) * ‖w‖ * ∏ i, ‖v i‖ := by ring
  have hK_hasFDeriv : ∀ (k : ℕ) (u : V →L[ℝ] ℝ) (x : V),
      HasFDerivAt (fun y : V ↦ K k u y) (DK k u x) x := by
    intro k u x
    let M0 : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ :=
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
        (fun _ : Fin k ↦ -u)
    have hexp_der : HasFDerivAt (fun y : V ↦ Real.exp (-u y)) (Real.exp (-u x) • (-u)) x := by
      have h1 : HasFDerivAt (fun y : V ↦ -u y) (-u) x := u.hasFDerivAt.neg
      have hcomp := (Real.hasDerivAt_exp (-u x)).hasFDerivAt.comp x h1
      have hfeq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-u x))).comp (-u) =
          Real.exp (-u x) • (-u) := by ext w; simp [mul_comm]
      rwa [hfeq] at hcomp
    have hsmul_der := hexp_der.smul_const M0
    convert hsmul_der using 1
    ext w v
    simp only [DK, ContinuousMultilinearMap.curryLeft_apply, hK_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
      smul_eq_mul, M0, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hbound_exists : ∀ (k : ℕ) (x₀ : V) (hx₀ : x₀ ∈ (C : Set V)),
      ∃ r > 0, Metric.ball x₀ r ⊆ (C : Set V) ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ y ∈ Metric.ball x₀ r, ∀ u ∈ dualCone C,
          ‖K k u y‖ ≤ B ∧ ‖DK k u y‖ ≤ B := by
    intro k x₀ hx₀
    obtain ⟨r, hr_pos, hr_sub, hcoerc⟩ := hcoercive x₀ hx₀
    let a : ℝ := r / 2
    have ha_pos : 0 < a := by positivity
    let B : ℝ := max ((k.factorial : ℝ) / a ^ k) (((k + 1).factorial : ℝ) / a ^ (k + 1))
    refine ⟨r, hr_pos, hr_sub, B, le_max_of_le_left (by positivity), fun y hy u hu ↦ ?_⟩
    have hau : a * ‖u‖ ≤ u y := by
      have h1 := hcoerc y hy u hu; dsimp [a]; linarith
    have hexp_le : Real.exp (-u y) ≤ Real.exp (-(a * ‖u‖)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hterm_le : ∀ m : ℕ, Real.exp (-u y) * ‖u‖ ^ m ≤ (m.factorial : ℝ) / a ^ m := by
      intro m
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha_pos.le (norm_nonneg u)) (m + 1)
      have hmem := Finset.single_le_sum (f := fun j : ℕ ↦ (a * ‖u‖) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hpow_le : (a * ‖u‖) ^ m ≤ (m.factorial : ℝ) * Real.exp (a * ‖u‖) := by
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (hmem.trans hsum)
        linarith [mul_comm (Real.exp (a * ‖u‖)) (m.factorial : ℝ)]
      rw [mul_pow] at hpow_le
      have hexp_prod : Real.exp (-(a * ‖u‖)) * Real.exp (a * ‖u‖) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-u y) * ‖u‖ ^ m
          ≤ Real.exp (-(a * ‖u‖)) * ‖u‖ ^ m :=
            mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (norm_nonneg u) m)
        _ = (Real.exp (-(a * ‖u‖)) * (a ^ m * ‖u‖ ^ m)) / a ^ m := by field_simp [ha_pos.ne']
        _ ≤ (Real.exp (-(a * ‖u‖)) * ((m.factorial : ℝ) * Real.exp (a * ‖u‖))) / a ^ m := by gcongr
        _ = (m.factorial : ℝ) / a ^ m := by
            have h1 : Real.exp (-(a * ‖u‖)) * ((m.factorial : ℝ) * Real.exp (a * ‖u‖)) =
                (m.factorial : ℝ) * (Real.exp (-(a * ‖u‖)) * Real.exp (a * ‖u‖)) := by ring
            rw [h1, hexp_prod, mul_one]
    exact ⟨(hK_norm k u y).trans ((hterm_le k).trans (le_max_left _ _)),
      (hDK_norm k u y).trans ((hterm_le (k + 1)).trans (le_max_right _ _))⟩
  have hK_cont : ∀ (k : ℕ) (x : V), Continuous (fun u : V →L[ℝ] ℝ ↦ K k u x) := by
    intro k x
    dsimp only [K]
    refine ((Real.continuous_exp.comp
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.neg)).smul ?_)
    have hcomp_cont : Continuous (fun u : V →L[ℝ] ℝ ↦ (fun _ : Fin k ↦ -u)) :=
      continuous_pi fun _ ↦ continuous_neg
    exact ((ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMapLRight
      ).cont.comp hcomp_cont
  have hDK_cont : ∀ (k : ℕ) (x : V), Continuous (fun u : V →L[ℝ] ℝ ↦ DK k u x) := by
    intro k x
    have heq : (fun u : V →L[ℝ] ℝ ↦ DK k u x) =
        fun u : V →L[ℝ] ℝ ↦
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V) ℝ (K (k + 1) u x) := by
      ext u w v
      simp [DK, ContinuousMultilinearMap.curryLeft_apply, continuousMultilinearCurryLeftEquiv_apply]
    rw [heq]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V) ℝ).continuous.comp
      (hK_cont (k + 1) x)
  have hK_int : ∀ (k : ℕ) (x : V), x ∈ (C : Set V) →
      MeasureTheory.Integrable (fun u : V →L[ℝ] ℝ ↦ K k u x) ν := by
    intro k x hx
    obtain ⟨r, hr_pos, _, B, _, hB⟩ := hbound_exists k x hx
    refine (MeasureTheory.integrable_const B).mono' (hK_cont k x).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
    exact (hB x (Metric.mem_ball_self hr_pos) u hu).1
  have hDK_integral : ∀ (k : ℕ) (x : V), x ∈ (C : Set V) →
      (∫ u : V →L[ℝ] ℝ, DK k u x ∂ν) = (∫ u : V →L[ℝ] ℝ, K (k + 1) u x ∂ν).curryLeft := by
    intro k x hx
    have hDK_int : MeasureTheory.Integrable (fun u : V →L[ℝ] ℝ ↦ DK k u x) ν := by
      obtain ⟨r', hr'_pos, _, B', _, hB'⟩ := hbound_exists k x hx
      refine (MeasureTheory.integrable_const B').mono' (hDK_cont k x).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
      exact (hB' x (Metric.mem_ball_self hr'_pos) u hu).2
    ext w z
    have hDK_w_int : MeasureTheory.Integrable (fun u : V →L[ℝ] ℝ ↦ DK k u x w) ν :=
      (ContinuousLinearMap.apply ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ) w).integrable_comp hDK_int
    rw [ContinuousLinearMap.integral_apply hDK_int,
      ContinuousMultilinearMap.integral_apply hDK_w_int,
      ContinuousMultilinearMap.curryLeft_apply,
      ContinuousMultilinearMap.integral_apply (hK_int (k + 1) x hx)]
    rfl
  have hiter_eq : ∀ (k : ℕ) (x : V), x ∈ (C : Set V) →
      HasFDerivAt (iteratedFDeriv ℝ k (laplaceConeTransform C μ))
        (∫ u : V →L[ℝ] ℝ, DK k u x ∂ν) x ∧
      iteratedFDeriv ℝ k (laplaceConeTransform C μ) x = ∫ u : V →L[ℝ] ℝ, K k u x ∂ν := by
    intro k
    induction k with
    | zero =>
      intro x hx
      obtain ⟨r, hr_pos, _, B, _, hB⟩ := hbound_exists 0 x hx
      have hder0 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν)
        (F := fun (y : V) (u : V →L[ℝ] ℝ) ↦ K 0 u y)
        (F' := fun (y : V) (u : V →L[ℝ] ℝ) ↦ DK 0 u y)
        (x₀ := x) (s := Metric.ball x r) (Metric.ball_mem_nhds x hr_pos)
        (Eventually.of_forall fun y ↦ (hK_cont 0 y).aestronglyMeasurable)
        (hK_int 0 x hx)
        (hDK_cont 0 x).aestronglyMeasurable
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet]
            with u hu y hy
          exact (hB y hy u hu).2)
        (MeasureTheory.integrable_const B)
        (Eventually.of_forall fun u y _ ↦ hK_hasFDeriv 0 u y)
      let e0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ V) ℝ :=
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) (1 : ℝ)).compContinuousLinearMap Fin.elim0
      have hM0 : ∀ u : V →L[ℝ] ℝ,
          (ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) (1 : ℝ)).compContinuousLinearMap
            (fun _ : Fin 0 ↦ -u) = e0 := by
        intro u; dsimp [e0]; congr 1; ext i; exact Fin.elim0 i
      have h0_eq : (fun y : V ↦ ∫ u : V →L[ℝ] ℝ, K 0 u y ∂ν) =
          iteratedFDeriv ℝ 0 (laplaceConeTransform C μ) := by
        ext y v
        have hK0 : (fun u : V →L[ℝ] ℝ ↦ K 0 u y) =
            fun u : V →L[ℝ] ℝ ↦ Real.exp (-u y) • e0 := by
          ext u; simp [K, hM0 u]
        rw [hK0, integral_smul_const]
        simp [e0, ContinuousMultilinearMap.mkPiRing_apply, iteratedFDeriv_zero_apply,
          laplaceConeTransform, ν]
      rw [h0_eq] at hder0
      exact ⟨hder0, congrFun h0_eq.symm x⟩
    | succ k ih =>
      intro x hx
      obtain ⟨r, hr_pos, _, B, _, hB⟩ := hbound_exists (k + 1) x hx
      have h_ev_eq : iteratedFDeriv ℝ (k + 1) (laplaceConeTransform C μ) =ᶠ[𝓝 x]
          fun y : V ↦ ∫ u : V →L[ℝ] ℝ, K (k + 1) u y ∂ν := by
        filter_upwards [hC.mem_nhds hx] with y hy
        ext v
        rw [iteratedFDeriv_succ_apply_left, (ih y hy).1.fderiv, hDK_integral k y hy,
          ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      have hder_succ := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν)
        (F := fun (y : V) (u : V →L[ℝ] ℝ) ↦ K (k + 1) u y)
        (F' := fun (y : V) (u : V →L[ℝ] ℝ) ↦ DK (k + 1) u y)
        (x₀ := x) (s := Metric.ball x r) (Metric.ball_mem_nhds x hr_pos)
        (Eventually.of_forall fun y ↦ (hK_cont (k + 1) y).aestronglyMeasurable)
        (hK_int (k + 1) x hx)
        (hDK_cont (k + 1) x).aestronglyMeasurable
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet]
            with u hu y hy
          exact (hB y hy u hu).2)
        (MeasureTheory.integrable_const B)
        (Eventually.of_forall fun u y _ ↦ hK_hasFDeriv (k + 1) u y)
      refine ⟨hder_succ.congr_of_eventuallyEq h_ev_eq, h_ev_eq.self_of_nhds⟩
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (laplaceConeTransform C μ) (C : Set V) :=
    contDiffOn_of_iteratedFDeriv_hasFDerivAt (hcont.mono subset_closure) fun m x hx ↦ by
      have hcur : (∫ u : V →L[ℝ] ℝ, DK m u x ∂ν) =
          (iteratedFDeriv ℝ (m + 1) (laplaceConeTransform C μ) x).curryLeft := by
        rw [hDK_integral m x hx]
        exact congrArg ContinuousMultilinearMap.curryLeft (hiter_eq (m + 1) x hx).2.symm
      exact hcur ▸ (hiter_eq m x hx).1
  refine ⟨hcont, fun x _ ↦
    MeasureTheory.setIntegral_nonneg (isClosed_dualCone C).measurableSet fun u _ ↦
      Real.exp_nonneg _,
    hsmooth, fun k _ x hx v hv ↦ ?_⟩
  rw [(hiter_eq k x hx).2, ContinuousMultilinearMap.integral_apply (hK_int k x hx),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
  rw [hK_apply, mul_left_comm]
  have hneg : (-1 : ℝ) ^ k * ∏ i : Fin k, (-u (v i)) = ∏ i : Fin k, u (v i) := by
    have h1 : (-1 : ℝ) ^ k = ∏ _ : Fin k, (-1 : ℝ) := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hneg]
  exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ ↦ hu (v i) (hv i))

end Theorem6BHWC

/-! ### 3. Corollary 6 and Concrete Examples (Examples 1 and 2) -/

section Corollary6AndExamples

/-- **Corollary 6 (1D second-difference nonnegativity)**: every
function `Φ` completely monotone on `closure posConeReal = [0, ∞)` has nonnegative second-order
forward differences `0 ≤ secondDiffOp x y Φ z` for all `x, y, z ≥ 0`. -/
theorem isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg_1d {Φ : ℝ → ℝ}
    (hΦ : IsCompletelyMonotoneOnClosureCone posConeReal Φ)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ secondDiffOp x y Φ z := by
  have hcl : closure (posConeReal : Set ℝ) = Ici (0 : ℝ) := closure_Ioi (a := (0 : ℝ))
  have hcont : ContinuousOn Φ (Ici 0) := by simpa only [hcl] using hΦ.1
  refine (convexOn_Ici_zero_iff_secondDiffOp_nonneg hcont).mp ?_ hx hy hz
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont
    (by rw [interior_Ici]; exact hΦ.2.2.1.differentiableOn (by simp))
    (by rw [interior_Ici]; exact (hΦ.2.2.1.deriv_of_isOpen isOpen_Ioi (m := ∞)
      (by simp)).differentiableOn (by simp)) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have h2 := hΦ.2.2.2 2 (by norm_num) t ht (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h2
  simpa [iteratedDeriv_eq_iterate] using h2

/-- **Corollary 6 (1D translation–subtraction principle)**: if `Φ`
is completely monotone on `closure posConeReal = [0, ∞)` and `0 ≤ x₀`, then
`x ↦ Φ (x + x₀) - Φ x₀` is strongly superadditive on `nonnegConeReal`. -/
theorem shifted_sub_zero_isStronglySuperadditiveOn_1d {Φ : ℝ → ℝ}
    (hΦ : IsCompletelyMonotoneOnClosureCone posConeReal Φ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    IsStronglySuperadditiveOn nonnegConeReal (fun x : ℝ ↦ Φ (x + x₀) - Φ x₀) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (show (0 : ℝ) ∈ nonnegConeReal by simp)]
  refine ⟨by simp, fun x y z hx hy hz ↦ ?_⟩
  have h2 := isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg_1d hΦ hx hy (add_nonneg hz hx₀)
  rw [secondDiffOp_eq, ← add_assoc x z x₀, ← add_assoc y z x₀, ← add_assoc (x + y) z x₀] at h2
  linarith

/-- **Corollary 6 (multidimensional Laplace transform case)**: for
`x₀ ∈ closure (C : Set V)`, `x ↦ laplaceConeTransform C μ (x + x₀) - laplaceConeTransform C μ x₀`
is strongly superadditive on `closureCone C`. -/
theorem laplaceConeTransform_shifted_isStronglySuperadditiveOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [OpensMeasurableSpace (V →L[ℝ] ℝ)]
    (C : ConvexCone ℝ V) (μ : MeasureTheory.Measure (V →L[ℝ] ℝ))
    [MeasureTheory.IsFiniteMeasure μ] {x₀ : V} (hx₀ : x₀ ∈ closure (C : Set V)) :
    IsStronglySuperadditiveOn (closureCone C)
      (fun x : V ↦ laplaceConeTransform C μ (x + x₀) - laplaceConeTransform C μ x₀) := by
  have hne : (C : Set V).Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀⟩
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_closureCone hne)]
  have hint_w : ∀ w ∈ closure (C : Set V),
      MeasureTheory.IntegrableOn (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u w))
        (dualCone C : Set (V →L[ℝ] ℝ)) μ := fun w hw ↦
    (MeasureTheory.integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg_on_closure_of_mem_dualCone hu hw)))
  refine ⟨by simp, fun x y z hx hy hz ↦ ?_⟩
  have hzx₀ : z + x₀ ∈ closure (C : Set V) := (closureCone C).add_mem hz hx₀
  have h2 := laplaceConeTransform_secondDiffOp_nonneg C μ hx hy
    (hint_w _ hzx₀) (hint_w _ ((closureCone C).add_mem hx hzx₀))
    (hint_w _ ((closureCone C).add_mem hy hzx₀))
    (hint_w _ ((closureCone C).add_mem ((closureCone C).add_mem hx hy) hzx₀))
  rw [secondDiffOp_eq, ← add_assoc x z x₀, ← add_assoc y z x₀, ← add_assoc (x + y) z x₀] at h2
  linarith

/-- **Corollary 6 (general open-cone 2-monotonicity)**: for any open
convex cone `C` in a real normed space `V`, every completely monotone function `Φ` on `C`
satisfies `0 ≤ secondDiffOp x y Φ z` for all `x, y, z ∈ C`. -/
theorem isCompletelyMonotoneOnCone_secondDiffOp_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) {Φ : V → ℝ}
    (hΦ : IsCompletelyMonotoneOnCone C Φ)
    {x y z : V} (hx : x ∈ (C : Set V)) (hy : y ∈ (C : Set V)) (hz : z ∈ (C : Set V)) :
    0 ≤ secondDiffOp x y Φ z := by
  have hbase_mem : ∀ s ∈ Icc (0 : ℝ) 1, z + s • x ∈ (C : Set V) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa using hz
    · exact C.add_mem hz (C.smul_mem hs_pos hx)
  have hshift_mem : ∀ s ∈ Icc (0 : ℝ) 1, z + s • x + y ∈ (C : Set V) := fun s hs ↦
    C.add_mem (hbase_mem s hs) hy
  let g : ℝ → ℝ := fun s ↦ Φ (z + s • x + y) - Φ (z + s • x)
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ Φ (z + s • x + y) x - fderiv ℝ Φ (z + s • x) x) s := fun s hs ↦ by
    have hd1 : DifferentiableAt ℝ Φ (z + s • x + y) :=
      (hΦ.2.1.differentiableOn (by simp)).differentiableAt (hC_open.mem_nhds (hshift_mem s hs))
    have hd2 : DifferentiableAt ℝ Φ (z + s • x) :=
      (hΦ.2.1.differentiableOn (by simp)).differentiableAt (hC_open.mem_nhds (hbase_mem s hs))
    have hl2 : HasDerivAt (fun r : ℝ ↦ z + r • x) x s := by
      simpa using ((hasDerivAt_id s).smul_const x).const_add z
    have hl1 : HasDerivAt (fun r : ℝ ↦ z + r • x + y) x s := by
      simpa using hl2.add_const y
    exact (hd1.hasFDerivAt.comp_hasDerivAt s hl1).sub (hd2.hasFDerivAt.comp_hasDerivAt s hl2)
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hg_deriv s hs_icc).deriv, sub_nonneg]
    have hw_mem : ∀ t ∈ Icc (0 : ℝ) 1, z + s • x + t • y ∈ (C : Set V) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hbase_mem s hs_icc
      · exact C.add_mem (hbase_mem s hs_icc) (C.smul_mem ht_pos hy)
    let h : ℝ → ℝ := fun t ↦ fderiv ℝ Φ (z + s • x + t • y) x
    have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt h (iteratedFDeriv ℝ 2 Φ (z + s • x + t • y) ![y, x]) t := fun t ht ↦ by
      have hΦ_at : ContDiffAt ℝ ∞ Φ (z + s • x + t • y) :=
        hΦ.2.1.contDiffAt (hC_open.mem_nhds (hw_mem t ht))
      have hfd_at : DifferentiableAt ℝ (fderiv ℝ Φ) (z + s • x + t • y) :=
        (hΦ_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hl : HasDerivAt (fun r : ℝ ↦ z + s • x + r • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add (z + s • x)
      have hcomp := (hfd_at.hasFDerivAt.comp_hasDerivAt t hl).clm_apply
        (hasDerivAt_const t x)
      convert hcomp using 1
      · rfl
      · rw [iteratedFDeriv_two_apply]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hh_mono : MonotoneOn h (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hh_deriv t ht_icc).deriv]
      have h2 := hΦ.2.2 2 (by norm_num) (z + s • x + t • y) (hw_mem t ht_icc) ![y, x]
        (fun i ↦ by fin_cases i <;> assumption)
      simpa using h2
    have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [h] at h01
    simpa using h01
  have h01 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [g] at h01
  simp only [zero_smul, add_zero, one_smul] at h01
  rw [secondDiffOp_eq,
    show x + y + z = z + x + y by module,
    show x + z = z + x by module,
    show y + z = z + y by module]
  linarith

/-- **Corollary 6 (general closure-cone 2-monotonicity)**: for any
open convex cone `C` in a real normed space `V`, every completely monotone function
`Φ : closure C → ℝ` satisfies `0 ≤ secondDiffOp x y Φ z` for all `x, y, z ∈ closure C`. -/
theorem isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) {Φ : V → ℝ}
    (hΦ : IsCompletelyMonotoneOnClosureCone C Φ)
    {x y z : V} (hx : x ∈ closure (C : Set V)) (hy : y ∈ closure (C : Set V))
    (hz : z ∈ closure (C : Set V)) :
    0 ≤ secondDiffOp x y Φ z := by
  obtain ⟨ux, hux_mem, hux_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨uy, huy_mem, huy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  obtain ⟨uz, huz_mem, huz_lim⟩ := mem_closure_iff_seq_limit.mp hz
  have hcl_cont : ContinuousOn Φ (closure (C : Set V)) := hΦ.1
  have hterm : Tendsto (fun n : ℕ ↦ secondDiffOp (ux n) (uy n) Φ (uz n)) atTop
      (𝓝 (secondDiffOp x y Φ z)) := by
    simp only [secondDiffOp_eq]
    refine (((hcl_cont.continuousWithinAt
      ((closureCone C).add_mem ((closureCone C).add_mem hx hy) hz)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(hux_lim.add huy_lim).add huz_lim,
          Eventually.of_forall fun n ↦
            subset_closure (C.add_mem (C.add_mem (hux_mem n) (huy_mem n)) (huz_mem n))⟩)).sub
      ((hcl_cont.continuousWithinAt ((closureCone C).add_mem hx hz)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hux_lim.add huz_lim,
          Eventually.of_forall fun n ↦
            subset_closure (C.add_mem (hux_mem n) (huz_mem n))⟩))).sub
      ((hcl_cont.continuousWithinAt ((closureCone C).add_mem hy hz)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huy_lim.add huz_lim,
          Eventually.of_forall fun n ↦
            subset_closure (C.add_mem (huy_mem n) (huz_mem n))⟩)) |>.add
      ((hcl_cont.continuousWithinAt hz).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huz_lim,
          Eventually.of_forall fun n ↦ subset_closure (huz_mem n)⟩))
  exact ge_of_tendsto hterm (Eventually.of_forall fun n ↦
    isCompletelyMonotoneOnCone_secondDiffOp_nonneg hC_open hΦ.2 (hux_mem n) (huy_mem n) (huz_mem n))

/-- **Corollary 6 (general closure-cone translation–subtraction principle)**: for any open
convex cone `C` in a real normed space `V`, any
completely monotone function `Φ` on `closure C`, and any `x₀ ∈ closure C`, the shifted function
`x ↦ Φ (x + x₀) - Φ x₀` is strongly superadditive on `closureCone C`. -/
theorem isCompletelyMonotoneOnClosureCone_shifted_isStronglySuperadditiveOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) {Φ : V → ℝ}
    (hΦ : IsCompletelyMonotoneOnClosureCone C Φ) {x₀ : V} (hx₀ : x₀ ∈ closure (C : Set V)) :
    IsStronglySuperadditiveOn (closureCone C) (fun x : V ↦ Φ (x + x₀) - Φ x₀) := by
  have hne : (C : Set V).Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀⟩
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_closureCone hne)]
  refine ⟨by simp, fun x y z hx hy hz ↦ ?_⟩
  have h2 := isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg hC_open hΦ hx hy
    ((closureCone C).add_mem hz hx₀)
  rw [secondDiffOp_eq, ← add_assoc x z x₀, ← add_assoc y z x₀, ← add_assoc (x + y) z x₀] at h2
  linarith

/-- **Example 1 (complete monotonicity for integer exponents)** (Scott–Sokal, Ex. 2.5): for
`0 < a` and `k : ℕ`, `x ↦ (1 + a * Real.exp (-x)) ^ k` is completely monotone on
`closure posConeReal = [0, ∞)`. -/
theorem one_add_mul_exp_neg_rpow_isCompletelyMonotone_nat {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IsCompletelyMonotoneOnClosureCone posConeReal
      (fun x : ℝ ↦ (1 + a * Real.exp (-x)) ^ k) := by
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ (1 + a * Real.exp (-x)) ^ k) :=
    (TauCeti.IsContinuousCompletelyMonotoneOnIoi.sum (s := Finset.range (k + 1))
      (F := fun j x ↦ ((k.choose j : ℝ) * a ^ j) * Real.exp (-((j : ℝ) * x)))
      fun j _ ↦
        (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
          ((TauCeti.isCompletelyMonotone_exp_neg_mul (x := (j : ℝ)) (Nat.cast_nonneg j)).smul
            (c := (k.choose j : ℝ) * a ^ j) (by positivity))).congr
          fun t _ ↦ by simp [Pi.smul_apply, smul_eq_mul, neg_mul]).congr
      fun x _ ↦ by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_pow, ← Real.exp_nat_mul]
        have harg : (j : ℝ) * -x = -((j : ℝ) * x) := by ring
        rw [harg]; ring
  exact isCompletelyMonotoneOnClosureCone_posConeReal_iff.mp hcm

/-- **Example 1 (strong superadditivity for `β ∈ {0} ∪ [1, ∞)`)**: for `0 < a` and `β = 0` or
`1 ≤ β`, `x ↦ (1 + a * Real.exp (-x)) ^ β - (1 + a) ^ β` is strongly superadditive on `[0, ∞)`. -/
theorem one_add_mul_exp_neg_rpow_sub_isStronglySuperadditiveOn {a β : ℝ} (ha : 0 < a)
    (hβ : β = 0 ∨ 1 ≤ β) :
    IsStronglySuperadditiveOn nonnegConeReal
      (fun x : ℝ ↦ (1 + a * Real.exp (-x)) ^ β - (1 + a) ^ β) := by
  rcases hβ with rfl | hβ1
  · rw [isStronglySuperadditiveOn_iff_zero_nonpos (show (0 : ℝ) ∈ nonnegConeReal by simp)]
    exact ⟨by simp, fun x y z _ _ _ ↦ by simp⟩
  · have hpos : ∀ x : ℝ, 0 < 1 + a * Real.exp (-x) := fun x ↦ by positivity
    let g : ℝ → ℝ := fun x ↦ (1 + a * Real.exp (-x)) ^ β - (1 + a) ^ β
    have hcont : ContinuousOn g (Ici 0) :=
      (((continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).rpow_const
        fun x ↦ Or.inl (hpos x).ne').sub continuous_const).continuousOn
    have hhas : ∀ x : ℝ, HasDerivAt g
        (-(β * a) * ((1 + a * Real.exp (-x)) ^ (β - 1) * Real.exp (-x))) x := by
      intro x
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 + a * Real.exp (-t)) (-(a * Real.exp (-x))) x := by
        convert ((hasDerivAt_neg x).exp.const_mul a).const_add 1 using 1; ring
      have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + a * Real.exp (-t)) ^ β)
          (-(a * Real.exp (-x)) * β * (1 + a * Real.exp (-x)) ^ (β - 1)) x :=
        hinner.rpow_const (Or.inl (hpos x).ne')
      convert hrpow.sub_const ((1 + a) ^ β) using 1; ring
    rw [isStronglySuperadditiveOn_Ici_zero_iff_monotoneOn_deriv hcont
      (fun x _ ↦ (hhas x).differentiableAt.differentiableWithinAt)]
    refine ⟨by simp [g], fun x _ y _ hxy ↦ ?_⟩
    rw [(hhas x).deriv, (hhas y).deriv]
    have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hbase_le : 1 + a * Real.exp (-y) ≤ 1 + a * Real.exp (-x) := by nlinarith
    have hrpow_le : (1 + a * Real.exp (-y)) ^ (β - 1) ≤ (1 + a * Real.exp (-x)) ^ (β - 1) :=
      Real.rpow_le_rpow (hpos y).le hbase_le (by linarith)
    have hprod_le : (1 + a * Real.exp (-y)) ^ (β - 1) * Real.exp (-y) ≤
        (1 + a * Real.exp (-x)) ^ (β - 1) * Real.exp (-x) :=
      mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (Real.rpow_nonneg (hpos x).le _)
    have hba : 0 ≤ β * a := by positivity
    nlinarith

/-- Second elementary symmetric polynomial in four variables:
`e₂(x) = x₀x₁ + x₀x₂ + x₀x₃ + x₁x₂ + x₁x₃ + x₂x₃`. -/
def elemSymmTwo4 (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

/-- Definitional unfolding of `elemSymmTwo4`. -/
theorem elemSymmTwo4_def (x : Fin 4 → ℝ) :
    elemSymmTwo4 x = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := rfl

private lemma elemSymmTwo4_offDiag_le (y : Fin 4 → ℝ) (hy : ∀ k : Fin 4, 0 < y k)
    {i j : Fin 4} (hij : i ≠ j) :
    elemSymmTwo4 y ≤ ((∑ k : Fin 4, y k) - y i) * ((∑ k : Fin 4, y k) - y j) := by
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, elemSymmTwo4, Fin.sum_univ_four] <;>
    (ring_nf; nlinarith)

/-- **Example 2** (Scott–Sokal, Cor. 1.6): for `β = 0` or `1 ≤ β`,
`x ↦ elemSymmTwo4 (x + 1) ^ (-β) - elemSymmTwo4 1 ^ (-β)` is strongly superadditive on `ℝ₊⁴`. -/
theorem elemSymmTwo4_rpow_neg_shifted_isStronglySuperadditiveOn {β : ℝ} (hβ : β = 0 ∨ 1 ≤ β) :
    IsStronglySuperadditiveOn (piNonnegCone 4)
      (fun x : Fin 4 → ℝ ↦ elemSymmTwo4 (x + 1) ^ (-β) - elemSymmTwo4 1 ^ (-β)) := by
  rcases hβ with rfl | hβ1
  · rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_piNonnegCone 4)]
    exact ⟨by simp, fun x y z _ _ _ ↦ by simp⟩
  · let e₂ : (Fin 4 → ℝ) → ℝ := elemSymmTwo4
    let d₁ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i y ↦ (∑ k : Fin 4, y k) - y i
    have he₂_pos : ∀ x ∈ (piNonnegCone 4 : Set (Fin 4 → ℝ)), 0 < e₂ (x + 1) := fun x hx ↦ by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      dsimp only [e₂, elemSymmTwo4, Pi.add_apply, Pi.one_apply]; nlinarith
    have he₂_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ e₂ (x + 1)) := by
      dsimp only [e₂, elemSymmTwo4, Pi.add_apply, Pi.one_apply]; fun_prop
    let Ψ : (Fin 4 → ℝ) → ℝ := fun x ↦ e₂ (x + 1) ^ (-β) - e₂ 1 ^ (-β)
    have hcont : ContinuousOn Ψ (piNonnegCone 4 : Set (Fin 4 → ℝ)) :=
      (ContinuousOn.rpow_const he₂_cd.continuous.continuousOn
        fun x hx ↦ Or.inl (he₂_pos x hx).ne').sub continuousOn_const
    have hC2 : ContDiffOn ℝ 2 Ψ (piPosSet 4) :=
      (ContDiffOn.rpow_const_of_ne (he₂_cd.contDiffOn.of_le (by simp))
        fun x (hx : x ∈ piPosSet 4) ↦ (he₂_pos x fun i ↦ le_of_lt (hx i)).ne').sub contDiffOn_const
    rw [isStronglySuperadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonneg hcont hC2]
    refine ⟨by simp [Ψ], fun x hx i j ↦ ?_⟩
    let y : Fin 4 → ℝ := x + 1
    have hy : ∀ k : Fin 4, 0 < y k := fun k ↦ by
      have hxk := hx k; change 0 < x k + 1; linarith
    have hy_e₂ : 0 < e₂ y := he₂_pos x fun k ↦ le_of_lt (hx k)
    have he₂_line : ∀ (z : Fin 4 → ℝ) (k : Fin 4) (t : ℝ),
        e₂ (z + t • Pi.single k 1) = e₂ z + t * d₁ k z := fun z k t ↦ by
      fin_cases k <;>
        simp [e₂, d₁, elemSymmTwo4, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply] <;> ring
    have hd₁_line : ∀ (z : Fin 4 → ℝ) (k r : Fin 4) (t : ℝ),
        d₁ r (z + t • Pi.single k 1) =
          d₁ r z + t * (if k = r then (0 : ℝ) else 1) := fun z k r t ↦ by
      fin_cases k <;> fin_cases r <;>
        simp [d₁, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply] <;> ring
    have hfderiv_Ψ : ∀ z ∈ piPosSet 4,
        fderiv ℝ Ψ z (Pi.single j 1) = (-β) * e₂ (z + 1) ^ (-β - 1) * d₁ j (z + 1) := by
      intro z hz
      have hdiff_z : DifferentiableAt ℝ Ψ z :=
        (hC2.differentiableOn (by norm_num)).differentiableAt ((isOpen_piPosSet 4).mem_nhds hz)
      have hline : HasDerivAt (fun t : ℝ ↦ Ψ (z + t • Pi.single j 1))
          (fderiv ℝ Ψ z (Pi.single j 1)) 0 := by
        have h0 : z + (0 : ℝ) • Pi.single j 1 = z := by simp
        have hf0 : HasFDerivAt Ψ (fderiv ℝ Ψ z) (z + (0 : ℝ) • Pi.single j 1) := by
          simpa only [h0] using hdiff_z.hasFDerivAt
        simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ)
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add z)
      have hfun_eq : (fun t : ℝ ↦ Ψ (z + t • Pi.single j 1)) =
          fun t : ℝ ↦ (e₂ (z + 1) + t * d₁ j (z + 1)) ^ (-β) - e₂ 1 ^ (-β) := by
        ext t
        have hshift : z + t • Pi.single j 1 + 1 = (z + 1) + t • Pi.single j 1 := by abel
        simp only [Ψ, hshift, he₂_line]
      have hline2 : HasDerivAt
          (fun t : ℝ ↦ (e₂ (z + 1) + t * d₁ j (z + 1)) ^ (-β) - e₂ 1 ^ (-β))
          ((-β) * e₂ (z + 1) ^ (-β - 1) * d₁ j (z + 1)) 0 := by
        have hlin_t : HasDerivAt (fun t : ℝ ↦ e₂ (z + 1) + t * d₁ j (z + 1)) (d₁ j (z + 1)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d₁ j (z + 1))).const_add (e₂ (z + 1))
        have hr : HasDerivAt (fun t : ℝ ↦ (e₂ (z + 1) + t * d₁ j (z + 1)) ^ (-β))
            (d₁ j (z + 1) * (-β) * (e₂ (z + 1) + 0 * d₁ j (z + 1)) ^ (-β - 1)) 0 :=
          hlin_t.rpow_const (Or.inl (by simpa using (he₂_pos z fun k ↦ le_of_lt (hz k)).ne'))
        convert hr.sub_const (e₂ 1 ^ (-β)) using 1
        simp only [zero_mul, add_zero]; ring
      rw [hfun_eq] at hline
      exact hline.unique hline2
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
      ((hC2.fderiv_of_isOpen (isOpen_piPosSet 4) le_rfl).differentiableOn
        one_ne_zero).differentiableAt ((isOpen_piPosSet 4).mem_nhds hx)
    have hline_2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Ψ (x + t • Pi.single i 1) (Pi.single j 1))
        (iteratedFDeriv ℝ 2 Ψ x ![Pi.single i 1, Pi.single j 1]) 0 := by
      have happ :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hdiff1.hasFDerivAt
      have hg_line : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i 1) (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add x
      have h0 : x + (0 : ℝ) • Pi.single i 1 = x := by simp
      have happ0 : HasFDerivAt
          (⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ Ψ)
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ Ψ) x))
          (x + (0 : ℝ) • Pi.single i 1) := by simpa only [h0] using happ
      simpa [Function.comp_def, iteratedFDeriv_two_apply] using
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) happ0 hg_line
    have hmem_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • Pi.single i 1 ∈ piPosSet 4 := by
      have hcont_line : Continuous (fun t : ℝ ↦ x + t • Pi.single i 1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hcont_line.continuousAt.preimage_mem_nhds
        ((isOpen_piPosSet 4).mem_nhds (by simpa using hx))
    have hfun2 : (fun t : ℝ ↦ fderiv ℝ Ψ (x + t • Pi.single i 1) (Pi.single j 1)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ (-β) * (e₂ y + t * d₁ i y) ^ (-β - 1) *
          (d₁ j y + t * (if i = j then (0 : ℝ) else 1)) := by
      filter_upwards [hmem_nhds] with t ht
      rw [hfderiv_Ψ (x + t • Pi.single i 1) ht]
      have hshift : x + t • Pi.single i 1 + 1 = y + t • Pi.single i 1 := by dsimp [y]; abel
      rw [hshift, he₂_line, hd₁_line]
    have hline_2' : HasDerivAt
        (fun t : ℝ ↦ (-β) * (e₂ y + t * d₁ i y) ^ (-β - 1) *
          (d₁ j y + t * (if i = j then (0 : ℝ) else 1)))
        (β * (β + 1) * e₂ y ^ (-β - 2) * (d₁ i y * d₁ j y) -
          β * e₂ y ^ (-β - 1) * (if i = j then (0 : ℝ) else 1)) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ e₂ y + t * d₁ i y) (d₁ i y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d₁ i y)).const_add (e₂ y)
      have hb : HasDerivAt (fun t : ℝ ↦ d₁ j y + t * (if i = j then (0 : ℝ) else 1))
          (if i = j then (0 : ℝ) else 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (0 : ℝ) else 1)).const_add (d₁ j y)
      have hr : HasDerivAt (fun t : ℝ ↦ (e₂ y + t * d₁ i y) ^ (-β - 1))
          (d₁ i y * (-β - 1) * (e₂ y + 0 * d₁ i y) ^ (-β - 1 - 1)) 0 :=
        ha.rpow_const (Or.inl (by simpa using hy_e₂.ne'))
      convert (hr.const_mul (-β)).mul hb using 1
      simp only [zero_mul, add_zero]
      have hexp2 : -β - 1 - 1 = -β - 2 := by ring
      rw [hexp2]; ring
    have hval2 : iteratedFDeriv ℝ 2 Ψ x ![Pi.single i 1, Pi.single j 1] =
        β * e₂ y ^ (-β - 2) *
          ((β + 1) * (d₁ i y * d₁ j y) - e₂ y * (if i = j then (0 : ℝ) else 1)) := by
      have huniq := (hline_2.congr_of_eventuallyEq hfun2.symm).unique hline_2'
      have hpow_split : e₂ y ^ (-β - 1) = e₂ y * e₂ y ^ (-β - 2) := by
        have h1 : -β - 1 = 1 + (-β - 2) := by ring
        rw [h1, Real.rpow_add hy_e₂, Real.rpow_one]
      rw [huniq, hpow_split]; ring
    rw [hval2]
    refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy_e₂.le _)) ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_zero, sub_zero]
      exact mul_nonneg (by linarith) (mul_self_nonneg _)
    · simp only [hij, ite_false, mul_one]
      have hi0 : 0 ≤ d₁ i y := by
        fin_cases i <;> simp [d₁, Fin.sum_univ_four] <;> linarith [hy 0, hy 1, hy 2, hy 3]
      have hj0 : 0 ≤ d₁ j y := by
        fin_cases j <;> simp [d₁, Fin.sum_univ_four] <;> linarith [hy 0, hy 1, hy 2, hy 3]
      have hd₁_nonneg : 0 ≤ d₁ i y * d₁ j y := mul_nonneg hi0 hj0
      have hoff : e₂ y ≤ d₁ i y * d₁ j y := elemSymmTwo4_offDiag_le y hy hij
      nlinarith

end Corollary6AndExamples

end Papers.arxiv_2501_13695
