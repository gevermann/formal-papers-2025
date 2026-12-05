module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaonan Dong, Tanvi Wadhawan, "A Note on
   the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order
   Subspaces", arXiv:2512.14570, https://arxiv.org/abs/2512.14570, DOI:
   https://doi.org/10.1007/s10915-026-03422-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions, $L^2$-Projections, Geometry Bridges, and Normalized Jacobi Polynomials

This module establishes the foundational definitions and API shared across the formalization of
Zhaonan Dong and Tanvi Wadhawan, *On the constants in inverse trace inequalities for polynomials
orthogonal to lower-order subspaces* (`arXiv:2512.14570`, `Inverse_estimate.tex`, Section 2).

## Main declarations

- `polySubspace`, `polySubspace1D`: polynomial spaces $\mathbb{P}_n$ indexed by `n : ℤ` with the
  paper's convention $\mathbb{P}_{-1} = \{0\}$.
- `l2ProjSimplex`, `l2ProjIcc`: the $L^2$-orthogonal projection $\Pi_T^n$ onto $\mathbb{P}_n(T)$
  for a $d$-simplex `T` and a 1D interval `[a, b]`, with characterization by $L^2$-orthogonality,
  uniqueness, and affine equivariance.
- `simplexFace_eq_faceOpposite_closedInterior`, `simplexAltitude_eq_height`,
  `inv_simplexAltitude_eq`, `simplexFace_reindex`, `simplexAltitude_reindex`: exact bridges
  between `FiniteElement.simplexFace`, `FiniteElement.simplexAltitude`, and Mathlib's
  `Affine.Simplex.faceOpposite`, `height`, and `volume`.
- `weightedJacobiPoly`, `unitJacobiPoly`: $L^2$-orthonormal Jacobi polynomials $P_k^{(\alpha, 0)}$
  on $[-1, 1]$ and $[0, 1]$ with weight $((1 - x)/2)^\alpha$ and $(1 - t)^\alpha$.
- `rankOne_quadForm_le`, `sum_linear_weights`: algebraic bounds for rank-one face mass blocks and
  eigenvalue sums.

## Source correspondence

- `Inverse_estimate.tex` Section 2 (Preliminaries and notation): polynomial spaces $\mathbb{P}_p(T)$
  and $L^2$-orthogonal projection $\Pi_T^n$ with $\Pi_T^{-1} \xi := 0$.
-/

public section

namespace Papers.arxiv_2512_14570

open MeasureTheory Polynomial
open scoped RealInnerProductSpace

/-! ### Polynomial subspaces indexed by `ℤ` (with `n = -1` giving `{0}`) -/

/-- The space $\mathbb{P}_n(\mathbb{R}^d)$ of polynomial functions of total degree at most `n`,
with the convention $\mathbb{P}_n = \{0\}$ for `n < 0` (in particular `n = -1`). -/
noncomputable def polySubspace (d : ℕ) (n : ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  if 0 ≤ n then Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n.toNat else ⊥

theorem polySubspace_def (d : ℕ) (n : ℤ) :
    polySubspace d n =
      if 0 ≤ n then Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n.toNat else ⊥ := by
  unfold polySubspace; rfl

@[simp]
theorem polySubspace_ofNat (d n : ℕ) :
    polySubspace d (n : ℤ) = Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n := by
  simp [polySubspace_def]

@[simp]
theorem polySubspace_neg_one (d : ℕ) : polySubspace d (-1) = ⊥ := by
  simp [polySubspace_def]

theorem polySubspace_of_neg (d : ℕ) {n : ℤ} (hn : n < 0) : polySubspace d n = ⊥ := by
  simp [polySubspace_def, not_le.mpr hn]

theorem polySubspace_mono (d : ℕ) {m n : ℤ} (hmn : m ≤ n) :
    polySubspace d m ≤ polySubspace d n := by
  by_cases hm : 0 ≤ m
  · have hn : 0 ≤ n := hm.trans hmn
    simp only [polySubspace_def, hm, hn, ↓reduceIte]
    exact Module.polyFunSubmodule_mono (Int.toNat_le_toNat hmn)
  · simp only [polySubspace_def, hm, ↓reduceIte]
    exact bot_le

/-- Every element of `polySubspace d n` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_of_mem_polySubspace {d : ℕ} {n : ℤ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ polySubspace d n) : Continuous f := by
  rw [polySubspace_def] at hf
  split_ifs at hf with hn
  · exact (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hf).1.continuous
  · rw [Submodule.mem_bot] at hf
    rw [hf]
    exact continuous_const

/-- Every element of `polySubspace d n` lies in `Module.polyFunSubmodule` of degree `n.toNat`. -/
theorem mem_polyFunSubmodule_of_mem_polySubspace {d : ℕ} {n : ℤ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polySubspace d n) :
    f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n.toNat := by
  rw [polySubspace_def] at hf
  split_ifs at hf with hn
  · exact hf
  · rw [Submodule.mem_bot] at hf
    rw [hf]
    exact Submodule.zero_mem _

instance instFiniteDimensionalPolySubspace (d : ℕ) (n : ℤ) :
    FiniteDimensional ℝ (polySubspace d n) := by
  by_cases hn : 0 ≤ n
  · have heq : polySubspace d n = Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n.toNat := by
      simp [polySubspace_def, hn]
    rw [heq]; infer_instance
  · have heq : polySubspace d n = ⊥ := by simp [polySubspace_def, hn]
    rw [heq]; infer_instance

/-- The 1D polynomial subspace $\mathbb{P}_n(\mathbb{R})$ indexed by `n : ℤ`, with
$\mathbb{P}_n = \{0\}$ for `n < 0`. -/
noncomputable def polySubspace1D (n : ℤ) : Submodule ℝ (ℝ → ℝ) :=
  if 0 ≤ n then Module.polyFunSubmodule ℝ n.toNat else ⊥

theorem polySubspace1D_def (n : ℤ) :
    polySubspace1D n = if 0 ≤ n then Module.polyFunSubmodule ℝ n.toNat else ⊥ := by
  unfold polySubspace1D; rfl

@[simp]
theorem polySubspace1D_ofNat (n : ℕ) :
    polySubspace1D (n : ℤ) = Module.polyFunSubmodule ℝ n := by
  simp [polySubspace1D_def]

@[simp]
theorem polySubspace1D_neg_one : polySubspace1D (-1) = ⊥ := by
  simp [polySubspace1D_def]

theorem polySubspace1D_mono {m n : ℤ} (hmn : m ≤ n) :
    polySubspace1D m ≤ polySubspace1D n := by
  by_cases hm : 0 ≤ m
  · have hn : 0 ≤ n := hm.trans hmn
    simp only [polySubspace1D_def, hm, hn, ↓reduceIte]
    exact Module.polyFunSubmodule_mono (Int.toNat_le_toNat hmn)
  · simp only [polySubspace1D_def, hm, ↓reduceIte]
    exact bot_le

theorem continuous_of_mem_polySubspace1D {n : ℤ} {f : ℝ → ℝ}
    (hf : f ∈ polySubspace1D n) : Continuous f := by
  rw [polySubspace1D_def] at hf
  split_ifs at hf with hn
  · exact (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hf).1.continuous
  · rw [Submodule.mem_bot] at hf
    rw [hf]
    exact continuous_const

theorem mem_polyFunSubmodule_of_mem_polySubspace1D {n : ℤ} {f : ℝ → ℝ}
    (hf : f ∈ polySubspace1D n) : f ∈ Module.polyFunSubmodule ℝ n.toNat := by
  rw [polySubspace1D_def] at hf
  split_ifs at hf with hn
  · exact hf
  · rw [Submodule.mem_bot] at hf
    rw [hf]
    exact Submodule.zero_mem _

instance instFiniteDimensionalPolySubspace1D (n : ℤ) :
    FiniteDimensional ℝ (polySubspace1D n) := by
  by_cases hn : 0 ≤ n
  · have heq : polySubspace1D n = Module.polyFunSubmodule ℝ n.toNat := by
      simp [polySubspace1D_def, hn]
    rw [heq]; infer_instance
  · have heq : polySubspace1D n = ⊥ := by simp [polySubspace1D_def, hn]
    rw [heq]; infer_instance

/-! ### Common $L^2$ helper lemmas -/

section L2Helpers

private lemma memLp_of_continuousOn_compact {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) :
    MemLp f 2 (μ.restrict K) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall hC))

private lemma eq_zero_on_of_ae_zero {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E]
    [(volume : Measure E).IsOpenPosMeasure]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_cl : closure (interior K) = K)
    {f : E → ℝ} (hf : Continuous f) (hae : f =ᵐ[volume.restrict K] 0) :
    ∀ x ∈ K, f x = 0 := by
  have hzero_int : ∀ x ∈ interior K, f x = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen (interior K ∩ {y | f y ≠ 0}) :=
      isOpen_interior.inter (isOpen_ne_fun hf continuous_const)
    have hpos : 0 < volume (interior K ∩ {y | f y ≠ 0}) :=
      hopen.measure_pos volume ⟨x, hx, hne⟩
    have hzero_meas : volume (K ∩ {y | f y ≠ 0}) = 0 := by
      have h := (ae_restrict_iff' hK_meas).mp hae
      rw [Filter.Eventually, mem_ae_iff] at h
      convert h using 2
      ext y; simp [Set.mem_compl_iff]
    exact hpos.ne' (measure_mono_null (s := interior K ∩ {y | f y ≠ 0})
      (t := K ∩ {y | f y ≠ 0}) (fun y hy ↦ ⟨interior_subset hy.1, hy.2⟩) hzero_meas)
  have hcl := closure_minimal (fun y hy ↦ hzero_int y hy) (isClosed_eq hf continuous_const)
  rw [hK_cl] at hcl
  exact fun x hx ↦ hcl hx

private lemma eq_zero_on_of_integral_sq_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsOpenPosMeasure] [IsLocallyFiniteMeasure (volume : Measure E)]
    {K : Set E} (hK_comp : IsCompact K) (hK_cl : closure (interior K) = K)
    {f : E → ℝ} (hf : Continuous f) (hsq : ∫ x in K, (f x) ^ 2 = 0) :
    ∀ x ∈ K, f x = 0 := by
  have hzero_int : ∀ x ∈ interior K, f x = 0 := by
    intro x hx
    by_contra hne
    have hpos_val : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hne
    let U : Set E := interior K ∩ {y | (f x) ^ 2 / 2 < (f y) ^ 2}
    have hopen : IsOpen U :=
      isOpen_interior.inter (isOpen_lt continuous_const (hf.pow 2))
    have hU_sub : U ⊆ K := fun y hy ↦ interior_subset hy.1
    have hU_fin : volume U ≠ ⊤ := ((measure_mono hU_sub).trans_lt hK_comp.measure_lt_top).ne
    have hmeas_pos : 0 < volume.real U := by
      rw [measureReal_def]
      have hxU : x ∈ U := ⟨hx, by change (f x) ^ 2 / 2 < (f x) ^ 2; linarith⟩
      exact ENNReal.toReal_pos (hopen.measure_pos volume ⟨x, hxU⟩).ne' hU_fin
    have hle : ((f x) ^ 2 / 2) * volume.real U ≤ ∫ y in K, (f y) ^ 2 := by
      calc ((f x) ^ 2 / 2) * volume.real U
          = ∫ _ in U, ((f x) ^ 2 / 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in U, (f y) ^ 2 :=
              setIntegral_mono_on (integrableOn_const hU_fin)
                (((hf.pow 2).continuousOn.integrableOn_compact hK_comp).mono_set hU_sub)
                hopen.measurableSet fun y hy ↦ hy.2.le
        _ ≤ ∫ y in K, (f y) ^ 2 :=
              setIntegral_mono_set ((hf.pow 2).continuousOn.integrableOn_compact hK_comp)
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Filter.Eventually.of_forall hU_sub)
    linarith [mul_pos (half_pos hpos_val) hmeas_pos]
  have hcl := closure_minimal (fun y hy ↦ hzero_int y hy) (isClosed_eq hf continuous_const)
  rw [hK_cl] at hcl
  exact fun x hx ↦ hcl hx

end L2Helpers

/-! ### $L^2$-orthogonal projection onto $\mathbb{P}_n(T)$ on a $d$-simplex -/

section L2ProjSimplex

variable {d : ℕ}

private noncomputable def polyToLpSimplex
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ) :
    polySubspace d n →ₗ[ℝ] Lp ℝ 2 (volume.restrict T.closedInterior) where
  toFun p := (memLp_of_continuousOn_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T)
    (continuous_of_mem_polySubspace p.2).continuousOn).toLp p.1
  map_add' p q := by
    exact MemLp.toLp_add
      (memLp_of_continuousOn_compact (μ := volume) (FiniteElement.isCompact_closedInterior T)
        (continuous_of_mem_polySubspace p.2).continuousOn)
      (memLp_of_continuousOn_compact (μ := volume) (FiniteElement.isCompact_closedInterior T)
        (continuous_of_mem_polySubspace q.2).continuousOn)
  map_smul' c p := by
    exact MemLp.toLp_const_smul c
      (memLp_of_continuousOn_compact (μ := volume) (FiniteElement.isCompact_closedInterior T)
        (continuous_of_mem_polySubspace p.2).continuousOn)

private lemma polyToLpSimplex_injective [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ) :
    Function.Injective (polyToLpSimplex T n) := by
  intro p q hpq
  ext1
  have hmem : p.1 - q.1 ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) n.toNat :=
    Submodule.sub_mem _ (mem_polyFunSubmodule_of_mem_polySubspace p.2)
      (mem_polyFunSubmodule_of_mem_polySubspace q.2)
  have hcont : Continuous (p.1 - q.1) :=
    (continuous_of_mem_polySubspace p.2).sub (continuous_of_mem_polySubspace q.2)
  have hae : (p.1 - q.1) =ᵐ[volume.restrict T.closedInterior] 0 := by
    have h1 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior T) (continuous_of_mem_polySubspace p.2).continuousOn)
    have h2 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior T) (continuous_of_mem_polySubspace q.2).continuousOn)
    filter_upwards [h1, h2] with x hx1 hx2
    have hval : (polyToLpSimplex T n p : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (polyToLpSimplex T n q : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict T.closedInterior) ↦
        (g : EuclideanSpace ℝ (Fin d) → ℝ)) hpq) x
    change p.1 x - q.1 x = 0
    dsimp [polyToLpSimplex] at hval
    rw [← hx1, ← hx2, hval, sub_self]
  have hzero := eq_zero_on_of_ae_zero (FiniteElement.isClosed_closedInterior T).measurableSet
    (FiniteElement.closure_interior_closedInterior T) hcont hae
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    (FiniteElement.nonempty_interior_closedInterior T) hmem hzero)

private lemma polyToLpSimplex_inner_eq
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    (f : Lp ℝ 2 (volume.restrict T.closedInterior)) (q : polySubspace d n) :
    ⟪f, polyToLpSimplex T n q⟫ = ∫ x in T.closedInterior, f x * q.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T)
    (continuous_of_mem_polySubspace q.2).continuousOn)] with x hx
  simp [polyToLpSimplex, hx, mul_comm]

/-- The $L^2(T)$-orthogonal projection $\Pi_T^n \xi$ of a function $\xi$ onto
$\mathbb{P}_n(T)$ on a $d$-simplex `T` (`d ≥ 1`), with $\Pi_T^n \xi = 0$ for `n < 0`. -/
noncomputable def l2ProjSimplex [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact if hξ : MemLp ξ 2 (volume.restrict T.closedInterior) then
    let e := LinearEquiv.ofInjective (polyToLpSimplex T n) (polyToLpSimplex_injective T n)
    have : FiniteDimensional ℝ (LinearMap.range (polyToLpSimplex T n)) := e.finiteDimensional
    have : (LinearMap.range (polyToLpSimplex T n)).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    (e.symm ((LinearMap.range (polyToLpSimplex T n)).orthogonalProjectionOnto (hξ.toLp ξ))).1
  else 0

/-- The $L^2$-projection $\Pi_T^n \xi$ always lies in `polySubspace d n`. -/
theorem l2ProjSimplex_mem [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2ProjSimplex T n ξ ∈ polySubspace d n := by
  classical
  unfold l2ProjSimplex
  split_ifs with hξ
  · exact Subtype.coe_prop _
  · exact Submodule.zero_mem _

/-- For `n = -1`, $\Pi_T^{-1} \xi = 0$. -/
@[simp]
theorem l2ProjSimplex_neg_one [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2ProjSimplex T (-1) ξ = 0 := by
  have hmem := l2ProjSimplex_mem T (-1) ξ
  rw [polySubspace_neg_one, Submodule.mem_bot] at hmem
  exact hmem

/-- Orthogonality property of `l2ProjSimplex`: for any `ξ` continuous on `T.closedInterior`
and any `q ∈ polySubspace d n`, $\int_T (\xi - \Pi_T^n \xi) q = 0$. -/
theorem l2ProjSimplex_ortho [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ContinuousOn ξ T.closedInterior)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ polySubspace d n) :
    ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) * q x = 0 := by
  classical
  have hLp : MemLp ξ 2 (volume.restrict T.closedInterior) :=
    memLp_of_continuousOn_compact (μ := volume) (FiniteElement.isCompact_closedInterior T) hξ
  let e := LinearEquiv.ofInjective (polyToLpSimplex T n) (polyToLpSimplex_injective T n)
  have : FiniteDimensional ℝ (LinearMap.range (polyToLpSimplex T n)) := e.finiteDimensional
  have : (LinearMap.range (polyToLpSimplex T n)).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let projLp := (LinearMap.range (polyToLpSimplex T n)).orthogonalProjectionOnto (hLp.toLp ξ)
  have hproj_eq : l2ProjSimplex T n ξ = (e.symm projLp).1 := by
    simp [l2ProjSimplex, hLp, e, projLp]
  have hprojLp_eq : polyToLpSimplex T n (e.symm projLp) = (projLp : Lp ℝ 2 _) :=
    congrArg Subtype.val (e.apply_symm_apply projLp)
  have hortho : ⟪hLp.toLp ξ - (projLp : Lp ℝ 2 _), polyToLpSimplex T n ⟨q, hq⟩⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self (polyToLpSimplex T n) ⟨q, hq⟩)
      (Submodule.sub_starProjection_mem_orthogonal (hLp.toLp ξ))
  rw [polyToLpSimplex_inner_eq] at hortho
  rw [← hortho]
  refine integral_congr_ae ?_
  have h1 := MemLp.coeFn_toLp hLp
  have h2 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T)
    (continuous_of_mem_polySubspace (e.symm projLp).2).continuousOn)
  have hsub := Lp.coeFn_sub (hLp.toLp ξ) (projLp : Lp ℝ 2 _)
  filter_upwards [h1, h2, hsub] with x hx1 hx2 hxsub
  rw [hxsub, Pi.sub_apply, hx1, hproj_eq]
  have hp : ((projLp : Lp ℝ 2 (volume.restrict T.closedInterior)) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      (polyToLpSimplex T n (e.symm projLp) : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict T.closedInterior) ↦
      (g : EuclideanSpace ℝ (Fin d) → ℝ)) hprojLp_eq.symm) x
  rw [hp]
  exact congrArg (fun t ↦ (ξ x - t) * q x) hx2.symm

/-- Uniqueness of the $L^2(T)$-projection: if `π ∈ polySubspace d n` satisfies
$\int_T (\xi - \pi) q = 0$ for all `q ∈ polySubspace d n`, then `π = l2ProjSimplex T n ξ`. -/
theorem eq_l2ProjSimplex_of_ortho [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ContinuousOn ξ T.closedInterior)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ : π ∈ polySubspace d n)
    (hortho : ∀ q ∈ polySubspace d n, ∫ x in T.closedInterior, (ξ x - π x) * q x = 0) :
    π = l2ProjSimplex T n ξ := by
  let diff := π - l2ProjSimplex T n ξ
  have hdiff_mem : diff ∈ polySubspace d n := Submodule.sub_mem _ hπ (l2ProjSimplex_mem T n ξ)
  have hcont_diff : Continuous diff := continuous_of_mem_polySubspace hdiff_mem
  have hsq_zero : ∫ x in T.closedInterior, (diff x) ^ 2 = 0 := by
    have h1 := l2ProjSimplex_ortho T n hξ hdiff_mem
    have h2 := hortho diff hdiff_mem
    have hint1 : IntegrableOn (fun x ↦ (ξ x - l2ProjSimplex T n ξ x) * diff x)
        T.closedInterior volume :=
      ((hξ.sub (continuous_of_mem_polySubspace (l2ProjSimplex_mem T n ξ)).continuousOn).mul
        hcont_diff.continuousOn).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    have hint2 : IntegrableOn (fun x ↦ (ξ x - π x) * diff x) T.closedInterior volume :=
      ((hξ.sub (continuous_of_mem_polySubspace hπ).continuousOn).mul
        hcont_diff.continuousOn).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    have hsub : ∫ x in T.closedInterior,
        ((ξ x - l2ProjSimplex T n ξ x) * diff x - (ξ x - π x) * diff x) = 0 := by
      rw [integral_sub hint1 hint2, h1, h2, sub_self]
    rw [← hsub]
    congr 1; funext x; dsimp [diff]; ring
  have hzero_on := eq_zero_on_of_integral_sq_eq_zero
    (FiniteElement.isCompact_closedInterior T) (FiniteElement.closure_interior_closedInterior T)
    hcont_diff hsq_zero
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    (FiniteElement.nonempty_interior_closedInterior T)
    (mem_polyFunSubmodule_of_mem_polySubspace hdiff_mem) hzero_on)

/-- Reindexing vertices of `T` does not change `l2ProjSimplex`. -/
theorem l2ProjSimplex_reindex [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ContinuousOn ξ T.closedInterior) :
    l2ProjSimplex (T.reindex e) n ξ = l2ProjSimplex T n ξ := by
  have hci : (T.reindex e).closedInterior = T.closedInterior := T.closedInterior_reindex e
  refine (eq_l2ProjSimplex_of_ortho (T.reindex e) n (by rwa [hci])
    (l2ProjSimplex_mem T n ξ) fun q hq ↦ ?_).symm
  rw [hci]
  exact l2ProjSimplex_ortho T n hξ hq

/-- Affine equivariance of `l2ProjSimplex` under `FiniteElement.simplexChart T`. -/
theorem l2ProjSimplex_comp_simplexChart [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ContinuousOn ξ T.closedInterior) :
    l2ProjSimplex T n ξ ∘ FiniteElement.simplexChart T =
      l2ProjSimplex (FiniteElement.refSimplex d) n (ξ ∘ FiniteElement.simplexChart T) := by
  have hchart_cont : Continuous (FiniteElement.simplexChart T) :=
    (FiniteElement.simplexChart T).toContinuousAffineEquiv.continuous
  have hξ_hat : ContinuousOn (ξ ∘ FiniteElement.simplexChart T)
      (FiniteElement.refSimplex d).closedInterior :=
    hξ.comp hchart_cont.continuousOn fun u hu ↦ by
      rw [← FiniteElement.image_closedInterior_simplexChart T]
      exact ⟨u, hu, rfl⟩
  have hmem_comp : l2ProjSimplex T n ξ ∘ FiniteElement.simplexChart T ∈ polySubspace d n := by
    have hmem := l2ProjSimplex_mem T n ξ
    rw [polySubspace_def] at hmem ⊢
    split_ifs at hmem ⊢ with hn
    · exact (FiniteElement.comp_simplexChart_mem_polyFunSubmodule T).mpr hmem
    · rw [Submodule.mem_bot] at hmem ⊢
      ext u; simp [hmem]
  refine eq_l2ProjSimplex_of_ortho (FiniteElement.refSimplex d) n hξ_hat hmem_comp fun q hq ↦ ?_
  have hq_push : q ∘ (FiniteElement.simplexChart T).symm ∈ polySubspace d n := by
    rw [polySubspace_def] at hq ⊢
    split_ifs at hq ⊢ with hn
    · rw [← FiniteElement.comp_simplexChart_mem_polyFunSubmodule T]
      convert hq using 1
      ext u; simp
    · rw [Submodule.mem_bot] at hq ⊢
      ext x; simp [hq]
  have hortho := l2ProjSimplex_ortho T n hξ hq_push
  rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T] at hortho
  have hdet_ne : |LinearMap.det (FiniteElement.simplexChart T).linear.toLinearMap| ≠ 0 :=
    (FiniteElement.abs_det_simplexChart_pos T).ne'
  have hzero := (mul_eq_zero.mp hortho).resolve_left hdet_ne
  simpa [Function.comp] using hzero

end L2ProjSimplex

/-! ### $L^2$-orthogonal projection onto $\mathbb{P}_n([a, b])$ on a 1D interval -/

section L2ProjIcc

private noncomputable def polyToLpIcc (a b : ℝ) (n : ℤ) :
    polySubspace1D n →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc a b)) where
  toFun p := (memLp_of_continuousOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))
    (continuous_of_mem_polySubspace1D p.2).continuousOn).toLp p.1
  map_add' p q := by
    exact MemLp.toLp_add
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))
        (continuous_of_mem_polySubspace1D p.2).continuousOn)
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))
        (continuous_of_mem_polySubspace1D q.2).continuousOn)
  map_smul' c p := by
    exact MemLp.toLp_const_smul c
      (memLp_of_continuousOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b))
        (continuous_of_mem_polySubspace1D p.2).continuousOn)

private lemma polyToLpIcc_injective {a b : ℝ} (hab : a < b) (n : ℤ) :
    Function.Injective (polyToLpIcc a b n) := by
  intro p q hpq
  ext1
  have hmem : p.1 - q.1 ∈ Module.polyFunSubmodule ℝ n.toNat :=
    Submodule.sub_mem _ (mem_polyFunSubmodule_of_mem_polySubspace1D p.2)
      (mem_polyFunSubmodule_of_mem_polySubspace1D q.2)
  have hcont : Continuous (p.1 - q.1) :=
    (continuous_of_mem_polySubspace1D p.2).sub (continuous_of_mem_polySubspace1D q.2)
  have hae : (p.1 - q.1) =ᵐ[volume.restrict (Set.Icc a b)] 0 := by
    have h1 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
      (isCompact_Icc (a := a) (b := b)) (continuous_of_mem_polySubspace1D p.2).continuousOn)
    have h2 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
      (isCompact_Icc (a := a) (b := b)) (continuous_of_mem_polySubspace1D q.2).continuousOn)
    filter_upwards [h1, h2] with x hx1 hx2
    have hval : (polyToLpIcc a b n p : ℝ → ℝ) x = (polyToLpIcc a b n q : ℝ → ℝ) x :=
      congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Set.Icc a b)) ↦ (g : ℝ → ℝ)) hpq) x
    change p.1 x - q.1 x = 0
    dsimp [polyToLpIcc] at hval
    rw [← hx1, ← hx2, hval, sub_self]
  have hcl : closure (interior (Set.Icc a b)) = Set.Icc a b := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have hzero := eq_zero_on_of_ae_zero measurableSet_Icc hcl hcont hae
  have hint_ne : (interior (Set.Icc a b)).Nonempty := by
    rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne hmem hzero)

private lemma polyToLpIcc_inner_eq (a b : ℝ) (n : ℤ)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) (q : polySubspace1D n) :
    ⟪f, polyToLpIcc a b n q⟫ = ∫ x in Set.Icc a b, f x * q.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
    (isCompact_Icc (a := a) (b := b))
    (continuous_of_mem_polySubspace1D q.2).continuousOn)] with x hx
  simp [polyToLpIcc, hx, mul_comm]

/-- The $L^2([a, b])$-orthogonal projection $\Pi_{[a,b]}^n \xi$ onto $\mathbb{P}_n([a, b])$,
with $\Pi_{[a,b]}^{-1} \xi = 0$. Returns `0` outside the intended domain `a < b`. -/
noncomputable def l2ProjIcc (a b : ℝ) (n : ℤ) (ξ : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if hab : a < b then
    if hξ : MemLp ξ 2 (volume.restrict (Set.Icc a b)) then
      let e := LinearEquiv.ofInjective (polyToLpIcc a b n) (polyToLpIcc_injective hab n)
      have : FiniteDimensional ℝ (LinearMap.range (polyToLpIcc a b n)) := e.finiteDimensional
      have : (LinearMap.range (polyToLpIcc a b n)).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace _
      (e.symm ((LinearMap.range (polyToLpIcc a b n)).orthogonalProjectionOnto (hξ.toLp ξ))).1
    else 0
  else 0

theorem l2ProjIcc_mem (a b : ℝ) (n : ℤ) (ξ : ℝ → ℝ) :
    l2ProjIcc a b n ξ ∈ polySubspace1D n := by
  classical
  unfold l2ProjIcc
  split_ifs with hab hξ
  · exact Subtype.coe_prop _
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

@[simp]
theorem l2ProjIcc_neg_one (a b : ℝ) (ξ : ℝ → ℝ) :
    l2ProjIcc a b (-1) ξ = 0 := by
  have hmem := l2ProjIcc_mem a b (-1) ξ
  rw [polySubspace1D_neg_one, Submodule.mem_bot] at hmem
  exact hmem

theorem l2ProjIcc_ortho {a b : ℝ} (hab : a < b) (n : ℤ)
    {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Set.Icc a b))
    {q : ℝ → ℝ} (hq : q ∈ polySubspace1D n) :
    ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) * q x = 0 := by
  classical
  have hLp : MemLp ξ 2 (volume.restrict (Set.Icc a b)) :=
    memLp_of_continuousOn_compact (μ := volume) (isCompact_Icc (a := a) (b := b)) hξ
  let e := LinearEquiv.ofInjective (polyToLpIcc a b n) (polyToLpIcc_injective hab n)
  have : FiniteDimensional ℝ (LinearMap.range (polyToLpIcc a b n)) := e.finiteDimensional
  have : (LinearMap.range (polyToLpIcc a b n)).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let projLp := (LinearMap.range (polyToLpIcc a b n)).orthogonalProjectionOnto (hLp.toLp ξ)
  have hproj_eq : l2ProjIcc a b n ξ = (e.symm projLp).1 := by
    simp [l2ProjIcc, hab, hLp, e, projLp]
  have hprojLp_eq : polyToLpIcc a b n (e.symm projLp) = (projLp : Lp ℝ 2 _) :=
    congrArg Subtype.val (e.apply_symm_apply projLp)
  have hortho : ⟪hLp.toLp ξ - (projLp : Lp ℝ 2 _), polyToLpIcc a b n ⟨q, hq⟩⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self (polyToLpIcc a b n) ⟨q, hq⟩)
      (Submodule.sub_starProjection_mem_orthogonal (hLp.toLp ξ))
  rw [polyToLpIcc_inner_eq] at hortho
  rw [← hortho]
  refine integral_congr_ae ?_
  have h1 := MemLp.coeFn_toLp hLp
  have h2 := MemLp.coeFn_toLp (memLp_of_continuousOn_compact (μ := volume)
    (isCompact_Icc (a := a) (b := b))
    (continuous_of_mem_polySubspace1D (e.symm projLp).2).continuousOn)
  have hsub := Lp.coeFn_sub (hLp.toLp ξ) (projLp : Lp ℝ 2 _)
  filter_upwards [h1, h2, hsub] with x hx1 hx2 hxsub
  rw [hxsub, Pi.sub_apply, hx1, hproj_eq]
  have hp : ((projLp : Lp ℝ 2 (volume.restrict (Set.Icc a b))) : ℝ → ℝ) x =
      (polyToLpIcc a b n (e.symm projLp) : ℝ → ℝ) x :=
    congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Set.Icc a b)) ↦ (g : ℝ → ℝ))
      hprojLp_eq.symm) x
  rw [hp]
  exact congrArg (fun t ↦ (ξ x - t) * q x) hx2.symm

theorem eq_l2ProjIcc_of_ortho {a b : ℝ} (hab : a < b) (n : ℤ)
    {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Set.Icc a b))
    {π : ℝ → ℝ} (hπ : π ∈ polySubspace1D n)
    (hortho : ∀ q ∈ polySubspace1D n, ∫ x in Set.Icc a b, (ξ x - π x) * q x = 0) :
    π = l2ProjIcc a b n ξ := by
  let diff := π - l2ProjIcc a b n ξ
  have hdiff_mem : diff ∈ polySubspace1D n := Submodule.sub_mem _ hπ (l2ProjIcc_mem a b n ξ)
  have hcont_diff : Continuous diff := continuous_of_mem_polySubspace1D hdiff_mem
  have hsq_zero : ∫ x in Set.Icc a b, (diff x) ^ 2 = 0 := by
    have h1 := l2ProjIcc_ortho hab n hξ hdiff_mem
    have h2 := hortho diff hdiff_mem
    have hint1 : IntegrableOn (fun x ↦ (ξ x - l2ProjIcc a b n ξ x) * diff x)
        (Set.Icc a b) volume :=
      ((hξ.sub (continuous_of_mem_polySubspace1D (l2ProjIcc_mem a b n ξ)).continuousOn).mul
        hcont_diff.continuousOn).integrableOn_compact isCompact_Icc
    have hint2 : IntegrableOn (fun x ↦ (ξ x - π x) * diff x) (Set.Icc a b) volume :=
      ((hξ.sub (continuous_of_mem_polySubspace1D hπ).continuousOn).mul
        hcont_diff.continuousOn).integrableOn_compact isCompact_Icc
    have hsub : ∫ x in Set.Icc a b,
        ((ξ x - l2ProjIcc a b n ξ x) * diff x - (ξ x - π x) * diff x) = 0 := by
      rw [integral_sub hint1 hint2, h1, h2, sub_self]
    rw [← hsub]
    congr 1; funext x; dsimp [diff]; ring
  have hcl : closure (interior (Set.Icc a b)) = Set.Icc a b := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have hzero_cc := eq_zero_on_of_integral_sq_eq_zero isCompact_Icc hcl hcont_diff hsq_zero
  have hint_ne : (interior (Set.Icc a b)).Nonempty := by
    rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne
    (mem_polyFunSubmodule_of_mem_polySubspace1D hdiff_mem) hzero_cc)

end L2ProjIcc

/-! ### Geometric bridges: `simplexFace`, `faceOpposite`, `simplexAltitude`, and `height` -/

section GeometryBridge

variable {d : ℕ}

private lemma affineCombination_barycentricCoord_eq_self
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.affineCombination ℝ T.points
      (fun j ↦ FiniteElement.barycentricCoord T j x) = x := by
  have hdef : (fun j ↦ FiniteElement.barycentricCoord T j x) =
      fun j ↦ (FiniteElement.simplexAffineBasis T).coord j x := by
    ext j; rw [FiniteElement.barycentricCoord_def]
  rw [hdef]
  exact (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x

/-- `FiniteElement.simplexFace T i` equals `(T.faceOpposite i).closedInterior`. -/
theorem simplexFace_eq_faceOpposite_closedInterior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    FiniteElement.simplexFace T i = (T.faceOpposite i).closedInterior := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff, Affine.Simplex.faceOpposite]
  let w : Fin (d + 1) → ℝ := fun j ↦ FiniteElement.barycentricCoord T j x
  have hw_sum : ∑ j : Fin (d + 1), w j = 1 := FiniteElement.sum_barycentricCoord T x
  have hw_comb : Finset.univ.affineCombination ℝ T.points w = x :=
    affineCombination_barycentricCoord_eq_self T x
  rw [← hw_comb,
    T.affineCombination_mem_closedInterior_face_iff_nonneg (fs := ({i}ᶜ : Finset (Fin (d + 1))))
      (h := by simp [Finset.card_compl, Nat.sub_one_add_one (NeZero.ne d)]) hw_sum,
    hw_comb]
  constructor
  · rintro ⟨hxT, hbi⟩
    have hw_nn : ∀ j : Fin (d + 1), 0 ≤ w j :=
      (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hxT
    refine ⟨fun j _ ↦ hw_nn j, fun j hj ↦ ?_⟩
    have hji : j = i := by simpa using hj
    subst hji; exact hbi
  · rintro ⟨hnn, hzero⟩
    refine ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦ ?_,
      hzero i (by simp)⟩
    by_cases hji : j = i
    · subst hji; change 0 ≤ w j; rw [hzero j (by simp)]
    · exact hnn j (by simp [hji])

/-- `FiniteElement.simplexAltitude T i` coincides with Mathlib's `T.height i`. -/
theorem simplexAltitude_eq_height [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    FiniteElement.simplexAltitude T i = T.height i := by
  have hfoot_mem : T.altitudeFoot i ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) :=
    T.altitudeFoot_mem_affineSpan_faceOpposite i
  have hfoot_bary : FiniteElement.barycentricCoord T i (T.altitudeFoot i) = 0 := by
    let w : Fin (d + 1) → ℝ := fun j ↦ FiniteElement.barycentricCoord T j (T.altitudeFoot i)
    have hw_sum : ∑ j : Fin (d + 1), w j = 1 := FiniteElement.sum_barycentricCoord T _
    have hw_comb : Finset.univ.affineCombination ℝ T.points w = T.altitudeFoot i :=
      affineCombination_barycentricCoord_eq_self T _
    rw [← hw_comb] at hfoot_mem
    exact (Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hw_sum).mp hfoot_mem
  have hinner_val : ⟪T.altitudeFoot i - T.points i, FiniteElement.simplexOutwardNormal T i⟫ =
      FiniteElement.simplexAltitude T i := by
    have h1 := FiniteElement.barycentricCoord_apply_eq_norm_mul_sub T i (T.altitudeFoot i)
    rw [hfoot_bary] at h1
    have hne : ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T i)
    have hthr : ⟪T.altitudeFoot i, FiniteElement.simplexOutwardNormal T i⟫ =
        FiniteElement.simplexFacetThreshold T i := by
      have h0 := (mul_eq_zero.mp h1.symm).resolve_left hne
      linarith
    rw [inner_sub_left, hthr, FiniteElement.simplexFacetThreshold_def]; ring
  let v := T.altitudeFoot i - T.points i
  let ν := FiniteElement.simplexOutwardNormal T i
  have hdir_orth : ∀ w ∈ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction,
      ⟪w, ν⟫ = 0 := by
    intro w hw
    rw [direction_affineSpan] at hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨p, hp, q, hq, rfl⟩
      rcases hp with ⟨j, rfl⟩
      rcases hq with ⟨k, rfl⟩
      have hj : (T.faceOpposite i).points j = T.points
          (Fin.succAbove i (Fin.cast (Nat.sub_one_add_one (NeZero.ne d)) j)) :=
        T.faceOpposite_point_eq_point_succAbove i j
      have hk : (T.faceOpposite i).points k = T.points
          (Fin.succAbove i (Fin.cast (Nat.sub_one_add_one (NeZero.ne d)) k)) :=
        T.faceOpposite_point_eq_point_succAbove i k
      dsimp only
      rw [hj, hk, vsub_eq_sub, inner_sub_left,
        FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (Fin.succAbove_ne i _),
        FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (Fin.succAbove_ne i _), sub_self]
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c u _ ih => rw [real_inner_smul_left, ih, mul_zero]
  have hv_orth : ∀ w ∈ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction,
      ⟪v, w⟫ = 0 := by
    intro w hw
    rw [direction_affineSpan, T.range_faceOpposite_points] at hw
    have hv_mem : v ∈ (T.altitude i).direction := by
      change T.altitudeFoot i -ᵥ T.points i ∈ (T.altitude i).direction
      exact AffineSubspace.vsub_mem_direction (T.altitudeFoot_mem_altitude i) (T.mem_altitude i)
    exact (T.vectorSpan_isOrtho_altitude_direction i) hw v hv_mem
  let r := v - ⟪v, ν⟫ • ν
  have hr_orth_dir : ∀ w ∈ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction,
      ⟪r, w⟫ = 0 := by
    intro w hw
    rw [inner_sub_left, hv_orth w hw, real_inner_smul_left, real_inner_comm w ν,
      hdir_orth w hw, mul_zero, sub_self]
  have hr_orth_ν : ⟪r, ν⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      FiniteElement.norm_simplexOutwardNormal, one_pow, mul_one, sub_self]
  have hr_zero : r = 0 := by
    have hdim_dir : Module.finrank ℝ
        (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction = d - 1 := by
      rw [direction_affineSpan]
      exact (T.faceOpposite i).independent.finrank_vectorSpan (by simp)
    have hν_notMem : ν ∉ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction := by
      intro hmem
      have h0 := hdir_orth ν hmem
      rw [real_inner_self_eq_norm_sq, FiniteElement.norm_simplexOutwardNormal] at h0
      norm_num at h0
    have hν_ne : ν ≠ 0 := by
      intro h0
      have h1 := FiniteElement.norm_simplexOutwardNormal T i
      change ‖ν‖ = 1 at h1
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hspan_top : (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction ⊔
        (ℝ ∙ ν) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin]
      have hdisj : Disjoint (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction
          (ℝ ∙ ν) := by
        rw [Submodule.disjoint_span_singleton]
        intro hmem
        exact (hν_notMem hmem).elim
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction (ℝ ∙ ν)
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_dir, finrank_span_singleton hν_ne] at hadd
      have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    have hr_all : ∀ x : EuclideanSpace ℝ (Fin d), ⟪r, x⟫ = 0 := by
      intro x
      have hx : x ∈ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction ⊔ (ℝ ∙ ν) := by
        rw [hspan_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      rw [inner_add_right, hr_orth_dir w hw, real_inner_smul_right, hr_orth_ν, mul_zero, add_zero]
    have hself := hr_all r
    rwa [inner_self_eq_zero] at hself
  have hv_eq : v = FiniteElement.simplexAltitude T i • ν := by
    have := sub_eq_zero.mp hr_zero
    rw [hinner_val] at this
    exact this
  rw [Affine.Simplex.height, dist_eq_norm, ← norm_neg, neg_sub]
  change FiniteElement.simplexAltitude T i = ‖v‖
  rw [hv_eq, norm_smul, FiniteElement.norm_simplexOutwardNormal, mul_one,
    Real.norm_of_nonneg (FiniteElement.simplexAltitude_pos T i).le]

/-- Exact volume-ratio identity: `h_i(T)⁻¹ = |F_i| / (d * |T|)`. -/
theorem inv_simplexAltitude_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (FiniteElement.simplexAltitude T i)⁻¹ =
      (T.faceOpposite i).volume / ((d : ℝ) * T.volume) := by
  have hvol := Affine.Simplex.volume_eq T i
  rw [← simplexAltitude_eq_height T i] at hvol
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hT : T.volume ≠ 0 := (Affine.Simplex.volume_pos T).ne'
  have hh : FiniteElement.simplexAltitude T i ≠ 0 := (FiniteElement.simplexAltitude_pos T i).ne'
  field_simp [hd, hT, hh] at hvol ⊢
  linarith

/-- On the reference simplex `refSimplex d`, the barycentric coordinate of vertex `Fin.last d`
equals the last Euclidean coordinate `x.ofLp ⟨d - 1, _⟩`. -/
theorem barycentricCoord_refSimplex_last [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    FiniteElement.barycentricCoord (FiniteElement.refSimplex d) (Fin.last d) v =
      v.ofLp ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) Nat.zero_lt_one⟩ := by
  let j0 : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) Nat.zero_lt_one⟩
  have hcomb := affineCombination_barycentricCoord_eq_self (FiniteElement.refSimplex d) v
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    (FiniteElement.sum_barycentricCoord (FiniteElement.refSimplex d) v)] at hcomb
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j0) hcomb
  rw [WithLp.ofLp_sum, Fin.sum_univ_succ] at hcoord
  simp only [Pi.add_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    FiniteElement.refSimplex_points_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
    zero_add, FiniteElement.refSimplex_points_succ] at hcoord
  have hsingle : ∀ m : Fin d, (EuclideanSpace.single m (1 : ℝ)).ofLp j0 =
      if j0 = m then (1 : ℝ) else 0 := fun m ↦ by
    simp [EuclideanSpace.single]
  simp_rw [hsingle] at hcoord
  have hsum : ∑ m : Fin d,
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) m.succ v *
        (if j0 = m then (1 : ℝ) else 0) =
      FiniteElement.barycentricCoord (FiniteElement.refSimplex d) j0.succ v := by
    simp [Finset.sum_ite_eq]
  rw [hsum] at hcoord
  have hlast : j0.succ = Fin.last d := by
    ext; simp [j0]; have := Nat.pos_of_ne_zero (NeZero.ne d); omega
  rw [hlast] at hcoord
  exact hcoord

/-- On the reference simplex `refSimplex d`, the altitude opposite vertex `Fin.last d` is `1`. -/
theorem simplexAltitude_refSimplex_last [NeZero d] :
    FiniteElement.simplexAltitude (FiniteElement.refSimplex d) (Fin.last d) = 1 := by
  rw [FiniteElement.simplexAltitude_def]
  let j0 : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) Nat.zero_lt_one⟩
  have hgrad : FiniteElement.affineGrad
      (FiniteElement.barycentricCoord (FiniteElement.refSimplex d) (Fin.last d)) =
      EuclideanSpace.single j0 (1 : ℝ) := by
    apply ext_inner_right ℝ
    intro v
    have hsub := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord (FiniteElement.refSimplex d) (Fin.last d)) 0 v
    rw [sub_zero, barycentricCoord_refSimplex_last v, barycentricCoord_refSimplex_last 0] at hsub
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at hsub
    rw [hsub, EuclideanSpace.inner_single_left]
    simp [j0]
  rw [hgrad, PiLp.norm_single, norm_one, inv_one]

/-- Reindexing `T` by an equivalence `e` preserves `simplexFace` up to `e.symm`. -/
theorem simplexFace_reindex [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) (i : Fin (d + 1)) :
    FiniteElement.simplexFace (T.reindex e) i = FiniteElement.simplexFace T (e.symm i) := by
  rw [simplexFace_eq_faceOpposite_closedInterior, simplexFace_eq_faceOpposite_closedInterior]
  have hrange := T.range_faceOpposite_reindex e i
  have hconv : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1)),
      S.closedInterior = convexHull ℝ (Set.range S.points) := fun S ↦ by
    ext y
    rw [convexHull_range_eq_exists_affineCombination]
    constructor
    · intro hy
      rcases hy with ⟨w, hw_sum, hw_mem, rfl⟩
      exact ⟨Finset.univ, w, fun j _ ↦ (hw_mem j).1, hw_sum, rfl⟩
    · rintro ⟨s, w, hw_nn, hw_sum, rfl⟩
      let w' : Fin (d - 1 + 1) → ℝ := fun j ↦ if j ∈ s then w j else 0
      have hw'_sum : ∑ j, w' j = 1 := by
        simpa [w', Finset.sum_ite, Finset.filter_mem_eq_inter] using hw_sum
      have hw'_comb : Finset.univ.affineCombination ℝ S.points w' =
          s.affineCombination ℝ S.points w := by
        rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum 0,
          Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0]
        congr 1
        simp only [Finset.weightedVSubOfPoint_apply, w']
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
        · intro j _ hj; simp [hj]
      rw [← hw'_comb]
      refine ⟨w', hw'_sum, fun j ↦ ⟨?_, ?_⟩, rfl⟩
      · dsimp [w']; split_ifs with hj
        · exact hw_nn j hj
        · exact le_rfl
      · have hle : w' j ≤ ∑ k, w' k :=
          Finset.single_le_sum (fun k _ ↦ by
            dsimp [w']; split_ifs with hk
            · exact hw_nn k hk
            · exact le_rfl) (Finset.mem_univ j)
        linarith
  rw [hconv, hconv, hrange]

/-- Reindexing `T` preserves `simplexAltitude` up to `e.symm`. -/
theorem simplexAltitude_reindex [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) (i : Fin (d + 1)) :
    FiniteElement.simplexAltitude (T.reindex e) i =
      FiniteElement.simplexAltitude T (e.symm i) := by
  rw [simplexAltitude_eq_height, simplexAltitude_eq_height, T.height_reindex]; rfl

end GeometryBridge

/-! ### Algebraic summation and rank-one quadratic form helpers -/

/-- Exact summation identity for the eigenvalue sums:
$\sum_{k=n+1}^p (2k + d) = (p - n)(p + n + 1 + d)$ for $-1 \le n \le p$. -/
theorem sum_linear_weights (d p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ k ∈ Finset.Icc (n + 1).toNat p, (2 * (k : ℝ) + d) =
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) := by
  set m : ℕ := (n + 1).toNat
  have hm_cast : (m : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  have hmp : m ≤ p + 1 := by omega
  have hsum_nat : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 * (k : ℝ) + d) =
      (N : ℝ) * ((N : ℝ) - 1 + d) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hIcc : Finset.Icc m p = Finset.Ico m (p + 1) := rfl
  rw [hIcc]
  have hsplit : ∑ k ∈ Finset.range m, (2 * (k : ℝ) + d) +
      ∑ k ∈ Finset.Ico m (p + 1), (2 * (k : ℝ) + d) =
      ∑ k ∈ Finset.range (p + 1), (2 * (k : ℝ) + d) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hn_eq : (n : ℝ) = (m : ℝ) - 1 := by
    have : ((m : ℤ) : ℝ) = ((n + 1 : ℤ) : ℝ) := congrArg Int.cast hm_cast
    push_cast at this
    linarith
  have h1 := hsum_nat m
  have h2 := hsum_nat (p + 1)
  rw [h1, h2] at hsplit
  push_cast at hsplit
  rw [hn_eq]
  linarith

/-- Rank-one quadratic form identity: for `L i j = v i * v j`,
$\sum_{i, j} c_i L_{ij} c_j = (\sum_i c_i v_i)^2$. -/
theorem rankOne_quadForm_eq_sq {ι : Type*} (s : Finset ι) (v c : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i * (v i * v j) * c j = (∑ i ∈ s, c i * v i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one quadratic form bound: $\sum_{i, j} c_i (v_i v_j) c_j \le (\sum_i v_i^2)(\sum_i c_i^2)$.
-/
theorem rankOne_quadForm_le {ι : Type*} (s : Finset ι) (v c : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i * (v i * v j) * c j ≤
      (∑ i ∈ s, v i ^ 2) * (∑ i ∈ s, c i ^ 2) := by
  rw [rankOne_quadForm_eq_sq]
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq s c v

/-! ### Normalized Jacobi polynomials $P_k^{(\alpha, 0)}$ on $[-1, 1]$ and $[0, 1]$ -/

section NormalizedJacobi

/-- Normalized Jacobi polynomial on $[-1, 1]$ with weight $((1 - x)/2)^\alpha$:
$\tilde P_k^{(\alpha, 0)}(x) = \sqrt{\frac{2k + \alpha + 1}{2}} P_k^{(\alpha, 0)}(x)$. -/
noncomputable def weightedJacobiPoly (α k : ℕ) : ℝ[X] :=
  C (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2)) * jacobiPoly ℝ (α : ℝ) 0 k

theorem weightedJacobiPoly_def (α k : ℕ) :
    weightedJacobiPoly α k =
      C (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2)) * jacobiPoly ℝ (α : ℝ) 0 k := by
  unfold weightedJacobiPoly; rfl

theorem natDegree_weightedJacobiPoly_le (α k : ℕ) :
    (weightedJacobiPoly α k).natDegree ≤ k := by
  rw [weightedJacobiPoly_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le ℝ (α : ℝ) 0 k)

@[simp]
theorem eval_neg_one_weightedJacobiPoly (α k : ℕ) :
    (weightedJacobiPoly α k).eval (-1) =
      (-1 : ℝ) ^ k * Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) := by
  rw [weightedJacobiPoly_def, eval_mul, eval_C, eval_neg_one_jacobiPoly]
  have hch : Ring.choose ((0 : ℝ) + k) k = 1 := by
    rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [hch, mul_one, mul_comm]

theorem integral_weightedJacobiPoly_mul (α k l : ℕ) :
    ∫ x in (-1 : ℝ)..1,
      ((1 - x) / 2) ^ α * (weightedJacobiPoly α k).eval x * (weightedJacobiPoly α l).eval x =
      if k = l then 1 else 0 := by
  have hα : (-1 : ℝ) < (α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) α]
  have hβ : (-1 : ℝ) < (0 : ℝ) := by norm_num
  have hpow : ∀ x : ℝ, ((1 - x) / 2) ^ α = (2 : ℝ)⁻¹ ^ α * (1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) :=
    fun x ↦ by
      rw [Real.rpow_natCast, Real.rpow_zero, mul_one, div_eq_mul_inv, mul_pow, mul_comm]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hnorm := integral_jacobiPoly_sq hα hβ k (Or.inr (by positivity))
    have hΓ : Real.Gamma ((k : ℝ) + 0 + 1) = (k.factorial : ℝ) := by
      rw [add_zero]; exact Real.Gamma_nat_eq_factorial k
    have hΓα : Real.Gamma ((k : ℝ) + (α : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hsimp : ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) * ((jacobiPoly ℝ (α : ℝ) 0 k).eval x) ^ 2 =
        2 ^ ((α : ℝ) + 1) / (2 * (k : ℝ) + (α : ℝ) + 1) := by
      rw [hnorm, add_zero, hΓ]
      have hadd : (k : ℝ) + (α : ℝ) + 0 + 1 = (k : ℝ) + (α : ℝ) + 1 := by ring
      have hden : 2 * (k : ℝ) + (α : ℝ) + 0 + 1 = 2 * (k : ℝ) + (α : ℝ) + 1 := by ring
      rw [hadd, hden]
      field_simp [hΓα, hfac]
    have hcast : ∀ x : ℝ,
        ((1 - x) / 2) ^ α * (weightedJacobiPoly α k).eval x * (weightedJacobiPoly α k).eval x =
        (((2 * k + α + 1 : ℕ) : ℝ) / 2 * (2 : ℝ)⁻¹ ^ α) *
          ((1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) * ((jacobiPoly ℝ (α : ℝ) 0 k).eval x) ^ 2) := by
      intro x
      rw [weightedJacobiPoly_def, eval_mul, eval_C, hpow x]
      have hsq : Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) *
          Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) = (((2 * k + α + 1 : ℕ) : ℝ) / 2) :=
        Real.mul_self_sqrt (by positivity)
      calc (2 : ℝ)⁻¹ ^ α * (1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) *
            (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) * (jacobiPoly ℝ (α : ℝ) 0 k).eval x) *
            (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) * (jacobiPoly ℝ (α : ℝ) 0 k).eval x)
          = (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) *
              Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ)⁻¹ ^ α *
              ((1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) *
                ((jacobiPoly ℝ (α : ℝ) 0 k).eval x) ^ 2) := by ring
        _ = _ := by rw [hsq]
    simp_rw [hcast, intervalIntegral.integral_const_mul, hsimp]
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]
    have h2α : (2 : ℝ) ^ α ≠ 0 := pow_ne_zero α two_ne_zero
    have hden : (2 * (k : ℝ) + (α : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [inv_pow]
    field_simp [h2α, hden]
  · simp only [hkl, ↓reduceIte]
    have hcast : ∀ x : ℝ,
        ((1 - x) / 2) ^ α * (weightedJacobiPoly α k).eval x * (weightedJacobiPoly α l).eval x =
        (Real.sqrt (((2 * k + α + 1 : ℕ) : ℝ) / 2) *
          Real.sqrt (((2 * l + α + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ α) *
          ((1 - x) ^ (α : ℝ) * (1 + x) ^ (0 : ℝ) *
            (jacobiPoly ℝ (α : ℝ) 0 k).eval x * (jacobiPoly ℝ (α : ℝ) 0 l).eval x) := by
      intro x
      rw [weightedJacobiPoly_def, weightedJacobiPoly_def, eval_mul, eval_mul, eval_C, eval_C,
        hpow x]
      ring
    simp_rw [hcast, intervalIntegral.integral_const_mul,
      integral_jacobiPoly_mul_eq_zero hα hβ hkl, mul_zero]

/-- Shifted orthonormal Jacobi polynomial on $[0, 1]$ with weight $(1 - t)^\alpha$:
$q_{\alpha, k}(t) = \sqrt{2k + \alpha + 1} \, P_k^{(\alpha, 0)}(2t - 1)$. -/
noncomputable def unitJacobiPoly (α k : ℕ) : ℝ[X] :=
  C (Real.sqrt ((2 * k + α + 1 : ℕ) : ℝ)) * (jacobiPoly ℝ (α : ℝ) 0 k).comp (C 2 * X - 1)

theorem unitJacobiPoly_def (α k : ℕ) :
    unitJacobiPoly α k =
      C (Real.sqrt ((2 * k + α + 1 : ℕ) : ℝ)) *
        (jacobiPoly ℝ (α : ℝ) 0 k).comp (C 2 * X - 1) := by
  unfold unitJacobiPoly; rfl

theorem natDegree_unitJacobiPoly_le (α k : ℕ) :
    (unitJacobiPoly α k).natDegree ≤ k := by
  rw [unitJacobiPoly_def]
  refine (natDegree_C_mul_le _ _).trans ?_
  calc ((jacobiPoly ℝ (α : ℝ) 0 k).comp (C 2 * X - 1)).natDegree
      ≤ (jacobiPoly ℝ (α : ℝ) 0 k).natDegree * (C (2 : ℝ) * X - 1).natDegree :=
          natDegree_comp_le
    _ ≤ k * 1 := by
          refine Nat.mul_le_mul (natDegree_jacobiPoly_le ℝ (α : ℝ) 0 k) ?_
          compute_degree!
    _ = k := mul_one k

@[simp]
theorem eval_zero_unitJacobiPoly (α k : ℕ) :
    (unitJacobiPoly α k).eval 0 =
      (-1 : ℝ) ^ k * Real.sqrt ((2 * k + α + 1 : ℕ) : ℝ) := by
  rw [unitJacobiPoly_def, eval_mul, eval_C, eval_comp]
  have h0 : (C (2 : ℝ) * X - 1).eval 0 = -1 := by simp
  rw [h0, eval_neg_one_jacobiPoly]
  have hch : Ring.choose ((0 : ℝ) + k) k = 1 := by
    rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [hch, mul_one, mul_comm]

theorem eval_unitJacobiPoly_eq_weighted (α k : ℕ) (t : ℝ) :
    (unitJacobiPoly α k).eval t =
      Real.sqrt 2 * (weightedJacobiPoly α k).eval (2 * t - 1) := by
  rw [unitJacobiPoly_def, weightedJacobiPoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C]
  have harg : (C (2 : ℝ) * X - 1).eval t = 2 * t - 1 := by simp
  rw [harg, Real.sqrt_div (by positivity), ← mul_assoc,
    mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]

theorem integral_unitJacobiPoly_mul (α k l : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      (1 - t) ^ α * (unitJacobiPoly α k).eval t * (unitJacobiPoly α l).eval t =
      if k = l then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hrew : ∀ t : ℝ,
      (1 - t) ^ α * (unitJacobiPoly α k).eval t * (unitJacobiPoly α l).eval t =
      2 * (((1 - (2 * t - 1)) / 2) ^ α *
        (weightedJacobiPoly α k).eval (2 * t - 1) *
        (weightedJacobiPoly α l).eval (2 * t - 1)) := by
    intro t
    rw [eval_unitJacobiPoly_eq_weighted, eval_unitJacobiPoly_eq_weighted]
    have h1 : (1 - (2 * t - 1)) / 2 = 1 - t := by ring
    rw [h1]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc (1 - t) ^ α * (Real.sqrt 2 * (weightedJacobiPoly α k).eval (2 * t - 1)) *
          (Real.sqrt 2 * (weightedJacobiPoly α l).eval (2 * t - 1))
        = (Real.sqrt 2 * Real.sqrt 2) * ((1 - t) ^ α *
            (weightedJacobiPoly α k).eval (2 * t - 1) *
            (weightedJacobiPoly α l).eval (2 * t - 1)) := by ring
      _ = _ := by rw [h2]
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun x ↦ ((1 - x) / 2) ^ α * (weightedJacobiPoly α k).eval x * (weightedJacobiPoly α l).eval x)
    (a := (0 : ℝ)) (b := 1) (c := 2) (d := 1) (by norm_num)
  norm_num at hsub
  rw [hsub, ← mul_assoc]
  norm_num
  exact integral_weightedJacobiPoly_mul α k l

end NormalizedJacobi

end Papers.arxiv_2512_14570
