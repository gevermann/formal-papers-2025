module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2507_11944.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Examples, Discrete Data Approximation, Spectral Tikhonov/GCV, and Givens QR

Formalization of the integral-operator reductions (Examples 1.1–1.3), piecewise-constant discrete
data approximation (Section 3, Table 1), spectral Tikhonov decomposition and GCV analysis
including a counterexample to the literal squared-eigenvalue denominator formula (Section 4.1),
Givens QR / LSQR recursion correctness for Algorithm 2 (Section 4.2), and an explicit non-vacuity
witness on a nontrivial continuous feature family. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_11944

open MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Illustrative Examples (Examples 1.1–1.3) -/

/-- Integral-operator reduction by change of variables `s = x - y`. -/
theorem example_integralOperator {φ u : ℝ → ℝ}
    (hφ : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → φ t = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in Set.Icc (-1 : ℝ) 2, φ (x - y) * u y =
      ∫ s in Set.Icc (0 : ℝ) 1, φ s * u (x - s) := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_sub_left_eq_self _ volume x]
  congr 1; ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have hxs : x - s ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.1]⟩
    simp [hs, hxs]
  · by_cases hxs : x - s ∈ Set.Icc (-1 : ℝ) 2 <;> simp [hxs, hs, hφ s hs]

/-- Nonlocal-operator reduction folding `[-1, 1]` onto `[0, 1]`. -/
theorem example_nonlocalOperator {φ u : ℝ → ℝ} {x : ℝ}
    (hpos : IntegrableOn (fun s ↦ φ s * (u (x + s) - u x)) (Set.Icc (0 : ℝ) 1))
    (hneg : IntegrableOn (fun s ↦ φ s * (u (x - s) - u x)) (Set.Icc (0 : ℝ) 1)) :
    ∫ x' in Set.Icc (-1 : ℝ) 1, φ |x'| * (u (x + x') - u x) =
      ∫ s in Set.Icc (0 : ℝ) 1, φ s * (u (x + s) + u (x - s) - 2 * u x) := by
  have hunion : Set.Icc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
    exact ⟨fun h ↦ (lt_or_ge t 0).imp (fun ht ↦ ⟨h.1, ht⟩) (fun ht ↦ ⟨ht, h.2⟩),
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩) (fun ⟨a, b⟩ ↦ ⟨by linarith, b⟩)⟩
  have hneg_ind : (Set.Icc (-1 : ℝ) 0).indicator (fun x' ↦ φ |x'| * (u (x + x') - u x)) =
      fun x' ↦ (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ φ s * (u (x - s) - u x)) (-x') := by
    ext x'; by_cases hx' : x' ∈ Set.Icc (-1 : ℝ) 0
    · have hnx : -x' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
      simp [hx', hnx, abs_of_nonpos hx'.2, sub_eq_add_neg]
    · have hnx : -x' ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx' ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hx', hnx]
  have hint_pos : IntegrableOn (fun x' ↦ φ |x'| * (u (x + x') - u x)) (Set.Icc (0 : ℝ) 1) :=
    hpos.congr_fun (fun s hs ↦ by simp [abs_of_nonneg hs.1]) measurableSet_Icc
  have hint_neg : IntegrableOn (fun x' ↦ φ |x'| * (u (x + x') - u x)) (Set.Ico (-1 : ℝ) 0) :=
    IntegrableOn.congr_set_ae ((integrable_indicator_iff measurableSet_Icc).mp
      (hneg_ind ▸ ((integrable_indicator_iff measurableSet_Icc).mpr hneg).comp_neg)) Ico_ae_eq_Icc
  have hdisj : Disjoint (Set.Ico (-1 : ℝ) 0) (Set.Icc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hpos_eq : ∫ x' in Set.Icc (0 : ℝ) 1, φ |x'| * (u (x + x') - u x) =
      ∫ s in Set.Icc (0 : ℝ) 1, φ s * (u (x + s) - u x) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [abs_of_nonneg hs.1]
  rw [hunion, setIntegral_union hdisj
    measurableSet_Icc hint_neg hint_pos, setIntegral_congr_set Ico_ae_eq_Icc,
    ← integral_indicator measurableSet_Icc, hneg_ind, MeasureTheory.integral_neg_eq_self,
    integral_indicator measurableSet_Icc, hpos_eq, ← integral_add hneg hpos]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring

/-- Aggregation-operator reduction folding `ℝ` onto `[0, 1]` via odd symmetry of `x' / |x'|`. -/
theorem example_aggregationOperator {φ h : ℝ → ℝ}
    (hφ : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → φ t = 0)
    (hpos : IntegrableOn (fun s ↦ φ s * h s) (Set.Icc (0 : ℝ) 1))
    (hneg : IntegrableOn (fun s ↦ φ s * h (-s)) (Set.Icc (0 : ℝ) 1)) :
    ∫ x' : ℝ, φ |x'| * (x' / |x'|) * h x' =
      ∫ s in Set.Icc (0 : ℝ) 1, φ s * (h s - h (-s)) := by
  have hdecomp : (fun x' : ℝ ↦ φ |x'| * (x' / |x'|) * h x') =
      (fun x' ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ φ s * h s) x' +
        -((Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ φ s * h (-s)) (-x'))) := by
    ext x'; rcases lt_trichotomy x' 0 with hx | rfl | hx
    · have h1 : x' ∉ Set.Ioc (0 : ℝ) 1 := fun hm ↦ not_lt.mpr hm.1.le hx
      rw [Set.indicator_of_notMem h1, zero_add]; by_cases hm : -x' ∈ Set.Ioc (0 : ℝ) 1
      · have habs : |x'| = -x' := abs_of_neg hx
        rw [show x' / |x'| = -1 by rw [habs, div_eq_iff (neg_ne_zero.mpr hx.ne)]; ring,
          habs, Set.indicator_of_mem hm, neg_neg]; ring
      · simp [hm, hφ |x'| fun hc ↦ by rw [abs_of_neg hx] at hc; exact hm ⟨neg_pos.mpr hx, hc.2⟩]
    · simp
    · have h1 : -x' ∉ Set.Ioc (0 : ℝ) 1 := fun hm ↦ not_lt.mpr hm.1.le (neg_lt_zero.mpr hx)
      rw [Set.indicator_of_notMem h1, neg_zero, add_zero]; by_cases hm : x' ∈ Set.Ioc (0 : ℝ) 1
      · have habs : |x'| = x' := abs_of_pos hx
        rw [show x' / |x'| = 1 by rw [habs, div_self hx.ne'], habs, Set.indicator_of_mem hm]; ring
      · simp [hm, hφ |x'| fun hc ↦ by rw [abs_of_pos hx] at hc; exact hm ⟨hx, hc.2⟩]
  have hint1 : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ φ s * h s)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hpos.congr_set_ae Ioc_ae_eq_Icc)
  have hint2 : Integrable (fun x' ↦ -((Set.Ioc (0 : ℝ) 1).indicator
      (fun s ↦ φ s * h (-s)) (-x'))) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hneg.congr_set_ae Ioc_ae_eq_Icc)).comp_neg.neg
  rw [hdecomp, integral_add hint1 hint2, integral_neg, MeasureTheory.integral_neg_eq_self,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← sub_eq_add_neg, ← integral_sub hpos hneg]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring

/-! ### 2. Section 3: Discrete Data Approximation (Table 1) -/

section DiscreteApproximation

variable {n₀ J n_s : ℕ}

/-- Uniform half-open mesh interval `I_l = (l / n_s, (l + 1) / n_s]`. -/
noncomputable def meshInterval (n_s : ℕ) (l : Fin n_s) : Set ℝ :=
  Set.Ioc ((l : ℝ) / (n_s : ℝ)) (((l : ℕ) + 1 : ℝ) / (n_s : ℝ))
/-- Definitional expansion of `meshInterval`. -/
theorem meshInterval_def (n_s : ℕ) (l : Fin n_s) :
    meshInterval n_s l = Set.Ioc ((l : ℝ) / (n_s : ℝ)) (((l : ℕ) + 1 : ℝ) / (n_s : ℝ)) := by rfl

private theorem meshInterval_subset_Icc [NeZero n_s] (l : Fin n_s) :
    meshInterval n_s l ⊆ Set.Icc (0 : ℝ) 1 := fun _ hs ↦ by
  rw [meshInterval_def] at hs
  have hns : (0 : ℝ) < (n_s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n_s))
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hns.le) hs.1.le,
    le_trans hs.2 ((div_le_one hns).mpr (by exact_mod_cast Nat.succ_le_of_lt l.2))⟩

private theorem disjoint_meshInterval {l l' : Fin n_s} (h : l ≠ l') :
    Disjoint (meshInterval n_s l) (meshInterval n_s l') := by
  rw [Set.disjoint_left]; intro s hs hs'; rw [meshInterval_def] at hs hs'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · linarith [hs.2, hs'.1, div_le_div_of_nonneg_right
      (show ((l : ℕ) + 1 : ℝ) ≤ (l' : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt)
      (Nat.cast_nonneg n_s)]
  · linarith [hs'.2, hs.1, div_le_div_of_nonneg_right
      (show ((l' : ℕ) + 1 : ℝ) ≤ (l : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt)
      (Nat.cast_nonneg n_s)]

variable (G_mat : Matrix (Fin n₀ × Fin J) (Fin n_s) ℝ)

/-- Piecewise-constant approximation `ĝ_{kj}(s) = ∑_l g_{kjl} 1_{I_l}(s)`. -/
noncomputable def piecewiseConstData (k : Fin n₀) (j : Fin J) (s : ℝ) : ℝ :=
  ∑ l : Fin n_s, (meshInterval n_s l).indicator (fun _ ↦ G_mat (k, j) l) s
/-- Definitional expansion of `piecewiseConstData`. -/
theorem piecewiseConstData_def (k : Fin n₀) (j : Fin J) (s : ℝ) :
    piecewiseConstData G_mat k j s =
      ∑ l : Fin n_s, (meshInterval n_s l).indicator (fun _ ↦ G_mat (k, j) l) s := by rfl

/-- Pointwise evaluation of `piecewiseConstData` on a mesh cell `I_l`. -/
theorem piecewiseConstData_apply_of_mem (k : Fin n₀) (j : Fin J) {l : Fin n_s} {s : ℝ}
    (hs : s ∈ meshInterval n_s l) : piecewiseConstData G_mat k j s = G_mat (k, j) l := by
  rw [piecewiseConstData_def, Finset.sum_eq_single l]
  · exact Set.indicator_of_mem hs _
  · exact fun _ _ hl' ↦ Set.indicator_of_notMem
      (fun hs' ↦ Set.disjoint_left.mp (disjoint_meshInterval hl'.symm) hs hs') _
  · exact fun h ↦ absurd (Finset.mem_univ l) h

private theorem abs_piecewiseConstData_eq (k : Fin n₀) (j : Fin J) (s : ℝ) :
    |piecewiseConstData G_mat k j s| =
      ∑ l : Fin n_s, (meshInterval n_s l).indicator (fun _ ↦ |G_mat (k, j) l|) s := by
  by_cases hex : ∃ l : Fin n_s, s ∈ meshInterval n_s l
  · obtain ⟨l, hl⟩ := hex
    rw [piecewiseConstData_apply_of_mem G_mat k j hl, Finset.sum_eq_single l]
    · simp [hl]
    · exact fun _ _ hl' ↦ Set.indicator_of_notMem
        (fun hs' ↦ Set.disjoint_left.mp (disjoint_meshInterval hl'.symm) hl hs') _
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  · push Not at hex
    rw [piecewiseConstData_def, Finset.sum_eq_zero fun l _ ↦ Set.indicator_of_notMem (hex l) _,
      abs_zero, Finset.sum_eq_zero fun l _ ↦ Set.indicator_of_notMem (hex l) _]

/-- Piecewise-constant feature data satisfy Assumption 1 (`IsUniformlyBounded`). -/
theorem piecewiseConstData_isUniformlyBounded :
    IsUniformlyBounded (piecewiseConstData G_mat) := by
  rw [isUniformlyBounded_iff]
  refine ⟨fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc,
    ∑ p : Fin n₀ × Fin J, ∑ l : Fin n_s, |G_mat p l|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k j s _ ↦ ?_⟩
  rw [abs_piecewiseConstData_eq]
  exact (Finset.sum_le_sum fun l _ ↦ by by_cases hl : s ∈ meshInterval n_s l <;> simp [hl]).trans
    (Finset.single_le_sum (f := fun p ↦ ∑ l : Fin n_s, |G_mat p l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (k, j)))

/-- Discrete normalization constant `Z_D`. -/
noncomputable def discreteZ : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ p : Fin n₀ × Fin J, ∑ l : Fin n_s, |G_mat p l| * (1 / (n_s : ℝ))
/-- Definitional expansion of `discreteZ`. -/
theorem discreteZ_def : discreteZ G_mat =
    (1 / ((n₀ : ℝ) * (J : ℝ))) *
      ∑ p : Fin n₀ × Fin J, ∑ l : Fin n_s, |G_mat p l| * (1 / (n_s : ℝ)) := by rfl

/-- Discrete exploration density vector `ρ_D`. -/
noncomputable def discreteRho (l : Fin n_s) : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ) * discreteZ G_mat)) * ∑ p : Fin n₀ × Fin J, |G_mat p l|
/-- Definitional expansion of `discreteRho`. -/
theorem discreteRho_def (l : Fin n_s) : discreteRho G_mat l =
    (1 / ((n₀ : ℝ) * (J : ℝ) * discreteZ G_mat)) * ∑ p : Fin n₀ × Fin J, |G_mat p l| := by rfl

/-- Discrete unnormalized covariance matrix `G_D = (1 / (n₀ J)) gᵀ g`. -/
noncomputable def discreteRawKernelMatrix : Matrix (Fin n_s) (Fin n_s) ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) • (G_matᵀ * G_mat)
/-- Definitional expansion of `discreteRawKernelMatrix`. -/
theorem discreteRawKernelMatrix_def :
    discreteRawKernelMatrix G_mat = (1 / ((n₀ : ℝ) * (J : ℝ))) • (G_matᵀ * G_mat) := by rfl

/-- Discrete automatic reproducing kernel matrix `Ḡ_D`. -/
noncomputable def discreteAutoKernelMatrix : Matrix (Fin n_s) (Fin n_s) ℝ :=
  Matrix.of fun l l' ↦ if 0 < discreteRho G_mat l * discreteRho G_mat l' then
    discreteRawKernelMatrix G_mat l l' / (discreteRho G_mat l * discreteRho G_mat l') else 0
/-- Definitional expansion of `discreteAutoKernelMatrix`. -/
theorem discreteAutoKernelMatrix_def : discreteAutoKernelMatrix G_mat =
    Matrix.of fun l l' ↦ if 0 < discreteRho G_mat l * discreteRho G_mat l' then
      discreteRawKernelMatrix G_mat l l' / (discreteRho G_mat l * discreteRho G_mat l') else 0 := by
  rfl

/-- Discrete automatic basis matrix `ξ = (1 / n_s) g Ḡ_D`. -/
noncomputable def discreteAutoBasisMatrix : Matrix (Fin n₀ × Fin J) (Fin n_s) ℝ :=
  (1 / (n_s : ℝ)) • (G_mat * discreteAutoKernelMatrix G_mat)
/-- Definitional expansion of `discreteAutoBasisMatrix`. -/
theorem discreteAutoBasisMatrix_def :
    discreteAutoBasisMatrix G_mat = (1 / (n_s : ℝ)) • (G_mat * discreteAutoKernelMatrix G_mat) := by
  rfl

/-- Discrete Gram matrix `Σ_D = (1 / n_s) g ξᵀ`. -/
noncomputable def discreteGramMatrix : Matrix (Fin n₀ × Fin J) (Fin n₀ × Fin J) ℝ :=
  (1 / (n_s : ℝ)) • (G_mat * (discreteAutoBasisMatrix G_mat)ᵀ)
/-- Definitional expansion of `discreteGramMatrix`. -/
theorem discreteGramMatrix_def :
    discreteGramMatrix G_mat = (1 / (n_s : ℝ)) • (G_mat * (discreteAutoBasisMatrix G_mat)ᵀ) := by
  rfl

/-- Exact correspondence between continuous `normalizationConst` and discrete `discreteZ`. -/
theorem normalizationConst_piecewiseConstData [NeZero n_s] :
    normalizationConst (piecewiseConstData G_mat) = discreteZ G_mat := by
  have hns : (0 : ℝ) < (n_s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n_s))
  rw [normalizationConst_def, discreteZ_def, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmeas : ∀ l : Fin n_s, MeasurableSet (meshInterval n_s l) := fun _ ↦ measurableSet_Ioc
  have hint : ∀ l : Fin n_s, IntegrableOn
      ((meshInterval n_s l).indicator fun _ ↦ |G_mat (k, j) l|) (Set.Icc (0 : ℝ) 1) := fun l ↦ by
    rw [IntegrableOn, integrable_indicator_iff (hmeas l), IntegrableOn,
      Measure.restrict_restrict (hmeas l), Set.inter_eq_left.mpr (meshInterval_subset_Icc l)]
    exact integrableOn_const (by rw [meshInterval_def]; exact measure_Ioc_lt_top.ne)
  simp_rw [abs_piecewiseConstData_eq]; rw [integral_finsetSum _ fun l _ ↦ hint l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [setIntegral_indicator (hmeas l), Set.inter_eq_right.mpr (meshInterval_subset_Icc l),
    setIntegral_const, smul_eq_mul, meshInterval_def,
    Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hns.le),
    ← sub_div, mul_comm]; ring

/-- Exact correspondence between `explorationDensity` and `discreteRho` on each mesh cell. -/
theorem explorationDensity_piecewiseConstData [NeZero n_s] {l : Fin n_s} {s : ℝ}
    (hs : s ∈ meshInterval n_s l) :
    explorationDensity (piecewiseConstData G_mat) s = discreteRho G_mat l := by
  rw [explorationDensity_def, discreteRho_def, normalizationConst_piecewiseConstData,
    Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [piecewiseConstData_apply_of_mem G_mat k j hs]

/-- Exact correspondence between `autoKernel` and `discreteAutoKernelMatrix` on mesh cells. -/
theorem autoKernel_piecewiseConstData [NeZero n_s] {l l' : Fin n_s} {s s' : ℝ}
    (hs : s ∈ meshInterval n_s l) (hs' : s' ∈ meshInterval n_s l') :
    autoKernel (piecewiseConstData G_mat) s s' = discreteAutoKernelMatrix G_mat l l' := by
  rw [autoKernel_def, discreteAutoKernelMatrix_def, Matrix.of_apply,
    explorationDensity_piecewiseConstData G_mat hs,
    explorationDensity_piecewiseConstData G_mat hs']
  have hraw : rawKernel (piecewiseConstData G_mat) s s' = discreteRawKernelMatrix G_mat l l' := by
    rw [rawKernel_def, discreteRawKernelMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [piecewiseConstData_apply_of_mem G_mat k j hs,
        piecewiseConstData_apply_of_mem G_mat k j hs', Matrix.transpose_apply]
  rw [hraw]

private noncomputable def discreteNormalizedMat : Matrix (Fin n₀ × Fin J) (Fin n_s) ℝ :=
  Matrix.of fun p l ↦ if 0 < discreteRho G_mat l then G_mat p l / discreteRho G_mat l else 0

private theorem discreteGramMatrix_eq_factor :
    discreteGramMatrix G_mat = ((1 / (n_s : ℝ)) ^ 2 * (1 / ((n₀ : ℝ) * (J : ℝ)))) •
      ((G_mat * (discreteNormalizedMat G_mat)ᵀ) * (G_mat * (discreteNormalizedMat G_mat)ᵀ)ᵀ) := by
  have hrho_nn : ∀ l, 0 ≤ discreteRho G_mat l := fun l ↦
    have : 0 ≤ discreteZ G_mat := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hGbar : discreteAutoKernelMatrix G_mat = (1 / ((n₀ : ℝ) * (J : ℝ))) •
      ((discreteNormalizedMat G_mat)ᵀ * discreteNormalizedMat G_mat) := by
    ext l l'; rw [discreteAutoKernelMatrix_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    by_cases hl : 0 < discreteRho G_mat l
    · by_cases hl' : 0 < discreteRho G_mat l'
      · rw [ite_eq_left (mul_pos hl hl'), discreteRawKernelMatrix_def, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, mul_div_assoc, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
          simp [discreteNormalizedMat, hl, hl', div_mul_div_comm]
      · rw [ite_eq_right (by simp [le_antisymm (not_lt.mp hl') (hrho_nn l')])]
        simp [discreteNormalizedMat, hl']
    · rw [ite_eq_right (by simp [le_antisymm (not_lt.mp hl) (hrho_nn l)])]
      simp [discreteNormalizedMat, hl]
  rw [discreteGramMatrix_def, discreteAutoBasisMatrix_def, hGbar]
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring

/-- The discrete Gram matrix `Σ_D` is symmetric. -/
theorem discreteGramMatrix_isSymm : (discreteGramMatrix G_mat).IsSymm := by
  rw [discreteGramMatrix_eq_factor, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The discrete Gram matrix `Σ_D` is positive semidefinite. -/
theorem discreteGramMatrix_posSemidef : (discreteGramMatrix G_mat).PosSemidef := by
  rw [discreteGramMatrix_eq_factor]
  exact (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (G_mat * (discreteNormalizedMat G_mat)ᵀ)ᵀ :
      ((G_mat * (discreteNormalizedMat G_mat)ᵀ) *
        (G_mat * (discreteNormalizedMat G_mat)ᵀ)ᵀ).PosSemidef).smul (by positivity)

/-- Rank bound: `rank(Σ_D) ≤ n_s`. -/
theorem rank_discreteGramMatrix_le : (discreteGramMatrix G_mat).rank ≤ n_s := by
  rw [discreteGramMatrix_def, ← Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using Matrix.rank_le_card_width ((1 / (n_s : ℝ)) • G_mat))

/-- When `n_s < n₀ J`, the discrete Gram matrix `Σ_D` is singular (`det Σ_D = 0`). -/
theorem det_discreteGramMatrix_eq_zero_of_lt (h : n_s < n₀ * J) :
    (discreteGramMatrix G_mat).det = 0 := by
  by_contra hdet
  have hrank := Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle := rank_discreteGramMatrix_le G_mat
  rw [hrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle; omega

end DiscreteApproximation

/-! ### 3. Section 4.1: Spectral Tikhonov Decomposition, Eq. (24), and GCV Formula -/

section SpectralTikhonovAndGCV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral Tikhonov operator matrix `S_{D,μ} = (S^2 + μ S)^† S`. -/
noncomputable def spectralTikhonovMatrix (S : Matrix ι ι ℝ) (μ : ℝ) : Matrix ι ι ℝ :=
  (S ^ 2 + μ • S).hermitianPseudoInverse * S
/-- Definitional expansion of `spectralTikhonovMatrix`. -/
theorem spectralTikhonovMatrix_def (S : Matrix ι ι ℝ) (μ : ℝ) :
    spectralTikhonovMatrix S μ = (S ^ 2 + μ • S).hermitianPseudoInverse * S := by rfl

private theorem spectral_unitary_props {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    let U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S = U * Matrix.diagonal hS.isHermitian.eigenvalues * Uᵀ :=
  ⟨by have h := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
      rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h,
   by have h := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h,
   by simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Matrix.mul_assoc] using hS.isHermitian.spectral_theorem⟩

private theorem spectral_conj_mul {U : Matrix ι ι ℝ} (hUtU : Uᵀ * U = 1) (f g : ι → ℝ) :
    (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
  calc U * Matrix.diagonal f * Uᵀ * (U * Matrix.diagonal g * Uᵀ)
      = U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private theorem spectralTikhonovMatrix_eq_conj_diagonal {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    let U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    let ev := hS.isHermitian.eigenvalues
    spectralTikhonovMatrix S μ =
      U * Matrix.diagonal (fun i ↦ if 0 < ev i then (ev i + μ)⁻¹ else 0) * Uᵀ := by
  intro U ev; obtain ⟨_, hUtU, hS_eq⟩ := spectral_unitary_props hS
  have hS_eq' : S = U * Matrix.diagonal ev * Uᵀ := hS_eq
  set a : ι → ℝ := fun i ↦ ev i ^ 2 + μ * ev i
  set d : ι → ℝ := fun i ↦ if 0 < ev i then (ev i ^ 2 + μ * ev i)⁻¹ else 0
  have hA_eq : S ^ 2 + μ • S = U * Matrix.diagonal a * Uᵀ := by
    have hsq : S ^ 2 = U * Matrix.diagonal (fun i ↦ ev i ^ 2) * Uᵀ := by
      rw [sq]; conv_lhs => rw [hS_eq']
      rw [spectral_conj_mul hUtU]
      exact congrArg (fun M ↦ U * M * Uᵀ) (congrArg Matrix.diagonal (funext fun _ ↦ by ring))
    have hsm : μ • S = U * Matrix.diagonal (fun i ↦ μ * ev i) * Uᵀ := by
      conv_lhs => rw [hS_eq']
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]; refine congrArg (fun M ↦ U * M * Uᵀ) ?_
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hsq, hsm, ← Matrix.add_mul, ← Matrix.mul_add]; refine congrArg (fun M ↦ U * M * Uᵀ) ?_
    ext i j; by_cases hij : i = j <;> simp [a, Matrix.diagonal, hij]
  have hsymm : ∀ f : ι → ℝ, (U * Matrix.diagonal f * Uᵀ).IsHermitian := fun _ ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hpinv : U * Matrix.diagonal d * Uᵀ = (S ^ 2 + μ • S).hermitianPseudoInverse := by
    refine Matrix.eq_hermitianPseudoInverse_of_penrose (hA_eq ▸ hsymm a) ?_ ?_
      (by rw [hA_eq, spectral_conj_mul hUtU]; exact hsymm _)
      (by rw [hA_eq, spectral_conj_mul hUtU]; exact hsymm _)
    · rw [hA_eq, spectral_conj_mul hUtU, spectral_conj_mul hUtU]
      refine congrArg (fun M ↦ U * M * Uᵀ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
      by_cases hi : 0 < ev i
      · dsimp [d]; rw [ite_eq_left hi, show ev i ^ 2 + μ * ev i = a i from rfl,
          mul_inv_cancel₀ (by dsimp [a]; positivity), one_mul]
      · simp [a, d, le_antisymm (not_lt.mp hi) (hS.eigenvalues_nonneg i)]
    · rw [hA_eq, spectral_conj_mul hUtU, spectral_conj_mul hUtU]
      refine congrArg (fun M ↦ U * M * Uᵀ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
      by_cases hi : 0 < ev i
      · dsimp [d]; rw [ite_eq_left hi, show ev i ^ 2 + μ * ev i = a i from rfl,
          inv_mul_cancel₀ (by dsimp [a]; positivity), one_mul]
      · simp [d, hi]
  rw [spectralTikhonovMatrix_def, ← hpinv]; conv_lhs => rhs; rw [hS_eq']
  rw [spectral_conj_mul hUtU]
  refine congrArg (fun M ↦ U * M * Uᵀ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  by_cases hi : 0 < ev i
  · dsimp [d]; rw [ite_eq_left hi, ite_eq_left hi]
    field_simp [hi.ne', (by positivity : ev i + μ ≠ 0)]
  · dsimp [d]; rw [ite_eq_right hi, ite_eq_right hi, zero_mul]

private theorem conj_diagonal_toEuclideanLin_apply {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (d : ι → ℝ) (b : EuclideanSpace ℝ ι) :
    let U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    let u := hS.isHermitian.eigenvectorBasis
    (U * Matrix.diagonal d * Uᵀ).toEuclideanLin b = ∑ i : ι, (d i * ⟪u i, b⟫_ℝ) • u i := by
  intro U u
  have hcol : ∀ i j : ι, U j i = (u i).ofLp j := fun _ _ ↦ rfl
  have hUtb : ∀ i : ι, (Uᵀ *ᵥ b.ofLp) i = ⟪u i, b⟫_ℝ := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [U, u, Matrix.transpose_apply, mul_comm]
  ext j
  change ((U * Matrix.diagonal d * Uᵀ) *ᵥ b.ofLp) j = (∑ i : ι, (d i * ⟪u i, b⟫_ℝ) • u i).ofLp j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_diagonal, hUtb i, PiLp.smul_apply, smul_eq_mul, hcol]; ring

/-- Spectral expansion of the Tikhonov estimator `S_{D,μ} b` in the eigenbasis of `S`. -/
theorem spectralTikhonovMatrix_toEuclideanLin_eq_sum {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : 0 < μ) :
    (spectralTikhonovMatrix S μ).toEuclideanLin b =
      ∑ i : ι,
        (if 0 < hS.isHermitian.eigenvalues i then
          ⟪hS.isHermitian.eigenvectorBasis i, b⟫_ℝ / (hS.isHermitian.eigenvalues i + μ)
        else 0) • hS.isHermitian.eigenvectorBasis i := by
  rw [spectralTikhonovMatrix_eq_conj_diagonal hS hμ, conj_diagonal_toEuclideanLin_apply hS]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : 0 < hS.isHermitian.eigenvalues i <;> simp [hi, div_eq_inv_mul]

/-- Equivalence of the reduced Tikhonov objective under `y_i = z_i / √λ_i` (eq. (24)). -/
theorem reducedTikhonov_equiv {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ ι) (μ : ℝ)
    (z : {i : ι // 0 < hS.isHermitian.eigenvalues i} → ℝ) :
    let u := hS.isHermitian.eigenvectorBasis; let ev := hS.isHermitian.eigenvalues
    let y : {i : ι // 0 < ev i} → ℝ := fun i ↦ z i / Real.sqrt (ev i.1)
    let c : EuclideanSpace ℝ ι := ∑ i : {i : ι // 0 < ev i}, y i • u i.1
    ‖S.toEuclideanLin c - b‖ ^ 2 + μ * ⟪c, S.toEuclideanLin c⟫_ℝ =
      ‖(∑ i : {i : ι // 0 < ev i}, (Real.sqrt (ev i.1) * z i) • u i.1) - b‖ ^ 2 +
        μ * ∑ i : {i : ι // 0 < ev i}, (z i) ^ 2 := by
  intro u ev y c
  have hSu : ∀ i : ι, S.toEuclideanLin (u i) = ev i • u i := fun i ↦
    PiLp.ext fun j ↦ congrFun (hS.isHermitian.mulVec_eigenvectorBasis i) j
  have hSc : S.toEuclideanLin c =
      ∑ i : {i : ι // 0 < ev i}, (Real.sqrt (ev i.1) * z i) • u i.1 := by
    simp only [c, map_sum, map_smul, hSu, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • u i.1) (by
      dsimp [y]; field_simp [(Real.sqrt_pos.mpr i.2).ne']; rw [Real.sq_sqrt i.2.le])
  have hinner : ⟪c, S.toEuclideanLin c⟫_ℝ = ∑ i : {i : ι // 0 < ev i}, (z i) ^ 2 := by
    rw [hSc]; simp only [c, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, u.orthonormal.1 i.1, one_pow, mul_one]
      dsimp [y]; field_simp [(Real.sqrt_pos.mpr i.2).ne']
    · exact fun _ _ hji ↦ by rw [u.orthonormal.2 (fun h ↦ hji (Subtype.ext h)), mul_zero, mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hinner, hSc]

/-- Generalized cross-validation (GCV) score for the Tikhonov estimator. -/
noncomputable def gcvValue (S : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (μ : ℝ) : ℝ :=
  ‖((1 : Matrix ι ι ℝ) - S * spectralTikhonovMatrix S μ).toEuclideanLin b‖ ^ 2 /
    (((1 : Matrix ι ι ℝ) - S * spectralTikhonovMatrix S μ).trace) ^ 2
/-- Definitional expansion of `gcvValue`. -/
theorem gcvValue_def (S : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (μ : ℝ) :
    gcvValue S b μ =
      ‖((1 : Matrix ι ι ℝ) - S * spectralTikhonovMatrix S μ).toEuclideanLin b‖ ^ 2 /
        (((1 : Matrix ι ι ℝ) - S * spectralTikhonovMatrix S μ).trace) ^ 2 := by rfl

/-- Repaired spectral GCV formula with linear denominator `λ_i + μ` (instead of `λ_i^2 + μ`). -/
theorem gcvValue_eq_spectral_repaired {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : 0 < μ) :
    let u := hS.isHermitian.eigenvectorBasis; let ev := hS.isHermitian.eigenvalues
    gcvValue S b μ =
      (∑ i : ι, (if 0 < ev i then (μ * ⟪u i, b⟫_ℝ / (ev i + μ)) ^ 2 else ⟪u i, b⟫_ℝ ^ 2)) /
        (∑ i : ι, if 0 < ev i then μ / (ev i + μ) else (1 : ℝ)) ^ 2 := by
  intro u ev; let U : Matrix ι ι ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨hUU, hUtU, hS_eq⟩ := spectral_unitary_props hS
  have hS_eq' : S = U * Matrix.diagonal ev * Uᵀ := hS_eq
  set w : ι → ℝ := fun i ↦ if 0 < ev i then μ / (ev i + μ) else 1
  have hIsub : (1 : Matrix ι ι ℝ) - S * spectralTikhonovMatrix S μ =
      U * Matrix.diagonal w * Uᵀ := by
    rw [spectralTikhonovMatrix_eq_conj_diagonal hS hμ]
    conv_lhs => rhs; lhs; rw [hS_eq']
    rw [spectral_conj_mul hUtU,
      show (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU], ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine congrArg (fun M ↦ U * M * Uᵀ) ?_
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      change 1 - ev i * (if 0 < ev i then (ev i + μ)⁻¹ else 0) = w i; dsimp only [w]
      by_cases hi : 0 < ev i
      · rw [ite_eq_left hi, ite_eq_left hi]; field_simp [(by positivity : ev i + μ ≠ 0)]; ring
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, sub_zero]
    · simp [hij]
  rw [gcvValue_def, hIsub, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  congr 1; rw [conj_diagonal_toEuclideanLin_apply hS w b, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      u.orthonormal.1 i, one_pow, mul_one, ← sq]
    change (w i * ⟪u i, b⟫_ℝ) ^ 2 = _; dsimp only [w]
    by_cases hi : 0 < ev i
    · rw [ite_eq_left hi, ite_eq_left hi]; ring
    · rw [ite_eq_right hi, ite_eq_right hi, one_mul]
  · exact fun _ _ hji ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, u.orthonormal.2 hji.symm, mul_zero, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Literal squared-eigenvalue GCV formula printed in Section 4.1 (with `λ_i^2 + μ`). -/
noncomputable def gcvLiteralPaperFormula {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ ι) (μ : ℝ) : ℝ :=
  let u := hS.isHermitian.eigenvectorBasis; let ev := hS.isHermitian.eigenvalues
  (∑ i : ι, (if 0 < ev i then (μ * ⟪u i, b⟫_ℝ / (ev i ^ 2 + μ)) ^ 2 else ⟪u i, b⟫_ℝ ^ 2)) /
    (∑ i : ι, if 0 < ev i then μ / (ev i ^ 2 + μ) else (1 : ℝ)) ^ 2

/-- Counterexample showing the literal squared-eigenvalue GCV formula differs from `gcvValue`. -/
theorem gcv_literal_formula_counterexample :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (b : EuclideanSpace ℝ (Fin 2)),
      S = Matrix.diagonal ![2, 0] ∧ b = EuclideanSpace.single 0 1 ∧
      gcvValue S b 2 = 1 / 9 ∧ gcvLiteralPaperFormula hS b 2 = 1 / 16 ∧
      gcvValue S b 2 ≠ gcvLiteralPaperFormula hS b 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ev := hS.isHermitian.eigenvalues; let u := hS.isHermitian.eigenvectorBasis
  have hev_dich : ∀ i : Fin 2,
      (ev i = 2 ∧ ⟪u i, b⟫_ℝ ^ 2 = 1) ∨ (ev i = 0 ∧ ⟪u i, b⟫_ℝ = 0) := fun i ↦ by
    have hmul := hS.isHermitian.mulVec_eigenvectorBasis i
    have h0 : 2 * u i 0 = ev i * u i 0 := by simpa [S, Matrix.mulVec_diagonal] using congrFun hmul 0
    have h1 : 0 = ev i * u i 1 := by simpa [S, Matrix.mulVec_diagonal] using congrFun hmul 1
    have hnorm : u i 0 ^ 2 + u i 1 ^ 2 = 1 := by
      have hn : ‖u i‖ ^ 2 = 1 := by rw [u.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Fin.sum_univ_two] using hn
    have hinner : ⟪u i, b⟫_ℝ = u i 0 := by simp [b, EuclideanSpace.inner_single_right]
    by_cases hu0 : u i 0 = 0
    · exact Or.inr ⟨(mul_eq_zero.mp h1.symm).resolve_right
        (fun h ↦ by rw [hu0, h] at hnorm; norm_num at hnorm), by rw [hinner, hu0]⟩
    · have hev2 : ev i = 2 := mul_right_cancel₀ hu0 h0.symm
      have hu1 : u i 1 = 0 := by rw [hev2] at h1; linarith
      exact Or.inl ⟨hev2, by rw [hinner]; nlinarith⟩
  have htr : ev 0 + ev 1 = 2 := by
    obtain ⟨_, hUtU, hS_eq⟩ := spectral_unitary_props hS
    have ht : S.trace = ∑ i : Fin 2, ev i := by
      conv_lhs => rw [hS_eq]
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two, S] at ht; linarith
  have heval : ∀ (f : ℝ → ℝ) (v : ℝ), (2 / f 2) ^ 2 / (2 / f 2 + 1) ^ 2 = v →
      (∑ i : Fin 2, if 0 < ev i then (2 * ⟪u i, b⟫_ℝ / f (ev i)) ^ 2 else ⟪u i, b⟫_ℝ ^ 2) /
        (∑ i : Fin 2, if 0 < ev i then 2 / f (ev i) else (1 : ℝ)) ^ 2 = v := fun f v hv ↦ by
    simp only [Fin.sum_univ_two]
    rcases hev_dich 0 with ⟨h0, hb0⟩ | ⟨h0, hb0⟩ <;> rcases hev_dich 1 with ⟨h1, hb1⟩ | ⟨h1, hb1⟩
    · linarith
    · simp only [h0, h1, hb1]; norm_num; rw [div_pow, mul_pow, hb0, mul_one, ← div_pow]; exact hv
    · simp only [h0, h1, hb0]; norm_num
      rw [div_pow, mul_pow, hb1, mul_one, ← div_pow, add_comm (1 : ℝ)]; exact hv
    · linarith
  have hgcv : gcvValue S b 2 = 1 / 9 :=
    (gcvValue_eq_spectral_repaired hS b (by norm_num)).trans (heval (· + 2) (1 / 9) (by norm_num))
  have hlit : gcvLiteralPaperFormula hS b 2 = 1 / 16 :=
    heval (fun x ↦ x ^ 2 + 2) (1 / 16) (by norm_num)
  exact ⟨S, hS, b, rfl, rfl, hgcv, hlit, by rw [hgcv, hlit]; norm_num⟩

end SpectralTikhonovAndGCV

/-! ### 4. Section 4.2: Algorithm 2 — Givens QR / LSQR Update Correctness -/

section GivensQR

variable {l : ℕ} (α β : Fin l → ℝ)

/-- Lower bidiagonal matrix `B_l ∈ ℝ^{(l+1) × l}` with diagonal `α` and subdiagonal `β`. -/
def lowerBidiagMatrix : Matrix (Fin (l + 1)) (Fin l) ℝ :=
  Matrix.of fun (i : Fin (l + 1)) (j : Fin l) ↦
    if (i : ℕ) = (j : ℕ) then α j else if (i : ℕ) = (j : ℕ) + 1 then β j else 0
/-- Definitional expansion of `lowerBidiagMatrix`. -/
theorem lowerBidiagMatrix_def : lowerBidiagMatrix α β =
    Matrix.of fun (i : Fin (l + 1)) (j : Fin l) ↦
      if (i : ℕ) = (j : ℕ) then α j else if (i : ℕ) = (j : ℕ) + 1 then β j else 0 := by rfl
/-- Entrywise evaluation of `lowerBidiagMatrix`. -/
@[simp] theorem lowerBidiagMatrix_apply (i : Fin (l + 1)) (j : Fin l) :
    lowerBidiagMatrix α β i j =
      if (i : ℕ) = (j : ℕ) then α j else if (i : ℕ) = (j : ℕ) + 1 then β j else 0 := by rfl

/-- `lowerBidiagMatrix α β` is lower bidiagonal (`Matrix.IsLowerBidiagonal`). -/
theorem lowerBidiagMatrix_isLowerBidiagonal : (lowerBidiagMatrix α β).IsLowerBidiagonal := by
  rw [Matrix.isLowerBidiagonal_iff]; intro i j ⟨h1, h2⟩
  rw [lowerBidiagMatrix_apply, ite_eq_right h1, ite_eq_right h2]

/-- Recursive sequence `ρ̄_k` in Algorithm 2 (`ρ̄_0 = α_0`, `ρ̄_{k+1} = -c̄_k α_{k+1}`). -/
noncomputable def givensRhoBar : ℕ → ℝ
  | 0 => if h : 0 < l then α ⟨0, h⟩ else 0
  | k + 1 =>
    let rb := givensRhoBar k; let bk := if h : k < l then β ⟨k, h⟩ else 0
    if h : k + 1 < l then -(rb / Real.sqrt (rb ^ 2 + bk ^ 2)) * α ⟨k + 1, h⟩ else 0
/-- Diagonal entries `ρ_k = √(ρ̄_k^2 + β_k^2)` of the upper bidiagonal factor `R`. -/
noncomputable def givensRho (k : Fin l) : ℝ :=
  Real.sqrt ((givensRhoBar α β k.1) ^ 2 + (β k) ^ 2)
/-- Givens cosine `c̄_k = ρ̄_k / ρ_k`. -/
noncomputable def givensCBar (k : Fin l) : ℝ := givensRhoBar α β k.1 / givensRho α β k
/-- Givens sine `s̄_k = β_k / ρ_k`. -/
noncomputable def givensSBar (k : Fin l) : ℝ := β k / givensRho α β k
/-- Superdiagonal entries `θ_{k+1} = s̄_k α_{k+1}` of `R`. -/
noncomputable def givensTheta (k : Fin (l - 1)) : ℝ :=
  givensSBar α β ⟨k.1, by omega⟩ * α ⟨k.1 + 1, by omega⟩
/-- Recursive residual scalars `φ̄_k` (`φ̄_0 = β₁`, `φ̄_{k+1} = s̄_k φ̄_k`). -/
noncomputable def givensPhiBar (β₁ : ℝ) : ℕ → ℝ
  | 0 => β₁
  | k + 1 => if h : k < l then givensSBar α β ⟨k, h⟩ * givensPhiBar β₁ k else 0
/-- Transformed RHS entries `φ_k = c̄_k φ̄_k`. -/
noncomputable def givensPhi (β₁ : ℝ) (k : Fin l) : ℝ :=
  givensCBar α β k * givensPhiBar α β β₁ k.1
/-- Auxiliary vectors `w_k` (`w_0 = q_0`, `w_{k+1} = q_{k+1} - (θ_{k+1}/ρ_k) w_k`). -/
noncomputable def givensW {E : Type*} [AddCommGroup E] [Module ℝ E] (q : Fin l → E) : ℕ → E
  | 0 => if h : 0 < l then q ⟨0, h⟩ else 0
  | k + 1 => if h : k + 1 < l then q ⟨k + 1, h⟩ -
      (givensTheta α β ⟨k, by omega⟩ / givensRho α β ⟨k, by omega⟩) • givensW q k else 0
/-- Iterate vectors `c_k` (`c_0 = 0`, `c_{k+1} = c_k + (φ_k/ρ_k) w_k`). -/
noncomputable def givensC {E : Type*} [AddCommGroup E] [Module ℝ E] (β₁ : ℝ) (q : Fin l → E) :
    ℕ → E
  | 0 => 0
  | k + 1 => if h : k < l then givensC β₁ q k +
      (givensPhi α β β₁ ⟨k, h⟩ / givensRho α β ⟨k, h⟩) • givensW α β q k else givensC β₁ q k
/-- Upper bidiagonal factor `R` produced by the Givens QR recursion. -/
noncomputable def givensR : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.upperBidiag (givensRho α β) (givensTheta α β)
/-- Definitional expansion of `givensR`. -/
theorem givensR_def : givensR α β = Matrix.upperBidiag (givensRho α β) (givensTheta α β) := by rfl

private theorem givensRhoBar_ne_zero {α : Fin l → ℝ} (β : Fin l → ℝ) (hα : ∀ i, 0 < α i) :
    ∀ k : ℕ, k < l → givensRhoBar α β k ≠ 0
  | 0, h => by simp [givensRhoBar, h, (hα ⟨0, h⟩).ne']
  | k + 1, h => by
    have hk : k < l := Nat.lt_of_succ_lt h
    have hprev := givensRhoBar_ne_zero β hα k hk
    have hrho : Real.sqrt (givensRhoBar α β k ^ 2 + β ⟨k, hk⟩ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [givensRhoBar, dite_eq_left h, dite_eq_left hk]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hprev hrho)) (hα ⟨k + 1, h⟩).ne'

/-- Every diagonal entry `ρ_k` of `R` is strictly positive whenever all `α_i > 0`. -/
theorem givensRho_pos {α β : Fin l → ℝ} (hα : ∀ i, 0 < α i) (k : Fin l) : 0 < givensRho α β k :=
  have := givensRhoBar_ne_zero β hα k.1 k.2; Real.sqrt_pos.mpr (by positivity)

private def givensPlane (k : Fin l) (c s : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = k.castSucc then if j = k.castSucc then c else if j = k.succ then s else 0
    else if i = k.succ then if j = k.castSucc then s else if j = k.succ then -c else 0
    else if i = j then 1 else 0

private theorem givensPlane_symm (k : Fin l) (c s : ℝ) :
    (givensPlane k c s)ᵀ = givensPlane k c s := by
  ext i j; have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  simp only [Matrix.transpose_apply, givensPlane, Matrix.of_apply]
  by_cases hi1 : i = k.castSucc
  · subst hi1; by_cases hj1 : j = k.castSucc <;> by_cases hj2 : j = k.succ <;>
      simp [hj1, hj2, hne.symm]
  · by_cases hi2 : i = k.succ
    · subst hi2; by_cases hj1 : j = k.castSucc <;> by_cases hj2 : j = k.succ <;>
        simp [hj1, hj2, hne.symm]
    · by_cases hj1 : j = k.castSucc <;> by_cases hj2 : j = k.succ <;>
        simp [hi1, hi2, hj1, hj2, eq_comm]

private theorem givensPlane_mulVec (k : Fin l) (c s : ℝ) (v : Fin (l + 1) → ℝ) (i : Fin (l + 1)) :
    (givensPlane k c s *ᵥ v) i = if i = k.castSucc then c * v k.castSucc + s * v k.succ
      else if i = k.succ then s * v k.castSucc - c * v k.succ else v i := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [Matrix.mulVec, dotProduct]; by_cases hi1 : i = k.castSucc
  · subst hi1; rw [ite_eq_left rfl, Finset.sum_eq_add k.castSucc k.succ hne
      (fun _ _ ⟨h1, h2⟩ ↦ by simp [givensPlane, h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [givensPlane, hne.symm]
  · rw [ite_eq_right hi1]; by_cases hi2 : i = k.succ
    · subst hi2; rw [ite_eq_left rfl, Finset.sum_eq_add k.castSucc k.succ hne
        (fun _ _ ⟨h1, h2⟩ ↦ by simp [givensPlane, hne.symm, h1, h2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [givensPlane, hne.symm, sub_eq_add_neg]
    · rw [ite_eq_right hi2, Finset.sum_eq_single i
        (fun _ _ hri ↦ by simp [givensPlane, hi1, hi2, Ne.symm hri])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [givensPlane, hi1, hi2]

private theorem givensPlane_sq (k : Fin l) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensPlane k c s * givensPlane k c s = 1 := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  have hmv : ∀ v, givensPlane k c s *ᵥ (givensPlane k c s *ᵥ v) = v := fun v ↦ by
    ext i; rw [givensPlane_mulVec]; by_cases hi1 : i = k.castSucc
    · subst hi1; simp only [↓reduceIte, givensPlane_mulVec, hne.symm]
      linear_combination v k.castSucc * hcs
    · by_cases hi2 : i = k.succ
      · subst hi2; simp only [↓reduceIte, givensPlane_mulVec, hne.symm]
        linear_combination v k.succ * hcs
      · simp [hi1, hi2, givensPlane_mulVec]
  ext i j; have h := congrFun (hmv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single] at h
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

private noncomputable def givensPrefixU : ℕ → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ
  | 0 => 1
  | k + 1 => if h : k < l then
      givensPlane ⟨k, h⟩ (givensCBar α β ⟨k, h⟩) (givensSBar α β ⟨k, h⟩) * givensPrefixU k
    else givensPrefixU k

private theorem givensPrefixU_orth {α β : Fin l → ℝ} (hα : ∀ i, 0 < α i) :
    ∀ k : ℕ, (givensPrefixU α β k)ᵀ * givensPrefixU α β k = 1
  | 0 => by simp [givensPrefixU]
  | k + 1 => by
    simp only [givensPrefixU]; split_ifs with h
    · have hrho := (givensRho_pos (β := β) hα ⟨k, h⟩).ne'
      have hcs : givensCBar α β ⟨k, h⟩ ^ 2 + givensSBar α β ⟨k, h⟩ ^ 2 = 1 := by
        rw [givensCBar, givensSBar, div_pow, div_pow, ← add_div,
          ← Real.sq_sqrt (show 0 ≤ givensRhoBar α β k ^ 2 + β ⟨k, h⟩ ^ 2 by positivity)]
        exact div_self (pow_ne_zero 2 hrho)
      rw [Matrix.transpose_mul, givensPlane_symm, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ (givensPrefixU α β k), givensPlane_sq ⟨k, h⟩ hcs, Matrix.one_mul]
      exact givensPrefixU_orth hα k
    · exact givensPrefixU_orth hα k

private theorem givensPrefixU_mul_lowerBidiag {α β : Fin l → ℝ} (hα : ∀ i, 0 < α i) :
    ∀ k : ℕ, (hk : k ≤ l) → ∀ (i : Fin (l + 1)) (j : Fin l),
      (givensPrefixU α β k * lowerBidiagMatrix α β) i j =
        if hi : (i : ℕ) < k then givensR α β ⟨i.1, Nat.lt_of_lt_of_le hi hk⟩ j
        else if (i : ℕ) = k then (if (j : ℕ) = k then givensRhoBar α β k else 0)
        else lowerBidiagMatrix α β i j := by
  intro k hk; induction k with
  | zero =>
    intro i j; simp only [givensPrefixU, Matrix.one_mul, Nat.not_lt_zero, ↓reduceDIte]
    split_ifs with hi0 hj0
    · have hl : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      rw [lowerBidiagMatrix_apply, ite_eq_left (hi0.trans hj0.symm),
        show j = ⟨0, hl⟩ from Fin.ext hj0]; simp [givensRhoBar, hl]
    · rw [lowerBidiagMatrix_apply, hi0, ite_eq_right (Ne.symm hj0), ite_eq_right (by omega)]
    · rfl
  | succ k ih =>
    have hkl : k < l := Nat.lt_of_succ_le hk; have hk_le : k ≤ l := Nat.le_of_lt hkl; intro i j
    set G := givensPlane ⟨k, hkl⟩ (givensCBar α β ⟨k, hkl⟩) (givensSBar α β ⟨k, hkl⟩)
    rw [show (givensPrefixU α β (k + 1) * lowerBidiagMatrix α β) i j =
        (G *ᵥ fun r ↦ (givensPrefixU α β k * lowerBidiagMatrix α β) r j) i by
        rw [show givensPrefixU α β (k + 1) = G * givensPrefixU α β k by
            simp [givensPrefixU, hkl, G],
          Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct], givensPlane_mulVec]
    have hrow_k : (givensPrefixU α β k * lowerBidiagMatrix α β) (Fin.castSucc ⟨k, hkl⟩) j =
        if (j : ℕ) = k then givensRhoBar α β k else 0 := by rw [ih hk_le]; simp
    have hrow_k1 : (givensPrefixU α β k * lowerBidiagMatrix α β) (Fin.succ ⟨k, hkl⟩) j =
        lowerBidiagMatrix α β (Fin.succ ⟨k, hkl⟩) j := by rw [ih hk_le]; simp
    by_cases hi1 : i = Fin.castSucc ⟨k, hkl⟩
    · subst hi1; rw [ite_eq_left rfl, dite_eq_left (by simp), hrow_k, hrow_k1]
      simp only [Fin.val_castSucc]; by_cases hjk : (j : ℕ) = k
      · have hj_eq : j = ⟨k, hkl⟩ := Fin.ext hjk; subst hj_eq
        rw [ite_eq_left rfl, lowerBidiagMatrix_apply, ite_eq_right (by simp), ite_eq_left (by simp),
          givensR_def, Matrix.upperBidiag_apply_self, givensCBar, givensSBar]
        have hsq : givensRhoBar α β k ^ 2 + β ⟨k, hkl⟩ ^ 2 = givensRho α β ⟨k, hkl⟩ ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        field_simp [(givensRho_pos (β := β) hα ⟨k, hkl⟩).ne']; linarith
      · by_cases hjk1 : (j : ℕ) = k + 1
        · rw [ite_eq_right hjk, lowerBidiagMatrix_apply, ite_eq_left (by simp [hjk1]), givensR_def,
            Matrix.upperBidiag_apply_of_eq_add_one (givensRho α β) (givensTheta α β) (by simpa),
            givensTheta]; simp [show j = ⟨k + 1, by omega⟩ from Fin.ext hjk1]
        · rw [ite_eq_right hjk, lowerBidiagMatrix_apply, ite_eq_right (by simp; omega),
            ite_eq_right (by simp; omega), givensR_def,
            Matrix.upperBidiag_apply_of_ne (givensRho α β) (givensTheta α β) ⟨hjk, hjk1⟩]; ring
    · rw [ite_eq_right hi1]; by_cases hi2 : i = Fin.succ ⟨k, hkl⟩
      · subst hi2; rw [ite_eq_left rfl, dite_eq_right (by simp), ite_eq_left (by simp),
          hrow_k, hrow_k1]
        by_cases hjk : (j : ℕ) = k
        · have hj_eq : j = ⟨k, hkl⟩ := Fin.ext hjk; subst hj_eq
          rw [ite_eq_left rfl, lowerBidiagMatrix_apply, ite_eq_right (by simp),
            ite_eq_left (by simp), ite_eq_right (by omega), givensCBar, givensSBar]; ring
        · by_cases hjk1 : (j : ℕ) = k + 1
          · have hkl1 : k + 1 < l := by omega
            have hj : j = ⟨k + 1, hkl1⟩ := Fin.ext hjk1
            rw [ite_eq_right hjk, lowerBidiagMatrix_apply, ite_eq_left (by simp [hjk1]),
              ite_eq_left hjk1, hj]
            simp only [givensRhoBar, dite_eq_left hkl1, dite_eq_left hkl, givensCBar, givensRho]
            ring
          · rw [ite_eq_right hjk, lowerBidiagMatrix_apply, ite_eq_right (by simp; omega),
              ite_eq_right (by simp; omega), ite_eq_right hjk1]; ring
      · rw [ite_eq_right hi2, ih hk_le i j]
        by_cases hilt : (i : ℕ) < k
        · rw [dite_eq_left hilt, dite_eq_left (Nat.lt_succ_of_lt hilt)]
        · have hine1 : (i : ℕ) ≠ k := fun h ↦ hi1 (Fin.ext h)
          have hine2 : (i : ℕ) ≠ k + 1 := fun h ↦ hi2 (Fin.ext h)
          rw [dite_eq_right hilt, ite_eq_right hine1, dite_eq_right (by omega),
            ite_eq_right hine2]

private theorem givensPrefixU_mulVec_e0 (β₁ : ℝ) :
    ∀ k : ℕ, (hk : k ≤ l) → ∀ i : Fin (l + 1),
      (givensPrefixU α β k *ᵥ (β₁ • Pi.single 0 1)) i =
        if hi : (i : ℕ) < k then givensPhi α β β₁ ⟨i.1, Nat.lt_of_lt_of_le hi hk⟩
        else if (i : ℕ) = k then givensPhiBar α β β₁ k else 0 := by
  intro k hk; induction k with
  | zero =>
    intro i; simp only [givensPrefixU, Matrix.one_mulVec, Nat.not_lt_zero, ↓reduceDIte,
      Pi.smul_apply, smul_eq_mul, givensPhiBar]
    by_cases hi0 : (i : ℕ) = 0
    · simp [show i = 0 from Fin.ext hi0]
    · simp [hi0, Pi.single_eq_of_ne (show i ≠ 0 from fun h ↦ hi0 (congrArg Fin.val h))]
  | succ k ih =>
    have hkl : k < l := Nat.lt_of_succ_le hk; have hk_le : k ≤ l := Nat.le_of_lt hkl; intro i
    set G := givensPlane ⟨k, hkl⟩ (givensCBar α β ⟨k, hkl⟩) (givensSBar α β ⟨k, hkl⟩)
    rw [show givensPrefixU α β (k + 1) = G * givensPrefixU α β k by simp [givensPrefixU, hkl, G],
      ← Matrix.mulVec_mulVec, givensPlane_mulVec]
    have hvk : (givensPrefixU α β k *ᵥ (β₁ • Pi.single 0 1)) (Fin.castSucc ⟨k, hkl⟩) =
        givensPhiBar α β β₁ k := by rw [ih hk_le]; simp
    have hvk1 : (givensPrefixU α β k *ᵥ (β₁ • Pi.single 0 1)) (Fin.succ ⟨k, hkl⟩) = 0 := by
      rw [ih hk_le]; simp
    by_cases hi1 : i = Fin.castSucc ⟨k, hkl⟩
    · subst hi1; rw [ite_eq_left rfl, dite_eq_left (by simp), hvk, hvk1, mul_zero, add_zero]
      simp [givensPhi]
    · rw [ite_eq_right hi1]; by_cases hi2 : i = Fin.succ ⟨k, hkl⟩
      · subst hi2; rw [ite_eq_left rfl, dite_eq_right (by simp), ite_eq_left (by simp), hvk, hvk1,
          mul_zero, sub_zero, givensPhiBar, dite_eq_left hkl]
      · rw [ite_eq_right hi2, ih hk_le i]
        by_cases hilt : (i : ℕ) < k
        · rw [dite_eq_left hilt, dite_eq_left (Nat.lt_succ_of_lt hilt)]
        · have hine1 : (i : ℕ) ≠ k := fun h ↦ hi1 (Fin.ext h)
          have hine2 : (i : ℕ) ≠ k + 1 := fun h ↦ hi2 (Fin.ext h)
          rw [dite_eq_right hilt, ite_eq_right hine1, dite_eq_right (by omega),
            ite_eq_right hine2]

/-- Orthogonal Givens QR reduction of `B_l` and `β₁ e_0` to upper bidiagonal `R` and `(φ, φ̄_l)`. -/
theorem givensQR_orthogonal_reduction {α β : Fin l → ℝ} (hα : ∀ i, 0 < α i) (β₁ : ℝ) :
    ∃ U : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ,
      Uᵀ * U = 1 ∧ (givensR α β).IsUpperBidiagonal ∧ (∀ i : Fin l, 0 < givensR α β i i) ∧
      (∀ (i j : Fin l), (U * lowerBidiagMatrix α β) i.castSucc j = givensR α β i j) ∧
      (∀ j : Fin l, (U * lowerBidiagMatrix α β) (Fin.last l) j = 0) ∧
      (∀ i : Fin l, (U *ᵥ (β₁ • Pi.single 0 1)) i.castSucc = givensPhi α β β₁ i) ∧
      (U *ᵥ (β₁ • Pi.single 0 1)) (Fin.last l) = givensPhiBar α β β₁ l :=
  ⟨givensPrefixU α β l, givensPrefixU_orth hα l,
    by rw [givensR_def]; exact Matrix.isUpperBidiagonal_upperBidiag _ _,
    fun i ↦ by rw [givensR_def, Matrix.upperBidiag_apply_self]; exact givensRho_pos hα i,
    fun i j ↦ by rw [givensPrefixU_mul_lowerBidiag hα l le_rfl i.castSucc j]; simp [i.2],
    fun j ↦ by
      rw [givensPrefixU_mul_lowerBidiag hα l le_rfl (Fin.last l) j]
      simp [Nat.ne_of_lt j.2],
    fun i ↦ by rw [givensPrefixU_mulVec_e0 α β β₁ l le_rfl i.castSucc]; simp [i.2],
    by rw [givensPrefixU_mulVec_e0 α β β₁ l le_rfl (Fin.last l)]; simp⟩

private theorem givensC_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℝ) (q : Fin l → E) : ∀ k : ℕ, k ≤ l →
      givensC α β β₁ q k = ∑ i : Fin l, if (i : ℕ) < k then
        (givensPhi α β β₁ i / givensRho α β i) • givensW α β q i.1 else 0
  | 0, _ => by simp [givensC]
  | k + 1, hk => by
    have hkl : k < l := Nat.lt_of_succ_le hk
    rw [givensC, dite_eq_left hkl, givensC_eq_sum β₁ q k (Nat.le_of_lt hkl),
      show (givensPhi α β β₁ ⟨k, hkl⟩ / givensRho α β ⟨k, hkl⟩) • givensW α β q k =
        ∑ i : Fin l, if i = (⟨k, hkl⟩ : Fin l) then
          (givensPhi α β β₁ i / givensRho α β i) • givensW α β q i.1 else 0 by
        rw [Finset.sum_ite_eq' Finset.univ (⟨k, hkl⟩ : Fin l)]; simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : (i : ℕ) < k
    · have hne : i ≠ ⟨k, hkl⟩ := fun h ↦ by
        have hv : (i : ℕ) = k := congrArg Fin.val h
        omega
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : i = ⟨k, hkl⟩
      · subst h2; simp
      · simp [h1, h2, show ¬ (i : ℕ) < k + 1 from
          fun h ↦ h2 (Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp h1) h))]

/-- Exact least-squares optimality and `c_l = ∑_j y*_j q_j` correctness of Algorithm 2. -/
theorem givensQR_solves_leastSquares {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β : Fin l → ℝ} (hα : ∀ i, 0 < α i) (β₁ : ℝ) (q : Fin l → E) :
    ∃! y_star : EuclideanSpace ℝ (Fin l),
      (∀ y : EuclideanSpace ℝ (Fin l),
        ‖(lowerBidiagMatrix α β).toEuclideanLin y_star - β₁ • EuclideanSpace.single 0 1‖ ≤
          ‖(lowerBidiagMatrix α β).toEuclideanLin y - β₁ • EuclideanSpace.single 0 1‖) ∧
      (givensR α β *ᵥ y_star.ofLp = givensPhi α β β₁) ∧
      ‖(lowerBidiagMatrix α β).toEuclideanLin y_star - β₁ • EuclideanSpace.single 0 1‖ =
        |givensPhiBar α β β₁ l| ∧
      ∑ j : Fin l, y_star j • q j = givensC α β β₁ q l := by
  obtain ⟨U, hUorth, _, _, hUB_top, hUB_bot, hUe_top, hUe_bot⟩ :=
    givensQR_orthogonal_reduction (β := β) hα β₁
  have hdet : (givensR α β).det ≠ 0 := by
    rw [givensR_def, Matrix.det_upperBidiag]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (givensRho_pos hα i).ne'
  have hU_norm : ∀ v : EuclideanSpace ℝ (Fin (l + 1)),
      ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp
    rw [star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hUorth, Matrix.one_mulVec]
  have hres_sq : ∀ y : EuclideanSpace ℝ (Fin l),
      ‖(lowerBidiagMatrix α β).toEuclideanLin y - β₁ • EuclideanSpace.single 0 1‖ ^ 2 =
        (∑ i : Fin l, ((givensR α β *ᵥ y.ofLp) i - givensPhi α β β₁ i) ^ 2) +
          givensPhiBar α β β₁ l ^ 2 := fun y ↦ by
    rw [← hU_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hcomp : ∀ r : Fin (l + 1),
        (U.toEuclideanLin ((lowerBidiagMatrix α β).toEuclideanLin y -
          β₁ • EuclideanSpace.single 0 1)) r =
        ((U * lowerBidiagMatrix α β) *ᵥ y.ofLp) r - (U *ᵥ (β₁ • Pi.single 0 1)) r := fun r ↦ by
      have he0 : (β₁ • EuclideanSpace.single (0 : Fin (l + 1)) (1 : ℝ)).ofLp =
          β₁ • Pi.single 0 1 := by ext i; by_cases h : i = 0 <;> simp [h, EuclideanSpace.single]
      change (U *ᵥ ((lowerBidiagMatrix α β) *ᵥ y.ofLp -
        (β₁ • EuclideanSpace.single 0 1).ofLp)) r = _
      rw [he0, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hcomp i.castSucc, hUe_top i, Real.norm_eq_abs, sq_abs]
        congr 2
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hUB_top i j]
    · rw [hcomp (Fin.last l), hUe_bot, Real.norm_eq_abs, sq_abs,
        show ((U * lowerBidiagMatrix α β) *ᵥ y.ofLp) (Fin.last l) = 0 from by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hUB_bot j, zero_mul], zero_sub, neg_sq]
  let y_star : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 ((givensR α β)⁻¹ *ᵥ givensPhi α β β₁)
  have hRy : givensR α β *ᵥ y_star.ofLp = givensPhi α β β₁ := by
    change givensR α β *ᵥ ((givensR α β)⁻¹ *ᵥ givensPhi α β β₁) = givensPhi α β β₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hnorm_star :
      ‖(lowerBidiagMatrix α β).toEuclideanLin y_star - β₁ • EuclideanSpace.single 0 1‖ =
        |givensPhiBar α β β₁ l| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [hres_sq y_star, hRy, sq_abs]; simp)
  have hmin : ∀ y : EuclideanSpace ℝ (Fin l),
      ‖(lowerBidiagMatrix α β).toEuclideanLin y_star - β₁ • EuclideanSpace.single 0 1‖ ≤
        ‖(lowerBidiagMatrix α β).toEuclideanLin y - β₁ • EuclideanSpace.single 0 1‖ := fun y ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [hnorm_star, sq_abs, hres_sq y]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ((givensR α β *ᵥ y.ofLp) i - givensPhi α β β₁ i)])
  have hq_exp : ∀ j : Fin l,
      q j = ∑ i : Fin l, givensR α β i j • ((1 / givensRho α β i) • givensW α β q i.1) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hj_eq : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩ : Fin l) = j := Fin.ext hj0.symm
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by
        rw [givensR_def, Matrix.upperBidiag_apply_of_ne (givensRho α β) (givensTheta α β)
          ⟨fun h ↦ hi (Fin.ext h.symm), by omega⟩, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        givensR_def, Matrix.upperBidiag_apply_self, smul_smul,
        mul_one_div_cancel (givensRho_pos hα j).ne', one_smul, hj0, givensW,
        dite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2), hj_eq]
    · set k : ℕ := j.1 - 1; have hkj : k + 1 = j.1 := Nat.sub_add_cancel hjpos
      have hkl : k < l := Nat.lt_of_lt_of_le (by omega) j.2.le
      have hw : givensW α β q j.1 =
          q j - (givensTheta α β ⟨k, by omega⟩ / givensRho α β ⟨k, hkl⟩) • givensW α β q k := by
        rw [← hkj, givensW, dite_eq_left (by omega),
          show (⟨k + 1, by omega⟩ : Fin l) = j from Fin.ext hkj]
      rw [Finset.sum_eq_add ⟨k, hkl⟩ j
        (fun h ↦ by have : k = j.1 := congrArg Fin.val h; omega)
        (fun i _ ⟨hi1, hi2⟩ ↦ by
          rw [givensR_def, Matrix.upperBidiag_apply_of_ne (givensRho α β) (givensTheta α β)
            ⟨fun h ↦ hi2 (Fin.ext h.symm), fun h ↦ hi1 (Fin.ext (show i.1 = k by omega))⟩,
            zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
        givensR_def, Matrix.upperBidiag_apply_of_eq_add_one (givensRho α β) (givensTheta α β)
          hkj.symm, Matrix.upperBidiag_apply_self, smul_smul, smul_smul,
        mul_one_div_cancel (givensRho_pos hα j).ne', one_smul, hw, mul_one_div, add_sub_cancel]
  have hc_eq : ∑ j : Fin l, y_star j • q j = givensC α β β₁ q l := by
    rw [givensC_eq_sum α β β₁ q l le_rfl]
    calc ∑ j : Fin l, y_star j • q j
        = ∑ j : Fin l, ∑ i : Fin l,
            (givensR α β i j * y_star j) • ((1 / givensRho α β i) • givensW α β q i.1) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hq_exp j, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_comm]
      _ = ∑ i : Fin l, (∑ j : Fin l, givensR α β i j * y_star j) •
            ((1 / givensRho α β i) • givensW α β q i.1) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
          rw [show ∑ j : Fin l, givensR α β i j * y_star j = givensPhi α β β₁ i by
            simpa [Matrix.mulVec, dotProduct] using congrFun hRy i,
            ite_eq_left i.2, smul_smul, mul_one_div]
  refine ⟨y_star, ⟨hmin, hRy, hnorm_star, hc_eq⟩, fun y ⟨_, hRy', _, _⟩ ↦ PiLp.ext fun i ↦ ?_⟩
  have := congrArg ((givensR α β)⁻¹ *ᵥ ·) (hRy'.trans hRy.symm)
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using
    congrFun this i

end GivensQR

/-! ### 5. Non-Vacuity Intended-Domain Witness -/

/-- Nontrivial continuous feature family witnessing `IsUniformlyBounded`, `0 < normalizationConst`,
continuity on `[0, 1]`, non-constant features (`g 0 0 ≠ g 0 1`), and repeated rows (`g 0 = g 1`). -/
theorem exists_nontrivial_continuous_kernel_witness :
    ∃ g : Fin 2 → Fin 2 → ℝ → ℝ,
      IsUniformlyBounded g ∧ 0 < normalizationConst g ∧
      (∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1)) ∧ g 0 0 ≠ g 0 1 ∧ g 0 = g 1 := by
  let g : Fin 2 → Fin 2 → ℝ → ℝ := fun _ j s ↦ if j = 0 then (1 : ℝ) else s
  refine ⟨g, ?_, ?_, ?_, fun h ↦ by simpa [g] using congrFun h 0, rfl⟩
  · rw [isUniformlyBounded_iff]
    refine ⟨fun _ j ↦ ?_, 1, zero_le_one, fun _ j s hs ↦ by
        by_cases hj : j = 0 <;> simp [g, hj, abs_of_nonneg hs.1, hs.2]⟩
    by_cases hj : j = 0
    · simp only [g, ite_eq_left hj]; exact measurable_const
    · simp only [g, ite_eq_right hj]; exact measurable_id
  · rw [normalizationConst_def]
    have h1 : ∫ s in Set.Icc (0 : ℝ) 1, |(1 : ℝ)| = 1 := by
      simp [Real.volume_real_Icc_of_le zero_le_one]
    have h2 : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 1, |s| := integral_nonneg fun _ ↦ abs_nonneg _
    simp only [Fin.sum_univ_two, g, ↓reduceIte, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      Nat.cast_ofNat, h1]; linarith
  · intro _ j; by_cases hj : j = 0
    · simp only [g, ite_eq_left hj]; exact continuousOn_const
    · simp only [g, ite_eq_right hj]; exact continuousOn_id

end Papers.arxiv_2507_11944
