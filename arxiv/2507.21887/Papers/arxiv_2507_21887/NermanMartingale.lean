module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2507_21887.BranchingTheory
public import Papers.arxiv_2507_21887.Filtration

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Nerman-Type Martingales on the Full Ulam–Harris Tree (Setup & Zero-Mean Innovations)

This module formalizes Subsection 2.3 of Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`)
directly on the full infinite Ulam–Harris tree $\mathcal{I} = \mathrm{List}\;\mathbb{N}$ without
finite-subtree truncations:

1. **Full-tree definitions**: `nodeExpIntegral`, reproduction integral matrix $Z_u(\lambda)$
   (`reprodZ`), centered innovation $Y_u(\lambda)$ (`reprodY`), random characteristic
   $\phi_{\lambda, u}(t)$ (`characteristicPhi`), characteristic-counted Nerman martingale
   $W_t(\lambda)$ (`nermanMartingale`), coming-generation sum (`nermanComingSum`), and
   innovation series (`nermanInnovationSum`).
2. **Everywhere measurability, factorization, and zero-mean innovations**:
   - Measurability of `reprodZ` and `reprodY` with respect to
     $\sigma(\boldsymbol{\xi}_u)$ (`stronglyMeasurable_reprodZ_comap`,
     `stronglyMeasurable_reprodY_comap`) and $\mathcal{A}_u$, identical distribution
     (`identDistrib_reprodY`), adaptedness (`stronglyAdapted_nermanMartingale`,
     `stronglyAdapted_nermanInnovationSum`), integrability, $\mathbf{E}[Z_u(\lambda)] =
     \vec{\mathbf{A}}_\lambda$, $\mathbf{E}[Y_u(\lambda)] = 0$, orthogonal product vanishing
     (`integral_mul_reprodY_eq_zero_of_indep`), and conditional expectation given
     $\tau(\varnothing)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Matrix, Integration, and Point-Process Helpers -/

private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (M : Matrix m n ℂ) ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun (M : Matrix m n ℂ) ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa using Matrix.norm_apply_le_l2_opNorm M i j)

private def matrixMulRightCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (R : Matrix m n ℂ) : Matrix l m ℂ →L[ℂ] Matrix l n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (M : Matrix l m ℂ) ↦ M * R
      map_add' := fun A B ↦ Matrix.add_mul A B R
      map_smul' := fun c A ↦ Matrix.smul_mul c A R }
    ‖R‖ (fun (M : Matrix l m ℂ) ↦ (Matrix.l2_opNorm_mul M R).trans_eq (mul_comm _ _))

private def matrixMulLeftCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (L : Matrix l m ℂ) : Matrix m n ℂ →L[ℂ] Matrix l n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (M : Matrix m n ℂ) ↦ L * M
      map_add' := fun A B ↦ Matrix.mul_add L A B
      map_smul' := fun c A ↦ Matrix.mul_smul L c A }
    ‖L‖ (fun (M : Matrix m n ℂ) ↦ Matrix.l2_opNorm_mul L M)

/-- Commutativity of matrix entry evaluation with Bochner integration. -/
theorem integral_matrix_apply {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype m] [Fintype n] [DecidableEq n] {F : Ω → Matrix m n ℂ}
    (hF : Integrable F P) (i : m) (j : n) :
    (∫ ω, F ω ∂P) i j = ∫ ω, F ω i j ∂P :=
  ((matrixEntryCLM i j).integral_comp_comm hF).symm

/-- Commutativity of matrix entry evaluation with Bochner set integration. -/
theorem setIntegral_matrix_apply {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype m] [Fintype n] [DecidableEq n] {F : Ω → Matrix m n ℂ} {E : Set Ω}
    (hF : Integrable F (P.restrict E)) (i : m) (j : n) :
    (∫ ω in E, F ω ∂P) i j = ∫ ω in E, F ω i j ∂P :=
  integral_matrix_apply hF i j

private lemma integral_matrix_mul_const {Ω l m n : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {F : Ω → Matrix l m ℂ} (hF : Integrable F P) (R : Matrix m n ℂ) :
    ∫ ω, F ω * R ∂P = (∫ ω, F ω ∂P) * R :=
  (matrixMulRightCLM R).integral_comp_comm hF

/-- A matrix-valued map is strongly measurable when each entry is strongly measurable. -/
theorem stronglyMeasurable_matrix_of_apply {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    [Finite m] [Finite n] {F : Ω → Matrix m n ℂ}
    (hF : ∀ (i : m) (j : n), StronglyMeasurable[mΩ] (fun ω ↦ F ω i j)) :
    StronglyMeasurable[mΩ] F := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  have hsum : F = fun ω ↦ ∑ i : m, ∑ j : n, (F ω i j) • Matrix.single i j (1 : ℂ) := by
    ext ω i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hb; exact (hb (Finset.mem_univ j)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro ha; exact (ha (Finset.mem_univ i)).elim
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hF i j).smul_const (Matrix.single i j (1 : ℂ))

/-- Strong measurability of pointwise matrix multiplication. -/
theorem stronglyMeasurable_matrix_mul {Ω l m n : Type*} {mΩ : MeasurableSpace Ω}
    [Finite l] [Fintype m] [Finite n]
    {F : Ω → Matrix l m ℂ} {G : Ω → Matrix m n ℂ}
    (hF : StronglyMeasurable[mΩ] F) (hG : StronglyMeasurable[mΩ] G) :
    StronglyMeasurable[mΩ] (fun ω ↦ F ω * G ω) := by
  classical
  let := Fintype.ofFinite l
  let := Fintype.ofFinite n
  refine stronglyMeasurable_matrix_of_apply fun r c ↦ ?_
  change StronglyMeasurable[mΩ] (fun ω ↦ ∑ j : m, F ω r j * G ω j c)
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((Continuous.matrix_elem continuous_id r j).comp_stronglyMeasurable hF).mul
      ((Continuous.matrix_elem continuous_id j c).comp_stronglyMeasurable hG)

/-- A matrix-valued map is Bochner integrable when each entry is integrable. -/
theorem integrable_matrix_of_apply {Ω m n : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype m] [Fintype n] [DecidableEq n] {F : Ω → Matrix m n ℂ}
    (hF : ∀ (i : m) (j : n), Integrable (fun ω ↦ F ω i j) P) :
    Integrable F P := by
  classical
  have hsum : F = fun ω ↦ ∑ i : m, ∑ j : n, (F ω i j) • Matrix.single i j (1 : ℂ) := by
    ext ω i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hb; exact (hb (Finset.mem_univ j)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro ha; exact (ha (Finset.mem_univ i)).elim
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (hF i j).smul_const (Matrix.single i j (1 : ℂ))

/-- The $L^2$ operator norm of `kroneckerRow E i` is bounded by `‖E‖`. -/
theorem norm_kroneckerRow_le {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    ‖kroneckerRow E i‖ ≤ ‖E‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin k) := (EuclideanSpace.equiv (Fin k) ℂ).symm fun l ↦ x.ofLp (l, i)
  have hvec : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (kroneckerRow E i) x) = (EuclideanSpace.equiv (Fin k) ℂ).symm (E *ᵥ y) := by
    ext r
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [y, kroneckerRow_apply]
    · intro m _ hm; simp [kroneckerRow_apply, hm]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hy : ‖y‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, y]
    exact Finset.sum_le_sum fun l _ ↦ Finset.single_le_sum
      (f := fun m : Fin p ↦ ‖x.ofLp (l, m)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hvec]
  exact (E.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg E))

/-- The $L^2$ operator norm of a complex matrix is bounded above by its Hilbert–Schmidt norm. -/
theorem l2_opNorm_le_hsNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ≤ hsNorm A := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hsNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, sq_hsNorm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsNormSq_def]
  calc ∑ i : m, ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x).ofLp i‖ ^ 2
      = ∑ i : m, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_mul]
          exact le_rfl
        exact sq_le_sq' (by linarith [norm_nonneg (∑ j : n, A i j * x.ofLp j)]) hle
    _ ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          sum_mul_sq_le_sq_mul_sq univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := (Finset.sum_mul _ _ _).symm

private lemma continuous_expMatrix_neg_apply (k : ℕ) (lam : ℂ) (l m : Fin k) :
    Continuous (fun s : ℝ ↦ expMatrix k lam (-s) l m) := by
  by_cases hij : (l : ℕ) ≤ (m : ℕ)
  · have hfn : (fun s : ℝ ↦ expMatrix k lam (-s) l m) = fun s : ℝ ↦
        Complex.exp (lam * ((-s : ℝ) : ℂ)) *
          ((((-s : ℝ) : ℂ) ^ ((m : ℕ) - (l : ℕ))) /
            ((((m : ℕ) - (l : ℕ)).factorial : ℂ))) := by
      ext s; exact expMatrix_apply_of_le lam (-s) hij
    rw [hfn]; fun_prop
  · have hfn : (fun s : ℝ ↦ expMatrix k lam (-s) l m) = fun _ ↦ 0 := by
      ext s; exact expMatrix_apply_of_gt lam (-s) (not_le.mp hij)
    rw [hfn]; exact continuous_const

/-- Continuity of $s \mapsto \exp(\lambda, -s)$ on $\mathbb{R}$. -/
theorem continuous_expMatrix_neg (k : ℕ) (lam : ℂ) :
    Continuous (fun s : ℝ ↦ expMatrix k lam (-s)) := by
  classical
  have hsum : (fun s : ℝ ↦ expMatrix k lam (-s)) =
      fun s ↦ ∑ i : Fin k, ∑ j : Fin k, (expMatrix k lam (-s) i j) • Matrix.single i j (1 : ℂ) := by
    ext s i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hb; exact (hb (Finset.mem_univ j)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro ha; exact (ha (Finset.mem_univ i)).elim
  rw [hsum]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (continuous_expMatrix_neg_apply k lam i j).smul
    (continuous_const : Continuous fun _ : ℝ ↦ Matrix.single i j (1 : ℂ))

private lemma measurable_expMatrix_sub (k : ℕ) (lam : ℂ) (l m : Fin k) :
    Measurable (fun q : ℝ × ℝ ↦ expMatrix k lam (q.1 - q.2) l m) := by
  have hsub : (fun q : ℝ × ℝ ↦ expMatrix k lam (q.1 - q.2) l m) =
      fun q : ℝ × ℝ ↦ expMatrix k lam (-(q.2 - q.1)) l m := by
    ext q; congr 2; ring
  rw [hsub]
  exact ((continuous_expMatrix_neg_apply k lam l m).comp
    (continuous_snd.sub continuous_fst)).measurable

private def pointProcessOfSlice {p : ℕ} (arr : ℕ → ℝ≥0∞ × Fin p) (j : Fin p) : Measure ℝ :=
  Measure.sum fun c : ℕ ↦
    {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j}.indicator
      (fun c' ↦ Measure.dirac (arr c').1.toReal) c

private lemma lintegral_pointProcessOfSlice {p : ℕ} (arr : ℕ → ℝ≥0∞ × Fin p) (j : Fin p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(pointProcessOfSlice arr j) =
      ∑' c : ℕ, if (arr c).1 < ⊤ ∧ (arr c).2 = j then g (arr c).1.toReal else 0 := by
  rw [pointProcessOfSlice, lintegral_sum_measure]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : (arr c).1 < ⊤ ∧ (arr c).2 = j
  · have hmem : c ∈ {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j} := hc
    rw [Set.indicator_of_mem hmem, lintegral_dirac' _ hg]
    simp [hc]
  · have hnot : c ∉ {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j} := hc
    rw [Set.indicator_of_notMem hnot, lintegral_zero_measure]
    simp [hc]

private lemma measurable_pointProcessOfSlice_setIntegral {p : ℕ} {X : Type*}
    {mX : MeasurableSpace X} (arr : X → ℕ → ℝ≥0∞ × Fin p) (j : Fin p)
    (harr1 : ∀ c : ℕ, Measurable (fun x ↦ (arr x c).1))
    (harr2 : ∀ c : ℕ, Measurable (fun x ↦ (arr x c).2))
    (x : X → ℝ) (hx : Measurable x)
    (Pset : ℝ → ℝ → Prop) (hPset : MeasurableSet {q : ℝ × ℝ | Pset q.1 q.2})
    (g : ℝ → ℝ → ℂ) (hg : Measurable (fun q : ℝ × ℝ ↦ g q.1 q.2)) :
    Measurable (fun y : X ↦
      ∫ s in {s : ℝ | Pset (x y) s}, g (x y) s ∂(pointProcessOfSlice (arr y) j)) := by
  classical
  let S : X → Set ℝ := fun y ↦ {s : ℝ | Pset (x y) s}
  let F : X → ℝ → ℂ := fun y s ↦ (S y).indicator (g (x y)) s
  have hS_meas : ∀ y : X, MeasurableSet (S y) := fun y ↦
    hPset.preimage (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ y : X, Measurable (F y) := fun y ↦
    (hg.comp (measurable_const.prodMk measurable_id)).indicator (hS_meas y)
  have hcond : ∀ c : ℕ, MeasurableSet
      {y : X | (arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal} := fun c ↦
    ((harr1 c) measurableSet_Iio).inter (((harr2 c) (measurableSet_singleton j)).inter
      (hPset.preimage (hx.prodMk (ENNReal.measurable_toReal.comp (harr1 c)))))
  have hg_comp : ∀ c : ℕ, Measurable (fun y : X ↦ g (x y) (arr y c).1.toReal) := fun c ↦
    hg.comp (hx.prodMk (ENNReal.measurable_toReal.comp (harr1 c)))
  have hL_eq : ∀ y : X,
      ∫⁻ s, ‖F y s‖ₑ ∂(pointProcessOfSlice (arr y) j) =
      ∑' c : ℕ, if (arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal then
          ‖g (x y) (arr y c).1.toReal‖ₑ else 0 := fun y ↦ by
    rw [lintegral_pointProcessOfSlice _ j (hF_meas y).eNorm]
    refine tsum_congr fun c ↦ ?_
    by_cases hc : (arr y c).1 < ⊤ ∧ (arr y c).2 = j
    · by_cases hP : Pset (x y) (arr y c).1.toReal
      · have hmemS : (arr y c).1.toReal ∈ S y := hP
        simp [F, Set.indicator_of_mem hmemS, hc, hP]
      · have hnotS : (arr y c).1.toReal ∉ S y := hP
        simp [F, Set.indicator_of_notMem hnotS, hc, hP]
    · have hnot : ¬ ((arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal) :=
        fun h ↦ hc ⟨h.1, h.2.1⟩
      simp [hc, hnot]
  have hL_meas : Measurable (fun y : X ↦
      ∫⁻ s, ‖F y s‖ₑ ∂(pointProcessOfSlice (arr y) j)) := by
    rw [show (fun y : X ↦ ∫⁻ s, ‖F y s‖ₑ ∂(pointProcessOfSlice (arr y) j)) = fun y : X ↦ ∑' c : ℕ,
        if (arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal then
          ‖g (x y) (arr y c).1.toReal‖ₑ else 0 from funext hL_eq]
    exact Measurable.tsum fun c ↦ Measurable.ite (hcond c) (hg_comp c).eNorm measurable_const
  let E_fin : Set X := {y : X | ∫⁻ s, ‖F y s‖ₑ ∂(pointProcessOfSlice (arr y) j) < ⊤}
  have hE_fin : MeasurableSet E_fin := hL_meas measurableSet_Iio
  have h_eq : (fun y : X ↦ ∫ s in S y, g (x y) s ∂(pointProcessOfSlice (arr y) j)) =
      E_fin.indicator (fun y : X ↦ ∑' c : ℕ,
        if (arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal then
          g (x y) (arr y c).1.toReal else 0) := by
    ext y
    rw [← integral_indicator (hS_meas y)]
    change ∫ s, F y s ∂(pointProcessOfSlice (arr y) j) = _
    by_cases hy : y ∈ E_fin
    · rw [Set.indicator_of_mem hy]
      have hint : Integrable (F y) (pointProcessOfSlice (arr y) j) :=
        ⟨(hF_meas y).aestronglyMeasurable, hy⟩
      rw [pointProcessOfSlice, integral_sum_measure hint]
      refine tsum_congr fun c ↦ ?_
      by_cases hc : (arr y c).1 < ⊤ ∧ (arr y c).2 = j
      · have hmem : c ∈ {c' : ℕ | (arr y c').1 < ⊤ ∧ (arr y c').2 = j} := hc
        rw [Set.indicator_of_mem hmem, integral_dirac (F y)]
        by_cases hP : Pset (x y) (arr y c).1.toReal
        · have hmemS : (arr y c).1.toReal ∈ S y := hP
          simp [F, Set.indicator_of_mem hmemS, hc, hP]
        · have hnotS : (arr y c).1.toReal ∉ S y := hP
          simp [F, Set.indicator_of_notMem hnotS, hc, hP]
      · have hnot : c ∉ {c' : ℕ | (arr y c').1 < ⊤ ∧ (arr y c').2 = j} := hc
        have hnot' : ¬ ((arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal) :=
          fun h ↦ hc ⟨h.1, h.2.1⟩
        rw [Set.indicator_of_notMem hnot, integral_zero_measure]
        simp [hnot']
    · rw [Set.indicator_of_notMem hy]
      exact integral_undef (fun h ↦ hy h.2)
  rw [h_eq]
  have h_tsum_sm : StronglyMeasurable (fun y : X ↦ ∑' c : ℕ,
      if (arr y c).1 < ⊤ ∧ (arr y c).2 = j ∧ Pset (x y) (arr y c).1.toReal then
        g (x y) (arr y c).1.toReal else 0) :=
    StronglyMeasurable.tsum fun c ↦
      (Measurable.ite (hcond c) (hg_comp c) measurable_const).stronglyMeasurable
  exact (h_tsum_sm.indicator hE_fin).measurable

private lemma stronglyMeasurable_tsum_sub {Ω ι E : Type*} {m : MeasurableSpace Ω}
    [Countable ι] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [IsCompletelyPseudoMetrizableSpace E] {f : ι → Ω → E}
    (hf : ∀ i : ι, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑' i : ι, f i ω) :=
  StronglyMeasurable.tsum hf

/-- If each summand is Bochner integrable and $\sum_i \mathbf{E}[\|F_i\|] < \infty$, then the
pointwise series $\sum'_i F_i$ is Bochner integrable. -/
theorem integrable_tsum_of_summable_integral_norm {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Countable ι] [NormedAddCommGroup E]
    [IsCompletelyPseudoMetrizableSpace E] {F : ι → Ω → E}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ) :
    Integrable (fun ω ↦ ∑' i, F i ω) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun i ↦ (hF_int i).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hterm (i : ι) : ∫⁻ ω, ‖F i ω‖ₑ ∂μ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := by
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hF_int i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (F i ω))]
    simp only [coe_nnNorm]
  have hlt : ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂μ < ⊤ := by
    simp_rw [hterm]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs)
  calc
    ∫⁻ ω, ‖∑' i, F i ω‖ₑ ∂μ
      ≤ ∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂μ := lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂μ :=
          lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm
    _ < ⊤ := hlt

namespace MultitypeBranchingProcess

section

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-! ### 1. Full-Tree Definitions (Subsection 2.3) -/

/-- Node offspring exponential integral matrix
$\left(\int_S \exp(\lambda, x - s)_{l, m} \, \xi_u^{i, j}(\mathrm{d}s)\right)_{(l, i), (m, j)}$
in $\mathbb{C}^{(k \times p) \times (k \times p)}$ on the full infinite Ulam–Harris tree. -/
def nodeExpIntegral (k : ℕ) (lam : ℂ) (x : ℝ) (S : Set ℝ) (u : List ℕ) (ω : Ω) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℂ :=
  Matrix.of fun (ri mj : Fin k × Fin p) ↦
    ∫ s in S, expMatrix k lam (x - s) ri.1 mj.1 ∂(B.offspringPointProcess u ri.2 mj.2 ω)

theorem nodeExpIntegral_def (k : ℕ) (lam : ℂ) (x : ℝ) (S : Set ℝ) (u : List ℕ) (ω : Ω) :
    B.nodeExpIntegral k lam x S u ω = Matrix.of fun (ri mj : Fin k × Fin p) ↦
      ∫ s in S, expMatrix k lam (x - s) ri.1 mj.1 ∂(B.offspringPointProcess u ri.2 mj.2 ω) := by
  rfl

@[simp]
theorem nodeExpIntegral_apply (k : ℕ) (lam : ℂ) (x : ℝ) (S : Set ℝ) (u : List ℕ) (ω : Ω)
    (ri mj : Fin k × Fin p) :
    B.nodeExpIntegral k lam x S u ω ri mj =
      ∫ s in S, expMatrix k lam (x - s) ri.1 mj.1 ∂(B.offspringPointProcess u ri.2 mj.2 ω) := by
  rfl

/-- Random reproduction matrix $Z_u(\lambda) := \left(\int_{[0, \infty)} \exp(\lambda, -s)
\otimes \boldsymbol{\xi}_u(\mathrm{d}s)\right) \vec{\mathbf{A}}_\lambda \in
\mathbb{C}^{(k \times p) \times p}$ (`arXiv:2507.21887v1`, Subsection 2.3, line 658). -/
def reprodZ (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (ω : Ω) :
    Matrix (Fin k × Fin p) (Fin p) ℂ :=
  B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω * stackPoleMatrices A

theorem reprodZ_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (u : List ℕ) (ω : Ω) :
    B.reprodZ lam A u ω = B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω * stackPoleMatrices A := by
  rfl

/-- Centered node innovation matrix $Y_u(\lambda) := Z_u(\lambda) - \vec{\mathbf{A}}_\lambda
\in \mathbb{C}^{(k \times p) \times p}$ (`arXiv:2507.21887v1`, Subsection 2.3, Eq. (2.14),
line 668). -/
def reprodY (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (ω : Ω) :
    Matrix (Fin k × Fin p) (Fin p) ℂ :=
  B.reprodZ lam A u ω - stackPoleMatrices A

theorem reprodY_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (u : List ℕ) (ω : Ω) :
    B.reprodY lam A u ω = B.reprodZ lam A u ω - stackPoleMatrices A := by rfl

/-- Matrix-valued random characteristic $\phi_{\lambda, u}(t) := \mathbf{1}_{[0, \infty)}(t)
\left(\int_{(t, \infty)} \exp(\lambda, t - s) \otimes \boldsymbol{\xi}_u(\mathrm{d}s)\right)
\vec{\mathbf{A}}_\lambda$ (`arXiv:2507.21887v1`, Eq. (2.14b) / `\label{eq:philambda}`,
line 678). -/
def characteristicPhi (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (u : List ℕ) (t : ℝ) (ω : Ω) : Matrix (Fin k × Fin p) (Fin p) ℂ :=
  if 0 ≤ t then B.nodeExpIntegral k lam t (Set.Ioi t) u ω * stackPoleMatrices A else 0

theorem characteristicPhi_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (u : List ℕ) (t : ℝ) (ω : Ω) :
    B.characteristicPhi lam A u t ω =
      if 0 ≤ t then B.nodeExpIntegral k lam t (Set.Ioi t) u ω * stackPoleMatrices A else 0 := by
  rfl

/-- Complex Nerman-type martingale $W_t(\lambda) := \exp(\lambda, -t) \sum_{u \in \mathcal{T}}
(\mathbf{I}_k \otimes \mathsf{e}_{\tau(u)}) \phi_{\lambda, u}(t - S(u))$ on the full infinite
Ulam–Harris tree (`arXiv:2507.21887v1`, Eq. (2.15), line 684). -/
def nermanMartingale (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) : Matrix (Fin k) (Fin p) ℂ :=
  if 0 ≤ t then
    expMatrix k lam (-t) *
      ∑' u : List ℕ,
        {ω' : Ω | u ∈ B.familyTree ω'}.indicator
          (fun ω' ↦
            kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
              B.characteristicPhi lam A u (t - (B.birthTime u ω').toReal) ω') ω
  else 0

theorem nermanMartingale_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) :
    B.nermanMartingale lam A t ω =
      if 0 ≤ t then
        expMatrix k lam (-t) *
          ∑' u : List ℕ,
            {ω' : Ω | u ∈ B.familyTree ω'}.indicator
              (fun ω' ↦
                kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
                  B.characteristicPhi lam A u (t - (B.birthTime u ω').toReal) ω') ω
      else 0 := by
  rfl

/-- Coming-generation representation $\sum_{w \in \mathcal{C}_t}
(\exp(\lambda, -S(w)) \otimes \mathsf{e}_{\tau(w)}) \vec{\mathbf{A}}_\lambda$
(`arXiv:2507.21887v1`, Eq. (2.17), line 700). -/
def nermanComingSum (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) : Matrix (Fin k) (Fin p) ℂ :=
  if 0 ≤ t then
    ∑' w : List ℕ,
      {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
        (fun ω' ↦
          kroneckerRow (expMatrix k lam (-(B.birthTime w ω').toReal)) (B.nodeType w ω') *
            stackPoleMatrices A) ω
  else 0

theorem nermanComingSum_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) :
    B.nermanComingSum lam A t ω =
      if 0 ≤ t then
        ∑' w : List ℕ,
          {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
            (fun ω' ↦
              kroneckerRow (expMatrix k lam (-(B.birthTime w ω').toReal)) (B.nodeType w ω') *
                stackPoleMatrices A) ω
      else 0 := by
  rfl

/-- Innovation series representation $(\mathbf{I}_k \otimes \mathsf{e}_{\tau(\varnothing)})
\vec{\mathbf{A}}_\lambda + \sum_{u \in \mathcal{T},\, S(u) \le t}
(\exp(\lambda, -S(u)) \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda)$
(`arXiv:2507.21887v1`, Section 4, Eq. (4.2), line 982). -/
def nermanInnovationSum (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) : Matrix (Fin k) (Fin p) ℂ :=
  if 0 ≤ t then
    kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A +
      ∑' u : List ℕ,
        {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
          (fun ω' ↦
            kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
              B.reprodY lam A u ω') ω
  else 0

theorem nermanInnovationSum_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (ω : Ω) :
    B.nermanInnovationSum lam A t ω =
      if 0 ≤ t then
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A +
          ∑' u : List ℕ,
            {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
              (fun ω' ↦
                kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
                  B.reprodY lam A u ω') ω
      else 0 := by
  rfl

/-! ### 2. Measurability, Factorization, Identical Distribution, and Zero-Mean `reprodY` -/

private lemma offspringPointProcess_eq_pointProcessOfSlice (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringPointProcess u i j ω =
      pointProcessOfSlice (fun c ↦ (B.birthDelay u i c ω, B.childType u i c ω)) j := by
  rw [offspringPointProcess_def, pointProcessOfSlice]

private def reprodExpArray (k : ℕ) (lam : ℂ) (arr : Fin p → ℕ → ℝ≥0∞ × Fin p) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℂ :=
  Matrix.of fun (ri mj : Fin k × Fin p) ↦
    ∫ s in Set.Ici (0 : ℝ), expMatrix k lam (0 - s) ri.1 mj.1
      ∂(pointProcessOfSlice (arr ri.2) mj.2)

private lemma nodeExpIntegral_Ici_eq_reprodExpArray (k : ℕ) (lam : ℂ) (u : List ℕ) (ω : Ω) :
    B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω = reprodExpArray k lam (B.reproduction u ω) := by
  ext ⟨l, i⟩ ⟨m, j⟩
  rw [nodeExpIntegral_apply, reprodExpArray, Matrix.of_apply,
    B.offspringPointProcess_eq_pointProcessOfSlice]
  have hslice : pointProcessOfSlice (fun c ↦ (B.birthDelay u i c ω, B.childType u i c ω)) j =
      pointProcessOfSlice (B.reproduction u ω i) j :=
    congrArg (fun arr ↦ pointProcessOfSlice arr j)
      (funext fun c ↦ (B.reproduction_apply u ω i c).symm)
  rw [hslice]

private lemma measurable_reprodExpArray (k : ℕ) (lam : ℂ) :
    Measurable (reprodExpArray (p := p) k lam) := by
  refine Measurable.of_eval_matrix _ fun ⟨l, i⟩ ⟨m, j⟩ ↦ ?_
  have harr1 : ∀ c : ℕ, Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i c).1) :=
    fun c ↦ measurable_fst.comp ((measurable_pi_apply c).comp (measurable_pi_apply i))
  have harr2 : ∀ c : ℕ, Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i c).2) :=
    fun c ↦ measurable_snd.comp ((measurable_pi_apply c).comp (measurable_pi_apply i))
  have hP : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ici (0 : ℝ)} :=
    isClosed_Ici.measurableSet.preimage measurable_snd
  have hm := measurable_pointProcessOfSlice_setIntegral
    (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ arr i) j harr1 harr2
    (fun _ ↦ (0 : ℝ)) measurable_const
    (fun _ s ↦ s ∈ Set.Ici (0 : ℝ)) hP (fun q₁ q₂ ↦ expMatrix k lam (q₁ - q₂) l m)
    (measurable_expMatrix_sub k lam l m)
  simpa only [reprodExpArray, Matrix.of_apply, Set.ofPred_mem_eq] using hm

/-- `B.reprodZ lam A u` factors measurably through `B.reproduction u`. -/
theorem stronglyMeasurable_reprodZ_comap (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (B.reproduction u) inferInstance]
      (B.reprodZ lam A u) := by
  let F : (Fin p → ℕ → ℝ≥0∞ × Fin p) → Matrix (Fin k × Fin p) (Fin p) ℂ :=
    fun arr ↦ reprodExpArray k lam arr * stackPoleMatrices A
  have hF_sm : StronglyMeasurable F := by
    refine stronglyMeasurable_matrix_of_apply fun ri j ↦ ?_
    change StronglyMeasurable (fun arr ↦
      ∑ mj : Fin k × Fin p, reprodExpArray k lam arr ri mj * stackPoleMatrices A mj j)
    exact (Finset.measurable_sum Finset.univ fun mj _ ↦
      ((measurable_reprodExpArray k lam).eval_matrix).mul_const _).stronglyMeasurable
  have hEq : B.reprodZ lam A u = F ∘ B.reproduction u := by
    ext ω ri j
    rw [reprodZ_def, B.nodeExpIntegral_Ici_eq_reprodExpArray, Function.comp_apply]
  rw [hEq]
  exact hF_sm.comp_measurable (comap_measurable (B.reproduction u))

/-- `B.reprodY lam A u` factors measurably through `B.reproduction u`. -/
theorem stronglyMeasurable_reprodY_comap (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (B.reproduction u) inferInstance]
      (B.reprodY lam A u) := by
  have hEq : B.reprodY lam A u = fun ω ↦ B.reprodZ lam A u ω - stackPoleMatrices A := by
    ext ω ri j; rw [reprodY_def, Matrix.sub_apply]
  rw [hEq]
  exact (B.stronglyMeasurable_reprodZ_comap lam A u).sub stronglyMeasurable_const

/-- `B.reprodZ lam A u` is strongly measurable with respect to `B.nodeSigma u`. -/
theorem stronglyMeasurable_reprodZ_nodeSigma (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    StronglyMeasurable[B.nodeSigma u] (B.reprodZ lam A u) :=
  (B.stronglyMeasurable_reprodZ_comap lam A u).mono
    (B.measurable_reproduction_nodeSigma u).comap_le

/-- `B.reprodY lam A u` is strongly measurable with respect to `B.nodeSigma u`. -/
theorem stronglyMeasurable_reprodY_nodeSigma (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    StronglyMeasurable[B.nodeSigma u] (B.reprodY lam A u) :=
  (B.stronglyMeasurable_reprodY_comap lam A u).mono
    (B.measurable_reproduction_nodeSigma u).comap_le

/-- Under `IsIIDBranchingLaw`, `B.reprodY lam A u` is identically distributed with
`B.reprodY lam A []`. -/
theorem identDistrib_reprodY {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    IdentDistrib (B.reprodY lam A u) (B.reprodY lam A []) P P := by
  let F : (Fin p → ℕ → ℝ≥0∞ × Fin p) → Matrix (Fin k × Fin p) (Fin p) ℂ :=
    fun arr ↦ reprodExpArray k lam arr * stackPoleMatrices A - stackPoleMatrices A
  have hF_meas : Measurable F := by
    refine Measurable.of_eval_matrix F fun ri j ↦ ?_
    change Measurable (fun arr ↦
      (∑ mj : Fin k × Fin p, reprodExpArray k lam arr ri mj * stackPoleMatrices A mj j) -
        stackPoleMatrices A ri j)
    exact (Finset.measurable_sum Finset.univ fun mj _ ↦
      ((measurable_reprodExpArray k lam).eval_matrix).mul_const _).sub_const _
  have hId_rep : IdentDistrib (B.reproduction u) (B.reproduction []) P P :=
    ⟨(B.measurable_reproduction u).aemeasurable, (B.measurable_reproduction []).aemeasurable,
      hLaw.identDistrib u⟩
  have hcomp := hId_rep.comp hF_meas
  have hFu : F ∘ B.reproduction u = B.reprodY lam A u := by
    ext ω ri j; simp [F, reprodY_def, reprodZ_def, B.nodeExpIntegral_Ici_eq_reprodExpArray]
  have hF0 : F ∘ B.reproduction [] = B.reprodY lam A [] := by
    ext ω ri j; simp [F, reprodY_def, reprodZ_def, B.nodeExpIntegral_Ici_eq_reprodExpArray]
  rwa [hFu, hF0] at hcomp

end

/-- Strong measurability of $\omega \mapsto \exp(\lambda, -S(u)(\omega)) \otimes
\mathsf{e}_{\tau(u)(\omega)}$ with respect to any $\sigma$-algebra $m$ making $S(u)$ and
$\tau(u)$ measurable. -/
theorem stronglyMeasurable_kroneckerRow_expMatrix {p : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)
    (u : List ℕ) (k : ℕ) (lam : ℂ)
    (hb : Measurable[m] (B.birthTime u)) (ht : Measurable[m] (B.nodeType u)) :
    StronglyMeasurable[m] (fun ω ↦
      kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω)) := by
  refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
  have h1 : StronglyMeasurable[m] (fun ω ↦ expMatrix k lam (-(B.birthTime u ω).toReal) r l) :=
    ((continuous_expMatrix_neg_apply k lam r l).measurable.comp
      (ENNReal.measurable_toReal.comp hb)).stronglyMeasurable
  have h2 : MeasurableSet[m] {ω : Ω | B.nodeType u ω = i} := ht (measurableSet_singleton i)
  have hEq : (fun ω ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
      (B.nodeType u ω) r (l, i)) =
      {ω : Ω | B.nodeType u ω = i}.indicator
        (fun ω ↦ expMatrix k lam (-(B.birthTime u ω).toReal) r l) := by
    ext ω
    by_cases h : B.nodeType u ω = i <;>
      simp [kroneckerRow_apply, Set.indicator_apply, h, eq_comm]
  rw [hEq]
  exact h1.indicator h2

section

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-- For every node $u \in \mathcal{I}$ and $t \ge 0$, the characteristic summand
$\mathbf{1}_{\{u \in \mathcal{T}\}} (\mathbf{I}_k \otimes \mathsf{e}_{\tau(u)})
\phi_{\lambda, u}(t - S(u))$ is strongly measurable with respect to `B.nodeSigma u`. -/
theorem stronglyMeasurable_characteristicPhi_sub_nodeSigma (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (t : ℝ≥0) :
    StronglyMeasurable[B.nodeSigma u]
      ({ω' : Ω | u ∈ B.familyTree ω'}.indicator fun ω' ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
          B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') := by
  let x : Ω → ℝ := fun ω ↦ (t : ℝ) - (B.birthTime u ω).toReal
  have hx : Measurable[B.nodeSigma u] x :=
    measurable_const.sub (ENNReal.measurable_toReal.comp (B.measurable_birthTime_nodeSigma u))
  have hP : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hnode_entry : ∀ (ri mj : Fin k × Fin p),
      StronglyMeasurable[B.nodeSigma u]
        (fun ω ↦ B.nodeExpIntegral k lam (x ω) (Set.Ioi (x ω)) u ω ri mj) := by
    intro ⟨l, i⟩ ⟨m, j⟩
    have hm := @measurable_pointProcessOfSlice_setIntegral p Ω (B.nodeSigma u)
      (fun ω c ↦ (B.birthDelay u i c ω, B.childType u i c ω)) j
      (fun c ↦ by
        have hfn : (fun ω ↦ (B.birthDelay u i c ω, B.childType u i c ω).1) =
            fun ω ↦ (B.reproduction u ω i c).1 := by
          ext ω; rw [B.reproduction_apply]
        change Measurable[B.nodeSigma u] _
        rw [hfn]
        exact measurable_fst.comp ((measurable_pi_apply c).comp
          ((measurable_pi_apply i).comp (B.measurable_reproduction_nodeSigma u))))
      (fun c ↦ by
        have hfn : (fun ω ↦ (B.birthDelay u i c ω, B.childType u i c ω).2) =
            fun ω ↦ (B.reproduction u ω i c).2 := by
          ext ω; rw [B.reproduction_apply]
        change Measurable[B.nodeSigma u] _
        rw [hfn]
        exact measurable_snd.comp ((measurable_pi_apply c).comp
          ((measurable_pi_apply i).comp (B.measurable_reproduction_nodeSigma u))))
      x hx (fun a s ↦ a < s) hP (fun q₁ q₂ ↦ expMatrix k lam (q₁ - q₂) l m)
      (measurable_expMatrix_sub k lam l m)
    have hEq : (fun ω ↦ B.nodeExpIntegral k lam (x ω) (Set.Ioi (x ω)) u ω (l, i) (m, j)) =
        fun ω ↦ ∫ s in {s : ℝ | x ω < s}, expMatrix k lam (x ω - s) l m
          ∂(pointProcessOfSlice (fun c ↦ (B.birthDelay u i c ω, B.childType u i c ω)) j) := by
      ext ω
      rw [nodeExpIntegral_apply, B.offspringPointProcess_eq_pointProcessOfSlice]; rfl
    rw [hEq]
    exact hm.stronglyMeasurable
  have hphi_sub : StronglyMeasurable[B.nodeSigma u]
      (fun ω ↦ B.characteristicPhi lam A u (x ω) ω) := by
    have hmat_sm : StronglyMeasurable[B.nodeSigma u]
        (fun ω ↦ B.nodeExpIntegral k lam (x ω) (Set.Ioi (x ω)) u ω * stackPoleMatrices A) :=
      stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_of_apply hnode_entry)
        stronglyMeasurable_const
    have hEq : (fun ω ↦ B.characteristicPhi lam A u (x ω) ω) =
        {ω : Ω | 0 ≤ x ω}.indicator
          (fun ω ↦ B.nodeExpIntegral k lam (x ω) (Set.Ioi (x ω)) u ω * stackPoleMatrices A) := by
      ext ω ri j; simp [characteristicPhi_def, Set.indicator_apply]
    rw [hEq]
    exact hmat_sm.indicator (hx measurableSet_Ici)
  have hK_sm : StronglyMeasurable[B.nodeSigma u]
      (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω)) := by
    refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
    exact ((Measurable.of_discrete (f := fun q : Fin p ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) q r (l, i))).comp
        (B.measurable_nodeType_nodeSigma u)).stronglyMeasurable
  have hfam : MeasurableSet[B.nodeSigma u] {ω : Ω | u ∈ B.familyTree ω} := by
    rw [show {ω : Ω | u ∈ B.familyTree ω} = {ω : Ω | B.birthTime u ω < ⊤} by
      ext ω; exact B.mem_familyTree_iff]
    exact (B.measurable_birthTime_nodeSigma u) measurableSet_Iio
  exact (stronglyMeasurable_matrix_mul hK_sm hphi_sub).indicator hfam

/-- `B.nermanMartingale lam A (t : ℝ)` is strongly adapted to `B.cmjFiltration`. -/
theorem stronglyAdapted_nermanMartingale (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    StronglyAdapted B.cmjFiltration (fun t : ℝ≥0 ↦ B.nermanMartingale lam A (t : ℝ)) := by
  intro t
  have hterm : ∀ u : List ℕ, StronglyMeasurable[B.cmjFiltration t]
      ({ω' : Ω | u ∈ B.familyTree ω'}.indicator fun ω' ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
          B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') := by
    intro u
    have hEq : ({ω' : Ω | u ∈ B.familyTree ω'}.indicator fun ω' ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
          B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') =
        {ω : Ω | B.birthTime u ω ≤ (t : ℝ≥0∞)}.indicator
          ({ω' : Ω | u ∈ B.familyTree ω'}.indicator fun ω' ↦
            kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
              B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') := by
      ext ω
      by_cases hle : B.birthTime u ω ≤ (t : ℝ≥0∞)
      · conv_rhs => rw [Set.indicator_of_mem hle]
      · conv_rhs => rw [Set.indicator_of_notMem hle]
        by_cases hfam : u ∈ B.familyTree ω
        · have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := hfam
          have hfin : B.birthTime u ω < ⊤ := (B.mem_familyTree_iff).mp hfam
          have hlt_real : (t : ℝ) < (B.birthTime u ω).toReal := by
            simpa [ENNReal.coe_toReal] using
              (ENNReal.toReal_strict_mono hfin.ne (lt_of_not_ge hle))
          have hnot0 : ¬ (0 ≤ (t : ℝ) - (B.birthTime u ω).toReal) := by linarith
          rw [Set.indicator_of_mem hmem]
          simp [characteristicPhi_def, hnot0]
        · have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω'} := hfam
          rw [Set.indicator_of_notMem hnot]
    rw [hEq]
    exact B.stronglyMeasurable_indicator_birthTime_le_cmjFiltration
      (B.stronglyMeasurable_characteristicPhi_sub_nodeSigma lam A u t)
  have htsum : StronglyMeasurable[B.cmjFiltration t] (fun ω ↦ ∑' u : List ℕ,
      {ω' : Ω | u ∈ B.familyTree ω'}.indicator (fun ω' ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
          B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') ω) :=
    stronglyMeasurable_tsum_sub hterm
  have hfn : (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω) =
      fun ω ↦ expMatrix k lam (-(t : ℝ)) * ∑' u : List ℕ,
        {ω' : Ω | u ∈ B.familyTree ω'}.indicator (fun ω' ↦
          kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
            B.characteristicPhi lam A u ((t : ℝ) - (B.birthTime u ω').toReal) ω') ω := by
    ext ω; simp only [nermanMartingale_def, t.coe_nonneg, ↓reduceIte]
  change StronglyMeasurable[B.cmjFiltration t] (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω)
  rw [hfn]
  exact (matrixMulLeftCLM (expMatrix k lam (-(t : ℝ)))).continuous.comp_stronglyMeasurable htsum

/-- `B.ancestorSigma` is contained in `B.cmjFiltration t` for every $t \ge 0$. -/
theorem ancestorSigma_le_cmjFiltration (t : ℝ≥0) :
    B.ancestorSigma ≤ B.cmjFiltration t := by
  have h1 : B.ancestorSigma ≤ B.nodeSigma [] := by
    rw [nodeSigma_def, reproSetSigma_def]
    exact le_sup_left
  intro E hE
  have hEq : E = E ∩ {ω : Ω | B.birthTime [] ω ≤ (t : ℝ≥0∞)} := by
    ext ω; simp [B.birthTime_nil]
  rw [hEq]
  exact B.measurableSet_cmjFiltration_of_mem_nodeSigma (h1 E hE)

/-- Strong measurability of each individual innovation summand at horizon $t$ with respect to
`B.cmjFiltration t`. -/
theorem stronglyMeasurable_innovationTerm_cmjFiltration (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (t : ℝ≥0) :
    StronglyMeasurable[B.cmjFiltration t]
      ({ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
        fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
          B.reprodY lam A u ω') := by
  have hpre : StronglyMeasurable[B.nodeSigma u] (fun ω ↦
      kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
        B.reprodY lam A u ω) :=
    stronglyMeasurable_matrix_mul
      (B.stronglyMeasurable_kroneckerRow_expMatrix u k lam
        (B.measurable_birthTime_nodeSigma u) (B.measurable_nodeType_nodeSigma u))
      (B.stronglyMeasurable_reprodY_nodeSigma lam A u)
  have hEq :
      ({ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
        fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
          B.reprodY lam A u ω') =
      {ω : Ω | B.birthTime u ω ≤ (t : ℝ≥0∞)}.indicator (fun ω ↦
        kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodY lam A u ω) := by
    ext ω
    rw [ENNReal.ofReal_coe_nnreal]
    by_cases hle : B.birthTime u ω ≤ (t : ℝ≥0∞)
    · have hfin : u ∈ B.familyTree ω :=
        (B.mem_familyTree_iff).mpr (lt_of_le_of_lt hle ENNReal.coe_lt_top)
      have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ (t : ℝ≥0∞)} :=
        ⟨hfin, hle⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hle]
    · have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ (t : ℝ≥0∞)} :=
        fun h ↦ hle h.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hle]
  rw [hEq]
  exact B.stronglyMeasurable_indicator_birthTime_le_cmjFiltration hpre

/-- `B.nermanInnovationSum lam A (t : ℝ)` is strongly adapted to `B.cmjFiltration`. -/
theorem stronglyAdapted_nermanInnovationSum (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    StronglyAdapted B.cmjFiltration (fun t : ℝ≥0 ↦ B.nermanInnovationSum lam A (t : ℝ)) := by
  intro t
  have hanc : StronglyMeasurable[B.cmjFiltration t] (fun ω ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A) := by
    refine stronglyMeasurable_matrix_of_apply fun r j ↦ ?_
    have hanc0 : Measurable[B.ancestorSigma] B.ancestorType := by
      rw [B.ancestorSigma_def]
      exact comap_measurable B.ancestorType
    have hanc_m : Measurable[B.cmjFiltration t] B.ancestorType :=
      hanc0.mono (B.ancestorSigma_le_cmjFiltration t) le_rfl
    exact ((Measurable.of_discrete (f := fun i : Fin p ↦
      (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) i * stackPoleMatrices A) r j)).comp
        hanc_m).stronglyMeasurable
  have htsum : StronglyMeasurable[B.cmjFiltration t] (fun ω ↦ ∑' u : List ℕ,
      {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
          B.reprodY lam A u ω') ω) :=
    stronglyMeasurable_tsum_sub fun u ↦
      B.stronglyMeasurable_innovationTerm_cmjFiltration lam A u t
  have hfn : (fun ω ↦ B.nermanInnovationSum lam A (t : ℝ) ω) = fun ω ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A +
        ∑' u : List ℕ,
          {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
            (fun ω' ↦
              kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
                B.reprodY lam A u ω') ω := by
    ext ω; simp only [nermanInnovationSum_def, t.coe_nonneg, ↓reduceIte]
  change StronglyMeasurable[B.cmjFiltration t] (fun ω ↦ B.nermanInnovationSum lam A (t : ℝ) ω)
  rw [hfn]
  exact hanc.add htsum

/-- Finiteness of $\int_{[0, \infty)} \|\exp(\lambda, -s)_{l, m}\| \, \mu^{i, j}(\mathrm{d}s)$
for $\lambda \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$. -/
theorem lintegral_enorm_expMatrix_neg_intensityMeasure_lt_top {P : Measure Ω}
    (k : ℕ) {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (l m : Fin k) (i j : Fin p) :
    ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ ∂(B.intensityMeasure P i j) < ⊤ := by
  by_cases hlm : (l : ℕ) ≤ (m : ℕ)
  · let d : ℕ := (m : ℕ) - (l : ℕ)
    have hint_on := B.integrableOn_neg_pow_mul_cexp_intensityMeasure hlam d i j
    have hsm : IntegrableOn (fun s : ℝ ↦ expMatrix k lam (-s) l m) (Set.Ici (0 : ℝ))
        (B.intensityMeasure P i j) := by
      have hmul : IntegrableOn (fun s : ℝ ↦ (d.factorial : ℂ)⁻¹ *
          ((-s : ℂ) ^ d * Complex.exp (-lam * (s : ℂ)))) (Set.Ici (0 : ℝ))
          (B.intensityMeasure P i j) :=
        hint_on.const_mul (d.factorial : ℂ)⁻¹
      refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ici
      rw [expMatrix_apply_of_le lam (-s) hlm]
      simp only [Complex.ofReal_neg, mul_neg, neg_mul, d]; ring
    exact hsm.2
  · have hzero : (fun s : ℝ ↦ ‖expMatrix k lam (-s) l m‖ₑ) = fun _ ↦ 0 := by
      ext s; rw [expMatrix_apply_of_gt lam (-s) (not_le.mp hlm)]; simp
    rw [hzero, lintegral_zero]
    exact ENNReal.zero_lt_top

/-- Integrability and expectation identity for `B.nodeExpIntegral k lam 0 (Set.Ici 0) u`
(`arXiv:2507.21887v1`, Eq. (2.8)). -/
theorem integrable_nodeExpIntegral_Ici {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    (k : ℕ) {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P)) (u : List ℕ) :
    let D : ℕ → Matrix (Fin p) (Fin p) ℂ := fun r ↦
      (r.factorial : ℂ)⁻¹ • Matrix.of fun a b ↦
        iteratedDeriv r (fun w ↦ B.laplaceMatrix P w a b) lam
    Integrable (B.nodeExpIntegral k lam 0 (Set.Ici 0) u) P ∧
      (∀ ri mj : Fin k × Fin p,
        Integrable (fun ω ↦ B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω ri mj) P ∧
        ∫ ω, B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω ri mj ∂P = blockLaplaceMatrix k D ri mj) ∧
      ∫ ω, B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω ∂P = blockLaplaceMatrix k D := by
  intro D
  have hentry : ∀ ri mj : Fin k × Fin p,
      Integrable (fun ω ↦ B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω ri mj) P ∧
      ∫ ω, B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω ri mj ∂P = blockLaplaceMatrix k D ri mj := by
    rintro ⟨l, i⟩ ⟨m, j⟩
    have hm_exp : Measurable (fun s : ℝ ↦ expMatrix k lam (-s) l m) :=
      (continuous_expMatrix_neg_apply k lam l m).measurable
    have hfin : ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖₊
        ∂(B.intensityMeasure P i j) < ⊤ := by
      simpa [eNorm_eq_nnNorm] using
        B.lintegral_enorm_expMatrix_neg_intensityMeasure_lt_top k hlam l m i j
    obtain ⟨_, hint_P, hint_eq⟩ := B.integral_intensityMeasure_eq hLaw u i j hm_exp hfin
    have hblock := B.blockLaplaceMatrix_laplaceMatrix_apply k hlam l m i j
    have hfn : (fun ω ↦ B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω (l, i) (m, j)) =
        fun ω ↦ ∫ s in Set.Ici (0 : ℝ), expMatrix k lam (-s) l m
          ∂(B.offspringPointProcess u i j ω) := by
      ext ω; simp [nodeExpIntegral_apply]
    rw [hfn]
    exact ⟨hint_P, by rw [← hint_eq, ← hblock]⟩
  have hint_mat : Integrable (B.nodeExpIntegral k lam 0 (Set.Ici 0) u) P :=
    integrable_matrix_of_apply fun ri mj ↦ (hentry ri mj).1
  refine ⟨hint_mat, hentry, ?_⟩
  ext ri mj
  rw [integral_matrix_apply hint_mat ri mj, (hentry ri mj).2]

/-- `P`-integrability of $Z_u(\lambda)$. -/
theorem integrable_reprodZ {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    Integrable (B.reprodZ lam A u) P := by
  have hint := (B.integrable_nodeExpIntegral_Ici hLaw k hlam u).1
  change Integrable (fun ω ↦ (matrixMulRightCLM (stackPoleMatrices A))
    (B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω)) P
  exact (matrixMulRightCLM (stackPoleMatrices A)).integrable_comp hint

/-- `P`-integrability of $Y_u(\lambda)$. -/
theorem integrable_reprodY {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) :
    Integrable (B.reprodY lam A u) P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hZ := B.integrable_reprodZ hLaw hlam A u
  have hfn : B.reprodY lam A u = fun ω ↦ B.reprodZ lam A u ω - stackPoleMatrices A := by
    ext ω ri j; rw [reprodY_def, Matrix.sub_apply]
  rw [hfn]
  exact hZ.sub (integrable_const _)

/-- Mean identity $\mathbf{E}[Z_u(\lambda)] = \vec{\mathbf{A}}_\lambda$
(`arXiv:2507.21887v1`, Eq. (2.12), line 662). -/
theorem integral_reprodZ_eq_stackPoleMatrices {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (u : List ℕ) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, B.reprodZ lam A u ω ∂P = stackPoleMatrices A := by
  intro A
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have hint := B.integrable_nodeExpIntegral_Ici hLaw k hlam u
  have hfix := (resolvent_pole_fixed_point_of_analytic (B.analyticAt_laplaceMatrix hlam) hdet0
    (B.eventually_det_one_sub_laplaceMatrix_ne_zero hA2 hlam)).2.2.2.2.2.2.2.1
  have hEq : B.reprodZ lam A u =
      fun ω ↦ B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω * stackPoleMatrices A :=
    funext fun ω ↦ B.reprodZ_def lam A u ω
  rw [hEq, integral_matrix_mul_const hint.1, hint.2.2]
  exact hfix

/-- Mean-zero innovation identity $\mathbf{E}[Y_u(\lambda)] = 0$
(`arXiv:2507.21887v1`, Subsection 2.3, line 670). -/
theorem integral_reprodY_eq_zero {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (u : List ℕ) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, B.reprodY lam A u ω ∂P = 0 := by
  intro A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hZ := B.integrable_reprodZ hLaw hlam A u
  have hfn : B.reprodY lam A u = fun ω ↦ B.reprodZ lam A u ω - stackPoleMatrices A := by
    ext ω ri j; rw [reprodY_def, Matrix.sub_apply]
  rw [hfn, integral_sub hZ (integrable_const _),
    B.integral_reprodZ_eq_stackPoleMatrices hLaw hA2 hlam hdet0 u, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp only [A]
  rw [sub_self]

end

/-- Vanishing expectation $\mathbf{E}[M \cdot Y_u(\lambda)] = 0$ when $M$ is bounded and
`m`-strongly measurable for a sub-$\sigma$-algebra `m` independent of $\boldsymbol{\xi}_u$. -/
theorem integral_mul_reprodY_eq_zero_of_indep {p : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)
    {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (u : List ℕ) (hm : m ≤ mΩ)
    (hind : Indep m (MeasurableSpace.comap (B.reproduction u) inferInstance) P)
    {M : Ω → Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P) lam))
      (Fin (resolventPoleOrder (B.laplaceMatrix P) lam) × Fin p) ℂ}
    (hM_sm : StronglyMeasurable[m] M) {C : ℝ} (hM_bdd : ∀ ω, ‖M ω‖ ≤ C) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    Integrable (fun ω ↦ M ω * B.reprodY lam A u ω) P ∧
      ∫ ω, M ω * B.reprodY lam A u ω ∂P = 0 := by
  intro A
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hY_sm : StronglyMeasurable (B.reprodY lam A u) :=
    (B.stronglyMeasurable_reprodY_nodeSigma lam A u).mono (B.nodeSigma_le u)
  have hM_sm' : StronglyMeasurable M := hM_sm.mono hm
  have hMY_sm := stronglyMeasurable_matrix_mul hM_sm' hY_sm
  have hY_int := B.integrable_reprodY hLaw hlam A u
  have hMY_int : Integrable (fun ω ↦ M ω * B.reprodY lam A u ω) P := by
    refine (hY_int.norm.const_mul (max C 0)).mono' hMY_sm.aestronglyMeasurable ?_
    filter_upwards with ω
    exact (Matrix.l2_opNorm_mul (M ω) (B.reprodY lam A u ω)).trans
      (mul_le_mul_of_nonneg_right ((hM_bdd ω).trans (le_max_left C 0)) (norm_nonneg _))
  refine ⟨hMY_int, ?_⟩
  ext r j
  rw [integral_matrix_apply hMY_int r j, Matrix.zero_apply]
  have hsum_fn : (fun ω ↦ (M ω * B.reprodY lam A u ω) r j) =
      fun ω ↦ ∑ cl : Fin k × Fin p, M ω r cl * B.reprodY lam A u ω cl j := by
    ext ω; rw [Matrix.mul_apply]
  have hcl_int : ∀ cl : Fin k × Fin p,
      Integrable (fun ω ↦ M ω r cl * B.reprodY lam A u ω cl j) P := fun cl ↦ by
    have hM_cl : StronglyMeasurable (fun ω ↦ M ω r cl) :=
      (matrixEntryCLM r cl).continuous.comp_stronglyMeasurable hM_sm'
    have hY_cl : Integrable (fun ω ↦ B.reprodY lam A u ω cl j) P :=
      (matrixEntryCLM cl j).integrable_comp hY_int
    refine (hY_cl.norm.const_mul (max C 0)).mono'
      (hM_cl.aestronglyMeasurable.mul hY_cl.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((Matrix.norm_apply_le_l2_opNorm (M ω) r cl).trans ((hM_bdd ω).trans (le_max_left C 0)))
      (norm_nonneg _)
  rw [hsum_fn, integral_finsetSum Finset.univ fun cl _ ↦ hcl_int cl]
  refine Finset.sum_eq_zero fun cl _ ↦ ?_
  have hM_cl_sm : StronglyMeasurable[m] (fun ω ↦ M ω r cl) :=
    (matrixEntryCLM r cl).continuous.comp_stronglyMeasurable hM_sm
  have hY_cl_sm : StronglyMeasurable[MeasurableSpace.comap (B.reproduction u) inferInstance]
      (fun ω ↦ B.reprodY lam A u ω cl j) :=
    (matrixEntryCLM cl j).continuous.comp_stronglyMeasurable
      (B.stronglyMeasurable_reprodY_comap lam A u)
  have hind_fun : (fun ω ↦ M ω r cl) ⟂ᵢ[P] (fun ω ↦ B.reprodY lam A u ω cl j) :=
    (IndepFun_iff_Indep _ _ P).mpr
      (indep_of_indep_of_le hind hM_cl_sm.measurable.comap_le hY_cl_sm.measurable.comap_le)
  have hmul_int := hind_fun.integral_fun_mul_eq_mul_integral
    (hM_cl_sm.mono hm).aestronglyMeasurable
    ((matrixEntryCLM cl j).integrable_comp hY_int).aestronglyMeasurable
  have hY0 : ∫ ω, B.reprodY lam A u ω cl j ∂P = 0 := by
    rw [← integral_matrix_apply hY_int cl j,
      B.integral_reprodY_eq_zero hLaw hA2 hlam hdet0 u, Matrix.zero_apply]
  rw [hmul_int, hY0, mul_zero]

section

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-- Conditional expectation of $(\mathbf{I}_k \otimes \mathsf{e}_{\tau(u)}) Z_u(\lambda)$
given `B.prefixNodeSigma u`. -/
theorem condExp_kroneckerRow_reprodZ_prefixNodeSigma {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (u : List ℕ) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    P[fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) * B.reprodZ lam A u ω |
        B.prefixNodeSigma u] =ᵐ[P]
      fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) *
        stackPoleMatrices A := by
  intro k A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  let W : Ω → Matrix (Fin k) (Fin p) ℂ := fun ω ↦
    kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) * stackPoleMatrices A
  let Z : Ω → Matrix (Fin k) (Fin p) ℂ := fun ω ↦
    kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) * B.reprodZ lam A u ω
  have hK_sm : StronglyMeasurable[B.prefixNodeSigma u]
      (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω)) := by
    refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
    exact ((Measurable.of_discrete (f := fun q : Fin p ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) q r (l, i))).comp
        (B.measurable_nodeType_prefixNodeSigma u)).stronglyMeasurable
  have hW_sm : StronglyMeasurable[B.prefixNodeSigma u] W :=
    stronglyMeasurable_matrix_mul hK_sm stronglyMeasurable_const
  have hZ_sub_int : Integrable (fun ω ↦ Z ω - W ω) P := by
    have hEq : (fun ω ↦ Z ω - W ω) = fun ω ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) * B.reprodY lam A u ω := by
      ext ω r j; simp [Z, W, reprodY_def]
    rw [hEq]
    exact (B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u
      (B.prefixNodeSigma_le u) (B.indep_prefixNodeSigma_reproduction hLaw u) hK_sm
      (C := ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖)
      (fun ω ↦ norm_kroneckerRow_le 1 (B.nodeType u ω))).1
  have hW_int : Integrable W P :=
    Integrable.of_bound (hW_sm.mono (B.prefixNodeSigma_le u)).aestronglyMeasurable
      (‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * ‖stackPoleMatrices A‖)
      (Eventually.of_forall fun ω ↦ (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (norm_kroneckerRow_le 1 (B.nodeType u ω)) (norm_nonneg _)))
  have hZ_int : Integrable Z P := by
    rw [show Z = (fun ω ↦ Z ω - W ω) + W by ext ω r j; simp]
    exact hZ_sub_int.add hW_int
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (B.prefixNodeSigma_le u) hZ_int
    (fun E _ _ ↦ hW_int.integrableOn) (fun E hE _ ↦ ?_) hW_sm.aestronglyMeasurable
  let M : Ω → Matrix (Fin k) (Fin k × Fin p) ℂ :=
    E.indicator (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω))
  have hM_bdd : ∀ ω, ‖M ω‖ ≤ ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ := fun ω ↦ by
    dsimp [M]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact norm_kroneckerRow_le 1 (B.nodeType u ω)
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact norm_nonneg _
  have hdiff0 := (B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u
    (B.prefixNodeSigma_le u) (B.indep_prefixNodeSigma_reproduction hLaw u)
    (hK_sm.indicator hE) hM_bdd).2
  have hdiff_eq : (fun ω ↦ M ω * B.reprodY lam A u ω) = E.indicator (fun ω ↦ Z ω - W ω) := by
    ext ω r j
    by_cases hω : ω ∈ E <;> simp [M, hω, Z, W, reprodY_def, Matrix.mul_sub]
  rw [hdiff_eq, integral_indicator (B.prefixNodeSigma_le u E hE),
    integral_sub hZ_int.integrableOn hW_int.integrableOn, sub_eq_zero] at hdiff0
  exact hdiff0.symm

/-- Repaired Eq. (2.13) conditional expectation given `B.ancestorSigma`:
$\mathbf{E}[Z_\varnothing^{\tau(\varnothing)}(\lambda) \mid \tau(\varnothing)] =
(\mathbf{I}_k \otimes \mathsf{e}_{\tau(\varnothing)}) \vec{\mathbf{A}}_\lambda$. -/
theorem condExp_kroneckerRow_reprodZ_ancestorSigma {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    P[fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          B.reprodZ lam A [] ω |
        B.ancestorSigma] =ᵐ[P]
      fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A := by
  intro k A
  have hpref : B.prefixNodeSigma [] = B.ancestorSigma := by
    rw [prefixNodeSigma_def, reproSetSigma_def]
    have hset : {v : List ℕ | v <+: [] ∧ v ≠ []} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, List.prefix_nil, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h2 h1
    rw [hset]; simp
  have hnode : B.nodeType [] = B.ancestorType := funext B.nodeType_nil
  simpa only [hpref, hnode] using
    B.condExp_kroneckerRow_reprodZ_prefixNodeSigma hLaw hA2 hlam hdet0 []

/-- Vanishing expectation $\mathbf{E}[(\mathbf{I}_k \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda)]
= 0$. -/
theorem integral_kroneckerRow_reprodY_eq_zero {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (u : List ℕ) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω) * B.reprodY lam A u ω ∂P =
      0 := by
  intro k A
  have hK_sm : StronglyMeasurable[B.prefixNodeSigma u]
      (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω)) := by
    refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
    exact ((Measurable.of_discrete (f := fun q : Fin p ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) q r (l, i))).comp
        (B.measurable_nodeType_prefixNodeSigma u)).stronglyMeasurable
  exact (B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u
    (B.prefixNodeSigma_le u) (B.indep_prefixNodeSigma_reproduction hLaw u) hK_sm
    (C := ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖)
    (fun ω ↦ norm_kroneckerRow_le 1 (B.nodeType u ω))).2

end

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887

