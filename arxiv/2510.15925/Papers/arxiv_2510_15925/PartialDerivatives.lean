module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.LinearMatrices
public import Papers.arxiv_2510_15925.BanachCalculus
public import TauCeti.Analysis.Calculus.SecondDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Direct Sums of Banach Modules and Partial Derivatives (Chapter 4, §4.3)

Formalization of Chapter 4, Section 4.3 ("Direct Sum of Banach A-Modules") of Aleks Kleyn,
*Continuous Group of Transformations* (`arXiv:2510.15925v1`):

* Direct sum of Banach modules: max-norm characterization (`directSum_maxNorm_char`), explicit
  componentwise Cauchy completeness (`directSum_cauchySeq_tendsto`,
  `directSum_banach_of_componentwise`), and the induced-norm bridge to `DirectSum`
  (`directSumNormedAddCommGroup`, `directSumNormedSpace`, `directSum_induced_completeSpace`).
* Partial derivatives and Jacobian matrix: `partialFDeriv`, `partialFDerivComp`,
  `jacobianCLMMatrix`, `rcCompCLM`, `rcCompVecCLM`, `piCLMEquivMatrix`,
  `fderiv_eq_sum_partialFDerivComp`, `fderiv_eq_rcCompVecCLM`, `jacobian_unique`,
  `jacobian_comp`, `jacobian_comp_matrix`.
* Non-commutative `2 × 3` quadratic example (`y12=fx13`): `kleynPolyExample`,
  `kleynPolyJacobian`, `hasFDerivAt_kleynPolyExample`, `partialFDerivComp_kleynPolyExample`,
  `kleynPolyExample_fderiv_apply`.
* Second-order partial derivatives and mixed symmetry: `secondPartialFDeriv`,
  `secondPartialFDerivSlice`, `secondPartialFDerivSlice_eq_secondPartialFDeriv`,
  `fderiv_fderiv_eq_sum_secondPartialFDeriv`, `secondPartialFDeriv_comm_of_contDiffAt`,
  `contDiffOn_two_of_secondPartialFDeriv_continuousOn`,
  `secondPartialFDeriv_comm_of_continuousOn`.

-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Metric Set ContinuousLinearMap
open scoped Topology NNReal DirectSum ContDiff

/-! ### Direct Sum of Banach Modules (`Direct Sum of Banach Modules`) -/

section DirectSumBanach

/-- Explicit max-norm characterization on a finite direct sum `∀ i : ι, A i`:
`‖b‖ = sup_i ‖b i‖₊`, component bound `‖b i‖ ≤ ‖b‖`, level-set characterization, and
unit operator-norm bounds for coordinate projections and injections. -/
theorem directSum_maxNorm_char (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)] :
    (∀ b : ∀ i : ι, A i,
      ‖b‖ = ↑(Finset.univ.sup fun i ↦ ‖b i‖₊) ∧ ∀ i : ι, ‖b i‖ ≤ ‖b‖) ∧
      (∀ (b : ∀ i : ι, A i) {r : ℝ}, 0 ≤ r → (‖b‖ ≤ r ↔ ∀ i : ι, ‖b i‖ ≤ r)) ∧
      (∀ i : ι, ‖(ContinuousLinearMap.proj i : (∀ j, A j) →L[𝕜] A i)‖ ≤ 1) ∧
      (∀ [DecidableEq ι] (i : ι), ‖ContinuousLinearMap.single 𝕜 A i‖ ≤ 1) := by
  refine ⟨fun b ↦ ⟨Pi.norm_def b, fun i ↦ norm_le_pi_norm b i⟩,
    fun b _ hr ↦ pi_norm_le_iff_of_nonneg hr, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by
      simpa using norm_le_pi_norm b i
  · exact ContinuousLinearMap.norm_single_le_one 𝕜 A i

/-- Kleyn's explicit Cauchy-sequence completeness theorem on `∀ i : ι, A i`: every Cauchy
sequence in the max norm is componentwise Cauchy, converges coordinatewise by completeness of
each `A i`, and converges in max norm via `N = sup_i N_i`. -/
theorem directSum_cauchySeq_tendsto {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, CompleteSpace (A i)]
    {a : ℕ → ∀ i : ι, A i} (ha : CauchySeq a) :
    ∃ l : ∀ i : ι, A i,
      (∀ i : ι, Tendsto (fun p ↦ a p i) atTop (𝓝 (l i))) ∧ Tendsto a atTop (𝓝 l) := by
  let _ := Fintype.ofFinite ι
  have ha_eps := cauchySeq_iff_eps.1 ha
  have hcomp_cauchy (i : ι) : CauchySeq (fun p ↦ a p i) := cauchySeq_iff_eps.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := ha_eps ε hε
    exact ⟨N, fun p hp q hq ↦ (norm_le_pi_norm (a p - a q) i).trans_lt (hN p hp q hq)⟩
  choose l hl using fun i ↦ (banach_iff_cauchySeq_tendsto.1 inferInstance) _ (hcomp_cauchy i)
  refine ⟨l, hl, seqTendsto_iff_eps.2 fun ε hε ↦ ?_⟩
  choose N hN using fun i ↦ seqTendsto_iff_eps.1 (hl i) ε hε
  exact ⟨Finset.univ.sup N, fun p hp ↦ (pi_norm_lt_iff hε).2 fun i ↦
    hN i p ((Finset.le_sup (Finset.mem_univ i)).trans hp)⟩

/-- Componentwise Banach spaces yield a Banach finite direct sum `∀ i : ι, A i`. -/
theorem directSum_banach_of_componentwise {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] (hA : ∀ i : ι, CompleteSpace (A i)) :
    CompleteSpace (∀ i : ι, A i) := by
  let _ := Fintype.ofFinite ι
  exact banach_iff_cauchySeq_tendsto.2 fun _ ha ↦
    let ⟨l, _, hl⟩ := directSum_cauchySeq_tendsto ha; ⟨l, hl⟩

section DirectSumInduced

variable (𝕜 : Type*) [NormedField 𝕜] {ι : Type*} [Fintype ι]
  (A : ι → Type*) [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]

/-- Induced `NormedAddCommGroup` on `⨁ i, A i` via `DirectSum.linearEquivFunOnFintype`. -/
@[instance_reducible]
noncomputable def directSumNormedAddCommGroup : NormedAddCommGroup (⨁ i, A i) :=
  NormedAddCommGroup.induced (⨁ i, A i) (∀ i, A i)
    (DirectSum.linearEquivFunOnFintype 𝕜 ι A).toAddMonoidHom
    (DirectSum.linearEquivFunOnFintype 𝕜 ι A).injective

/-- Induced `NormedSpace 𝕜` on `⨁ i, A i` corresponding to `directSumNormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def directSumNormedSpace :
    @NormedSpace 𝕜 (⨁ i, A i) _ (directSumNormedAddCommGroup 𝕜 A).toSeminormedAddCommGroup :=
  NormedSpace.induced 𝕜 (⨁ i, A i) (∀ i, A i)
    (DirectSum.linearEquivFunOnFintype 𝕜 ι A).toLinearMap

/-- The induced norm on `⨁ i, A i` equals the max norm of `DirectSum.linearEquivFunOnFintype`. -/
theorem directSum_induced_norm (x : ⨁ i, A i) :
    @norm (⨁ i, A i) (directSumNormedAddCommGroup 𝕜 A).toNorm x =
      ‖DirectSum.linearEquivFunOnFintype 𝕜 ι A x‖ := rfl

/-- Completeness of `⨁ i, A i` under the induced norm when every summand `A i` is Banach. -/
theorem directSum_induced_completeSpace [∀ i, CompleteSpace (A i)] :
    @CompleteSpace (⨁ i, A i) (directSumNormedAddCommGroup 𝕜 A).toUniformSpace := by
  let e := DirectSum.linearEquivFunOnFintype 𝕜 ι A
  let _ : NormedAddCommGroup (⨁ i, A i) := directSumNormedAddCommGroup 𝕜 A
  have hiso : Isometry e := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact (hiso.isUniformInducing.completeSpace_congr e.surjective).2
    (directSum_banach_of_componentwise inferInstance)

end DirectSumInduced

end DirectSumBanach

/-! ### Partial Derivatives and Jacobian Matrix (`partial derivative`) -/

section PartialDerivatives

private theorem hasFDerivAt_update_single (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
    (x : ∀ k : ι, A k) (j : ι) :
    HasFDerivAt (Function.update x j) (ContinuousLinearMap.single 𝕜 A j) (x j) := by
  convert hasFDerivAt_update (𝕜 := 𝕜) x (x j) using 1
  ext u k
  simp only [ContinuousLinearMap.coe_pi', ContinuousLinearMap.single_apply]
  rcases eq_or_ne k j with rfl | hne <;> simp [*]

section Defs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {ι₁ ι₂ : Type*} [DecidableEq ι₁] {A : ι₁ → Type*} {B : ι₂ → Type*}
  [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝕜 (A j)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]

/-- Fréchet partial derivative of `f : (∀ j, A j) → G` with respect to the `j`-th coordinate at
`x`, defined by differentiating `yj ↦ f (Function.update x j yj)` at `x j`. -/
noncomputable def partialFDeriv (f : (∀ j : ι₁, A j) → G) (x : ∀ j : ι₁, A j) (j : ι₁) :
    A j →L[𝕜] G :=
  fderiv 𝕜 (fun yj ↦ f (Function.update x j yj)) (x j)

theorem partialFDeriv_def (f : (∀ j : ι₁, A j) → G) (x : ∀ j : ι₁, A j) (j : ι₁) :
    partialFDeriv 𝕜 f x j = fderiv 𝕜 (fun yj ↦ f (Function.update x j yj)) (x j) := rfl

/-- Componentwise Fréchet partial derivative `∂fᵢ/∂xⱼ : A j →L[𝕜] B i` of a map
`f : (∀ j, A j) → (∀ i, B i)` at `x`. -/
noncomputable def partialFDerivComp (f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i))
    (x : ∀ j : ι₁, A j) (i : ι₂) (j : ι₁) : A j →L[𝕜] B i :=
  fderiv 𝕜 (fun yj ↦ f (Function.update x j yj) i) (x j)

theorem partialFDerivComp_def (f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i))
    (x : ∀ j : ι₁, A j) (i : ι₂) (j : ι₁) :
    partialFDerivComp 𝕜 f x i j = fderiv 𝕜 (fun yj ↦ f (Function.update x j yj) i) (x j) := rfl

/-- Jacobian matrix of continuous partial linear maps `(i : ι₂) → (j : ι₁) → (A j →L[𝕜] B i)`. -/
noncomputable def jacobianCLMMatrix (f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i))
    (x : ∀ j : ι₁, A j) : (i : ι₂) → (j : ι₁) → (A j →L[𝕜] B i) :=
  fun i j ↦ partialFDerivComp 𝕜 f x i j

@[simp, grind =]
theorem jacobianCLMMatrix_apply (f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i))
    (x : ∀ j : ι₁, A j) (i : ι₂) (j : ι₁) :
    jacobianCLMMatrix 𝕜 f x i j = partialFDerivComp 𝕜 f x i j := rfl

end Defs

section MatrixCLM

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {U V W : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Continuous `𝕜`-linear map (`rc`-composition) of matrices of continuous linear maps. -/
def rcCompCLM {m k n : Type*} [Fintype k]
    (f : Matrix m k (W →L[𝕜] U)) (g : Matrix k n (V →L[𝕜] W)) : Matrix m n (V →L[𝕜] U) :=
  Matrix.of fun i j ↦ ∑ p : k, (f i p).comp (g p j)

@[simp, grind =]
theorem rcCompCLM_apply {m k n : Type*} [Fintype k]
    (f : Matrix m k (W →L[𝕜] U)) (g : Matrix k n (V →L[𝕜] W)) (i : m) (j : n) :
    rcCompCLM f g i j = ∑ p : k, (f i p).comp (g p j) := rfl

/-- `rcCompCLM` agrees entrywise with `LinearMatrices.rcComp` after forgetting continuity. -/
theorem rcCompCLM_toLinearMap {m k n : Type*} [Fintype k]
    (f : Matrix m k (W →L[𝕜] U)) (g : Matrix k n (V →L[𝕜] W)) :
    (rcCompCLM f g).map ContinuousLinearMap.toLinearMap =
      rcComp (f.map ContinuousLinearMap.toLinearMap) (g.map ContinuousLinearMap.toLinearMap) := by
  ext i j x; simp [rcComp_apply]

/-- Application of `f : Matrix m k (V →L[𝕜] W)` to `v : k → V`, lifting `rcCompVec`. -/
def rcCompVecCLM {m k : Type*} [Fintype k] (f : Matrix m k (V →L[𝕜] W)) (v : k → V) : m → W :=
  fun i ↦ ∑ p : k, f i p (v p)

@[simp, grind =]
theorem rcCompVecCLM_apply {m k : Type*} [Fintype k]
    (f : Matrix m k (V →L[𝕜] W)) (v : k → V) (i : m) :
    rcCompVecCLM f v i = ∑ p : k, f i p (v p) := rfl

/-- `rcCompVecCLM` coincides with `LinearMatrices.rcCompVec` on underlying linear maps. -/
theorem rcCompVecCLM_eq_rcCompVec {m k : Type*} [Fintype k]
    (f : Matrix m k (V →L[𝕜] W)) (v : k → V) :
    rcCompVecCLM f v = rcCompVec (f.map ContinuousLinearMap.toLinearMap) v := by
  ext i; simp [rcCompVec_apply]

end MatrixCLM

section PiCLMMatrix

variable (𝕜 ι₁ ι₂ E F : Type*) [NontriviallyNormedField 𝕜]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Continuous `𝕜`-linear equivalence identifying `((ι₁ → E) →L[𝕜] (ι₂ → F))` with
`Matrix ι₂ ι₁ (E →L[𝕜] F)`. -/
noncomputable def piCLMEquivMatrix :
    ((ι₁ → E) →L[𝕜] (ι₂ → F)) ≃L[𝕜] Matrix ι₂ ι₁ (E →L[𝕜] F) where
  toFun L := Matrix.of fun i j ↦
    (ContinuousLinearMap.proj i).comp (L.comp (ContinuousLinearMap.single 𝕜 (fun _ ↦ E) j))
  invFun M := ContinuousLinearMap.pi fun i ↦
    ∑ j : ι₁, (M i j).comp (ContinuousLinearMap.proj j)
  left_inv L := by
    ext v i
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    simp
  right_inv M := by
    ext i j x
    simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply, ContinuousLinearMap.pi_apply, _root_.sum_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  map_add' _ _ := by ext i j x; rfl
  map_smul' _ _ := by ext i j x; rfl
  continuous_toFun := continuous_matrix fun _ _ ↦
    Continuous.const_clm_comp (Continuous.clm_comp_const continuous_id _) _
  continuous_invFun := by
    classical
    have heq : (fun M : Matrix ι₂ ι₁ (E →L[𝕜] F) ↦
        ContinuousLinearMap.pi fun i ↦ ∑ j : ι₁, (M i j).comp (ContinuousLinearMap.proj j)) =
        fun M ↦ ∑ i : ι₂, ∑ j : ι₁,
          (ContinuousLinearMap.single 𝕜 (fun _ ↦ F) i).comp
            ((M i j).comp (ContinuousLinearMap.proj j)) := by
      ext M v i
      simp only [ContinuousLinearMap.pi_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_comm]; simp
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      Continuous.const_clm_comp (Continuous.clm_comp_const (continuous_apply_apply i j) _) _

@[simp, grind =]
theorem piCLMEquivMatrix_apply (L : (ι₁ → E) →L[𝕜] (ι₂ → F)) (i : ι₂) (j : ι₁) (x : E) :
    piCLMEquivMatrix 𝕜 ι₁ ι₂ E F L i j x = L (Pi.single j x) i := rfl

@[simp, grind =]
theorem piCLMEquivMatrix_symm_apply (M : Matrix ι₂ ι₁ (E →L[𝕜] F)) (v : ι₁ → E) :
    (piCLMEquivMatrix 𝕜 ι₁ ι₂ E F).symm M v = rcCompVecCLM M v := by
  ext i
  change (ContinuousLinearMap.pi fun i ↦
    ∑ j : ι₁, (M i j).comp (ContinuousLinearMap.proj j)) v i = _
  simp

/-- `piCLMEquivMatrix` agrees with `LinearMatrices.piLinearMapEquivMatrix` after forgetting
continuity. -/
theorem piCLMEquivMatrix_toLinearMap (L : (ι₁ → E) →L[𝕜] (ι₂ → F)) :
    (piCLMEquivMatrix 𝕜 ι₁ ι₂ E F L).map ContinuousLinearMap.toLinearMap =
      piLinearMapEquivMatrix L.toLinearMap := by
  ext i j x; simp [piLinearMapEquivMatrix_apply]

end PiCLMMatrix

/-- `piCLMEquivMatrix` sends operator composition `∘L` to `rcCompCLM`. -/
theorem piCLMEquivMatrix_comp {𝕜 ι₁ ι₂ ι₃ E F G : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (F' : (ι₂ → F) →L[𝕜] (ι₃ → G)) (G' : (ι₁ → E) →L[𝕜] (ι₂ → F)) :
    piCLMEquivMatrix 𝕜 ι₁ ι₃ E G (F'.comp G') =
      rcCompCLM (piCLMEquivMatrix 𝕜 ι₂ ι₃ F G F') (piCLMEquivMatrix 𝕜 ι₁ ι₂ E F G') := by
  ext i j x
  simpa [piLinearMapEquivMatrix_apply, rcComp_apply] using
    congrArg (fun M ↦ M i j x) (piLinearMapEquivMatrix_comp F'.toLinearMap G'.toLinearMap)

/-- If `f` has Fréchet derivative `f'` at `x`, then the `j`-th slice
`yj ↦ f (Function.update x j yj)` has Fréchet derivative `f'.comp (.single 𝕜 A j)` at `x j`. -/
theorem hasFDerivAt_partialFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι₁ : Type*} [Finite ι₁] [DecidableEq ι₁] {A : ι₁ → Type*}
    [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝕜 (A j)]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]
    [ContinuousAdd G] [ContinuousSMul 𝕜 G]
    {f : (∀ j : ι₁, A j) → G} {f' : (∀ j : ι₁, A j) →L[𝕜] G} {x : ∀ j : ι₁, A j}
    (hf : HasFDerivAt f f' x) (j : ι₁) :
    HasFDerivAt (fun yj ↦ f (Function.update x j yj))
      (f'.comp (ContinuousLinearMap.single 𝕜 A j)) (x j) := by
  let _ := Fintype.ofFinite ι₁
  exact (show HasFDerivAt f f' (Function.update x j (x j)) by simpa using hf).comp (x j)
    (hasFDerivAt_update_single 𝕜 x j)

/-- For a differentiable map `f : (∀ j, A j) → G`, `partialFDeriv 𝕜 f x j` equals
`(fderiv 𝕜 f x).comp (.single 𝕜 A j)`. -/
theorem partialFDeriv_eq_fderiv_comp_single {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι₁ : Type*} [Finite ι₁] [DecidableEq ι₁] {A : ι₁ → Type*}
    [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝕜 (A j)]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]
    [ContinuousAdd G] [ContinuousSMul 𝕜 G] [T2Space G]
    {f : (∀ j : ι₁, A j) → G} {x : ∀ j : ι₁, A j}
    (hf : DifferentiableAt 𝕜 f x) (j : ι₁) :
    partialFDeriv 𝕜 f x j = (fderiv 𝕜 f x).comp (ContinuousLinearMap.single 𝕜 A j) :=
  (hasFDerivAt_partialFDeriv hf.hasFDerivAt j).fderiv

section PartialComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι₁ ι₂ : Type*} [Finite ι₁] [DecidableEq ι₁] {A : ι₁ → Type*} {B : ι₂ → Type*}
  [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝕜 (A j)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]

/-- Kleyn's Statement (`partial derivative`): for a differentiable map
`f : (∀ j, A j) → (∀ i, B i)`, the componentwise partial derivative `partialFDerivComp 𝕜 f x i j`
equals `(proj i).comp ((fderiv 𝕜 f x).comp (.single 𝕜 A j))`. -/
theorem partialFDerivComp_eq_proj_comp_fderiv_comp_single
    {f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i)} {x : ∀ j : ι₁, A j}
    (hf : DifferentiableAt 𝕜 f x) (i : ι₂) (j : ι₁) :
    partialFDerivComp 𝕜 f x i j =
      (ContinuousLinearMap.proj i).comp
        ((fderiv 𝕜 f x).comp (ContinuousLinearMap.single 𝕜 A j)) :=
  (hasFDerivAt_pi'.1 (hasFDerivAt_partialFDeriv hf.hasFDerivAt j) i).fderiv

/-- Bridge between `partialFDerivComp` and `LinearMatrices.partialLinearMap`. -/
theorem partialFDerivComp_toLinearMap
    {f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i)} {x : ∀ j : ι₁, A j}
    (hf : DifferentiableAt 𝕜 f x) (i : ι₂) (j : ι₁) :
    (partialFDerivComp 𝕜 f x i j).toLinearMap =
      partialLinearMap (fderiv 𝕜 f x).toLinearMap i j := by
  ext v; simp [partialFDerivComp_eq_proj_comp_fderiv_comp_single hf i j, partialLinearMap_apply]

end PartialComp

section JacobianSum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] {A : ι₁ → Type*} {B : ι₂ → Type*}
  [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝕜 (A j)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]

/-- Kleyn's Theorem (`partial derivative`): for a differentiable map
`f : (∀ j, A j) → (∀ i, B i)`, `fderiv 𝕜 f x dx i = ∑ j, partialFDerivComp 𝕜 f x i j (dx j)`. -/
theorem fderiv_eq_sum_partialFDerivComp
    {f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i)} {x : ∀ j : ι₁, A j}
    (hf : DifferentiableAt 𝕜 f x) (dx : ∀ j : ι₁, A j) (i : ι₂) :
    fderiv 𝕜 f x dx i = ∑ j : ι₁, partialFDerivComp 𝕜 f x i j (dx j) := by
  rw [show fderiv 𝕜 f x dx i = (fderiv 𝕜 f x).toLinearMap dx i from rfl,
    piLinearMap_eq_sum_partial (fderiv 𝕜 f x).toLinearMap dx i]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun T : A j →ₗ[𝕜] B i ↦ T (dx j)) (partialFDerivComp_toLinearMap hf i j).symm

/-- Uniqueness of the Jacobian matrix entries representing `fderiv 𝕜 f x`. -/
theorem jacobian_unique
    {f : (∀ j : ι₁, A j) → (∀ i : ι₂, B i)} {x : ∀ j : ι₁, A j}
    (hf : DifferentiableAt 𝕜 f x) (M : (i : ι₂) → (j : ι₁) → (A j →L[𝕜] B i))
    (hM : ∀ (dx : ∀ j : ι₁, A j) (i : ι₂), fderiv 𝕜 f x dx i = ∑ j : ι₁, M i j (dx j)) :
    M = jacobianCLMMatrix 𝕜 f x := by
  ext i j v
  have hsing (T : ∀ k, A k →L[𝕜] B i) : (∑ k : ι₁, T k (Pi.single j v k)) = T j v := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  have h1 := (hM (Pi.single j v) i).symm
  have h2 := fderiv_eq_sum_partialFDerivComp hf (Pi.single j v) i
  rw [hsing (M i)] at h1
  rw [hsing (partialFDerivComp 𝕜 f x i)] at h2
  exact h1.trans h2

end JacobianSum

/-- Uniform-fiber Jacobian matrix form (`dy = df ∘_{rc} dx`) of `fderiv_eq_sum_partialFDerivComp`.
-/
theorem fderiv_eq_rcCompVecCLM {𝕜 ι₁ ι₂ E F : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : (ι₁ → E) → (ι₂ → F)} {x : ι₁ → E} (hf : DifferentiableAt 𝕜 f x) (dx : ι₁ → E) :
    (∀ i j, piCLMEquivMatrix 𝕜 ι₁ ι₂ E F (fderiv 𝕜 f x) i j = partialFDerivComp 𝕜 f x i j) ∧
      fderiv 𝕜 f x dx = rcCompVecCLM (piCLMEquivMatrix 𝕜 ι₁ ι₂ E F (fderiv 𝕜 f x)) dx := by
  have hjac : ∀ i j,
      piCLMEquivMatrix 𝕜 ι₁ ι₂ E F (fderiv 𝕜 f x) i j = partialFDerivComp 𝕜 f x i j :=
    fun i j ↦ (partialFDerivComp_eq_proj_comp_fderiv_comp_single hf i j).symm
  refine ⟨hjac, ?_⟩
  ext i
  rw [fderiv_eq_sum_partialFDerivComp hf dx i]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun T : E →L[𝕜] F ↦ T (dx j)) (hjac i j).symm

/-- Jacobian chain rule: partial derivatives of a composite `g ∘ f` are the `rc`-sum of the
compositions of partial derivatives. -/
theorem jacobian_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι₁ ι₂ ι₃ : Type*} [Finite ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Finite ι₃] {A : ι₁ → Type*} {B : ι₂ → Type*} {C : ι₃ → Type*}
    [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
    [∀ p, NormedAddCommGroup (B p)] [∀ p, NormedSpace 𝕜 (B p)]
    [∀ i, NormedAddCommGroup (C i)] [∀ i, NormedSpace 𝕜 (C i)]
    {f : (∀ k : ι₁, A k) → (∀ p : ι₂, B p)} {g : (∀ p : ι₂, B p) → (∀ i : ι₃, C i)}
    {x : ∀ k : ι₁, A k} (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x)
    (i : ι₃) (j : ι₁) :
    partialFDerivComp 𝕜 (g ∘ f) x i j =
      ∑ p : ι₂, (partialFDerivComp 𝕜 g (f x) i p).comp (partialFDerivComp 𝕜 f x p j) := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₃
  ext v
  have hcomp : fderiv 𝕜 (g ∘ f) x = (fderiv 𝕜 g (f x)).comp (fderiv 𝕜 f x) := fderiv_comp x hg hf
  have hlin := congrArg (fun T : A j →ₗ[𝕜] C i ↦ T v)
    (partialLinearMap_comp (fderiv 𝕜 g (f x)).toLinearMap (fderiv 𝕜 f x).toLinearMap i j)
  have hlhs : partialFDerivComp 𝕜 (g ∘ f) x i j v =
      partialLinearMap ((fderiv 𝕜 g (f x)).toLinearMap.comp (fderiv 𝕜 f x).toLinearMap) i j v := by
    have h1 := congrArg (fun T : A j →ₗ[𝕜] C i ↦ T v)
      (partialFDerivComp_toLinearMap (hg.comp x hf) i j)
    simpa [hcomp] using h1
  rw [hlhs, hlin]
  simp only [LinearMap.coe_sum, Finset.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change partialLinearMap (fderiv 𝕜 g (f x)).toLinearMap i p
      (partialLinearMap (fderiv 𝕜 f x).toLinearMap p j v) =
    partialFDerivComp 𝕜 g (f x) i p (partialFDerivComp 𝕜 f x p j v)
  rw [← partialFDerivComp_toLinearMap hg i p, ← partialFDerivComp_toLinearMap hf p j]
  rfl

/-- Uniform-fiber Jacobian chain rule via `rcCompCLM`. -/
theorem jacobian_comp_matrix {𝕜 ι₁ ι₂ ι₃ E F G : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : (ι₁ → E) → (ι₂ → F)} {g : (ι₂ → F) → (ι₃ → G)} {x : ι₁ → E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    piCLMEquivMatrix 𝕜 ι₁ ι₃ E G (fderiv 𝕜 (g ∘ f) x) =
      rcCompCLM (piCLMEquivMatrix 𝕜 ι₂ ι₃ F G (fderiv 𝕜 g (f x)))
        (piCLMEquivMatrix 𝕜 ι₁ ι₂ E F (fderiv 𝕜 f x)) := by
  rw [(chain_rule_fderiv hg hf).1, piCLMEquivMatrix_comp]

end PartialDerivatives

/-! ### Non-Commutative `2 × 3` Quadratic Example (`y12=fx13`) -/

section KleynPolyExample

/-- Kleyn's non-commutative `2 × 3` quadratic map `y12=fx13` (§4.3):
`f₀(x) = x₀² + x₁ x₂`, `f₁(x) = x₀ x₁ + x₂²`. -/
def kleynPolyExample {B : Type*} [Mul B] [Add B] (x : Fin 3 → B) : Fin 2 → B
  | 0 => x 0 * x 0 + x 1 * x 2
  | 1 => x 0 * x 1 + x 2 * x 2

section KleynPolyNormed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (x : Fin 3 → B)

/-- Explicit `2 × 3` Jacobian matrix of `kleynPolyExample` expressed with `sandwichOpCLM ℝ B`. -/
noncomputable def kleynPolyJacobian : Matrix (Fin 2) (Fin 3) (B →L[ℝ] B) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then sandwichOpCLM ℝ B (x 0) 1 + sandwichOpCLM ℝ B 1 (x 0)
      else if j = 1 then sandwichOpCLM ℝ B 1 (x 2)
      else sandwichOpCLM ℝ B (x 1) 1
    else
      if j = 0 then sandwichOpCLM ℝ B 1 (x 1)
      else if j = 1 then sandwichOpCLM ℝ B (x 0) 1
      else sandwichOpCLM ℝ B (x 2) 1 + sandwichOpCLM ℝ B 1 (x 2)

/-- `HasFDerivAt` for `kleynPolyExample` over any unital associative normed `ℝ`-algebra `B`
(without commutativity). -/
theorem hasFDerivAt_kleynPolyExample :
    HasFDerivAt (kleynPolyExample (B := B))
      ((piCLMEquivMatrix ℝ (Fin 3) (Fin 2) B B).symm (kleynPolyJacobian x)) x := by
  rw [hasFDerivAt_pi', Fin.forall_fin_two]
  constructor
  · have h0sq := (hasFDerivAt_sq_noncomm (𝕜 := ℝ) (x 0)).comp x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
    have h12 := hasFDerivAt_alg_mul (𝕜 := ℝ)
      (hasFDerivAt_apply (𝕜 := ℝ) 1 x) (hasFDerivAt_apply (𝕜 := ℝ) 2 x)
    have heq : (proj 0).comp
        ((piCLMEquivMatrix ℝ (Fin 3) (Fin 2) B B).symm (kleynPolyJacobian x)) =
        (((sandwichOpCLM ℝ B (x 0) 1 + sandwichOpCLM ℝ B 1 (x 0)).comp (proj 0)) +
          ((mul ℝ B).precompR (Fin 3 → B) (x 1) (proj 2) +
            (mul ℝ B).precompL (Fin 3 → B) (proj 1) (x 2))) := by
      ext dx; simp [kleynPolyJacobian, sandwichOpCLM_apply, Fin.sum_univ_three]; abel
    rw [heq]; exact h0sq.add h12
  · have h01 := hasFDerivAt_alg_mul (𝕜 := ℝ)
      (hasFDerivAt_apply (𝕜 := ℝ) 0 x) (hasFDerivAt_apply (𝕜 := ℝ) 1 x)
    have h2sq := (hasFDerivAt_sq_noncomm (𝕜 := ℝ) (x 2)).comp x (hasFDerivAt_apply (𝕜 := ℝ) 2 x)
    have heq : (proj 1).comp
        ((piCLMEquivMatrix ℝ (Fin 3) (Fin 2) B B).symm (kleynPolyJacobian x)) =
        (((mul ℝ B).precompR (Fin 3 → B) (x 0) (proj 1) +
            (mul ℝ B).precompL (Fin 3 → B) (proj 0) (x 1)) +
          ((sandwichOpCLM ℝ B (x 2) 1 + sandwichOpCLM ℝ B 1 (x 2)).comp (proj 2))) := by
      ext dx; simp [kleynPolyJacobian, sandwichOpCLM_apply, Fin.sum_univ_three]; abel
    rw [heq]; exact h01.add h2sq

/-- Total Fréchet derivative of `kleynPolyExample` in Jacobian matrix form (`y12=fx13 df/dx`). -/
theorem fderiv_kleynPolyExample :
    fderiv ℝ (kleynPolyExample (B := B)) x =
      (piCLMEquivMatrix ℝ (Fin 3) (Fin 2) B B).symm (kleynPolyJacobian x) :=
  (hasFDerivAt_kleynPolyExample x).fderiv

/-- Exact computation of all six partial derivatives `partialFDerivComp ℝ kleynPolyExample x i j`
matching Kleyn's `y12=fx13 d/d`. -/
theorem partialFDerivComp_kleynPolyExample :
    partialFDerivComp ℝ (kleynPolyExample (B := B)) x 0 0 =
        sandwichOpCLM ℝ B (x 0) 1 + sandwichOpCLM ℝ B 1 (x 0) ∧
      partialFDerivComp ℝ (kleynPolyExample (B := B)) x 0 1 = sandwichOpCLM ℝ B 1 (x 2) ∧
      partialFDerivComp ℝ (kleynPolyExample (B := B)) x 0 2 = sandwichOpCLM ℝ B (x 1) 1 ∧
      partialFDerivComp ℝ (kleynPolyExample (B := B)) x 1 0 = sandwichOpCLM ℝ B 1 (x 1) ∧
      partialFDerivComp ℝ (kleynPolyExample (B := B)) x 1 1 = sandwichOpCLM ℝ B (x 0) 1 ∧
      partialFDerivComp ℝ (kleynPolyExample (B := B)) x 1 2 =
        sandwichOpCLM ℝ B (x 2) 1 + sandwichOpCLM ℝ B 1 (x 2) := by
  have hd := (hasFDerivAt_kleynPolyExample x).differentiableAt
  have hjac := (fderiv_eq_rcCompVecCLM hd 0).1
  have key : ∀ i j, partialFDerivComp ℝ (kleynPolyExample (B := B)) x i j =
      kleynPolyJacobian x i j := fun i j ↦ by
    rw [← hjac i j, fderiv_kleynPolyExample x, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [key, kleynPolyJacobian]

/-- Explicit differential formulas for `kleynPolyExample` (`y12=fx13 dy`). -/
theorem kleynPolyExample_fderiv_apply (dx : Fin 3 → B) :
    fderiv ℝ (kleynPolyExample (B := B)) x dx 0 =
        x 0 * dx 0 + dx 0 * x 0 + dx 1 * x 2 + x 1 * dx 2 ∧
      fderiv ℝ (kleynPolyExample (B := B)) x dx 1 =
        dx 0 * x 1 + x 0 * dx 1 + x 2 * dx 2 + dx 2 * x 2 := by
  rw [fderiv_kleynPolyExample, piCLMEquivMatrix_symm_apply]
  simp only [rcCompVecCLM_apply, Fin.sum_univ_three, kleynPolyJacobian, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, _root_.add_apply, sandwichOpCLM_apply, one_mul, mul_one]
  exact ⟨trivial, by abel⟩

end KleynPolyNormed

end KleynPolyExample

/-! ### Second-Order Partial Derivatives and Mixed Symmetry (`partial derivatives equal`) -/

section SecondPartialDerivatives

section SecondDefs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {ι : Type*} [DecidableEq ι] {A : ι → Type*}
  [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Second-order partial derivative `∂²f / (∂x^i ∂x^j) : A i →L[𝕜] A j →L[𝕜] F` defined by
differentiating `y ↦ (fderiv 𝕜 f y).comp (.single 𝕜 A j)` at `x` along the `i`-th summand. -/
noncomputable def secondPartialFDeriv (f : (∀ k : ι, A k) → F) (x : ∀ k : ι, A k) (i j : ι) :
    A i →L[𝕜] A j →L[𝕜] F :=
  (fderiv 𝕜 (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j)) x).comp
    (ContinuousLinearMap.single 𝕜 A i)

theorem secondPartialFDeriv_def (f : (∀ k : ι, A k) → F) (x : ∀ k : ι, A k) (i j : ι) :
    secondPartialFDeriv 𝕜 f x i j =
      (fderiv 𝕜 (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j)) x).comp
        (ContinuousLinearMap.single 𝕜 A i) := rfl

/-- Coordinate-slice second-order partial derivative `∂/∂x^i (∂f/∂x^j)`: differentiating
`xi ↦ partialFDeriv 𝕜 f (Function.update x i xi) j` at `x i`. -/
noncomputable def secondPartialFDerivSlice (f : (∀ k : ι, A k) → F)
    (x : ∀ k : ι, A k) (i j : ι) : A i →L[𝕜] A j →L[𝕜] F :=
  fderiv 𝕜 (fun xi ↦ partialFDeriv 𝕜 f (Function.update x i xi) j) (x i)

theorem secondPartialFDerivSlice_def (f : (∀ k : ι, A k) → F)
    (x : ∀ k : ι, A k) (i j : ι) :
    secondPartialFDerivSlice 𝕜 f x i j =
      fderiv 𝕜 (fun xi ↦ partialFDeriv 𝕜 f (Function.update x i xi) j) (x i) := rfl

end SecondDefs

section SecondPartialFinite

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Finite ι] [DecidableEq ι] {A : ι → Type*}
  [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem hasFDerivAt_comp_single {f : (∀ k : ι, A k) → F} {x : ∀ k : ι, A k}
    (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (j : ι) :
    HasFDerivAt (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j))
      (((ContinuousLinearMap.compL 𝕜 (A j) (∀ k, A k) F).flip
        (ContinuousLinearMap.single 𝕜 A j)).comp (fderiv 𝕜 (fderiv 𝕜 f) x)) x := by
  let _ := Fintype.ofFinite ι
  exact ((ContinuousLinearMap.compL 𝕜 (A j) (∀ k, A k) F).flip
    (ContinuousLinearMap.single 𝕜 A j)).hasFDerivAt.comp x hdf.hasFDerivAt

/-- Agreement of `secondPartialFDerivSlice` and `secondPartialFDeriv` whenever `f` is
differentiable near `x` and `fderiv 𝕜 f` is differentiable at `x`. -/
theorem secondPartialFDerivSlice_eq_secondPartialFDeriv {f : (∀ k : ι, A k) → F}
    {x : ∀ k : ι, A k} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y)
    (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (i j : ι) :
    secondPartialFDerivSlice 𝕜 f x i j = secondPartialFDeriv 𝕜 f x i j := by
  let _ := Fintype.ofFinite ι
  have hup := hasFDerivAt_update_single 𝕜 x i
  have ht : Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by simpa using hup.continuousAt.tendsto
  have hev : (fun xi ↦ partialFDeriv 𝕜 f (Function.update x i xi) j) =ᶠ[𝓝 (x i)]
      fun xi ↦ (fderiv 𝕜 f (Function.update x i xi)).comp (ContinuousLinearMap.single 𝕜 A j) :=
    (ht.eventually hf).mono fun _ hxi ↦ partialFDeriv_eq_fderiv_comp_single hxi j
  have hg' : HasFDerivAt (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j))
      (((ContinuousLinearMap.compL 𝕜 (A j) (∀ k, A k) F).flip
        (ContinuousLinearMap.single 𝕜 A j)).comp (fderiv 𝕜 (fderiv 𝕜 f) x))
      (Function.update x i (x i)) := by simpa using hasFDerivAt_comp_single hdf j
  have hc : HasFDerivAt
      (fun xi ↦ (fderiv 𝕜 f (Function.update x i xi)).comp (ContinuousLinearMap.single 𝕜 A j))
      ((fderiv 𝕜 (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j)) x).comp
        (ContinuousLinearMap.single 𝕜 A i)) (x i) := by
    have hcomp := hg'.comp (x i) hup
    rw [← (hasFDerivAt_comp_single hdf j).fderiv] at hcomp
    exact hcomp
  rw [secondPartialFDerivSlice, hev.fderiv_eq, hc.fderiv, secondPartialFDeriv]

/-- Evaluation of `secondPartialFDeriv 𝕜 f x i j u v` as `fderiv 𝕜 (fderiv 𝕜 f) x` applied to
`Pi.single i u` and `Pi.single j v`. -/
theorem secondPartialFDeriv_eq_fderiv_fderiv {f : (∀ k : ι, A k) → F} {x : ∀ k : ι, A k}
    (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (i j : ι) (u : A i) (v : A j) :
    secondPartialFDeriv 𝕜 f x i j u v =
      fderiv 𝕜 (fderiv 𝕜 f) x (Pi.single i u) (Pi.single j v) := by
  have hd := (hasFDerivAt_comp_single hdf j).fderiv
  change ((fderiv 𝕜 (fun y ↦ (fderiv 𝕜 f y).comp (ContinuousLinearMap.single 𝕜 A j)) x)
    (ContinuousLinearMap.single 𝕜 A i u)) v = _
  rw [hd]; rfl

end SecondPartialFinite

section ReconstructSecondDeriv

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] (A : ι → Type*)
  [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Continuous linear map assembling a `(i, j)`-block bilinear map into a bilinear map on
`∀ k, A k` by precomposing with projections `proj i` and `proj j`. -/
noncomputable def reconstructSecondDerivTerm (i j : ι) :
    (A i →L[𝕜] A j →L[𝕜] F) →L[𝕜] ((∀ k, A k) →L[𝕜] (∀ k, A k) →L[𝕜] F) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj j)
      map_add' := fun _ _ ↦ by ext a b; rfl
      map_smul' := fun _ _ ↦ by ext a b; rfl } 1 fun T ↦ by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg a)) fun b ↦ ?_
    exact (ContinuousLinearMap.le_opNorm (T (a i)) (b j)).trans <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm T (a i)) (norm_nonneg _)).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg T))
        (norm_le_pi_norm b j) (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg a))

@[simp, grind =]
theorem reconstructSecondDerivTerm_apply (i j : ι)
    (T : A i →L[𝕜] A j →L[𝕜] F) (a b : ∀ k, A k) :
    reconstructSecondDerivTerm 𝕜 A F i j T a b = T (a i) (b j) := rfl

end ReconstructSecondDeriv

section SecondPartialFintype

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ k, NormedAddCommGroup (A k)] [∀ k, NormedSpace 𝕜 (A k)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Kleyn's second-derivative partial expansion (`partial derivative of second order`):
`fderiv 𝕜 (fderiv 𝕜 f) x h₁ h₂ = ∑ i, ∑ j, secondPartialFDeriv 𝕜 f x i j (h₁ i) (h₂ j)`. -/
theorem fderiv_fderiv_eq_sum_secondPartialFDeriv {f : (∀ k : ι, A k) → F} {x : ∀ k : ι, A k}
    (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (h₁ h₂ : ∀ k : ι, A k) :
    fderiv 𝕜 (fderiv 𝕜 f) x h₁ h₂ =
      ∑ i : ι, ∑ j : ι, secondPartialFDeriv 𝕜 f x i j (h₁ i) (h₂ j) := by
  conv_lhs => rw [← Finset.univ_sum_single h₁, map_sum]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← Finset.univ_sum_single h₂, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (secondPartialFDeriv_eq_fderiv_fderiv hdf i j _ _).symm

/-- Symmetry of mixed second-order partial derivatives (`partial derivatives equal`) under
`ContDiffAt 𝕜 n f x` with `minSmoothness 𝕜 2 ≤ n`. -/
theorem secondPartialFDeriv_comm_of_contDiffAt {n : WithTop ℕ∞} {f : (∀ k : ι, A k) → F}
    {x : ∀ k : ι, A k} (hg : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    (i j : ι) (u : A i) (v : A j) :
    secondPartialFDeriv 𝕜 f x i j u v = secondPartialFDeriv 𝕜 f x j i v u := by
  have hD : DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
    (hg.hasFDerivAt_fderiv (le_minSmoothness.trans hn)).differentiableAt
  rw [secondPartialFDeriv_eq_fderiv_fderiv hD, secondPartialFDeriv_eq_fderiv_fderiv hD]
  rw [← (fderiv_clm_apply hD (Pi.single j v)).2 (Pi.single i u),
    ← (fderiv_clm_apply hD (Pi.single i u)).2 (Pi.single j v)]
  exact TauCeti.fderiv_fderiv_apply_comm hg hn (Pi.single j v) (Pi.single i u)

/-- Symmetry of mixed second-order partial derivatives in the coordinate-slice formulation under
`ContDiffAt 𝕜 n f x` (`minSmoothness 𝕜 2 ≤ n`). -/
theorem secondPartialFDerivSlice_comm_of_contDiffAt {n : WithTop ℕ∞} {f : (∀ k : ι, A k) → F}
    {x : ∀ k : ι, A k} (hg : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    (i j : ι) (u : A i) (v : A j) :
    secondPartialFDerivSlice 𝕜 f x i j u v = secondPartialFDerivSlice 𝕜 f x j i v u := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have hD : DifferentiableAt 𝕜 (fderiv 𝕜 f) x := (hg.hasFDerivAt_fderiv hn2).differentiableAt
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
    ((hg.of_le hn2).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  rw [secondPartialFDerivSlice_eq_secondPartialFDeriv hf_ev hD,
    secondPartialFDerivSlice_eq_secondPartialFDeriv hf_ev hD]
  exact secondPartialFDeriv_comm_of_contDiffAt hg hn i j u v

/-- Kleyn's open-set regularity bridge (`contDiffOn_succ_iff_fderiv_of_isOpen`): on an open set `U`,
if `f` and `fderiv 𝕜 f` are differentiable on `U` and all second partial derivatives
`y ↦ secondPartialFDeriv 𝕜 f y i j` are continuous on `U`, then `ContDiffOn 𝕜 2 f U`. -/
theorem contDiffOn_two_of_secondPartialFDeriv_continuousOn {U : Set (∀ k : ι, A k)}
    (hU : IsOpen U) {f : (∀ k : ι, A k) → F} (hf : DifferentiableOn 𝕜 f U)
    (hdf : DifferentiableOn 𝕜 (fderiv 𝕜 f) U)
    (hcont : ∀ i j : ι, ContinuousOn (fun y ↦ secondPartialFDeriv 𝕜 f y i j) U) :
    ContDiffOn 𝕜 2 f U := by
  have hcont_sum : ContinuousOn (fun y ↦ ∑ i : ι, ∑ j : ι,
      reconstructSecondDerivTerm 𝕜 A F i j (secondPartialFDeriv 𝕜 f y i j)) U :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (reconstructSecondDerivTerm 𝕜 A F i j).continuous.comp_continuousOn (hcont i j)
  have hcont₂ : ContinuousOn (fderiv 𝕜 (fderiv 𝕜 f)) U := by
    refine hcont_sum.congr fun y hy ↦ ?_
    ext h₁ h₂
    simpa only [_root_.sum_apply, reconstructSecondDerivTerm_apply] using
      fderiv_fderiv_eq_sum_secondPartialFDeriv ((hdf y hy).differentiableAt (hU.mem_nhds hy)) h₁ h₂
  have hC1 : ContDiffOn 𝕜 1 (fderiv 𝕜 f) U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2 ⟨hdf, by simp, contDiffOn_zero.2 hcont₂⟩
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).2 ⟨hf, by simp, hC1⟩

/-- Kleyn's open-set Schwarz symmetry theorem (`partial derivatives equal, Direct Sum of Banach
Modules`): over an `RCLike` normed field `𝕜`, if `f` and `fderiv 𝕜 f` are differentiable on an
open set `U` and all `secondPartialFDeriv 𝕜 f · i j` are continuous on `U`, then
`ContDiffOn 𝕜 2 f U` and mixed second partial derivatives commute at every `x ∈ U` in both
formulations. -/
theorem secondPartialFDeriv_comm_of_continuousOn [IsRCLikeNormedField 𝕜]
    {U : Set (∀ k : ι, A k)} (hU : IsOpen U) {f : (∀ k : ι, A k) → F}
    (hf : DifferentiableOn 𝕜 f U) (hdf : DifferentiableOn 𝕜 (fderiv 𝕜 f) U)
    (hcont : ∀ i j : ι, ContinuousOn (fun y ↦ secondPartialFDeriv 𝕜 f y i j) U) :
    ContDiffOn 𝕜 2 f U ∧ ∀ x ∈ U, ∀ (i j : ι) (u : A i) (v : A j),
        secondPartialFDeriv 𝕜 f x i j u v = secondPartialFDeriv 𝕜 f x j i v u ∧
          secondPartialFDerivSlice 𝕜 f x i j u v = secondPartialFDerivSlice 𝕜 f x j i v u := by
  have hC2 := contDiffOn_two_of_secondPartialFDeriv_continuousOn hU hf hdf hcont
  refine ⟨hC2, fun x hx i j u v ↦ ?_⟩
  have hcx : ContDiffAt 𝕜 2 f x := hC2.contDiffAt (hU.mem_nhds hx)
  have hmin : minSmoothness 𝕜 2 ≤ 2 := by rw [minSmoothness_of_isRCLikeNormedField]
  exact ⟨secondPartialFDeriv_comm_of_contDiffAt hcx hmin i j u v,
    secondPartialFDerivSlice_comm_of_contDiffAt hcx hmin i j u v⟩

end SecondPartialFintype

end SecondPartialDerivatives

end Papers.arxiv_2510_15925
