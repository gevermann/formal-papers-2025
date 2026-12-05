module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Vector-Valued Shallow Tanh Networks, Compact Parameter Cubes, and Sequence UAT

Formalization of the vector-valued shallow `Real.tanh` neural-network hypothesis spaces
`\mathcal{H}_{g,N,T}` and `\mathcal{H}_{G,N,T}` on latent history spaces `\mathcal{Y}^k`
(`Content/Theoretical_Foundations.tex`, lines 222–226; `Content/Appendix/A_1.tex`, lines
33–39 and 62–66) of Ross et al., *When do World Models Successfully Learn Dynamical Systems?*
(`arXiv:2507.04898`).

## Main declarations

* `piFlattenEquiv`, `norm_piFlattenEquiv_le`, `norm_piFlattenEquiv_symm_le`,
  `lipschitzWith_piFlattenEquiv`: linear homeomorphism
  `(Fin k → EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k * m))`.
* `VecNetworkParams`, `VecParamVec`, `encodeVecParams`, `decodeVecParams`, `paramCube`:
  flattened parameter spaces over `ShallowNetwork.Params` and `ShallowNetwork.flattenEquiv`,
  compact parameter cubes, and coordinate/difference bounds.
* `evalVecTanh`, `evalSeqTanh`, `evalParamSeqTanh`: vector/sequence `Real.tanh` evaluation.
* `lipschitzWith_tanh`, `norm_evalParamSeqTanh_le`, `lipschitzWith_evalParamSeqTanh_state`,
  `norm_evalParamSeqTanh_sub_le_param`: uniform `L^∞`, state-Lipschitz (Theorem 5), and
  parameter-Lipschitz (`UniformSLLN`, Theorem 4) estimates.
* `exists_evalParamSeqTanh_approx_continuousOn`: compact vector sequence UAT via Tietze extension,
  `ShallowNetwork.exists_eval_tanh_iteratedFDeriv_sub_lt`, and `ShallowNetwork.Params.pad`.
* `witness_paramCube_evalParamSeqTanh_nontrivial`, `witness_approx_fin1_fin1_fin2`: witnesses.

## Source correspondence & errata

* `Content/Theoretical_Foundations.tex` (lines 222–226) and `Content/Appendix/A_1.tex`
  (lines 33–39, 62–66): compact cube `paramCube`, uniform output bound, `stateLipschitzConst`,
  parameter continuity, and compact UAT. Source discrepancies: none.
-/

public section
noncomputable section

open Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_04898

private lemma norm_eucl_le_sqrt_mul {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j : Fin n, |v.ofLp j| ≤ C) : ‖v‖ ≤ √(n : ℝ) * C := by
  have hsq : ‖v‖ ^ 2 ≤ (√(n : ℝ) * C) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (Finset.sum_le_sum fun j _ ↦ by
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv j) 2).trans_eq (by simp)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hC)

/-! ### 1. Sequence-to-vector flattening equivalence -/

section Flattening

private def piFlattenLinearEquiv (k m : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k * m)) where
  toFun y := WithLp.toLp 2
    fun r ↦ (y (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2
  map_add' _ _ := by ext r; simp
  map_smul' _ _ := by ext r; simp
  invFun z i := WithLp.toLp 2 fun j ↦ z.ofLp (finProdFinEquiv (i, j))
  left_inv _ := by ext i j; simp
  right_inv z := by ext r; exact congrArg z.ofLp (finProdFinEquiv.apply_symm_apply r)

private lemma norm_sq_piFlattenLinearEquiv (k m : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖piFlattenLinearEquiv k m y‖ ^ 2 = ∑ i : Fin k, ‖y i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [piFlattenLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  have heq : (∑ r : Fin (k * m), ‖(y (finProdFinEquiv.symm r).1).ofLp
        (finProdFinEquiv.symm r).2‖ ^ 2) =
      ∑ p : Fin k × Fin m, ‖(y p.1).ofLp p.2‖ ^ 2 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 _ (y i)).symm

private lemma norm_piFlattenLinearEquiv_le (k m : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖piFlattenLinearEquiv k m y‖ ≤ √(k : ℝ) * ‖y‖ := by
  have hsq : ‖piFlattenLinearEquiv k m y‖ ^ 2 ≤ (√(k : ℝ) * ‖y‖) ^ 2 := by
    rw [norm_sq_piFlattenLinearEquiv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm y i) 2).trans_eq (by simp)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma norm_piFlattenLinearEquiv_symm_le (k m : ℕ)
    (z : EuclideanSpace ℝ (Fin (k * m))) : ‖(piFlattenLinearEquiv k m).symm z‖ ≤ 1 * ‖z‖ := by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]; intro i
  have hsum : ∑ j : Fin k, ‖(piFlattenLinearEquiv k m).symm z j‖ ^ 2 = ‖z‖ ^ 2 := calc
    ∑ j : Fin k, ‖(piFlattenLinearEquiv k m).symm z j‖ ^ 2
        = ∑ j : Fin k, ∑ x : Fin m, ‖z.ofLp (finProdFinEquiv (j, x))‖ ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2, piFlattenLinearEquiv, LinearEquiv.coe_symm_mk]
      _ = ∑ p : Fin k × Fin m, ‖z.ofLp (finProdFinEquiv p)‖ ^ 2 :=
          (Fintype.sum_prod_type fun p : Fin k × Fin m ↦ ‖z.ofLp (finProdFinEquiv p)‖ ^ 2).symm
      _ = ∑ r : Fin (k * m), ‖z.ofLp r‖ ^ 2 := Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
      _ = ‖z‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ z).symm
  exact le_of_sq_le_sq ((Finset.single_le_sum (fun j _ ↦ sq_nonneg
    ‖(piFlattenLinearEquiv k m).symm z j‖) (Finset.mem_univ i)).trans_eq hsum) (norm_nonneg z)

/-- Continuous linear equivalence flattening a `k`-tuple of `ℝ^m` vectors into `ℝ^(k * m)`. -/
def piFlattenEquiv (k m : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k * m)) where
  toLinearEquiv := piFlattenLinearEquiv k m
  continuous_toFun := ((piFlattenLinearEquiv k m).toLinearMap.mkContinuous (√(k : ℝ))
    (norm_piFlattenLinearEquiv_le k m)).continuous
  continuous_invFun := ((piFlattenLinearEquiv k m).symm.toLinearMap.mkContinuous 1
    (norm_piFlattenLinearEquiv_symm_le k m)).continuous

/-- Definitional characterization of `piFlattenEquiv`. -/
theorem piFlattenEquiv_def (k m : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    piFlattenEquiv k m y = WithLp.toLp 2
      fun r ↦ (y (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2 := by rfl

@[simp] theorem piFlattenEquiv_apply_ofLp (k m : ℕ)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) (r : Fin (k * m)) :
    (piFlattenEquiv k m y).ofLp r =
      (y (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2 := by rfl

@[simp] theorem piFlattenEquiv_symm_apply_ofLp (k m : ℕ)
    (z : EuclideanSpace ℝ (Fin (k * m))) (i : Fin k) (j : Fin m) :
    ((piFlattenEquiv k m).symm z i).ofLp j = z.ofLp (finProdFinEquiv (i, j)) := by rfl

/-- Exact `ℓ²` norm-squared identity for `piFlattenEquiv`. -/
theorem norm_sq_piFlattenEquiv (k m : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖piFlattenEquiv k m y‖ ^ 2 = ∑ i : Fin k, ‖y i‖ ^ 2 := norm_sq_piFlattenLinearEquiv k m y

/-- Upper norm bound `‖piFlattenEquiv k m y‖ ≤ √k * ‖y‖` against the `Fin k` sup-norm. -/
theorem norm_piFlattenEquiv_le (k m : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖piFlattenEquiv k m y‖ ≤ √(k : ℝ) * ‖y‖ := norm_piFlattenLinearEquiv_le k m y

/-- Inverse norm bound `‖(piFlattenEquiv k m).symm z‖ ≤ ‖z‖`. -/
theorem norm_piFlattenEquiv_symm_le (k m : ℕ) (z : EuclideanSpace ℝ (Fin (k * m))) :
    ‖(piFlattenEquiv k m).symm z‖ ≤ ‖z‖ :=
  (norm_piFlattenLinearEquiv_symm_le k m z).trans_eq (one_mul _)

/-- `piFlattenEquiv k m` is `√k`-Lipschitz. -/
theorem lipschitzWith_piFlattenEquiv (k m : ℕ) :
    LipschitzWith ⟨√(k : ℝ), Real.sqrt_nonneg _⟩ (piFlattenEquiv k m) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_piFlattenEquiv_le k m (y₁ - y₂)

end Flattening

/-! ### 2. Vector network parameters, flattening, and compact parameter cubes -/

section Parameters

/-- Parameters of a width-`W` shallow network from `ℝ^dIn` to `ℝ^dOut`. -/
abbrev VecNetworkParams (dIn dOut W : ℕ) := Fin dOut → ShallowNetwork.Params dIn W

/-- Flattened real parameter vector of a width-`W` shallow network from `ℝ^dIn` to `ℝ^dOut`. -/
abbrev VecParamVec (dIn dOut W : ℕ) := Fin (dOut * (W * dIn + (W + W))) → ℝ

/-- Encode `P : VecNetworkParams dIn dOut W` as `VecParamVec` via `ShallowNetwork.flattenEquiv`. -/
def encodeVecParams {dIn dOut W : ℕ} (P : VecNetworkParams dIn dOut W) :
    VecParamVec dIn dOut W :=
  fun r ↦ let p := finProdFinEquiv.symm r; ShallowNetwork.flattenEquiv dIn W (P p.1) p.2

/-- Definitional equation for `encodeVecParams`. -/
theorem encodeVecParams_def {dIn dOut W : ℕ} (P : VecNetworkParams dIn dOut W) :
    encodeVecParams P = fun r ↦ ShallowNetwork.flattenEquiv dIn W
      (P (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 := by rfl

@[simp] theorem encodeVecParams_finProdFinEquiv {dIn dOut W : ℕ}
    (P : VecNetworkParams dIn dOut W) (o : Fin dOut) (k : Fin (W * dIn + (W + W))) :
    encodeVecParams P (finProdFinEquiv (o, k)) = ShallowNetwork.flatten (P o) k := by
  rw [encodeVecParams_def]; simp

/-- Decode `θ : VecParamVec dIn dOut W` back into `VecNetworkParams`. -/
def decodeVecParams {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W) :
    VecNetworkParams dIn dOut W :=
  fun o ↦ (ShallowNetwork.flattenEquiv dIn W).symm fun k ↦ θ (finProdFinEquiv (o, k))

/-- Definitional equation for `decodeVecParams`. -/
theorem decodeVecParams_def {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W) :
    decodeVecParams θ = fun o ↦
      (ShallowNetwork.flattenEquiv dIn W).symm fun k ↦ θ (finProdFinEquiv (o, k)) := by rfl

theorem decodeVecParams_apply {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W) (o : Fin dOut) :
    decodeVecParams θ o = ShallowNetwork.unflatten fun k ↦ θ (finProdFinEquiv (o, k)) := by
  rw [decodeVecParams_def]; simp

@[simp] theorem decodeVecParams_weights {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) : (decodeVecParams θ o).weights i =
      θ (finProdFinEquiv (o, Fin.natAdd (W * dIn) (i.addNat W))) := by
  rw [decodeVecParams_apply, ShallowNetwork.unflatten_weights, Fin.natAdd_eq_addNat]

@[simp] theorem decodeVecParams_dirs {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) (j : Fin dIn) : ((decodeVecParams θ o).dirs i).ofLp j =
      θ (finProdFinEquiv (o, Fin.castAdd (W + W) (finProdFinEquiv (i, j)))) := by
  rw [decodeVecParams_apply, ShallowNetwork.unflatten_dirs]

@[simp] theorem decodeVecParams_biases {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) : (decodeVecParams θ o).biases i =
      θ (finProdFinEquiv (o, Fin.natAdd (W * dIn) (Fin.castAdd W i))) := by
  rw [decodeVecParams_apply, ShallowNetwork.unflatten_biases]

@[simp] theorem decodeVecParams_encodeVecParams {dIn dOut W : ℕ}
    (P : VecNetworkParams dIn dOut W) : decodeVecParams (encodeVecParams P) = P := by
  ext o i j <;> simp [ShallowNetwork.flatten_natAdd_addNat]

@[simp] theorem encodeVecParams_decodeVecParams {dIn dOut W : ℕ}
    (θ : VecParamVec dIn dOut W) : encodeVecParams (decodeVecParams θ) = θ := by
  funext r; rw [encodeVecParams_def, decodeVecParams_def]; dsimp only
  rw [ShallowNetwork.flattenEquiv_apply, ShallowNetwork.flattenEquiv_symm_apply,
    ShallowNetwork.flatten_unflatten]
  exact congrArg θ (finProdFinEquiv.apply_symm_apply r)

/-- Closed `[-M, M]` parameter cube `Θ_M ⊆ VecParamVec dIn dOut W`. -/
def paramCube (dIn dOut W : ℕ) (M : ℝ) : Set (VecParamVec dIn dOut W) :=
  Set.univ.pi fun _ ↦ Set.Icc (-M) M

/-- Definitional equation for `paramCube`. -/
theorem paramCube_def (dIn dOut W : ℕ) (M : ℝ) :
    paramCube dIn dOut W M = Set.univ.pi fun _ ↦ Set.Icc (-M) M := by rfl

@[simp] theorem mem_paramCube_iff {dIn dOut W : ℕ} {M : ℝ} {θ : VecParamVec dIn dOut W} :
    θ ∈ paramCube dIn dOut W M ↔ ∀ r, |θ r| ≤ M := by
  rw [paramCube_def, Set.mem_univ_pi]; exact forall_congr' fun _ ↦ abs_le.symm

/-- Every `paramCube dIn dOut W M` is compact. -/
theorem isCompact_paramCube (dIn dOut W : ℕ) (M : ℝ) : IsCompact (paramCube dIn dOut W M) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `paramCube dIn dOut W M` is nonempty whenever `0 ≤ M`. -/
theorem nonempty_paramCube {dIn dOut W : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (paramCube dIn dOut W M).Nonempty := ⟨0, mem_paramCube_iff.mpr fun _ ↦ by simpa using hM⟩

/-- Every parameter vector `θ` lies in the cube of radius `‖θ‖`. -/
theorem mem_paramCube_norm {dIn dOut W : ℕ} (θ : VecParamVec dIn dOut W) :
    θ ∈ paramCube dIn dOut W ‖θ‖ :=
  mem_paramCube_iff.mpr fun r ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ r

/-- Output weights of `decodeVecParams θ` are bounded by `M` on `paramCube ... M`. -/
theorem abs_decodeVecParams_weights_le {dIn dOut W : ℕ} {M : ℝ} {θ : VecParamVec dIn dOut W}
    (hθ : θ ∈ paramCube dIn dOut W M) (o : Fin dOut) (i : Fin W) :
    |(decodeVecParams θ o).weights i| ≤ M := by
  rw [decodeVecParams_weights]; exact mem_paramCube_iff.mp hθ _

/-- Hidden biases of `decodeVecParams θ` are bounded by `M` on `paramCube ... M`. -/
theorem abs_decodeVecParams_biases_le {dIn dOut W : ℕ} {M : ℝ} {θ : VecParamVec dIn dOut W}
    (hθ : θ ∈ paramCube dIn dOut W M) (o : Fin dOut) (i : Fin W) :
    |(decodeVecParams θ o).biases i| ≤ M := by
  rw [decodeVecParams_biases]; exact mem_paramCube_iff.mp hθ _

/-- Hidden-direction coordinates of `decodeVecParams θ` are bounded by `M` on `paramCube`. -/
theorem abs_decodeVecParams_dirs_ofLp_le {dIn dOut W : ℕ} {M : ℝ} {θ : VecParamVec dIn dOut W}
    (hθ : θ ∈ paramCube dIn dOut W M) (o : Fin dOut) (i : Fin W) (j : Fin dIn) :
    |((decodeVecParams θ o).dirs i).ofLp j| ≤ M := by
  rw [decodeVecParams_dirs]; exact mem_paramCube_iff.mp hθ _

/-- Hidden direction vectors satisfy `‖dirs i‖ ≤ √dIn * M` on `paramCube`. -/
theorem norm_decodeVecParams_dirs_le {dIn dOut W : ℕ} {M : ℝ} {θ : VecParamVec dIn dOut W}
    (hθ : θ ∈ paramCube dIn dOut W M) (o : Fin dOut) (i : Fin W) :
    ‖(decodeVecParams θ o).dirs i‖ ≤ √(dIn : ℝ) * M :=
  norm_eucl_le_sqrt_mul ((abs_nonneg _).trans (abs_decodeVecParams_biases_le hθ o i))
    (abs_decodeVecParams_dirs_ofLp_le hθ o i)

private lemma abs_coord_sub_le_dist {N : ℕ} (θ₁ θ₂ : Fin N → ℝ) (r : Fin N) :
    |θ₁ r - θ₂ r| ≤ dist θ₁ θ₂ := by
  rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) r

/-- Output-weight differences are bounded by `dist θ₁ θ₂`. -/
theorem abs_decodeVecParams_weights_sub_le {dIn dOut W : ℕ} (θ₁ θ₂ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) :
    |(decodeVecParams θ₁ o).weights i - (decodeVecParams θ₂ o).weights i| ≤ dist θ₁ θ₂ := by
  simp only [decodeVecParams_weights]; exact abs_coord_sub_le_dist θ₁ θ₂ _

/-- Hidden-bias differences are bounded by `dist θ₁ θ₂`. -/
theorem abs_decodeVecParams_biases_sub_le {dIn dOut W : ℕ} (θ₁ θ₂ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) :
    |(decodeVecParams θ₁ o).biases i - (decodeVecParams θ₂ o).biases i| ≤ dist θ₁ θ₂ := by
  simp only [decodeVecParams_biases]; exact abs_coord_sub_le_dist θ₁ θ₂ _

/-- Hidden-direction norm differences satisfy `‖w₁ - w₂‖ ≤ √dIn * dist θ₁ θ₂`. -/
theorem norm_decodeVecParams_dirs_sub_le {dIn dOut W : ℕ} (θ₁ θ₂ : VecParamVec dIn dOut W)
    (o : Fin dOut) (i : Fin W) :
    ‖(decodeVecParams θ₁ o).dirs i - (decodeVecParams θ₂ o).dirs i‖ ≤ √(dIn : ℝ) * dist θ₁ θ₂ :=
  norm_eucl_le_sqrt_mul dist_nonneg fun j ↦ by
    simpa [decodeVecParams_dirs] using abs_coord_sub_le_dist θ₁ θ₂ _

end Parameters

/-! ### 3. Vector and sequence `tanh` network evaluation -/

section Evaluation

/-- Evaluate a vector-valued shallow `Real.tanh` network `P` at `x : ℝ^dIn`. -/
def evalVecTanh {dIn dOut W : ℕ} (P : VecNetworkParams dIn dOut W)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 fun o ↦ ShallowNetwork.eval Real.tanh (P o) x

/-- Definitional equation for `evalVecTanh`. -/
theorem evalVecTanh_def {dIn dOut W : ℕ} (P : VecNetworkParams dIn dOut W)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    evalVecTanh P x = WithLp.toLp 2 fun o ↦ ShallowNetwork.eval Real.tanh (P o) x := by rfl

@[simp] theorem evalVecTanh_apply {dIn dOut W : ℕ} (P : VecNetworkParams dIn dOut W)
    (x : EuclideanSpace ℝ (Fin dIn)) (o : Fin dOut) :
    (evalVecTanh P x).ofLp o = ShallowNetwork.eval Real.tanh (P o) x := by rfl

/-- Evaluate a vector-valued shallow `Real.tanh` network on `y : Fin k → ℝ^m`. -/
def evalSeqTanh {k m dOut W : ℕ} (P : VecNetworkParams (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin dOut) :=
  evalVecTanh P (piFlattenEquiv k m y)

/-- Definitional equation for `evalSeqTanh`. -/
theorem evalSeqTanh_def {k m dOut W : ℕ} (P : VecNetworkParams (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    evalSeqTanh P y = evalVecTanh P (piFlattenEquiv k m y) := by rfl

@[simp] theorem evalSeqTanh_apply {k m dOut W : ℕ} (P : VecNetworkParams (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) (o : Fin dOut) :
    (evalSeqTanh P y).ofLp o =
      ShallowNetwork.eval Real.tanh (P o) (piFlattenEquiv k m y) := by rfl

/-- Evaluate a flattened parameter vector `θ` on `y : Fin k → ℝ^m`. -/
def evalParamSeqTanh {k m dOut W : ℕ} (θ : VecParamVec (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin dOut) :=
  evalSeqTanh (decodeVecParams θ) y

/-- Definitional equation for `evalParamSeqTanh`. -/
theorem evalParamSeqTanh_def {k m dOut W : ℕ} (θ : VecParamVec (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    evalParamSeqTanh θ y = evalSeqTanh (decodeVecParams θ) y := by rfl

@[simp] theorem evalParamSeqTanh_apply {k m dOut W : ℕ} (θ : VecParamVec (k * m) dOut W)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) (o : Fin dOut) :
    (evalParamSeqTanh θ y).ofLp o =
      ShallowNetwork.eval Real.tanh (decodeVecParams θ o) (piFlattenEquiv k m y) := by rfl

end Evaluation

/-! ### 4. Uniform `L^∞` and Lipschitz bounds for `evalParamSeqTanh` -/

section Bounds

/-- `Real.tanh` is `1`-Lipschitz everywhere since `0 ≤ tanh' x = 1 - tanh x ^ 2 ≤ 1`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  have hf : fderiv ℝ Real.tanh x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / Real.cosh x ^ 2) :=
    (Real.hasDerivAt_tanh x).hasFDerivAt.fderiv
  rw [← NNReal.coe_le_coe, coe_nnNorm, hf, ContinuousLinearMap.norm_smulRight_apply,
    Real.norm_eq_abs, ← Real.one_sub_tanh_sq x, NNReal.coe_one]
  have h1 : Real.tanh x ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ShallowNetwork.abs_tanh_le_one x) 2
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr h1) ContinuousLinearMap.norm_id_le).trans
    (by linarith [sq_nonneg (Real.tanh x)])

/-- Pointwise `1`-Lipschitz inequality for `Real.tanh`. -/
private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul a b

private lemma sqrt_mul_mul_sqrt (k m : ℕ) :
    √((k * m : ℕ) : ℝ) * √(k : ℝ) = (k : ℝ) * √(m : ℝ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg k)]
  calc (√(k : ℝ) * √(m : ℝ)) * √(k : ℝ) = (√(k : ℝ) * √(k : ℝ)) * √(m : ℝ) := by ring
    _ = (k : ℝ) * √(m : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]

private lemma abs_eval_tanh_sub_le {d W : ℕ} (P Q : ShallowNetwork.Params d W)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : ∀ i : Fin W,
      |P.weights i * Real.tanh (⟪P.dirs i, z₁⟫_ℝ + P.biases i) -
        Q.weights i * Real.tanh (⟪Q.dirs i, z₂⟫_ℝ + Q.biases i)| ≤ B) :
    |ShallowNetwork.eval Real.tanh P z₁ - ShallowNetwork.eval Real.tanh Q z₂| ≤ (W : ℝ) * B := by
  simp only [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hB i).trans_eq (by simp))

/-- Uniform output bound on `paramCube`: `‖evalParamSeqTanh θ y‖ ≤ √dOut * (W * M)`. -/
theorem norm_evalParamSeqTanh_le {k m dOut W : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ : VecParamVec (k * m) dOut W} (hθ : θ ∈ paramCube (k * m) dOut W M)
    (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖evalParamSeqTanh θ y‖ ≤ √(dOut : ℝ) * ((W : ℝ) * M) := by
  refine norm_eucl_le_sqrt_mul (mul_nonneg (Nat.cast_nonneg W) hM) fun o ↦ ?_
  rw [evalParamSeqTanh_apply]
  exact (ShallowNetwork.abs_eval_tanh_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ abs_decodeVecParams_weights_le hθ o i).trans_eq (by simp))

/-- Explicit parameter-independent state-Lipschitz constant `√dOut * W * k * √m * M^2`. -/
def stateLipschitzConst (k m dOut W : ℕ) (M : ℝ) : ℝ≥0 :=
  ⟨√(dOut : ℝ) * (W : ℝ) * (k : ℝ) * √(m : ℝ) * M ^ 2, by positivity⟩

/-- Definitional equation for `stateLipschitzConst`. -/
theorem stateLipschitzConst_def (k m dOut W : ℕ) (M : ℝ) :
    stateLipschitzConst k m dOut W M =
      ⟨√(dOut : ℝ) * (W : ℝ) * (k : ℝ) * √(m : ℝ) * M ^ 2, by positivity⟩ := by rfl

@[simp] theorem coe_stateLipschitzConst (k m dOut W : ℕ) (M : ℝ) :
    (stateLipschitzConst k m dOut W M : ℝ) =
      √(dOut : ℝ) * (W : ℝ) * (k : ℝ) * √(m : ℝ) * M ^ 2 := by rfl

/-- Uniform state-Lipschitz bound over `paramCube (k * m) dOut W M` (for Theorem 5). -/
theorem lipschitzWith_evalParamSeqTanh_state {k m dOut W : ℕ} {M : ℝ}
    {θ : VecParamVec (k * m) dOut W} (hθ : θ ∈ paramCube (k * m) dOut W M) :
    LipschitzWith (stateLipschitzConst k m dOut W M) (evalParamSeqTanh θ) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, coe_stateLipschitzConst]
  have hz : ‖piFlattenEquiv k m y₁ - piFlattenEquiv k m y₂‖ ≤ √(k : ℝ) * dist y₁ y₂ := by
    rw [← map_sub]; exact (norm_piFlattenEquiv_le k m (y₁ - y₂)).trans_eq (by rw [← dist_eq_norm])
  have hC : 0 ≤ (W : ℝ) * (k : ℝ) * √(m : ℝ) * M ^ 2 * dist y₁ y₂ := by positivity
  refine (norm_eucl_le_sqrt_mul hC fun o ↦ ?_).trans_eq (by ring)
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [PiLp.sub_apply, evalParamSeqTanh_apply]
  have hM : 0 ≤ M := (abs_nonneg _).trans (abs_decodeVecParams_biases_le hθ o ⟨0, hW⟩)
  rw [PiLp.sub_apply, evalParamSeqTanh_apply, evalParamSeqTanh_apply]
  refine (abs_eval_tanh_sub_le (decodeVecParams θ o) (decodeVecParams θ o)
    (piFlattenEquiv k m y₁) (piFlattenEquiv k m y₂)
    (B := M * (√((k * m : ℕ) : ℝ) * M * (√(k : ℝ) * dist y₁ y₂))) fun i ↦ ?_).trans_eq ?_
  · rw [← mul_sub, abs_mul]
    refine mul_le_mul (abs_decodeVecParams_weights_le hθ o i) ?_ (abs_nonneg _) hM
    have hdiff : (⟪(decodeVecParams θ o).dirs i, piFlattenEquiv k m y₁⟫_ℝ +
          (decodeVecParams θ o).biases i) -
        (⟪(decodeVecParams θ o).dirs i, piFlattenEquiv k m y₂⟫_ℝ +
          (decodeVecParams θ o).biases i) =
        ⟪(decodeVecParams θ o).dirs i, piFlattenEquiv k m y₁ - piFlattenEquiv k m y₂⟫_ℝ := by
      rw [inner_sub_right]; ring
    exact (abs_tanh_sub_tanh_le _ _).trans (hdiff ▸ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_decodeVecParams_dirs_le hθ o i) hz (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hM)))
  · rw [show (W : ℝ) * (M * (√((k * m : ℕ) : ℝ) * M * (√(k : ℝ) * dist y₁ y₂))) =
      (W : ℝ) * (√((k * m : ℕ) : ℝ) * √(k : ℝ)) * M ^ 2 * dist y₁ y₂ by ring,
      sqrt_mul_mul_sqrt]; ring

/-- Explicit parameter-Lipschitz constant on `paramCube (k * m) dOut W M × {y | ‖y‖ ≤ R}`. -/
def paramLipschitzConst (k m dOut W : ℕ) (M R : ℝ) : ℝ :=
  √(dOut : ℝ) * (W : ℝ) * (1 + M * ((k : ℝ) * √(m : ℝ) * R + 1))

/-- Definitional equation for `paramLipschitzConst`. -/
theorem paramLipschitzConst_def (k m dOut W : ℕ) (M R : ℝ) :
    paramLipschitzConst k m dOut W M R =
      √(dOut : ℝ) * (W : ℝ) * (1 + M * ((k : ℝ) * √(m : ℝ) * R + 1)) := by rfl

/-- `paramLipschitzConst` is nonnegative for `0 ≤ M` and `0 ≤ R`. -/
theorem paramLipschitzConst_nonneg (k m dOut W : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    0 ≤ paramLipschitzConst k m dOut W M R := by rw [paramLipschitzConst_def]; positivity

/-- Parameter-Lipschitz bound on `paramCube (k * m) dOut W M` for states `‖y‖ ≤ R` (`UniformSLLN`
in Theorem 4). -/
theorem norm_evalParamSeqTanh_sub_le_param {k m dOut W : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    {θ₁ θ₂ : VecParamVec (k * m) dOut W} (hθ₁ : θ₁ ∈ paramCube (k * m) dOut W M)
    (hθ₂ : θ₂ ∈ paramCube (k * m) dOut W M) {y : Fin k → EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ ≤ R) :
    ‖evalParamSeqTanh θ₁ y - evalParamSeqTanh θ₂ y‖ ≤
      paramLipschitzConst k m dOut W M R * dist θ₁ θ₂ := by
  rw [paramLipschitzConst_def]
  have hz : ‖piFlattenEquiv k m y‖ ≤ √(k : ℝ) * R :=
    (norm_piFlattenEquiv_le k m y).trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
  have hC : 0 ≤ (W : ℝ) * (1 + M * ((k : ℝ) * √(m : ℝ) * R + 1)) * dist θ₁ θ₂ := by positivity
  refine (norm_eucl_le_sqrt_mul hC fun o ↦ ?_).trans_eq (by ring)
  rw [PiLp.sub_apply, evalParamSeqTanh_apply, evalParamSeqTanh_apply]
  refine (abs_eval_tanh_sub_le (decodeVecParams θ₁ o) (decodeVecParams θ₂ o)
    (piFlattenEquiv k m y) (piFlattenEquiv k m y)
    (B := (1 + M * ((k : ℝ) * √(m : ℝ) * R + 1)) * dist θ₁ θ₂) fun i ↦ ?_).trans_eq (by ring)
  let c₁ := (decodeVecParams θ₁ o).weights i
  let c₂ := (decodeVecParams θ₂ o).weights i
  let t₁ := ⟪(decodeVecParams θ₁ o).dirs i, piFlattenEquiv k m y⟫_ℝ +
    (decodeVecParams θ₁ o).biases i
  let t₂ := ⟪(decodeVecParams θ₂ o).dirs i, piFlattenEquiv k m y⟫_ℝ +
    (decodeVecParams θ₂ o).biases i
  have h1 : |c₁ - c₂| * |Real.tanh t₁ + Real.tanh t₂| ≤ 2 * dist θ₁ θ₂ :=
    (mul_le_mul (abs_decodeVecParams_weights_sub_le θ₁ θ₂ o i)
      ((abs_add_le _ _).trans (by linarith [ShallowNetwork.abs_tanh_le_one t₁,
        ShallowNetwork.abs_tanh_le_one t₂])) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have htd : t₁ - t₂ = ⟪(decodeVecParams θ₁ o).dirs i - (decodeVecParams θ₂ o).dirs i,
      piFlattenEquiv k m y⟫_ℝ + ((decodeVecParams θ₁ o).biases i -
        (decodeVecParams θ₂ o).biases i) := by simp only [t₁, t₂, inner_sub_left]; ring
  have ht : |t₁ - t₂| ≤ ((k : ℝ) * √(m : ℝ) * R + 1) * dist θ₁ θ₂ :=
    (htd ▸ abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) le_rfl).trans
      ((add_le_add (mul_le_mul (norm_decodeVecParams_dirs_sub_le θ₁ θ₂ o i) hz (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg))
        (abs_decodeVecParams_biases_sub_le θ₁ θ₂ o i)).trans_eq
        (by rw [← sqrt_mul_mul_sqrt]; ring)))
  have hc12 : |c₁ + c₂| ≤ 2 * M := (abs_add_le c₁ c₂).trans
    (by linarith [abs_decodeVecParams_weights_le hθ₁ o i, abs_decodeVecParams_weights_le hθ₂ o i])
  have h2 : |c₁ + c₂| * |Real.tanh t₁ - Real.tanh t₂| ≤
      (2 * M) * (((k : ℝ) * √(m : ℝ) * R + 1) * dist θ₁ θ₂) :=
    mul_le_mul hc12 ((abs_tanh_sub_tanh_le t₁ t₂).trans ht) (abs_nonneg _) (by positivity)
  have hsp : 2 * (c₁ * Real.tanh t₁ - c₂ * Real.tanh t₂) =
      (c₁ - c₂) * (Real.tanh t₁ + Real.tanh t₂) + (c₁ + c₂) * (Real.tanh t₁ - Real.tanh t₂) := by
    ring
  have h2bd : 2 * |c₁ * Real.tanh t₁ - c₂ * Real.tanh t₂| ≤
      2 * ((1 + M * ((k : ℝ) * √(m : ℝ) * R + 1)) * dist θ₁ θ₂) := calc
    2 * |c₁ * Real.tanh t₁ - c₂ * Real.tanh t₂|
        = |2 * (c₁ * Real.tanh t₁ - c₂ * Real.tanh t₂)| := by rw [abs_mul, abs_two]
      _ ≤ |c₁ - c₂| * |Real.tanh t₁ + Real.tanh t₂| +
            |c₁ + c₂| * |Real.tanh t₁ - Real.tanh t₂| :=
          (hsp ▸ abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 2 * dist θ₁ θ₂ + (2 * M) * (((k : ℝ) * √(m : ℝ) * R + 1) * dist θ₁ θ₂) :=
          add_le_add h1 h2
      _ = 2 * ((1 + M * ((k : ℝ) * √(m : ℝ) * R + 1)) * dist θ₁ θ₂) := by ring
  linarith

/-- State continuity of `y ↦ evalParamSeqTanh θ y` for every parameter vector `θ`. -/
theorem continuous_evalParamSeqTanh_state {k m dOut W : ℕ}
    (θ : VecParamVec (k * m) dOut W) : Continuous (evalParamSeqTanh θ) :=
  (lipschitzWith_evalParamSeqTanh_state (mem_paramCube_norm θ)).continuous

/-- Joint continuity of `(θ, y) ↦ evalParamSeqTanh θ y`. -/
theorem continuous_evalParamSeqTanh (k m dOut W : ℕ) :
    Continuous (fun p : VecParamVec (k * m) dOut W × (Fin k → EuclideanSpace ℝ (Fin m)) ↦
      evalParamSeqTanh p.1 p.2) := by
  let P := VecParamVec (k * m) dOut W × (Fin k → EuclideanSpace ℝ (Fin m))
  rw [show (fun p : P ↦ evalParamSeqTanh p.1 p.2) = fun p ↦ WithLp.toLp 2 fun o ↦
      ∑ i : Fin W, (decodeVecParams p.1 o).weights i * Real.tanh
        (⟪(decodeVecParams p.1 o).dirs i, piFlattenEquiv k m p.2⟫_ℝ +
          (decodeVecParams p.1 o).biases i)
    by funext p; ext o; simp [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def]]
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin dOut ↦ ℝ)).comp
    (continuous_pi fun o ↦ ?_)
  rw [show (fun p : P ↦ ∑ i : Fin W, (decodeVecParams p.1 o).weights i * Real.tanh
        (⟪(decodeVecParams p.1 o).dirs i, piFlattenEquiv k m p.2⟫_ℝ +
          (decodeVecParams p.1 o).biases i)) =
      ∑ i : Fin W, fun p : P ↦ (decodeVecParams p.1 o).weights i * Real.tanh
        (⟪(decodeVecParams p.1 o).dirs i, piFlattenEquiv k m p.2⟫_ℝ +
          (decodeVecParams p.1 o).biases i) by ext p; simp]
  refine Finset.sum_induction _ Continuous (fun _ _ hf hg ↦ hf.add hg) continuous_const
    fun i _ ↦ ?_
  have hw : Continuous fun p : P ↦ (decodeVecParams p.1 o).weights i := by
    simp only [decodeVecParams_weights]; exact (continuous_apply _).comp continuous_fst
  have hb : Continuous fun p : P ↦ (decodeVecParams p.1 o).biases i := by
    simp only [decodeVecParams_biases]; exact (continuous_apply _).comp continuous_fst
  have hd : Continuous fun p : P ↦ (decodeVecParams p.1 o).dirs i := by
    rw [show (fun p : P ↦ (decodeVecParams p.1 o).dirs i) = fun p ↦ WithLp.toLp 2 fun j ↦
        p.1 (finProdFinEquiv (o, Fin.castAdd (W + W) (finProdFinEquiv (i, j))))
      by funext p; ext j; simp]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (k * m) ↦ ℝ)).comp
      (continuous_pi fun j ↦ (continuous_apply _).comp continuous_fst)
  exact hw.mul (Real.continuous_tanh.comp
    ((hd.inner ((piFlattenEquiv k m).continuous.comp continuous_snd)).add hb))

/-- Parameter continuity of `θ ↦ evalParamSeqTanh θ y` for every state `y`. -/
theorem continuous_evalParamSeqTanh_param {k m dOut W : ℕ}
    (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    Continuous (fun θ : VecParamVec (k * m) dOut W ↦ evalParamSeqTanh θ y) :=
  (continuous_evalParamSeqTanh k m dOut W).comp (continuous_id.prodMk continuous_const)

/-- State measurability of `y ↦ evalParamSeqTanh θ y` for every parameter vector `θ`. -/
theorem measurable_evalParamSeqTanh_state {k m dOut W : ℕ}
    (θ : VecParamVec (k * m) dOut W) : Measurable (evalParamSeqTanh θ) :=
  (continuous_evalParamSeqTanh_state θ).measurable

end Bounds

/-! ### 5. Compact universal approximation theorem for vector sequence `tanh` networks -/

section UAT

/-- **Compact universal approximation theorem for vector-valued shallow `tanh` networks.**
Any continuous map `F : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)` on a
compact domain `K` is uniformly approximated within `ε > 0` by `evalParamSeqTanh θ` for some
width `W : ℕ`, parameter bound `M ≥ 0`, and `θ ∈ paramCube (k * m) dOut W M`. -/
theorem exists_evalParamSeqTanh_approx_continuousOn {k m dOut : ℕ}
    {K : Set (Fin k → EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {F : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hF : ContinuousOn F K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ) (M : ℝ) (θ : VecParamVec (k * m) dOut W),
      0 ≤ M ∧ θ ∈ paramCube (k * m) dOut W M ∧ ∀ y ∈ K, ‖evalParamSeqTanh θ y - F y‖ < ε := by
  let e := piFlattenEquiv k m
  let K' : Set (EuclideanSpace ℝ (Fin (k * m))) := e '' K
  have hK' : IsCompact K' := hK.image e.continuous
  have hEmb : Topology.IsClosedEmbedding ((↑) : K' → EuclideanSpace ℝ (Fin (k * m))) :=
    hK'.isClosed.isClosedEmbedding_subtypeVal
  have hF_res : Continuous (K.domRestrict F) := continuousOn_iff_continuous_domRestrict.mp hF
  let back : K' → K := fun z ↦ ⟨e.symm z.1, by rcases z.2 with ⟨y, hy, hyz⟩; simpa [← hyz] using hy⟩
  have hback : Continuous back :=
    Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
  let η : ℝ := ε / (√(dOut : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hex_coord (o : Fin dOut) : ∃ (Wo : ℕ) (Po : ShallowNetwork.Params (k * m) Wo),
      ∀ y ∈ K, |ShallowNetwork.eval Real.tanh Po (e y) - (F y).ofLp o| < η := by
    let f₀ : C(K', ℝ) := ⟨fun z ↦ ((K.domRestrict F) (back z)).ofLp o,
      (EuclideanSpace.proj (𝕜 := ℝ) o).continuous.comp (hF_res.comp hback)⟩
    obtain ⟨g, hg⟩ := f₀.exists_extension hEmb
    obtain ⟨Wo, Po, hPo⟩ := ShallowNetwork.exists_eval_tanh_iteratedFDeriv_sub_lt (k := 0) hK'
      (contDiff_zero.mpr g.continuous) hη
    refine ⟨Wo, Po, fun y hy ↦ ?_⟩
    have hey : e y ∈ K' := ⟨y, hy, rfl⟩
    have hval : g (e y) = (F y).ofLp o := by
      simpa [f₀, back] using ContinuousMap.congr_fun hg ⟨e y, hey⟩
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hval] using hPo 0 le_rfl (e y) hey
  choose W₀ P₀ hP₀ using hex_coord
  let W : ℕ := Finset.univ.sup W₀
  let P : VecNetworkParams (k * m) dOut W := fun o ↦ (P₀ o).pad W
  let θ : VecParamVec (k * m) dOut W := encodeVecParams P
  refine ⟨W, ‖θ‖, θ, norm_nonneg θ, mem_paramCube_norm θ, fun y hy ↦ ?_⟩
  have hcoord (o : Fin dOut) : |(evalParamSeqTanh θ y - F y).ofLp o| ≤ η := by
    have hev : (evalParamSeqTanh θ y).ofLp o = ShallowNetwork.eval Real.tanh (P₀ o) (e y) := by
      rw [evalParamSeqTanh_apply]; simp only [θ, decodeVecParams_encodeVecParams, P]
      exact ShallowNetwork.eval_pad Real.tanh (P₀ o) (Finset.le_sup (Finset.mem_univ o)) (e y)
    rw [PiLp.sub_apply, hev]; exact (hP₀ o y hy).le
  calc ‖evalParamSeqTanh θ y - F y‖
      ≤ √(dOut : ℝ) * η := norm_eucl_le_sqrt_mul hη.le hcoord
    _ < (√(dOut : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := mul_div_cancel₀ ε (by positivity)

end UAT

/-! ### 6. Nontrivial concrete witnesses (`k = 1, m = 1, dOut = 2`) -/

section Witnesses

private def witnessParams : VecNetworkParams (1 * 1) 2 1 :=
  ![ShallowNetwork.Params.single 1 (WithLp.toLp 2 ![1]) 0,
    ShallowNetwork.Params.single (-1) (WithLp.toLp 2 ![1]) 0]

private def witnessParamVec : VecParamVec (1 * 1) 2 1 := encodeVecParams witnessParams

private lemma abs_flatten_single_fin1_le {c w b : ℝ} (hc : |c| ≤ 1) (hw : |w| ≤ 1)
    (hb : |b| ≤ 1) (k : Fin (1 * 1 + (1 + 1))) :
    |ShallowNetwork.flatten (ShallowNetwork.Params.single c (WithLp.toLp 2 ![w]) b) k| ≤ 1 := by
  fin_cases k <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin (1 * 1 + (1 + 1))) = Fin.castAdd (1 + 1) 0 from rfl,
      ShallowNetwork.flatten_castAdd]; simpa using hw
  · rw [show (⟨1, by decide⟩ : Fin (1 * 1 + (1 + 1))) =
        Fin.natAdd (1 * 1) (Fin.castAdd 1 0) from rfl,
      ShallowNetwork.flatten_natAdd_castAdd]; simpa using hb
  · rw [show (⟨2, by decide⟩ : Fin (1 * 1 + (1 + 1))) =
        Fin.natAdd (1 * 1) ((0 : Fin 1).addNat 1) from rfl,
      ShallowNetwork.flatten_natAdd_addNat]; simpa using hc

private lemma witnessParamVec_mem_paramCube : witnessParamVec ∈ paramCube (1 * 1) 2 1 1 := by
  rw [mem_paramCube_iff]; intro r
  rw [← finProdFinEquiv.apply_symm_apply r, witnessParamVec, encodeVecParams_finProdFinEquiv]
  rcases finProdFinEquiv.symm r with ⟨o, k⟩
  fin_cases o <;> exact abs_flatten_single_fin1_le (by norm_num) (by norm_num) (by norm_num) k

/-- Nontrivial explicit witness on `k = 1, m = 1, dOut = 2`: there exists `θ ∈ paramCube 1 2 1 1`
such that `evalParamSeqTanh θ` is nonzero and `stateLipschitzConst 1 1 2 1 1`-Lipschitz. -/
theorem witness_paramCube_evalParamSeqTanh_nontrivial :
    ∃ θ : VecParamVec (1 * 1) 2 1,
      θ ∈ paramCube (1 * 1) 2 1 1 ∧
        evalParamSeqTanh θ (fun _ ↦ WithLp.toLp 2 ![1]) ≠ 0 ∧
        LipschitzWith (stateLipschitzConst 1 1 2 1 1) (evalParamSeqTanh θ) := by
  refine ⟨witnessParamVec, witnessParamVec_mem_paramCube, ?_,
    lipschitzWith_evalParamSeqTanh_state witnessParamVec_mem_paramCube⟩
  intro hzero
  have h0 : (evalParamSeqTanh witnessParamVec (fun _ ↦ WithLp.toLp 2 ![1])).ofLp 0 = 0 := by
    rw [hzero]; rfl
  simp only [evalParamSeqTanh_apply, witnessParamVec, decodeVecParams_encodeVecParams] at h0
  dsimp only [witnessParams, Matrix.cons_val_zero] at h0
  rw [ShallowNetwork.eval_single, ShallowNetwork.ridgeAtom_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] at h0
  simp only [star_trivial, one_mul, add_zero, piFlattenEquiv_apply_ofLp] at h0
  norm_num at h0
  exact ShallowNetwork.tanh_nonconstant (Real.tanh_zero.trans h0.symm)

/-- Concrete UAT non-vacuity witness for `k = 1, m = 1, dOut = 2` on the closed unit ball:
uniform `1 / 10`-approximation of `y ↦ WithLp.toLp 2 ![(y 0).ofLp 0, -((y 0).ofLp 0)]`. -/
theorem witness_approx_fin1_fin1_fin2 :
    ∃ (W : ℕ) (M : ℝ) (θ : VecParamVec (1 * 1) 2 W),
      0 ≤ M ∧ θ ∈ paramCube (1 * 1) 2 W M ∧
        ∀ y ∈ Metric.closedBall (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 1,
          ‖evalParamSeqTanh θ y - WithLp.toLp 2 ![(y 0).ofLp 0, -((y 0).ofLp 0)]‖ < 1 / 10 := by
  let F : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ WithLp.toLp 2 ![(y 0).ofLp 0, -((y 0).ofLp 0)]
  have hF : Continuous F := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun o ↦ ?_)
    fin_cases o
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply 0)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply 0)).neg
  exact exists_evalParamSeqTanh_approx_continuousOn (isCompact_closedBall 0 1) hF.continuousOn
    (by norm_num)

end Witnesses

end Papers.arxiv_2507_04898
