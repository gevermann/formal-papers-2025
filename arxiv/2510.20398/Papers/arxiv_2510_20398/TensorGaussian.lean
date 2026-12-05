module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.KoszulSign
public import Mathlib.Order.Hom.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_20398.ParallelTransverse
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Gaussian Antisymmetric Tensor Measure, Kac–Rice Area Formula, and Appendix B Factorization

Formalization of three components of Delporte, La Scala, Sasakura, and Toriumi
(`arXiv:2510.20398v1`) under standard Lean axioms:

1. **Gaussian Antisymmetric Tensor Ensemble (§2.2, `eq:tensor-gaussian-measure`)**: coordinate
   equivalence `antisymTensorCoordEquiv`, `sum_sq_alternating_eq_factorial_mul_sum_sq`,
   `antisymTensorMeasurableSpace`, `tensorGaussianLaw`, and `tensorGaussianMeasure` with zero
   mean, variance `(2 * α * p!)⁻¹`, and unit normalization `α = (N.choose p) / 2`.
2. **Finite-`N` Kac–Rice / Area-Formula Identities (§5.1–5.2, `eq:solution-delta-identity`,
   `eq:fixed-tensor-density`, `eq:genuine-distr`, `eq:signed-unfixed-distr`)**:
   `frameEuclideanEquiv`, `gaugeResidualE`, `det_fderiv_gaugeResidualE`,
   `kacRice_genuine_areaFormula`, `kacRice_signed_areaFormula`, and nondegeneracy on
   `(detTensor3, stdFrame3, linearGauge)`.
3. **Appendix B Triangular Parallel–Transverse Factorization (`eq:delta-ftildes-to-delta-f-g`)**:
   `appendixB_zero_iff` and block upper-triangular Jacobian `appendixBUpperMap`.

## Main declarations

* `basisAlt`, `antisymTensorCoordEquiv`, `sum_sq_alternating_eq_factorial_mul_sum_sq`,
  `antisymTensorMeasurableSpace`, `tensorGaussianLaw`, `tensorGaussianMeasure`,
  `tensorGaussianMeasure_coord_mean_eq_zero`, `tensorGaussianMeasure_coord_variance`,
  `tensorGaussianMeasure_injTuple_sq_integral`, `tensorGaussianMeasure_unitVar_secondMoment`
* `frameEuclideanEquiv`, `gaugeResidualE`, `gaugeResidualE_eq_zero_iff`,
  `det_fderiv_gaugeResidualE`, `kacRice_genuine_areaFormula`, `kacRice_signed_areaFormula`,
  `detTensor3_kacRice_nondegenerate`
* `LowerPair`, `appendixB_zero_iff`, `appendixBUpperMap`, `det_appendixBUpperMap`

## Source correspondence & errata

`arXiv:2510.20398v1`: `sec:randomtensor` (`main.tex:251–286`), `sec:genuinerhovandedge`
(`main.tex:1889`), and `sec:appendix-justify-ftilde-f` (`main.tex:2226–2273`). Errata: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

/-! ### 1. Gaussian Antisymmetric Tensor Ensemble (`§2.2`) -/

private lemma alternating_eq_sum_single {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    T v = ∑ f : Fin p → Fin N,
      (∏ k : Fin p, v k (f k)) * T (fun k ↦ EuclideanSpace.single (f k) 1) := by
  have hv : v = fun k ↦ ∑ a : Fin N, v k a • EuclideanSpace.single a (1 : ℝ) :=
    funext fun k ↦ by ext b; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change T.toMultilinearMap (fun k ↦ ∑ a : Fin N, v k a • EuclideanSpace.single a (1 : ℝ)) = _
  rw [MultilinearMap.map_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simpa [smul_eq_mul] using
    T.map_smul_univ (fun k ↦ v k (f k)) (fun k ↦ EuclideanSpace.single (f k) (1 : ℝ))

private lemma alternating_finset_sum_apply {N p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (∑ x ∈ s, f x) v = ∑ x ∈ s, f x v := by
  classical
  induction s using Finset.induction with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma alternating_of_not_inj {N p : ℕ} (T : AntisymTensor N p) {f : Fin p → Fin N}
    (hf : ¬ Function.Injective f) : T (fun k ↦ EuclideanSpace.single (f k) 1) = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨k₁, k₂, heq, hne⟩ := hf; exact T.map_eq_zero_of_eq _ (by simp [heq]) hne

/-- Basis alternating `p`-form on `ℝ^N` associated to `s : Fin p ↪o Fin N`,
given by `v ↦ det (v_k(s_l))`. -/
def basisAlt (N p : ℕ) (s : Fin p ↪o Fin N) : AntisymTensor N p :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun w l ↦ w (s l), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Unfolding equality for `basisAlt`. -/
theorem basisAlt_def (N p : ℕ) (s : Fin p ↪o Fin N) :
    basisAlt N p s = Matrix.detRowAlternating.compLinearMap
      { toFun := fun w l ↦ w (s l), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl

/-- Evaluation of `basisAlt` as a `p × p` row determinant. -/
@[simp] theorem basisAlt_apply (N p : ℕ) (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    basisAlt N p s v = Matrix.det (Matrix.of fun k l : Fin p ↦ v k (s l)) := by rfl

/-- Evaluation of `basisAlt N p s` on `(e_{s' 0}, ..., e_{s' (p-1)})` is `1` if `s = s'`
and `0` otherwise. -/
theorem basisAlt_apply_single (N p : ℕ) (s s' : Fin p ↪o Fin N) :
    basisAlt N p s (fun k ↦ EuclideanSpace.single (s' k) 1) = if s = s' then 1 else 0 := by
  rw [basisAlt_apply]
  by_cases h : s = s'
  · subst h
    have hmat : (Matrix.of fun k l : Fin p ↦ (EuclideanSpace.single (s k) (1 : ℝ)) (s l)) = 1 :=
      by ext k l; simp [Matrix.one_apply, s.injective.eq_iff, eq_comm]
    rw [hmat, Matrix.det_one]; simp
  · simp only [h, ↓reduceIte]
    have hne_rg : s'.rangeFinset ≠ s.rangeFinset :=
      fun heq ↦ h ((OrderEmbedding.rangeFinset_eq_iff s' s).mp heq).symm
    have hns : ¬ (s'.rangeFinset ⊆ s.rangeFinset) :=
      fun hs ↦ hne_rg (Finset.eq_of_subset_of_card_le hs (by simp))
    obtain ⟨a, ha_in, ha_not⟩ := Finset.not_subset.mp hns
    obtain ⟨k, rfl⟩ := (OrderEmbedding.mem_rangeFinset_iff s' a).mp ha_in
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l ↦ ?_
    have hne : s l ≠ s' k :=
      fun heq ↦ ha_not ((OrderEmbedding.mem_rangeFinset_iff s (s' k)).mpr ⟨l, heq⟩)
    simp [hne]

private def injFinFunEquivOrderEmbProdPerm (N p : ℕ) :
    { f : Fin p → Fin N // Function.Injective f } ≃ (Fin p ↪o Fin N) × Equiv.Perm (Fin p) where
  toFun f :=
    let S := Finset.univ.image f.1
    have hc : S.card = p := by rw [Finset.card_image_of_injective _ f.2]; simp
    let iso := S.orderIsoOfFin hc
    let σf : Fin p → Fin p := fun k ↦
      iso.symm ⟨f.1 k, Finset.mem_image_of_mem f.1 (Finset.mem_univ k)⟩
    (S.orderEmbOfFin hc, Equiv.ofBijective σf (Finite.injective_iff_bijective.mp fun _ _ hk ↦
      f.2 (congrArg Subtype.val (iso.symm.injective hk))))
  invFun q := ⟨q.1 ∘ q.2, q.1.injective.comp q.2.injective⟩
  left_inv f := Subtype.ext <| funext fun k ↦ by
    dsimp only [Function.comp_apply, Equiv.ofBijective_apply]
    let S := Finset.univ.image f.1
    have hc : S.card = p := by rw [Finset.card_image_of_injective _ f.2]; simp
    have hcoe := Finset.coe_orderIsoOfFin_apply S hc
      ((S.orderIsoOfFin hc).symm ⟨f.1 k, Finset.mem_image_of_mem f.1 (Finset.mem_univ k)⟩)
    simpa [OrderIso.apply_symm_apply] using hcoe.symm
  right_inv q := by
    rcases q with ⟨s, σ⟩; dsimp only; let S := Finset.univ.image (s ∘ σ)
    have hc : S.card = p := by
      rw [Finset.card_image_of_injective _ (s.injective.comp σ.injective)]; simp
    have hS : S = s.rangeFinset := by
      ext a; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
        OrderEmbedding.mem_rangeFinset_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
    have hs_eq : S.orderEmbOfFin hc = s := (OrderEmbedding.rangeFinset_eq_iff _ _).mp
      (by rw [OrderEmbedding.rangeFinset_orderEmbOfFin, hS])
    refine Prod.ext hs_eq (Equiv.ext fun k ↦ s.injective ?_)
    dsimp only [Equiv.ofBijective_apply]
    have hcoe := Finset.coe_orderIsoOfFin_apply S hc
      ((S.orderIsoOfFin hc).symm ⟨s (σ k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    simp only [OrderIso.apply_symm_apply] at hcoe
    exact (congrFun (congrArg DFunLike.coe hs_eq) _).symm.trans hcoe.symm

private lemma sum_inj_orderEmb_perm {N p : ℕ} (F : (Fin p → Fin N) → ℝ)
    (h0 : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f : Fin p → Fin N, F f =
      ∑ s : Fin p ↪o Fin N, ∑ σ : Equiv.Perm (Fin p), F (s ∘ σ) := by
  classical
  let injSet := Finset.univ.filter (fun f : Fin p → Fin N ↦ Function.Injective f)
  rw [← Finset.sum_subset (Finset.subset_univ injSet)
    fun f _ hf ↦ h0 f (by simpa [injSet] using hf)]
  have hsub : ∑ f ∈ injSet, F f = ∑ f : { f : Fin p → Fin N // Function.Injective f }, F f.1 :=
    Finset.sum_subtype injSet (p := Function.Injective) (fun _ ↦ by simp [injSet]) F
  rw [hsub, ← Equiv.sum_comp (injFinFunEquivOrderEmbProdPerm N p).symm, Fintype.sum_prod_type]
  rfl

private lemma alternating_eq_sum_orderEmb {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    T v = ∑ s : Fin p ↪o Fin N, T (fun k ↦ EuclideanSpace.single (s k) 1) * basisAlt N p s v := by
  rw [alternating_eq_sum_single T v,
    sum_inj_orderEmb_perm _ fun f hf ↦ by rw [alternating_of_not_inj T hf, mul_zero]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin p),
      (∏ k : Fin p, v k (s (σ k))) * T (fun k ↦ EuclideanSpace.single (s (σ k)) 1) =
        T (fun k ↦ EuclideanSpace.single (s k) 1) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin p, v k (s (σ k))) := fun σ ↦ by
    have hfun : (fun k : Fin p ↦ EuclideanSpace.single (s (σ k)) (1 : ℝ)) =
        (fun k : Fin p ↦ EuclideanSpace.single (s k) (1 : ℝ)) ∘ σ := rfl
    rw [hfun, T.map_perm, Units.smul_def, zsmul_eq_mul]; ring
  simp_rw [Function.comp_apply, hterm, ← Finset.mul_sum]; congr 1
  rw [basisAlt_apply, ← Matrix.det_transpose, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Canonical linear equivalence identifying `AntisymTensor N p` with strictly increasing
coordinate arrays `(Fin p ↪o Fin N) → ℝ`. -/
def antisymTensorCoordEquiv (N p : ℕ) :
    AntisymTensor N p ≃ₗ[ℝ] ((Fin p ↪o Fin N) → ℝ) where
  toFun T s := T (fun k ↦ EuclideanSpace.single (s k) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ∑ s : Fin p ↪o Fin N, c s • basisAlt N p s
  left_inv T := by
    ext v; rw [alternating_finset_sum_apply]; simp only [smul_apply, smul_eq_mul]
    exact (alternating_eq_sum_orderEmb T v).symm
  right_inv c := by
    ext s'; dsimp only; rw [alternating_finset_sum_apply]
    simp_rw [smul_apply, smul_eq_mul, basisAlt_apply_single]; simp

/-- Unfolding equality for `antisymTensorCoordEquiv`. -/
theorem antisymTensorCoordEquiv_def (N p : ℕ) :
    ⇑(antisymTensorCoordEquiv N p) = fun (T : AntisymTensor N p) (s : Fin p ↪o Fin N) ↦
      T (fun k ↦ EuclideanSpace.single (s k) 1) := by rfl

/-- Evaluation of `antisymTensorCoordEquiv`. -/
@[simp] theorem antisymTensorCoordEquiv_apply (N p : ℕ) (T : AntisymTensor N p)
    (s : Fin p ↪o Fin N) :
    antisymTensorCoordEquiv N p T s = T (fun k ↦ EuclideanSpace.single (s k) 1) := by rfl

/-- Evaluation of `(antisymTensorCoordEquiv N p).symm`. -/
@[simp] theorem antisymTensorCoordEquiv_symm_apply (N p : ℕ) (c : (Fin p ↪o Fin N) → ℝ) :
    (antisymTensorCoordEquiv N p).symm c = ∑ s : Fin p ↪o Fin N, c s • basisAlt N p s := by rfl

/-- Sum of squares of all `p^N` components of an antisymmetric tensor equals `p!` times the sum
of squares of its strictly increasing `(N.choose p)` components (`eq:tensor-gaussian-measure`). -/
theorem sum_sq_alternating_eq_factorial_mul_sum_sq {N p : ℕ} (T : AntisymTensor N p) :
    ∑ f : Fin p → Fin N, (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2 =
      (p.factorial : ℝ) * ∑ s : Fin p ↪o Fin N, (antisymTensorCoordEquiv N p T s) ^ 2 := by
  rw [sum_inj_orderEmb_perm _ fun f hf ↦ by rw [alternating_of_not_inj T hf, sq, mul_zero],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∀ σ : Equiv.Perm (Fin p),
      (T (fun k ↦ EuclideanSpace.single ((s ∘ σ) k) 1)) ^ 2 =
        (antisymTensorCoordEquiv N p T s) ^ 2 := fun σ ↦ by
    dsimp only [Function.comp_apply]
    have hfun : (fun k : Fin p ↦ EuclideanSpace.single (s (σ k)) (1 : ℝ)) =
        (fun k : Fin p ↦ EuclideanSpace.single (s k) (1 : ℝ)) ∘ σ := rfl
    rw [hfun, T.map_perm, Units.smul_def, zsmul_eq_mul, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Comap measurable space on `AntisymTensor N p` induced by `antisymTensorCoordEquiv N p`. -/
@[instance_reducible]
def antisymTensorMeasurableSpace (N p : ℕ) : MeasurableSpace (AntisymTensor N p) :=
  MeasurableSpace.comap (antisymTensorCoordEquiv N p) inferInstance

/-- Product Gaussian law on strictly increasing coordinates `(Fin p ↪o Fin N) → ℝ` with i.i.d.
centered variance `(2 * α * p!)⁻¹` (`eq:tensor-gaussian-measure`, `main.tex:251–258`). -/
def tensorGaussianLaw (N p : ℕ) (α : ℝ) : Measure ((Fin p ↪o Fin N) → ℝ) :=
  Measure.pi fun _ : Fin p ↪o Fin N ↦ gaussianReal 0 (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹)

/-- Unfolding equality for `tensorGaussianLaw`. -/
theorem tensorGaussianLaw_def (N p : ℕ) (α : ℝ) : tensorGaussianLaw N p α =
    Measure.pi fun _ : Fin p ↪o Fin N ↦
      gaussianReal 0 (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹) := by rfl

/-- Centered Gaussian probability measure on `AntisymTensor N p` pushed forward from
`tensorGaussianLaw` along `(antisymTensorCoordEquiv N p).symm` (`eq:tensor-gaussian-measure`). -/
def tensorGaussianMeasure (N p : ℕ) (α : ℝ) :
    @Measure (AntisymTensor N p) (antisymTensorMeasurableSpace N p) :=
  @Measure.map _ _ _ (antisymTensorMeasurableSpace N p)
    (antisymTensorCoordEquiv N p).symm (tensorGaussianLaw N p α)

/-- Unfolding equality for `tensorGaussianMeasure`. -/
theorem tensorGaussianMeasure_def (N p : ℕ) (α : ℝ) :
    tensorGaussianMeasure N p α = @Measure.map _ _ _ (antisymTensorMeasurableSpace N p)
      (antisymTensorCoordEquiv N p).symm (tensorGaussianLaw N p α) := by rfl

private lemma measurable_antisymTensorCoordEquiv (N p : ℕ) :
    @Measurable (AntisymTensor N p) ((Fin p ↪o Fin N) → ℝ)
      (antisymTensorMeasurableSpace N p) inferInstance (antisymTensorCoordEquiv N p) :=
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  comap_measurable (antisymTensorCoordEquiv N p : AntisymTensor N p → _)

private lemma measurable_antisymTensorCoordEquiv_symm (N p : ℕ) :
    @Measurable ((Fin p ↪o Fin N) → ℝ) (AntisymTensor N p)
      inferInstance (antisymTensorMeasurableSpace N p) (antisymTensorCoordEquiv N p).symm := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  refine Measurable.of_comap_le ?_; rw [antisymTensorMeasurableSpace, MeasurableSpace.comap_comp]
  have hid : (antisymTensorCoordEquiv N p : AntisymTensor N p → _) ∘
      (antisymTensorCoordEquiv N p).symm = id :=
    funext fun x ↦ (antisymTensorCoordEquiv N p).apply_symm_apply x
  rw [hid, MeasurableSpace.comap_id]

/-- `tensorGaussianLaw N p α` is a probability measure. -/
theorem isProbabilityMeasure_tensorGaussianLaw (N p : ℕ) (α : ℝ) :
    IsProbabilityMeasure (tensorGaussianLaw N p α) := by
  dsimp only [tensorGaussianLaw]; infer_instance

/-- `tensorGaussianMeasure N p α` is a probability measure. -/
theorem isProbabilityMeasure_tensorGaussianMeasure (N p : ℕ) (α : ℝ) :
    @IsProbabilityMeasure (AntisymTensor N p) (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p α) := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_antisymTensorCoordEquiv_symm N p).aemeasurable).mpr
    (isProbabilityMeasure_tensorGaussianLaw N p α)

private lemma measurePreserving_eval_tensorGaussianMeasure (N p : ℕ) (α : ℝ)
    (s : Fin p ↪o Fin N) :
    @MeasurePreserving (AntisymTensor N p) ℝ (antisymTensorMeasurableSpace N p) inferInstance
      (fun T : AntisymTensor N p ↦ T (fun k ↦ EuclideanSpace.single (s k) 1))
      (tensorGaussianMeasure N p α)
      (gaussianReal 0 (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹)) := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  have hmap : MeasurePreserving (antisymTensorCoordEquiv N p : AntisymTensor N p → _)
      (tensorGaussianMeasure N p α) (tensorGaussianLaw N p α) := by
    refine ⟨measurable_antisymTensorCoordEquiv N p, ?_⟩
    rw [tensorGaussianMeasure_def, Measure.map_map (measurable_antisymTensorCoordEquiv N p)
      (measurable_antisymTensorCoordEquiv_symm N p)]
    have hid : (antisymTensorCoordEquiv N p : AntisymTensor N p → _) ∘
        (antisymTensorCoordEquiv N p).symm = id :=
      funext fun x ↦ (antisymTensorCoordEquiv N p).apply_symm_apply x
    rw [hid, Measure.map_id]
  exact (measurePreserving_eval (fun _ : Fin p ↪o Fin N ↦
    gaussianReal 0 (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹)) s).comp hmap

/-- Every strictly increasing coordinate `T_{s_1 ... s_p}` has mean `0` under
`tensorGaussianMeasure N p α`. -/
theorem tensorGaussianMeasure_coord_mean_eq_zero (N p : ℕ) (α : ℝ) (s : Fin p ↪o Fin N) :
    @MeasureTheory.integral (AntisymTensor N p) ℝ _ _ (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p α)
      (fun T ↦ T (fun k ↦ EuclideanSpace.single (s k) 1)) = 0 := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  have hmp := measurePreserving_eval_tensorGaussianMeasure N p α s
  calc ∫ T, T (fun k ↦ EuclideanSpace.single (s k) 1) ∂tensorGaussianMeasure N p α
      = ∫ x : ℝ, x ∂Measure.map
          (fun T : AntisymTensor N p ↦ T (fun k ↦ EuclideanSpace.single (s k) 1))
          (tensorGaussianMeasure N p α) :=
        (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, x ∂gaussianReal 0 (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹) := by
        rw [hmp.map_eq]
    _ = 0 := by simp

/-- For `0 < α`, every strictly increasing coordinate `T_{s_1 ... s_p}` has variance
`(2 * α * p!)⁻¹` under `tensorGaussianMeasure N p α` (`eq:tensor-gaussian-measure`). -/
theorem tensorGaussianMeasure_coord_variance (N p : ℕ) {α : ℝ} (hα : 0 < α)
    (s : Fin p ↪o Fin N) :
    @ProbabilityTheory.variance (AntisymTensor N p) (antisymTensorMeasurableSpace N p)
      (fun T ↦ T (fun k ↦ EuclideanSpace.single (s k) 1))
      (tensorGaussianMeasure N p α) = (2 * α * (p.factorial : ℝ))⁻¹ := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  have hmp := measurePreserving_eval_tensorGaussianMeasure N p α s
  rw [← variance_id_map hmp.measurable.aemeasurable, hmp.map_eq,
    variance_id_gaussianReal, Real.coe_toNNReal]; positivity

/-- For `0 < α` and any injective multi-index `f : Fin p → Fin N`, the second moment of
`T(e_{f_0}, ..., e_{f_{p-1}})` under `tensorGaussianMeasure N p α` equals `(2 * α * p!)⁻¹`. -/
theorem tensorGaussianMeasure_injTuple_sq_integral (N p : ℕ) {α : ℝ} (hα : 0 < α)
    {f : Fin p → Fin N} (hf : Function.Injective f) :
    @MeasureTheory.integral (AntisymTensor N p) ℝ _ _ (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p α)
      (fun T ↦ (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2) =
      (2 * α * (p.factorial : ℝ))⁻¹ := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  let q := injFinFunEquivOrderEmbProdPerm N p ⟨f, hf⟩
  have hf_eq : f = q.1 ∘ q.2 :=
    (congrArg Subtype.val ((injFinFunEquivOrderEmbProdPerm N p).left_inv ⟨f, hf⟩)).symm
  have hsq : (fun T : AntisymTensor N p ↦ (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2) =
      fun T : AntisymTensor N p ↦ (T (fun k ↦ EuclideanSpace.single (q.1 k) 1)) ^ 2 := by
    ext T
    have hfun : (fun k : Fin p ↦ EuclideanSpace.single (f k) (1 : ℝ)) =
        (fun k : Fin p ↦ EuclideanSpace.single (q.1 k) (1 : ℝ)) ∘ q.2 := by ext k a; simp [hf_eq]
    rw [hfun, T.map_perm, Units.smul_def, zsmul_eq_mul, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign q.2) with hs | hs <;> simp [hs]
  rw [hsq]; have hmp := measurePreserving_eval_tensorGaussianMeasure N p α q.1
  rw [← variance_of_integral_eq_zero hmp.measurable.aemeasurable
    (tensorGaussianMeasure_coord_mean_eq_zero N p α q.1)]
  exact tensorGaussianMeasure_coord_variance N p hα q.1

/-- Unit-variance normalization (`main.tex:1889`): when `p ≤ N` and `α = (N.choose p : ℝ) / 2`,
the expected total sum of squares `E[∑ f, T(e_{f_0},...,e_{f_{p-1}})^2]` equals `1`. -/
theorem tensorGaussianMeasure_unitVar_secondMoment {N p : ℕ} (hpN : p ≤ N) :
    @MeasureTheory.integral (AntisymTensor N p) ℝ _ _ (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p ((Nat.choose N p : ℝ) / 2))
      (fun T ↦ ∑ f : Fin p → Fin N, (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2) = 1 := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  have hch_pos : (0 : ℝ) < (Nat.choose N p : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have hα : (0 : ℝ) < (Nat.choose N p : ℝ) / 2 := half_pos hch_pos
  have hint : ∀ s : Fin p ↪o Fin N,
      Integrable (fun T : AntisymTensor N p ↦ (antisymTensorCoordEquiv N p T s) ^ 2)
        (tensorGaussianMeasure N p ((Nat.choose N p : ℝ) / 2)) := fun s ↦ by
    have hmp := measurePreserving_eval_tensorGaussianMeasure N p ((Nat.choose N p : ℝ) / 2) s
    exact (hmp.integrable_comp_of_integrable (g := fun x : ℝ ↦ x ^ 2)
      ((memLp_id_gaussianReal 2).integrable_sq)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp_rw [sum_sq_alternating_eq_factorial_mul_sum_sq, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint s]
  have hterm : ∀ s : Fin p ↪o Fin N,
      ∫ T : AntisymTensor N p, (antisymTensorCoordEquiv N p T s) ^ 2
        ∂tensorGaussianMeasure N p ((Nat.choose N p : ℝ) / 2) =
        (2 * ((Nat.choose N p : ℝ) / 2) * (p.factorial : ℝ))⁻¹ := fun s ↦ by
    simpa [antisymTensorCoordEquiv_apply] using
      tensorGaussianMeasure_injTuple_sq_integral N p hα s.injective
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, OrderEmbedding.card_orderEmb_fin_fin,
    nsmul_eq_mul]
  have hfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  field_simp [hch_pos.ne', hfac_ne]

/-! ### 2. Finite-`N` Kac–Rice / Area-Formula Identities (`§5.1–5.2`) -/

/-- Continuous linear equivalence packaging `Fin p → EuclideanSpace ℝ (Fin N)` into
`EuclideanSpace ℝ (Fin p × Fin N)`. -/
def frameEuclideanEquiv (N p : ℕ) :
    (Fin p → EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin p × Fin N) where
  toFun v := WithLp.toLp 2 (fun q : Fin p × Fin N ↦ v q.1 q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u i := WithLp.toLp 2 (fun a : Fin N ↦ u (i, a))
  left_inv v := by ext i a; rfl
  right_inv u := by ext ⟨i, a⟩; rfl
  continuous_toFun := (EuclideanSpace.equiv (Fin p × Fin N) ℝ).symm.continuous.comp
    (continuous_pi fun q ↦ (EuclideanSpace.proj q.2).continuous.comp (continuous_apply q.1))
  continuous_invFun := continuous_pi fun i ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
    (continuous_pi fun a ↦ (EuclideanSpace.proj (i, a)).continuous)

/-- Unfolding equality for `frameEuclideanEquiv`. -/
theorem frameEuclideanEquiv_def (N p : ℕ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    frameEuclideanEquiv N p v = WithLp.toLp 2 (fun q : Fin p × Fin N ↦ v q.1 q.2) := by rfl

/-- Coordinatewise evaluation of `frameEuclideanEquiv`. -/
@[simp] theorem frameEuclideanEquiv_apply (N p : ℕ) (v : Fin p → EuclideanSpace ℝ (Fin N))
    (q : Fin p × Fin N) : frameEuclideanEquiv N p v q = v q.1 q.2 := by rfl

/-- Coordinatewise evaluation of `(frameEuclideanEquiv N p).symm`. -/
@[simp] theorem frameEuclideanEquiv_symm_apply (N p : ℕ) (u : EuclideanSpace ℝ (Fin p × Fin N))
    (i : Fin p) (a : Fin N) : (frameEuclideanEquiv N p).symm u i a = u (i, a) := by rfl

/-- Gauge-modified residual transported to `EuclideanSpace ℝ (Fin p × Fin N)`. -/
def gaugeResidualE {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ) :
    EuclideanSpace ℝ (Fin p × Fin N) → EuclideanSpace ℝ (Fin p × Fin N) :=
  frameEuclideanEquiv N p ∘ gaugeResidual T G ∘ (frameEuclideanEquiv N p).symm

/-- Unfolding equality for `gaugeResidualE`. -/
theorem gaugeResidualE_def {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ) : gaugeResidualE T G =
    frameEuclideanEquiv N p ∘ gaugeResidual T G ∘ (frameEuclideanEquiv N p).symm := by rfl

/-- Pointwise evaluation of `gaugeResidualE`. -/
@[simp] theorem gaugeResidualE_apply {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin p × Fin N)) : gaugeResidualE T G u =
    frameEuclideanEquiv N p (gaugeResidual T G ((frameEuclideanEquiv N p).symm u)) := by rfl

/-- Preimage characterization at `0` for `gaugeResidualE` on nonzero vectors (`u ≠ 0`). -/
theorem gaugeResidualE_eq_zero_iff {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {u : EuclideanSpace ℝ (Fin p × Fin N)} (hu : u ≠ 0) :
    gaugeResidualE T G u = 0 ↔
      eigenResidual T ((frameEuclideanEquiv N p).symm u) = 0 ∧
        ∀ i j : Fin p, i < j → G ((frameEuclideanEquiv N p).symm u) i j = 0 := by
  have hv : (frameEuclideanEquiv N p).symm u ≠ 0 := by
    simpa [LinearEquiv.map_ne_zero_iff] using hu
  rw [gaugeResidualE_apply, ContinuousLinearEquiv.map_eq_zero_iff]
  exact gaugeResidual_eq_zero_iff hv

/-- Global differentiability of `gaugeResidual T G` when each strict upper-triangular gauge
function `u ↦ G u i j` (`i < j`) is everywhere differentiable. -/
theorem differentiable_gaugeResidual_of_gauge {N p : ℕ} (T : AntisymTensor N p)
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    (hG : ∀ i j : Fin p, i < j → Differentiable ℝ (fun u ↦ G u i j)) :
    Differentiable ℝ (gaugeResidual T G) := fun v ↦ by
  have heq : (gaugeResidual T G : (Fin p → EuclideanSpace ℝ (Fin N)) → _) =
      fun u ↦ eigenResidual T u + fun i ↦ ∑ j : Fin p, upperGauge (G u) i j • u j := by
    ext u i a; simp [gaugeResidual_apply]
  rw [heq]; refine (hasFDerivAt_eigenResidual T v).differentiableAt.add
    (differentiableAt_pi.mpr fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_)
  by_cases hij : i < j
  · have ht : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j • u j) =
        fun u ↦ G u i j • u j := funext fun u ↦ by simp [hij]
    rw [ht]; exact (hG i j hij v).smul (differentiableAt_apply j v)
  · have ht : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j • u j) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) := funext fun u ↦ by simp [hij]
    rw [ht]; exact differentiableAt_const _

/-- Conjugation by `frameEuclideanEquiv N p` preserves Fréchet differentiability at `v`. -/
theorem differentiableAt_gaugeResidualE_iff {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (gaugeResidualE T G) (frameEuclideanEquiv N p v) ↔
      DifferentiableAt ℝ (gaugeResidual T G) v := by
  let e := frameEuclideanEquiv N p
  refine ⟨fun h ↦ ?_, fun h ↦
    e.differentiableAt.comp (e v) (by simpa [e] using h.comp (e v) e.symm.differentiableAt)⟩
  have hcomp : gaugeResidual T G = e.symm ∘ gaugeResidualE T G ∘ e := by ext u i a; simp [e]
  rw [hcomp]; exact e.symm.differentiableAt.comp v (h.comp v e.differentiableAt)

/-- Conjugation by `frameEuclideanEquiv N p` preserves global Fréchet differentiability. -/
theorem differentiable_gaugeResidualE_of_differentiable {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    (hdiff : Differentiable ℝ (gaugeResidual T G)) :
    Differentiable ℝ (gaugeResidualE T G) := fun u ↦ by
  have hu : u = frameEuclideanEquiv N p ((frameEuclideanEquiv N p).symm u) := by simp
  rw [hu, differentiableAt_gaugeResidualE_iff]; exact hdiff _

/-- Exact equality of Jacobian determinants for `gaugeResidualE` and `gaugeResidual` at any point
`v` where `gaugeResidual T G` is Fréchet differentiable. -/
theorem det_fderiv_gaugeResidualE {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : DifferentiableAt ℝ (gaugeResidual T G) v) :
    (fderiv ℝ (gaugeResidualE T G) (frameEuclideanEquiv N p v)).det =
      (fderiv ℝ (gaugeResidual T G) v).det := by
  let e := frameEuclideanEquiv N p
  have hv' : HasFDerivAt (gaugeResidual T G)
      (fderiv ℝ (gaugeResidual T G) v) (e.symm (e v)) := by simpa [e] using hv.hasFDerivAt
  have hf : HasFDerivAt (gaugeResidualE T G)
      ((e : _ →L[ℝ] _).comp ((fderiv ℝ (gaugeResidual T G) v).comp (e.symm : _ →L[ℝ] _)))
      (e v) := by
    rw [gaugeResidualE_def]; exact e.hasFDerivAt.comp (e v) (hv'.comp (e v) e.symm.hasFDerivAt)
  rw [hf.fderiv]
  exact LinearMap.det_conj (fderiv ℝ (gaugeResidual T G) v : _ →ₗ[ℝ] _) e.toLinearEquiv

/-- Specialization of `det_fderiv_gaugeResidualE` when `G` vanishes on `i < j` at `v`. -/
theorem det_fderiv_gaugeResidualE_of_gauge_eq_zero {N p : ℕ} (T : AntisymTensor N p)
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hG0 : ∀ i j : Fin p, i < j → G v i j = 0)
    (hDG : ∀ i j : Fin p, i < j → HasFDerivAt (fun u ↦ G u i j) (DG i j) v) :
    (fderiv ℝ (gaugeResidualE T G) (frameEuclideanEquiv N p v)).det =
      (gaugeResidualFDeriv T DG v).det := by
  have hres := hasFDerivAt_gaugeResidual_of_gauge_eq_zero T hG0 hDG
  rw [det_fderiv_gaugeResidualE T G hres.differentiableAt, hres.fderiv]

/-- Genuine Kac–Rice / area formula with multiplicity for `gaugeResidualE T G`
(`eq:solution-delta-identity`, `eq:fixed-tensor-density`, `eq:genuine-distr`). -/
theorem kacRice_genuine_areaFormula {N p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : AntisymTensor N p) (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin p × Fin N))} (hs : MeasurableSet s)
    (hm : Measurable (gaugeResidualE T G))
    (hd : ∀ u ∈ s, DifferentiableAt ℝ (gaugeResidualE T G) u)
    (hdet : ∀ u ∈ s, (fderiv ℝ (gaugeResidualE T G) u).det ≠ 0)
    (hfin : ∀ᵐ y, (s ∩ (gaugeResidualE T G) ⁻¹' {y}).Finite)
    {g : EuclideanSpace ℝ (Fin p × Fin N) → F} (hg : StronglyMeasurable g) :
    ∫ u in s, |(fderiv ℝ (gaugeResidualE T G) u).det| • g (gaugeResidualE T G u) =
      ∫ y, ((s ∩ (gaugeResidualE T G) ⁻¹' {y}).ncard : ℝ) • g y :=
  TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hs hm hd hdet hfin hg

/-- Signed Kac–Rice / area formula for `gaugeResidualE T G` (`eq:signed-unfixed-distr`). -/
theorem kacRice_signed_areaFormula {N p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : AntisymTensor N p) (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (hdiff : Differentiable ℝ (gaugeResidual T G))
    (hfin : ∀ᵐ y, ((gaugeResidualE T G) ⁻¹' {y}).Finite)
    {g : EuclideanSpace ℝ (Fin p × Fin N) → F} (hg : StronglyMeasurable g)
    (hint : Integrable fun u ↦ (fderiv ℝ (gaugeResidualE T G) u).det • g (gaugeResidualE T G u)) :
    ∫ u, (fderiv ℝ (gaugeResidualE T G) u).det • g (gaugeResidualE T G u) =
      ∫ y, ((({u | 0 < (fderiv ℝ (gaugeResidualE T G) u).det} ∩
          (gaugeResidualE T G) ⁻¹' {y}).ncard : ℝ) -
        ({u | (fderiv ℝ (gaugeResidualE T G) u).det < 0} ∩
          (gaugeResidualE T G) ⁻¹' {y}).ncard) • g y :=
  TauCeti.integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul
    (differentiable_gaugeResidualE_of_differentiable hdiff) hfin hg hint

private lemma detTensor3_eigenOpFDeriv_stdFrame3 (h : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (i a : Fin 3) : eigenOpFDeriv detTensor3 stdFrame3 h i a =
      if a = i then ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, h j j else -h a i := by
  rw [eigenOpFDeriv_apply_coord]
  have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
      detTensor3 (Function.update (Function.update stdFrame3 i (EuclideanSpace.single a 1))
        j (h j)) = if a = i then h j j else if a = j then -h j i else 0 := fun j hj ↦ by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj; rw [detTensor3_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp at hji <;>
      simp [Matrix.det_fin_three, stdFrame3_apply, Function.update_apply]
  rw [Finset.sum_congr rfl hsingle]; by_cases hai : a = i
  · subst hai; simp
  · simp only [hai, ↓reduceIte]; rw [Finset.sum_eq_single a (fun _ _ hja ↦ by simp [Ne.symm hja])
      (fun ha ↦ absurd (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩) ha)]; simp

private lemma gaugeResidualFDeriv_detTensor3_stdFrame3_apply
    (h : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) :
    gaugeResidualFDeriv detTensor3 (fun i j ↦ linearGaugeFDeriv (le_refl 3) 1 i j) stdFrame3
        h i a = if i = a then h i i - ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, h j j
      else if i < a then h i a + 2 * h a i else h i a + h a i := by
  rw [gaugeResidualFDeriv_apply, PiLp.add_apply, eigenResidualFDeriv_apply, Pi.sub_apply,
    PiLp.sub_apply, detTensor3_eigenOpFDeriv_stdFrame3, WithLp.ofLp_sum, Finset.sum_apply]
  have hgauge : (∑ j : Fin 3, ((if i < j then linearGaugeFDeriv (le_refl 3) 1 i j h else 0) •
      stdFrame3 j) a) = if i < a then h a i else 0 := by
    rw [Finset.sum_eq_single a (fun j _ hja ↦ by by_cases hij : i < j <;> simp [hij, hja])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    by_cases hia : i < a <;> simp [hia]
  rw [hgauge]; by_cases hia : i = a
  · subst hia; simp
  · have hai : a ≠ i := Ne.symm hia; by_cases hlt : i < a <;> simp [hia, hai, hlt]; ring

private def idx3Equiv : Fin 3 × Fin 3 ≃ Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) where
  toFun | (0, 0) => Sum.inl 0 | (1, 1) => Sum.inl 1 | (2, 2) => Sum.inl 2
        | (0, 1) => Sum.inr (Sum.inl 0) | (1, 0) => Sum.inr (Sum.inl 1)
        | (0, 2) => Sum.inr (Sum.inr (Sum.inl 0)) | (2, 0) => Sum.inr (Sum.inr (Sum.inl 1))
        | (1, 2) => Sum.inr (Sum.inr (Sum.inr 0)) | (2, 1) => Sum.inr (Sum.inr (Sum.inr 1))
  invFun | Sum.inl 0 => (0, 0) | Sum.inl 1 => (1, 1) | Sum.inl 2 => (2, 2)
         | Sum.inr (Sum.inl 0) => (0, 1) | Sum.inr (Sum.inl 1) => (1, 0)
         | Sum.inr (Sum.inr (Sum.inl 0)) => (0, 2) | Sum.inr (Sum.inr (Sum.inl 1)) => (2, 0)
         | Sum.inr (Sum.inr (Sum.inr 0)) => (1, 2) | Sum.inr (Sum.inr (Sum.inr 1)) => (2, 1)
  left_inv q := by rcases q with ⟨i, a⟩; fin_cases i <;> fin_cases a <;> rfl
  right_inv x := by rcases x with x | x | x | x <;> fin_cases x <;> rfl

/-- Joint Kac–Rice nondegeneracy on `(detTensor3, stdFrame3, linearGauge (le_refl 3) 1)`:
`stdFrame3` maps to a nonzero zero of `gaugeResidualE`, the map is everywhere differentiable,
its Jacobian determinant equals `4 ≠ 0`, and its Faddeev–Popov determinant equals `-1 ≠ 0`. -/
theorem detTensor3_kacRice_nondegenerate :
    frameEuclideanEquiv 3 3 stdFrame3 ≠ 0 ∧
      gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1)
        (frameEuclideanEquiv 3 3 stdFrame3) = 0 ∧
      Differentiable ℝ (gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1)) ∧
      (fderiv ℝ (gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1))
        (frameEuclideanEquiv 3 3 stdFrame3)).det = 4 ∧
      fpDet (linearGauge (le_refl 3) 1) stdFrame3 = -1 := by
  obtain ⟨_, hG0, hgauge, hfp⟩ := stdFrame3_strictTriangularGauge_and_fpDet 1
  have hne : frameEuclideanEquiv 3 3 stdFrame3 ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 3 × Fin 3) ↦ u (0, 0)) h0
    simp [stdFrame3_apply] at h00
  have hresE : gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1)
      (frameEuclideanEquiv 3 3 stdFrame3) = 0 := by simp [gaugeResidualE_apply, hgauge]
  have hdiffE : Differentiable ℝ (gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1)) :=
    differentiable_gaugeResidualE_of_differentiable <| differentiable_gaugeResidual_of_gauge
      detTensor3 fun i j _ v ↦ (hasFDerivAt_linearGauge (le_refl 3) 1 v i j).differentiableAt
  have hdetE : (fderiv ℝ (gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1))
      (frameEuclideanEquiv 3 3 stdFrame3)).det = 4 := by
    rw [det_fderiv_gaugeResidualE_of_gauge_eq_zero detTensor3 hG0
      (fun i j _ ↦ hasFDerivAt_linearGauge (le_refl 3) 1 stdFrame3 i j)]
    let b0 := (Pi.basisFun ℝ (Fin 3 × Fin 3)).map
      (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.toLinearEquiv
    let b := b0.map (frameEuclideanEquiv 3 3).symm.toLinearEquiv
    let D := (gaugeResidualFDeriv detTensor3
      (fun i j ↦ linearGaugeFDeriv (le_refl 3) 1 i j) stdFrame3 :
      (Fin 3 → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (Fin 3 → EuclideanSpace ℝ (Fin 3)))
    change LinearMap.det D = 4
    rw [← LinearMap.det_toMatrix b D, ← Matrix.det_reindex_self idx3Equiv]
    let A0 : Matrix (Fin 3) (Fin 3) ℝ := ![![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![1, 1]]
    let δ (k d j c : Fin 3) : ℝ := if k = j ∧ d = c then 1 else 0
    have hb : ∀ j c k d : Fin 3, b (j, c) k d = δ k d j c := fun j c k d ↦ by
      simp [b, b0, Pi.basisFun_apply, Prod.ext_iff, eq_comm, δ]
    have hentry : ∀ i a j c : Fin 3, (LinearMap.toMatrix b b D) (i, a) (j, c) =
        if i = a then δ i i j c - ((δ 0 0 j c + δ 1 1 j c + δ 2 2 j c) - δ i i j c)
        else if i < a then δ i a j c + 2 * δ a i j c else δ i a j c + δ a i j c :=
      fun i a j c ↦ by
        rw [LinearMap.toMatrix_apply, show (b.repr (D (b (j, c)))) (i, a) =
          (D (b (j, c)) i).ofLp a by simp [b, b0, Pi.basisFun_repr]]
        change (gaugeResidualFDeriv detTensor3 (fun i j ↦ linearGaugeFDeriv (le_refl 3) 1 i j)
          stdFrame3 (b (j, c)) i).ofLp a = _
        rw [gaugeResidualFDeriv_detTensor3_stdFrame3_apply,
          Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]; simp [hb]
    have hM_eq : (LinearMap.toMatrix b b D).reindex idx3Equiv idx3Equiv =
        Matrix.fromBlocks A0 0 0 (Matrix.fromBlocks A1 0 0 (Matrix.fromBlocks A1 0 0 A1)) := by
      ext x y; rw [Matrix.reindex_apply]
      rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
        fin_cases x <;> fin_cases y <;> simp [idx3Equiv, hentry, δ, A0, A1, Matrix.fromBlocks]
    have hA0 : A0.det = -4 := by rw [Matrix.det_fin_three]; simp [A0]; norm_num
    have hA1 : A1.det = -1 := by rw [Matrix.det_fin_two]; simp [A1]; norm_num
    rw [hM_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, hA0, hA1]; norm_num
  exact ⟨hne, hresE, hdiffE, hdetE, by rw [hfp]; norm_num⟩

/-! ### 3. Appendix B Triangular Parallel–Transverse Factorization -/

/-- Strict lower-triangular index pairs `(i, j)` with `j < i` in `Fin p`. -/
abbrev LowerPair (p : ℕ) : Type := { q : Fin p × Fin p // q.2 < q.1 }

/-- Lower-triangular Gramian projection equivalence (`eq:app-deltas-off-diag-g`,
`main.tex:2249–2256`): `⟪gaugeResidual T G v i, v j⟫_ℝ = 0` for all `j < i` iff
`gramMatrix v i j = 0` for all `j < i`. -/
theorem inner_gaugeResidual_lower_eq_zero_iff {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (∀ i j : Fin p, j < i → ⟪gaugeResidual T G v i, v j⟫_ℝ = 0) ↔
      (∀ i j : Fin p, j < i → gramMatrix v i j = 0) := by
  have heval : ∀ i j : Fin p, j < i → ⟪gaugeResidual T G v i, v j⟫_ℝ =
      gramMatrix v i j + ∑ k : Fin p, upperGauge (G v) i k * gramMatrix v k j := fun i j hji ↦ by
    rw [gaugeResidual_apply, inner_add_left, inner_eigenResidual_of_ne T v hji.ne',
      gramMatrix_apply, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, gramMatrix_apply]
  refine ⟨fun h i j hji ↦ ?_, fun h i j hji ↦ ?_⟩
  · have hdesc : ∀ d : ℕ, ∀ i' : Fin p, p - 1 - i'.val = d →
        ∀ j' : Fin p, j' < i' → gramMatrix v i' j' = 0 := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i' hd j' hj'i'; have hres := h i' j' hj'i'; rw [heval i' j' hj'i'] at hres
        have hsum : ∑ k : Fin p, upperGauge (G v) i' k * gramMatrix v k j' = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            by_cases hik : i' < k
            · have hk_lt := k.isLt; have hi_lt : i'.val < k.val := hik
              rw [ih (p - 1 - k.val) (by omega) k rfl j' (lt_trans hj'i' hik), mul_zero]
            · rw [upperGauge_of_le (G v) (not_lt.mp hik), zero_mul]
        linarith
    exact hdesc (p - 1 - i.val) i rfl j hji
  · rw [heval i j hji, h i j hji, zero_add]; exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i < k
      · rw [h k j (lt_trans hji hik), mul_zero]
      · rw [upperGauge_of_le (G v) (not_lt.mp hik), zero_mul]

/-- When `gramMatrix v` is diagonal (`gramMatrix v a b = 0` for `a ≠ b`), the parallel components
of `gaugeResidual T G v` split into `G^{i,j} g^{jj}` (`i < j`), `0` (`j < i`), and `⟪f^i, v^i⟫`
(`i = j`) (`eq:app-deltas-gauge-zero`, `eq:app-deltas-remaining-diag`, `main.tex:2259–2271`). -/
theorem inner_gaugeResidual_of_diag_gramMatrix {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hdiag : ∀ a b : Fin p, a ≠ b → gramMatrix v a b = 0) :
    (∀ i j : Fin p, i < j → ⟪gaugeResidual T G v i, v j⟫_ℝ = G v i j * gramMatrix v j j) ∧
      (∀ i j : Fin p, j < i → ⟪gaugeResidual T G v i, v j⟫_ℝ = 0) ∧
      (∀ i : Fin p, ⟪gaugeResidual T G v i, v i⟫_ℝ = ⟪eigenResidual T v i, v i⟫_ℝ) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [gaugeResidual_apply, inner_add_left, inner_eigenResidual_of_ne T v hij.ne,
      ← gramMatrix_apply v i j, hdiag i j hij.ne, zero_add, sum_inner, Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [real_inner_smul_left, ← gramMatrix_apply, hdiag k j hkj, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [real_inner_smul_left, upperGauge_of_lt (G v) hij, gramMatrix_apply]
  · exact (inner_gaugeResidual_lower_eq_zero_iff T G v).mpr
      (fun a b hab ↦ hdiag a b hab.ne') i j hji
  · rw [gaugeResidual_apply, inner_add_left, sum_inner, Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_smul_left]; by_cases hij : j = i
      · subst hij; rw [upperGauge_of_le (G v) le_rfl, zero_mul]
      · rw [← gramMatrix_apply, hdiag j i hij, mul_zero], add_zero]

/-- Invertibility of `gramMatrix v` from `∀ i, v i ≠ 0` and lower-triangular vanishing
`∀ j < i, gramMatrix v i j = 0` (`main.tex:2258, 2273`). -/
theorem gramMatrix_diag_and_isUnit_of_lower_eq_zero {N p : ℕ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : ∀ i : Fin p, v i ≠ 0)
    (hlow : ∀ i j : Fin p, j < i → gramMatrix v i j = 0) :
    gramMatrix v = Matrix.diagonal (fun i : Fin p ↦ ‖v i‖ ^ 2) ∧
      IsUnit (gramMatrix v) ∧ (∀ j : Fin p, 0 < gramMatrix v j j) := by
  have hdiag : gramMatrix v = Matrix.diagonal (fun i : Fin p ↦ ‖v i‖ ^ 2) := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Matrix.diagonal_apply_ne _ hij.ne, gramMatrix_apply, real_inner_comm,
        ← gramMatrix_apply]; exact hlow j i hij
    · rw [Matrix.diagonal_apply_eq, gramMatrix_apply, real_inner_self_eq_norm_sq]
    · rw [Matrix.diagonal_apply_ne _ hji.ne']; exact hlow i j hji
  have hpos : ∀ j : Fin p, 0 < gramMatrix v j j := fun j ↦ by
    rw [hdiag, Matrix.diagonal_apply_eq]; exact pow_pos (norm_pos_iff.mpr (hv j)) 2
  have hdet_pos : 0 < (gramMatrix v).det := by
    rw [hdiag, Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ by
      have := hpos j; rwa [hdiag, Matrix.diagonal_apply_eq] at this
  exact ⟨hdiag, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_pos.ne'.isUnit, hpos⟩

/-- Appendix B zero equivalence (`eq:delta-ftildes-to-delta-f-g`, `main.tex:2226–2230`). -/
theorem appendixB_zero_iff {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : v ≠ 0) :
    gaugeResidual T G v = 0 ↔
      (∀ i j : Fin p, j < i → gramMatrix v i j = 0) ∧
      (∀ i j : Fin p, i < j → G v i j = 0) ∧
      (∀ i : Fin p, ⟪eigenResidual T v i, v i⟫_ℝ = 0) ∧
      (∀ i : Fin p, perpProjector v (eigenResidual T v i) = 0) := by
  refine ⟨fun hres ↦ ?_, fun ⟨hlow, hG, hdiag, hperp⟩ ↦ ?_⟩
  · have hpair := (gaugeResidual_eq_zero_iff hv).mp hres
    have horth := (eigenResidual_eq_zero_orthonormal hpair.1).1
    exact ⟨fun i j hji ↦ by simpa [gramMatrix_apply] using horth i j hji.ne',
      hpair.2, fun i ↦ by rw [hpair.1]; simp, fun i ↦ by rw [hpair.1]; simp⟩
  · rw [gaugeResidual_eq_zero_iff hv]; refine ⟨(eigenResidual_eq_zero_iff T v).mpr fun i ↦ ?_, hG⟩
    have horth : ∀ a b : Fin p, a ≠ b → ⟪v a, v b⟫_ℝ = 0 := fun a b hab ↦ by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [real_inner_comm]; simpa [gramMatrix_apply] using hlow b a h
      · simpa [gramMatrix_apply] using hlow a b h
    have hpar : parProjector v (eigenResidual T v i) = 0 := by
      rw [parProjector_apply]; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hinner : ⟪v b, eigenResidual T v i⟫_ℝ = 0 := by
        rw [real_inner_comm]; by_cases hbi : i = b
        · subst hbi; exact hdiag i
        · rw [inner_eigenResidual_of_ne T v hbi]; exact horth i b hbi
      rw [hinner, mul_zero, zero_smul]
    have h0 := hperp i
    rw [perpProjector_apply, hpar, sub_zero, eigenResidual_apply, sub_eq_zero] at h0
    exact h0.symm

/-- Upper–diagonal–lower block upper-triangular Jacobian matrix modeling the parallel-sector
linearization `((i < j ↦ G^{i,j} g^{jj} + g^{ji}), (i ↦ f_diag^i), (i > j ↦ g^{ij}))` in
Appendix B (`eq:delta-ftildes-to-delta-f-g`, `main.tex:2243–2265`). -/
def appendixBUpperMap {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    Matrix (UpperPair p ⊕ (Fin p ⊕ LowerPair p))
      (UpperPair p ⊕ (Fin p ⊕ LowerPair p)) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun I : UpperPair p ↦ gramMatrix v I.1.2 I.1.2)
    (Matrix.of fun (I : UpperPair p) (x : Fin p ⊕ LowerPair p) ↦ match x with
      | Sum.inl _ => 0
      | Sum.inr J => if I.1.1 = J.1.2 ∧ I.1.2 = J.1.1 then (1 : ℝ) else 0) 0 1

/-- Unfolding equality for `appendixBUpperMap`. -/
theorem appendixBUpperMap_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    appendixBUpperMap v = Matrix.fromBlocks
      (Matrix.diagonal fun I : UpperPair p ↦ gramMatrix v I.1.2 I.1.2)
      (Matrix.of fun (I : UpperPair p) (x : Fin p ⊕ LowerPair p) ↦ match x with
        | Sum.inl _ => 0
        | Sum.inr J => if I.1.1 = J.1.2 ∧ I.1.2 = J.1.1 then (1 : ℝ) else 0) 0 1 := by rfl

/-- Action of `appendixBUpperMap v` on `(gUp, fDiag, gLow)`. -/
theorem appendixBUpperMap_mulVec {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (gUp : UpperPair p → ℝ) (fDiag : Fin p → ℝ) (gLow : LowerPair p → ℝ) :
    (∀ I : UpperPair p, (appendixBUpperMap v *ᵥ Sum.elim gUp (Sum.elim fDiag gLow)) (Sum.inl I) =
        gramMatrix v I.1.2 I.1.2 * gUp I + gLow ⟨(I.1.2, I.1.1), I.2⟩) ∧
      (∀ i : Fin p, (appendixBUpperMap v *ᵥ Sum.elim gUp (Sum.elim fDiag gLow))
        (Sum.inr (Sum.inl i)) = fDiag i) ∧
      (∀ J : LowerPair p, (appendixBUpperMap v *ᵥ Sum.elim gUp (Sum.elim fDiag gLow))
        (Sum.inr (Sum.inr J)) = gLow J) := by
  classical
  refine ⟨fun I ↦ ?_, fun i ↦ ?_, fun J ↦ ?_⟩
  · simp only [appendixBUpperMap_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
      Matrix.of_apply]
    have hdiag : (∑ x : UpperPair p, Matrix.diagonal
        (fun q : UpperPair p ↦ gramMatrix v q.1.2 q.1.2) I x * gUp x) =
        gramMatrix v I.1.2 I.1.2 * gUp I := by
      rw [Finset.sum_eq_single I (fun x _ hx ↦ by simp [hx.symm]) (by simp)]; simp
    have hlow : (∑ J : LowerPair p, (if I.1.1 = J.1.2 ∧ I.1.2 = J.1.1 then (1 : ℝ) else 0) *
        gLow J) = gLow ⟨(I.1.2, I.1.1), I.2⟩ := by
      rw [Finset.sum_eq_single ⟨(I.1.2, I.1.1), I.2⟩ (fun J _ hJ ↦ by
        simp [show ¬ (I.1.1 = J.1.2 ∧ I.1.2 = J.1.1) from fun ⟨h1, h2⟩ ↦
          hJ (Subtype.ext (Prod.ext h2.symm h1.symm))]) (fun hJ ↦ absurd (Finset.mem_univ _) hJ)]
      simp
    rw [hdiag, hlow]; simp only [zero_mul, Finset.sum_const_zero, zero_add]
  · simp only [appendixBUpperMap_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.one_apply, Sum.elim_inr, Sum.elim_inl]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (by simp)]; simp
  · simp only [appendixBUpperMap_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.one_apply, Sum.elim_inr]
    rw [Finset.sum_eq_single J (fun K _ hKJ ↦ by simp [hKJ.symm]) (by simp)]; simp

/-- Determinant of `appendixBUpperMap v` equals `∏ I : UpperPair p, g^{I.2, I.2}`
(`eq:app-deltas-gauge-zero`, `main.tex:2263`). -/
theorem det_appendixBUpperMap {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (appendixBUpperMap v).det = ∏ I : UpperPair p, gramMatrix v I.1.2 I.1.2 := by
  rw [appendixBUpperMap_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Matrix.det_one, mul_one]

/-- Combined Appendix B Jacobian factor (`eq:delta-ftildes-to-delta-f-g`, `main.tex:2227`)
linking `sqrt_abs_det_parExpand_gramMatrix` (`|det g|^(p/2)`) with
`|(appendixBUpperMap v).det|⁻¹ = ∏_{i < j} |g^{jj}|⁻¹`. -/
theorem appendixB_jacobian_factor {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    Real.sqrt |(Matrix.of fun a b : Fin p × Fin p ↦
        ∑ i : Fin p, ⟪parExpand v (Pi.single a.1 (Pi.single a.2 1)) i,
          parExpand v (Pi.single b.1 (Pi.single b.2 1)) i⟫_ℝ).det| *
      |(appendixBUpperMap v).det|⁻¹ = |(gramMatrix v).det| ^ ((p : ℝ) / 2) *
        ∏ I : UpperPair p, |gramMatrix v I.1.2 I.1.2|⁻¹ := by
  rw [sqrt_abs_det_parExpand_gramMatrix, det_appendixBUpperMap, Finset.abs_prod,
    Finset.prod_inv_distrib]

end Papers.arxiv_2510_20398
