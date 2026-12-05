module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_07250.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Symmetric Order-`s` Tensors, Permutation Orbits, and Gaussian Noise Independence

Formalization of symmetric order-`s` tensors, coordinate-permutation orbits $S_1, \dots, S_L$,
the orbit-stabilizer variance bound $1/s! \le \sigma_\ell^2 \le 1$, and mutual independence of
orbit-representative entries under symmetric Gaussian noise from Section 3.1 of
`arXiv:2510.07250`.

## Main declarations

- `rank1Tensor`, `permuteTensor`, `isSymmetricTensor`, `symmetrizeTensor`: order-`s` tensors.
- `TensorOrbit`, `mkOrbit`, `outOrbit`, `orbitFinset`, `permStab`,
  `card_orbitFinset_mul_card_permStab`, `orbitVariance`, `orbitVariance_bounds`,
  `card_tensorOrbit_le`: permutation orbits and variance bounds.
- `asymmGaussianTensorMeasure`, `symmGaussianTensorMeasure`, `symmRecon`,
  `symmGaussianOrbitMeasure`, `map_symmetrizeTensor_out_asymmGaussian`,
  `symmGaussianTensorMeasure_eq_map_symmRecon`, `iIndepFun_symmGaussian_orbitReps`,
  `tensorPCAGaussianMeasure`, `tensorPCAGaussianMeasure_eq_map_symmRecon`: Gaussian tensor noise
  laws and orbit product factorization.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

/-! ### Order-`s` tensors, rank-1 spikes, coordinate permutations, and symmetrization -/

/-- Order-`s` rank-1 tensor $v^{\otimes s}$ on `(Fin s → Fin n) → ℝ`. -/
def rank1Tensor {s n : ℕ} (v : Fin n → ℝ) : (Fin s → Fin n) → ℝ := fun idx ↦ ∏ k, v (idx k)
@[simp] theorem rank1Tensor_apply {s n : ℕ} (v : Fin n → ℝ) (idx : Fin s → Fin n) :
    rank1Tensor v idx = ∏ k : Fin s, v (idx k) := rfl

/-- Coordinate permutation $T^\pi_{i_1,\dots,i_s} = T_{i_{\pi(1)},\dots,i_{\pi(s)}}$. -/
def permuteTensor {s n : ℕ} (π : Equiv.Perm (Fin s)) (T : (Fin s → Fin n) → ℝ) :
    (Fin s → Fin n) → ℝ := fun idx ↦ T (idx ∘ π)
@[simp] theorem permuteTensor_apply {s n : ℕ} (π : Equiv.Perm (Fin s)) (T : (Fin s → Fin n) → ℝ)
    (idx : Fin s → Fin n) : permuteTensor π T idx = T (idx ∘ π) := rfl
theorem permuteTensor_rank1Tensor {s n : ℕ} (π : Equiv.Perm (Fin s)) (v : Fin n → ℝ) :
    permuteTensor π (rank1Tensor v) = rank1Tensor v :=
  funext fun idx ↦ Fintype.prod_equiv π _ (fun k ↦ v (idx k)) fun _ ↦ rfl

/-- Symmetry predicate for an order-`s` tensor. -/
def isSymmetricTensor {s n : ℕ} (T : (Fin s → Fin n) → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin s), permuteTensor π T = T
theorem isSymmetricTensor_def {s n : ℕ} (T : (Fin s → Fin n) → ℝ) :
    isSymmetricTensor T ↔ ∀ π : Equiv.Perm (Fin s), permuteTensor π T = T := Iff.rfl

/-- Tensor symmetrization $\mathcal{R}_1(T) = \frac{1}{s!} \sum_{\pi \in \mathfrak{S}_s} T^\pi$. -/
def symmetrizeTensor {s n : ℕ} (T : (Fin s → Fin n) → ℝ) : (Fin s → Fin n) → ℝ :=
  fun idx ↦ (s ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin s), T (idx ∘ π)
@[simp] theorem symmetrizeTensor_apply {s n : ℕ} (T : (Fin s → Fin n) → ℝ) (idx : Fin s → Fin n) :
    symmetrizeTensor T idx = (s ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin s), T (idx ∘ π) := rfl
theorem symmetrizeTensor_add {s n : ℕ} (T₁ T₂ : (Fin s → Fin n) → ℝ) :
    symmetrizeTensor (T₁ + T₂) = symmetrizeTensor T₁ + symmetrizeTensor T₂ := by
  ext idx; simp [Finset.sum_add_distrib, mul_add]
theorem symmetrizeTensor_smul {s n : ℕ} (c : ℝ) (T : (Fin s → Fin n) → ℝ) :
    symmetrizeTensor (c • T) = c • symmetrizeTensor T := by
  ext idx; simp only [symmetrizeTensor_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem continuous_symmetrizeTensor (s n : ℕ) : Continuous (symmetrizeTensor (s := s) (n := n)) :=
  continuous_pi fun idx ↦ by
    change Continuous fun T : (Fin s → Fin n) → ℝ ↦
      (s ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin s), T (idx ∘ π)
    fun_prop
theorem measurable_symmetrizeTensor (s n : ℕ) : Measurable (symmetrizeTensor (s := s) (n := n)) :=
  (continuous_symmetrizeTensor s n).measurable
theorem symmetrizeTensor_rank1Tensor {s n : ℕ} (v : Fin n → ℝ) :
    symmetrizeTensor (rank1Tensor (s := s) v) = rank1Tensor v := by
  ext idx
  have ht : ∀ π : Equiv.Perm (Fin s), rank1Tensor v (idx ∘ π) = rank1Tensor v idx :=
    fun π ↦ congrFun (permuteTensor_rank1Tensor π v) idx
  simp only [symmetrizeTensor_apply, ht, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero s)]
theorem isSymmetricTensor_symmetrizeTensor {s n : ℕ} (T : (Fin s → Fin n) → ℝ) :
    isSymmetricTensor (symmetrizeTensor T) := fun σ ↦ by
  ext idx; simp only [permuteTensor_apply, symmetrizeTensor_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ (fun π ↦ T (idx ∘ π)) fun _ ↦ rfl

/-! ### Permutation orbits, stabilizer identity, and entrywise variance bounds -/

/-- Equivalence relation on index tuples `Fin s → Fin n` up to coordinate permutation. -/
def permRel (s n : ℕ) (idx₁ idx₂ : Fin s → Fin n) : Prop :=
  ∃ π : Equiv.Perm (Fin s), idx₁ ∘ π = idx₂
instance instDecidableRelPermRel (s n : ℕ) : DecidableRel (permRel s n) :=
  fun _ _ ↦ Fintype.decidableExistsFintype
/-- Setoid of index tuples modulo coordinate permutations. -/
def permSetoid (s n : ℕ) : Setoid (Fin s → Fin n) where
  r := permRel s n
  iseqv :=
    { refl := fun _ ↦ ⟨1, rfl⟩
      symm := by rintro _ _ ⟨π, rfl⟩; exact ⟨π⁻¹, funext fun k ↦ by simp⟩
      trans := by rintro _ _ _ ⟨π₁, rfl⟩ ⟨π₂, rfl⟩; exact ⟨π₁ * π₂, rfl⟩ }
/-- Quotient space of permutation orbits $S_1, \dots, S_L$ of index tuples `(Fin s → Fin n)`. -/
def TensorOrbit (s n : ℕ) : Type := Quotient (permSetoid s n)
/-- Canonical quotient projection mapping an index tuple to its permutation orbit. -/
def mkOrbit {s n : ℕ} (idx : Fin s → Fin n) : TensorOrbit s n := Quotient.mk (permSetoid s n) idx
/-- Canonical representative index tuple chosen from a permutation orbit `ℓ : TensorOrbit s n`. -/
def outOrbit {s n : ℕ} (ℓ : TensorOrbit s n) : Fin s → Fin n := Quotient.out ℓ
@[simp] theorem mkOrbit_outOrbit {s n : ℕ} (ℓ : TensorOrbit s n) : mkOrbit (outOrbit ℓ) = ℓ :=
  Quotient.out_eq ℓ
theorem permRel_mkOrbit_iff {s n : ℕ} {idx₁ idx₂ : Fin s → Fin n} :
    mkOrbit idx₁ = mkOrbit idx₂ ↔ permRel s n idx₁ idx₂ := Quotient.eq (r := permSetoid s n)
theorem mkOrbit_comp_perm {s n : ℕ} (idx : Fin s → Fin n) (π : Equiv.Perm (Fin s)) :
    mkOrbit (idx ∘ π) = mkOrbit idx := (permRel_mkOrbit_iff.mpr ⟨π, rfl⟩).symm
instance instDecidableEqTensorOrbit (s n : ℕ) : DecidableEq (TensorOrbit s n) :=
  @Quotient.decidableEq _ (permSetoid s n) (instDecidableRelPermRel s n)
instance instFintypeTensorOrbit (s n : ℕ) : Fintype (TensorOrbit s n) where
  elems := Finset.univ.image mkOrbit
  complete := fun ℓ ↦ Quotient.inductionOn ℓ fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
instance instMeasurableSpaceTensorOrbit (s n : ℕ) : MeasurableSpace (TensorOrbit s n) := ⊤
instance instMeasurableSingletonClassTensorOrbit (s n : ℕ) :
    MeasurableSingletonClass (TensorOrbit s n) := ⟨fun _ ↦ trivial⟩

/-- Finite orbit subset $S_\ell \subseteq [n]^s$ corresponding to `ℓ : TensorOrbit s n`. -/
def orbitFinset {s n : ℕ} (ℓ : TensorOrbit s n) : Finset (Fin s → Fin n) :=
  Finset.univ.filter fun idx ↦ mkOrbit idx = ℓ
private lemma mem_orbitFinset_iff {s n : ℕ} {ℓ : TensorOrbit s n} {idx : Fin s → Fin n} :
    idx ∈ orbitFinset ℓ ↔ mkOrbit idx = ℓ := by simp [orbitFinset]
private lemma orbitFinset_nonempty {s n : ℕ} (ℓ : TensorOrbit s n) : (orbitFinset ℓ).Nonempty :=
  ⟨outOrbit ℓ, mem_orbitFinset_iff.mpr (mkOrbit_outOrbit ℓ)⟩
private lemma orbitFinset_disjoint {s n : ℕ} {ℓ₁ ℓ₂ : TensorOrbit s n} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (orbitFinset ℓ₁) (orbitFinset ℓ₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    h ((mem_orbitFinset_iff.mp h1).symm.trans (mem_orbitFinset_iff.mp h2))
private lemma biUnion_orbitFinset (s n : ℕ) :
    (Finset.univ : Finset (TensorOrbit s n)).biUnion orbitFinset = Finset.univ := by
  ext idx; simp [orbitFinset]

/-- Stabilizer subgroup finset $\mathrm{Stab}(\mathrm{idx}) \subseteq \mathfrak{S}_s$. -/
def permStab {s n : ℕ} (idx : Fin s → Fin n) : Finset (Equiv.Perm (Fin s)) :=
  Finset.univ.filter fun π ↦ idx ∘ π = idx
private lemma mem_permStab_iff {s n : ℕ} {idx : Fin s → Fin n} {π : Equiv.Perm (Fin s)} :
    π ∈ permStab idx ↔ idx ∘ π = idx := by simp [permStab]
private lemma card_permStab_pos {s n : ℕ} (idx : Fin s → Fin n) : 0 < (permStab idx).card :=
  Finset.card_pos.mpr ⟨1, mem_permStab_iff.mpr rfl⟩
private lemma card_fiber_perm_eq {s n : ℕ} (idx idx' : Fin s → Fin n)
    (hidx' : idx' ∈ orbitFinset (mkOrbit idx)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin s) ↦ idx ∘ π = idx').card =
      (permStab idx).card := by
  obtain ⟨π₀, hπ₀⟩ := permRel_mkOrbit_iff.mp (mem_orbitFinset_iff.mp hidx').symm
  refine Finset.card_bij (fun π _ ↦ π * π₀⁻¹) ?_ (fun _ _ _ _ ↦ mul_right_cancel) ?_
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [mem_permStab_iff]; exact funext fun k ↦ (congrFun hπ (π₀⁻¹ k)).trans
      ((congrFun hπ₀ (π₀⁻¹ k)).symm.trans (congrArg idx (Equiv.apply_symm_apply π₀ k)))
  · intro σ hσ; rw [mem_permStab_iff] at hσ; refine ⟨σ * π₀, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact funext fun k ↦ (congrFun hσ (π₀ k)).trans (congrFun hπ₀ k)

/-- Orbit-stabilizer cardinality identity `|S_{[idx]}| * |Stab(idx)| = s!`. -/
theorem card_orbitFinset_mul_card_permStab {s n : ℕ} (idx : Fin s → Fin n) :
    (orbitFinset (mkOrbit idx)).card * (permStab idx).card = s ! := by
  have hm : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      idx ∘ π ∈ orbitFinset (mkOrbit idx) := fun π _ ↦
    mem_orbitFinset_iff.mpr (mkOrbit_comp_perm idx π)
  calc (orbitFinset (mkOrbit idx)).card * (permStab idx).card
      = ∑ _idx' ∈ orbitFinset (mkOrbit idx), (permStab idx).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ idx' ∈ orbitFinset (mkOrbit idx),
          (Finset.univ.filter fun π : Equiv.Perm (Fin s) ↦ idx ∘ π = idx').card :=
        (Finset.sum_congr rfl fun idx' h ↦ card_fiber_perm_eq idx idx' h).symm
    _ = s ! := by rw [← Finset.card_eq_sum_card_fiberwise hm]; simp [Fintype.card_perm]

private lemma sum_perm_eq_card_permStab_mul_sum_orbitFinset {s n : ℕ} (idx : Fin s → Fin n)
    (G : (Fin s → Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin s), G (idx ∘ π) =
      ((permStab idx).card : ℝ) * ∑ idx' ∈ orbitFinset (mkOrbit idx), G idx' := by
  have hm : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      idx ∘ π ∈ orbitFinset (mkOrbit idx) := fun π _ ↦
    mem_orbitFinset_iff.mpr (mkOrbit_comp_perm idx π)
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun π ↦ G (idx ∘ π)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx' hidx' ↦ ?_
  have hc : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin s) ↦ idx ∘ π = idx'), G (idx ∘ π) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin s) ↦ idx ∘ π = idx'), G idx' :=
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  rw [hc, Finset.sum_const, nsmul_eq_mul, card_fiber_perm_eq idx idx' hidx']

/-- Orbit-average formula for `symmetrizeTensor`. -/
theorem symmetrizeTensor_eq_orbit_avg {s n : ℕ} (G : (Fin s → Fin n) → ℝ) (idx : Fin s → Fin n) :
    symmetrizeTensor G idx =
      ((orbitFinset (mkOrbit idx)).card : ℝ)⁻¹ * ∑ idx' ∈ orbitFinset (mkOrbit idx), G idx' := by
  rw [symmetrizeTensor_apply, sum_perm_eq_card_permStab_mul_sum_orbitFinset]
  have hcard : (s ! : ℝ) = ((orbitFinset (mkOrbit idx)).card : ℝ) * ((permStab idx).card : ℝ) := by
    exact_mod_cast (card_orbitFinset_mul_card_permStab idx).symm
  rw [hcard]; field_simp [(Nat.cast_ne_zero (R := ℝ)).mpr (card_permStab_pos idx).ne',
    (Nat.cast_ne_zero (R := ℝ)).mpr (Finset.card_pos.mpr (orbitFinset_nonempty _)).ne']
theorem symmetrizeTensor_eq_of_mkOrbit_eq {s n : ℕ} (G : (Fin s → Fin n) → ℝ)
    {idx₁ idx₂ : Fin s → Fin n} (h : mkOrbit idx₁ = mkOrbit idx₂) :
    symmetrizeTensor G idx₁ = symmetrizeTensor G idx₂ := by
  rw [symmetrizeTensor_eq_orbit_avg, symmetrizeTensor_eq_orbit_avg, h]

/-- Orbit variance $\sigma_\ell^2 = 1 / |S_\ell|$ of each symmetrized tensor entry in orbit `ℓ`. -/
def orbitVariance (s n : ℕ) (ℓ : TensorOrbit s n) : ℝ := ((orbitFinset ℓ).card : ℝ)⁻¹
theorem orbitVariance_def (s n : ℕ) (ℓ : TensorOrbit s n) :
    orbitVariance s n ℓ = ((orbitFinset ℓ).card : ℝ)⁻¹ := rfl
theorem orbitVariance_pos (s n : ℕ) (ℓ : TensorOrbit s n) : 0 < orbitVariance s n ℓ :=
  inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (orbitFinset_nonempty ℓ)))

/-- Orbit variance bounds `(s! : ℝ)⁻¹ ≤ orbitVariance s n ℓ ≤ 1`. -/
theorem orbitVariance_bounds (s n : ℕ) (ℓ : TensorOrbit s n) :
    (s ! : ℝ)⁻¹ ≤ orbitVariance s n ℓ ∧ orbitVariance s n ℓ ≤ 1 := by
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin s → Fin n, mkOrbit idx = ℓ := Quotient.exists_rep ℓ; subst hidx
  have h1 : 1 ≤ (orbitFinset (mkOrbit idx)).card := Finset.card_pos.mpr (orbitFinset_nonempty _)
  have hs : (orbitFinset (mkOrbit idx)).card ≤ s ! :=
    (Nat.le_mul_of_pos_right _ (card_permStab_pos idx)).trans_eq
      (card_orbitFinset_mul_card_permStab idx)
  rw [orbitVariance_def]
  exact ⟨(inv_le_inv₀ (Nat.cast_pos.mpr (Nat.factorial_pos s)) (by exact_mod_cast h1)).mpr
    (by exact_mod_cast hs), inv_le_one_of_one_le₀ (by exact_mod_cast h1)⟩

/-- For tuples with all coordinates distinct, the orbit variance equals `(s! : ℝ)⁻¹`. -/
theorem orbitVariance_injective {s n : ℕ} {idx : Fin s → Fin n} (hinj : Function.Injective idx) :
    orbitVariance s n (mkOrbit idx) = (s ! : ℝ)⁻¹ := by
  have hstab : permStab idx = {1} := by
    ext π; rw [mem_permStab_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ Equiv.ext fun k ↦ hinj (congrFun h k), fun h ↦ by rw [h]; rfl⟩
  have hcard := card_orbitFinset_mul_card_permStab idx
  rw [hstab, Finset.card_singleton, mul_one] at hcard; rw [orbitVariance_def, hcard]

/-- For diagonal tuples (`fun _ ↦ i₀`), the orbit variance equals `1`. -/
theorem orbitVariance_const {s n : ℕ} (i₀ : Fin n) :
    orbitVariance s n (mkOrbit (fun _ : Fin s ↦ i₀)) = 1 := by
  have horb : orbitFinset (mkOrbit (fun _ : Fin s ↦ i₀)) = {fun _ : Fin s ↦ i₀} := by
    ext idx; rw [mem_orbitFinset_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    obtain ⟨π, hπ⟩ := permRel_mkOrbit_iff.mp h
    exact funext fun k ↦ by simpa using congrFun hπ (π⁻¹ k)
  rw [orbitVariance_def, horb, Finset.card_singleton, Nat.cast_one, inv_one]

/-- The number of permutation orbits satisfies `L ≤ n ^ s`. -/
theorem card_tensorOrbit_le (s n : ℕ) : Fintype.card (TensorOrbit s n) ≤ n ^ s := by
  have h : Function.Surjective (mkOrbit (s := s) (n := n)) := Quotient.mk_surjective
  exact (Fintype.card_le_of_surjective (mkOrbit (s := s) (n := n)) h).trans_eq (by simp)
theorem card_tensorOrbit_pos {s n : ℕ} (hn : 0 < n) : 0 < Fintype.card (TensorOrbit s n) :=
  Fintype.card_pos_iff.mpr ⟨mkOrbit (fun _ ↦ ⟨0, hn⟩)⟩

/-! ### Asymmetric and symmetric Gaussian noise tensors and orbit independence -/

/-- Asymmetric i.i.d. standard Gaussian noise tensor $G \sim \mathcal{N}(0, 1)^{\otimes n^s}$. -/
def asymmGaussianTensorMeasure (s n : ℕ) : Measure ((Fin s → Fin n) → ℝ) :=
  Measure.pi fun _ ↦ gaussianSourceMeasure 1 0
theorem asymmGaussianTensorMeasure_def (s n : ℕ) :
    asymmGaussianTensorMeasure s n = Measure.pi fun _ ↦ gaussianSourceMeasure 1 0 := rfl
instance instIsProbabilityMeasureAsymmGaussianTensorMeasure (s n : ℕ) :
    IsProbabilityMeasure (asymmGaussianTensorMeasure s n) := by
  rw [asymmGaussianTensorMeasure_def]; infer_instance
private lemma gaussianSourceMeasure_sqrt_eq {v : ℝ} (hv : 0 < v) (θ : ℝ) :
    gaussianSourceMeasure (Real.sqrt v) θ = ProbabilityTheory.gaussianReal θ (Real.toNNReal v) := by
  have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hne : Real.toNNReal v ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [gaussianSourceMeasure_eq_withDensity hσ θ,
    ProbabilityTheory.gaussianReal_of_var_ne_zero θ hne, ProbabilityTheory.gaussianPDF_def]
  congr 1; ext x
  rw [gaussianSourceDensity_eq hσ θ x, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal v hv.le, Real.sq_sqrt hv.le]
  simp only [neg_div]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) v]

theorem asymmGaussianTensorMeasure_eq_map_stdGaussian (s n : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s → Fin n))).map WithLp.ofLp =
      asymmGaussianTensorMeasure s n := by
  have hg1 : gaussianSourceMeasure 1 0 = ProbabilityTheory.gaussianReal 0 1 := by
    simpa using gaussianSourceMeasure_sqrt_eq one_pos 0
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin s → Fin n),
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  simp [asymmGaussianTensorMeasure_def, hg1, Function.comp_def]

/-- Symmetric Gaussian noise tensor $\zeta = \frac{1}{s!} \sum_{\pi \in \mathfrak{S}_s} G^\pi$. -/
def symmGaussianTensorMeasure (s n : ℕ) : Measure ((Fin s → Fin n) → ℝ) :=
  (asymmGaussianTensorMeasure s n).map symmetrizeTensor
theorem symmGaussianTensorMeasure_def (s n : ℕ) :
    symmGaussianTensorMeasure s n = (asymmGaussianTensorMeasure s n).map symmetrizeTensor := rfl
instance instIsProbabilityMeasureSymmGaussianTensorMeasure (s n : ℕ) :
    IsProbabilityMeasure (symmGaussianTensorMeasure s n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_symmetrizeTensor s n).aemeasurable).mpr
    inferInstance

/-- Reconstruction mapping orbit values `z : TensorOrbit s n → ℝ` to a symmetric tensor. -/
def symmRecon {s n : ℕ} (z : TensorOrbit s n → ℝ) : (Fin s → Fin n) → ℝ := fun idx ↦ z (mkOrbit idx)
@[simp] theorem symmRecon_apply {s n : ℕ} (z : TensorOrbit s n → ℝ) (idx : Fin s → Fin n) :
    symmRecon z idx = z (mkOrbit idx) := rfl
theorem measurable_symmRecon (s n : ℕ) : Measurable (symmRecon (s := s) (n := n)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
theorem isSymmetricTensor_symmRecon {s n : ℕ} (z : TensorOrbit s n → ℝ) :
    isSymmetricTensor (symmRecon z) := fun π ↦ funext fun idx ↦ by
  simp only [permuteTensor_apply, symmRecon_apply, mkOrbit_comp_perm]
theorem symmRecon_symmetrizeTensor_out {s n : ℕ} (G : (Fin s → Fin n) → ℝ) :
    symmRecon (fun ℓ : TensorOrbit s n ↦ symmetrizeTensor G (outOrbit ℓ)) = symmetrizeTensor G :=
  funext fun idx ↦ symmetrizeTensor_eq_of_mkOrbit_eq G (mkOrbit_outOrbit (mkOrbit idx))

/-- Product Gaussian law across orbits `ℓ : TensorOrbit s n` with variances `orbitVariance`. -/
def symmGaussianOrbitMeasure (s n : ℕ) : Measure (TensorOrbit s n → ℝ) :=
  Measure.pi fun ℓ ↦ gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ)) 0
theorem symmGaussianOrbitMeasure_def (s n : ℕ) :
    symmGaussianOrbitMeasure s n =
      Measure.pi fun ℓ ↦ gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ)) 0 := rfl
instance instIsProbabilityMeasureSymmGaussianOrbitMeasure (s n : ℕ) :
    IsProbabilityMeasure (symmGaussianOrbitMeasure s n) := by
  rw [symmGaussianOrbitMeasure_def]; infer_instance

/-- Exact product-Gaussian law of the orbit-representative entries of `symmetrizeTensor G`. -/
theorem map_symmetrizeTensor_out_asymmGaussian (s n : ℕ) :
    (asymmGaussianTensorMeasure s n).map (fun G ℓ ↦ symmetrizeTensor G (outOrbit ℓ)) =
      symmGaussianOrbitMeasure s n := by
  let proj : ((Fin s → Fin n) → ℝ) → TensorOrbit s n → ℝ :=
    fun G ℓ ↦ symmetrizeTensor G (outOrbit ℓ)
  have hproj_cont : Continuous proj := continuous_pi fun ℓ ↦
    (continuous_apply (outOrbit ℓ)).comp (continuous_symmetrizeTensor s n)
  let phi : EuclideanSpace ℝ (Fin s → Fin n) → EuclideanSpace ℝ (TensorOrbit s n) :=
    fun g ↦ WithLp.toLp 2 (proj g.ofLp)
  have hphi_cont : Continuous phi :=
    (PiLp.continuous_toLp 2 _).comp (hproj_cont.comp (PiLp.continuous_ofLp 2 _))
  let μ₁ := (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin s → Fin n))).map phi
  let μ₂ := (symmGaussianOrbitMeasure s n).map (WithLp.toLp 2)
  have hμ_eq : μ₁ = μ₂ := Measure.ext_of_charFun (funext fun t ↦ by
    have hμ₁_cf : charFun μ₁ t =
        Complex.exp (-(∑ ℓ : TensorOrbit s n, orbitVariance s n ℓ * (t.ofLp ℓ) ^ 2) / 2) := by
      rw [charFun_apply, integral_map hphi_cont.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      let w : EuclideanSpace ℝ (Fin s → Fin n) :=
        WithLp.toLp 2 fun idx ↦ t.ofLp (mkOrbit idx) * orbitVariance s n (mkOrbit idx)
      have hinner : ∀ x : EuclideanSpace ℝ (Fin s → Fin n), ⟪phi x, t⟫ = ⟪x, w⟫ := fun x ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        rw [show ∑ idx : Fin s → Fin n, w.ofLp idx * x.ofLp idx =
          ∑ ℓ : TensorOrbit s n, ∑ idx ∈ orbitFinset ℓ, w.ofLp idx * x.ofLp idx from by
            conv_lhs => rw [← biUnion_orbitFinset s n]
            exact Finset.sum_biUnion (fun _ _ _ _ h ↦ orbitFinset_disjoint h)]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hsym : (phi x).ofLp ℓ = orbitVariance s n ℓ * ∑ idx ∈ orbitFinset ℓ, x.ofLp idx := by
          change symmetrizeTensor x.ofLp (outOrbit ℓ) = _
          rw [symmetrizeTensor_eq_orbit_avg, mkOrbit_outOrbit, orbitVariance_def]
        rw [hsym, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun idx hidx ↦ by dsimp [w]; rw [mem_orbitFinset_iff.mp hidx]
      simp_rw [hinner]
      have hcf := ProbabilityTheory.charFun_stdGaussian w; rw [charFun_apply] at hcf; rw [hcf]
      have hnorm : ‖w‖ ^ 2 = ∑ ℓ : TensorOrbit s n, orbitVariance s n ℓ * (t.ofLp ℓ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, show ∑ idx : Fin s → Fin n, ‖w.ofLp idx‖ ^ 2 =
            ∑ ℓ : TensorOrbit s n, ∑ idx ∈ orbitFinset ℓ,
              (t.ofLp (mkOrbit idx) * orbitVariance s n (mkOrbit idx)) ^ 2 from by
          conv_lhs => rw [← biUnion_orbitFinset s n]
          rw [Finset.sum_biUnion (fun _ _ _ _ h ↦ orbitFinset_disjoint h)]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun idx _ ↦ by
            simp [w, Real.norm_eq_abs, mul_pow, sq_abs]]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_congr rfl fun idx hidx ↦ by rw [mem_orbitFinset_iff.mp hidx],
          Finset.sum_const, nsmul_eq_mul, orbitVariance_def]
        field_simp [(Nat.cast_ne_zero (R := ℝ)).mpr
          (Finset.card_pos.mpr (orbitFinset_nonempty ℓ)).ne']
      rw [show (‖w‖ : ℂ) ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) from by push_cast; rfl, hnorm]
    have hμ₂_cf : charFun μ₂ t =
        Complex.exp (-(∑ ℓ : TensorOrbit s n, orbitVariance s n ℓ * (t.ofLp ℓ) ^ 2) / 2) := by
      dsimp [μ₂, symmGaussianOrbitMeasure]; rw [MeasureTheory.charFun_pi]
      have hfac : ∀ ℓ : TensorOrbit s n,
          charFun (gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ)) 0) (t.ofLp ℓ) =
            Complex.exp (-(orbitVariance s n ℓ * (t.ofLp ℓ) ^ 2) / 2) := fun ℓ ↦ by
        rw [gaussianSourceMeasure_sqrt_eq (orbitVariance_pos s n ℓ) 0,
          ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal _ (orbitVariance_pos s n ℓ).le]
        congr 1; push_cast; ring
      simp_rw [hfac, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
      congr 2; push_cast; rfl
    exact hμ₁_cf.trans hμ₂_cf.symm)
  have h1 : μ₁.map WithLp.ofLp = (asymmGaussianTensorMeasure s n).map proj := by
    dsimp [μ₁]; rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hphi_cont.measurable,
      ← asymmGaussianTensorMeasure_eq_map_stdGaussian,
      Measure.map_map hproj_cont.measurable (PiLp.continuous_ofLp 2 _).measurable]; rfl
  have h2 : μ₂.map WithLp.ofLp = symmGaussianOrbitMeasure s n := by
    dsimp [μ₂]; rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 _).measurable]; simp [Function.comp_def]
  exact h1.symm.trans ((congrArg (Measure.map WithLp.ofLp) hμ_eq).trans h2)

theorem symmGaussianTensorMeasure_eq_map_symmRecon (s n : ℕ) :
    symmGaussianTensorMeasure s n = (symmGaussianOrbitMeasure s n).map symmRecon := by
  have hm : Measurable fun G : (Fin s → Fin n) → ℝ ↦
      fun ℓ : TensorOrbit s n ↦ symmetrizeTensor G (outOrbit ℓ) :=
    measurable_pi_iff.mpr fun ℓ ↦ (measurable_pi_apply _).comp (measurable_symmetrizeTensor s n)
  rw [symmGaussianTensorMeasure_def, ← map_symmetrizeTensor_out_asymmGaussian s n,
    Measure.map_map (measurable_symmRecon s n) hm]
  congr 1; exact funext fun G ↦ (symmRecon_symmetrizeTensor_out G).symm

/-- Mutual independence of orbit-representative entries under `symmGaussianTensorMeasure s n`. -/
theorem iIndepFun_symmGaussian_orbitReps (s n : ℕ) :
    iIndepFun (fun (ℓ : TensorOrbit s n) (ζ : (Fin s → Fin n) → ℝ) ↦ ζ (outOrbit ℓ))
      (symmGaussianTensorMeasure s n) := by
  have hind := ProbabilityTheory.iIndepFun_pi
    (μ := fun ℓ ↦ gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ)) 0)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  rw [symmGaussianTensorMeasure_eq_map_symmRecon, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rw [Measure.map_apply (measurable_symmRecon s n) (MeasurableSet.iInter fun ℓ ↦
    MeasurableSet.iInter fun hℓ ↦ (measurable_pi_apply (outOrbit ℓ)) (hsets ℓ hℓ))]
  have hpre : symmRecon ⁻¹' (⋂ ℓ ∈ S, (fun ζ : (Fin s → Fin n) → ℝ ↦ ζ (outOrbit ℓ)) ⁻¹' sets ℓ) =
      ⋂ ℓ ∈ S, (fun z : TensorOrbit s n → ℝ ↦ z ℓ) ⁻¹' sets ℓ := by ext z; simp [symmRecon]
  have hsingle : ∀ ℓ ∈ S, ((symmGaussianOrbitMeasure s n).map symmRecon)
        ((fun ζ : (Fin s → Fin n) → ℝ ↦ ζ (outOrbit ℓ)) ⁻¹' sets ℓ) =
      (symmGaussianOrbitMeasure s n) ((fun z : TensorOrbit s n → ℝ ↦ z ℓ) ⁻¹' sets ℓ) :=
    fun ℓ hℓ ↦ by
      rw [Measure.map_apply (measurable_symmRecon s n) ((measurable_pi_apply _) (hsets ℓ hℓ))]
      congr 1; ext z; simp [symmRecon]
  rw [hpre, Finset.prod_congr rfl hsingle, symmGaussianOrbitMeasure_def]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) S hsets

/-- Symmetric Gaussian Tensor PCA law $T(\beta, v) = \beta (\sqrt{n} v)^{\otimes s} + \zeta$. -/
def tensorPCAGaussianMeasure (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) : Measure ((Fin s → Fin n) → ℝ) :=
  (symmGaussianTensorMeasure s n).map
    (fun ζ idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx)
theorem tensorPCAGaussianMeasure_def (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    tensorPCAGaussianMeasure s n β v = (symmGaussianTensorMeasure s n).map
      (fun ζ idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx) := rfl
instance instIsProbabilityMeasureTensorPCAGaussianMeasure (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    IsProbabilityMeasure (tensorPCAGaussianMeasure s n β v) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun ζ : (Fin s → Fin n) → ℝ ↦
    fun idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx).aemeasurable).mpr
    inferInstance

/-- Orbit product factorization of `tensorPCAGaussianMeasure s n β v`. -/
theorem tensorPCAGaussianMeasure_eq_map_symmRecon (s n : ℕ) (β : ℝ) (v : Fin n → ℝ) :
    tensorPCAGaussianMeasure s n β v =
      (Measure.pi fun ℓ : TensorOrbit s n ↦
        gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ))
          (β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ))).map symmRecon := by
  let θ : TensorOrbit s n → ℝ := fun ℓ ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * v i) (outOrbit ℓ)
  let addθ : (TensorOrbit s n → ℝ) → (TensorOrbit s n → ℝ) := fun z ℓ ↦ θ ℓ + z ℓ
  have haddθ : Measurable addθ :=
    measurable_pi_iff.mpr fun ℓ ↦ measurable_const.add (measurable_pi_apply ℓ)
  have hshift : (fun ζ (idx : Fin s → Fin n) ↦
        β * rank1Tensor (fun i ↦ Real.sqrt n * v i) idx + ζ idx) ∘ symmRecon =
      symmRecon ∘ addθ := by
    funext z idx; simp only [Function.comp_apply, symmRecon, addθ, θ]
    obtain ⟨π, hπ⟩ := permRel_mkOrbit_iff.mp (mkOrbit_outOrbit (mkOrbit idx))
    have hpr := congrFun (permuteTensor_rank1Tensor (s := s) π (fun i ↦ Real.sqrt n * v i))
      (outOrbit (mkOrbit idx))
    rw [permuteTensor_apply, hπ] at hpr; rw [hpr]
  have hpi : (symmGaussianOrbitMeasure s n).map addθ =
      Measure.pi fun ℓ ↦ gaussianSourceMeasure (Real.sqrt (orbitVariance s n ℓ)) (θ ℓ) := by
    symm; refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply haddθ (MeasurableSet.univ_pi hA),
      show addθ ⁻¹' (Set.univ.pi A) = Set.univ.pi fun ℓ ↦ (θ ℓ + ·) ⁻¹' (A ℓ) from by
        ext z; simp [addθ], symmGaussianOrbitMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Measure.map_apply (measurable_const_add (θ ℓ)) (hA ℓ),
      gaussianSourceMeasure_sqrt_eq (orbitVariance_pos s n ℓ) 0,
      gaussianSourceMeasure_sqrt_eq (orbitVariance_pos s n ℓ) (θ ℓ),
      ProbabilityTheory.gaussianReal_map_const_add, zero_add]
  rw [tensorPCAGaussianMeasure_def, symmGaussianTensorMeasure_eq_map_symmRecon,
    Measure.map_map (by fun_prop) (measurable_symmRecon s n), hshift,
    ← Measure.map_map (measurable_symmRecon s n) haddθ, hpi]

end Papers.arxiv_2510_07250
