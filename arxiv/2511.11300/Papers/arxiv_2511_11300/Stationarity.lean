module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abrar Ahmed Naqash, Fardeen Ahmad Sofi,
   Mohammad Haris Khan, Sundus Abdi, "Solving a Nonlinear Eigenvalue Equation in Quantum
   Information Theory: A Hybrid Approach to Entanglement Quantification", arXiv:2511.11300 (v1),
   https://arxiv.org/abs/2511.11300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.PartialTrace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2511_11300.Defs

/-!
# Coupled Nonlinear Eigenvalue Stationarity, Equal-Multiplier Identity, and Schmidt Benchmarks

This module formalizes the variational stationarity theory, partial-trace operator structure,
equal-multiplier identity, fixed-point characterization, and bipartite Schmidt benchmarks for the
geometric measure of entanglement (GME), under standard Lean axioms:

* Partial-trace representations of `reducedOpA`, `reducedOpB`, and `reducedOp`
  (`reducedOpA_eq_partialTraceRight`, `reducedOpB_eq_partialTraceLeft`,
  `reducedOp_eq_partialTraceRight`), plus real Fréchet derivatives (`HasFDerivAt` over `ℝ`) via
  `realInnerPairCLM` and nonlinear eigenvalue stationarity equivalences
  (`fderiv_bipartiteLagrangian_left_eq_zero_iff`, `fderiv_bipartiteLagrangian_right_eq_zero_iff`,
  `fderiv_multipartiteLagrangian_eq_zero_iff`).
* Equal-multiplier identity `lam i = sqProductOverlap ψ φ`
  (`blockStationary_multiplier_eq_sqProductOverlap`), compactness and attainment
  (`isCompact_setOf_isUnitFactorTuple`, `exists_isClosestProductState`), positive overlap
  (`maxProductOverlap_pos_of_ne_zero`), stationarity and fixed-point equations
  (`IsClosestProductState.isStationaryProductState`, `IsStationaryProductState.fixedPointMap_eq`,
  `IsClosestProductState.fixedPointMap_eq`), and faithfulness (`geometricEntanglement_eq_zero_iff`).
* Exact GME, unordered maximum Schmidt coefficient (`bipartiteMaxOverlap_schmidtState_eq_sup`,
  `bipartiteGeometricEntanglement_schmidtState_eq_sup`,
  `bipartiteMaxOverlap_qutritSchmidtState_max`), coupled stationarity for bipartite Schmidt
  decompositions (`schmidtState`), and the concrete two-qutrit Schmidt state
  (`qutritSchmidtState`, `qutritSchmidtState_benchmark`).
* Reduced density operator `ρ_A = Tr_B(|ψ⟩⟨ψ|)` (`reducedDensityA`, `reducedDensityA_isPositive`),
  linear eigenvalue reduction on bipartite Schmidt states (`inner_reducedDensityA_schmidtState`,
  `reducedDensityA_schmidtState_apply`, `re_inner_reducedDensityA_schmidtState_le`), and the
  two-qutrit reduced-density benchmark (`qutritSchmidtState_reducedDensityA_benchmark`).

## Source correspondence

* `arXiv:2511.11300v1` (`main.tex`), Abstract (lines 37--39),
  Section 2 (lines 87--187: `\label{eq:GME-definition}`, `\label{eq:overlap}`,
  `\label{eq:nonlinearA}`, `\label{eq:nonlinearB}`, `\label{eq:multipartite}`, Eqs. (3)--(14),
  and linear eigenvalue reduction on Schmidt states, lines 141--142),
  and Section 3.4 (lines 428--443, Eq. (23), unordered maximum Schmidt coefficient, and
  `\label{fig:bipartite_convergence}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_11300

open QuantumInformation InnerProductSpace
open scoped InnerProductSpace TensorProduct PiTensorProduct

/-! ### Partial-trace representations of reduced operators -/

section PartialTraceOperators

section ContractHelpers

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

private def contractRightLinear (φB : HB) : (HA ⊗[ℂ] HB) →ₗ[ℂ] HA :=
  TensorProduct.lift
    { toFun := fun u ↦ (LinearMap.toSpanSingleton ℂ HA u).comp (innerₛₗ ℂ φB)
      map_add' := fun u₁ u₂ ↦ by ext w; simp
      map_smul' := fun c u ↦ by
        ext w
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          RingHom.id_apply, LinearMap.smul_apply]
        rw [smul_comm] }

private theorem inner_contractRightLinear (φB : HB) (ψ : HA ⊗[ℂ] HB) (x : HA) :
    ⟪x, contractRightLinear φB ψ⟫_ℂ = ⟪x ⊗ₜ[ℂ] φB, ψ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [contractRightLinear, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, innerₛₗ_apply_apply,
      LinearMap.toSpanSingleton_apply, inner_smul_right, TensorProduct.inner_tmul, mul_comm]
  | add a b iha ihb =>
    rw [map_add, inner_add_right, inner_add_right, iha, ihb]

private def contractLeftLinear (φA : HA) : (HA ⊗[ℂ] HB) →ₗ[ℂ] HB :=
  (contractRightLinear φA).comp (TensorProduct.comm ℂ HA HB).toLinearMap

private theorem inner_contractLeftLinear (φA : HA) (ψ : HA ⊗[ℂ] HB) (y : HB) :
    ⟪y, contractLeftLinear φA ψ⟫_ℂ = ⟪φA ⊗ₜ[ℂ] y, ψ⟫_ℂ := by
  rw [contractLeftLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, inner_contractRightLinear]
  induction ψ using TensorProduct.inductionOn with
  | tmul u v => simp only [TensorProduct.comm_tmul, TensorProduct.inner_tmul, mul_comm]
  | add a b iha ihb => rw [map_add, inner_add_right, inner_add_right, iha, ihb]

end ContractHelpers

/-- Right partial trace `Tr_B : End_ℂ(HA ⊗[ℂ] HB) → End_ℂ(HA)` over a finite-dimensional
complex Hilbert space `HB`. Basis-independence over every orthonormal basis of `HB` is proved in
`inner_partialTraceRight_eq_sum`. -/
def partialTraceRight (HA HB : Type*) [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HB]
    (f : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) : HA →ₗ[ℂ] HA :=
  let b := stdOrthonormalBasis ℂ HB
  ∑ j, (contractRightLinear (b j)).comp (f.comp ((TensorProduct.mk ℂ HA HB).flip (b j)))

/-- Left partial trace `Tr_A : End_ℂ(HA ⊗[ℂ] HB) → End_ℂ(HB)` over a finite-dimensional
complex Hilbert space `HA`. -/
def partialTraceLeft (HA HB : Type*) [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HA]
    (f : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) : HB →ₗ[ℂ] HB :=
  let a := stdOrthonormalBasis ℂ HA
  ∑ i, (contractLeftLinear (a i)).comp (f.comp (TensorProduct.mk ℂ HA HB (a i)))

section PartialTraceLemmas

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

private theorem inner_partialTraceRight_std [FiniteDimensional ℂ HB]
    (f : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) (x y : HA) :
    ⟪x, partialTraceRight HA HB f y⟫_ℂ =
      ∑ j, ⟪x ⊗ₜ[ℂ] stdOrthonormalBasis ℂ HB j, f (y ⊗ₜ[ℂ] stdOrthonormalBasis ℂ HB j)⟫_ℂ := by
  simp only [partialTraceRight, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, inner_sum, inner_contractRightLinear]

private theorem inner_partialTraceLeft_std [FiniteDimensional ℂ HA]
    (f : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) (x y : HB) :
    ⟪x, partialTraceLeft HA HB f y⟫_ℂ =
      ∑ i, ⟪stdOrthonormalBasis ℂ HA i ⊗ₜ[ℂ] x, f (stdOrthonormalBasis ℂ HA i ⊗ₜ[ℂ] y)⟫_ℂ := by
  simp only [partialTraceLeft, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, inner_sum, inner_contractLeftLinear]

/-- Matrix element identity (and basis-independence) of `partialTraceRight` in any finite
orthonormal basis `e` of `HB`:
`⟪x, Tr_B(f) y⟫_ℂ = ∑ k, ⟪x ⊗ₜ e k, f (y ⊗ₜ e k)⟫_ℂ`. -/
theorem inner_partialTraceRight_eq_sum [FiniteDimensional ℂ HB] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ HB) (f : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) (x y : HA) :
    ⟪x, partialTraceRight HA HB f y⟫_ℂ = ∑ k : ι, ⟪x ⊗ₜ[ℂ] e k, f (y ⊗ₜ[ℂ] e k)⟫_ℂ := by
  classical
  rw [inner_partialTraceRight_std]
  set b := stdOrthonormalBasis ℂ HB
  have hexp : ∀ j, ⟪x ⊗ₜ[ℂ] b j, f (y ⊗ₜ[ℂ] b j)⟫_ℂ =
      ∑ k : ι, ∑ l : ι, (⟪e l, b j⟫_ℂ * ⟪b j, e k⟫_ℂ) * ⟪x ⊗ₜ[ℂ] e k, f (y ⊗ₜ[ℂ] e l)⟫_ℂ := by
    intro j
    have hbj : b j = ∑ k : ι, ⟪e k, b j⟫_ℂ • e k := (e.sum_repr' (b j)).symm
    have hx : x ⊗ₜ[ℂ] b j = ∑ k : ι, ⟪e k, b j⟫_ℂ • (x ⊗ₜ[ℂ] e k) := by
      conv_lhs => rw [hbj]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.tmul_smul]
    have hy : f (y ⊗ₜ[ℂ] b j) = ∑ l : ι, ⟪e l, b j⟫_ℂ • f (y ⊗ₜ[ℂ] e l) := by
      conv_lhs => rw [hbj]
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [TensorProduct.tmul_smul, map_smul]
    rw [hx, hy, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : ι,
      ∑ j, (⟪e l, b j⟫_ℂ * ⟪b j, e k⟫_ℂ) * ⟪x ⊗ₜ[ℂ] e k, f (y ⊗ₜ[ℂ] e l)⟫_ℂ =
        if l = k then ⟪x ⊗ₜ[ℂ] e k, f (y ⊗ₜ[ℂ] e k)⟫_ℂ else 0 := by
    intro l
    rw [← Finset.sum_mul, b.sum_inner_mul_inner (e l) (e k)]
    by_cases hlk : l = k
    · subst hlk
      rw [ite_eq_left rfl, inner_self_eq_one_of_norm_eq_one (e.orthonormal.norm_eq_one l), one_mul]
    · rw [ite_eq_right hlk, e.orthonormal.inner_eq_zero hlk, zero_mul]
  simp_rw [hinner]
  simp

private theorem inner_partialTraceRight_rankOne_comp_map_id_rankOne [FiniteDimensional ℂ HB]
    (ψ : HA ⊗[ℂ] HB) (φB : HB) (x y : HA) :
    ⟪x, partialTraceRight HA HB
      ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (rankOne ℂ φB φB).toLinearMap) y⟫_ℂ =
      ⟪x ⊗ₜ[ℂ] φB, ψ⟫_ℂ * ⟪ψ, y ⊗ₜ[ℂ] φB⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ HB
  rw [inner_partialTraceRight_eq_sum b]
  have hterm : ∀ j,
      ⟪x ⊗ₜ[ℂ] b j, ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (rankOne ℂ φB φB).toLinearMap) (y ⊗ₜ[ℂ] b j)⟫_ℂ =
      (⟪φB, b j⟫_ℂ * ⟪b j, bipartiteContractRight ψ x⟫_ℂ) * ⟪ψ, y ⊗ₜ[ℂ] φB⟫_ℂ := by
    intro j
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, rankOne_apply]
    rw [TensorProduct.tmul_smul, inner_smul_right, inner_smul_right,
      ← inner_bipartiteContractRight]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, b.sum_inner_mul_inner φB (bipartiteContractRight ψ x),
    inner_bipartiteContractRight]

private theorem inner_partialTraceLeft_rankOne_comp_map_rankOne_id [FiniteDimensional ℂ HA]
    (ψ : HA ⊗[ℂ] HB) (φA : HA) (x y : HB) :
    ⟪x, partialTraceLeft HA HB
      ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map (rankOne ℂ φA φA).toLinearMap LinearMap.id) y⟫_ℂ =
      ⟪φA ⊗ₜ[ℂ] x, ψ⟫_ℂ * ⟪ψ, φA ⊗ₜ[ℂ] y⟫_ℂ := by
  rw [inner_partialTraceLeft_std]
  set a := stdOrthonormalBasis ℂ HA
  have hterm : ∀ i,
      ⟪a i ⊗ₜ[ℂ] x, ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map (rankOne ℂ φA φA).toLinearMap LinearMap.id) (a i ⊗ₜ[ℂ] y)⟫_ℂ =
      (⟪φA, a i⟫_ℂ * ⟪a i, bipartiteContractLeft ψ x⟫_ℂ) * ⟪ψ, φA ⊗ₜ[ℂ] y⟫_ℂ := by
    intro i
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, rankOne_apply]
    rw [← TensorProduct.smul_tmul', inner_smul_right, inner_smul_right,
      ← inner_bipartiteContractLeft]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, a.sum_inner_mul_inner φA (bipartiteContractLeft ψ x),
    inner_bipartiteContractLeft]

end PartialTraceLemmas

end PartialTraceOperators

section PartialTraceRepresentations

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

/-- Partial-trace representation `M_A(φ_B) = Tr_B(|ψ⟩⟨ψ| (I_A ⊗ |φ_B⟩⟨φ_B|))`. -/
theorem reducedOpA_eq_partialTraceRight [FiniteDimensional ℂ HB] (ψ : HA ⊗[ℂ] HB) (φB : HB) :
    reducedOpA ψ φB = Papers.arxiv_2511_11300.partialTraceRight HA HB
      ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (rankOne ℂ φB φB).toLinearMap) := by
  ext y; apply ext_inner_left ℂ; intro x
  rw [inner_reducedOpA_apply, inner_partialTraceRight_rankOne_comp_map_id_rankOne]

/-- Symmetric partial-trace representation `M_B(φ_A) = Tr_A(|ψ⟩⟨ψ| (|φ_A⟩⟨φ_A| ⊗ I_B))`. -/
theorem reducedOpB_eq_partialTraceLeft [FiniteDimensional ℂ HA] (ψ : HA ⊗[ℂ] HB) (φA : HA) :
    reducedOpB ψ φA = Papers.arxiv_2511_11300.partialTraceLeft HA HB
      ((rankOne ℂ ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map (rankOne ℂ φA φA).toLinearMap LinearMap.id) := by
  ext y; apply ext_inner_left ℂ; intro x
  rw [inner_reducedOpB_apply, inner_partialTraceLeft_rankOne_comp_map_rankOne_id]

end PartialTraceRepresentations

section MultipartitePartialTrace

variable {ι : Type*}
variable {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]

/-- Complementary pure-tensor state `⨂_{j ≠ i} φ_j` in `⨂[ℂ] j : ({i}ᶜ : Set ι), H j`. -/
def complPureTensor (i : ι) (φ : ∀ j, H j) : ⨂[ℂ] j : ({i}ᶜ : Set ι), H j :=
  ⨂ₜ[ℂ] j : ({i}ᶜ : Set ι), φ j

theorem complPureTensor_def (i : ι) (φ : ∀ j, H j) :
    complPureTensor i φ = ⨂ₜ[ℂ] j : ({i}ᶜ : Set ι), φ j := by rfl

variable [Fintype ι] [DecidableEq ι] [∀ j, FiniteDimensional ℂ (H j)]

/-- Multipartite partial-trace representation
`M_i({φ_j}_{j ≠ i}) = Tr_{j ≠ i}(|ψ_i⟩⟨ψ_i| (I_{H_i} ⊗ |φ_{-i}⟩⟨φ_{-i}|))`. -/
theorem reducedOp_eq_partialTraceRight (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    have : FiniteDimensional ℂ (⨂[ℂ] j : ({i}ᶜ : Set ι), H j) :=
      (OrthonormalBasis.piTensorProduct
        (fun j : ({i}ᶜ : Set ι) ↦ stdOrthonormalBasis ℂ (H j))).toBasis.finiteDimensional_of_finite
    let ψ_i := (PiTensorProduct.singleSlotInsertIsometry ℂ H i).symm ψ
    reducedOp ψ i φ = Papers.arxiv_2511_11300.partialTraceRight (H i) (⨂[ℂ] j : ({i}ᶜ : Set ι), H j)
      ((rankOne ℂ ψ_i ψ_i).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (rankOne ℂ (complPureTensor i φ) (complPureTensor i φ)).toLinearMap) := by
  have : FiniteDimensional ℂ (⨂[ℂ] j : ({i}ᶜ : Set ι), H j) :=
    (OrthonormalBasis.piTensorProduct
      (fun j : ({i}ᶜ : Set ι) ↦ stdOrthonormalBasis ℂ (H j))).toBasis.finiteDimensional_of_finite
  ext y; apply ext_inner_left ℂ; intro x
  rw [inner_reducedOp_apply, inner_partialTraceRight_rankOne_comp_map_id_rankOne]
  have hx := (PiTensorProduct.singleSlotInsertIsometry ℂ H i).inner_map_map
    (x ⊗ₜ[ℂ] complPureTensor i φ) ((PiTensorProduct.singleSlotInsertIsometry ℂ H i).symm ψ)
  have hy := (PiTensorProduct.singleSlotInsertIsometry ℂ H i).inner_map_map
    ((PiTensorProduct.singleSlotInsertIsometry ℂ H i).symm ψ) (y ⊗ₜ[ℂ] complPureTensor i φ)
  rw [complPureTensor_def, PiTensorProduct.singleSlotInsertIsometry_tmul_tprod,
    Function.subtypeNeLift_restriction_eq_update, LinearIsometryEquiv.apply_symm_apply] at hx hy
  rw [complPureTensor_def, hx, hy]

end MultipartitePartialTrace

/-! ### Real Fréchet calculus and Lagrangian stationarity -/

section RealFrechetHelpers

/-- Continuous `ℝ`-linear functional `h ↦ 2 * (⟪w, h⟫_ℂ).re` representing the real Fréchet
differential paired with a complex residual vector `w`. -/
def realInnerPairCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (w : E) :
    E →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun h ↦ 2 * (⟪w, h⟫_ℂ).re
      map_add' := fun h₁ h₂ ↦ by rw [inner_add_right, Complex.add_re, mul_add]
      map_smul' := fun r h ↦ by
        have hr : r • h = (r : ℂ) • h := rfl
        rw [RingHom.id_apply, smul_eq_mul, hr, inner_smul_right, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring }
  cont := by
    let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    have heq : (fun h : E ↦ 2 * (⟪w, h⟫_ℂ).re) = ⇑((2 : ℝ) • innerSL ℝ w) := by
      ext h; simp [real_inner_eq_re_inner ℂ]
    rw [heq]; exact ((2 : ℝ) • innerSL ℝ w).continuous

@[simp]
theorem realInnerPairCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w h : E) : realInnerPairCLM w h = 2 * (⟪w, h⟫_ℂ).re := by rfl

/-- `realInnerPairCLM w = 0` as a continuous `ℝ`-linear functional if and only if `w = 0`. -/
theorem realInnerPairCLM_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (w : E) : realInnerPairCLM w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ext x; simp⟩
  have hw := ContinuousLinearMap.ext_iff.mp h0 w
  rw [realInnerPairCLM_apply] at hw
  change 2 * (⟪w, w⟫_ℂ).re = 0 at hw
  have hre : (⟪w, w⟫_ℂ).re = 0 := by linarith
  have hnsq : ‖w‖ ^ 2 = 0 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; exact hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)

private theorem hasFDerivAt_complex_lagrangian_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) (lam c : ℝ) (x₀ : E) :
    HasFDerivAt (fun x : E ↦ ‖⟪x, v⟫_ℂ‖ ^ 2 - lam * (‖x‖ ^ 2 - 1) - c)
      (realInnerPairCLM (⟪v, x₀⟫_ℂ • v - (lam : ℂ) • x₀)) x₀ := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hinner : HasFDerivAt (fun x : E ↦ ⟪x, v⟫_ℂ)
      ((fderivInnerCLM ℂ (x₀, v)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) x₀ :=
    HasFDerivAt.inner ℂ (hasFDerivAt_id x₀) (hasFDerivAt_const v x₀)
  have hpen : HasFDerivAt (fun x : E ↦ lam * (‖x‖ ^ 2 - 1)) (lam • (2 • innerSL ℝ x₀)) x₀ :=
    (((hasStrictFDerivAt_norm_sq x₀).hasFDerivAt).sub_const 1).const_mul lam
  convert (hinner.norm_sq.sub hpen).sub_const c using 1
  ext h; rw [realInnerPairCLM_apply]
  have hrhs : ((2 • (innerSL ℝ) ⟪x₀, v⟫_ℂ ∘SL fderivInnerCLM ℂ (x₀, v) ∘SL
      (ContinuousLinearMap.id ℝ E).prod 0 - lam • 2 • (innerSL ℝ) x₀) h) =
      2 * (⟪h, v⟫_ℂ * starRingEnd ℂ ⟪x₀, v⟫_ℂ).re - lam * (2 * (⟪x₀, h⟫_ℂ).re) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply, fderivInnerCLM_apply]
    have hz : (0 : E →L[ℝ] E) h = 0 := rfl
    have hreE : ⟪x₀, h⟫_ℝ = (⟪x₀, h⟫_ℂ).re := rfl
    rw [hz, inner_zero_right, zero_add, Complex.inner, hreE, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hterm : ⟪h, v⟫_ℂ * starRingEnd ℂ ⟪x₀, v⟫_ℂ = starRingEnd ℂ ⟪⟪v, x₀⟫_ℂ • v, h⟫_ℂ := by
    rw [inner_smul_left (𝕜 := ℂ), (inner_conj_symm (𝕜 := ℂ) h v).symm,
      inner_conj_symm (𝕜 := ℂ) v x₀, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_comm]
  have hre2 : (⟪⟪v, x₀⟫_ℂ • v - (lam : ℂ) • x₀, h⟫_ℂ).re =
      (⟪⟪v, x₀⟫_ℂ • v, h⟫_ℂ).re - lam * (⟪x₀, h⟫_ℂ).re := by
    rw [inner_sub_left (𝕜 := ℂ), Complex.sub_re]; congr 1
    rw [inner_smul_left (𝕜 := ℂ), Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hrhs, hterm, Complex.conj_re, hre2]; ring

end RealFrechetHelpers

section BipartiteStationarity

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

/-- Real Fréchet derivative of `x ↦ bipartiteLagrangian ψ lamA lamB x φB` at `φA`. -/
theorem hasFDerivAt_bipartiteLagrangian_left (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA)
    (φB : HB) :
    HasFDerivAt (fun x : HA ↦ bipartiteLagrangian ψ lamA lamB x φB)
      (realInnerPairCLM (reducedOpA ψ φB φA - (lamA : ℂ) • φA)) φA := by
  have hfun : (fun x : HA ↦ bipartiteLagrangian ψ lamA lamB x φB) =
      fun x : HA ↦ ‖⟪x, bipartiteContractLeft ψ φB⟫_ℂ‖ ^ 2 -
        lamA * (‖x‖ ^ 2 - 1) - lamB * (‖φB‖ ^ 2 - 1) := by
    ext x; rw [bipartiteLagrangian_apply, inner_bipartiteContractLeft]
  rw [hfun, reducedOpA_apply]
  exact hasFDerivAt_complex_lagrangian_model (bipartiteContractLeft ψ φB) lamA
    (lamB * (‖φB‖ ^ 2 - 1)) φA

/-- Bipartite left block Fréchet stationarity iff `M_A(φ_B) φ_A = λ_A φ_A`. -/
theorem fderiv_bipartiteLagrangian_left_eq_zero_iff (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA)
    (φB : HB) :
    fderiv ℝ (fun x : HA ↦ bipartiteLagrangian ψ lamA lamB x φB) φA = 0 ↔
      reducedOpA ψ φB φA = (lamA : ℂ) • φA := by
  rw [(hasFDerivAt_bipartiteLagrangian_left ψ lamA lamB φA φB).fderiv,
    realInnerPairCLM_eq_zero_iff, sub_eq_zero]

/-- Real Fréchet derivative of `y ↦ bipartiteLagrangian ψ lamA lamB φA y` at `φB`. -/
theorem hasFDerivAt_bipartiteLagrangian_right (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA)
    (φB : HB) :
    HasFDerivAt (fun y : HB ↦ bipartiteLagrangian ψ lamA lamB φA y)
      (realInnerPairCLM (reducedOpB ψ φA φB - (lamB : ℂ) • φB)) φB := by
  have hfun : (fun y : HB ↦ bipartiteLagrangian ψ lamA lamB φA y) =
      fun y : HB ↦ ‖⟪y, bipartiteContractRight ψ φA⟫_ℂ‖ ^ 2 -
        lamB * (‖y‖ ^ 2 - 1) - lamA * (‖φA‖ ^ 2 - 1) := by
    ext y; rw [bipartiteLagrangian_apply, inner_bipartiteContractRight]; ring
  rw [hfun, reducedOpB_apply]
  exact hasFDerivAt_complex_lagrangian_model (bipartiteContractRight ψ φA) lamB
    (lamA * (‖φA‖ ^ 2 - 1)) φB

/-- Bipartite right block Fréchet stationarity iff `M_B(φ_A) φ_B = λ_B φ_B`. -/
theorem fderiv_bipartiteLagrangian_right_eq_zero_iff (ψ : HA ⊗[ℂ] HB) (lamA lamB : ℝ) (φA : HA)
    (φB : HB) :
    fderiv ℝ (fun y : HB ↦ bipartiteLagrangian ψ lamA lamB φA y) φB = 0 ↔
      reducedOpB ψ φA φB = (lamB : ℂ) • φB := by
  rw [(hasFDerivAt_bipartiteLagrangian_right ψ lamA lamB φA φB).fderiv,
    realInnerPairCLM_eq_zero_iff, sub_eq_zero]

end BipartiteStationarity

section MultipartiteStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]

/-- Real Fréchet derivative of `ξ ↦ multipartiteLagrangian ψ lam (Function.update φ i ξ)` at
`φ i`. -/
theorem hasFDerivAt_multipartiteLagrangian (ψ : ⨂[ℂ] j, H j) (lam : ι → ℝ) (φ : ∀ j, H j)
    (i : ι) :
    HasFDerivAt (fun ξ : H i ↦ multipartiteLagrangian ψ lam (Function.update φ i ξ))
      (realInnerPairCLM (reducedOp ψ i φ (φ i) - (lam i : ℂ) • φ i)) (φ i) := by
  let rest := ∑ j ∈ Finset.univ.erase i, lam j * (‖φ j‖ ^ 2 - 1)
  have hfun : (fun ξ : H i ↦ multipartiteLagrangian ψ lam (Function.update φ i ξ)) =
      fun ξ : H i ↦ ‖⟪ξ, partialContraction ψ i φ⟫_ℂ‖ ^ 2 -
        lam i * (‖ξ‖ ^ 2 - 1) - rest := by
    ext ξ
    rw [multipartiteLagrangian_apply, sqProductOverlap_def, ← inner_partialContraction,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hsum : (∑ j ∈ Finset.univ.erase i, lam j * (‖Function.update φ i ξ j‖ ^ 2 - 1)) = rest :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]; ring
  rw [hfun, reducedOp_apply]
  exact hasFDerivAt_complex_lagrangian_model (partialContraction ψ i φ) (lam i) rest (φ i)

/-- Multipartite block Fréchet stationarity iff `M_i({φ_j}_{j ≠ i}) φ_i = λ_i φ_i`. -/
theorem fderiv_multipartiteLagrangian_eq_zero_iff (ψ : ⨂[ℂ] j, H j) (lam : ι → ℝ) (φ : ∀ j, H j)
    (i : ι) :
    fderiv ℝ (fun ξ : H i ↦ multipartiteLagrangian ψ lam (Function.update φ i ξ)) (φ i) = 0 ↔
      reducedOp ψ i φ (φ i) = (lam i : ℂ) • φ i := by
  rw [(hasFDerivAt_multipartiteLagrangian ψ lam φ i).fderiv,
    realInnerPairCLM_eq_zero_iff, sub_eq_zero]

end MultipartiteStationarity

/-! ### Equal-multiplier identity, existence, and fixed-point equations -/

section EqualMultiplierAndFixedPoint

variable {ι : Type*}
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Compactness of `{φ : ∀ i, H i | IsUnitFactorTuple φ}` when every `H i` is
finite-dimensional. -/
theorem isCompact_setOf_isUnitFactorTuple [∀ i, FiniteDimensional ℂ (H i)] :
    IsCompact {φ : ∀ i, H i | IsUnitFactorTuple φ} := by
  have hpi : {φ : ∀ i, H i | IsUnitFactorTuple φ} =
      Set.pi Set.univ (fun i ↦ Metric.sphere (0 : H i) 1) := by ext φ; simp [isUnitFactorTuple_iff]
  rw [hpi]; refine isCompact_univ_pi fun i ↦ ?_
  have : FiniteDimensional ℝ (H i) := FiniteDimensional.complexToReal (H i)
  exact isCompact_sphere (0 : H i) 1

variable [Fintype ι]

/-- Equal-multiplier stationarity identity: if `φ` is a unit-norm factor tuple satisfying
`IsBlockStationary ψ φ lam`, then `lam i = sqProductOverlap ψ φ` for every `i`. -/
theorem blockStationary_multiplier_eq_sqProductOverlap [DecidableEq ι] {ψ : ⨂[ℂ] j, H j}
    {φ : ∀ j, H j} {lam : ι → ℝ} (hφ : IsUnitFactorTuple φ) (hstat : IsBlockStationary ψ φ lam)
    (i : ι) : lam i = sqProductOverlap ψ φ := by
  have hnorm : ‖φ i‖ = 1 := (isUnitFactorTuple_iff φ).mp hφ i
  have h1 := inner_self_reducedOp ψ i φ
  rw [(isBlockStationary_iff ψ φ lam).mp hstat i, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hnorm, mul_one] at h1
  exact Complex.ofReal_injective h1

/-- Corollary of the equal-multiplier identity: all block multipliers coincide (`lam i = lam j`). -/
theorem blockStationary_multiplier_eq [DecidableEq ι] {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j}
    {lam : ι → ℝ} (hφ : IsUnitFactorTuple φ) (hstat : IsBlockStationary ψ φ lam) (i j : ι) :
    lam i = lam j := by
  rw [blockStationary_multiplier_eq_sqProductOverlap hφ hstat i,
    blockStationary_multiplier_eq_sqProductOverlap hφ hstat j]

/-- Any unit-norm block-stationary factor tuple satisfies `IsStationaryProductState ψ φ`. -/
theorem IsBlockStationary.isStationaryProductState [DecidableEq ι] {ψ : ⨂[ℂ] j, H j}
    {φ : ∀ j, H j} {lam : ι → ℝ} (hφ : IsUnitFactorTuple φ) (hstat : IsBlockStationary ψ φ lam) :
    IsStationaryProductState ψ φ := by
  rw [isStationaryProductState_iff]
  refine ⟨hφ, fun i ↦ ?_⟩
  rw [(isBlockStationary_iff ψ φ lam).mp hstat i,
    blockStationary_multiplier_eq_sqProductOverlap hφ hstat i]

private theorem continuous_inner_tprod_left (ψ : ⨂[ℂ] i, H i) :
    Continuous (fun φ : ∀ i, H i ↦ ⟪ψ, ⨂ₜ[ℂ] i, φ i⟫_ℂ) := by
  induction ψ using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have heq : (fun φ : ∀ i, H i ↦ ⟪c • ⨂ₜ[ℂ] i, x i, ⨂ₜ[ℂ] i, φ i⟫_ℂ) =
        fun φ : ∀ i, H i ↦ starRingEnd ℂ c * ∏ i : ι, ⟪x i, φ i⟫_ℂ := by
      ext φ
      rw [inner_smul_left, PiTensorProduct.inner_tprod]
    rw [heq]
    have hprod : ∀ s : Finset ι, Continuous (fun φ : ∀ i, H i ↦ ∏ i ∈ s, ⟪x i, φ i⟫_ℂ) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (continuous_const.inner (continuous_apply a)).mul ih
    exact continuous_const.mul (hprod Finset.univ)
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    have heq : (fun φ : ∀ i, H i ↦ ⟪ψ₁ + ψ₂, ⨂ₜ[ℂ] i, φ i⟫_ℂ) =
        (fun p : ℂ × ℂ ↦ p.1 + p.2) ∘
          fun φ : ∀ i, H i ↦ (⟪ψ₁, ⨂ₜ[ℂ] i, φ i⟫_ℂ, ⟪ψ₂, ⨂ₜ[ℂ] i, φ i⟫_ℂ) := by
      ext φ
      simp only [Function.comp_apply, inner_add_left]
    rw [heq]
    exact continuous_add.comp (ih₁.prodMk ih₂)

/-- Continuity of `φ ↦ productOverlap ψ φ` on the product space `∀ i, H i`. -/
theorem continuous_productOverlap (ψ : ⨂[ℂ] i, H i) : Continuous (productOverlap ψ) := by
  have heq : productOverlap ψ = fun φ : ∀ i, H i ↦ ‖⟪ψ, ⨂ₜ[ℂ] i, φ i⟫_ℂ‖ := by
    ext φ; rw [productOverlap_apply, ← inner_conj_symm ψ (⨂ₜ[ℂ] i, φ i), RCLike.norm_conj]
  rw [heq]; exact continuous_norm.comp (continuous_inner_tprod_left ψ)

/-- Attainment of `IsClosestProductState ψ φ` on finite-dimensional nontrivial subsystem spaces. -/
theorem exists_isClosestProductState [∀ i, FiniteDimensional ℂ (H i)] [∀ i, Nontrivial (H i)]
    (ψ : ⨂[ℂ] i, H i) : ∃ φ : ∀ i, H i, IsClosestProductState ψ φ := by
  obtain ⟨φ, hφ, hmax⟩ := isCompact_setOf_isUnitFactorTuple.exists_isMaxOn exists_isUnitFactorTuple
    (continuous_productOverlap ψ).continuousOn
  exact ⟨φ, (isClosestProductState_iff ψ φ).mpr
    ⟨hφ, (maxProductOverlap_eq_of_isUnitFactorTuple hφ rfl fun φ' hφ' ↦ hmax hφ').symm⟩⟩

/-- Any nonzero state `ψ ≠ 0` has strictly positive overlap with some unit-norm factor tuple. -/
theorem exists_isUnitFactorTuple_productOverlap_pos {ψ : ⨂[ℂ] i, H i} (hψ : ψ ≠ 0) :
    ∃ φ : ∀ i, H i, IsUnitFactorTuple φ ∧ 0 < productOverlap ψ φ := by
  by_contra hall
  have hall' : ∀ φ : ∀ i, H i, IsUnitFactorTuple φ → productOverlap ψ φ ≤ 0 := fun φ hφ ↦ by
    by_contra hgt; exact hall ⟨φ, hφ, lt_of_not_ge hgt⟩
  apply hψ; apply PiTensorProduct.ext_inner_tprod; intro x; rw [inner_zero_left]
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hzero
    classical
    have hupd : x = Function.update x i 0 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [hupd, MultilinearMap.map_update_zero, inner_zero_right]
  · have hnonzero : ∀ i, x i ≠ 0 := fun i hi ↦ hzero ⟨i, hi⟩
    let φ : ∀ i, H i := fun i ↦ ‖x i‖⁻¹ • x i
    have hφ : IsUnitFactorTuple φ := (isUnitFactorTuple_iff φ).mpr fun i ↦
      (isNormalizedState_smul_inv_norm (hnonzero i)).norm_eq_one
    have hxφ : x = fun i ↦ (‖x i‖ : ℂ) • φ i := by
      ext i
      have hsmul : (‖x i‖ : ℂ) • φ i = (‖x i‖ * ‖x i‖⁻¹) • x i := by
        change (‖x i‖ : ℝ) • (‖x i‖⁻¹ • x i) = (‖x i‖ * ‖x i‖⁻¹) • x i; rw [smul_smul]
      rw [hsmul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hnonzero i)), one_smul]
    have h0ov : productOverlap ψ φ = 0 := le_antisymm (hall' φ hφ) (productOverlap_nonneg ψ φ)
    rw [productOverlap_apply, norm_eq_zero, inner_eq_zero_symm] at h0ov
    rw [hxφ, MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ), inner_smul_right, h0ov,
      mul_zero]

/-- Strict positivity `0 < maxProductOverlap ψ` for every nonzero multipartite state `ψ ≠ 0`. -/
theorem maxProductOverlap_pos_of_ne_zero {ψ : ⨂[ℂ] i, H i} (hψ : ψ ≠ 0) :
    0 < maxProductOverlap ψ := by
  obtain ⟨φ, hφ, hpos⟩ := exists_isUnitFactorTuple_productOverlap_pos hψ
  exact hpos.trans_le (productOverlap_le_maxProductOverlap ψ hφ)

/-- For a closest product state `φ`, `productOverlap ψ φ = ‖partialContraction ψ i φ‖`. -/
theorem IsClosestProductState.productOverlap_eq_norm_partialContraction [DecidableEq ι]
    {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j} (h : IsClosestProductState ψ φ) (i : ι) :
    productOverlap ψ φ = ‖partialContraction ψ i φ‖ := by
  obtain ⟨hφ, hatt⟩ := (isClosestProductState_iff ψ φ).mp h
  have hnormφ : ‖φ i‖ = 1 := (isUnitFactorTuple_iff φ).mp hφ i
  let v := partialContraction ψ i φ
  apply le_antisymm
  · rw [productOverlap_apply, ← inner_self_partialContraction ψ i φ]
    exact (norm_inner_le_norm (φ i) v).trans_eq (by rw [hnormφ, one_mul])
  · by_cases hv : v = 0
    · change ‖v‖ ≤ _; rw [hv, norm_zero]; exact productOverlap_nonneg ψ φ
    · let ξ : H i := ‖v‖⁻¹ • v
      have hupd : IsUnitFactorTuple (Function.update φ i ξ) :=
        hφ.update i (isNormalizedState_smul_inv_norm hv)
      have hov : productOverlap ψ (Function.update φ i ξ) = ‖v‖ := by
        rw [productOverlap_apply, ← inner_partialContraction ψ i φ ξ]
        have hsmul : ξ = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
          change ‖v‖⁻¹ • v = ((‖v‖⁻¹ : ℝ) : ℂ) • v; rw [Complex.coe_smul]
        have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        rw [hsmul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          RCLike.norm_ofReal, abs_of_nonneg hpos.le, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
      exact hov.symm.trans_le ((productOverlap_le_maxProductOverlap ψ hupd).trans_eq hatt.symm)

/-- Collinearity of `partialContraction ψ i φ` with `φ i` at any closest product state `φ`. -/
theorem IsClosestProductState.partialContraction_eq_inner_smul [DecidableEq ι]
    {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j} (h : IsClosestProductState ψ φ) (i : ι) :
    partialContraction ψ i φ = ⟪φ i, partialContraction ψ i φ⟫_ℂ • φ i := by
  obtain ⟨hφ, _⟩ := (isClosestProductState_iff ψ φ).mp h
  let v := partialContraction ψ i φ
  let c := ⟪φ i, v⟫_ℂ
  have hnormφ : ‖φ i‖ = 1 := (isUnitFactorTuple_iff φ).mp hφ i
  have hvnorm : ‖c‖ = ‖v‖ := by
    rw [← h.productOverlap_eq_norm_partialContraction i, productOverlap_apply,
      ← inner_self_partialContraction ψ i φ]
  suffices hdiff : ‖v - c • φ i‖ ^ 2 = 0 from
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have horth : ⟪v - c • φ i, c • φ i⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hnormφ, mul_one, (inner_conj_symm v (φ i)).symm, mul_comm,
      sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖v - c • φ i‖ ^ 2 + ‖c • φ i‖ ^ 2 := by
    conv_lhs => rw [(sub_add_cancel v (c • φ i)).symm]
    rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
  rw [norm_smul, hnormφ, mul_one, hvnorm] at hpyth; linarith

/-- Every closest product state `φ` is a stationary product state (`IsStationaryProductState ψ φ`).
-/
theorem IsClosestProductState.isStationaryProductState [DecidableEq ι]
    {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j} (h : IsClosestProductState ψ φ) :
    IsStationaryProductState ψ φ := by
  obtain ⟨hφ, _⟩ := (isClosestProductState_iff ψ φ).mp h
  rw [isStationaryProductState_iff]; refine ⟨hφ, fun i ↦ ?_⟩
  rw [reducedOp_apply, ← inner_conj_symm (partialContraction ψ i φ) (φ i),
    inner_self_partialContraction, h.partialContraction_eq_inner_smul i,
    inner_self_partialContraction, smul_smul]
  congr 1; rw [RCLike.conj_mul, sqProductOverlap_def]; norm_cast

/-- At a stationary product state `φ` with `0 < sqProductOverlap ψ φ`,
`reducedOp ψ i φ (φ i) ≠ 0`. -/
theorem IsStationaryProductState.reducedOp_ne_zero [DecidableEq ι] {ψ : ⨂[ℂ] j, H j}
    {φ : ∀ j, H j} (hstat : IsStationaryProductState ψ φ) (hpos : 0 < sqProductOverlap ψ φ)
    (i : ι) : reducedOp ψ i φ (φ i) ≠ 0 := by
  obtain ⟨hφ, heig⟩ := (isStationaryProductState_iff ψ φ).mp hstat
  have hnormφ : IsNormalizedState (φ i) :=
    (isNormalizedState_iff (φ i)).mpr ((isUnitFactorTuple_iff φ).mp hφ i)
  rw [heig i]; exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hnormφ.ne_zero

/-- Fixed-point equation `fixedPointMap ψ φ = φ` for any stationary product state `φ` with positive
squared overlap. -/
theorem IsStationaryProductState.fixedPointMap_eq [DecidableEq ι] {ψ : ⨂[ℂ] j, H j}
    {φ : ∀ j, H j} (hstat : IsStationaryProductState ψ φ) (hpos : 0 < sqProductOverlap ψ φ) :
    fixedPointMap ψ φ = φ := by
  obtain ⟨hφ, heig⟩ := (isStationaryProductState_iff ψ φ).mp hstat
  ext i
  have hnormφ : ‖φ i‖ = 1 := (isUnitFactorTuple_iff φ).mp hφ i
  rw [fixedPointMap_apply_of_ne_zero (hstat.reducedOp_ne_zero hpos i), heig i, norm_smul, hnormφ,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]

/-- Every closest product state `φ` of `ψ ≠ 0` satisfies `reducedOp ψ i φ (φ i) ≠ 0` and
`fixedPointMap ψ φ = φ`. -/
theorem IsClosestProductState.fixedPointMap_eq [DecidableEq ι] {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j}
    (h : IsClosestProductState ψ φ) (hψ : ψ ≠ 0) :
    (∀ i, reducedOp ψ i φ (φ i) ≠ 0) ∧ fixedPointMap ψ φ = φ := by
  have hpos_sq : 0 < sqProductOverlap ψ φ := by
    rw [sqProductOverlap_eq_sq_productOverlap, ((isClosestProductState_iff ψ φ).mp h).2]
    exact sq_pos_of_pos (maxProductOverlap_pos_of_ne_zero hψ)
  exact ⟨h.isStationaryProductState.reducedOp_ne_zero hpos_sq,
    h.isStationaryProductState.fixedPointMap_eq hpos_sq⟩

/-- Separability characterization: for normalized `ψ` over a nonempty index type,
`geometricEntanglement ψ = 0 ↔ ∃ φ, IsUnitFactorTuple φ ∧ ψ = ⨂ₜ[ℂ] i, φ i`. -/
theorem geometricEntanglement_eq_zero_iff [∀ i, FiniteDimensional ℂ (H i)] [∀ i, Nontrivial (H i)]
    [Nonempty ι] {ψ : ⨂[ℂ] i, H i} (hψ : IsNormalizedState ψ) :
    geometricEntanglement ψ = 0 ↔ ∃ φ : ∀ i, H i, IsUnitFactorTuple φ ∧ ψ = ⨂ₜ[ℂ] i, φ i := by
  classical
  constructor
  · intro h0
    obtain ⟨φ, hclose⟩ := exists_isClosestProductState ψ
    obtain ⟨hφ, hatt⟩ := (isClosestProductState_iff ψ φ).mp hclose
    have hnn := maxProductOverlap_nonneg ψ
    have hmax1 : maxProductOverlap ψ = 1 := by rw [geometricEntanglement_eq] at h0; nlinarith
    let z := ⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ
    have hz_norm : ‖z‖ = 1 := by
      change ‖⟪⨂ₜ[ℂ] i, φ i, ψ⟫_ℂ‖ = 1
      rw [← productOverlap_apply, hatt, hmax1]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let φ' : ∀ i, H i := Function.update φ i₀ (z • φ i₀)
    have hφ' : IsUnitFactorTuple φ' := hφ.update i₀ <| by
      rw [isNormalizedState_iff, norm_smul, hz_norm, (isUnitFactorTuple_iff φ).mp hφ i₀, mul_one]
    have htprod : (⨂ₜ[ℂ] i, φ' i) = z • (⨂ₜ[ℂ] i, φ i) := by simp [φ']
    have hinner1 : ⟪⨂ₜ[ℂ] i, φ' i, ψ⟫_ℂ = 1 := by
      rw [htprod, inner_smul_left]; change starRingEnd ℂ z * z = 1
      rw [RCLike.conj_mul, hz_norm]; simp
    exact ⟨φ', hφ',
      ((inner_eq_one_iff_of_norm_eq_one hφ'.isNormalizedState_tprod.norm_eq_one hψ.norm_eq_one).mp
        hinner1).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    have hov1 : productOverlap (⨂ₜ[ℂ] i, φ i) φ = 1 := by
      rw [productOverlap_apply, hφ.isNormalizedState_tprod.inner_self_eq_one, norm_one]
    have hmax1 : maxProductOverlap (⨂ₜ[ℂ] i, φ i) = 1 :=
      le_antisymm (maxProductOverlap_le_one hψ) (hov1 ▸ productOverlap_le_maxProductOverlap _ hφ)
    rw [geometricEntanglement_eq, hmax1, one_pow, sub_self]

end EqualMultiplierAndFixedPoint

/-! ### Bipartite Schmidt states and two-qutrit benchmark -/

section SchmidtStates

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

/-- Bipartite pure state in Schmidt decomposition `∑_{k=0}^r λ_k (u_k ⊗ₜ v_k)`. -/
def schmidtState {r : ℕ} (u : Fin (r + 1) → HA) (v : Fin (r + 1) → HB) (lam : Fin (r + 1) → ℝ) :
    HA ⊗[ℂ] HB :=
  ∑ k : Fin (r + 1), (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)

theorem schmidtState_def {r : ℕ} (u : Fin (r + 1) → HA) (v : Fin (r + 1) → HB)
    (lam : Fin (r + 1) → ℝ) :
    schmidtState u v lam = ∑ k : Fin (r + 1), (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k) := by rfl

private theorem orthonormal_tmul_schmidt {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun k : Fin (r + 1) ↦ u k ⊗ₜ[ℂ] v k) := by
  rw [orthonormal_iff_ite]; intro i j; rw [TensorProduct.inner_tmul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one i),
      inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one i), mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, hu.inner_eq_zero hij, zero_mul]

/-- A Schmidt state with orthonormal factors `u`, `v` and `∑ k, lam k ^ 2 = 1` is normalized. -/
theorem isNormalizedState_schmidtState {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hsum : ∑ k : Fin (r + 1), lam k ^ 2 = 1) :
    IsNormalizedState (schmidtState u v lam) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), schmidtState_def]
  have horth := orthonormal_tmul_schmidt hu hv
  rw [@Orthonormal.inner_sum ℂ (HA ⊗[ℂ] HB) _ _ _ (Fin (r + 1)) _ horth
    (fun k ↦ (lam k : ℂ)) (fun k ↦ (lam k : ℂ)) Finset.univ]
  have hcast : (∑ k : Fin (r + 1), starRingEnd ℂ (lam k : ℂ) * (lam k : ℂ)) =
      ((∑ k : Fin (r + 1), lam k ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
  rw [hcast, hsum, Complex.ofReal_one]

/-- Overlap at the dominant Schmidt pair `(u 0, v 0)` equals `lam 0`. -/
theorem bipartiteOverlap_schmidtState_zero {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hnn : ∀ k, 0 ≤ lam k) :
    bipartiteOverlap (schmidtState u v lam) (u 0) (v 0) = lam 0 := by
  rw [bipartiteOverlap_apply, schmidtState_def]
  have hinner := @Orthonormal.inner_right_fintype ℂ (HA ⊗[ℂ] HB) _ _ _ (Fin (r + 1)) _ _
    (orthonormal_tmul_schmidt hu hv) (fun k ↦ (lam k : ℂ)) 0
  change ‖⟪u 0 ⊗ₜ[ℂ] v 0, ∑ k : Fin (r + 1), (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)⟫_ℂ‖ = lam 0
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (hnn 0)]

/-- Bound `bipartiteOverlap (schmidtState u v lam) φA φB ≤ lam 0` for normalized `φA`, `φB`. -/
theorem bipartiteOverlap_schmidtState_le {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hnn : ∀ k, 0 ≤ lam k) (hdom : ∀ k, lam k ≤ lam 0)
    {φA : HA} {φB : HB} (hA : IsNormalizedState φA) (hB : IsNormalizedState φB) :
    bipartiteOverlap (schmidtState u v lam) φA φB ≤ lam 0 := by
  rw [bipartiteOverlap_apply, schmidtState_def, inner_sum]
  have htri : ‖∑ k : Fin (r + 1), ⟪φA ⊗ₜ[ℂ] φB, (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)⟫_ℂ‖ ≤
      lam 0 * ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ * ‖⟪v k, φB⟫_ℂ‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [inner_smul_right, TensorProduct.inner_tmul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hnn k), ← inner_conj_symm (u k) φA, ← inner_conj_symm (v k) φB,
      RCLike.norm_conj, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hdom k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs : ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ * ‖⟪v k, φB⟫_ℂ‖ ≤ 1 := by
    have h1 : ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ ^ 2 ≤ 1 := by
      simpa [hA.norm_eq_one] using hu.sum_inner_products_le (s := Finset.univ) φA
    have h2 : ∑ k : Fin (r + 1), ‖⟪v k, φB⟫_ℂ‖ ^ 2 ≤ 1 := by
      simpa [hB.norm_eq_one] using hv.sum_inner_products_le (s := Finset.univ) φB
    have hsq_nonneg : 0 ≤ ∑ k : Fin (r + 1), (‖⟪u k, φA⟫_ℂ‖ - ‖⟪v k, φB⟫_ℂ‖) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hexp : ∑ k : Fin (r + 1), (‖⟪u k, φA⟫_ℂ‖ - ‖⟪v k, φB⟫_ℂ‖) ^ 2 =
        (∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ ^ 2) + (∑ k : Fin (r + 1), ‖⟪v k, φB⟫_ℂ‖ ^ 2) -
          2 * ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ * ‖⟪v k, φB⟫_ℂ‖ := by
      have hterm : ∀ k : Fin (r + 1), (‖⟪u k, φA⟫_ℂ‖ - ‖⟪v k, φB⟫_ℂ‖) ^ 2 =
          (‖⟪u k, φA⟫_ℂ‖ ^ 2 + ‖⟪v k, φB⟫_ℂ‖ ^ 2) - 2 * (‖⟪u k, φA⟫_ℂ‖ * ‖⟪v k, φB⟫_ℂ‖) :=
        fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  exact htri.trans ((mul_le_mul_of_nonneg_left hcs (hnn 0)).trans_eq (mul_one _))

/-- Maximum overlap `bipartiteMaxOverlap (schmidtState u v lam) = lam 0`. -/
theorem bipartiteMaxOverlap_schmidtState {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hnn : ∀ k, 0 ≤ lam k) (hdom : ∀ k, lam k ≤ lam 0) :
    bipartiteMaxOverlap (schmidtState u v lam) = lam 0 := by
  rw [bipartiteMaxOverlap_def]
  have hu0 : IsNormalizedState (u 0) := (isNormalizedState_iff _).mpr (hu.norm_eq_one 0)
  have hv0 : IsNormalizedState (v 0) := (isNormalizedState_iff _).mpr (hv.norm_eq_one 0)
  have hatt := bipartiteOverlap_schmidtState_zero (lam := lam) hu hv hnn
  refine le_antisymm (csSup_le ⟨lam 0, u 0, v 0, hu0, hv0, hatt⟩ ?_)
    (le_csSup ⟨lam 0, ?_⟩ ⟨u 0, v 0, hu0, hv0, hatt⟩) <;>
    rintro _ ⟨φA, φB, hA, hB, rfl⟩ <;> exact bipartiteOverlap_schmidtState_le hu hv hnn hdom hA hB

/-- Geometric measure of entanglement `1 - lam 0 ^ 2` of a Schmidt state. -/
theorem bipartiteGeometricEntanglement_schmidtState {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hnn : ∀ k, 0 ≤ lam k) (hdom : ∀ k, lam k ≤ lam 0) :
    bipartiteGeometricEntanglement (schmidtState u v lam) = 1 - lam 0 ^ 2 := by
  rw [bipartiteGeometricEntanglement_eq, bipartiteMaxOverlap_schmidtState hu hv hnn hdom]

/-- Coupled nonlinear stationarity on subsystem `A` at `(u 0, v 0)`:
`M_A(v 0) (u 0) = lam 0 ^ 2 • u 0`. -/
theorem reducedOpA_schmidtState_zero {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    reducedOpA (schmidtState u v lam) (v 0) (u 0) = (lam 0 ^ 2 : ℂ) • u 0 := by
  have hcl : bipartiteContractLeft (schmidtState u v lam) (v 0) = (lam 0 : ℂ) • u 0 := by
    apply ext_inner_left ℂ; intro ξ
    rw [inner_bipartiteContractLeft, schmidtState_def, inner_sum, inner_smul_right]
    have hterm : ∀ k : Fin (r + 1), ⟪ξ ⊗ₜ[ℂ] v 0, (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)⟫_ℂ =
        if k = 0 then (lam 0 : ℂ) * ⟪ξ, u 0⟫_ℂ else 0 := fun k ↦ by
      rw [inner_smul_right, TensorProduct.inner_tmul]
      by_cases hk : k = 0
      · subst hk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one 0), mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hv.inner_eq_zero (Ne.symm hk), mul_zero,
          mul_zero]
    simp_rw [hterm]; simp
  rw [reducedOpA_apply, hcl, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one 0), mul_one, smul_smul,
    ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow]

/-- Coupled nonlinear stationarity on subsystem `B` at `(u 0, v 0)`:
`M_B(u 0) (v 0) = lam 0 ^ 2 • v 0`. -/
theorem reducedOpB_schmidtState_zero {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    reducedOpB (schmidtState u v lam) (u 0) (v 0) = (lam 0 ^ 2 : ℂ) • v 0 := by
  have hcr : bipartiteContractRight (schmidtState u v lam) (u 0) = (lam 0 : ℂ) • v 0 := by
    apply ext_inner_left ℂ; intro η
    rw [inner_bipartiteContractRight, schmidtState_def, inner_sum, inner_smul_right]
    have hterm : ∀ k : Fin (r + 1), ⟪u 0 ⊗ₜ[ℂ] η, (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)⟫_ℂ =
        if k = 0 then (lam 0 : ℂ) * ⟪η, v 0⟫_ℂ else 0 := fun k ↦ by
      rw [inner_smul_right, TensorProduct.inner_tmul]
      by_cases hk : k = 0
      · subst hk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one 0), one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hu.inner_eq_zero (Ne.symm hk), zero_mul,
          mul_zero]
    simp_rw [hterm]; simp
  rw [reducedOpB_apply, hcr, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one 0), mul_one, smul_smul,
    ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow]

/-! ### Concrete two-qutrit Schmidt state and `(4/5, 3/5, 0)` benchmark -/

/-- Computational basis ket `|k⟩` (`k ∈ Fin 3`) of a single qutrit `EuclideanSpace ℂ (Fin 3)`. -/
def qutritKet (k : Fin 3) : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single k 1

theorem qutritKet_def (k : Fin 3) : qutritKet k = EuclideanSpace.single k 1 := by rfl

/-- Orthonormality of the computational qutrit basis `qutritKet`. -/
theorem orthonormal_qutritKet : Orthonormal ℂ qutritKet := EuclideanSpace.orthonormal_single

/-- Concrete two-qutrit Schmidt state `lam₁ |00⟩ + lam₂ |11⟩ + lam₃ |22⟩`. -/
def qutritSchmidtState (lam₁ lam₂ lam₃ : ℝ) :
    EuclideanSpace ℂ (Fin 3) ⊗[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (lam₁ : ℂ) • (qutritKet 0 ⊗ₜ[ℂ] qutritKet 0) +
    (lam₂ : ℂ) • (qutritKet 1 ⊗ₜ[ℂ] qutritKet 1) +
    (lam₃ : ℂ) • (qutritKet 2 ⊗ₜ[ℂ] qutritKet 2)

theorem qutritSchmidtState_eq_schmidtState (lam₁ lam₂ lam₃ : ℝ) :
    qutritSchmidtState lam₁ lam₂ lam₃ = schmidtState qutritKet qutritKet ![lam₁, lam₂, lam₃] := by
  rw [qutritSchmidtState, schmidtState_def, Fin.sum_univ_three]; simp [add_assoc]

/-- Normalization of `qutritSchmidtState lam₁ lam₂ lam₃` when `lam₁^2 + lam₂^2 + lam₃^2 = 1`. -/
theorem isNormalizedState_qutritSchmidtState {lam₁ lam₂ lam₃ : ℝ}
    (hsum : lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 = 1) :
    IsNormalizedState (qutritSchmidtState lam₁ lam₂ lam₃) := by
  rw [qutritSchmidtState_eq_schmidtState]
  refine isNormalizedState_schmidtState orthonormal_qutritKet orthonormal_qutritKet ?_
  rw [Fin.sum_univ_three]; simpa [add_assoc] using hsum

/-- Maximum bipartite overlap `bipartiteMaxOverlap (qutritSchmidtState lam₁ lam₂ lam₃) = lam₁` when
`0 ≤ lam_k` and `lam₂, lam₃ ≤ lam₁`. -/
theorem bipartiteMaxOverlap_qutritSchmidtState {lam₁ lam₂ lam₃ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₂₁ : lam₂ ≤ lam₁) (h₃₁ : lam₃ ≤ lam₁) :
    bipartiteMaxOverlap (qutritSchmidtState lam₁ lam₂ lam₃) = lam₁ := by
  rw [qutritSchmidtState_eq_schmidtState]
  have hnn : ∀ k : Fin 3, 0 ≤ (![lam₁, lam₂, lam₃] k) :=
    fun k ↦ by fin_cases k <;> simp [h₁, h₂, h₃]
  have hdom : ∀ k : Fin 3, (![lam₁, lam₂, lam₃] k) ≤ (![lam₁, lam₂, lam₃] 0) :=
    fun k ↦ by fin_cases k <;> simp [h₂₁, h₃₁]
  simpa using bipartiteMaxOverlap_schmidtState orthonormal_qutritKet orthonormal_qutritKet hnn hdom

/-- Benchmark specialization: the two-qutrit Schmidt state with coefficients `(4/5, 3/5, 0)`
(`(0.8, 0.6, 0)`) is normalized, has maximum product overlap `4/5`, and geometric measure of
entanglement `9/25`. -/
theorem qutritSchmidtState_benchmark :
    IsNormalizedState (qutritSchmidtState (4 / 5) (3 / 5) 0) ∧
      bipartiteMaxOverlap (qutritSchmidtState (4 / 5) (3 / 5) 0) = 4 / 5 ∧
      bipartiteGeometricEntanglement (qutritSchmidtState (4 / 5) (3 / 5) 0) = 9 / 25 := by
  have hmax : bipartiteMaxOverlap (qutritSchmidtState (4 / 5) (3 / 5) 0) = 4 / 5 :=
    bipartiteMaxOverlap_qutritSchmidtState (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨isNormalizedState_qutritSchmidtState (by norm_num), hmax, ?_⟩
  rw [bipartiteGeometricEntanglement_eq, hmax]; norm_num

/-! ### Unordered maximum Schmidt coefficient -/

/-- Overlap of a bipartite Schmidt state at the `k₀`-th Schmidt pair `(u k₀, v k₀)` equals
`lam k₀` whenever `0 ≤ lam k₀`. -/
theorem bipartiteOverlap_schmidtState_at {r : ℕ} {u : Fin (r + 1) → HA} {v : Fin (r + 1) → HB}
    {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (k₀ : Fin (r + 1)) (hk₀ : 0 ≤ lam k₀) :
    bipartiteOverlap (schmidtState u v lam) (u k₀) (v k₀) = lam k₀ := by
  rw [bipartiteOverlap_apply, schmidtState_def]
  have hinner := @Orthonormal.inner_right_fintype ℂ (HA ⊗[ℂ] HB) _ _ _ (Fin (r + 1)) _ _
    (orthonormal_tmul_schmidt hu hv) (fun k ↦ (lam k : ℂ)) k₀
  change ‖⟪u k₀ ⊗ₜ[ℂ] v k₀, ∑ k : Fin (r + 1), (lam k : ℂ) • (u k ⊗ₜ[ℂ] v k)⟫_ℂ‖ = lam k₀
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg hk₀]

/-- Maximum bipartite overlap of an unordered Schmidt state equals the largest Schmidt
coefficient `Λ_max = max_k λ_k`. -/
theorem bipartiteMaxOverlap_schmidtState_eq_sup {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (hnn : ∀ k, 0 ≤ lam k) :
    bipartiteMaxOverlap (schmidtState u v lam) = Finset.univ.sup' Finset.univ_nonempty lam := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 k₀
  have hstate : schmidtState u v lam = schmidtState (u ∘ σ) (v ∘ σ) (lam ∘ σ) := by
    rw [schmidtState_def, schmidtState_def]
    exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
  have hu' : Orthonormal ℂ (u ∘ σ) := hu.comp σ σ.injective
  have hv' : Orthonormal ℂ (v ∘ σ) := hv.comp σ σ.injective
  have hnn' : ∀ k, 0 ≤ (lam ∘ σ) k := fun k ↦ hnn (σ k)
  have hdom' : ∀ k, (lam ∘ σ) k ≤ (lam ∘ σ) 0 := fun k ↦ by
    change lam (σ k) ≤ lam (σ 0)
    rw [show σ 0 = k₀ from Equiv.swap_apply_left 0 k₀, ← hk₀]
    exact Finset.le_sup' lam (Finset.mem_univ (σ k))
  rw [hstate, bipartiteMaxOverlap_schmidtState hu' hv' hnn' hdom']
  change lam (σ 0) = _
  rw [show σ 0 = k₀ from Equiv.swap_apply_left 0 k₀, ← hk₀]

/-- Geometric measure of entanglement of an unordered Schmidt state equals
`1 - (max_k λ_k)^2`. -/
theorem bipartiteGeometricEntanglement_schmidtState_eq_sup {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (hnn : ∀ k, 0 ≤ lam k) :
    bipartiteGeometricEntanglement (schmidtState u v lam) =
      1 - (Finset.univ.sup' Finset.univ_nonempty lam) ^ 2 := by
  rw [bipartiteGeometricEntanglement_eq, bipartiteMaxOverlap_schmidtState_eq_sup hu hv hnn]

/-- Unordered maximum bipartite overlap of a two-qutrit Schmidt state equals
`max (max lam₁ lam₂) lam₃` for any nonnegative coefficients `lam₁, lam₂, lam₃`. -/
theorem bipartiteMaxOverlap_qutritSchmidtState_max {lam₁ lam₂ lam₃ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) :
    bipartiteMaxOverlap (qutritSchmidtState lam₁ lam₂ lam₃) = max (max lam₁ lam₂) lam₃ := by
  rw [qutritSchmidtState_eq_schmidtState]
  have hnn : ∀ k : Fin 3, 0 ≤ (![lam₁, lam₂, lam₃] k) :=
    fun k ↦ by fin_cases k <;> simp [h₁, h₂, h₃]
  rw [bipartiteMaxOverlap_schmidtState_eq_sup orthonormal_qutritKet orthonormal_qutritKet hnn]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (max_le (max_le ?_ ?_) ?_)
  · fin_cases k
    · exact le_trans (le_max_left lam₁ lam₂) (le_max_left _ lam₃)
    · exact le_trans (le_max_right lam₁ lam₂) (le_max_left _ lam₃)
    · exact le_max_right _ lam₃
  · exact Finset.le_sup' (f := ![lam₁, lam₂, lam₃]) (Finset.mem_univ (0 : Fin 3))
  · exact Finset.le_sup' (f := ![lam₁, lam₂, lam₃]) (Finset.mem_univ (1 : Fin 3))
  · exact Finset.le_sup' (f := ![lam₁, lam₂, lam₃]) (Finset.mem_univ (2 : Fin 3))

end SchmidtStates

/-! ### Reduced density operator and linear eigenvalue reduction on Schmidt states -/

section ReducedDensityOperator

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
variable [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
variable [FiniteDimensional ℂ HB]

/-- Reduced density operator `ρ_A(ψ) = Tr_B(|ψ⟩⟨ψ|)` on subsystem `A`. -/
def reducedDensityA (ψ : HA ⊗[ℂ] HB) : HA →ₗ[ℂ] HA :=
  Papers.arxiv_2511_11300.partialTraceRight HA HB (rankOne ℂ ψ ψ).toLinearMap

theorem reducedDensityA_def (ψ : HA ⊗[ℂ] HB) :
    reducedDensityA ψ =
      Papers.arxiv_2511_11300.partialTraceRight HA HB (rankOne ℂ ψ ψ).toLinearMap := by
  rfl

/-- The reduced density operator `ρ_A(ψ) = Tr_B(|ψ⟩⟨ψ|)` is positive semidefinite. -/
theorem reducedDensityA_isPositive (ψ : HA ⊗[ℂ] HB) :
    (reducedDensityA ψ).IsPositive := by
  let b := stdOrthonormalBasis ℂ HB
  let T : HA →L[ℂ] HA :=
    ∑ j, rankOne ℂ (bipartiteContractLeft ψ (b j)) (bipartiteContractLeft ψ (b j))
  have hT : reducedDensityA ψ = T.toLinearMap := by
    ext y; apply ext_inner_left ℂ; intro x
    rw [reducedDensityA_def, inner_partialTraceRight_eq_sum b]
    simp only [T, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      rankOne_apply, inner_sum, inner_smul_right, inner_bipartiteContractLeft]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hy : ⟪bipartiteContractLeft ψ (b j), y⟫_ℂ = ⟪ψ, y ⊗ₜ[ℂ] b j⟫_ℂ := by
      rw [← inner_conj_symm (bipartiteContractLeft ψ (b j)) y, inner_bipartiteContractLeft,
        inner_conj_symm]
    rw [hy]
  rw [hT, ContinuousLinearMap.isPositive_toLinearMap_iff]
  have hzero : (0 : HA →L[ℂ] HA).IsPositive := by
    have h0 : rankOne ℂ (0 : HA) (0 : HA) = 0 := by ext x; simp
    rw [← h0]
    exact isPositive_rankOne_self (0 : HA)
  exact Finset.sum_induction _ (fun S : HA →L[ℂ] HA ↦ S.IsPositive)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) hzero fun j _ ↦
      isPositive_rankOne_self (bipartiteContractLeft ψ (b j))

/-- Matrix elements of the reduced density operator of a bipartite Schmidt state:
`⟨x, ρ_A(ψ) y⟩ = ∑_k λ_k^2 ⟨x, u_k⟩ ⟨u_k, y⟩`. -/
theorem inner_reducedDensityA_schmidtState {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ}
    (hv : Orthonormal ℂ v) (x y : HA) :
    ⟪x, reducedDensityA (schmidtState u v lam) y⟫_ℂ =
      ∑ k : Fin (r + 1), (lam k ^ 2 : ℂ) * ⟪x, u k⟫_ℂ * ⟪u k, y⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ HB
  rw [reducedDensityA_def, inner_partialTraceRight_eq_sum b]
  have hterm : ∀ j, ⟪x ⊗ₜ[ℂ] b j, (rankOne ℂ (schmidtState u v lam)
        (schmidtState u v lam)).toLinearMap (y ⊗ₜ[ℂ] b j)⟫_ℂ =
      ∑ k : Fin (r + 1), ∑ l : Fin (r + 1),
        ((lam k : ℂ) * ⟪x, u k⟫_ℂ * ((lam l : ℂ) * ⟪u l, y⟫_ℂ)) *
          (⟪v l, b j⟫_ℂ * ⟪b j, v k⟫_ℂ) := by
    intro j
    change ⟪x ⊗ₜ[ℂ] b j, rankOne ℂ (schmidtState u v lam) (schmidtState u v lam)
      (y ⊗ₜ[ℂ] b j)⟫_ℂ = _
    rw [inner_right_rankOne_apply, schmidtState_def, inner_sum, sum_inner, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin (r + 1),
      ∑ j, ((lam k : ℂ) * ⟪x, u k⟫_ℂ * ((lam l : ℂ) * ⟪u l, y⟫_ℂ)) *
        (⟪v l, b j⟫_ℂ * ⟪b j, v k⟫_ℂ) =
      if l = k then (lam k ^ 2 : ℂ) * ⟪x, u k⟫_ℂ * ⟪u k, y⟫_ℂ else 0 := by
    intro l
    rw [← Finset.mul_sum, b.sum_inner_mul_inner (v l) (v k)]
    by_cases hlk : l = k
    · subst hlk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        inner_self_eq_one_of_norm_eq_one (hv.norm_eq_one l), mul_one]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk, hv.inner_eq_zero hlk, mul_zero]
  simp_rw [hinner]
  simp

/-- Exact linear eigenvalue equation on a bipartite Schmidt state:
`ρ_A(ψ) u_k = λ_k^2 u_k`. -/
theorem reducedDensityA_schmidtState_apply {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (k : Fin (r + 1)) :
    reducedDensityA (schmidtState u v lam) (u k) = (lam k ^ 2 : ℂ) • u k := by
  apply ext_inner_left ℂ
  intro x
  rw [inner_reducedDensityA_schmidtState hv, inner_smul_right]
  have hterm : ∀ j : Fin (r + 1),
      (lam j ^ 2 : ℂ) * ⟪x, u j⟫_ℂ * ⟪u j, u k⟫_ℂ =
      if j = k then (lam k ^ 2 : ℂ) * ⟪x, u k⟫_ℂ else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one j), mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, hu.inner_eq_zero hjk, mul_zero]
  simp_rw [hterm]
  simp

/-- Rayleigh quotient of the reduced density operator at the `k`-th Schmidt vector `u k`:
`⟨u_k, ρ_A(ψ) u_k⟩ = λ_k^2`. -/
theorem inner_reducedDensityA_schmidtState_self {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (k : Fin (r + 1)) :
    ⟪u k, reducedDensityA (schmidtState u v lam) (u k)⟫_ℂ = (lam k ^ 2 : ℂ) := by
  rw [reducedDensityA_schmidtState_apply hu hv k, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (hu.norm_eq_one k), mul_one]

/-- Variational upper bound on the reduced-density Rayleigh quotient of a Schmidt state:
`Re ⟨φ_A, ρ_A(ψ) φ_A⟩ ≤ λ_0^2` for every normalized `φ_A`, with equality attained at `u 0`
by `inner_reducedDensityA_schmidtState_self`. -/
theorem re_inner_reducedDensityA_schmidtState_le {r : ℕ} {u : Fin (r + 1) → HA}
    {v : Fin (r + 1) → HB} {lam : Fin (r + 1) → ℝ} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (hnn : ∀ k, 0 ≤ lam k) (hdom : ∀ k, lam k ≤ lam 0)
    {φA : HA} (hA : IsNormalizedState φA) :
    (⟪φA, reducedDensityA (schmidtState u v lam) φA⟫_ℂ).re ≤ lam 0 ^ 2 := by
  rw [inner_reducedDensityA_schmidtState hv, Complex.re_sum]
  have hterm : ∀ k : Fin (r + 1),
      ((lam k ^ 2 : ℂ) * ⟪φA, u k⟫_ℂ * ⟪u k, φA⟫_ℂ).re =
        lam k ^ 2 * ‖⟪u k, φA⟫_ℂ‖ ^ 2 := by
    intro k
    have hconj : ⟪φA, u k⟫_ℂ * ⟪u k, φA⟫_ℂ = ((‖⟪u k, φA⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm φA (u k), RCLike.conj_mul]
      norm_cast
    rw [mul_assoc, hconj, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hterm]
  have hle_sum : ∑ k : Fin (r + 1), lam k ^ 2 * ‖⟪u k, φA⟫_ℂ‖ ^ 2 ≤
      lam 0 ^ 2 * ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : lam k ^ 2 ≤ lam 0 ^ 2 := by nlinarith [hnn k, hdom k]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hbessel : ∑ k : Fin (r + 1), ‖⟪u k, φA⟫_ℂ‖ ^ 2 ≤ 1 := by
    simpa [hA.norm_eq_one] using hu.sum_inner_products_le (s := Finset.univ) φA
  exact hle_sum.trans ((mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)).trans_eq (mul_one _))

end ReducedDensityOperator

/-- Reduced-density benchmark on the two-qutrit Schmidt state with coefficients `(4/5, 3/5, 0)`:
`ρ_A |0⟩ = (16/25) |0⟩`, `⟨0, ρ_A |0⟩ = 16/25`, `Re ⟨φ_A, ρ_A φ_A⟩ ≤ 16/25` for all normalized
`φ_A`, and `16/25 ≠ Λ_max(ψ)` (distinguishing the squared dominant Schmidt coefficient `λ₁^2 = 0.64`
from the maximum product overlap `λ₁ = 0.8`). -/
theorem qutritSchmidtState_reducedDensityA_benchmark :
    let ψ := qutritSchmidtState (4 / 5) (3 / 5) 0
    reducedDensityA ψ (qutritKet 0) = ((16 / 25 : ℝ) : ℂ) • qutritKet 0 ∧
      ⟪qutritKet 0, reducedDensityA ψ (qutritKet 0)⟫_ℂ = ((16 / 25 : ℝ) : ℂ) ∧
      (∀ φA : EuclideanSpace ℂ (Fin 3), IsNormalizedState φA →
        (⟪φA, reducedDensityA ψ φA⟫_ℂ).re ≤ 16 / 25) ∧
      (16 / 25 : ℝ) ≠ bipartiteMaxOverlap ψ := by
  dsimp only
  have hψ : qutritSchmidtState (4 / 5) (3 / 5) 0 =
      schmidtState qutritKet qutritKet ![(4 / 5 : ℝ), (3 / 5 : ℝ), 0] :=
    qutritSchmidtState_eq_schmidtState (4 / 5) (3 / 5) 0
  have h1 : reducedDensityA (qutritSchmidtState (4 / 5) (3 / 5) 0) (qutritKet 0) =
      ((16 / 25 : ℝ) : ℂ) • qutritKet 0 := by
    rw [hψ, reducedDensityA_schmidtState_apply orthonormal_qutritKet orthonormal_qutritKet 0]
    norm_num
  have h2 : ⟪qutritKet 0, reducedDensityA (qutritSchmidtState (4 / 5) (3 / 5) 0)
      (qutritKet 0)⟫_ℂ = ((16 / 25 : ℝ) : ℂ) := by
    rw [hψ, inner_reducedDensityA_schmidtState_self orthonormal_qutritKet orthonormal_qutritKet 0]
    norm_num
  have h3 : ∀ φA : EuclideanSpace ℂ (Fin 3), IsNormalizedState φA →
      (⟪φA, reducedDensityA (qutritSchmidtState (4 / 5) (3 / 5) 0) φA⟫_ℂ).re ≤ 16 / 25 := by
    intro φA hA
    have hnn : ∀ k : Fin 3, 0 ≤ (![(4 / 5 : ℝ), (3 / 5 : ℝ), 0] k) :=
      fun k ↦ by fin_cases k <;> norm_num
    have hdom : ∀ k : Fin 3, (![(4 / 5 : ℝ), (3 / 5 : ℝ), 0] k) ≤
        (![(4 / 5 : ℝ), (3 / 5 : ℝ), 0] 0) :=
      fun k ↦ by fin_cases k <;> norm_num
    have hle := re_inner_reducedDensityA_schmidtState_le orthonormal_qutritKet
      orthonormal_qutritKet hnn hdom hA
    rw [← hψ] at hle
    exact hle.trans_eq (by norm_num)
  have h4 : (16 / 25 : ℝ) ≠ bipartiteMaxOverlap (qutritSchmidtState (4 / 5) (3 / 5) 0) := by
    rw [qutritSchmidtState_benchmark.2.1]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2511_11300
