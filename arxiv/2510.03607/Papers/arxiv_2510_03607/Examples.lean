module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobi David Olabiyi, "Multiplication
   Operator Semigroups on Banach lattice valued continuous function spaces", arXiv:2510.03607,
   https://arxiv.org/abs/2510.03607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_03607.MultiplicationSemigroups
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Examples of Multiplication Operators and Multiplication Semigroups

This module formalizes Section 5 (`sec:exm` (i)–(iv)) of Olabiyi (2025), *Multiplication Operator
Semigroups on Banach lattice valued continuous function spaces* (`arXiv:2510.03607`):

1. **Compact Hausdorff domain (i)**: for compact Hausdorff $K$, $C(K, E) \simeq C_0(K, E)$
   isometrically (`continuousMapLiftZeroAtInftyLI`), every
   $\phi \in C(K, \mathcal{Z}(E)_{\mathbf{s}})$ is uniformly bounded (`compact_cbCentreSOT_exists`),
   $\mathcal{M}_\phi$ is bounded with full domain (`compact_multOp_domain_eq_top`,
   `compactContinuousMapMultOpCLM`), and its generated multiplication semigroup is operator-norm
   continuous (`compact_multSemigroupOp_continuous`,
   `continuous_exp_compactContinuousMapMultOpCLM`).
2. **Unbounded scalar multiplication (ii)**: for $q \in C(\Omega, \mathbb{C})$ with
   $\sup_{x \in \Omega} \mathrm{Re}\, q(x) < \infty$, the multiplication semigroup induced by
   $q I_E$ acts by $(e^{t q(\cdot)} s(\cdot))$, has complex generator $\mathcal{M}_{q I_E}$,
   satisfies $\sigma(\mathcal{M}_{q I_E}) = \overline{q(\Omega)}$ and
   $\|\mathcal{T}_{q I_E}(t)\| = e^{w t}$, and is witnessed non-vacuously by $q(n) = -n$ on
   $\mathbb{N}$ (`natNegScalarMap`).
3. **Diagonal $2 \times 2$ multiplication semigroup on $c_0(\mathbb{C}^2)$ (iii)**: diagonal
   operators `diag2Op` on `EuclideanSpace ℂ (Fin 2)` lie in the centre, exponentiate entrywise
   (`exp_diag2Op`), and induce the unbounded generator $\mathrm{diag}(in, -n^2)_{n \in \mathbb{N}}$
   (`diag2ExampleSeq`) and strongly continuous semigroup
   $(e^{int} s^1_n, e^{-n^2 t} s^2_n)_{n \in \mathbb{N}}$.
4. **Finite-block diagonal multiplication operators on $E^m$ (iv)**: for $K = \mathrm{Fin}\, m$,
   $C(K, E) \simeq E^m$ (`continuousMapFinEquiv`), `diagBlockOp φ` is central and conjugate to
   `multOpCLM`, exponentiates blockwise (`exp_diagBlockOp_apply`), satisfies
   $\sigma(A_\phi) = \bigcup_j \sigma(\phi_j)$ (`spectrum_diagBlockOp`), and satisfies
   $\|e^{t A_\phi}\| = \max_j \|e^{t \phi_j}\|$ (`norm_exp_diagBlockOp_eq_iSup`,
   `norm_exp_diagBlockOp_eq_sup'`).

## Main declarations

- `Papers.arxiv_2510_03607.continuousMapLiftZeroAtInftyLI`,
  `Papers.arxiv_2510_03607.compact_cbCentreSOT_exists`,
  `Papers.arxiv_2510_03607.compact_multOp_domain_eq_top`,
  `Papers.arxiv_2510_03607.compact_multOp_eq_toPMap`,
  `Papers.arxiv_2510_03607.compact_multSemigroupOp_continuous`,
  `Papers.arxiv_2510_03607.compactContinuousMapMultOpCLM`,
  `Papers.arxiv_2510_03607.continuous_exp_compactContinuousMapMultOpCLM`
- `Papers.arxiv_2510_03607.multSemigroupOp_scalarCentreMap_apply`,
  `Papers.arxiv_2510_03607.multSemigroup_scalarCentreMap_complexGenerator_eq`,
  `Papers.arxiv_2510_03607.spectrum_multOp_scalarCentreMap`,
  `Papers.arxiv_2510_03607.norm_multSemigroupOp_scalarCentreMap_eq`,
  `Papers.arxiv_2510_03607.natNegScalarMap`
- `Papers.arxiv_2510_03607.diag2Op`, `Papers.arxiv_2510_03607.diag2Centre`,
  `Papers.arxiv_2510_03607.exp_diag2Op`, `Papers.arxiv_2510_03607.diag2SeqMap`,
  `Papers.arxiv_2510_03607.multOp_diag2SeqMap_apply`,
  `Papers.arxiv_2510_03607.diag2ExampleSeq`, `Papers.arxiv_2510_03607.diag2ExampleSeq_bdd_exp`,
  `Papers.arxiv_2510_03607.diag2Example_semigroup_apply_zero`,
  `Papers.arxiv_2510_03607.diag2Example_semigroup_apply_one`,
  `Papers.arxiv_2510_03607.diag2Example_complexGenerator_eq`
- `Papers.arxiv_2510_03607.diagBlockMap`, `Papers.arxiv_2510_03607.diagBlockOp`,
  `Papers.arxiv_2510_03607.diagBlockOp_mem_centre`,
  `Papers.arxiv_2510_03607.diagBlockOp_eq_conj_multOpCLM`,
  `Papers.arxiv_2510_03607.exp_diagBlockOp_apply`,
  `Papers.arxiv_2510_03607.continuous_exp_diagBlockOp`,
  `Papers.arxiv_2510_03607.spectrum_diagBlockOp`,
  `Papers.arxiv_2510_03607.norm_exp_diagBlockOp_eq_iSup`,
  `Papers.arxiv_2510_03607.norm_exp_diagBlockOp_eq_sup'`,
  `Papers.arxiv_2510_03607.continuousMapFinEquiv`

## Source correspondence

- `main.tex` (`sec:exm`, lines 474–496):
  - Example (i) (`main.tex:480`): `continuousMapLiftZeroAtInftyLI`,
    `compact_cbCentreSOT_exists`, `compact_multOp_domain_eq_top`, `compact_multOp_eq_toPMap`,
    `compact_multSemigroupOp_continuous`, `compactContinuousMapMultOpCLM`,
    `continuous_exp_compactContinuousMapMultOpCLM`.
  - Example (ii) (`main.tex:482-484`): `multSemigroupOp_scalarCentreMap_apply`,
    `multSemigroup_scalarCentreMap_complexGenerator_eq`, `spectrum_multOp_scalarCentreMap`,
    `norm_multSemigroupOp_scalarCentreMap_eq`, `natNegScalarMap`,
    `norm_multSemigroupOp_natNegScalarMap`, `spectrum_multOp_natNegScalarMap`.
  - Example (iii) (`main.tex:485-488`): `diag2Op`, `diag2Op_mem_centre`, `diag2Centre`,
    `exp_diag2Op`, `diag2SeqMap`, `multOp_diag2SeqMap_apply`, `diag2ExampleSeq`,
    `diag2ExampleSeq_bdd_exp`, `diag2Example_semigroup_apply_zero`,
    `diag2Example_semigroup_apply_one`, `diag2Example_complexGenerator_eq`.
  - Example (iv) (`main.tex:490-495`): `diagBlockMap`, `diagBlockOp`, `diagBlockOp_mem_centre`,
    `diagBlockOp_eq_conj_multOpCLM`, `exp_diagBlockOp_apply`, `continuous_exp_diagBlockOp`,
    `spectrum_diagBlockOp`, `norm_exp_diagBlockOp_eq_iSup`, `norm_exp_diagBlockOp_eq_sup'`,
    `continuousMapFinEquiv`.

## Formalization Notes

None in Section 5 (`sec:exm` (i)–(iv)).
-/

public section

noncomputable section

open ComplexBanachLattice Filter Set Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

universe u v

namespace Papers.arxiv_2510_03607

/-! ### Example (i): Compact Hausdorff Domains (`sec:exm` (i)) -/

section CompactEquiv

variable {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On a compact topological space `K`, the canonical identification `C(K, E) ≃ C₀(K, E)`
promoted to a complex-linear isometric equivalence. -/
def continuousMapLiftZeroAtInftyLI : C(K, E) ≃ₗᵢ[ℂ] C₀(K, E) where
  toFun := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  invFun := ZeroAtInftyContinuousMap.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ f.norm_coe_le_norm x)
    ((ContinuousMap.norm_le _
      (norm_nonneg (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f))).mpr fun x ↦
        ZeroAtInftyContinuousMap.norm_coe_le_norm
          (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f) x)

lemma continuousMapLiftZeroAtInftyLI_def :
    (continuousMapLiftZeroAtInftyLI (K := K) (E := E) : C(K, E) → C₀(K, E)) =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty :=
  (rfl)

@[simp]
theorem continuousMapLiftZeroAtInftyLI_apply (f : C(K, E)) (x : K) :
    continuousMapLiftZeroAtInftyLI f x = f x :=
  (rfl)

@[simp]
theorem continuousMapLiftZeroAtInftyLI_symm_apply (f : C₀(K, E)) (x : K) :
    continuousMapLiftZeroAtInftyLI.symm f x = f x :=
  (rfl)

end CompactEquiv

section CompactBoundedness

variable {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- When `K` is compact, every SOT-continuous central map `φ : C(K, CentreSOT E)` is uniformly
norm-bounded and therefore lies in `CbCentreSOT K E`. -/
theorem compact_cbCentreSOT_exists (φ : C(K, CentreSOT E)) :
    ∃ ψ : CbCentreSOT K E, ψ.toContinuousMap = φ :=
  ⟨CbCentreSOT.ofCompact φ, rfl⟩

/-- Bounded multiplication operator on `C(K, E)` induced by `φ : C(K, CentreSOT E)` via the
isometric identification `C(K, E) ≃ₗᵢ[ℂ] C₀(K, E)`. -/
def compactContinuousMapMultOpCLM (φ : C(K, CentreSOT E)) : C(K, E) →L[ℂ] C(K, E) :=
  (continuousMapLiftZeroAtInftyLI
      (K := K) (E := E)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((multOpCLM (CbCentreSOT.ofCompact φ)).comp
      (continuousMapLiftZeroAtInftyLI (K := K) (E := E)).toLinearIsometry.toContinuousLinearMap)

lemma compactContinuousMapMultOpCLM_def (φ : C(K, CentreSOT E)) :
    compactContinuousMapMultOpCLM φ =
      (continuousMapLiftZeroAtInftyLI
          (K := K) (E := E)).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((multOpCLM (CbCentreSOT.ofCompact φ)).comp
          (continuousMapLiftZeroAtInftyLI
            (K := K) (E := E)).toLinearIsometry.toContinuousLinearMap) :=
  (rfl)

@[simp]
theorem compactContinuousMapMultOpCLM_apply (φ : C(K, CentreSOT E)) (s : C(K, E)) (x : K) :
    compactContinuousMapMultOpCLM φ s x = ((φ x).toCentre : E →L[ℂ] E) (s x) := by
  rw [compactContinuousMapMultOpCLM_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, continuousMapLiftZeroAtInftyLI_symm_apply,
    multOpCLM_apply, CbCentreSOT.ofCompact_apply, continuousMapLiftZeroAtInftyLI_apply]

/-- The multiplication semigroup `(exp (t • compactContinuousMapMultOpCLM φ))_{t ≥ 0}` on
`C(K, E)` is operator-norm continuous. -/
theorem continuous_exp_compactContinuousMapMultOpCLM (φ : C(K, CentreSOT E)) :
    Continuous fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • compactContinuousMapMultOpCLM φ) := by
  let : CompleteSpace C(K, E) := ComplexBanachLattice.completeSpace C(K, E)
  have hcont : Continuous fun t : ℝ≥0 ↦
      NormedSpace.exp (((t : ℝ) : ℂ) • compactContinuousMapMultOpCLM φ) :=
    (differentiable_exp_smul_const ℂ (compactContinuousMapMultOpCLM φ)).continuous.comp
      (Complex.continuous_ofReal.comp NNReal.continuous_coe)
  simpa only [Complex.coe_smul] using hcont

end CompactBoundedness

section CompactHausdorff

variable {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- On a compact Hausdorff space `K`, the multiplication operator `multOp φ` has full domain
`⊤`. -/
theorem compact_multOp_domain_eq_top (φ : C(K, CentreSOT E)) : (multOp φ).domain = ⊤ := by
  rw [multOp_domain_eq_top_iff]
  obtain ⟨C, _, hC⟩ := (CbCentreSOT.ofCompact φ).bounded
  exact ⟨C, fun x ↦ hC x⟩

/-- On a compact Hausdorff space `K`, `multOp φ` agrees with the bounded multiplication operator
`multOpCLM (CbCentreSOT.ofCompact φ)` on `⊤`. -/
theorem compact_multOp_eq_toPMap (φ : C(K, CentreSOT E)) :
    ((multOpCLM (CbCentreSOT.ofCompact φ) : C₀(K, E) →L[ℂ] C₀(K, E)) :
        C₀(K, E) →ₗ[ℂ] C₀(K, E)).toPMap ⊤ =
      multOp φ :=
  multOpCLM_eq_toPMap (CbCentreSOT.ofCompact φ)

/-- On a compact Hausdorff space `K`, every generated multiplication semigroup
`multSemigroupOp φ` is operator-norm continuous. -/
theorem compact_multSemigroupOp_continuous (φ : C(K, CentreSOT E)) :
    Continuous fun t : ℝ≥0 ↦
      multSemigroupOp φ (pointwiseExp_bdd_of_cb (CbCentreSOT.ofCompact φ)) t :=
  multSemigroupOp_continuous_of_cb (CbCentreSOT.ofCompact φ)

/-- Conjugating `multSemigroupOp` on `C₀(K, E)` recovers `exp (t • compactContinuousMapMultOpCLM φ)`
on `C(K, E)`. -/
theorem exp_compactContinuousMapMultOpCLM_eq (φ : C(K, CentreSOT E)) (t : ℝ≥0) :
    NormedSpace.exp ((t : ℝ) • compactContinuousMapMultOpCLM φ) =
      (continuousMapLiftZeroAtInftyLI
          (K := K) (E := E)).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((multSemigroupOp φ (pointwiseExp_bdd_of_cb (CbCentreSOT.ofCompact φ)) t).comp
          (continuousMapLiftZeroAtInftyLI
            (K := K) (E := E)).toLinearIsometry.toContinuousLinearMap) := by
  let : CompleteSpace C(K, E) := ComplexBanachLattice.completeSpace C(K, E)
  let : CompleteSpace C₀(K, E) := ComplexBanachLattice.completeSpace C₀(K, E)
  let +nondep : NormedAlgebra ℚ (C(K, E) →L[ℂ] C(K, E)) := NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (C₀(K, E) →L[ℂ] C₀(K, E)) := NormedAlgebra.restrictScalars ℚ ℂ _
  let e := continuousMapLiftZeroAtInftyLI (K := K) (E := E)
  let conj : (C₀(K, E) →L[ℂ] C₀(K, E)) →+* (C(K, E) →L[ℂ] C(K, E)) :=
    { toFun A :=
        e.symm.toLinearIsometry.toContinuousLinearMap.comp
          (A.comp e.toLinearIsometry.toContinuousLinearMap)
      map_one' := by
        ext s x
        simp [ContinuousLinearMap.one_def]
      map_mul' A B := by
        ext s x
        simp [mul_apply_eq_comp]
      map_zero' := by
        ext s x
        simp
      map_add' A B := by
        ext s x
        simp }
  have hconj_cont : Continuous conj := by
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε, hε, fun {B} hBA ↦ ?_⟩
    rw [dist_eq_norm] at hBA ⊢
    have hle : ‖conj B - conj A‖ ≤ ‖B - A‖ := by
      rw [← map_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (B - A)) fun s ↦ ?_
      change ‖e.symm ((B - A) (e s))‖ ≤ ‖B - A‖ * ‖s‖
      rw [e.symm.norm_map]
      calc ‖(B - A) (e s)‖ ≤ ‖B - A‖ * ‖e s‖ := (B - A).le_opNorm (e s)
        _ = ‖B - A‖ * ‖s‖ := by rw [e.norm_map]
    exact hle.trans_lt hBA
  have harg : (t : ℝ) • compactContinuousMapMultOpCLM φ =
      conj ((t : ℝ) • multOpCLM (CbCentreSOT.ofCompact φ)) := by
    ext s x
    dsimp only [conj, e]
    simp
  have hexp := NormedSpace.map_exp conj hconj_cont
    ((t : ℝ) • multOpCLM (CbCentreSOT.ofCompact φ))
  have hm := multSemigroupOp_eq_exp_of_cb (CbCentreSOT.ofCompact φ)
    (pointwiseExp_bdd_of_cb (CbCentreSOT.ofCompact φ)) t
  rw [harg, ← hexp, ← hm]
  rfl

end CompactHausdorff

/-! ### Example (ii): Unbounded Scalar Multiplication Operators (`sec:exm` (ii)) -/

section UnboundedScalar

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Pointwise action of the multiplication semigroup induced by `q I_E`:
`T_{q I_E}(t) s x = exp(t q(x)) s(x)`. -/
theorem multSemigroupOp_scalarCentreMap_apply (q : C(Ω, ℂ))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) (s : C₀(Ω, E)) (x : Ω) :
    multSemigroupOp (scalarCentreMap (E := E) q) ht t s x =
      Complex.exp ((t : ℝ) * q x) • s x := by
  rw [multSemigroupOp_apply, exp_scalarCentreMap_apply, smul_apply, ContinuousLinearMap.id_apply]

/-- The complex generator of `multSemigroup (scalarCentreMap q) ht` is `multOp (scalarCentreMap q)`.
-/
theorem multSemigroup_scalarCentreMap_complexGenerator_eq (q : C(Ω, ℂ))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖)) :
    (multSemigroup (scalarCentreMap (E := E) q) ht).complexGenerator
        (multSemigroup_isComplexLinear (scalarCentreMap q) ht) =
      multOp (scalarCentreMap q) :=
  multSemigroup_complexGenerator_eq (scalarCentreMap q) ht

end UnboundedScalar

section ScalarResolventAux

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma spectrum_smul_id [Nontrivial E] (c : ℂ) :
    spectrum ℂ (c • ContinuousLinearMap.id ℂ E) = {c} := by
  ext μ
  rw [spectrum.mem_iff, Set.mem_singleton_iff]
  have hid : algebraMap ℂ (E →L[ℂ] E) μ - c • ContinuousLinearMap.id ℂ E =
      (μ - c) • ContinuousLinearMap.id ℂ E := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, sub_smul]
  rw [hid]
  constructor
  · intro hnot
    by_contra hne
    have hsub : μ - c ≠ 0 := sub_ne_zero.mpr hne
    apply hnot
    refine ⟨⟨(μ - c) • ContinuousLinearMap.id ℂ E, (μ - c)⁻¹ • ContinuousLinearMap.id ℂ E,
      ?_, ?_⟩, rfl⟩
    · ext z
      simp only [mul_apply_eq_comp, ContinuousLinearMap.one_def, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hsub, one_smul]
    · ext z
      simp only [mul_apply_eq_comp, ContinuousLinearMap.one_def, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hsub, one_smul]
  · rintro rfl hunit
    rw [sub_self, zero_smul, isUnit_zero_iff] at hunit
    exact zero_ne_one hunit

private lemma norm_resolvent_smul_id [Nontrivial E] (c μ : ℂ) (hne : μ ≠ c) :
    ‖_root_.resolvent (c • ContinuousLinearMap.id ℂ E) μ‖ = (dist μ c)⁻¹ := by
  have hsub : μ - c ≠ 0 := sub_ne_zero.mpr hne
  let u : (E →L[ℂ] E)ˣ :=
    { val := (μ - c) • ContinuousLinearMap.id ℂ E
      inv := (μ - c)⁻¹ • ContinuousLinearMap.id ℂ E
      val_inv := by
        ext z
        simp only [mul_apply_eq_comp, ContinuousLinearMap.one_def, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hsub, one_smul]
      inv_val := by
        ext z
        simp only [mul_apply_eq_comp, ContinuousLinearMap.one_def, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hsub, one_smul] }
  have hu : algebraMap ℂ (E →L[ℂ] E) μ - c • ContinuousLinearMap.id ℂ E = u := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, ← sub_smul]
  have hres : _root_.resolvent (c • ContinuousLinearMap.id ℂ E) μ =
      (μ - c)⁻¹ • ContinuousLinearMap.id ℂ E := by
    rw [_root_.resolvent, hu, Ring.inverse_unit]
    rfl
  rw [hres, norm_smul, norm_inv, ContinuousLinearMap.norm_id, mul_one, dist_eq_norm]

end ScalarResolventAux

section UnboundedScalarSpectrumNorm

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- For nontrivial `E`, the spectrum of `multOp (scalarCentreMap q)` equals the closure
`closure (Set.range q)`. -/
theorem spectrum_multOp_scalarCentreMap [Nontrivial E] (q : C(Ω, ℂ)) :
    (multOp (scalarCentreMap (E := E) q)).spectrum = closure (Set.range q) := by
  rw [spectrum_multOp_eq]
  ext μ
  simp only [Set.mem_ofPred_eq, scalarCentreMap_apply]
  constructor
  · rintro (⟨x, hx⟩ | hnotbdd)
    · rw [spectrum_smul_id, Set.mem_singleton_iff] at hx
      exact subset_closure ⟨x, hx.symm⟩
    · by_contra hnotmem
      have hex : ∃ ε > 0, ∀ y ∈ Set.range q, ε ≤ dist μ y := by
        by_contra! hle
        exact hnotmem (Metric.mem_closure_iff.mpr hle)
      obtain ⟨ε, hε, hdist⟩ := hex
      apply hnotbdd
      refine ⟨ε⁻¹, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hdx : ε ≤ dist μ (q x) := hdist (q x) (Set.mem_range_self x)
      have hne : μ ≠ q x := fun heq ↦ by
        rw [heq, dist_self] at hdx
        linarith
      rw [norm_resolvent_smul_id (E := E) (q x) μ hne]
      exact inv_anti₀ hε hdx
  · intro hmem
    by_cases hrange : μ ∈ Set.range q
    · obtain ⟨x, hx⟩ := hrange
      exact Or.inl ⟨x, by rw [spectrum_smul_id, Set.mem_singleton_iff, hx]⟩
    · right
      rintro ⟨C, hC⟩
      have hne : ∀ x : Ω, μ ≠ q x := fun x heq ↦ hrange ⟨x, heq.symm⟩
      have hC1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      obtain ⟨_, ⟨x, rfl⟩, hdx⟩ := Metric.mem_closure_iff.mp hmem (max C 1)⁻¹ (inv_pos.mpr hC1)
      have hpos : 0 < dist μ (q x) := dist_pos.mpr (hne x)
      have hlt : max C 1 < (dist μ (q x))⁻¹ := by
        have hlt' := (inv_lt_inv₀ (inv_pos.mpr hC1) hpos).mpr hdx
        rwa [inv_inv] at hlt'
      have hbound : (dist μ (q x))⁻¹ ≤ C := by
        rw [← norm_resolvent_smul_id (E := E) (q x) μ (hne x)]
        exact hC (Set.mem_range_self x)
      linarith [le_max_left C 1]

/-- For nonempty `Ω` and nontrivial `E`, `‖T_{q I_E}(t)‖ = exp ((sup_{x ∈ Ω} Re q(x)) * t)`. -/
theorem norm_multSemigroupOp_scalarCentreMap_eq [Nonempty Ω] [Nontrivial E] (q : C(Ω, ℂ))
    (hre : BddAbove (Set.range fun x : Ω ↦ (q x).re))
    (ht : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun x : Ω ↦
        ‖NormedSpace.exp (t₀ • ((scalarCentreMap (E := E) q x).toCentre : E →L[ℂ] E))‖))
    (t : ℝ≥0) :
    ‖multSemigroupOp (scalarCentreMap (E := E) q) ht t‖ =
      Real.exp ((⨆ x : Ω, (q x).re) * (t : ℝ)) := by
  rw [norm_multSemigroupOp_scalarCentreMap q hre ht t, mul_comm]

end UnboundedScalarSpectrumNorm

section NatNegWitness

/-- Concrete unbounded scalar function `n ↦ -(n : ℂ)` on `ℕ` with nonpositive real part. -/
def natNegScalarMap : C(ℕ, ℂ) where
  toFun (n : ℕ) := -(n : ℂ)
  continuous_toFun := continuous_of_discreteTopology

lemma natNegScalarMap_def : (natNegScalarMap : ℕ → ℂ) = fun n : ℕ ↦ -(n : ℂ) := (rfl)

@[simp]
theorem natNegScalarMap_apply (n : ℕ) : natNegScalarMap n = -(n : ℂ) := (rfl)

/-- `natNegScalarMap` is unbounded in norm on `ℕ`. -/
theorem natNegScalarMap_unbounded :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖natNegScalarMap n‖) := by
  rintro ⟨C, hC⟩
  let n : ℕ := Nat.floor (max C 0) + 1
  have hn : max C 0 < (n : ℝ) := by
    push_cast [n]
    exact Nat.lt_floor_add_one (max C 0)
  have hle : (n : ℝ) ≤ C := by
    have h := hC (Set.mem_range_self n)
    simpa only [natNegScalarMap_apply, norm_neg, Complex.norm_natCast] using h
  linarith [le_max_left C 0]

/-- The real part of `natNegScalarMap` is bounded above by `0`. -/
theorem natNegScalarMap_bddAbove_re :
    BddAbove (Set.range fun n : ℕ ↦ (natNegScalarMap n).re) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [natNegScalarMap_apply]

/-- The supremum of the real part of `natNegScalarMap` on `ℕ` is `0`. -/
theorem iSup_natNegScalarMap_re : (⨆ n : ℕ, (natNegScalarMap n).re) = 0 := by
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · simp [natNegScalarMap_apply]
  · refine le_ciSup_of_le natNegScalarMap_bddAbove_re 0 ?_
    simp [natNegScalarMap_apply]

/-- For nontrivial `E`, the multiplication semigroup generated by `n ↦ -(n : ℂ) • I_E` is
contractive with operator norm `1` for every `t ≥ 0`. -/
theorem norm_multSemigroupOp_natNegScalarMap {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ComplexBanachLattice E] [Nontrivial E] (t : ℝ≥0) :
    ‖multSemigroupOp (scalarCentreMap (E := E) natNegScalarMap)
        (scalarCentreMap_bdd_exp_of_bddAbove_re (E := E) natNegScalarMap
          natNegScalarMap_bddAbove_re) t‖ = 1 := by
  rw [norm_multSemigroupOp_scalarCentreMap_eq natNegScalarMap natNegScalarMap_bddAbove_re,
    iSup_natNegScalarMap_re, zero_mul, Real.exp_zero]

/-- Spectrum of the multiplication operator induced by `natNegScalarMap` on `C₀(ℕ, E)`. -/
theorem spectrum_multOp_natNegScalarMap {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ComplexBanachLattice E] [Nontrivial E] :
    (multOp (scalarCentreMap (E := E) natNegScalarMap)).spectrum =
      closure (Set.range fun n : ℕ ↦ -(n : ℂ)) :=
  spectrum_multOp_scalarCentreMap natNegScalarMap

end NatNegWitness

/-! ### Example (iii): Diagonal `2 × 2` Multiplication Semigroup on `c₀(ℂ²)` (`sec:exm` (iii)) -/

section Diag2

/-- The `2 × 2` complex diagonal operator `(z₀, z₁) ↦ (a z₀, b z₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def diag2Op (a b : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun z := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a * z 0 else b * z 1
      map_add' z w := by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' c z := by
        ext i
        fin_cases i <;> (simp [smul_eq_mul]; ring) }
  have hmax : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
  L.mkContinuous (max ‖a‖ ‖b‖) fun z ↦ by
    have hle : ∀ i : Fin 2, ‖L z i‖ ≤ ‖(max ‖a‖ ‖b‖) • z i‖ := fun i ↦ by
      by_cases hi : i = 0
      · subst hi
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
          norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]
        exact mul_le_mul_of_nonneg_right (le_max_left ‖a‖ ‖b‖) (norm_nonneg (z 0))
      · have hi1 : i = 1 := by omega
        subst hi1
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, one_ne_zero, ↓reduceIte,
          norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]
        exact mul_le_mul_of_nonneg_right (le_max_right ‖a‖ ‖b‖) (norm_nonneg (z 1))
    calc ‖L z‖ ≤ ‖(max ‖a‖ ‖b‖) • z‖ := PiLp.norm_mono hle
      _ = max ‖a‖ ‖b‖ * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]

lemma diag2Op_def (a b : ℂ) :
    diag2Op a b =
      ({ toFun := fun z ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a * z 0 else b * z 1
         map_add' := fun z w ↦ by ext i; fin_cases i <;> simp [mul_add]
         map_smul' := fun c z ↦ by
           ext i; fin_cases i <;> (simp [smul_eq_mul]; ring) } :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).mkContinuous (max ‖a‖ ‖b‖)
        (fun z ↦ by
          have hmax : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
          refine (PiLp.norm_mono (y := (max ‖a‖ ‖b‖) • z) fun i ↦ ?_).trans_eq ?_
          · by_cases hi : i = 0
            · subst hi
              simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
                norm_mul, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]
              exact mul_le_mul_of_nonneg_right (le_max_left ‖a‖ ‖b‖) (norm_nonneg (z 0))
            · have hi1 : i = 1 := by omega
              subst hi1
              simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, one_ne_zero,
                ↓reduceIte, norm_mul, PiLp.smul_apply, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg hmax]
              exact mul_le_mul_of_nonneg_right (le_max_right ‖a‖ ‖b‖) (norm_nonneg (z 1))
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmax]) :=
  (rfl)

@[simp]
theorem diag2Op_apply_zero (a b : ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    diag2Op a b z 0 = a * z 0 :=
  (rfl)

@[simp]
theorem diag2Op_apply_one (a b : ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    diag2Op a b z 1 = b * z 1 :=
  (rfl)

/-- Every `diag2Op a b` lies in `Centre (EuclideanSpace ℂ (Fin 2))`. -/
theorem diag2Op_mem_centre (a b : ℂ) : diag2Op a b ∈ Centre (EuclideanSpace ℂ (Fin 2)) := by
  rw [mem_centre_iff, isCentralOperator_def]
  refine ⟨max ‖a‖ ‖b‖, le_trans (norm_nonneg a) (le_max_left _ _), fun z i ↦ ?_⟩
  change WithLp.ofLp (modulus (diag2Op a b z)) i ≤
    WithLp.ofLp ((max ‖a‖ ‖b‖) • modulus z) i
  rw [PiLp.complex_modulus_apply, PiLp.smul_apply, PiLp.complex_modulus_apply, smul_eq_mul]
  change ‖diag2Op a b z i‖ ≤ max ‖a‖ ‖b‖ * ‖z i‖
  fin_cases i
  · change ‖diag2Op a b z 0‖ ≤ max ‖a‖ ‖b‖ * ‖z 0‖
    rw [diag2Op_apply_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ‖a‖ ‖b‖) (norm_nonneg _)
  · change ‖diag2Op a b z 1‖ ≤ max ‖a‖ ‖b‖ * ‖z 1‖
    rw [diag2Op_apply_one, norm_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ‖a‖ ‖b‖) (norm_nonneg _)

/-- `diag2Op a b` bundled in `Centre (EuclideanSpace ℂ (Fin 2))`. -/
def diag2Centre (a b : ℂ) : Centre (EuclideanSpace ℂ (Fin 2)) :=
  ⟨diag2Op a b, diag2Op_mem_centre a b⟩

@[simp]
theorem coe_diag2Centre (a b : ℂ) :
    (diag2Centre a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = diag2Op a b :=
  (rfl)

private lemma diag2Op_pow (a b : ℂ) (k : ℕ) : (diag2Op a b) ^ k = diag2Op (a ^ k) (b ^ k) := by
  induction k with
  | zero =>
    ext z i
    fin_cases i
    · change (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z 0 =
        diag2Op (a ^ 0) (b ^ 0) z 0
      simp
    · change (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z 1 =
        diag2Op (a ^ 0) (b ^ 0) z 1
      simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext z i
    fin_cases i
    · change diag2Op (a ^ k) (b ^ k) (diag2Op a b z) 0 = diag2Op (a ^ (k + 1)) (b ^ (k + 1)) z 0
      simp only [diag2Op_apply_zero, pow_succ]
      ring
    · change diag2Op (a ^ k) (b ^ k) (diag2Op a b z) 1 = diag2Op (a ^ (k + 1)) (b ^ (k + 1)) z 1
      simp only [diag2Op_apply_one, pow_succ]
      ring

/-- Exponentiating `diag2Op a b` exponentiates the two diagonal entries. -/
theorem exp_diag2Op (a b : ℂ) :
    NormedSpace.exp (diag2Op a b) = diag2Op (Complex.exp a) (Complex.exp b) := by
  let +nondep : NormedAlgebra ℚ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  ext z i
  let evalCoord : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) z)
  have hsum : Summable fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k :=
    NormedSpace.expSeries_summable' (diag2Op a b)
  rw [NormedSpace.exp_eq_tsum ℂ]
  change evalCoord (∑' k : ℕ, (Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k) = diag2Op _ _ z i
  rw [evalCoord.map_tsum hsum]
  fin_cases i
  · have hterm : (fun k : ℕ ↦ evalCoord ((Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k)) =
        fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • a ^ k) * z 0 := by
      ext k
      change ((Nat.factorial k : ℂ)⁻¹ • ((diag2Op a b) ^ k) z) 0 = _
      simp only [diag2Op_pow, PiLp.smul_apply, diag2Op_apply_zero, smul_eq_mul, mul_assoc]
    change ∑' k : ℕ, evalCoord ((Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k) =
      diag2Op (Complex.exp a) (Complex.exp b) z 0
    rw [hterm, diag2Op_apply_zero, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hsumC : Summable fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • a ^ k :=
      NormedSpace.expSeries_summable' a
    exact hsumC.tsum_mul_right (z 0)
  · have hterm : (fun k : ℕ ↦ evalCoord ((Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k)) =
        fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • b ^ k) * z 1 := by
      ext k
      change ((Nat.factorial k : ℂ)⁻¹ • ((diag2Op a b) ^ k) z) 1 = _
      simp only [diag2Op_pow, PiLp.smul_apply, diag2Op_apply_one, smul_eq_mul, mul_assoc]
    change ∑' k : ℕ, evalCoord ((Nat.factorial k : ℂ)⁻¹ • (diag2Op a b) ^ k) =
      diag2Op (Complex.exp a) (Complex.exp b) z 1
    rw [hterm, diag2Op_apply_one, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hsumC : Summable fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • b ^ k :=
      NormedSpace.expSeries_summable' b
    exact hsumC.tsum_mul_right (z 1)

private lemma real_smul_diag2Op (r : ℝ) (a b : ℂ) :
    r • diag2Op a b = diag2Op ((r : ℂ) * a) ((r : ℂ) * b) := by
  ext z i
  fin_cases i
  · change (r • diag2Op a b) z 0 = diag2Op ((r : ℂ) * a) ((r : ℂ) * b) z 0
    simp [Complex.real_smul, mul_assoc]
  · change (r • diag2Op a b) z 1 = diag2Op ((r : ℂ) * a) ((r : ℂ) * b) z 1
    simp [Complex.real_smul, mul_assoc]

/-- Sequence `n ↦ diag(φ₁ n, φ₂ n)` in `C(ℕ, CentreSOT (EuclideanSpace ℂ (Fin 2)))`. -/
def diag2SeqMap (φ₁ φ₂ : ℕ → ℂ) : C(ℕ, CentreSOT (EuclideanSpace ℂ (Fin 2))) where
  toFun n := CentreSOT.ofCentre (diag2Centre (φ₁ n) (φ₂ n))
  continuous_toFun := continuous_of_discreteTopology

lemma diag2SeqMap_def (φ₁ φ₂ : ℕ → ℂ) :
    (diag2SeqMap φ₁ φ₂ : ℕ → CentreSOT (EuclideanSpace ℂ (Fin 2))) =
      fun n ↦ CentreSOT.ofCentre (diag2Centre (φ₁ n) (φ₂ n)) :=
  (rfl)

@[simp]
theorem diag2SeqMap_apply (φ₁ φ₂ : ℕ → ℂ) (n : ℕ) :
    ((diag2SeqMap φ₁ φ₂ n).toCentre :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diag2Op (φ₁ n) (φ₂ n) :=
  (rfl)

/-- Componentwise action of `multOp (diag2SeqMap φ₁ φ₂)` on
`c₀(ℂ²) = C₀(ℕ, EuclideanSpace ℂ (Fin 2))`. -/
theorem multOp_diag2SeqMap_apply (φ₁ φ₂ : ℕ → ℂ) (s : (multOp (diag2SeqMap φ₁ φ₂)).domain)
    (n : ℕ) :
    ((multOp (diag2SeqMap φ₁ φ₂) s) n) 0 = φ₁ n * (s : C₀(ℕ, EuclideanSpace ℂ (Fin 2))) n 0 ∧
      ((multOp (diag2SeqMap φ₁ φ₂) s) n) 1 =
        φ₂ n * (s : C₀(ℕ, EuclideanSpace ℂ (Fin 2))) n 1 := by
  constructor
  · rw [multOp_apply, diag2SeqMap_apply, diag2Op_apply_zero]
  · rw [multOp_apply, diag2SeqMap_apply, diag2Op_apply_one]

/-- The unbounded diagonal multiplication sequence `n ↦ diag(in, -n²)` on `c₀(ℂ²)`. -/
def diag2ExampleSeq : C(ℕ, CentreSOT (EuclideanSpace ℂ (Fin 2))) :=
  diag2SeqMap (fun n : ℕ ↦ Complex.I * (n : ℂ)) (fun n : ℕ ↦ -((n : ℂ) ^ 2))

lemma diag2ExampleSeq_def :
    diag2ExampleSeq =
      diag2SeqMap (fun n : ℕ ↦ Complex.I * (n : ℂ)) (fun n : ℕ ↦ -((n : ℂ) ^ 2)) :=
  (rfl)

@[simp]
theorem diag2ExampleSeq_apply (n : ℕ) :
    ((diag2ExampleSeq n).toCentre :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2)) :=
  (rfl)

/-- The pointwise exponentials of `diag2ExampleSeq` are uniformly norm-bounded at `t₀ = 1` by `1`.
-/
theorem diag2ExampleSeq_bdd_exp :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove (Set.range fun n : ℕ ↦
        ‖NormedSpace.exp (t₀ • ((diag2ExampleSeq n).toCentre :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖) := by
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [one_smul, diag2ExampleSeq_apply, exp_diag2Op]
  have h1 : ‖Complex.exp (Complex.I * (n : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-((n : ℂ) ^ 2))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    simp only [neg_nonpos]
    norm_cast
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  refine PiLp.norm_mono fun i ↦ ?_
  fin_cases i
  · change ‖diag2Op (Complex.exp (Complex.I * (n : ℂ))) (Complex.exp (-((n : ℂ) ^ 2))) z 0‖ ≤
      ‖z 0‖
    rw [diag2Op_apply_zero, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · change ‖diag2Op (Complex.exp (Complex.I * (n : ℂ))) (Complex.exp (-((n : ℂ) ^ 2))) z 1‖ ≤
      ‖z 1‖
    rw [diag2Op_apply_one, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- First coordinate of the diagonal semigroup `(T(t) s)_n 0 = exp(i n t) s_n 0`. -/
theorem diag2Example_semigroup_apply_zero (t : ℝ≥0)
    (s : C₀(ℕ, EuclideanSpace ℂ (Fin 2))) (n : ℕ) :
    ((multSemigroupOp diag2ExampleSeq diag2ExampleSeq_bdd_exp t s) n) 0 =
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (s n) 0 := by
  rw [multSemigroupOp_apply, diag2ExampleSeq_apply, real_smul_diag2Op, exp_diag2Op,
    diag2Op_apply_zero]
  ring_nf

/-- Second coordinate of the diagonal semigroup `(T(t) s)_n 1 = exp(-n² t) s_n 1`. -/
theorem diag2Example_semigroup_apply_one (t : ℝ≥0)
    (s : C₀(ℕ, EuclideanSpace ℂ (Fin 2))) (n : ℕ) :
    ((multSemigroupOp diag2ExampleSeq diag2ExampleSeq_bdd_exp t s) n) 1 =
      Complex.exp (-((n : ℂ) ^ 2) * (t : ℂ)) * (s n) 1 := by
  rw [multSemigroupOp_apply, diag2ExampleSeq_apply, real_smul_diag2Op, exp_diag2Op,
    diag2Op_apply_one]
  ring_nf

/-- The complex generator of the diagonal semigroup on `c₀(ℂ²)` is `multOp diag2ExampleSeq`. -/
theorem diag2Example_complexGenerator_eq :
    (multSemigroup diag2ExampleSeq diag2ExampleSeq_bdd_exp).complexGenerator
        (multSemigroup_isComplexLinear diag2ExampleSeq diag2ExampleSeq_bdd_exp) =
      multOp diag2ExampleSeq :=
  multSemigroup_complexGenerator_eq diag2ExampleSeq diag2ExampleSeq_bdd_exp

/-- `diag2ExampleSeq` is unbounded in operator norm on `ℕ`. -/
theorem diag2ExampleSeq_unbounded :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖((diag2ExampleSeq n).toCentre :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) := by
  rintro ⟨C, hC⟩
  let n : ℕ := Nat.floor (max C 0) + 1
  have hn : max C 0 < (n : ℝ) := by
    push_cast [n]
    exact Nat.lt_floor_add_one (max C 0)
  let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hle : (n : ℝ) ≤ ‖((diag2ExampleSeq n).toCentre :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
    have h0 : ‖diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2)) e₀‖ ≤
        ‖diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2))‖ := by
      simpa only [he₀, mul_one] using
        (diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2))).le_opNorm e₀
    have hnorm : (n : ℝ) ≤ ‖diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2)) e₀‖ := by
      have hcoord : (n : ℝ) = ‖diag2Op (Complex.I * (n : ℂ)) (-((n : ℂ) ^ 2)) e₀ 0‖ := by
        simp [e₀, diag2Op_apply_zero]
      rw [hcoord]
      exact PiLp.norm_apply_le _ 0
    exact hnorm.trans h0
  have hbound : ‖((diag2ExampleSeq n).toCentre :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ C :=
    hC (Set.mem_range_self n)
  linarith [le_max_left C 0]

end Diag2

/-! ### Example (iv): Finite-Block Diagonal Multiplication Operators on `Eᵐ` (`sec:exm` (iv)) -/

section FiniteBlocks

variable (m : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Canonical isometric identification `C(Fin m, E) ≃ₗᵢ[ℂ] (Fin m → E)` on a finite discrete
compact space `Fin m`. -/
def continuousMapFinEquiv : C(Fin m, E) ≃ₗᵢ[ℂ] (Fin m → E) :=
  (continuousMapLiftZeroAtInftyLI (K := Fin m) (E := E)).trans
    (ZeroAtInftyContinuousMap.equivFunOnFintype ℂ E)

lemma continuousMapFinEquiv_def :
    continuousMapFinEquiv m E =
      (continuousMapLiftZeroAtInftyLI (K := Fin m) (E := E)).trans
        (ZeroAtInftyContinuousMap.equivFunOnFintype ℂ E) :=
  (rfl)

@[simp]
theorem continuousMapFinEquiv_apply (f : C(Fin m, E)) :
    continuousMapFinEquiv m E f = ⇑f := by
  ext j
  rw [continuousMapFinEquiv_def]
  simp

@[simp]
theorem coe_continuousMapFinEquiv_symm (g : Fin m → E) :
    ⇑((continuousMapFinEquiv m E).symm g) = g := by
  ext j
  rw [continuousMapFinEquiv_def]
  simp

end FiniteBlocks

section FiniteBlockAux

variable {m : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def diagBlockCLMOf (T : Fin m → E →L[ℂ] E) : (Fin m → E) →L[ℂ] (Fin m → E) :=
  let L : (Fin m → E) →ₗ[ℂ] (Fin m → E) :=
    { toFun s j := T j (s j)
      map_add' s₁ s₂ := funext fun j ↦ map_add (T j) (s₁ j) (s₂ j)
      map_smul' c s := funext fun j ↦ map_smul (T j) c (s j) }
  let C : ℝ := ((Finset.univ.sup fun j : Fin m ↦ ‖T j‖₊ : ℝ≥0) : ℝ)
  L.mkContinuous C fun s ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg s))).mpr fun j ↦ by
      have hj : ‖T j‖ ≤ C := by
        exact_mod_cast Finset.le_sup (f := fun k : Fin m ↦ ‖T k‖₊) (Finset.mem_univ j)
      calc ‖L s j‖ = ‖T j (s j)‖ := rfl
        _ ≤ ‖T j‖ * ‖s j‖ := (T j).le_opNorm (s j)
        _ ≤ C * ‖s‖ := mul_le_mul hj (norm_le_pi_norm s j) (norm_nonneg _) (NNReal.coe_nonneg _)

private lemma diagBlockCLMOf_apply (T : Fin m → E →L[ℂ] E) (s : Fin m → E) (j : Fin m) :
    diagBlockCLMOf T s j = T j (s j) :=
  rfl

private lemma diagBlockCLMOf_pow (T : Fin m → E →L[ℂ] E) (k : ℕ) :
    (diagBlockCLMOf T) ^ k = diagBlockCLMOf fun j ↦ (T j) ^ k := by
  induction k with
  | zero =>
    ext s j
    simp [ContinuousLinearMap.one_def, diagBlockCLMOf_apply]
  | succ k ih =>
    rw [pow_succ, ih]
    ext s j
    simp [pow_succ, diagBlockCLMOf_apply, mul_apply_eq_comp]

end FiniteBlockAux

section FiniteBlockDiag

variable {m : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- View an `m`-tuple `φ : Fin m → CentreSOT E` as a continuous map `C(Fin m, CentreSOT E)`. -/
def diagBlockMap (φ : Fin m → CentreSOT E) : C(Fin m, CentreSOT E) where
  toFun := φ
  continuous_toFun := continuous_of_discreteTopology

lemma diagBlockMap_def (φ : Fin m → CentreSOT E) : (diagBlockMap φ : Fin m → CentreSOT E) = φ :=
  (rfl)

@[simp]
theorem diagBlockMap_apply (φ : Fin m → CentreSOT E) (j : Fin m) : diagBlockMap φ j = φ j :=
  (rfl)

/-- Diagonal block operator `A_φ = diag(φ₀, ..., φ_{m-1})` acting on `Fin m → E`. -/
def diagBlockOp (φ : Fin m → CentreSOT E) : (Fin m → E) →L[ℂ] (Fin m → E) :=
  diagBlockCLMOf fun j ↦ ((φ j).toCentre : E →L[ℂ] E)

lemma diagBlockOp_coe (φ : Fin m → CentreSOT E) :
    ⇑(diagBlockOp φ) = fun s j ↦ ((φ j).toCentre : E →L[ℂ] E) (s j) :=
  (rfl)

@[simp]
theorem diagBlockOp_apply (φ : Fin m → CentreSOT E) (s : Fin m → E) (j : Fin m) :
    diagBlockOp φ s j = ((φ j).toCentre : E →L[ℂ] E) (s j) :=
  (rfl)

/-- Every finite diagonal block operator `diagBlockOp φ` lies in `Centre (Fin m → E)`. -/
theorem diagBlockOp_mem_centre (φ : Fin m → CentreSOT E) : diagBlockOp φ ∈ Centre (Fin m → E) := by
  rw [mem_centre_iff, isCentralOperator_def]
  let C : ℝ := ((Finset.univ.sup fun j : Fin m ↦ ‖((φ j).toCentre : E →L[ℂ] E)‖₊ : ℝ≥0) : ℝ)
  refine ⟨C, NNReal.coe_nonneg _, fun s j ↦ ?_⟩
  rw [Pi.complex_modulus_apply, Pi.smul_apply, Pi.complex_modulus_apply, diagBlockOp_apply]
  have hj : ‖((φ j).toCentre : E →L[ℂ] E)‖ ≤ C := by
    exact_mod_cast Finset.le_sup
      (f := fun k : Fin m ↦ ‖((φ k).toCentre : E →L[ℂ] E)‖₊) (Finset.mem_univ j)
  exact (modulus_apply_le_opNorm_smul (φ j).toCentre (s j)).trans
    (smul_le_smul_of_nonneg_right hj (modulus_nonneg (s j)))

/-- Under `C₀(Fin m, E) ≃ₗᵢ[ℂ] (Fin m → E)`, `diagBlockOp φ` is conjugate to
`multOpCLM (CbCentreSOT.ofCompact (diagBlockMap φ))`. -/
theorem diagBlockOp_eq_conj_multOpCLM (φ : Fin m → CentreSOT E) :
    diagBlockOp φ =
      (ZeroAtInftyContinuousMap.equivFunOnFintype ℂ E).toLinearIsometry.toContinuousLinearMap.comp
        ((multOpCLM (CbCentreSOT.ofCompact (diagBlockMap φ))).comp
          (ZeroAtInftyContinuousMap.equivFunOnFintype
            ℂ E).symm.toLinearIsometry.toContinuousLinearMap) := by
  ext s j
  simp

/-- Under `C(Fin m, E) ≃ₗᵢ[ℂ] (Fin m → E)`, `diagBlockOp φ` is conjugate to
`compactContinuousMapMultOpCLM (diagBlockMap φ)`. -/
theorem diagBlockOp_eq_conj_compactMultOp (φ : Fin m → CentreSOT E) :
    diagBlockOp φ =
      (continuousMapFinEquiv m E).toLinearIsometry.toContinuousLinearMap.comp
        ((compactContinuousMapMultOpCLM (diagBlockMap φ)).comp
          (continuousMapFinEquiv m E).symm.toLinearIsometry.toContinuousLinearMap) := by
  ext s j
  simp

/-- The exponential semigroup `(exp (t • diagBlockOp φ))_{t ≥ 0}` acts blockwise by
`exp (t • φ j)` on each coordinate. -/
theorem exp_diagBlockOp_apply (φ : Fin m → CentreSOT E) (t : ℝ≥0) (s : Fin m → E) (j : Fin m) :
    NormedSpace.exp ((t : ℝ) • diagBlockOp φ) s j =
      NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) (s j) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  let +nondep : NormedAlgebra ℚ ((Fin m → E) →L[ℂ] (Fin m → E)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hsmul : (t : ℝ) • diagBlockOp φ =
      diagBlockCLMOf fun k ↦ (t : ℝ) • ((φ k).toCentre : E →L[ℂ] E) := by
    ext v k
    simp [diagBlockCLMOf_apply]
  let evalLeft : ((Fin m → E) →L[ℂ] (Fin m → E)) →L[ℂ] E :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℂ (Fin m → E) s)
  let evalRight : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (s j)
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  have hsumL : Summable fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • diagBlockOp φ) ^ n :=
    NormedSpace.expSeries_summable' _
  have hsumR : Summable fun n : ℕ ↦
      (Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) ^ n :=
    NormedSpace.expSeries_summable' _
  have hL : evalLeft (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • diagBlockOp φ) ^ n) =
      ∑' n : ℕ, evalLeft ((Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • diagBlockOp φ) ^ n) :=
    evalLeft.map_tsum hsumL
  have hR : evalRight
        (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) ^ n) =
      ∑' n : ℕ, evalRight
        ((Nat.factorial n : ℂ)⁻¹ • ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) ^ n) :=
    evalRight.map_tsum hsumR
  change evalLeft _ = evalRight _
  rw [hL, hR]
  congr 1 with n
  simp only [evalLeft, evalRight, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
    smul_apply, Pi.smul_apply, hsmul, diagBlockCLMOf_pow, diagBlockCLMOf_apply]

/-- Matrix-diagonal identity `exp (t • diagBlockOp φ) = diagBlockOp (fun j ↦ exp (t • φ j))`. -/
theorem exp_diagBlockOp_eq_diagBlockOp (φ : Fin m → CentreSOT E) (t : ℝ≥0) :
    NormedSpace.exp ((t : ℝ) • diagBlockOp φ) =
      diagBlockOp fun j ↦ CentreSOT.ofCentre
        ⟨NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)),
          exp_mem_centre (CentreSOT.smul_mem_centre (t : ℝ) (φ j).toCentre)⟩ := by
  ext s j
  rw [exp_diagBlockOp_apply, diagBlockOp_apply]
  rfl

/-- Operator-norm continuity of `(exp (t • diagBlockOp φ))_{t ≥ 0}` on `Fin m → E`. -/
theorem continuous_exp_diagBlockOp (φ : Fin m → CentreSOT E) :
    Continuous fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • diagBlockOp φ) := by
  let : CompleteSpace E := ComplexBanachLattice.completeSpace E
  have hcont : Continuous fun t : ℝ≥0 ↦
      NormedSpace.exp (((t : ℝ) : ℂ) • diagBlockOp φ) :=
    (differentiable_exp_smul_const ℂ (diagBlockOp φ)).continuous.comp
      (Complex.continuous_ofReal.comp NNReal.continuous_coe)
  simpa only [Complex.coe_smul] using hcont

private lemma mem_resolventSet_diagBlockOp_iff (φ : Fin m → CentreSOT E) (μ : ℂ) :
    μ ∈ _root_.resolventSet ℂ (diagBlockOp φ) ↔
      ∀ j : Fin m, μ ∈ _root_.resolventSet ℂ ((φ j).toCentre : E →L[ℂ] E) := by
  constructor
  · intro hμ j
    have hu : IsUnit (algebraMap ℂ ((Fin m → E) →L[ℂ] (Fin m → E)) μ - diagBlockOp φ) :=
      spectrum.mem_resolventSet_iff.mp hμ
    let S := _root_.resolvent (diagBlockOp φ) μ
    let Rj : E →L[ℂ] E :=
      ((ContinuousLinearMap.proj j).comp S).comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin m ↦ E) j)
    refine spectrum.mem_resolventSet_of_left_right_inverse (b := Rj) (c := Rj) ?_ ?_
    · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
      ext z
      have hmul : (algebraMap ℂ ((Fin m → E) →L[ℂ] (Fin m → E)) μ - diagBlockOp φ) * S = 1 := by
        dsimp only [S]
        rw [spectrum.resolvent_eq hu]
        exact hu.unit.mul_inv
      have hcoord := congrFun (DFunLike.congr_fun hmul (ContinuousLinearMap.single ℂ
        (fun _ : Fin m ↦ E) j z)) j
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, smul_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, diagBlockOp_apply,
        ContinuousLinearMap.single_apply, Pi.single_eq_same, ContinuousLinearMap.proj_apply,
        Rj, S] using hcoord
    · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
      ext z
      have hmul : S * (algebraMap ℂ ((Fin m → E) →L[ℂ] (Fin m → E)) μ - diagBlockOp φ) = 1 := by
        dsimp only [S]
        rw [spectrum.resolvent_eq hu]
        exact hu.unit.inv_mul
      have hsingle : (algebraMap ℂ ((Fin m → E) →L[ℂ] (Fin m → E)) μ - diagBlockOp φ)
            (ContinuousLinearMap.single ℂ (fun _ : Fin m ↦ E) j z) =
          ContinuousLinearMap.single ℂ (fun _ : Fin m ↦ E) j
            ((algebraMap ℂ (E →L[ℂ] E) μ - ((φ j).toCentre : E →L[ℂ] E)) z) := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
        · simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, hk]
      have hcoord := congrFun (DFunLike.congr_fun hmul (ContinuousLinearMap.single ℂ
        (fun _ : Fin m ↦ E) j z)) j
      rw [mul_apply_eq_comp] at hcoord
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Rj]
      rw [← hsingle, hcoord]
      simp [ContinuousLinearMap.one_def]
  · intro hμ
    let R : (Fin m → E) →L[ℂ] (Fin m → E) :=
      diagBlockCLMOf fun j ↦ _root_.resolvent ((φ j).toCentre : E →L[ℂ] E) μ
    refine spectrum.mem_resolventSet_of_left_right_inverse (b := R) (c := R) ?_ ?_
    · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
      ext s j
      have huj : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - ((φ j).toCentre : E →L[ℂ] E)) :=
        spectrum.mem_resolventSet_iff.mp (hμ j)
      have hmul : (algebraMap ℂ (E →L[ℂ] E) μ - ((φ j).toCentre : E →L[ℂ] E)) *
          _root_.resolvent ((φ j).toCentre : E →L[ℂ] E) μ = 1 := by
        rw [spectrum.resolvent_eq huj]
        exact huj.unit.mul_inv
      have hs := DFunLike.congr_fun hmul (s j)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, smul_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, diagBlockOp_apply,
        diagBlockCLMOf_apply, R] using hs
    · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
      ext s j
      have huj : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - ((φ j).toCentre : E →L[ℂ] E)) :=
        spectrum.mem_resolventSet_iff.mp (hμ j)
      have hmul : _root_.resolvent ((φ j).toCentre : E →L[ℂ] E) μ *
          (algebraMap ℂ (E →L[ℂ] E) μ - ((φ j).toCentre : E →L[ℂ] E)) = 1 := by
        rw [spectrum.resolvent_eq huj]
        exact huj.unit.inv_mul
      have hs := DFunLike.congr_fun hmul (s j)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, smul_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, diagBlockOp_apply,
        diagBlockCLMOf_apply, R] using hs

/-- The spectrum of `diagBlockOp φ` is the union of the spectra of its diagonal entries. -/
theorem spectrum_diagBlockOp (φ : Fin m → CentreSOT E) :
    spectrum ℂ (diagBlockOp φ) = ⋃ j : Fin m, spectrum ℂ ((φ j).toCentre : E →L[ℂ] E) := by
  ext μ
  simp only [Set.mem_iUnion]
  change μ ∉ _root_.resolventSet ℂ (diagBlockOp φ) ↔
    ∃ j : Fin m, μ ∉ _root_.resolventSet ℂ ((φ j).toCentre : E →L[ℂ] E)
  rw [mem_resolventSet_diagBlockOp_iff]
  push Not
  rfl

/-- The operator norm of `exp (t • diagBlockOp φ)` is the supremum of `‖exp (t • φ j)‖`. -/
theorem norm_exp_diagBlockOp_eq_iSup (φ : Fin m → CentreSOT E) (t : ℝ≥0) :
    ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ)‖ =
      ⨆ j : Fin m, ‖NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E))‖ := by
  let f : Fin m → ℝ := fun k ↦ ‖NormedSpace.exp ((t : ℝ) • ((φ k).toCentre : E →L[ℂ] E))‖
  change ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ)‖ = ⨆ j : Fin m, f j
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun s ↦ ?_
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg s))).mpr fun j ↦ ?_
    rw [exp_diagBlockOp_apply]
    have hsup : f j ≤ ⨆ k : Fin m, f k := le_ciSup (Set.finite_range f).bddAbove j
    calc ‖NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) (s j)‖
        ≤ f j * ‖s j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (⨆ k : Fin m, f k) * ‖s‖ :=
          mul_le_mul hsup (norm_le_pi_norm s j) (norm_nonneg _)
            (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [iSup_of_empty', Real.sSup_empty]
      exact norm_nonneg _
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      refine ciSup_le fun j ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      let s : Fin m → E := Pi.single j z
      have hs_norm : ‖s‖ = ‖z‖ := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun k ↦ ?_) ?_
        · by_cases hk : k = j
          · subst hk; simp [s]
          · simp [s, hk]
        · simpa [s] using norm_le_pi_norm s j
      calc ‖NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E)) z‖
          = ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ) s j‖ := by
            simp [s, exp_diagBlockOp_apply]
        _ ≤ ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ) s‖ := norm_le_pi_norm _ j
        _ ≤ ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ)‖ * ‖s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ)‖ * ‖z‖ := by rw [hs_norm]

/-- For `m ≠ 0`, the operator norm of `exp (t • diagBlockOp φ)` equals the finite maximum
`Finset.univ.sup'` of `‖exp (t • φ j)‖`. -/
theorem norm_exp_diagBlockOp_eq_sup' [NeZero m] (φ : Fin m → CentreSOT E) (t : ℝ≥0) :
    ‖NormedSpace.exp ((t : ℝ) • diagBlockOp φ)‖ =
      Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin m ↦ ‖NormedSpace.exp ((t : ℝ) • ((φ j).toCentre : E →L[ℂ] E))‖ := by
  let f : Fin m → ℝ := fun k ↦ ‖NormedSpace.exp ((t : ℝ) • ((φ k).toCentre : E →L[ℂ] E))‖
  rw [norm_exp_diagBlockOp_eq_iSup]
  change (⨆ j : Fin m, f j) = Finset.univ.sup' Finset.univ_nonempty f
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun j ↦ Finset.le_sup' f (Finset.mem_univ j)
  · exact Finset.sup'_le _ _ fun j _ ↦ le_ciSup (Set.finite_range f).bddAbove j

end FiniteBlockDiag

end Papers.arxiv_2510_03607
