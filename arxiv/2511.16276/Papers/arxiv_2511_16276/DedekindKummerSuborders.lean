module

/- Source paper attribution (adapted work):
   Authors: Bernhard Heim and Johann Stumpenhusen.
   Title: "On the Detection of Non-Roots of D'Arcais Polynomials", arXiv:2511.16276 (v1),
   https://arxiv.org/abs/2511.16276 (DOI: https://doi.org/10.1007/s40993-026-00705-6).
   Copyright © 2025 Bernhard Heim and Johann Stumpenhusen, retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source preprint. No endorsement by the original authors is implied. -/

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import TauCeti.NumberTheory.NumberField.Index.Basic

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# The Dedekind--Kummer Theorem and Indices of Monogenic Suborders

Algebraic number theory preliminaries and suborder index evaluations for Sections 2.1, 2.2, and
3.2 of Heim and Stumpenhusen (`arXiv:2511.16276v1`): basis-change determinant indices,
$\mathbb{Q}(\alpha)$ and $\kappa_\alpha = [\mathcal{O}_{\mathbb{Q}(\alpha)} : \mathbb{Z}[\alpha]]$,
the Dedekind--Kummer theorem, cyclotomic inertia and ramification, $\omega_D \in \mathbb{C}$,
minimal polynomials of $ai+b$ and $a\omega_D+b$, and $\kappa_{a\zeta_m+b}, \kappa_{a\omega_D+b}$.

## Main declarations

- `Papers.«arxiv-2511.16276».exists_matrix_det_natAbs_eq_index`,
  `Papers.«arxiv-2511.16276».exists_matrix_det_natAbs_eq_index_of_finrank`,
  `Papers.«arxiv-2511.16276».det_natAbs_eq_index_of_basis_eq`.
- `Papers.«arxiv-2511.16276».algIntSubfield`, `Papers.«arxiv-2511.16276».mem_algIntSubfield_self`,
  `Papers.«arxiv-2511.16276».algIntPrimitive`, `Papers.«arxiv-2511.16276».algIntIndex`,
  `Papers.«arxiv-2511.16276».algIntIndex_pos`, `Papers.«arxiv-2511.16276».algIntIndex_intCast`,
  `Papers.«arxiv-2511.16276».algIntIndex_eq_index_of_algHom`,
  `Papers.«arxiv-2511.16276».algIntIndex_add_intCast`.
- `Papers.«arxiv-2511.16276».not_dvd_exponent_algIntPrimitive`,
  `Papers.«arxiv-2511.16276».dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».minpoly_int_eq_minpoly_algIntPrimitive`,
  `Papers.«arxiv-2511.16276».minpoly_rat_eq_map_minpoly_int`,
  `Papers.«arxiv-2511.16276».map_minpoly_int_eq_prod_monicFactorsMod`,
  `Papers.«arxiv-2511.16276».dedekindKummerSuborderEquiv_symm_apply_eq_span`,
  `Papers.«arxiv-2511.16276».span_natCast_eq_prod_primesOver_pow_ramificationIdx`,
  `Papers.«arxiv-2511.16276».span_natCast_eq_prod_monicFactorsMod`,
  `Papers.«arxiv-2511.16276».ramificationIdx_eq_multiplicity_dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».inertiaDeg_eq_degree_dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».card_quotient_eq_pow_inertiaDeg`,
  `Papers.«arxiv-2511.16276».splits_map_minpoly_int_iff_forall_inertiaDeg_eq_one`.
- `Papers.«arxiv-2511.16276».adjoin_zeta_eq_top`,
  `Papers.«arxiv-2511.16276».inertiaDegIn_cyclotomicField_eq_orderOf`,
  `Papers.«arxiv-2511.16276».one_le_inertiaDegIn_cyclotomicField`,
  `Papers.«arxiv-2511.16276».pow_inertiaDegIn_cyclotomicField_modeq_one`,
  `Papers.«arxiv-2511.16276».inertiaDegIn_cyclotomicField_le_of_pow_modeq_one`,
  `Papers.«arxiv-2511.16276».ramificationIdxIn_two_cyclotomicField_six`,
  `Papers.«arxiv-2511.16276».one_lt_ramificationIdxIn_cyclotomicField_iff`,
  `Papers.«arxiv-2511.16276».one_lt_ramificationIdxIn_cyclotomicField_iff_of_ne_two`.
- `Papers.«arxiv-2511.16276».complexSqrtInt`, `Papers.«arxiv-2511.16276».quadraticOmega`,
  `Papers.«arxiv-2511.16276».not_isSquare_of_squarefree`,
  `Papers.«arxiv-2511.16276».not_isSquare_ratCast_of_squarefree`,
  `Papers.«arxiv-2511.16276».isIntegral_quadraticOmega`,
  `Papers.«arxiv-2511.16276».isIntegral_mul_quadraticOmega_add`,
  `Papers.«arxiv-2511.16276».isIntegral_mul_zeta_add`,
  `Papers.«arxiv-2511.16276».minpoly_int_mul_I_add`,
  `Papers.«arxiv-2511.16276».minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one`,
  `Papers.«arxiv-2511.16276».minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_zeta_add`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_quadraticOmega_add`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_zeta_add_ite`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_quadraticOmega_add_ite`,
  `Papers.«arxiv-2511.16276».algIntIndex_zero_mul_zeta_ne`,
  `Papers.«arxiv-2511.16276».algIntIndex_zero_mul_quadraticOmega_ne`,
  `Papers.«arxiv-2511.16276».not_dvd_exponent_zeta_add_mul`,
  `Papers.«arxiv-2511.16276».not_dvd_algIntIndex_zeta_add_mul`,
  `Papers.«arxiv-2511.16276».nonvacuity_dedekindKummer_gaussian_five`,
  `Papers.«arxiv-2511.16276».nonvacuity_not_dvd_algIntIndex_zeta_add_mul`.

## Source correspondence

- `arXiv:2511.16276v1`, §1.3, lines 267--271: `Papers.«arxiv-2511.16276».complexSqrtInt`,
  `Papers.«arxiv-2511.16276».quadraticOmega`.
- `arXiv:2511.16276v1`, §2.1, lines 316, 319--336 (`\label{thm:DedekindKummer}`):
  `Papers.«arxiv-2511.16276».algIntSubfield`, `Papers.«arxiv-2511.16276».algIntPrimitive`,
  `Papers.«arxiv-2511.16276».algIntIndex`,
  `Papers.«arxiv-2511.16276».dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».map_minpoly_int_eq_prod_monicFactorsMod`,
  `Papers.«arxiv-2511.16276».span_natCast_eq_prod_primesOver_pow_ramificationIdx`,
  `Papers.«arxiv-2511.16276».span_natCast_eq_prod_monicFactorsMod`,
  `Papers.«arxiv-2511.16276».dedekindKummerSuborderEquiv_symm_apply_eq_span`,
  `Papers.«arxiv-2511.16276».ramificationIdx_eq_multiplicity_dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».inertiaDeg_eq_degree_dedekindKummerSuborderEquiv`,
  `Papers.«arxiv-2511.16276».card_quotient_eq_pow_inertiaDeg`,
  `Papers.«arxiv-2511.16276».splits_map_minpoly_int_iff_forall_inertiaDeg_eq_one`,
  `Papers.«arxiv-2511.16276».adjoin_zeta_eq_top`,
  `Papers.«arxiv-2511.16276».one_le_inertiaDegIn_cyclotomicField`,
  `Papers.«arxiv-2511.16276».pow_inertiaDegIn_cyclotomicField_modeq_one`,
  `Papers.«arxiv-2511.16276».inertiaDegIn_cyclotomicField_le_of_pow_modeq_one`,
  `Papers.«arxiv-2511.16276».ramificationIdxIn_two_cyclotomicField_six`,
  `Papers.«arxiv-2511.16276».one_lt_ramificationIdxIn_cyclotomicField_iff`,
  `Papers.«arxiv-2511.16276».one_lt_ramificationIdxIn_cyclotomicField_iff_of_ne_two`,
  `Papers.«arxiv-2511.16276».nonvacuity_dedekindKummer_gaussian_five`.
- `arXiv:2511.16276v1`, §2.2, lines 342--355 (`\label{lem:IndexIsDetOfMatrix}`):
  `Papers.«arxiv-2511.16276».exists_matrix_det_natAbs_eq_index`,
  `Papers.«arxiv-2511.16276».exists_matrix_det_natAbs_eq_index_of_finrank`,
  `Papers.«arxiv-2511.16276».det_natAbs_eq_index_of_basis_eq`.
- `arXiv:2511.16276v1`, §3.2, lines 440--465 (`\label{lem:IndexOfaZeta_mAndaOmega_D}`) and
  line 502: `Papers.«arxiv-2511.16276».minpoly_int_mul_I_add`,
  `Papers.«arxiv-2511.16276».minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one`,
  `Papers.«arxiv-2511.16276».minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_zeta_add`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_quadraticOmega_add`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_zeta_add_ite`,
  `Papers.«arxiv-2511.16276».algIntIndex_mul_quadraticOmega_add_ite`,
  `Papers.«arxiv-2511.16276».not_dvd_exponent_zeta_add_mul`,
  `Papers.«arxiv-2511.16276».not_dvd_algIntIndex_zeta_add_mul`,
  `Papers.«arxiv-2511.16276».nonvacuity_not_dvd_algIntIndex_zeta_add_mul`.

## Formalization notes

- **Section 2.1, line 336 (`arXiv:2511.16276v1`, `paper.tex:336`)**: At $p = 2, m = 6$, $2 \mid 6$
  while the ramification index in $\mathbb{Q}(\zeta_6)$ is $1$
  (`Papers.«arxiv-2511.16276».ramificationIdxIn_two_cyclotomicField_six`); the sharp criterion is
  $p \mid m \wedge (p = 2 \to 4 \mid m)$
  (`Papers.«arxiv-2511.16276».one_lt_ramificationIdxIn_cyclotomicField_iff`).
- **Section 3.2, Lemma 3.3 (`arXiv:2511.16276v1`, `\label{lem:IndexOfaZeta_mAndaOmega_D}`,
  `paper.tex:440--453`)**: At $a = 0$, $\kappa_b = 1 \neq 0$
  (`Papers.«arxiv-2511.16276».algIntIndex_zero_mul_zeta_ne`,
  `Papers.«arxiv-2511.16276».algIntIndex_zero_mul_quadraticOmega_ne`), so $a \neq 0$ is required.
-/

public section

namespace Papers.arxiv_2511_16276

open Polynomial Ideal UniqueFactorizationMonoid NumberField
open scoped Matrix NumberField

section SubmoduleIndex

/-- If $b_A$ is a $\mathbb{Z}$-basis of $A$, $b_B$ is a $\mathbb{Z}$-basis of $B \subseteq A$ of
rank $k$, and $b_B(i) = \sum_j M_{i,j} b_A(j)$, then $|\det(M)| = [A : B]$. -/
theorem det_natAbs_eq_index_of_basis_eq {A : Type*} [AddCommGroup A] {k : ℕ}
    {B : Submodule ℤ A} (bA : Module.Basis (Fin k) ℤ A) (bB : Module.Basis (Fin k) ℤ B)
    {M : Matrix (Fin k) (Fin k) ℤ} (hM : ∀ i : Fin k, (bB i : A) = ∑ j : Fin k, M i j • bA j) :
    M.det.natAbs = B.toAddSubgroup.index := by
  have hEq : Mᵀ = bA.toMatrix ((↑) ∘ bB) := by
    ext j i; rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Function.comp_apply, hM i]
    simp [Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq']
  calc
    M.det.natAbs = Mᵀ.det.natAbs := by rw [Matrix.det_transpose]
    _ = (bA.det ((↑) ∘ bB)).natAbs := by rw [hEq, ← Module.Basis.det_apply]
    _ = B.toAddSubgroup.index := (AddSubgroup.index_eq_natAbs_det bA B.toAddSubgroup bB).symm

/-- Given rank-$k$ $\mathbb{Z}$-bases $b_A$ of $A$ and $b_B$ of $B \subseteq A$, there exists
$M \in \mathbb{Z}^{k \times k}$ with $b_B(i) = \sum_j M_{i,j} b_A(j)$ and $|\det(M)| = [A : B]$. -/
theorem exists_matrix_det_natAbs_eq_index {A : Type*} [AddCommGroup A] {k : ℕ}
    (B : Submodule ℤ A) (bA : Module.Basis (Fin k) ℤ A) (bB : Module.Basis (Fin k) ℤ B) :
    ∃ M : Matrix (Fin k) (Fin k) ℤ,
      (∀ i : Fin k, (bB i : A) = ∑ j : Fin k, M i j • bA j) ∧
        M.det.natAbs = B.toAddSubgroup.index := by
  have hsum : ∀ i : Fin k, (bB i : A) = ∑ j : Fin k, (bA.toMatrix ((↑) ∘ bB))ᵀ i j • bA j :=
    fun i ↦ by simp [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  exact ⟨(bA.toMatrix ((↑) ∘ bB))ᵀ, hsum, det_natAbs_eq_index_of_basis_eq bA bB hsum⟩

/-- Given a rank-$k$ $\mathbb{Z}$-basis $b_A$ of $A$ and a submodule $B \subseteq A$ of rank
$k$, there exist a $\mathbb{Z}$-basis $b_B$ of $B$ and $M \in \mathbb{Z}^{k \times k}$ with
$b_B(i) = \sum_j M_{i,j} b_A(j)$ and $|\det(M)| = [A : B]$. -/
theorem exists_matrix_det_natAbs_eq_index_of_finrank {A : Type*} [AddCommGroup A] {k : ℕ}
    (B : Submodule ℤ A) (bA : Module.Basis (Fin k) ℤ A) (hk : Module.finrank ℤ B = k) :
    ∃ M : Matrix (Fin k) (Fin k) ℤ, ∃ bB : Module.Basis (Fin k) ℤ B,
      (∀ i : Fin k, (bB i : A) = ∑ j : Fin k, M i j • bA j) ∧
        M.det.natAbs = B.toAddSubgroup.index := by
  have : Module.Free ℤ A := Module.Free.of_basis bA
  have : Module.Finite ℤ A := Module.Finite.of_basis bA
  let bB : Module.Basis (Fin k) ℤ B :=
    (Module.Free.chooseBasis ℤ B).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hk]))
  obtain ⟨M, hM, hdet⟩ := exists_matrix_det_natAbs_eq_index B bA bB
  exact ⟨M, bB, hM, hdet⟩

end SubmoduleIndex

section SuborderIndex

variable {L : Type*} [Field L] [CharZero L]

/-- The subfield $\mathbb{Q}(\alpha) \subseteq L$ generated over $\mathbb{Q}$ by $\alpha$. -/
noncomputable def algIntSubfield (α : L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ {α}

/-- Definitional unfolding of `Papers.«arxiv-2511.16276».algIntSubfield`. -/
theorem algIntSubfield_def (α : L) : algIntSubfield α = IntermediateField.adjoin ℚ {α} := by rfl

/-- Membership of $\alpha$ in $\mathbb{Q}(\alpha)$. -/
theorem mem_algIntSubfield_self (α : L) : α ∈ algIntSubfield α := by
  rw [algIntSubfield_def]; exact IntermediateField.mem_adjoin_simple_self ℚ α

/-- Finite-dimensionality of $\mathbb{Q}(\alpha)$ over $\mathbb{Q}$ for integral $\alpha$. -/
scoped instance instFiniteDimensionalAlgIntSubfield (α : L) [h : Fact (IsIntegral ℤ α)] :
    FiniteDimensional ℚ (algIntSubfield α) :=
  IntermediateField.adjoin.finiteDimensional (h.out.tower_top (A := ℚ))

/-- Number field structure on $\mathbb{Q}(\alpha)$ for integral $\alpha$. -/
scoped instance instNumberFieldAlgIntSubfield (α : L) [Fact (IsIntegral ℤ α)] :
    NumberField (algIntSubfield α) where

/-- An algebraic integer $\alpha \in L$ packaged as an integral primitive element of
$\mathbb{Q}(\alpha)$. -/
noncomputable def algIntPrimitive (α : L) [h : Fact (IsIntegral ℤ α)] :
    TauCeti.NumberField.IntegralPrimitiveElement (algIntSubfield α) :=
  let αSub : algIntSubfield α := ⟨α, mem_algIntSubfield_self α⟩
  have hαSub : IsIntegral ℤ αSub :=
    (isIntegral_algHom_iff ((algIntSubfield α).val.restrictScalars ℤ)
      (algIntSubfield α).val.injective).mp h.out
  let θSub : 𝓞 (algIntSubfield α) := ⟨αSub, hαSub⟩
  ⟨θSub, by
    have hcoe : (θSub : algIntSubfield α) = αSub := by
      rw [RingOfIntegers.coe_eq_algebraMap]; exact RingOfIntegers.map_mk αSub hαSub
    rw [hcoe, eq_top_iff]; intro x _
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (h.out.tower_top (A := ℚ)).isAlgebraic
    have hx : (x : L) ∈ Algebra.adjoin ℚ ({α} : Set L) := by
      rw [← hsub, IntermediateField.mem_toSubalgebra, ← algIntSubfield_def]; exact x.2
    refine Algebra.adjoin_induction (p := fun y _ ↦ ∀ hy : y ∈ algIntSubfield α,
        (⟨y, hy⟩ : algIntSubfield α) ∈
          Algebra.adjoin ℚ ({αSub} : Set (algIntSubfield α))) ?_ ?_ ?_ ?_ hx x.2
    · intro y hy _; rw [Set.mem_singleton_iff] at hy; subst hy
      exact Algebra.self_mem_adjoin_singleton ℚ _
    · exact fun q _ ↦ Subalgebra.algebraMap_mem _ q
    · exact fun _ _ _ _ hy hz _ ↦ add_mem
        (hy (by rwa [algIntSubfield_def, ← IntermediateField.mem_toSubalgebra, hsub]))
        (hz (by rwa [algIntSubfield_def, ← IntermediateField.mem_toSubalgebra, hsub]))
    · exact fun _ _ _ _ hy hz _ ↦ mul_mem
        (hy (by rwa [algIntSubfield_def, ← IntermediateField.mem_toSubalgebra, hsub]))
        (hz (by rwa [algIntSubfield_def, ← IntermediateField.mem_toSubalgebra, hsub]))⟩

@[simp] theorem coe_algIntPrimitive_subfield (α : L) [Fact (IsIntegral ℤ α)] :
    ((algIntPrimitive α : 𝓞 (algIntSubfield α)) : algIntSubfield α) =
      ⟨α, mem_algIntSubfield_self α⟩ := by
  rw [RingOfIntegers.coe_eq_algebraMap]; exact RingOfIntegers.map_mk _ _

/-- Coercing `Papers.«arxiv-2511.16276».algIntPrimitive α` to the ambient field `L` recovers `α`.
-/
theorem coe_algIntPrimitive (α : L) [Fact (IsIntegral ℤ α)] :
    (((algIntPrimitive α : 𝓞 (algIntSubfield α)) : algIntSubfield α) : L) = α := by
  rw [coe_algIntPrimitive_subfield]

/-- The suborder index $\kappa_\alpha := [\mathcal{O}_{\mathbb{Q}(\alpha)} : \mathbb{Z}[\alpha]]$.
-/
noncomputable def algIntIndex (α : L) (hα : IsIntegral ℤ α) : ℕ := by
  have : Fact (IsIntegral ℤ α) := ⟨hα⟩; exact (algIntPrimitive α).index

/-- Unfolding `Papers.«arxiv-2511.16276».algIntIndex` to `(algIntPrimitive α).index`. -/
theorem algIntIndex_def (α : L) [Fact (IsIntegral ℤ α)] :
    algIntIndex α Fact.out = (algIntPrimitive α).index := by rfl

/-- Equality of underlying elements yields equality of
`Papers.«arxiv-2511.16276».algIntIndex`. -/
theorem algIntIndex_congr {α β : L} (h : α = β) (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) :
    algIntIndex α hα = algIntIndex β hβ := by subst h; rfl

/-- For any algebraic integer $\alpha \in L$, the index $\kappa_\alpha$ is positive. -/
theorem algIntIndex_pos {α : L} (hα : IsIntegral ℤ α) : 0 < algIntIndex α hα := by
  have : Fact (IsIntegral ℤ α) := ⟨hα⟩; exact (algIntPrimitive α).index_pos

/-- Every rational integer $b \in \mathbb{Z}$ viewed in $L$ has suborder index $\kappa_b = 1$. -/
@[simp] theorem algIntIndex_intCast (b : ℤ) : algIntIndex (b : L) (isIntegral_intCast b) = 1 := by
  have : Fact (IsIntegral ℤ (b : L)) := ⟨isIntegral_intCast b⟩
  have hbot : algIntSubfield (b : L) = ⊥ := by
    rw [algIntSubfield_def, IntermediateField.adjoin_eq_bot_iff, Set.singleton_subset_iff]
    exact IntermediateField.intCast_mem ⊥ b
  have hfin : Module.finrank ℚ (algIntSubfield (b : L)) = 1 := by
    rw [hbot]; exact IntermediateField.finrank_bot
  exact (algIntPrimitive (b : L)).index_eq_one_of_finrank_eq_one hfin

/-- Any $\mathbb{Q}$-algebra homomorphism $\varphi : K \to L$ from a number field $K$ into $L$
preserves the index of an integral primitive element: $\kappa_{\varphi(\theta)} =
[\mathcal{O}_K : \mathbb{Z}[\theta]]$. -/
theorem algIntIndex_eq_index_of_algHom {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) (φ : K →ₐ[ℚ] L)
    (hα : IsIntegral ℤ (φ ((θ : 𝓞 K) : K))) :
    algIntIndex (φ ((θ : 𝓞 K) : K)) hα = θ.index := by
  set α : L := φ ((θ : 𝓞 K) : K); have : Fact (IsIntegral ℤ α) := ⟨hα⟩
  have htop : IntermediateField.adjoin ℚ {((θ : 𝓞 K) : K)} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr θ.2
  have hrange : φ.fieldRange = algIntSubfield α := by
    calc φ.fieldRange = IntermediateField.map φ ⊤ := AlgHom.fieldRange_eq_map φ
      _ = IntermediateField.map φ (IntermediateField.adjoin ℚ {((θ : 𝓞 K) : K)}) := by rw [htop]
      _ = algIntSubfield α := by
        rw [algIntSubfield_def, IntermediateField.adjoin_map, Set.image_singleton]
  let eField : K ≃ₐ[ℚ] algIntSubfield α :=
    (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hrange)
  let eAlg : 𝓞 K ≃ₐ[ℤ] 𝓞 (algIntSubfield α) :=
    AlgEquiv.ofRingEquiv (f := RingOfIntegers.mapRingEquiv eField.toRingEquiv) fun n ↦ by simp
  have heAlg_θ : eAlg θ.1 = (algIntPrimitive α).1 :=
    RingOfIntegers.coe_injective ((algIntSubfield α).val.injective (coe_algIntPrimitive α).symm)
  have hadj : Subalgebra.map eAlg.toAlgHom θ.adjoin = (algIntPrimitive α).adjoin := by
    rw [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
      TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
      AlgHom.map_adjoin_singleton, AlgEquiv.coe_toAlgHom, heAlg_θ]
  let eQuot : θ.Quotient ≃ₗ[ℤ] (algIntPrimitive α).Quotient :=
    Submodule.Quotient.equiv θ.adjoin.toSubmodule (algIntPrimitive α).adjoin.toSubmodule
      eAlg.toLinearEquiv <| by
        ext x; simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe,
          AlgEquiv.toLinearEquiv_apply, ← hadj]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subalgebra.mem_map.mpr ⟨y, hy, hyx⟩, Subalgebra.mem_map.mp⟩
  rw [algIntIndex_def, TauCeti.NumberField.IntegralPrimitiveElement.index_def,
    TauCeti.NumberField.IntegralPrimitiveElement.index_def]
  exact (Nat.card_congr eQuot.toEquiv).symm

/-- Translating $\alpha \in L$ by $b \in \mathbb{Z}$ preserves $\kappa_\alpha$. -/
@[simp] theorem algIntIndex_add_intCast {α : L} (hα : IsIntegral ℤ α) (b : ℤ) :
    algIntIndex (α + (b : L)) (hα.add (isIntegral_intCast b)) = algIntIndex α hα := by
  have : Fact (IsIntegral ℤ α) := ⟨hα⟩
  let θ' := (algIntPrimitive α).addIntCast b
  let φ : algIntSubfield α →ₐ[ℚ] L := (algIntSubfield α).val
  have hφ : φ ((θ' : 𝓞 (algIntSubfield α)) : algIntSubfield α) = α + (b : L) := by
    rw [TauCeti.NumberField.IntegralPrimitiveElement.coe_addIntCast]; simp [φ]
  calc algIntIndex (α + (b : L)) (hα.add (isIntegral_intCast b)) =
      algIntIndex (φ ((θ' : 𝓞 (algIntSubfield α)) : algIntSubfield α))
        (hφ.symm ▸ hα.add (isIntegral_intCast b)) := algIntIndex_congr hφ.symm _ _
    _ = θ'.index := algIntIndex_eq_index_of_algHom θ' φ _
    _ = (algIntPrimitive α).index :=
      TauCeti.NumberField.IntegralPrimitiveElement.index_addIntCast (algIntPrimitive α) b
    _ = algIntIndex α hα := rfl

end SuborderIndex

section DedekindKummer

variable {L : Type*} [Field L] [CharZero L]

/-- Minimal polynomial over $\mathbb{Q}$ as base change of `minpoly ℤ α`. -/
theorem minpoly_rat_eq_map_minpoly_int {α : L} (hα : IsIntegral ℤ α) :
    minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
  minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα

/-- Minimal polynomial of $\alpha \in L$ over $\mathbb{Z}$ agrees with that of its lift. -/
theorem minpoly_int_eq_minpoly_algIntPrimitive (α : L) [Fact (IsIntegral ℤ α)] :
    minpoly ℤ α = minpoly ℤ (algIntPrimitive α).1 := by
  let ι : 𝓞 (algIntSubfield α) →ₐ[ℤ] L :=
    ((algIntSubfield α).val.restrictScalars ℤ).comp
      (IsScalarTower.toAlgHom ℤ (𝓞 (algIntSubfield α)) (algIntSubfield α))
  simpa [show ι (algIntPrimitive α).1 = α from coe_algIntPrimitive α] using
    minpoly.algHom_eq ι ((algIntSubfield α).val.injective.comp RingOfIntegers.coe_injective)
      (algIntPrimitive α).1

/-- Residue cardinality $|\mathcal{O}_{\mathbb{Q}(\alpha)} / \mathfrak{p}| = p^f$. -/
theorem card_quotient_eq_pow_inertiaDeg (α : L) [Fact (IsIntegral ℤ α)] (p : ℕ)
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α))) :
    Nat.card (𝓞 (algIntSubfield α) ⧸ (P.1 : Ideal (𝓞 (algIntSubfield α)))) =
      p ^ (P.1 : Ideal (𝓞 (algIntSubfield α))).inertiaDeg ℤ := by
  have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.pow_inertiaDeg p P.1]

variable {α : L} [Fact (IsIntegral ℤ α)] {p : ℕ} [Fact p.Prime]

/-- If $p \nmid \kappa_\alpha$, then $p$ does not divide the conductor exponent of $\alpha$. -/
theorem not_dvd_exponent_algIntPrimitive (hp : ¬ p ∣ algIntIndex α Fact.out) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent (algIntPrimitive α).1 := by
  rwa [algIntIndex_def, (algIntPrimitive α).dvd_index_iff_dvd_exponent] at hp

variable (α p) in
/-- Reduction modulo $p$ of $m_\alpha(X)$ as product of monic irreducible factors. -/
theorem map_minpoly_int_eq_prod_monicFactorsMod :
    (minpoly ℤ α).map (Int.castRingHom (ZMod p)) =
      ∏ Q ∈ NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p,
        Q ^ multiplicity Q ((minpoly ℤ α).map (Int.castRingHom (ZMod p))) := by
  rw [minpoly_int_eq_minpoly_algIntPrimitive α]
  set f : (ZMod p)[X] := (minpoly ℤ (algIntPrimitive α).1).map (Int.castRingHom (ZMod p))
  have hf_monic : f.Monic := (minpoly.monic (algIntPrimitive α).1.isIntegral).map _
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hprod_monic : (normalizedFactors f).prod.Monic := by
    simpa using monic_multiset_prod_of_monic (normalizedFactors f) id fun Q hQ ↦
      (NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp (Multiset.mem_toFinset.mpr hQ)).2.1
  nth_rw 1 [← eq_of_monic_of_associated hprod_monic hf_monic (prod_normalizedFactors hf0)]
  rw [Finset.prod_multiset_count]
  refine Finset.prod_congr rfl fun Q hQ ↦ ?_
  have hQ_mem := NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mp hQ
  rw [multiplicity_eq_count_normalizedFactors hQ_mem.1, hQ_mem.2.1.normalize_eq_self]

/-- **Dedekind--Kummer bijection** under $p \nmid \kappa_\alpha$. -/
noncomputable def dedekindKummerSuborderEquiv (hp : ¬ p ∣ algIntIndex α Fact.out) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α)) ≃
      NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p :=
  Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_algIntPrimitive hp)

@[simp] theorem dedekindKummerSuborderEquiv_apply (hp : ¬ p ∣ algIntIndex α Fact.out)
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α))) :
    dedekindKummerSuborderEquiv hp P =
      Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_algIntPrimitive hp) P := by rfl

@[simp] theorem dedekindKummerSuborderEquiv_symm_apply (hp : ¬ p ∣ algIntIndex α Fact.out)
    (Q : NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p) :
    (dedekindKummerSuborderEquiv hp).symm Q =
      (Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_algIntPrimitive hp)).symm Q := by
  rfl

/-- Explicit generator ideal $\mathfrak{p}_j = (p, Q(\alpha))$ under $p \nmid \kappa_\alpha$. -/
theorem dedekindKummerSuborderEquiv_symm_apply_eq_span (hp : ¬ p ∣ algIntIndex α Fact.out)
    {Q : ℤ[X]} (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p) :
    ((dedekindKummerSuborderEquiv hp).symm ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩ :
      Ideal (𝓞 (algIntSubfield α))) =
      Ideal.span {(p : 𝓞 (algIntSubfield α)), Polynomial.aeval (algIntPrimitive α).1 Q} :=
  Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (not_dvd_exponent_algIntPrimitive hp) hQ

variable (α p) in
/-- Prime ideal decomposition of $p\mathcal{O}_{\mathbb{Q}(\alpha)}$. -/
theorem span_natCast_eq_prod_primesOver_pow_ramificationIdx :
    Ideal.span {(p : 𝓞 (algIntSubfield α))} =
      ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α)),
        (P.1 : Ideal (𝓞 (algIntSubfield α))) ^
          (P.1 : Ideal (𝓞 (algIntSubfield α))).ramificationIdx ℤ := by
  classical
  have hp_ne : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [NeZero.ne p]
  have hmap_eq : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (algIntSubfield α))) =
      Ideal.span {(p : 𝓞 (algIntSubfield α))} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hI_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (algIntSubfield α))) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hp_ne
  rw [← hmap_eq, ← associated_iff_eq.mp (prod_normalizedFactors hI_ne), Finset.prod_multiset_count]
  refine (Finset.prod_bij (fun P _ ↦ P.1) ?_ ?_ ?_ ?_).symm
  · exact fun P _ ↦ Multiset.mem_toFinset.mpr
      ((Ideal.mem_primesOver_iff_mem_normalizedFactors _ hp_ne).mp P.2)
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · exact fun P hP ↦ ⟨⟨P, (Ideal.mem_primesOver_iff_mem_normalizedFactors _ hp_ne).mpr
      (Multiset.mem_toFinset.mp hP)⟩, Finset.mem_univ _, rfl⟩
  · intro P _; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) P.1 hI_ne]

/-- Ramification index equals factor multiplicity in $m_\alpha(X) \pmod p$ when
$p \nmid \kappa_\alpha$. -/
theorem ramificationIdx_eq_multiplicity_dedekindKummerSuborderEquiv
    (hp : ¬ p ∣ algIntIndex α Fact.out)
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α))) :
    (P.1 : Ideal (𝓞 (algIntSubfield α))).ramificationIdx ℤ =
      multiplicity (dedekindKummerSuborderEquiv hp P : (ZMod p)[X])
        ((minpoly ℤ α).map (Int.castRingHom (ZMod p))) := by
  rw [minpoly_int_eq_minpoly_algIntPrimitive α, dedekindKummerSuborderEquiv_apply]
  exact Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply
    (not_dvd_exponent_algIntPrimitive hp) P

/-- **Dedekind--Kummer prime ideal factorization**: under $p \nmid \kappa_\alpha$, the ideal
$p\mathcal{O}_{\mathbb{Q}(\alpha)}$ factors into prime ideals indexed by the monic irreducible
factors of $m_\alpha(X) \pmod p$ with exponents equal to their multiplicities. -/
theorem span_natCast_eq_prod_monicFactorsMod (hp : ¬ p ∣ algIntIndex α Fact.out) :
    Ideal.span {(p : 𝓞 (algIntSubfield α))} =
      ∏ Q : NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p,
        ((dedekindKummerSuborderEquiv hp).symm Q : Ideal (𝓞 (algIntSubfield α))) ^
          multiplicity (Q : (ZMod p)[X]) ((minpoly ℤ α).map (Int.castRingHom (ZMod p))) := by
  rw [span_natCast_eq_prod_primesOver_pow_ramificationIdx α p]
  refine Fintype.prod_equiv (dedekindKummerSuborderEquiv hp) _ _ fun P ↦ ?_
  rw [Equiv.symm_apply_apply, ramificationIdx_eq_multiplicity_dedekindKummerSuborderEquiv hp P]

/-- Inertia degree equals factor degree in $m_\alpha(X) \pmod p$ when $p \nmid \kappa_\alpha$. -/
theorem inertiaDeg_eq_degree_dedekindKummerSuborderEquiv (hp : ¬ p ∣ algIntIndex α Fact.out)
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α))) :
    ((P.1 : Ideal (𝓞 (algIntSubfield α))).inertiaDeg ℤ : WithBot ℕ) =
      (dedekindKummerSuborderEquiv hp P : (ZMod p)[X]).degree := by
  have hmonic := NumberField.RingOfIntegers.monic_monicFactorsMod (dedekindKummerSuborderEquiv hp P)
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, dedekindKummerSuborderEquiv_apply]
  exact congrArg Nat.cast (Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply
    (not_dvd_exponent_algIntPrimitive hp) P)

/-- **Dedekind--Kummer linear-splitting criterion**: under $p \nmid \kappa_\alpha$,
$m_\alpha(X) \pmod p$ splits over $\mathbb{F}_p$ iff every prime above $p$ has inertia degree $1$.
-/
theorem splits_map_minpoly_int_iff_forall_inertiaDeg_eq_one (hp : ¬ p ∣ algIntIndex α Fact.out) :
    ((minpoly ℤ α).map (Int.castRingHom (ZMod p))).Splits ↔
      ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α)),
        (P.1 : Ideal (𝓞 (algIntSubfield α))).inertiaDeg ℤ = 1 := by
  rw [minpoly_int_eq_minpoly_algIntPrimitive α]
  set f : (ZMod p)[X] := (minpoly ℤ (algIntPrimitive α).1).map (Int.castRingHom (ZMod p))
  have hf0 : f ≠ 0 := ((minpoly.monic (algIntPrimitive α).1.isIntegral).map _).ne_zero
  constructor
  · intro hsp P
    have hQ_nf : (dedekindKummerSuborderEquiv hp P : (ZMod p)[X]) ∈ normalizedFactors f :=
      Multiset.mem_toFinset.mp (dedekindKummerSuborderEquiv hp P).2
    have hdeg1 : (dedekindKummerSuborderEquiv hp P : (ZMod p)[X]).natDegree = 1 :=
      (hsp.of_dvd hf0 (dvd_of_mem_normalizedFactors hQ_nf)).natDegree_eq_one_of_irreducible
        (NumberField.RingOfIntegers.irreducible_monicFactorsMod _)
    rw [dedekindKummerSuborderEquiv_apply] at hdeg1
    rw [Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply
      (not_dvd_exponent_algIntPrimitive hp) P, hdeg1]
  · intro hall
    have hprod_ne : (normalizedFactors f).prod ≠ 0 :=
      Multiset.prod_ne_zero (zero_notMem_normalizedFactors f)
    have hprod_splits : (normalizedFactors f).prod.Splits := by
      refine Submonoid.multiset_prod_mem _ _ fun Q hQ ↦ Splits.of_natDegree_eq_one ?_
      have hQ' : Q ∈ NumberField.RingOfIntegers.monicFactorsMod (algIntPrimitive α).1 p :=
        Multiset.mem_toFinset.mpr hQ
      have hdeg := Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (not_dvd_exponent_algIntPrimitive hp) hQ'
      rw [← dedekindKummerSuborderEquiv_symm_apply hp ⟨Q, hQ'⟩] at hdeg
      exact hdeg.symm.trans (hall ((dedekindKummerSuborderEquiv hp).symm ⟨Q, hQ'⟩))
    exact hprod_splits.of_dvd hprod_ne (prod_normalizedFactors hf0).symm.dvd

end DedekindKummer

section CyclotomicArithmetic

local instance instIsCyclotomicExtensionCyclotomicField (m : ℕ) [NeZero m] :
    IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
  CyclotomicField.isCyclotomicExtension m ℚ

local instance instNumberFieldCyclotomicField (m : ℕ) [NeZero m] :
    NumberField (CyclotomicField m ℚ) :=
  IsCyclotomicExtension.numberField {m} ℚ (CyclotomicField m ℚ)

/-- In an $m$-th cyclotomic extension $K/\mathbb{Q}$ ($m \ge 1$), $\mathcal{O}_K =
\mathbb{Z}[\zeta_m]$. -/
theorem adjoin_zeta_eq_top {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Algebra.adjoin ℤ {hζ.toInteger} = ⊤ := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ

private lemma eq_pow_pred_padicValNat_succ_mul_ordCompl {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    (hpm : p ∣ m) : m = p ^ (padicValNat p m - 1 + 1) * ordCompl[p] m := by
  have hval : padicValNat p m = m.factorization p := by
    rw [Nat.padicValNat_def, Nat.factorization_def m hp.out]
  rw [hval, Nat.sub_add_cancel ((hp.out.dvd_iff_one_le_factorization (NeZero.ne m)).mp hpm)]
  exact (Nat.ordProj_mul_ordCompl_eq_self m p).symm

/-- Inertia degree of $p$ in $\mathbb{Q}(\zeta_m)$ equals $\mathrm{ord}_{m_p}(p)$. -/
theorem inertiaDegIn_cyclotomicField_eq_orderOf (m p : ℕ) [NeZero m] [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField m ℚ)) =
      orderOf (p : ZMod (ordCompl[p] m)) := by
  by_cases hpm : p ∣ m
  · exact IsCyclotomicExtension.Rat.inertiaDegIn_eq m (CyclotomicField m ℚ)
      (eq_pow_pred_padicValNat_succ_mul_ordCompl hpm) (Nat.not_dvd_ordCompl hp.out (NeZero.ne m))
  · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd m hp.out).mpr (Or.inr hpm)]
    exact IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p (CyclotomicField m ℚ) hpm

/-- The inertia degree $f$ of $p$ in $\mathbb{Q}(\zeta_m)$ ($m \ge 1$) satisfies $1 \le f$. -/
theorem one_le_inertiaDegIn_cyclotomicField (m p : ℕ) [NeZero m] [hp : Fact p.Prime] :
    1 ≤ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField m ℚ)) := by
  rw [inertiaDegIn_cyclotomicField_eq_orderOf m p]
  have hcop := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp.out (NeZero.ne m))
  have : NeZero (ordCompl[p] m) := ⟨(Nat.ordCompl_pos p (NeZero.ne m)).ne'⟩
  exact orderOf_pos_iff.mpr (ZMod.unitOfCoprime p hcop).isUnit.isOfFinOrder

/-- Congruence $p^f \equiv 1 \pmod{m_p}$ for the inertia degree $f$ of $p$ in
$\mathbb{Q}(\zeta_m)$. -/
theorem pow_inertiaDegIn_cyclotomicField_modeq_one (m p : ℕ) [NeZero m] [Fact p.Prime] :
    p ^ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField m ℚ)) ≡ 1 [MOD ordCompl[p] m] := by
  rw [inertiaDegIn_cyclotomicField_eq_orderOf m p, ← ZMod.natCast_eq_natCast_iff]; simp

/-- Minimality of the inertia degree $f$ of $p$ in $\mathbb{Q}(\zeta_m)$: $d \ge 1$ and
$p^d \equiv 1 \pmod{m_p}$ imply $f \le d$. -/
theorem inertiaDegIn_cyclotomicField_le_of_pow_modeq_one {m p d : ℕ} [NeZero m] [Fact p.Prime]
    (hd1 : 1 ≤ d) (hd : p ^ d ≡ 1 [MOD ordCompl[p] m]) :
    (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField m ℚ)) ≤ d := by
  rw [inertiaDegIn_cyclotomicField_eq_orderOf m p]
  exact Nat.le_of_dvd hd1 (orderOf_dvd_iff_pow_eq_one.mpr
    (by simpa [← ZMod.natCast_eq_natCast_iff] using hd))

/-- Counterexample at $p = 2, m = 6$: $2 \mid 6$ and $3 \le 6$, yet the ramification index is $1$.
-/
theorem ramificationIdxIn_two_cyclotomicField_six :
    (Ideal.span {(2 : ℤ)}).ramificationIdxIn (𝓞 (CyclotomicField 6 ℚ)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using IsCyclotomicExtension.Rat.ramificationIdxIn_eq 6 (CyclotomicField 6 ℚ)
    (p := 2) (k := 0) (m := 3) rfl (by decide)

/-- **Sharp ramification criterion in cyclotomic fields**: the ramification index of $p$ in
$\mathbb{Q}(\zeta_m)$ exceeds $1$ iff $p \mid m$ and ($p = 2 \to 4 \mid m$). -/
theorem one_lt_ramificationIdxIn_cyclotomicField_iff {m p : ℕ} [NeZero m] [hp : Fact p.Prime] :
    1 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (CyclotomicField m ℚ)) ↔
      p ∣ m ∧ (p = 2 → 4 ∣ m) := by
  by_cases hpm : p ∣ m
  · rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq m (CyclotomicField m ℚ)
      (eq_pow_pred_padicValNat_succ_mul_ordCompl hpm) (Nat.not_dvd_ordCompl hp.out (NeZero.ne m))]
    simp only [hpm, true_and]
    rcases eq_or_ne p 2 with rfl | hp2
    · simp only [forall_const, Nat.reduceSub, mul_one, Nat.one_lt_two_pow_iff]
      have hpos : 1 ≤ multiplicity 2 m :=
        (multiplicity_dvd_iff_le (NeZero.ne m)).mp (by simpa using hpm)
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.padicValNat_def,
        multiplicity_dvd_iff_le (NeZero.ne m)]; omega
    · have hp_gt : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
      have hpow_pos : 1 ≤ p ^ (padicValNat p m - 1) := Nat.one_le_pow _ _ hp.out.pos
      have hsub_gt : 1 < p - 1 := by omega
      exact ⟨fun _ h ↦ (hp2 h).elim, fun _ ↦ by nlinarith⟩
  · rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p (CyclotomicField m ℚ) hpm]
    simp [hpm]

/-- For odd primes $p \neq 2$, $p$ ramifies in $\mathbb{Q}(\zeta_m)$ iff $p \mid m$. -/
theorem one_lt_ramificationIdxIn_cyclotomicField_iff_of_ne_two {m p : ℕ} [NeZero m]
    [Fact p.Prime] (hp2 : p ≠ 2) :
    1 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (CyclotomicField m ℚ)) ↔ p ∣ m := by
  rw [one_lt_ramificationIdxIn_cyclotomicField_iff]; simp [hp2]

end CyclotomicArithmetic

section QuadraticAndSuborders

/-- Canonical square root $\sqrt{D} \in \mathbb{C}$ of $D \in \mathbb{Z}$. -/
noncomputable def complexSqrtInt (D : ℤ) : ℂ :=
  if 0 ≤ D then (Real.sqrt (D : ℝ) : ℂ) else (Real.sqrt (-(D : ℝ)) : ℂ) * Complex.I

/-- Definitional unfolding of `Papers.«arxiv-2511.16276».complexSqrtInt`. -/
theorem complexSqrtInt_def (D : ℤ) :
    complexSqrtInt D =
      if 0 ≤ D then (Real.sqrt (D : ℝ) : ℂ) else (Real.sqrt (-(D : ℝ)) : ℂ) * Complex.I := by
  rfl

/-- For every integer $D \in \mathbb{Z}$, $(\sqrt{D})^2 = D$ in $\mathbb{C}$. -/
@[simp] theorem complexSqrtInt_sq (D : ℤ) : complexSqrtInt D ^ 2 = (D : ℂ) := by
  rw [complexSqrtInt_def]; split_ifs with hD
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hD), Complex.ofReal_intCast]
  · have hneg : (0 : ℝ) ≤ -(D : ℝ) := neg_nonneg.mpr (by exact_mod_cast le_of_not_ge hD)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg, Complex.ofReal_neg,
      Complex.ofReal_intCast]; ring

@[simp] theorem complexSqrtInt_neg_one : complexSqrtInt (-1) = Complex.I := by
  rw [complexSqrtInt_def, ite_eq_right (by decide)]; norm_num

/-- The integral basis generator $\omega_D \in \mathbb{C}$ of $\mathbb{Q}(\sqrt{D})$. -/
noncomputable def quadraticOmega (D : ℤ) : ℂ :=
  if D % 4 = 1 then (1 + complexSqrtInt D) / 2 else complexSqrtInt D

/-- Definitional unfolding of `Papers.«arxiv-2511.16276».quadraticOmega`. -/
theorem quadraticOmega_def (D : ℤ) :
    quadraticOmega D =
      if D % 4 = 1 then (1 + complexSqrtInt D) / 2 else complexSqrtInt D := by rfl

/-- When $D \equiv 1 \pmod 4$, $\omega_D = (1 + \sqrt{D}) / 2$. -/
theorem quadraticOmega_of_emod_four_eq_one {D : ℤ} (hD : D % 4 = 1) :
    quadraticOmega D = (1 + complexSqrtInt D) / 2 := ite_eq_left hD

/-- When $D \not\equiv 1 \pmod 4$, $\omega_D = \sqrt{D}$. -/
theorem quadraticOmega_of_emod_four_ne_one {D : ℤ} (hD : D % 4 ≠ 1) :
    quadraticOmega D = complexSqrtInt D := ite_eq_right hD

@[simp] theorem quadraticOmega_neg_one : quadraticOmega (-1) = Complex.I := by
  rw [quadraticOmega_of_emod_four_ne_one (by decide), complexSqrtInt_neg_one]

/-- Every squarefree $D \in \mathbb{Z} \setminus \{0, 1\}$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_squarefree {D : ℤ} (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hsf : Squarefree D) :
    ¬ IsSquare D := by
  rintro ⟨k, rfl⟩
  by_cases hk0 : k = 0
  · exact hD0 (by simp [hk0])
  · rcases Int.isUnit_iff.mp (hsf k dvd_rfl) with rfl | rfl
    · exact hD1 (mul_one 1)
    · exact hD1 (by norm_num)

/-- Every squarefree $D \in \mathbb{Z} \setminus \{0, 1\}$ is not a square in $\mathbb{Q}$. -/
theorem not_isSquare_ratCast_of_squarefree {D : ℤ} (hD0 : D ≠ 0) (hD1 : D ≠ 1)
    (hsf : Squarefree D) : ¬ IsSquare (D : ℚ) :=
  Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree hD0 hD1 hsf)

/-- For every $D \in \mathbb{Z}$, $\sqrt{D} \in \mathbb{C}$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_complexSqrtInt (D : ℤ) : IsIntegral ℤ (complexSqrtInt D) :=
  IsIntegral.of_pow two_pos (by rw [complexSqrtInt_sq]; exact isIntegral_intCast D)

/-- Instance providing `Fact (IsIntegral ℤ (complexSqrtInt D))`. -/
scoped instance instFactIsIntegralComplexSqrtInt (D : ℤ) :
    Fact (IsIntegral ℤ (complexSqrtInt D)) :=
  ⟨isIntegral_complexSqrtInt D⟩

/-- For every $D \in \mathbb{Z}$, $\omega_D \in \mathbb{C}$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_quadraticOmega (D : ℤ) : IsIntegral ℤ (quadraticOmega D) := by
  by_cases hD : D % 4 = 1
  · rw [quadraticOmega_of_emod_four_eq_one hD]
    exact TauCeti.isIntegral_one_add_div_two_of_sq_eq
      (by rw [complexSqrtInt_sq, algebraMap_int_eq, eq_intCast]) hD
  · rw [quadraticOmega_of_emod_four_ne_one hD]; exact isIntegral_complexSqrtInt D

/-- Integrality of $a \omega_D + b \in \mathbb{C}$ over $\mathbb{Z}$. -/
theorem isIntegral_mul_quadraticOmega_add (D a b : ℤ) :
    IsIntegral ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) :=
  ((isIntegral_intCast a).mul (isIntegral_quadraticOmega D)).add (isIntegral_intCast b)

/-- Instance providing `Fact (IsIntegral ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)))`. -/
scoped instance instFactIsIntegralMulQuadraticOmegaAdd (D a b : ℤ) :
    Fact (IsIntegral ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ))) :=
  ⟨isIntegral_mul_quadraticOmega_add D a b⟩

/-- Integrality of $a \zeta + b$ over $\mathbb{Z}$ for a primitive $m$-th root of unity ($m > 0$).
-/
theorem isIntegral_mul_zeta_add {L : Type*} [Field L] {m : ℕ} (hm : 0 < m) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) (a b : ℤ) : IsIntegral ℤ ((a : L) * ζ + (b : L)) :=
  ((isIntegral_intCast a).mul (hζ.isIntegral hm)).add (isIntegral_intCast b)

private lemma mul_quadraticOmega_add_notMem_range_int {D a : ℤ} (ha : a ≠ 0) (hD0 : D ≠ 0)
    (hD1 : D ≠ 1) (hsf : Squarefree D) (b : ℤ) :
    (a : ℂ) * quadraticOmega D + (b : ℂ) ∉ (algebraMap ℤ ℂ).range := by
  rintro ⟨n, hn⟩; apply not_isSquare_ratCast_of_squarefree hD0 hD1 hsf
  have haℂ : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  set q : ℚ := (n - b : ℚ) / (a : ℚ)
  have hω : quadraticOmega D = (q : ℂ) := by
    have hn' : (a : ℂ) * quadraticOmega D + (b : ℂ) = (n : ℂ) := by
      simpa [algebraMap_int_eq, eq_intCast] using hn.symm
    simp only [q, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast]
    rw [eq_div_iff haℂ]; linear_combination hn'
  by_cases hD4 : D % 4 = 1
  · rw [quadraticOmega_of_emod_four_eq_one hD4] at hω
    have hsqrt : complexSqrtInt D = ((2 * q - 1 : ℚ) : ℂ) := by
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
      linear_combination 2 * hω
    have hsq : (((2 * q - 1) ^ 2 : ℚ) : ℂ) = ((D : ℚ) : ℂ) := by
      rw [Rat.cast_pow, ← hsqrt, complexSqrtInt_sq, Rat.cast_intCast]
    exact ⟨2 * q - 1, by rw [← sq]; exact (Rat.cast_injective hsq).symm⟩
  · rw [quadraticOmega_of_emod_four_ne_one hD4] at hω
    have hsq : ((q ^ 2 : ℚ) : ℂ) = ((D : ℚ) : ℂ) := by
      rw [Rat.cast_pow, ← hω, complexSqrtInt_sq, Rat.cast_intCast]
    exact ⟨q, by rw [← sq]; exact (Rat.cast_injective hsq).symm⟩

private lemma minpoly_mul_quadraticOmega_add_eq {D a : ℤ} (ha : a ≠ 0) (hD0 : D ≠ 0)
    (hD1 : D ≠ 1) (hsf : Squarefree D) (b u v : ℤ) {P : ℤ[X]} (hP : P = X ^ 2 - C u * X + C v)
    (hroot : aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) P = 0) :
    minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) = P := by
  have hmonic : P.Monic := hP ▸ (isMonicOfDegree_sub_add_two (R := ℤ) u v).monic
  have hdeg : P.natDegree = 2 := hP ▸ (isMonicOfDegree_sub_add_two (R := ℤ) u v).natDegree_eq
  have hint := isIntegral_mul_quadraticOmega_add D a b
  have h2le := (minpoly.two_le_natDegree_iff hint).mpr
    (mul_quadraticOmega_add_notMem_range_int ha hD0 hD1 hsf b)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.isIntegrallyClosed_dvd hint hroot) (hdeg ▸ h2le)).symm

/-- Minimal polynomial $m_{a \omega_D + b}(X) = (X - b)^2 - a^2 D$ for $D \not\equiv 1 \pmod 4$. -/
theorem minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one {D a : ℤ} (ha : a ≠ 0)
    (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hsf : Squarefree D) (hD4 : D % 4 ≠ 1) (b : ℤ) :
    minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) = (X - C b) ^ 2 - C (a ^ 2 * D) := by
  refine minpoly_mul_quadraticOmega_add_eq ha hD0 hD1 hsf b (2 * b) (b ^ 2 - a ^ 2 * D)
    (by simp only [map_mul, map_sub, map_pow, map_ofNat]; ring) ?_
  simp only [quadraticOmega_of_emod_four_ne_one hD4, map_sub, map_pow, map_mul, aeval_X,
    eq_intCast, map_intCast]
  linear_combination (a : ℂ) ^ 2 * complexSqrtInt_sq D

/-- Minimal polynomial $m_{a i + b}(X) = (X - b)^2 + a^2$ over $\mathbb{Z}$ for $a \neq 0$. -/
theorem minpoly_int_mul_I_add {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ)) = (X - C b) ^ 2 + C (a ^ 2) := by
  have h := minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one (D := -1) ha
    (by decide) (by decide) isUnit_neg_one.squarefree (by decide) b
  rw [quadraticOmega_neg_one] at h; rw [h, mul_neg_one, map_neg, sub_neg_eq_add]

/-- Minimal polynomial $m_{a \omega_D + b}(X) = (X - b)^2 - a(X - b) + a^2(1 - D)/4$ for
$D \equiv 1 \pmod 4$. -/
theorem minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one {D a : ℤ} (ha : a ≠ 0)
    (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hsf : Squarefree D) (hD4 : D % 4 = 1) (b : ℤ) :
    minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) =
      (X - C b) ^ 2 - C a * (X - C b) + C (a ^ 2 * ((1 - D) / 4)) := by
  set c : ℤ := (1 - D) / 4
  have h4cℂ : (4 : ℂ) * (c : ℂ) = 1 - (D : ℂ) := by exact_mod_cast (show 4 * c = 1 - D by omega)
  refine minpoly_mul_quadraticOmega_add_eq ha hD0 hD1 hsf b (2 * b + a)
    (b ^ 2 + a * b + a ^ 2 * c) (by simp only [map_add, map_mul, map_pow, map_ofNat]; ring) ?_
  simp only [quadraticOmega_of_emod_four_eq_one hD4, map_add, map_sub, map_pow, map_mul, aeval_X,
    eq_intCast, map_intCast]
  linear_combination ((a : ℂ) ^ 2 / 4) * complexSqrtInt_sq D + ((a : ℂ) ^ 2 / 4) * h4cℂ

private lemma minpoly_algIntPrimitive_complexSqrtInt {D : ℤ} (hD0 : D ≠ 0) (hD1 : D ≠ 1)
    (hsf : Squarefree D) : minpoly ℤ (algIntPrimitive (complexSqrtInt D)).1 = X ^ 2 - C D := by
  let K := algIntSubfield (complexSqrtInt D)
  have hx : (((algIntPrimitive (complexSqrtInt D)).1 : K)) ^ 2 = algebraMap ℤ K D :=
    K.val.injective (by simp)
  have hθ : (algIntPrimitive (complexSqrtInt D)).1 = integralSqrt hx := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [algebraMap_integralSqrt, ← RingOfIntegers.coe_eq_algebraMap]
  rw [hθ]; exact minpoly_integralSqrt hx (not_isSquare_ratCast_of_squarefree hD0 hD1 hsf)

private noncomputable def smulIntegralPrimitive {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hθ : Algebra.adjoin ℤ {θ} = (⊤ : Subalgebra ℤ (𝓞 K))) {a : ℤ} (ha : a ≠ 0) :
    TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨a • θ, by
    have hgen := TauCeti.NumberField.adjoin_rat_eq_top_of_adjoin_int_eq_top hθ
    have hcoe : ((a • θ : 𝓞 K) : K) = (θ : K) * algebraMap ℚ K (a : ℚ) := by
      rw [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, eq_ratCast,
        Rat.cast_intCast, mul_comm]
    rw [hcoe, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite ℚ ((θ : K) * algebraMap ℚ K (a : ℚ))),
      IntermediateField.adjoin_simple_mul_algebraMap _ _ (Int.cast_ne_zero.mpr ha),
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite ℚ (θ : K))]
    exact hgen⟩

private lemma index_smulIntegralPrimitive {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hθ : Algebra.adjoin ℤ {θ} = (⊤ : Subalgebra ℤ (𝓞 K))) {a : ℤ} (ha : a ≠ 0) :
    (smulIntegralPrimitive hθ ha).index =
      a.natAbs ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) := by
  set d := Module.finrank ℚ K
  let θ₀ := TauCeti.NumberField.IntegralPrimitiveElement.ofAdjoinEqTop hθ
  let θₐ := smulIntegralPrimitive hθ ha
  let pb := Algebra.adjoin.powerBasis' θ.isIntegral
  let pbₐ := Algebra.adjoin.powerBasis' (a • θ).isIntegral
  have hdim : pb.dim = d := by
    rw [← pb.finrank, ← TauCeti.NumberField.IntegralPrimitiveElement.coe_ofAdjoinEqTop hθ,
      ← TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def, θ₀.finrank_adjoin,
      RingOfIntegers.rank K]
  have hdimₐ : pbₐ.dim = d := by
    rw [← pbₐ.finrank]; have hfin := θₐ.finrank_adjoin
    rwa [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def, RingOfIntegers.rank K] at hfin
  let eTop : Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) ≃ₗ[ℤ] 𝓞 K :=
    (Subalgebra.equivOfEq _ _ hθ).toLinearEquiv.trans Subalgebra.topEquiv.toLinearEquiv
  let eSub : Algebra.adjoin ℤ ({a • θ} : Set (𝓞 K)) ≃ₗ[ℤ] θₐ.adjoin.toSubmodule :=
    (Subalgebra.equivOfEq _ _ θₐ.adjoin_def.symm).toLinearEquiv.trans
      (Subalgebra.toSubmoduleEquiv θₐ.adjoin).symm
  let bA : Module.Basis (Fin d) ℤ (𝓞 K) := (pb.basis.map eTop).reindex (finCongr hdim)
  let bB : Module.Basis (Fin d) ℤ θₐ.adjoin.toSubmodule :=
    (pbₐ.basis.map eSub).reindex (finCongr hdimₐ)
  have hbA : ∀ j : Fin d, bA j = θ ^ (j : ℕ) := fun j ↦ by
    simp only [bA, Module.Basis.coe_reindex, Function.comp_apply, Module.Basis.map_apply]
    rw [PowerBasis.basis_eq_pow]
    change ((pb.gen ^ ((finCongr hdim).symm j : ℕ) : Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) : 𝓞 K) =
      θ ^ (j : ℕ)
    rw [Subalgebra.coe_pow, Algebra.adjoin.powerBasis'_gen]; rfl
  have hbB : ∀ i : Fin d, (bB i : 𝓞 K) = (a • θ) ^ (i : ℕ) := fun i ↦ by
    simp only [bB, Module.Basis.coe_reindex, Function.comp_apply, Module.Basis.map_apply]
    rw [PowerBasis.basis_eq_pow]
    change ((pbₐ.gen ^ ((finCongr hdimₐ).symm i : ℕ) :
      Algebra.adjoin ℤ ({a • θ} : Set (𝓞 K))) : 𝓞 K) = (a • θ) ^ (i : ℕ)
    rw [Subalgebra.coe_pow, Algebra.adjoin.powerBasis'_gen]; rfl
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.diagonal (fun i : Fin d ↦ a ^ (i : ℕ))
  have hM : ∀ i : Fin d, (bB i : 𝓞 K) = ∑ j : Fin d, M i j • bA j := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp only [M, Matrix.diagonal_apply_eq, hbA, hbB, zsmul_eq_mul, mul_pow, Int.cast_pow]
    · exact fun j _ hji ↦ by simp [M, Matrix.diagonal_apply_ne _ hji.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have hdet_idx := det_natAbs_eq_index_of_basis_eq bA bB hM
  have hidx_eq : θₐ.adjoin.toSubmodule.toAddSubgroup.index = θₐ.index := by
    rw [TauCeti.NumberField.IntegralPrimitiveElement.index_def]; rfl
  rw [← hidx_eq, ← hdet_idx]
  simp only [M, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, Int.natAbs_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) d, Finset.sum_range_id]

/-- **Suborder index along horizontal translates of roots of unity**: for $m \ge 3$, a primitive
$m$-th root of unity $\zeta \in L$, $a \in \mathbb{Z} \setminus \{0\}$, and $b \in \mathbb{Z}$,
we have $\kappa_{a\zeta + b} = |a|^{\varphi(m)(\varphi(m) - 1) / 2}$. -/
theorem algIntIndex_mul_zeta_add {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 3 ≤ m)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    algIntIndex ((a : L) * ζ + (b : L))
      (isIntegral_mul_zeta_add (Nat.zero_lt_of_lt hm) hζ a b) =
      a.natAbs ^ (Nat.totient m * (Nat.totient m - 1) / 2) := by
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (Nat.zero_lt_of_lt hm)
  have : Fact (IsIntegral ℤ ζ) := ⟨hζ_int⟩
  let K := algIntSubfield ζ
  have : IsCyclotomicExtension {m} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ L K hζ).mpr rfl
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK : IsPrimitiveRoot ζK m :=
    hζ.of_map_of_injective (f := K.val.toRingHom) K.val.injective
  have hadj : Algebra.adjoin ℤ {hζK.toInteger} = (⊤ : Subalgebra ℤ (𝓞 K)) := adjoin_zeta_eq_top hζK
  let θₐ := smulIntegralPrimitive hadj ha
  have hφ : K.val ((θₐ : 𝓞 K) : K) = (a : L) * ζ := by
    change K.val ((a • hζK.toInteger : 𝓞 K) : K) = (a : L) * ζ
    rw [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, map_mul, map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap]; rfl
  calc algIntIndex ((a : L) * ζ + (b : L)) (isIntegral_mul_zeta_add (Nat.zero_lt_of_lt hm) hζ a b) =
      algIntIndex ((a : L) * ζ) ((isIntegral_intCast a).mul hζ_int) :=
        algIntIndex_add_intCast ((isIntegral_intCast a).mul hζ_int) b
    _ = algIntIndex (K.val ((θₐ : 𝓞 K) : K)) (hφ.symm ▸ (isIntegral_intCast a).mul hζ_int) :=
      algIntIndex_congr hφ.symm _ _
    _ = θₐ.index := algIntIndex_eq_index_of_algHom θₐ K.val _
    _ = a.natAbs ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) :=
      index_smulIntegralPrimitive hadj ha
    _ = a.natAbs ^ (Nat.totient m * (Nat.totient m - 1) / 2) := by
      rw [IsCyclotomicExtension.Rat.finrank m K]

/-- **Suborder index along horizontal translates of $\omega_D$**: for squarefree
$D \in \mathbb{Z} \setminus \{0, 1\}$, $a \in \mathbb{Z} \setminus \{0\}$, and $b \in \mathbb{Z}$,
we have $\kappa_{a\omega_D + b} = |a|$. -/
theorem algIntIndex_mul_quadraticOmega_add {D a : ℤ} (ha : a ≠ 0) (hD0 : D ≠ 0) (hD1 : D ≠ 1)
    (hsf : Squarefree D) (b : ℤ) :
    algIntIndex ((a : ℂ) * quadraticOmega D + (b : ℂ))
      (isIntegral_mul_quadraticOmega_add D a b) = a.natAbs := by
  let K := algIntSubfield (complexSqrtInt D)
  let θ : 𝓞 K := (algIntPrimitive (complexSqrtInt D)).1
  have hmin : minpoly ℤ θ = X ^ 2 - C D := minpoly_algIntPrimitive_complexSqrtInt hD0 hD1 hsf
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := (algIntPrimitive (complexSqrtInt D)).2
  have hfin : Module.finrank ℚ K = 2 := finrank_rat_eq_two hmin hgen
  have hex : ∃ η : 𝓞 K, Algebra.adjoin ℤ {η} = (⊤ : Subalgebra ℤ (𝓞 K)) ∧
      K.val (η : K) = quadraticOmega D := by
    by_cases hD4 : D % 4 = 1
    · refine ⟨halfGen hmin hD4, adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hD4, ?_⟩
      rw [quadraticOmega_of_emod_four_eq_one hD4, coe_halfGen, map_div₀, map_add, map_one,
        map_ofNat]
      exact congrArg (fun x ↦ (1 + x) / 2) (coe_algIntPrimitive (complexSqrtInt D))
    · refine ⟨θ, adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hD4, ?_⟩
      rw [quadraticOmega_of_emod_four_ne_one hD4]; exact coe_algIntPrimitive (complexSqrtInt D)
  obtain ⟨η, hη_top, hη_val⟩ := hex
  let ηₐ := smulIntegralPrimitive hη_top ha
  have hφ : K.val ((ηₐ : 𝓞 K) : K) = (a : ℂ) * quadraticOmega D := by
    change K.val ((a • η : 𝓞 K) : K) = (a : ℂ) * quadraticOmega D
    rw [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, map_mul, map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap, hη_val]
  have haω_int : IsIntegral ℤ ((a : ℂ) * quadraticOmega D) :=
    (isIntegral_intCast a).mul (isIntegral_quadraticOmega D)
  calc
    algIntIndex ((a : ℂ) * quadraticOmega D + (b : ℂ))
        (isIntegral_mul_quadraticOmega_add D a b) =
        algIntIndex ((a : ℂ) * quadraticOmega D) haω_int := algIntIndex_add_intCast haω_int b
    _ = algIntIndex (K.val ((ηₐ : 𝓞 K) : K)) (hφ.symm ▸ haω_int) :=
      algIntIndex_congr hφ.symm _ _
    _ = ηₐ.index := algIntIndex_eq_index_of_algHom ηₐ K.val _
    _ = a.natAbs ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) :=
      index_smulIntegralPrimitive hη_top ha
    _ = a.natAbs := by rw [hfin]; norm_num

/-- Unconditional piecewise formula for $\kappa_{a\zeta + b}$ across all $a, b \in \mathbb{Z}$
($m \ge 3$). -/
theorem algIntIndex_mul_zeta_add_ite {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 3 ≤ m)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (a b : ℤ) :
    algIntIndex ((a : L) * ζ + (b : L))
      (isIntegral_mul_zeta_add (Nat.zero_lt_of_lt hm) hζ a b) =
      if a = 0 then 1 else a.natAbs ^ (Nat.totient m * (Nat.totient m - 1) / 2) := by
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte]
    exact (algIntIndex_congr (by simp) _ (isIntegral_intCast b)).trans (algIntIndex_intCast b)
  · rw [ite_eq_right ha]; exact algIntIndex_mul_zeta_add hm hζ ha b

/-- Unconditional piecewise formula for $\kappa_{a\omega_D + b}$ across all $a, b \in \mathbb{Z}$
for squarefree $D \in \mathbb{Z} \setminus \{0, 1\}$. -/
theorem algIntIndex_mul_quadraticOmega_add_ite {D : ℤ} (hD0 : D ≠ 0) (hD1 : D ≠ 1)
    (hsf : Squarefree D) (a b : ℤ) :
    algIntIndex ((a : ℂ) * quadraticOmega D + (b : ℂ))
      (isIntegral_mul_quadraticOmega_add D a b) = if a = 0 then 1 else a.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte]
    exact (algIntIndex_congr (by simp) _ (isIntegral_intCast b)).trans (algIntIndex_intCast b)
  · rw [ite_eq_right ha]; exact algIntIndex_mul_quadraticOmega_add ha hD0 hD1 hsf b

/-- The primitive third root of unity $(-1 + \sqrt{-3}) / 2 \in \mathbb{C}$. -/
theorem isPrimitiveRoot_three_neg_one_add_sqrt_neg_three :
    IsPrimitiveRoot ((-1 + complexSqrtInt (-3)) / 2) 3 := by
  set ζ : ℂ := (-1 + complexSqrtInt (-3)) / 2
  have hsq : complexSqrtInt (-3) ^ 2 = (-3 : ℂ) := by norm_num [complexSqrtInt_sq]
  have hpow3 : ζ ^ 3 = 1 := by
    dsimp only [ζ]; linear_combination (complexSqrtInt (-3) - 3) / 8 * hsq
  have hne1 : ζ ≠ 1 := fun h1 ↦ by
    have hsqrt : complexSqrtInt (-3) = 3 := by linear_combination 2 * h1
    rw [hsqrt] at hsq; norm_num at hsq
  refine ⟨hpow3, fun l hl ↦ ?_⟩; by_contra hndvd
  have hrem : ζ ^ (l % 3) = 1 := by
    rw [← Nat.div_add_mod l 3, pow_add, pow_mul, hpow3, one_pow, one_mul] at hl; exact hl
  rcases (show l % 3 = 1 ∨ l % 3 = 2 by omega) with h1 | h2
  · rw [h1, pow_one] at hrem; exact hne1 hrem
  · rw [h2] at hrem; exact hne1 (by linear_combination hpow3 - ζ * hrem)

/-- Concrete counterexample at $m = 3, a = 0, b = 0$: $\kappa_{0 \cdot \zeta_3 + 0} = 1 \neq 0$. -/
theorem algIntIndex_zero_mul_zeta_ne :
    algIntIndex (((0 : ℤ) : ℂ) * ((-1 + complexSqrtInt (-3)) / 2) + ((0 : ℤ) : ℂ))
      (isIntegral_mul_zeta_add (by decide) isPrimitiveRoot_three_neg_one_add_sqrt_neg_three 0 0) ≠
      (0 : ℤ).natAbs ^ (Nat.totient 3 * (Nat.totient 3 - 1) / 2) := by
  rw [algIntIndex_mul_zeta_add_ite (by decide) isPrimitiveRoot_three_neg_one_add_sqrt_neg_three 0 0,
    Nat.totient_prime Nat.prime_three]; decide

/-- Concrete counterexample at $D = -1, a = 0, b = 0$: $\kappa_{0 \cdot \omega_{-1} + 0} = 1 \neq
0$. -/
theorem algIntIndex_zero_mul_quadraticOmega_ne :
    algIntIndex (((0 : ℤ) : ℂ) * quadraticOmega (-1) + ((0 : ℤ) : ℂ))
      (isIntegral_mul_quadraticOmega_add (-1) 0 0) ≠ (0 : ℤ).natAbs := by
  rw [algIntIndex_mul_quadraticOmega_add_ite (by decide) (by decide) isUnit_neg_one.squarefree 0 0]
  decide

/-- In an $m$-th cyclotomic extension $K/\mathbb{Q}$ ($m \ge 1$), if a prime $p$ divides
$\mu \in \mathbb{Z}$, then $p$ does not divide the conductor exponent of $\zeta_m + \mu \alpha$. -/
theorem not_dvd_exponent_zeta_add_mul {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) {μ : ℤ} (hμ : (p : ℤ) ∣ μ) (α : 𝓞 K) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent (hζ.toInteger + μ • α) := by
  let θ : 𝓞 K := hζ.toInteger + μ • α
  let A : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ {θ}
  have hmk : Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : 𝓞 K)}) θ =
      Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : 𝓞 K)}) hζ.toInteger := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, show θ - hζ.toInteger = μ • α by simp [θ],
      Ideal.mem_span_singleton]
    rcases hμ with ⟨c, rfl⟩; exact ⟨c • α, by simp [zsmul_eq_mul, mul_assoc]⟩
  have hmap_top : Subalgebra.map (Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : 𝓞 K)})) A = ⊤ := by
    rw [AlgHom.map_adjoin_singleton, hmk, ← AlgHom.map_adjoin_singleton,
      adjoin_zeta_eq_top hζ, Algebra.map_top, eq_top_iff]
    rintro x -; obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℤ (Ideal.span {(p : 𝓞 K)}) x
    exact ⟨y, rfl⟩
  have hle : (⊤ : Submodule ℤ (𝓞 K ⧸ A.toSubmodule)) ≤
      Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ (𝓞 K ⧸ A.toSubmodule)) := by
    intro q _; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases Subalgebra.mem_map.mp (hmap_top ▸ Algebra.mem_top :
      Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : 𝓞 K)}) x ∈ _) with ⟨a, ha, hax⟩
    rcases Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq.mp (by simpa [Ideal.Quotient.mkₐ_eq_mk] using hax.symm)) with ⟨y, hy⟩
    have hq : (Submodule.Quotient.mk x : 𝓞 K ⧸ A.toSubmodule) =
        (p : ℤ) • Submodule.Quotient.mk y := by
      change Submodule.Quotient.mk x = Submodule.Quotient.mk ((p : ℤ) • y)
      rw [Submodule.Quotient.eq, show x - (p : ℤ) • y = a by
        calc x - (p : ℤ) • y = x - (p : 𝓞 K) * y := by simp [zsmul_eq_mul]
          _ = x - (x - a) := by rw [← hy]
          _ = a := by ring]
      exact ha
    rw [hq]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : ℤ)) Submodule.mem_top
  obtain ⟨r, hr1, hr2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(p : ℤ)}) (⊤ : Submodule ℤ (𝓞 K ⧸ A.toSubmodule)) Module.Finite.fg_top hle
  intro hdvd
  have hr_cond : r ∈ Ideal.under ℤ (_root_.conductor ℤ θ) := by
    rw [Ideal.mem_comap, _root_.mem_conductor_iff]; intro b
    have h0 : r • (Submodule.Quotient.mk b : 𝓞 K ⧸ A.toSubmodule) = 0 := hr2 _ Submodule.mem_top
    simpa [zsmul_eq_mul] using (Submodule.Quotient.mk_eq_zero A.toSubmodule).mp h0
  rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ _), Ideal.mem_span_singleton] at hr_cond
  have hp_dvd_one : (p : ℤ) ∣ 1 := by
    simpa using dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hr_cond)
      (Ideal.mem_span_singleton.mp hr1)
  exact hp.out.not_dvd_one (Int.ofNat_dvd.mp hp_dvd_one)

/-- Section 3.2 Remark (`paper.tex:461--465`, Heim--Neuhauser Lemma 3): if $m \ge 1$,
$\zeta \in L$ is a primitive $m$-th root of unity, $p$ is prime, $p \mid \mu$, and
$\alpha \in \mathbb{Z}[\zeta]$, then $p \nmid \kappa_{\zeta + \mu \alpha}$. -/
theorem not_dvd_algIntIndex_zeta_add_mul {L : Type*} [Field L] [CharZero L]
    {m p : ℕ} (hm : 1 ≤ m) [hp : Fact p.Prime] {ζ α : L} (hζ : IsPrimitiveRoot ζ m)
    {μ : ℤ} (hμ : (p : ℤ) ∣ μ) (hα : α ∈ Algebra.adjoin ℤ ({ζ} : Set L))
    (h_int : IsIntegral ℤ (ζ + (μ : L) * α)) :
    ¬ p ∣ algIntIndex (ζ + (μ : L) * α) h_int := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral hm
  have : Fact (IsIntegral ℤ ζ) := ⟨hζ_int⟩
  let K := algIntSubfield ζ
  have : IsCyclotomicExtension {m} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ L K hζ).mpr rfl
  let ζK : K := ⟨ζ, mem_algIntSubfield_self ζ⟩
  have hζK : IsPrimitiveRoot ζK m :=
    hζ.of_map_of_injective (f := K.val.toRingHom) K.val.injective
  obtain ⟨B, hB⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℤ ζ).le hα
  change aeval ζ B = α at hB
  let α₀ : 𝓞 K := aeval hζK.toInteger B
  let θ : 𝓞 K := hζK.toInteger + μ • α₀
  have hndvd : ¬ p ∣ NumberField.RingOfIntegers.exponent θ :=
    not_dvd_exponent_zeta_add_mul hζK hμ α₀
  set r : ℕ := NumberField.RingOfIntegers.exponent θ
  have hr0 : r ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
  have hr_cond : (r : 𝓞 K) ∈ _root_.conductor ℤ θ := by
    have hmem : (r : ℤ) ∈ Ideal.under ℤ (_root_.conductor ℤ θ) := by
      rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ _), Ideal.mem_span_singleton]
      exact dvd_rfl
    simpa [Ideal.mem_comap] using hmem
  have hr_mem : (r : 𝓞 K) * hζK.toInteger ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) :=
    _root_.mem_conductor_iff.mp hr_cond hζK.toInteger
  let ι : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have h_le : Algebra.adjoin ℤ ({(θ : K)} : Set K) ≤
      (Algebra.adjoin ℚ ({(θ : K)} : Set K)).restrictScalars ℤ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton ℚ (θ : K)))
  have h_push : (r : K) * ζK ∈ Algebra.adjoin ℚ ({(θ : K)} : Set K) := by
    refine h_le ?_
    have himg : ι ((r : 𝓞 K) * hζK.toInteger) ∈ Algebra.adjoin ℤ ({ι θ} : Set K) := by
      rw [← AlgHom.map_adjoin_singleton]
      exact Subalgebra.mem_map.mpr ⟨_, hr_mem, rfl⟩
    dsimp only [ι] at himg
    rw [IsScalarTower.coe_toAlgHom', map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap,
      show (hζK.toInteger : K) = ζK from hζK.coe_toInteger] at himg
    exact himg
  have hζK_mem : ζK ∈ Algebra.adjoin ℚ ({(θ : K)} : Set K) := by
    have hsmul := Subalgebra.smul_mem (Algebra.adjoin ℚ ({(θ : K)} : Set K)) h_push (r : ℚ)⁻¹
    have hid : (r : ℚ)⁻¹ • ((r : K) * ζK) = ζK := by
      rw [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr0), one_mul]
    rwa [hid] at hsmul
  have hζK_top : Algebra.adjoin ℚ ({ζK} : Set K) = ⊤ := by
    have h := TauCeti.NumberField.adjoin_rat_eq_top_of_adjoin_int_eq_top (adjoin_zeta_eq_top hζK)
    rwa [show (hζK.toInteger : K) = ζK from hζK.coe_toInteger] at h
  have hθ_top : Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤ :=
    eq_top_iff.mpr (hζK_top ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hζK_mem))
  let θ' : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨θ, hθ_top⟩
  let φ₀ : 𝓞 K →ₐ[ℤ] L := (K.val.restrictScalars ℤ).comp ι
  have hφ₀_coe : ∀ x : 𝓞 K, φ₀ x = K.val (x : K) := fun x ↦ by
    simp only [φ₀, ι, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      IsScalarTower.coe_toAlgHom', ← RingOfIntegers.coe_eq_algebraMap]
  have hφ₀_ζ : φ₀ hζK.toInteger = ζ := by
    rw [hφ₀_coe, show (hζK.toInteger : K) = ζK from hζK.coe_toInteger]; rfl
  have hφ : K.val ((θ' : 𝓞 K) : K) = ζ + (μ : L) * α := by
    change K.val (θ : K) = ζ + (μ : L) * α
    rw [← hφ₀_coe θ]
    dsimp only [θ, α₀]
    rw [map_add, map_zsmul, ← aeval_algHom_apply, hφ₀_ζ, zsmul_eq_mul, hB]
  have hidx : algIntIndex (ζ + (μ : L) * α) h_int = θ'.index :=
    (algIntIndex_congr hφ.symm h_int (hφ.symm ▸ h_int)).trans
      (algIntIndex_eq_index_of_algHom θ' K.val _)
  rw [hidx, θ'.dvd_index_iff_dvd_exponent]
  exact hndvd

/-- Non-vacuity witness for the Dedekind--Kummer theorem at $\alpha = \omega_{-1} = i$ and
$p = 5$: $5 \nmid \kappa_i$ and $m_i(X) \equiv (X - 2)(X - 3) \pmod 5$. -/
theorem nonvacuity_dedekindKummer_gaussian_five :
    ¬ 5 ∣ algIntIndex ((1 : ℤ) * quadraticOmega (-1) + (0 : ℤ))
      (isIntegral_mul_quadraticOmega_add (-1) 1 0) ∧
    (minpoly ℤ ((1 : ℤ) * quadraticOmega (-1) + (0 : ℤ))).map (Int.castRingHom (ZMod 5)) =
      (X - C (2 : ZMod 5)) * (X - C (3 : ZMod 5)) := by
  refine ⟨?_, ?_⟩
  · rw [algIntIndex_mul_quadraticOmega_add (D := -1) (a := 1) (by decide) (by decide) (by decide)
      isUnit_neg_one.squarefree 0]
    decide
  · rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one (D := -1) (a := 1)
      (by decide) (by decide) (by decide) isUnit_neg_one.squarefree (by decide) 0]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_neg]
    have h0 : (C ((0 : ℤ) : ZMod 5) : (ZMod 5)[X]) = 0 := by rw [Int.cast_zero, map_zero]
    have hm1 : (C (1 ^ 2 * -1 : ZMod 5) : (ZMod 5)[X]) = -1 := by
      have h1 : (1 ^ 2 * -1 : ZMod 5) = -1 := by decide
      rw [h1, map_neg, map_one]
    have hsum : (C (2 : ZMod 5) : (ZMod 5)[X]) + C (3 : ZMod 5) = 0 := by
      rw [← map_add, show (2 + 3 : ZMod 5) = 0 from by decide, map_zero]
    have hprod : (C (2 : ZMod 5) : (ZMod 5)[X]) * C (3 : ZMod 5) = 1 := by
      rw [← map_mul, show (2 * 3 : ZMod 5) = 1 from by decide, map_one]
    rw [hm1, h0]
    linear_combination X * hsum - hprod

/-- Non-vacuity witness for `Papers.«arxiv-2511.16276».not_dvd_algIntIndex_zeta_add_mul` at
$m = 3$, $p = 2$, $\mu = 2$, and $\zeta = \alpha = \zeta_3 = (-1 + \sqrt{-3}) / 2$. -/
theorem nonvacuity_not_dvd_algIntIndex_zeta_add_mul :
    1 ≤ 3 ∧ Nat.Prime 2 ∧ IsPrimitiveRoot ((-1 + complexSqrtInt (-3)) / 2) 3 ∧ (2 : ℤ) ∣ 2 ∧
      ((-1 + complexSqrtInt (-3)) / 2) ∈
        Algebra.adjoin ℤ ({(-1 + complexSqrtInt (-3)) / 2} : Set ℂ) ∧
      ¬ 2 ∣ algIntIndex
        (((-1 + complexSqrtInt (-3)) / 2) + ((2 : ℤ) : ℂ) * ((-1 + complexSqrtInt (-3)) / 2))
        ((isPrimitiveRoot_three_neg_one_add_sqrt_neg_three.isIntegral (by decide)).add
          ((isIntegral_intCast 2).mul
            (isPrimitiveRoot_three_neg_one_add_sqrt_neg_three.isIntegral (by decide)))) := by
  refine ⟨by decide, Nat.prime_two, isPrimitiveRoot_three_neg_one_add_sqrt_neg_three, dvd_rfl,
    Algebra.self_mem_adjoin_singleton ℤ _, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_dvd_algIntIndex_zeta_add_mul (by decide)
    isPrimitiveRoot_three_neg_one_add_sqrt_neg_three dvd_rfl
    (Algebra.self_mem_adjoin_singleton ℤ _) _

end QuadraticAndSuborders

end Papers.arxiv_2511_16276
