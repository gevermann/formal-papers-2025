module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Aïd, "A Choice-free look at
   algebraic extensions of valuations", arXiv:2511.07177, https://arxiv.org/abs/2511.07177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Papers.arxiv_2511_07177.Bijection

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Extensions of Valuations to Finite Field Extensions

This module formalizes Section 4 of Cédric Aïd's *"A Choice-free look at algebraic extensions of
valuations"* (`arXiv:2511.07177`), proving without Zorn's lemma that a valuation `v` on a field `K`
admits finitely many (and at least one) extensions to a finite extension `L / K`, decomposing
`R / J(R)` into the product of the residue fields of the extensions, and deducing weak
approximation and the residue degree inequality `∑ i, [κ_{w_i} : κ_v] ≤ [L : K]`.

## Main declarations

* `Papers.arxiv_2511_07177.finite_quotient_jacobson` and
  `Papers.arxiv_2511_07177.finrank_quotient_jacobson_le`: `R / J(R)` is finite-dimensional
  over `κ_v` with `dim_{κ_v}(R / J(R)) ≤ [L : K]`.
* `Papers.arxiv_2511_07177.algEquiv_pi_fields_of_isReduced`: any finite-dimensional reduced
  nontrivial commutative algebra over a field decomposes as a finite product of finite field
  extensions.
* `Papers.arxiv_2511_07177.isMaximal_maximalIdealOfEquivPi` and
  `Papers.arxiv_2511_07177.eq_maximalIdealOfEquivPi_of_isMaximal`: if `R / J(R)` is a finite
  product of fields, then `R` is semilocal and its maximal ideals are the kernels of the
  canonical projections.
* `Papers.arxiv_2511_07177.finite_valuationSubring_comap`,
  `Papers.arxiv_2511_07177.nonempty_valuationSubring_comap`,
  `Papers.arxiv_2511_07177.exists_valuation_hasExtension`, and
  `Papers.arxiv_2511_07177.quotientJacobsonAlgEquivPiResidueField`: `v` has finitely many (and
  at least one) extensions to `L`, and `R / J(R) ≃ₐ[κ_v] ∏ i, κ_{w_i}`.
* `Papers.arxiv_2511_07177.exists_isIntegral_residue_eq` and
  `Papers.arxiv_2511_07177.exists_isIntegral_residue_eq_valuation`: weak approximation for
  distinct extensions of `v` by elements integral over `O_v`.
* `Papers.arxiv_2511_07177.sum_residueDegree_le_finrank`: sum of residue degrees bound
  `∑ i, [κ_{w_i} : κ_v] ≤ [L : K]`.

## Source correspondence

Corresponds to Section 4 (`Finite extensions`) of
`valuation_extensions.tex` (`arXiv:2511.07177`):
* Proposition `\label{fin_dim}`: `finite_quotient_jacobson`, `finrank_quotient_jacobson_le`.
* Proposition `\label{product}`: `algEquiv_pi_fields_of_isReduced`.
* Proposition `\label{semi}`: `projectionOfEquivPi`, `maximalIdealOfEquivPi`,
  `isMaximal_maximalIdealOfEquivPi`, `eq_maximalIdealOfEquivPi_of_isMaximal`,
  `finEquivMaximalSpectrumOfEquivPi`, `finite_maximalSpectrum_of_equiv_pi`.
* Theorem `\label{ext}`: `finite_valuationSubring_comap`, `nonempty_valuationSubring_comap`,
  `exists_valuation_hasExtension`, `quotientJacobsonAlgEquivPiResidueField`,
  `exists_extensions_quotientJacobson_algEquiv`.
* Corollary `\label{weak}`: `exists_integralClosure_residue_eq`,
  `exists_isIntegral_residue_eq`, `exists_isIntegral_residue_eq_valuation`.
* Unlabelled Corollary (Section 4, end): `finite_residueField_of_hasExtension`,
  `sum_residueDegree_le_finrank_valuationSubring`, `sum_residueDegree_le_finrank`.

## Formalization Notes

None.
-/

@[expose] public section

open IsLocalRing Polynomial

namespace Papers.arxiv_2511_07177

section AlgebraSetup

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

/-- Canonical `κ_v`-algebra structure on `R / J(R)` for
`R = integralClosure v.valuationSubring L`. -/
noncomputable instance instAlgebraResidueFieldQuotientJacobson (v : Valuation K Γ₀) :
    Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) :=
  Ideal.Quotient.algebraQuotientOfLEComap (jacobson_comap_valuationSubring (L := L) v).symm.le

@[simp]
theorem algebraMap_quotientJacobson_residue (v : Valuation K Γ₀) (a : v.valuationSubring) :
    algebraMap (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L))
      (IsLocalRing.residue v.valuationSubring a) =
    Ideal.Quotient.mk (Ring.jacobson (integralClosure v.valuationSubring L))
      (algebraMap v.valuationSubring (integralClosure v.valuationSubring L) a) :=
  rfl

/-- Canonical `O_v`-algebra structure on a valuation subring `W` of `L` extending
`v.valuationSubring`. -/
@[instance_reducible]
noncomputable def algebraValuationSubringOfComapEq (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    Algebra v.valuationSubring W where
  smul r a := ⟨(r : K) • (a : L), by
    rw [Algebra.smul_def]
    exact W.mul_mem _ _ (ValuationSubring.mem_comap.mp (by rw [hW]; exact r.2)) a.2⟩
  algebraMap := (algebraMap K L).restrict v.valuationSubring.toSubring W.toSubring
    fun x hx ↦ ValuationSubring.mem_comap.mp (by rw [hW]; exact hx)
  commutes' _ _ := Subtype.ext (Algebra.commutes _ _)
  smul_def' _ _ := Subtype.ext (Algebra.smul_def _ _)

/-- The maximal ideal of `W` contracts to `m_v` along the canonical map `O_v →+* W`. -/
theorem maximalIdeal_comap_of_comap_eq (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    (maximalIdeal W).comap
      (@algebraMap v.valuationSubring W _ _
        (algebraValuationSubringOfComapEq v W hW)) =
      maximalIdeal v.valuationSubring := by
  ext ⟨x, hx⟩
  rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  simp only [ValuationSubring.mem_nonunits_iff_or]
  change (algebraMap K L x = 0 ∨ (algebraMap K L x)⁻¹ ∉ W) ↔
    (x = 0 ∨ x⁻¹ ∉ v.valuationSubring)
  rw [map_eq_zero, ← map_inv₀, ← ValuationSubring.mem_comap, hW]

/-- Canonical `κ_v`-algebra structure on `IsLocalRing.ResidueField W` for any valuation subring `W`
of `L` extending `v.valuationSubring`. -/
@[instance_reducible]
noncomputable def algebraResidueFieldOfComapEq (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    Algebra (IsLocalRing.ResidueField v.valuationSubring) (IsLocalRing.ResidueField W) :=
  let _ := algebraValuationSubringOfComapEq v W hW
  Ideal.Quotient.algebraQuotientOfLEComap (maximalIdeal_comap_of_comap_eq v W hW).symm.le

@[simp]
theorem algebraResidueFieldOfComapEq_algebraMap_residue (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring)
    (a : v.valuationSubring) :
    @algebraMap (IsLocalRing.ResidueField v.valuationSubring) (IsLocalRing.ResidueField W) _ _
      (algebraResidueFieldOfComapEq v W hW) (IsLocalRing.residue v.valuationSubring a) =
    IsLocalRing.residue W
      ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [hW]; exact a.2)⟩ := by
  rfl

end AlgebraSetup

section FiniteDim

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

private theorem not_linearIndependent_quotient_jacobson (v : Valuation K Γ₀)
    [Module.Finite K L]
    (f : Fin (Module.finrank K L + 1) →
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L))) :
    ¬ LinearIndependent (IsLocalRing.ResidueField v.valuationSubring) f := by
  classical
  let R := integralClosure v.valuationSubring L
  intro hli
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (f i)
  have hnot : ¬ LinearIndependent K (fun i ↦ (r i : L)) := by
    intro hliK
    have hcard := hliK.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨a, hsumL, i₀, hi₀⟩ := hnot
  obtain ⟨j, _, haj, hdiv⟩ :=
    v.valuationSubring.exists_ne_zero_and_div_mem ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  let c : Fin (Module.finrank K L + 1) → v.valuationSubring :=
    fun i ↦ ⟨a i / a j, hdiv i (Finset.mem_univ i)⟩
  have hcj : c j = 1 := Subtype.ext (div_self haj)
  have hsumR : ∑ i, algebraMap v.valuationSubring R (c i) * r i = 0 := by
    apply Subtype.val_injective
    have hL : (∑ i, (algebraMap v.valuationSubring R (c i) * r i : R) : L) =
        (algebraMap K L (a j))⁻¹ * ∑ i, a i • (r i : L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change algebraMap K L (a i / a j) * (r i : L) =
        (algebraMap K L (a j))⁻¹ * (a i • (r i : L))
      rw [div_eq_mul_inv, map_mul, map_inv₀, Algebra.smul_def]
      ring
    simpa [hsumL] using hL
  have hsumQ :
      ∑ i, IsLocalRing.residue v.valuationSubring (c i) • f i = 0 := by
    have hmk := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) hsumR
    rw [map_zero, map_sum] at hmk
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmk
    rw [map_mul, ← hr i, ← algebraMap_quotientJacobson_residue v (c i), Algebra.smul_def]
  have hcz := Fintype.linearIndependent_iff.mp hli _ hsumQ j
  rw [hcj, map_one] at hcz
  exact one_ne_zero hcz

/-- If `L / K` is finite, then `R / J(R)` is finite-dimensional over `κ_v`. -/
theorem finite_quotient_jacobson (v : Valuation K Γ₀) [Module.Finite K L] :
    Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) := by
  let κ := IsLocalRing.ResidueField v.valuationSubring
  let M := integralClosure v.valuationSubring L ⧸
    Ring.jacobson (integralClosure v.valuationSubring L)
  have hrank : Module.rank κ M < ((Module.finrank K L + 1 : ℕ) : Cardinal) := by
    by_contra! hle
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hle
    exact not_linearIndependent_quotient_jacobson v f hf
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := κ) (M := M)
  have _ : Finite ι := b.finite_index_of_rank_lt_aleph0 (hrank.trans Cardinal.natCast_lt_aleph0)
  exact Module.Finite.of_basis b

/-- If `L / K` is finite, then `dim_{κ_v}(R / J(R)) ≤ [L : K]`. -/
theorem finrank_quotient_jacobson_le (v : Valuation K Γ₀) [Module.Finite K L] :
    Module.finrank (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) ≤
      Module.finrank K L := by
  let κ := IsLocalRing.ResidueField v.valuationSubring
  let M := integralClosure v.valuationSubring L ⧸
    Ring.jacobson (integralClosure v.valuationSubring L)
  have _ : Module.Finite κ M := finite_quotient_jacobson v
  rw [← Nat.lt_succ_iff, ← Nat.cast_lt (α := Cardinal), Module.finrank_eq_rank]
  by_contra! hle
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hle
  exact not_linearIndependent_quotient_jacobson v f hf

end FiniteDim

section ProductDecomposition

universe u

private theorem isReduced_quotient_of_algEquiv_prod {F A B C : Type*} [Field F] [CommRing A]
    [CommRing B] [CommRing C] [Algebra F A] [Algebra F B] [Algebra F C]
    [IsReduced A] (e : A ≃ₐ[F] B × C) : IsReduced B ∧ IsReduced C := by
  rw [isReduced_iff, isReduced_iff]
  refine ⟨fun b ⟨k, hk⟩ ↦ ?_, fun c ⟨k, hk⟩ ↦ ?_⟩
  · have hpow : (e.symm (b, 0)) ^ (k + 1) = 0 := by
      apply e.injective
      rw [map_pow, AlgEquiv.apply_symm_apply, map_zero, Prod.pow_mk, pow_succ b k, hk, zero_mul,
        zero_pow (Nat.succ_ne_zero k), Prod.mk_zero_zero]
    have h0 := IsReduced.eq_zero _ ⟨k + 1, hpow⟩
    exact congrArg Prod.fst ((e.symm_apply_eq.mp h0).trans (map_zero e))
  · have hpow : (e.symm (0, c)) ^ (k + 1) = 0 := by
      apply e.injective
      rw [map_pow, AlgEquiv.apply_symm_apply, map_zero, Prod.pow_mk, pow_succ c k, hk, zero_mul,
        zero_pow (Nat.succ_ne_zero k), Prod.mk_zero_zero]
    have h0 := IsReduced.eq_zero _ ⟨k + 1, hpow⟩
    exact congrArg Prod.snd ((e.symm_apply_eq.mp h0).trans (map_zero e))

private abbrev sumElimType {n₁ n₂ : ℕ} (E₁ : Fin n₁ → Type u) (E₂ : Fin n₂ → Type u) :
    Fin n₁ ⊕ Fin n₂ → Type u
  | Sum.inl i => E₁ i
  | Sum.inr j => E₂ j

private instance instFieldSumElimType {n₁ n₂ : ℕ} {E₁ : Fin n₁ → Type u} {E₂ : Fin n₂ → Type u}
    [∀ i, Field (E₁ i)] [∀ j, Field (E₂ j)] :
    ∀ s : Fin n₁ ⊕ Fin n₂, Field (sumElimType E₁ E₂ s)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance instAlgebraSumElimType {F : Type*} [Field F] {n₁ n₂ : ℕ}
    {E₁ : Fin n₁ → Type u} {E₂ : Fin n₂ → Type u}
    [∀ i, Field (E₁ i)] [∀ j, Field (E₂ j)]
    [∀ i, Algebra F (E₁ i)] [∀ j, Algebra F (E₂ j)] :
    ∀ s : Fin n₁ ⊕ Fin n₂, Algebra F (sumElimType E₁ E₂ s)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance instFiniteSumElimType {F : Type*} [Field F] {n₁ n₂ : ℕ}
    {E₁ : Fin n₁ → Type u} {E₂ : Fin n₂ → Type u}
    [∀ i, Field (E₁ i)] [∀ j, Field (E₂ j)]
    [∀ i, Algebra F (E₁ i)] [∀ j, Algebra F (E₂ j)]
    [∀ i, Module.Finite F (E₁ i)] [∀ j, Module.Finite F (E₂ j)] :
    ∀ s : Fin n₁ ⊕ Fin n₂, Module.Finite F (sumElimType E₁ E₂ s)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private def prodPiAlgEquiv {F : Type*} [Field F] {n₁ n₂ : ℕ}
    (E₁ : Fin n₁ → Type u) (E₂ : Fin n₂ → Type u)
    [∀ i, Field (E₁ i)] [∀ j, Field (E₂ j)]
    [∀ i, Algebra F (E₁ i)] [∀ j, Algebra F (E₂ j)] :
    ((∀ i, E₁ i) × (∀ j, E₂ j)) ≃ₐ[F]
      ∀ k : Fin (n₁ + n₂), sumElimType E₁ E₂ (finSumFinEquiv.symm k) :=
  let eSum : ((∀ i, E₁ i) × (∀ j, E₂ j)) ≃ₐ[F]
      ∀ s : Fin n₁ ⊕ Fin n₂, sumElimType E₁ E₂ s :=
    { toFun := fun p s ↦ match s with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
      invFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext s; cases s <;> rfl
      map_mul' := fun _ _ ↦ by ext s; cases s <;> rfl
      map_add' := fun _ _ ↦ by ext s; cases s <;> rfl
      commutes' := fun _ ↦ by ext s; cases s <;> rfl }
  eSum.trans (AlgEquiv.piCongrLeft F (sumElimType E₁ E₂) finSumFinEquiv.symm).symm

private theorem exists_idempotent_split_of_nonunit {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] [Module.Finite F A] [IsReduced A]
    {a : A} (ha0 : a ≠ 0) (ha_unit : ¬ IsUnit a) :
    ∃ e : A, e ≠ 0 ∧ 1 - e ≠ 0 ∧ e * e = e := by
  have halg : IsAlgebraic F a := (Algebra.IsAlgebraic.of_finite F A).isAlgebraic a
  obtain ⟨P, hP0, hPa⟩ := halg
  set j := P.rootMultiplicity 0
  obtain ⟨f₀, hPf₀, hf₀⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  simp only [map_zero, sub_zero] at hPf₀ hf₀
  have hc0 : f₀.coeff 0 ≠ 0 := fun h0 ↦ hf₀ (X_dvd_iff.mpr h0)
  let f : F[X] := C (f₀.coeff 0)⁻¹ * f₀
  have hfc0 : f.coeff 0 = 1 := by
    simp [f, inv_mul_cancel₀ hc0]
  have haje : a ^ j * aeval a f = 0 := by
    have h1 : a ^ j * aeval a f₀ = 0 := by
      have hev := congrArg (aeval a) hPf₀
      simpa only [map_mul, map_pow, aeval_X, hPa] using hev.symm
    simp only [f, map_mul, aeval_C]
    rw [mul_left_comm, h1, mul_zero]
  let e : A := aeval a f
  have he0 : e ≠ 0 := by
    intro he
    have hdecomp := congrArg (aeval a) (X_mul_divX_add f)
    simp only [map_add, map_mul, aeval_X, hfc0, map_one] at hdecomp
    have hmul1 : a * aeval a f.divX + 1 = 0 := by
      change a * aeval a f.divX + 1 = e at hdecomp
      rw [hdecomp, he]
    have hinv : a * (-aeval a f.divX) = 1 := by
      rw [mul_neg, eq_neg_of_add_eq_zero_left hmul1, neg_neg]
    exact ha_unit (IsUnit.of_mul_eq_one _ hinv)
  have hjpos : 1 ≤ j := by
    by_contra hj0
    rw [Nat.not_le, Nat.lt_one_iff] at hj0
    rw [hj0, pow_zero, one_mul] at haje
    exact he0 haje
  have hae : a * e = 0 := by
    apply IsReduced.eq_zero
    refine ⟨j, ?_⟩
    cases hj : j with
    | zero => omega
    | succ k =>
      have haje' : a ^ (k + 1) * e = 0 := hj ▸ haje
      rw [mul_pow, pow_succ' e k, ← mul_assoc, haje', zero_mul]
  have hee : e * e = e := by
    have hdecomp := congrArg (aeval a) (X_mul_divX_add f)
    simp only [map_add, map_mul, aeval_X, hfc0, map_one] at hdecomp
    have hesub : e - 1 = a * aeval a f.divX := by
      change aeval a f - 1 = _
      rw [← hdecomp, add_sub_cancel_right]
    have hmul0 : e * (e - 1) = 0 := by
      rw [hesub, ← mul_assoc, mul_comm e a, hae, zero_mul]
    linear_combination hmul0
  have he1 : 1 - e ≠ 0 := by
    intro h0
    have h1 : e = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, mul_one] at hae
    exact ha0 hae
  exact ⟨e, he0, he1, hee⟩

private noncomputable def chineseRemainderProdOfIdempotent {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] {e : A} (hee : e * e = e) :
    A ≃ₐ[F] (A ⧸ Ideal.span ({1 - e} : Set A)) × (A ⧸ Ideal.span ({e} : Set A)) :=
  let I₁ : Ideal A := Ideal.span ({1 - e} : Set A)
  let I₂ : Ideal A := Ideal.span ({e} : Set A)
  let ψ : A →ₐ[F] (A ⧸ I₁) × (A ⧸ I₂) :=
    AlgHom.prod (Ideal.Quotient.mkₐ F I₁) (Ideal.Quotient.mkₐ F I₂)
  have h1ee : (1 - e) * e = 0 := by linear_combination -hee
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx₁ : x ∈ I₁ := (Ideal.Quotient.eq_zero_iff_mem).mp (congrArg Prod.fst hx)
    have hx₂ : x ∈ I₂ := (Ideal.Quotient.eq_zero_iff_mem).mp (congrArg Prod.snd hx)
    rw [Ideal.mem_span_singleton] at hx₁ hx₂
    obtain ⟨u, rfl⟩ := hx₁
    obtain ⟨v, hv⟩ := hx₂
    calc
      (1 - e) * u = ((1 - e) * u) * (1 - e) + ((1 - e) * u) * e := by ring
      _ = (e * v) * (1 - e) + ((1 - e) * u) * e := by rw [hv]
      _ = ((1 - e) * e) * v + ((1 - e) * e) * u := by ring
      _ = 0 := by rw [h1ee, zero_mul, zero_mul, add_zero]
  have hcop : IsCoprime I₁ I₂ :=
    Ideal.isCoprime_iff_exists.mpr
      ⟨1 - e, Ideal.subset_span rfl, e, Ideal.subset_span rfl, sub_add_cancel 1 e⟩
  have hsurj : Function.Surjective ψ := by
    intro ⟨q₁, q₂⟩
    let I : Bool → Ideal A := fun b ↦ Bool.rec I₂ I₁ b
    have hpair : Pairwise (fun b₁ b₂ ↦ IsCoprime (I b₁) (I b₂)) := by
      intro b₁ b₂ hne
      cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact hcop.symm
      · exact hcop
      · exact absurd rfl hne
    obtain ⟨⟨x⟩, hx⟩ := Ideal.quotientInfToPiQuotient_surj hpair (fun b ↦ Bool.rec q₂ q₁ b)
    refine ⟨x, Prod.ext ?_ ?_⟩
    · exact congrFun hx true
    · exact congrFun hx false
  AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩

/-- Every finite-dimensional reduced nontrivial commutative algebra over a field `F` is
isomorphic as an `F`-algebra to a finite product `F₁ × ⋯ × Fₙ` (`n ≥ 1`) of finite field
extensions of `F`. -/
theorem algEquiv_pi_fields_of_isReduced {F : Type*} (A : Type u) [Field F] [CommRing A]
    [Algebra F A] [Module.Finite F A] [IsReduced A] [Nontrivial A] :
    ∃ (n : ℕ) (E : Fin n → Type u) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra F (E i))
      (_ : ∀ i, Module.Finite F (E i)), 1 ≤ n ∧ Nonempty (A ≃ₐ[F] ∀ i, E i) := by
  classical
  have hind : ∀ (m : ℕ) (A : Type u) [CommRing A] [Algebra F A] [Module.Finite F A]
      [IsReduced A] [Nontrivial A], Module.finrank F A = m →
      ∃ (n : ℕ) (E : Fin n → Type u) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra F (E i))
        (_ : ∀ i, Module.Finite F (E i)), 1 ≤ n ∧ Nonempty (A ≃ₐ[F] ∀ i, E i) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro A _ _ _ _ _ hm
      by_cases hfield : ∀ a : A, a ≠ 0 → IsUnit a
      · have hbot : (⊥ : Ideal A).IsMaximal :=
          ⟨bot_ne_top, fun J hJ ↦ (eq_top_iff.mpr (by
            obtain ⟨x, hxJ, hx0⟩ := IsConcreteLE.exists_of_lt hJ
            exact (Ideal.eq_top_of_isUnit_mem J hxJ (hfield x hx0)).ge))⟩
        refine ⟨1, fun _ ↦ A ⧸ (⊥ : Ideal A), fun _ ↦ Ideal.Quotient.field ⊥,
          fun _ ↦ inferInstance, fun _ ↦ inferInstance, le_rfl, ⟨?_⟩⟩
        exact (AlgEquiv.quotientBot F A).symm.trans
          (AlgEquiv.funUnique F (Fin 1) (A ⧸ (⊥ : Ideal A))).symm
      · push Not at hfield
        obtain ⟨a, ha0, ha_unit⟩ := hfield
        obtain ⟨e, he0, he1, hee⟩ := exists_idempotent_split_of_nonunit (F := F) ha0 ha_unit
        let I₁ : Ideal A := Ideal.span ({1 - e} : Set A)
        let I₂ : Ideal A := Ideal.span ({e} : Set A)
        let eProd := chineseRemainderProdOfIdempotent (F := F) hee
        have h1ee : (1 - e) * e = 0 := by linear_combination -hee
        have _ : Nontrivial (A ⧸ I₁) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
          have h1 : (1 : A) ∈ I₁ := htop ▸ Submodule.mem_top
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
          apply he0
          calc
            e = e * 1 := (mul_one e).symm
            _ = e * ((1 - e) * u) := by rw [← hu]
            _ = ((1 - e) * e) * u := by ring
            _ = 0 := by rw [h1ee, zero_mul]
        have _ : Nontrivial (A ⧸ I₂) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
          have h1 : (1 : A) ∈ I₂ := htop ▸ Submodule.mem_top
          obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h1
          apply he1
          calc
            1 - e = (1 - e) * 1 := (mul_one (1 - e)).symm
            _ = (1 - e) * (e * v) := by rw [← hv]
            _ = ((1 - e) * e) * v := by ring
            _ = 0 := by rw [h1ee, zero_mul]
        obtain ⟨hred₁, hred₂⟩ := isReduced_quotient_of_algEquiv_prod eProd
        have hdim : Module.finrank F A =
            Module.finrank F (A ⧸ I₁) + Module.finrank F (A ⧸ I₂) := by
          rw [eProd.toLinearEquiv.finrank_eq, Module.finrank_prod]
        have hpos₁ : 0 < Module.finrank F (A ⧸ I₁) := Module.finrank_pos
        have hpos₂ : 0 < Module.finrank F (A ⧸ I₂) := Module.finrank_pos
        have hlt₁ : Module.finrank F (A ⧸ I₁) < m := by omega
        have hlt₂ : Module.finrank F (A ⧸ I₂) < m := by omega
        obtain ⟨n₁, E₁, hF₁, hA₁, hFin₁, hn₁, ⟨e₁⟩⟩ := ih _ hlt₁ (A ⧸ I₁) rfl
        obtain ⟨n₂, E₂, hF₂, hA₂, hFin₂, hn₂, ⟨e₂⟩⟩ := ih _ hlt₂ (A ⧸ I₂) rfl
        refine ⟨n₁ + n₂, fun k ↦ sumElimType E₁ E₂ (finSumFinEquiv.symm k),
          fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
          by omega, ⟨?_⟩⟩
        exact eProd.trans ((AlgEquiv.prodCongr e₁ e₂).trans (prodPiAlgEquiv E₁ E₂))
  exact hind (Module.finrank F A) A rfl

end ProductDecomposition

section Semilocal

variable {R : Type*} [CommRing R] {n : ℕ} {F : Fin n → Type*} [∀ i, Field (F i)]

/-- The `i`-th canonical projection `R →+* F i` induced by an isomorphism
`e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i`. -/
def projectionOfEquivPi (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) (i : Fin n) : R →+* F i :=
  (Pi.evalRingHom F i).comp (e.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R)))

@[simp]
theorem projectionOfEquivPi_apply (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) (i : Fin n) (r : R) :
    projectionOfEquivPi e i r = e (Ideal.Quotient.mk (Ring.jacobson R) r) i :=
  rfl

/-- The kernel `ker(π_i)` of the `i`-th canonical projection `R →+* F i`. -/
def maximalIdealOfEquivPi (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) (i : Fin n) : Ideal R :=
  RingHom.ker (projectionOfEquivPi e i)

@[simp]
theorem mem_maximalIdealOfEquivPi_iff (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) (i : Fin n)
    (r : R) :
    r ∈ maximalIdealOfEquivPi e i ↔ projectionOfEquivPi e i r = 0 :=
  Iff.rfl

private theorem surjective_projectionOfEquivPi (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i)
    (i : Fin n) : Function.Surjective (projectionOfEquivPi e i) :=
  (Function.surjective_eval i).comp (e.surjective.comp Ideal.Quotient.mk_surjective)

/-- Each ideal `I_i = ker(π_i)` is a maximal ideal of `R`. -/
theorem isMaximal_maximalIdealOfEquivPi (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) (i : Fin n) :
    (maximalIdealOfEquivPi e i).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective
    (surjective_projectionOfEquivPi e i)).toMulEquiv.isField (Field.toIsField (F i))

/-- Every maximal ideal `I` of `R` equals `I_i = ker(π_i)` for some `i : Fin n`. -/
theorem eq_maximalIdealOfEquivPi_of_isMaximal (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i)
    (I : Ideal R) [I.IsMaximal] :
    ∃ i : Fin n, I = maximalIdealOfEquivPi e i := by
  classical
  by_cases hex : ∃ i : Fin n, I ≤ maximalIdealOfEquivPi e i
  · obtain ⟨i, hi⟩ := hex
    have _ := isMaximal_maximalIdealOfEquivPi e i
    exact ⟨i, ‹I.IsMaximal›.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hi⟩
  · exfalso
    push Not at hex
    choose x hxI hxnot using fun i ↦ IsConcreteLE.not_le_iff_exists.mp (hex i)
    have hy : ∀ i : Fin n, ∃ y : R,
        e (Ideal.Quotient.mk (Ring.jacobson R) y) =
          Pi.single i (projectionOfEquivPi e i (x i))⁻¹ := fun i ↦ by
      obtain ⟨q, hq⟩ := e.surjective (Pi.single i (projectionOfEquivPi e i (x i))⁻¹)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨y, hq⟩
    choose y hy using hy
    let s : R := ∑ i : Fin n, x i * y i
    have hsI : s ∈ I := I.sum_mem fun i _ ↦ I.mul_mem_right (y i) (hxI i)
    have hsJ : s - 1 ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      apply e.injective
      ext j
      rw [map_one]
      change projectionOfEquivPi e j s = 1
      rw [map_sum]
      have hsingle : ∀ i : Fin n,
          projectionOfEquivPi e j (x i * y i) = if i = j then 1 else 0 := fun i ↦ by
        rw [map_mul, projectionOfEquivPi_apply e j (y i), hy i]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Pi.single_eq_same]
          exact mul_inv_cancel₀ ((mem_maximalIdealOfEquivPi_iff e i (x i)).not.mp (hxnot i))
        · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ hsingle i, Finset.sum_ite_eq']
      simp
    have h1I : (1 : R) ∈ I := by
      have hsub := I.sub_mem hsI (jacobson_le_of_isMaximal I hsJ)
      simpa only [sub_sub_cancel] using hsub
    exact ‹I.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)

/-- The map `i ↦ ker(π_i)` is injective. -/
theorem maximalIdealOfEquivPi_injective (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) :
    Function.Injective (maximalIdealOfEquivPi e) := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨q, hq⟩ := e.surjective (Pi.single i (1 : F i))
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hrj : r ∈ maximalIdealOfEquivPi e j := by
    rw [mem_maximalIdealOfEquivPi_iff, projectionOfEquivPi_apply, hq,
      Pi.single_eq_of_ne (Ne.symm hne)]
  rw [← hij, mem_maximalIdealOfEquivPi_iff, projectionOfEquivPi_apply, hq,
    Pi.single_eq_same] at hrj
  exact one_ne_zero hrj

/-- Explicit bijection `Fin n ≃ MaximalSpectrum R` when `(R ⧸ Ring.jacobson R) ≃+* ∀ i, F i`. -/
noncomputable def finEquivMaximalSpectrumOfEquivPi
    (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) :
    Fin n ≃ MaximalSpectrum R :=
  Equiv.ofBijective
    (fun i ↦ ⟨maximalIdealOfEquivPi e i, isMaximal_maximalIdealOfEquivPi e i⟩)
    ⟨fun i j h ↦ maximalIdealOfEquivPi_injective e (congrArg MaximalSpectrum.asIdeal h),
      fun M ↦ by
        obtain ⟨i, hi⟩ := eq_maximalIdealOfEquivPi_of_isMaximal e M.asIdeal
        exact ⟨i, MaximalSpectrum.ext hi.symm⟩⟩

/-- If `(R ⧸ Ring.jacobson R) ≃+* ∀ i : Fin n, F i`, then `R` is semilocal (`Finite
(MaximalSpectrum R)`). -/
theorem finite_maximalSpectrum_of_equiv_pi (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i) :
    Finite (MaximalSpectrum R) :=
  Finite.of_equiv (Fin n) (finEquivMaximalSpectrumOfEquivPi e)

end Semilocal

section FiniteExtensionsSection

universe uK uL uΓ

variable {K : Type uK} {L : Type uL} {Γ₀ : Type uΓ} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀]

private theorem isReduced_quotient_jacobson (R : Type*) [CommRing R] :
    IsReduced (R ⧸ Ring.jacobson R) := by
  rw [isReduced_iff]
  intro q ⟨k, hk⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((isRadical_jacobson R) ⟨k, hk⟩)

private theorem nontrivial_quotient_jacobson (v : Valuation K Γ₀) :
    Nontrivial (integralClosure v.valuationSubring L ⧸
      Ring.jacobson (integralClosure v.valuationSubring L)) := by
  let R := integralClosure v.valuationSubring L
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : R) ∈ Ring.jacobson R := htop ▸ Submodule.mem_top
  have h1v : (1 : v.valuationSubring) ∈
      (Ring.jacobson R).comap (algebraMap v.valuationSubring R) := by
    simpa only [Ideal.mem_comap, map_one] using h1
  rw [jacobson_comap_valuationSubring] at h1v
  exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)

private theorem exists_fin_equiv_valuationSubring_comap (v : Valuation K Γ₀) [Module.Finite K L] :
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty
      (Fin n ≃ { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring }) := by
  let R := integralClosure v.valuationSubring L
  have _ : Module.Finite (IsLocalRing.ResidueField v.valuationSubring) (R ⧸ Ring.jacobson R) :=
    finite_quotient_jacobson v
  have _ : IsReduced (R ⧸ Ring.jacobson R) := isReduced_quotient_jacobson R
  have _ : Nontrivial (R ⧸ Ring.jacobson R) := nontrivial_quotient_jacobson v
  obtain ⟨n, E, hF, _, _, hn, ⟨eAlg⟩⟩ :=
    algEquiv_pi_fields_of_isReduced (F := IsLocalRing.ResidueField v.valuationSubring)
      (R ⧸ Ring.jacobson R)
  refine ⟨n, hn, ⟨?_⟩⟩
  exact (finEquivMaximalSpectrumOfEquivPi eAlg.toRingEquiv).trans
    (maximalSpectrumEquivValuationSubring v)

/-- For a finite field extension `L / K` and a valuation `v` on `K`, there are finitely many
valuation subrings of `L` extending `v.valuationSubring`. -/
theorem finite_valuationSubring_comap (v : Valuation K Γ₀) [Module.Finite K L] :
    Finite { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring } := by
  obtain ⟨n, _, ⟨e⟩⟩ := exists_fin_equiv_valuationSubring_comap (L := L) v
  exact Finite.of_equiv (Fin n) e

/-- For a finite field extension `L / K` and a valuation `v` on `K`, there exists at least one
valuation subring of `L` extending `v.valuationSubring` (without using Zorn's lemma). -/
theorem nonempty_valuationSubring_comap (v : Valuation K Γ₀) [Module.Finite K L] :
    Nonempty { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring } := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_fin_equiv_valuationSubring_comap (L := L) v
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨e (Classical.arbitrary (Fin n))⟩

/-- A valuation subring `W` of `L` extending `v.valuationSubring` induces a valuation extension
`v.HasExtension W.valuation`. -/
theorem hasExtension_of_valuationSubring_comap (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    v.HasExtension W.valuation :=
  ⟨Valuation.isEquiv_of_val_le_one fun x ↦ by
    rw [Valuation.comap_apply, W.valuation_le_one_iff, ← ValuationSubring.mem_comap, hW,
      Valuation.mem_valuationSubring_iff]⟩

/-- Choice-free existence of an extension of a valuation `v` on `K` to a finite field extension
`L / K`. -/
theorem exists_valuation_hasExtension (v : Valuation K Γ₀) [Module.Finite K L] :
    ∃ (Γw : Type uL) (_ : LinearOrderedCommGroupWithZero Γw) (w : Valuation L Γw),
      v.HasExtension w := by
  obtain ⟨W⟩ := nonempty_valuationSubring_comap (L := L) v
  exact ⟨W.1.ValueGroup, inferInstance, W.1.valuation,
    hasExtension_of_valuationSubring_comap v W.1 W.2⟩

/-- The canonical `κ_v`-algebra homomorphism
`R / J(R) →ₐ[κ_v] ∏ i, IsLocalRing.ResidueField (W i)` sending
`r + J(R) ↦ (r + m_{W_i})_i` for a family of valuation subrings `W i` of `L` extending `O_v`. -/
noncomputable def quotientJacobsonToPiResidueField (v : Valuation K Γ₀) {n : ℕ}
    (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i))]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i)) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i)
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [hW i]; exact a.2)⟩) :
    (integralClosure v.valuationSubring L ⧸
      Ring.jacobson (integralClosure v.valuationSubring L)) →ₐ[
        IsLocalRing.ResidueField v.valuationSubring]
      ∀ i : Fin n, IsLocalRing.ResidueField (W i) := by
  let R := integralClosure v.valuationSubring L
  let φ : R →+* ∀ i : Fin n, IsLocalRing.ResidueField (W i) :=
    RingHom.pi fun i ↦ (IsLocalRing.residue (W i)).comp (inclusionOfComapEq v (W i) (hW i))
  have hker : ∀ a ∈ Ring.jacobson R, φ a = 0 := by
    intro r hr
    ext i
    have _ : (maximalIdealComap v (W i) (hW i)).IsMaximal :=
      isMaximal_maximalIdealComap v (W i) (hW i)
    have hmem : r ∈ maximalIdealComap v (W i) (hW i) := jacobson_le_of_isMaximal _ hr
    change IsLocalRing.residue (W i) (inclusionOfComapEq v (W i) (hW i) r) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact hmem
  refine { Ideal.Quotient.lift (Ring.jacobson R) φ hker with commutes' := fun q ↦ ?_ }
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  ext i
  change Ideal.Quotient.lift (Ring.jacobson R) φ hker
    (Ideal.Quotient.mk (Ring.jacobson R) (algebraMap v.valuationSubring R a)) i =
    algebraMap (IsLocalRing.ResidueField v.valuationSubring) (IsLocalRing.ResidueField (W i))
      (IsLocalRing.residue v.valuationSubring a)
  rw [Ideal.Quotient.lift_mk, halg i a]
  rfl

@[simp]
theorem quotientJacobsonToPiResidueField_mk (v : Valuation K Γ₀) {n : ℕ}
    (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i))]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i)) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i)
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [hW i]; exact a.2)⟩)
    (r : integralClosure v.valuationSubring L) (i : Fin n) :
    quotientJacobsonToPiResidueField v W hW halg
      (Ideal.Quotient.mk (Ring.jacobson (integralClosure v.valuationSubring L)) r) i =
      IsLocalRing.residue (W i) (inclusionOfComapEq v (W i) (hW i) r) :=
  rfl

private theorem surjective_residue_comp_inclusionOfComapEq (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    Function.Surjective
      ((IsLocalRing.residue W).comp (inclusionOfComapEq v W hW)) := by
  let R := integralClosure v.valuationSubring L
  let I := maximalIdealComap v W hW
  have hImax : I.IsMaximal := isMaximal_maximalIdealComap v W hW
  intro q
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective q
  have hyW : (y : L) ∈ valuationSubringOfPrime v I
      (comap_eq_maximalIdeal_of_isMaximal v I) := by
    rw [valuationSubringOfPrime_maximalIdealComap v W hW]
    exact y.2
  rw [mem_valuationSubringOfPrime_iff] at hyW
  obtain ⟨a, s, hsI, hys⟩ := hyW
  obtain ⟨t, m, hmI, hst⟩ := Ideal.IsMaximal.exists_inv hImax hsI
  refine ⟨a * t, ?_⟩
  rw [RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hs_not_m : inclusionOfComapEq v W hW s ∉ maximalIdeal W := hsI
  have hm_m : inclusionOfComapEq v W hW m ∈ maximalIdeal W := hmI
  have hmul : inclusionOfComapEq v W hW s * (y - inclusionOfComapEq v W hW (a * t)) =
      inclusionOfComapEq v W hW (a * m) := by
    ext
    have hs0 : (s : L) ≠ 0 := fun h0 ↦ hsI (by
      have : s = 0 := Subtype.ext h0
      rw [this]
      exact I.zero_mem)
    have hstL : (s : L) * (t : L) + (m : L) = 1 := by
      have h := congrArg Subtype.val hst
      change (t : L) * (s : L) + (m : L) = 1 at h
      linear_combination h
    calc
      (s : L) * ((y : L) - (a : L) * (t : L))
        = (s : L) * ((a : L) * (s : L)⁻¹) - (a : L) * ((s : L) * (t : L)) := by
          rw [hys]; ring
      _ = (a : L) * ((s : L) * (s : L)⁻¹) - (a : L) * (1 - (m : L)) := by
          rw [eq_sub_of_add_eq hstL]; ring
      _ = (a : L) * (m : L) := by rw [mul_inv_cancel₀ hs0]; ring
  have hmem_prod :
      inclusionOfComapEq v W hW s * (y - inclusionOfComapEq v W hW (a * t)) ∈ maximalIdeal W := by
    rw [hmul, map_mul]
    exact (maximalIdeal W).mul_mem_left _ hm_m
  exact ((Ideal.IsMaximal.isPrime inferInstance).mem_or_mem hmem_prod).resolve_left hs_not_m

/-- For any finite family of pairwise distinct valuation subrings `W_1, ..., W_n` of `L` extending
`v.valuationSubring`, the canonical map `R / J(R) → ∏ i, κ_{W_i}` is surjective. -/
theorem surjective_quotientJacobsonToPiResidueField (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] {n : ℕ} (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    (hne : Pairwise (fun i j ↦ W i ≠ W j))
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i))]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i)) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i)
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [hW i]; exact a.2)⟩) :
    Function.Surjective (quotientJacobsonToPiResidueField v W hW halg) := by
  let R := integralClosure v.valuationSubring L
  let I : Fin n → Ideal R := fun i ↦ maximalIdealComap v (W i) (hW i)
  have hmax : ∀ i, (I i).IsMaximal := fun i ↦ isMaximal_maximalIdealComap v (W i) (hW i)
  have hcop : Pairwise (fun i j ↦ IsCoprime (I i) (I j)) := by
    intro i j hij
    have _ := hmax i
    have _ := hmax j
    refine Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hmax i) (hmax j) fun hIJ ↦ hne hij ?_)
    have hWi := valuationSubringOfPrime_maximalIdealComap v (W i) (hW i)
    have hWj := valuationSubringOfPrime_maximalIdealComap v (W j) (hW j)
    rw [← hWi, ← hWj]
    congr 1
  intro g
  choose r hr using fun i ↦ surjective_residue_comp_inclusionOfComapEq v (W i) (hW i) (g i)
  obtain ⟨⟨x⟩, hx⟩ :=
    Ideal.quotientInfToPiQuotient_surj hcop (fun i ↦ Ideal.Quotient.mk (I i) (r i))
  refine ⟨Ideal.Quotient.mk (Ring.jacobson R) x, ?_⟩
  ext i
  rw [quotientJacobsonToPiResidueField_mk]
  have hxi : x - r i ∈ I i := Ideal.Quotient.eq.mp (congrFun hx i)
  have hzero : IsLocalRing.residue (W i) (inclusionOfComapEq v (W i) (hW i) (x - r i)) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact hxi
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero.trans (hr i)

/-- When `L / K` is finite and `W : Fin n ≃ { W : ValuationSubring L // W.comap ... = O_v }`
enumerates all valuation subrings of `L` extending `v.valuationSubring`, the canonical map
`R / J(R) →ₐ[κ_v] ∏ i, κ_{W_i}` is bijective. -/
theorem bijective_quotientJacobsonToPiResidueField (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ}
    (W : Fin n ≃ { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring })
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i).1)]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i).1) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i).1
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [(W i).2]; exact a.2)⟩) :
    Function.Bijective
      (quotientJacobsonToPiResidueField v (fun i ↦ (W i).1) (fun i ↦ (W i).2) halg) := by
  refine ⟨?_, surjective_quotientJacobsonToPiResidueField v (fun i ↦ (W i).1)
    (fun i ↦ (W i).2) (fun i j hij h ↦ hij (W.injective (Subtype.ext h))) halg⟩
  let R := integralClosure v.valuationSubring L
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr_all : ∀ (M : Ideal R) [M.IsMaximal], r ∈ M := by
    intro M hM
    let W₀ := (maximalSpectrumEquivValuationSubring v) ⟨M, hM⟩
    obtain ⟨i, hi⟩ := W.surjective W₀
    have hqi := congrFun hq i
    rw [quotientJacobsonToPiResidueField_mk, Pi.zero_apply,
      IsLocalRing.residue_eq_zero_iff] at hqi
    have hM_eq : M = maximalIdealComap v (W i).1 (W i).2 := by
      have hsymm := congrArg MaximalSpectrum.asIdeal
        ((maximalSpectrumEquivValuationSubring v).left_inv ⟨M, hM⟩)
      simpa [W₀, ← hi] using hsymm.symm
    rwa [hM_eq]
  have _ : Module.Finite (IsLocalRing.ResidueField v.valuationSubring) (R ⧸ Ring.jacobson R) :=
    finite_quotient_jacobson v
  have _ : IsReduced (R ⧸ Ring.jacobson R) := isReduced_quotient_jacobson R
  have _ : Nontrivial (R ⧸ Ring.jacobson R) := nontrivial_quotient_jacobson v
  obtain ⟨m, E, hF, _, _, _, ⟨eAlg⟩⟩ :=
    algEquiv_pi_fields_of_isReduced (F := IsLocalRing.ResidueField v.valuationSubring)
      (R ⧸ Ring.jacobson R)
  rw [Ideal.Quotient.eq_zero_iff_mem]
  by_contra hrJ
  have hne0 : eAlg (Ideal.Quotient.mk (Ring.jacobson R) r) ≠ 0 :=
    mt (fun h ↦ eAlg.injective (h.trans (map_zero eAlg).symm))
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hrJ)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
  have _ := isMaximal_maximalIdealOfEquivPi eAlg.toRingEquiv j
  exact hj (hr_all (maximalIdealOfEquivPi eAlg.toRingEquiv j))

/-- The canonical `κ_v`-algebra isomorphism
`R / J(R) ≃ₐ[κ_v] ∏ i, IsLocalRing.ResidueField (W i).1` for any enumeration `W` of the
extensions of `v.valuationSubring` to `L`. -/
noncomputable def quotientJacobsonAlgEquivPiResidueField (v : Valuation K Γ₀)
    [Module.Finite K L] {n : ℕ}
    (W : Fin n ≃ { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring })
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i).1)]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i).1) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i).1
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [(W i).2]; exact a.2)⟩) :
    (integralClosure v.valuationSubring L ⧸
      Ring.jacobson (integralClosure v.valuationSubring L)) ≃ₐ[
        IsLocalRing.ResidueField v.valuationSubring]
      ∀ i : Fin n, IsLocalRing.ResidueField (W i).1 :=
  AlgEquiv.ofBijective
    (quotientJacobsonToPiResidueField v (fun i ↦ (W i).1) (fun i ↦ (W i).2) halg)
    (bijective_quotientJacobsonToPiResidueField v W halg)

@[simp]
theorem quotientJacobsonAlgEquivPiResidueField_mk (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ}
    (W : Fin n ≃ { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring })
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i).1)]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i).1) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i).1
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [(W i).2]; exact a.2)⟩)
    (r : integralClosure v.valuationSubring L) (i : Fin n) :
    quotientJacobsonAlgEquivPiResidueField v W halg
      (Ideal.Quotient.mk (Ring.jacobson (integralClosure v.valuationSubring L)) r) i =
      IsLocalRing.residue (W i).1 (inclusionOfComapEq v (W i).1 (W i).2 r) :=
  rfl

/-- Choice-free description of all extensions of a valuation `v` on `K` to a finite extension
`L / K`: there exist `n ≥ 1` pairwise distinct valuation subrings `W_1, ..., W_n` of `L`
exhausting all extensions of `O_v`, and `R / J(R) ≃ₐ[κ_v] ∏ i, κ_{W_i}` via
`r + J(R) ↦ (r + m_{W_i})_i`. -/
theorem exists_extensions_quotientJacobson_algEquiv (v : Valuation K Γ₀) [Module.Finite K L] :
    ∃ (n : ℕ)
      (W : Fin n ≃ { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring })
      (_ : ∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i).1)),
      1 ≤ n ∧
      Nonempty ((integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) ≃ₐ[
          IsLocalRing.ResidueField v.valuationSubring]
        ∀ i : Fin n, IsLocalRing.ResidueField (W i).1) := by
  obtain ⟨n, hn, ⟨W⟩⟩ := exists_fin_equiv_valuationSubring_comap (L := L) v
  let _ := fun i ↦ algebraResidueFieldOfComapEq v (W i).1 (W i).2
  exact ⟨n, W, inferInstance, hn,
    ⟨quotientJacobsonAlgEquivPiResidueField v W
      (fun i a ↦ algebraResidueFieldOfComapEq_algebraMap_residue v (W i).1 (W i).2 a)⟩⟩

/-- Weak approximation (integral closure form) for distinct valuation subrings of `L` extending
`v.valuationSubring`. -/
theorem exists_integralClosure_residue_eq (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    {n : ℕ} (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    (hne : Pairwise (fun i j ↦ W i ≠ W j))
    (a : ∀ i : Fin n, IsLocalRing.ResidueField (W i)) :
    ∃ r : integralClosure v.valuationSubring L,
      ∀ i, IsLocalRing.residue (W i) (inclusionOfComapEq v (W i) (hW i) r) = a i := by
  let _ := fun i ↦ algebraResidueFieldOfComapEq v (W i) (hW i)
  obtain ⟨q, hq⟩ := surjective_quotientJacobsonToPiResidueField v W hW hne
    (fun i c ↦ algebraResidueFieldOfComapEq_algebraMap_residue v (W i) (hW i) c) a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨r, fun i ↦ congrFun hq i⟩

/-- Weak approximation for distinct valuation subrings of `L` extending `v.valuationSubring`:
for any `a_i ∈ κ_{W_i}`, there exists `x ∈ L` integral over `O_v` with `x + m_{W_i} = a_i`. -/
theorem exists_isIntegral_residue_eq (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    {n : ℕ} (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    (hne : Pairwise (fun i j ↦ W i ≠ W j))
    (a : ∀ i : Fin n, IsLocalRing.ResidueField (W i)) :
    ∃ x : L, IsIntegral v.valuationSubring x ∧
      ∃ hx : ∀ i, x ∈ W i, ∀ i, IsLocalRing.residue (W i) ⟨x, hx i⟩ = a i := by
  obtain ⟨r, hr⟩ := exists_integralClosure_residue_eq v W hW hne a
  exact ⟨r, r.2, fun i ↦ integralClosure_le_of_comap_eq v (W i) (hW i) r.2, hr⟩

/-- Weak approximation for distinct valuations `w_1, ..., w_n` on `L` extending `v`:
for any `a_i ∈ κ_{w_i}`, there exists `x ∈ L` integral over `O_v` with `x + m_{w_i} = a_i`. -/
theorem exists_isIntegral_residue_eq_valuation (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (hne : Pairwise (fun i j ↦ ¬ (w i).IsEquiv (w j)))
    (a : ∀ i : Fin n, IsLocalRing.ResidueField (w i).valuationSubring) :
    ∃ x : L, IsIntegral v.valuationSubring x ∧
      ∃ hx : ∀ i, x ∈ (w i).valuationSubring,
        ∀ i, IsLocalRing.residue (w i).valuationSubring ⟨x, hx i⟩ = a i :=
  exists_isIntegral_residue_eq v (fun i ↦ (w i).valuationSubring)
    (fun i ↦ comap_valuationSubring_of_hasExtension v (w i))
    (fun _ _ hij h ↦ hne hij ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h)) a

/-- Sum of residue degrees bound (valuation subring form):
`∑ i, [κ_{W_i} : κ_v] ≤ [L : K]` for any finite family of distinct valuation subrings of `L`
extending `O_v`. -/
theorem sum_residueDegree_le_finrank_valuationSubring (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ} (W : Fin n → ValuationSubring L)
    (hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring)
    (hne : Pairwise (fun i j ↦ W i ≠ W j))
    [∀ i, Algebra (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i))]
    (halg : ∀ (i : Fin n) (a : v.valuationSubring),
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i)) (IsLocalRing.residue v.valuationSubring a) =
      IsLocalRing.residue (W i)
        ⟨algebraMap K L (a : K), ValuationSubring.mem_comap.mp (by rw [hW i]; exact a.2)⟩) :
    ∑ i : Fin n,
      Module.finrank (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (W i)) ≤
      Module.finrank K L := by
  have _ : Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) :=
    finite_quotient_jacobson v
  have hsurj : Function.Surjective (quotientJacobsonToPiResidueField v W hW halg) :=
    surjective_quotientJacobsonToPiResidueField v W hW hne halg
  have _ : ∀ i : Fin n, Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (W i)) :=
    fun i ↦ Module.Finite.of_surjective
      ((LinearMap.proj (R := IsLocalRing.ResidueField v.valuationSubring) i).comp
        (quotientJacobsonToPiResidueField v W hW halg).toLinearMap)
      ((Function.surjective_eval i).comp hsurj)
  have _ : Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (∀ i : Fin n, IsLocalRing.ResidueField (W i)) :=
    Module.Finite.of_surjective (quotientJacobsonToPiResidueField v W hW halg).toLinearMap hsurj
  have hle :=
    (quotientJacobsonToPiResidueField v W hW halg).toLinearMap.finrank_le_finrank_of_surjective
      hsurj
  rw [Module.finrank_pi_fintype] at hle
  exact hle.trans (finrank_quotient_jacobson_le v)

/-- For a finite extension `L / K` and any valuation `w` on `L` extending `v`, the residue field
`κ_w` is a finite extension of `κ_v`. -/
theorem finite_residueField_of_hasExtension (v : Valuation K Γ₀) [Module.Finite K L]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw)
    [v.HasExtension w] :
    Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField w.valuationSubring) := by
  let W : Fin 1 → ValuationSubring L := fun _ ↦ w.valuationSubring
  have hW : ∀ i, (W i).comap (algebraMap K L) = v.valuationSubring :=
    fun _ ↦ comap_valuationSubring_of_hasExtension v w
  have _ : Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (integralClosure v.valuationSubring L ⧸
        Ring.jacobson (integralClosure v.valuationSubring L)) :=
    finite_quotient_jacobson v
  have hsurj : Function.Surjective
      (quotientJacobsonToPiResidueField v W hW (fun _ _ ↦ rfl)) :=
    surjective_quotientJacobsonToPiResidueField v W hW
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ _ ↦ rfl)
  have hsurj0 : Function.Surjective
      ((LinearMap.proj (R := IsLocalRing.ResidueField v.valuationSubring) (0 : Fin 1)).comp
        (quotientJacobsonToPiResidueField v W hW (fun _ _ ↦ rfl)).toLinearMap) :=
    (Function.surjective_eval (0 : Fin 1)).comp hsurj
  exact Module.Finite.of_surjective _ hsurj0

/-- Sum of residue degrees bound: for any finite family `w_1, ..., w_n` of distinct extensions of
`v` to `L`, `∑ i, [κ_{w_i} : κ_v] ≤ [L : K]`. -/
theorem sum_residueDegree_le_finrank (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (hne : Pairwise (fun i j ↦ ¬ (w i).IsEquiv (w j))) :
    ∑ i : Fin n,
      Module.finrank (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (w i).valuationSubring) ≤
      Module.finrank K L :=
  sum_residueDegree_le_finrank_valuationSubring v (fun i ↦ (w i).valuationSubring)
    (fun i ↦ comap_valuationSubring_of_hasExtension v (w i))
    (fun _ _ hij h ↦ hne hij ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h))
    (fun _ _ ↦ rfl)

end FiniteExtensionsSection

end Papers.arxiv_2511_07177
