module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Papers.arxiv_2510_05848.BilinearRepresentation

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Primitive Binary Alternating Algebras and Small-Dimension Classification

This module develops the structural theory and small-dimension classification of primitive binary
alternating algebras over $\mathbb{F}_2 = \mathrm{ZMod}\,2$:

1. **Primitive binary alternating algebras (`IsPrimitiveBinaryAlternatingAlgebra`)**: A binary
   alternating algebra $R$ is *primitive* when $\mathrm{Ann}(R) = R^2$. Any submodule
   $U \le \mathrm{Ann}(R)$ forms a two-sided null ideal (`idealOfAnnihilatorSubmodule`), and
   quotienting by a complement $U$ of $R^2$ inside $\mathrm{Ann}(R)$ yields a primitive quotient
   algebra $R \⧸ U$ with $\dim_{\mathbb{F}_2}\mathrm{Ann}(R \⧸ U) = \dim_{\mathbb{F}_2}(R^2)$.
   Conversely, zero-padding a defining tuple (`zeroExtendAltSeq`) increases the annihilator
   dimension while preserving the square subspace and nondegeneracy.
2. **Classification of primitive algebras in small cases**:
   - Dimension bounds $1 + (m \bmod 2) \le \dim_{\mathbb{F}_2}(R^2) \le \dim_{\mathbb{F}_2}
     \Lambda_m$ for $m \ge 2$ (`primitive_finrank_squareSubspace_bounds`).
   - Uniqueness of the isomorphism class when $\dim_{\mathbb{F}_2}(R^2) = 1$ via symplectic
     normal form (`nonempty_ringEquiv_of_finrank_one`), covering all $d = 1$ and $m = 2$ rows of
     Table `tab:class`.
   - Complete two-class classification when $m = 3$ into $(E_{12}, E_{13}, E_{23})$ and
     $(E_{12}, E_{23})$ (`primitive_dim_three_classification`), plus
     $|\mathrm{GL}(6, \mathbb{F}_2)| = 20{,}158{,}709{,}760$.

## Main declarations

* `IsPrimitiveBinaryAlternatingAlgebra`, `idealOfAnnihilatorSubmodule`,
  `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl`,
  `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl_witness`,
  `annihilator_quotient_squareSubspace_eq_top`,
  `nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top`: primitivity, quotient
  reduction by central ideals, null-square quotient annihilation, and explicit witnesses.
* `zeroExtendAltSeq`, `altSeqRadical_zeroExtendAltSeq`,
  `altHorizConcat_zeroExtendAltSeq_rank`, `span_range_zeroExtendAltSeq`: zero-padding
  extension preserving radical, rank, and matrix span.
* `primitive_finrank_squareSubspace_bounds`, `primitive_dim_zero_lt_one`,
  `no_primitive_of_finrank_altMatrix_lt`, `nonempty_ringEquiv_of_finrank_one`,
  `nonempty_ringEquiv_of_finrank_two_ambient`: dimension bounds, zero-dimensional and
  over-large annihilator primitivity exclusions, and uniqueness for $\dim R^2 = 1$ (including
  $m = 2$).
* `stdThreeTwo`, `stdThreeThree`, `stdThreeTwo_nondegenerate_and_isPrimitive`,
  `stdThreeThree_nondegenerate_and_isPrimitive`,
  `areCongruentAltSubspaces_dim_three_of_finrank_two`, `primitive_dim_three_classification`,
  `nondegenerate_dim_three_pad_classification`, `natCard_generalLinearGroup_six`: $m = 3$
  primitive and zero-padded nondegenerate classifications, and $|\mathrm{GL}(6, \mathbb{F}_2)|$.

## Source correspondence

Corresponds to `SmallBibracesClassification.tex` (`arXiv:2510.05848`
v1):
* Section 3.1 (Primitive binary alternating algebras, lines 271–346, Table `\label{tab:class}`):
  `IsPrimitiveBinaryAlternatingAlgebra`, `idealOfAnnihilatorSubmodule`,
  `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl`,
  `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl_witness`,
  `annihilator_quotient_squareSubspace_eq_top`,
  `nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top`, `zeroExtendAltSeq`,
  `primitive_finrank_squareSubspace_bounds`, `primitive_dim_zero_lt_one`,
  `no_primitive_of_finrank_altMatrix_lt`, `nonempty_ringEquiv_of_finrank_one`,
  `nonempty_ringEquiv_of_finrank_two_ambient`, `stdThreeTwo_nondegenerate_and_isPrimitive`,
  `stdThreeThree_nondegenerate_and_isPrimitive`, `primitive_dim_three_classification`,
  `nondegenerate_dim_three_pad_classification`, `natCard_generalLinearGroup_six`.
  - Note on Definition (line 281): the source writes $\mathrm{Ann}(R / R^2) = 0$ alongside
    *"or, equivalently, $W = R^2$"*, whereas $\mathrm{Ann}(R / R^2) = R / R^2$ identically for
    every binary alternating algebra (proved in `annihilator_quotient_squareSubspace_eq_top` and
    illustrated by `nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top`); the intended
    condition is $\mathrm{Ann}(R) / R^2 = 0$, i.e. $\mathrm{Ann}(R) = R^2$.
  - Note on Proposition item 1 (line 292): the lower bound $1 + (m \bmod 2) \le \dim(R^2)$
    implicitly assumes $m \ge 2$ (since $m = 0$ is the zero algebra with $\dim(R^2) = 0$, proved
    in `primitive_dim_zero_lt_one`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Primitive Binary Alternating Algebras, Quotients, and Zero-Padding -/

section Primitivity

variable {R : Type*} [NonUnitalRing R] [Module (ZMod 2) R]

variable (R) in
/-- A binary alternating algebra $R$ is **primitive** if its annihilator coincides with its
square subspace: $\mathrm{Ann}(R) = R^2$ (equivalently, $\mathrm{Ann}(R) / R^2 = 0$). -/
def IsPrimitiveBinaryAlternatingAlgebra : Prop :=
  BinaryAlternatingAlgebra.annihilator R = BinaryAlternatingAlgebra.squareSubspace R

@[simp, grind =]
theorem isPrimitiveBinaryAlternatingAlgebra_iff :
    IsPrimitiveBinaryAlternatingAlgebra R ↔
      BinaryAlternatingAlgebra.annihilator R = BinaryAlternatingAlgebra.squareSubspace R :=
  Iff.rfl

variable [IsBinaryAlternatingAlgebra R]

/-- Any $\mathbb{F}_2$-subspace $U \le \mathrm{Ann}(R)$ is a two-sided ideal of $R$ on which
multiplication vanishes identically. -/
@[expose] def idealOfAnnihilatorSubmodule (U : Submodule (ZMod 2) R)
    (hU : U ≤ BinaryAlternatingAlgebra.annihilator R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (U : Set R)
    (Submodule.zero_mem U)
    (fun ha hb ↦ Submodule.add_mem U ha hb)
    (fun ha ↦ Submodule.neg_mem U ha)
    (fun {a} b ha ↦ by
      have hab : a * b = 0 :=
        (BinaryAlternatingAlgebra.mem_annihilator_iff_mul_right (a := b)).mp (hU ha) a
      rw [hab]
      exact Submodule.zero_mem U)
    (fun a {b} hb ↦ by
      have hab : a * b = 0 := (BinaryAlternatingAlgebra.mem_annihilator_iff (a := a)).mp (hU hb) b
      rw [hab]
      exact Submodule.zero_mem U)

/-- Inherited `Module (ZMod 2)` structure on the quotient ring $R \⧸ I$ by a two-sided ideal $I$.
-/
scoped instance instModuleZModTwoQuotient (I : TwoSidedIdeal R) :
    Module (ZMod 2) I.ringCon.Quotient where
  smul c x :=
    Quotient.liftOn' x (fun r ↦ I.ringCon.toQuotient (c • r)) fun r₁ r₂ hr ↦ by
      apply Quotient.sound'
      have hc : c = 0 ∨ c = 1 := by generalize c = y; revert y; decide
      rcases hc with rfl | rfl
      · simp
      · simpa using hr
  one_smul x := Quotient.inductionOn' x fun r ↦ congrArg I.ringCon.toQuotient (one_smul (ZMod 2) r)
  mul_smul c₁ c₂ x :=
    Quotient.inductionOn' x fun r ↦ congrArg I.ringCon.toQuotient (mul_smul c₁ c₂ r)
  smul_zero c := congrArg I.ringCon.toQuotient (smul_zero c)
  smul_add c x y :=
    Quotient.inductionOn₂' x y fun r₁ r₂ ↦ congrArg I.ringCon.toQuotient (smul_add c r₁ r₂)
  add_smul c₁ c₂ x :=
    Quotient.inductionOn' x fun r ↦ congrArg I.ringCon.toQuotient (add_smul c₁ c₂ r)
  zero_smul x :=
    Quotient.inductionOn' x fun r ↦ congrArg I.ringCon.toQuotient (zero_smul (ZMod 2) r)

/-- Any quotient $R \⧸ I$ of a binary alternating algebra $R$ by a two-sided ideal $I$ is again a
binary alternating algebra. -/
scoped instance instIsBinaryAlternatingAlgebraQuotient (I : TwoSidedIdeal R) :
    IsBinaryAlternatingAlgebra I.ringCon.Quotient where
  mul_self x := Quotient.inductionOn' x fun r ↦ by
    change I.ringCon.toQuotient (r * r) = I.ringCon.toQuotient 0
    rw [BinaryAlternatingAlgebra.mul_self_eq_zero]
  mul_mul_zero x y z := Quotient.inductionOn₃' x y z fun a b c ↦ by
    change I.ringCon.toQuotient (a * b * c) = I.ringCon.toQuotient 0
    rw [BinaryAlternatingAlgebra.mul_mul_eq_zero]

/-- If $\mathrm{Ann}(R) = R^2 \oplus U$ (i.e. $R^2 \sqcup U = \mathrm{Ann}(R)$ and
$R^2 \sqcap U = \bot$), then the quotient algebra $R \⧸ U$ is primitive. -/
theorem isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl (U : Submodule (ZMod 2) R)
    (hsup : BinaryAlternatingAlgebra.squareSubspace R ⊔ U = BinaryAlternatingAlgebra.annihilator R)
    (hdisj : Disjoint (BinaryAlternatingAlgebra.squareSubspace R) U) :
    let hU : U ≤ BinaryAlternatingAlgebra.annihilator R := hsup ▸ le_sup_right
    IsPrimitiveBinaryAlternatingAlgebra (idealOfAnnihilatorSubmodule U hU).ringCon.Quotient := by
  intro hU
  let I := idealOfAnnihilatorSubmodule U hU
  rw [isPrimitiveBinaryAlternatingAlgebra_iff]
  apply le_antisymm _ BinaryAlternatingAlgebra.squareSubspace_le_annihilator
  intro q hq
  refine Quotient.inductionOn' q (fun r hr ↦ ?_) hq
  change I.ringCon.toQuotient r ∈ BinaryAlternatingAlgebra.annihilator I.ringCon.Quotient at hr
  have hr_ann : r ∈ BinaryAlternatingAlgebra.annihilator R := by
    rw [BinaryAlternatingAlgebra.mem_annihilator_iff] at hr
    rw [BinaryAlternatingAlgebra.mem_annihilator_iff]
    intro x
    have hrx0 : I.ringCon.toQuotient (r * x) = I.ringCon.toQuotient 0 := hr (I.ringCon.toQuotient x)
    have hmemU : r * x ∈ U := by
      have hrel : I.ringCon (r * x) 0 := Quotient.exact' hrx0
      have hmemI : r * x ∈ I := (TwoSidedIdeal.mem_iff I (r * x)).mpr hrel
      dsimp only [I, idealOfAnnihilatorSubmodule] at hmemI
      rw [TwoSidedIdeal.mem_mk'] at hmemI
      exact hmemI
    have hmemSq : r * x ∈ BinaryAlternatingAlgebra.squareSubspace R :=
      BinaryAlternatingAlgebra.mul_mem_squareSubspace r x
    have hboth : r * x ∈ BinaryAlternatingAlgebra.squareSubspace R ⊓ U := ⟨hmemSq, hmemU⟩
    rwa [hdisj.eq_bot, Submodule.mem_bot] at hboth
  rw [← hsup] at hr_ann
  obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hr_ann
  have hu_zero : I.ringCon.toQuotient u = I.ringCon.toQuotient 0 := by
    apply Quotient.sound'
    change I.ringCon u 0
    rw [← TwoSidedIdeal.mem_iff]
    dsimp only [I, idealOfAnnihilatorSubmodule]
    rw [TwoSidedIdeal.mem_mk']
    exact hu
  have hsum : I.ringCon.toQuotient (s + u) = I.ringCon.toQuotient s := by
    change I.ringCon.toQuotient s + I.ringCon.toQuotient u = I.ringCon.toQuotient s
    rw [hu_zero]
    exact add_zero (I.ringCon.toQuotient s)
  change I.ringCon.toQuotient (s + u) ∈ _
  rw [hsum]
  refine Submodule.span_induction (fun z hz ↦ ?_)
    (by
      have h0 : I.ringCon.toQuotient 0 = (0 : I.ringCon.Quotient) := rfl
      rw [h0]
      exact Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ by
      change I.ringCon.toQuotient a + I.ringCon.toQuotient b ∈ _
      exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by
      change c • I.ringCon.toQuotient a ∈ _
      exact Submodule.smul_mem _ c ha) hs
  rcases hz with ⟨x, y, rfl⟩
  exact BinaryAlternatingAlgebra.mul_mem_squareSubspace
    (I.ringCon.toQuotient x) (I.ringCon.toQuotient y)

end Primitivity

section QuotientAnnihilator

private noncomputable def quotientLinearEquivSubmoduleQuotient {R : Type*} [NonUnitalRing R]
    [Module (ZMod 2) R] [IsBinaryAlternatingAlgebra R] (U : Submodule (ZMod 2) R)
    (hU : U ≤ BinaryAlternatingAlgebra.annihilator R) :
    (R ⧸ U) ≃ₗ[ZMod 2] (idealOfAnnihilatorSubmodule U hU).ringCon.Quotient := by
  let I := idealOfAnnihilatorSubmodule U hU
  let φ : R →ₗ[ZMod 2] I.ringCon.Quotient :=
    { toFun := fun r ↦ I.ringCon.toQuotient r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker φ = U := by
    ext r
    rw [LinearMap.mem_ker]
    change I.ringCon.toQuotient r = I.ringCon.toQuotient 0 ↔ r ∈ U
    rw [RingCon.eq I.ringCon, ← TwoSidedIdeal.mem_iff]
    dsimp only [I, idealOfAnnihilatorSubmodule]
    rw [TwoSidedIdeal.mem_mk']
    rfl
  have hsurj : Function.Surjective (U.liftQ φ hker.ge) := by
    intro q
    refine Quotient.inductionOn' q fun r ↦ ⟨U.mkQ r, ?_⟩
    exact LinearMap.congr_fun (U.liftQ_mkQ φ hker.ge) r
  have hinj : Function.Injective (U.liftQ φ hker.ge) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot U φ hker.ge hker.le
  exact LinearEquiv.ofBijective (U.liftQ φ hker.ge) ⟨hinj, hsurj⟩

/-- For any binary alternating algebra $R$, the quotient $R \⧸ R^2$ has identically zero
multiplication and hence satisfies $\mathrm{Ann}(R \⧸ R^2) = R \⧸ R^2$. -/
theorem annihilator_quotient_squareSubspace_eq_top {R : Type*} [NonUnitalRing R]
    [Module (ZMod 2) R] [IsBinaryAlternatingAlgebra R] :
    let I := idealOfAnnihilatorSubmodule (BinaryAlternatingAlgebra.squareSubspace R)
      BinaryAlternatingAlgebra.squareSubspace_le_annihilator
    BinaryAlternatingAlgebra.annihilator I.ringCon.Quotient = ⊤ := by
  intro I
  rw [Submodule.eq_top_iff']
  intro q
  rw [BinaryAlternatingAlgebra.mem_annihilator_iff]
  intro q'
  refine Quotient.inductionOn₂' q q' fun r₁ r₂ ↦ ?_
  change I.ringCon.toQuotient (r₁ * r₂) = I.ringCon.toQuotient 0
  apply Quotient.sound'
  change I.ringCon (r₁ * r₂) 0
  rw [← TwoSidedIdeal.mem_iff]
  dsimp only [I, idealOfAnnihilatorSubmodule]
  rw [TwoSidedIdeal.mem_mk']
  exact BinaryAlternatingAlgebra.mul_mem_squareSubspace r₁ r₂

/-- The $3$-dimensional binary alternating algebra `BinaryBibrace.nontrivialFin3AlternatingAlgebra`
is primitive ($\mathrm{Ann}(R) = R^2$), whereas its quotient $R \⧸ R^2$ satisfies
$\mathrm{Ann}(R \⧸ R^2) = \top$ of $\mathbb{F}_2$-dimension $2 \ne 0$. -/
theorem nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top :
    let R := BinaryBibrace.nontrivialFin3AlternatingAlgebra.AlgSpace
    let I := idealOfAnnihilatorSubmodule (BinaryAlternatingAlgebra.squareSubspace R)
      BinaryAlternatingAlgebra.squareSubspace_le_annihilator
    IsPrimitiveBinaryAlternatingAlgebra R ∧
      BinaryAlternatingAlgebra.annihilator I.ringCon.Quotient = ⊤ ∧
      Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.annihilator I.ringCon.Quotient) = 2 := by
  intro R I
  let A := BinaryBibrace.nontrivialFin3AlternatingAlgebra
  let e₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 3 → ZMod 2 := Pi.single 1 1
  let e₂ : Fin 3 → ZMod 2 := Pi.single 2 1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have he2_mem : A.toAlgSpace e₂ ∈ BinaryAlternatingAlgebra.squareSubspace R := by
    have hmul : A.toAlgSpace e₀ * A.toAlgSpace e₁ = A.toAlgSpace e₂ := by
      apply A.ofAlgSpace.injective
      ext i
      rw [A.ofAlgSpace_mul, A.ofAlgSpace_toAlgSpace, A.ofAlgSpace_toAlgSpace,
        A.ofAlgSpace_toAlgSpace, BinaryBibrace.nontrivialFin3AlternatingAlgebra_mul_apply]
      have hval : (if i = 2 then e₀ 0 * e₁ 1 + e₀ 1 * e₁ 0 else 0) = if i = 2 then 1 else 0 := by
        split_ifs
        · dsimp only [e₀, e₁]
          rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h10,
            Pi.single_eq_of_ne h01, mul_one, mul_zero, add_zero]
        · rfl
      rw [hval]
      dsimp only [e₂]
      rw [Pi.single_apply]
    rw [← hmul]
    exact BinaryAlternatingAlgebra.mul_mem_squareSubspace _ _
  have hann_le : BinaryAlternatingAlgebra.annihilator R ≤
      Submodule.span (ZMod 2) {A.toAlgSpace e₂} := by
    intro a ha
    rw [BinaryAlternatingAlgebra.mem_annihilator_iff] at ha
    have ha0 : (A.ofAlgSpace a) 0 = 0 := by
      have h2 := congrArg (fun z ↦ (A.ofAlgSpace z) 2) (ha (A.toAlgSpace e₁))
      rw [A.ofAlgSpace_mul, A.ofAlgSpace_toAlgSpace, A.ofAlgSpace_zero, Pi.zero_apply,
        BinaryBibrace.nontrivialFin3AlternatingAlgebra_mul_apply] at h2
      split_ifs at h2 with h
      · dsimp only [e₁] at h2
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h01, mul_one, mul_zero, add_zero] at h2
        exact h2
      · exact absurd rfl h
    have ha1 : (A.ofAlgSpace a) 1 = 0 := by
      have h2 := congrArg (fun z ↦ (A.ofAlgSpace z) 2) (ha (A.toAlgSpace e₀))
      rw [A.ofAlgSpace_mul, A.ofAlgSpace_toAlgSpace, A.ofAlgSpace_zero, Pi.zero_apply,
        BinaryBibrace.nontrivialFin3AlternatingAlgebra_mul_apply] at h2
      split_ifs at h2 with h
      · dsimp only [e₀] at h2
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h10, mul_zero, mul_one, zero_add] at h2
        exact h2
      · exact absurd rfl h
    rw [Submodule.mem_span_singleton]
    refine ⟨(A.ofAlgSpace a) 2, ?_⟩
    apply A.ofAlgSpace.injective
    ext i
    dsimp only [e₂]
    rw [A.ofAlgSpace_smul, A.ofAlgSpace_toAlgSpace, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    fin_cases i
    · split_ifs with h
      · exfalso; revert h; decide
      · rw [mul_zero]; exact ha0.symm
    · split_ifs with h
      · exfalso; revert h; decide
      · rw [mul_zero]; exact ha1.symm
    · split_ifs with h
      · rw [mul_one]; rfl
      · exfalso; apply h; decide
  have hspan_le_sq : Submodule.span (ZMod 2) {A.toAlgSpace e₂} ≤
      BinaryAlternatingAlgebra.squareSubspace R :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he2_mem)
  have hsq_eq : BinaryAlternatingAlgebra.squareSubspace R =
      Submodule.span (ZMod 2) {A.toAlgSpace e₂} :=
    le_antisymm (le_trans BinaryAlternatingAlgebra.squareSubspace_le_annihilator hann_le)
      hspan_le_sq
  have hprim : IsPrimitiveBinaryAlternatingAlgebra R := by
    rw [isPrimitiveBinaryAlternatingAlgebra_iff]
    exact le_antisymm (le_trans hann_le hspan_le_sq)
      BinaryAlternatingAlgebra.squareSubspace_le_annihilator
  have hann_q : BinaryAlternatingAlgebra.annihilator I.ringCon.Quotient = ⊤ :=
    annihilator_quotient_squareSubspace_eq_top
  refine ⟨hprim, hann_q, ?_⟩
  rw [hann_q, finrank_top]
  rw [← (quotientLinearEquivSubmoduleQuotient (BinaryAlternatingAlgebra.squareSubspace R)
    BinaryAlternatingAlgebra.squareSubspace_le_annihilator).finrank_eq]
  have : FiniteDimensional (ZMod 2) R := A.toAlgSpaceLinearEquiv.finiteDimensional
  have hsum := Submodule.finrank_quotient_add_finrank (BinaryAlternatingAlgebra.squareSubspace R)
  have hR_dim : Module.finrank (ZMod 2) R = 3 := by
    rw [← A.toAlgSpaceLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  have he2_ne : A.toAlgSpace e₂ ≠ 0 := by
    intro h0
    have h2 := congrArg (fun z ↦ (A.ofAlgSpace z) 2) h0
    dsimp only [e₂] at h2
    rw [A.ofAlgSpace_toAlgSpace, A.ofAlgSpace_zero, Pi.zero_apply, Pi.single_eq_same] at h2
    exact one_ne_zero h2
  have hsq_dim : Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.squareSubspace R) = 1 := by
    rw [hsq_eq]
    exact finrank_span_singleton he2_ne
  omega

end QuotientAnnihilator

section ZeroPadding

/-- Extend a $d$-tuple $B = (B_1, \dots, B_d) \in \Lambda_m^d$ with $k$ zero matrices to obtain a
$(d + k)$-tuple $[B_1, \dots, B_d, 0, \dots, 0] \in \Lambda_m^{d+k}$. -/
@[expose] def zeroExtendAltSeq {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : ℕ) :
    Fin (d + k) → AltMatrixF2 m :=
  Fin.append B 0

/-- Extending a tuple of skew-symmetric matrices with zero matrices preserves its joint radical. -/
@[simp]
theorem altSeqRadical_zeroExtendAltSeq {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : ℕ) :
    altSeqRadical (zeroExtendAltSeq B k) = altSeqRadical B := by
  ext v
  simp only [mem_altSeqRadical_iff, zeroExtendAltSeq]
  refine ⟨fun h i ↦ by simpa using h (Fin.castAdd k i), fun h j ↦ ?_⟩
  refine Fin.addCases (fun i ↦ by simpa using h i) (fun r ↦ ?_) j
  simp

/-- Extending a tuple of skew-symmetric matrices with zero matrices preserves the rank of its
horizontal concatenation. -/
@[simp]
theorem altHorizConcat_zeroExtendAltSeq_rank {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : ℕ) :
    (altHorizConcat (zeroExtendAltSeq B k)).rank = (altHorizConcat B).rank := by
  have h1 := rank_altHorizConcat_add_finrank_radical (zeroExtendAltSeq B k)
  have h2 := rank_altHorizConcat_add_finrank_radical B
  rw [altSeqRadical_zeroExtendAltSeq] at h1
  omega

/-- Extending a tuple of skew-symmetric matrices with zero matrices preserves its linear span in
$\Lambda_m$. -/
@[simp]
theorem span_range_zeroExtendAltSeq {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : ℕ) :
    Submodule.span (ZMod 2) (Set.range (zeroExtendAltSeq B k)) =
      Submodule.span (ZMod 2) (Set.range B) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
    · simpa [zeroExtendAltSeq] using Submodule.subset_span (Set.mem_range_self i)
    · simp [zeroExtendAltSeq]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd k i, by simp [zeroExtendAltSeq]⟩

end ZeroPadding

/-! ### 2. Classification of Primitive Algebras in Small Dimensions -/

section SmallPrimitiveClassification

private lemma finrank_annihilator_alternatingAlgebraOpOfMatrices {m d : ℕ}
    {B : Fin d → AltMatrixF2 m} (hB : (altHorizConcat B).rank = m) :
    Module.finrank (ZMod 2)
        (BinaryAlternatingAlgebra.annihilator (alternatingAlgebraOpOfMatrices B).AlgSpace) = d := by
  let A := alternatingAlgebraOpOfMatrices B
  let eProd : (Fin d → ZMod 2) ≃ₗ[ZMod 2]
      ((⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)).prod
        (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2))) :=
    { toFun := fun y ↦ ⟨(0, y), (Submodule.mem_bot (R := ZMod 2)).mpr rfl, Submodule.mem_top⟩
      map_add' := fun y₁ y₂ ↦ by ext <;> simp
      map_smul' := fun c y ↦ by ext <;> simp
      invFun := fun p ↦ p.1.2
      left_inv := fun y ↦ rfl
      right_inv := fun p ↦ by
        apply Subtype.ext
        ext i
        · exact congrFun ((Submodule.mem_bot (R := ZMod 2)).mp p.2.1).symm i
        · rfl }
  rw [annihilator_alternatingAlgebraOpOfMatrices_eq_prod B hB, LinearEquiv.finrank_map_eq,
    ← eProd.finrank_eq, Module.finrank_fin_fun]

/-- **Primitive Dimension Bounds (Proposition, item 1)**: for a primitive binary alternating
algebra $(R, +, \cdot_\phi)$ on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ with $m \ge 2$,
$1 + (m \bmod 2) \le \dim_{\mathbb{F}_2}(R^2) \le \dim_{\mathbb{F}_2}(\Lambda_m)$. -/
theorem primitive_finrank_squareSubspace_bounds {m d : ℕ} (hm : 2 ≤ m)
    {B : Fin d → AltMatrixF2 m} (hB : (altHorizConcat B).rank = m)
    (hprim : IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace) :
    1 + m % 2 ≤
        Module.finrank (ZMod 2)
          (BinaryAlternatingAlgebra.squareSubspace (alternatingAlgebraOpOfMatrices B).AlgSpace) ∧
      Module.finrank (ZMod 2)
          (BinaryAlternatingAlgebra.squareSubspace (alternatingAlgebraOpOfMatrices B).AlgSpace) ≤
        Module.finrank (ZMod 2) (AltMatrixF2 m) := by
  let A := alternatingAlgebraOpOfMatrices B
  have hsq_eq :
      Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.squareSubspace A.AlgSpace) =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) :=
    finrank_squareSubspace_alternatingAlgebraOpOfMatrices B
  have hd_eq :
      Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.squareSubspace A.AlgSpace) = d := by
    rw [← hprim, finrank_annihilator_alternatingAlgebraOpOfMatrices hB]
  refine ⟨?_, ?_⟩
  · rw [hd_eq]
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      obtain rfl : d = 0 := by omega
      have hcard :
          Nat.card {C : Fin 0 → AltMatrixF2 m // (altHorizConcat C).rank = m} = sCount m 0 := rfl
      have hne : Nonempty {C : Fin 0 → AltMatrixF2 m // (altHorizConcat C).rank = m} := ⟨⟨B, hB⟩⟩
      have hpos : 0 < sCount m 0 := Nat.card_pos
      have hzero : (altHorizConcat B).rank = 0 := by
        have hrad : altSeqRadical B = ⊤ := by
          ext v; simp [mem_altSeqRadical_iff]
        have hcomp := rank_altHorizConcat_add_finrank_radical B
        rw [hrad, finrank_top, Module.finrank_fin_fun] at hcomp
        omega
      omega
    rcases Nat.even_or_odd m with heven | hodd
    · have hmod : m % 2 = 0 := Nat.even_iff.mp heven
      omega
    · have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
      have hd_ne_one : d ≠ 1 := by
        rintro rfl
        have hne : Nonempty {C : Fin 1 → AltMatrixF2 m // (altHorizConcat C).rank = m} := ⟨⟨B, hB⟩⟩
        have hpos : 0 < sCount m 1 := Nat.card_pos
        rw [sCount_one_right_of_odd hodd] at hpos
        omega
      omega
  · rw [hsq_eq]
    exact Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range B))

/-- For $m = 0$, the unique $0$-dimensional binary alternating algebra on $\mathbb{F}_2^0 \oplus
\mathbb{F}_2^0$ is nondegenerate and primitive with $\dim(R^2) = 0 < 1 + (0 \bmod 2)$, showing
why `primitive_finrank_squareSubspace_bounds` requires $m \ge 2$. -/
theorem primitive_dim_zero_lt_one :
    let B : Fin 0 → AltMatrixF2 0 := Fin.elim0
    (altHorizConcat B).rank = 0 ∧
      IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace ∧
      Module.finrank (ZMod 2)
          (BinaryAlternatingAlgebra.squareSubspace
            (alternatingAlgebraOpOfMatrices B).AlgSpace) = 0 ∧
      Module.finrank (ZMod 2)
          (BinaryAlternatingAlgebra.squareSubspace
            (alternatingAlgebraOpOfMatrices B).AlgSpace) < 1 + 0 % 2 := by
  intro B
  have hrank : (altHorizConcat B).rank = 0 := by
    have hcomp := rank_altHorizConcat_add_finrank_radical B
    omega
  have hprim : IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace := by
    rw [isPrimitiveBinaryAlternatingAlgebra_iff]
    ext x
    have hx : x = 0 := by
      apply (alternatingAlgebraOpOfMatrices B).ofAlgSpace.injective
      exact Prod.ext (funext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
    subst hx
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  have hfin : Module.finrank (ZMod 2)
      (BinaryAlternatingAlgebra.squareSubspace
        (alternatingAlgebraOpOfMatrices B).AlgSpace) = 0 := by
    rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices B, Set.range_eq_empty,
      Submodule.span_empty, finrank_bot]
  exact ⟨hrank, hprim, hfin, by omega⟩

/-- Any nondegenerate binary alternating algebra on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ with
$d > \binom{m}{2}$ cannot be primitive. -/
theorem no_primitive_of_finrank_altMatrix_lt {m d : ℕ} {B : Fin d → AltMatrixF2 m}
    (hd : Nat.choose m 2 < d) (hB : (altHorizConcat B).rank = m) :
    ¬ IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace := by
  intro hprim
  rw [isPrimitiveBinaryAlternatingAlgebra_iff] at hprim
  have hle := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range B))
  rw [finrank_altMatrixF2, ← finrank_squareSubspace_alternatingAlgebraOpOfMatrices B,
    ← hprim, finrank_annihilator_alternatingAlgebraOpOfMatrices hB] at hle
  omega

private lemma exists_gl_congr_to_J {m : ℕ} {M : AltMatrixF2 m}
    (hM : LinearMap.ker (Matrix.mulVecLin M.1) = ⊥) :
    ∃ (k : ℕ) (hk : k + k = m) (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)),
      A.val * M.1 * A.valᵀ =
        Matrix.reindex (finSumFinEquiv.trans (finCongr hk))
          (finSumFinEquiv.trans (finCongr hk)) (Matrix.J (Fin k) (ZMod 2)) := by
  let Φ : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) := Matrix.toBilin' M.1
  have hAlt : Φ.IsAlt := mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp M.2
  have hnd : Φ.Nondegenerate := by
    refine hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ ?_
    have hmul : M.1 *ᵥ v = 0 := by
      ext i
      have hi := hv (Pi.single i 1)
      have hsymm : Φ (Pi.single i 1) v = -Φ v (Pi.single i 1) :=
        (hAlt.neg_eq v (Pi.single i 1)).symm
      rw [hi, neg_zero] at hsymm
      simpa only [Φ, Matrix.toBilin'_apply', single_dotProduct, one_mul, Pi.zero_apply]
        using hsymm
    have hmem : v ∈ LinearMap.ker (Matrix.mulVecLin M.1) := hmul
    rwa [hM, Submodule.mem_bot] at hmem
  obtain ⟨k, b, hb⟩ := hAlt.exists_basis_toMatrix_eq_J hnd
  have hk : k + k = m := by
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hfin
    omega
  let eIdx : Fin k ⊕ Fin k ≃ Fin m := finSumFinEquiv.trans (finCongr hk)
  let b' : Module.Basis (Fin m) (ZMod 2) (Fin m → ZMod 2) := b.reindex eIdx
  let Ainv : Matrix (Fin m) (Fin m) (ZMod 2) := (Pi.basisFun (ZMod 2) (Fin m)).toMatrix b'
  let Amat : Matrix (Fin m) (Fin m) (ZMod 2) := b'.toMatrix (Pi.basisFun (ZMod 2) (Fin m))
  have hA_mul_Ainv : Amat * Ainv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b' _
  have hAinv_mul_A : Ainv * Amat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ b'
  have hAt_mul_Ainvt : Amatᵀ * Ainvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAinv_mul_A, Matrix.transpose_one]
  have hAinvt_mul_At : Ainvᵀ * Amatᵀ = 1 := by
    rw [← Matrix.transpose_mul, hA_mul_Ainv, Matrix.transpose_one]
  let A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
    ⟨Ainvᵀ, Amatᵀ, hAinvt_mul_At, hAt_mul_Ainvt⟩
  have hcongr_inv : Ainvᵀ * M.1 * Ainv =
      Matrix.reindex eIdx eIdx (Matrix.J (Fin k) (ZMod 2)) := by
    ext i j
    have hij := congrFun (congrFun hb (eIdx.symm i)) (eIdx.symm j)
    rw [LinearMap.BilinForm.toMatrix_apply] at hij
    have hbi : b (eIdx.symm i) = b' i := (b.reindex_apply eIdx i).symm
    have hbj : b (eIdx.symm j) = b' j := (b.reindex_apply eIdx j).symm
    rw [hbi, hbj] at hij
    have hmat_entry :
        (Ainvᵀ * M.1 * Ainv) i j = Φ (b' i) (b' j) := by
      simp only [Φ, Matrix.toBilin'_apply', Ainv, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, mulVec, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hmat_entry, hij]
    simp [Matrix.reindex_apply]
  refine ⟨k, hk, A, ?_⟩
  change Ainvᵀ * M.1 * Ainvᵀᵀ = _
  rw [Matrix.transpose_transpose]
  exact hcongr_inv

/-- **Uniqueness for $\dim(R^2) = 1$ (Proposition, item 2)**: any two nondegenerate binary
alternating algebras on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ whose defining matrix spans are
$1$-dimensional (in particular, all primitive algebras with $\dim(R^2) = 1$, and all algebras in
Table `tab:class` with $m = 2$ or $d = 1$) are isomorphic as rings. -/
theorem nonempty_ringEquiv_of_finrank_one {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) (hC : (altHorizConcat C).rank = m)
    (hdimB : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 1)
    (hdimC : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range C)) = 1) :
    Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) := by
  rw [nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hC]
  have hex_span : ∀ {S : Fin d → AltMatrixF2 m},
      (altHorizConcat S).rank = m →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range S)) = 1 →
      ∃ M : AltMatrixF2 m, Submodule.span (ZMod 2) (Set.range S) =
        Submodule.span (ZMod 2) {M} ∧ LinearMap.ker (Matrix.mulVecLin M.1) = ⊥ := by
    intro S hS hdimS
    obtain ⟨M, hM_span⟩ := finrank_eq_one_iff'.mp hdimS
    have hspan_eq : Submodule.span (ZMod 2) (Set.range S) = Submodule.span (ZMod 2) {M.1} := by
      ext X
      refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
      · obtain ⟨c, hc⟩ := hM_span.2 ⟨X, hX⟩
        have hc' : c • M.1 = X := congrArg Subtype.val hc
        rw [← hc']
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton M.1))
      · rw [Submodule.mem_span_singleton] at hX
        obtain ⟨c, rfl⟩ := hX
        exact Submodule.smul_mem _ c M.2
    have hrad : altSubspaceRadical (Submodule.span (ZMod 2) (Set.range S)) = ⊥ := by
      rw [altSubspaceRadical_span_range, ← rank_altHorizConcat_eq_iff_radical_eq_bot]
      exact hS
    rw [hspan_eq] at hrad
    have hker : LinearMap.ker (Matrix.mulVecLin M.1.1) = ⊥ := by
      rw [← hrad]
      ext v
      simp only [mem_altSubspaceRadical_iff, Submodule.mem_span_singleton, LinearMap.mem_ker]
      refine ⟨?_, fun hv ↦ hv M.1 ⟨1, one_smul _ _⟩⟩
      rintro hv _ ⟨c, rfl⟩
      rw [SetLike.val_smul, Matrix.smul_mulVec]
      change c • ((Matrix.mulVecLin M.1.1) v) = 0
      rw [hv, smul_zero]
    exact ⟨M.1, hspan_eq, hker⟩
  obtain ⟨MB, hspanB, hkerB⟩ := hex_span hB hdimB
  obtain ⟨MC, hspanC, hkerC⟩ := hex_span hC hdimC
  obtain ⟨kB, hkB, AB, hAB⟩ := exists_gl_congr_to_J hkerB
  obtain ⟨kC, hkC, AC, hAC⟩ := exists_gl_congr_to_J hkerC
  obtain rfl : kB = kC := by omega
  have hJ_eq : AB.val * MB.1 * AB.valᵀ = AC.val * MC.1 * AC.valᵀ := hAB.trans hAC.symm
  let A := AB⁻¹ * AC
  have hA_MC : (altMatrixCongrEquiv A).toLinearMap MC = MB := by
    apply Subtype.ext
    have h1 : A.val * MC.1 * A.valᵀ = AB⁻¹.val * (AC.val * MC.1 * AC.valᵀ) * AB⁻¹.valᵀ := by
      simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
    change (altMatrixCongrEquiv A MC).1 = MB.1
    rw [coe_altMatrixCongrEquiv_apply, h1, ← hJ_eq]
    have hinv : AB⁻¹.val * AB.val = 1 := Units.inv_mul AB
    calc
      AB⁻¹.val * (AB.val * MB.1 * AB.valᵀ) * AB⁻¹.valᵀ =
          (AB⁻¹.val * AB.val) * MB.1 * (AB⁻¹.val * AB.val)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = MB.1 := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨A, ?_⟩
  rw [hspanC, hspanB, Submodule.map_span, Set.image_singleton, hA_MC]

/-- Uniqueness for ambient dimension $m = 2$ (Table `tab:class`, row $m = 2$, $d \ge 1$): since
$\dim_{\mathbb{F}_2}(\Lambda_2) = 1$, any two nondegenerate binary alternating algebras on
$\mathbb{F}_2^2 \oplus \mathbb{F}_2^d$ have $1$-dimensional defining spans and are therefore
isomorphic as rings. -/
theorem nonempty_ringEquiv_of_finrank_two_ambient {d : ℕ} {B C : Fin d → AltMatrixF2 2}
    (hB : (altHorizConcat B).rank = 2) (hC : (altHorizConcat C).rank = 2) :
    Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) := by
  have hdim_one : ∀ {S : Fin d → AltMatrixF2 2}, (altHorizConcat S).rank = 2 →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range S)) = 1 := by
    intro S hS
    have hle : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range S)) ≤ 1 := by
      have hsub := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range S))
      have h22 : Nat.choose 2 2 = 1 := rfl
      rw [finrank_altMatrixF2, h22] at hsub
      exact hsub
    have hne : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range S)) ≠ 0 := by
      intro h0
      have hbot : Submodule.span (ZMod 2) (Set.range S) = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hS0 : ∀ k : Fin d, S k = 0 := fun k ↦ by
        have hk : S k ∈ Submodule.span (ZMod 2) (Set.range S) :=
          Submodule.subset_span (Set.mem_range_self k)
        rwa [hbot, Submodule.mem_bot] at hk
      have hv : (Pi.single 0 1 : Fin 2 → ZMod 2) ∈ altSeqRadical S := by
        rw [mem_altSeqRadical_iff]
        intro k
        rw [hS0 k, Submodule.coe_zero, Matrix.zero_mulVec]
      rw [(rank_altHorizConcat_eq_iff_radical_eq_bot S).mp hS, Submodule.mem_bot] at hv
      have h01 := congrFun hv 0
      rw [Pi.single_eq_same, Pi.zero_apply] at h01
      exact one_ne_zero h01
    omega
  exact nonempty_ringEquiv_of_finrank_one hB hC (hdim_one hB) (hdim_one hC)

/-- Standard $3$-tuple $(E_{12}, E_{13}, E_{23})$ generating $\Lambda_3$. -/
@[expose] def stdThreeThree : Fin 3 → AltMatrixF2 3 :=
  ![stdAltBasisF2 0 1, stdAltBasisF2 0 2, stdAltBasisF2 1 2]

/-- Standard $2$-tuple $(E_{12}, E_{23})$ generating a $2$-dimensional subspace of $\Lambda_3$. -/
@[expose] def stdThreeTwo : Fin 2 → AltMatrixF2 3 :=
  ![stdAltBasisF2 0 1, stdAltBasisF2 1 2]

private lemma finiteDimensional_algSpace {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    FiniteDimensional (ZMod 2) (alternatingAlgebraOpOfMatrices B).AlgSpace := by
  let eFin : (Fin (m + d) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin d → ZMod 2)) :=
    { toFun := fun f ↦
        (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
      invFun := fun p ↦ Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
      left_inv := fun f ↦ funext fun k ↦ by
        obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
        cases x
        · dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
        · dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
      right_inv := fun p ↦
        Prod.ext
          (funext fun i ↦ by
            dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply, Sum.elim_inl])
          (funext fun j ↦ by
            dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply, Sum.elim_inr])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (eFin.trans (alternatingAlgebraOpOfMatrices B).toAlgSpaceLinearEquiv).finiteDimensional

private lemma altHorizConcat_stdThreeTwo_rank : (altHorizConcat stdThreeTwo).rank = 3 := by
  have hrad : altSeqRadical stdThreeTwo = ⊥ := by
    ext v
    simp only [mem_altSeqRadical_iff, Fin.forall_fin_two, Submodule.mem_bot]
    fin_cases v <;> decide
  exact (rank_altHorizConcat_eq_iff_radical_eq_bot stdThreeTwo).mpr hrad

private lemma altHorizConcat_stdThreeThree_rank : (altHorizConcat stdThreeThree).rank = 3 := by
  have hrad : altSeqRadical stdThreeThree = ⊥ := by
    ext v
    simp only [mem_altSeqRadical_iff, Fin.forall_fin_succ, Submodule.mem_bot]
    fin_cases v <;> decide
  exact (rank_altHorizConcat_eq_iff_radical_eq_bot stdThreeThree).mpr hrad

private lemma linearIndependent_stdThreeTwo : LinearIndependent (ZMod 2) stdThreeTwo := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h01 := congrFun (congrFun (congrArg Subtype.val hg) 0) 1
  have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
  have hg0 : g 0 = 0 := by simpa [stdThreeTwo, Fin.sum_univ_two] using h01
  have hg1 : g 1 = 0 := by simpa [stdThreeTwo, Fin.sum_univ_two] using h12
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma linearIndependent_stdThreeThree : LinearIndependent (ZMod 2) stdThreeThree := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h01 := congrFun (congrFun (congrArg Subtype.val hg) 0) 1
  have h02 := congrFun (congrFun (congrArg Subtype.val hg) 0) 2
  have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
  have hg0 : g 0 = 0 := by simpa [stdThreeThree, Fin.sum_univ_three] using h01
  have hg1 : g 1 = 0 := by simpa [stdThreeThree, Fin.sum_univ_three] using h02
  have hg2 : g 2 = 0 := by simpa [stdThreeThree, Fin.sum_univ_three] using h12
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

private lemma isPrimitive_of_finrank_squareSubspace_eq {m d : ℕ}
    {B : Fin d → AltMatrixF2 m} (hB : (altHorizConcat B).rank = m)
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = d) :
    IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace := by
  have : FiniteDimensional (ZMod 2) (alternatingAlgebraOpOfMatrices B).AlgSpace :=
    finiteDimensional_algSpace B
  rw [isPrimitiveBinaryAlternatingAlgebra_iff]
  refine (Submodule.eq_of_le_of_finrank_eq
    BinaryAlternatingAlgebra.squareSubspace_le_annihilator ?_).symm
  rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices B,
    finrank_annihilator_alternatingAlgebraOpOfMatrices hB, hdim]

/-- The standard $2$-matrix algebra generated by `stdThreeTwo` is nondegenerate on $\mathbb{F}_2^3$
and primitive on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^2$. -/
theorem stdThreeTwo_nondegenerate_and_isPrimitive :
    (altHorizConcat stdThreeTwo).rank = 3 ∧
      IsPrimitiveBinaryAlternatingAlgebra
        (alternatingAlgebraOpOfMatrices stdThreeTwo).AlgSpace := by
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range stdThreeTwo)) = 2 := by
    rw [finrank_span_eq_card linearIndependent_stdThreeTwo, Fintype.card_fin]
  exact ⟨altHorizConcat_stdThreeTwo_rank,
    isPrimitive_of_finrank_squareSubspace_eq altHorizConcat_stdThreeTwo_rank hdim⟩

/-- The standard $3$-matrix algebra generated by `stdThreeThree` is nondegenerate on
$\mathbb{F}_2^3$ and primitive on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$. -/
theorem stdThreeThree_nondegenerate_and_isPrimitive :
    (altHorizConcat stdThreeThree).rank = 3 ∧
      IsPrimitiveBinaryAlternatingAlgebra
        (alternatingAlgebraOpOfMatrices stdThreeThree).AlgSpace := by
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range stdThreeThree)) = 3 := by
    rw [finrank_span_eq_card linearIndependent_stdThreeThree, Fintype.card_fin]
  exact ⟨altHorizConcat_stdThreeThree_rank,
    isPrimitive_of_finrank_squareSubspace_eq altHorizConcat_stdThreeThree_rank hdim⟩

/-- Explicit complement witness for `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl`:
zero-padding `stdThreeTwo` by $1$ yields a nondegenerate $6$-dimensional algebra $R$ on
$\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$ with $\dim(R^2) = 2$ and $\dim(\mathrm{Ann}(R)) = 3$, and
quotienting by the $1$-dimensional complement $U = \langle e_2 \rangle$ yields a primitive
quotient algebra. -/
theorem isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl_witness :
    let B := zeroExtendAltSeq stdThreeTwo 1
    let A := alternatingAlgebraOpOfMatrices B
    let R := A.AlgSpace
    let U := Submodule.span (ZMod 2) {A.toAlgSpace (0, Pi.single 2 1)}
    U ≠ ⊥ ∧
      BinaryAlternatingAlgebra.squareSubspace R ⊔ U = BinaryAlternatingAlgebra.annihilator R ∧
      Disjoint (BinaryAlternatingAlgebra.squareSubspace R) U ∧
      ∀ hU : U ≤ BinaryAlternatingAlgebra.annihilator R,
        IsPrimitiveBinaryAlternatingAlgebra
          (idealOfAnnihilatorSubmodule U hU).ringCon.Quotient := by
  intro B A R U
  have : FiniteDimensional (ZMod 2) R := finiteDimensional_algSpace B
  have hB_rank : (altHorizConcat B).rank = 3 := by
    dsimp only [B]
    rw [altHorizConcat_zeroExtendAltSeq_rank]
    exact altHorizConcat_stdThreeTwo_rank
  have hv_ne : A.toAlgSpace (0, Pi.single 2 1) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun z ↦ (A.ofAlgSpace z).2 2) h0
    rw [A.ofAlgSpace_toAlgSpace, A.ofAlgSpace_zero, Prod.snd_zero, Pi.zero_apply] at h2
    change Pi.single 2 (1 : ZMod 2) 2 = 0 at h2
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have hmem : A.toAlgSpace (0, Pi.single 2 1) ∈ U := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv_ne hmem
  have hU_le : U ≤ BinaryAlternatingAlgebra.annihilator R := by
    dsimp only [U, R, A]
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      annihilator_alternatingAlgebraOpOfMatrices_eq_prod B hB_rank, Submodule.mem_map]
    refine ⟨(0, Pi.single 2 1), ?_, rfl⟩
    rw [Submodule.mem_prod, Submodule.mem_bot]
    exact ⟨rfl, Submodule.mem_top⟩
  have hB2 : B 2 = 0 := by
    have h2 : (2 : Fin (2 + 1)) = Fin.natAdd 2 0 := rfl
    change zeroExtendAltSeq stdThreeTwo 1 2 = 0
    rw [zeroExtendAltSeq, h2, Fin.append_right]
    rfl
  have hsq_coord2 : ∀ z ∈ BinaryAlternatingAlgebra.squareSubspace R, (A.ofAlgSpace z).2 2 = 0 := by
    intro z hz
    rw [BinaryAlternatingAlgebra.squareSubspace_def] at hz
    refine Submodule.span_induction (p := fun w _ ↦ (A.ofAlgSpace w).2 2 = 0)
      (fun w hw ↦ ?_)
      (by rw [A.ofAlgSpace_zero, Prod.snd_zero, Pi.zero_apply])
      (fun a b _ _ ha hb ↦ by
        rw [A.ofAlgSpace_add, Prod.snd_add, Pi.add_apply, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        rw [A.ofAlgSpace_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ha, mul_zero]) hz
    rcases hw with ⟨x, y, rfl⟩
    change (A.ofAlgSpace (x * y)).2 2 = 0
    rw [A.ofAlgSpace_mul]
    dsimp only [A]
    rw [alternatingAlgebraOpOfMatrices_mul]
    change (A.ofAlgSpace x).1 ⬝ᵥ (B 2).1 *ᵥ (A.ofAlgSpace y).1 = 0
    rw [hB2, Submodule.coe_zero, Matrix.zero_mulVec, dotProduct_zero]
  have hdisj : Disjoint (BinaryAlternatingAlgebra.squareSubspace R) U := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro z hz
    rcases hz with ⟨hz_sq, hz_U⟩
    change z ∈ BinaryAlternatingAlgebra.squareSubspace R at hz_sq
    change z ∈ U at hz_U
    dsimp only [U] at hz_U
    rw [Submodule.mem_span_singleton] at hz_U
    obtain ⟨c, rfl⟩ := hz_U
    have h2 := hsq_coord2 _ hz_sq
    rw [A.ofAlgSpace_smul, Prod.smul_snd, A.ofAlgSpace_toAlgSpace, Pi.smul_apply,
      smul_eq_mul] at h2
    dsimp only at h2
    rw [Pi.single_eq_same, mul_one] at h2
    rw [h2, zero_smul]
  have hsup : BinaryAlternatingAlgebra.squareSubspace R ⊔ U =
      BinaryAlternatingAlgebra.annihilator R := by
    have hle : BinaryAlternatingAlgebra.squareSubspace R ⊔ U ≤
        BinaryAlternatingAlgebra.annihilator R :=
      sup_le BinaryAlternatingAlgebra.squareSubspace_le_annihilator hU_le
    have hfin_sq : Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.squareSubspace R) = 2 := by
      dsimp only [R, A]
      rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices B, span_range_zeroExtendAltSeq,
        finrank_span_eq_card linearIndependent_stdThreeTwo, Fintype.card_fin]
    have hfin_U : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hv_ne
    have hfin_ann : Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.annihilator R) = 3 := by
      dsimp only [R, A]
      exact finrank_annihilator_alternatingAlgebraOpOfMatrices hB_rank
    have hfin_sup_inf :=
      Submodule.finrank_sup_add_finrank_inf_eq (BinaryAlternatingAlgebra.squareSubspace R) U
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_sq, hfin_U] at hfin_sup_inf
    exact Submodule.eq_of_le_of_finrank_eq hle (hfin_sup_inf.trans hfin_ann.symm)
  exact ⟨hU_ne, hsup, hdisj, fun _ ↦
    isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl U hsup hdisj⟩

private def gl3OfMat (M Minv : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
  ⟨M, Minv, h1, h2⟩

private lemma gl3_congr_coord02 (M Minv : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) (w : Fin 3 → ZMod 2)
    (h : ∀ a b c : ZMod 2,
      w 0 * ((M 0 0 * M 1 1 + M 0 1 * M 1 0) * a + (M 0 0 * M 1 2 + M 0 2 * M 1 0) * b +
             (M 0 1 * M 1 2 + M 0 2 * M 1 1) * c) +
      w 1 * ((M 0 0 * M 2 1 + M 0 1 * M 2 0) * a + (M 0 0 * M 2 2 + M 0 2 * M 2 0) * b +
             (M 0 1 * M 2 2 + M 0 2 * M 2 1) * c) +
      w 2 * ((M 1 0 * M 2 1 + M 1 1 * M 2 0) * a + (M 1 0 * M 2 2 + M 1 2 * M 2 0) * b +
             (M 1 1 * M 2 2 + M 1 2 * M 2 1) * c) = b)
    (X : AltMatrixF2 3) :
    w ⬝ᵥ ![((altMatrixCongrEquiv (gl3OfMat M Minv h1 h2) X).1 0 1),
           ((altMatrixCongrEquiv (gl3OfMat M Minv h1 h2) X).1 0 2),
           ((altMatrixCongrEquiv (gl3OfMat M Minv h1 h2) X).1 1 2)] = X.1 0 2 := by
  have h00 := coe_altMatrixF2_diag X 0
  have h11 := coe_altMatrixF2_diag X 1
  have h22 := coe_altMatrixF2_diag X 2
  have h10 := coe_altMatrixF2_symm X 0 1
  have h20 := coe_altMatrixF2_symm X 0 2
  have h21 := coe_altMatrixF2_symm X 1 2
  have hvec2 (x y z : ZMod 2) : (![x, y, z] : Fin 3 → ZMod 2) 2 = z := rfl
  have hgoal :
      w 0 * ((M 0 0 * M 1 1 + M 0 1 * M 1 0) * X.1 0 1 + (M 0 0 * M 1 2 + M 0 2 * M 1 0) * X.1 0 2 +
             (M 0 1 * M 1 2 + M 0 2 * M 1 1) * X.1 1 2) +
      w 1 * ((M 0 0 * M 2 1 + M 0 1 * M 2 0) * X.1 0 1 + (M 0 0 * M 2 2 + M 0 2 * M 2 0) * X.1 0 2 +
             (M 0 1 * M 2 2 + M 0 2 * M 2 1) * X.1 1 2) +
      w 2 * ((M 1 0 * M 2 1 + M 1 1 * M 2 0) * X.1 0 1 + (M 1 0 * M 2 2 + M 1 2 * M 2 0) * X.1 0 2 +
             (M 1 1 * M 2 2 + M 1 2 * M 2 1) * X.1 1 2) = X.1 0 2 :=
    h (X.1 0 1) (X.1 0 2) (X.1 1 2)
  rw [← hgoal]
  simp only [gl3OfMat, coe_altMatrixCongrEquiv_apply, dotProduct, Fin.sum_univ_three,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hvec2, h00, h11, h22, h10, h20, h21]
  ring

/-- Every $2$-dimensional subspace $\mathcal{B} \le \Lambda_3$ is congruent under
$\mathrm{GL}(3, \mathbb{F}_2)$ to $\langle E_{12}, E_{23} \rangle$. -/
theorem areCongruentAltSubspaces_dim_three_of_finrank_two
    {ℬ : Submodule (ZMod 2) (AltMatrixF2 3)} (hℬ : Module.finrank (ZMod 2) ℬ = 2) :
    AreCongruentAltSubspaces ℬ (Submodule.span (ZMod 2) (Set.range stdThreeTwo)) := by
  let coords : AltMatrixF2 3 →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun X ↦ ![X.1 0 1, X.1 0 2, X.1 1 2]
      map_add' := fun X Y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c X ↦ by ext i; fin_cases i <;> rfl }
  have hcoords_inj : Function.Injective coords := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    ext i j
    have h01 : X.1 0 1 = 0 := congrFun hX 0
    have h02 : X.1 0 2 = 0 := congrFun hX 1
    have h12 : X.1 1 2 = 0 := congrFun hX 2
    have h10 : X.1 1 0 = 0 := (coe_altMatrixF2_symm X 0 1).trans h01
    have h20 : X.1 2 0 = 0 := (coe_altMatrixF2_symm X 0 2).trans h02
    have h21 : X.1 2 1 = 0 := (coe_altMatrixF2_symm X 1 2).trans h12
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21]
  let Ψ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) ℬ :=
    { toFun := fun v ↦
        { toFun := fun X ↦ v ⬝ᵥ coords X.1
          map_add' := fun X Y ↦ by
            have hc : coords (X + Y).1 = coords X.1 + coords Y.1 := map_add coords X.1 Y.1
            rw [hc, dotProduct_add]
          map_smul' := fun c X ↦ by simp [dotProduct_smul] }
      map_add' := fun v₁ v₂ ↦ by ext X; exact add_dotProduct v₁ v₂ (coords X.1)
      map_smul' := fun c v ↦ by ext X; simp [smul_dotProduct] }
  have hnot_inj : ¬ Function.Injective Ψ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Subspace.dual_finrank_eq (K := ZMod 2) (V := ℬ), hℬ] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv0, hv_ne⟩ := hnot_inj
  have hv_orth : ∀ X ∈ ℬ, v ⬝ᵥ coords X = 0 := fun X hX ↦
    LinearMap.congr_fun hv0 ⟨X, hX⟩
  let H : Submodule (ZMod 2) (AltMatrixF2 3) :=
    { carrier := {X | v ⬝ᵥ coords X = 0}
      add_mem' := fun {X Y} hX hY ↦ by
        change v ⬝ᵥ coords (X + Y) = 0
        rw [map_add coords, dotProduct_add, hX, hY, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {X} hX ↦ by
        change v ⬝ᵥ coords (c • X) = 0
        rw [map_smul coords, dotProduct_smul, hX, smul_zero] }
  have hℬ_le_H : ℬ ≤ H := hv_orth
  have hH_dim : Module.finrank (ZMod 2) H = 2 := by
    let φ : AltMatrixF2 3 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun X ↦ v ⬝ᵥ coords X
        map_add' := fun X Y ↦ by rw [map_add coords, dotProduct_add]
        map_smul' := fun c X ↦ by simp [dotProduct_smul] }
    have hker_φ : LinearMap.ker φ = H := rfl
    have hsurj_φ : Function.Surjective φ := by
      have hex_i : ∃ i : Fin 3, v i ≠ 0 := Function.ne_iff.mp hv_ne
      obtain ⟨i, hvi⟩ := hex_i
      have hvi1 : v i = 1 := by
        generalize v i = x at hvi ⊢
        revert x hvi
        decide
      let Xi : AltMatrixF2 3 :=
        ![stdAltBasisF2 0 1, stdAltBasisF2 0 2, stdAltBasisF2 1 2] i
      have hφXi : φ Xi = 1 := by
        fin_cases i <;> simp_all [φ, coords, Xi, dotProduct, Fin.sum_univ_three]
      intro c
      refine ⟨c • Xi, ?_⟩
      rw [map_smul, hφXi, smul_eq_mul, mul_one]
    have hrk := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) φ
    rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_self,
      finrank_altMatrixF2, hker_φ] at hrk
    have h32 : Nat.choose 3 2 = 3 := rfl
    rw [h32] at hrk
    omega
  have hℬ_eq_H : ℬ = H := Submodule.eq_of_le_of_finrank_eq hℬ_le_H (hℬ.trans hH_dim.symm)
  rw [hℬ_eq_H]
  have hcongr_plane : ∀ w : Fin 3 → ZMod 2, w ≠ 0 →
      AreCongruentAltSubspaces
        { carrier := {X | w ⬝ᵥ coords X = 0}
          add_mem' := fun {X Y} hX hY ↦ by
            change w ⬝ᵥ coords (X + Y) = 0
            rw [map_add coords, dotProduct_add, hX, hY, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {X} hX ↦ by
            change w ⬝ᵥ coords (c • X) = 0
            rw [map_smul coords, dotProduct_smul, hX, smul_zero] }
        (Submodule.span (ZMod 2) (Set.range stdThreeTwo)) := by
    intro w hw
    have hstep : ∀ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
        (∀ X : AltMatrixF2 3, w ⬝ᵥ coords (altMatrixCongrEquiv A X) = X.1 0 2) →
        AreCongruentAltSubspaces
          { carrier := {X | w ⬝ᵥ coords X = 0}
            add_mem' := fun {X Y} hX hY ↦ by
              change w ⬝ᵥ coords (X + Y) = 0
              rw [map_add coords, dotProduct_add, hX, hY, add_zero]
            zero_mem' := by simp
            smul_mem' := fun c {X} hX ↦ by
              change w ⬝ᵥ coords (c • X) = 0
              rw [map_smul coords, dotProduct_smul, hX, smul_zero] }
          (Submodule.span (ZMod 2) (Set.range stdThreeTwo)) := by
      intro A hA
      refine ⟨A, ?_⟩
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change w ⬝ᵥ coords (altMatrixCongrEquiv A (stdThreeTwo i)) = 0
        rw [hA]
        fin_cases i <;> decide
      · intro Y hY
        change w ⬝ᵥ coords Y = 0 at hY
        rw [Submodule.mem_map]
        let X := altMatrixCongrEquiv A⁻¹ Y
        have hX02 : X.1 0 2 = 0 := by
          have h1 := hA X
          have hAX : altMatrixCongrEquiv A X = Y := by
            simp [X, ← altMatrixCongrEquiv_symm]
          rw [hAX, hY] at h1
          exact h1.symm
        have hX_mem : X ∈ Submodule.span (ZMod 2) (Set.range stdThreeTwo) := by
          have hdecomp : X = X.1 0 1 • stdThreeTwo 0 + X.1 1 2 • stdThreeTwo 1 := by
            apply Subtype.ext
            ext a b
            have h10 : X.1 1 0 = X.1 0 1 := coe_altMatrixF2_symm X 0 1
            have h20 : X.1 2 0 = 0 := (coe_altMatrixF2_symm X 0 2).trans hX02
            have h21 : X.1 2 1 = X.1 1 2 := coe_altMatrixF2_symm X 1 2
            fin_cases a <;> fin_cases b <;>
              simp [stdThreeTwo, h10, h20, h21, hX02]
          rw [hdecomp]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        refine ⟨X, hX_mem, ?_⟩
        simp [X, ← altMatrixCongrEquiv_symm]
    have hw0 : w 0 = 0 ∨ w 0 = 1 := by generalize w 0 = x; revert x; decide
    have hw1 : w 1 = 0 ∨ w 1 = 1 := by generalize w 1 = x; revert x; decide
    have hw2 : w 2 = 0 ∨ w 2 = 1 := by generalize w 2 = x; revert x; decide
    rcases hw0 with hw0 | hw0 <;> rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
    · exact absurd (by ext i; fin_cases i <;> simp [hw0, hw1, hw2]) hw
    · exact hstep _ (gl3_congr_coord02
        ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
        ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02 1 1 (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02
        ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
        ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02
        ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
        ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02
        ![![1, 1, 0], ![0, 0, 1], ![0, 1, 1]]
        ![![1, 1, 1], ![0, 1, 1], ![0, 1, 0]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02
        ![![1, 0, 0], ![0, 1, 1], ![0, 1, 0]]
        ![![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
    · exact hstep _ (gl3_congr_coord02
        ![![1, 1, 1], ![0, 1, 1], ![0, 1, 0]]
        ![![1, 1, 0], ![0, 0, 1], ![0, 1, 1]] (by decide) (by decide) _ (by
        simp only [hw0, hw1, hw2]; decide))
  exact hcongr_plane v hv_ne

/-- **Classification for $m = 3$ (Proposition, item 3)**: every primitive binary alternating
algebra $(R, +, \cdot_\phi)$ on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^d$ has $d = 2$ or $d = 3$ and
is isomorphic as a ring either to the algebra defined by $(E_{12}, E_{23})$ (when $d = 2$) or to
the algebra defined by $(E_{12}, E_{13}, E_{23})$ (when $d = 3$), and these two isomorphism
classes are distinct. -/
theorem primitive_dim_three_classification {d : ℕ}
    {B : Fin d → AltMatrixF2 3} (hB : (altHorizConcat B).rank = 3)
    (hprim : IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace) :
    ((d = 2 ∧ Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices stdThreeTwo).AlgSpace)) ∨
      (d = 3 ∧ Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices stdThreeThree).AlgSpace))) ∧
      IsEmpty ((alternatingAlgebraOpOfMatrices stdThreeTwo).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices stdThreeThree).AlgSpace) := by
  have hbnds := primitive_finrank_squareSubspace_bounds (by decide : 2 ≤ 3) hB hprim
  have hsq_eq := finrank_squareSubspace_alternatingAlgebraOpOfMatrices B
  have hd_eq :
      Module.finrank (ZMod 2)
          (BinaryAlternatingAlgebra.squareSubspace (alternatingAlgebraOpOfMatrices B).AlgSpace) =
        d := by
    rw [← hprim, finrank_annihilator_alternatingAlgebraOpOfMatrices hB]
  rw [finrank_altMatrixF2] at hbnds
  have h32 : Nat.choose 3 2 = 3 := rfl
  have hmod3 : 1 + 3 % 2 = 2 := rfl
  rw [h32, hmod3, hd_eq] at hbnds
  have hli2 : LinearIndependent (ZMod 2) stdThreeTwo := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun (congrFun (congrArg Subtype.val hg) 0) 1
    have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
    simp [stdThreeTwo, Fin.sum_univ_two] at h01 h12
    intro i; fin_cases i <;> simp [h01, h12]
  have hli3 : LinearIndependent (ZMod 2) stdThreeThree := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun (congrFun (congrArg Subtype.val hg) 0) 1
    have h02 := congrFun (congrFun (congrArg Subtype.val hg) 0) 2
    have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
    simp [stdThreeThree, Fin.sum_univ_three] at h01 h02 h12
    intro i; fin_cases i <;> simp [h01, h02, h12]
  have hdistinct :
      IsEmpty ((alternatingAlgebraOpOfMatrices stdThreeTwo).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices stdThreeThree).AlgSpace) := by
    refine ⟨fun f ↦ ?_⟩
    have hfin := BinaryAlternatingAlgebra.finrank_squareSubspace_eq_of_ringEquiv f
    rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices stdThreeTwo,
      finrank_squareSubspace_alternatingAlgebraOpOfMatrices stdThreeThree,
      finrank_span_eq_card hli2, finrank_span_eq_card hli3, Fintype.card_fin, Fintype.card_fin]
      at hfin
    omega
  refine ⟨?_, hdistinct⟩
  rcases Nat.eq_or_lt_of_le hbnds.1 with rfl | hgt
  · left
    refine ⟨rfl, ?_⟩
    have hnd2 : (altHorizConcat stdThreeTwo).rank = 3 := by
      have hrad : altSeqRadical stdThreeTwo = ⊥ := by
        ext v
        simp only [mem_altSeqRadical_iff, Fin.forall_fin_two, Submodule.mem_bot]
        fin_cases v <;> decide
      exact (rank_altHorizConcat_eq_iff_radical_eq_bot stdThreeTwo).mpr hrad
    rw [nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hnd2]
    have hdimB : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 2 := by
      rw [← hsq_eq, hd_eq]
    exact areCongruentAltSubspaces_dim_three_of_finrank_two hdimB
  · right
    obtain rfl : d = 3 := by omega
    refine ⟨rfl, ?_⟩
    have hnd3 : (altHorizConcat stdThreeThree).rank = 3 := by
      have hrad : altSeqRadical stdThreeThree = ⊥ := by
        ext v
        simp only [mem_altSeqRadical_iff, Fin.forall_fin_succ, Submodule.mem_bot]
        fin_cases v <;> decide
      exact (rank_altHorizConcat_eq_iff_radical_eq_bot stdThreeThree).mpr hrad
    rw [nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hnd3]
    have hdimB : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 3 := by
      rw [← hsq_eq, hd_eq]
    have htopB : Submodule.span (ZMod 2) (Set.range B) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdimB, finrank_altMatrixF2]; rfl)
    have htop3 : Submodule.span (ZMod 2) (Set.range stdThreeThree) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli3, Fintype.card_fin, finrank_altMatrixF2]; rfl)
    rw [htopB, htop3]
    exact areCongruentAltSubspaces_refl ⊤

private lemma reindex_finCongr_refl {α : Type*} {d : ℕ} (h : d = d) (C : Fin d → α) :
    C ∘ (finCongr h).symm = C := by
  funext i
  exact congrArg C (Fin.ext (finCongr_symm_apply_coe h i))

private lemma ringEquiv_algSpace_reindex {m d₁ d₂ : ℕ} (h : d₁ = d₂)
    (C : Fin d₁ → AltMatrixF2 m) :
    Nonempty ((alternatingAlgebraOpOfMatrices C).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices (C ∘ (finCongr h).symm)).AlgSpace) := by
  subst h
  rw [reindex_finCongr_refl rfl C]
  exact ⟨RingEquiv.refl _⟩

private lemma altHorizConcat_reindex_rank {m d₁ d₂ : ℕ} (h : d₁ = d₂)
    (C : Fin d₁ → AltMatrixF2 m) :
    (altHorizConcat (C ∘ (finCongr h).symm)).rank = (altHorizConcat C).rank := by
  subst h
  exact congrArg (fun S ↦ (altHorizConcat S).rank) (reindex_finCongr_refl rfl C)

private lemma span_range_reindex {m d₁ d₂ : ℕ} (h : d₁ = d₂) (C : Fin d₁ → AltMatrixF2 m) :
    Submodule.span (ZMod 2) (Set.range (C ∘ (finCongr h).symm)) =
      Submodule.span (ZMod 2) (Set.range C) := by
  subst h
  exact congrArg (fun S ↦ Submodule.span (ZMod 2) (Set.range S)) (reindex_finCongr_refl rfl C)

/-- **Zero-padded classification for $m = 3$ (Table `tab:class`, row $m = 3$, $d \ge 2$)**: every
nondegenerate binary alternating algebra on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^d$ satisfies
$d \ge 2$ and is isomorphic as a ring either to the zero-padded algebra of `stdThreeTwo` (with
$d - 2$ zero blocks) or, when $d \ge 3$, to the zero-padded algebra of `stdThreeThree` (with
$d - 3$ zero blocks); for all $d \ge 3$ these two isomorphism classes are distinct. -/
theorem nondegenerate_dim_three_pad_classification {d : ℕ}
    {B : Fin d → AltMatrixF2 3} (hB : (altHorizConcat B).rank = 3) :
    ((2 ≤ d ∧ Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices (zeroExtendAltSeq stdThreeTwo (d - 2))).AlgSpace)) ∨
      (3 ≤ d ∧ Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
        (alternatingAlgebraOpOfMatrices
          (zeroExtendAltSeq stdThreeThree (d - 3))).AlgSpace))) ∧
      (3 ≤ d → IsEmpty
        ((alternatingAlgebraOpOfMatrices (zeroExtendAltSeq stdThreeTwo (d - 2))).AlgSpace ≃+*
          (alternatingAlgebraOpOfMatrices
            (zeroExtendAltSeq stdThreeThree (d - 3))).AlgSpace)) := by
  have hk_le_three :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) ≤ 3 := by
    have hsub := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range B))
    have h32 : Nat.choose 3 2 = 3 := rfl
    rw [finrank_altMatrixF2, h32] at hsub
    exact hsub
  have hk_le_d :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) ≤ d :=
    (finrank_range_le_card (R := ZMod 2) B).trans_eq (Fintype.card_fin d)
  have hk_ne_zero :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) ≠ 0 := by
    intro h0
    have hbot : Submodule.span (ZMod 2) (Set.range B) = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hB0 : ∀ k : Fin d, B k = 0 := fun k ↦ by
      have hk : B k ∈ Submodule.span (ZMod 2) (Set.range B) :=
        Submodule.subset_span (Set.mem_range_self k)
      rwa [hbot, Submodule.mem_bot] at hk
    have hv : (Pi.single 0 1 : Fin 3 → ZMod 2) ∈ altSeqRadical B := by
      rw [mem_altSeqRadical_iff]
      intro k
      rw [hB0 k, Submodule.coe_zero, Matrix.zero_mulVec]
    rw [(rank_altHorizConcat_eq_iff_radical_eq_bot B).mp hB, Submodule.mem_bot] at hv
    have h01 := congrFun hv 0
    rw [Pi.single_eq_same, Pi.zero_apply] at h01
    exact one_ne_zero h01
  have hk_ne_one :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) ≠ 1 := by
    intro h1
    obtain ⟨M, hM_span⟩ := finrank_eq_one_iff'.mp h1
    have hspan_eq : Submodule.span (ZMod 2) (Set.range B) = Submodule.span (ZMod 2) {M.1} := by
      ext X
      refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
      · obtain ⟨c, hc⟩ := hM_span.2 ⟨X, hX⟩
        have hc' : c • M.1 = X := congrArg Subtype.val hc
        rw [← hc', Submodule.mem_span_singleton]
        exact ⟨c, rfl⟩
      · rw [Submodule.mem_span_singleton] at hX
        obtain ⟨c, rfl⟩ := hX
        exact Submodule.smul_mem _ c M.2
    let C1 : Fin 1 → AltMatrixF2 3 := fun _ ↦ M.1
    have hspan_C1 : Submodule.span (ZMod 2) (Set.range C1) = Submodule.span (ZMod 2) {M.1} := by
      rw [show Set.range C1 = {M.1} from Set.range_const]
    have hrad_C1 : altSeqRadical C1 = ⊥ := by
      rw [← altSubspaceRadical_span_range, hspan_C1, ← hspan_eq, altSubspaceRadical_span_range,
        ← rank_altHorizConcat_eq_iff_radical_eq_bot]
      exact hB
    have hrank_C1 : (altHorizConcat C1).rank = 3 :=
      (rank_altHorizConcat_eq_iff_radical_eq_bot C1).mpr hrad_C1
    have hne : Nonempty {C : Fin 1 → AltMatrixF2 3 // (altHorizConcat C).rank = 3} :=
      ⟨⟨C1, hrank_C1⟩⟩
    have hpos : 0 < sCount 3 1 := Nat.card_pos
    rw [sCount_one_right_of_odd (⟨1, rfl⟩ : Odd 3)] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hdistinct :
      3 ≤ d → IsEmpty
        ((alternatingAlgebraOpOfMatrices (zeroExtendAltSeq stdThreeTwo (d - 2))).AlgSpace ≃+*
          (alternatingAlgebraOpOfMatrices
            (zeroExtendAltSeq stdThreeThree (d - 3))).AlgSpace) := by
    intro _
    refine ⟨fun f ↦ ?_⟩
    have hfin := BinaryAlternatingAlgebra.finrank_squareSubspace_eq_of_ringEquiv f
    rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices,
      finrank_squareSubspace_alternatingAlgebraOpOfMatrices,
      span_range_zeroExtendAltSeq, span_range_zeroExtendAltSeq,
      finrank_span_eq_card linearIndependent_stdThreeTwo,
      finrank_span_eq_card linearIndependent_stdThreeThree,
      Fintype.card_fin, Fintype.card_fin] at hfin
    omega
  refine ⟨?_, hdistinct⟩
  have hk_cases :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 2 ∨
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 3 := by
    omega
  rcases hk_cases with hk2 | hk3
  · left
    have hd2 : 2 ≤ d := by omega
    refine ⟨hd2, ?_⟩
    have heq : 2 + (d - 2) = d := Nat.add_sub_of_le hd2
    let C := zeroExtendAltSeq stdThreeTwo (d - 2)
    let C' := C ∘ (finCongr heq).symm
    have hC_rank : (altHorizConcat C).rank = 3 := by
      dsimp only [C]
      rw [altHorizConcat_zeroExtendAltSeq_rank]
      exact altHorizConcat_stdThreeTwo_rank
    have hC'_rank : (altHorizConcat C').rank = 3 :=
      (altHorizConcat_reindex_rank heq C).trans hC_rank
    have hcongr : AreCongruentAltSubspaces
        (Submodule.span (ZMod 2) (Set.range B))
        (Submodule.span (ZMod 2) (Set.range C')) := by
      rw [span_range_reindex heq C]
      dsimp only [C]
      rw [span_range_zeroExtendAltSeq]
      exact areCongruentAltSubspaces_dim_three_of_finrank_two hk2
    obtain ⟨f⟩ := (nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hC'_rank).mpr hcongr
    obtain ⟨g⟩ := ringEquiv_algSpace_reindex heq C
    exact ⟨f.trans g.symm⟩
  · right
    have hd3 : 3 ≤ d := by omega
    refine ⟨hd3, ?_⟩
    have heq : 3 + (d - 3) = d := Nat.add_sub_of_le hd3
    let C := zeroExtendAltSeq stdThreeThree (d - 3)
    let C' := C ∘ (finCongr heq).symm
    have hC_rank : (altHorizConcat C).rank = 3 := by
      dsimp only [C]
      rw [altHorizConcat_zeroExtendAltSeq_rank]
      exact altHorizConcat_stdThreeThree_rank
    have hC'_rank : (altHorizConcat C').rank = 3 :=
      (altHorizConcat_reindex_rank heq C).trans hC_rank
    have hcongr : AreCongruentAltSubspaces
        (Submodule.span (ZMod 2) (Set.range B))
        (Submodule.span (ZMod 2) (Set.range C')) := by
      have htopB : Submodule.span (ZMod 2) (Set.range B) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hk3, finrank_altMatrixF2]; rfl)
      have htopC' : Submodule.span (ZMod 2) (Set.range C') = ⊤ := by
        rw [span_range_reindex heq C]
        dsimp only [C]
        rw [span_range_zeroExtendAltSeq]
        exact Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card linearIndependent_stdThreeThree,
            Fintype.card_fin, finrank_altMatrixF2]; rfl)
      rw [htopB, htopC']
      exact areCongruentAltSubspaces_refl ⊤
    obtain ⟨f⟩ := (nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hC'_rank).mpr hcongr
    obtain ⟨g⟩ := ringEquiv_algSpace_reindex heq C
    exact ⟨f.trans g.symm⟩

/-- Cardinality of $\mathrm{GL}(6, \mathbb{F}_2)$:
$|\mathrm{GL}(6, \mathbb{F}_2)| = \prod_{j=0}^5 (2^6 - 2^j) = 20{,}158{,}709{,}760$. -/
theorem natCard_generalLinearGroup_six :
    Nat.card (Matrix.GeneralLinearGroup (Fin 6) (ZMod 2)) = 20158709760 := by
  rw [Matrix.card_GL_field]
  decide

end SmallPrimitiveClassification

end Papers.arxiv_2510_05848
