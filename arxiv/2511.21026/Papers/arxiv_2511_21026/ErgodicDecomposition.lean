module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Semigroups.BohrSpectrum
public import Papers.arxiv_2511_21026.Preliminaries
public import Papers.arxiv_2511_21026.SpectralDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Ergodic and Algebraic Subspace Decompositions for Inner Twisted Derivations

Formalization of Section 3 (Theorem 3.4) and Section 4
(Theorem 4.4) of Marwa Ennaceur, *"Spectral Theory and
Almost Periodic Structures in Hom--Lie Banach Algebras"* (`arXiv:2511.21026`, 2025-11-26), on
complex Banach algebras `[NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
[SMulCommClass ℂ A A] [CompleteSpace A]`:

1. **Subspaces and projections**: `almostPeriodicSubspace`, `fixedSubspace`, `ergodicSubspace`,
   closedness, mean-projection characterizations, `mem_fixedSubspace_iff_adTwisted_eq_zero`,
   and `almostPeriodicSubspace_eq_top`.
2. **Direct-sum decompositions**: `isCompl_fixedSubspace_ergodicSubspace`, topological norm
   equivalence `exists_norm_equiv_fixedSubspace_ergodicSubspace`, and
   `isCompl_almostPeriodicSubspace_ergodicSubspace_iff`.
3. **Dynamical invariance**: invariance of `almostPeriodicSubspace`, `fixedSubspace`, and
   `ergodicSubspace` under `α` (under `hcomm`) and `adTwisted α X`.
4. **Twisted bracket stability and Hom--Lie subalgebras**: `hrc`-free and `hbr`-free bracket
   closure (`almostPeriodicSubspace_bracket_mem_of_hrc`,
   `fixedSubspace_bracket_mem_of_isTwistedDerivation`), flow-commutation bracket closure
   (`almostPeriodicSubspace_bracket_mem`, `fixedSubspace_bracket_mem`,
   `ergodicSubspace_bracket_mem_left`, `ergodicSubspace_bracket_mem_right`), untwisted flow
   automorphism identity `innerTwistedGroup_id_bracket_comm`, and Hom--Lie subalgebra restrictions.
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

open Filter MeasureTheory Set Topology
open TauCeti.Semigroups

section SubspacesAndDirectSum

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- Closed complex span `A_ap(δ)` of purely imaginary eigenvectors of `innerTwistedGroup α X`. -/
def almostPeriodicSubspace (α : A →L[ℂ] A) (X : A) : Submodule ℂ A :=
  (Submodule.span ℂ {a : A | ∃ ω : ℝ, ∀ t : ℝ,
    innerTwistedGroup α X t a = Complex.exp ((ω : ℂ) * Complex.I * t) • a}).topologicalClosure

/-- Fixed-point subspace `Fix(T)` of `innerTwistedGroup α X`. -/
def fixedSubspace (α : A →L[ℂ] A) (X : A) : Submodule ℂ A where
  carrier := {a : A | ∀ t : ℝ, innerTwistedGroup α X t a = a}
  zero_mem' t := map_zero _
  add_mem' ha hb t := by rw [map_add, ha t, hb t]
  smul_mem' c {a} ha t := by
    rw [(innerTwistedGroup α X).isComplexLinear_apply (isComplexLinear_innerTwistedGroup α X) t,
      ha t]

/-- Ergodic subspace `A_erg(δ)` of vectors whose two-sided Cesàro averages tend to `0`. -/
def ergodicSubspace (α : A →L[ℂ] A) (X : A) : Submodule ℂ A where
  carrier := {a : A | Tendsto (fun R : ℝ ↦ (innerTwistedGroup α X).twoSidedCesaro R a) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun R : ℝ ↦ (innerTwistedGroup α X).twoSidedCesaro R 0) atTop (𝓝 0)
    simp only [StronglyContinuousGroup.twoSidedCesaro_apply_zero, tendsto_const_nhds]
  add_mem' {a b} ha hb := by
    change Tendsto (fun R : ℝ ↦ (innerTwistedGroup α X).twoSidedCesaro R (a + b)) atTop (𝓝 0)
    simp_rw [StronglyContinuousGroup.twoSidedCesaro_add]
    simpa using ha.add hb
  smul_mem' c {a} ha := by
    change Tendsto (fun R : ℝ ↦ (innerTwistedGroup α X).twoSidedCesaro R (c • a)) atTop (𝓝 0)
    simp_rw [StronglyContinuousGroup.twoSidedCesaro_complex_smul _
      (isComplexLinear_innerTwistedGroup α X)]
    simpa using ha.const_smul c

@[simp, grind =] theorem mem_fixedSubspace_iff (α : A →L[ℂ] A) (X a : A) :
    a ∈ fixedSubspace α X ↔ ∀ t : ℝ, innerTwistedGroup α X t a = a := Iff.rfl

@[simp, grind =] theorem mem_ergodicSubspace_iff (α : A →L[ℂ] A) (X a : A) :
    a ∈ ergodicSubspace α X ↔
      Tendsto (fun R : ℝ ↦ (innerTwistedGroup α X).twoSidedCesaro R a) atTop (𝓝 0) := Iff.rfl

/-- `almostPeriodicSubspace α X` is norm-closed in `A`. -/
theorem isClosed_almostPeriodicSubspace (α : A →L[ℂ] A) (X : A) :
    IsClosed (almostPeriodicSubspace α X : Set A) :=
  Submodule.isClosed_topologicalClosure _

/-- `fixedSubspace α X` is norm-closed in `A`. -/
theorem isClosed_fixedSubspace (α : A →L[ℂ] A) (X : A) :
    IsClosed (fixedSubspace α X : Set A) := by
  have heq : (fixedSubspace α X : Set A) =
      ((innerTwistedGroup α X).toSemigroup.fixedSubmodule : Set A) := by
    ext a; exact ((innerTwistedGroup α X).mem_fixedSubmodule_iff_forall_apply a).symm
  rw [heq]
  exact (innerTwistedGroup α X).toSemigroup.isClosed_fixedSubmodule

/-- Under Assumption 4.1 (`hrc`), `a ∈ fixedSubspace α X` iff `complexMeanProj` fixes `a`. -/
theorem mem_fixedSubspace_iff_complexMeanProj_eq_self (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a)))
    (a : A) :
    a ∈ fixedSubspace α X ↔
      (innerTwistedGroup α X).complexMeanProj (isComplexLinear_innerTwistedGroup α X) hrc a =
        a := by
  rw [mem_fixedSubspace_iff, ← (innerTwistedGroup α X).mem_fixedSubmodule_iff_forall_apply,
    StronglyContinuousGroup.complexMeanProj_apply]
  exact ⟨fun ha ↦ (innerTwistedGroup α X).meanProj_apply_of_mem_fixedSubmodule hrc ha,
    fun ha ↦ ha ▸ (innerTwistedGroup α X).meanProj_mem_fixedSubmodule hrc a⟩

/-- Under Assumption 4.1 (`hrc`), `a ∈ ergodicSubspace α X` iff `complexMeanProj` kills `a`. -/
theorem mem_ergodicSubspace_iff_complexMeanProj_eq_zero (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a)))
    (a : A) :
    a ∈ ergodicSubspace α X ↔
      (innerTwistedGroup α X).complexMeanProj (isComplexLinear_innerTwistedGroup α X) hrc a =
        0 := by
  rw [mem_ergodicSubspace_iff, StronglyContinuousGroup.complexMeanProj_apply]
  exact ⟨fun ha ↦ tendsto_nhds_unique
      ((innerTwistedGroup α X).tendsto_twoSidedCesaro_meanProj hrc a) ha,
    fun ha ↦ ha ▸ (innerTwistedGroup α X).tendsto_twoSidedCesaro_meanProj hrc a⟩

/-- Under Assumption 4.1 (`hrc`), `ergodicSubspace α X` is norm-closed in `A`. -/
theorem isClosed_ergodicSubspace (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a))) :
    IsClosed (ergodicSubspace α X : Set A) := by
  have heq : (ergodicSubspace α X : Set A) =
      ((innerTwistedGroup α X).complexMeanProj
        (isComplexLinear_innerTwistedGroup α X) hrc) ⁻¹' {0} := by
    ext a; simp [mem_ergodicSubspace_iff_complexMeanProj_eq_zero α X hrc a]
  rw [heq]
  exact isClosed_singleton.preimage
    ((innerTwistedGroup α X).complexMeanProj
      (isComplexLinear_innerTwistedGroup α X) hrc).continuous

/-- Under Assumption 4.1 (`hrc`), every element of `A` lies in `almostPeriodicSubspace α X`. -/
theorem almostPeriodicSubspace_eq_top (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a))) :
    almostPeriodicSubspace α X = ⊤ := by
  rw [Submodule.eq_top_iff']; intro a
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    (mem_closure_span_bohrCoeff α X hrc a)
  rintro _ ⟨ω, rfl⟩
  exact ⟨ω, fun t ↦ innerTwistedGroup_bohrCoeff α X hrc ω t a⟩

/-- Fixed vectors of `innerTwistedGroup α X` coincide with the kernel of `adTwisted α X`. -/
theorem mem_fixedSubspace_iff_adTwisted_eq_zero (α : A →L[ℂ] A) (X a : A) :
    a ∈ fixedSubspace α X ↔ adTwisted α X a = 0 := by
  rw [mem_fixedSubspace_iff]
  refine ⟨fun ha ↦ ?_, fun ha t ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ innerTwistedGroup α X s a)
        (adTwisted α X (innerTwistedGroup α X 0 a)) 0 := innerTwistedGroup_hasDerivAt α X a 0
    have hconst : (fun s : ℝ ↦ innerTwistedGroup α X s a) = fun _ : ℝ ↦ a := funext ha
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const 0 a)
    simpa [ha 0] using h0
  · rw [innerTwistedGroup_apply]
    exact ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp only [smul_apply, ha, smul_zero])

/-- Unconditional algebraic direct-sum decomposition `A = Fix(T) ⊕ A_erg(δ)` under `hrc`. -/
theorem isCompl_fixedSubspace_ergodicSubspace (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a))) :
    IsCompl (fixedSubspace α X) (ergodicSubspace α X) := by
  let P := (innerTwistedGroup α X).complexMeanProj (isComplexLinear_innerTwistedGroup α X) hrc
  have hid : ∀ x : A, P (P x) = P x := fun x ↦ by
    simp only [P, StronglyContinuousGroup.complexMeanProj_apply]
    exact ContinuousLinearMap.ext_iff.mp ((innerTwistedGroup α X).meanProj_idem hrc) x
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun a ⟨hfix, herg⟩ ↦ ?_),
    codisjoint_iff_le_sup.mpr fun a _ ↦ Submodule.mem_sup.mpr ⟨P a, ?_, a - P a, ?_,
      add_sub_cancel (P a) a⟩⟩
  · rw [Submodule.mem_bot, ← (mem_fixedSubspace_iff_complexMeanProj_eq_self α X hrc a).mp hfix,
      (mem_ergodicSubspace_iff_complexMeanProj_eq_zero α X hrc a).mp herg]
  · rw [mem_fixedSubspace_iff_complexMeanProj_eq_self α X hrc]; exact hid a
  · rw [mem_ergodicSubspace_iff_complexMeanProj_eq_zero α X hrc, map_sub, hid a, sub_self]

/-- Topological direct-sum norm equivalence `‖a‖ ≤ ‖P a‖ + ‖a - P a‖ ≤ C * ‖a‖` under `hrc`
(`main.tex:695`). -/
theorem exists_norm_equiv_fixedSubspace_ergodicSubspace (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a))) :
    let P := (innerTwistedGroup α X).complexMeanProj
      (isComplexLinear_innerTwistedGroup α X) hrc
    ∃ C : ℝ, 0 < C ∧ ∀ a : A, ‖a‖ ≤ ‖P a‖ + ‖a - P a‖ ∧ ‖P a‖ + ‖a - P a‖ ≤ C * ‖a‖ := by
  dsimp only
  set P := (innerTwistedGroup α X).complexMeanProj (isComplexLinear_innerTwistedGroup α X) hrc
  refine ⟨2 * ‖P‖ + 1, by positivity, fun a ↦ ⟨?_, ?_⟩⟩
  · conv_lhs => rw [← add_sub_cancel (P a) a]
    exact norm_add_le (P a) (a - P a)
  · have h1 : ‖P a‖ ≤ ‖P‖ * ‖a‖ := P.le_opNorm a
    have h2 : ‖a - P a‖ ≤ (‖P‖ + 1) * ‖a‖ :=
      ((norm_sub_le a (P a)).trans (add_le_add le_rfl h1)).trans_eq (by ring)
    calc ‖P a‖ + ‖a - P a‖ ≤ ‖P‖ * ‖a‖ + (‖P‖ + 1) * ‖a‖ := add_le_add h1 h2
      _ = (2 * ‖P‖ + 1) * ‖a‖ := by ring

/-- Characterization of `A = A_ap(δ) ⊕ A_erg(δ)` under Assumption 4.1 (`hrc`): it holds if and
only if `ergodicSubspace α X = ⊥` (Theorems 3.4 & 4.4). -/
theorem isCompl_almostPeriodicSubspace_ergodicSubspace_iff (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a))) :
    IsCompl (almostPeriodicSubspace α X) (ergodicSubspace α X) ↔ ergodicSubspace α X = ⊥ := by
  rw [almostPeriodicSubspace_eq_top α X hrc]
  exact ⟨fun h ↦ disjoint_top.mp h.disjoint.symm, fun h ↦ h ▸ isCompl_top_bot⟩

end SubspacesAndDirectSum

section Invariance

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- `almostPeriodicSubspace α X` is invariant under `α` when `α` commutes with `adTwisted α X`. -/
theorem almostPeriodicSubspace_invariant_twist (α : A →L[ℂ] A) (X : A)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    {a : A} (ha : a ∈ almostPeriodicSubspace α X) :
    α a ∈ almostPeriodicSubspace α X := by
  change a ∈ (almostPeriodicSubspace α X).comap α.toLinearMap
  refine Submodule.topologicalClosure_minimal _ ?_
    ((isClosed_almostPeriodicSubspace α X).preimage α.continuous) ha
  rw [Submodule.span_le]; rintro b ⟨ω, hb⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, fun t ↦ ?_⟩)
  change innerTwistedGroup α X t (α b) = Complex.exp ((ω : ℂ) * Complex.I * t) • α b
  rw [← twist_innerTwistedGroup_apply α X hcomm t b, hb t, map_smul]

/-- `almostPeriodicSubspace α X` is invariant under `adTwisted α X`. -/
theorem almostPeriodicSubspace_invariant_adTwisted (α : A →L[ℂ] A) (X : A)
    {a : A} (ha : a ∈ almostPeriodicSubspace α X) :
    adTwisted α X a ∈ almostPeriodicSubspace α X := by
  change a ∈ (almostPeriodicSubspace α X).comap (adTwisted α X).toLinearMap
  refine Submodule.topologicalClosure_minimal _ ?_
    ((isClosed_almostPeriodicSubspace α X).preimage (adTwisted α X).continuous) ha
  rw [Submodule.span_le]; rintro b ⟨ω, hb⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, fun t ↦ ?_⟩)
  change innerTwistedGroup α X t (adTwisted α X b) =
    Complex.exp ((ω : ℂ) * Complex.I * t) • adTwisted α X b
  rw [← adTwisted_innerTwistedGroup_apply α X t b, hb t, map_smul]

/-- `fixedSubspace α X` is invariant under `α` when `α` commutes with `adTwisted α X`. -/
theorem fixedSubspace_invariant_twist (α : A →L[ℂ] A) (X : A)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    {a : A} (ha : a ∈ fixedSubspace α X) :
    α a ∈ fixedSubspace α X := fun t ↦ by
  rw [← twist_innerTwistedGroup_apply α X hcomm t a, ha t]

/-- `fixedSubspace α X` is invariant under `adTwisted α X`. -/
theorem fixedSubspace_invariant_adTwisted (α : A →L[ℂ] A) (X : A)
    {a : A} (ha : a ∈ fixedSubspace α X) :
    adTwisted α X a ∈ fixedSubspace α X := by
  rw [(mem_fixedSubspace_iff_adTwisted_eq_zero α X a).mp ha]
  exact (fixedSubspace α X).zero_mem

private lemma twoSidedCesaro_comm (α : A →L[ℂ] A) (X : A) (T : A →L[ℂ] A) (a : A)
    (hT : ∀ t : ℝ, T (innerTwistedGroup α X t a) = innerTwistedGroup α X t (T a)) (R : ℝ) :
    (innerTwistedGroup α X).twoSidedCesaro R (T a) =
      T ((innerTwistedGroup α X).twoSidedCesaro R a) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [(innerTwistedGroup α X).twoSidedCesaro_of_nonpos hR,
      (innerTwistedGroup α X).twoSidedCesaro_of_nonpos hR]
  · rw [(innerTwistedGroup α X).twoSidedCesaro_of_pos hR,
      (innerTwistedGroup α X).twoSidedCesaro_of_pos hR]
    simp_rw [← hT]
    change (2 * R)⁻¹ • ∫ t in (-R)..R, (T.restrictScalars ℝ) (innerTwistedGroup α X t a) =
      (T.restrictScalars ℝ) ((2 * R)⁻¹ • ∫ t in (-R)..R, innerTwistedGroup α X t a)
    rw [(T.restrictScalars ℝ).intervalIntegral_comp_comm
      (((innerTwistedGroup α X).continuous_orbit a).intervalIntegrable (-R) R), map_smul]

/-- `ergodicSubspace α X` is invariant under `α` when `α` commutes with `adTwisted α X`. -/
theorem ergodicSubspace_invariant_twist (α : A →L[ℂ] A) (X : A)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    {a : A} (ha : a ∈ ergodicSubspace α X) :
    α a ∈ ergodicSubspace α X := by
  rw [mem_ergodicSubspace_iff] at ha ⊢
  have hlim : Tendsto (fun R : ℝ ↦ α ((innerTwistedGroup α X).twoSidedCesaro R a))
      atTop (𝓝 (α 0)) := (α.continuous.tendsto 0).comp ha
  rw [map_zero] at hlim
  exact hlim.congr fun R ↦
    (twoSidedCesaro_comm α X α a (fun t ↦ twist_innerTwistedGroup_apply α X hcomm t a) R).symm

/-- `ergodicSubspace α X` is invariant under `adTwisted α X`. -/
theorem ergodicSubspace_invariant_adTwisted (α : A →L[ℂ] A) (X : A)
    {a : A} (ha : a ∈ ergodicSubspace α X) :
    adTwisted α X a ∈ ergodicSubspace α X := by
  rw [mem_ergodicSubspace_iff] at ha ⊢
  have hlim : Tendsto (fun R : ℝ ↦ adTwisted α X ((innerTwistedGroup α X).twoSidedCesaro R a))
      atTop (𝓝 (adTwisted α X 0)) := ((adTwisted α X).continuous.tendsto 0).comp ha
  rw [map_zero] at hlim
  exact hlim.congr fun R ↦
    (twoSidedCesaro_comm α X (adTwisted α X) a
      (fun t ↦ adTwisted_innerTwistedGroup_apply α X t a) R).symm

end Invariance

section BracketStabilityAndSubalgebras

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- Under Assumption 4.1 (`hrc`) alone, `almostPeriodicSubspace α X` is closed under
`[·, ·]_α` (since `almostPeriodicSubspace α X = ⊤`). -/
theorem almostPeriodicSubspace_bracket_mem_of_hrc (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a)))
    (a b : A) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈
      almostPeriodicSubspace α X := by
  rw [almostPeriodicSubspace_eq_top α X hrc]
  exact Submodule.mem_top

/-- Hom-bracket Banach algebra structure on `almostPeriodicSubspace α X` under `hrc` and `hcomm`
(Theorem 4.4). -/
def almostPeriodicHomBanachBracketAlgebra_of_hrc (α : A →L[ℂ] A) (X : A)
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a)))
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α) :
    @HomBanachBracketAlgebra (almostPeriodicSubspace α X) _ _
      (isClosed_almostPeriodicSubspace α X).completeSpace_coe :=
  @HomBanachBracketAlgebra.restrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) (almostPeriodicSubspace α X)
    (isClosed_almostPeriodicSubspace α X).completeSpace_coe
    (fun _ ha ↦ almostPeriodicSubspace_invariant_twist α X hcomm ha)
    (fun a _ b _ ↦ almostPeriodicSubspace_bracket_mem_of_hrc α X hrc a b)

/-- Under `hrc` and `hcomm`, `almostPeriodicHomBanachBracketAlgebra_of_hrc` is a Hom--Lie Banach
subalgebra whenever `HomBanachBracketAlgebra.ofBanachAlgebra A α` is Hom--Lie. -/
theorem isHomLie_almostPeriodicHomBanachBracketAlgebra_of_hrc (α : A →L[ℂ] A) (X : A)
    [(HomBanachBracketAlgebra.ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie]
    (hrc : ∀ a : A, IsCompact (closure (Set.range fun t : ℝ ↦ innerTwistedGroup α X t a)))
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (almostPeriodicSubspace α X) _ _
      (isClosed_almostPeriodicSubspace α X).completeSpace_coe
      (almostPeriodicHomBanachBracketAlgebra_of_hrc α X hrc hcomm)).IsHomLie :=
  @HomBanachBracketAlgebra.instIsHomLieRestrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) _ (almostPeriodicSubspace α X)
    (isClosed_almostPeriodicSubspace α X).completeSpace_coe
    (fun _ ha ↦ almostPeriodicSubspace_invariant_twist α X hcomm ha)
    (fun a _ b _ ↦ almostPeriodicSubspace_bracket_mem_of_hrc α X hrc a b)

/-- When `adTwisted α X` is an `α`-twisted derivation commuting with `α`, `fixedSubspace α X` is
closed under the twisted bracket `[·, ·]_α` (without requiring flow-bracket commutation `hbr`). -/
theorem fixedSubspace_bracket_mem_of_isTwistedDerivation (α : A →L[ℂ] A) (X : A)
    (hder : IsTwistedDerivation α (adTwisted α X))
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    {a b : A} (ha : a ∈ fixedSubspace α X) (hb : b ∈ fixedSubspace α X) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈ fixedSubspace α X := by
  rw [mem_fixedSubspace_iff_adTwisted_eq_zero] at ha hb ⊢
  rw [HomBanachBracketAlgebra.ofBanachAlgebra_bracketCLM]
  have hcomm_apply := ContinuousLinearMap.ext_iff.mp hcomm (a * b - b * a)
  simp only [ContinuousLinearMap.comp_apply] at hcomm_apply
  rw [← hcomm_apply, map_sub, hder a b, hder b a, ha, hb]
  simp

/-- Hom-bracket Banach algebra structure on `fixedSubspace α X` when `α` is multiplicative and
commutes with `adTwisted α X`. -/
def fixedHomBanachBracketAlgebra_of_map_mul (α : A →L[ℂ] A) (X : A)
    (hα : ∀ a b : A, α (a * b) = α a * α b)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α) :
    @HomBanachBracketAlgebra (fixedSubspace α X) _ _
      (isClosed_fixedSubspace α X).completeSpace_coe :=
  @HomBanachBracketAlgebra.restrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) (fixedSubspace α X)
    (isClosed_fixedSubspace α X).completeSpace_coe
    (fun _ ha ↦ fixedSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ fixedSubspace_bracket_mem_of_isTwistedDerivation α X
      (isTwistedDerivation_adTwisted_of_map_mul α hα X) hcomm ha hb)

/-- When `α` is multiplicative and commutes with `adTwisted α X`,
`fixedHomBanachBracketAlgebra_of_map_mul` is a Hom--Lie Banach subalgebra. -/
theorem isHomLie_fixedHomBanachBracketAlgebra_of_map_mul (α : A →L[ℂ] A) (X : A)
    (hα : ∀ a b : A, α (a * b) = α a * α b)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (fixedSubspace α X) _ _
      (isClosed_fixedSubspace α X).completeSpace_coe
      (fixedHomBanachBracketAlgebra_of_map_mul α X hα hcomm)).IsHomLie :=
  @HomBanachBracketAlgebra.instIsHomLieRestrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α)
    (HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul A α hα)
    (fixedSubspace α X)
    (isClosed_fixedSubspace α X).completeSpace_coe
    (fun _ ha ↦ fixedSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ fixedSubspace_bracket_mem_of_isTwistedDerivation α X
      (isTwistedDerivation_adTwisted_of_map_mul α hα X) hcomm ha hb)

/-- Under flow-bracket commutation `hbr`, `almostPeriodicSubspace α X` is closed under
`[·, ·]_α`. -/
theorem almostPeriodicSubspace_bracket_mem (α : A →L[ℂ] A) (X : A)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b))
    {a b : A} (ha : a ∈ almostPeriodicSubspace α X)
    (hb : b ∈ almostPeriodicSubspace α X) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈
      almostPeriodicSubspace α X := by
  let H := HomBanachBracketAlgebra.ofBanachAlgebra A α
  let E : Set A := {c : A | ∃ ω : ℝ, ∀ t : ℝ,
    innerTwistedGroup α X t c = Complex.exp ((ω : ℂ) * Complex.I * t) • c}
  have h_eig : ∀ u ∈ E, ∀ v ∈ E, H.bracketCLM u v ∈ almostPeriodicSubspace α X := by
    rintro u ⟨ω₁, hu⟩ v ⟨ω₂, hv⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω₁ + ω₂, fun t ↦ ?_⟩)
    rw [hbr t u v, hu t, hv t, map_smul, ContinuousLinearMap.map_smul₂, smul_smul,
      ← Complex.exp_add]
    push_cast; ring_nf; rfl
  have h_left : ∀ u ∈ E, ∀ v ∈ almostPeriodicSubspace α X,
      H.bracketCLM u v ∈ almostPeriodicSubspace α X := fun u hu v hv ↦ by
    change v ∈ (almostPeriodicSubspace α X).comap (H.bracketCLM u).toLinearMap
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_almostPeriodicSubspace α X).preimage (H.bracketCLM u).continuous) hv
    rw [Submodule.span_le]; exact fun w hw ↦ h_eig u hu w hw
  change a ∈ (almostPeriodicSubspace α X).comap (H.bracketCLM.flip b).toLinearMap
  refine Submodule.topologicalClosure_minimal _ ?_
    ((isClosed_almostPeriodicSubspace α X).preimage (H.bracketCLM.flip b).continuous) ha
  rw [Submodule.span_le]; exact fun u hu ↦ h_left u hu b hb

/-- Under flow-bracket commutation `hbr`, `fixedSubspace α X` is closed under `[·, ·]_α`. -/
theorem fixedSubspace_bracket_mem (α : A →L[ℂ] A) (X : A)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b))
    {a b : A} (ha : a ∈ fixedSubspace α X) (hb : b ∈ fixedSubspace α X) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈ fixedSubspace α X :=
  fun t ↦ by rw [hbr t a b, ha t, hb t]

/-- Left action `[A_erg(δ), Fix(T)]_α ⊆ A_erg(δ)` under flow-bracket commutation `hbr`
(Theorem 3.4 repair). -/
theorem ergodicSubspace_bracket_mem_left (α : A →L[ℂ] A) (X : A)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b))
    {a b : A} (ha : a ∈ ergodicSubspace α X) (hb : b ∈ fixedSubspace α X) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈ ergodicSubspace α X := by
  let H := HomBanachBracketAlgebra.ofBanachAlgebra A α
  let L : A →L[ℂ] A := H.bracketCLM.flip b
  have hcomm : ∀ t : ℝ, L (innerTwistedGroup α X t a) = innerTwistedGroup α X t (L a) := fun t ↦ by
    change H.bracketCLM (innerTwistedGroup α X t a) b = innerTwistedGroup α X t (H.bracketCLM a b)
    rw [hbr t a b, hb t]
  rw [mem_ergodicSubspace_iff] at ha ⊢
  have hlim : Tendsto (fun R : ℝ ↦ L ((innerTwistedGroup α X).twoSidedCesaro R a))
      atTop (𝓝 (L 0)) := (L.continuous.tendsto 0).comp ha
  rw [map_zero] at hlim
  exact hlim.congr fun R ↦ (twoSidedCesaro_comm α X L a hcomm R).symm

/-- Right action `[Fix(T), A_erg(δ)]_α ⊆ A_erg(δ)` under flow-bracket commutation `hbr`
(Theorem 3.4 repair). -/
theorem ergodicSubspace_bracket_mem_right (α : A →L[ℂ] A) (X : A)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b))
    {a b : A} (ha : a ∈ fixedSubspace α X) (hb : b ∈ ergodicSubspace α X) :
    (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b ∈ ergodicSubspace α X := by
  rw [(HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM_skew a b]
  exact (ergodicSubspace α X).neg_mem (ergodicSubspace_bracket_mem_left α X hbr hb ha)

/-- Hom-bracket Banach algebra structure on `almostPeriodicSubspace α X` under `hcomm` and `hbr`. -/
def almostPeriodicHomBanachBracketAlgebra (α : A →L[ℂ] A) (X : A)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b)) :
    @HomBanachBracketAlgebra (almostPeriodicSubspace α X) _ _
      (isClosed_almostPeriodicSubspace α X).completeSpace_coe :=
  @HomBanachBracketAlgebra.restrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) (almostPeriodicSubspace α X)
    (isClosed_almostPeriodicSubspace α X).completeSpace_coe
    (fun _ ha ↦ almostPeriodicSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ almostPeriodicSubspace_bracket_mem α X hbr ha hb)

/-- Under `hcomm` and `hbr`, `almostPeriodicHomBanachBracketAlgebra` is a Hom--Lie Banach
subalgebra whenever `HomBanachBracketAlgebra.ofBanachAlgebra A α` is Hom--Lie. -/
theorem isHomLie_almostPeriodicHomBanachBracketAlgebra (α : A →L[ℂ] A) (X : A)
    [(HomBanachBracketAlgebra.ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie]
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b)) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (almostPeriodicSubspace α X) _ _
      (isClosed_almostPeriodicSubspace α X).completeSpace_coe
      (almostPeriodicHomBanachBracketAlgebra α X hcomm hbr)).IsHomLie :=
  @HomBanachBracketAlgebra.instIsHomLieRestrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) _ (almostPeriodicSubspace α X)
    (isClosed_almostPeriodicSubspace α X).completeSpace_coe
    (fun _ ha ↦ almostPeriodicSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ almostPeriodicSubspace_bracket_mem α X hbr ha hb)

/-- Hom-bracket Banach algebra structure on `fixedSubspace α X` under `hcomm` and `hbr`. -/
def fixedHomBanachBracketAlgebra (α : A →L[ℂ] A) (X : A)
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b)) :
    @HomBanachBracketAlgebra (fixedSubspace α X) _ _
      (isClosed_fixedSubspace α X).completeSpace_coe :=
  @HomBanachBracketAlgebra.restrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) (fixedSubspace α X)
    (isClosed_fixedSubspace α X).completeSpace_coe
    (fun _ ha ↦ fixedSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ fixedSubspace_bracket_mem α X hbr ha hb)

/-- Under `hcomm` and `hbr`, `fixedHomBanachBracketAlgebra` is a Hom--Lie Banach subalgebra
whenever `HomBanachBracketAlgebra.ofBanachAlgebra A α` is Hom--Lie. -/
theorem isHomLie_fixedHomBanachBracketAlgebra (α : A →L[ℂ] A) (X : A)
    [(HomBanachBracketAlgebra.ofBanachAlgebra A α).toHomBracketAlgebra.IsHomLie]
    (hcomm : α.comp (adTwisted α X) = (adTwisted α X).comp α)
    (hbr : ∀ (t : ℝ) (a b : A),
      innerTwistedGroup α X t
        ((HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM a b) =
        (HomBanachBracketAlgebra.ofBanachAlgebra A α).bracketCLM
          (innerTwistedGroup α X t a) (innerTwistedGroup α X t b)) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (fixedSubspace α X) _ _
      (isClosed_fixedSubspace α X).completeSpace_coe
      (fixedHomBanachBracketAlgebra α X hcomm hbr)).IsHomLie :=
  @HomBanachBracketAlgebra.instIsHomLieRestrict A _ _ _
    (HomBanachBracketAlgebra.ofBanachAlgebra A α) _ (fixedSubspace α X)
    (isClosed_fixedSubspace α X).completeSpace_coe
    (fun _ ha ↦ fixedSubspace_invariant_twist α X hcomm ha)
    (fun _ ha _ hb ↦ fixedSubspace_bracket_mem α X hbr ha hb)

private lemma innerTwistedGroup_id_mul (X : A) (t : ℝ) (u v : A) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t (u * v) =
      innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t u *
        innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t v := by
  let α : A →L[ℂ] A := ContinuousLinearMap.id ℂ A
  let T := innerTwistedGroup α X
  let B : A →L[ℝ] A := (adTwisted α X).restrictScalars ℝ
  let f : ℝ → A →L[ℝ] A := fun s ↦ (T t : A →L[ℝ] A).comp (NormedSpace.exp ((-s) • B))
  let g : ℝ → A := fun s ↦ T s u * T s v
  have hf : ∀ s : ℝ, HasDerivAt f
      (-((T t : A →L[ℝ] A).comp ((NormedSpace.exp ((-s) • B)).comp B))) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • B))
        (-((NormedSpace.exp ((-s) • B)).comp B)) s := by
      have h0 := (hasDerivAt_exp_smul_const B (-s)).scomp s (hasDerivAt_neg s)
      rwa [neg_one_smul, ContinuousLinearMap.mul_def] at h0
    have h2 := (ContinuousLinearMap.compL ℝ A A A (T t : A →L[ℝ] A)).hasFDerivAt.comp_hasDerivAt
      s h1
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply, map_neg] using h2
  have hg : ∀ s : ℝ, HasDerivAt g (B (T s u * T s v)) s := fun s ↦ by
    have hpair : HasDerivAt (fun r : ℝ ↦ (T r u, T r v)) (B (T s u), B (T s v)) s := by
      have hp := ((innerTwistedGroup_hasDerivAt α X u s).hasFDerivAt.prodMk
        (innerTwistedGroup_hasDerivAt α X v s).hasFDerivAt).hasDerivAt
      simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, B, ContinuousLinearMap.coe_restrictScalars'] using hp
    have hmul : HasDerivAt (fun r : ℝ ↦ T r u * T r v)
        (B (T s u) * T s v + T s u * B (T s v)) s := by
      have hm := ((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.hasFDerivAt
        (T s u, T s v)).comp_hasDerivAt s hpair
      simpa only [Function.comp_def, ContinuousLinearMap.mul_apply',
        IsBoundedBilinearMap.deriv_apply, add_comm] using hm
    have hder : B (T s u * T s v) = B (T s u) * T s v + T s u * B (T s v) := by
      simp only [B, ContinuousLinearMap.coe_restrictScalars', adTwisted_apply,
        ContinuousLinearMap.id_apply, α, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hder]
    exact hmul
  have hfg : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ f r (g r)) 0 s := fun s ↦ by
    have hd := (hf s).clm_apply (hg s)
    convert hd using 1; simp [f, g, ContinuousLinearMap.comp_apply]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hfg s).differentiableAt)
    (fun s ↦ (hfg s).deriv) t 0
  have ht_eq : f t (g t) = T t u * T t v := by
    have hTt : (T t : A →L[ℝ] A).comp (NormedSpace.exp ((-t) • B)) =
        (T 0 : A →L[ℝ] A) := by
      ext y
      change T t (NormedSpace.exp ((-t) • B) y) = T 0 y
      rw [← StronglyContinuousGroup.ofBounded_apply B (-t), ← innerTwistedGroup_def,
        ← T.map_add_apply, add_neg_cancel]
    simp only [f, g, hTt, T.map_zero_apply]
  have h0_eq : f 0 (g 0) = T t (u * v) := by simp [f, g]
  exact ((ht_eq.symm.trans hconst).trans h0_eq).symm

/-- When `α = id`, the group `innerTwistedGroup id X t` acts by bracket automorphisms:
`T(t)[a, b]_id = [T(t)a, T(t)b]_id` (Theorem 3.4 repair). -/
theorem innerTwistedGroup_id_bracket_comm (X : A) (t : ℝ) (a b : A) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t
      ((HomBanachBracketAlgebra.ofBanachAlgebra A
        (ContinuousLinearMap.id ℂ A)).bracketCLM a b) =
    (HomBanachBracketAlgebra.ofBanachAlgebra A
      (ContinuousLinearMap.id ℂ A)).bracketCLM
      (innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a)
      (innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t b) := by
  simp only [HomBanachBracketAlgebra.ofBanachAlgebra_bracketCLM, ContinuousLinearMap.id_apply,
    map_sub, innerTwistedGroup_id_mul]

end BracketStabilityAndSubalgebras

end

end Papers.arxiv_2511_21026
