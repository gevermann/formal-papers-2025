module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12531.Extensions
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Lie.Pi

import Papers.arxiv_2511_12531.Theorem1
import PaperLib.Algebra.Lie.OuterDerivation.Complete
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Whitehead

/-!
# Central and Cocentral Extensions, Complete Lie Algebras, and Theorem 2 (`arXiv:2511.12531`, §3)

This module formalizes Section 3 of `arXiv:2511.12531`:

1. **Central and cocentral extensions** (`IsCentralExtension`, `IsCocentralExtension`,
   `isCocentralExtension_splitsTrivially_iff`): Definitions 3.1–3.2 and Remark 3.3.
2. **Properties and finite direct products of complete Lie algebras**
   (`isComplete_of_subsingleton`, `not_isLieAbelian_of_isComplete_of_nontrivial`,
   `isComplete_of_isSemisimple`, `not_isComplete_of_isNilpotent_of_nontrivial`,
   `isComplete_prod`, `isComplete_pi`): Remark 3.5 and Proposition 3.6.
3. **Theorem 2, Remark 3.7, and Corollary 3.8** (`thm2_forward_finiteDimensional`,
   `thm2_general_iff`, `thm2`, `rmk_3_7_alternative`, `isComplete_iff_subsingleton_cohomology`):
   characterization of complete Lie algebras via trivial splitting of cocentral extensions and
   vanishing of `H⁰(A, A)` and `H¹(A, A)`.
4. **Algorithm 1 repair, Example 3.9, and Table 1** (`bracketMatrixMap`,
   `center_eq_bot_iff_ker_bracketMatrixMap_eq_bot`, `isComplete_iff_bracketMatrix_and_finrank_der`,
   `S4_12`, `isComplete_s4_12`, `isComplete_affineLine`, `isComplete_slFinTwo`, `isComplete_so3`,
   `isComplete_affineLine_prod`, plus witnesses refuting Equation (3.7) necessity and the spurious
   Table 1 rows `sl₂(K) ⊕ K` and `so₃(ℝ) ⊕ ℝ`).

## Main declarations

* `Papers.arxiv_2511_12531.IsCentralExtension`,
  `Papers.arxiv_2511_12531.IsCocentralExtension`,
  `Papers.arxiv_2511_12531.isCocentralExtension_splitsTrivially_iff`
* `Papers.arxiv_2511_12531.isComplete_of_isSemisimple`,
  `Papers.arxiv_2511_12531.isComplete_prod`, `Papers.arxiv_2511_12531.isComplete_pi`
* `Papers.arxiv_2511_12531.thm2_general_iff`, `Papers.arxiv_2511_12531.thm2`,
  `Papers.arxiv_2511_12531.rmk_3_7_alternative`,
  `Papers.arxiv_2511_12531.isComplete_iff_subsingleton_cohomology`
* `Papers.arxiv_2511_12531.bracketMatrixMap`,
  `Papers.arxiv_2511_12531.center_eq_bot_iff_ker_bracketMatrixMap_eq_bot`,
  `Papers.arxiv_2511_12531.isComplete_iff_bracketMatrix_and_finrank_der`
* `Papers.arxiv_2511_12531.S4_12`, `Papers.arxiv_2511_12531.isComplete_s4_12`,
  `Papers.arxiv_2511_12531.isComplete_affineLine`,
  `Papers.arxiv_2511_12531.isComplete_slFinTwo`,
  `Papers.arxiv_2511_12531.isComplete_so3`,
  `Papers.arxiv_2511_12531.isComplete_affineLine_prod`

## Source correspondence

* `ArXiv_Version.tex`: Section 3 (`DCLE`, `CE1`, `CCE1`, `R213`, `R35`, `P36`, `thm2`, `R35` /
  Remark 3.7, `prop-H0andH1`, `eq-center`, `der=ad`, `alg1`, `Ex-aff(2)+aff(2)`, `tab-completeLA`).

## Formalization Notes

* Part 2 of the proof of Theorem 2 (`ArXiv_Version.tex:496-519`) constructs `B = A ⊕_D K` from
  `D(x) = ρ(x) z₀` and claims `B ≇ A ⊕ K`; in fact, whenever `D` is inner (as holds after Part 1
  establishes `Der(A) = ad(A)`), `A ⋊_D K` always splits trivially
  (`splitsTrivially_semiDirectSum_ad`).
* Equation (3.7) (`det (∑_k c_{ij}^k) ≠ 0`, `ArXiv_Version.tex:558-560`) is sufficient but not
  necessary for `Z(A) = 0`: for every odd-dimensional Lie algebra (such as `sl₂(K)` and `so₃(ℝ)`),
  the matrix is skew-symmetric of odd order and hence singular
  (`det_sum_structureConstants_slFinTwo_eq_zero`).
* Table 1 (`ArXiv_Version.tex:632-633`) erroneously lists `sl₂(K) ⊕ K` and `so₃(ℝ) ⊕ ℝ` as complete;
  both have 1-dimensional center (`not_isComplete_prod_of_isLieAbelian`).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module

section CentralAndCocentral

/-- A Lie algebra extension `0 → V → E.L → C → 0` is a **central extension** if the image of `V`
lies in the center of `E.L` (Definition 3.1). -/
def IsCentralExtension {R V C : Type*} [CommRing R] [LieRing V] [LieAlgebra R V]
    [LieRing C] [LieAlgebra R C] (E : LieAlgebra.Extension R V C) : Prop :=
  E.incl.range ≤ LieAlgebra.center R E.L

theorem isCentralExtension_def {R V C : Type*} [CommRing R] [LieRing V] [LieAlgebra R V]
    [LieRing C] [LieAlgebra R C] (E : LieAlgebra.Extension R V C) :
    IsCentralExtension E = (E.incl.range ≤ LieAlgebra.center R E.L) := by rfl

/-- Equivalence between `IsCentralExtension E` and `E.proj.IsCentralExtension`. -/
@[simp]
theorem isCentralExtension_iff_lieHom {R V C : Type*} [CommRing R] [LieRing V] [LieAlgebra R V]
    [LieRing C] [LieAlgebra R C] (E : LieAlgebra.Extension R V C) :
    IsCentralExtension E ↔ E.proj.IsCentralExtension :=
  (LieAlgebra.Extension.isCentralExtension_proj_iff E).symm

/-- In any central extension `0 → V → E.L → C → 0`, the kernel Lie algebra `V` is abelian. -/
theorem isLieAbelian_of_isCentralExtension {R V C : Type*} [CommRing R] [LieRing V] [LieAlgebra R V]
    [LieRing C] [LieAlgebra R C] {E : LieAlgebra.Extension R V C}
    (hE : IsCentralExtension E) : IsLieAbelian V := by
  rw [isCentralExtension_def] at hE
  refine ⟨fun v₁ v₂ ↦ E.incl_injective ?_⟩
  rw [LieHom.map_lie, map_zero]
  have hv₂ : E.incl v₂ ∈ LieAlgebra.center R E.L := hE ⟨v₂, rfl⟩
  exact (LieModule.mem_maxTrivSubmodule R E.L E.L _).mp hv₂ (E.incl v₁)

/-- A Lie algebra extension `0 → A → E.L → V → 0` is a **cocentral extension** if the quotient
`V` is an abelian Lie algebra (Definition 3.2). -/
def IsCocentralExtension {R A V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V] (_E : LieAlgebra.Extension R A V) : Prop :=
  IsLieAbelian V

theorem isCocentralExtension_def {R A V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V] (E : LieAlgebra.Extension R A V) :
    IsCocentralExtension E = IsLieAbelian V := by rfl

@[simp]
theorem isCocentralExtension_iff {R A V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V] (E : LieAlgebra.Extension R A V) :
    IsCocentralExtension E ↔ IsLieAbelian V :=
  Iff.rfl

/-- **Remark 3.3**: a cocentral extension `0 → A → E.L → V → 0` splits trivially if and only if
`E.proj` has a Lie algebra right inverse `q : V →ₗ⁅R⁆ E.L` whose induced action on `A` is
trivial. -/
theorem isCocentralExtension_splitsTrivially_iff {R A V : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [LieRing V] [LieAlgebra R V]
    (E : LieAlgebra.Extension R A V) :
    SplitsTrivially E ↔
      ∃ q : V →ₗ⁅R⁆ E.L, E.proj.comp q = LieHom.id ∧ inducedAction E q = 0 :=
  splitsTrivially_iff_exists_section_trivial E

/-- For a cocentral extension (`IsLieAbelian V`), trivial splitting is equivalent to the existence
of an `R`-linear section `q : V →ₗ[R] E.L` with commuting image that centralizes `E.incl`. -/
theorem isCocentralExtension_splitsTrivially_iff_linear {R A V : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [LieRing V] [LieAlgebra R V] [IsLieAbelian V]
    (E : LieAlgebra.Extension R A V) :
    SplitsTrivially E ↔
      ∃ q : V →ₗ[R] E.L, E.proj.toLinearMap.comp q = LinearMap.id ∧
        (∀ v₁ v₂, ⁅q v₁, q v₂⁆ = 0) ∧ (∀ v a, ⁅q v, E.incl a⁆ = 0) := by
  rw [splitsTrivially_iff_exists_section_bracket_zero]
  constructor
  · rintro ⟨q, hq, hbr⟩
    refine ⟨q.toLinearMap, LinearMap.ext fun v ↦ DFunLike.congr_fun hq v, fun v₁ v₂ ↦ ?_, hbr⟩
    change ⁅q v₁, q v₂⁆ = 0
    rw [← q.map_lie, trivial_lie_zero, map_zero]
  · rintro ⟨q, hq, hcomm, hbr⟩
    refine ⟨{ toLinearMap := q, map_lie' := fun {v₁ v₂} ↦ ?_ }, ?_, hbr⟩
    · change q ⁅v₁, v₂⁆ = ⁅q v₁, q v₂⁆
      rw [trivial_lie_zero, map_zero, hcomm]
    · exact LieHom.ext (LinearMap.congr_fun hq)

end CentralAndCocentral

section CompleteProperties

/-- **Remark 3.5(1)**: every trivial (subsingleton) Lie algebra is complete. -/
theorem isComplete_of_subsingleton {R A : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [Subsingleton A] : LieAlgebra.IsComplete R A where
  center_eq_bot := eq_bot_iff.mpr fun x _ ↦ Subsingleton.elim x 0
  ad_surjective _ := ⟨0, LieDerivation.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- **Remark 3.5(2)**: every nontrivial complete Lie algebra is non-abelian. -/
theorem not_isLieAbelian_of_isComplete_of_nontrivial {R A : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [LieAlgebra.IsComplete R A] [Nontrivial A] :
    ¬ IsLieAbelian A := by
  intro hab
  let idDer : LieDerivation R A A :=
    { toLinearMap := LinearMap.id
      leibniz' := fun a b ↦ by simp [trivial_lie_zero] }
  obtain ⟨x, hx⟩ := LieAlgebra.IsComplete.ad_surjective (R := R) (L := A) idDer
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h0 := congrArg (fun d : LieDerivation R A A ↦ d a) hx
  rw [LieDerivation.ad_apply_apply, trivial_lie_zero] at h0
  exact ha h0.symm

/-- **Remark 3.5(3)**: over a field of characteristic zero, every finite-dimensional semisimple
Lie algebra is complete. -/
theorem isComplete_of_isSemisimple {K A : Type*} [Field K] [CharZero K]
    [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] [IsSemisimple K A] :
    LieAlgebra.IsComplete K A where
  center_eq_bot := LieAlgebra.center_eq_bot K A
  ad_surjective D := by
    obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner D
    refine ⟨-m, LieDerivation.ext fun x ↦ ?_⟩
    have hmx := congrArg (fun d : LieDerivation K A A ↦ d x) hm
    simpa [LieDerivation.ad_apply_apply, LieDerivation.inner_apply_apply, lie_skew] using hmx

/-- **Remark 3.5(4)**: no nontrivial nilpotent Lie algebra is complete. -/
theorem not_isComplete_of_isNilpotent_of_nontrivial {R A : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [Nontrivial A] [LieRing.IsNilpotent A] :
    ¬ LieAlgebra.IsComplete R A := by
  intro h
  have hnt : Nontrivial (center R A) := LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨z, hz⟩ := exists_ne (0 : center R A)
  have hzbot : z.1 ∈ (⊥ : LieIdeal R A) := h.center_eq_bot ▸ z.2
  rw [LieSubmodule.mem_bot] at hzbot
  exact hz (Subtype.ext hzbot)

/-- **Proposition 3.6 (binary case)**: the direct product of two complete Lie algebras is
complete. -/
theorem isComplete_prod {R A₁ A₂ : Type*} [CommRing R]
    [LieRing A₁] [LieAlgebra R A₁] [LieRing A₂] [LieAlgebra R A₂]
    [LieAlgebra.IsComplete R A₁] [LieAlgebra.IsComplete R A₂] :
    LieAlgebra.IsComplete R (A₁ × A₂) where
  center_eq_bot := by
    rw [eq_bot_iff]
    rintro ⟨z₁, z₂⟩ hz
    rw [LieSubmodule.mem_bot]
    have hz₁ : z₁ ∈ center R A₁ := (LieModule.mem_maxTrivSubmodule R A₁ A₁ _).mpr fun x ↦ by
      have h := (LieModule.mem_maxTrivSubmodule R (A₁ × A₂) (A₁ × A₂) _).mp hz (x, 0)
      exact congrArg Prod.fst h
    have hz₂ : z₂ ∈ center R A₂ := (LieModule.mem_maxTrivSubmodule R A₂ A₂ _).mpr fun y ↦ by
      have h := (LieModule.mem_maxTrivSubmodule R (A₁ × A₂) (A₁ × A₂) _).mp hz (0, y)
      exact congrArg Prod.snd h
    rw [LieAlgebra.IsComplete.center_eq_bot (R := R) (L := A₁), LieSubmodule.mem_bot] at hz₁
    rw [LieAlgebra.IsComplete.center_eq_bot (R := R) (L := A₂), LieSubmodule.mem_bot] at hz₂
    exact Prod.ext hz₁ hz₂
  ad_surjective D := by
    have hinv₁ (x₁ : A₁) : (D (x₁, 0)).2 = 0 := by
      have hmem : (D (x₁, 0)).2 ∈ center R A₂ :=
        (LieModule.mem_maxTrivSubmodule R A₂ A₂ _).mpr fun y₂ ↦ by
          have h0 : (⁅(x₁, (0 : A₂)), ((0 : A₁), y₂)⁆) = 0 :=
            Prod.ext (lie_zero x₁) (zero_lie y₂)
          have hD := congrArg (fun p : A₁ × A₂ ↦ p.2)
            (D.apply_lie_eq_add (x₁, (0 : A₂)) ((0 : A₁), y₂))
          rw [h0, map_zero, Prod.snd_zero] at hD
          change (0 : A₂) = ⁅(0 : A₂), (D (0, y₂)).2⁆ + ⁅(D (x₁, 0)).2, y₂⁆ at hD
          rw [zero_lie, zero_add] at hD
          rw [← lie_skew, ← hD, neg_zero]
      rwa [LieAlgebra.IsComplete.center_eq_bot (R := R) (L := A₂), LieSubmodule.mem_bot] at hmem
    have hinv₂ (x₂ : A₂) : (D (0, x₂)).1 = 0 := by
      have hmem : (D (0, x₂)).1 ∈ center R A₁ :=
        (LieModule.mem_maxTrivSubmodule R A₁ A₁ _).mpr fun y₁ ↦ by
          have h0 : (⁅((0 : A₁), x₂), (y₁, (0 : A₂))⁆) = 0 :=
            Prod.ext (zero_lie y₁) (lie_zero x₂)
          have hD := congrArg (fun p : A₁ × A₂ ↦ p.1)
            (D.apply_lie_eq_add ((0 : A₁), x₂) (y₁, (0 : A₂)))
          rw [h0, map_zero, Prod.fst_zero] at hD
          change (0 : A₁) = ⁅(0 : A₁), (D (y₁, 0)).1⁆ + ⁅(D (0, x₂)).1, y₁⁆ at hD
          rw [zero_lie, zero_add] at hD
          rw [← lie_skew, ← hD, neg_zero]
      rwa [LieAlgebra.IsComplete.center_eq_bot (R := R) (L := A₁), LieSubmodule.mem_bot] at hmem
    let D₁ : LieDerivation R A₁ A₁ :=
      { toFun := fun x₁ ↦ (D (x₁, 0)).1
        map_add' := fun x₁ y₁ ↦ by
          have hxy : (x₁ + y₁, (0 : A₂)) = (x₁, 0) + (y₁, 0) := Prod.ext rfl (add_zero 0).symm
          rw [hxy, map_add, Prod.fst_add]
        map_smul' := fun r x₁ ↦ by
          have hsm : (r • x₁, (0 : A₂)) = r • (x₁, (0 : A₂)) := Prod.ext rfl (smul_zero r).symm
          change (D (r • x₁, (0 : A₂))).1 = r • (D (x₁, (0 : A₂))).1
          rw [hsm, map_smul, Prod.smul_fst]
        leibniz' := fun x₁ y₁ ↦ by
          have hbr : (⁅x₁, y₁⁆, (0 : A₂)) = ⁅(x₁, (0 : A₂)), (y₁, 0)⁆ :=
            Prod.ext rfl (lie_zero 0).symm
          change (D (⁅x₁, y₁⁆, (0 : A₂))).1 = ⁅x₁, (D (y₁, 0)).1⁆ - ⁅y₁, (D (x₁, 0)).1⁆
          rw [hbr, D.apply_lie_eq_sub]; rfl }
    let D₂ : LieDerivation R A₂ A₂ :=
      { toFun := fun x₂ ↦ (D (0, x₂)).2
        map_add' := fun x₂ y₂ ↦ by
          have hxy : ((0 : A₁), x₂ + y₂) = (0, x₂) + (0, y₂) := Prod.ext (add_zero 0).symm rfl
          rw [hxy, map_add, Prod.snd_add]
        map_smul' := fun r x₂ ↦ by
          have hsm : ((0 : A₁), r • x₂) = r • ((0 : A₁), x₂) := Prod.ext (smul_zero r).symm rfl
          change (D ((0 : A₁), r • x₂)).2 = r • (D ((0 : A₁), x₂)).2
          rw [hsm, map_smul, Prod.smul_snd]
        leibniz' := fun x₂ y₂ ↦ by
          have hbr : ((0 : A₁), ⁅x₂, y₂⁆) = ⁅((0 : A₁), x₂), (0, y₂)⁆ :=
            Prod.ext (lie_zero 0).symm rfl
          change (D ((0 : A₁), ⁅x₂, y₂⁆)).2 = ⁅x₂, (D (0, y₂)).2⁆ - ⁅y₂, (D (0, x₂)).2⁆
          rw [hbr, D.apply_lie_eq_sub]; rfl }
    obtain ⟨a₁, ha₁⟩ := LieAlgebra.IsComplete.ad_surjective (R := R) (L := A₁) D₁
    obtain ⟨a₂, ha₂⟩ := LieAlgebra.IsComplete.ad_surjective (R := R) (L := A₂) D₂
    refine ⟨(a₁, a₂), LieDerivation.ext fun ⟨x₁, x₂⟩ ↦ ?_⟩
    have hx : (x₁, x₂) = (x₁, 0) + (0, x₂) := Prod.ext (add_zero x₁).symm (zero_add x₂).symm
    have h1 : D (x₁, 0) = (D₁ x₁, 0) := Prod.ext rfl (hinv₁ x₁)
    have h2 : D (0, x₂) = (0, D₂ x₂) := Prod.ext (hinv₂ x₂) rfl
    have had₁ := congrArg (fun d : LieDerivation R A₁ A₁ ↦ d x₁) ha₁
    have had₂ := congrArg (fun d : LieDerivation R A₂ A₂ ↦ d x₂) ha₂
    rw [LieDerivation.ad_apply_apply] at had₁ had₂
    rw [LieDerivation.ad_apply_apply, LieAlgebra.Prod.bracket_apply, had₁, had₂]
    conv_rhs => rw [hx, map_add, h1, h2]
    exact Prod.ext (add_zero _).symm (zero_add _).symm

/-- **Proposition 3.6 (finite family case)**: the direct product of any finite family of complete
Lie algebras is complete. -/
theorem isComplete_pi {R ι : Type*} [CommRing R] [Finite ι] {A : ι → Type*}
    [∀ i, LieRing (A i)] [∀ i, LieAlgebra R (A i)] (hA : ∀ i, LieAlgebra.IsComplete R (A i)) :
    LieAlgebra.IsComplete R (∀ i, A i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨?_, fun D ↦ ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    ext i
    have hzi : z i ∈ center R (A i) :=
      (LieModule.mem_maxTrivSubmodule R (A i) (A i) _).mpr fun y ↦ by
        have h := congrFun ((LieModule.mem_maxTrivSubmodule R (∀ k, A k) (∀ k, A k) _).mp hz
          (Pi.single i y)) i
        simpa using h
    rw [(hA i).center_eq_bot, LieSubmodule.mem_bot] at hzi
    exact hzi
  · have hinv {i j : ι} (hij : i ≠ j) (x : A i) : D (Pi.single i x) j = 0 := by
      have hmem : D (Pi.single i x) j ∈ center R (A j) :=
        (LieModule.mem_maxTrivSubmodule R (A j) (A j) _).mpr fun y ↦ by
          have h0 : ⁅Pi.single i x, Pi.single j y⁆ = (0 : ∀ k, A k) :=
            LieAlgebra.Pi.lie_single_single_of_ne hij x y
          have hD := congrFun (congrArg D h0) j
          simp only [map_zero, D.apply_lie_eq_add, Pi.add_apply, LieAlgebra.Pi.bracket_apply,
            Pi.single_eq_of_ne (Ne.symm hij), zero_lie, zero_add, Pi.single_eq_same,
            Pi.zero_apply] at hD
          rw [← lie_skew, hD, neg_zero]
      rwa [(hA j).center_eq_bot, LieSubmodule.mem_bot] at hmem
    let Di (i : ι) : LieDerivation R (A i) (A i) :=
      { toFun := fun x ↦ D (Pi.single i x) i
        map_add' := fun x y ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun r x ↦ by rw [Pi.single_smul, map_smul]; rfl
        leibniz' := fun x y ↦ by
          have hs := (LieHom.single R A i).map_lie (x := x) (y := y)
          simp only [LieHom.single_apply] at hs
          change D (Pi.single i ⁅x, y⁆) i = ⁅x, D (Pi.single i y) i⁆ - ⁅y, D (Pi.single i x) i⁆
          rw [hs, D.apply_lie_eq_sub, Pi.sub_apply, LieAlgebra.Pi.bracket_apply,
            LieAlgebra.Pi.bracket_apply, Pi.single_eq_same, Pi.single_eq_same] }
    choose a ha using fun i ↦ (hA i).ad_surjective (Di i)
    refine ⟨a, LieDerivation.ext fun x ↦ ?_⟩
    have hx : x = ∑ i : ι, Pi.single i (x i) := by
      ext j; simp [Finset.sum_apply]
    conv_rhs => rw [hx, map_sum]
    ext j
    rw [LieDerivation.ad_apply_apply, LieAlgebra.Pi.bracket_apply, Finset.sum_apply]
    have hsum : ∑ i : ι, D (Pi.single i (x i)) j = D (Pi.single j (x j)) j := by
      refine Finset.sum_eq_single j (fun i _ hij ↦ hinv hij (x i)) (fun hj ↦ ?_)
      exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    have had := congrArg (fun d : LieDerivation R (A j) (A j) ↦ d (x j)) (ha j)
    rw [LieDerivation.ad_apply_apply] at had
    exact had

end CompleteProperties

section Theorem2AndCohomology

universe uR uA uV uL uK

/-- **Theorem 2 (`1 ⇒ 2`, explicit basis-lifting proof from Section 3.3)**: over a field `K`,
given a finite-dimensional complete Lie algebra `A` and a cocentral extension `0 → A → E.L → V → 0`
with `V` finite-dimensional, lifting a basis of `V` and correcting by inner derivations yields an
abelian Lie section centralizing `E.incl`. -/
theorem thm2_forward_finiteDimensional
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [LieAlgebra.IsComplete K A]
    {V : Type uV} [LieRing V] [LieAlgebra K V] [FiniteDimensional K V]
    (E : LieAlgebra.Extension.{uK, uA, uV, uL} K A V)
    (hE : IsCocentralExtension E) : SplitsTrivially E := by
  classical
  have : IsLieAbelian V := hE
  let b := Module.finBasis K V
  let I : LieIdeal K E.L := E.proj.ker
  have : LieAlgebra.IsComplete K I := (isComplete_congr K A E.toKer).mp inferInstance
  choose s₀ hs₀ using fun k ↦ E.proj_surjective (b k)
  choose a_ ha_ using fun k ↦
    LieAlgebra.IsComplete.ad_surjective (R := K) (L := I) (LieIdeal.ad I (s₀ k))
  let b_ (k : Fin (finrank K V)) : E.L := s₀ k - (a_ k : E.L)
  have hproj_b (k : Fin (finrank K V)) : E.proj (b_ k) = b k := by
    have hak : E.proj (a_ k : E.L) = 0 := LieHom.mem_ker.mp (a_ k).2
    simp [b_, map_sub, hak, hs₀ k]
  have hcomm_incl (k : Fin (finrank K V)) (a : A) : ⁅b_ k, E.incl a⁆ = 0 := by
    have had : ⁅(a_ k : E.L), E.incl a⁆ = ⁅s₀ k, E.incl a⁆ := by
      have h := congrArg (fun D : LieDerivation K I I ↦ (D (E.toKer a) : E.L)) (ha_ k)
      rw [LieDerivation.ad_apply_apply] at h
      simpa [E.coe_toKer] using h
    rw [show b_ k = s₀ k - (a_ k : E.L) from rfl, sub_lie, had, sub_self]
  have hcomm_b (k h : Fin (finrank K V)) : ⁅b_ k, b_ h⁆ = 0 := by
    have hker : ⁅b_ k, b_ h⁆ ∈ E.proj.ker := by
      rw [LieHom.mem_ker, LieHom.map_lie, hproj_b k, hproj_b h, trivial_lie_zero]
    have hrange : ⁅b_ k, b_ h⁆ ∈ E.incl.range := E.IsExtension.exact ▸ hker
    obtain ⟨z, hz⟩ := hrange
    have hzc : z ∈ center K A := (LieModule.mem_maxTrivSubmodule K A A _).mpr fun a ↦ by
      apply E.incl_injective
      rw [LieHom.map_lie, map_zero]
      have hz' : E.incl z = ⁅b_ k, b_ h⁆ := hz
      rw [hz', ← lie_skew]
      have hjac := leibniz_lie (b_ k) (b_ h) (E.incl a)
      rw [hcomm_incl h a, hcomm_incl k a, lie_zero, lie_zero, add_zero] at hjac
      rw [← hjac, neg_zero]
    rw [LieAlgebra.IsComplete.center_eq_bot (R := K) (L := A), LieSubmodule.mem_bot] at hzc
    rw [← hz, hzc, map_zero]
  let qLin : V →ₗ[K] E.L := b.constr K b_
  have hq_basis (k : Fin (finrank K V)) : qLin (b k) = b_ k := b.constr_basis K b_ k
  have hq_proj : E.proj.toLinearMap.comp qLin = LinearMap.id :=
    b.ext fun k ↦ by simp [hq_basis k, hproj_b k]
  have hq_incl (v : V) (a : A) : ⁅qLin v, E.incl a⁆ = 0 := by
    let φ : V →ₗ[K] E.L :=
      { toFun := fun w ↦ ⁅qLin w, E.incl a⁆
        map_add' := fun w₁ w₂ ↦ by rw [map_add, add_lie]
        map_smul' := fun r w ↦ by simp [map_smul, smul_lie] }
    change φ v = 0
    have hφ : φ = 0 := b.ext fun k ↦ by
      change ⁅qLin (b k), E.incl a⁆ = 0
      rw [hq_basis k, hcomm_incl k a]
    rw [hφ, LinearMap.zero_apply]
  have hq_comm (v₁ v₂ : V) : ⁅qLin v₁, qLin v₂⁆ = 0 := by
    let φ₁ : V →ₗ[K] E.L :=
      { toFun := fun w₁ ↦ ⁅qLin w₁, qLin v₂⁆
        map_add' := fun x y ↦ by rw [map_add, add_lie]
        map_smul' := fun r x ↦ by simp [map_smul, smul_lie] }
    change φ₁ v₁ = 0
    have hφ₁ : φ₁ = 0 := b.ext fun k ↦ by
      let φ₂ : V →ₗ[K] E.L :=
        { toFun := fun w₂ ↦ ⁅qLin (b k), qLin w₂⁆
          map_add' := fun x y ↦ by rw [map_add, lie_add]
          map_smul' := fun r x ↦ by simp [map_smul, lie_smul] }
      change φ₂ v₂ = 0
      have hφ₂ : φ₂ = 0 := b.ext fun h ↦ by
        change ⁅qLin (b k), qLin (b h)⁆ = 0
        rw [hq_basis k, hq_basis h, hcomm_b k h]
      rw [hφ₂, LinearMap.zero_apply]
    rw [hφ₁, LinearMap.zero_apply]
  exact (isCocentralExtension_splitsTrivially_iff_linear E).mpr
    ⟨qLin, hq_proj, hq_comm, hq_incl⟩

/-- **Theorem 2 (unconditional on solvability)**: for any finite-dimensional Lie algebra `A` over
a field `K`, `A` is complete if and only if every finite-dimensional cocentral extension
`0 → A → E.L → V → 0` splits trivially. -/
theorem thm2_general_iff
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] :
    LieAlgebra.IsComplete K A ↔
      ∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
        (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A V), SplitsTrivially E := by
  refine ⟨fun _ V _ _ _ _ E ↦ splitsTrivially_of_isComplete E, fun hsplit ↦ ?_⟩
  by_contra hncomp
  obtain ⟨V, _, _, _, _, E, _, hnsplit, _⟩ :=
    exists_cocentral_nonTrivial_of_not_isComplete hncomp
  exact hnsplit (hsplit V E)

/-- **Theorem 2** (`arXiv:2511.12531`, Theorem 2): for a finite-dimensional solvable Lie algebra `A`
over a field `K`, `A` is complete if and only if every finite-dimensional cocentral extension
`0 → A → E.L → V → 0` splits trivially. -/
@[nolint unusedArguments]
theorem thm2
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] [IsSolvable A] :
    LieAlgebra.IsComplete K A ↔
      ∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
        (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A V), SplitsTrivially E :=
  thm2_general_iff

/-- **Remark 3.7 (alternative formulation of Theorem 2)**: the unconditional forward implication
(`1 ⇒ 2`) and the solvable backward implication (`2 ⇒ 1`) are equivalent propositions for any
finite-dimensional Lie algebra `A` over `K`. -/
theorem rmk_3_7_alternative
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] :
    (LieAlgebra.IsComplete K A →
      ∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
        (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A V), SplitsTrivially E) ↔
      (IsSolvable A →
        (∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
          (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A V), SplitsTrivially E) →
        LieAlgebra.IsComplete K A) :=
  ⟨fun _ _ h ↦ thm2_general_iff.mpr h, fun _ hcomp V _ _ _ _ E ↦
    thm2_general_iff.mp hcomp V E⟩

/-- **Erratum note for Theorem 2, Step 2 Part 2 (`ArXiv_Version.tex:496-519`)**: whenever a
derivation `D` is inner (`D = ad a`), the 1-dimensional semidirect extension `A ⋊_{t ↦ t • D} K`
always splits trivially; hence the paper's inner-derivation construction `D(x) = ρ(x) z₀` cannot
produce a non-splitting extension once `Der(A) = ad(A)` has been established. -/
theorem splitsTrivially_semiDirectSum_ad
    {R A : Type*} [CommRing R] [LieRing A] [LieAlgebra R A] (a : A) :
    let ψ : AbelianLie R →ₗ⁅R⁆ LieDerivation R A A :=
      { toFun := fun t ↦ t.val • LieDerivation.ad R A a
        map_add' := fun _ _ ↦ add_smul _ _ _
        map_smul' := fun r t ↦ smul_assoc r t.val _
        map_lie' := fun {t₁ t₂} ↦ by
          simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
          ext x
          rw [LieDerivation.commutator_apply, LieDerivation.zero_apply]
          simp [LieDerivation.ad_apply_apply, lie_smul, smul_smul, mul_comm] }
    SplitsTrivially (semiDirectSumExtension (R := R) (A := A) (C := AbelianLie R) ψ) := by
  intro ψ
  have hψ (t : AbelianLie R) (x : A) : ψ t x = t.val • ⁅a, x⁆ := by
    change t.val • (LieDerivation.ad R A a x) = t.val • ⁅a, x⁆
    rw [LieDerivation.ad_apply_apply]
  rw [splitsTrivially_iff_exists_section_bracket_zero]
  let q : AbelianLie R →ₗ⁅R⁆ (A ⋊⁅ψ⁆ AbelianLie R) :=
    { toFun := fun t ↦ ⟨-(t.val • a), t⟩
      map_add' := fun t₁ t₂ ↦ by
        apply SemiDirectSum.ext
        · simp [add_smul]; abel
        · rfl
      map_smul' := fun r t ↦ by
        apply SemiDirectSum.ext
        · simp [smul_smul, smul_neg]
        · rfl
      map_lie' := fun {t₁ t₂} ↦ by
        apply SemiDirectSum.ext
        · rw [SemiDirectSum.lie_eq_mk]
          change -(⁅t₁, t₂⁆.val • a) =
            ⁅-(t₁.val • a), -(t₂.val • a)⁆ + ψ t₁ (-(t₂.val • a)) - ψ t₂ (-(t₁.val • a))
          rw [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul, neg_zero]
          rw [neg_lie, lie_neg, neg_neg, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
          rw [map_neg, map_smul, hψ, lie_self, smul_zero, smul_zero, neg_zero]
          rw [map_neg, map_smul, hψ, lie_self, smul_zero, smul_zero, neg_zero, zero_add, sub_zero]
        · rw [SemiDirectSum.lie_eq_mk] }
  refine ⟨q, LieHom.ext fun _ ↦ rfl, fun t x ↦ ?_⟩
  have hbr : (⁅q t, SemiDirectSum.inl ψ x⁆ : A ⋊⁅ψ⁆ AbelianLie R) = 0 := by
    apply SemiDirectSum.ext
    · rw [SemiDirectSum.lie_eq_mk, SemiDirectSum.inl_eq_mk]
      change ⁅-(t.val • a), x⁆ + ψ t x - ψ 0 (-(t.val • a)) = 0
      rw [neg_lie, smul_lie, hψ, map_zero, LieDerivation.zero_apply, sub_zero, neg_add_cancel]
    · rw [SemiDirectSum.lie_eq_mk, SemiDirectSum.inl_eq_mk]
      exact AbelianLie.lie_eq_zero t 0
  exact hbr

/-- **Corollary 3.8**: a Lie algebra `A` is complete if and only if its zeroth and first
Chevalley--Eilenberg cohomology groups with adjoint coefficients vanish (are subsingletons). -/
theorem isComplete_iff_subsingleton_cohomology
    {R A : Type*} [CommRing R] [LieRing A] [LieAlgebra R A] :
    LieAlgebra.IsComplete R A ↔
      Subsingleton (LieModule.maxTrivSubmodule R A A) ∧
        Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology R A A) := by
  rw [isComplete_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
      have hx0 : x ∈ (⊥ : LieIdeal R A) := h ▸ hx
      have hy0 : y ∈ (⊥ : LieIdeal R A) := h ▸ hy
      rw [LieSubmodule.mem_bot] at hx0 hy0
      exact hx0.trans hy0.symm
    · intro h
      rw [eq_bot_iff]
      intro x hx
      rw [LieSubmodule.mem_bot]
      exact congrArg Subtype.val (h.elim ⟨x, hx⟩ 0)
  · let e := LieDerivation.outerEquivFirstCohomology R A
    constructor
    · intro had
      have : Subsingleton (LieDerivation.OuterDerivation R A) := by
        refine ⟨fun q₁ q₂ ↦ ?_⟩
        obtain ⟨D₁, rfl⟩ := LieDerivation.outerMk_surjective R A q₁
        obtain ⟨D₂, rfl⟩ := LieDerivation.outerMk_surjective R A q₂
        obtain ⟨x₁, rfl⟩ := had D₁
        obtain ⟨x₂, rfl⟩ := had D₂
        simp
      exact e.symm.injective.subsingleton
    · intro hsub D
      have : Subsingleton (LieDerivation.OuterDerivation R A) := e.injective.subsingleton
      have h0 : LieDerivation.outerMk R A D = 0 := Subsingleton.elim _ _
      exact LieDerivation.outerMk_eq_zero_iff.mp h0

end Theorem2AndCohomology

section Algorithm1

/-- Linear map sending `x : A` to its structure-constant bracket matrix `j, k ↦ b.repr ⁅x, b j⁆ k`
with respect to a basis `b : Basis (Fin n) K A`. -/
noncomputable def bracketMatrixMap {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) : A →ₗ[K] (Fin n → Fin n → K) where
  toFun x j k := b.repr ⁅x, b j⁆ k
  map_add' x y := by ext j k; simp [add_lie]
  map_smul' r x := by ext j k; simp [smul_lie]

theorem bracketMatrixMap_def {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) :
    bracketMatrixMap b =
      { toFun := fun x j k ↦ b.repr ⁅x, b j⁆ k
        map_add' := fun x y ↦ by ext j k; simp [add_lie]
        map_smul' := fun r x ↦ by ext j k; simp [smul_lie] } := by rfl

@[simp]
theorem bracketMatrixMap_apply {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) (x : A) (j k : Fin n) :
    bracketMatrixMap b x j k = b.repr ⁅x, b j⁆ k := by rfl

/-- **Sharp repair of Equation (3.7)**: `Z(A) = 0` if and only if `bracketMatrixMap b` has
trivial kernel (equivalently, full rank `n`). -/
theorem center_eq_bot_iff_ker_bracketMatrixMap_eq_bot
    {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) :
    LieAlgebra.center K A = ⊥ ↔ LinearMap.ker (bracketMatrixMap b) = ⊥ := by
  have hker : ∀ x : A, x ∈ LieAlgebra.center K A ↔ x ∈ LinearMap.ker (bracketMatrixMap b) := by
    intro x
    rw [LieModule.mem_maxTrivSubmodule, LinearMap.mem_ker]
    constructor
    · intro hx
      ext j k
      rw [bracketMatrixMap_apply]
      have h0 : ⁅x, b j⁆ = 0 := by rw [← lie_skew, hx (b j), neg_zero]
      simp [h0]
    · intro hx y
      let φ : A →ₗ[K] A :=
        { toFun := fun w ↦ ⁅w, x⁆
          map_add' := fun w₁ w₂ ↦ add_lie w₁ w₂ x
          map_smul' := fun r w ↦ smul_lie r w x }
      change φ y = 0
      have hφ : φ = 0 := b.ext fun j ↦ by
        change ⁅b j, x⁆ = 0
        rw [← lie_skew]
        have hjk : ∀ k, b.repr ⁅x, b j⁆ k = 0 := fun k ↦
          congrFun (congrFun hx j) k
        have hrepr : b.repr ⁅x, b j⁆ = 0 := Finsupp.ext hjk
        rw [b.repr.map_eq_zero_iff.mp hrepr, neg_zero]
      rw [hφ, LinearMap.zero_apply]
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [← hker x] at hx
    rwa [h, LieSubmodule.mem_bot] at hx
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    rw [hker x, h, Submodule.mem_bot] at hx
    exact hx

/-- Rank form of `center_eq_bot_iff_ker_bracketMatrixMap_eq_bot`: `Z(A) = 0` iff the image of
`bracketMatrixMap b` has dimension `n`. -/
theorem center_eq_bot_iff_finrank_range_bracketMatrixMap
    {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) :
    LieAlgebra.center K A = ⊥ ↔
      Module.finrank K (LinearMap.range (bracketMatrixMap b)) = n := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have hdim : Module.finrank K A = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have hrn := LinearMap.finrank_range_add_finrank_ker (bracketMatrixMap b)
  rw [hdim] at hrn
  rw [center_eq_bot_iff_ker_bracketMatrixMap_eq_bot b, ← Submodule.finrank_eq_zero]
  omega

/-- **Algorithm 1 (repaired)**: an `n`-dimensional Lie algebra `A` with basis `b` is complete if
and only if `ker (bracketMatrixMap b) = ⊥` and `dim Der(A) = n`. -/
theorem isComplete_iff_bracketMatrix_and_finrank_der
    {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A) :
    LieAlgebra.IsComplete K A ↔
      LinearMap.ker (bracketMatrixMap b) = ⊥ ∧
        Module.finrank K (LieDerivation K A A) = n := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have : FiniteDimensional K (LieDerivation K A A) := inferInstance
  have hdim : Module.finrank K A = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  rw [isComplete_iff, center_eq_bot_iff_ker_bracketMatrixMap_eq_bot b]
  refine and_congr_right fun hker ↦ ?_
  have hcent : LieAlgebra.center K A = ⊥ :=
    (center_eq_bot_iff_ker_bracketMatrixMap_eq_bot b).mpr hker
  have hinj : Function.Injective (LieDerivation.ad K A).toLinearMap :=
    LieDerivation.injective_ad_of_center_eq_bot hcent
  constructor
  · intro hsurj
    have hbij : Function.Bijective (LieDerivation.ad K A).toLinearMap := ⟨hinj, hsurj⟩
    rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, hdim]
  · intro hder
    have hfin_eq : Module.finrank K A = Module.finrank K (LieDerivation K A A) :=
      hdim.trans hder.symm
    exact ((LieDerivation.ad K A).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfin_eq).mp hinj

/-- **Sufficient half of Equation (3.7)**: when the collapsed structure-constant matrix
`i, j ↦ ∑ k, c_{ij}^k` has nonzero determinant, the center `Z(A)` is trivial. -/
theorem center_eq_bot_of_det_sum_structureConstants_ne_zero
    {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    {n : ℕ} (b : Basis (Fin n) K A)
    (hdet : Matrix.det (fun i j : Fin n ↦ ∑ k : Fin n, b.repr ⁅b i, b j⁆ k) ≠ 0) :
    LieAlgebra.center K A = ⊥ := by
  rw [center_eq_bot_iff_ker_bracketMatrixMap_eq_bot b, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let M : Matrix (Fin n) (Fin n) K := fun i j ↦ ∑ k : Fin n, b.repr ⁅b i, b j⁆ k
  let α : Fin n → K := fun i ↦ b.repr x i
  have hmul : Matrix.mulVec M.transpose α = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, α]
    have hsum : (∑ i : Fin n, (∑ k : Fin n, b.repr ⁅b i, b j⁆ k) * b.repr x i) =
        ∑ k : Fin n, b.repr ⁅x, b j⁆ k := by
      have hx_exp : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
      have hbr : b.repr ⁅x, b j⁆ = ∑ i : Fin n, b.repr x i • b.repr ⁅b i, b j⁆ := by
        conv_lhs => rw [hx_exp, sum_lie, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_lie, map_smul]
      have hbr_k (k : Fin n) :
          b.repr ⁅x, b j⁆ k = ∑ i : Fin n, b.repr x i * b.repr ⁅b i, b j⁆ k := by
        rw [hbr]
        change Finsupp.applyAddHom k (∑ i : Fin n, b.repr x i • b.repr ⁅b i, b j⁆) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finsupp.applyAddHom, smul_eq_mul]
      simp_rw [hbr_k, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hkj : ∀ k, b.repr ⁅x, b j⁆ k = 0 := fun k ↦
      congrFun (congrFun hx j) k
    change (∑ i : Fin n, M i j * α i) = 0
    simp only [M, α, hsum, hkj, Finset.sum_const_zero]
  change M.det ≠ 0 at hdet
  have hdetT : M.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hzero : α = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  rw [← b.repr.map_eq_zero_iff]
  exact Finsupp.ext fun i ↦ congrFun hzero i

/-- **Erratum witness for Equation (3.7) necessity**: on `sl₂(K)` (a 3-dimensional complete Lie
algebra), the collapsed structure-constant matrix `(∑_k c_{ij}^k)` is skew-symmetric of order 3
and hence always has determinant `0`, even though `Z(sl₂(K)) = ⊥`. -/
theorem det_sum_structureConstants_slFinTwo_eq_zero {K : Type*} [Field K] :
    ∃ b : Basis (Fin 3) K (SpecialLinear.sl (Fin 2) K),
      Matrix.det (fun i j : Fin 3 ↦ ∑ k : Fin 3, b.repr ⁅b i, b j⁆ k) = 0 := by
  let b := TauCeti.slFinTwoBasis K
  refine ⟨b, ?_⟩
  have h01_lie : ⁅b 0, b 1⁆ = b 2 := TauCeti.lie_slFinTwoBasis_zero_one K
  have h20_lie : ⁅b 2, b 0⁆ = (2 : K) • b 0 := TauCeti.lie_slFinTwoBasis_two_zero K
  have h21_lie : ⁅b 2, b 1⁆ = -((2 : K) • b 1) := TauCeti.lie_slFinTwoBasis_two_one K
  have hsum (a : Fin 3) : ∑ k : Fin 3, b.repr (b a) k = 1 := by
    simp [Basis.repr_self]
  have h01 : ∑ k : Fin 3, b.repr ⁅b 0, b 1⁆ k = 1 := by rw [h01_lie, hsum]
  have h10 : ∑ k : Fin 3, b.repr ⁅b 1, b 0⁆ k = -1 := by
    rw [← lie_skew, h01_lie, map_neg]
    simp only [Finsupp.coe_neg, Pi.neg_apply, Finset.sum_neg_distrib, hsum]
  have h20 : ∑ k : Fin 3, b.repr ⁅b 2, b 0⁆ k = 2 := by
    rw [h20_lie, map_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  have h02 : ∑ k : Fin 3, b.repr ⁅b 0, b 2⁆ k = -2 := by
    rw [← lie_skew, h20_lie, map_neg, map_smul]
    simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, mul_one]
  have h21 : ∑ k : Fin 3, b.repr ⁅b 2, b 1⁆ k = -2 := by
    rw [h21_lie, map_neg, map_smul]
    simp only [Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, mul_one]
  have h12 : ∑ k : Fin 3, b.repr ⁅b 1, b 2⁆ k = 2 := by
    rw [← lie_skew, h21_lie, neg_neg, map_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  let M : Matrix (Fin 3) (Fin 3) K := !![(0 : K), 1, -2; -1, 0, 2; 2, -2, 0]
  have hM : (fun i j : Fin 3 ↦ ∑ k : Fin 3, b.repr ⁅b i, b j⁆ k) = M := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M]
    · exact h01
    · exact h02
    · exact h10
    · simp [M]
    · exact h12
    · exact h20
    · exact h21
    · simp [M]
  rw [hM, Matrix.det_fin_three]
  simp [M]

end Algorithm1

section ExampleS4_12

/-- The 4-dimensional solvable complete Lie algebra `S₄,₁₂` over `K` (Example 3.9,
`ArXiv_Version.tex:586-613`), with nonzero brackets `[e₁, e₃] = e₁`, `[e₁, e₄] = -e₂`,
`[e₂, e₃] = e₂`, and `[e₂, e₄] = e₁`. -/
@[ext]
structure S4_12 (K : Type*) where
  /-- Coefficient of `e₁`. -/
  x₁ : K
  /-- Coefficient of `e₂`. -/
  x₂ : K
  /-- Coefficient of `e₃`. -/
  x₃ : K
  /-- Coefficient of `e₄`. -/
  x₄ : K

variable {K : Type*}

instance [Zero K] : Zero (S4_12 K) := ⟨⟨0, 0, 0, 0⟩⟩
instance [Add K] : Add (S4_12 K) := ⟨fun a b ↦ ⟨a.x₁ + b.x₁, a.x₂ + b.x₂, a.x₃ + b.x₃, a.x₄ + b.x₄⟩⟩
instance [Neg K] : Neg (S4_12 K) := ⟨fun a ↦ ⟨-a.x₁, -a.x₂, -a.x₃, -a.x₄⟩⟩
instance [Sub K] : Sub (S4_12 K) := ⟨fun a b ↦ ⟨a.x₁ - b.x₁, a.x₂ - b.x₂, a.x₃ - b.x₃, a.x₄ - b.x₄⟩⟩
instance [SMul ℕ K] : SMul ℕ (S4_12 K) := ⟨fun n a ↦ ⟨n • a.x₁, n • a.x₂, n • a.x₃, n • a.x₄⟩⟩
instance [SMul ℤ K] : SMul ℤ (S4_12 K) := ⟨fun z a ↦ ⟨z • a.x₁, z • a.x₂, z • a.x₃, z • a.x₄⟩⟩
instance [SMul K K] : SMul K (S4_12 K) := ⟨fun r a ↦ ⟨r • a.x₁, r • a.x₂, r • a.x₃, r • a.x₄⟩⟩

@[simp] theorem s4_12_x₁_zero [Zero K] : (0 : S4_12 K).x₁ = 0 := by rfl
@[simp] theorem s4_12_x₂_zero [Zero K] : (0 : S4_12 K).x₂ = 0 := by rfl
@[simp] theorem s4_12_x₃_zero [Zero K] : (0 : S4_12 K).x₃ = 0 := by rfl
@[simp] theorem s4_12_x₄_zero [Zero K] : (0 : S4_12 K).x₄ = 0 := by rfl

@[simp] theorem s4_12_x₁_add [Add K] (a b : S4_12 K) : (a + b).x₁ = a.x₁ + b.x₁ := by rfl
@[simp] theorem s4_12_x₂_add [Add K] (a b : S4_12 K) : (a + b).x₂ = a.x₂ + b.x₂ := by rfl
@[simp] theorem s4_12_x₃_add [Add K] (a b : S4_12 K) : (a + b).x₃ = a.x₃ + b.x₃ := by rfl
@[simp] theorem s4_12_x₄_add [Add K] (a b : S4_12 K) : (a + b).x₄ = a.x₄ + b.x₄ := by rfl

@[simp] theorem s4_12_x₁_neg [Neg K] (a : S4_12 K) : (-a).x₁ = -a.x₁ := by rfl
@[simp] theorem s4_12_x₂_neg [Neg K] (a : S4_12 K) : (-a).x₂ = -a.x₂ := by rfl
@[simp] theorem s4_12_x₃_neg [Neg K] (a : S4_12 K) : (-a).x₃ = -a.x₃ := by rfl
@[simp] theorem s4_12_x₄_neg [Neg K] (a : S4_12 K) : (-a).x₄ = -a.x₄ := by rfl

@[simp] theorem s4_12_x₁_sub [Sub K] (a b : S4_12 K) : (a - b).x₁ = a.x₁ - b.x₁ := by rfl
@[simp] theorem s4_12_x₂_sub [Sub K] (a b : S4_12 K) : (a - b).x₂ = a.x₂ - b.x₂ := by rfl
@[simp] theorem s4_12_x₃_sub [Sub K] (a b : S4_12 K) : (a - b).x₃ = a.x₃ - b.x₃ := by rfl
@[simp] theorem s4_12_x₄_sub [Sub K] (a b : S4_12 K) : (a - b).x₄ = a.x₄ - b.x₄ := by rfl

@[simp] theorem s4_12_x₁_smul [SMul K K] (r : K) (a : S4_12 K) : (r • a).x₁ = r • a.x₁ := by rfl
@[simp] theorem s4_12_x₂_smul [SMul K K] (r : K) (a : S4_12 K) : (r • a).x₂ = r • a.x₂ := by rfl
@[simp] theorem s4_12_x₃_smul [SMul K K] (r : K) (a : S4_12 K) : (r • a).x₃ = r • a.x₃ := by rfl
@[simp] theorem s4_12_x₄_smul [SMul K K] (r : K) (a : S4_12 K) : (r • a).x₄ = r • a.x₄ := by rfl

instance [AddCommGroup K] : AddCommGroup (S4_12 K) where
  add_assoc _ _ _ := S4_12.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := S4_12.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := S4_12.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul n a := n • a
  nsmul_zero a := S4_12.ext (AddMonoid.nsmul_zero a.x₁) (AddMonoid.nsmul_zero a.x₂)
    (AddMonoid.nsmul_zero a.x₃) (AddMonoid.nsmul_zero a.x₄)
  nsmul_succ n a := S4_12.ext (AddMonoid.nsmul_succ n a.x₁) (AddMonoid.nsmul_succ n a.x₂)
    (AddMonoid.nsmul_succ n a.x₃) (AddMonoid.nsmul_succ n a.x₄)
  zsmul z a := z • a
  zsmul_zero' a := S4_12.ext (SubNegMonoid.zsmul_zero' a.x₁) (SubNegMonoid.zsmul_zero' a.x₂)
    (SubNegMonoid.zsmul_zero' a.x₃) (SubNegMonoid.zsmul_zero' a.x₄)
  zsmul_succ' n a := S4_12.ext (SubNegMonoid.zsmul_succ' n a.x₁) (SubNegMonoid.zsmul_succ' n a.x₂)
    (SubNegMonoid.zsmul_succ' n a.x₃) (SubNegMonoid.zsmul_succ' n a.x₄)
  zsmul_neg' n a := S4_12.ext (SubNegMonoid.zsmul_neg' n a.x₁) (SubNegMonoid.zsmul_neg' n a.x₂)
    (SubNegMonoid.zsmul_neg' n a.x₃) (SubNegMonoid.zsmul_neg' n a.x₄)
  neg_add_cancel _ := S4_12.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := S4_12.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := S4_12.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance [CommRing K] : Module K (S4_12 K) where
  one_smul _ := S4_12.ext (one_smul K _) (one_smul K _) (one_smul K _) (one_smul K _)
  mul_smul _ _ _ := S4_12.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := S4_12.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := S4_12.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := S4_12.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := S4_12.ext (zero_smul K _) (zero_smul K _) (zero_smul K _) (zero_smul K _)

instance [CommRing K] : Bracket (S4_12 K) (S4_12 K) where
  bracket a b :=
    ⟨a.x₁ * b.x₃ - a.x₃ * b.x₁ + a.x₂ * b.x₄ - a.x₄ * b.x₂,
     a.x₂ * b.x₃ - a.x₃ * b.x₂ - (a.x₁ * b.x₄ - a.x₄ * b.x₁),
     0, 0⟩

@[simp]
theorem s4_12_x₁_lie [CommRing K] (a b : S4_12 K) :
    ⁅a, b⁆.x₁ = a.x₁ * b.x₃ - a.x₃ * b.x₁ + a.x₂ * b.x₄ - a.x₄ * b.x₂ := by rfl

@[simp]
theorem s4_12_x₂_lie [CommRing K] (a b : S4_12 K) :
    ⁅a, b⁆.x₂ = a.x₂ * b.x₃ - a.x₃ * b.x₂ - (a.x₁ * b.x₄ - a.x₄ * b.x₁) := by rfl

@[simp]
theorem s4_12_x₃_lie [CommRing K] (a b : S4_12 K) : ⁅a, b⁆.x₃ = 0 := by rfl

@[simp]
theorem s4_12_x₄_lie [CommRing K] (a b : S4_12 K) : ⁅a, b⁆.x₄ = 0 := by rfl

instance [CommRing K] : LieRing (S4_12 K) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp <;> ring
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance [CommRing K] : LieAlgebra K (S4_12 K) where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Coordinate linear equivalence `S4_12 K ≃ₗ[K] (Fin 4 → K)`. -/
def s4_12LinearEquiv (K : Type*) [CommRing K] : S4_12 K ≃ₗ[K] (Fin 4 → K) where
  toFun a := ![a.x₁, a.x₂, a.x₃, a.x₄]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance [CommRing K] : Module.Finite K (S4_12 K) :=
  Module.Finite.equiv (s4_12LinearEquiv K).symm

/-- Standard 4-element basis `(e₁, e₂, e₃, e₄)` of `S4_12 K`. -/
noncomputable def s4_12Basis (K : Type*) [CommRing K] : Basis (Fin 4) K (S4_12 K) :=
  (Pi.basisFun K (Fin 4)).map (s4_12LinearEquiv K).symm

/-- Dimension of `S4_12 K` is `4`. -/
theorem finrank_s4_12 {K : Type*} [Field K] : Module.finrank K (S4_12 K) = 4 := by
  rw [LinearEquiv.finrank_eq (s4_12LinearEquiv K), Module.finrank_fin_fun]

/-- `S4_12 K` has trivial center over any commutative ring `K`. -/
theorem center_s4_12_eq_bot {K : Type*} [CommRing K] : LieAlgebra.center K (S4_12 K) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  have hz3 := (LieModule.mem_maxTrivSubmodule K (S4_12 K) (S4_12 K) _).mp hz ⟨0, 0, 1, 0⟩
  have hz1 := (LieModule.mem_maxTrivSubmodule K (S4_12 K) (S4_12 K) _).mp hz ⟨1, 0, 0, 0⟩
  have hx₁ : z.x₁ = 0 := by simpa using congrArg S4_12.x₁ hz3
  have hx₂ : z.x₂ = 0 := by simpa using congrArg S4_12.x₂ hz3
  have hx₃ : z.x₃ = 0 := by simpa [hx₂] using congrArg S4_12.x₁ hz1
  have hx₄ : z.x₄ = 0 := by simpa [hx₁] using congrArg S4_12.x₂ hz1
  exact S4_12.ext hx₁ hx₂ hx₃ hx₄

/-- **Example 3.9**: over any field `K` with `2 ≠ 0`, `S4_12 K` is complete. -/
theorem isComplete_s4_12 {K : Type*} [Field K] [NeZero (2 : K)] :
    LieAlgebra.IsComplete K (S4_12 K) where
  center_eq_bot := center_s4_12_eq_bot
  ad_surjective D := by
    let e₁ : S4_12 K := ⟨1, 0, 0, 0⟩
    let e₂ : S4_12 K := ⟨0, 1, 0, 0⟩
    let e₃ : S4_12 K := ⟨0, 0, 1, 0⟩
    let e₄ : S4_12 K := ⟨0, 0, 0, 1⟩
    have h13 := D.apply_lie_eq_add e₁ e₃
    have h12 := D.apply_lie_eq_add e₁ e₂
    have h14 := D.apply_lie_eq_add e₁ e₄
    have h24 := D.apply_lie_eq_add e₂ e₄
    have h34 := D.apply_lie_eq_add e₃ e₄
    have he13 : ⁅e₁, e₃⁆ = e₁ := by ext <;> simp [e₁, e₃]
    have he12 : ⁅e₁, e₂⁆ = 0 := by ext <;> simp [e₁, e₂]
    have he14 : ⁅e₁, e₄⁆ = -e₂ := by ext <;> simp [e₁, e₂, e₄]
    have he24 : ⁅e₂, e₄⁆ = e₁ := by ext <;> simp [e₁, e₂, e₄]
    have he34 : ⁅e₃, e₄⁆ = 0 := by ext <;> simp [e₃, e₄]
    rw [he13] at h13
    rw [he12, map_zero] at h12
    rw [he14, map_neg] at h14
    rw [he24] at h24
    rw [he34, map_zero] at h34
    have h1x₃ : (D e₁).x₃ = 0 := by
      have h := congrArg S4_12.x₃ h13
      simpa using h
    have h1x₄ : (D e₁).x₄ = 0 := by
      have h := congrArg S4_12.x₄ h13
      simpa using h
    have h3x₃ : (D e₃).x₃ = 0 := by
      have h := congrArg S4_12.x₁ h13
      rw [s4_12_x₁_add, s4_12_x₁_lie, s4_12_x₁_lie] at h
      change (D e₁).x₁ = (1 * (D e₃).x₃ - 0 * (D e₃).x₁ + 0 * (D e₃).x₄ - 0 * (D e₃).x₂) +
        ((D e₁).x₁ * 1 - (D e₁).x₃ * 0 + (D e₁).x₂ * 0 - (D e₁).x₄ * 0) at h
      linear_combination -h
    have h3x₄ : (D e₃).x₄ = 0 := by
      have h := congrArg S4_12.x₂ h13
      rw [s4_12_x₂_add, s4_12_x₂_lie, s4_12_x₂_lie] at h
      change (D e₁).x₂ = (0 * (D e₃).x₃ - 0 * (D e₃).x₂ - (1 * (D e₃).x₄ - 0 * (D e₃).x₁)) +
        ((D e₁).x₂ * 1 - (D e₁).x₃ * 0 - ((D e₁).x₁ * 0 - (D e₁).x₄ * 0)) at h
      linear_combination h
    have h2x₃ : (D e₂).x₃ = 0 := by
      have h := congrArg S4_12.x₁ h12
      rw [s4_12_x₁_zero, s4_12_x₁_add, s4_12_x₁_lie, s4_12_x₁_lie] at h
      change 0 = (1 * (D e₂).x₃ - 0 * (D e₂).x₁ + 0 * (D e₂).x₄ - 0 * (D e₂).x₂) +
        ((D e₁).x₁ * 0 - (D e₁).x₃ * 0 + (D e₁).x₂ * 0 - (D e₁).x₄ * 1) at h
      linear_combination -h + h1x₄
    have h2x₄ : (D e₂).x₄ = 0 := by
      have h := congrArg S4_12.x₂ h12
      rw [s4_12_x₂_zero, s4_12_x₂_add, s4_12_x₂_lie, s4_12_x₂_lie] at h
      change 0 = (0 * (D e₂).x₃ - 0 * (D e₂).x₂ - (1 * (D e₂).x₄ - 0 * (D e₂).x₁)) +
        ((D e₁).x₂ * 0 - (D e₁).x₃ * 1 - ((D e₁).x₁ * 0 - (D e₁).x₄ * 0)) at h
      linear_combination h - h1x₃
    have h4x₁ : (D e₄).x₁ = (D e₃).x₂ := by
      have h := congrArg S4_12.x₁ h34
      rw [s4_12_x₁_zero, s4_12_x₁_add, s4_12_x₁_lie, s4_12_x₁_lie] at h
      change 0 = (0 * (D e₄).x₃ - 1 * (D e₄).x₁ + 0 * (D e₄).x₄ - 0 * (D e₄).x₂) +
        ((D e₃).x₁ * 0 - (D e₃).x₃ * 0 + (D e₃).x₂ * 1 - (D e₃).x₄ * 0) at h
      linear_combination h
    have h4x₂ : (D e₄).x₂ = -(D e₃).x₁ := by
      have h := congrArg S4_12.x₂ h34
      rw [s4_12_x₂_zero, s4_12_x₂_add, s4_12_x₂_lie, s4_12_x₂_lie] at h
      change 0 = (0 * (D e₄).x₃ - 1 * (D e₄).x₂ - (0 * (D e₄).x₄ - 0 * (D e₄).x₁)) +
        ((D e₃).x₂ * 0 - (D e₃).x₃ * 0 - ((D e₃).x₁ * 1 - (D e₃).x₄ * 0)) at h
      linear_combination h
    have h14_1 : -(D e₂).x₁ = (D e₁).x₂ + (D e₄).x₃ := by
      have h := congrArg S4_12.x₁ h14
      rw [s4_12_x₁_neg, s4_12_x₁_add, s4_12_x₁_lie, s4_12_x₁_lie] at h
      change -(D e₂).x₁ = (1 * (D e₄).x₃ - 0 * (D e₄).x₁ + 0 * (D e₄).x₄ - 0 * (D e₄).x₂) +
        ((D e₁).x₁ * 0 - (D e₁).x₃ * 0 + (D e₁).x₂ * 1 - (D e₁).x₄ * 0) at h
      linear_combination h
    have h14_2 : -(D e₂).x₂ = -(D e₁).x₁ - (D e₄).x₄ := by
      have h := congrArg S4_12.x₂ h14
      rw [s4_12_x₂_neg, s4_12_x₂_add, s4_12_x₂_lie, s4_12_x₂_lie] at h
      change -(D e₂).x₂ = (0 * (D e₄).x₃ - 0 * (D e₄).x₂ - (1 * (D e₄).x₄ - 0 * (D e₄).x₁)) +
        ((D e₁).x₂ * 0 - (D e₁).x₃ * 0 - ((D e₁).x₁ * 1 - (D e₁).x₄ * 0)) at h
      linear_combination h
    have h24_1 : (D e₁).x₁ = (D e₂).x₂ + (D e₄).x₄ := by
      have h := congrArg S4_12.x₁ h24
      rw [s4_12_x₁_add, s4_12_x₁_lie, s4_12_x₁_lie] at h
      change (D e₁).x₁ = (0 * (D e₄).x₃ - 0 * (D e₄).x₁ + 1 * (D e₄).x₄ - 0 * (D e₄).x₂) +
        ((D e₂).x₁ * 0 - (D e₂).x₃ * 0 + (D e₂).x₂ * 1 - (D e₂).x₄ * 0) at h
      linear_combination h
    have h24_2 : (D e₁).x₂ = -(D e₂).x₁ + (D e₄).x₃ := by
      have h := congrArg S4_12.x₂ h24
      rw [s4_12_x₂_add, s4_12_x₂_lie, s4_12_x₂_lie] at h
      change (D e₁).x₂ = (1 * (D e₄).x₃ - 0 * (D e₄).x₂ - (0 * (D e₄).x₄ - 0 * (D e₄).x₁)) +
        ((D e₂).x₂ * 0 - (D e₂).x₃ * 0 - ((D e₂).x₁ * 1 - (D e₂).x₄ * 0)) at h
      linear_combination h
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    have h4x₃ : (D e₄).x₃ = 0 :=
      (mul_eq_zero.mp (by linear_combination -(h14_1 + h24_2))).resolve_left h2ne
    have h4x₄ : (D e₄).x₄ = 0 :=
      (mul_eq_zero.mp (by linear_combination h14_2 - h24_1)).resolve_left h2ne
    have h2x₁ : (D e₂).x₁ = -(D e₁).x₂ := by linear_combination -h14_1 - h4x₃
    have h2x₂ : (D e₂).x₂ = (D e₁).x₁ := by linear_combination -h14_2 + h4x₄
    let a : S4_12 K := ⟨(D e₃).x₁, (D e₃).x₂, -(D e₁).x₁, (D e₁).x₂⟩
    refine ⟨a, LieDerivation.ext fun v ↦ ?_⟩
    have hv : v = v.x₁ • e₁ + v.x₂ • e₂ + v.x₃ • e₃ + v.x₄ • e₄ := by
      ext <;> simp [e₁, e₂, e₃, e₄]
    conv_rhs => rw [hv, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    ext
    · simp [a, h2x₁, h4x₁]; ring
    · simp [a, h2x₂, h4x₂]; ring
    · simp [a, h1x₃, h2x₃, h3x₃, h4x₃]
    · simp [a, h1x₄, h2x₄, h3x₄, h4x₄]

/-- **Example 3.9**: over any field `K` with `2 ≠ 0`, `dim Der(S4_12 K) = 4`. -/
theorem finrank_der_s4_12 {K : Type*} [Field K] [NeZero (2 : K)] :
    Module.finrank K (LieDerivation K (S4_12 K) (S4_12 K)) = 4 := by
  have : LieAlgebra.IsComplete K (S4_12 K) := isComplete_s4_12
  rw [← (adEquivOfIsComplete K (S4_12 K)).toLinearEquiv.finrank_eq, finrank_s4_12]

end ExampleS4_12

section Table1Examples

/-- **Table 1**: the 2-dimensional nonabelian Lie algebra `TauCeti.LieAlgebra.AffineLine R` is
complete over any commutative ring `R`. -/
theorem isComplete_affineLine {R : Type*} [CommRing R] :
    LieAlgebra.IsComplete R (TauCeti.LieAlgebra.AffineLine R) :=
  inferInstance

/-- **Table 1**: over any field `K` of characteristic zero, `sl₂(K)` is complete. -/
theorem isComplete_slFinTwo {K : Type*} [Field K] [CharZero K] :
    LieAlgebra.IsComplete K (SpecialLinear.sl (Fin 2) K) := by
  have : HasTrivialRadical K (SpecialLinear.sl (Fin 2) K) :=
    TauCeti.instHasTrivialRadicalSl K (Fin 2)
  have : IsKilling K (SpecialLinear.sl (Fin 2) K) :=
    HasTrivialRadical.instIsKilling K (SpecialLinear.sl (Fin 2) K)
  have : IsSemisimple K (SpecialLinear.sl (Fin 2) K) :=
    IsKilling.instSemisimple K (SpecialLinear.sl (Fin 2) K)
  exact isComplete_of_isSemisimple

/-- **Table 1**: over any field `K` of characteristic zero (in particular `ℝ`), `so₃(K)` is
complete. -/
theorem isComplete_so3 {K : Type*} [Field K] [CharZero K] :
    LieAlgebra.IsComplete K (Orthogonal.so (Fin 3) K) := by
  have : HasTrivialRadical K (Orthogonal.so (Fin 3) K) := TauCeti.hasTrivialRadical_so K (by simp)
  have : IsKilling K (Orthogonal.so (Fin 3) K) :=
    HasTrivialRadical.instIsKilling K (Orthogonal.so (Fin 3) K)
  have : IsSemisimple K (Orthogonal.so (Fin 3) K) :=
    IsKilling.instSemisimple K (Orthogonal.so (Fin 3) K)
  exact isComplete_of_isSemisimple

/-- **Table 1**: `aff ⊕ aff` (`AffineLine R × AffineLine R`) is complete over any commutative
ring `R`. -/
theorem isComplete_affineLine_prod {R : Type*} [CommRing R] :
    @LieAlgebra.IsComplete R
      (TauCeti.LieAlgebra.AffineLine R × TauCeti.LieAlgebra.AffineLine R)
      _ LieAlgebra.Prod.instLieRing LieAlgebra.Prod.instLieAlgebra := by
  have : LieAlgebra.IsComplete R (TauCeti.LieAlgebra.AffineLine R) := isComplete_affineLine
  exact @isComplete_prod R _ _ _ _ _ _ _ this this

/-- **Erratum witness for Table 1 (`ArXiv_Version.tex:632-633`)**: adding a nontrivial abelian
factor `C` (such as `K` or `ℝ`) to any Lie algebra `L` gives a product `L × C` with nontrivial
center, so `L × C` is never complete. In particular, `sl₂(K) ⊕ K` and `so₃(ℝ) ⊕ ℝ` are not
complete. -/
theorem not_isComplete_prod_of_isLieAbelian
    {R L C : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing C] [LieAlgebra R C] [IsLieAbelian C] [Nontrivial C] :
    ¬ LieAlgebra.IsComplete R (L × C) := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : C)
  have hmem : ((0 : L), c) ∈ center R (L × C) :=
    (LieModule.mem_maxTrivSubmodule R (L × C) (L × C) _).mpr fun p ↦
      Prod.ext (lie_zero p.1) (trivial_lie_zero C C p.2 c)
  rw [h.center_eq_bot, LieSubmodule.mem_bot] at hmem
  exact hc (congrArg Prod.snd hmem)

end Table1Examples

end Papers.arxiv_2511_12531
