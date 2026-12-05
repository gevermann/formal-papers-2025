module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.HeightOneClassification
public import Papers.arxiv_2506_18262.InducedHeightGeTwo
public import Papers.arxiv_2506_18262.LocallyFiniteCharacterization
public import Papers.arxiv_2506_18262.QuasiWhittakerCriterion

import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Full Classification and Characterization of Simple Smooth `W_n^+`-Modules

This module completes the synthesis results across Sections 5, 6, and 7.2 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

1. **Section 7.2, Proposition 7.4 (L1122–1126)**: for any nonzero Lie character `φ` of `𝔤_{≥ 1}`
   in `W_2^+` with `φ(q_0) = φ(q_1) = 0` and `det A_φ ≠ 0`, `Ind_{𝔤_{≥ 0}}^{W_2^+} M(φ)` is a
   simple smooth `W_2^+`-module of height `2`
   (`isIrreducible_and_wittHeight_induced_quasiWhittakerModule`), instantiated on the Remark 7.3
   character (`isIrreducible_and_wittHeight_induced_quasiWhittakerExampleChar`).
2. **Unique simple quotient of `F(P_0, M)` for arbitrary simple `gl_n`-modules**: for every simple
   `gl_n(K)`-module `M` (finite- or infinite-dimensional),
   `maximalSubmoduleWittTensorCoPoly K (Fin n) M` is the unique maximal `W_n^+`-submodule of
   `F(P_0, M)` and its quotient is simple and smooth
   (`isCoatom_maximalSubmoduleWittTensorCoPoly_of_isIrreducible`).
3. **Section 5, Theorem 5.6 (`\label{result}`, L824–826)**: complete classification of all simple
   smooth `W_n^+`-modules (`simple_smooth_wittModule_classification`).
4. **Section 6, Theorem 6.4 (`\label{thmmain}`, L1004–1022)**: three-way `List.TFAE` equivalence
   characterizing simple smooth `W_n^+`-modules via locally finite `t_i^{k_i + 1} ∂_i` operators
   and via induced / Shen–Larsson tensor quotients (`simple_wittModule_characterization_tfae`).

## Main declarations

* `Papers.arxiv_2506_18262.isIrreducible_and_wittHeight_induced_quasiWhittakerModule`
* `Papers.arxiv_2506_18262.isIrreducible_and_wittHeight_induced_quasiWhittakerExampleChar`
* `Papers.arxiv_2506_18262.isCoatom_maximalSubmoduleWittTensorCoPoly_of_isIrreducible`
* `Papers.arxiv_2506_18262.simple_smooth_wittModule_classification`
* `Papers.arxiv_2506_18262.simple_wittModule_characterization_tfae`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial
open scoped exteriorPower

/-! ## 1. Section 7.2, Proposition 7.4: Induced Quasi-Whittaker `W_2^+`-Modules -/

section Proposition74

/-- An induced module `LieModule.Induced K (wittGe K σ 0) E` is `Nontrivial` whenever `E` is
`Nontrivial`. -/
theorem nontrivial_induced_wittGeZero {K σ E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]
    [Nontrivial E] : Nontrivial (LieModule.Induced K (wittGe K σ 0) E) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine ⟨⟨LieModule.Induced.of K (wittGe K σ 0) E e, 0, fun h ↦ he ?_⟩⟩
  exact LieModule.Induced.of_injective_of_isCompl (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (h.trans (map_zero _).symm)

/-- **Section 7.2, Proposition 7.4 (L1122–1126)**:
Let `φ` be a nonzero Lie character of `𝔤_{≥ 1}` in `W_2^+` with `φ(q_0) = φ(q_1) = 0` and
`det A_φ ≠ 0`. Then `Ind_{𝔤_{≥ 0}}^{W_2^+} M(φ)` is a simple smooth `W_2^+`-module with height `2`.
-/
theorem isIrreducible_and_wittHeight_induced_quasiWhittakerModule
    (K : Type*) [Field K] [CharZero K]
    (φ : LieAlgebra.LieCharacter K
      (LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)))
    (hφ : φ ≠ 0) (hq0 : φ (witt2Q0 (K := K)) = 0) (hq1 : φ (witt2Q1 (K := K)) = 0)
    (hdet : (quasiWhittakerMatrix K φ).det ≠ 0) :
    let _ : Nontrivial (LieModule.Induced K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ)) :=
      nontrivial_induced_wittGeZero
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (LieModule.Induced K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ)) ∧
      IsSmoothWittModule K (Fin 2)
        (LieModule.Induced K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ)) ∧
      wittHeight K (Fin 2)
        (LieModule.Induced K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ)) = 2 := by
  let _ : Nontrivial (LieModule.Induced K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ)) :=
    nontrivial_induced_wittGeZero
  have _ : LieModule.IsIrreducible K (wittGe K (Fin 2) 0) (QuasiWhittakerModule K φ) :=
    (isIrreducible_quasiWhittakerModule_iff_det_ne_zero K φ hq0 hq1).mpr hdet
  have hhtM : wittGeZeroHeight K (Fin 2) (QuasiWhittakerModule K φ) = 2 :=
    wittGeZeroHeight_quasiWhittakerModule K φ hφ
  obtain ⟨hIrr, hSm, _, hHt⟩ := isIrreducible_induced_of_two_le_wittGeZeroHeight
    (K := K) (σ := Fin 2) (E := QuasiWhittakerModule K φ) (by omega)
  exact ⟨hIrr, hSm, (hHt inferInstance).trans hhtM⟩

/-- Concrete non-vacuity witness for Proposition 7.4: the induced `W_2^+`-module attached to
`quasiWhittakerExampleChar K` (Remark 7.3, `det A_φ = -4`) is simple, smooth, and of height `2`. -/
theorem isIrreducible_and_wittHeight_induced_quasiWhittakerExampleChar
    (K : Type*) [Field K] [CharZero K] :
    let _ : Nontrivial (LieModule.Induced K (wittGe K (Fin 2) 0)
        (QuasiWhittakerModule K (quasiWhittakerExampleChar K))) :=
      nontrivial_induced_wittGeZero
    LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (LieModule.Induced K (wittGe K (Fin 2) 0)
          (QuasiWhittakerModule K (quasiWhittakerExampleChar K))) ∧
      IsSmoothWittModule K (Fin 2)
        (LieModule.Induced K (wittGe K (Fin 2) 0)
          (QuasiWhittakerModule K (quasiWhittakerExampleChar K))) ∧
      wittHeight K (Fin 2)
        (LieModule.Induced K (wittGe K (Fin 2) 0)
          (QuasiWhittakerModule K (quasiWhittakerExampleChar K))) = 2 :=
  isIrreducible_and_wittHeight_induced_quasiWhittakerModule K (quasiWhittakerExampleChar K)
    (quasiWhittakerExampleChar_ne_zero K) (quasiWhittakerExampleChar_witt2Q0 K)
    (quasiWhittakerExampleChar_witt2Q1 K)
    (by rw [det_quasiWhittakerMatrix_exampleChar K]; norm_num)

end Proposition74

/-! ## 2. Unique simple quotient of `F(P_0, M)` for arbitrary simple `gl_n`-modules -/

section UniqueSimpleQuotient

attribute [local instance 100] LieRing.ofAssociativeRing

/-- When `M` is a simple `gl_n(K)`-module not isomorphic to `V(δ_r, r)` for any `1 ≤ r ≤ n`,
`maximalSubmoduleWittTensorCoPoly K (Fin n) M = ⊥`. -/
theorem maximalSubmoduleWittTensorCoPoly_eq_bot_of_not_equiv_fundamental
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]
    (hnot : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) :
    maximalSubmoduleWittTensorCoPoly K (Fin n) M = ⊥ := by
  have _ := isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hnot
  rw [maximalSubmoduleWittTensorCoPoly_def, sSup_eq_bot]
  intro W hW
  exact (IsSimpleOrder.eq_bot_or_eq_top W).resolve_right hW

/-- Canonical equivalence `F ⧸ (⊥ : LieSubmodule R L F) ≃ₗ⁅R,L⁆ F`. -/
def lieQuotBotEquiv {R L F : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup F] [Module R F] [LieRingModule L F] [LieModule R L F] :
    (F ⧸ (⊥ : LieSubmodule R L F)) ≃ₗ⁅R,L⁆ F :=
  let idHom : F →ₗ⁅R,L⁆ F := LieModuleHom.id
  have hker : idHom.ker = ⊥ := by
    ext x; simp [idHom]
  (lieQuotEquivOfEq hker.symm).trans
    (lieModuleEquivQuotKerOfSurjective idHom Function.surjective_id)

/-- For **every** simple `gl_n(K)`-module `M` (finite- or infinite-dimensional) over an
algebraically closed field `K` of characteristic zero,
`maximalSubmoduleWittTensorCoPoly K (Fin n) M` is the unique maximal `W_n^+`-submodule of
`F(P_0, M)` and its quotient is a simple smooth `W_n^+`-module. -/
theorem isCoatom_maximalSubmoduleWittTensorCoPoly_of_isIrreducible
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M] :
    IsCoatom (maximalSubmoduleWittTensorCoPoly K (Fin n) M) ∧
      (∀ W : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M),
        W ≠ ⊤ → W ≤ maximalSubmoduleWittTensorCoPoly K (Fin n) M) ∧
      LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M ⧸
          maximalSubmoduleWittTensorCoPoly K (Fin n) M) := by
  by_cases hfund : ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ n),
      Nonempty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))
  · obtain ⟨r, _, _, ⟨eM⟩⟩ := hfund
    have h1_act : ∀ v : M, ⁅(1 : Matrix (Fin n) (Fin n) K), v⁆ =
        (∑ i : Fin n, exteriorPower.fundamentalWeight (K := K) r n i) • v := by
      intro v
      apply eM.injective
      have hmap := eM.toLieModuleHom.map_lie (1 : Matrix (Fin n) (Fin n) K) v
      change eM ⁅(1 : Matrix (Fin n) (Fin n) K), v⁆ = ⁅(1 : Matrix (Fin n) (Fin n) K), eM v⁆ at hmap
      rw [hmap, TauCeti.one_lie_glIrreducible_eq_smul
        (exteriorPower.isGlDominantIntegral_fundamentalWeight r n), map_smul]
    obtain ⟨hcoatom, hmax⟩ := isCoatom_maximalSubmoduleWittTensorCoPoly (K := K) (σ := Fin n) h1_act
    exact ⟨hcoatom, hmax, isIrreducible_quotient_maximalSubmoduleWittTensorCoPoly h1_act⟩
  · push Not at hfund
    have _ := isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental hfund
    have hbot := maximalSubmoduleWittTensorCoPoly_eq_bot_of_not_equiv_fundamental hfund
    have _ : Nontrivial (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
      LieModule.nontrivial_of_isIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) _
    have hcoatom : IsCoatom (maximalSubmoduleWittTensorCoPoly K (Fin n) M) := by
      rw [hbot]
      refine ⟨bot_ne_top, fun W hW ↦ ?_⟩
      exact (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW.ne'
    have hmax : ∀ W, W ≠ ⊤ → W ≤ maximalSubmoduleWittTensorCoPoly K (Fin n) M := by
      rw [hbot]
      intro W hW
      exact le_of_eq ((IsSimpleOrder.eq_bot_or_eq_top W).resolve_right hW)
    exact ⟨hcoatom, hmax, TauCeti.isIrreducible_quotient_iff_isCoatom.mpr hcoatom⟩

end UniqueSimpleQuotient

/-! ## 3. Theorem 5.6 and Theorem 6.4 -/

section GlobalClassification

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every irreducible trivial Lie module over a field `K` has `finrank` equal to `1`. -/
private lemma finrank_eq_one_of_isIrreducible_isTrivial {K L V : Type*} [Field K] [LieRing L]
    [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule.IsIrreducible K L V] [LieModule.IsTrivial L V] :
    Module.finrank K V = 1 := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K L V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : LieSubmodule K L V :=
    { carrier := Submodule.span K ({v} : Set V)
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c {_} hx ↦ Submodule.smul_mem _ c hx
      lie_mem := fun {x w} _ ↦ by rw [trivial_lie_zero L V x w]; exact Submodule.zero_mem _ }
  have hSne : S ≠ ⊥ := fun hbot ↦ hv <| by
    have hmem : v ∈ S := Submodule.subset_span rfl
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  have hStop : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hSne
  have hspan_top : Submodule.span K ({v} : Set V) = ⊤ := by
    rw [eq_top_iff]; intro x _; change x ∈ S; rw [hStop]; trivial
  exact (finrank_eq_one_iff_of_ne_zero v hv).mpr hspan_top

/-- Any two `1`-dimensional trivial Lie modules over `K` are equivalent as `L`-modules. -/
private def lieModuleEquivOfIsTrivialFinrankOne {K L V W : Type*} [Field K] [LieRing L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule.IsTrivial L V]
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule.IsTrivial L W]
    (hV : Module.finrank K V = 1) (hW : Module.finrank K W = 1) :
    V ≃ₗ⁅K,L⁆ W :=
  have _ : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  let eLin : V ≃ₗ[K] W := LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)
  { toLinearMap := eLin.toLinearMap
    invFun := eLin.symm
    left_inv := eLin.left_inv
    right_inv := eLin.right_inv
    map_lie' := fun {x v} ↦ by
      change eLin ⁅x, v⁆ = ⁅x, eLin v⁆
      rw [trivial_lie_zero L V x v, trivial_lie_zero L W x (eLin v), map_zero] }

/-- Universe-lifting wrapper `ULift.{w} E` endowed with its canonical `LieModule` instances. -/
private structure ULiftLieModule.{w, u} (E : Type u) : Type (max u w) where
  /-- Underlying `ULift`-boxed element. -/
  box : ULift.{w} E

private instance instAddCommGroupULiftLieModule.{w, u} {E : Type u} [AddCommGroup E] :
    AddCommGroup (ULiftLieModule.{w, u} E) where
  zero := ⟨⟨0⟩⟩
  add a b := ⟨⟨a.box.down + b.box.down⟩⟩
  neg a := ⟨⟨-a.box.down⟩⟩
  sub a b := ⟨⟨a.box.down - b.box.down⟩⟩
  nsmul n a := ⟨⟨n • a.box.down⟩⟩
  zsmul z a := ⟨⟨z • a.box.down⟩⟩
  add_assoc _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (add_assoc _ _ _)
  zero_add _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (zero_add _)
  add_zero _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (add_zero _)
  neg_add_cancel _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (neg_add_cancel _)
  add_comm _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (zero_nsmul _)
  nsmul_succ n a := congrArg (ULiftLieModule.mk ∘ ULift.up) (succ_nsmul a.box.down n)
  zsmul_zero' _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (zero_zsmul _)
  zsmul_succ' n a :=
    congrArg (ULiftLieModule.mk ∘ ULift.up) (SubNegMonoid.zsmul_succ' n a.box.down)
  zsmul_neg' n a :=
    congrArg (ULiftLieModule.mk ∘ ULift.up) (SubNegMonoid.zsmul_neg' n a.box.down)

private instance instModuleULiftLieModule.{w, u, r} {R : Type r} {E : Type u} [Semiring R]
    [AddCommGroup E] [Module R E] :
    Module R (ULiftLieModule.{w, u} E) where
  smul r a := ⟨⟨r • a.box.down⟩⟩
  one_smul _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (one_smul R _)
  mul_smul _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (mul_smul _ _ _)
  smul_zero _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (smul_zero _)
  smul_add _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (smul_add _ _ _)
  add_smul _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (add_smul _ _ _)
  zero_smul _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (zero_smul R _)

private instance instLieRingModuleULiftLieModule.{w, u, l} {L : Type l} {E : Type u} [LieRing L]
    [AddCommGroup E] [LieRingModule L E] :
    LieRingModule L (ULiftLieModule.{w, u} E) where
  bracket x a := ⟨⟨⁅x, a.box.down⁆⟩⟩
  add_lie _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (add_lie _ _ _)
  lie_add _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (lie_add _ _ _)
  leibniz_lie _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (leibniz_lie _ _ _)

private instance instLieModuleULiftLieModule.{w, u, r, l} {R : Type r} {L : Type l} {E : Type u}
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup E] [Module R E] [LieRingModule L E] [LieModule R L E] :
    LieModule R L (ULiftLieModule.{w, u} E) where
  smul_lie _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (smul_lie _ _ _)
  lie_smul _ _ _ := congrArg (ULiftLieModule.mk ∘ ULift.up) (lie_smul _ _ _)

private instance instNontrivialULiftLieModule.{w, u} {E : Type u} [Nontrivial E] :
    Nontrivial (ULiftLieModule.{w, u} E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨⟨⟨⟨a⟩⟩, ⟨⟨b⟩⟩, fun h ↦
    hab (congrArg (fun z : ULiftLieModule.{w, u} E ↦ z.box.down) h)⟩⟩

private def uliftLieModuleEquiv.{w, u} {R L : Type*} [CommRing R] [LieRing L]
    (E : Type u) [AddCommGroup E] [Module R E] [LieRingModule L E] :
    ULiftLieModule.{w, u} E ≃ₗ⁅R,L⁆ E where
  toFun a := a.box.down
  invFun e := ⟨⟨e⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def inducedCongr {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : LieSubalgebra R L} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module R E₁] [LieRingModule B E₁]
    [AddCommGroup E₂] [Module R E₂] [LieRingModule B E₂]
    (e : E₁ ≃ₗ⁅R,B⁆ E₂) :
    LieModule.Induced R B E₁ ≃ₗ⁅R,L⁆ LieModule.Induced R B E₂ :=
  let f : LieModule.Induced R B E₁ →ₗ⁅R,L⁆ LieModule.Induced R B E₂ :=
    LieModule.Induced.lift ((LieModule.Induced.of R B E₂).comp e.toLieModuleHom)
  let g : LieModule.Induced R B E₂ →ₗ⁅R,L⁆ LieModule.Induced R B E₁ :=
    LieModule.Induced.lift ((LieModule.Induced.of R B E₁).comp e.symm.toLieModuleHom)
  have hgf : g.comp f = LieModuleHom.id :=
    LieModule.Induced.hom_ext fun x ↦ by
      change g (f (LieModule.Induced.of R B E₁ x)) = LieModule.Induced.of R B E₁ x
      simp [f, g]
  have hfg : f.comp g = LieModuleHom.id :=
    LieModule.Induced.hom_ext fun y ↦ by
      change f (g (LieModule.Induced.of R B E₂ y)) = LieModule.Induced.of R B E₂ y
      simp [f, g]
  { toLinearMap := f.toLinearMap
    invFun := g
    left_inv := fun x ↦ congrArg (fun h : _ →ₗ⁅R,L⁆ _ ↦ h x) hgf
    right_inv := fun y ↦ congrArg (fun h : _ →ₗ⁅R,L⁆ _ ↦ h y) hfg
    map_lie' := @f.map_lie }

/-- **Section 5, Theorem 5.6 (`\label{result}`, L824–826)**:
Over an algebraically closed field `K` of characteristic zero (`n ≥ 1`), every simple smooth
`W_n^+`-module `V` is isomorphic either to one of the simple modules listed in Lemma 5.2 (items
(1)/(2), (3), or (4)), or to an induced module `Ind_{𝔤_{≥ 0}}^{W_n^+} E` for a simple smooth
`𝔤_{≥ 0}`-module `E` (`E = V^{(ℓ_V)}`) of height `ℓ ≥ 2` annihilated by `𝔤_{≥ ℓ}` with
`𝔤_{ℓ - 1} · E ≠ 0`. -/
theorem simple_smooth_wittModule_classification
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] :
    let _ : Nontrivial V :=
      LieModule.nontrivial_of_isIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
    (∃ (M : LieSubmodule K (Matrix (Fin n) (Fin n) K)
          (TauCeti.GlTraceTwist (Fin n) (1 : K)
            (WittZeroGlModule K (Fin n) (wittAnnSubmodule K (Fin n) V 1)))),
        LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ n →
          IsEmpty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
            TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) ∧
        Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) ∨
    (∃ r : ℕ, 1 ≤ r ∧ ∃ hrn : r ≤ n - 1,
      Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
        (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) ⧸
          wittTildeLnSubmodule K n r (by omega)))) ∨
    Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)) ⧸
        wittLnSubmodule K n n le_rfl)) ∨
    (let E := wittAnnSubmodule K (Fin n) V (wittHeight K (Fin n) V)
     ∃ ℓ : ℕ, 2 ≤ ℓ ∧
       LieModule.IsIrreducible K (wittGe K (Fin n) 0) E ∧
       (∀ x ∈ wittGeIdeal K (Fin n) ℓ, ∀ e : E, ⁅x, e⁆ = 0) ∧
       (∃ x : wittGe K (Fin n) 0,
         (x : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ∈
           wittPiece K (Fin n) ((ℓ : ℤ) - 1) ∧ ∃ e : E, ⁅x, e⁆ ≠ 0) ∧
       Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
         LieModule.Induced K (wittGe K (Fin n) 0) E)) := by
  let _ : Nontrivial V :=
    LieModule.nontrivial_of_isIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
  by_cases htriv :
      LieModule.IsTrivial (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
  · right; right; left
    have _ := isTrivial_quotient_wittLnSubmodule_top (K := K) hn
    exact ⟨lieModuleEquivOfIsTrivialFinrankOne
      (L := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (finrank_eq_one_of_isIrreducible_isTrivial
        (L := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
      (finrank_quotient_wittLnSubmodule_top hn)⟩
  · have h1 : 1 ≤ wittHeight K (Fin n) V :=
      one_le_wittHeight_of_isIrreducible_not_isTrivial htriv
    by_cases hht1 : wittHeight K (Fin n) V = 1
    · rcases exists_equiv_of_isIrreducible_wittHeight_eq_one hht1 with hcase1 | hcase2
      · exact Or.inl hcase1
      · exact Or.inr (Or.inl hcase2)
    · right; right; right
      have hl2 : 2 ≤ wittHeight K (Fin n) V := by omega
      let ℓ := wittHeight K (Fin n) V
      let E := wittAnnSubmodule K (Fin n) V ℓ
      obtain ⟨hEirr, ⟨eInd⟩⟩ := isIrreducible_wittAnnSubmodule_and_induced_equiv (V := V) hl2
      have hhtE : wittGeZeroHeight K (Fin n) E = ℓ :=
        wittGeZeroHeight_wittAnnSubmodule_wittHeight K (Fin n) V
      have hhomE : IsHomogeneousSmoothModule K (Fin n) E :=
        isHomogeneousSmoothModule_wittAnnSubmodule_wittHeight K (Fin n) V
      have hann_ℓ : ∀ x ∈ wittGeIdeal K (Fin n) ℓ, ∀ e : E, ⁅x, e⁆ = 0 := fun x hx e ↦ by
        have hmem : e ∈ wittGeZeroAnnSubmodule K (Fin n) E ℓ := by
          rw [← hhtE, (isHomogeneousSmoothModule_iff K (Fin n) E).mp hhomE]; trivial
        exact (mem_wittGeZeroAnnSubmodule_iff K (Fin n) E).mp hmem x hx
      have hpiece_ne : ∃ x : wittGe K (Fin n) 0,
          (x : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ∈
            wittPiece K (Fin n) ((ℓ : ℤ) - 1) ∧ ∃ e : E, ⁅x, e⁆ ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
        have he₀_mem : e₀ ∈ wittGeZeroAnnSubmodule K (Fin n) E (ℓ - 1) := by
          rw [mem_wittGeZeroAnnSubmodule_iff]
          intro x hx
          have hx' : (x : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ∈
              ⨆ (k : ℤ) (_ : ((ℓ - 1 : ℕ) : ℤ) ≤ k), wittPiece K (Fin n) k := by
            rw [← wittGe_eq_iSup_wittPiece K (Fin n) ((ℓ - 1 : ℕ) : ℤ)]
            exact (mem_wittGeIdeal_iff K (Fin n)).mp hx
          have hact : ∃ hD : x.1 ∈ wittGe K (Fin n) 0,
              ⁅(⟨x.1, hD⟩ : wittGe K (Fin n) 0), e₀⁆ = 0 := by
            refine Submodule.iSup_induction
              (p := fun k : ℤ ↦ ⨆ (_ : ((ℓ - 1 : ℕ) : ℤ) ≤ k), wittPiece K (Fin n) k)
              (motive := fun D ↦ ∃ hD : D ∈ wittGe K (Fin n) 0,
                ⁅(⟨D, hD⟩ : wittGe K (Fin n) 0), e₀⁆ = 0) hx'
              (fun k y hy ↦ ?_) ⟨(wittGe K (Fin n) 0).zero_mem, zero_lie e₀⟩ ?_
            · refine Submodule.iSup_induction
                (p := fun (_ : ((ℓ - 1 : ℕ) : ℤ) ≤ k) ↦ wittPiece K (Fin n) k)
                (motive := fun D ↦ ∃ hD : D ∈ wittGe K (Fin n) 0,
                  ⁅(⟨D, hD⟩ : wittGe K (Fin n) 0), e₀⁆ = 0) hy
                (fun hk y hy' ↦ ?_) ⟨(wittGe K (Fin n) 0).zero_mem, zero_lie e₀⟩ ?_
              · have hy0 : y ∈ wittGe K (Fin n) 0 :=
                  wittPiece_le_wittGe K (Fin n) (by omega) hy'
                refine ⟨hy0, ?_⟩
                by_cases hkeq : k = (ℓ : ℤ) - 1
                · rw [hkeq] at hy'
                  exact hall ⟨y, hy0⟩ hy' e₀
                · have hge : (ℓ : ℤ) ≤ k := by omega
                  exact hann_ℓ ⟨y, hy0⟩
                    ((mem_wittGeIdeal_iff K (Fin n)).mpr (wittPiece_le_wittGe K (Fin n) hge hy'))
                    e₀
              · rintro y z ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
                exact ⟨(wittGe K (Fin n) 0).add_mem hy0 hz0,
                  (add_lie (⟨y, hy0⟩ : wittGe K (Fin n) 0) ⟨z, hz0⟩ e₀).trans
                    (by rw [hy1, hz1, add_zero])⟩
            · rintro y z ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
              exact ⟨(wittGe K (Fin n) 0).add_mem hy0 hz0,
                (add_lie (⟨y, hy0⟩ : wittGe K (Fin n) 0) ⟨z, hz0⟩ e₀).trans
                  (by rw [hy1, hz1, add_zero])⟩
          obtain ⟨_, hval⟩ := hact
          exact hval
        rw [wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight K (Fin n) E (by omega),
          LieSubmodule.mem_bot] at he₀_mem
        exact he₀ he₀_mem
      exact ⟨ℓ, hl2, hEirr, hann_ℓ, hpiece_ne, ⟨eInd.symm⟩⟩

private lemma map_maximalSubmoduleWittTensorCoPoly_congrRight
    {K : Type*} [Field K] {n : ℕ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₁] [LieModule K (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₂]
    (eM : M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂) :
    (maximalSubmoduleWittTensorCoPoly K (Fin n) M₁).map
      (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eM).toLieModuleHom =
      maximalSubmoduleWittTensorCoPoly K (Fin n) M₂ := by
  rw [maximalSubmoduleWittTensorCoPoly_def, maximalSubmoduleWittTensorCoPoly_def]
  let f := WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eM
  apply le_antisymm
  · rw [LieSubmodule.map_le_iff_le_comap, sSup_le_iff]
    intro W hW
    rw [← LieSubmodule.map_le_iff_le_comap]
    refine le_sSup (s := { U | U ≠ ⊤ }) ?_
    intro htop; apply hW
    rw [eq_top_iff]; intro x _
    have hmem : f x ∈ W.map f.toLieModuleHom := by rw [htop]; trivial
    obtain ⟨y, hyW, hyx⟩ := hmem
    exact f.injective hyx ▸ hyW
  · rw [sSup_le_iff]
    intro W hW
    have hcomap_ne : W.comap f.toLieModuleHom ≠ ⊤ := fun htop ↦ hW <| by
      rw [eq_top_iff]; intro y _
      have hmem : f.symm y ∈ W.comap f.toLieModuleHom := by rw [htop]; trivial
      simpa using hmem
    have hle : W.comap f.toLieModuleHom ≤
        sSup { U : LieSubmodule K _ (WittTensorModule K (Fin n)
          (WeylAlgebra.CoPolyModule K (Fin n)) M₁) | U ≠ ⊤ } :=
      le_sSup hcomap_ne
    intro y hyW
    exact ⟨f.symm y, hle (by simpa using hyW), f.apply_symm_apply y⟩

/-- **Section 6, Theorem 6.4 (`\label{thmmain}`, L1004–1022)**:
Let `V` be a simple `W_n^+`-module (`n ≥ 1`) over an algebraically closed field `K` of
characteristic zero. The following three statements are equivalent (`List.TFAE`):
1. There exist positive integers `k_1, …, k_n` such that each `t_i^{k_i + 1} ∂_i` acts locally
   finitely on `V`.
2. `V` is a smooth `W_n^+`-module (`IsSmoothWittModule K (Fin n) V`).
3. `V` is either isomorphic to `Ind_{𝔤_{≥ 0}}^{W_n^+} E` for some simple smooth `𝔤_{≥ 0}`-module
   `E` with height `ℓ_E ≥ 2`, or isomorphic to the unique simple quotient
   `F(P_0, M) ⧸ maximalSubmoduleWittTensorCoPoly K (Fin n) M` of `F(P_0, M)` for some simple
   `gl_n(K)`-module `M`. -/
theorem simple_wittModule_characterization_tfae.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (V : Type v) [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V] :
    [ ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
        ∀ i, IsLocallyFiniteElem K
          (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
          (derivationMonomial K (Finsupp.single i (k i + 1)) i),
      IsSmoothWittModule K (Fin n) V,
      (∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module K E)
          (_ : LieRingModule (wittGe K (Fin n) 0) E) (_ : LieModule K (wittGe K (Fin n) 0) E)
          (_ : IsSmoothWittGeZeroModule K (Fin n) E) (_ : Nontrivial E),
        LieModule.IsIrreducible K (wittGe K (Fin n) 0) E ∧
          2 ≤ wittGeZeroHeight K (Fin n) E ∧
          Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
            LieModule.Induced K (wittGe K (Fin n) 0) E)) ∨
      (∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M)
          (_ : LieRingModule (Matrix (Fin n) (Fin n) K) M)
          (_ : LieModule K (Matrix (Fin n) (Fin n) K) M),
        LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M ∧
          Nonempty (V ≃ₗ⁅K,Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
            (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M ⧸
              maximalSubmoduleWittTensorCoPoly K (Fin n) M))) ].TFAE := by
  tfae_have 1 ↔ 2 := (isSmoothWittModule_iff_exists_locallyFinite (K := K) (V := V)).symm
  tfae_have 2 → 3 := fun hsmooth ↦ by
    let _ := hsmooth
    let _ : Nontrivial V :=
      LieModule.nontrivial_of_isIrreducible K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
    rcases simple_smooth_wittModule_classification (K := K) hn V with
      ⟨M₀, hM₀irr, hnot, ⟨eV⟩⟩ | ⟨r, hr1, hrn, ⟨eV⟩⟩ | heV |
      ⟨ℓ, hl2, hEirr, _, ⟨x, hx_piece, e, hxe⟩, ⟨eV⟩⟩
    · right
      let M' := ULiftLieModule.{u, v} M₀
      let eM : M' ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₀ := uliftLieModuleEquiv M₀
      have hM'irr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M' :=
        isIrreducible_of_lieModuleEquiv eM.symm
      have hnot' : ∀ r : ℕ, 1 ≤ r → r ≤ n →
          IsEmpty (M' ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
            TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) :=
        fun r h1r hrn' ↦ ⟨fun e ↦ (hnot r h1r hrn').false (eM.symm.trans e)⟩
      have hbot : maximalSubmoduleWittTensorCoPoly K (Fin n) M' = ⊥ :=
        maximalSubmoduleWittTensorCoPoly_eq_bot_of_not_equiv_fundamental hnot'
      let eQuot : (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M' ⧸
          maximalSubmoduleWittTensorCoPoly K (Fin n) M') ≃ₗ⁅K,_⁆
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M₀ :=
        ((lieQuotEquivOfEq hbot).trans lieQuotBotEquiv).trans
          (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eM)
      exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, hM'irr,
        ⟨eV.trans eQuot.symm⟩⟩
    · right
      let M₀ := TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)
      have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M₀ :=
        TauCeti.isIrreducible_glIrreducible
          (exteriorPower.isGlDominantIntegral_fundamentalWeight r n)
      let M' := ULiftLieModule.{v, u} M₀
      let eM : M₀ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M' := (uliftLieModuleEquiv M₀).symm
      have hM'irr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M' :=
        isIrreducible_of_lieModuleEquiv eM
      have htilde_eq : wittTildeLnSubmodule K n r (by omega) =
          maximalSubmoduleWittTensorCoPoly K (Fin n) M₀ :=
        (wittTildeLnSubmodule_eq_maximalSubmodule hr1 hrn).1
      let eQuot := (lieQuotEquivOfEq htilde_eq).trans
        ((lieQuotEquivMap
          (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eM)
          (maximalSubmoduleWittTensorCoPoly K (Fin n) M₀)).trans
          (lieQuotEquivOfEq (map_maximalSubmoduleWittTensorCoPoly_congrRight eM)))
      exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, hM'irr,
        ⟨eV.trans eQuot⟩⟩
    · right
      obtain ⟨eV⟩ := heV
      let M₀ := TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) n n)
      have _ : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M₀ :=
        TauCeti.isIrreducible_glIrreducible
          (exteriorPower.isGlDominantIntegral_fundamentalWeight n n)
      let M' := ULiftLieModule.{v, u} M₀
      let eM : M₀ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M' := (uliftLieModuleEquiv M₀).symm
      have hM'irr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M' :=
        isIrreducible_of_lieModuleEquiv eM
      have hLn_eq : wittLnSubmodule K n n le_rfl =
          maximalSubmoduleWittTensorCoPoly K (Fin n) M₀ :=
        wittLnSubmodule_top_eq_maximalSubmodule hn
      let eQuot := (lieQuotEquivOfEq hLn_eq).trans
        ((lieQuotEquivMap
          (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n)) eM)
          (maximalSubmoduleWittTensorCoPoly K (Fin n) M₀)).trans
          (lieQuotEquivOfEq (map_maximalSubmoduleWittTensorCoPoly_congrRight eM)))
      exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, hM'irr,
        ⟨eV.trans eQuot⟩⟩
    · left
      let E₀ := wittAnnSubmodule K (Fin n) V (wittHeight K (Fin n) V)
      have _ := hEirr
      let E' := ULiftLieModule.{u, v} E₀
      let eE : E' ≃ₗ⁅K,wittGe K (Fin n) 0⁆ E₀ := uliftLieModuleEquiv E₀
      have hE'smooth : IsSmoothWittGeZeroModule K (Fin n) E' :=
        (isSmoothWittGeZeroModule_congr eE).mpr inferInstance
      have hE'irr : LieModule.IsIrreducible K (wittGe K (Fin n) 0) E' :=
        isIrreducible_of_lieModuleEquiv eE.symm
      have hhtE0 : 2 ≤ wittGeZeroHeight K (Fin n) E₀ := by
        by_contra hlt
        have hhom := isHomogeneousSmoothModule_of_isIrreducible K (Fin n) E₀
        have hx1 : x ∈ wittGeIdeal K (Fin n) (wittGeZeroHeight K (Fin n) E₀) :=
          (mem_wittGeIdeal_iff K (Fin n)).mpr
            (wittPiece_le_wittGe K (Fin n) (by omega) hx_piece)
        have he_mem : e ∈ wittGeZeroAnnSubmodule K (Fin n) E₀
            (wittGeZeroHeight K (Fin n) E₀) := by
          rw [(isHomogeneousSmoothModule_iff K (Fin n) E₀).mp hhom]; trivial
        exact hxe ((mem_wittGeZeroAnnSubmodule_iff K (Fin n) E₀).mp he_mem x hx1)
      have hhtE' : 2 ≤ wittGeZeroHeight K (Fin n) E' := by
        rwa [wittGeZeroHeight_congr K (Fin n) E' eE]
      exact ⟨E', inferInstance, inferInstance, inferInstance, inferInstance, hE'smooth,
        inferInstance, hE'irr, hhtE', ⟨eV.trans (inducedCongr eE.symm)⟩⟩
  tfae_have 3 → 2 := by
    rintro (⟨E, _, _, _, _, _, _, _, _, ⟨eV⟩⟩ | ⟨M, _, _, _, _, _, ⟨eV⟩⟩)
    · exact (isSmoothWittModule_congr eV).mpr inferInstance
    · exact (isSmoothWittModule_congr eV).mpr inferInstance
  tfae_finish

end GlobalClassification

end Papers.arxiv_2506_18262
