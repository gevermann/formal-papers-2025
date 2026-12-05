module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixia Zhang, Panyue Zhou, "Triangulated
   categories arising from n-fold matrix factorizations", arXiv:2511.21379,
   https://arxiv.org/abs/2511.21379, DOI: https://doi.org/10.1142/s0219498828500818. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21379.Basic
public import TauCeti.CategoryTheory.Exact.Functor

import TauCeti.CategoryTheory.Exact.Biproduct

/-!
# Kernels, Cokernels, Abelianness, and Componentwise Exact Structure on `Fact_n(A, T, ω)`

This module establishes the componentwise limit, colimit, abelian, and exact-category structures on
the category $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ of $n$-fold
$(\mathcal{A}, T)$-factorizations of a natural transformation $\omega : \mathrm{Id}_{\mathcal{A}}
\to T$, where $T : \mathcal{A} \to \mathcal{A}$ is an additive autoequivalence of a preadditive
category $\mathcal{A}$.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.kernelObj`, `kernelIota`, `kernelForkIsLimit`,
  `hasKernel_of_components`, `isLimitKernelForkOfEval`, `instHasKernels`: componentwise kernels in
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.cokernelObj`, `cokernelPi`,
  `cokernelCoforkIsColimit`, `hasCokernel_of_components`, `isColimitCokernelCoforkOfEval`,
  `instHasCokernels`: dual componentwise cokernels in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.isKernelCokernelPair_of_eval`: detection of
  kernel--cokernel pairs componentwise along `eval T ω n j`.
- `Papers.«arxiv-2511.21379».NFoldFactorization.instAbelian`: abelianness of
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ when $\mathcal{A}$ is abelian.
- `Papers.«arxiv-2511.21379».NFoldFactorization.pullbackObj`, `pullbackFst`, `pullbackSnd`,
  `isPullback_of_components`, `hasPullback_of_components`, and their pushout duals `pushoutObj`,
  `pushoutInl`, `pushoutInr`, `isPushout_of_components`, `hasPushout_of_components`: componentwise
  pullbacks and pushouts in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact`,
  `componentwiseExact_conflation_iff`, `componentwiseExact_isInflation_iff`,
  `componentwiseExact_isDeflation_iff`, `isConflationExact_eval`: the componentwise exact structure
  $\tilde{\mathcal{E}}$ on $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ induced by an exact
  structure $\mathcal{E}$ on $\mathcal{A}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.isDeflation_biprod_desc_of_left`,
  `isDeflation_biproduct_desc_of_mem`, `isInflation_biprod_lift_of_left`,
  `isInflation_biproduct_lift_of_mem`: exact-category biproduct helpers for morphisms out of or
  into finite biproducts when one summand is a deflation or inflation.
- `Papers.«arxiv-2511.21379».NFoldFactorization.isDeflation_and_isInflation_id_iff_id_zero`,
  `exactStructureOfIsDeflationIdZero`, `exactStructureOfIsDeflationIdZero_conflation_iff`:
  equivalence of the identity deflation and inflation axioms with $\mathrm{id}_{0}$ being a
  deflation under base-change and cobase-change stability, and the induced exact-structure
  constructor.

## Source correspondence

Formalizes Section 4 (Remark 4.2, Lemmas 4.3--4.4, and the abelianness remark) of Yixia Zhang and
Panyue Zhou, *Triangulated categories arising from $n$-fold matrix factorizations*
(`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 1506--1640):

- Remark 4.2 (`[E0']`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.isDeflation_and_isInflation_id_iff_id_zero`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.exactStructureOfIsDeflationIdZero`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.exactStructureOfIsDeflationIdZero_conflation_iff`.
- Lemma 4.3 (`\label{lem1}`): `Papers.«arxiv-2511.21379».NFoldFactorization.kernelObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.kernelIota`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.kernelForkIsLimit`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.hasKernel_of_components`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instHasKernels`, and the dual cokernel API
  `Papers.«arxiv-2511.21379».NFoldFactorization.cokernelObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.cokernelPi`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.cokernelCoforkIsColimit`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.hasCokernel_of_components`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instHasCokernels`.
- Kernel--cokernel pairs and abelianness remark (Section 4, following `\label{lem1}`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.isKernelCokernelPair_of_eval`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAbelian`.
- Lemma 4.4 (`\label{lem2}`): `Papers.«arxiv-2511.21379».NFoldFactorization.pullbackObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isPullback_of_components`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.pushoutObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isPushout_of_components`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_conflation_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isInflation_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isDeflation_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isConflationExact_eval`.
-/

public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

open Limits

/-! ### Helper lemmas for `nextObj` and `nextMap` -/

section NextHelpers

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma nextMap_mono [T.IsEquivalence] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (hf : ∀ j : Fin n, Mono (f j)) (j : Fin n) :
    Mono (nextMap T f j) := by
  by_cases h : j.val + 1 < n
  · rw [nextMap_of_lt T f h]; have := hf ⟨j.val + 1, h⟩; infer_instance
  · rw [nextMap_of_not_lt T f h]; have := hf 0; have : Mono (T.map (f 0)) := inferInstance
    infer_instance

private lemma comm_eqToHom_lt {U V : NFoldFactorization T ω n} (g : U ⟶ V)
    {j : Fin n} (h : j.val + 1 < n) :
    U.d j ≫ eqToHom (nextObj_of_lt T U.obj h) ≫ g.f ⟨j.val + 1, h⟩ =
      g.f j ≫ V.d j ≫ eqToHom (nextObj_of_lt T V.obj h) := by
  have hc := congrArg (· ≫ eqToHom (nextObj_of_lt T V.obj h)) (g.comm j)
  rw [nextMap_of_lt T g.f h] at hc
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hc

private lemma comm_eqToHom_not_lt {U V : NFoldFactorization T ω n} (g : U ⟶ V)
    {j : Fin n} (h : ¬ j.val + 1 < n) :
    U.d j ≫ eqToHom (nextObj_of_not_lt T U.obj h) ≫ T.map (g.f 0) =
      g.f j ≫ V.d j ≫ eqToHom (nextObj_of_not_lt T V.obj h) := by
  have hc := congrArg (· ≫ eqToHom (nextObj_of_not_lt T V.obj h)) (g.comm j)
  rw [nextMap_of_not_lt T g.f h] at hc
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hc

end NextHelpers

/-! ### Componentwise kernels and cokernels -/

section KernelsCokernels

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

section Kernel

variable {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y)

omit [T.Additive] in
private lemma kernelObjD_zero_lt [∀ j : Fin n, HasKernel (φ.f j)]
    {j : Fin n} (h : j.val + 1 < n) :
    (kernel.ι (φ.f j) ≫ X.d j ≫ eqToHom (nextObj_of_lt T X.obj h)) ≫
      φ.f ⟨j.val + 1, h⟩ = 0 := by
  rw [Category.assoc, Category.assoc, comm_eqToHom_lt φ h, kernel.condition_assoc, zero_comp]

omit [T.Additive] in
private lemma kernelObjD_zero_not_lt [∀ j : Fin n, HasKernel (φ.f j)]
    {j : Fin n} (h : ¬ j.val + 1 < n) :
    (kernel.ι (φ.f j) ≫ X.d j ≫ eqToHom (nextObj_of_not_lt T X.obj h)) ≫
      T.map (φ.f 0) = 0 := by
  rw [Category.assoc, Category.assoc, comm_eqToHom_not_lt φ h, kernel.condition_assoc, zero_comp]

variable [T.IsEquivalence]

private noncomputable def kernelObjD [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    kernel (φ.f j) ⟶ nextObj T (fun i ↦ kernel (φ.f i)) j := by
  by_cases h : j.val + 1 < n
  · exact kernel.lift (φ.f ⟨j.val + 1, h⟩)
      (kernel.ι (φ.f j) ≫ X.d j ≫ eqToHom (nextObj_of_lt T X.obj h)) (kernelObjD_zero_lt φ h) ≫
      eqToHom (nextObj_of_lt T (fun i ↦ kernel (φ.f i)) h).symm
  · exact (KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit T (φ.f 0))
      (kernel.ι (φ.f j) ≫ X.d j ≫ eqToHom (nextObj_of_not_lt T X.obj h))
      (kernelObjD_zero_not_lt φ h)).1 ≫
      eqToHom (nextObj_of_not_lt T (fun i ↦ kernel (φ.f i)) h).symm

private lemma kernelObjD_comp_nextMap [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    kernelObjD φ j ≫ nextMap T (fun i ↦ kernel.ι (φ.f i)) j = kernel.ι (φ.f j) ≫ X.d j := by
  unfold kernelObjD
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left h, nextMap_of_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      kernel.lift_ι_assoc, eqToHom_trans, Category.comp_id]
  · rw [dite_eq_right h, nextMap_of_not_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hfac := (KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit T (φ.f 0))
      (kernel.ι (φ.f j) ≫ X.d j ≫ eqToHom (nextObj_of_not_lt T X.obj h))
      (kernelObjD_zero_not_lt φ h)).2
    change _ ≫ T.map (kernel.ι (φ.f 0)) = _ at hfac
    rw [reassoc_of% hfac, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The componentwise kernel object of a morphism `φ : X ⟶ Y` in `NFoldFactorization T ω n`
whose components `φ.f j` each admit a kernel in `A`. -/
noncomputable def kernelObj [∀ j : Fin n, HasKernel (φ.f j)] : NFoldFactorization T ω n where
  obj j := kernel (φ.f j)
  d := kernelObjD φ
  comp_d_eq_omega j := by
    have hmono : Mono (T.map (kernel.ι (φ.f j))) := inferInstance
    apply (cancel_mono (T.map (kernel.ι (φ.f j)))).mp
    rw [nFoldComp_comp_map T (kernelObjD_comp_nextMap φ) j, X.comp_d_eq_omega j]
    exact ω.naturality (kernel.ι (φ.f j))

/-- The canonical isomorphism `(kernelObj φ).obj j ≅ kernel (φ.f j)` at each component `j`. -/
noncomputable def kernelObjObjIso [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    (kernelObj φ).obj j ≅ kernel (φ.f j) := Iso.refl _

/-- The canonical kernel inclusion `kernelObj φ ⟶ X`. -/
noncomputable def kernelIota [∀ j : Fin n, HasKernel (φ.f j)] : kernelObj φ ⟶ X where
  f j := (kernelObjObjIso φ j).hom ≫ kernel.ι (φ.f j)
  comm j := by
    change kernelObjD φ j ≫ nextMap T (fun i ↦ 𝟙 _ ≫ kernel.ι (φ.f i)) j =
      (𝟙 _ ≫ kernel.ι (φ.f j)) ≫ X.d j
    simpa only [Category.id_comp] using kernelObjD_comp_nextMap φ j

@[simp]
theorem kernelObjObjIso_inv_comp_kernelIota_f [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    (kernelObjObjIso φ j).inv ≫ (kernelIota φ).f j = kernel.ι (φ.f j) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ kernel.ι (φ.f j) = kernel.ι (φ.f j); simp only [Category.id_comp]

/-- The composite `kernelIota φ ≫ φ` vanishes. -/
@[simp, reassoc]
theorem kernelIota_comp [∀ j : Fin n, HasKernel (φ.f j)] : kernelIota φ ≫ φ = 0 :=
  hom_ext fun j ↦ by
    change (𝟙 _ ≫ kernel.ι (φ.f j)) ≫ φ.f j = 0; rw [Category.id_comp, kernel.condition]

/-- A kernel fork in `NFoldFactorization T ω n` is a limit whenever every component fork under
`eval T ω n j` is a limit in `A`. -/
noncomputable def isLimitKernelForkOfEval {K : NFoldFactorization T ω n}
    {ι : K ⟶ X} {w : ι ≫ φ = 0}
    (hlim : ∀ j : Fin n, IsLimit (KernelFork.ofι (ι.f j)
      (show ι.f j ≫ φ.f j = 0 by rw [← comp_f, w, zero_f]))) :
    IsLimit (KernelFork.ofι ι w) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} g hg ↦
      { f := fun j ↦ (KernelFork.IsLimit.lift' (hlim j) (g.f j)
          (show g.f j ≫ φ.f j = 0 by rw [← comp_f, hg, zero_f])).1
        comm := fun j ↦ by
          have hmono : Mono (nextMap T ι.f j) :=
            nextMap_mono ι.f (fun i ↦ Fork.IsLimit.mono (hlim i)) j
          apply (cancel_mono (nextMap T ι.f j)).mp
          rw [Category.assoc, Category.assoc, ← nextMap_comp]
          have hfac : (fun i ↦ (KernelFork.IsLimit.lift' (hlim i) (g.f i)
              (show g.f i ≫ φ.f i = 0 by rw [← comp_f, hg, zero_f])).1 ≫ ι.f i) = g.f :=
            funext fun i ↦ (KernelFork.IsLimit.lift' (hlim i) _ _).2
          have hfacj : (KernelFork.IsLimit.lift' (hlim j) (g.f j)
              (show g.f j ≫ φ.f j = 0 by rw [← comp_f, hg, zero_f])).1 ≫ ι.f j = g.f j :=
            (KernelFork.IsLimit.lift' (hlim j) _ _).2
          rw [hfac, g.comm j, ι.comm j, reassoc_of% hfacj] })
    (fun {W} g hg ↦ hom_ext fun j ↦ (KernelFork.IsLimit.lift' (hlim j) _ _).2)
    (fun {W} g hg m hm ↦ hom_ext fun j ↦
      Fork.IsLimit.hom_ext (hlim j) (by
        have hm' : m.f j ≫ ι.f j = g.f j := by rw [← comp_f, hm]
        have hfac : (KernelFork.IsLimit.lift' (hlim j) (g.f j)
            (show g.f j ≫ φ.f j = 0 by rw [← comp_f, hg, zero_f])).1 ≫ ι.f j = g.f j :=
          (KernelFork.IsLimit.lift' (hlim j) _ _).2
        exact hm'.trans hfac.symm))

/-- Each component fork of `kernelIota φ` is a limit kernel fork in `A`. -/
noncomputable def kernelIotaIsLimitComponent [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    IsLimit (KernelFork.ofι ((kernelIota φ).f j)
      (show (kernelIota φ).f j ≫ φ.f j = 0 by rw [← comp_f, kernelIota_comp, zero_f])) :=
  IsLimit.ofIsoLimit (kernelIsKernel (φ.f j)) (Fork.ext (kernelObjObjIso φ j).symm (by simp))

/-- `KernelFork.ofι (kernelIota φ) (kernelIota_comp φ)` is a limit kernel fork in
`NFoldFactorization T ω n`. -/
noncomputable def kernelForkIsLimit [∀ j : Fin n, HasKernel (φ.f j)] :
    IsLimit (KernelFork.ofι (kernelIota φ) (kernelIota_comp φ)) :=
  isLimitKernelForkOfEval φ (kernelIotaIsLimitComponent φ)

/-- A morphism in `NFoldFactorization T ω n` admits a kernel whenever every component admits a
kernel in `A`. -/
theorem hasKernel_of_components [∀ j : Fin n, HasKernel (φ.f j)] : HasKernel φ :=
  HasLimit.mk ⟨_, kernelForkIsLimit φ⟩

/-- When `φ` has componentwise kernels, every evaluation functor `eval T ω n j` preserves the
kernel of `φ`. -/
theorem preservesKernel_eval_of_components [∀ j : Fin n, HasKernel (φ.f j)] (j : Fin n) :
    PreservesLimit (parallelPair φ 0) (eval T ω n j) :=
  preservesLimit_of_preserves_limit_cone (kernelForkIsLimit φ)
    ((isLimitMapConeForkEquiv' (eval T ω n j) (kernelIota_comp φ)).symm
      (kernelIotaIsLimitComponent φ j))

end Kernel

/-- If `A` has all kernels, then `NFoldFactorization T ω n` has all kernels, computed
componentwise. -/
instance instHasKernels [T.IsEquivalence] [HasKernels A] :
    HasKernels (NFoldFactorization T ω n) where
  has_limit f := hasKernel_of_components f

section Cokernel

variable {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y)

private lemma cokernel_comp_nextMap_zero [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    φ.f j ≫ Y.d j ≫ nextMap T (fun i ↦ cokernel.π (φ.f i)) j = 0 := by
  rw [← φ.comm_assoc j, ← nextMap_comp]
  have hz : (fun i ↦ φ.f i ≫ cokernel.π (φ.f i)) = fun _ ↦ 0 :=
    funext fun i ↦ cokernel.condition (φ.f i)
  rw [hz, nextMap_zero, comp_zero]

private noncomputable def cokernelObjD [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    cokernel (φ.f j) ⟶ nextObj T (fun i ↦ cokernel (φ.f i)) j :=
  cokernel.desc (φ.f j)
    (Y.d j ≫ nextMap T (fun i ↦ cokernel.π (φ.f i)) j) (cokernel_comp_nextMap_zero φ j)

private lemma cokernelObjD_comm [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    Y.d j ≫ nextMap T (fun i ↦ cokernel.π (φ.f i)) j = cokernel.π (φ.f j) ≫ cokernelObjD φ j :=
  (cokernel.π_desc _ _ _).symm

/-- The componentwise cokernel object of a morphism `φ : X ⟶ Y` in `NFoldFactorization T ω n`
whose components `φ.f j` each admit a cokernel in `A`. -/
noncomputable def cokernelObj [∀ j : Fin n, HasCokernel (φ.f j)] : NFoldFactorization T ω n where
  obj j := cokernel (φ.f j)
  d := cokernelObjD φ
  comp_d_eq_omega j := by
    apply (cancel_epi (cokernel.π (φ.f j))).mp
    rw [← nFoldComp_comp_map T (cokernelObjD_comm φ) j, Y.comp_d_eq_omega j]
    exact (ω.naturality (cokernel.π (φ.f j))).symm

/-- The canonical isomorphism `(cokernelObj φ).obj j ≅ cokernel (φ.f j)` at each component `j`. -/
noncomputable def cokernelObjObjIso [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    (cokernelObj φ).obj j ≅ cokernel (φ.f j) := Iso.refl _

/-- The canonical cokernel projection `Y ⟶ cokernelObj φ`. -/
noncomputable def cokernelPi [∀ j : Fin n, HasCokernel (φ.f j)] : Y ⟶ cokernelObj φ where
  f j := cokernel.π (φ.f j) ≫ (cokernelObjObjIso φ j).inv
  comm j := by
    change Y.d j ≫ nextMap T (fun i ↦ cokernel.π (φ.f i) ≫ 𝟙 _) j =
      (cokernel.π (φ.f j) ≫ 𝟙 _) ≫ cokernelObjD φ j
    simpa only [Category.comp_id] using cokernelObjD_comm φ j

@[simp]
theorem cokernelPi_f_comp_cokernelObjObjIso_hom [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    (cokernelPi φ).f j ≫ (cokernelObjObjIso φ j).hom = cokernel.π (φ.f j) := by
  change (cokernel.π (φ.f j) ≫ 𝟙 _) ≫ 𝟙 _ = cokernel.π (φ.f j); simp only [Category.comp_id]

/-- The composite `φ ≫ cokernelPi φ` vanishes. -/
@[simp, reassoc]
theorem comp_cokernelPi [∀ j : Fin n, HasCokernel (φ.f j)] : φ ≫ cokernelPi φ = 0 :=
  hom_ext fun j ↦ by
    change φ.f j ≫ cokernel.π (φ.f j) ≫ 𝟙 _ = 0; rw [Category.comp_id, cokernel.condition]

/-- A cokernel cofork in `NFoldFactorization T ω n` is a colimit whenever every component cofork
under `eval T ω n j` is a colimit in `A`. -/
noncomputable def isColimitCokernelCoforkOfEval {Q : NFoldFactorization T ω n}
    {π : Y ⟶ Q} {w : φ ≫ π = 0}
    (hcolim : ∀ j : Fin n, IsColimit (CokernelCofork.ofπ (π.f j)
      (show φ.f j ≫ π.f j = 0 by rw [← comp_f, w, zero_f]))) :
    IsColimit (CokernelCofork.ofπ π w) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} g hg ↦
      { f := fun j ↦ (CokernelCofork.IsColimit.desc' (hcolim j) (g.f j)
          (show φ.f j ≫ g.f j = 0 by rw [← comp_f, hg, zero_f])).1
        comm := fun j ↦ by
          have hepi : Epi (π.f j) := Cofork.IsColimit.epi (hcolim j)
          apply (cancel_epi (π.f j)).mp
          rw [← π.comm_assoc j, ← nextMap_comp]
          have hfac : (fun i ↦ π.f i ≫ (CokernelCofork.IsColimit.desc' (hcolim i) (g.f i)
              (show φ.f i ≫ g.f i = 0 by rw [← comp_f, hg, zero_f])).1) = g.f :=
            funext fun i ↦ (CokernelCofork.IsColimit.desc' (hcolim i) _ _).2
          have hfacj : π.f j ≫ (CokernelCofork.IsColimit.desc' (hcolim j) (g.f j)
              (show φ.f j ≫ g.f j = 0 by rw [← comp_f, hg, zero_f])).1 = g.f j :=
            (CokernelCofork.IsColimit.desc' (hcolim j) _ _).2
          rw [hfac, g.comm j, ← Category.assoc, hfacj] })
    (fun {W} g hg ↦ hom_ext fun j ↦ (CokernelCofork.IsColimit.desc' (hcolim j) _ _).2)
    (fun {W} g hg m hm ↦ hom_ext fun j ↦
      Cofork.IsColimit.hom_ext (hcolim j) (by
        have hm' : π.f j ≫ m.f j = g.f j := by rw [← comp_f, hm]
        have hfac : π.f j ≫ (CokernelCofork.IsColimit.desc' (hcolim j) (g.f j)
            (show φ.f j ≫ g.f j = 0 by rw [← comp_f, hg, zero_f])).1 = g.f j :=
          (CokernelCofork.IsColimit.desc' (hcolim j) _ _).2
        exact hm'.trans hfac.symm))

/-- Each component cofork of `cokernelPi φ` is a colimit cokernel cofork in `A`. -/
noncomputable def cokernelPiIsColimitComponent [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    IsColimit (CokernelCofork.ofπ ((cokernelPi φ).f j)
      (show φ.f j ≫ (cokernelPi φ).f j = 0 by rw [← comp_f, comp_cokernelPi, zero_f])) :=
  IsColimit.ofIsoColimit (cokernelIsCokernel (φ.f j))
    (Cofork.ext (cokernelObjObjIso φ j).symm (by
      change cokernel.π (φ.f j) ≫ (cokernelObjObjIso φ j).inv = (cokernelPi φ).f j
      rw [Iso.comp_inv_eq, cokernelPi_f_comp_cokernelObjObjIso_hom]))

/-- `CokernelCofork.ofπ (cokernelPi φ) (comp_cokernelPi φ)` is a colimit cokernel cofork in
`NFoldFactorization T ω n`. -/
noncomputable def cokernelCoforkIsColimit [∀ j : Fin n, HasCokernel (φ.f j)] :
    IsColimit (CokernelCofork.ofπ (cokernelPi φ) (comp_cokernelPi φ)) :=
  isColimitCokernelCoforkOfEval φ (cokernelPiIsColimitComponent φ)

/-- A morphism in `NFoldFactorization T ω n` admits a cokernel whenever every component admits a
cokernel in `A`. -/
theorem hasCokernel_of_components [∀ j : Fin n, HasCokernel (φ.f j)] : HasCokernel φ :=
  HasColimit.mk ⟨_, cokernelCoforkIsColimit φ⟩

/-- When `φ` has componentwise cokernels, every evaluation functor `eval T ω n j` preserves the
cokernel of `φ`. -/
theorem preservesCokernel_eval_of_components [∀ j : Fin n, HasCokernel (φ.f j)] (j : Fin n) :
    PreservesColimit (parallelPair φ 0) (eval T ω n j) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelCoforkIsColimit φ)
    ((isColimitMapCoconeCoforkEquiv' (eval T ω n j) (comp_cokernelPi φ)).symm
      (cokernelPiIsColimitComponent φ j))

end Cokernel

/-- If `A` has all cokernels, then `NFoldFactorization T ω n` has all cokernels, computed
componentwise. -/
instance instHasCokernels [HasCokernels A] : HasCokernels (NFoldFactorization T ω n) where
  has_colimit f := hasCokernel_of_components f

/-- A short complex in `NFoldFactorization T ω n` is a kernel--cokernel pair whenever every
component short complex under `eval T ω n j` is a kernel--cokernel pair in `A`. -/
theorem isKernelCokernelPair_of_eval [T.IsEquivalence] {S : ShortComplex (NFoldFactorization T ω n)}
    (h : ∀ j : Fin n, TauCeti.IsKernelCokernelPair (S.map (eval T ω n j))) :
    TauCeti.IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨isLimitKernelForkOfEval S.g fun j ↦ (h j).fIsKernel⟩
  nonempty_gIsCokernel := ⟨isColimitCokernelCoforkOfEval S.f fun j ↦ (h j).gIsCokernel⟩

end KernelsCokernels

/-! ### Abelianness -/

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma mono_eval_of_mono [T.IsEquivalence] {X Y : NFoldFactorization T ω n}
    (φ : X ⟶ Y) [Mono φ] (j : Fin n) : Mono (φ.f j) := by
  have hk : IsZero (kernelObj φ) := KernelFork.IsLimit.isZero_of_mono (kernelForkIsLimit φ)
  exact Preadditive.mono_of_isZero_kernel (φ.f j)
    (((isZero_iff _).1 hk j).of_iso (kernelObjObjIso φ j).symm)

private lemma epi_eval_of_epi {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) [Epi φ]
    (j : Fin n) : Epi (φ.f j) := by
  have hc : IsZero (cokernelObj φ) :=
    CokernelCofork.IsColimit.isZero_of_epi (cokernelCoforkIsColimit φ)
  exact Preadditive.epi_of_isZero_cokernel (φ.f j)
    (((isZero_iff _).1 hc j).of_iso (cokernelObjObjIso φ j).symm)

/-- If `A` is abelian and `T` is an additive autoequivalence, then `NFoldFactorization T ω n` is
abelian. -/
noncomputable instance instAbelian [T.IsEquivalence] : Abelian (NFoldFactorization T ω n) where
  has_finite_products :=
    hasFiniteProducts_of_hasFiniteBiproducts (NFoldFactorization T ω n)
  has_kernels := inferInstance
  has_cokernels := inferInstance
  normalMonoOfMono {X Y} φ _ := by
    have hcomp : ∀ j : Fin n, Mono (φ.f j) := mono_eval_of_mono φ
    have hlim : IsLimit (KernelFork.ofι φ (comp_cokernelPi φ)) :=
      isLimitKernelForkOfEval (cokernelPi φ) fun j ↦ by
        have := hcomp j
        exact Abelian.monoIsKernelOfCokernel
          (CokernelCofork.ofπ ((cokernelPi φ).f j)
            (show φ.f j ≫ (cokernelPi φ).f j = 0 by rw [← comp_f, comp_cokernelPi, zero_f]))
          (cokernelPiIsColimitComponent φ j)
    exact ⟨{ Z := cokernelObj φ, g := cokernelPi φ, w := comp_cokernelPi φ, isLimit := hlim }⟩
  normalEpiOfEpi {X Y} φ _ := by
    have hcomp : ∀ j : Fin n, Epi (φ.f j) := epi_eval_of_epi φ
    have hcolim : IsColimit (CokernelCofork.ofπ φ (kernelIota_comp φ)) :=
      isColimitCokernelCoforkOfEval (kernelIota φ) fun j ↦ by
        have := hcomp j
        exact Abelian.epiIsCokernelOfKernel
          (KernelFork.ofι ((kernelIota φ).f j)
            (show (kernelIota φ).f j ≫ φ.f j = 0 by rw [← comp_f, kernelIota_comp, zero_f]))
          (kernelIotaIsLimitComponent φ j)
    exact ⟨{ W := kernelObj φ, g := kernelIota φ, w := kernelIota_comp φ, isColimit := hcolim }⟩

end Abelian

/-! ### Componentwise pullbacks and pushouts -/

section PullbacksPushouts

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

section Pullback

variable {Z₁ Y Z : NFoldFactorization T ω n} (f : Z₁ ⟶ Z) (p : Y ⟶ Z)

private lemma pullbackObjD_comm_lt [∀ j : Fin n, HasPullback (f.f j) (p.f j)]
    {j : Fin n} (h : j.val + 1 < n) :
    (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_lt T Z₁.obj h)) ≫
      f.f ⟨j.val + 1, h⟩ =
    (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_lt T Y.obj h)) ≫
      p.f ⟨j.val + 1, h⟩ := by
  rw [Category.assoc, Category.assoc, comm_eqToHom_lt f h, Category.assoc, Category.assoc,
    comm_eqToHom_lt p h, pullback.condition_assoc]

private lemma pullbackObjD_comm_not_lt [∀ j : Fin n, HasPullback (f.f j) (p.f j)]
    {j : Fin n} (h : ¬ j.val + 1 < n) :
    (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_not_lt T Z₁.obj h)) ≫
      T.map (f.f 0) =
    (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_not_lt T Y.obj h)) ≫
      T.map (p.f 0) := by
  rw [Category.assoc, Category.assoc, comm_eqToHom_not_lt f h, Category.assoc, Category.assoc,
    comm_eqToHom_not_lt p h, pullback.condition_assoc]

variable [T.IsEquivalence]

private noncomputable def pullbackObjD [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    pullback (f.f j) (p.f j) ⟶ nextObj T (fun i ↦ pullback (f.f i) (p.f i)) j := by
  by_cases h : j.val + 1 < n
  · exact pullback.lift
      (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_lt T Z₁.obj h))
      (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_lt T Y.obj h))
      (pullbackObjD_comm_lt f p h) ≫
      eqToHom (nextObj_of_lt T (fun i ↦ pullback (f.f i) (p.f i)) h).symm
  · exact PullbackCone.IsLimit.lift
      (isLimitOfHasPullbackOfPreservesLimit T (f.f 0) (p.f 0))
      (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_not_lt T Z₁.obj h))
      (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_not_lt T Y.obj h))
      (pullbackObjD_comm_not_lt f p h) ≫
      eqToHom (nextObj_of_not_lt T (fun i ↦ pullback (f.f i) (p.f i)) h).symm

private lemma pullbackObjD_comp_fst [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    pullbackObjD f p j ≫ nextMap T (fun i ↦ pullback.fst (f.f i) (p.f i)) j =
      pullback.fst (f.f j) (p.f j) ≫ Z₁.d j := by
  unfold pullbackObjD
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left h, nextMap_of_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      pullback.lift_fst_assoc, eqToHom_trans, Category.comp_id]
  · rw [dite_eq_right h, nextMap_of_not_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hfac := PullbackCone.IsLimit.lift_fst
      (isLimitOfHasPullbackOfPreservesLimit T (f.f 0) (p.f 0))
      (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_not_lt T Z₁.obj h))
      (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_not_lt T Y.obj h))
      (pullbackObjD_comm_not_lt f p h)
    change _ ≫ T.map (pullback.fst (f.f 0) (p.f 0)) = _ at hfac
    rw [reassoc_of% hfac, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma pullbackObjD_comp_snd [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    pullbackObjD f p j ≫ nextMap T (fun i ↦ pullback.snd (f.f i) (p.f i)) j =
      pullback.snd (f.f j) (p.f j) ≫ Y.d j := by
  unfold pullbackObjD
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left h, nextMap_of_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      pullback.lift_snd_assoc, eqToHom_trans, Category.comp_id]
  · rw [dite_eq_right h, nextMap_of_not_lt T _ h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hfac := PullbackCone.IsLimit.lift_snd
      (isLimitOfHasPullbackOfPreservesLimit T (f.f 0) (p.f 0))
      (pullback.fst (f.f j) (p.f j) ≫ Z₁.d j ≫ eqToHom (nextObj_of_not_lt T Z₁.obj h))
      (pullback.snd (f.f j) (p.f j) ≫ Y.d j ≫ eqToHom (nextObj_of_not_lt T Y.obj h))
      (pullbackObjD_comm_not_lt f p h)
    change _ ≫ T.map (pullback.snd (f.f 0) (p.f 0)) = _ at hfac
    rw [reassoc_of% hfac, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The componentwise pullback object of a cospan `Z₁ ⟶ Z ⟵ Y` in `NFoldFactorization T ω n`
whose component cospans admit pullbacks in `A`. -/
noncomputable def pullbackObj [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    NFoldFactorization T ω n where
  obj j := pullback (f.f j) (p.f j)
  d := pullbackObjD f p
  comp_d_eq_omega j := by
    apply PullbackCone.IsLimit.hom_ext (isLimitOfHasPullbackOfPreservesLimit T (f.f j) (p.f j))
    · change nFoldComp T (fun i ↦ pullback (f.f i) (p.f i)) (pullbackObjD f p) j ≫
          T.map (pullback.fst (f.f j) (p.f j)) =
        ω.app (pullback (f.f j) (p.f j)) ≫ T.map (pullback.fst (f.f j) (p.f j))
      rw [nFoldComp_comp_map T (pullbackObjD_comp_fst f p) j, Z₁.comp_d_eq_omega j]
      exact ω.naturality (pullback.fst (f.f j) (p.f j))
    · change nFoldComp T (fun i ↦ pullback (f.f i) (p.f i)) (pullbackObjD f p) j ≫
          T.map (pullback.snd (f.f j) (p.f j)) =
        ω.app (pullback (f.f j) (p.f j)) ≫ T.map (pullback.snd (f.f j) (p.f j))
      rw [nFoldComp_comp_map T (pullbackObjD_comp_snd f p) j, Y.comp_d_eq_omega j]
      exact ω.naturality (pullback.snd (f.f j) (p.f j))

/-- The canonical isomorphism `(pullbackObj f p).obj j ≅ pullback (f.f j) (p.f j)` at each
component `j`. -/
noncomputable def pullbackObjObjIso [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    (pullbackObj f p).obj j ≅ pullback (f.f j) (p.f j) := Iso.refl _

/-- The first projection `pullbackObj f p ⟶ Z₁`. -/
noncomputable def pullbackFst [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    pullbackObj f p ⟶ Z₁ where
  f j := (pullbackObjObjIso f p j).hom ≫ pullback.fst (f.f j) (p.f j)
  comm j := by
    change pullbackObjD f p j ≫ nextMap T (fun i ↦ 𝟙 _ ≫ pullback.fst (f.f i) (p.f i)) j =
      (𝟙 _ ≫ pullback.fst (f.f j) (p.f j)) ≫ Z₁.d j
    simpa only [Category.id_comp] using pullbackObjD_comp_fst f p j

/-- The second projection `pullbackObj f p ⟶ Y`. -/
noncomputable def pullbackSnd [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    pullbackObj f p ⟶ Y where
  f j := (pullbackObjObjIso f p j).hom ≫ pullback.snd (f.f j) (p.f j)
  comm j := by
    change pullbackObjD f p j ≫ nextMap T (fun i ↦ 𝟙 _ ≫ pullback.snd (f.f i) (p.f i)) j =
      (𝟙 _ ≫ pullback.snd (f.f j) (p.f j)) ≫ Y.d j
    simpa only [Category.id_comp] using pullbackObjD_comp_snd f p j

@[simp]
theorem pullbackObjObjIso_inv_comp_pullbackFst_f
    [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    (pullbackObjObjIso f p j).inv ≫ (pullbackFst f p).f j = pullback.fst (f.f j) (p.f j) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ pullback.fst (f.f j) (p.f j) = pullback.fst (f.f j) (p.f j)
  simp only [Category.id_comp]

@[simp]
theorem pullbackObjObjIso_inv_comp_pullbackSnd_f
    [∀ j : Fin n, HasPullback (f.f j) (p.f j)] (j : Fin n) :
    (pullbackObjObjIso f p j).inv ≫ (pullbackSnd f p).f j = pullback.snd (f.f j) (p.f j) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ pullback.snd (f.f j) (p.f j) = pullback.snd (f.f j) (p.f j)
  simp only [Category.id_comp]

/-- The pullback commutativity `pullbackFst f p ≫ f = pullbackSnd f p ≫ p`. -/
@[reassoc]
theorem pullbackFst_comp [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    pullbackFst f p ≫ f = pullbackSnd f p ≫ p :=
  hom_ext fun _ ↦ by
    change (𝟙 _ ≫ pullback.fst _ _) ≫ _ = (𝟙 _ ≫ pullback.snd _ _) ≫ _
    rw [Category.id_comp, Category.id_comp, pullback.condition]

/-- A commutative square in `NFoldFactorization T ω n` is a pullback square whenever every
component square under `eval T ω n j` is a pullback square in `A`. -/
theorem isPullback_of_eval {P : NFoldFactorization T ω n}
    {fst : P ⟶ Z₁} {snd : P ⟶ Y}
    (hsq : ∀ j : Fin n, IsPullback (fst.f j) (snd.f j) (f.f j) (p.f j)) :
    IsPullback fst snd f p := by
  have hcomm : fst ≫ f = snd ≫ p := hom_ext fun j ↦ (hsq j).w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
    (fun s ↦
      { f := fun j ↦ (hsq j).lift (s.fst.f j) (s.snd.f j)
          (by rw [← comp_f, s.condition, comp_f])
        comm := fun j ↦ by
          by_cases h : j.val + 1 < n
          · apply (cancel_mono (eqToHom (nextObj_of_lt T P.obj h))).mp
            apply PullbackCone.IsLimit.hom_ext (hsq ⟨j.val + 1, h⟩).isLimit
            · change _ ≫ fst.f ⟨j.val + 1, h⟩ = _ ≫ fst.f ⟨j.val + 1, h⟩
              rw [nextMap_of_lt T _ h]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                IsPullback.lift_fst]
              rw [comm_eqToHom_lt s.fst h, comm_eqToHom_lt fst h, IsPullback.lift_fst_assoc]
            · change _ ≫ snd.f ⟨j.val + 1, h⟩ = _ ≫ snd.f ⟨j.val + 1, h⟩
              rw [nextMap_of_lt T _ h]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                IsPullback.lift_snd]
              rw [comm_eqToHom_lt s.snd h, comm_eqToHom_lt snd h, IsPullback.lift_snd_assoc]
          · apply (cancel_mono (eqToHom (nextObj_of_not_lt T P.obj h))).mp
            apply PullbackCone.IsLimit.hom_ext ((hsq 0).map T).isLimit
            · change _ ≫ T.map (fst.f 0) = _ ≫ T.map (fst.f 0)
              rw [nextMap_of_not_lt T _ h]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                ← T.map_comp, IsPullback.lift_fst]
              rw [comm_eqToHom_not_lt s.fst h, comm_eqToHom_not_lt fst h, IsPullback.lift_fst_assoc]
            · change _ ≫ T.map (snd.f 0) = _ ≫ T.map (snd.f 0)
              rw [nextMap_of_not_lt T _ h]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                ← T.map_comp, IsPullback.lift_snd]
              rw [comm_eqToHom_not_lt s.snd h, comm_eqToHom_not_lt snd h,
                IsPullback.lift_snd_assoc] })
    (fun s ↦ hom_ext fun j ↦ (hsq j).lift_fst _ _ _)
    (fun s ↦ hom_ext fun j ↦ (hsq j).lift_snd _ _ _)
    (fun s m h₁ h₂ ↦ hom_ext fun j ↦
      (hsq j).hom_ext
        (by rw [← comp_f, h₁, IsPullback.lift_fst])
        (by rw [← comp_f, h₂, IsPullback.lift_snd])))

/-- Each component square of `pullbackObj f p` is a limit pullback cone in `A`. -/
noncomputable def pullbackIsLimitComponent [∀ j : Fin n, HasPullback (f.f j) (p.f j)]
    (j : Fin n) :
    IsLimit (PullbackCone.mk ((pullbackFst f p).f j) ((pullbackSnd f p).f j)
      (show (pullbackFst f p).f j ≫ f.f j = (pullbackSnd f p).f j ≫ p.f j by
        rw [← comp_f, pullbackFst_comp, comp_f])) :=
  IsLimit.ofIsoLimit (pullbackIsPullback (f.f j) (p.f j))
    (PullbackCone.ext (pullbackObjObjIso f p j).symm (by simp) (by simp))

/-- The componentwise pullback square built from `pullbackObj f p` is a pullback square in
`NFoldFactorization T ω n`. -/
theorem isPullback_of_components [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    IsPullback (pullbackFst f p) (pullbackSnd f p) f p :=
  isPullback_of_eval f p fun j ↦ IsPullback.of_isLimit (pullbackIsLimitComponent f p j)

/-- A cospan in `NFoldFactorization T ω n` admits a pullback whenever every component cospan admits
a pullback in `A`. -/
theorem hasPullback_of_components [∀ j : Fin n, HasPullback (f.f j) (p.f j)] :
    HasPullback f p :=
  HasLimit.mk ⟨_, (isPullback_of_components f p).isLimit⟩

/-- When a cospan `(f, p)` has componentwise pullbacks, every evaluation functor `eval T ω n j`
preserves its pullback. -/
theorem preservesPullback_eval_of_components [∀ j : Fin n, HasPullback (f.f j) (p.f j)]
    (j : Fin n) :
    PreservesLimit (cospan f p) (eval T ω n j) :=
  preservesLimit_of_preserves_limit_cone (isPullback_of_components f p).isLimit
    ((isLimitMapConePullbackConeEquiv (eval T ω n j) (pullbackFst_comp f p)).symm
      (pullbackIsLimitComponent f p j))

end Pullback

section Pushout

variable {X X₁ Y : NFoldFactorization T ω n} (f : X ⟶ X₁) (i : X ⟶ Y)

private lemma pushout_next_comm [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    f.f j ≫ X₁.d j ≫ nextMap T (fun k ↦ pushout.inl (f.f k) (i.f k)) j =
      i.f j ≫ Y.d j ≫ nextMap T (fun k ↦ pushout.inr (f.f k) (i.f k)) j := by
  rw [← f.comm_assoc j, ← i.comm_assoc j, ← nextMap_comp, ← nextMap_comp]
  have heq : (fun k ↦ f.f k ≫ pushout.inl (f.f k) (i.f k)) =
      fun k ↦ i.f k ≫ pushout.inr (f.f k) (i.f k) := funext fun _ ↦ pushout.condition
  rw [heq]

private noncomputable def pushoutObjD [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    pushout (f.f j) (i.f j) ⟶ nextObj T (fun k ↦ pushout (f.f k) (i.f k)) j :=
  pushout.desc
    (X₁.d j ≫ nextMap T (fun k ↦ pushout.inl (f.f k) (i.f k)) j)
    (Y.d j ≫ nextMap T (fun k ↦ pushout.inr (f.f k) (i.f k)) j) (pushout_next_comm f i j)

private lemma pushoutObjD_comp_inl [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    X₁.d j ≫ nextMap T (fun k ↦ pushout.inl (f.f k) (i.f k)) j =
      pushout.inl (f.f j) (i.f j) ≫ pushoutObjD f i j := (pushout.inl_desc _ _ _).symm

private lemma pushoutObjD_comp_inr [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    Y.d j ≫ nextMap T (fun k ↦ pushout.inr (f.f k) (i.f k)) j =
      pushout.inr (f.f j) (i.f j) ≫ pushoutObjD f i j := (pushout.inr_desc _ _ _).symm

/-- The componentwise pushout object of a span `X₁ ⟵ X ⟶ Y` in `NFoldFactorization T ω n` whose
component spans admit pushouts in `A`. -/
noncomputable def pushoutObj [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    NFoldFactorization T ω n where
  obj j := pushout (f.f j) (i.f j)
  d := pushoutObjD f i
  comp_d_eq_omega j := by
    apply pushout.hom_ext
    · rw [← nFoldComp_comp_map T (pushoutObjD_comp_inl f i) j, X₁.comp_d_eq_omega j]
      exact (ω.naturality (pushout.inl (f.f j) (i.f j))).symm
    · rw [← nFoldComp_comp_map T (pushoutObjD_comp_inr f i) j, Y.comp_d_eq_omega j]
      exact (ω.naturality (pushout.inr (f.f j) (i.f j))).symm

/-- The canonical isomorphism `(pushoutObj f i).obj j ≅ pushout (f.f j) (i.f j)` at each
component `j`. -/
noncomputable def pushoutObjObjIso [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    (pushoutObj f i).obj j ≅ pushout (f.f j) (i.f j) := Iso.refl _

/-- The left pushout inclusion `X₁ ⟶ pushoutObj f i`. -/
noncomputable def pushoutInl [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    X₁ ⟶ pushoutObj f i where
  f j := pushout.inl (f.f j) (i.f j) ≫ (pushoutObjObjIso f i j).inv
  comm j := by
    change X₁.d j ≫ nextMap T (fun k ↦ pushout.inl (f.f k) (i.f k) ≫ 𝟙 _) j =
      (pushout.inl (f.f j) (i.f j) ≫ 𝟙 _) ≫ pushoutObjD f i j
    simpa only [Category.comp_id] using pushoutObjD_comp_inl f i j

/-- The right pushout inclusion `Y ⟶ pushoutObj f i`. -/
noncomputable def pushoutInr [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    Y ⟶ pushoutObj f i where
  f j := pushout.inr (f.f j) (i.f j) ≫ (pushoutObjObjIso f i j).inv
  comm j := by
    change Y.d j ≫ nextMap T (fun k ↦ pushout.inr (f.f k) (i.f k) ≫ 𝟙 _) j =
      (pushout.inr (f.f j) (i.f j) ≫ 𝟙 _) ≫ pushoutObjD f i j
    simpa only [Category.comp_id] using pushoutObjD_comp_inr f i j

@[simp]
theorem pushoutInl_f_comp_pushoutObjObjIso_hom
    [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    (pushoutInl f i).f j ≫ (pushoutObjObjIso f i j).hom = pushout.inl (f.f j) (i.f j) := by
  change (pushout.inl (f.f j) (i.f j) ≫ 𝟙 _) ≫ 𝟙 _ = pushout.inl (f.f j) (i.f j)
  simp only [Category.comp_id]

@[simp]
theorem pushoutInr_f_comp_pushoutObjObjIso_hom
    [∀ j : Fin n, HasPushout (f.f j) (i.f j)] (j : Fin n) :
    (pushoutInr f i).f j ≫ (pushoutObjObjIso f i j).hom = pushout.inr (f.f j) (i.f j) := by
  change (pushout.inr (f.f j) (i.f j) ≫ 𝟙 _) ≫ 𝟙 _ = pushout.inr (f.f j) (i.f j)
  simp only [Category.comp_id]

/-- The pushout commutativity `f ≫ pushoutInl f i = i ≫ pushoutInr f i`. -/
@[reassoc]
theorem comp_pushoutInl [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    f ≫ pushoutInl f i = i ≫ pushoutInr f i :=
  hom_ext fun _ ↦ by
    change _ ≫ pushout.inl _ _ ≫ 𝟙 _ = _ ≫ pushout.inr _ _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, pushout.condition]

/-- A commutative square in `NFoldFactorization T ω n` is a pushout square whenever every
component square under `eval T ω n j` is a pushout square in `A`. -/
theorem isPushout_of_eval {P : NFoldFactorization T ω n}
    {inl : X₁ ⟶ P} {inr : Y ⟶ P}
    (hsq : ∀ j : Fin n, IsPushout (f.f j) (i.f j) (inl.f j) (inr.f j)) :
    IsPushout f i inl inr := by
  have hcomm : f ≫ inl = i ≫ inr := hom_ext fun j ↦ (hsq j).w
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
    (fun s ↦
      { f := fun j ↦ (hsq j).desc (s.inl.f j) (s.inr.f j)
          (by rw [← comp_f, s.condition, comp_f])
        comm := fun j ↦ by
          apply (hsq j).hom_ext
          · rw [← inl.comm_assoc j, ← nextMap_comp]
            have hfac : (fun k ↦ inl.f k ≫ (hsq k).desc (s.inl.f k) (s.inr.f k)
                (by rw [← comp_f, s.condition, comp_f])) = s.inl.f :=
              funext fun k ↦ (hsq k).inl_desc _ _ _
            rw [hfac, s.inl.comm j, ← Category.assoc, IsPushout.inl_desc]
          · rw [← inr.comm_assoc j, ← nextMap_comp]
            have hfac : (fun k ↦ inr.f k ≫ (hsq k).desc (s.inl.f k) (s.inr.f k)
                (by rw [← comp_f, s.condition, comp_f])) = s.inr.f :=
              funext fun k ↦ (hsq k).inr_desc _ _ _
            rw [hfac, s.inr.comm j, ← Category.assoc, IsPushout.inr_desc] })
    (fun s ↦ hom_ext fun j ↦ (hsq j).inl_desc _ _ _)
    (fun s ↦ hom_ext fun j ↦ (hsq j).inr_desc _ _ _)
    (fun s m h₁ h₂ ↦ hom_ext fun j ↦
      (hsq j).hom_ext
        (by rw [← comp_f, h₁, IsPushout.inl_desc])
        (by rw [← comp_f, h₂, IsPushout.inr_desc])))

/-- Each component square of `pushoutObj f i` is a colimit pushout cocone in `A`. -/
noncomputable def pushoutIsColimitComponent [∀ j : Fin n, HasPushout (f.f j) (i.f j)]
    (j : Fin n) :
    IsColimit (PushoutCocone.mk ((pushoutInl f i).f j) ((pushoutInr f i).f j)
      (show f.f j ≫ (pushoutInl f i).f j = i.f j ≫ (pushoutInr f i).f j by
        rw [← comp_f, comp_pushoutInl, comp_f])) :=
  IsColimit.ofIsoColimit (pushoutIsPushout (f.f j) (i.f j))
    (PushoutCocone.ext (pushoutObjObjIso f i j).symm
      (by
        change pushout.inl (f.f j) (i.f j) ≫ (pushoutObjObjIso f i j).inv = (pushoutInl f i).f j
        rw [Iso.comp_inv_eq, pushoutInl_f_comp_pushoutObjObjIso_hom])
      (by
        change pushout.inr (f.f j) (i.f j) ≫ (pushoutObjObjIso f i j).inv = (pushoutInr f i).f j
        rw [Iso.comp_inv_eq, pushoutInr_f_comp_pushoutObjObjIso_hom]))

/-- The componentwise pushout square built from `pushoutObj f i` is a pushout square in
`NFoldFactorization T ω n`. -/
theorem isPushout_of_components [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    IsPushout f i (pushoutInl f i) (pushoutInr f i) :=
  isPushout_of_eval f i fun j ↦ IsPushout.of_isColimit (pushoutIsColimitComponent f i j)

/-- A span in `NFoldFactorization T ω n` admits a pushout whenever every component span admits a
pushout in `A`. -/
theorem hasPushout_of_components [∀ j : Fin n, HasPushout (f.f j) (i.f j)] :
    HasPushout f i :=
  HasColimit.mk ⟨_, (isPushout_of_components f i).isColimit⟩

/-- When a span `(f, i)` has componentwise pushouts, every evaluation functor `eval T ω n j`
preserves its pushout. -/
theorem preservesPushout_eval_of_components [∀ j : Fin n, HasPushout (f.f j) (i.f j)]
    (j : Fin n) :
    PreservesColimit (span f i) (eval T ω n j) :=
  preservesColimit_of_preserves_colimit_cocone (isPushout_of_components f i).isColimit
    ((isColimitMapCoconePushoutCoconeEquiv (eval T ω n j) (comp_pushoutInl f i)).symm
      (pushoutIsColimitComponent f i j))

end Pushout

end PullbacksPushouts

/-! ### Componentwise exact structure -/

section ComponentwiseExact

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (E : TauCeti.ExactStructure A) (T : A ⥤ A) [T.Additive] [T.IsEquivalence]
  (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]

private def componentwiseConflationClass :
    TauCeti.ConflationClass (NFoldFactorization T ω n) where
  Conflation S := ∀ j : Fin n, E.Conflation (S.map (eval T ω n j))
  isKernelCokernelPair _ hS :=
    isKernelCokernelPair_of_eval fun j ↦ E.isKernelCokernelPair _ (hS j)
  isClosedUnderIsomorphisms :=
    { of_iso := fun e hS j ↦
        E.conflation_of_iso ((eval T ω n j).mapShortComplex.mapIso e) (hS j) }

private theorem componentwiseConflationClass_isInflation_iff
    {X Y : NFoldFactorization T ω n} (i : X ⟶ Y) :
    (componentwiseConflationClass E T ω n).IsInflation i ↔ ∀ j : Fin n, E.IsInflation (i.f j) := by
  simp only [TauCeti.ConflationClass.isInflation_iff]
  constructor
  · rintro ⟨Z, p, zero, hS⟩ j
    exact ⟨Z.obj j, p.f j, by rw [← comp_f, zero, zero_f], hS j⟩
  · intro hi
    have : ∀ j : Fin n, HasCokernel (i.f j) := fun j ↦ by
      obtain ⟨Z, p, zero, hS⟩ := hi j
      exact ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).gIsCokernel⟩⟩⟩
    refine ⟨cokernelObj i, cokernelPi i, comp_cokernelPi i, fun j ↦ ?_⟩
    exact E.conflation_of_isColimit_of_isInflation (cokernelPiIsColimitComponent i j)
      ((TauCeti.ConflationClass.isInflation_iff _ _).2 (hi j))

private theorem componentwiseConflationClass_isDeflation_iff
    {Y Z : NFoldFactorization T ω n} (p : Y ⟶ Z) :
    (componentwiseConflationClass E T ω n).IsDeflation p ↔ ∀ j : Fin n, E.IsDeflation (p.f j) := by
  simp only [TauCeti.ConflationClass.isDeflation_iff]
  constructor
  · rintro ⟨X, i, zero, hS⟩ j
    exact ⟨X.obj j, i.f j, by rw [← comp_f, zero, zero_f], hS j⟩
  · intro hp
    have : ∀ j : Fin n, HasKernel (p.f j) := fun j ↦ by
      obtain ⟨X, i, zero, hS⟩ := hp j
      exact ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).fIsKernel⟩⟩⟩
    refine ⟨kernelObj p, kernelIota p, kernelIota_comp p, fun j ↦ ?_⟩
    exact E.conflation_of_isLimit_of_isDeflation (kernelIotaIsLimitComponent p j)
      ((TauCeti.ConflationClass.isDeflation_iff _ _).2 (hp j))

/-- The componentwise exact structure `\tilde{\mathcal{E}}` on `NFoldFactorization T ω n` induced
by an exact structure `E` on `A`: a short complex in `NFoldFactorization T ω n` is a conflation if
and only if each of its `Fin n`-components is a conflation of `E`. -/
noncomputable def componentwiseExact :
    TauCeti.ExactStructure (NFoldFactorization T ω n) where
  toConflationClass := componentwiseConflationClass E T ω n
  isInflation_id X :=
    (componentwiseConflationClass_isInflation_iff E T ω n (𝟙 X)).2 fun j ↦
      E.isInflation_id (X.obj j)
  isDeflation_id X :=
    (componentwiseConflationClass_isDeflation_iff E T ω n (𝟙 X)).2 fun j ↦
      E.isDeflation_id (X.obj j)
  isInflation_comp f g hf hg := by
    rw [componentwiseConflationClass_isInflation_iff] at hf hg ⊢
    exact fun j ↦ E.isInflation_comp _ _ (hf j) (hg j)
  isDeflation_comp f g hf hg := by
    rw [componentwiseConflationClass_isDeflation_iff] at hf hg ⊢
    exact fun j ↦ E.isDeflation_comp _ _ (hf j) (hg j)
  hasPushouts_inflations :=
    { hasPushout := fun {_ _ _ f} g hf ↦ by
        have hf' := (componentwiseConflationClass_isInflation_iff E T ω n f).1 hf
        have : ∀ j : Fin n, HasPushout (f.f j) (g.f j) := fun j ↦
          E.hasPushouts_inflations.hasPushout (g.f j) (hf' j)
        exact hasPushout_of_components f g }
  isStableUnderCobaseChange_inflations :=
    { of_isPushout := fun {_ _ _ _ f g _ _} sq hf ↦ by
        have hf' := (componentwiseConflationClass_isInflation_iff E T ω n f).1 hf
        have : ∀ j : Fin n, HasPushout (g.f j) (f.f j) := fun j ↦ by
          have := E.hasPushouts_inflations.hasPushout (g.f j) (hf' j)
          exact hasPushout_symmetry (f.f j) (g.f j)
        exact (componentwiseConflationClass_isInflation_iff E T ω n _).2 fun j ↦ by
          have := preservesPushout_eval_of_components g f j
          exact E.isStableUnderCobaseChange_inflations.of_isPushout
            (sq.map (eval T ω n j)) (hf' j) }
  hasPullbacks_deflations :=
    { hasPullback := fun {_ _ _ f} g hf ↦ by
        have hf' := (componentwiseConflationClass_isDeflation_iff E T ω n f).1 hf
        have : ∀ j : Fin n, HasPullback (f.f j) (g.f j) := fun j ↦
          E.hasPullbacks_deflations.hasPullback (g.f j) (hf' j)
        exact hasPullback_of_components f g }
  isStableUnderBaseChange_deflations :=
    { of_isPullback := fun {_ _ _ _ f g _ _} sq hg ↦ by
        have hg' := (componentwiseConflationClass_isDeflation_iff E T ω n g).1 hg
        have : ∀ j : Fin n, HasPullback (g.f j) (f.f j) := fun j ↦
          E.hasPullbacks_deflations.hasPullback (f.f j) (hg' j)
        exact (componentwiseConflationClass_isDeflation_iff E T ω n _).2 fun j ↦ by
          have := preservesPullback_eval_of_components g f j
          exact E.isStableUnderBaseChange_deflations.of_isPullback
            (sq.map (eval T ω n j)) (hg' j) }

/-- A short complex in `NFoldFactorization T ω n` is a conflation of `componentwiseExact E T ω n`
if and only if every component under `eval T ω n j` is a conflation of `E`. -/
@[simp]
theorem componentwiseExact_conflation_iff (S : ShortComplex (NFoldFactorization T ω n)) :
    (componentwiseExact E T ω n).Conflation S ↔
      ∀ j : Fin n, E.Conflation (S.map (eval T ω n j)) := Iff.rfl

/-- A morphism in `NFoldFactorization T ω n` is an inflation of `componentwiseExact E T ω n` if
and only if every component `i.f j` is an inflation of `E`. -/
@[simp]
theorem componentwiseExact_isInflation_iff {X Y : NFoldFactorization T ω n} (i : X ⟶ Y) :
    (componentwiseExact E T ω n).IsInflation i ↔ ∀ j : Fin n, E.IsInflation (i.f j) :=
  componentwiseConflationClass_isInflation_iff E T ω n i

/-- A morphism in `NFoldFactorization T ω n` is a deflation of `componentwiseExact E T ω n` if
and only if every component `p.f j` is a deflation of `E`. -/
@[simp]
theorem componentwiseExact_isDeflation_iff {Y Z : NFoldFactorization T ω n} (p : Y ⟶ Z) :
    (componentwiseExact E T ω n).IsDeflation p ↔ ∀ j : Fin n, E.IsDeflation (p.f j) :=
  componentwiseConflationClass_isDeflation_iff E T ω n p

/-- Each component projection functor `eval T ω n j` is conflation-exact from
`componentwiseExact E T ω n` to `E`. -/
theorem isConflationExact_eval (j : Fin n) :
    (componentwiseExact E T ω n).IsConflationExact E (eval T ω n j) := ⟨fun hS ↦ hS j⟩

end ComponentwiseExact

/-! ### Exact-category biproduct helpers -/

section ExactBiproductHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- In an exact category `(C, E)`, if `p : P ⟶ X` is a deflation and `q : Q ⟶ X` is any morphism,
then `biprod.desc p q : P ⊞ Q ⟶ X` is a deflation. -/
theorem isDeflation_biprod_desc_of_left (E : TauCeti.ExactStructure C)
    {P Q X : C} {p : P ⟶ X} (hp : E.IsDeflation p) (q : Q ⟶ X) :
    E.IsDeflation (biprod.desc p q) := by
  have h1 : E.IsDeflation (biprod.map p (𝟙 Q)) := E.isDeflation_biprod_id hp Q
  have h2 : E.IsDeflation (biprod.desc (𝟙 X) q) :=
    E.isDeflation_of_split_isDeflation
      (TauCeti.ExactStructure.split_isDeflation_biprod_desc_id_left q)
  have hfac : biprod.desc p q = biprod.map p (𝟙 Q) ≫ biprod.desc (𝟙 X) q := by
    apply biprod.hom_ext' <;> simp
  rw [hfac]; exact E.isDeflation_comp _ _ h1 h2

/-- In an exact category `(C, E)`, if `i : X ⟶ I` is an inflation and `g : X ⟶ J` is any morphism,
then `biprod.lift i g : X ⟶ I ⊞ J` is an inflation. -/
theorem isInflation_biprod_lift_of_left (E : TauCeti.ExactStructure C)
    {X I J : C} {i : X ⟶ I} (hi : E.IsInflation i) (g : X ⟶ J) :
    E.IsInflation (biprod.lift i g) := by
  have h1 : E.IsInflation (biprod.lift (𝟙 X) g) :=
    E.isInflation_of_split_isInflation
      (TauCeti.ExactStructure.split_isInflation_biprod_lift_id_left g)
  have h2 : E.IsInflation (biprod.map i (𝟙 J)) := E.isInflation_biprod_id hi J
  have hfac : biprod.lift i g = biprod.lift (𝟙 X) g ≫ biprod.map i (𝟙 J) := by
    apply biprod.hom_ext <;> simp
  rw [hfac]; exact E.isInflation_comp _ _ h1 h2

private noncomputable def biproductSplitIso {n : ℕ} [HasFiniteBiproducts C]
    (P : Fin n → C) (k : Fin n) :
    (⨁ P) ≅ P k ⊞ (⨁ Subtype.restrict (fun s : Fin n ↦ s ≠ k) P) where
  hom := biprod.lift (biproduct.π P k) (biproduct.toSubtype P (fun s ↦ s ≠ k))
  inv := biprod.desc (biproduct.ι P k) (biproduct.fromSubtype P (fun s ↦ s ≠ k))
  hom_inv_id := by
    apply biproduct.hom_ext'; intro s
    by_cases h : s = k
    · subst h; simp
    · simp [h]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- In an exact category `(C, E)` with finite biproducts, a morphism `biproduct.desc f : ⨁ P ⟶ X`
out of a `Fin n`-indexed biproduct is a deflation whenever some component `f k` is a deflation. -/
theorem isDeflation_biproduct_desc_of_mem (E : TauCeti.ExactStructure C)
    [HasFiniteBiproducts C] {n : ℕ} {P : Fin n → C} {X : C}
    (f : ∀ s : Fin n, P s ⟶ X) (k : Fin n) (hk : E.IsDeflation (f k)) :
    E.IsDeflation (biproduct.desc f) := by
  let e := biproductSplitIso P k
  let q : (⨁ Subtype.restrict (fun s : Fin n ↦ s ≠ k) P) ⟶ X :=
    biproduct.fromSubtype P (fun s ↦ s ≠ k) ≫ biproduct.desc f
  have hfac : biproduct.desc f = e.hom ≫ biprod.desc (f k) q := by
    apply biproduct.hom_ext'; intro s
    by_cases h : s = k
    · subst h; simp [e, biproductSplitIso, q]
    · simp [e, biproductSplitIso, q, h]
  rw [hfac]
  change E.deflations (e.hom ≫ biprod.desc (f k) q)
  rw [E.deflations.cancel_left_of_respectsIso]
  exact isDeflation_biprod_desc_of_left E hk q

/-- In an exact category `(C, E)` with finite biproducts, a morphism `biproduct.lift f : X ⟶ ⨁ I`
into a `Fin n`-indexed biproduct is an inflation whenever some component `f k` is an inflation. -/
theorem isInflation_biproduct_lift_of_mem (E : TauCeti.ExactStructure C)
    [HasFiniteBiproducts C] {n : ℕ} {X : C} {I : Fin n → C}
    (f : ∀ s : Fin n, X ⟶ I s) (k : Fin n) (hk : E.IsInflation (f k)) :
    E.IsInflation (biproduct.lift f) := by
  let e := biproductSplitIso I k
  let g : X ⟶ (⨁ Subtype.restrict (fun s : Fin n ↦ s ≠ k) I) :=
    biproduct.lift f ≫ biproduct.toSubtype I (fun s ↦ s ≠ k)
  have hfac : biproduct.lift f = biprod.lift (f k) g ≫ e.inv := by
    apply biproduct.hom_ext; intro s
    by_cases h : s = k
    · subst h; simp [e, biproductSplitIso, g]
    · simp [e, biproductSplitIso, g, h, Ne.symm h]
  rw [hfac]
  change E.inflations (biprod.lift (f k) g ≫ e.inv)
  rw [E.inflations.cancel_right_of_respectsIso]
  exact isInflation_biprod_lift_of_left E hk g

end ExactBiproductHelpers

/-! ### Equivalence of identity deflation/inflation axioms with `IsDeflation (𝟙 0)` -/

section ZeroIdentityAxiom

open ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

private lemma isPullback_zero_id_zero (X : C) :
    IsPullback (0 : X ⟶ (0 : C)) (𝟙 X) (𝟙 (0 : C)) (0 : X ⟶ (0 : C)) :=
  IsPullback.of_isLimit <| PullbackCone.IsLimit.mk (by simp)
    (fun s ↦ s.snd)
    (fun s ↦ (isZero_zero C).eq_of_tgt _ _)
    (fun s ↦ Category.comp_id s.snd)
    (fun s m _ hm₂ ↦ (Category.comp_id m).symm.trans hm₂)

private lemma isPushout_zero_id_zero (X : C) :
    IsPushout (0 : (0 : C) ⟶ X) (𝟙 (0 : C)) (𝟙 X) (0 : (0 : C) ⟶ X) :=
  IsPushout.of_isColimit <| PushoutCocone.IsColimit.mk (by simp)
    (fun s ↦ s.inl)
    (fun s ↦ Category.id_comp s.inl)
    (fun s ↦ (isZero_zero C).eq_of_src _ _)
    (fun s m hm₁ _ ↦ (Category.id_comp m).symm.trans hm₁)

/-- For a conflation class whose deflations are stable under base change and whose inflations are
stable under cobase change, every identity morphism is both a deflation and an inflation if and
only if the identity morphism of the zero object is a deflation. -/
theorem isDeflation_and_isInflation_id_iff_id_zero (E : TauCeti.ConflationClass C)
    [E.deflations.IsStableUnderBaseChange] [E.inflations.IsStableUnderCobaseChange] :
    ((∀ X : C, E.IsDeflation (𝟙 X)) ∧ (∀ X : C, E.IsInflation (𝟙 X))) ↔
      E.IsDeflation (𝟙 (0 : C)) := by
  refine ⟨fun h ↦ h.1 (0 : C), fun h0 ↦ ⟨fun X ↦ ?_, fun X ↦ ?_⟩⟩
  · exact E.deflations.of_isPullback (isPullback_zero_id_zero X) h0
  · let S₀ : ShortComplex C := ShortComplex.mk (𝟙 (0 : C)) (𝟙 (0 : C))
      ((isZero_zero C).eq_of_src _ _)
    have hKCP : TauCeti.IsKernelCokernelPair S₀ :=
      TauCeti.IsKernelCokernelPair.of_isIso_g_of_isZero S₀ (isZero_zero C)
    have hi0 : E.IsInflation (𝟙 (0 : C)) :=
      E.isInflation_f (E.conflation_of_isKernelCokernelPair_of_isDeflation hKCP h0)
    exact E.inflations.of_isPushout (isPushout_zero_id_zero X) hi0

/-- Constructs a Quillen exact structure on an additive category from a conflation class `E` whose
zero-object identity `𝟙 (0 : C)` is a deflation, together with closure of inflations and deflations
under composition, pushouts of inflations, and pullbacks of deflations. -/
def exactStructureOfIsDeflationIdZero [HasBinaryBiproducts C] (E : TauCeti.ConflationClass C)
    (h0 : E.IsDeflation (𝟙 (0 : C)))
    (hInflComp : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
      E.IsInflation i → E.IsInflation j → E.IsInflation (i ≫ j))
    (hDeflComp : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
      E.IsDeflation p → E.IsDeflation q → E.IsDeflation (p ≫ q))
    (hPushout : E.inflations.HasPushouts)
    (hCobase : E.inflations.IsStableUnderCobaseChange)
    (hPullback : E.deflations.HasPullbacks)
    (hBase : E.deflations.IsStableUnderBaseChange) :
    TauCeti.ExactStructure C where
  toConflationClass := E
  isInflation_id := by
    have := hBase; have := hCobase
    exact ((isDeflation_and_isInflation_id_iff_id_zero E).2 h0).2
  isDeflation_id := by
    have := hBase; have := hCobase
    exact ((isDeflation_and_isInflation_id_iff_id_zero E).2 h0).1
  isInflation_comp := hInflComp
  isDeflation_comp := hDeflComp
  hasPushouts_inflations := hPushout
  isStableUnderCobaseChange_inflations := hCobase
  hasPullbacks_deflations := hPullback
  isStableUnderBaseChange_deflations := hBase

/-- A short complex is a conflation of `exactStructureOfIsDeflationIdZero` if and only if it is a
conflation of the underlying `ConflationClass`. -/
@[simp]
theorem exactStructureOfIsDeflationIdZero_conflation_iff [HasBinaryBiproducts C]
    (E : TauCeti.ConflationClass C) (h0 : E.IsDeflation (𝟙 (0 : C)))
    (hInflComp : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
      E.IsInflation i → E.IsInflation j → E.IsInflation (i ≫ j))
    (hDeflComp : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
      E.IsDeflation p → E.IsDeflation q → E.IsDeflation (p ≫ q))
    (hPushout : E.inflations.HasPushouts) (hCobase : E.inflations.IsStableUnderCobaseChange)
    (hPullback : E.deflations.HasPullbacks) (hBase : E.deflations.IsStableUnderBaseChange)
    (S : ShortComplex C) :
    (exactStructureOfIsDeflationIdZero E h0 hInflComp hDeflComp hPushout hCobase
      hPullback hBase).Conflation S ↔ E.Conflation S := Iff.rfl

end ZeroIdentityAxiom

end NFoldFactorization

end Papers.arxiv_2511_21379
