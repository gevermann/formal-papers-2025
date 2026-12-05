module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Papers.arxiv_2512_19322.CochainEmbedding

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Tri-dendriform Cohomology Map, Quotient Complex, and Long Exact Sequence

Let $R$ be a commutative ring, $(A, \ast, \bullet)$ a commutative triassociative algebra
(`C : RotaBaxter.ComTriAlgebra R A`), $(B, \prec, \succ, \cdot)$ a Loday–Ronco tri-dendriform
algebra (`T : TridendriformAlgebra R B`), and $N$ an $R$-module equipped with a tri-dendriform
$B$-bimodule structure `M : Bimodule T N`. Building on the cochain map $\Psi^\bullet$
(`cochainEmbed`) of `Papers.arxiv_2512_19322.CochainEmbedding`, this module formalizes the
cohomology map of Theorem 6 (Section III) and the entirety of Corollary 7 (Section III) of
H. Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*
(`arXiv:2512.19322v1`), all under standard Lean axioms:

1. **Categorical cochain morphism and cohomology map (Section III, Theorem 6)**: upgrades
   `cochainEmbed C (T := T) N` to a cochain-complex morphism
   `cochainEmbedComplexHom C M` from `triCochainComplex M` to
   `(tensorBimodule C M).hochschildCochainComplex`, proves monomorphism degreewise and globally
   whenever `cochainEmbed` is injective (in particular on `FreeComTriAlgebra.comTriAlgebra R X`),
   defines the induced cohomology map `cochainEmbedCohomologyMap C M n`, and verifies its explicit
   action on tri-dendriform cocycle classes `triCohomologyMk M n g`.
2. **Quotient cochain complex $Q^\bullet$ (Corollary 7)**: constructs the subcomplex
   `embeddedCochains C (T := T) N n` ($\mathrm{im}\,\Psi^n$), proves stability under the
   Hochschild coboundary of `tensorBimodule C M`, defines the quotient modules `QuotientCochain`,
   projection `quotientCochainProj`, induced differential `quotientCoboundary`, categorical
   complex `quotientCochainComplex C M`, quotient cohomology `quotientCohomology C M n`, and
   epimorphic complex projection `quotientCochainComplexProj C M`.
3. **Short exact sequence of complexes and long exact sequence in cohomology (Corollary 7)**:
   assembles `cochainShortComplex C M`, proves unconditional middle exactness, proves
   `ShortExact` whenever `cochainEmbed` is injective (and unconditionally for
   `FreeComTriAlgebra.comTriAlgebra R X` with `[Nonempty X]`), defines the connecting homomorphism
   `connectingCohomologyMap`, establishes exactness at every joint and the 6-term
   `ComposableArrows (ModuleCat R) 5` sequence, and proves degree-$0$ non-vacuity and boundary
   results (`isZero_triCohomology_zero`, `mono_free_cochainEmbedCohomologyMap_one`,
   `isIso_quotientCohomologyMap_zero`).

## Main declarations

- `Papers.«arxiv-2512.19322».cochainEmbedComplexHom`,
  `Papers.«arxiv-2512.19322».cochainEmbedComplexHom_f`,
  `Papers.«arxiv-2512.19322».mono_cochainEmbedComplexHom_of_injective`,
  `Papers.«arxiv-2512.19322».instMonoFreeCochainEmbedComplexHom`,
  `Papers.«arxiv-2512.19322».cochainEmbedCohomologyMap`,
  `Papers.«arxiv-2512.19322».cochainEmbedCohomologyMap_triCohomologyMk`: categorical cochain
  morphism $\Psi^\bullet$, monomorphism on free commutative triassociative algebras, and induced
  map on cohomology sending cocycle classes to Hochschild cocycle classes.
- `Papers.«arxiv-2512.19322».embeddedCochains`,
  `Papers.«arxiv-2512.19322».QuotientCochain`,
  `Papers.«arxiv-2512.19322».quotientCochainProj`,
  `Papers.«arxiv-2512.19322».quotientCoboundary`,
  `Papers.«arxiv-2512.19322».quotientCochainComplex`,
  `Papers.«arxiv-2512.19322».quotientCohomology`,
  `Papers.«arxiv-2512.19322».quotientCochainComplexProj`,
  `Papers.«arxiv-2512.19322».quotientCohomologyMap`: the quotient cochain complex
  $Q^\bullet = C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N) / \mathrm{im}\,\Psi^\bullet$
  and its cohomology.
- `Papers.«arxiv-2512.19322».cochainShortComplex`,
  `Papers.«arxiv-2512.19322».cochainShortComplex_exact`,
  `Papers.«arxiv-2512.19322».cochainShortComplex_shortExact_of_injective`,
  `Papers.«arxiv-2512.19322».freeCochainShortComplex_shortExact`,
  `Papers.«arxiv-2512.19322».connectingCohomologyMap`,
  `Papers.«arxiv-2512.19322».freeConnectingCohomologyMap`,
  `Papers.«arxiv-2512.19322».freeCochainShortComplex_homology_exact₁`,
  `Papers.«arxiv-2512.19322».freeCochainShortComplex_homology_exact₂`,
  `Papers.«arxiv-2512.19322».freeCochainShortComplex_homology_exact₃`,
  `Papers.«arxiv-2512.19322».freeCochainShortComplex_composableArrows₅_exact`,
  `Papers.«arxiv-2512.19322».isZero_triCohomology_zero`,
  `Papers.«arxiv-2512.19322».mono_free_cochainEmbedCohomologyMap_one`,
  `Papers.«arxiv-2512.19322».isIso_quotientCohomologyMap_zero`: short exact sequence of cochain
  complexes, connecting homomorphisms, long exact sequence in cohomology, and degree-$0$/$1$
  properties.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`):
  - Section III, Theorem 6 (lines 360–366): `cochainEmbedComplexHom`,
    `instMonoFreeCochainEmbedComplexHom`, `cochainEmbedCohomologyMap`,
    `cochainEmbedCohomologyMap_triCohomologyMk`.
  - Section III, Corollary 7 (lines 1045–1064): `embeddedCochains`, `QuotientCochain`,
    `quotientCochainProj`, `quotientCoboundary`, `quotientCochainComplex`, `quotientCohomology`,
    `quotientCochainComplexProj`, `quotientCohomologyMap`, `cochainShortComplex`,
    `freeCochainShortComplex_shortExact`, `connectingCohomologyMap`,
    `freeConnectingCohomologyMap`, `freeCochainShortComplex_homology_exact₁`,
    `freeCochainShortComplex_homology_exact₂`, `freeCochainShortComplex_homology_exact₃`,
    `freeCochainShortComplex_composableArrows₅_exact`, `isZero_triCohomology_zero`,
    `mono_free_cochainEmbedCohomologyMap_one`, `isIso_quotientCohomologyMap_zero`.
-/

public section

namespace Papers.arxiv_2512_19322

open CategoryTheory
open scoped TensorProduct
open RotaBaxter TridendriformAlgebra

/-! ### 1. Categorical cochain morphism $\Psi^\bullet$ and cohomology map -/

section CochainEmbedComplexHom

universe u v

variable {R : Type u} [CommRing R]
variable {A B N : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- Chain-map commutativity square intertwining `triCochainComplex M` and
`(tensorBimodule C M).hochschildCochainComplex` via `cochainEmbed C (T := T) N`. -/
theorem cochainEmbedComplexHom_comm (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    ((triCochainComplexXIso M n).hom ≫
        ModuleCat.ofHom (cochainEmbed C (T := T) N n) ≫
        ((tensorBimodule C M).hochschildCochainComplexXIso n).inv) ≫
        (tensorBimodule C M).hochschildCochainComplex.d n (n + 1) =
      (triCochainComplex M).d n (n + 1) ≫
        ((triCochainComplexXIso M (n + 1)).hom ≫
          ModuleCat.ofHom (cochainEmbed C (T := T) N (n + 1)) ≫
          ((tensorBimodule C M).hochschildCochainComplexXIso (n + 1)).inv) := by
  have hd :
      ((tensorBimodule C M).hochschildCochainComplexXIso n).inv ≫
          (tensorBimodule C M).hochschildCochainComplex.d n (n + 1) =
        ModuleCat.ofHom ((tensorBimodule C M).hochschildCoboundary n) ≫
          ((tensorBimodule C M).hochschildCochainComplexXIso (n + 1)).inv :=
    (Iso.eq_comp_inv _).2
      (by rw [Category.assoc, (tensorBimodule C M).hochschildCochainComplex_d n,
        Iso.inv_hom_id_assoc])
  have hcomm :
      ModuleCat.ofHom (cochainEmbed C (T := T) N n) ≫
          ModuleCat.ofHom ((tensorBimodule C M).hochschildCoboundary n) =
        ModuleCat.ofHom (coboundary M n) ≫
          ModuleCat.ofHom (cochainEmbed C (T := T) N (n + 1)) := by
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, hochschildCoboundary_comp_cochainEmbed]
  rw [Category.assoc, Category.assoc, hd, ← Category.assoc (ModuleCat.ofHom _), hcomm]
  simp only [Category.assoc, ← triCochainComplex_d_assoc M n]

/-- The categorical cochain-complex morphism
$\Psi^\bullet : C^\bullet_{\mathrm{tri}}(B, N) \longrightarrow
C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N)$
induced by `cochainEmbed` and `hochschildCoboundary_comp_cochainEmbed`. -/
noncomputable def cochainEmbedComplexHom (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    triCochainComplex M ⟶ (tensorBimodule C M).hochschildCochainComplex :=
  CochainComplex.ofHom
    (fun n ↦
      (triCochainComplexXIso M n).hom ≫
        ModuleCat.ofHom (cochainEmbed C (T := T) N n) ≫
        ((tensorBimodule C M).hochschildCochainComplexXIso n).inv)
    (cochainEmbedComplexHom_comm C M)

theorem cochainEmbedComplexHom_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    cochainEmbedComplexHom C M =
      CochainComplex.ofHom
        (fun n ↦
          (triCochainComplexXIso M n).hom ≫
            ModuleCat.ofHom (cochainEmbed C (T := T) N n) ≫
            ((tensorBimodule C M).hochschildCochainComplexXIso n).inv)
        (cochainEmbedComplexHom_comm C M) := by
  rfl

/-- Degree-$n$ component of `cochainEmbedComplexHom C M` conjugated by the canonical object
identifications `triCochainComplexXIso` and `hochschildCochainComplexXIso`. -/
@[simp]
theorem cochainEmbedComplexHom_f (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    (cochainEmbedComplexHom C M).f n =
      (triCochainComplexXIso M n).hom ≫
        ModuleCat.ofHom (cochainEmbed C (T := T) N n) ≫
        ((tensorBimodule C M).hochschildCochainComplexXIso n).inv := by
  rfl

/-- Elementwise compatibility of `(cochainEmbedComplexHom C M).f n` with `cochainEmbed`. -/
theorem hochschildCochainComplexXIso_hom_cochainEmbedComplexHom_f (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : (triCochainComplex M).X n) :
    ((tensorBimodule C M).hochschildCochainComplexXIso n).hom
        ((cochainEmbedComplexHom C M).f n g) =
      cochainEmbed C (T := T) N n ((triCochainComplexXIso M n).hom g) := by
  rw [← ModuleCat.comp_apply, cochainEmbedComplexHom_f, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ModuleCat.comp_apply, ModuleCat.ofHom_apply]

/-- When `cochainEmbed C N n` is injective, the degree-$n$ component of `cochainEmbedComplexHom`
is a monomorphism in `ModuleCat R`. -/
theorem mono_cochainEmbedComplexHom_f_of_injective (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (hinj : Function.Injective (cochainEmbed C (T := T) N n)) :
    Mono ((cochainEmbedComplexHom C M).f n) := by
  rw [cochainEmbedComplexHom_f]
  have : Mono (ModuleCat.ofHom (cochainEmbed C (T := T) N n)) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  infer_instance

/-- When `cochainEmbed C N n` is injective in every degree, `cochainEmbedComplexHom C M` is a
monomorphism in `CochainComplex (ModuleCat R) ℕ`. -/
theorem mono_cochainEmbedComplexHom_of_injective (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hinj : ∀ n : ℕ, Function.Injective (cochainEmbed C (T := T) N n)) :
    Mono (cochainEmbedComplexHom C M) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    mono_cochainEmbedComplexHom_f_of_injective C M (hinj n)

/-- The cohomology morphism
$\Psi^* : H^n_{\mathrm{tri}}(B, N) \longrightarrow HH^n(A \otimes B, A \otimes N)$
induced by `cochainEmbedComplexHom C M` (Section III, Theorem 6). -/
noncomputable def cochainEmbedCohomologyMap (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    triCohomology M n ⟶ (tensorBimodule C M).hochschildCohomology n :=
  HomologicalComplex.homologyMap (cochainEmbedComplexHom C M) n

theorem cochainEmbedCohomologyMap_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    cochainEmbedCohomologyMap C M n =
      HomologicalComplex.homologyMap (cochainEmbedComplexHom C M) n := by
  rfl

/-- `cochainEmbedCohomologyMap C M n` sends the cohomology class of every tri-dendriform cocycle
`g : triCocycles M n` to the Hochschild cohomology class of `cochainEmbed C N n g`. -/
@[simp]
theorem cochainEmbedCohomologyMap_triCohomologyMk (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ} (g : triCocycles M n) :
    (cochainEmbedCohomologyMap C M n).hom (triCohomologyMk M n g) =
      (tensorBimodule C M).hochschildCohomologyMk n
        ⟨cochainEmbed C (T := T) N n g.1, cochainEmbed_mem_hochschildCocycles C M g.2⟩ := by
  have hg₀ : (triCochainComplex M).d n (n + 1) ((triCochainComplexXIso M n).inv g.1) = 0 := by
    rw [(triCochainComplex M).moduleCat_d_inv_eq_zero_iff (coboundary M) (triCochainComplex_d M)]
    exact (mem_triCocycles_iff M).mp g.2
  let z : (triCochainComplex M).cycles n :=
    (triCochainComplex M).moduleCatCyclesMk ((triCochainComplexXIso M n).inv g.1) (n + 1)
      (CochainComplex.next ℕ n) hg₀
  have hz : (triCochainComplexXIso M n).hom ((triCochainComplex M).iCycles n z) = g.1 := by
    simp [z]
  have hL :
      ((tensorBimodule C M).hochschildCochainComplexXIso n).hom
          ((tensorBimodule C M).hochschildCochainComplex.iCycles n
            (HomologicalComplex.cyclesMap (cochainEmbedComplexHom C M) n z)) =
        cochainEmbed C (T := T) N n g.1 := by
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      hochschildCochainComplexXIso_hom_cochainEmbedComplexHom_f, hz]
  rw [triCohomologyMk_eq_homologyπ M g z hz, cochainEmbedCohomologyMap_def]
  change (HomologicalComplex.homologyMap (cochainEmbedComplexHom C M) n)
      ((triCochainComplex M).homologyπ n z) = _
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    (tensorBimodule C M).hochschildCohomologyMk_eq_homologyπ _ _ hL]

end CochainEmbedComplexHom

section FreeCochainEmbedComplexHom

universe u w

variable {R : Type u} [CommRing R] {X : Type w}
variable {B N : Type (max u w)} [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]

/-- On `FreeComTriAlgebra.comTriAlgebra R X`, an embedding `f : Fin n ↪ X` yields a degree-$n$
monomorphism `(cochainEmbedComplexHom _ M).f n`. -/
theorem mono_free_cochainEmbedComplexHom_f_of_embedding {T : TridendriformAlgebra R B}
    (M : Bimodule T N) {n : ℕ} (f : Fin n ↪ X) :
    Mono ((cochainEmbedComplexHom (FreeComTriAlgebra.comTriAlgebra R X) M).f n) :=
  mono_cochainEmbedComplexHom_f_of_injective (FreeComTriAlgebra.comTriAlgebra R X) M
    (cochainEmbed_free_injective_of_embedding f)

/-- Over any nonempty generator type `X`, the degree-$n$ component of `cochainEmbedComplexHom`
for `FreeComTriAlgebra.comTriAlgebra R X` is a monomorphism in `ModuleCat R`. -/
instance instMonoFreeCochainEmbedComplexHomF [Nonempty X] {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    Mono ((cochainEmbedComplexHom (FreeComTriAlgebra.comTriAlgebra R X) M).f n) :=
  mono_cochainEmbedComplexHom_f_of_injective (FreeComTriAlgebra.comTriAlgebra R X) M
    (cochainEmbed_free_injective n)

/-- Over any nonempty generator type `X`, `cochainEmbedComplexHom` for
`FreeComTriAlgebra.comTriAlgebra R X` is a monomorphism of cochain complexes. -/
instance instMonoFreeCochainEmbedComplexHom [Nonempty X] {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    Mono (cochainEmbedComplexHom (FreeComTriAlgebra.comTriAlgebra R X) M) :=
  mono_cochainEmbedComplexHom_of_injective (FreeComTriAlgebra.comTriAlgebra R X) M
    cochainEmbed_free_injective

end FreeCochainEmbedComplexHom

/-! ### 2. Quotient cochain complex $Q^\bullet$ and its cohomology -/

section QuotientCochains

universe u

variable {R : Type u} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The submodule $\mathrm{im}\,\Psi^n \le C^n_{\mathrm{Hoch}}(A \otimes B, A \otimes N)$ of
degree-$n$ Hochschild cochains lying in the image of `cochainEmbed`. -/
noncomputable def embeddedCochains (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)) :=
  LinearMap.range (cochainEmbed C (T := T) N n)

theorem embeddedCochains_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    embeddedCochains C (T := T) N n = LinearMap.range (cochainEmbed C (T := T) N n) := by
  rfl

/-- A Hochschild cochain belongs to `embeddedCochains C N n` if and only if it is in the image of
`cochainEmbed C N n`. -/
@[simp, grind =]
theorem mem_embeddedCochains_iff (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)} :
    φ ∈ embeddedCochains C (T := T) N n ↔
      ∃ g : Cochain R B N n, cochainEmbed C (T := T) N n g = φ :=
  LinearMap.mem_range

/-- In degree $0$, `embeddedCochains C N 0 = ⊥` because `cochainEmbed C N 0 = 0`. -/
@[simp]
theorem embeddedCochains_zero (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] :
    embeddedCochains C (T := T) N 0 = ⊥ := by
  rw [embeddedCochains_def, cochainEmbed_zero, LinearMap.range_zero]

/-- Degree-$n$ module $Q^n = C^n_{\mathrm{Hoch}}(A \otimes B, A \otimes N) / \mathrm{im}\,\Psi^n$
of the quotient cochain complex (Corollary 7). -/
abbrev QuotientCochain (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) : Type _ :=
  MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N) ⧸
    embeddedCochains C (T := T) N n

/-- Canonical quotient projection $C^n_{\mathrm{Hoch}}(A \otimes B, A \otimes N) \to_R Q^n$. -/
noncomputable def quotientCochainProj (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N) →ₗ[R]
      QuotientCochain C (T := T) N n :=
  (embeddedCochains C (T := T) N n).mkQ

theorem quotientCochainProj_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    quotientCochainProj C (T := T) N n = (embeddedCochains C (T := T) N n).mkQ := by
  rfl

/-- `quotientCochainProj C N n` is surjective. -/
theorem quotientCochainProj_surjective (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    Function.Surjective (quotientCochainProj C (T := T) N n) :=
  Submodule.mkQ_surjective _

/-- The kernel of `quotientCochainProj C N n` is `embeddedCochains C N n`. -/
@[simp]
theorem ker_quotientCochainProj (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    LinearMap.ker (quotientCochainProj C (T := T) N n) = embeddedCochains C (T := T) N n :=
  Submodule.ker_mkQ _

/-- A Hochschild cochain maps to zero under `quotientCochainProj` if and only if it lies in
`embeddedCochains`. -/
@[simp]
theorem quotientCochainProj_eq_zero_iff (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)} :
    quotientCochainProj C (T := T) N n φ = 0 ↔ φ ∈ embeddedCochains C (T := T) N n := by
  rw [← LinearMap.mem_ker, ker_quotientCochainProj]

/-- `quotientCochainProj` annihilates `cochainEmbed` pointwise. -/
@[simp]
theorem quotientCochainProj_cochainEmbed (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ} (g : Cochain R B N n) :
    quotientCochainProj C (T := T) N n (cochainEmbed C (T := T) N n g) = 0 :=
  (quotientCochainProj_eq_zero_iff C).mpr ⟨g, rfl⟩

/-- `quotientCochainProj C N n ∘ₗ cochainEmbed C N n = 0`. -/
@[simp]
theorem quotientCochainProj_comp_cochainEmbed (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    quotientCochainProj C (T := T) N n ∘ₗ cochainEmbed C (T := T) N n = 0 :=
  LinearMap.ext (quotientCochainProj_cochainEmbed C)

/-- Exactness of $C^n_{\mathrm{tri}}(B, N) \xrightarrow{\Psi^n} C^n_{\mathrm{Hoch}}(A \otimes B,
A \otimes N) \xrightarrow{\pi^n} Q^n$. -/
theorem exact_cochainEmbed_quotientCochainProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    Function.Exact (cochainEmbed C (T := T) N n) (quotientCochainProj C (T := T) N n) := by
  rw [LinearMap.exact_iff, ker_quotientCochainProj, embeddedCochains_def]

end QuotientCochains

section QuotientComplex

universe u

variable {R : Type u} [CommRing R]
variable {A B N : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- The Hochschild coboundary of `tensorBimodule C M` maps `embeddedCochains C N n` into
`embeddedCochains C N (n + 1)`. -/
theorem hochschildCoboundary_mem_embeddedCochains (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)}
    (hφ : φ ∈ embeddedCochains C (T := T) N n) :
    (tensorBimodule C M).hochschildCoboundary n φ ∈ embeddedCochains C (T := T) N (n + 1) := by
  rcases (mem_embeddedCochains_iff C).mp hφ with ⟨g, rfl⟩
  exact (mem_embeddedCochains_iff C).mpr
    ⟨coboundary M n g, (hochschildCoboundary_cochainEmbed C M n g).symm⟩

/-- Submodule inclusion `embeddedCochains C N n ≤ comap δ_HH (embeddedCochains C N (n + 1))`. -/
theorem embeddedCochains_le_comap_hochschildCoboundary (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    embeddedCochains C (T := T) N n ≤
      (embeddedCochains C (T := T) N (n + 1)).comap
        ((tensorBimodule C M).hochschildCoboundary n) :=
  fun _ hφ ↦ hochschildCoboundary_mem_embeddedCochains C M hφ

/-- The induced coboundary differential $\delta_Q^n : Q^n \to_R Q^{n+1}$ on the quotient cochain
modules. -/
noncomputable def quotientCoboundary (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    QuotientCochain C (T := T) N n →ₗ[R] QuotientCochain C (T := T) N (n + 1) :=
  Submodule.mapQ (embeddedCochains C (T := T) N n) (embeddedCochains C (T := T) N (n + 1))
    ((tensorBimodule C M).hochschildCoboundary n)
    (embeddedCochains_le_comap_hochschildCoboundary C M n)

theorem quotientCoboundary_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    quotientCoboundary C M n =
      Submodule.mapQ (embeddedCochains C (T := T) N n) (embeddedCochains C (T := T) N (n + 1))
        ((tensorBimodule C M).hochschildCoboundary n)
        (embeddedCochains_le_comap_hochschildCoboundary C M n) := by
  rfl

/-- `quotientCoboundary` commutes with `quotientCochainProj` on elements. -/
@[simp]
theorem quotientCoboundary_quotientCochainProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)) :
    quotientCoboundary C M n (quotientCochainProj C (T := T) N n φ) =
      quotientCochainProj C (T := T) N (n + 1)
        ((tensorBimodule C M).hochschildCoboundary n φ) := by
  rw [quotientCoboundary_def, quotientCochainProj_def]
  exact Submodule.mapQ_apply _ _ _ φ

/-- `quotientCoboundary C M n ∘ₗ quotientCochainProj C N n =
quotientCochainProj C N (n + 1) ∘ₗ (tensorBimodule C M).hochschildCoboundary n`. -/
theorem quotientCoboundary_comp_quotientCochainProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    quotientCoboundary C M n ∘ₗ quotientCochainProj C (T := T) N n =
      quotientCochainProj C (T := T) N (n + 1) ∘ₗ (tensorBimodule C M).hochschildCoboundary n :=
  LinearMap.ext (quotientCoboundary_quotientCochainProj C M n)

/-- The quotient coboundary squares to zero: $\delta_Q^{n+1}(\delta_Q^n q) = 0$. -/
@[simp]
theorem quotientCoboundary_quotientCoboundary (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (q : QuotientCochain C (T := T) N n) :
    quotientCoboundary C M (n + 1) (quotientCoboundary C M n q) = 0 := by
  obtain ⟨φ, rfl⟩ := quotientCochainProj_surjective C (T := T) N n q
  rw [quotientCoboundary_quotientCochainProj, quotientCoboundary_quotientCochainProj,
    (tensorBimodule C M).hochschildCoboundary_hochschildCoboundary, map_zero]

/-- Linear-map composition form of `quotientCoboundary_quotientCoboundary`. -/
@[simp]
theorem quotientCoboundary_comp_quotientCoboundary (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    quotientCoboundary C M (n + 1) ∘ₗ quotientCoboundary C M n = 0 :=
  LinearMap.ext (quotientCoboundary_quotientCoboundary C M n)

/-- The categorical quotient cochain complex
$Q^\bullet = C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N) / \mathrm{im}\,\Psi^\bullet$
in `CochainComplex (ModuleCat R) ℕ` (Corollary 7). -/
noncomputable def quotientCochainComplex (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (QuotientCochain C (T := T) N n))
    (fun n ↦ ModuleCat.ofHom (quotientCoboundary C M n))
    fun n ↦ ModuleCat.hom_ext (quotientCoboundary_comp_quotientCoboundary C M n)

/-- Canonical identification of the degree-$n$ object of `quotientCochainComplex C M` with
`ModuleCat.of R (QuotientCochain C N n)`. -/
noncomputable def quotientCochainComplexXIso (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (quotientCochainComplex C M).X n ≅ ModuleCat.of R (QuotientCochain C (T := T) N n) :=
  Iso.refl _

/-- Under `quotientCochainComplexXIso`, the differential $d^n : Q^n \to Q^{n+1}$ of
`quotientCochainComplex C M` is `ModuleCat.ofHom (quotientCoboundary C M n)`. -/
@[reassoc, elementwise]
theorem quotientCochainComplex_d (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    (quotientCochainComplex C M).d n (n + 1) ≫ (quotientCochainComplexXIso C M (n + 1)).hom =
      (quotientCochainComplexXIso C M n).hom ≫ ModuleCat.ofHom (quotientCoboundary C M n) := by
  simp [quotientCochainComplex, quotientCochainComplexXIso]

/-- The degree-$n$ cohomology $H^n(Q^\bullet)$ of the quotient cochain complex
`quotientCochainComplex C M` (Corollary 7). -/
noncomputable abbrev quotientCohomology (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) : ModuleCat R :=
  (quotientCochainComplex C M).homology n

/-- Chain-map commutativity square intertwining `(tensorBimodule C M).hochschildCochainComplex`
and `quotientCochainComplex C M` via `quotientCochainProj C (T := T) N`. -/
theorem quotientCochainComplexProj_comm (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (((tensorBimodule C M).hochschildCochainComplexXIso n).hom ≫
        ModuleCat.ofHom (quotientCochainProj C (T := T) N n) ≫
        (quotientCochainComplexXIso C M n).inv) ≫
        (quotientCochainComplex C M).d n (n + 1) =
      (tensorBimodule C M).hochschildCochainComplex.d n (n + 1) ≫
        (((tensorBimodule C M).hochschildCochainComplexXIso (n + 1)).hom ≫
          ModuleCat.ofHom (quotientCochainProj C (T := T) N (n + 1)) ≫
          (quotientCochainComplexXIso C M (n + 1)).inv) := by
  have hd :
      (quotientCochainComplexXIso C M n).inv ≫ (quotientCochainComplex C M).d n (n + 1) =
        ModuleCat.ofHom (quotientCoboundary C M n) ≫
          (quotientCochainComplexXIso C M (n + 1)).inv :=
    (Iso.eq_comp_inv _).2
      (by rw [Category.assoc, quotientCochainComplex_d C M n, Iso.inv_hom_id_assoc])
  have hcomm :
      ModuleCat.ofHom (quotientCochainProj C (T := T) N n) ≫
          ModuleCat.ofHom (quotientCoboundary C M n) =
        ModuleCat.ofHom ((tensorBimodule C M).hochschildCoboundary n) ≫
          ModuleCat.ofHom (quotientCochainProj C (T := T) N (n + 1)) := by
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      quotientCoboundary_comp_quotientCochainProj]
  rw [Category.assoc, Category.assoc, hd, ← Category.assoc (ModuleCat.ofHom _), hcomm]
  simp only [Category.assoc, ← (tensorBimodule C M).hochschildCochainComplex_d_assoc n]

/-- The canonical projection morphism of cochain complexes
$C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N) \longrightarrow Q^\bullet$. -/
noncomputable def quotientCochainComplexProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    (tensorBimodule C M).hochschildCochainComplex ⟶ quotientCochainComplex C M :=
  CochainComplex.ofHom
    (fun n ↦
      ((tensorBimodule C M).hochschildCochainComplexXIso n).hom ≫
        ModuleCat.ofHom (quotientCochainProj C (T := T) N n) ≫
        (quotientCochainComplexXIso C M n).inv)
    (quotientCochainComplexProj_comm C M)

/-- Degree-$n$ component of `quotientCochainComplexProj C M` conjugated by the canonical object
identifications. -/
@[simp]
theorem quotientCochainComplexProj_f (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    (quotientCochainComplexProj C M).f n =
      ((tensorBimodule C M).hochschildCochainComplexXIso n).hom ≫
        ModuleCat.ofHom (quotientCochainProj C (T := T) N n) ≫
        (quotientCochainComplexXIso C M n).inv := by
  rfl

/-- Elementwise compatibility of `(quotientCochainComplexProj C M).f n` with
`quotientCochainProj`. -/
theorem quotientCochainComplexXIso_hom_quotientCochainComplexProj_f (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (φ : (tensorBimodule C M).hochschildCochainComplex.X n) :
    (quotientCochainComplexXIso C M n).hom ((quotientCochainComplexProj C M).f n φ) =
      quotientCochainProj C (T := T) N n
        (((tensorBimodule C M).hochschildCochainComplexXIso n).hom φ) := by
  rw [← ModuleCat.comp_apply, quotientCochainComplexProj_f, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ModuleCat.comp_apply, ModuleCat.ofHom_apply]

/-- Each degree-$n$ component of `quotientCochainComplexProj C M` is an epimorphism in
`ModuleCat R`. -/
instance instEpiQuotientCochainComplexProjF (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    Epi ((quotientCochainComplexProj C M).f n) := by
  rw [quotientCochainComplexProj_f]
  have : Epi (ModuleCat.ofHom (quotientCochainProj C (T := T) N n)) :=
    (ModuleCat.epi_iff_surjective _).mpr (quotientCochainProj_surjective C (T := T) N n)
  infer_instance

/-- The quotient projection `quotientCochainComplexProj C M` is an epimorphism of cochain
complexes. -/
instance instEpiQuotientCochainComplexProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    Epi (quotientCochainComplexProj C M) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦ instEpiQuotientCochainComplexProjF C M n

/-- The cohomology morphism
$HH^n(A \otimes B, A \otimes N) \longrightarrow H^n(Q^\bullet)$
induced by `quotientCochainComplexProj C M` (Corollary 7). -/
noncomputable def quotientCohomologyMap (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    (tensorBimodule C M).hochschildCohomology n ⟶ quotientCohomology C M n :=
  HomologicalComplex.homologyMap (quotientCochainComplexProj C M) n

theorem quotientCohomologyMap_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) :
    quotientCohomologyMap C M n =
      HomologicalComplex.homologyMap (quotientCochainComplexProj C M) n := by
  rfl

end QuotientComplex

/-! ### 3. Short exact sequence of complexes and long exact sequence in cohomology -/

section GeneralLES

universe u v

variable {R : Type u} [CommRing R]
variable {A B N : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- The composite `cochainEmbedComplexHom C M ≫ quotientCochainComplexProj C M` is zero. -/
@[simp, reassoc]
theorem cochainEmbedComplexHom_comp_quotientCochainComplexProj (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    cochainEmbedComplexHom C M ≫ quotientCochainComplexProj C M = 0 := by
  ext n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
    cochainEmbedComplexHom_f, quotientCochainComplexProj_f, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom (cochainEmbed C (T := T) N n)),
    ← ModuleCat.ofHom_comp, quotientCochainProj_comp_cochainEmbed,
    ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]

/-- The short complex of cochain complexes
$0 \to C^\bullet_{\mathrm{tri}}(B, N) \xrightarrow{\Psi^\bullet}
C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N) \to Q^\bullet \to 0$
(Corollary 7). -/
noncomputable def cochainShortComplex (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    ShortComplex (CochainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (cochainEmbedComplexHom C M) (quotientCochainComplexProj C M)
    (cochainEmbedComplexHom_comp_quotientCochainComplexProj C M)

theorem cochainShortComplex_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    cochainShortComplex C M =
      ShortComplex.mk (cochainEmbedComplexHom C M) (quotientCochainComplexProj C M)
        (cochainEmbedComplexHom_comp_quotientCochainComplexProj C M) := by
  rfl

@[simp]
theorem cochainShortComplex_X₁ (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) : (cochainShortComplex C M).X₁ = triCochainComplex M := by
  rfl

@[simp]
theorem cochainShortComplex_X₂ (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    (cochainShortComplex C M).X₂ = (tensorBimodule C M).hochschildCochainComplex := by
  rfl

@[simp]
theorem cochainShortComplex_X₃ (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) : (cochainShortComplex C M).X₃ = quotientCochainComplex C M := by
  rfl

@[simp]
theorem cochainShortComplex_f (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    (cochainShortComplex C M).f =
      eqToHom (cochainShortComplex_X₁ C M) ≫
        cochainEmbedComplexHom C M ≫
        eqToHom (cochainShortComplex_X₂ C M).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

@[simp]
theorem cochainShortComplex_g (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    (cochainShortComplex C M).g =
      eqToHom (cochainShortComplex_X₂ C M) ≫
        quotientCochainComplexProj C M ≫
        eqToHom (cochainShortComplex_X₃ C M).symm :=
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- Unconditional middle exactness of `cochainShortComplex C M` for every commutative
triassociative algebra `C`. -/
theorem cochainShortComplex_exact (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) :
    (cochainShortComplex C M).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  dsimp only [cochainShortComplex, ShortComplex.map, HomologicalComplex.eval_obj,
    HomologicalComplex.eval_map] at φ hφ ⊢
  have hproj :
      quotientCochainProj C (T := T) N n
        (((tensorBimodule C M).hochschildCochainComplexXIso n).hom φ) = 0 := by
    have h := congrArg (quotientCochainComplexXIso C M n).hom hφ
    exact (quotientCochainComplexXIso_hom_quotientCochainComplexProj_f C M n φ).symm.trans
      (h.trans (map_zero _))
  obtain ⟨g, hg⟩ := ((exact_cochainEmbed_quotientCochainProj C (T := T) N n)
    (((tensorBimodule C M).hochschildCochainComplexXIso n).hom φ)).mp hproj
  refine ⟨(triCochainComplexXIso M n).inv g, ?_⟩
  apply ((tensorBimodule C M).hochschildCochainComplexXIso n).toLinearEquiv.injective
  change ((tensorBimodule C M).hochschildCochainComplexXIso n).hom
      ((cochainEmbedComplexHom C M).f n ((triCochainComplexXIso M n).inv g)) =
    ((tensorBimodule C M).hochschildCochainComplexXIso n).hom φ
  rw [hochschildCochainComplexXIso_hom_cochainEmbedComplexHom_f, Iso.inv_hom_id_apply, hg]

/-- Whenever `cochainEmbed C N n` is injective in every degree `n`, `cochainShortComplex C M` is
a short exact sequence of cochain complexes in `CochainComplex (ModuleCat R) ℕ`. -/
theorem cochainShortComplex_shortExact_of_injective (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hinj : ∀ n : ℕ, Function.Injective (cochainEmbed C (T := T) N n)) :
    (cochainShortComplex C M).ShortExact where
  mono_f := mono_cochainEmbedComplexHom_of_injective C M hinj
  epi_g := instEpiQuotientCochainComplexProj C M
  exact := cochainShortComplex_exact C M

/-- The degree-$n$ connecting homomorphism
$\delta^n : H^n(Q^\bullet) \longrightarrow H^{n+1}_{\mathrm{tri}}(B, N)$
associated to a short exact proof `hS : (cochainShortComplex C M).ShortExact`. -/
noncomputable def connectingCohomologyMap (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    quotientCohomology C M n ⟶ triCohomology M (n + 1) :=
  hS.δ n (n + 1) (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

@[simp, reassoc]
theorem cochainEmbedCohomologyMap_comp_quotientCohomologyMap (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    cochainEmbedCohomologyMap C M n ≫ quotientCohomologyMap C M n = 0 := by
  rw [cochainEmbedCohomologyMap_def, quotientCohomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, cochainEmbedComplexHom_comp_quotientCochainComplexProj,
    HomologicalComplex.homologyMap_zero]

@[simp, reassoc]
theorem quotientCohomologyMap_comp_connectingCohomologyMap (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    quotientCohomologyMap C M n ≫ connectingCohomologyMap C M hS n = 0 :=
  hS.comp_δ n (n + 1) (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

@[simp, reassoc]
theorem connectingCohomologyMap_comp_cochainEmbedCohomologyMap (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    connectingCohomologyMap C M hS n ≫ cochainEmbedCohomologyMap C M (n + 1) = 0 :=
  hS.δ_comp n (n + 1) (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

/-- Exactness of the long exact sequence at $HH^n(A \otimes B, A \otimes N)$:
$H^n_{\mathrm{tri}}(B, N) \xrightarrow{\Psi^*} HH^n(A \otimes B, A \otimes N) \to
H^n(Q^\bullet)$. -/
theorem cochainShortComplex_homology_exact₂ (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    (ShortComplex.mk (cochainEmbedCohomologyMap C M n) (quotientCohomologyMap C M n)
      (cochainEmbedCohomologyMap_comp_quotientCohomologyMap C M n)).Exact :=
  hS.homology_exact₂ n

/-- Exactness of the long exact sequence at $H^n(Q^\bullet)$:
$HH^n(A \otimes B, A \otimes N) \to H^n(Q^\bullet) \xrightarrow{\delta^n}
H^{n+1}_{\mathrm{tri}}(B, N)$. -/
theorem cochainShortComplex_homology_exact₃ (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    (ShortComplex.mk (quotientCohomologyMap C M n) (connectingCohomologyMap C M hS n)
      (quotientCohomologyMap_comp_connectingCohomologyMap C M hS n)).Exact :=
  hS.homology_exact₃ n (n + 1) (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

/-- Exactness of the long exact sequence at $H^{n+1}_{\mathrm{tri}}(B, N)$:
$H^n(Q^\bullet) \xrightarrow{\delta^n} H^{n+1}_{\mathrm{tri}}(B, N) \xrightarrow{\Psi^*}
HH^{n+1}(A \otimes B, A \otimes N)$. -/
theorem cochainShortComplex_homology_exact₁ (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    (ShortComplex.mk (connectingCohomologyMap C M hS n) (cochainEmbedCohomologyMap C M (n + 1))
      (connectingCohomologyMap_comp_cochainEmbedCohomologyMap C M hS n)).Exact :=
  hS.homology_exact₁ n (n + 1) (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

/-- Six-term exactness of the long exact cohomology sequence between degrees $n$ and $n + 1$
(Corollary 7). -/
theorem cochainShortComplex_composableArrows₅_exact (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (hS : (cochainShortComplex C M).ShortExact) (n : ℕ) :
    (ComposableArrows.mk₅ (cochainEmbedCohomologyMap C M n) (quotientCohomologyMap C M n)
      (connectingCohomologyMap C M hS n) (cochainEmbedCohomologyMap C M (n + 1))
      (quotientCohomologyMap C M (n + 1))).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact hS n (n + 1)
    (rfl : (ComplexShape.up ℕ).Rel n (n + 1))

end GeneralLES

section DegreeZeroVanishing

universe u v w

variable {R : Type u} [CommRing R]
variable {B N : Type v} [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]

/-- Degree-$0$ tri-dendriform cohomology vanishes identically:
`Limits.IsZero (triCohomology M 0)`, because `Cochain R B N 0` is trivial (`Unique`). -/
theorem isZero_triCohomology_zero {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    Limits.IsZero (triCohomology M 0) := by
  have hX : Limits.IsZero ((triCochainComplex M).X 0) := by
    refine Limits.IsZero.of_iso ?_ (triCochainComplexXIso M 0)
    rw [ModuleCat.isZero_iff_subsingleton]
    infer_instance
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology

private noncomputable def ofGenTensorCoord {X : Type w} (x₀ : X) :
    (FreeComTriAlgebra R X ⊗[R] N) →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap ∘ₗ
    TensorProduct.map (FreeComTriAlgebra.coord (ComTriMonomial.ofGen x₀)) LinearMap.id

@[simp]
private lemma ofGenTensorCoord_tmul {X : Type w} (x₀ : X) (u : FreeComTriAlgebra R X) (v : N) :
    ofGenTensorCoord (R := R) (N := N) x₀ (u ⊗ₜ[R] v) =
      FreeComTriAlgebra.coord (ComTriMonomial.ofGen x₀) u • v := by
  simp [ofGenTensorCoord]

private lemma ofGen_ne_star_left {X : Type w} (x₀ : X) (m₀ : ComTriMonomial X) :
    ComTriMonomial.ofGen x₀ ≠ (ComTriMonomial.ofGen x₀).star m₀ := by
  intro h
  have hc := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head + Multiset.card m.tail) h
  have hm₀ : 0 < Multiset.card m₀.head := Multiset.card_pos.mpr m₀.head_ne_zero
  simp only [ComTriMonomial.ofGen_head, ComTriMonomial.ofGen_tail, Multiset.card_singleton,
    Multiset.card_zero, ComTriMonomial.star_head, ComTriMonomial.star_tail, Multiset.card_add]
    at hc
  omega

private lemma ofGen_ne_star_right {X : Type w} (x₀ : X) (m₀ : ComTriMonomial X) :
    ComTriMonomial.ofGen x₀ ≠ m₀.star (ComTriMonomial.ofGen x₀) := by
  intro h
  have hc := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head + Multiset.card m.tail) h
  have hm₀ : 0 < Multiset.card m₀.head := Multiset.card_pos.mpr m₀.head_ne_zero
  simp only [ComTriMonomial.ofGen_head, ComTriMonomial.ofGen_tail, Multiset.card_singleton,
    Multiset.card_zero, ComTriMonomial.star_head, ComTriMonomial.star_tail, Multiset.card_add]
    at hc
  omega

private lemma ofGen_ne_bullet {X : Type w} (x₀ : X) (m₀ : ComTriMonomial X) :
    ComTriMonomial.ofGen x₀ ≠ (ComTriMonomial.ofGen x₀).bullet m₀ := by
  intro h
  have hc := congrArg (fun m : ComTriMonomial X ↦ Multiset.card m.head + Multiset.card m.tail) h
  have hm₀ : 0 < Multiset.card m₀.head := Multiset.card_pos.mpr m₀.head_ne_zero
  simp only [ComTriMonomial.ofGen_head, ComTriMonomial.ofGen_tail, Multiset.card_singleton,
    Multiset.card_zero, ComTriMonomial.bullet_head, ComTriMonomial.bullet_tail,
    Multiset.card_add] at hc
  omega

private lemma ofGenTensorCoord_lsmul_eq_zero {X : Type w} {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (x₀ : X) (b : B) (u : FreeComTriAlgebra R X ⊗[R] N) :
    ofGenTensorCoord (R := R) (N := N) x₀
        ((tensorBimodule (FreeComTriAlgebra.comTriAlgebra R X) M).lsmul
          (TensorEnvelope.tmul (FreeComTriAlgebra.comTriAlgebra R X) T
            (FreeComTriAlgebra.ι R x₀) b) u) = 0 := by
  let C := FreeComTriAlgebra.comTriAlgebra R X
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, add_zero]
  | tmul a m =>
    let L : FreeComTriAlgebra R X →ₗ[R] N :=
      ofGenTensorCoord (R := R) (N := N) x₀ ∘ₗ
        ((tensorBimodule C M).lsmul (TensorEnvelope.tmul C T (FreeComTriAlgebra.ι R x₀) b)).comp
          ((TensorProduct.mk R (FreeComTriAlgebra R X) N).flip m)
    change L a = 0
    have hL : L = 0 := FreeComTriAlgebra.lhom_ext fun m₀ ↦ by
      simp only [L, C, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, FreeComTriAlgebra.ι_def, tensorBimodule_lsmul_tmul,
        FreeComTriAlgebra.star_single_single, FreeComTriAlgebra.bullet_single_single, mul_one,
        map_add, ofGenTensorCoord_tmul,
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_star_left x₀ m₀),
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_star_right x₀ m₀),
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_bullet x₀ m₀),
        zero_smul, add_zero, LinearMap.zero_apply]
    simp [hL]

private lemma ofGenTensorCoord_rsmul_eq_zero {X : Type w} {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (x₀ : X) (b : B) (u : FreeComTriAlgebra R X ⊗[R] N) :
    ofGenTensorCoord (R := R) (N := N) x₀
        ((tensorBimodule (FreeComTriAlgebra.comTriAlgebra R X) M).rsmul u
          (TensorEnvelope.tmul (FreeComTriAlgebra.comTriAlgebra R X) T
            (FreeComTriAlgebra.ι R x₀) b)) = 0 := by
  let C := FreeComTriAlgebra.comTriAlgebra R X
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂, add_zero]
  | tmul a m =>
    let L : FreeComTriAlgebra R X →ₗ[R] N :=
      ofGenTensorCoord (R := R) (N := N) x₀ ∘ₗ
        (((tensorBimodule C M).rsmul).flip
          (TensorEnvelope.tmul C T (FreeComTriAlgebra.ι R x₀) b)).comp
          ((TensorProduct.mk R (FreeComTriAlgebra R X) N).flip m)
    change L a = 0
    have hL : L = 0 := FreeComTriAlgebra.lhom_ext fun m₀ ↦ by
      simp only [L, C, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, FreeComTriAlgebra.ι_def, tensorBimodule_rsmul_tmul,
        FreeComTriAlgebra.star_single_single, FreeComTriAlgebra.bullet_single_single, mul_one,
        map_add, ofGenTensorCoord_tmul, ComTriMonomial.bullet_comm m₀ (ComTriMonomial.ofGen x₀),
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_star_right x₀ m₀),
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_star_left x₀ m₀),
        FreeComTriAlgebra.coord_single_of_ne (ofGen_ne_bullet x₀ m₀),
        zero_smul, add_zero, LinearMap.zero_apply]
    simp [hL]

/-- Over a free commutative triassociative algebra on a nonempty generator set `X`, no nonzero
degree-$1$ tri-dendriform cochain can become a Hochschild $1$-coboundary under `cochainEmbed`. -/
theorem cochainEmbed_one_eq_hochschildCoboundary_zero_imp {X : Type w} [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N)
    {φ : MultilinearMap (RingHom.id R)
      (fun _ : Fin 0 ↦ TensorEnvelope (FreeComTriAlgebra.comTriAlgebra R X) T)
      (FreeComTriAlgebra R X ⊗[R] N)}
    {g : Cochain R B N 1}
    (h : (tensorBimodule (FreeComTriAlgebra.comTriAlgebra R X) M).hochschildCoboundary 0 φ =
      cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) (T := T) N 1 g) :
    g = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C := FreeComTriAlgebra.comTriAlgebra R X
  funext I
  obtain rfl : I = default := Subsingleton.elim I default
  ext b
  have hb : b = fun _ : Fin 1 ↦ b 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]
  rw [hb]
  have heval :=
    DFunLike.congr_fun h (fun _ ↦ TensorEnvelope.tmul C T (FreeComTriAlgebra.ι R x₀) (b 0))
  have hcoord := congrArg (ofGenTensorCoord (R := R) (N := N) x₀) heval
  rw [RotaBaxter.Bimodule.hochschildCoboundary_zero_apply, map_sub,
    ofGenTensorCoord_lsmul_eq_zero M x₀ (b 0) (φ 0),
    ofGenTensorCoord_rsmul_eq_zero M x₀ (b 0) (φ 0), sub_self,
    cochainEmbed_one_tmul, ofGenTensorCoord_tmul, FreeComTriAlgebra.ι_def,
    FreeComTriAlgebra.coord_single_same, one_smul] at hcoord
  exact hcoord.symm

end DegreeZeroVanishing

section FreeLES

universe u w

variable {R : Type u} [CommRing R] {X : Type w}
variable {B N : Type (max u w)} [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]

/-- Unconditional short exact sequence of cochain complexes for every free commutative
triassociative algebra `FreeComTriAlgebra.comTriAlgebra R X` with `[Nonempty X]` (Corollary 7). -/
theorem freeCochainShortComplex_shortExact [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    (cochainShortComplex (FreeComTriAlgebra.comTriAlgebra R X) M).ShortExact :=
  cochainShortComplex_shortExact_of_injective (FreeComTriAlgebra.comTriAlgebra R X) M
    cochainEmbed_free_injective

/-- The unconditional degree-$n$ connecting homomorphism
$\delta^n : H^n(Q^\bullet) \longrightarrow H^{n+1}_{\mathrm{tri}}(B, N)$
for `FreeComTriAlgebra.comTriAlgebra R X` with `[Nonempty X]`. -/
noncomputable def freeConnectingCohomologyMap [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    quotientCohomology (FreeComTriAlgebra.comTriAlgebra R X) M n ⟶ triCohomology M (n + 1) :=
  connectingCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M
    (freeCochainShortComplex_shortExact M) n

theorem freeConnectingCohomologyMap_def [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    freeConnectingCohomologyMap (X := X) M n =
      connectingCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M
        (freeCochainShortComplex_shortExact M) n := by
  rfl

@[simp, reassoc]
theorem quotientCohomologyMap_comp_freeConnectingCohomologyMap [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n ≫
      freeConnectingCohomologyMap (X := X) M n = 0 :=
  quotientCohomologyMap_comp_connectingCohomologyMap _ _ _ _

@[simp, reassoc]
theorem freeConnectingCohomologyMap_comp_cochainEmbedCohomologyMap [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    freeConnectingCohomologyMap (X := X) M n ≫
      cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M (n + 1) = 0 :=
  connectingCohomologyMap_comp_cochainEmbedCohomologyMap _ _ _ _

/-- Free-algebra specialization of exactness at $HH^n(A \otimes B, A \otimes N)$. -/
theorem freeCochainShortComplex_homology_exact₂ [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (ShortComplex.mk
      (cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n)
      (quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n)
      (cochainEmbedCohomologyMap_comp_quotientCohomologyMap
        (FreeComTriAlgebra.comTriAlgebra R X) M n)).Exact :=
  cochainShortComplex_homology_exact₂ (FreeComTriAlgebra.comTriAlgebra R X) M
    (freeCochainShortComplex_shortExact M) n

/-- Free-algebra specialization of exactness at $H^n(Q^\bullet)$. -/
theorem freeCochainShortComplex_homology_exact₃ [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (ShortComplex.mk
      (quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n)
      (freeConnectingCohomologyMap (X := X) M n)
      (quotientCohomologyMap_comp_freeConnectingCohomologyMap (X := X) M n)).Exact := by
  simpa only [freeConnectingCohomologyMap_def] using
    cochainShortComplex_homology_exact₃ (FreeComTriAlgebra.comTriAlgebra R X) M
      (freeCochainShortComplex_shortExact M) n

/-- Free-algebra specialization of exactness at $H^{n+1}_{\mathrm{tri}}(B, N)$. -/
theorem freeCochainShortComplex_homology_exact₁ [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (ShortComplex.mk
      (freeConnectingCohomologyMap (X := X) M n)
      (cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M (n + 1))
      (freeConnectingCohomologyMap_comp_cochainEmbedCohomologyMap (X := X) M n)).Exact := by
  simpa only [freeConnectingCohomologyMap_def] using
    cochainShortComplex_homology_exact₁ (FreeComTriAlgebra.comTriAlgebra R X) M
      (freeCochainShortComplex_shortExact M) n

/-- Unconditional 6-term long exact sequence in cohomology between degrees $n$ and $n + 1$ for
`FreeComTriAlgebra.comTriAlgebra R X` with `[Nonempty X]` (Corollary 7). -/
theorem freeCochainShortComplex_composableArrows₅_exact [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (ComposableArrows.mk₅
      (cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n)
      (quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M n)
      (freeConnectingCohomologyMap (X := X) M n)
      (cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M (n + 1))
      (quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M (n + 1))).Exact := by
  simpa only [freeConnectingCohomologyMap_def] using
    cochainShortComplex_composableArrows₅_exact (FreeComTriAlgebra.comTriAlgebra R X) M
      (freeCochainShortComplex_shortExact M) n

/-- For every free commutative triassociative algebra on a nonempty generator set `X`, the
degree-$1$ cohomology map
$H^1_{\mathrm{tri}}(B, N) \longrightarrow HH^1(A \otimes B, A \otimes N)$
is a monomorphism in `ModuleCat R`. -/
theorem mono_free_cochainEmbedCohomologyMap_one [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    Mono (cochainEmbedCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M 1) := by
  let C := FreeComTriAlgebra.comTriAlgebra R X
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨g, rfl⟩ := triCohomologyMk_surjective M 1 c
  change (cochainEmbedCohomologyMap C M 1).hom (triCohomologyMk M 1 g) = 0 at hc
  rw [cochainEmbedCohomologyMap_triCohomologyMk,
    (tensorBimodule C M).hochschildCohomologyMk_eq_zero_iff,
    (tensorBimodule C M).mem_hochschildCoboundaries_succ_iff] at hc
  rcases hc with ⟨φ, hφ⟩
  obtain hg : g.1 = 0 := cochainEmbed_one_eq_hochschildCoboundary_zero_imp M hφ
  rw [show g = 0 from Subtype.ext hg, map_zero]

/-- In degree $0$, for every free commutative triassociative algebra on a nonempty generator set
`X`, the quotient cohomology map $HH^0(A \otimes B, A \otimes N) \to H^0(Q^\bullet)$ is an
isomorphism in `ModuleCat R`, deduced from the long exact sequence. -/
theorem isIso_quotientCohomologyMap_zero [Nonempty X]
    {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    IsIso (quotientCohomologyMap (FreeComTriAlgebra.comTriAlgebra R X) M 0) := by
  let C := FreeComTriAlgebra.comTriAlgebra R X
  have hmono : Mono (quotientCohomologyMap C M 0) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (freeCochainShortComplex_homology_exact₂ (X := X) M 0) x hx
    have : Subsingleton (triCohomology M 0) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_triCohomology_zero M)
    have hy0 : (y : triCohomology M 0) = 0 := Subsingleton.elim _ _
    rw [hy0, map_zero] at hy
    exact hy.symm
  have hepi : Epi (quotientCohomologyMap C M 0) := by
    have hδ : freeConnectingCohomologyMap (X := X) M 0 = 0 := by
      have := mono_free_cochainEmbedCohomologyMap_one (X := X) M
      rw [← cancel_mono (cochainEmbedCohomologyMap C M 1), Limits.zero_comp]
      exact freeConnectingCohomologyMap_comp_cochainEmbedCohomologyMap (X := X) M 0
    rw [ModuleCat.epi_iff_surjective]
    intro z
    exact (ShortComplex.moduleCat_exact_iff _).1
      (freeCochainShortComplex_homology_exact₃ (X := X) M 0) z (by simp [hδ])
  exact isIso_of_mono_of_epi (quotientCohomologyMap C M 0)

end FreeLES

end Papers.arxiv_2512_19322
