module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Adarbeh, Mohammad Saleh,
   "Uniformly S-pseudo-injective modules", arXiv:2509.05843, https://arxiv.org/abs/2509.05843v3.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_05843/README.md.
-/

public import PaperLib.RingTheory.UniformlySInjective.Injective

/-!
# Core Definitions for Uniformly `S`-Pseudo-Injective Modules (`arXiv:2509.05843`)

Core definitions, 1-to-1 recalls of recalled Section 2 definitions/lemmas from
`PaperLib.RingTheory.UniformlySInjective.Injective`, and equational characterizations for
Mohammad Adarbeh and Mohammad Saleh, *Uniformly-$S$-pseudo-injective modules*, `arXiv:2509.05843`
(`2026-02-04`, `v3`; `uSpseudoInj__2_.tex`).

## Main declarations

- `Papers.arxiv_2509_05843.IsUSRelInjective`, `Papers.arxiv_2509_05843.IsUSQuasiInjective`,
  `Papers.arxiv_2509_05843.isUSQuasiInjective_tfae`: 1-to-1 recalls of Definition 2.1
  (`\label{def1}`, lines 105--112) and Lemma 2.2 (`\label{lem1}`, lines 114--125).
- `Papers.arxiv_2509_05843.IsUSPseudoInjective`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_iff`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_def`: uniformly $S$-pseudo-injective modules
  (Definition 2.3, lines 129--131).
- `Papers.arxiv_2509_05843.IsUPPseudoInjective`,
  `Papers.arxiv_2509_05843.isUPPseudoInjective_def`,
  `Papers.arxiv_2509_05843.isUPPseudoInjective_iff`: prime-ideal specialization
  $u$-$\mathfrak{p}$-pseudo-injective modules (Section 2, line 196).
- `Papers.arxiv_2509_05843.IsQUSIRing`, `Papers.arxiv_2509_05843.isQUSIRing_iff`,
  `Papers.arxiv_2509_05843.isQUSIRing_def`, `Papers.arxiv_2509_05843.IsUSQUSIRing`,
  `Papers.arxiv_2509_05843.isUSQUSIRing_iff`, `Papers.arxiv_2509_05843.isUSQUSIRing_def`:
  $Qu$-$S$-$I$-rings and $u$-$S$-$Qu$-$S$-$I$-rings (Section 3, Definition 3.1, lines 254--261).
- `Papers.arxiv_2509_05843.IsQUPIRing`, `Papers.arxiv_2509_05843.isQUPIRing_def`,
  `Papers.arxiv_2509_05843.isQUPIRing_iff`, `Papers.arxiv_2509_05843.IsUPQUPIRing`,
  `Papers.arxiv_2509_05843.isUPQUPIRing_def`, `Papers.arxiv_2509_05843.isUPQUPIRing_iff`:
  prime-ideal specializations $Qu$-$\mathfrak{p}$-$I$-rings and
  $u$-$\mathfrak{p}$-$Qu$-$\mathfrak{p}$-$I$-rings (Section 3, line 349).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2509_05843

/-! ### 1. Recalled Section 2 Definitions and Lemma -/

/-- Recall of Definition 2.1 (i): an `R`-module `E` is uniformly `S`-injective
relative to `M` (`Module.IsUSRelInjective R S M E`). -/
abbrev IsUSRelInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (M E : Type u) [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] : Prop :=
  Module.IsUSRelInjective R S M E

/-- Recall of Definition 2.1 (ii): an `R`-module `E` is uniformly
`S`-quasi-injective (`Module.IsUSQuasiInjective R S E`). -/
abbrev IsUSQuasiInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] : Prop :=
  Module.IsUSQuasiInjective R S E

/-- Recall of Lemma 2.2: three-way equivalence characterizing
`u`-`S`-quasi-injective `R`-modules via `u`-`S`-monomorphisms, monomorphisms, and submodules. -/
theorem isUSQuasiInjective_tfae (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] :
    List.TFAE
      [Module.IsUSQuasiInjective R S E,
        ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (h : K →ₗ[R] E), Function.Injective h →
          ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : Module.End R E, s • f = g ∘ₗ h,
        ∀ K : Submodule R E, ∃ s ∈ S,
          ∀ f : K →ₗ[R] E, ∃ g : Module.End R E, g ∘ₗ K.subtype = s • f] :=
  Module.isUSQuasiInjective_tfae R S E

/-! ### 2. Uniformly `S`-Pseudo-Injective Modules -/

/-- An `R`-module `E` in universe `u` is **uniformly `S`-pseudo-injective**
(`u`-`S`-pseudo-injective) with respect to a multiplicative submonoid `S ≤ R` if for every
submodule `K` of `E` there exists `s ∈ S` such that for every `u`-`S`-monomorphism `f : K →ₗ[R] E`,
`s • f` extends to an endomorphism `g : Module.End R E` satisfying `g ∘ₗ K.subtype = s • f`. -/
class IsUSPseudoInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] : Prop where
  /-- For every submodule `K ≤ E`, some `s ∈ S` uniformly extends `s • f` to `Module.End R E`
  across all `u`-`S`-monomorphisms `f : K →ₗ[R] E`. -/
  exists_smul_eq_comp_subtype :
    ∀ K : Submodule R E, ∃ s ∈ S,
      ∀ f : K →ₗ[R] E, f.IsUSMono S → ∃ g : Module.End R E, g ∘ₗ K.subtype = s • f

/-- Equational characterization of `IsUSPseudoInjective R S E` via submodule extensions. -/
@[grind =]
theorem isUSPseudoInjective_iff {R : Type u} [CommRing R] {S : Submonoid R}
    {E : Type u} [AddCommGroup E] [Module R E] :
    IsUSPseudoInjective R S E ↔
      ∀ K : Submodule R E, ∃ s ∈ S,
        ∀ f : K →ₗ[R] E, f.IsUSMono S → ∃ g : Module.End R E, g ∘ₗ K.subtype = s • f :=
  ⟨fun h ↦ h.exists_smul_eq_comp_subtype, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `IsUSPseudoInjective`. -/
theorem isUSPseudoInjective_def (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] :
    IsUSPseudoInjective R S E =
      (∀ K : Submodule R E, ∃ s ∈ S,
        ∀ f : K →ₗ[R] E, f.IsUSMono S → ∃ g : Module.End R E, g ∘ₗ K.subtype = s • f) :=
  propext isUSPseudoInjective_iff

/-- For a prime ideal `𝔭` of a commutative ring `R`, an `R`-module `M` is
**uniformly `𝔭`-pseudo-injective** (`u`-`𝔭`-pseudo-injective) if `M` is
`u`-`(R \ 𝔭)`-pseudo-injective (`IsUSPseudoInjective R 𝔭.primeCompl M`). -/
def IsUPPseudoInjective (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  IsUSPseudoInjective R 𝔭.primeCompl M

/-- Definitional expansion of `IsUPPseudoInjective`. -/
theorem isUPPseudoInjective_def (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime]
    (M : Type u) [AddCommGroup M] [Module R M] :
    IsUPPseudoInjective R 𝔭 M = IsUSPseudoInjective R 𝔭.primeCompl M := by rfl

/-- Equational characterization of `IsUPPseudoInjective`. -/
@[simp, grind =]
theorem isUPPseudoInjective_iff {R : Type u} [CommRing R] {𝔭 : Ideal R} [𝔭.IsPrime]
    {M : Type u} [AddCommGroup M] [Module R M] :
    IsUPPseudoInjective R 𝔭 M ↔ IsUSPseudoInjective R 𝔭.primeCompl M := by
  rw [isUPPseudoInjective_def]

/-! ### 3. `Qu`-`S`-`I`-Rings and `u`-`S`-`Qu`-`S`-`I`-Rings (Section 3) -/

/-- A commutative ring `R` in universe `u` is a **`Qu`-`S`-`I`-ring** with respect to a
multiplicative submonoid `S ≤ R` if every quasi-injective `R`-module in `Type u` is uniformly
`S`-injective (`Module.IsUSInjective R S M`). -/
class IsQUSIRing (R : Type u) [CommRing R] (S : Submonoid R) : Prop where
  /-- Every quasi-injective `R`-module in universe `u` is uniformly `S`-injective. -/
  isUSInjective_of_isQuasiInjective :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
      Module.IsUSInjective R S M

/-- Equational characterization of `IsQUSIRing`. -/
@[grind =]
theorem isQUSIRing_iff {R : Type u} [CommRing R] {S : Submonoid R} :
    IsQUSIRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
        Module.IsUSInjective R S M :=
  ⟨fun h ↦ h.isUSInjective_of_isQuasiInjective, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `IsQUSIRing`. -/
theorem isQUSIRing_def (R : Type u) [CommRing R] (S : Submonoid R) :
    IsQUSIRing R S =
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
        Module.IsUSInjective R S M) :=
  propext isQUSIRing_iff

/-- A commutative ring `R` in universe `u` is a **`u`-`S`-`Qu`-`S`-`I`-ring** with respect to a
multiplicative submonoid `S ≤ R` if every `u`-`S`-quasi-injective `R`-module in `Type u` is
uniformly `S`-injective (`Module.IsUSInjective R S M`). -/
class IsUSQUSIRing (R : Type u) [CommRing R] (S : Submonoid R) : Prop where
  /-- Every `u`-`S`-quasi-injective `R`-module in universe `u` is uniformly `S`-injective. -/
  isUSInjective_of_isUSQuasiInjective :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsUSQuasiInjective R S M],
      Module.IsUSInjective R S M

/-- Equational characterization of `IsUSQUSIRing`. -/
@[grind =]
theorem isUSQUSIRing_iff {R : Type u} [CommRing R] {S : Submonoid R} :
    IsUSQUSIRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsUSQuasiInjective R S M],
        Module.IsUSInjective R S M :=
  ⟨fun h ↦ h.isUSInjective_of_isUSQuasiInjective, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `IsUSQUSIRing`. -/
theorem isUSQUSIRing_def (R : Type u) [CommRing R] (S : Submonoid R) :
    IsUSQUSIRing R S =
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsUSQuasiInjective R S M],
        Module.IsUSInjective R S M) :=
  propext isUSQUSIRing_iff

/-- For a prime ideal `𝔭` of a commutative ring `R`, `R` is a **`Qu`-`𝔭`-`I`-ring** if `R` is a
`Qu`-`S`-`I`-ring with respect to the prime complement `S = R \ 𝔭` (`𝔭.primeCompl`). -/
def IsQUPIRing (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] : Prop :=
  IsQUSIRing R 𝔭.primeCompl

/-- Definitional unfolding of `IsQUPIRing`. -/
theorem isQUPIRing_def (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] :
    IsQUPIRing R 𝔭 = IsQUSIRing R 𝔭.primeCompl := by rfl

/-- Equational characterization of `IsQUPIRing`. -/
@[simp, grind =]
theorem isQUPIRing_iff {R : Type u} [CommRing R] {𝔭 : Ideal R} [𝔭.IsPrime] :
    IsQUPIRing R 𝔭 ↔ IsQUSIRing R 𝔭.primeCompl := by
  rw [isQUPIRing_def]

/-- For a prime ideal `𝔭` of a commutative ring `R`, `R` is a **`u`-`𝔭`-`Qu`-`𝔭`-`I`-ring** if `R`
is a `u`-`S`-`Qu`-`S`-`I`-ring with respect to `S = R \ 𝔭` (`𝔭.primeCompl`). -/
def IsUPQUPIRing (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] : Prop :=
  IsUSQUSIRing R 𝔭.primeCompl

/-- Definitional unfolding of `IsUPQUPIRing`. -/
theorem isUPQUPIRing_def (R : Type u) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] :
    IsUPQUPIRing R 𝔭 = IsUSQUSIRing R 𝔭.primeCompl := by rfl

/-- Equational characterization of `IsUPQUPIRing`. -/
@[simp, grind =]
theorem isUPQUPIRing_iff {R : Type u} [CommRing R] {𝔭 : Ideal R} [𝔭.IsPrime] :
    IsUPQUPIRing R 𝔭 ↔ IsUSQUSIRing R 𝔭.primeCompl := by
  rw [isUPQUPIRing_def]

end Papers.arxiv_2509_05843
