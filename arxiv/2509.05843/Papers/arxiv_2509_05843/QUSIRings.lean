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

public import Papers.arxiv_2509_05843.PseudoInjective

import PaperLib.RingTheory.UniformlySInjective.CommutativeQI
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# `Qu`-`S`-`I`-Rings and `u`-`S`-`Qu`-`S`-`I`-Rings (`arXiv:2509.05843`, Section 3)

Over a commutative ring $R$ with a multiplicative submonoid $S \subseteq R$, this module formalizes
Section 3 (*$Qu$-$S$-$I$-rings and $u$-$S$-$Qu$-$S$-$I$-rings*) of Mohammad Adarbeh and Mohammad
Saleh, *Uniformly-$S$-pseudo-injective modules*, `arXiv:2509.05843` (`2026-02-04`, `v3`;
`uSpseudoInj__2_.tex`, lines 250--408):

1. **Implication hierarchy and unit-submonoid collapse**: equivalence `IsSemisimpleRing R ↔`
   `Ring.IsQIRing R` (`isSemisimpleRing_iff_isQIRing`), implications from `Ring.IsQIRing` to
   `IsQUSIRing`, from `Ring.IsUSSemisimpleRing` to `IsUSQUSIRing`, and from `IsUSQUSIRing` to
   `IsQUSIRing`, together with collapse to `Ring.IsQIRing` when $S \subseteq R^\times$ and the
   implication diagram (`qusi_implication_diagram`, Remark 3.2).
2. **Direct-sum and injective-envelope characterizations**: three-way equivalence for `IsQUSIRing`
   via binary products of quasi-injective modules and $u$-$S$-direct summands of injective modules
   (`isQUSIRing_tfae`, Theorem 3.4), two-way product characterization of
   `IsUSQUSIRing` (`isUSQUSIRing_iff_forall_isUSQuasiInjective_prod`, Theorem 3.5), and binary
   product decomposition of $u$-$S$-quasi-injectivity over
   $u$-$S$-$Qu$-$S$-$I$-rings (`isUSQuasiInjective_prod_iff_of_isUSQUSIRing`, Corollary 3.6).
3. **Prime- and maximal-ideal local-global characterizations of `QI`-rings**: descent from
   `IsUPQUPIRing` to `IsQUPIRing`, the four-way local characterization of `Ring.IsQIRing` via
   `IsQUPIRing` (`isQIRing_local_tfae`, Proposition 3.7), and the four-way local
   characterization via `IsUPQUPIRing` (`isQIRing_local_upqupi_tfae`, Corollary 3.8).
4. **Rings over which every `u`-`S`-pseudo-injective module is `u`-`S`-injective**: equivalence
   with closure of $u$-$S$-pseudo-injective modules under binary direct sums
   (`forall_isUSPseudoInjective_isUSInjective_iff_prod`, Theorem 3.9) and
   structural decomposition into `IsUSQUSIRing` plus collapse of $u$-$S$-pseudo-injectivity to
   $u$-$S$-quasi-injectivity (`forall_isUSPseudoInjective_isUSInjective_iff_isUSQUSIRing`).
5. **Non-degenerate separation witnesses**: over $R = \mathbb{Q} \times (\mathbb{Z}/4\mathbb{Z})$
   with $S = \{(1, 0)^n \mid n \in \mathbb{N}\}$ ($0 \notin S$ and $S \not\subseteq R^\times$), $R$
   is $u$-$S$-semisimple (hence $u$-$S$-$Qu$-$S$-$I$, $Qu$-$S$-$I$, and every
   $u$-$S$-pseudo-injective module is $u$-$S$-injective) while neither semisimple nor a $QI$-ring
   (Example 3.3); over $\mathbb{Z}$ at $(2)$, $\mathbb{Z}$ is neither a
   $Qu$-$(2)$-$I$-ring nor a $u$-$(2)$-$Qu$-$(2)$-$I$-ring, and binary products of
   $u$-$(2)$-pseudo-injective modules fail to remain $u$-$(2)$-pseudo-injective.

## Main declarations

- `Papers.arxiv_2509_05843.isSemisimpleRing_iff_isQIRing`,
  `Papers.arxiv_2509_05843.isQUSIRing_of_isQIRing`,
  `Papers.arxiv_2509_05843.instIsUSQUSIRingOfIsUSSemisimpleRing`,
  `Papers.arxiv_2509_05843.IsUSQUSIRing.instIsQUSIRing`,
  `Papers.arxiv_2509_05843.isQUSIRing_iff_isQIRing_of_isUnit`,
  `Papers.arxiv_2509_05843.isUSQUSIRing_iff_isQIRing_of_isUnit`,
  `Papers.arxiv_2509_05843.qusi_implication_diagram`: implication hierarchy and unit collapse.
- `Papers.arxiv_2509_05843.isQUSIRing_iff_forall_isUSQuasiInjective_prod`,
  `Papers.arxiv_2509_05843.isQUSIRing_iff_forall_isFullyInvariant_isUSDirectSummand`,
  `Papers.arxiv_2509_05843.isQUSIRing_tfae`,
  `Papers.arxiv_2509_05843.isUSQUSIRing_iff_forall_isUSQuasiInjective_prod`,
  `Papers.arxiv_2509_05843.isUSQuasiInjective_prod_iff_of_isUSQUSIRing`: direct-sum and
  injective-envelope characterizations.
- `Papers.arxiv_2509_05843.IsUPQUPIRing.isQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_iff_forall_isPrime_isQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_iff_forall_isMaximal_isQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_local_tfae`,
  `Papers.arxiv_2509_05843.isQIRing_of_forall_isMaximal_isUPQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_iff_forall_isPrime_isUPQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_iff_forall_isMaximal_isUPQUPIRing`,
  `Papers.arxiv_2509_05843.isQIRing_local_upqupi_tfae`: prime- and maximal-ideal local
  characterizations of `QI`-rings.
- `Papers.arxiv_2509_05843.forall_isUSPseudoInjective_isUSInjective_iff_prod`,
  `Papers.arxiv_2509_05843.forall_isUSPseudoInjective_isUSInjective_iff_isUSQUSIRing`:
  universal $u$-$S$-injectivity of $u$-$S$-pseudo-injective modules.
- `Papers.arxiv_2509_05843.zero_notMem_powers_one_zero_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.not_isUnit_one_zero_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.not_isQIRing_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.not_isSemisimpleRing_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.isUSSemisimpleRing_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.isUSQUSIRing_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.isQUSIRing_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_prod_witness_rat_prod_zmod_four`,
  `Papers.arxiv_2509_05843.not_isQUSIRing_int_span_two`,
  `Papers.arxiv_2509_05843.not_isUSQUSIRing_int_span_two`,
  `Papers.arxiv_2509_05843.not_isQUPIRing_int_span_two`,
  `Papers.arxiv_2509_05843.not_isUPQUPIRing_int_span_two`,
  `Papers.arxiv_2509_05843.not_forall_isUSPseudoInjective_prod_int_span_two`: non-degenerate
  separation witnesses.

## Source correspondence

- `uSpseudoInj__2_.tex`, Section 3 (`arXiv:2509.05843`,
  `2026-02-04`, `v3`, lines 250--408):
  - Remark 3.2 (`\label{rem2}`, lines 265--283): `isSemisimpleRing_iff_isQIRing`,
    `isQUSIRing_of_isQIRing`, `instIsUSQUSIRingOfIsUSSemisimpleRing`,
    `IsUSQUSIRing.instIsQUSIRing`, `qusi_implication_diagram`.
  - Example 3.3 (`\label{ex1}`, lines 285--294):
    `zero_notMem_powers_one_zero_rat_prod_zmod_four`,
    `not_isUnit_one_zero_rat_prod_zmod_four`, `not_isQIRing_rat_prod_zmod_four`,
    `not_isSemisimpleRing_rat_prod_zmod_four`, `isUSSemisimpleRing_rat_prod_zmod_four`,
    `isUSQUSIRing_rat_prod_zmod_four`, `isQUSIRing_rat_prod_zmod_four`.
  - Theorem 3.4 (`\label{thm1}`, lines 305--324):
    `isQUSIRing_iff_forall_isUSQuasiInjective_prod`,
    `isQUSIRing_iff_forall_isFullyInvariant_isUSDirectSummand`, `isQUSIRing_tfae`.
  - Theorem 3.5 (`\label{thrm1}`, lines 328--338):
    `isUSQUSIRing_iff_forall_isUSQuasiInjective_prod`.
  - Corollary 3.6 (lines 340--347): `isUSQuasiInjective_prod_iff_of_isUSQUSIRing`.
  - Proposition 3.7 (`\label{plocal}`, lines 351--366, omitting the unused ambient submonoid `S`
    in line 352): `isQIRing_iff_forall_isPrime_isQUPIRing`,
    `isQIRing_iff_forall_isMaximal_isQUPIRing`, `isQIRing_local_tfae`.
  - Corollary 3.8 (lines 368--382, omitting the unused ambient submonoid `S` in line 369):
    `IsUPQUPIRing.isQUPIRing`, `isQIRing_of_forall_isMaximal_isUPQUPIRing`,
    `isQIRing_iff_forall_isPrime_isUPQUPIRing`,
    `isQIRing_iff_forall_isMaximal_isUPQUPIRing`, `isQIRing_local_upqupi_tfae`.
  - Theorem 3.9 (`\label{thm3}`, lines 387--398):
    `forall_isUSPseudoInjective_isUSInjective_iff_prod`,
    `forall_isUSPseudoInjective_isUSInjective_iff_isUSQUSIRing`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2509_05843

/-! ### 1. Implication Hierarchy and Unit-Submonoid Collapse -/

section BasicHierarchy
variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- Over a commutative ring `R`, `R` is semisimple if and only if `R` is a `QI`-ring. -/
theorem isSemisimpleRing_iff_isQIRing : IsSemisimpleRing R ↔ Ring.IsQIRing R :=
  Ring.isQIRing_iff_isSemisimpleRing.symm

/-- Every `QI`-ring is a `Qu`-`S`-`I`-ring for every multiplicative submonoid `S ≤ R`. -/
theorem isQUSIRing_of_isQIRing [Ring.IsQIRing R] : IsQUSIRing R S :=
  isQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M] ↦ by
    have : Module.Injective R M := (Ring.isQIRing_iff.mp ‹_›) M
    exact inferInstance

/-- Every `u`-`S`-semisimple ring is a `u`-`S`-`Qu`-`S`-`I`-ring. -/
instance instIsUSQUSIRingOfIsUSSemisimpleRing [Ring.IsUSSemisimpleRing R S] :
    IsUSQUSIRing R S :=
  isUSQUSIRing_iff.mpr
    fun M [AddCommGroup M] [Module R M] [Module.IsUSQuasiInjective R S M] ↦
      (Ring.isUSSemisimpleRing_iff_forall_isUSInjective.mp ‹_›) M

/-- Every `u`-`S`-`Qu`-`S`-`I`-ring is a `Qu`-`S`-`I`-ring. -/
instance IsUSQUSIRing.instIsQUSIRing [IsUSQUSIRing R S] : IsQUSIRing R S :=
  isQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M] ↦ by
    have : Module.IsUSQuasiInjective R S M := Module.IsQuasiInjective.isUSQuasiInjective
    exact IsUSQUSIRing.isUSInjective_of_isUSQuasiInjective M

/-- When every element of `S` is a unit of `R`, `IsQUSIRing R S` coincides with
`Ring.IsQIRing R`. -/
theorem isQUSIRing_iff_isQIRing_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsQUSIRing R S ↔ Ring.IsQIRing R := by
  refine ⟨fun h ↦ Ring.isQIRing_iff.mpr
    fun M [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M] ↦ ?_,
    fun _ ↦ isQUSIRing_of_isQIRing⟩
  exact (Module.isUSInjective_iff_injective_of_isUnit hS).mp
    (h.isUSInjective_of_isQuasiInjective M)

/-- When every element of `S` is a unit of `R`, `IsUSQUSIRing R S` coincides with
`Ring.IsQIRing R`. -/
theorem isUSQUSIRing_iff_isQIRing_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsUSQUSIRing R S ↔ Ring.IsQIRing R := by
  refine ⟨fun _ ↦ (isQUSIRing_iff_isQIRing_of_isUnit hS).mp inferInstance, fun h ↦ ?_⟩
  refine isUSQUSIRing_iff.mpr
    fun M [AddCommGroup M] [Module R M] [Module.IsUSQuasiInjective R S M] ↦ ?_
  have : Module.IsQuasiInjective R M :=
    (Module.isUSQuasiInjective_iff_isQuasiInjective_of_isUnit hS).mp ‹_›
  have : Module.Injective R M := (Ring.isQIRing_iff.mp h) M
  exact inferInstance

variable (R S) in
/-- **Remark 3.2** (`\label{rem2}`, lines 265--283): implication diagram among semisimple rings,
`QI`-rings, `u`-`S`-semisimple rings, `u`-`S`-`Qu`-`S`-`I`-rings, and `Qu`-`S`-`I`-rings,
including the bidirectional equivalence `IsSemisimpleRing R ↔ Ring.IsQIRing R`. -/
theorem qusi_implication_diagram :
    (IsSemisimpleRing R ↔ Ring.IsQIRing R) ∧
      (IsSemisimpleRing R → Ring.IsUSSemisimpleRing R S) ∧
      (Ring.IsQIRing R → IsQUSIRing R S) ∧
      (Ring.IsUSSemisimpleRing R S → IsUSQUSIRing R S) ∧
      (IsUSQUSIRing R S → IsQUSIRing R S) :=
  ⟨isSemisimpleRing_iff_isQIRing,
    fun _ ↦ IsSemisimpleRing.isUSSemisimpleRing,
    fun _ ↦ isQUSIRing_of_isQIRing,
    fun _ ↦ inferInstance,
    fun _ ↦ inferInstance⟩

end BasicHierarchy

/-! ### 2. Characterizations of `Qu`-`S`-`I`-Rings and `u`-`S`-`Qu`-`S`-`I`-Rings -/

section Characterizations
variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- Shared injective-envelope splitting descent: if `M × E` is `u`-`S`-quasi-injective whenever `E`
is an injective `R`-module in `Type u`, then `M` is `u`-`S`-injective. -/
private lemma isUSInjective_of_forall_injective_prod_isUSQuasiInjective {M : Type u}
    [AddCommGroup M] [Module R M]
    (hprod : ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E],
      Module.IsUSQuasiInjective R S (M × E)) :
    Module.IsUSInjective R S M := by
  obtain ⟨E, _, _, f, hf⟩ := TauCeti.exists_isInjectiveEnvelope R M
  have hE_inj : Module.Injective R E := hf.moduleInjective
  have hME : Module.IsUSQuasiInjective R S (M × E) := hprod E
  let i₁ : M →ₗ[R] M × E := LinearMap.inl R M E
  let i₂ : E →ₗ[R] M × E := LinearMap.inr R M E
  let p₁ : M × E →ₗ[R] M := LinearMap.fst R M E
  have hi₂f : Function.Injective (i₂ ∘ₗ f) := LinearMap.inr_injective.comp hf.injective
  obtain ⟨s, hs, hext⟩ := (Module.isUSQuasiInjective_iff_forall_injective.mp hME) (i₂ ∘ₗ f) hi₂f
  obtain ⟨g, hg⟩ := hext i₁
  have hsplit : f.IsUSSplit S := by
    refine LinearMap.isUSSplit_iff.mpr ⟨s, hs, p₁ ∘ₗ g ∘ₗ i₂, LinearMap.ext fun m ↦ ?_⟩
    have hm := congrArg p₁ (LinearMap.congr_fun hg m)
    exact hm.symm
  have hse : LinearMap.IsUSShortExact S f (LinearMap.range f).mkQ :=
    (LinearMap.IsUSMono.of_injective hf.injective).isUSShortExact_mkQ
  have hiso : Module.IsUSIsomorphic R S E (M × (E ⧸ LinearMap.range f)) :=
    hse.isUSIsomorphic_prod hsplit
  have hprod_inj : Module.IsUSInjective R S (M × (E ⧸ LinearMap.range f)) :=
    hiso.isUSInjective_iff.mp inferInstance
  exact (Module.isUSInjective_prod_iff.mp hprod_inj).1

/-- Binary-product characterization of `IsQUSIRing`: `R` is a `Qu`-`S`-`I`-ring if and only if
the direct product `M × N` of any two quasi-injective `R`-modules in `Type u` is
`u`-`S`-quasi-injective. -/
theorem isQUSIRing_iff_forall_isUSQuasiInjective_prod :
    IsQUSIRing R S ↔
      ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N],
        Module.IsUSQuasiInjective R S (M × N) := by
  refine ⟨fun h M N [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N] ↦ ?_,
    fun h ↦ isQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M]
      [Module.IsQuasiInjective R M] ↦ ?_⟩
  · have : Module.IsUSInjective R S M := h.isUSInjective_of_isQuasiInjective M
    have : Module.IsUSInjective R S N := h.isUSInjective_of_isQuasiInjective N
    exact inferInstance
  · exact isUSInjective_of_forall_injective_prod_isUSQuasiInjective
      fun E [AddCommGroup E] [Module R E] [Module.Injective R E] ↦ h M E

/-- Fully-invariant-submodule characterization of `IsQUSIRing`: `R` is a `Qu`-`S`-`I`-ring if
and only if every fully invariant submodule `N` of an injective `R`-module `M` in `Type u` is a
`u`-`S`-direct summand of `M`. -/
theorem isQUSIRing_iff_forall_isFullyInvariant_isUSDirectSummand :
    IsQUSIRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Injective R M]
        (N : Submodule R M), N.IsFullyInvariant → N.IsUSDirectSummand S := by
  refine ⟨fun h M [AddCommGroup M] [Module R M] [Module.Injective R M] N hN ↦ ?_,
    fun h ↦ isQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M]
      [Module.IsQuasiInjective R M] ↦ ?_⟩
  · have : Module.IsQuasiInjective R N := hN.isQuasiInjective_of_injective
    have : Module.IsUSInjective R S N := h.isUSInjective_of_isQuasiInjective N
    exact Submodule.isUSDirectSummand_of_isUSSplit_subtype
      (Module.IsUSInjective.isUSSplit_of_isUSMono N.isUSMono_subtype)
  · obtain ⟨E, _, _, f, hf⟩ := TauCeti.exists_isInjectiveEnvelope R M
    have : Module.Injective R E := hf.moduleInjective
    have hinv : (LinearMap.range f).IsFullyInvariant :=
      (Module.isQuasiInjective_iff_isFullyInvariant_range hf).mp ‹_›
    obtain ⟨N', _, _, hiso⟩ := Submodule.isUSDirectSummand_iff.mp (h E (LinearMap.range f) hinv)
    have hrange_inj : Module.IsUSInjective R S (LinearMap.range f) :=
      (Module.isUSInjective_prod_iff.mp (hiso.isUSInjective_iff.mp inferInstance)).1
    exact ((LinearEquiv.ofInjective f hf.injective).isUSInjective_iff).mpr hrange_inj

variable (R S) in
/-- **Three-way characterization of `Qu`-`S`-`I`-rings** (Theorem 3.4,
lines 305--324):
(1) `R` is a `Qu`-`S`-`I`-ring (`IsQUSIRing R S`);
(2) every binary product `M × N` of quasi-injective `R`-modules in `Type u` is
    `u`-`S`-quasi-injective;
(3) every fully invariant submodule `N` of an injective `R`-module `M` in `Type u` is a
    `u`-`S`-direct summand of `M`. -/
theorem isQUSIRing_tfae :
    List.TFAE
      [IsQUSIRing R S,
        ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
          [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N],
          Module.IsUSQuasiInjective R S (M × N),
        ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Injective R M]
          (N : Submodule R M), N.IsFullyInvariant → N.IsUSDirectSummand S] := by
  tfae_have 1 ↔ 2 := isQUSIRing_iff_forall_isUSQuasiInjective_prod
  tfae_have 1 ↔ 3 := isQUSIRing_iff_forall_isFullyInvariant_isUSDirectSummand
  tfae_finish

/-- **Binary-product characterization of `u`-`S`-`Qu`-`S`-`I`-rings** (Theorem 3.5, lines
328--338): `R` is a `u`-`S`-`Qu`-`S`-`I`-ring if and only if the direct
product `M × N` of any two `u`-`S`-quasi-injective `R`-modules in `Type u` is
`u`-`S`-quasi-injective. -/
theorem isUSQUSIRing_iff_forall_isUSQuasiInjective_prod :
    IsUSQUSIRing R S ↔
      ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [Module.IsUSQuasiInjective R S M] [Module.IsUSQuasiInjective R S N],
        Module.IsUSQuasiInjective R S (M × N) := by
  refine ⟨fun h M N [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [Module.IsUSQuasiInjective R S M] [Module.IsUSQuasiInjective R S N] ↦ ?_,
    fun h ↦ isUSQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M]
      [Module.IsUSQuasiInjective R S M] ↦ ?_⟩
  · have : Module.IsUSInjective R S M := h.isUSInjective_of_isUSQuasiInjective M
    have : Module.IsUSInjective R S N := h.isUSInjective_of_isUSQuasiInjective N
    exact inferInstance
  · exact isUSInjective_of_forall_injective_prod_isUSQuasiInjective
      fun E [AddCommGroup E] [Module R E] [Module.Injective R E] ↦ h M E

end Characterizations

/-- **Corollary 3.6** (lines 340--347): over a `u`-`S`-`Qu`-`S`-`I`-ring `R`, a binary direct
product `A × B` of `R`-modules in `Type u` is `u`-`S`-quasi-injective if and only if both `A` and
`B` are `u`-`S`-quasi-injective. -/
theorem isUSQuasiInjective_prod_iff_of_isUSQUSIRing
    {R : Type u} [CommRing R] {S : Submonoid R} [IsUSQUSIRing R S]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    Module.IsUSQuasiInjective R S (A × B) ↔
      Module.IsUSQuasiInjective R S A ∧ Module.IsUSQuasiInjective R S B :=
  ⟨fun h ↦ ⟨h.prod_left, h.prod_right⟩,
    fun ⟨_, _⟩ ↦ (isUSQUSIRing_iff_forall_isUSQuasiInjective_prod.mp ‹_›) A B⟩

/-! ### 3. Prime-Ideal Specializations and Local Characterizations of `QI`-Rings -/

section LocalCharacterizations
variable {R : Type u} [CommRing R]

/-- Every `u`-`𝔭`-`Qu`-`𝔭`-`I`-ring at a prime ideal `𝔭` is a `Qu`-`𝔭`-`I`-ring. -/
theorem IsUPQUPIRing.isQUPIRing {𝔭 : Ideal R} [𝔭.IsPrime] (h : IsUPQUPIRing R 𝔭) :
    IsQUPIRing R 𝔭 := by
  rw [isUPQUPIRing_iff] at h
  exact isQUPIRing_iff.mpr inferInstance

/-- Maximal-ideal local-global characterization of commutative `QI`-rings: `R` is a `QI`-ring if and
only if `R` is a `Qu`-`𝔪`-`I`-ring for every maximal ideal `𝔪` of `R`. -/
theorem isQIRing_iff_forall_isMaximal_isQUPIRing :
    Ring.IsQIRing R ↔ ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsQUPIRing R 𝔪 := by
  refine ⟨fun _ 𝔪 [𝔪.IsMaximal] ↦ isQUPIRing_iff.mpr isQUSIRing_of_isQIRing,
    fun h ↦ Ring.isQIRing_iff.mpr
      fun M [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M] ↦ ?_⟩
  exact Module.injective_iff_forall_isMaximal_isUSInjective.mpr fun 𝔪 [𝔪.IsMaximal] ↦
    (isQUPIRing_iff.mp (h 𝔪)).isUSInjective_of_isQuasiInjective M

/-- Prime-ideal local-global characterization of commutative `QI`-rings: `R` is a `QI`-ring if and
only if `R` is a `Qu`-`𝔭`-`I`-ring for every prime ideal `𝔭` of `R`. -/
theorem isQIRing_iff_forall_isPrime_isQUPIRing :
    Ring.IsQIRing R ↔ ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsQUPIRing R 𝔭 :=
  ⟨fun _ 𝔭 [𝔭.IsPrime] ↦ isQUPIRing_iff.mpr isQUSIRing_of_isQIRing,
    fun h ↦ isQIRing_iff_forall_isMaximal_isQUPIRing.mpr fun 𝔪 [𝔪.IsMaximal] ↦ h 𝔪⟩

variable (R) in
/-- **Four-way local characterization of commutative `QI`-rings** (Proposition 3.7, lines 351--366):
(1) `R` is a `QI`-ring (`Ring.IsQIRing R`);
(2) `R` is a `Qu`-`𝔭`-`I`-ring for every prime ideal `𝔭` of `R`;
(3) `R` is a `Qu`-`𝔪`-`I`-ring for every maximal ideal `𝔪` of `R`;
(4) `R` is a semisimple ring (`IsSemisimpleRing R`). -/
theorem isQIRing_local_tfae :
    List.TFAE
      [Ring.IsQIRing R,
        ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsQUPIRing R 𝔭,
        ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsQUPIRing R 𝔪,
        IsSemisimpleRing R] := by
  tfae_have 1 ↔ 2 := isQIRing_iff_forall_isPrime_isQUPIRing
  tfae_have 1 ↔ 3 := isQIRing_iff_forall_isMaximal_isQUPIRing
  tfae_have 1 ↔ 4 := Ring.isQIRing_iff_isSemisimpleRing
  tfae_finish

/-- **Corollary 3.8** (descent from maximal ideals, lines 368--382): if `R` is a
`u`-`𝔪`-`Qu`-`𝔪`-`I`-ring for every maximal ideal `𝔪` of `R`, then `R` is a `QI`-ring. -/
theorem isQIRing_of_forall_isMaximal_isUPQUPIRing
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPQUPIRing R 𝔪) : Ring.IsQIRing R :=
  isQIRing_iff_forall_isMaximal_isQUPIRing.mpr fun 𝔪 [𝔪.IsMaximal] ↦ (h 𝔪).isQUPIRing

/-- **Corollary 3.8** (prime-ideal equivalence, lines 368--382): a commutative ring `R` is a
`QI`-ring if and only if `R` is a `u`-`𝔭`-`Qu`-`𝔭`-`I`-ring for every prime ideal `𝔭` of `R`. -/
theorem isQIRing_iff_forall_isPrime_isUPQUPIRing :
    Ring.IsQIRing R ↔ ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUPQUPIRing R 𝔭 := by
  refine ⟨fun h 𝔭 [𝔭.IsPrime] ↦ ?_,
    fun h ↦ isQIRing_of_forall_isMaximal_isUPQUPIRing fun 𝔪 [𝔪.IsMaximal] ↦ h 𝔪⟩
  have : IsSemisimpleRing R := Ring.isQIRing_iff_isSemisimpleRing.mp h
  have : Ring.IsUSSemisimpleRing R 𝔭.primeCompl := IsSemisimpleRing.isUSSemisimpleRing
  exact isUPQUPIRing_iff.mpr instIsUSQUSIRingOfIsUSSemisimpleRing

/-- **Corollary 3.8** (maximal-ideal equivalence, lines 368--382): a commutative ring `R` is a
`QI`-ring if and only if `R` is a `u`-`𝔪`-`Qu`-`𝔪`-`I`-ring for every maximal ideal `𝔪` of `R`.
-/
theorem isQIRing_iff_forall_isMaximal_isUPQUPIRing :
    Ring.IsQIRing R ↔ ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPQUPIRing R 𝔪 :=
  ⟨fun h 𝔪 [𝔪.IsMaximal] ↦ isQIRing_iff_forall_isPrime_isUPQUPIRing.mp h 𝔪,
    isQIRing_of_forall_isMaximal_isUPQUPIRing⟩

variable (R) in
/-- **Four-way local `u`-`𝔭`-`Qu`-`𝔭`-`I` characterization of commutative `QI`-rings**
(Corollary 3.8, lines 368--382):
(1) `R` is a `QI`-ring (`Ring.IsQIRing R`);
(2) `R` is a `u`-`𝔭`-`Qu`-`𝔭`-`I`-ring for every prime ideal `𝔭` of `R`;
(3) `R` is a `u`-`𝔪`-`Qu`-`𝔪`-`I`-ring for every maximal ideal `𝔪` of `R`;
(4) `R` is a semisimple ring (`IsSemisimpleRing R`). -/
theorem isQIRing_local_upqupi_tfae :
    List.TFAE
      [Ring.IsQIRing R,
        ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUPQUPIRing R 𝔭,
        ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPQUPIRing R 𝔪,
        IsSemisimpleRing R] := by
  tfae_have 1 ↔ 2 := isQIRing_iff_forall_isPrime_isUPQUPIRing
  tfae_have 1 ↔ 3 := isQIRing_iff_forall_isMaximal_isUPQUPIRing
  tfae_have 1 ↔ 4 := Ring.isQIRing_iff_isSemisimpleRing
  tfae_finish

end LocalCharacterizations

/-! ### 4. Rings Over Which Every `u`-`S`-Pseudo-Injective Module Is `u`-`S`-Injective -/

section PseudoToInjective
variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- **Binary-product characterization of rings over which every `u`-`S`-pseudo-injective module is
`u`-`S`-injective** (Theorem 3.9, lines 387--398): over a commutative ring `R` in
universe `u` with a multiplicative submonoid `S ≤ R`, every `u`-`S`-pseudo-injective `R`-module in
`Type u` is `u`-`S`-injective if and only if the direct product `M × N` of any two
`u`-`S`-pseudo-injective `R`-modules in `Type u` is `u`-`S`-pseudo-injective. -/
theorem forall_isUSPseudoInjective_isUSInjective_iff_prod :
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M],
      Module.IsUSInjective R S M) ↔
      ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [IsUSPseudoInjective R S M] [IsUSPseudoInjective R S N],
        IsUSPseudoInjective R S (M × N) := by
  refine ⟨fun h M N [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [IsUSPseudoInjective R S M] [IsUSPseudoInjective R S N] ↦ ?_,
    fun h M [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M] ↦ ?_⟩
  · have : Module.IsUSInjective R S M := h M
    have : Module.IsUSInjective R S N := h N
    exact isUSPseudoInjective_of_isUSInjective
  · have hp_to_q : ∀ (X : Type u) [AddCommGroup X] [Module R X]
        [IsUSPseudoInjective R S X], Module.IsUSQuasiInjective R S X :=
      fun X [AddCommGroup X] [Module R X] [IsUSPseudoInjective R S X] ↦
        isUSQuasiInjective_iff_isUSPseudoInjective_prod.mpr (h X X)
    have husqusi : IsUSQUSIRing R S :=
      isUSQUSIRing_iff_forall_isUSQuasiInjective_prod.mpr
        fun A B [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          [Module.IsUSQuasiInjective R S A] [Module.IsUSQuasiInjective R S B] ↦
          let _ : IsUSPseudoInjective R S (A × B) := h A B
          hp_to_q (A × B)
    have : Module.IsUSQuasiInjective R S M := hp_to_q M
    exact husqusi.isUSInjective_of_isUSQuasiInjective M

/-- Structural decomposition: every `u`-`S`-pseudo-injective `R`-module in `Type u` is
`u`-`S`-injective if and only if `R` is a `u`-`S`-`Qu`-`S`-`I`-ring and every
`u`-`S`-pseudo-injective `R`-module in `Type u` is `u`-`S`-quasi-injective. -/
theorem forall_isUSPseudoInjective_isUSInjective_iff_isUSQUSIRing :
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M],
      Module.IsUSInjective R S M) ↔
      IsUSQUSIRing R S ∧
        ∀ (M : Type u) [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M],
          Module.IsUSQuasiInjective R S M := by
  refine ⟨fun h ↦ ⟨isUSQUSIRing_iff.mpr fun M [AddCommGroup M] [Module R M]
      [Module.IsUSQuasiInjective R S M] ↦ h M,
    fun M [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M] ↦
      let _ : Module.IsUSInjective R S M := h M; inferInstance⟩,
    fun ⟨husqusi, hpq⟩ M [AddCommGroup M] [Module R M] [IsUSPseudoInjective R S M] ↦
      let _ : Module.IsUSQuasiInjective R S M := hpq M
      husqusi.isUSInjective_of_isUSQuasiInjective M⟩

end PseudoToInjective

/-! ### 5. Non-Degenerate Intended-Domain Separation Witnesses -/

section SeparationWitnesses

/-- In `ℚ × ZMod 4`, `0` does not belong to `Submonoid.powers (1, 0)`, confirming that
`Submonoid.powers (1, 0)` is a genuine multiplicative subset not containing `0`. -/
theorem zero_notMem_powers_one_zero_rat_prod_zmod_four :
    (0 : ℚ × ZMod 4) ∉ Submonoid.powers ((1, 0) : ℚ × ZMod 4) := by
  rintro ⟨n, hn⟩
  have h1 := congrArg (RingHom.fst ℚ (ZMod 4)) hn
  rw [map_pow] at h1
  simp at h1

/-- In `ℚ × ZMod 4`, the idempotent generator `(1, 0)` of `Submonoid.powers (1, 0)` is not a unit,
so `Submonoid.powers (1, 0)` is not contained in `(ℚ × ZMod 4)ˣ`. -/
theorem not_isUnit_one_zero_rat_prod_zmod_four :
    ¬ IsUnit ((1, 0) : ℚ × ZMod 4) := by
  rintro ⟨u, hu⟩
  have hinv : (u : ℚ × ZMod 4).2 * (↑u⁻¹ : ℚ × ZMod 4).2 = 1 :=
    congrArg Prod.snd u.val_inv
  have hu2 : (u : ℚ × ZMod 4).2 = 0 := congrArg Prod.snd hu
  rw [hu2, zero_mul] at hinv
  exact (by decide : (0 : ZMod 4) ≠ 1) hinv

private lemma mem_span_zero_two_rat_prod_zmod_four
    (x : Ideal.span {((0 : ℚ), (2 : ZMod 4))}) :
    (x : ℚ × ZMod 4) = 0 ∨ (x : ℚ × ZMod 4) = (0, 2) := by
  obtain ⟨⟨q, b⟩, hqb⟩ := Ideal.mem_span_singleton.mp x.2
  have hx : (x : ℚ × ZMod 4) = (0, 2 * b) := by
    rw [hqb]
    ext <;> simp
  fin_cases b
  · exact Or.inl (hx.trans (Prod.ext rfl (by decide)))
  · exact Or.inr (hx.trans (Prod.ext rfl (by decide)))
  · exact Or.inl (hx.trans (Prod.ext rfl (by decide)))
  · exact Or.inr (hx.trans (Prod.ext rfl (by decide)))

private lemma isQuasiInjective_span_zero_two_rat_prod_zmod_four :
    Module.IsQuasiInjective (ℚ × ZMod 4) (Ideal.span {((0 : ℚ), (2 : ZMod 4))}) := by
  set I : Ideal (ℚ × ZMod 4) := Ideal.span {((0 : ℚ), (2 : ZMod 4))}
  refine Module.isQuasiInjective_iff.mpr fun K ↦
    (LinearMap.isRelInjective_iff _ _).mpr fun f ↦ ?_
  let g₀ : I := ⟨(0, 2), Ideal.mem_span_singleton_self _⟩
  by_cases hg₀ : g₀ ∈ K
  · have hmem : ∀ x : I, x ∈ K := fun x ↦ by
      rcases mem_span_zero_two_rat_prod_zmod_four x with hx0 | hx2
      · exact (Subtype.ext hx0 : x = 0) ▸ K.zero_mem
      · exact (Subtype.ext hx2 : x = g₀) ▸ hg₀
    exact ⟨f ∘ₗ LinearMap.id.codRestrict K hmem, LinearMap.ext fun _ ↦ rfl⟩
  · refine ⟨0, LinearMap.ext fun k ↦ ?_⟩
    rcases mem_span_zero_two_rat_prod_zmod_four k.1 with hk0 | hk2
    · obtain rfl : k = 0 := Subtype.ext (Subtype.ext hk0)
      simp
    · exact (hg₀ ((Subtype.ext hk2 : k.1 = g₀) ▸ k.2)).elim

private lemma not_injective_span_zero_two_rat_prod_zmod_four :
    ¬ Module.Injective (ℚ × ZMod 4) (Ideal.span {((0 : ℚ), (2 : ZMod 4))}) := by
  set I : Ideal (ℚ × ZMod 4) := Ideal.span {((0 : ℚ), (2 : ZMod 4))}
  intro hInj
  obtain ⟨r, hr⟩ := hInj.out I.subtype I.injective_subtype LinearMap.id
  let g₀ : I := ⟨(0, 2), Ideal.mem_span_singleton_self _⟩
  have hg₀ : r (((0 : ℚ), (2 : ZMod 4)) • (1 : ℚ × ZMod 4)) = g₀ := by
    simpa using hr g₀
  rw [r.map_smul] at hg₀
  have hval : ((0 : ℚ), (2 : ZMod 4)) * (r 1 : ℚ × ZMod 4) = (0, 2) :=
    congrArg Subtype.val hg₀
  rcases mem_span_zero_two_rat_prod_zmod_four (r 1) with hr0 | hr2
  · rw [hr0, mul_zero] at hval
    exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Prod.snd hval).symm
  · rw [hr2] at hval
    have hsnd : (2 : ZMod 4) * 2 = 2 := congrArg Prod.snd hval
    exact (by decide : (2 : ZMod 4) * 2 ≠ 2) hsnd

/-- `ℚ × ZMod 4` is not a `QI`-ring, witnessed by the two-element ideal `Ideal.span {(0, 2)}` which
is quasi-injective over `ℚ × ZMod 4` but not injective. -/
theorem not_isQIRing_rat_prod_zmod_four : ¬ Ring.IsQIRing (ℚ × ZMod 4) := fun h ↦
  not_injective_span_zero_two_rat_prod_zmod_four
    (@Ring.IsQIRing.injective_of_isQuasiInjective (ℚ × ZMod 4) _ h _ _ _
      isQuasiInjective_span_zero_two_rat_prod_zmod_four)

/-- `ℚ × ZMod 4` is not a semisimple ring. -/
theorem not_isSemisimpleRing_rat_prod_zmod_four : ¬ IsSemisimpleRing (ℚ × ZMod 4) :=
  fun _ ↦ not_isQIRing_rat_prod_zmod_four inferInstance

/-- **Example 3.3 (1)** (`\label{ex1}`, lines 285--294): `ℚ × ZMod 4` is a `u`-`S`-semisimple ring
with respect to `S = Submonoid.powers (1, 0)`, strictly separating `Ring.IsUSSemisimpleRing` from
`IsSemisimpleRing` on a non-degenerate pair with `0 ∉ S` and `S ⊈ Rˣ`. -/
theorem isUSSemisimpleRing_rat_prod_zmod_four :
    Ring.IsUSSemisimpleRing (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) := by
  refine Ring.isUSSemisimpleRing_iff_forall_isUSSemisimpleModule.mpr fun M [AddCommGroup M]
    [Module (ℚ × ZMod 4) M] ↦ Module.isUSSemisimpleModule_iff_forall_submodule.mpr fun K ↦ ?_
  let e : ℚ × ZMod 4 := (1, 0)
  let V : Submodule (ℚ × ZMod 4) M :=
    LinearMap.range (LinearMap.lsmul (ℚ × ZMod 4) M ((1, 0) : ℚ × ZMod 4))
  have he_smul : ∀ v : V, e • v.1 = v.1 := fun v ↦ by
    obtain ⟨m, hm⟩ := v.2
    change e • m = v.1 at hm
    have hidem : e * e = e := by ext <;> simp [e]
    rw [← hm, ← mul_smul, hidem]
  let _ : Module ℚ V :=
    { smul := fun q v ↦
        ⟨((q, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1, Submodule.smul_mem _ (q, 0) v.2⟩
      one_smul := fun v ↦ Subtype.ext (he_smul v)
      mul_smul := fun q₁ q₂ v ↦ Subtype.ext (by
        change ((q₁ * q₂, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1 =
          ((q₁, (0 : ZMod 4)) : ℚ × ZMod 4) • (((q₂, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1)
        rw [← mul_smul]
        exact congrArg (· • v.1) (Prod.ext rfl (zero_mul 0).symm))
      smul_zero := fun q ↦ Subtype.ext (smul_zero ((q, (0 : ZMod 4)) : ℚ × ZMod 4))
      smul_add := fun q v₁ v₂ ↦
        Subtype.ext (smul_add ((q, (0 : ZMod 4)) : ℚ × ZMod 4) v₁.1 v₂.1)
      add_smul := fun q₁ q₂ v ↦ Subtype.ext (by
        change ((q₁ + q₂, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1 =
          ((q₁, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1 + ((q₂, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1
        rw [← add_smul]
        exact congrArg (· • v.1) (Prod.ext rfl (add_zero 0).symm))
      zero_smul := fun v ↦ Subtype.ext (zero_smul (ℚ × ZMod 4) v.1) }
  let W : Submodule ℚ V :=
    { carrier := {v : V | v.1 ∈ K}
      zero_mem' := K.zero_mem
      add_mem' := fun ha hb ↦ K.add_mem ha hb
      smul_mem' := fun q v hv ↦ K.smul_mem (q, 0) hv }
  obtain ⟨W', hWW'⟩ := exists_isCompl W
  let p : V →ₗ[ℚ] W := W.projectionOnto W' hWW'
  let ι : M → V := fun m ↦ ⟨e • m, ⟨m, rfl⟩⟩
  have hsmul_val : ∀ (c : ℚ × ZMod 4) (v : V), c • v.1 = (c.1 • v).1 := fun c v ↦ by
    change c • v.1 = ((c.1, (0 : ZMod 4)) : ℚ × ZMod 4) • v.1
    conv_lhs => rw [← he_smul v]
    rw [← mul_smul]
    exact congrArg (· • v.1) (Prod.ext (mul_one c.1) (mul_zero c.2))
  let r : M →ₗ[ℚ × ZMod 4] K :=
    { toFun := fun m ↦ ⟨(p (ι m)).1.1, (p (ι m)).2⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (by
        have hι : ι (m₁ + m₂) = ι m₁ + ι m₂ := Subtype.ext (smul_add e m₁ m₂)
        change (p (ι (m₁ + m₂))).1.1 = (p (ι m₁)).1.1 + (p (ι m₂)).1.1
        rw [hι, p.map_add]; rfl)
      map_smul' := fun c m ↦ Subtype.ext (by
        have hι : ι (c • m) = c.1 • ι m := Subtype.ext (by
          change e • (c • m) = ((c.1, (0 : ZMod 4)) : ℚ × ZMod 4) • (e • m)
          rw [← mul_smul, ← mul_smul]
          exact congrArg (· • m) (Prod.ext ((one_mul c.1).trans (mul_one c.1).symm)
            ((zero_mul c.2).trans (mul_zero 0).symm)))
        change (p (ι (c • m))).1.1 = c • (p (ι m)).1.1
        rw [hι, p.map_smul, hsmul_val c (p (ι m)).1]; rfl) }
  refine LinearMap.isUSSplit_iff.mpr ⟨e, Submonoid.mem_powers e, r, LinearMap.ext fun k ↦ ?_⟩
  apply Subtype.ext
  let wk : W := ⟨ι k.1, K.smul_mem e k.2⟩
  have hpwk : p wk.1 = wk := Submodule.projectionOnto_apply_left hWW' wk
  exact congrArg (fun w : W ↦ w.1.1) hpwk

/-- `ℚ × ZMod 4` is a `u`-`S`-`Qu`-`S`-`I`-ring with respect to `S = Submonoid.powers (1, 0)`. -/
theorem isUSQUSIRing_rat_prod_zmod_four :
    IsUSQUSIRing (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) :=
  let _ := isUSSemisimpleRing_rat_prod_zmod_four; inferInstance

/-- **Example 3.3 (2)** (`\label{ex1}`, lines 285--294): `ℚ × ZMod 4` is a `Qu`-`S`-`I`-ring
with respect to `S = Submonoid.powers (1, 0)`, strictly separating `IsQUSIRing` from
`Ring.IsQIRing`. -/
theorem isQUSIRing_rat_prod_zmod_four :
    IsQUSIRing (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) :=
  let _ := isUSSemisimpleRing_rat_prod_zmod_four; inferInstance

/-- Over `ℚ × ZMod 4` with `S = Submonoid.powers (1, 0)`, every `u`-`S`-pseudo-injective module is
`u`-`S`-injective and binary products of `u`-`S`-pseudo-injective modules remain
`u`-`S`-pseudo-injective, witnessing both equivalent conditions of
`forall_isUSPseudoInjective_isUSInjective_iff_prod` on a non-semisimple, non-`QI` ring with
`0 ∉ S` and `S ⊈ Rˣ`. -/
theorem isUSPseudoInjective_prod_witness_rat_prod_zmod_four :
    (∀ (M : Type) [AddCommGroup M] [Module (ℚ × ZMod 4) M]
      [IsUSPseudoInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) M],
      Module.IsUSInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) M) ∧
    (∀ (M N : Type) [AddCommGroup M] [Module (ℚ × ZMod 4) M]
      [AddCommGroup N] [Module (ℚ × ZMod 4) N]
      [IsUSPseudoInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) M]
      [IsUSPseudoInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) N],
      IsUSPseudoInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) (M × N)) := by
  have h1 : ∀ (M : Type) [AddCommGroup M] [Module (ℚ × ZMod 4) M]
      [IsUSPseudoInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) M],
      Module.IsUSInjective (ℚ × ZMod 4) (Submonoid.powers ((1, 0) : ℚ × ZMod 4)) M :=
    fun M [AddCommGroup M] [Module (ℚ × ZMod 4) M] [_] ↦
      (Ring.isUSSemisimpleRing_iff_forall_isUSInjective.mp
        isUSSemisimpleRing_rat_prod_zmod_four) M
  exact ⟨h1, forall_isUSPseudoInjective_isUSInjective_iff_prod.mp h1⟩

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, `ℤ` is not a `Qu`-`S`-`I`-ring, since
`ZMod 2` is quasi-injective over `ℤ` (`Module.isQuasiInjective_int_zmod_two`) but not
`u`-`S`-injective (`Module.not_isUSInjective_zmod_two_span_two`). -/
theorem not_isQUSIRing_int_span_two :
    ¬ IsQUSIRing ℤ (Ideal.span {(2 : ℤ)}).primeCompl := fun h ↦ by
  have : Module.IsQuasiInjective ℤ (ZMod 2) := Module.isQuasiInjective_int_zmod_two
  exact Module.not_isUSInjective_zmod_two_span_two (h.isUSInjective_of_isQuasiInjective (ZMod 2))

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, `ℤ` is not a `u`-`S`-`Qu`-`S`-`I`-ring.
-/
theorem not_isUSQUSIRing_int_span_two :
    ¬ IsUSQUSIRing ℤ (Ideal.span {(2 : ℤ)}).primeCompl :=
  fun _ ↦ not_isQUSIRing_int_span_two inferInstance

/-- At the maximal ideal `(2)` of `ℤ`, `ℤ` is not a `Qu`-`(2)`-`I`-ring. -/
theorem not_isQUPIRing_int_span_two : ¬ IsQUPIRing ℤ (Ideal.span {(2 : ℤ)}) :=
  fun h ↦ not_isQUSIRing_int_span_two (isQUPIRing_iff.mp h)

/-- At the maximal ideal `(2)` of `ℤ`, `ℤ` is not a `u`-`(2)`-`Qu`-`(2)`-`I`-ring. -/
theorem not_isUPQUPIRing_int_span_two : ¬ IsUPQUPIRing ℤ (Ideal.span {(2 : ℤ)}) :=
  fun h ↦ not_isUSQUSIRing_int_span_two (isUPQUPIRing_iff.mp h)

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, binary products of
`u`-`S`-pseudo-injective `ℤ`-modules are not necessarily `u`-`S`-pseudo-injective. -/
theorem not_forall_isUSPseudoInjective_prod_int_span_two :
    ¬ ∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
      [IsUSPseudoInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl M]
      [IsUSPseudoInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl N],
      IsUSPseudoInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (M × N) := fun h ↦ by
  have h1 := (forall_isUSPseudoInjective_isUSInjective_iff_prod
      (R := ℤ) (S := (Ideal.span {(2 : ℤ)}).primeCompl)).mpr
    fun M N [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] [_] [_] ↦
      Subsingleton.elim (AddCommGroup.toIntModule (M × N)) Prod.instModule ▸ h M N
  have : Module.IsUSQuasiInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2) :=
    Module.isUSQuasiInjective_zmod_two_span_two
  exact Module.not_isUSInjective_zmod_two_span_two (h1 (ZMod 2))

end SeparationWitnesses

end Papers.arxiv_2509_05843
