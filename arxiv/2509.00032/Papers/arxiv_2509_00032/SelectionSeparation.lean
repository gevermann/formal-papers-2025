module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic van der Zypen, "${\Omega\choose T}\neq
   {\Omega\choose \Gamma}$", arXiv:2509.00032 (v1), https://arxiv.org/abs/2509.00032v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_00032.AlephOneDownSet

/-!
# Proposition 2.1 and the Separation $\binom{\Omega}{\mathrm{T}} \neq \binom{\Omega}{\Gamma}$

Second module of the Lean 4 formalization (under standard Lean axioms) of Dominic van der Zypen,
*${\Omega \choose T}\neq {\Omega \choose \Gamma}$* (`arXiv:2509.00032v1`), proving all four parts
of Proposition 2.1 on `Papers.arxiv_2509_00032.AlephOneDownSet`, establishing the
main separation theorems between $\binom{\Omega}{\mathrm{T}}$ and $\binom{\Omega}{\Gamma}$
(the Gerlits--Nagy $\gamma$-property), and formalizing counterexamples and repaired intermediate
lemmas for two minor typographical slips in the paper's proof of Proposition 2.1.

## Main declarations

- **Proposition 2.1 and cover-collection identities on `AlephOneDownSet`**:
  - `Papers.arxiv_2509_00032.mem_properOpenCovers_alephOneDownSet_iff`,
    `Papers.arxiv_2509_00032.mem_properOpenCovers_alephOneDownSet_iff_isProperCover`
  - `Papers.arxiv_2509_00032.isLargeCover_of_properCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.mem_largeOpenCovers_of_properCover_alephOneDownSet`
  - `Papers.arxiv_2509_00032.isOmegaCover_of_properCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.mem_omegaOpenCovers_of_properCover_alephOneDownSet`
  - `Papers.arxiv_2509_00032.isTCover_of_properCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.mem_tOpenCovers_of_properCover_alephOneDownSet`
  - `Papers.arxiv_2509_00032.not_isGammaCover_of_subset_isOpen_alephOneDownSet`,
    `Papers.arxiv_2509_00032.not_isGammaCover_of_properCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.not_mem_gammaOpenCovers_alephOneDownSet`
  - `Papers.arxiv_2509_00032.alephOneDownSet_cover_properties`
  - `Papers.arxiv_2509_00032.largeOpenCovers_alephOneDownSet`,
    `Papers.arxiv_2509_00032.omegaOpenCovers_alephOneDownSet`,
    `Papers.arxiv_2509_00032.tOpenCovers_alephOneDownSet`,
    `Papers.arxiv_2509_00032.tOpenCovers_eq_omegaOpenCovers_alephOneDownSet`,
    `Papers.arxiv_2509_00032.gammaOpenCovers_alephOneDownSet`
  - `Papers.arxiv_2509_00032.initialSegmentCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.exists_properCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.nonempty_properOpenCovers_alephOneDownSet`,
    `Papers.arxiv_2509_00032.nonempty_omegaOpenCovers_alephOneDownSet`
- **Main separation theorems (`arXiv:2509.00032v1`, Abstract and Section 2)**:
  - `Papers.arxiv_2509_00032.hasSubcoverSelection_omega_t_alephOneDownSet`
  - `Papers.arxiv_2509_00032.not_hasSubcoverSelection_omega_gamma_alephOneDownSet`
  - `Papers.arxiv_2509_00032.not_hasGammaProperty_alephOneDownSet`
  - `Papers.arxiv_2509_00032.omega_t_ne_omega_gamma_alephOneDownSet`
  - `Papers.arxiv_2509_00032.exists_topologicalSpace_omega_t_not_omega_gamma`
  - `Papers.arxiv_2509_00032.omega_choose_t_ne_omega_choose_gamma`
  - `Papers.arxiv_2509_00032.hasSubcoverSelection_omega_t_withLowerSet_Iio_omega_one`,
    `Papers.arxiv_2509_00032.not_hasSubcoverSelection_omega_gamma_withLowerSet_Iio_omega_one`
- **Proof-step formalization notes for Proposition 2.1**:
  - `Papers.arxiv_2509_00032.not_exists_sUnion_eq_Iio_of_isProperCover_alephOneDownSet`,
    `Papers.arxiv_2509_00032.existsUnique_sUnion_eq_Iio_of_finite_alephOneDownSet`,
    `Papers.arxiv_2509_00032.exists_sUnion_subset_Iio_of_finite_alephOneDownSet`
  - `Papers.arxiv_2509_00032.pointStar_sdiff_pointStar_eq_empty_of_le_alephOneDownSet`,
    `Papers.arxiv_2509_00032.exists_lt_pointStar_sdiff_infinite_alephOneDownSet`

## Source correspondence

- Source paper: Dominic van der Zypen, *${\Omega \choose T}\neq {\Omega \choose \Gamma}$*,
  `arXiv:2509.00032v1` (`omega_t_vs_omega_gamma.tex`).
- Section 2, Proposition 2.1 (`\label{main}`, lines 82–91):
  - Part (1): `isLargeCover_of_properCover_alephOneDownSet`
  - Part (2): `isOmegaCover_of_properCover_alephOneDownSet`
  - Part (3): `isTCover_of_properCover_alephOneDownSet`
  - Part (4): `not_isGammaCover_of_subset_isOpen_alephOneDownSet`,
    `not_isGammaCover_of_properCover_alephOneDownSet`
  - Combined statement: `alephOneDownSet_cover_properties`.
- Abstract (lines 24–28) and Section 2 concluding separation and Gerlits--Nagy remark
  (lines 123–138): `hasSubcoverSelection_omega_t_alephOneDownSet`,
  `not_hasSubcoverSelection_omega_gamma_alephOneDownSet`,
  `not_hasGammaProperty_alephOneDownSet`,
  `omega_t_ne_omega_gamma_alephOneDownSet`,
  `exists_topologicalSpace_omega_t_not_omega_gamma`,
  `omega_choose_t_ne_omega_choose_gamma` (together with
  `Topology.HasSubcoverSelection.omega_t_of_omega_gamma` from
  `PaperLib.Topology.SelectionPrinciples.ThickCovers`).

## Formalization Notes

All statements in `arXiv:2509.00032v1` (Proposition 2.1(1)–(4) and the separation of
$\binom{\Omega}{\mathrm{T}}$ from $\binom{\Omega}{\Gamma}$) hold verbatim. Two minor typographical
slips appear in intermediate proof lines of Proposition 2.1 and are documented with formal
witnesses at the end of this module (see also `README.md#formalization-notes`):

1. **Line 96 (proof of Proposition 2.1(1))**: writes $\beta := \bigcup \mathcal{U} \in \aleph_1$
   instead of the union $\bigcup \{U_1, \ldots, U_n\}$ of the finite subfamily covering $\alpha$.
   For any proper cover $\mathcal{U}$, `⋃₀ 𝒰 = Set.univ` is not a proper initial segment
   `Set.Iio β` (`not_exists_sUnion_eq_Iio_of_isProperCover_alephOneDownSet`), whereas for every
   finite subfamily $\mathcal{F}$ of proper open sets, `⋃₀ ℱ` equals `Set.Iio β` for a unique
   $\beta \in \aleph_1$ (`existsUnique_sUnion_eq_Iio_of_finite_alephOneDownSet`).
2. **Lines 107–109 (proof of Proposition 2.1(3))**: assumes $\alpha < \beta$ and writes
   $\mathcal{U}_\alpha \setminus \mathcal{U}_\beta = \emptyset$. Because open sets are downward
   closed, $\alpha \le \beta$ implies $\mathcal{U}_\beta \subseteq \mathcal{U}_\alpha$, so it is
   the reverse difference $\mathcal{U}_\beta \setminus \mathcal{U}_\alpha$ that vanishes
   (`pointStar_sdiff_pointStar_eq_empty_of_le_alephOneDownSet`), whereas
   $\mathcal{U}_\alpha \setminus \mathcal{U}_\beta$ can be infinite (witnessed by $\alpha = 0 <
   \omega = \beta$ for the initial-segment cover in
   `exists_lt_pointStar_sdiff_infinite_alephOneDownSet`). Since $t$-covers only require one of the
   two star differences to be finite, Proposition 2.1(3) is unaffected.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2509_00032

open Set TopologicalSpace Topology
open scoped Topology.WithLowerSet

/-! ### Proposition 2.1 (`\label{main}`, lines 82–91) and cover collections on `AlephOneDownSet` -/

/-- A family `𝒰` belongs to `properOpenCovers AlephOneDownSet` if and only if every member of `𝒰`
belongs to $\tau \setminus \{\aleph_1\}$ (`IsOpen U ∧ U ≠ Set.univ`) and `⋃₀ 𝒰 = Set.univ`. -/
theorem mem_properOpenCovers_alephOneDownSet_iff {𝒰 : Set (Set AlephOneDownSet.{u})} :
    𝒰 ∈ properOpenCovers AlephOneDownSet.{u} ↔
      (∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) ∧ ⋃₀ 𝒰 = Set.univ := by
  rw [mem_properOpenCovers_iff, isProperCover_iff]
  exact ⟨fun ⟨hopen, hcov, huniv⟩ ↦
      ⟨fun U hU ↦ ⟨hopen U hU, fun hEq ↦ huniv (hEq ▸ hU)⟩, hcov⟩,
    fun ⟨hsub, hcov⟩ ↦ ⟨fun U hU ↦ (hsub U hU).1, hcov, fun huniv ↦ (hsub _ huniv).2 rfl⟩⟩

/-- Equivalence between membership in `properOpenCovers AlephOneDownSet` and the hypotheses
`(∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) ∧ IsProperCover 𝒰`. -/
theorem mem_properOpenCovers_alephOneDownSet_iff_isProperCover
    {𝒰 : Set (Set AlephOneDownSet.{u})} :
    𝒰 ∈ properOpenCovers AlephOneDownSet.{u} ↔
      (∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) ∧ IsProperCover 𝒰 := by
  rw [mem_properOpenCovers_alephOneDownSet_iff, isProperCover_iff]
  exact ⟨fun ⟨hsub, hcov⟩ ↦ ⟨hsub, hcov, fun huniv ↦ (hsub _ huniv).2 rfl⟩,
    fun ⟨hsub, hcov, _⟩ ↦ ⟨hsub, hcov⟩⟩

/-- Every proper cover of `AlephOneDownSet` by proper open subsets is a large cover. -/
theorem isLargeCover_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    IsLargeCover 𝒰 :=
  Topology.IsLowerSet.isLargeCover_of_mem_properOpenCovers
    (mem_properOpenCovers_alephOneDownSet_iff_isProperCover.mpr ⟨hsub, hcov⟩)

/-- Every proper cover of `AlephOneDownSet` by proper open subsets belongs to
`largeOpenCovers AlephOneDownSet`. -/
theorem mem_largeOpenCovers_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    𝒰 ∈ largeOpenCovers AlephOneDownSet.{u} :=
  mem_largeOpenCovers_iff.mpr
    ⟨fun U hU ↦ (hsub U hU).1, isLargeCover_of_properCover_alephOneDownSet hsub hcov⟩

/-- Every proper cover of `AlephOneDownSet` by proper open subsets is an $\omega$-cover. -/
theorem isOmegaCover_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    IsOmegaCover 𝒰 :=
  Topology.IsLowerSet.isOmegaCover_of_mem_properOpenCovers
    (mem_properOpenCovers_alephOneDownSet_iff_isProperCover.mpr ⟨hsub, hcov⟩)

/-- Every proper cover of `AlephOneDownSet` by proper open subsets belongs to
`omegaOpenCovers AlephOneDownSet`. -/
theorem mem_omegaOpenCovers_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    𝒰 ∈ omegaOpenCovers AlephOneDownSet.{u} :=
  mem_omegaOpenCovers_iff.mpr
    ⟨fun U hU ↦ (hsub U hU).1, isOmegaCover_of_properCover_alephOneDownSet hsub hcov⟩

/-- Every proper cover of `AlephOneDownSet` by proper open subsets is a $t$-cover. -/
theorem isTCover_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    IsTCover 𝒰 :=
  IsLowerSet.isTCover_of_mem_properOpenCovers
    (mem_properOpenCovers_alephOneDownSet_iff_isProperCover.mpr ⟨hsub, hcov⟩)

/-- Every proper cover of `AlephOneDownSet` by proper open subsets belongs to
`tOpenCovers AlephOneDownSet`. -/
theorem mem_tOpenCovers_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    𝒰 ∈ tOpenCovers AlephOneDownSet.{u} :=
  mem_tOpenCovers_iff.mpr
    ⟨fun U hU ↦ (hsub U hU).1, isTCover_of_properCover_alephOneDownSet hsub hcov⟩

/-- No family of open subsets of `AlephOneDownSet` is a $\gamma$-cover. -/
theorem not_isGammaCover_of_subset_isOpen_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    ¬ IsGammaCover 𝒰 := fun hgam ↦
  Topology.IsLowerSet.not_mem_gammaOpenCovers_of_aleph0_lt_cof
    aleph0_lt_cof_typeLT_alephOneDownSet 𝒰
    (mem_gammaOpenCovers_iff.mpr ⟨hopen, hgam⟩)

/-- No proper open cover of `AlephOneDownSet` is a $\gamma$-cover. -/
theorem not_isGammaCover_of_properCover_alephOneDownSet {𝒰 : Set (Set AlephOneDownSet.{u})}
    (h𝒰 : 𝒰 ∈ properOpenCovers AlephOneDownSet.{u}) :
    ¬ IsGammaCover 𝒰 :=
  not_isGammaCover_of_subset_isOpen_alephOneDownSet (mem_properOpenCovers_iff.mp h𝒰).1

/-- No family of subsets of `AlephOneDownSet` belongs to `gammaOpenCovers AlephOneDownSet`. -/
theorem not_mem_gammaOpenCovers_alephOneDownSet (𝒰 : Set (Set AlephOneDownSet.{u})) :
    𝒰 ∉ gammaOpenCovers AlephOneDownSet.{u} :=
  Topology.IsLowerSet.not_mem_gammaOpenCovers_of_aleph0_lt_cof
    aleph0_lt_cof_typeLT_alephOneDownSet 𝒰

/-- If `𝒰` is a proper cover of `AlephOneDownSet` by proper open subsets, then `𝒰` is a large
cover, an $\omega$-cover, and a $t$-cover, and is never a $\gamma$-cover. -/
theorem alephOneDownSet_cover_properties {𝒰 : Set (Set AlephOneDownSet.{u})}
    (hsub : ∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) (hcov : IsProperCover 𝒰) :
    IsLargeCover 𝒰 ∧ IsOmegaCover 𝒰 ∧ IsTCover 𝒰 ∧ ¬ IsGammaCover 𝒰 :=
  ⟨isLargeCover_of_properCover_alephOneDownSet hsub hcov,
    isOmegaCover_of_properCover_alephOneDownSet hsub hcov,
    isTCover_of_properCover_alephOneDownSet hsub hcov,
    not_isGammaCover_of_subset_isOpen_alephOneDownSet fun U hU ↦ (hsub U hU).1⟩

/-- On `AlephOneDownSet`, large open covers coincide with proper open covers. -/
theorem largeOpenCovers_alephOneDownSet :
    largeOpenCovers AlephOneDownSet.{u} = properOpenCovers AlephOneDownSet.{u} :=
  Topology.IsLowerSet.largeOpenCovers_eq_properOpenCovers AlephOneDownSet.{u}

/-- On `AlephOneDownSet`, open $\omega$-covers coincide with proper open covers. -/
theorem omegaOpenCovers_alephOneDownSet :
    omegaOpenCovers AlephOneDownSet.{u} = properOpenCovers AlephOneDownSet.{u} :=
  Topology.IsLowerSet.omegaOpenCovers_eq_properOpenCovers AlephOneDownSet.{u}

/-- On `AlephOneDownSet`, open $t$-covers coincide with proper open covers. -/
theorem tOpenCovers_alephOneDownSet :
    tOpenCovers AlephOneDownSet.{u} = properOpenCovers AlephOneDownSet.{u} :=
  IsLowerSet.tOpenCovers_eq_properOpenCovers AlephOneDownSet.{u}

/-- On `AlephOneDownSet`, open $t$-covers coincide with open $\omega$-covers. -/
theorem tOpenCovers_eq_omegaOpenCovers_alephOneDownSet :
    tOpenCovers AlephOneDownSet.{u} = omegaOpenCovers AlephOneDownSet.{u} :=
  IsLowerSet.tOpenCovers_eq_omegaOpenCovers AlephOneDownSet.{u}

/-- On `AlephOneDownSet`, the collection of open $\gamma$-covers is empty. -/
theorem gammaOpenCovers_alephOneDownSet :
    gammaOpenCovers AlephOneDownSet.{u} = ∅ :=
  Topology.IsLowerSet.gammaOpenCovers_eq_empty_of_aleph0_lt_cof _
    aleph0_lt_cof_typeLT_alephOneDownSet

/-- The family `Set.range Set.Iio` of all principal initial segments $[0, \beta)$ for
$\beta \in \aleph_1$ is a proper open cover of `AlephOneDownSet`. -/
theorem initialSegmentCover_alephOneDownSet :
    Set.range (Set.Iio : AlephOneDownSet.{u} → Set AlephOneDownSet.{u}) ∈
      properOpenCovers AlephOneDownSet.{u} := by
  rw [← omegaOpenCovers_alephOneDownSet]
  exact Topology.IsLowerSet.range_Iio_mem_omegaOpenCovers AlephOneDownSet.{u}

/-- Non-vacuity witness: there exists a family `𝒰` of proper open subsets of `AlephOneDownSet`
forming a proper cover (`IsProperCover 𝒰`). -/
theorem exists_properCover_alephOneDownSet :
    ∃ 𝒰 : Set (Set AlephOneDownSet.{u}),
      (∀ U ∈ 𝒰, IsOpen U ∧ U ≠ Set.univ) ∧ IsProperCover 𝒰 :=
  ⟨_, mem_properOpenCovers_alephOneDownSet_iff_isProperCover.mp
    initialSegmentCover_alephOneDownSet⟩

/-- `AlephOneDownSet` admits a proper open cover. -/
theorem nonempty_properOpenCovers_alephOneDownSet :
    (properOpenCovers AlephOneDownSet.{u}).Nonempty :=
  ⟨_, initialSegmentCover_alephOneDownSet⟩

/-- `AlephOneDownSet` admits an open $\omega$-cover. -/
theorem nonempty_omegaOpenCovers_alephOneDownSet :
    (omegaOpenCovers AlephOneDownSet.{u}).Nonempty :=
  Topology.IsLowerSet.nonempty_omegaOpenCovers_of_noMaxOrder AlephOneDownSet.{u}

/-! ### Main separation theorems (Abstract lines 24–28, Section 2 lines 123–138) -/

/-- The space `AlephOneDownSet` satisfies the subcover selection principle
$\binom{\Omega}{\mathrm{T}}$. -/
theorem hasSubcoverSelection_omega_t_alephOneDownSet :
    HasSubcoverSelection
      (omegaOpenCovers AlephOneDownSet.{u}) (tOpenCovers AlephOneDownSet.{u}) := by
  rw [tOpenCovers_eq_omegaOpenCovers_alephOneDownSet]
  exact HasSubcoverSelection.refl _

/-- The space `AlephOneDownSet` fails the subcover selection principle
$\binom{\Omega}{\Gamma}$. -/
theorem not_hasSubcoverSelection_omega_gamma_alephOneDownSet :
    ¬ HasSubcoverSelection
      (omegaOpenCovers AlephOneDownSet.{u}) (gammaOpenCovers AlephOneDownSet.{u}) :=
  not_hasSubcoverSelection_of_nonempty_of_eq_empty
    nonempty_omegaOpenCovers_alephOneDownSet gammaOpenCovers_alephOneDownSet

/-- The space `AlephOneDownSet` does not have the Gerlits--Nagy $\gamma$-property. -/
theorem not_hasGammaProperty_alephOneDownSet : ¬ HasGammaProperty AlephOneDownSet.{u} := by
  rw [← hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff]
  exact not_hasSubcoverSelection_omega_gamma_alephOneDownSet

/-- On `AlephOneDownSet`, the propositions $\binom{\Omega}{\mathrm{T}}$ and
$\binom{\Omega}{\Gamma}$ are not equal. -/
theorem omega_t_ne_omega_gamma_alephOneDownSet :
    HasSubcoverSelection
      (omegaOpenCovers AlephOneDownSet.{u}) (tOpenCovers AlephOneDownSet.{u}) ≠
      HasSubcoverSelection
        (omegaOpenCovers AlephOneDownSet.{u}) (gammaOpenCovers AlephOneDownSet.{u}) :=
  fun hEq ↦
    not_hasSubcoverSelection_omega_gamma_alephOneDownSet
      (hEq ▸ hasSubcoverSelection_omega_t_alephOneDownSet)

/-- There exists a topological space (in any universe `u`) satisfying $\binom{\Omega}{\mathrm{T}}$
and failing $\binom{\Omega}{\Gamma}$. -/
theorem exists_topologicalSpace_omega_t_not_omega_gamma :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      HasSubcoverSelection (omegaOpenCovers X) (tOpenCovers X) ∧
        ¬ HasSubcoverSelection (omegaOpenCovers X) (gammaOpenCovers X) :=
  ⟨AlephOneDownSet.{u}, inferInstance, hasSubcoverSelection_omega_t_alephOneDownSet,
    not_hasSubcoverSelection_omega_gamma_alephOneDownSet⟩

/-- As properties of topological spaces, the subcover selection principles
$\binom{\Omega}{\mathrm{T}}$ and $\binom{\Omega}{\Gamma}$ are not equal. -/
theorem omega_choose_t_ne_omega_choose_gamma :
    (fun (X : Type u) (_ : TopologicalSpace X) ↦
      HasSubcoverSelection (omegaOpenCovers X) (tOpenCovers X)) ≠
    (fun (X : Type u) (_ : TopologicalSpace X) ↦
      HasSubcoverSelection (omegaOpenCovers X) (gammaOpenCovers X)) := by
  intro hEq
  exact omega_t_ne_omega_gamma_alephOneDownSet.{u}
    (congrArg (fun P ↦ P AlephOneDownSet.{u} inferInstance) hEq)

/-- The initial-segment model `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` satisfies the
subcover selection principle $\binom{\Omega}{\mathrm{T}}$. -/
theorem hasSubcoverSelection_omega_t_withLowerSet_Iio_omega_one :
    HasSubcoverSelection
      (omegaOpenCovers (WithLowerSet (Set.Iio (Ordinal.omega.{u} 1))))
      (tOpenCovers (WithLowerSet (Set.Iio (Ordinal.omega.{u} 1)))) :=
  IsLowerSet.hasSubcoverSelection_omegaOpenCovers_tOpenCovers _

/-- The initial-segment model `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` fails the
subcover selection principle $\binom{\Omega}{\Gamma}$. -/
theorem not_hasSubcoverSelection_omega_gamma_withLowerSet_Iio_omega_one :
    ¬ HasSubcoverSelection
      (omegaOpenCovers (WithLowerSet (Set.Iio (Ordinal.omega.{u} 1))))
      (gammaOpenCovers (WithLowerSet (Set.Iio (Ordinal.omega.{u} 1)))) :=
  not_hasSubcoverSelection_of_nonempty_of_eq_empty
    WithLowerSet.nonempty_omegaOpenCovers_withLowerSet_Iio_omega_one
    WithLowerSet.gammaOpenCovers_withLowerSet_Iio_omega_one

/-! ### Proof-step discrepancy witnesses on `AlephOneDownSet` (lines 96 and 107–109) -/

/-- For any proper cover `𝒰` of `AlephOneDownSet`, its union `⋃₀ 𝒰` equals `Set.univ` and is
therefore never a proper initial segment `Set.Iio β` for any `β : AlephOneDownSet`. -/
theorem not_exists_sUnion_eq_Iio_of_isProperCover_alephOneDownSet
    {𝒰 : Set (Set AlephOneDownSet.{u})} (hcov : IsProperCover 𝒰) :
    ¬ ∃ β : AlephOneDownSet.{u}, ⋃₀ 𝒰 = Set.Iio β := by
  rintro ⟨β, hEq⟩
  rw [(isProperCover_iff.mp hcov).1] at hEq
  exact lt_irrefl β (show β ∈ Set.Iio β from hEq.symm ▸ Set.mem_univ β)

/-- For any finite family `ℱ` of proper open subsets of `AlephOneDownSet`, the union `⋃₀ ℱ` is
itself a proper initial segment `Set.Iio β` for a unique `β : AlephOneDownSet`. -/
theorem existsUnique_sUnion_eq_Iio_of_finite_alephOneDownSet
    {ℱ : Set (Set AlephOneDownSet.{u})} (hfin : ℱ.Finite)
    (hsub : ∀ U ∈ ℱ, IsOpen U ∧ U ≠ Set.univ) :
    ∃! β : AlephOneDownSet.{u}, ⋃₀ ℱ = Set.Iio β := by
  have hopen : IsOpen (⋃₀ ℱ) := isOpen_sUnion fun U hU ↦ (hsub U hU).1
  have hne : ⋃₀ ℱ ≠ Set.univ := fun hcov ↦
    Topology.IsLowerSet.not_mem_properOpenCovers_of_countable_of_aleph0_lt_cof
      aleph0_lt_cof_typeLT_alephOneDownSet hfin.countable
      (mem_properOpenCovers_alephOneDownSet_iff.mpr ⟨hsub, hcov⟩)
  exact existsUnique_eq_Iio_of_isOpen_ne_univ_alephOneDownSet hopen hne

/-- Every finite family `ℱ` of proper open subsets of `AlephOneDownSet` has union bounded inside a
proper initial segment `Set.Iio β`. -/
theorem exists_sUnion_subset_Iio_of_finite_alephOneDownSet
    {ℱ : Set (Set AlephOneDownSet.{u})} (hfin : ℱ.Finite)
    (hsub : ∀ U ∈ ℱ, IsOpen U ∧ U ≠ Set.univ) :
    ∃ β : AlephOneDownSet.{u}, ⋃₀ ℱ ⊆ Set.Iio β := by
  obtain ⟨β, hβ, -⟩ := existsUnique_sUnion_eq_Iio_of_finite_alephOneDownSet hfin hsub
  exact ⟨β, hβ.subset⟩

/-- For any open family `𝒰` on `AlephOneDownSet` and any `α ≤ β`, every member of `𝒰` containing
`β` also contains `α`, so `pointStar 𝒰 β \ pointStar 𝒰 α = ∅`. -/
theorem pointStar_sdiff_pointStar_eq_empty_of_le_alephOneDownSet
    {𝒰 : Set (Set AlephOneDownSet.{u})} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    {α β : AlephOneDownSet.{u}} (hαβ : α ≤ β) :
    pointStar 𝒰 β \ pointStar 𝒰 α = ∅ :=
  IsLowerSet.pointStar_sdiff_pointStar_eq_empty_of_le hopen hαβ

/-- There exist a proper open cover `𝒰` of `AlephOneDownSet` and points `α < β` in
`AlephOneDownSet` such that `(pointStar 𝒰 α \ pointStar 𝒰 β).Infinite` (in particular
`pointStar 𝒰 α \ pointStar 𝒰 β ≠ ∅`), while `pointStar 𝒰 β \ pointStar 𝒰 α = ∅`. -/
theorem exists_lt_pointStar_sdiff_infinite_alephOneDownSet :
    ∃ 𝒰 ∈ properOpenCovers AlephOneDownSet.{u},
      ∃ α β : AlephOneDownSet.{u},
        α < β ∧ (pointStar 𝒰 α \ pointStar 𝒰 β).Infinite ∧
          pointStar 𝒰 β \ pointStar 𝒰 α = ∅ := by
  let 𝒰 : Set (Set AlephOneDownSet.{u}) := Set.range Set.Iio
  have h𝒰 : 𝒰 ∈ properOpenCovers AlephOneDownSet.{u} := initialSegmentCover_alephOneDownSet
  let α : AlephOneDownSet.{u} := AlephOneDownSet.zero
  let β : AlephOneDownSet.{u} := AlephOneDownSet.omega
  have hαβ : α < β := AlephOneDownSet.zero_lt_omega
  let γ : ℕ → AlephOneDownSet.{u} := fun n ↦
    AlephOneDownSet.ofOrdinal ((n + 1 : ℕ) : Ordinal.{u})
      ((Ordinal.natCast_lt_omega0 (n + 1)).trans Ordinal.omega0_lt_omega_one)
  let f : ℕ → Set AlephOneDownSet.{u} := fun n ↦ Set.Iio (γ n)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hγ : γ m = γ n := Set.Iio_injective hmn
    have hord : ((m + 1 : ℕ) : Ordinal.{u}) = ((n + 1 : ℕ) : Ordinal.{u}) :=
      (AlephOneDownSet.ofOrdinal_inj _ _).mp hγ
    exact Nat.succ_injective (Nat.cast_injective hord)
  have hf_sub : Set.range f ⊆ pointStar 𝒰 α \ pointStar 𝒰 β := by
    rintro _ ⟨n, rfl⟩
    rw [pointStar_sdiff_pointStar_eq]
    refine ⟨⟨γ n, rfl⟩, ?_, ?_⟩
    · change AlephOneDownSet.zero < γ n
      rw [AlephOneDownSet.zero_def, AlephOneDownSet.ofOrdinal_lt_ofOrdinal, ← Nat.cast_zero,
        Nat.cast_lt]
      exact Nat.succ_pos n
    · change ¬ (AlephOneDownSet.omega < γ n)
      rw [AlephOneDownSet.omega_def, AlephOneDownSet.ofOrdinal_lt_ofOrdinal]
      exact (Ordinal.natCast_lt_omega0 (n + 1)).not_gt
  refine ⟨𝒰, h𝒰, α, β, hαβ, (Set.infinite_range_of_injective hf_inj).mono hf_sub,
    pointStar_sdiff_pointStar_eq_empty_of_le_alephOneDownSet
      (mem_properOpenCovers_iff.mp h𝒰).1 hαβ.le⟩

end Papers.arxiv_2509_00032

end
