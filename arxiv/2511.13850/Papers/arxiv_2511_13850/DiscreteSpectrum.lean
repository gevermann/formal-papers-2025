module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Maps.Condensation
public import PaperLib.Topology.Metrizable.TychonoffCube
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.WithTopology

import PaperLib.Topology.Compactification.Parovichenko
import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
import Papers.arxiv_2511_13850.PositiveResults
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# The Separable Compact Cardinality Spectrum and Consistent Discrete Counterexamples

Lean 4 formalization with standard Lean axioms of the separable compact cardinality spectrum
$\mathbf{S}$, its cardinal-exponent and supremum-closure properties, its Parovichenko
weight-$\aleph_1$ characterization under `ContinuumHypothesis`, and its discrete-condensation
spectrum-gap consequences (Section 4.1, lines 163–205 and 227–245, together with the standing
infinite Tychonoff convention of Section 1, line 69) of István Juhász, Jan van Mill, and Lajos
Soukup, *Condensations with extra properties* (`arXiv:2511.13850v1`,
`Condensations_4.tex`, public-domain dedication `CC0`). The
$\omega_1$-tree cofinal-branch characterization of $\mathbf{S}$ under `ContinuumHypothesis`
(lines 208–216) is formalized in `Papers.arxiv_2511_13850.TreeBranchSpectrum`.

## Main declarations

- `Papers.arxiv_2511_13850.DiscreteSpace`, `Papers.arxiv_2511_13850.discreteSpace_def`,
  `Papers.arxiv_2511_13850.cardinalMk_discreteSpace`,
  `Papers.arxiv_2511_13850.infinite_discreteSpace_iff`,
  `Papers.arxiv_2511_13850.nonempty_discreteSpace_iff`: the canonical discrete Tychonoff space
  $D(\kappa)$ of cardinality $\kappa$.
- `Papers.arxiv_2511_13850.separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_def`,
  `Papers.arxiv_2511_13850.mem_separableCompactSpectrum_iff`,
  `Papers.arxiv_2511_13850.mem_separableCompactSpectrum_iff_t2`: the spectrum $\mathbf{S}$ of
  cardinalities of infinite separable compact Tychonoff (equivalently Hausdorff) spaces.
- `Papers.arxiv_2511_13850.discrete_condensesOnto_infinite_separable_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_infinite_separable_iff`,
  `Papers.arxiv_2511_13850.discrete_condensesOnto_separable_compact_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_separable_compact_iff`:
  characterizations of when a discrete space condenses onto an infinite separable Tychonoff space
  ($\aleph_0 \le \kappa \le 2^{\mathfrak{c}}$) and onto an infinite separable compact Tychonoff
  space ($\kappa \in \mathbf{S}$).
- `Papers.arxiv_2511_13850.separableCompactSpectrum_subset_Icc`,
  `Papers.arxiv_2511_13850.not_mem_separableCompactSpectrum_two_power_two_power_continuum`,
  `Papers.arxiv_2511_13850.not_literal_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.repaired_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.two_power_continuum_mem_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_countable`,
  `Papers.arxiv_2511_13850.witness_sSup_mem_separableCompactSpectrum_of_countable`: bounds on
  $\mathbf{S}$, disproof of the upper-exponent slip $2^{2^{\mathfrak{c}}} \in \mathbf{S}$,
  repaired inclusion
  $[\aleph_0, \mathfrak{c}] \cup \{2^\kappa : \aleph_0 < \kappa \le \mathfrak{c}\} \subseteq
  \mathbf{S}$ (via Mrówka–Isbell $\Psi$-spaces and Cantor cubes), countable supremum closure,
  and an unconditional non-vacuity witness on $\{\aleph_0, 2^{\mathfrak{c}}\}$.
- `Papers.arxiv_2511_13850.ch_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_weight_le_aleph1_of_ch`,
  `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_card_le_aleph1_of_ch`:
  `ContinuumHypothesis` characterizations of $\mathbf{S}$ via Parovichenko's theorem and
  $\aleph_1$-supremum closure.
- `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_separable_not_compact_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_counterexample_of_minimal_spectrum`,
  `Papers.arxiv_2511_13850.minimal_spectrum_eq_Icc_union_of_ch`,
  `Papers.arxiv_2511_13850.not_exists_discrete_counterexample_of_two_power_continuum_le_succ`:
  spectrum-gap characterization and consistency consequences for discrete counterexamples to
  Arhangel'skii–Buzyakova Question 2.7.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 1 (`line 69`) & Section 4.1 (`lines 163–175`):
  `Papers.arxiv_2511_13850.DiscreteSpace`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.discrete_condensesOnto_infinite_separable_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_infinite_separable_iff`,
  `Papers.arxiv_2511_13850.discrete_condensesOnto_separable_compact_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_separable_compact_iff`.
- Section 4.1 (`lines 179–184`, `(*)` and `(**)`):
  `Papers.arxiv_2511_13850.separableCompactSpectrum_subset_Icc`,
  `Papers.arxiv_2511_13850.not_mem_separableCompactSpectrum_two_power_two_power_continuum`,
  `Papers.arxiv_2511_13850.not_literal_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.repaired_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.two_power_continuum_mem_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_countable`,
  `Papers.arxiv_2511_13850.witness_sSup_mem_separableCompactSpectrum_of_countable`.
- Section 4.1 (`lines 187–205`, CH Parovichenko characterization and `(***)`):
  `Papers.arxiv_2511_13850.ch_star_subset_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_weight_le_aleph1_of_ch`,
  `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_card_le_aleph1_of_ch`.
- Section 4.1 (`lines 227–245`, Kunen CH and Cohen non-CH consistency consequences):
  `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_separable_not_compact_iff`,
  `Papers.arxiv_2511_13850.discreteSpace_counterexample_of_minimal_spectrum`,
  `Papers.arxiv_2511_13850.minimal_spectrum_eq_Icc_union_of_ch`,
  `Papers.arxiv_2511_13850.not_exists_discrete_counterexample_of_two_power_continuum_le_succ`.

## Formalization notes

- **Line 179 (`(*)` exponent upper bound)**: `Condensations_4.tex`
  writes $[\omega, \mathfrak{c}] \cup \{2^\kappa : \omega < \kappa \le 2^{\mathfrak{c}}\} \subset
  \mathbf{S}$. Taking $\kappa = 2^{\mathfrak{c}}$ yields $2^{2^{\mathfrak{c}}} \in \mathbf{S}$,
  contradicting $|Y| \le 2^{\mathfrak{c}}$ for every separable Hausdorff space $Y$
  (`Papers.arxiv_2511_13850.not_mem_separableCompactSpectrum_two_power_two_power_continuum`,
  `Papers.arxiv_2511_13850.not_literal_star_subset_separableCompactSpectrum`). The intended upper
  bound is $\omega < \kappa \le \mathfrak{c}$ (matching line 188 under CH), proved in
  `Papers.arxiv_2511_13850.repaired_star_subset_separableCompactSpectrum`.
-/

public section

universe u

namespace Papers.arxiv_2511_13850

open Cardinal Set Topology TopologicalSpace
open scoped OnePoint

/-! ### 1. Discrete carrier $D(\kappa)$ and condensation characterizations -/

section DiscreteCarrier

/-- The canonical discrete topological space $D(\kappa)$ of cardinality $\kappa$,
realized as `WithTopology κ.out ⊥`. -/
@[expose] def DiscreteSpace (κ : Cardinal.{u}) : Type u :=
  WithTopology κ.out ⊥

/-- Definitional expansion of `Papers.arxiv_2511_13850.DiscreteSpace`. -/
lemma discreteSpace_def (κ : Cardinal.{u}) :
    DiscreteSpace κ = WithTopology κ.out ⊥ :=
  rfl

/-- Canonical discrete topology on `DiscreteSpace κ`. -/
instance instTopologicalSpaceDiscreteSpace (κ : Cardinal.{u}) :
    TopologicalSpace (DiscreteSpace κ) :=
  inferInstanceAs (TopologicalSpace (WithTopology κ.out ⊥))

/-- `DiscreteSpace κ` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteSpace (κ : Cardinal.{u}) :
    DiscreteTopology (DiscreteSpace κ) :=
  inferInstanceAs (DiscreteTopology (WithDiscreteTopology κ.out))

/-- Every `DiscreteSpace κ` is Tychonoff ($T_{3\frac{1}{2}}$). -/
instance instT35SpaceDiscreteSpace (κ : Cardinal.{u}) : T35Space (DiscreteSpace κ) :=
  inferInstance

/-- Every `DiscreteSpace κ` is locally compact. -/
instance instLocallyCompactSpaceDiscreteSpace (κ : Cardinal.{u}) :
    LocallyCompactSpace (DiscreteSpace κ) :=
  inferInstance

/-- The cardinality of `DiscreteSpace κ` equals $\kappa$. -/
@[simp]
theorem cardinalMk_discreteSpace (κ : Cardinal.{u}) : #(DiscreteSpace κ) = κ := by
  rw [discreteSpace_def, Cardinal.mk_congr (WithTopology.equiv κ.out ⊥), Cardinal.mk_out]

/-- `DiscreteSpace κ` is infinite if and only if $\aleph_0 \le \kappa$. -/
theorem infinite_discreteSpace_iff (κ : Cardinal.{u}) :
    Infinite (DiscreteSpace κ) ↔ Cardinal.aleph0 ≤ κ := by
  rw [← Cardinal.aleph0_le_mk_iff, cardinalMk_discreteSpace]

/-- `DiscreteSpace κ` is nonempty if and only if $0 < \kappa$. -/
theorem nonempty_discreteSpace_iff (κ : Cardinal.{u}) :
    Nonempty (DiscreteSpace κ) ↔ 0 < κ := by
  rw [← Cardinal.mk_ne_zero_iff, cardinalMk_discreteSpace, pos_iff_ne_zero]

end DiscreteCarrier

section SpectrumDefs

/-- The *separable compact cardinality spectrum* $\mathbf{S}$ in universe `u`: the set of all
cardinals $\kappa$ realized as the cardinality of an infinite separable compact Tychonoff
topological space in `Type u`. -/
@[expose] def separableCompactSpectrum : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
    (_ : T35Space Y) (_ : SeparableSpace Y) (_ : Infinite Y), #Y = κ}

/-- Definitional expansion of `Papers.arxiv_2511_13850.separableCompactSpectrum`. -/
lemma separableCompactSpectrum_def :
    separableCompactSpectrum.{u} =
      {κ : Cardinal.{u} | ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
        (_ : T35Space Y) (_ : SeparableSpace Y) (_ : Infinite Y), #Y = κ} :=
  rfl

/-- Unfolding characterization of membership in
`Papers.arxiv_2511_13850.separableCompactSpectrum`. -/
@[simp, grind =]
theorem mem_separableCompactSpectrum_iff {κ : Cardinal.{u}} :
    κ ∈ separableCompactSpectrum.{u} ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
        (_ : T35Space Y) (_ : SeparableSpace Y) (_ : Infinite Y), #Y = κ :=
  Iff.rfl

/-- A cardinal $\kappa$ belongs to `Papers.arxiv_2511_13850.separableCompactSpectrum` if and only
if it is realized by an infinite separable compact Hausdorff ($T_2$) space. -/
theorem mem_separableCompactSpectrum_iff_t2 {κ : Cardinal.{u}} :
    κ ∈ separableCompactSpectrum.{u} ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
        (_ : T2Space Y) (_ : SeparableSpace Y) (_ : Infinite Y), #Y = κ := by
  constructor
  · rintro ⟨Y, tY, hC, hT35, hS, hI, hcard⟩
    exact ⟨Y, tY, hC, inferInstance, hS, hI, hcard⟩
  · rintro ⟨Y, tY, hC, hT2, hS, hI, hcard⟩
    exact ⟨Y, tY, hC, inferInstance, hS, hI, hcard⟩

end SpectrumDefs

section CondensationCharacterizations

private def discrete_homeomorph_sigma_punit (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : X ≃ₜ (Σ _ : X, PUnit.{u + 1}) :=
  Homeomorph.ofDiscrete
    { toFun := fun x ↦ ⟨x, PUnit.unit⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, PUnit.unit⟩ ↦ rfl }

/-- A discrete space $X$ condenses onto an infinite separable Tychonoff space if and only if
$\aleph_0 \le \#X \le 2^{\mathfrak{c}}$. -/
theorem discrete_condensesOnto_infinite_separable_iff
    (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y), CondensesOnto X Y) ↔
      Cardinal.aleph0 ≤ #X ∧ #X ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
  constructor
  · rintro ⟨Y, _, _, _, _, ⟨f, hf⟩⟩
    have hcard : #X = #Y := Cardinal.mk_congr (Equiv.ofBijective f hf.bijective)
    rw [hcard]
    exact ⟨Cardinal.aleph0_le_mk Y, cardinalMk_le_two_power_continuum_of_separableSpace Y⟩
  · rintro ⟨hinf, hle⟩
    have hw : ∀ _ : X, topologicalWeight PUnit.{u + 1} ≤ (𝔠 : Cardinal.{u}) := fun _ ↦ by
      have hsub : topologicalWeight PUnit.{u + 1} ≤ 1 := by
        refine (topologicalWeight_le_card_of_isTopologicalBasis (B := {Set.univ}) ?_).trans
          (by simp)
        refine isTopologicalBasis_of_isOpen_of_nhds (by simp) fun x U hxU _ ↦ ?_
        refine ⟨Set.univ, Set.mem_singleton _, Set.mem_univ x, fun y _ ↦ ?_⟩
        rwa [Subsingleton.elim y x]
      exact hsub.trans (Cardinal.one_le_iff_pos.mpr
        (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum))
    obtain ⟨Y, tY, hT35, hsep, hinfY, hcond, -⟩ :=
      condensesOnto_separable_of_sigma_weight_le_continuum X hinf hle
        (fun _ ↦ PUnit.{u + 1}) hw
    refine ⟨Y, tY, hT35, hsep, hinfY, ?_⟩
    exact (CondensesOnto.congr (discrete_homeomorph_sigma_punit X) (Homeomorph.refl Y)).mpr hcond

/-- `DiscreteSpace κ` condenses onto an infinite separable Tychonoff space if and only if
$\aleph_0 \le \kappa \le 2^{\mathfrak{c}}$. -/
theorem discreteSpace_condensesOnto_infinite_separable_iff (κ : Cardinal.{u}) :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y), CondensesOnto (DiscreteSpace κ) Y) ↔
      Cardinal.aleph0 ≤ κ ∧ κ ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
  simpa only [cardinalMk_discreteSpace] using
    discrete_condensesOnto_infinite_separable_iff (DiscreteSpace κ)

/-- A discrete space $X$ condenses onto an infinite separable compact Tychonoff space if and only
if $\#X \in \mathbf{S}$. -/
theorem discrete_condensesOnto_separable_compact_iff
    (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y)
      (_ : SeparableSpace Y) (_ : Infinite Y), CondensesOnto X Y) ↔
      #X ∈ separableCompactSpectrum.{u} := by
  constructor
  · rintro ⟨Y, tY, hC, hT35, hS, hI, ⟨f, hf⟩⟩
    exact ⟨Y, tY, hC, hT35, hS, hI, (Cardinal.mk_congr (Equiv.ofBijective f hf.bijective)).symm⟩
  · rintro ⟨Y, tY, hC, hT35, hS, hI, hcard⟩
    obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
    exact ⟨Y, tY, hC, hT35, hS, hI,
      condensesOnto_iff_nonempty_equiv_of_discreteTopology.mpr ⟨e⟩⟩

/-- `DiscreteSpace κ` condenses onto an infinite separable compact Tychonoff space if and only if
$\kappa \in \mathbf{S}$. -/
theorem discreteSpace_condensesOnto_separable_compact_iff (κ : Cardinal.{u}) :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T35Space Y)
      (_ : SeparableSpace Y) (_ : Infinite Y), CondensesOnto (DiscreteSpace κ) Y) ↔
      κ ∈ separableCompactSpectrum.{u} := by
  simpa only [cardinalMk_discreteSpace] using
    discrete_condensesOnto_separable_compact_iff (DiscreteSpace κ)

end CondensationCharacterizations

/-! ### 2. Cardinal-exponent inclusions and countable supremum closure of $\mathbf{S}$ -/

section UnconditionalPropertiesOfSpectrum

/-- Every cardinal in $\mathbf{S}$ lies in $[\aleph_0, 2^{\mathfrak{c}}]$. -/
theorem separableCompactSpectrum_subset_Icc :
    separableCompactSpectrum.{u} ⊆
      Set.Icc (Cardinal.aleph0 : Cardinal.{u}) ((2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})) := by
  rintro κ ⟨Y, _, _, _, _, _, rfl⟩
  exact ⟨Cardinal.aleph0_le_mk Y, cardinalMk_le_two_power_continuum_of_separableSpace Y⟩

/-- The cardinal $2^{2^{\mathfrak{c}}}$ does not belong to $\mathbf{S}$, since every separable
Hausdorff space has cardinality at most $2^{\mathfrak{c}}$. -/
theorem not_mem_separableCompactSpectrum_two_power_two_power_continuum :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})) ∉
      separableCompactSpectrum.{u} := fun hmem ↦
  not_le_of_gt (Cardinal.cantor ((2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})))
    (separableCompactSpectrum_subset_Icc hmem).2

/-- The set $[\aleph_0, \mathfrak{c}] \cup \{2^\kappa : \aleph_0 < \kappa \le 2^{\mathfrak{c}}\}$
is not contained in $\mathbf{S}$, since $\kappa = 2^{\mathfrak{c}}$ yields
$2^{2^{\mathfrak{c}}} \notin \mathbf{S}$. -/
theorem not_literal_star_subset_separableCompactSpectrum :
    ¬ (Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ∪
        {c : Cardinal.{u} | ∃ κ : Cardinal.{u}, Cardinal.aleph0 < κ ∧
          κ ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) ∧ c = (2 : Cardinal.{u}) ^ κ} ⊆
        separableCompactSpectrum.{u}) := by
  intro hsub
  have hmem : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})) ∈
      Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ∪
        {c : Cardinal.{u} | ∃ κ : Cardinal.{u}, Cardinal.aleph0 < κ ∧
          κ ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) ∧ c = (2 : Cardinal.{u}) ^ κ} :=
    Or.inr ⟨(2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}),
      Cardinal.aleph0_lt_continuum.trans (Cardinal.cantor (𝔠 : Cardinal.{u})), le_rfl, rfl⟩
  exact not_mem_separableCompactSpectrum_two_power_two_power_continuum (hsub hmem)

private lemma isCompact_psiBasicNbhd_empty {𝒜 : Set (Set ℕ)} (A : 𝒜) :
    IsCompact (Topology.psiBasicNbhd A ∅) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_
  have hrem_cov : Topology.PsiSpace.rem A ∈ ⋃ i, U i :=
    hUcov (Topology.rem_mem_psiBasicNbhd A ∅)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hrem_cov
  have hF : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀}.Finite :=
    Topology.isOpen_psiSpace_iff.mp (hUo i₀) A hi₀
  have hcov_n : ∀ n ∈ hF.toFinset, ∃ i : ι, Topology.PsiSpace.nat n ∈ U i := fun n hn ↦ by
    have hnA : n ∈ (A : Set ℕ) := (hF.mem_toFinset.mp hn).1
    exact Set.mem_iUnion.mp (hUcov (Topology.mem_psiBasicNbhd_nat.mpr ⟨hnA, Set.notMem_empty n⟩))
  classical
  let t : Finset ι := insert i₀ (hF.toFinset.attach.image fun n ↦ (hcov_n n.1 n.2).choose)
  refine ⟨t, fun z hz ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · have hnA : n ∈ (A : Set ℕ) := (Topology.mem_psiBasicNbhd_nat.mp hz).1
    by_cases hU : Topology.PsiSpace.nat n ∈ U i₀
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hU⟩
    · have hnF : n ∈ hF.toFinset := hF.mem_toFinset.mpr ⟨hnA, hU⟩
      let i_n := (hcov_n n hnF).choose
      refine Set.mem_iUnion₂.mpr ⟨i_n, Finset.mem_insert_of_mem ?_, (hcov_n n hnF).choose_spec⟩
      exact Finset.mem_image.mpr ⟨⟨n, hnF⟩, Finset.mem_attach _ _, rfl⟩
  · obtain rfl : B = A := Topology.mem_psiBasicNbhd_rem.mp hz
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hi₀⟩

private lemma locallyCompactSpace_psiSpace {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsAlmostDisjointFamily 𝒜) :
    LocallyCompactSpace (Topology.PsiSpace 𝒜) := by
  have : T2Space (Topology.PsiSpace 𝒜) := Topology.t2Space_psiSpace h𝒜
  have hwlc : WeaklyLocallyCompactSpace (Topology.PsiSpace 𝒜) := ⟨fun x ↦ by
    rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨{Topology.PsiSpace.nat n}, isCompact_singleton,
        (Topology.isClopen_singleton_nat n).isOpen.mem_nhds rfl⟩
    · exact ⟨Topology.psiBasicNbhd A ∅, isCompact_psiBasicNbhd_empty A,
        (Topology.isOpen_psiBasicNbhd A Set.finite_empty).mem_nhds
          (Topology.rem_mem_psiBasicNbhd A ∅)⟩⟩
  infer_instance

private lemma separableSpace_onePoint_psiSpace {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsAlmostDisjointFamily 𝒜) :
    SeparableSpace (OnePoint (Topology.PsiSpace 𝒜)) := by
  let D : Set (OnePoint (Topology.PsiSpace 𝒜)) :=
    insert ∞
      (Set.range fun n : ℕ ↦
        (Topology.PsiSpace.nat (𝒜 := 𝒜) n : OnePoint (Topology.PsiSpace 𝒜)))
  refine ⟨⟨D, (Set.countable_range _).insert ∞, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨z, hzU⟩ := hUne
  induction z using OnePoint.rec with
  | infty => exact ⟨∞, hzU, Set.mem_insert _ _⟩
  | coe x =>
    rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨(Topology.PsiSpace.nat (𝒜 := 𝒜) n : OnePoint (Topology.PsiSpace 𝒜)), hzU,
        Set.mem_insert_of_mem _ (Set.mem_range_self n)⟩
    · have hUpre : IsOpen (((↑) : Topology.PsiSpace 𝒜 → OnePoint (Topology.PsiSpace 𝒜)) ⁻¹' U) :=
        hUo.preimage OnePoint.continuous_coe
      have hF : {n : ℕ | n ∈ (A : Set ℕ) ∧
          (Topology.PsiSpace.nat (𝒜 := 𝒜) n : OnePoint (Topology.PsiSpace 𝒜)) ∉ U}.Finite :=
        Topology.isOpen_psiSpace_iff.mp hUpre A hzU
      obtain ⟨n, hnA, hnU⟩ := ((h𝒜.infinite_of_mem A.2).sdiff hF).nonempty
      refine ⟨(Topology.PsiSpace.nat (𝒜 := 𝒜) n : OnePoint (Topology.PsiSpace 𝒜)), ?_,
        Set.mem_insert_of_mem _ (Set.mem_range_self n)⟩
      by_contra hnot
      exact hnU ⟨hnA, hnot⟩

private lemma Icc_aleph0_continuum_subset_separableCompactSpectrum :
    Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ⊆
      separableCompactSpectrum.{u} := by
  intro κ ⟨hκ_inf, hκ_le⟩
  have hκ_lift : κ ≤ Cardinal.lift.{u, 0} (𝔠 : Cardinal.{0}) := by
    simpa only [Cardinal.lift_continuum] using hκ_le
  obtain ⟨κ₀, hκ₀⟩ := Cardinal.mem_range_lift_of_le hκ_lift
  have hκ₀_inf : Cardinal.aleph0 ≤ κ₀ := by
    rw [← Cardinal.lift_le.{u, 0}, hκ₀, Cardinal.lift_aleph0]
    exact hκ_inf
  have hκ₀_le : κ₀ ≤ (𝔠 : Cardinal.{0}) := by
    rw [← Cardinal.lift_le.{u, 0}, hκ₀, Cardinal.lift_continuum]
    exact hκ_le
  have htree_card : #(↥Topology.treeBranchFamily) = (𝔠 : Cardinal.{0}) := by
    rw [Topology.treeBranchFamily_def]
    have hbij : #(↥(Set.range Topology.treeBranchSet)) = #(ℕ → Bool) :=
      (Cardinal.mk_congr
        (Equiv.ofInjective Topology.treeBranchSet Topology.treeBranchSet_injective)).symm
    rw [hbij, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  obtain ⟨𝒜₀, h𝒜₀_sub, h𝒜₀_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (htree_card ▸ hκ₀_le)
  have h𝒜₀_ad : Topology.IsAlmostDisjointFamily 𝒜₀ :=
    Topology.isAlmostDisjointFamily_treeBranchFamily.mono h𝒜₀_sub
  let P := Topology.PsiSpace 𝒜₀
  have _ : T2Space P := Topology.t2Space_psiSpace h𝒜₀_ad
  have _ : LocallyCompactSpace P := locallyCompactSpace_psiSpace h𝒜₀_ad
  let Z₀ := OnePoint P
  have hZ₀_t2 : T2Space Z₀ := inferInstance
  have hZ₀_t35 : T35Space Z₀ := inferInstance
  have hZ₀_sep : SeparableSpace Z₀ := separableSpace_onePoint_psiSpace h𝒜₀_ad
  have hZ₀_inf : Infinite Z₀ := Infinite.of_injective ((↑) : P → Z₀) OnePoint.coe_injective
  have hP_card : #P = κ₀ := by
    have hPe : P ≃ ℕ ⊕ ↥𝒜₀ := Equiv.refl _
    rw [Cardinal.mk_congr hPe, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_nat, h𝒜₀_card, Cardinal.add_eq_right hκ₀_inf hκ₀_inf]
  have hZ₀_card : #Z₀ = κ₀ := by
    have hZe : Z₀ ≃ Option P := Equiv.refl _
    rw [Cardinal.mk_congr hZe, Cardinal.mk_option, hP_card,
      Cardinal.add_eq_left hκ₀_inf (Cardinal.one_le_aleph0.trans hκ₀_inf)]
  let Y : Type u := ULift.{u, 0} Z₀
  let eY : Y ≃ₜ Z₀ := Homeomorph.ulift
  have hY_comp : CompactSpace Y := eY.symm.compactSpace
  have hY_t35 : T35Space Y := eY.isEmbedding.t35Space
  have hY_sep : SeparableSpace Y := eY.symm.surjective.denseRange.separableSpace eY.symm.continuous
  have hY_inf : Infinite Y := Infinite.of_injective (⇑eY.symm) eY.symm.injective
  have hY_card : #Y = κ := by
    rw [Cardinal.mk_uLift, hZ₀_card, hκ₀]
  exact ⟨Y, inferInstance, hY_comp, hY_t35, hY_sep, hY_inf, hY_card⟩

/-- Every cardinal in $[\aleph_0, \mathfrak{c}] \cup \{2^\kappa : \aleph_0 < \kappa \le
\mathfrak{c}\}$ belongs to $\mathbf{S}$. -/
theorem repaired_star_subset_separableCompactSpectrum :
    Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ∪
      {c : Cardinal.{u} | ∃ κ : Cardinal.{u}, Cardinal.aleph0 < κ ∧
        κ ≤ (𝔠 : Cardinal.{u}) ∧ c = (2 : Cardinal.{u}) ^ κ} ⊆
      separableCompactSpectrum.{u} := by
  rintro c (hc | ⟨κ, hκ_lt, hκ_le, rfl⟩)
  · exact Icc_aleph0_continuum_subset_separableCompactSpectrum hc
  · let I : Type u := κ.ord.ToType
    have hI_card : #I = κ := Cardinal.mk_ord_toType κ
    have hI_le : #I ≤ (𝔠 : Cardinal.{u}) := hI_card.symm ▸ hκ_le
    have hI_inf : Infinite I := Cardinal.aleph0_le_mk_iff.mp (hI_card ▸ hκ_lt.le)
    let Y : Type u := I → Bool
    have hY_sep : SeparableSpace Y := separableSpace_pi_bool_of_le_continuum hI_le
    have hY_inf : Infinite Y := by
      classical
      refine Infinite.of_injective (fun (i : I) (j : I) ↦ decide (i = j)) fun i₁ i₂ h ↦ ?_
      have heq : true = decide (i₂ = i₁) := by simpa using congrFun h i₁
      exact (of_decide_eq_true heq.symm).symm
    have hY_card : #Y = (2 : Cardinal.{u}) ^ κ := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.lift_ofNat,
        Cardinal.lift_id', hI_card]
    exact ⟨Y, inferInstance, inferInstance, inferInstance, hY_sep, hY_inf, hY_card⟩

/-- The cardinal $2^{\mathfrak{c}}$ always belongs to $\mathbf{S}$. -/
theorem two_power_continuum_mem_separableCompactSpectrum :
    (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) ∈ separableCompactSpectrum.{u} :=
  repaired_star_subset_separableCompactSpectrum
    (Or.inr ⟨(𝔠 : Cardinal.{u}), Cardinal.aleph0_lt_continuum, le_rfl, rfl⟩)

private lemma exists_type_u_equiv_of_countable {A : Set Cardinal.{u}}
    (hA_cnt : A.Countable) :
    ∃ I : Type u, Nonempty (I ≃ ↥A) ∧ Countable I := by
  have : Countable ↥A := hA_cnt.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ↥A
  let g : ↥A → ULift.{u, 0} ℕ := fun a ↦ ULift.up (f a)
  have hg : Function.Injective g := ULift.up_injective.comp hf
  let I : Type u := ↥(Set.range g)
  let e : I ≃ ↥A := (Equiv.ofInjective g hg).symm
  have hI_cnt : Countable I := (Equiv.countable_iff e).mpr this
  exact ⟨I, ⟨e⟩, hI_cnt⟩

private lemma sigma_locallyCompact_t2 {I : Type u} (Y : I → Type u)
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)] :
    LocallyCompactSpace (Σ i, Y i) := by
  have hwlc : WeaklyLocallyCompactSpace (Σ i, Y i) := ⟨fun ⟨i, y⟩ ↦ by
    refine ⟨Sigma.mk i '' Set.univ, isCompact_univ.image continuous_sigmaMk, ?_⟩
    exact (isOpenMap_sigmaMk _ isOpen_univ).mem_nhds ⟨y, Set.mem_univ y, rfl⟩⟩
  infer_instance

private lemma onePoint_separable_of_separable {S : Type u} [TopologicalSpace S]
    [SeparableSpace S] : SeparableSpace (OnePoint S) := by
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense S
  refine ⟨⟨insert (∞ : OnePoint S) ((↑) '' D), (hDcnt.image _).insert ∞, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨z, hzU⟩ := hUne
  induction z using OnePoint.rec with
  | infty => exact ⟨∞, hzU, Set.mem_insert _ _⟩
  | coe s =>
    have hpre_open : IsOpen (((↑) : S → OnePoint S) ⁻¹' U) :=
      hUo.preimage OnePoint.continuous_coe
    obtain ⟨d, hdU, hdD⟩ :=
      hDdense.inter_open_nonempty _ hpre_open ⟨s, hzU⟩
    exact ⟨d, hdU, Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hdD)⟩

private lemma sigma_separableSpace {I : Type u} [Countable I] (Y : I → Type u)
    [∀ i, TopologicalSpace (Y i)] [∀ i, SeparableSpace (Y i)] :
    SeparableSpace (Σ i, Y i) := by
  choose D hDcnt hDdense using fun i : I ↦ exists_countable_dense (Y i)
  refine ⟨⟨⋃ i : I, Sigma.mk i '' D i,
    Set.countable_iUnion fun i ↦ (hDcnt i).image _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo ⟨⟨i, y⟩, hyU⟩
  have hpre : IsOpen (Sigma.mk i ⁻¹' U) := hUo.preimage continuous_sigmaMk
  obtain ⟨d, hdU, hdD⟩ := (hDdense i).inter_open_nonempty _ hpre ⟨y, hyU⟩
  exact ⟨⟨i, d⟩, hdU, Set.mem_iUnion.mpr ⟨i, d, hdD, rfl⟩⟩

private lemma bddAbove_of_subset_spectrum {A : Set Cardinal.{u}}
    (hA : A ⊆ separableCompactSpectrum.{u}) : BddAbove A :=
  ⟨(2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}), fun _ ha ↦
    (separableCompactSpectrum_subset_Icc (hA ha)).2⟩

private lemma sSup_cardinalMk_sigma_eq {I : Type u} {A : Set Cardinal.{u}}
    (hA_sub : A ⊆ separableCompactSpectrum.{u}) (hA_ne : A.Nonempty)
    (e : I ≃ ↥A) (hI_le : #I ≤ sSup A)
    (Y : I → Type u) (hY_card : ∀ i : I, #(Y i) = (e i).1) :
    #(Σ i : I, Y i) = sSup A := by
  have hbdd : BddAbove A := bddAbove_of_subset_spectrum hA_sub
  have ⟨a₀, ha₀⟩ := hA_ne
  have ha₀_inf : Cardinal.aleph0 ≤ a₀ := (separableCompactSpectrum_subset_Icc (hA_sub ha₀)).1
  have hsup_inf : Cardinal.aleph0 ≤ sSup A := ha₀_inf.trans (le_csSup hbdd ha₀)
  refine le_antisymm ?_ ?_
  · calc
      #(Σ i : I, Y i) = Cardinal.sum (fun i : I ↦ #(Y i)) :=
        Cardinal.mk_sigma (f := Y)
      _ = Cardinal.sum (fun i : I ↦ (e i).1) := by simp only [hY_card]
      _ ≤ #I * sSup A := by
        refine (Cardinal.sum_le_sum _ (fun _ ↦ sSup A) fun i ↦
          le_csSup hbdd (e i).2).trans_eq ?_
        simp
      _ ≤ sSup A * sSup A := mul_le_mul' hI_le le_rfl
      _ = sSup A := Cardinal.mul_eq_self hsup_inf
  · refine csSup_le hA_ne fun a ha ↦ ?_
    let i₀ : I := e.symm ⟨a, ha⟩
    have ha_eq : a = #(Y i₀) := by rw [hY_card i₀, e.apply_symm_apply]
    rw [ha_eq]
    exact Cardinal.mk_le_of_injective (sigma_mk_injective (i := i₀))

/-- The spectrum $\mathbf{S}$ is closed under suprema of nonempty countable subsets. -/
theorem sSup_mem_separableCompactSpectrum_of_countable {A : Set Cardinal.{u}}
    (hA_sub : A ⊆ separableCompactSpectrum.{u}) (hA_ne : A.Nonempty) (hA_cnt : A.Countable) :
    sSup A ∈ separableCompactSpectrum.{u} := by
  choose Y tY hC hT35 hS hI hcard using fun a : ↥A ↦ hA_sub a.2
  obtain ⟨I, ⟨e⟩, hI_cnt⟩ := exists_type_u_equiv_of_countable hA_cnt
  let _ : ∀ i : I, TopologicalSpace (Y (e i)) := fun i ↦ tY (e i)
  let _ : ∀ i : I, CompactSpace (Y (e i)) := fun i ↦ hC (e i)
  let _ : ∀ i : I, T35Space (Y (e i)) := fun i ↦ hT35 (e i)
  let _ : ∀ i : I, SeparableSpace (Y (e i)) := fun i ↦ hS (e i)
  let _ : ∀ i : I, Infinite (Y (e i)) := fun i ↦ hI (e i)
  let S := Σ i : I, Y (e i)
  have _ : T2Space S := inferInstance
  have _ : LocallyCompactSpace S := sigma_locallyCompact_t2 (fun i ↦ Y (e i))
  have _ : SeparableSpace S := sigma_separableSpace (fun i ↦ Y (e i))
  have ⟨a₀, ha₀⟩ := hA_ne
  let i₀ : I := e.symm ⟨a₀, ha₀⟩
  have hS_inf : Infinite S := Infinite.of_injective (Sigma.mk i₀) sigma_mk_injective
  let Z := OnePoint S
  have hZ_t2 : T2Space Z := inferInstance
  have hZ_t35 : T35Space Z := inferInstance
  have hZ_sep : SeparableSpace Z := onePoint_separable_of_separable
  have hZ_inf : Infinite Z := Infinite.of_injective ((↑) : S → Z) OnePoint.coe_injective
  have hsup_inf : Cardinal.aleph0 ≤ sSup A :=
    (separableCompactSpectrum_subset_Icc (hA_sub ha₀)).1.trans
      (le_csSup (bddAbove_of_subset_spectrum hA_sub) ha₀)
  have hI_le : #I ≤ sSup A := (Cardinal.mk_le_aleph0_iff.mpr hI_cnt).trans hsup_inf
  have hS_card : #S = sSup A :=
    sSup_cardinalMk_sigma_eq hA_sub hA_ne e hI_le (fun i ↦ Y (e i)) (fun i ↦ hcard (e i))
  have hZ_card : #Z = sSup A := by
    have hZe : Z ≃ Option S := Equiv.refl _
    rw [Cardinal.mk_congr hZe, Cardinal.mk_option, hS_card,
      Cardinal.add_eq_left hsup_inf (Cardinal.one_le_aleph0.trans hsup_inf)]
  exact ⟨Z, inferInstance, inferInstance, hZ_t35, hZ_sep, hZ_inf, hZ_card⟩

/-- Unconditional intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_countable` on the nonempty
countable subset $\{\aleph_0, 2^{\mathfrak{c}}\} \subseteq \mathbf{S}$ in universe `u`. -/
theorem witness_sSup_mem_separableCompactSpectrum_of_countable :
    ({(Cardinal.aleph0 : Cardinal.{u}), (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})} :
        Set Cardinal.{u}) ⊆ separableCompactSpectrum.{u} ∧
      ({(Cardinal.aleph0 : Cardinal.{u}), (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})} :
        Set Cardinal.{u}).Nonempty ∧
      ({(Cardinal.aleph0 : Cardinal.{u}), (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})} :
        Set Cardinal.{u}).Countable ∧
      sSup ({(Cardinal.aleph0 : Cardinal.{u}), (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})} :
        Set Cardinal.{u}) ∈ separableCompactSpectrum.{u} := by
  let A : Set Cardinal.{u} :=
    {(Cardinal.aleph0 : Cardinal.{u}), (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})}
  have hA_sub : A ⊆ separableCompactSpectrum.{u} := by
    rintro κ (rfl | rfl)
    · exact repaired_star_subset_separableCompactSpectrum
        (Or.inl ⟨le_rfl, Cardinal.aleph0_le_continuum⟩)
    · exact two_power_continuum_mem_separableCompactSpectrum
  have hA_ne : A.Nonempty := Set.insert_nonempty _ _
  have hA_cnt : A.Countable := (Set.countable_singleton _).insert _
  exact ⟨hA_sub, hA_ne, hA_cnt,
    sSup_mem_separableCompactSpectrum_of_countable hA_sub hA_ne hA_cnt⟩

end UnconditionalPropertiesOfSpectrum

/-! ### 3. Continuum Hypothesis characterizations of $\mathbf{S}$ and $\aleph_1$-supremum closure -/

section CHAndParovichenko

/-- Under `ContinuumHypothesis`, $\{\aleph_0, \aleph_1, 2^{\aleph_1}\} \subseteq \mathbf{S}$. -/
theorem ch_star_subset_separableCompactSpectrum (hCH : ContinuumHypothesis) :
    ({Cardinal.aleph0, Cardinal.aleph 1,
        (2 : Cardinal.{u}) ^ Cardinal.aleph 1} : Set Cardinal.{u}) ⊆
      separableCompactSpectrum.{u} := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  rintro κ (rfl | rfl | rfl)
  · exact repaired_star_subset_separableCompactSpectrum
      (Or.inl ⟨le_rfl, Cardinal.aleph0_le_continuum⟩)
  · exact repaired_star_subset_separableCompactSpectrum
      (Or.inl ⟨hc ▸ Cardinal.aleph0_le_aleph 1, hc.symm.le⟩)
  · simpa only [← hc] using two_power_continuum_mem_separableCompactSpectrum

/-- Under `ContinuumHypothesis`, $\mathbf{S}$ equals the set of cardinalities of infinite compact
Hausdorff spaces of topological weight at most $\aleph_1$. -/
theorem separableCompactSpectrum_eq_weight_le_aleph1_of_ch (hCH : ContinuumHypothesis) :
    separableCompactSpectrum.{u} =
      {κ : Cardinal.{u} | ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X)
        (_ : T2Space X) (_ : Infinite X),
        topologicalWeight X ≤ Cardinal.aleph 1 ∧ #X = κ} := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  ext κ
  constructor
  · rintro ⟨Y, tY, hC, hT35, hS, hI, hcard⟩
    have hw : topologicalWeight Y ≤ Cardinal.aleph 1 :=
      hc ▸ topologicalWeight_le_continuum_of_separableSpace Y
    exact ⟨Y, tY, hC, inferInstance, hI, hw, hcard⟩
  · rintro ⟨X, tX, hC, hT2, hI, hw, hcard⟩
    obtain ⟨Y, tY, hYC, _, hYT35, hYS, hYI, hYcard⟩ :=
      exists_separable_compact_t2_cardinalMk_eq_of_weight_le_aleph1 X hw
    exact ⟨Y, tY, hYC, hYT35, hYS, hYI, hYcard.trans hcard⟩

private lemma mk_finset_le_aleph_one {I : Type u} (hI : #I ≤ Cardinal.aleph.{u} 1) :
    #(Finset I) ≤ Cardinal.aleph.{u} 1 := by
  by_cases hIf : Finite I
  · have _ : Finite I := hIf
    have _ : Fintype I := Fintype.ofFinite I
    exact (Cardinal.mk_lt_aleph0 (α := Finset I)).le.trans (Cardinal.aleph0_le_aleph 1)
  · have : Infinite I := not_finite_iff_infinite.mp hIf
    have hfinset : #(Finset I) = #I := Cardinal.mk_finset_of_infinite I
    exact hfinset.symm ▸ hI

private lemma topologicalWeight_onePoint_sigma_le_aleph1 {I : Type u}
    (hI : #I ≤ Cardinal.aleph.{u} 1) (X : I → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (hw : ∀ i : I, topologicalWeight (X i) ≤ Cardinal.aleph.{u} 1) :
    topologicalWeight (OnePoint (Σ i : I, X i)) ≤ Cardinal.aleph.{u} 1 := by
  classical
  let S := Σ i : I, X i
  let Z := OnePoint S
  let coeS : S → Z := (↑)
  choose B hBbasis hBcard using fun i : I ↦
    exists_isTopologicalBasis_card_eq_topologicalWeight (X i)
  let B₀ : Set (Set Z) :=
    ⋃ i : I, (fun U : Set (X i) ↦ (coeS ∘ Sigma.mk i) '' U) '' B i
  let KFin : Finset I → Set S := fun F ↦ ⋃ i ∈ F, Sigma.mk i '' Set.univ
  let VFin : Finset I → Set Z := fun F ↦ (coeS '' KFin F)ᶜ
  let B₁ : Set (Set Z) := Set.range VFin
  have hKFin_compact : ∀ F : Finset I, IsCompact (KFin F) := fun F ↦
    F.finite_toSet.isCompact_biUnion fun i _ ↦ isCompact_univ.image continuous_sigmaMk
  have hKFin_closed : ∀ F : Finset I, IsClosed (KFin F) := fun F ↦
    (hKFin_compact F).isClosed
  have hB₀_open : ∀ W ∈ B₀, IsOpen W := by
    rintro W hW
    obtain ⟨i, U, hUi, rfl⟩ := Set.mem_iUnion.mp hW
    dsimp only
    rw [Set.image_comp]
    exact OnePoint.isOpenMap_coe _ (isOpenMap_sigmaMk _ ((hBbasis i).isOpen hUi))
  have hB₁_open : ∀ W ∈ B₁, IsOpen W := by
    rintro W ⟨F, rfl⟩
    exact OnePoint.isOpen_compl_image_coe.mpr ⟨hKFin_closed F, hKFin_compact F⟩
  have hBasis : IsTopologicalBasis (B₀ ∪ B₁) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun W hW ↦ hW.elim (hB₀_open W) (hB₁_open W))
      fun z W hzW hWopen ↦ ?_
    induction z using OnePoint.rec with
    | infty =>
      let K : Set S := (coeS ⁻¹' W)ᶜ
      have hK_compact : IsCompact K := (OnePoint.isOpen_iff_of_mem hzW).mp hWopen |>.2
      have hcov : K ⊆ ⋃ i : I, Sigma.mk i '' Set.univ := fun ⟨i, x⟩ _ ↦
        Set.mem_iUnion.mpr ⟨i, x, Set.mem_univ x, rfl⟩
      obtain ⟨F, hF⟩ := hK_compact.elim_finite_subcover (fun i : I ↦ Sigma.mk i '' Set.univ)
        (fun i ↦ isOpenMap_sigmaMk _ isOpen_univ) hcov
      refine ⟨VFin F, Or.inr ⟨F, rfl⟩, OnePoint.infty_notMem_image_coe, fun z hz ↦ ?_⟩
      induction z using OnePoint.rec with
      | infty => exact hzW
      | coe s =>
        by_contra hsW
        exact hz ⟨s, hF hsW, rfl⟩
    | coe s =>
      rcases s with ⟨i, x⟩
      have hpre_open : IsOpen ((coeS ∘ Sigma.mk i) ⁻¹' W) :=
        hWopen.preimage (OnePoint.continuous_coe.comp continuous_sigmaMk)
      obtain ⟨U, hUi, hxU, hUW⟩ := (hBbasis i).exists_subset_of_mem_open hzW hpre_open
      refine ⟨(coeS ∘ Sigma.mk i) '' U, Or.inl (Set.mem_iUnion.mpr ⟨i, U, hUi, rfl⟩),
        ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUW⟩
  have hB₀_card : #B₀ ≤ Cardinal.aleph.{u} 1 := by
    calc
      #B₀ ≤ #(Σ i : I, B i) := by
        refine Cardinal.mk_le_of_surjective
          (f := fun p : (Σ i : I, B i) ↦
            (⟨(coeS ∘ Sigma.mk p.1) '' p.2.1,
              Set.mem_iUnion.mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩ : B₀)) ?_
        rintro ⟨W, hW⟩
        obtain ⟨i, U, hUi, rfl⟩ := Set.mem_iUnion.mp hW
        exact ⟨⟨i, ⟨U, hUi⟩⟩, rfl⟩
      _ = Cardinal.sum (fun i : I ↦ #(B i)) :=
        Cardinal.mk_sigma (f := fun i : I ↦ ↥(B i))
      _ ≤ #I * Cardinal.aleph.{u} 1 := by
        refine (Cardinal.sum_le_sum _ (fun _ ↦ Cardinal.aleph.{u} 1) fun i ↦
          (hBcard i).symm ▸ hw i).trans_eq ?_
        simp
      _ ≤ Cardinal.aleph.{u} 1 * Cardinal.aleph.{u} 1 := mul_le_mul' hI le_rfl
      _ = Cardinal.aleph.{u} 1 :=
        Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
  have hB₁_card : #B₁ ≤ Cardinal.aleph.{u} 1 :=
    Cardinal.mk_range_le.trans (mk_finset_le_aleph_one hI)
  have htot : #(↥(B₀ ∪ B₁)) ≤ Cardinal.aleph.{u} 1 := by
    calc
      #(↥(B₀ ∪ B₁)) ≤ #B₀ + #B₁ := Cardinal.mk_union_le B₀ B₁
      _ ≤ Cardinal.aleph.{u} 1 + Cardinal.aleph.{u} 1 := add_le_add hB₀_card hB₁_card
      _ = Cardinal.aleph.{u} 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  exact (topologicalWeight_le_card_of_isTopologicalBasis hBasis).trans htot

/-- Under `ContinuumHypothesis`, $\mathbf{S}$ is closed under suprema of nonempty subsets of
cardinality at most $\aleph_1$. -/
theorem sSup_mem_separableCompactSpectrum_of_card_le_aleph1_of_ch (hCH : ContinuumHypothesis)
    {A : Set Cardinal.{u}} (hA_sub : A ⊆ separableCompactSpectrum.{u}) (hA_ne : A.Nonempty)
    (hA_card : #A ≤ Cardinal.aleph 1) :
    sSup A ∈ separableCompactSpectrum.{u} := by
  let J : Type u := (Cardinal.aleph.{u} 1).ord.ToType
  have hJ_card : #J = Cardinal.aleph.{u} 1 := Cardinal.mk_ord_toType (Cardinal.aleph.{u} 1)
  have hA_lift : Cardinal.lift.{u, u + 1} #↥A ≤ Cardinal.lift.{u + 1, u} #J := by
    simpa [hJ_card] using hA_card
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hA_lift
  let I : Type u := Set.range ι
  let e : I ≃ ↥A := (Equiv.ofInjective ι ι.injective).symm
  have hI_le_aleph1 : #I ≤ Cardinal.aleph.{u} 1 := hJ_card ▸ Cardinal.mk_subtype_le _
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  choose X tX hC hT35 hS hI hcard using fun a : ↥A ↦ hA_sub a.2
  let _ : ∀ i : I, TopologicalSpace (X (e i)) := fun i ↦ tX (e i)
  let _ : ∀ i : I, CompactSpace (X (e i)) := fun i ↦ hC (e i)
  let _ : ∀ i : I, T35Space (X (e i)) := fun i ↦ hT35 (e i)
  let _ : ∀ i : I, SeparableSpace (X (e i)) := fun i ↦ hS (e i)
  let _ : ∀ i : I, Infinite (X (e i)) := fun i ↦ hI (e i)
  have hw_X : ∀ i : I, topologicalWeight (X (e i)) ≤ Cardinal.aleph.{u} 1 := fun i ↦
    hc ▸ topologicalWeight_le_continuum_of_separableSpace (X (e i))
  let S := Σ i : I, X (e i)
  have _ : T2Space S := inferInstance
  have _ : LocallyCompactSpace S := sigma_locallyCompact_t2 (fun i ↦ X (e i))
  have ⟨a₀, ha₀⟩ := hA_ne
  let i₀ : I := e.symm ⟨a₀, ha₀⟩
  have hS_inf : Infinite S := Infinite.of_injective (Sigma.mk i₀) sigma_mk_injective
  let Z := OnePoint S
  have hZ_t2 : T2Space Z := inferInstance
  have hZ_inf : Infinite Z := Infinite.of_injective ((↑) : S → Z) OnePoint.coe_injective
  have hZ_wt : topologicalWeight Z ≤ Cardinal.aleph.{u} 1 :=
    topologicalWeight_onePoint_sigma_le_aleph1 hI_le_aleph1 (fun i ↦ X (e i)) hw_X
  have hbdd : BddAbove A := bddAbove_of_subset_spectrum hA_sub
  have hsup_inf : Cardinal.aleph0 ≤ sSup A :=
    (separableCompactSpectrum_subset_Icc (hA_sub ha₀)).1.trans (le_csSup hbdd ha₀)
  have hI_le_sup : #I ≤ sSup A := by
    by_cases hcnt : #I ≤ Cardinal.aleph0
    · exact hcnt.trans hsup_inf
    · have hunc : Cardinal.aleph0 < #I := not_le.mp hcnt
      have hnot_sub : ¬ A.Subsingleton := fun hsub ↦ by
        have : Countable ↥A := hsub.countable.to_subtype
        have : Countable I := (Equiv.countable_iff e).mpr this
        exact not_le_of_gt hunc (Cardinal.mk_le_aleph0_iff.mpr this)
      have hne_al0 : ∃ a ∈ A, a ≠ Cardinal.aleph0 := by
        by_contra hall
        push Not at hall
        exact hnot_sub fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
      obtain ⟨a₁, ha₁, ha₁_ne⟩ := hne_al0
      have ha₁_gt : Cardinal.aleph0 < a₁ :=
        lt_of_le_of_ne (separableCompactSpectrum_subset_Icc (hA_sub ha₁)).1 ha₁_ne.symm
      have ha₁_ge : Cardinal.aleph.{u} 1 ≤ a₁ :=
        Cardinal.aleph_one_le_iff.mpr ha₁_gt
      exact hI_le_aleph1.trans (ha₁_ge.trans (le_csSup hbdd ha₁))
  have hS_card : #S = sSup A :=
    sSup_cardinalMk_sigma_eq hA_sub hA_ne e hI_le_sup (fun i ↦ X (e i)) (fun i ↦ hcard (e i))
  have hZ_card : #Z = sSup A := by
    have hZe : Z ≃ Option S := Equiv.refl _
    rw [Cardinal.mk_congr hZe, Cardinal.mk_option, hS_card,
      Cardinal.add_eq_left hsup_inf (Cardinal.one_le_aleph0.trans hsup_inf)]
  rw [separableCompactSpectrum_eq_weight_le_aleph1_of_ch hCH]
  exact ⟨Z, inferInstance, inferInstance, hZ_t2, hZ_inf, hZ_wt, hZ_card⟩

end CHAndParovichenko

/-! ### 4. Spectrum-gap characterization and consistency consequences for discrete spaces -/

section ConsistencyConsequences

/-- `DiscreteSpace κ` condenses onto an infinite separable Tychonoff space yet not onto any
infinite separable compact Tychonoff space if and only if
$\mathfrak{c} < \kappa < 2^{\mathfrak{c}}$ and $\kappa \notin \mathbf{S}$. -/
theorem discreteSpace_condensesOnto_separable_not_compact_iff (κ : Cardinal.{u}) :
    ((∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y), CondensesOnto (DiscreteSpace κ) Y) ∧
      ¬ ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
        (_ : SeparableSpace Z) (_ : Infinite Z), CondensesOnto (DiscreteSpace κ) Z) ↔
      (𝔠 : Cardinal.{u}) < κ ∧ κ < (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) ∧
        κ ∉ separableCompactSpectrum.{u} := by
  rw [discreteSpace_condensesOnto_infinite_separable_iff,
    discreteSpace_condensesOnto_separable_compact_iff]
  constructor
  · rintro ⟨⟨hκ_inf, hκ_le⟩, hnot⟩
    have hc_lt : (𝔠 : Cardinal.{u}) < κ := by
      by_contra hle
      exact hnot (repaired_star_subset_separableCompactSpectrum (Or.inl ⟨hκ_inf, not_lt.mp hle⟩))
    have hlt_pow : κ < (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
      refine lt_of_le_of_ne hκ_le ?_
      rintro rfl
      exact hnot two_power_continuum_mem_separableCompactSpectrum
    exact ⟨hc_lt, hlt_pow, hnot⟩
  · rintro ⟨hc_lt, hlt_pow, hnot⟩
    exact ⟨⟨Cardinal.aleph0_le_continuum.trans hc_lt.le, hlt_pow.le⟩, hnot⟩

/-- Whenever $\mathbf{S} = [\aleph_0, \mathfrak{c}] \cup \{2^{\mathfrak{c}}\}$, every cardinal
$\kappa$ satisfying $\mathfrak{c} < \kappa < 2^{\mathfrak{c}}$ yields a discrete space
`DiscreteSpace κ` that condenses onto an infinite separable Tychonoff space yet not onto any
infinite separable compact Tychonoff space. -/
theorem discreteSpace_counterexample_of_minimal_spectrum
    (hspec : separableCompactSpectrum.{u} =
      Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ∪
        {(2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})})
    {κ : Cardinal.{u}} (hc_lt : (𝔠 : Cardinal.{u}) < κ)
    (hκ_lt : κ < (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})) :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y), CondensesOnto (DiscreteSpace κ) Y) ∧
      ¬ ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
        (_ : SeparableSpace Z) (_ : Infinite Z), CondensesOnto (DiscreteSpace κ) Z := by
  refine (discreteSpace_condensesOnto_separable_not_compact_iff κ).mpr ⟨hc_lt, hκ_lt, ?_⟩
  rw [hspec]
  rintro (⟨_, hle⟩ | heq)
  · exact not_lt_of_ge hle hc_lt
  · exact hκ_lt.ne heq

/-- Under `ContinuumHypothesis`, the three-element cardinal set
$\{\aleph_0, \aleph_1, 2^{\aleph_1}\}$ coincides with
$[\aleph_0, \mathfrak{c}] \cup \{2^{\mathfrak{c}}\}$. -/
theorem minimal_spectrum_eq_Icc_union_of_ch (hCH : ContinuumHypothesis) :
    ({Cardinal.aleph0, Cardinal.aleph 1,
        (2 : Cardinal.{u}) ^ Cardinal.aleph 1} : Set Cardinal.{u}) =
      Set.Icc (Cardinal.aleph0 : Cardinal.{u}) (𝔠 : Cardinal.{u}) ∪
        {(2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})} := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  ext κ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Icc, hc]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨le_rfl, Cardinal.aleph0_le_aleph 1⟩
    · exact Or.inl ⟨Cardinal.aleph0_le_aleph 1, le_rfl⟩
    · exact Or.inr rfl
  · rintro (⟨h0, h1⟩ | rfl)
    · rcases eq_or_lt_of_le h0 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (le_antisymm h1 (Cardinal.aleph_one_le_iff.mpr hlt)))
    · exact Or.inr (Or.inr rfl)

/-- If $2^{\mathfrak{c}} \le \mathfrak{c}^+$ (for example under GCH at $\mathfrak{c}$), then no
discrete space condenses onto an infinite separable Tychonoff space without also condensing onto an
infinite separable compact Tychonoff space. -/
theorem not_exists_discrete_counterexample_of_two_power_continuum_le_succ
    (hGCH : (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) ≤ Order.succ (𝔠 : Cardinal.{u})) :
    ¬ ∃ (X : Type u) (_ : TopologicalSpace X) (_ : DiscreteTopology X),
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
          (_ : Infinite Y), CondensesOnto X Y) ∧
        ¬ ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
          (_ : SeparableSpace Z) (_ : Infinite Z), CondensesOnto X Z := by
  rintro ⟨X, tX, hdisc, hsep, hnot_comp⟩
  rw [discrete_condensesOnto_infinite_separable_iff] at hsep
  rw [discrete_condensesOnto_separable_compact_iff] at hnot_comp
  have hpow_eq : (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) = Order.succ (𝔠 : Cardinal.{u}) :=
    le_antisymm hGCH (Order.succ_le_of_lt (Cardinal.cantor (𝔠 : Cardinal.{u})))
  have hle_succ : #X ≤ Order.succ (𝔠 : Cardinal.{u}) := hpow_eq ▸ hsep.2
  rcases Order.le_succ_iff_eq_or_le.mp hle_succ with heq | hle_c
  · exact hnot_comp (heq ▸ hpow_eq ▸ two_power_continuum_mem_separableCompactSpectrum)
  · exact hnot_comp (repaired_star_subset_separableCompactSpectrum (Or.inl ⟨hsep.1, hle_c⟩))

end ConsistencyConsequences

end Papers.arxiv_2511_13850
