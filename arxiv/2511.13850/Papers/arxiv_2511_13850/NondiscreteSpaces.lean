module

public import Papers.arxiv_2511_13850.PositiveResults
public import PaperLib.Topology.Compactness.OmegaBoundedRemainder
public import PaperLib.Topology.Compactification.Parovichenko
public import PaperLib.Topology.Constructions.SubspaceCollapse

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Nondiscrete Counterexamples to Arhangel'skii--Buzyakova Question 2.7 and Remark 3.4

Lean 4 formalization with standard Lean axioms of Remark 3.4, the Section 4 intro, and Section 4.2
("Nondiscrete spaces") of István Juhász, Jan van Mill, and Lajos Soukup,
*Condensations with extra properties* (`arXiv:2511.13850v1`,
`Condensations_4.tex`, public-domain dedication `CC0`).

## Main declarations

- Section 3 Remark 3.4:
`Papers.arxiv_2511_13850.remark_nonSigmaCompact_nowhereSeparable_condensesOnto_compact_separable`
  formalizes Section 3 Remark 3.4 showing that $\sigma$-compactness cannot be omitted from
  Theorem 3.2, via a crowded countably infinite extremally disconnected Tychonoff space $X$ with
  crowded $\omega$-bounded, $\omega$-resolvable, nowhere separable remainder
  $X^* = \beta X \setminus X$ and a countable topological sum $\bigoplus_{n \in \mathbb{N}} T_n$
  of nowhere separable Tychonoff spaces condensing onto the compact separable space $\beta X$.
- `sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable`
  (in `Papers.arxiv_2511_13850`): general Section 4.2 bridge theorem showing that for any
  nonempty compact Hausdorff nowhere separable space $K$ of weight at most $\mathfrak{c}$,
  $\bigoplus_{n \in \mathbb{N}} K$ is locally compact, Tychonoff, and infinite, condenses onto an
  infinite separable Tychonoff space of weight at most $\max(\aleph_0, w(K)) \le \mathfrak{c}$,
  and condenses onto no Hausdorff Baire separable space (in particular, onto no compact Hausdorff
  separable space).
- `Papers.arxiv_2511_13850.topologicalWeight_natStoneCechRemainder_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_natStoneCechRemainder`,
  `Papers.arxiv_2511_13850.sigma_nat_natStoneCechRemainder_counterexample`: unconditional
  counterexample via $\bigoplus_{n \in \mathbb{N}} (\beta\mathbb{N} \setminus \mathbb{N})$.
- `Papers.arxiv_2511_13850.UncountableOnePointCube`,
  `Papers.arxiv_2511_13850.topologicalWeight_uncountableOnePointCube_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_uncountableOnePointCube`,
  `Papers.arxiv_2511_13850.sigma_nat_uncountableOnePointCube_counterexample`: universe-polymorphic
  unconditional counterexample via the countable infinite power of the one-point compactification of
  a discrete space of cardinality $\aleph_1 \le \mathfrak{c}$.
- `Papers.arxiv_2511_13850.NowhereSeparableCone`,
  `Papers.arxiv_2511_13850.topologicalWeight_nowhereSeparableCone_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_nowhereSeparableCone`,
  `Papers.arxiv_2511_13850.sigma_nat_nowhereSeparableCone_counterexample`: universe-polymorphic
  unconditional counterexample via a countable topological sum of continua obtained by collapsing
  the top face of `UncountableOnePointCube × unitInterval` to a point.
- `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`,
  `Papers.arxiv_2511_13850.exists_locallyCompact_condensesOnto_separable_not_compact_separable`,
  `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactSeparableQuestion`:
  unconditional negative answer to Question 2.7 of Arhangel'skii and Buzyakova and the first
  headline theorem of the abstract.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Abstract (`line 58`) & Section 4 intro (`lines 156--162`, Question 2.7):
  `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactSeparableQuestion_def`,
  `Papers.arxiv_2511_13850.arhangelskiiBuzyakovaCompactSeparableQuestion_iff`,
  `Papers.arxiv_2511_13850.exists_locallyCompact_condensesOnto_separable_not_compact_separable`,
  `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactSeparableQuestion`.
- Section 3, Remark 3.4 (`lines 150--154`):
`Papers.arxiv_2511_13850.remark_nonSigmaCompact_nowhereSeparable_condensesOnto_compact_separable`
  (unconditional $\omega$-bounded, $\omega$-resolvable Stone--Čech remainder example).
- Section 4.2 (`lines 264--269`, Nondiscrete spaces):
  - General bridge from Theorems 3.1 & 3.2 (`sigma_nat` bridge, in `Papers.arxiv_2511_13850`):
    `sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable`.
  - $\beta\mathbb{N} \setminus \mathbb{N}$ example:
    `Papers.arxiv_2511_13850.topologicalWeight_natStoneCechRemainder_le_continuum`,
    `Papers.arxiv_2511_13850.isNowhereSeparable_natStoneCechRemainder`,
    `Papers.arxiv_2511_13850.sigma_nat_natStoneCechRemainder_counterexample`.
  - Countable infinite product of 1-point compactifications of $D(\omega_1)$:
    `Papers.arxiv_2511_13850.UncountableOnePointCube`,
    `Papers.arxiv_2511_13850.uncountableOnePointCube_def`,
    `Papers.arxiv_2511_13850.not_isOpen_singleton_uncountableOnePointCube`,
    `Papers.arxiv_2511_13850.topologicalWeight_uncountableOnePointCube_le_continuum`,
    `Papers.arxiv_2511_13850.isNowhereSeparable_uncountableOnePointCube`,
    `Papers.arxiv_2511_13850.sigma_nat_uncountableOnePointCube_counterexample`.
  - Connected continuum cone example:
    `Papers.arxiv_2511_13850.NowhereSeparableCone`,
    `Papers.arxiv_2511_13850.nowhereSeparableCone_def`,
    `Papers.arxiv_2511_13850.topologicalWeight_nowhereSeparableCone_le_continuum`,
    `Papers.arxiv_2511_13850.isNowhereSeparable_nowhereSeparableCone`,
    `Papers.arxiv_2511_13850.sigma_nat_nowhereSeparableCone_counterexample`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_13850

open TopologicalSpace Cardinal Function Set Topology
open PaperLib (SubspaceCollapse)
open scoped OnePoint

section Remark3_4

/-- There exist a crowded countably infinite extremally disconnected Tychonoff space `X` (whose
Stone--Čech remainder is crowded, $\omega$-bounded, $\omega$-resolvable, and nowhere separable) and
a family `T : ℕ → Type` of infinite crowded Tychonoff nowhere separable spaces (not all
$\sigma$-compact) such that `Σ n : ℕ, T n` condenses onto the compact separable extremally
disconnected space `StoneCech X`, yet no summand `T n` is somewhere homeomorphic to
`StoneCech X`. -/
theorem remark_nonSigmaCompact_nowhereSeparable_condensesOnto_compact_separable :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Countable X) (_ : Infinite X)
      (_ : T35Space X) (_ : ExtremallyDisconnected X)
      (T : ℕ → Type) (_ : ∀ n : ℕ, TopologicalSpace (T n))
      (_ : ∀ n : ℕ, T35Space (T n)) (_ : ∀ n : ℕ, Infinite (T n)),
      (∀ x : X, ¬ IsOpen ({x} : Set X)) ∧
      (∀ p : compactificationRemainder (stoneCechUnit : X → StoneCech X),
        ¬ IsOpen ({p} : Set (compactificationRemainder (stoneCechUnit : X → StoneCech X)))) ∧
      OmegaBoundedSpace (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      IsOmegaResolvable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      IsNowhereSeparable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      SeparableSpace (StoneCech X) ∧
      ExtremallyDisconnected (StoneCech X) ∧
      (∀ (n : ℕ) (p : T n), ¬ IsOpen ({p} : Set (T n))) ∧
      (∀ n : ℕ, IsNowhereSeparable (T n)) ∧
      CondensesOnto (Σ n : ℕ, T n) (StoneCech X) ∧
      (¬ ∀ n : ℕ, SigmaCompactSpace (T n)) ∧
      (∀ n : ℕ, ¬ AreSomewhereHomeomorphic (T n) (StoneCech X)) := by
  classical
  obtain ⟨u₀, hu₀⟩ := Ultrafilter.exists_isWeakPPoint
  let U : List ℕ → Ultrafilter ℕ := fun _ ↦ u₀
  have hWP : ∀ s : List ℕ, (U s).IsWeakPPoint := fun _ ↦ hu₀
  let X := UltrafilterTreeSpace U
  have hfree : ∀ s : List ℕ, (U s).IsFree := fun s ↦ (hWP s).isFree
  let _ : T35Space X := UltrafilterTreeSpace.t35Space_of_isFree hfree
  let Y := StoneCech X
  let rem := compactificationRemainder (stoneCechUnit : X → Y)
  have hrem_dense : Dense rem := UltrafilterTreeSpace.dense_remainder hfree
  obtain ⟨S, hS_disj, hS_univ, hS_dense⟩ := UltrafilterTreeSpace.isOmegaResolvable_remainder hWP
  obtain ⟨fX, hfX⟩ := exists_injective_nat X
  let x : ℕ ≃ X := (Function.Embedding.antisymm (Infinite.natEmbedding X) ⟨fX, hfX⟩).some
  let Q : ℕ → Set Y := fun n ↦ Subtype.val '' S n ∪ {stoneCechUnit (x n)}
  let T : ℕ → Type := fun n ↦ Q n
  have hQ_dense : ∀ n : ℕ, Dense (Q n) := fun n ↦ by
    refine Dense.mono Set.subset_union_left ?_
    rw [dense_iff_inter_open]
    intro O hOo hOne
    obtain ⟨y, hyO, hyR⟩ := hrem_dense.inter_open_nonempty O hOo hOne
    obtain ⟨p, hpO, hpS⟩ :=
      (hS_dense n).inter_open_nonempty (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val)
        ⟨⟨y, hyR⟩, hyO⟩
    exact ⟨(p : Y), hpO, ⟨p, hpS, rfl⟩⟩
  have hQ_fin : ∀ n : ℕ, (Q n \ rem).Finite := fun n ↦ by
    refine (Set.finite_singleton (stoneCechUnit (x n))).subset ?_
    rintro z ⟨⟨p, -, rfl⟩ | hsing, hzNotRem⟩
    · exact False.elim (hzNotRem p.2)
    · exact hsing
  have hT_nowhere : ∀ n : ℕ, IsNowhereSeparable (T n) := fun n ↦
    isNowhereSeparable_subtype_of_dense_of_closure_subset UltrafilterTreeSpace.not_isOpen_singleton
      (UltrafilterTreeSpace.closure_subset_remainder_of_countable hWP) (hQ_dense n) (hQ_fin n)
  have hT_ne : ∀ n : ℕ, Nonempty (T n) := fun n ↦ ⟨⟨stoneCechUnit (x n), Or.inr rfl⟩⟩
  have hT_inf : ∀ n : ℕ, Infinite (T n) := fun n ↦
    @IsNowhereSeparable.infinite (T n) _ (hT_ne n) (hT_nowhere n)
  have hQ_disj : Pairwise (Disjoint on Q) := fun m n hmn ↦ Set.disjoint_left.mpr fun z hzm hzn ↦ by
    by_cases hz_rem : z ∈ rem
    · obtain ⟨pm, hpm, rfl⟩ := hzm.resolve_right fun hsing ↦
        apply_notMem_compactificationRemainder stoneCechUnit (x m)
          ((Set.mem_singleton_iff.mp hsing) ▸ hz_rem)
      obtain ⟨pn, hpn, hval⟩ := hzn.resolve_right fun hsing ↦
        apply_notMem_compactificationRemainder stoneCechUnit (x n)
          ((Set.mem_singleton_iff.mp hsing) ▸ hz_rem)
      exact Set.disjoint_left.mp (hS_disj hmn) hpm ((Subtype.ext hval.symm) ▸ hpn)
    · have hzm' : z = stoneCechUnit (x m) := hzm.resolve_left fun ⟨p, _, hp⟩ ↦ hz_rem (hp ▸ p.2)
      have hzn' : z = stoneCechUnit (x n) := hzn.resolve_left fun ⟨p, _, hp⟩ ↦ hz_rem (hp ▸ p.2)
      exact hmn (x.injective (isEmbedding_stoneCechUnit.injective (hzm'.symm.trans hzn')))
  have hQ_univ : (⋃ n : ℕ, Q n) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    by_cases hz_rem : z ∈ rem
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hS_univ ▸ Set.mem_univ (⟨z, hz_rem⟩ : rem))
      exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨⟨z, hz_rem⟩, hn, rfl⟩⟩
    · obtain ⟨w, rfl⟩ := not_not.mp (mem_compactificationRemainder_iff.not.mp hz_rem)
      exact Set.mem_iUnion.mpr ⟨x.symm w, Or.inr (by simp)⟩
  let φ : (Σ n : ℕ, T n) → Y := fun p ↦ p.2.1
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro ⟨m, ym⟩ ⟨n, yn⟩ hEq
      have hval : (ym : Y) = (yn : Y) := hEq
      by_cases hmn : m = n
      · subst hmn; exact congrArg (Sigma.mk m) (Subtype.ext hval)
      · exact False.elim (Set.disjoint_left.mp (hQ_disj hmn) ym.2 (hval.symm ▸ yn.2))
    · obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (hQ_univ ▸ Set.mem_univ z)
      exact ⟨⟨n, ⟨z, hzn⟩⟩, rfl⟩
  have hcond : CondensesOnto (Σ n : ℕ, T n) Y :=
    (condensesOnto_iff (Σ n : ℕ, T n) Y).mpr ⟨φ, (isCondensation_iff φ).mpr
      ⟨continuous_sigma fun _ ↦ continuous_subtype_val, hφ_bij⟩⟩
  have hY_sep : SeparableSpace Y :=
    SeparableSpace.of_denseRange stoneCechUnit denseRange_stoneCechUnit
  have hY_ed : ExtremallyDisconnected Y := extremallyDisconnected_stoneCech X
  have _ : Nonempty Y := ⟨stoneCechUnit (x 0)⟩
  have hY_baire : BaireSpace Y := BaireSpace.of_t2Space_locallyCompactSpace
  have hnot_sigma : ¬ ∀ n : ℕ, SigmaCompactSpace (T n) :=
    not_forall_sigmaCompactSpace_of_nowhereSeparable_condensesOnto hT_nowhere hcond
  have hnot_some : ∀ n : ℕ, ¬ AreSomewhereHomeomorphic (T n) Y := fun n ↦
    not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace (hT_nowhere n)
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    T, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hT_inf,
    UltrafilterTreeSpace.not_isOpen_singleton,
    UltrafilterTreeSpace.not_isOpen_singleton_remainder hfree,
    UltrafilterTreeSpace.omegaBoundedSpace_remainder hWP,
    UltrafilterTreeSpace.isOmegaResolvable_remainder hWP,
    UltrafilterTreeSpace.isNowhereSeparable_remainder hWP,
    hY_sep, hY_ed,
    fun n p ↦ (hT_nowhere n).not_isOpen_singleton p,
    hT_nowhere, hcond, hnot_sigma, hnot_some⟩

end Remark3_4

section GeneralBridgeTheorem

universe u v

private lemma locallyCompactSpace_sigma {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)] :
    LocallyCompactSpace (Σ i, X i) where
  local_compact_nhds p n hn := by
    rcases p with ⟨i, x⟩
    obtain ⟨C, hCx, hCn, hCc⟩ := local_compact_nhds (continuous_sigmaMk.continuousAt hn)
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hCx
    refine ⟨Sigma.mk i '' C, ?_, Set.image_subset_iff.mpr hCn, hCc.image continuous_sigmaMk⟩
    exact mem_nhds_iff.mpr ⟨Sigma.mk i '' U, Set.image_mono hUC,
      isOpenMap_sigmaMk U hUo, ⟨x, hxU, rfl⟩⟩

private lemma t35Space_sigma {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)] :
    T35Space (Σ i, X i) := by
  classical
  have hT0 : T0Space (Σ i, X i) := by
    refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ hij ↦ ?_⟩
    by_cases heq : i = j
    · subst heq
      have hxy : x = y := by
        refine @T0Space.t0 _ _ (inferInstance : T0Space (X i)) x y ?_
        rw [inseparable_iff_forall_isOpen]
        intro U hUo
        have hU_sigma : IsOpen (Sigma.mk i '' U) := isOpenMap_sigmaMk U hUo
        have hiff := inseparable_iff_forall_isOpen.mp hij (Sigma.mk i '' U) hU_sigma
        simpa [Sigma.mk.inj_iff] using hiff
      exact congrArg (Sigma.mk i) hxy
    · exfalso
      have hmem := (inseparable_iff_forall_isOpen.mp hij (Set.range (Sigma.mk i))
        (isOpen_range_sigmaMk)).mp ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hmem
      exact heq (Sigma.ext_iff.mp hz).1
  have hCR : CompletelyRegularSpace (Σ i, X i) := by
    refine ⟨fun ⟨i, x⟩ S hSc hxpS ↦ ?_⟩
    have hpre_closed : IsClosed (Sigma.mk i ⁻¹' S) := hSc.preimage continuous_sigmaMk
    have hx_notMem : x ∉ Sigma.mk i ⁻¹' S := hxpS
    obtain ⟨f, hf_cont, hfx, hf_one⟩ :=
      CompletelyRegularSpace.completely_regular x (Sigma.mk i ⁻¹' S) hpre_closed hx_notMem
    let g : (Σ j, X j) → unitInterval := fun ⟨j, y⟩ ↦
      if h : j = i then f (h ▸ y) else 1
    refine ⟨g, continuous_sigma fun j ↦ ?_, ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        have hfeq : (fun y : X j ↦ g ⟨j, y⟩) = f := funext fun y ↦ by simp [g]
        rw [hfeq]
        exact hf_cont
      · have hconst : (fun y : X j ↦ g ⟨j, y⟩) = fun _ ↦ 1 := funext fun y ↦ by simp [g, hji]
        rw [hconst]
        exact continuous_const
    · simp [g, hfx]
    · rintro ⟨j, y⟩ hyS
      by_cases hji : j = i
      · subst hji
        simp only [g, ↓reduceDIte]
        exact hf_one hyS
      · simp [g, hji]
  exact @T35Space.mk (Σ i, X i) _ hT0 hCR

private def sigmaULiftHomeomorph (I : Type*) (K : Type u)
    [TopologicalSpace K] : (Σ _ : I, K) ≃ₜ (Σ _ : ULift.{u} I, K) where
  toFun p := ⟨ULift.up p.1, p.2⟩
  invFun p := ⟨p.1.down, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun i ↦ by
    change Continuous (Sigma.mk (β := fun _ : ULift.{u} I ↦ K) (ULift.up i))
    exact continuous_sigmaMk
  continuous_invFun := continuous_sigma fun i ↦ by
    change Continuous (Sigma.mk (β := fun _ : I ↦ K) i.down)
    exact continuous_sigmaMk

/-- If `K : Type u` is a nonempty compact Hausdorff nowhere separable space of topological weight
at most $\mathfrak{c}$, then its countably infinite topological sum `Σ _ : ℕ, K` is an infinite
locally compact Tychonoff space that condenses onto an infinite separable Tychonoff space of weight
at most $\max(\aleph_0, w(K)) \le \mathfrak{c}$, yet condenses onto no Hausdorff Baire separable
space `Z : Type v` (and in particular onto no compact separable Hausdorff space). -/
theorem sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    (hw : topologicalWeight K ≤ (𝔠 : Cardinal.{u})) (hnowhere : IsNowhereSeparable K) :
    LocallyCompactSpace (Σ _ : ℕ, K) ∧ T35Space (Σ _ : ℕ, K) ∧ Infinite (Σ _ : ℕ, K) ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, K) Y ∧
          topologicalWeight Y ≤ max Cardinal.aleph0 (topologicalWeight K) ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{u})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, K) Z) := by
  have hLC : LocallyCompactSpace (Σ _ : ℕ, K) := locallyCompactSpace_sigma
  have hT35 : T35Space (Σ _ : ℕ, K) := t35Space_sigma
  have hInf : Infinite (Σ _ : ℕ, K) :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨n, Classical.arbitrary K⟩ : Σ _ : ℕ, K))
      fun _ _ h ↦ (Sigma.ext_iff.mp h).1
  refine ⟨hLC, hT35, hInf, ?_, ?_⟩
  · have hI_inf : Cardinal.aleph0 ≤ #(ULift.{u} ℕ) := by simp
    have hI_le : #(ULift.{u} ℕ) ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.aleph0_le_continuum.trans (Cardinal.cantor (𝔠 : Cardinal.{u})).le
    obtain ⟨Y, tY, hT35Y, hsepY, hinfY, hcondU, hwY⟩ :=
      condensesOnto_separable_of_sigma_weight_le_continuum (ULift.{u} ℕ) hI_inf hI_le
        (fun _ ↦ K) (fun _ ↦ hw)
    have hcond : CondensesOnto (Σ _ : ℕ, K) Y :=
      (sigmaULiftHomeomorph ℕ K).condensesOnto.trans hcondU
    have hlog : Cardinal.log #(ULift.{u} ℕ) = Cardinal.aleph0 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.log_aleph0]
    have hsup : (⨆ _ : ULift.{u} ℕ, topologicalWeight K) = topologicalWeight K := ciSup_const
    have hwY' : topologicalWeight Y ≤ max Cardinal.aleph0 (topologicalWeight K) := by
      simpa only [hlog, hsup] using hwY
    have hwY_c : topologicalWeight Y ≤ (𝔠 : Cardinal.{u}) :=
      hwY'.trans (max_le Cardinal.aleph0_le_continuum hw)
    exact ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwY', hwY_c⟩
  · intro Z _ _ _ _ hcond
    obtain ⟨_, hsome⟩ := exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto hcond
    exact not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace hnowhere hsome

/-- Specialization of
`sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable`
(in `Papers.arxiv_2511_13850`) to compact Hausdorff separable target spaces. -/
theorem not_condensesOnto_compact_separable_of_sigma_nat_isNowhereSeparable
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    (hw : topologicalWeight K ≤ (𝔠 : Cardinal.{u})) (hnowhere : IsNowhereSeparable K)
    (Z : Type v) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SeparableSpace Z] :
    ¬ CondensesOnto (Σ _ : ℕ, K) Z := by
  have : BaireSpace Z := BaireSpace.of_t2Space_locallyCompactSpace
  exact (sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable
    K hw hnowhere).2.2.2.2 Z

end GeneralBridgeTheorem

section Example1StoneCechRemainder

universe v

/-- The Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ has topological weight at
most $\mathfrak{c}$. -/
theorem topologicalWeight_natStoneCechRemainder_le_continuum :
    topologicalWeight NatStoneCechRemainder ≤ (𝔠 : Cardinal.{0}) := by
  have : SeparableSpace (StoneCech ℕ) :=
    SeparableSpace.of_denseRange stoneCechUnit denseRange_stoneCechUnit
  exact (topologicalWeight_subtype_le
    (compactificationRemainder (stoneCechUnit : ℕ → StoneCech ℕ))).trans
    (topologicalWeight_le_continuum_of_separableSpace (StoneCech ℕ))

/-- The Stone--Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ is nowhere separable. -/
theorem isNowhereSeparable_natStoneCechRemainder :
    IsNowhereSeparable NatStoneCechRemainder := by
  rw [isNowhereSeparable_iff]
  intro U hUo hUne hsepU
  obtain ⟨z₀, hz₀U⟩ := hUne
  obtain ⟨O, hOo, hUeq⟩ := isOpen_induced_iff.mp hUo
  have hz₀O : (z₀ : StoneCech ℕ) ∈ O := by rw [← hUeq] at hz₀U; exact hz₀U
  obtain ⟨F, hFz₀, hFc, hFO⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds hz₀O)
  let W : Set (StoneCech ℕ) := interior F
  have hWo : IsOpen W := isOpen_interior
  have hz₀W : (z₀ : StoneCech ℕ) ∈ W := mem_interior_iff_mem_nhds.mpr hFz₀
  have hWO : closure W ⊆ O := (closure_mono interior_subset).trans (hFc.closure_eq.le.trans hFO)
  let S : Set ℕ := stoneCechUnit ⁻¹' W
  have hS_inf : S.Infinite := by
    intro hS_fin
    have hW_sub : W ⊆ closure (stoneCechUnit '' S) := by
      intro w hwW
      rw [mem_closure_iff]
      intro V hVo hwV
      obtain ⟨_, ⟨hwV', hwW'⟩, n, rfl⟩ :=
        denseRange_stoneCechUnit.inter_open_nonempty (V ∩ W) (hVo.inter hWo) ⟨w, hwV, hwW⟩
      exact ⟨stoneCechUnit n, hwV', n, hwW', rfl⟩
    have hcl_eq : closure (stoneCechUnit '' S) = stoneCechUnit '' S :=
      (hS_fin.image stoneCechUnit).isClosed.closure_eq
    have hz₀_mem : (z₀ : StoneCech ℕ) ∈ stoneCechUnit '' S := hcl_eq ▸ hW_sub hz₀W
    obtain ⟨n, -, hn⟩ := hz₀_mem
    exact apply_notMem_compactificationRemainder stoneCechUnit n (hn ▸ z₀.2)
  let e : ℕ → ℕ := Nat.nth (· ∈ S)
  have he_inj : Function.Injective e := (Nat.nth_strictMono hS_inf).injective
  have he_mem : ∀ k : ℕ, e k ∈ S := Nat.nth_mem_of_infinite hS_inf
  let A : (ℕ → Bool) → Set ℕ := fun α ↦ e '' Topology.treeBranchSet α
  have hA_sub : ∀ α : ℕ → Bool, A α ⊆ S := fun α ↦ by
    rintro _ ⟨k, -, rfl⟩; exact he_mem k
  have hA_inf : ∀ α : ℕ → Bool, (A α).Infinite := fun α ↦
    (Topology.treeBranchSet_infinite α).image he_inj.injOn
  have hA_ad : ∀ {α β : ℕ → Bool}, α ≠ β → (A α ∩ A β).Finite := fun {α β} hne ↦ by
    have heq : A α ∩ A β = e '' (Topology.treeBranchSet α ∩ Topology.treeBranchSet β) :=
      (Set.image_inter he_inj).symm
    rw [heq]
    exact (Topology.treeBranchSet_inter_finite hne).image e
  let C : (ℕ → Bool) → Set (StoneCech ℕ) := fun α ↦ stoneCechClopen (isClopen_discrete (A α))
  have hC_sub_O : ∀ α : ℕ → Bool, C α ⊆ O := fun α ↦ by
    have hcl : C α = closure (stoneCechUnit '' A α) :=
      stoneCechClopen_eq_closure_image (isClopen_discrete (A α))
    rw [hcl]
    have himg : stoneCechUnit '' A α ⊆ W := by
      rintro _ ⟨n, hn, rfl⟩; exact hA_sub α hn
    exact (closure_mono himg).trans hWO
  let V : (ℕ → Bool) → Set U := fun α ↦ {u : U | (u.1 : StoneCech ℕ) ∈ C α}
  have hV_open : ∀ α : ℕ → Bool, IsOpen (V α) := fun α ↦
    (isClopen_stoneCechClopen (isClopen_discrete (A α))).isOpen.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hV_ne : ∀ α : ℕ → Bool, (V α).Nonempty := fun α ↦ by
    obtain ⟨p, hp_cl, hp_rem⟩ :=
      nonempty_inter_closure_stoneCechUnit_remainder_of_infinite (hA_inf α)
    have hp_C : p ∈ C α := by
      change p ∈ stoneCechClopen (isClopen_discrete (A α))
      rwa [stoneCechClopen_eq_closure_image (isClopen_discrete (A α))]
    have hp_O : p ∈ O := hC_sub_O α hp_C
    have hp_U : (⟨p, hp_rem⟩ : NatStoneCechRemainder) ∈ U := by rw [← hUeq]; exact hp_O
    exact ⟨⟨⟨p, hp_rem⟩, hp_U⟩, hp_C⟩
  have hV_disj : ∀ {α β : ℕ → Bool}, α ≠ β → Disjoint (V α) (V β) := fun {α β} hne ↦ by
    rw [Set.disjoint_left]
    rintro u huα huβ
    have huC : (u.1 : StoneCech ℕ) ∈
        stoneCechClopen (isClopen_discrete (A α ∩ A β)) := by
      rw [stoneCechClopen_inter (isClopen_discrete (A α)) (isClopen_discrete (A β))]
      exact ⟨huα, huβ⟩
    rw [stoneCechClopen_eq_closure_image (isClopen_discrete (A α ∩ A β)),
      ((hA_ad hne).image stoneCechUnit).isClosed.closure_eq] at huC
    obtain ⟨n, -, hn⟩ := huC
    exact apply_notMem_compactificationRemainder stoneCechUnit n (hn ▸ u.1.2)
  obtain ⟨D, hD_cnt, hD_dense⟩ := @exists_countable_dense U _ hsepU
  choose d hdV hdD using fun α : ℕ → Bool ↦
    hD_dense.inter_open_nonempty (V α) (hV_open α) (hV_ne α)
  let φ : (ℕ → Bool) → D := fun α ↦ ⟨d α, hdD α⟩
  have hφ_inj : Function.Injective φ := fun α β h ↦ by
    by_contra hne
    have heq : d α = d β := congrArg Subtype.val h
    exact Set.disjoint_left.mp (hV_disj hne) (hdV α) (heq ▸ hdV β)
  have hle_D : #(ℕ → Bool) ≤ #D := Cardinal.mk_le_of_injective hφ_inj
  have hcard_fun : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat]
    simp [Cardinal.two_power_aleph0]
  have hD_le : #D ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt
  exact not_lt_of_ge ((hcard_fun ▸ hle_D).trans hD_le) Cardinal.aleph0_lt_continuum

/-- The countable topological sum $\bigoplus_{n \in \mathbb{N}} (\beta\mathbb{N} \setminus
\mathbb{N})$ is infinite, locally compact, and Tychonoff, condenses onto an infinite separable
Tychonoff space of weight at most $\mathfrak{c}$, and condenses onto no Hausdorff Baire separable
space (in particular, onto no compact separable Hausdorff space). -/
theorem sigma_nat_natStoneCechRemainder_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, NatStoneCechRemainder) ∧
      T35Space (Σ _ : ℕ, NatStoneCechRemainder) ∧
      Infinite (Σ _ : ℕ, NatStoneCechRemainder) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, NatStoneCechRemainder) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{0})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, NatStoneCechRemainder) Z) := by
  have h := sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{0, v}
    NatStoneCechRemainder topologicalWeight_natStoneCechRemainder_le_continuum
    isNowhereSeparable_natStoneCechRemainder
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ := h
  exact ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end Example1StoneCechRemainder

section Example2UncountableOnePointCube

universe u v

private abbrev UncountableDiscrete : Type u :=
  WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥

private lemma discreteTopology_uncountableDiscrete : DiscreteTopology UncountableDiscrete.{u} :=
  ⟨rfl⟩

private lemma infinite_uncountableDiscrete : Infinite UncountableDiscrete.{u} := by
  rw [← Cardinal.aleph0_le_mk_iff]
  have hmk : #UncountableDiscrete.{u} = Cardinal.aleph.{u} 1 := by
    change #(WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥) = Cardinal.aleph.{u} 1
    rw [Cardinal.mk_congr (WithTopology.equiv _ _), Cardinal.mk_ord_toType]
  rw [hmk]
  exact Cardinal.aleph0_le_aleph 1

private lemma nonempty_uncountableDiscrete : Nonempty UncountableDiscrete.{u} :=
  let _ : Infinite UncountableDiscrete.{u} := infinite_uncountableDiscrete
  inferInstance

private lemma cardinalMk_uncountableDiscrete :
    #UncountableDiscrete.{u} = Cardinal.aleph.{u} 1 := by
  change #(WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥) = Cardinal.aleph.{u} 1
  rw [Cardinal.mk_congr (WithTopology.equiv _ _), Cardinal.mk_ord_toType]

private lemma topologicalWeight_onePoint_discrete {α : Type u} [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] :
    topologicalWeight (OnePoint α) ≤ #α := by
  let coeMap : α → OnePoint α := fun a ↦ (a : OnePoint α)
  let ℬ₁ : Set (Set (OnePoint α)) := Set.range fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))
  let ℬ₂ : Set (Set (OnePoint α)) := Set.range fun F : Finset α ↦ (coeMap '' (F : Set α))ᶜ
  have hbasis : IsTopologicalBasis (ℬ₁ ∪ ℬ₂) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (⟨a, rfl⟩ | ⟨F, rfl⟩)
      · rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
        exact isOpen_discrete _
      · exact (F.finite_toSet.image coeMap).isClosed.isOpen_compl
    · intro p U hpU hUopen
      cases p with
      | coe a =>
        exact ⟨{(a : OnePoint α)}, Or.inl ⟨a, rfl⟩, Set.mem_singleton _,
          Set.singleton_subset_iff.mpr hpU⟩
      | infty =>
        have hfin : (coeMap ⁻¹' U : Set α)ᶜ.Finite :=
          isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hpU).mp hUopen).2
        classical
        let F : Finset α := hfin.toFinset
        refine ⟨(coeMap '' (F : Set α))ᶜ, Or.inr ⟨F, rfl⟩,
          fun ⟨a, _, ha⟩ ↦ OnePoint.coe_ne_infty a ha, fun q hq ↦ ?_⟩
        cases q with
        | infty => exact hpU
        | coe a => by_contra haU; exact hq ⟨a, hfin.mem_toFinset.mpr haU, rfl⟩
  calc
    topologicalWeight (OnePoint α) ≤ #(ℬ₁ ∪ ℬ₂ : Set (Set (OnePoint α))) :=
      topologicalWeight_le_card_of_isTopologicalBasis hbasis
    _ ≤ #ℬ₁ + #ℬ₂ := Cardinal.mk_union_le _ _
    _ ≤ #α + #(Finset α) := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = #α + #α := by rw [Cardinal.mk_finset_of_infinite α]
    _ = #α := Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)

private lemma topologicalWeight_fun_nat_le_max_aleph0 (X : Type u) [TopologicalSpace X] :
    topologicalWeight (ℕ → X) ≤ max Cardinal.aleph0 (topologicalWeight X) := by
  obtain ⟨B, hB_basis, hB_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hbasis : IsTopologicalBasis (Set.range (listNatPiCylinder (X := X) (B := B))) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      induction l with
      | nil => rw [listNatPiCylinder_nil]; exact isOpen_univ
      | cons p l ih =>
        rw [listNatPiCylinder_cons]
        exact ((hB_basis.isOpen p.2.2).preimage (continuous_apply p.1)).inter ih
    · intro g W hgW hWo
      obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWo g hgW
      choose b hbB hgb hbsub using fun i : I ↦
        hB_basis.exists_subset_of_mem_open (hU i.1 i.2).2 (hU i.1 i.2).1
      let l : List (ℕ × ↥B) := I.attach.toList.map fun i ↦ (i.1, ⟨b i, hbB i⟩)
      refine ⟨listNatPiCylinder l, Set.mem_range_self l, ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
        exact hgb i
      · intro h hh
        refine hsub fun i hiI ↦ ?_
        let iSub : I := ⟨i, Finset.mem_coe.mp hiI⟩
        have hmem_l : (i, (⟨b iSub, hbB iSub⟩ : ↥B)) ∈ l :=
          List.mem_map.mpr ⟨iSub, Finset.mem_toList.mpr (Finset.mem_attach I iSub), rfl⟩
        exact hbsub iSub (hh _ hmem_l)
  have hle₁ : topologicalWeight (ℕ → X) ≤ #(List (ℕ × ↥B)) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans Cardinal.mk_range_le
  have hle₂ : #(List (ℕ × ↥B)) ≤ max Cardinal.aleph0 #(ℕ × ↥B) :=
    Cardinal.mk_list_le_max (ℕ × ↥B)
  have hprod : #(ℕ × ↥B) ≤ max Cardinal.aleph0 #↥B := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    calc
      Cardinal.aleph0 * #↥B ≤ Cardinal.aleph0 * max Cardinal.aleph0 #↥B :=
        mul_le_mul' le_rfl (le_max_right Cardinal.aleph0 #↥B)
      _ = max Cardinal.aleph0 #↥B :=
        Cardinal.mul_eq_right (le_max_left Cardinal.aleph0 #↥B) (le_max_left Cardinal.aleph0 #↥B)
          Cardinal.aleph0_pos.ne'
  rw [← hB_card]
  exact hle₁.trans (hle₂.trans (max_le (le_max_left Cardinal.aleph0 #↥B) hprod))

/-- Countable infinite product of copies of the one-point compactification of the discrete space
of cardinality $\aleph_1 \le \mathfrak{c}$. -/
@[expose] def UncountableOnePointCube : Type u :=
  ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)

/-- Definitional unfolding of `Papers.arxiv_2511_13850.UncountableOnePointCube`. -/
lemma uncountableOnePointCube_def :
    UncountableOnePointCube.{u} =
      (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)) :=
  rfl

/-- Product topology on `UncountableOnePointCube`. -/
instance instTopologicalSpaceUncountableOnePointCube :
    TopologicalSpace UncountableOnePointCube.{u} :=
  inferInstanceAs
    (TopologicalSpace (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)))

/-- Compactness of `UncountableOnePointCube`. -/
instance instCompactSpaceUncountableOnePointCube : CompactSpace UncountableOnePointCube.{u} :=
  inferInstanceAs
    (CompactSpace (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)))

/-- Hausdorff separation of `UncountableOnePointCube`. -/
instance instT2SpaceUncountableOnePointCube : T2Space UncountableOnePointCube.{u} := by
  let _ : DiscreteTopology UncountableDiscrete.{u} := discreteTopology_uncountableDiscrete
  exact inferInstanceAs
    (T2Space (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)))

/-- Tychonoff separation of `UncountableOnePointCube`. -/
instance instT35SpaceUncountableOnePointCube : T35Space UncountableOnePointCube.{u} := by
  let _ : DiscreteTopology UncountableDiscrete.{u} := discreteTopology_uncountableDiscrete
  exact inferInstanceAs
    (T35Space (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)))

/-- Nonemptiness of `UncountableOnePointCube`. -/
instance instNonemptyUncountableOnePointCube : Nonempty UncountableOnePointCube.{u} :=
  inferInstanceAs (Nonempty (ℕ → OnePoint (WithTopology (Cardinal.aleph.{u} 1).ord.ToType ⊥)))

/-- `UncountableOnePointCube` has no isolated points. -/
theorem not_isOpen_singleton_uncountableOnePointCube (x : UncountableOnePointCube.{u}) :
    ¬ IsOpen ({x} : Set UncountableOnePointCube.{u}) := by
  let _ : Nonempty UncountableDiscrete.{u} := nonempty_uncountableDiscrete
  let x₀ : ℕ → OnePoint UncountableDiscrete.{u} := x
  change ¬ IsOpen ({x₀} : Set (ℕ → OnePoint UncountableDiscrete.{u}))
  intro hopen
  obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hopen x₀ rfl
  let m : ℕ := I.sup id + 1
  have hm : m ∉ I := fun hmI ↦ Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hmI)
  have hne : ∃ y : OnePoint UncountableDiscrete.{u}, y ≠ x₀ m := by
    let a : UncountableDiscrete.{u} := Classical.arbitrary _
    rcases eq_or_ne (x₀ m) ∞ with hx | hx
    · exact ⟨(a : OnePoint UncountableDiscrete.{u}), by rw [hx]; exact OnePoint.coe_ne_infty a⟩
    · exact ⟨∞, hx.symm⟩
  obtain ⟨y, hy⟩ := hne
  let g : ℕ → OnePoint UncountableDiscrete.{u} := Function.update x₀ m y
  have hg_mem : g ∈ {z : ℕ → OnePoint UncountableDiscrete.{u} | ∀ i ∈ I, z i ∈ U i} := by
    intro i hiI
    have him : i ≠ m := fun heq ↦ hm (heq ▸ hiI)
    change Function.update x₀ m y i ∈ U i
    rw [Function.update_of_ne him]
    exact (hU i hiI).2
  have hgx : g = x₀ := Set.mem_singleton_iff.mp (hsub hg_mem)
  have hgx_m := congrFun hgx m
  exact hy (by simpa [g] using hgx_m)

/-- `UncountableOnePointCube` has topological weight at most $\mathfrak{c}$. -/
theorem topologicalWeight_uncountableOnePointCube_le_continuum :
    topologicalWeight UncountableOnePointCube.{u} ≤ (𝔠 : Cardinal.{u}) := by
  let _ : DiscreteTopology UncountableDiscrete.{u} := discreteTopology_uncountableDiscrete
  let _ : Infinite UncountableDiscrete.{u} := infinite_uncountableDiscrete
  change topologicalWeight (ℕ → OnePoint UncountableDiscrete.{u}) ≤ (𝔠 : Cardinal.{u})
  have hw_factor : topologicalWeight (OnePoint UncountableDiscrete.{u}) ≤ (𝔠 : Cardinal.{u}) := by
    refine (topologicalWeight_onePoint_discrete).trans ?_
    rw [cardinalMk_uncountableDiscrete]
    exact Cardinal.aleph_one_le_continuum
  exact (topologicalWeight_fun_nat_le_max_aleph0 (OnePoint UncountableDiscrete.{u})).trans
    (max_le Cardinal.aleph0_le_continuum hw_factor)

/-- `UncountableOnePointCube` is nowhere separable (`IsNowhereSeparable`). -/
theorem isNowhereSeparable_uncountableOnePointCube :
    IsNowhereSeparable UncountableOnePointCube.{u} := by
  let _ : DiscreteTopology UncountableDiscrete.{u} := discreteTopology_uncountableDiscrete
  let _ : Infinite UncountableDiscrete.{u} := infinite_uncountableDiscrete
  rw [isNowhereSeparable_iff]
  change ∀ U : Set (ℕ → OnePoint UncountableDiscrete.{u}),
    IsOpen U → U.Nonempty → ¬ SeparableSpace U
  intro U hUo ⟨g₀, hg₀⟩ hsepU
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hUo g₀ hg₀
  let m : ℕ := I.sup id + 1
  have hm : m ∉ I := fun hmI ↦ Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hmI)
  let proj : U → OnePoint UncountableDiscrete.{u} := fun u ↦ u.1 m
  have hproj_cont : Continuous proj := (continuous_apply m).comp continuous_subtype_val
  have hproj_surj : Function.Surjective proj := fun y ↦ by
    have hyU : Function.update g₀ m y ∈ U := by
      refine hsub fun i hiI ↦ ?_
      have him : i ≠ m := fun heq ↦ hm (heq ▸ hiI)
      simpa [him] using (hV i hiI).2
    exact ⟨⟨Function.update g₀ m y, hyU⟩, by simp [proj]⟩
  have hsep_factor : SeparableSpace (OnePoint UncountableDiscrete.{u}) :=
    hproj_surj.denseRange.separableSpace hproj_cont
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    @exists_countable_dense (OnePoint UncountableDiscrete.{u}) _ hsep_factor
  have hcoe_mem : ∀ a : UncountableDiscrete.{u}, (a : OnePoint UncountableDiscrete.{u}) ∈ D := by
    intro a
    have hopen_a : IsOpen ({(a : OnePoint UncountableDiscrete.{u})} :
        Set (OnePoint UncountableDiscrete.{u})) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    obtain ⟨_, hya, hyD⟩ :=
      hD_dense.inter_open_nonempty {(a : OnePoint UncountableDiscrete.{u})} hopen_a
        (Set.singleton_nonempty _)
    rwa [← Set.mem_singleton_iff.mp hya]
  let φ : UncountableDiscrete.{u} → D :=
    fun a ↦ ⟨(a : OnePoint UncountableDiscrete.{u}), hcoe_mem a⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    OnePoint.coe_injective (congrArg Subtype.val h)
  have hle : Cardinal.aleph.{u} 1 ≤ Cardinal.aleph0.{u} := by
    calc
      Cardinal.aleph.{u} 1 = #UncountableDiscrete.{u} := cardinalMk_uncountableDiscrete.symm
      _ ≤ #D := Cardinal.mk_le_of_injective hφ_inj
      _ ≤ Cardinal.aleph0.{u} := Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt
  exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph_one)

/-- In every universe `Type u`, $\bigoplus_{n \in \mathbb{N}} \mathrm{UncountableOnePointCube}$ is
infinite, locally compact, and Tychonoff, condenses onto an infinite separable Tychonoff space of
weight at most $\mathfrak{c}$, and condenses onto no Hausdorff Baire separable space (in
particular, onto no compact separable Hausdorff space). -/
theorem sigma_nat_uncountableOnePointCube_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, UncountableOnePointCube.{u}) ∧
      T35Space (Σ _ : ℕ, UncountableOnePointCube.{u}) ∧
      Infinite (Σ _ : ℕ, UncountableOnePointCube.{u}) ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, UncountableOnePointCube.{u}) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{u})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, UncountableOnePointCube.{u}) Z) := by
  have h := sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{u, v}
    UncountableOnePointCube.{u} topologicalWeight_uncountableOnePointCube_le_continuum
    isNowhereSeparable_uncountableOnePointCube
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ := h
  exact ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end Example2UncountableOnePointCube

section Example3NowhereSeparableCone

universe u v

/-- Topological cone over `UncountableOnePointCube.{u}` obtained by collapsing the top face
`{p | p.2 = 1}` of `UncountableOnePointCube.{u} × unitInterval` to a single apex point. -/
@[expose] def NowhereSeparableCone : Type u :=
  SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1}

/-- Definitional unfolding of `Papers.arxiv_2511_13850.NowhereSeparableCone`. -/
lemma nowhereSeparableCone_def :
    NowhereSeparableCone.{u} =
      SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1} :=
  rfl

private lemma isClosed_coneApexSet :
    IsClosed {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1} :=
  isClosed_singleton.preimage continuous_snd

private lemma isCompact_coneApexSet :
    IsCompact {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1} :=
  isClosed_coneApexSet.isCompact

/-- Quotient topology on `NowhereSeparableCone`. -/
instance instTopologicalSpaceNowhereSeparableCone :
    TopologicalSpace NowhereSeparableCone.{u} :=
  inferInstanceAs
    (TopologicalSpace (SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1}))

/-- Compactness of `NowhereSeparableCone`. -/
instance instCompactSpaceNowhereSeparableCone :
    CompactSpace NowhereSeparableCone.{u} :=
  inferInstanceAs
    (CompactSpace (SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1}))

/-- Hausdorff separation of `NowhereSeparableCone`. -/
instance instT2SpaceNowhereSeparableCone : T2Space NowhereSeparableCone.{u} := by
  change T2Space (SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1})
  exact SubspaceCollapse.t2Space isCompact_coneApexSet

/-- Tychonoff separation of `NowhereSeparableCone`. -/
instance instT35SpaceNowhereSeparableCone : T35Space NowhereSeparableCone.{u} := by
  change T35Space (SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1})
  exact @T4Space.instT35Space _ _ (SubspaceCollapse.t4Space isClosed_coneApexSet)

/-- Nonemptiness of `NowhereSeparableCone`. -/
instance instNonemptyNowhereSeparableCone : Nonempty NowhereSeparableCone.{u} :=
  inferInstanceAs
    (Nonempty (SubspaceCollapse {p : UncountableOnePointCube.{u} × unitInterval | p.2 = 1}))

/-- Connectedness of `NowhereSeparableCone`. -/
instance instConnectedSpaceNowhereSeparableCone :
    ConnectedSpace NowhereSeparableCone.{u} := by
  let A : Set (UncountableOnePointCube.{u} × unitInterval) := {p | p.2 = 1}
  change ConnectedSpace (SubspaceCollapse A)
  let k₀ : UncountableOnePointCube.{u} := Classical.arbitrary _
  let apex : SubspaceCollapse A := SubspaceCollapse.mk A (k₀, 1)
  let ray : UncountableOnePointCube.{u} → Set (SubspaceCollapse A) := fun k ↦
    SubspaceCollapse.mk A '' ((fun t : unitInterval ↦ (k, t)) '' Set.univ)
  have hray_pre : ∀ k, IsPreconnected (ray k) := fun k ↦
    (isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn).image _
      (SubspaceCollapse.continuous_mk A).continuousOn
  have hapex_mem : ∀ k, apex ∈ ray k := fun k ↦ by
    refine ⟨(k, 1), ⟨1, Set.mem_univ 1, rfl⟩, ?_⟩
    exact SubspaceCollapse.mk_eq_mk_of_mem rfl rfl
  have hcov : (⋃ k, ray k) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    induction q using SubspaceCollapse.ind with
    | h p => exact Set.mem_iUnion.mpr ⟨p.1, p, ⟨p.2, Set.mem_univ p.2, rfl⟩, rfl⟩
  have hpre_univ : IsPreconnected (Set.univ : Set (SubspaceCollapse A)) := by
    rw [← hcov]
    exact isPreconnected_iUnion ⟨apex, Set.mem_iInter.mpr hapex_mem⟩ hray_pre
  exact @ConnectedSpace.mk _ _ ⟨hpre_univ⟩ inferInstance

private lemma topologicalWeight_prod_le_mul (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] :
    topologicalWeight (X × Y) ≤ topologicalWeight X * topologicalWeight Y := by
  obtain ⟨BX, hBX_basis, hBX_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  obtain ⟨BY, hBY_basis, hBY_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have hprod : IsTopologicalBasis (Set.image2 (· ×ˢ ·) BX BY) := hBX_basis.prod hBY_basis
  have himg : #(Set.image2 (· ×ˢ ·) BX BY) ≤ #↥BX * #↥BY := by
    have heq : Set.image2 (· ×ˢ ·) BX BY =
        Set.range (fun p : ↥BX × ↥BY ↦ p.1.1 ×ˢ p.2.1) := by
      ext s
      simp [Set.mem_image2]
    rw [heq]
    exact Cardinal.mk_range_le.trans (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id])
  exact (topologicalWeight_le_card_of_isTopologicalBasis hprod).trans
    (himg.trans (by rw [hBX_card, hBY_card]))

/-- `NowhereSeparableCone` has topological weight at most $\mathfrak{c}$. -/
theorem topologicalWeight_nowhereSeparableCone_le_continuum :
    topologicalWeight NowhereSeparableCone.{u} ≤ (𝔠 : Cardinal.{u}) := by
  let A : Set (UncountableOnePointCube.{u} × unitInterval) := {p | p.2 = 1}
  change topologicalWeight (SubspaceCollapse A) ≤ (𝔠 : Cardinal.{u})
  have hw_unit : topologicalWeight (ULift.{u} unitInterval) ≤ Cardinal.aleph0.{u} := by
    obtain ⟨B, hB_cnt, -, hB_basis⟩ := exists_countable_basis unitInterval
    have hbasis_u : IsTopologicalBasis
        ((fun U : Set unitInterval ↦ ULift.down ⁻¹' U) '' B) := by
      rw [Homeomorph.ulift.isInducing.eq_induced]
      exact hB_basis.induced ULift.down
    have : Countable ↥B := hB_cnt.to_subtype
    have hcard_u : #↥((fun U : Set unitInterval ↦ ULift.down ⁻¹' U) '' B) ≤
        Cardinal.aleph0.{u} := by
      have hsub : #↥((fun U : Set unitInterval ↦ ULift.down ⁻¹' U) '' B) ≤
          #(ULift.{u} ↥B) := by
        refine Cardinal.mk_le_of_injective
          (f := fun s ↦ ULift.up ⟨ULift.down '' s.1, ?_⟩) ?_
        · obtain ⟨U, hUB, hUeq⟩ := s.2
          have himg : ULift.down '' s.1 = U := by
            rw [← hUeq]
            exact Set.image_preimage_eq U ULift.down_surjective
          rwa [himg]
        · intro a b hab
          have himg : ULift.down '' a.1 = ULift.down '' b.1 :=
            congrArg (fun z : ULift.{u} ↥B ↦ z.down.1) hab
          have hpre := congrArg (Set.preimage ULift.down) himg
          rw [Set.preimage_image_eq _ ULift.down_injective,
            Set.preimage_image_eq _ ULift.down_injective] at hpre
          exact Subtype.ext hpre
      exact hsub.trans
        (by rw [Cardinal.mk_uLift, Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0)
    exact (topologicalWeight_le_card_of_isTopologicalBasis hbasis_u).trans hcard_u
  have hw_prod :
      topologicalWeight (UncountableOnePointCube.{u} × ULift.{u} unitInterval) ≤
        (𝔠 : Cardinal.{u}) := by
    refine (topologicalWeight_prod_le_mul _ _).trans ?_
    calc
      topologicalWeight UncountableOnePointCube.{u} *
          topologicalWeight (ULift.{u} unitInterval) ≤
          (𝔠 : Cardinal.{u}) * Cardinal.aleph0.{u} :=
        mul_le_mul' topologicalWeight_uncountableOnePointCube_le_continuum hw_unit
      _ = (𝔠 : Cardinal.{u}) :=
        Cardinal.mul_eq_left Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
          Cardinal.aleph0_pos.ne'
  have : T2Space (SubspaceCollapse A) := SubspaceCollapse.t2Space isCompact_coneApexSet
  let X := UncountableOnePointCube.{u} × ULift.{u} unitInterval
  let q : X → SubspaceCollapse A := fun p ↦ SubspaceCollapse.mk A (p.1, p.2.down)
  have hq_cont : Continuous q :=
    (SubspaceCollapse.continuous_mk A).comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
  have hq_surj : Function.Surjective q := fun y ↦ by
    induction y using SubspaceCollapse.ind with
    | h p => exact ⟨(p.1, ULift.up p.2), rfl⟩
  have hq_cl : IsClosedMap q := hq_cont.isClosedMap
  obtain ⟨B, hB_basis, hB_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let Ufam : List ↥B → Set X := fun l ↦ ⋃ b ∈ l, b.1
  let Vfam : List ↥B → Set (SubspaceCollapse A) := fun l ↦ (q '' (Ufam l)ᶜ)ᶜ
  have hV_basis : IsTopologicalBasis (Set.range Vfam) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      have hUo : IsOpen (Ufam l) :=
        isOpen_iUnion fun b ↦ isOpen_iUnion fun (_ : b ∈ l) ↦ hB_basis.isOpen b.2
      exact (hq_cl _ hUo.isClosed_compl).isOpen_compl
    · intro y W hyW hWo
      have hfib_comp : IsCompact (q ⁻¹' {y}) :=
        (isClosed_singleton.preimage hq_cont).isCompact
      have hpre_open : IsOpen (q ⁻¹' W) := hWo.preimage hq_cont
      have hcov : ∀ x : q ⁻¹' {y}, ∃ b : ↥B, x.1 ∈ b.1 ∧ b.1 ⊆ q ⁻¹' W := fun x ↦
        let ⟨b, hbB, hxb, hbW⟩ := hB_basis.exists_subset_of_mem_open
          (by rw [Set.mem_preimage]; have hx := Set.mem_singleton_iff.mp x.2; rwa [hx]) hpre_open
        ⟨⟨b, hbB⟩, hxb, hbW⟩
      choose b_of hx_b hb_sub using hcov
      obtain ⟨t, ht_cov⟩ := hfib_comp.elim_finite_subcover (fun x : q ⁻¹' {y} ↦ (b_of x).1)
        (fun x ↦ hB_basis.isOpen (b_of x).2) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_b ⟨x, hx⟩⟩
      let l : List ↥B := t.toList.map b_of
      refine ⟨Vfam l, Set.mem_range_self l, ?_, ?_⟩
      · rintro ⟨x, hxU, hqx⟩
        apply hxU
        obtain ⟨z, hz_mem, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov hqx)
        exact Set.mem_iUnion₂.mpr ⟨b_of z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz_mem, rfl⟩,
          hxz⟩
      · intro y' hy'
        obtain ⟨x', rfl⟩ := hq_surj y'
        have hx'U : x' ∈ Ufam l := by
          by_contra hx'nU
          exact hy' (Set.mem_image_of_mem q hx'nU)
        obtain ⟨b, hbl, hxb⟩ := Set.mem_iUnion₂.mp hx'U
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hbl
        exact hb_sub z hxb
  have hle_list : topologicalWeight (SubspaceCollapse A) ≤ #(List ↥B) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hV_basis).trans Cardinal.mk_range_le
  have hle_max : #(List ↥B) ≤ max Cardinal.aleph0.{u} #↥B := Cardinal.mk_list_le_max ↥B
  exact hle_list.trans (hle_max.trans (max_le Cardinal.aleph0_le_continuum (hB_card ▸ hw_prod)))

/-- `NowhereSeparableCone` is nowhere separable (`IsNowhereSeparable`). -/
theorem isNowhereSeparable_nowhereSeparableCone :
    IsNowhereSeparable NowhereSeparableCone.{u} := by
  rw [isNowhereSeparable_iff]
  let A : Set (UncountableOnePointCube.{u} × unitInterval) := {p | p.2 = 1}
  change ∀ W : Set (SubspaceCollapse A),
    IsOpen W → W.Nonempty → ¬ SeparableSpace W
  intro W hWo hWne hsepW
  let U_prod : Set (UncountableOnePointCube.{u} × unitInterval) := SubspaceCollapse.mk A ⁻¹' W
  have hU_open : IsOpen U_prod := hWo.preimage (SubspaceCollapse.continuous_mk A)
  obtain ⟨q₀, hq₀W⟩ := hWne
  obtain ⟨⟨k₀, t₀⟩, hkt₀⟩ := SubspaceCollapse.mk_surjective A q₀
  have hkt₀_U : (k₀, t₀) ∈ U_prod := by
    change SubspaceCollapse.mk A (k₀, t₀) ∈ W
    rw [hkt₀]
    exact hq₀W
  have hV_ne : (U_prod ∩ Aᶜ).Nonempty := by
    by_cases ht₀ : t₀ = 1
    · subst ht₀
      rw [isOpen_prod_iff] at hU_open
      obtain ⟨O₁, O₂, hO₁, hO₂, hk₀O₁, ht₀O₂, hO_sub⟩ := hU_open k₀ 1 hkt₀_U
      have hne_pt : ∃ t₁ : unitInterval, t₁ ∈ O₂ ∧ t₁ ≠ 1 := by
        by_contra! hall
        have hsing : O₂ = {(1 : unitInterval)} := by
          ext t
          exact ⟨fun ht ↦ Set.mem_singleton_iff.mpr (hall t ht),
            fun ht ↦ Set.mem_singleton_iff.mp ht ▸ ht₀O₂⟩
        have hne_nb : (𝓝[≠] (1 : unitInterval)).NeBot := inferInstance
        exact hne_nb.ne ((isOpen_singleton_iff_punctured_nhds (1 : unitInterval)).mp (hsing ▸ hO₂))
      obtain ⟨t₁, ht₁O₂, ht₁_ne⟩ := hne_pt
      exact ⟨(k₀, t₁), hO_sub ⟨hk₀O₁, ht₁O₂⟩, ht₁_ne⟩
    · exact ⟨(k₀, t₀), hkt₀_U, ht₀⟩
  obtain ⟨⟨k₁, t₁⟩, hkt₁_U, hkt₁_Ac⟩ := hV_ne
  have hV_open : IsOpen (U_prod ∩ Aᶜ) := hU_open.inter isClosed_coneApexSet.isOpen_compl
  rw [isOpen_prod_iff] at hV_open
  obtain ⟨O₁, O₂, hO₁, hO₂, hk₁O₁, ht₁O₂, hO_sub⟩ := hV_open k₁ t₁ ⟨hkt₁_U, hkt₁_Ac⟩
  let R : Set (UncountableOnePointCube.{u} × unitInterval) := O₁ ×ˢ O₂
  have hR_open : IsOpen R := hO₁.prod hO₂
  have hR_sub_U : R ⊆ U_prod := hO_sub.trans Set.inter_subset_left
  have hR_sub_Ac : R ⊆ Aᶜ := hO_sub.trans Set.inter_subset_right
  let restr : ↥(Aᶜ) → SubspaceCollapse A := Aᶜ.domRestrict (SubspaceCollapse.mk A)
  have hrestr_emb : IsOpenEmbedding restr :=
    SubspaceCollapse.isOpenEmbedding_domRestrict_mk isClosed_coneApexSet
  let R_Ac : Set ↥(Aᶜ) := (Subtype.val : ↥(Aᶜ) → _) ⁻¹' R
  have hRAc_open : IsOpen R_Ac := hR_open.preimage continuous_subtype_val
  let V_cone : Set (SubspaceCollapse A) := restr '' R_Ac
  have hVcone_open : IsOpen V_cone := hrestr_emb.isOpenMap R_Ac hRAc_open
  have hVcone_sub_W : V_cone ⊆ W := by
    rintro _ ⟨p, hpR, rfl⟩
    exact hR_sub_U hpR
  let V_W : Set W := (Subtype.val : W → SubspaceCollapse A) ⁻¹' V_cone
  have hVW_open : IsOpen V_W := hVcone_open.preimage continuous_subtype_val
  have hsep_VW : SeparableSpace V_W := hVW_open.separableSpace
  let φ : R → V_W := fun p ↦
    ⟨⟨restr ⟨p.1, hR_sub_Ac p.2⟩, hVcone_sub_W ⟨⟨p.1, hR_sub_Ac p.2⟩, p.2, rfl⟩⟩,
      ⟨⟨p.1, hR_sub_Ac p.2⟩, p.2, rfl⟩⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨q, hqW⟩, ⟨p, hpR, hpq⟩⟩
    exact ⟨⟨p.1, hpR⟩, Subtype.ext (Subtype.ext hpq)⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := @exists_countable_dense V_W _ hsep_VW
  have : Countable D := hD_cnt.to_subtype
  let pOf : D → R := fun d ↦ (hφ_surj d.1).choose
  have hpOf : ∀ d : D, φ (pOf d) = d.1 := fun d ↦ (hφ_surj d.1).choose_spec
  let D₁ : Set O₁ := Set.range fun d : D ↦ ⟨(pOf d).1.1, (pOf d).2.1⟩
  have hD₁_cnt : D₁.Countable := Set.countable_range _
  have hD₁_dense : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro G hGo ⟨k, hkG⟩
    let G₀ : Set UncountableOnePointCube.{u} := Subtype.val '' G
    have hG₀_open : IsOpen G₀ := hO₁.isOpenMap_subtype_val G hGo
    have hG₀_sub : G₀ ⊆ O₁ := Subtype.coe_image_subset O₁ G
    let R' : Set (UncountableOnePointCube.{u} × unitInterval) := G₀ ×ˢ O₂
    have hR'_open : IsOpen R' := hG₀_open.prod hO₂
    have hR'_sub_R : R' ⊆ R := Set.prod_mono hG₀_sub Subset.rfl
    let R'_Ac : Set ↥(Aᶜ) := (Subtype.val : ↥(Aᶜ) → _) ⁻¹' R'
    have hR'_Ac_open : IsOpen R'_Ac := hR'_open.preimage continuous_subtype_val
    let V' : Set (SubspaceCollapse A) := restr '' R'_Ac
    have hV'_open : IsOpen V' := hrestr_emb.isOpenMap R'_Ac hR'_Ac_open
    let V'_W : Set V_W := (fun v : V_W ↦ (v.1.1 : SubspaceCollapse A)) ⁻¹' V'
    have hV'_W_open : IsOpen V'_W :=
      hV'_open.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have hkt_R' : (k.1, t₁) ∈ R' := ⟨⟨k, hkG, rfl⟩, ht₁O₂⟩
    have hkt_R : (k.1, t₁) ∈ R := hR'_sub_R hkt_R'
    have hkt_Ac : (k.1, t₁) ∈ Aᶜ := hR_sub_Ac hkt_R
    have hV'_W_ne : V'_W.Nonempty :=
      ⟨φ ⟨(k.1, t₁), hkt_R⟩, ⟨⟨(k.1, t₁), hkt_Ac⟩, hkt_R', rfl⟩⟩
    obtain ⟨d_val, hdV, hdD⟩ := hD_dense.inter_open_nonempty V'_W hV'_W_open hV'_W_ne
    let d : D := ⟨d_val, hdD⟩
    have hd_mem : (φ (pOf d)).1.1 ∈ V' := by rw [hpOf d]; exact hdV
    obtain ⟨q_Ac, hq_Ac_mem, hq_eq⟩ := hd_mem
    have hpeq : (⟨(pOf d).1, hR_sub_Ac (pOf d).2⟩ : ↥(Aᶜ)) = q_Ac :=
      hrestr_emb.injective hq_eq.symm
    have hp_R' : (pOf d).1 ∈ R' := by
      have h1 : (⟨(pOf d).1, hR_sub_Ac (pOf d).2⟩ : ↥(Aᶜ)) ∈ R'_Ac := hpeq ▸ hq_Ac_mem
      exact h1
    obtain ⟨⟨k_mem, hk_G, hk_eq⟩, -⟩ := hp_R'
    refine ⟨⟨(pOf d).1.1, (pOf d).2.1⟩, ?_, Set.mem_range_self d⟩
    have hk_coe : (⟨(pOf d).1.1, (pOf d).2.1⟩ : O₁) = k_mem := Subtype.ext hk_eq.symm
    rwa [hk_coe]
  have hsep_O₁ : SeparableSpace O₁ := ⟨⟨D₁, hD₁_cnt, hD₁_dense⟩⟩
  exact isNowhereSeparable_uncountableOnePointCube O₁ hO₁ ⟨k₁, hk₁O₁⟩ hsep_O₁

/-- In every universe `Type u`, $\bigoplus_{n \in \mathbb{N}} \mathrm{NowhereSeparableCone}$ is a
countable topological sum of continua (`CompactSpace`, `T2Space`, `ConnectedSpace`) that is
infinite, locally compact, and Tychonoff, condenses onto an infinite separable Tychonoff space of
weight at most $\mathfrak{c}$, and condenses onto no Hausdorff Baire separable space (in
particular, onto no compact separable Hausdorff space). -/
theorem sigma_nat_nowhereSeparableCone_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, NowhereSeparableCone.{u}) ∧
      T35Space (Σ _ : ℕ, NowhereSeparableCone.{u}) ∧
      Infinite (Σ _ : ℕ, NowhereSeparableCone.{u}) ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, NowhereSeparableCone.{u}) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{u})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, NowhereSeparableCone.{u}) Z) := by
  have h := sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{u, v}
    NowhereSeparableCone.{u} topologicalWeight_nowhereSeparableCone_le_continuum
    isNowhereSeparable_nowhereSeparableCone
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ := h
  exact ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end Example3NowhereSeparableCone

section HeadlineAbstractTheorem

universe u

/-- Whether every infinite locally compact Tychonoff space that condenses onto an infinite
separable Tychonoff space also condenses onto a compact separable Tychonoff space. -/
@[expose] def ArhangelskiiBuzyakovaCompactSeparableQuestion : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T35Space X] [LocallyCompactSpace X] [Infinite X],
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y), CondensesOnto X Y) →
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
      (_ : SeparableSpace Z), CondensesOnto X Z

/-- Definitional unfolding of
`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`. -/
lemma arhangelskiiBuzyakovaCompactSeparableQuestion_def :
    ArhangelskiiBuzyakovaCompactSeparableQuestion.{u} =
      (∀ (X : Type u) [TopologicalSpace X] [T35Space X] [LocallyCompactSpace X] [Infinite X],
        (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
          (_ : Infinite Y), CondensesOnto X Y) →
        ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
          (_ : SeparableSpace Z), CondensesOnto X Z) :=
  rfl

/-- Logical characterization of
`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`. -/
@[simp, grind =]
theorem arhangelskiiBuzyakovaCompactSeparableQuestion_iff :
    ArhangelskiiBuzyakovaCompactSeparableQuestion.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X] [LocallyCompactSpace X] [Infinite X],
        (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
          (_ : Infinite Y), CondensesOnto X Y) →
        ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
          (_ : SeparableSpace Z), CondensesOnto X Z :=
  Iff.rfl

/-- In every universe `Type u`, there exists an infinite locally compact Tychonoff space `X` that
condenses onto an infinite separable Tychonoff space `Y`, yet does not condense onto any compact
separable Tychonoff space `Z`. -/
theorem exists_locallyCompact_condensesOnto_separable_not_compact_separable :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T35Space X) (_ : LocallyCompactSpace X)
      (_ : Infinite X),
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y), CondensesOnto X Y) ∧
      ¬ ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T35Space Z)
        (_ : SeparableSpace Z), CondensesOnto X Z := by
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -⟩, hno⟩ :=
    sigma_nat_nowhereSeparableCone_counterexample.{u, u}
  refine ⟨Σ _ : ℕ, NowhereSeparableCone.{u}, inferInstance, hT35, hLC, hInf,
    ⟨Y, tY, hT35Y, hsepY, hinfY, hcond⟩, ?_⟩
  rintro ⟨Z, tZ, hCZ, hT35Z, hsepZ, hcondZ⟩
  have : T2Space Z := inferInstance
  have : BaireSpace Z := BaireSpace.of_t2Space_locallyCompactSpace
  exact hno Z hcondZ

/-- Negation of
`Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`:
not every infinite locally compact Tychonoff space condensing onto an infinite separable Tychonoff
space condenses onto a compact separable Tychonoff space. -/
theorem not_arhangelskiiBuzyakovaCompactSeparableQuestion :
    ¬ ArhangelskiiBuzyakovaCompactSeparableQuestion.{u} := by
  intro hQ
  obtain ⟨X, tX, hT35, hLC, hInf, hsep, hno⟩ :=
    exists_locallyCompact_condensesOnto_separable_not_compact_separable.{u}
  exact hno (hQ X hsep)

end HeadlineAbstractTheorem

end Papers.arxiv_2511_13850
