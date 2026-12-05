module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_23255.PlanarRankCounting
public import Papers.arxiv_2510_23255.PostCriticallyCountable

/-!
# Random Non-Autonomous Fractal Cubes, No-Corner Condition, and $H_0$ Rank Growth

Randomly generated non-autonomous fractal $d$-cubes and planar $H_0$ rank growth of Sections 6.3
and 6.4 of `arXiv:2510.23255v2`, proved under
standard Lean axioms:
- `CodimRSubsets`, `ofDeletedFinset`, `exists_codimRSubset_keep_avoid`: Definition 6.9
  (`def:randomSq`, $\mathcal{P}_r(I)$).
- `codimRUniformMeasure`, `codimRProductMeasure`, `lastBlockHitCount`,
  `ae_tendsto_lastBlockHitCount_mul_div_atTop`: uniform distribution on $\mathcal{P}_r(I)$,
  infinite product measure, and i.i.d. block-renewal Borel–Cantelli asymptotics.
- `randomFractalCube_isConnected_locallyConnected_of_lt`,
  `randomFractalCube_exists_coreLine_of_lt_prod`,
  `ae_diam_coordProj_eq_zero_of_ge_prod`,
  `ae_isTotallyDisconnected_randomFractalCubeLimitSet`,
  `randomFractalCube_phase_transition`: Theorem 6.10 (`th:randomSq`, items 1–4).
- `ae_satisfiesNoCorner`: Lemma 6.12 (`lem:nocorner`).
- `ae_tendsto_log_finrank_orientedHomology_zero_div`: Theorem 6.13 (`th:H0Growth`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  `\label{def:randomSq}` (`L1654–1657`), `\label{th:randomSq}` (`L1661–1684`),
  `\label{lem:nocorner}` (`L1778–1791`), `\label{th:H0Growth}` (`L1795–1947`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology MeasureTheory PreAbstractSimplicialComplex
open scoped NNReal ENNReal

/-! ### 1. Definition 6.9 (`def:randomSq`): $\mathcal{P}_r(I)$ and uniform product measure -/

/-- **Definition 6.9 (`def:randomSq`, `L1654–1657`)**: for $I = \prod_{k=1}^d \{0, \dots, n_k-1\}$,
`CodimRSubsets n r` ($\mathcal{P}_r(I)$) is the set of nonempty subsets $I' \subseteq I$ such that
`#(I \ I') = r`. -/
def CodimRSubsets {d : ℕ} (n : Fin d → ℕ) (r : ℕ) : Set (NonemptySubsets (CubeIndex n)) :=
  {S : NonemptySubsets (CubeIndex n) | ((Set.univ : Set (CubeIndex n)) \ S.1).ncard = r}

@[simp] theorem mem_codimRSubsets_iff {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    {S : NonemptySubsets (CubeIndex n)} :
    S ∈ CodimRSubsets n r ↔ ((Set.univ : Set (CubeIndex n)) \ S.1).ncard = r :=
  Iff.rfl

theorem ncard_compl_codimRSubsets {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (s : ↥(CodimRSubsets n r)) :
    ((Set.univ : Set (CubeIndex n)) \ s.1.1).ncard = r :=
  s.2

theorem natCard_cubeIndex {d : ℕ} (n : Fin d → ℕ) :
    Nat.card (CubeIndex n) = ∏ k : Fin d, n k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

theorem fintypeCard_cubeIndex {d : ℕ} (n : Fin d → ℕ) :
    Fintype.card (CubeIndex n) = ∏ k : Fin d, n k := by
  rw [Fintype.card_pi]; simp

theorem natCard_elem_codimRSubsets {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (s : ↥(CodimRSubsets n r)) :
    Nat.card ↥s.1.1 = (∏ k : Fin d, n k) - r := by
  let _ : Fintype ↥s.1.1 := Fintype.ofFinite _
  have hdisj : Disjoint s.1.1 ((Set.univ : Set (CubeIndex n)) \ s.1.1) := disjoint_sdiff_self_right
  have hunion : s.1.1 ∪ ((Set.univ : Set (CubeIndex n)) \ s.1.1) = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ (em (x ∈ s.1.1)).imp id fun h ↦ ⟨trivial, h⟩⟩
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, Set.ncard_univ, natCard_cubeIndex, s.2, Set.ncard_eq_toFinset_card'] at hsum
  have hcard : Nat.card ↥s.1.1 = s.1.1.toFinset.card := by
    rw [Nat.card_eq_fintype_card]; simp
  omega

private lemma compl_finset_nonempty {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) (D : Finset (CubeIndex n)) (hD : D.card = r) :
    ((↑D : Set (CubeIndex n))ᶜ).Nonempty := by
  have hprod_pos : 1 ≤ ∏ k : Fin d, n k :=
    Finset.one_le_prod fun k _ ↦ by have := hn k; omega
  have hlt : D.card < (Finset.univ : Finset (CubeIndex n)).card := by
    rw [Finset.card_univ, fintypeCard_cubeIndex, hD]; omega
  have hne_fin : ((Finset.univ : Finset (CubeIndex n)) \ D).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact absurd (Finset.card_le_card hempty) (by omega)
  rcases hne_fin with ⟨x, hx⟩
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

private lemma compl_finset_mem_codimRSubsets {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ k, 2 ≤ n k) (hr : r ≤ (∏ k : Fin d, n k) - 1) (D : Finset (CubeIndex n))
    (hD : D.card = r) :
    (⟨(↑D : Set (CubeIndex n))ᶜ, compl_finset_nonempty hn hr D hD⟩ :
      NonemptySubsets (CubeIndex n)) ∈ CodimRSubsets n r := by
  change ((Set.univ : Set (CubeIndex n)) \ (↑D : Set (CubeIndex n))ᶜ).ncard = r
  have hdiff : (Set.univ : Set (CubeIndex n)) \ (↑D : Set (CubeIndex n))ᶜ = (↑D : Set _) := by
    ext x; simp
  rw [hdiff, Set.ncard_coe_finset, hD]

/-- Construct an element of `↥(CodimRSubsets n r)` by deleting a Finset `D` of cardinality `r`
when `r ≤ (∏ k, n k) - 1` and `∀ k, 2 ≤ n k`. -/
def ofDeletedFinset {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) (D : Finset (CubeIndex n)) (hD : D.card = r) :
    ↥(CodimRSubsets n r) :=
  ⟨⟨(↑D : Set (CubeIndex n))ᶜ, compl_finset_nonempty hn hr D hD⟩,
    compl_finset_mem_codimRSubsets hn hr D hD⟩

@[simp] theorem mem_ofDeletedFinset_iff {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) (D : Finset (CubeIndex n)) (hD : D.card = r)
    (i : CubeIndex n) :
    i ∈ ((ofDeletedFinset hn hr D hD).1).1 ↔ i ∉ D :=
  Iff.rfl

/-- Combinatorial existence helper in $\mathcal{P}_r(I)$: given disjoint Finsets `D₀` (must omit)
and `A` (must retain) with `D₀.card ≤ r` and `r + A.card ≤ ∏ k, n k`, there exists
`s : ↥(CodimRSubsets n r)` omitting `D₀` and retaining `A`. -/
theorem exists_codimRSubset_keep_avoid {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1)
    (D₀ A : Finset (CubeIndex n)) (hdisj : Disjoint D₀ A)
    (hD₀ : D₀.card ≤ r) (hA : r + A.card ≤ ∏ k : Fin d, n k) :
    ∃ s : ↥(CodimRSubsets n r),
      (∀ i ∈ D₀, i ∉ s.1.1) ∧ (∀ i ∈ A, i ∈ s.1.1) := by
  classical
  let Pool : Finset (CubeIndex n) := Finset.univ \ (D₀ ∪ A)
  have hPool_card : r - D₀.card ≤ Pool.card := by
    have huniv : (Finset.univ : Finset (CubeIndex n)).card = ∏ k : Fin d, n k :=
      fintypeCard_cubeIndex n
    have hDA_sub : D₀ ∪ A ⊆ Finset.univ := Finset.subset_univ _
    have hDA_card : (D₀ ∪ A).card = D₀.card + A.card := Finset.card_union_of_disjoint hdisj
    have hcard_sdiff := Finset.card_sdiff_of_subset hDA_sub
    dsimp only [Pool]
    omega
  obtain ⟨E, hEPool, hE_card⟩ := Finset.exists_subset_card_eq hPool_card
  have hdisj_D₀E : Disjoint D₀ E :=
    Finset.disjoint_left.mpr fun x hxD hxE ↦
      (Finset.mem_sdiff.mp (hEPool hxE)).2 (Finset.mem_union_left A hxD)
  let D := D₀ ∪ E
  have hD_card : D.card = r := by
    rw [Finset.card_union_of_disjoint hdisj_D₀E, hE_card]; omega
  refine ⟨ofDeletedFinset hn hr D hD_card, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [mem_ofDeletedFinset_iff, not_not]
    exact Finset.mem_union_left E hi
  · rw [mem_ofDeletedFinset_iff]
    intro hiD
    rcases Finset.mem_union.mp hiD with hiD₀ | hiE
    · exact Finset.disjoint_left.mp hdisj hiD₀ hi
    · exact (Finset.mem_sdiff.mp (hEPool hiE)).2 (Finset.mem_union_right D₀ hi)

theorem codimRSubsets_nonempty {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    Nonempty ↥(CodimRSubsets n r) := by
  have hprod_pos : 1 ≤ ∏ k : Fin d, n k :=
    Finset.one_le_prod fun k _ ↦ by have := hn k; omega
  obtain ⟨s, -, -⟩ := exists_codimRSubset_keep_avoid hn hr ∅ ∅ (Finset.disjoint_empty_left _)
    (Nat.zero_le r) (by rw [Finset.card_empty, add_zero]; omega)
  exact ⟨s⟩

/-- Discrete measurable space on `↥(CodimRSubsets n r)`. -/
instance instMeasurableSpaceCodimRSubsets {d : ℕ} (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSpace ↥(CodimRSubsets n r) :=
  ⊤

/-- Every subset of `↥(CodimRSubsets n r)` is measurable. -/
instance instDiscreteMeasurableSpaceCodimRSubsets {d : ℕ} (n : Fin d → ℕ) (r : ℕ) :
    DiscreteMeasurableSpace ↥(CodimRSubsets n r) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on $\mathcal{P}_r(I) = \mathrm{CodimRSubsets}\,n\,r$
(`th:randomSq`, `L1663`). -/
def codimRUniformMeasure {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    Measure ↥(CodimRSubsets n r) :=
  let _ := hn; let _ := hr
  Measure.uniformOfFinset (Set.toFinite (Set.univ : Set ↥(CodimRSubsets n r))).toFinset

instance instIsProbabilityMeasureCodimRUniform {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ k, 2 ≤ n k) (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    IsProbabilityMeasure (codimRUniformMeasure hn hr) := by
  refine ⟨?_⟩
  rw [codimRUniformMeasure, Measure.uniformOfFinset_apply]
  let F := (Set.toFinite (Set.univ : Set ↥(CodimRSubsets n r))).toFinset
  have hne : Nonempty ↥(CodimRSubsets n r) := codimRSubsets_nonempty hn hr
  have hF_ne : F.Nonempty := let ⟨s₀⟩ := hne; ⟨s₀, by simp [F]⟩
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hF_ne.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem codimRUniformMeasure_singleton_pos {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ k, 2 ≤ n k) (hr : r ≤ (∏ k : Fin d, n k) - 1) (s : ↥(CodimRSubsets n r)) :
    0 < codimRUniformMeasure hn hr {s} := by
  let F := (Set.toFinite (Set.univ : Set ↥(CodimRSubsets n r))).toFinset
  have hsF : s ∈ F := by simp [F]
  rw [codimRUniformMeasure, Measure.uniformOfFinset_apply_singleton_of_mem hsF]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top F.card)

/-- Infinite product probability measure on `ℕ → ↥(CodimRSubsets n r)` choosing each stage subset
$I^{(j)}$ independently and uniformly from $\mathcal{P}_r(I)$. -/
abbrev codimRProductMeasure {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    Measure (ℕ → ↥(CodimRSubsets n r)) :=
  Measure.infinitePi fun _ : ℕ ↦ codimRUniformMeasure hn hr

instance instIsProbabilityMeasureCodimRProduct {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ k, 2 ≤ n k) (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    IsProbabilityMeasure (codimRProductMeasure hn hr) := by
  dsimp only [codimRProductMeasure]; infer_instance

/-- Random fractal cube NIFS associated with a sample `ω : ℕ → ↥(CodimRSubsets n r)`. -/
abbrev randomFractalCubeNIFS {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → ↥(CodimRSubsets n r)) :
    NonautonomousIFS (UnitCube d) (fun j ↦ ↥((ω j).1).1) :=
  fractalCubeNIFS hn (fun j ↦ (ω j).1)

/-- Limit set $J(\omega) \subseteq [0, 1]^d$ of `randomFractalCubeNIFS hn ω`. -/
abbrev randomFractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → ↥(CodimRSubsets n r)) : Set (UnitCube d) :=
  fractalCubeLimitSet hn (fun j ↦ (ω j).1)

theorem randomFractalCubeLimitSet_def {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → ↥(CodimRSubsets n r)) :
    randomFractalCubeLimitSet hn ω = fractalCubeLimitSet hn (fun j ↦ (ω j).1) :=
  rfl

/-! ### 2. Infinite-product Borel–Cantelli & block-renewal asymptotic lemmas -/

/-- If `s₀ ∈ E` has `0 < μ {s₀}`, then any shifted tail avoids staying outside `E` forever with
probability `1`. -/
theorem measure_forall_shift_notMem_eq_zero {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} {s₀ : α} (hs₀ : s₀ ∈ E) (hpos : 0 < μ {s₀}) (j₀ : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω : ℕ → α | ∀ m : ℕ, ω (j₀ + m) ∉ E} = 0 := by
  have hE_pos : 0 < μ E := hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hs₀))
  have hsum : μ E + μ Eᶜ = 1 := by
    rw [measure_compl (DiscreteMeasurableSpace.forall_measurableSet E) (measure_ne_top μ E),
      measure_univ, add_tsub_cancel_of_le prob_le_one]
  have hq_lt : μ Eᶜ < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h1 ↦ ?_
    rw [h1] at hsum
    have h0 : μ E = 0 :=
      ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)
    exact hE_pos.ne' h0
  have hle : ∀ K : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ μ) {ω : ℕ → α | ∀ m : ℕ, ω (j₀ + m) ∉ E} ≤ (μ Eᶜ) ^ K := by
    intro K
    let s : Finset ℕ := (Finset.range K).map ⟨fun m ↦ j₀ + m, add_right_injective j₀⟩
    have hs_card : s.card = K := by simp [s]
    let C : Set (ℕ → α) := (s : Set ℕ).pi fun _ ↦ Eᶜ
    have hsub : {ω : ℕ → α | ∀ m : ℕ, ω (j₀ + m) ∉ E} ⊆ C := by
      intro ω hω r hr
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hr) with ⟨m, _, rfl⟩
      exact hω m
    calc Measure.infinitePi (fun _ : ℕ ↦ μ) {ω : ℕ → α | ∀ m : ℕ, ω (j₀ + m) ∉ E}
        ≤ Measure.infinitePi (fun _ : ℕ ↦ μ) C := measure_mono hsub
      _ = ∏ _r ∈ s, μ Eᶜ := Measure.infinitePi_pi (fun _ : ℕ ↦ μ)
          (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)
      _ = (μ Eᶜ) ^ K := by rw [Finset.prod_const, hs_card]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) (Eventually.of_forall hle))

/-- Second Borel–Cantelli specialization on `Measure.infinitePi (fun _ ↦ μ)` (`L1680`): if `E`
contains a point `s₀` with `0 < μ {s₀}`, then `ω j ∈ E` occurs infinitely often almost surely. -/
theorem ae_infinite_of_singleton_pos {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} {s₀ : α} (hs₀ : s₀ ∈ E) (hpos : 0 < μ {s₀}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), {j : ℕ | ω j ∈ E}.Infinite := by
  rw [ae_iff]
  have hsub : {ω : ℕ → α | ¬ {j : ℕ | ω j ∈ E}.Infinite} ⊆
      ⋃ j₀ : ℕ, {ω : ℕ → α | ∀ m : ℕ, ω (j₀ + m) ∉ E} := by
    intro ω hfin
    rw [Set.mem_ofPred_eq, Set.not_infinite] at hfin
    let F := hfin.toFinset
    let j₀ := F.sup id + 1
    refine Set.mem_iUnion.mpr ⟨j₀, fun m hm ↦ ?_⟩
    have hmemF : j₀ + m ∈ F := hfin.mem_toFinset.mpr hm
    have hle : j₀ + m ≤ F.sup id := Finset.le_sup (f := id) hmemF
    omega
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  exact measure_forall_shift_notMem_eq_zero μ hs₀ hpos

/-- Maximum `1 ≤ s ≤ N` (`0` if none) for which block `s - 1` (`r ↦ ω (b * (s - 1) + r)`)
satisfies `hit` (`T_k` in Theorems 6.13 and 6.16). -/
def lastBlockHitCount {α : Type*} (b : ℕ) (hit : (Fin b → α) → Prop) [DecidablePred hit]
    (ω : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | N + 1 =>
    if hit (fun r : Fin b ↦ ω (b * N + r.1)) then N + 1
    else lastBlockHitCount b hit ω N

theorem lastBlockHitCount_le {α : Type*} (b : ℕ) (hit : (Fin b → α) → Prop) [DecidablePred hit]
    (ω : ℕ → α) (N : ℕ) :
    lastBlockHitCount b hit ω N ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    dsimp only [lastBlockHitCount]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ N)

theorem hit_of_pos_lastBlockHitCount {α : Type*} {b : ℕ} {hit : (Fin b → α) → Prop}
    [DecidablePred hit] {ω : ℕ → α} {N : ℕ} (hpos : 0 < lastBlockHitCount b hit ω N) :
    hit (fun r : Fin b ↦ ω (b * (lastBlockHitCount b hit ω N - 1) + r.1)) := by
  induction N with
  | zero => simp [lastBlockHitCount] at hpos
  | succ N ih =>
    dsimp only [lastBlockHitCount] at hpos ⊢
    split_ifs with hN
    · simpa using hN
    · rw [ite_eq_right_iff.mpr fun h ↦ (hN h).elim] at hpos
      exact ih hpos

theorem le_lastBlockHitCount_of_hit {α : Type*} {b : ℕ} {hit : (Fin b → α) → Prop}
    [DecidablePred hit] {ω : ℕ → α} {s N : ℕ} (hsN : s < N)
    (hhit : hit (fun r : Fin b ↦ ω (b * s + r.1))) :
    s + 1 ≤ lastBlockHitCount b hit ω N := by
  induction N with
  | zero => omega
  | succ N ih =>
    dsimp only [lastBlockHitCount]
    split_ifs with hN
    · omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsN) with rfl | hlt
      · exact (hN hhit).elim
      · exact ih hlt

private lemma measure_noBlockHit_le {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {b : ℕ} (hb : 1 ≤ b) (g₀ : Fin b → α) (a m : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ)
      {ω : ℕ → α | ∀ s : ℕ, a ≤ s → s < a + m → (fun r : Fin b ↦ ω (b * s + r.1)) ≠ g₀} ≤
      (1 - ∏ r : Fin b, μ {g₀ r}) ^ m := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let J : Finset ℕ := Finset.Ico (b * a) (b * (a + m))
  let Good : Finset (Fin m → Fin b → α) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.univ.erase g₀
  let toSeq (H : Fin m → Fin b → α) (n : ℕ) : α :=
    if h : a ≤ n / b ∧ n / b < a + m then
      H ⟨n / b - a, by omega⟩ ⟨n % b, Nat.mod_lt n hb⟩
    else g₀ ⟨0, hb⟩
  let cyl (H : Fin m → Fin b → α) : Set (ℕ → α) :=
    (J : Set ℕ).pi fun n ↦ {toSeq H n}
  have hsub : {ω : ℕ → α | ∀ s : ℕ, a ≤ s → s < a + m →
      (fun r : Fin b ↦ ω (b * s + r.1)) ≠ g₀} ⊆ ⋃ H ∈ Good, cyl H := by
    intro ω hω
    let Hω : Fin m → Fin b → α := fun s r ↦ ω (b * (a + s.1) + r.1)
    have hHω_mem : Hω ∈ Good :=
      Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_erase.mpr
        ⟨hω (a + s.1) (Nat.le_add_right a s.1) (by omega), Finset.mem_univ _⟩
    refine Set.mem_biUnion hHω_mem fun n hnJ ↦ ?_
    have hn_bounds := Finset.mem_Ico.mp (Finset.mem_coe.mp hnJ)
    have hdiv_ge : a ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr (by linarith [hn_bounds.1])
    have hdiv_lt : n / b < a + m := (Nat.div_lt_iff_lt_mul hb).mpr (by linarith [hn_bounds.2])
    have hcond : a ≤ n / b ∧ n / b < a + m := ⟨hdiv_ge, hdiv_lt⟩
    change ω n ∈ {toSeq Hω n}
    rw [Set.mem_singleton_iff]
    simp only [toSeq, hcond, Hω]
    congr 1
    rw [Nat.add_sub_of_le hdiv_ge, Nat.div_add_mod]
  have hcyl_eq : ∀ H : Fin m → Fin b → α,
      Measure.infinitePi (fun _ : ℕ ↦ μ) (cyl H) = ∏ s : Fin m, ∏ r : Fin b, μ {H s r} := by
    intro H
    rw [Measure.infinitePi_pi (fun _ : ℕ ↦ μ)
      (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
    have hbij : (∏ p ∈ (Finset.univ : Finset (Fin m × Fin b)), μ {H p.1 p.2}) =
        ∏ n ∈ J, μ {toSeq H n} := by
      refine Finset.prod_bij (fun (p : Fin m × Fin b) _ ↦ b * (a + p.1.1) + p.2.1)
        (fun p _ ↦ Finset.mem_Ico.mpr ⟨by nlinarith [p.1.2, p.2.2], by nlinarith [p.1.2, p.2.2]⟩)
        (fun p₁ _ p₂ _ h ↦ ?_)
        (fun n hnJ ↦ ?_)
        (fun p _ ↦ ?_)
      · have hdiv := congrArg (· / b) h
        rw [Nat.mul_add_div hb, Nat.mul_add_div hb,
          Nat.div_eq_zero_iff.mpr (Or.inr p₁.2.2),
          Nat.div_eq_zero_iff.mpr (Or.inr p₂.2.2)] at hdiv
        have hs_val : p₁.1.1 = p₂.1.1 := by omega
        have hs : p₁.1 = p₂.1 := Fin.ext hs_val
        have hr : p₁.2 = p₂.2 := Fin.ext (by rw [hs_val] at h; omega)
        exact Prod.ext hs hr
      · have hn_bounds := Finset.mem_Ico.mp hnJ
        have hdiv_ge : a ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr (by linarith [hn_bounds.1])
        have hdiv_lt : n / b < a + m := (Nat.div_lt_iff_lt_mul hb).mpr (by linarith [hn_bounds.2])
        refine ⟨(⟨n / b - a, by omega⟩, ⟨n % b, Nat.mod_lt n hb⟩), Finset.mem_univ _, ?_⟩
        dsimp only
        rw [Nat.add_sub_of_le hdiv_ge, Nat.div_add_mod]
      · have hdiv : (b * (a + p.1.1) + p.2.1) / b = a + p.1.1 := by
          rw [Nat.mul_add_div hb, Nat.div_eq_zero_iff.mpr (Or.inr p.2.2), add_zero]
        have hmod : (b * (a + p.1.1) + p.2.1) % b = p.2.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
        have hcond : a ≤ (b * (a + p.1.1) + p.2.1) / b ∧
            (b * (a + p.1.1) + p.2.1) / b < a + m := by
          rw [hdiv]; exact ⟨Nat.le_add_right a p.1.1, Nat.add_lt_add_left p.1.2 a⟩
        have hto : toSeq H (b * (a + p.1.1) + p.2.1) =
            H ⟨(b * (a + p.1.1) + p.2.1) / b - a, by omega⟩
              ⟨(b * (a + p.1.1) + p.2.1) % b, Nat.mod_lt _ hb⟩ :=
          dite_eq_left_of_eq_true (eq_true hcond)
        have hp1 : p.1 = ⟨(b * (a + p.1.1) + p.2.1) / b - a, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hdiv]; omega)
        have hp2 : p.2 = ⟨(b * (a + p.1.1) + p.2.1) % b, Nat.mod_lt _ hb⟩ :=
          Fin.ext (by dsimp only; exact hmod.symm)
        rw [hto, ← hp1, ← hp2]
    rw [← hbij, Fintype.prod_prod_type]
  have hsum_single : (∑ x : α, μ {x}) = 1 := by
    have hunion : (⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α)) = Set.univ := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α) : Set α)
        (fun x : α ↦ ({x} : Set α)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    rw [← measure_univ (μ := μ), ← hunion, measure_biUnion_finset hdisj
      (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  have hsum_tuples : (∑ g : Fin b → α, ∏ r : Fin b, μ {g r}) = 1 := by
    have hpi := Finset.prod_univ_sum (fun _ : Fin b ↦ (Finset.univ : Finset α))
      (fun _ x ↦ μ {x})
    rw [Fintype.piFinset_univ] at hpi
    rw [← hpi]
    simp [hsum_single]
  have herase : (∑ g ∈ Finset.univ.erase g₀, ∏ r : Fin b, μ {g r}) =
      1 - ∏ r : Fin b, μ {g₀ r} := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin b → α))
      (fun g ↦ ∏ r : Fin b, μ {g r}) (Finset.mem_univ g₀)
    rw [hsum_tuples] at hadd
    have hp_ne_top : (∏ r : Fin b, μ {g₀ r}) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      rw [← hadd]; exact le_self_add
    rw [← hadd, ENNReal.add_sub_cancel_left hp_ne_top]
  calc Measure.infinitePi (fun _ : ℕ ↦ μ)
        {ω : ℕ → α | ∀ s : ℕ, a ≤ s → s < a + m → (fun r : Fin b ↦ ω (b * s + r.1)) ≠ g₀}
      ≤ Measure.infinitePi (fun _ : ℕ ↦ μ) (⋃ H ∈ Good, cyl H) := measure_mono hsub
    _ ≤ ∑ H ∈ Good, Measure.infinitePi (fun _ : ℕ ↦ μ) (cyl H) := measure_biUnion_finset_le _ _
    _ = ∑ H ∈ Good, ∏ s : Fin m, ∏ r : Fin b, μ {H s r} :=
          Finset.sum_congr rfl fun H _ ↦ hcyl_eq H
    _ = ∏ _s : Fin m, ∑ g ∈ Finset.univ.erase g₀, ∏ r : Fin b, μ {g r} :=
          (Finset.prod_univ_sum (fun _ : Fin m ↦ Finset.univ.erase g₀)
            (fun _ g ↦ ∏ r : Fin b, μ {g r})).symm
    _ = (1 - ∏ r : Fin b, μ {g₀ r}) ^ m := by
          rw [herase, Finset.prod_const, Finset.card_fin]

private def divModEquiv (M : ℕ) (hM : 0 < M) : ℕ × Fin M ≃ ℕ where
  toFun p := M * p.1 + p.2.1
  invFun N := (N / M, ⟨N % M, Nat.mod_lt N hM⟩)
  left_inv p := by
    apply Prod.ext
    · dsimp only
      rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr p.2.2), add_zero]
    · exact Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2])
  right_inv N := Nat.div_add_mod N M

private lemma tsum_pow_div_ne_top {q : ℝ≥0∞} (hq : q < 1) {M : ℕ} (hM : 0 < M) :
    (∑' N : ℕ, q ^ (N / M)) ≠ ∞ := by
  rw [← (divModEquiv M hM).tsum_eq (fun N ↦ q ^ (N / M))]
  have hsimp : (fun p : ℕ × Fin M ↦ q ^ ((divModEquiv M hM p) / M)) =
      fun p : ℕ × Fin M ↦ q ^ p.1 := by
    funext p
    change q ^ ((M * p.1 + p.2.1) / M) = q ^ p.1
    rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr p.2.2), add_zero]
  rw [hsimp, tsum_prod']
  have hinner : ∀ a : ℕ, (∑' _ : Fin M, q ^ a) = (M : ℝ≥0∞) * q ^ a := fun a ↦ by
    rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_left]
  exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) (tsum_geometric_lt_top.mpr hq)).ne

/-- **Block-renewal asymptotic lemma (`L1869–1899`, `L2028–2041`)**: if there exists a block
`g₀ : Fin b → α` ($b \ge 1$) with `hit g₀` and `∀ r, 0 < μ {g₀ r}`, then almost surely under
`Measure.infinitePi (fun _ ↦ μ)`, `lastBlockHitCount b hit ω N / N → 1` as `N → ∞` and eventually
`1 ≤ lastBlockHitCount b hit ω N`. -/
theorem ae_tendsto_lastBlockHitCount_div_atTop {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {b : ℕ} (hb : 1 ≤ b) {hit : (Fin b → α) → Prop} [DecidablePred hit]
    {g₀ : Fin b → α} (hhit₀ : hit g₀) (hpos : ∀ r : Fin b, 0 < μ {g₀ r}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      (∀ᶠ N in atTop, 1 ≤ lastBlockHitCount b hit ω N) ∧
      Tendsto (fun N : ℕ ↦ (lastBlockHitCount b hit ω N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let p₀ : ℝ≥0∞ := ∏ r : Fin b, μ {g₀ r}
  have hp₀_pos : 0 < p₀ :=
    pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hpos r).ne')
  have hq_lt : 1 - p₀ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp₀_pos.ne'
  let bad (M N : ℕ) : Set (ℕ → α) :=
    {ω | ∀ s : ℕ, N - N / M ≤ s → s < N → (fun r : Fin b ↦ ω (b * s + r.1)) ≠ g₀}
  have hae_M : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ bad (m + 1) N := fun m ↦ by
    have hle_sum : (∑' N : ℕ, P (bad (m + 1) N)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (tsum_pow_div_ne_top hq_lt (Nat.succ_pos m))
        (tsum_le_tsum fun N ↦ ?_)
      have hadd : N - N / (m + 1) + N / (m + 1) = N := Nat.sub_add_cancel (Nat.div_le_self N _)
      simpa only [bad, hadd] using measure_noBlockHit_le μ hb g₀ (N - N / (m + 1)) (N / (m + 1))
    have hbc := measure_limsup_atTop_eq_zero (μ := P) hle_sum
    rw [ae_iff]
    have hsub_bc :
        {ω : ℕ → α | ¬ ∀ᶠ N in atTop, ω ∉ bad (m + 1) N} ⊆ limsup (bad (m + 1)) atTop := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      intro ω hnot
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hnot
      push Not at hnot
      rw [Set.iInf_eq_iInter, Set.mem_iInter]
      intro k
      obtain ⟨N, hN, hbad⟩ := hnot k
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
      refine ⟨N, ?_⟩
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨hN, hbad⟩
    exact measure_mono_null hsub_bc hbc
  refine (ae_all_iff.mpr hae_M).mono fun ω hω ↦ ?_
  have hev_hit : ∀ m : ℕ, ∀ᶠ N in atTop,
      N - N / (m + 1) < lastBlockHitCount b hit ω N := fun m ↦ by
    refine (hω m).mono fun N hnot ↦ ?_
    simp only [bad, Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨s, hs_lo, hs_hi, hs_eq⟩ := hnot
    have hhit_s : hit (fun r : Fin b ↦ ω (b * s + r.1)) := hs_eq.symm ▸ hhit₀
    have hle := le_lastBlockHitCount_of_hit hs_hi hhit_s
    omega
  refine ⟨?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · refine ((hev_hit 1).and (eventually_ge_atTop 2)).mono fun N ⟨hgt, hN2⟩ ↦ ?_
    omega
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hev_hit m).and (eventually_ge_atTop (m + 1)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hgt, hNm⟩ := hN₀ N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_N : (lastBlockHitCount b hit ω N : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast lastBlockHitCount_le b hit ω N
    have hdiv_le : ((N / (m + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hgt_r : (N : ℝ) - (N : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (lastBlockHitCount b hit ω N : ℝ) := by
      have h1 : ((N - N / (m + 1) : ℕ) : ℝ) < (lastBlockHitCount b hit ω N : ℝ) := by
        exact_mod_cast hgt
      rw [Nat.cast_sub (Nat.div_le_self N (m + 1))] at h1
      linarith
    have hlo : 1 - 1 / ((m + 1 : ℕ) : ℝ) ≤ (lastBlockHitCount b hit ω N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have : (1 - 1 / ((m + 1 : ℕ) : ℝ)) * (N : ℝ) = (N : ℝ) - (N : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        ring
      linarith
    have hhi : (lastBlockHitCount b hit ω N : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hle_N
    push_cast at hlo
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Stage-indexed form $\tau_k / k \to 1$ (`\tau_k := b * lastBlockHitCount b hit ω (k / b)`):
under the hypotheses of `ae_tendsto_lastBlockHitCount_div_atTop`, almost surely eventually
`1 ≤ lastBlockHitCount b hit ω (k / b)` and `(b * lastBlockHitCount b hit ω (k / b)) / k → 1`. -/
theorem ae_tendsto_lastBlockHitCount_mul_div_atTop {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {b : ℕ} (hb : 1 ≤ b) {hit : (Fin b → α) → Prop} [DecidablePred hit]
    {g₀ : Fin b → α} (hhit₀ : hit g₀) (hpos : ∀ r : Fin b, 0 < μ {g₀ r}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      (∀ᶠ k in atTop, 1 ≤ lastBlockHitCount b hit ω (k / b)) ∧
      Tendsto (fun k : ℕ ↦ ((b * lastBlockHitCount b hit ω (k / b) : ℕ) : ℝ) / (k : ℝ))
        atTop (𝓝 1) := by
  have hdiv_atTop : Tendsto (fun k : ℕ ↦ k / b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦
      ⟨b * K, fun k hk ↦ (Nat.le_div_iff_mul_le hb).mpr (by linarith)⟩
  have hfloor_ratio : Tendsto (fun k : ℕ ↦ ((b * (k / b) : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((b : ℝ) / ε)
    refine ⟨max (M + 1) b, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := (by omega : 1 ≤ max (M + 1) b).trans hk
      positivity
    have hdiv_mod := Nat.div_add_mod k b
    have hmod_lt : k % b < b := Nat.mod_lt k hb
    have hle1 : ((b * (k / b) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : b * (k / b) ≤ k)
    have hge1 : (k : ℝ) - (b : ℝ) ≤ ((b * (k / b) : ℕ) : ℝ) := by
      have : k ≤ b * (k / b) + b := by omega
      have hr : (k : ℝ) ≤ ((b * (k / b) : ℕ) : ℝ) + (b : ℝ) := by exact_mod_cast this
      linarith
    have hhi : ((b * (k / b) : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hle1
    have hlo : 1 - (b : ℝ) / (k : ℝ) ≤ ((b * (k / b) : ℕ) : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have : (1 - (b : ℝ) / (k : ℝ)) * (k : ℝ) = (k : ℝ) - (b : ℝ) := by
        field_simp [hk_pos.ne']
      linarith
    have hbk_lt : (b : ℝ) / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have hMk : (M : ℝ) < (k : ℝ) := by
        exact_mod_cast (Nat.lt_succ_self M).trans_le ((le_max_left _ _).trans hk)
      have := (div_lt_iff₀ hε).mp hM
      nlinarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine (ae_tendsto_lastBlockHitCount_div_atTop μ hb hhit₀ hpos).mono fun ω ⟨hev, htend⟩ ↦ ?_
  refine ⟨hdiv_atTop.eventually hev, ?_⟩
  have hcomp := htend.comp hdiv_atTop
  have hprod := hcomp.mul hfloor_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  dsimp only [Function.comp_apply]
  have hkb_pos : (0 : ℝ) < ((k / b : ℕ) : ℝ) := by
    have : 1 ≤ k / b := (Nat.le_div_iff_mul_le hb).mpr (by linarith)
    positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  push_cast
  field_simp [hkb_pos.ne', hk_pos.ne']

/-! ### 3. Theorem 6.10 (`th:randomSq`): connected components of random fractal $d$-cubes -/

/-- **Theorem 6.10, Item 1 (`th:randomSq`, `L1666`)**: if $r < d$, then for every sample
`ω : ℕ → ↥(CodimRSubsets n r)`, the fractal cube limit set $J(\omega)$ is connected, locally
connected, and path-connected. -/
theorem randomFractalCube_isConnected_locallyConnected_of_lt {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ k, 2 ≤ n k) (hrd : r < d) (ω : ℕ → ↥(CodimRSubsets n r)) :
    _root_.IsConnected (randomFractalCubeLimitSet hn ω) ∧
      LocallyConnectedSpace ↥(randomFractalCubeLimitSet hn ω) ∧
      IsPathConnected (randomFractalCubeLimitSet hn ω) :=
  isConnected_locallyConnected_isPathConnected_fractalCubeLimitSet hn fun j ↦ by
    rw [ncard_compl_codimRSubsets (ω j)]; exact hrd

/-- **Theorem 6.10, Item 2 (`th:randomSq`, `L1667–1668`)**: if $r < \prod_{\ell \ne k} n_\ell$,
then for every sample `ω : ℕ → ↥(CodimRSubsets n r)`, $J(\omega)$ contains an axis-parallel line
segment connecting the face $x_k = 0$ to the face $x_k = 1$. -/
theorem randomFractalCube_exists_coreLine_of_lt_prod {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ r', 2 ≤ n r') {k : Fin d} (hrk : r < ∏ ℓ ∈ Finset.univ.erase k, n ℓ)
    (ω : ℕ → ↥(CodimRSubsets n r)) :
    ∃ xStar : UnitCube d,
      {x : UnitCube d | ∀ ℓ : Fin d, ℓ ≠ k → x ℓ = xStar ℓ} ⊆ randomFractalCubeLimitSet hn ω :=
  exists_coreLine_subset_fractalCubeLimitSet hn k fun j ↦ by
    rw [ncard_compl_codimRSubsets (ω j)]; exact hrk

private lemma exists_codimRSubset_hasAxisCut {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ r', 2 ≤ n r') (hr : r ≤ (∏ k : Fin d, n k) - 1) {k : Fin d}
    (hge : (∏ ℓ ∈ Finset.univ.erase k, n ℓ) ≤ r) :
    ∃ s : ↥(CodimRSubsets n r), HasAxisCut k s.1.1 := by
  classical
  let zerok : Fin (n k) := ⟨0, by have := hn k; omega⟩
  let D₀ : Finset (CubeIndex n) := Finset.univ.filter fun i ↦ i k = zerok
  have hD₀_card : D₀.card = ∏ ℓ ∈ Finset.univ.erase k, n ℓ := by
    let Rest := {ℓ : Fin d // ℓ ≠ k}
    let HatIdx := ∀ q : Rest, Fin (n q.1)
    have hhat : Fintype.card HatIdx = ∏ ℓ ∈ Finset.univ.erase k, n ℓ := by
      rw [Fintype.card_pi]; simp only [Fintype.card_fin]
      exact Finset.prod_bij (fun (q : Rest) _ ↦ q.1)
        (fun q _ ↦ Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ q.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ℓ hℓ ↦ ⟨⟨ℓ, (Finset.mem_erase.mp hℓ).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hhat, ← Finset.card_univ (α := HatIdx)]
    refine Finset.card_bij
      (fun (i : CubeIndex n) _ (q : Rest) ↦ i q.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ funext fun ℓ ↦ ?_)
      (fun g _ ↦ ⟨fun ℓ ↦ if h : ℓ = k then h ▸ zerok else g ⟨ℓ, h⟩, ?_, ?_⟩)
    · by_cases hℓk : ℓ = k
      · subst ℓ
        exact (Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm
      · exact congrFun h ⟨ℓ, hℓk⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · funext q; dsimp only; rw [dite_eq_right_of_eq_false (eq_false q.2)]
  have hprod_pos : 1 ≤ ∏ ℓ : Fin d, n ℓ :=
    Finset.one_le_prod fun ℓ _ ↦ by have := hn ℓ; omega
  obtain ⟨s, hs_avoid, -⟩ := exists_codimRSubset_keep_avoid hn hr D₀ ∅
    (Finset.disjoint_empty_right _) (by rw [hD₀_card]; exact hge)
    (by rw [Finset.card_empty, add_zero]; omega)
  refine ⟨s, ⟨zerok, ?_⟩⟩
  rintro ⟨i, hiS, hik⟩
  exact hs_avoid i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) hiS

/-- **Theorem 6.10, Item 3 (`th:randomSq`, `L1669`)**: if $r \ge \prod_{\ell \ne k} n_\ell$, then
almost surely under `codimRProductMeasure hn hr`, every connected component $C \in \mathrm{Con}(J)$
satisfies $\mathrm{diam}(\pi_k(C)) = 0$. -/
theorem ae_diam_coordProj_eq_zero_of_ge_prod {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ r', 2 ≤ n r') (hr : r ≤ (∏ k : Fin d, n k) - 1) {k : Fin d}
    (hge : (∏ ℓ ∈ Finset.univ.erase k, n ℓ) ≤ r) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
        Metric.diam
          (cubeCoordProj k '' (randomFractalCubeNIFS hn ω).componentCarrier C) = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_codimRSubset_hasAxisCut hn hr hge
  refine (ae_infinite_of_singleton_pos (codimRUniformMeasure hn hr)
    (E := {s : ↥(CodimRSubsets n r) | HasAxisCut k s.1.1}) hs₀
    (codimRUniformMeasure_singleton_pos hn hr s₀)).mono fun ω hinf C ↦ ?_
  exact diam_coordProj_componentCarrier_eq_zero_of_infinite_axisCut hn hinf C

/-- **Theorem 6.10, Item 4 (`th:randomSq`, `L1670–1671`)**: if $r \ge \prod_{\ell \ne k} n_\ell$
for every $k : \mathrm{Fin}\,d$, then almost surely under `codimRProductMeasure hn hr`, the limit
set $J(\omega)$ is totally disconnected. -/
theorem ae_isTotallyDisconnected_randomFractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ r', 2 ≤ n r') (hr : r ≤ (∏ k : Fin d, n k) - 1)
    (hge : ∀ k : Fin d, (∏ ℓ ∈ Finset.univ.erase k, n ℓ) ≤ r) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      IsTotallyDisconnected (randomFractalCubeLimitSet hn ω) := by
  have hae_each : ∀ k : Fin d, ∀ᵐ ω ∂codimRProductMeasure hn hr,
      {j : ℕ | HasAxisCut k ((ω j).1).1}.Infinite := fun k ↦ by
    obtain ⟨s₀, hs₀⟩ := exists_codimRSubset_hasAxisCut hn hr (hge k)
    exact ae_infinite_of_singleton_pos (codimRUniformMeasure hn hr)
      (E := {s : ↥(CodimRSubsets n r) | HasAxisCut k s.1.1}) hs₀
      (codimRUniformMeasure_singleton_pos hn hr s₀)
  exact (ae_all_iff.mpr hae_each).mono fun ω hinf ↦
    isTotallyDisconnected_fractalCubeLimitSet_of_infinite_axisCut hn hinf

/-- **Theorem 6.10 (`th:randomSq`, `L1661–1672`, combined 4-part statement)**: full
Mandelbrot-analog phase theorem for randomly generated non-autonomous fractal $d$-cubes. -/
theorem randomFractalCube_phase_transition {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hn : ∀ r', 2 ≤ n r') (hr : r ≤ (∏ k : Fin d, n k) - 1) :
    (r < d → ∀ ω : ℕ → ↥(CodimRSubsets n r),
      _root_.IsConnected (randomFractalCubeLimitSet hn ω) ∧
        LocallyConnectedSpace ↥(randomFractalCubeLimitSet hn ω)) ∧
    (∀ k : Fin d, r < ∏ ℓ ∈ Finset.univ.erase k, n ℓ →
      ∀ ω : ℕ → ↥(CodimRSubsets n r),
        ∃ xStar : UnitCube d,
          {x : UnitCube d | ∀ ℓ : Fin d, ℓ ≠ k → x ℓ = xStar ℓ} ⊆
            randomFractalCubeLimitSet hn ω) ∧
    (∀ k : Fin d, (∏ ℓ ∈ Finset.univ.erase k, n ℓ) ≤ r →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        ∀ C : ConnectedComponents ↥(randomFractalCubeLimitSet hn ω),
          Metric.diam
            (cubeCoordProj k '' (randomFractalCubeNIFS hn ω).componentCarrier C) = 0) ∧
    ((∀ k : Fin d, (∏ ℓ ∈ Finset.univ.erase k, n ℓ) ≤ r) →
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        IsTotallyDisconnected (randomFractalCubeLimitSet hn ω)) :=
  ⟨fun hrd ω ↦
    let h := randomFractalCube_isConnected_locallyConnected_of_lt hn hrd ω
    ⟨h.1, h.2.1⟩,
   fun _ hrk ω ↦ randomFractalCube_exists_coreLine_of_lt_prod hn hrk ω,
   fun _ hge ↦ ae_diam_coordProj_eq_zero_of_ge_prod hn hr hge,
   fun hge ↦ ae_isTotallyDisconnected_randomFractalCubeLimitSet hn hr hge⟩

/-! ### 4. Lemma 6.12 (`lem:nocorner`): almost-sure no-corner condition for $d = 2, r \ge 1$ -/

private def cornerUnitPt (b : Fin 2 → Bool) : UnitCube 2 :=
  fun s ↦ if b s then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

private def cornerGridIdx {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s) (b : Fin 2 → Bool) : CubeIndex n :=
  fun s ↦ if b s then ⟨n s - 1, by have := hn s; omega⟩ else ⟨0, by have := hn s; omega⟩

private lemma forall_shift_mem_corner_of_mem_shiftedLimitSet {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) (j : ℕ) (b : Fin 2 → Bool)
    (hmem : cornerUnitPt b ∈ (fractalCubeNIFS hn ω).shiftedLimitSet j) :
    ∀ m : ℕ, cornerGridIdx hn b ∈ (ω (j + m)).1 := by
  rw [shiftedLimitSet_fractalCubeNIFS_eq, fractalCubeLimitSet_def,
    NonautonomousIFS.mem_limitSet_iff] at hmem
  rcases hmem with ⟨τ, hτ⟩
  intro m
  let Ψ := fractalCubeNIFS hn (fun q ↦ ω (j + q))
  have hcod := Ψ.codingMap_eq_stageMap_shift τ (m + 1)
  rw [hτ] at hcod
  let y := (Ψ.shift (m + 1)).codingMap (tailCode τ (m + 1))
  have h_eq : cornerGridIdx hn b = (τ m).1 := by
    funext s
    have hcoord := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ))
      (stageMap_fractalCubeNIFS_coord hn (fun q ↦ ω (j + q)) (prefixWord τ (m + 1)) y s)
    rw [liftSubStageWord_prefixWord, projCubeStageWord_prefixWord,
      coe_stageMap_unitIntervalGrid_apply (hn s), ← hcod] at hcoord
    have hpow_pos : (0 : ℝ) < (n s : ℝ) ^ (m + 1) := by have := hn s; positivity
    have hmul : (cornerUnitPt b s : ℝ) * (n s : ℝ) ^ (m + 1) =
        (y s : ℝ) + (wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) : ℝ) := by
      rw [hcoord, div_mul_cancel₀ _ hpow_pos.ne']
    have hidx_succ : wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) =
        n s * wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) m) + ((τ m).1 s : ℕ) := by
      rw [wordCoordIndex_succ, phiVertex_prefixWord, lastCoord_prefixWord]
    have hprev_lt : wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) m) < n s ^ m :=
      wordCoordIndex_lt (by have := hn s; omega) _
    have hdigit_lt : ((τ m).1 s : ℕ) < n s := ((τ m).1 s).2
    have hy0 : 0 ≤ (y s : ℝ) := (y s).2.1
    have hy1 : (y s : ℝ) ≤ 1 := (y s).2.2
    dsimp only [cornerUnitPt, cornerGridIdx] at hmul ⊢
    cases hb_s : b s
    · simp only [hb_s, Bool.false_eq_true, ↓reduceIte, zero_mul] at hmul ⊢
      have hidx0_r : (wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) : ℝ) ≤ 0 := by
        linarith
      have hidx0 : wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) = 0 := by
        have : wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) ≤ 0 := by
          exact_mod_cast hidx0_r
        omega
      rw [hidx_succ] at hidx0
      exact Fin.ext (by dsimp only; omega)
    · simp only [hb_s, ↓reduceIte, one_mul] at hmul ⊢
      have hidx_ge_r : (n s : ℝ) ^ (m + 1) - 1 ≤
          (wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) : ℝ) := by linarith
      have hpow_ge1 : 1 ≤ n s ^ (m + 1) := Nat.one_le_pow _ _ (by have := hn s; omega)
      have hidx_ge : n s ^ (m + 1) - 1 ≤
          wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) (m + 1)) := by
        have hcast : ((n s ^ (m + 1) - 1 : ℕ) : ℝ) = (n s : ℝ) ^ (m + 1) - 1 := by
          rw [Nat.cast_sub hpow_ge1]; simp
        rw [← hcast] at hidx_ge_r
        exact_mod_cast hidx_ge_r
      have hpow_split : n s ^ (m + 1) - 1 = n s * (n s ^ m - 1) + (n s - 1) := by
        have hp_m : 1 ≤ n s ^ m := Nat.one_le_pow _ _ (by have := hn s; omega)
        have hns : 2 ≤ n s := hn s
        rw [pow_succ']
        have : n s * (n s ^ m - 1) + (n s - 1) + 1 = n s * n s ^ m := by
          have h1 : (n s - 1) + 1 = n s := by omega
          have h2 : (n s ^ m - 1) + 1 = n s ^ m := by omega
          nlinarith
        omega
      rw [hidx_succ, hpow_split] at hidx_ge
      have hprev_le : wordCoordIndex (n s) (prefixWord (fun q ↦ (τ q).1 s) m) ≤ n s ^ m - 1 := by
        omega
      have hmul_le := Nat.mul_le_mul_left (n s) hprev_le
      exact Fin.ext (by dsimp only; omega)
  rw [h_eq]
  exact (τ m).2

/-- **Lemma 6.12 (`lem:nocorner`, `L1778–1791`)**: for $d = 2$ and $1 \le r \le n_0 n_1 - 1$,
almost surely under `codimRProductMeasure hn hr`, the non-autonomous fractal rectangle satisfies
`SatisfiesNoCorner`. -/
theorem ae_satisfiesNoCorner {n : Fin 2 → ℕ} {r : ℕ} (hn : ∀ s, 2 ≤ n s)
    (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr, SatisfiesNoCorner hn (fun j ↦ (ω j).1) := by
  have hae_pair : ∀ (j : ℕ) (b : Fin 2 → Bool),
      ∀ᵐ ω ∂codimRProductMeasure hn hr,
        cornerUnitPt b ∉ (randomFractalCubeNIFS hn ω).shiftedLimitSet j := by
    intro j b
    have hprod_pos : 1 ≤ ∏ k : Fin 2, n k :=
      Finset.one_le_prod fun k _ ↦ by have := hn k; omega
    obtain ⟨s₀, hs₀, -⟩ := exists_codimRSubset_keep_avoid hn hr {cornerGridIdx hn b} ∅
      (Finset.disjoint_empty_right _) (by simp [hr1]) (by rw [Finset.card_empty, add_zero]; omega)
    have hs₀_not : cornerGridIdx hn b ∉ s₀.1.1 := hs₀ _ (Finset.mem_singleton_self _)
    have hnull := measure_forall_shift_notMem_eq_zero (codimRUniformMeasure hn hr)
      (E := {s : ↥(CodimRSubsets n r) | cornerGridIdx hn b ∉ s.1.1}) hs₀_not
      (codimRUniformMeasure_singleton_pos hn hr s₀) j
    rw [ae_iff]
    refine measure_mono_null (fun ω hmem ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_not] at hmem ⊢
    exact forall_shift_mem_corner_of_mem_shiftedLimitSet hn (fun q ↦ (ω q).1) j b hmem
  have hae_all : ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ (j : ℕ) (b : Fin 2 → Bool),
        cornerUnitPt b ∉ (randomFractalCubeNIFS hn ω).shiftedLimitSet j :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun b ↦ hae_pair j b
  refine hae_all.mono fun ω hno j x hx hcorner ↦ ?_
  rcases hcorner with ⟨hc0, hc1⟩
  let b : Fin 2 → Bool := fun s ↦ decide ((x s : ℝ) = 1)
  have hxb : x = cornerUnitPt b := funext fun s ↦ Subtype.ext <| by
    dsimp only [cornerUnitPt, b]
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · rcases hc0 with h | h <;> simp [h]
    · rcases hc1 with h | h <;> simp [h]
  exact hno j b (hxb ▸ hx)

/-! ### 5. Theorem 6.13 (`th:H0Growth`): almost-sure exponential rank growth of $H_0$ -/

private lemma finrank_nerveComplex_zero_mono
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {I : ℕ → Type*} (Φ : NonautonomousIFS X I) [∀ s, Nonempty (I s)] [∀ s, Finite (I s)]
    {a b : ℕ} (hab : a ≤ b) :
    Module.finrank ℤ
        ((Φ.nerveComplex 0 a).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) ≤
      Module.finrank ℤ
        ((Φ.nerveComplex 0 b).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) := by
  classical
  have hcard : ∀ m : ℕ,
      Module.finrank ℤ
        ((Φ.nerveComplex 0 m).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) =
      Nat.card (Φ.NerveComponents 0 m) := fun m ↦ by
    let K := (Φ.nerveComplex 0 m).toPreAbstractSimplicialComplex
    have _ : Finite (StageWord I 0 m) :=
      inferInstanceAs (Finite (∀ r : Fin (m - 0), I (0 + r.1)))
    have _ : Finite K.vertices := Set.toFinite _
    let _ : Fintype K.SimplicialComponents := Fintype.ofFinite _
    rw [(K.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  rw [hcard a, hcard b]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd; clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    have _ : Finite (StageWord I 0 (a + d + 1)) :=
      inferInstanceAs (Finite (∀ r : Fin (a + d + 1 - 0), I (0 + r.1)))
    have _ : Finite (Φ.nerveComplex 0 (a + d + 1)).toPreAbstractSimplicialComplex.vertices :=
      Set.toFinite _
    exact Nat.card_le_card_of_surjective _ (Φ.nerveComponentsProj_surjective (Nat.zero_le (a + d)))

private lemma finrank_nerveComplex_zero_le_card_stageWord
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {I : ℕ → Type*} (Φ : NonautonomousIFS X I) [∀ s, Nonempty (I s)] [∀ s, Finite (I s)]
    (k : ℕ) :
    Module.finrank ℤ
        ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) ≤
      Nat.card (StageWord I 0 k) := by
  let K := (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex
  have _ : Finite (StageWord I 0 k) :=
    inferInstanceAs (Finite (∀ r : Fin (k - 0), I (0 + r.1)))
  have _ : Finite K.vertices := Set.toFinite _
  let _ : Fintype K.SimplicialComponents := Fintype.ofFinite _
  rw [(K.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card]
  have hsurj : Function.Surjective (fun w : StageWord I 0 k ↦ Φ.nerveComponentOf 0 k w) := by
    intro c
    rcases Quot.exists_rep c with ⟨v, rfl⟩
    refine ⟨v.1, ?_⟩
    dsimp only
    rw [Φ.nerveComponentOf_def]
    exact congrArg (Quot.mk _) (Φ.nerveVertex_def 0 k v.1)
  exact Nat.card_le_card_of_surjective _ hsurj

private lemma natCard_randomStageWord_planar {n : Fin 2 → ℕ} {r : ℕ}
    (ω : ℕ → ↥(CodimRSubsets n r)) (m : ℕ) :
    Nat.card (StageWord (fun s ↦ ↥((ω s).1).1) 0 m) = (n 0 * n 1 - r) ^ m := by
  let _ : ∀ s, Fintype ↥((ω s).1).1 := fun _ ↦ Fintype.ofFinite _
  change Nat.card (∀ idx : Fin (m - 0), ↥((ω (0 + idx.1)).1).1) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  have hterm : ∀ idx : Fin (m - 0),
      Fintype.card ↥((ω (0 + idx.1)).1).1 = n 0 * n 1 - r := fun idx ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_elem_codimRSubsets (ω (0 + idx.1)), Fin.prod_univ_two]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_fin, Nat.sub_zero]

/-- **Theorem 6.13 (`th:H0Growth`, `L1795–1947`)**: for $d = 2$ and $2 \le r < \min\{n_0, n_1\}$,
almost surely under `codimRProductMeasure hn hr`,
$$\lim_{k \to \infty} \frac{1}{k} \log \mathrm{rank}\, H_0(\mathcal{N}_{0, k}; \mathbb{Z}) =
  \log(n_0 n_1 - r).$$ -/
theorem ae_tendsto_log_finrank_orientedHomology_zero_div {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr2 : 2 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Tendsto
        (fun k : ℕ ↦
          Real.log
            (Module.finrank ℤ
              (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                |>.OrientedHomology ℤ 0) : ℝ) / (k : ℝ))
        atTop (𝓝 (Real.log ((n 0 * n 1 - r : ℕ) : ℝ))) := by
  classical
  have hn3 : ∀ s : Fin 2, 3 ≤ n s := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · have := lt_of_lt_of_le hr_lt (min_le_left _ _); omega
    · have := lt_of_lt_of_le hr_lt (min_le_right _ _); omega
  have hprod_eq : (∏ k : Fin 2, n k) = n 0 * n 1 := Fin.prod_univ_two n
  have hbase_ge2 : 2 ≤ n 0 * n 1 - r := by
    have h0 := hn3 0; have h1 := hn3 1
    have hr_lt0 : r + 1 ≤ n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hmul : r + 2 ≤ n 0 * n 1 := by nlinarith
    omega
  -- Construct witness `g₀ = ![s_even, s_odd]` for `IsIsolatingPairEvent`:
  let c00 : CubeIndex n := mkPlanarIdx ⟨0, by have := hn3 0; omega⟩ ⟨0, by have := hn3 1; omega⟩
  let c10 : CubeIndex n := mkPlanarIdx ⟨1, by have := hn3 0; omega⟩ ⟨0, by have := hn3 1; omega⟩
  let c01 : CubeIndex n := mkPlanarIdx ⟨0, by have := hn3 0; omega⟩ ⟨1, by have := hn3 1; omega⟩
  have hdisj_even : Disjoint ({c10, c01} : Finset (CubeIndex n)) {c00} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := Fin.ext_iff.mp (congrFun h 0)
      dsimp only [c00, c10] at h0; simp only [mkPlanarIdx_zero] at h0; omega
    · have h1 := Fin.ext_iff.mp (congrFun h 1)
      dsimp only [c00, c01] at h1; simp only [mkPlanarIdx_one] at h1; omega
  have h10_ne_01 : c10 ≠ c01 := fun h ↦ by
    have h0 := Fin.ext_iff.mp (congrFun h 0)
    dsimp only [c10, c01] at h0; simp only [mkPlanarIdx_zero] at h0; omega
  obtain ⟨s_even, hs_even_out, hs_even_in⟩ := exists_codimRSubset_keep_avoid hn hr
    {c10, c01} {c00} hdisj_even
    (by rw [Finset.card_pair h10_ne_01]; exact hr2)
    (by rw [Finset.card_singleton, hprod_eq]; omega)
  let b11 : CubeIndex n :=
    mkPlanarIdx ⟨n 0 - 1, by have := hn3 0; omega⟩ ⟨n 1 - 1, by have := hn3 1; omega⟩
  let bL : CubeIndex n :=
    mkPlanarIdx ⟨n 0 - 2, by have := hn3 0; omega⟩ ⟨n 1 - 1, by have := hn3 1; omega⟩
  let bD : CubeIndex n :=
    mkPlanarIdx ⟨n 0 - 1, by have := hn3 0; omega⟩ ⟨n 1 - 2, by have := hn3 1; omega⟩
  have hbL_ne_b11 : bL ≠ b11 := fun h ↦ by
    have h0 := Fin.ext_iff.mp (congrFun h 0)
    dsimp only [bL, b11] at h0
    simp only [mkPlanarIdx_zero] at h0
    have := hn3 0; omega
  have hbD_ne_b11 : bD ≠ b11 := fun h ↦ by
    have h1 := Fin.ext_iff.mp (congrFun h 1)
    dsimp only [bD, b11] at h1
    simp only [mkPlanarIdx_one] at h1
    have := hn3 1; omega
  have hbL_ne_bD : bL ≠ bD := fun h ↦ by
    have h0 := Fin.ext_iff.mp (congrFun h 0)
    dsimp only [bL, bD] at h0
    simp only [mkPlanarIdx_zero] at h0
    have := hn3 0; omega
  have hdisj_odd : Disjoint ({bL, bD} : Finset (CubeIndex n)) {b11} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbL_ne_b11.symm, hbD_ne_b11.symm⟩
  obtain ⟨s_odd, hs_odd_out, hs_odd_in⟩ := exists_codimRSubset_keep_avoid hn hr
    {bL, bD} {b11} hdisj_odd
    (by rw [Finset.card_pair hbL_ne_bD]; exact hr2)
    (by rw [Finset.card_singleton, hprod_eq]; omega)
  let hit : (Fin 2 → ↥(CodimRSubsets n r)) → Prop :=
    fun g ↦ IsIsolatingPairEvent hn (g 0).1.1 (g 1).1.1
  let g₀ : Fin 2 → ↥(CodimRSubsets n r) := ![s_even, s_odd]
  have hhit₀ : hit g₀ :=
    ⟨hs_even_in c00 (Finset.mem_singleton_self _),
     hs_even_out c10 (Finset.mem_insert_self _ _),
     hs_even_out c01 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
     hs_odd_in b11 (Finset.mem_singleton_self _),
     hs_odd_out bL (Finset.mem_insert_self _ _),
     hs_odd_out bD (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hae_nc := ae_satisfiesNoCorner hn (by omega) hr
  have hae_ren := ae_tendsto_lastBlockHitCount_mul_div_atTop (codimRUniformMeasure hn hr)
    (by norm_num : 1 ≤ 2) (hit := hit) hhit₀
    (fun idx ↦ codimRUniformMeasure_singleton_pos hn hr (g₀ idx))
  refine (hae_nc.and hae_ren).mono fun ω ⟨hnc, hev_pos, htend_tau⟩ ↦ ?_
  let B : ℝ := ((n 0 * n 1 - r : ℕ) : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; exact_mod_cast (by omega : 0 < n 0 * n 1 - r)
  have hlogB_nn : 0 ≤ Real.log B :=
    Real.log_nonneg (by dsimp only [B]; exact_mod_cast (by omega : 1 ≤ n 0 * n 1 - r))
  let tau (k : ℕ) : ℕ := 2 * lastBlockHitCount 2 hit ω (k / 2)
  have hlo_lim : Tendsto
      (fun k : ℕ ↦ (((tau k - 2 : ℕ) : ℝ) / (k : ℝ)) * Real.log B)
      atTop (𝓝 (Real.log B)) := by
    have hdiff : Tendsto (fun k : ℕ ↦ ((tau k - 2 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      have h2k : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := htend_tau.sub h2k
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hev_pos, eventually_ge_atTop 1] with k hk_pos hk1
      have htau_ge : 2 ≤ tau k := by dsimp only [tau]; omega
      rw [Nat.cast_sub htau_ge, sub_div]
      rfl
    simpa only [one_mul] using hdiff.mul_const (Real.log B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_pos, eventually_ge_atTop 1] with k hk_pos hk1
    let m := lastBlockHitCount 2 hit ω (k / 2) - 1
    have htau_eq : tau k = 2 * m + 2 := by dsimp only [tau, m]; omega
    have htau_le_k : tau k ≤ k := by
      have hle := lastBlockHitCount_le 2 hit ω (k / 2)
      dsimp only [tau]; omega
    have hhit_m : IsIsolatingPairEvent hn ((ω (2 * m)).1).1 ((ω (2 * m + 1)).1).1 := by
      have hh := hit_of_pos_lastBlockHitCount hk_pos
      exact hh
    have hge_m := finrank_orientedHomology_zero_ge_of_isolatingPair hn3 hnc m hhit_m
    rw [natCard_randomStageWord_planar ω (2 * m)] at hge_m
    have hmono := finrank_nerveComplex_zero_mono (randomFractalCubeNIFS hn ω)
      (a := 2 * m + 2) (b := k) (by omega)
    have hge_tot : (n 0 * n 1 - r) ^ (tau k - 2) ≤
        Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 0) := by
      have hsub2 : tau k - 2 = 2 * m := by omega
      rw [hsub2]
      exact hge_m.trans hmono
    have hpow_pos : (0 : ℝ) < (B ^ (tau k - 2)) := pow_pos hB_pos _
    have hge_r : B ^ (tau k - 2) ≤
        (Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 0) : ℝ) := by
      dsimp only [B]; exact_mod_cast hge_tot
    have hlog_le := Real.log_le_log hpow_pos hge_r
    rw [Real.log_pow] at hlog_le
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by positivity
    calc (((tau k - 2 : ℕ) : ℝ) / (k : ℝ)) * Real.log B
        = (((tau k - 2 : ℕ) : ℝ) * Real.log B) / (k : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlog_le hk_pos_r.le
  · filter_upwards [eventually_ge_atTop 1] with k hk1
    let Φ := randomFractalCubeNIFS hn ω
    have _ : ∀ s, Nonempty ↥((ω s).1).1 := fun s ↦ ((ω s).1).2.to_subtype
    have _ : ∀ s, Finite ↥((ω s).1).1 := fun _ ↦ Set.toFinite _
    have hle_tot := (finrank_nerveComplex_zero_le_card_stageWord Φ k).trans_eq
      (natCard_randomStageWord_planar ω k)
    let rk := Module.finrank ℤ
      ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0)
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hrk0 : rk = 0
    · change Real.log (rk : ℝ) / (k : ℝ) ≤ Real.log B
      rw [hrk0, Nat.cast_zero, Real.log_zero, zero_div]
      exact hlogB_nn
    · have hrk_pos : (0 : ℝ) < (rk : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrk0)
      have hle_r : (rk : ℝ) ≤ B ^ k := by dsimp only [B]; exact_mod_cast hle_tot
      have hlog_le := Real.log_le_log hrk_pos hle_r
      rw [Real.log_pow] at hlog_le
      calc Real.log (rk : ℝ) / (k : ℝ)
          ≤ ((k : ℝ) * Real.log B) / (k : ℝ) := div_le_div_of_nonneg_right hlog_le hk_pos_r.le
        _ = Real.log B := mul_div_cancel_left₀ _ hk_pos_r.ne'

end Papers.arxiv_2510_23255
