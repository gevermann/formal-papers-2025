module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2503_22308.StabilityTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Entry Decomposition Impossibility and Zero-to-Positive Errata Counterexamples

Supplies formal disproofs (under standard Lean axioms) for two gaps in the unguarded stability
proof of `arXiv:2503.22308v1` (see `README.md#formalization-notes`):
1. `Step 1` (`main.tex:833–839`): any two row-stochastic matrices differing in at most one entry
   are equal, so a nontrivial perturbation between row-stochastic matrices cannot be decomposed
   into single-entry row-stochastic steps.
2. Zero-to-positive entry creation (`Lemma 1`, `Theorem 1`, `Theorem 4`, `main.tex:226, 752, 770`):
   arbitrarily small row-stochastic or single-entry perturbations creating a new positive
   off-diagonal transition change the number of essential persistence points and yield `d_B = ⊤`.

## Main declarations
- `Papers.arxiv_2503_22308.markovMultivectorField_block_eq_of_closed`,
  `Papers.arxiv_2503_22308.eq_of_morse_dag`,
  `Papers.arxiv_2503_22308.filter_death_top_morsePersistenceDiagram`,
  `Papers.arxiv_2503_22308.le_bottleneckDist_of_essential_point_all_ge`: combinatorial block/DAG
  characterizations and essential persistence point lower bounds.
- `Papers.arxiv_2503_22308.rowStochastic_eq_of_differ_at_most_one`,
  `Papers.arxiv_2503_22308.not_exists_stochastic_single_entry_step`: refutation of `Step 1`.
- `Papers.arxiv_2503_22308.zeroPerturbBase`, `Papers.arxiv_2503_22308.zeroPerturbStoch`,
  `Papers.arxiv_2503_22308.zeroPerturbSingleBase`, `Papers.arxiv_2503_22308.zeroPerturbSingle`,
  `Papers.arxiv_2503_22308.exists_rowStochastic_bottleneckDist_eq_top`,
  `Papers.arxiv_2503_22308.exists_single_entry_bottleneckDist_eq_top`: zero-to-positive
  counterexamples giving `d_B = ⊤`.

## Source correspondence
- Section 1.2 (`main.tex:226–240`): `Theorem 1`.
- Section 4.2.3 (`main.tex:752–853`): `Theorem 4`, `Lemma 1`, and `Step 1`.

## Formalization Notes
Supplies formal disproofs for `README.md#formalization-notes`; see also
`Papers/arxiv_2503_22308/ThresholdCounterexamples.lean` for support-preserving counterexamples.
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Combinatorial block/DAG characterizations and essential persistence lower bounds -/

section PersistenceDiagramLowerBounds

/-- Characterization of a multivector block `block x₀` by containment and closure under
`DirectMerge P γ`. -/
theorem markovMultivectorField_block_eq_of_closed {S : Type*} (P : Matrix S S ℝ) (γ : ℝ)
    {M : Set (MarkovCell P)} {x₀ : MarkovCell P} (hx₀ : x₀ ∈ M)
    (hsub : M ⊆ (markovMultivectorField P γ).block x₀)
    (hclosed : ∀ x ∈ M, ∀ y : MarkovCell P, DirectMerge P γ x y → y ∈ M) :
    (markovMultivectorField P γ).block x₀ = M := by
  refine Subset.antisymm (fun y hy ↦ ?_) hsub
  rw [markovMultivectorField_block, mem_ofPred_eq, mergeEquiv_iff] at hy
  have hle : EqvGen.setoid (DirectMerge P γ) ≤ Setoid.ker (· ∈ M) :=
    Setoid.eqvGen_le fun a b hd ↦ propext ⟨fun ha ↦ hclosed a ha b hd,
      fun hb ↦ hclosed b hb a hd.symm⟩
  exact (hle hy).mp hx₀

/-- Exact computation of `strata` and `morseSets` when a finite list of multivector blocks is
strictly rank-ordered along every non-trivial M-graph transition. -/
theorem eq_of_morse_dag {S : Type*} (P : Matrix S S ℝ) (γ : ℝ)
    (ms : List (Set (MarkovCell P)))
    (hcov : ∀ x : MarkovCell P, ∃ M ∈ ms, x ∈ M)
    (hstrata : ∀ M ∈ ms, ∃ x₀ ∈ M, (markovMultivectorField P γ).block x₀ = M)
    (rk : Set (MarkovCell P) → ℕ)
    (hrk : ∀ M₁ ∈ ms, ∀ M₂ ∈ ms, M₁ ≠ M₂ → (M₂ ∩ mouth M₁).Nonempty → rk M₂ < rk M₁) :
    (markovMultivectorField P γ).strata = {M | M ∈ ms} ∧
      morseSets P γ = {M | M ∈ ms} := by
  let V := markovMultivectorField P γ
  have hmem_ms : ∀ W : V.Multivector, W.1 ∈ ms := by
    intro W
    obtain ⟨x, hxW⟩ := V.nonempty_of_mem W.1 W.2
    obtain ⟨M, hM, hxM⟩ := hcov x
    obtain ⟨x₀, _, hblk⟩ := hstrata M hM
    have hxblk : x ∈ V.block x₀ := hblk ▸ hxM
    have heq : W.1 = M :=
      (V.eq_block_of_mem W.2 hxW).trans ((V.block_eq_of_mem hxblk).trans hblk)
    exact heq ▸ hM
  have hstr : V.strata = {M | M ∈ ms} := by
    ext M
    refine ⟨fun hM ↦ hmem_ms ⟨M, hM⟩, fun hM ↦ ?_⟩
    obtain ⟨x₀, _, hblk⟩ := hstrata M hM
    exact hblk ▸ V.block_mem_strata x₀
  have hstep : ∀ {W₁ W₂ : V.Multivector},
      Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver W₁ W₂) →
        rk W₂.1 ≤ rk W₁.1 ∧ (rk W₂.1 = rk W₁.1 → W₁ = W₂) := by
    intro W₁ W₂ he
    rcases V.nonempty_mGraphQuiver_hom_iff.mp he with rfl | ⟨z, hz₂, hzmo⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have hne : W₁.1 ≠ W₂.1 := fun heq ↦ (mem_mouth_iff.mp hzmo).2 (heq ▸ hz₂)
      have hlt : rk W₂.1 < rk W₁.1 :=
        hrk W₁.1 (hmem_ms W₁) W₂.1 (hmem_ms W₂) hne ⟨z, hz₂, hzmo⟩
      exact ⟨hlt.le, fun heq ↦ (ne_of_lt hlt heq).elim⟩
  have hpath : ∀ {W₁ W₂ : V.Multivector},
      @Quiver.Path V.Multivector V.mGraphQuiver W₁ W₂ →
        rk W₂.1 ≤ rk W₁.1 ∧ (rk W₂.1 = rk W₁.1 → W₁ = W₂) := fun p ↦ by
    induction p with
    | nil => exact ⟨le_rfl, fun _ ↦ rfl⟩
    | cons _ e ih =>
      obtain ⟨hle, heq⟩ := hstep ⟨e⟩
      exact ⟨hle.trans ih.1, fun h ↦ (ih.2 (by omega)).trans (heq (by omega))⟩
  have hscc_val : ∀ W₀ : V.Multivector,
      V.sccUnion (@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W₀) =
        W₀.1 := fun W₀ ↦ Set.ext fun y ↦ V.mem_sccUnion_iff.trans
    ⟨fun ⟨W, hW, hy⟩ ↦ by
      obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ :=
        (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector V.mGraphQuiver W W₀).mp hW
      exact (hpath p₁).2 (le_antisymm (hpath p₁).1 (hpath p₂).1) ▸ hy,
     fun hy ↦ ⟨W₀, rfl, hy⟩⟩
  have hmorse : morseSets P γ = {M | M ∈ ms} := by
    ext M
    simp only [morseSets_def, mem_range, mem_ofPred_eq]
    refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hM ↦ ?_⟩
    · subst hC
      induction C using Quotient.inductionOn with
      | h W₀ => exact (hscc_val W₀).symm ▸ hmem_ms W₀
    · obtain ⟨x₀, _, hblk⟩ := hstrata M hM
      let W₀ : V.Multivector := ⟨M, hblk ▸ V.block_mem_strata x₀⟩
      exact ⟨@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W₀,
        hscc_val W₀⟩
  exact ⟨hstr, hmorse⟩

/-- Birth-time map after running the elder-rule updates along a threshold list `γs`. -/
noncomputable def morseBirthAfter {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev : ℝ) :
    List ℝ → Set (MarkovCell P) → ℝ
  | [], M => birth M
  | γ :: γs, M => morseBirthAfter P (morseNextBirth P birth γ_prev γ) γ γs M

@[simp] theorem morseBirthAfter_nil {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev : ℝ) :
    morseBirthAfter P birth γ_prev [] = birth := by rfl

@[simp] theorem morseBirthAfter_cons {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev γ : ℝ) (γs : List ℝ) :
    morseBirthAfter P birth γ_prev (γ :: γs) =
      morseBirthAfter P (morseNextBirth P birth γ_prev γ) γ γs := by rfl

private lemma filter_death_top_morseStepDeaths {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev γ : ℝ) :
    (morseStepDeaths P birth γ_prev γ).filter (·.death = ⊤) = 0 := by
  rw [morseStepDeaths_def, Multiset.eq_zero_iff_forall_notMem]
  intro p hp
  rw [Multiset.mem_filter] at hp
  obtain ⟨M', _, hp'⟩ := Multiset.mem_bind.mp hp.1
  rw [morseClusterDeaths_def] at hp'
  rcases Multiset.mem_add.mp hp' with h1 | h2
  · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h1
    exact WithTop.coe_ne_top hp.2
  · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h2
    exact WithTop.coe_ne_top hp.2

private lemma filter_death_top_morsePersistenceAux {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) (birth : Set (MarkovCell P) → ℝ) (γ_prev : ℝ) (γs : List ℝ) :
    (morsePersistenceAux P birth γ_prev γs).filter (·.death = ⊤) =
      morseImmortalPoints P (morseBirthAfter P birth γ_prev γs)
        ((γ_prev :: γs).getLast (List.cons_ne_nil _ _)) := by
  induction γs generalizing birth γ_prev with
  | nil =>
    rw [morsePersistenceAux_nil, List.getLast_singleton, morseBirthAfter_nil,
      Multiset.filter_eq_self]
    intro p hp
    rw [morseImmortalPoints_def] at hp
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp
    rfl
  | cons γ rest ih =>
    rw [morsePersistenceAux_cons, Multiset.filter_add, filter_death_top_morseStepDeaths, zero_add]
    have hlast : (γ_prev :: γ :: rest).getLast (List.cons_ne_nil _ _) =
        (γ :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
    rw [hlast, morseBirthAfter_cons]
    exact ih (morseNextBirth P birth γ_prev γ) γ

/-- Exact characterization of the essential (`death = ⊤`) multiset of
`morsePersistenceDiagram P`. -/
theorem filter_death_top_morsePersistenceDiagram {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) :
    (morsePersistenceDiagram P).filter (·.death = ⊤) =
      morseImmortalPoints P (morseBirthAfter P (fun _ ↦ 0) 0 (posOffDiagThresholds P))
        ((0 :: posOffDiagThresholds P).getLast (List.cons_ne_nil _ _)) := by
  rw [morsePersistenceDiagram_def, morsePersistenceDiagramFromList_def]
  exact filter_death_top_morsePersistenceAux P (fun _ ↦ 0) 0 (posOffDiagThresholds P)

private lemma essential_card_morsePersistenceDiagram {S : Type*} [Fintype S] [LinearOrder S]
    (P : Matrix S S ℝ) :
    ((morsePersistenceDiagram P).filter (·.death = ⊤)).card =
      (morseSetsFinset P ((0 :: posOffDiagThresholds P).getLast (List.cons_ne_nil _ _))).card := by
  rw [filter_death_top_morsePersistenceDiagram, morseImmortalPoints_def, Multiset.card_map]
  rfl

private lemma bottleneckDist_eq_top_of_essential_card_lt {κ : Type*}
    {D₁ D₂ : Metric.PersistenceDiagram κ}
    (hcard : (D₂.filter (·.death = ⊤)).card < (D₁.filter (·.death = ⊤)).card) :
    Metric.bottleneckDist D₁ D₂ = ⊤ := by
  classical
  rw [eq_top_iff, Metric.le_bottleneckDist_iff]
  intro M
  by_contra hlt
  push Not at hlt
  obtain ⟨hpairs, hleft, _⟩ := (M.cost_le_iff M.cost).mp le_rfl
  have hle₁ : D₁.filter (·.death = ⊤) ≤ (M.pairs.map Prod.fst).filter (·.death = ⊤) := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x.death = ⊤
    · simp only [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      by_contra hgt
      push Not at hgt
      have hxsub : x ∈ D₁ - M.pairs.map Prod.fst := by
        rw [Multiset.mem_sub]; omega
      have hdiag : x.diagEDist ≤ M.cost := hleft x hxsub
      rw [Metric.PersistencePoint.diagEDist_def, hx] at hdiag
      exact not_lt_of_ge hdiag hlt
    · simp [hx]
  have hle₂ : (M.pairs.filter (·.1.death = ⊤)).map Prod.snd ≤ D₂.filter (·.death = ⊤) := by
    have hmap : (M.pairs.filter (·.1.death = ⊤)).map Prod.snd =
        ((M.pairs.filter (·.1.death = ⊤)).map Prod.snd).filter (·.death = ⊤) := by
      symm
      rw [Multiset.filter_eq_self]
      intro y hy
      obtain ⟨pq, hpq, rfl⟩ := Multiset.mem_map.mp hy
      rw [Multiset.mem_filter] at hpq
      have hcost : pq.1.edist pq.2 ≤ M.cost := hpairs pq hpq.1
      by_cases hidx : pq.1.index = pq.2.index
      · rw [Metric.PersistencePoint.edist_of_index_eq hidx] at hcost
        cases hq : pq.2.death with
        | top => rfl
        | coe d =>
          have hwt := (le_max_right _ _).trans hcost
          rw [hpq.2, hq, Metric.withTopRealEDist_top_coe] at hwt
          exact (not_lt_of_ge hwt hlt).elim
      · rw [Metric.PersistencePoint.edist_of_index_ne hidx] at hcost
        exact (not_lt_of_ge hcost hlt).elim
    rw [hmap]
    exact Multiset.filter_le_filter _ ((Multiset.map_le_map (Multiset.filter_le _ _)).trans
      M.snd_le)
  have h1 := Multiset.card_le_card hle₁
  rw [Multiset.filter_map, Multiset.card_map,
    Multiset.filter_congr (p := (fun x : Metric.PersistencePoint κ ↦ x.death = ⊤) ∘ Prod.fst)
      (q := fun pq ↦ pq.1.death = ⊤) (fun _ _ ↦ Iff.rfl)] at h1
  have h2 := Multiset.card_le_card hle₂
  rw [Multiset.card_map] at h2
  omega

/-- Lower bound on `bottleneckDist D₁ D₂` from an essential point `p ∈ D₁` whose extended distance
to every essential point `q ∈ D₂` of matching index is at least `c`. -/
theorem le_bottleneckDist_of_essential_point_all_ge {κ : Type*}
    {D₁ D₂ : Metric.PersistenceDiagram κ} {p : Metric.PersistencePoint κ} {c : ENNReal}
    (hp_mem : p ∈ D₁) (hp_top : p.death = ⊤)
    (hall : ∀ q ∈ D₂, q.death = ⊤ → q.index = p.index → c ≤ p.edist q) :
    c ≤ Metric.bottleneckDist D₁ D₂ := by
  classical
  rw [Metric.le_bottleneckDist_iff]
  intro M
  obtain ⟨hpairs, hleft, _⟩ := (M.cost_le_iff M.cost).mp le_rfl
  by_cases hpm : p ∈ M.pairs.map Prod.fst
  · obtain ⟨⟨p', q⟩, hpq, rfl⟩ := Multiset.mem_map.mp hpm
    have hq_mem : q ∈ D₂ := Multiset.mem_of_le M.snd_le (Multiset.mem_map_of_mem _ hpq)
    have hcost : p'.edist q ≤ M.cost := hpairs (p', q) hpq
    by_cases hidx : p'.index = q.index
    · cases hqd : q.death with
      | top => exact (hall q hq_mem hqd hidx.symm).trans hcost
      | coe d =>
        rw [Metric.PersistencePoint.edist_of_index_eq hidx] at hcost
        have hwt := (le_max_right _ _).trans hcost
        rw [hp_top, hqd, Metric.withTopRealEDist_top_coe] at hwt
        exact le_top.trans hwt
    · rw [Metric.PersistencePoint.edist_of_index_ne hidx] at hcost
      exact le_top.trans hcost
  · have hsub : p ∈ D₁ - M.pairs.map Prod.fst := by
      rw [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem hpm]
      exact Multiset.count_pos.mpr hp_mem
    have hdiag := hleft p hsub
    rw [Metric.PersistencePoint.diagEDist_def, hp_top] at hdiag
    exact le_top.trans hdiag

end PersistenceDiagramLowerBounds

/-! ### Part 1: Impossibility of single-entry stochastic perturbation steps (`Step 1`) -/

section SingleEntryStochasticImpossibility

/-- Any two row-stochastic matrices agreeing outside a single coordinate `(i₀, j₀)` are equal.
Hence `Step 1` (`main.tex:833–839`) cannot decompose a nontrivial perturbation between two
row-stochastic transition matrices into single-entry row-stochastic steps. -/
theorem rowStochastic_eq_of_differ_at_most_one {S : Type*} [Fintype S] [DecidableEq S]
    {P P' : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hP' : P' ∈ Matrix.rowStochastic ℝ S) {i₀ j₀ : S}
    (hagree : ∀ i j : S, (i, j) ≠ (i₀, j₀) → P i j = P' i j) : P = P' := by
  ext i j
  by_cases hij : (i, j) = (i₀, j₀)
  · cases hij
    have hs1 := (Matrix.mem_rowStochastic_iff_sum.mp hP).2 i₀
    have hs2 := (Matrix.mem_rowStochastic_iff_sum.mp hP').2 i₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hs1 hs2
    have hsum : ∑ k ∈ Finset.univ.erase j₀, P i₀ k = ∑ k ∈ Finset.univ.erase j₀, P' i₀ k :=
      Finset.sum_congr rfl fun k hk ↦
        hagree i₀ k fun heq ↦ (Finset.mem_erase.mp hk).1 (Prod.ext_iff.mp heq).2
    linarith
  · exact hagree i j hij

/-- Explicit impossibility of `Step 1`: there exist distinct `2 × 2` row-stochastic matrices
between which no nontrivial single-entry row-stochastic transition step exists. -/
theorem not_exists_stochastic_single_entry_step :
    ∃ P₀ P₁ : Matrix (Fin 2) (Fin 2) ℝ,
      P₀ ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P₁ ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P₀ ≠ P₁ ∧
      ¬ ∃ Q ∈ Matrix.rowStochastic ℝ (Fin 2), ∃ i₀ j₀ : Fin 2,
        Q ≠ P₀ ∧ ∀ i j : Fin 2, (i, j) ≠ (i₀, j₀) → Q i j = P₀ i j := by
  refine ⟨Matrix.of ![![1, 0], ![0, 1]], Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]],
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩, ?_, ?_⟩
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num at h00
  · rintro ⟨Q, hQ, i₀, j₀, hne, hagree⟩
    exact hne (rowStochastic_eq_of_differ_at_most_one hQ
      (Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
          fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩) hagree)

end SingleEntryStochasticImpossibility

/-! ### Part 2: Zero-to-positive edge creation (`d_B = ⊤`) -/

section ZeroToPositiveCounterexamples

/-- $2 \times 2$ identity transition matrix (zero off-diagonal support). -/
noncomputable def zeroPerturbBase : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]

theorem zeroPerturbBase_def : zeroPerturbBase = Matrix.of ![![1, 0], ![0, 1]] := by rfl

/-- Symmetric $2 \times 2$ row-stochastic perturbation with off-diagonal entry `η`. -/
noncomputable def zeroPerturbStoch (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - η, η], ![η, 1 - η]]

theorem zeroPerturbStoch_def (η : ℝ) :
    zeroPerturbStoch η = Matrix.of ![![1 - η, η], ![η, 1 - η]] := by rfl

/-- $2 \times 2$ row-stochastic matrix with one active transition `0 → 1` (`1 / 4`). -/
noncomputable def zeroPerturbSingleBase : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 4], ![0, 1]]

theorem zeroPerturbSingleBase_def :
    zeroPerturbSingleBase = Matrix.of ![![3 / 4, 1 / 4], ![0, 1]] := by rfl

/-- Single-entry matrix perturbation of `zeroPerturbSingleBase` changing `(1, 0)` from `0` to
`η`. -/
noncomputable def zeroPerturbSingle (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 4], ![η, 1]]

theorem zeroPerturbSingle_def (η : ℝ) :
    zeroPerturbSingle η = Matrix.of ![![3 / 4, 1 / 4], ![η, 1]] := by rfl

theorem zeroPerturbBase_mem_rowStochastic :
    zeroPerturbBase ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [zeroPerturbBase],
      fun i ↦ by fin_cases i <;> norm_num [zeroPerturbBase, Fin.sum_univ_two]⟩

theorem zeroPerturbStoch_mem_rowStochastic {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    zeroPerturbStoch η ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [zeroPerturbStoch] <;> linarith,
      fun i ↦ by
      fin_cases i <;> simp [zeroPerturbStoch, Fin.sum_univ_two]⟩

theorem zeroPerturbSingleBase_mem_rowStochastic :
    zeroPerturbSingleBase ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [zeroPerturbSingleBase],
      fun i ↦ by fin_cases i <;> norm_num [zeroPerturbSingleBase, Fin.sum_univ_two]⟩

theorem norm_zeroPerturbBase_sub_zeroPerturbStoch {η : ℝ} (hη0 : 0 ≤ η) :
    ‖zeroPerturbBase - zeroPerturbStoch η‖ ≤ η :=
  (matrix_norm_le_iff hη0).mpr fun i j ↦ by
    rw [Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [zeroPerturbBase, zeroPerturbStoch, abs_of_nonneg hη0]

private lemma card_morseSetsFinset_zeroPerturbBase :
    (morseSetsFinset zeroPerturbBase 0).card = 2 := by
  have hms : morseSets zeroPerturbBase 0 =
      {{vertexCell zeroPerturbBase 0}, {vertexCell zeroPerturbBase 1}} := by
    rw [morseSets_zero]
    ext M; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, hpos, _⟩
      · fin_cases i <;> simp
      · exfalso; fin_cases i <;> fin_cases j <;> simp [zeroPerturbBase] at hne hpos
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hne01 : ({vertexCell zeroPerturbBase 0} : Set _) ≠ {vertexCell zeroPerturbBase 1} :=
    fun h ↦ by
      have hmem : vertexCell zeroPerturbBase 0 ∈ ({vertexCell zeroPerturbBase 1} : Set _) :=
        h ▸ mem_singleton _
      rw [mem_singleton_iff, vertexCell_inj] at hmem
      norm_num at hmem
  have hfeq : morseSetsFinset zeroPerturbBase 0 =
      {({vertexCell zeroPerturbBase 0} : Set _), {vertexCell zeroPerturbBase 1}} := by
    ext M; simp [hms]
  rw [hfeq, Finset.card_pair hne01]

/-- For every `0 < η`, `zeroPerturbBase` and `zeroPerturbStoch η` have infinite bottleneck distance
`d_B = ⊤`. -/
theorem bottleneckDist_zeroPerturbBase_zeroPerturbStoch {η : ℝ} (hη : 0 < η) :
    Metric.bottleneckDist (morsePersistenceDiagram zeroPerturbBase)
      (morsePersistenceDiagram (zeroPerturbStoch η)) = ⊤ := by
  have hthr0 : posOffDiagThresholds zeroPerturbBase = [] :=
    posOffDiagThresholds_eq_of_pairwise List.Pairwise.nil fun r ↦ by
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨i, j, hij, hp, _⟩
      fin_cases i <;> fin_cases j <;> simp [zeroPerturbBase] at hij hp
  have hthr1 : posOffDiagThresholds (zeroPerturbStoch η) = [η] :=
    posOffDiagThresholds_eq_of_pairwise (List.pairwise_singleton _ _) fun r ↦ by
      simp only [List.mem_singleton]
      refine ⟨fun h ↦ ⟨0, 1, by decide, h ▸ hη, by simp [zeroPerturbStoch, h]⟩, ?_⟩
      rintro ⟨i, j, hij, _, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [zeroPerturbStoch] at hij ⊢
  have hms1 : morseSets (zeroPerturbStoch η) η = {univ} := by
    have hpos : 0 < zeroPerturbStoch η 0 1 ∨ 0 < zeroPerturbStoch η 1 0 :=
      Or.inl (by simp [zeroPerturbStoch, hη])
    let e01 := edgeCell (zeroPerturbStoch η) (by decide : (0 : Fin 2) ≠ 1) hpos
    have hblk : (markovMultivectorField (zeroPerturbStoch η) η).block
        (vertexCell (zeroPerturbStoch η) 0) = univ := by
      refine markovMultivectorField_block_eq_of_closed _ _ (mem_univ _) ?_
        (fun _ _ _ _ ↦ mem_univ _)
      have he : EqvGen (DirectMerge (zeroPerturbStoch η) η)
          (vertexCell (zeroPerturbStoch η) 0) e01 :=
        EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) hpos
          (by simp [zeroPerturbStoch, hη]) (by simp [zeroPerturbStoch]))
      have h1 : EqvGen (DirectMerge (zeroPerturbStoch η) η)
          (vertexCell (zeroPerturbStoch η) 0) (vertexCell (zeroPerturbStoch η) 1) :=
        EqvGen.trans _ _ _ he (EqvGen.symm _ _ (EqvGen.rel _ _ (by
          rw [show e01 = edgeCell _ (by decide : (1 : Fin 2) ≠ 0) hpos.symm from
            (edgeCell_symm _ _ _).symm]
          exact directMerge_vertexCell_edgeCell (by decide) _
            (by simp [zeroPerturbStoch, hη]) (by simp [zeroPerturbStoch]))))
      intro c _
      rw [mem_markovMultivectorField_block_iff]
      rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, hpos', rfl⟩
      · fin_cases i <;> [exact EqvGen.refl _; exact h1]
      · fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · exact he
        · exact (edgeCell_symm _ _ _).symm ▸ he
        · exact (hne rfl).elim
    have hdag := eq_of_morse_dag (zeroPerturbStoch η) η [univ]
      (fun x ↦ ⟨univ, by simp, mem_univ x⟩)
      (fun M hM ↦ by
        rw [List.mem_singleton] at hM; subst hM
        exact ⟨vertexCell (zeroPerturbStoch η) 0, mem_univ _, hblk⟩)
      (fun _ ↦ 0) (fun M₁ hM₁ M₂ hM₂ hne _ ↦ by
        rw [List.mem_singleton] at hM₁ hM₂; exact (hne (hM₁.trans hM₂.symm)).elim)
    rw [hdag.2]; ext M; simp
  have hc1 : ((morsePersistenceDiagram zeroPerturbBase).filter (·.death = ⊤)).card = 2 := by
    rw [essential_card_morsePersistenceDiagram, hthr0, List.getLast_singleton,
      card_morseSetsFinset_zeroPerturbBase]
  have hc2 : ((morsePersistenceDiagram (zeroPerturbStoch η)).filter (·.death = ⊤)).card = 1 := by
    rw [essential_card_morsePersistenceDiagram, hthr1]
    have hfeq : morseSetsFinset (zeroPerturbStoch η) η = {univ} := by ext M; simp [hms1]
    simp [hfeq]
  exact bottleneckDist_eq_top_of_essential_card_lt (by omega)

/-- Row-stochastic refutation of unguarded `Theorem 1` / `Theorem 4` (`main.tex:226, 752`)
under arbitrarily small `δ > 0`. -/
theorem exists_rowStochastic_bottleneckDist_eq_top {δ : ℝ} (hδ : 0 < δ) :
    ∃ P P' : Matrix (Fin 2) (Fin 2) ℝ,
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P' ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      ‖P - P'‖ < δ ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') = ⊤ := by
  refine ⟨zeroPerturbBase, zeroPerturbStoch (min (1 / 2) (δ / 2)),
    zeroPerturbBase_mem_rowStochastic,
    zeroPerturbStoch_mem_rowStochastic (by positivity) (min_le_left _ _ |>.trans (by norm_num)),
    (norm_zeroPerturbBase_sub_zeroPerturbStoch (by positivity)).trans_lt
      ((min_le_right _ _).trans_lt (by linarith)),
    bottleneckDist_zeroPerturbBase_zeroPerturbStoch (lt_min (by norm_num) (by linarith))⟩

/-- Single-entry perturbation refutation of unguarded `Lemma 1` (`main.tex:770`): for any
`0 < η < 1 / 4`, modifying entry `(1, 0)` of `zeroPerturbSingleBase` from `0` to `η` yields
`d_B = ⊤`. -/
theorem bottleneckDist_zeroPerturbSingleBase_zeroPerturbSingle {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 4) :
    Metric.bottleneckDist (morsePersistenceDiagram zeroPerturbSingleBase)
      (morsePersistenceDiagram (zeroPerturbSingle η)) = ⊤ := by
  have hthr1 : posOffDiagThresholds zeroPerturbSingleBase = [1 / 4] :=
    posOffDiagThresholds_eq_of_pairwise (List.pairwise_singleton _ _) fun r ↦ by
      simp only [List.mem_singleton]
      refine ⟨fun h ↦ ⟨0, 1, by decide, by norm_num [zeroPerturbSingleBase],
        by simp [zeroPerturbSingleBase, h]⟩, ?_⟩
      rintro ⟨i, j, hij, hp, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [zeroPerturbSingleBase] at hij hp ⊢
  have hthr2 : posOffDiagThresholds (zeroPerturbSingle η) = [η, 1 / 4] :=
    posOffDiagThresholds_eq_of_pairwise (by simpa using hη1) fun r ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨1, 0, by decide, by simp [zeroPerturbSingle, hη0], by simp [zeroPerturbSingle]⟩
        · exact ⟨0, 1, by decide, by norm_num [zeroPerturbSingle], by simp [zeroPerturbSingle]⟩
      · rintro ⟨i, j, hij, hp, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [zeroPerturbSingle] at hij hp ⊢
  have hpos1 : 0 < zeroPerturbSingleBase 0 1 ∨ 0 < zeroPerturbSingleBase 1 0 :=
    Or.inl (by norm_num [zeroPerturbSingleBase])
  let e1 := edgeCell zeroPerturbSingleBase (by decide : (0 : Fin 2) ≠ 1) hpos1
  let v10 := vertexCell zeroPerturbSingleBase 0
  let v11 := vertexCell zeroPerturbSingleBase 1
  have hcases1 : ∀ c : MarkovCell zeroPerturbSingleBase, c = v10 ∨ c = v11 ∨ c = e1 := by
    intro c; rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, _, rfl⟩
    · fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr (edgeCell_symm _ _ _))
      · exact (hne rfl).elim
  have hne_01 : v10 ≠ v11 := fun h ↦ by have := vertexCell_inj.mp h; norm_num at this
  have hne_0e : v10 ≠ e1 := vertexCell_ne_edgeCell _ _ _ _
  have hne_1e : v11 ≠ e1 := vertexCell_ne_edgeCell _ _ _ _
  have hms1 : morseSets zeroPerturbSingleBase (1 / 4) = {{v10, e1}, {v11}} := by
    have hblk0 : (markovMultivectorField zeroPerturbSingleBase (1 / 4)).block v10 = {v10, e1} := by
      refine markovMultivectorField_block_eq_of_closed _ _ (by simp) ?_ ?_
      · rintro x (rfl | rfl)
        · exact (markovMultivectorField _ _).mem_block _
        · rw [mem_markovMultivectorField_block_iff]
          exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) hpos1
            (by norm_num [zeroPerturbSingleBase]) (by norm_num [zeroPerturbSingleBase]))
      · intro x hx y hd
        rcases hcases1 y with rfl | rfl | rfl
        · simp
        · rcases hx with rfl | rfl
          · exact (not_directMerge_vertexCell_vertexCell hd).elim
          · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨_, hp, _⟩
            · exact absurd h (by decide)
            · norm_num [zeroPerturbSingleBase] at hp
        · simp
    have hblk1 : (markovMultivectorField zeroPerturbSingleBase (1 / 4)).block v11 = {v11} := by
      refine markovMultivectorField_block_eq_of_closed _ _ rfl
        (singleton_subset_iff.mpr ((markovMultivectorField _ _).mem_block _)) ?_
      intro x hx y hd; rw [mem_singleton_iff] at hx; subst hx
      rcases hcases1 y with rfl | rfl | rfl
      · exact (not_directMerge_vertexCell_vertexCell hd).elim
      · rfl
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨_, hp, _⟩
        · exact absurd h (by decide)
        · norm_num [zeroPerturbSingleBase] at hp
    have hmo0 : mouth ({v10, e1} : Set _) = {v11} := by
      have hle1e : v11 ≤ e1 :=
        (vertexCell_le_edgeCell_iff (by decide : (0 : Fin 2) ≠ 1) hpos1).mpr (Or.inr rfl)
      have hcl : closure ({v10, e1} : Set _) = {v10, v11, e1} := by
        ext x; rcases hcases1 x with rfl | rfl | rfl
        · exact iff_of_true (subset_closure (by simp)) (by simp)
        · exact iff_of_true ((isLowerSet_closure_markovCell _ _) hle1e
            (subset_closure (by simp))) (by simp)
        · exact iff_of_true (subset_closure (by simp)) (by simp)
      rw [mouth_def, hcl]; ext x; rcases hcases1 x with rfl | rfl | rfl <;>
        simp [hne_01, hne_0e, hne_1e, hne_01.symm, hne_1e.symm]
    have hdag := eq_of_morse_dag zeroPerturbSingleBase (1 / 4) [{v10, e1}, {v11}]
      (fun x ↦ by
        rcases hcases1 x with rfl | rfl | rfl
        · exact ⟨{v10, e1}, by simp, by simp⟩
        · exact ⟨{v11}, by simp, rfl⟩
        · exact ⟨{v10, e1}, by simp, by simp⟩)
      (fun M hM ↦ by
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact ⟨v10, by simp, hblk0⟩
        · rw [List.mem_singleton.mp hM']; exact ⟨v11, rfl, hblk1⟩)
      (fun M ↦ if M = {v11} then 0 else 1)
      (fun M₁ hM₁ M₂ hM₂ hne ⟨z, hz₂, hzmo⟩ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
        rcases hM₁ with rfl | rfl
        · rw [hmo0, mem_singleton_iff] at hzmo; subst hzmo
          rcases hM₂ with rfl | rfl
          · exact (hne rfl).elim
          · have hne' : ({v10, e1} : Set _) ≠ {v11} := fun h ↦ by
              have hmem : v10 ∈ ({v11} : Set _) := h ▸ by simp
              exact hne_01 (mem_singleton_iff.mp hmem)
            simp [hne']
        · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim)
    rw [hdag.2]; ext M; simp
  have hms2 : morseSets (zeroPerturbSingle η) (1 / 4) = {univ} := by
    have hpos2 : 0 < zeroPerturbSingle η 0 1 ∨ 0 < zeroPerturbSingle η 1 0 :=
      Or.inl (by norm_num [zeroPerturbSingle])
    let e2 := edgeCell (zeroPerturbSingle η) (by decide : (0 : Fin 2) ≠ 1) hpos2
    have hblk : (markovMultivectorField (zeroPerturbSingle η) (1 / 4)).block
        (vertexCell (zeroPerturbSingle η) 0) = univ := by
      refine markovMultivectorField_block_eq_of_closed _ _ (mem_univ _) ?_
        (fun _ _ _ _ ↦ mem_univ _)
      have he : EqvGen (DirectMerge (zeroPerturbSingle η) (1 / 4))
          (vertexCell (zeroPerturbSingle η) 0) e2 :=
        EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) hpos2
          (by norm_num [zeroPerturbSingle]) (by norm_num [zeroPerturbSingle]))
      have h1 : EqvGen (DirectMerge (zeroPerturbSingle η) (1 / 4))
          (vertexCell (zeroPerturbSingle η) 0) (vertexCell (zeroPerturbSingle η) 1) :=
        EqvGen.trans _ _ _ he (EqvGen.symm _ _ (EqvGen.rel _ _ (by
          rw [show e2 = edgeCell _ (by decide : (1 : Fin 2) ≠ 0) hpos2.symm from
            (edgeCell_symm _ _ _).symm]
          exact directMerge_vertexCell_edgeCell (by decide) _
            (by simp [zeroPerturbSingle, hη0]) (by simpa [zeroPerturbSingle] using hη1.le))))
      intro c _; rw [mem_markovMultivectorField_block_iff]
      rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, _, rfl⟩
      · fin_cases i <;> [exact EqvGen.refl _; exact h1]
      · fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · exact he
        · exact (edgeCell_symm _ _ _).symm ▸ he
        · exact (hne rfl).elim
    have hdag := eq_of_morse_dag (zeroPerturbSingle η) (1 / 4) [univ]
      (fun x ↦ ⟨univ, by simp, mem_univ x⟩)
      (fun M hM ↦ by
        rw [List.mem_singleton] at hM; subst hM
        exact ⟨vertexCell (zeroPerturbSingle η) 0, mem_univ _, hblk⟩)
      (fun _ ↦ 0) (fun M₁ hM₁ M₂ hM₂ hne _ ↦ by
        rw [List.mem_singleton] at hM₁ hM₂; exact (hne (hM₁.trans hM₂.symm)).elim)
    rw [hdag.2]; ext M; simp
  have hc1 : ((morsePersistenceDiagram zeroPerturbSingleBase).filter (·.death = ⊤)).card = 2 := by
    rw [essential_card_morsePersistenceDiagram, hthr1]
    have hne_pair : ({v10, e1} : Set _) ≠ {v11} := fun h ↦ by
      have hmem : v10 ∈ ({v11} : Set _) := h ▸ by simp
      exact hne_01 (mem_singleton_iff.mp hmem)
    have hfeq : morseSetsFinset zeroPerturbSingleBase (1 / 4) = {{v10, e1}, {v11}} := by
      ext M; rw [mem_morseSetsFinset, hms1]; simp
    have hlast : ([(0 : ℝ), 1 / 4]).getLast (List.cons_ne_nil _ _) = 1 / 4 := rfl
    rw [hlast, hfeq, Finset.card_pair hne_pair]
  have hc2 :
      ((morsePersistenceDiagram (zeroPerturbSingle η)).filter (·.death = ⊤)).card = 1 := by
    rw [essential_card_morsePersistenceDiagram, hthr2]
    have hfeq : morseSetsFinset (zeroPerturbSingle η) (1 / 4) = {univ} := by
      ext M; rw [mem_morseSetsFinset, hms2]; simp
    have hlast : (0 :: [η, 1 / 4]).getLast (List.cons_ne_nil _ _) = 1 / 4 := rfl
    rw [hlast, hfeq, Finset.card_singleton]
  exact bottleneckDist_eq_top_of_essential_card_lt (by omega)

/-- Single-entry matrix perturbation refutation of unguarded `Lemma 1` (`main.tex:770`): for
every `ε > 0`, a single-entry perturbation of size `< ε` can yield `d_B = ⊤`. -/
theorem exists_single_entry_bottleneckDist_eq_top {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (P' : Matrix (Fin 2) (Fin 2) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      (∀ i j : Fin 2, (i, j) ≠ (1, 0) → P i j = P' i j) ∧
      |P' 1 0 - P 1 0| < ε ∧
      Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') = ⊤ := by
  let η := min (1 / 8 : ℝ) (ε / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨zeroPerturbSingleBase, zeroPerturbSingle η, zeroPerturbSingleBase_mem_rowStochastic,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [zeroPerturbSingleBase,
      zeroPerturbSingle] at hij ⊢,
    ?_, bottleneckDist_zeroPerturbSingleBase_zeroPerturbSingle hη0 hη1⟩
  have hsub : zeroPerturbSingle η 1 0 - zeroPerturbSingleBase 1 0 = η := by
    simp [zeroPerturbSingleBase, zeroPerturbSingle]
  rw [hsub, abs_of_pos hη0]
  exact (min_le_right _ _).trans_lt (by linarith)

end ZeroToPositiveCounterexamples

end Papers.arxiv_2503_22308
