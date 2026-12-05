module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.AllMarkov

/-!
# Algorithm 1 (`allMarkov`), `countMarkov`, and Algorithm 2 (`universalMarkov`)

This module formalizes Section 2.1--2.2 of Clarke and Milner (`arXiv:2502.19031v1`) under standard
Lean axioms:

1. **Exact `allMarkov` bijection (`allMarkovEquiv`) and `countMarkov` formula**
   ([CKT07, Theorem 2.9], Algorithm 1):
   - `GenFiber hA`, `ComponentTreeFamily hA`, `AllMarkovEdgeChoice hA`, and `AllMarkovChoices hA`
     model the independent choices across generating fibers `t`, spanning trees
     `T t ∈ spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1))`, and representative
     binomial pairs on each tree edge;
   - `allMarkovBasis` and `allMarkovEquiv` construct an explicit bijection between
     `AllMarkovChoices hA` and `{B // IsMinimalMarkovBasis k A B}`;
   - `fiberMarkovFactor`, `countMarkov`, `natCard_minimalMarkovBases_eq_countMarkov`,
     `minimalMarkovBasesFinset`, and `card_minimalMarkovBasesFinset` establish the modified Prüfer
     counting formula
     `countMarkov hA = ∏ t ∈ generatingFiberFinset hA, |F_t| ^ (n_t - 2) * ∏ c, |c|`.
2. **Characterization of the universal Markov basis and indispensable pairs**
   ([CKT07, Corollary 2.10], Algorithm 2 `universalMarkov`):
   - `toricIndispensableSet hA` and `universalMarkovSet hA` give the purely combinatorial
     graph-theoretic descriptions of `indispensableSet k A` and `universalMarkovBasis k A`
     (independent of `k`);
   - `universalMarkovBasis_eq_universalMarkovSet`, `indispensableSet_eq_toricIndispensableSet`,
     `card_universalMarkovFinset_degSlice`, and `card_universalMarkovFinset` prove correctness of
     Algorithm 2 and compute exact degree-slice and total cardinalities of $U(A)$.
3. **Partition evaluation helpers**:
   - `fiberMarkovFactor_eq_of_partition` provides exact combinatorial evaluation hooks for concrete
     configurations (`[1,2,3]`, `[7,8,9,10]`, `[51..56]`, and the `7 × 27` Segre configuration).

## Main declarations

- `Papers.arxiv_2502_19031.GenFiber`, `Papers.arxiv_2502_19031.ComponentTreeFamily`,
  `Papers.arxiv_2502_19031.AllMarkovEdgeChoice`, `Papers.arxiv_2502_19031.AllMarkovChoices`
- `Papers.arxiv_2502_19031.allMarkovBasis`, `Papers.arxiv_2502_19031.allMarkovEquiv`
- `Papers.arxiv_2502_19031.fiberMarkovFactor`, `Papers.arxiv_2502_19031.countMarkov`,
  `Papers.arxiv_2502_19031.natCard_minimalMarkovBases_eq_countMarkov`,
  `Papers.arxiv_2502_19031.minimalMarkovBasesFinset`,
  `Papers.arxiv_2502_19031.card_minimalMarkovBasesFinset`
- `Papers.arxiv_2502_19031.toricIndispensableSet`,
  `Papers.arxiv_2502_19031.indispensableSet_eq_toricIndispensableSet`,
  `Papers.arxiv_2502_19031.universalMarkovSet`,
  `Papers.arxiv_2502_19031.universalMarkovBasis_eq_universalMarkovSet`,
  `Papers.arxiv_2502_19031.universalMarkovFinset`,
  `Papers.arxiv_2502_19031.card_universalMarkovFinset`
- `Papers.arxiv_2502_19031.fiberMarkovFactor_eq_of_partition`

## Source correspondence

- `main.tex` (`arXiv:2502.19031v1`), Section 2.1, Corollary 2.10
  and Algorithm 2 (lines 260–293, 398–405): `toricIndispensableSet`,
  `indispensableSet_eq_toricIndispensableSet`, `universalMarkovSet`,
  `universalMarkovBasis_eq_universalMarkovSet`, `universalMarkovFinset`,
  `card_universalMarkovFinset`.
- `main.tex` (`arXiv:2502.19031v1`), Section 2.2, Theorem 2.9 and
  Algorithm 1 (lines 295–340): `allMarkovBasis`, `allMarkovEquiv`, `fiberMarkovFactor`,
  `countMarkov`, `natCard_minimalMarkovBases_eq_countMarkov`, `card_minimalMarkovBasesFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

/-! ### 1. Algorithm 1 (`allMarkov`) Bijection and `countMarkov` Formula -/

section AllMarkovCounting

variable {κ ι : Type*} [Fintype ι]

/-- The finite type of generating fibers of `A`, i.e., `↥(generatingFiberFinset hA)`. -/
abbrev GenFiber {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : Type _ :=
  ↥(generatingFiberFinset hA)

/-- Tuple of spanning trees on `FiberComp hA t` indexed by the generating fibers `t`. -/
abbrev ComponentTreeFamily {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : Type _ :=
  ∀ t : GenFiber hA, spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1))

/-- For a fixed generating fiber `t` and undirected edge `e : Sym2 (FiberComp hA t.1)`, the
type of unordered pairs `b = s(u, v)` bridging the two endpoints of `e` (when `¬ e.IsDiag`). -/
@[expose] def AllMarkovEdgeChoice {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : GenFiber hA) (e : Sym2 (FiberComp hA t.1)) : Type _ :=
  {b : Sym2 (ι →₀ ℕ) // ∃ c₁ c₂ : FiberComp hA t.1, e = s(c₁, c₂) ∧ c₁ ≠ c₂ ∧
    ∃ u ∈ componentVertFinset hA t.1 c₁.1, ∃ v ∈ componentVertFinset hA t.1 c₂.1, b = s(u, v)}

/-- Sigma type of all choices `(T, f)` in `allMarkov`: a spanning tree `T t` on
`FiberComp hA t.1` for every generating fiber `t`, together with an `EdgeChoice` representative
`f t` in `TreeEdgeChoices (FiberCompVert hA t.1) (T t).1`. -/
abbrev AllMarkovChoices {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : Type _ :=
  Σ T : ComponentTreeFamily hA,
    ∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1

/-- Reconstructs the unordered pair `s(u, v)` corresponding to an edge `e : T.edgeSet` and an
edge-choice function `g : EdgeChoice (FiberCompVert hA t.1) e.1`. -/
@[expose] noncomputable def edgeChoiceToPair {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : GenFiber hA) {T : SimpleGraph (FiberComp hA t.1)} (e : T.edgeSet)
    (g : EdgeChoice (FiberCompVert hA t.1) e.1) : AllMarkovEdgeChoice hA t e.1 := by
  classical
  have hnd : ¬ e.1.IsDiag := T.not_isDiag_of_mem_edgeSet e.2
  let c₁ := e.1.out.1
  let c₂ := e.1.out.2
  have he_eq : e.1 = s(c₁, c₂) := (Sym2.mk_fst_out_snd_out e.1).symm
  have hne : c₁ ≠ c₂ := fun h ↦ hnd (by rw [he_eq, h]; exact Sym2.diag_isDiag _)
  have hc₁ : c₁ ∈ e.1 := Sym2.out_fst_mem e.1
  have hc₂ : c₂ ∈ e.1 := Sym2.out_snd_mem e.1
  exact ⟨s((g ⟨c₁, hc₁⟩).1, (g ⟨c₂, hc₂⟩).1), c₁, c₂, he_eq, hne,
    (g ⟨c₁, hc₁⟩).1, (g ⟨c₁, hc₁⟩).2, (g ⟨c₂, hc₂⟩).1, (g ⟨c₂, hc₂⟩).2, rfl⟩

/-- Equivalence between `EdgeChoice (FiberCompVert hA t.1) e.1` and `AllMarkovEdgeChoice hA t e.1`
for every edge `e : T.edgeSet`. -/
private noncomputable def allMarkovEdgeChoiceEquivEdgeChoice {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) (t : GenFiber hA) {T : SimpleGraph (FiberComp hA t.1)}
    (e : T.edgeSet) :
    EdgeChoice (FiberCompVert hA t.1) e.1 ≃ AllMarkovEdgeChoice hA t e.1 where
  toFun := edgeChoiceToPair hA t e
  invFun x c := by
    classical
    have hex : ∃ u ∈ componentVertFinset hA t.1 c.1.1,
        ∃ v ∈ componentVertFinset hA t.1 (Sym2.Mem.other c.2).1, x.1 = s(u, v) := by
      obtain ⟨a₁, a₂, he_eq, _, u, hu, v, hv, hbx⟩ := x.2
      have hspec : s(c.1, Sym2.Mem.other c.2) = s(a₁, a₂) := (Sym2.other_spec c.2).trans he_eq
      rcases Sym2.eq_iff.mp hspec with ⟨rfl, hc2⟩ | ⟨rfl, hc1⟩
      · exact ⟨u, hu, v, hc2 ▸ hv, hbx⟩
      · exact ⟨v, hv, u, hc1 ▸ hu, hbx.trans Sym2.eq_swap⟩
    exact ⟨hex.choose, hex.choose_spec.1⟩
  left_inv g := by
    classical
    funext ⟨c, hc⟩
    apply Subtype.ext
    dsimp only [edgeChoiceToPair]
    set c₁ := e.1.out.1
    set c₂ := e.1.out.2
    have he_eq : e.1 = s(c₁, c₂) := (Sym2.mk_fst_out_snd_out e.1).symm
    have hnd : ¬ e.1.IsDiag := T.not_isDiag_of_mem_edgeSet e.2
    have hne : c₁ ≠ c₂ := fun h ↦ hnd (by rw [he_eq, h]; exact Sym2.diag_isDiag _)
    have hex : ∃ u ∈ componentVertFinset hA t.1 c.1,
        ∃ v ∈ componentVertFinset hA t.1 (Sym2.Mem.other hc).1,
          s((g ⟨c₁, Sym2.out_fst_mem e.1⟩).1, (g ⟨c₂, Sym2.out_snd_mem e.1⟩).1) = s(u, v) := by
      have hspec : s(c, Sym2.Mem.other hc) = s(c₁, c₂) := (Sym2.other_spec hc).trans he_eq
      rcases Sym2.eq_iff.mp hspec with ⟨hc_eq, hc2⟩ | ⟨hc_eq, hc1⟩
      · refine ⟨(g ⟨c₁, Sym2.out_fst_mem e.1⟩).1, ?_, (g ⟨c₂, Sym2.out_snd_mem e.1⟩).1, ?_, rfl⟩
        · rw [hc_eq]; exact (g ⟨c₁, Sym2.out_fst_mem e.1⟩).2
        · rw [hc2]; exact (g ⟨c₂, Sym2.out_snd_mem e.1⟩).2
      · refine ⟨(g ⟨c₂, Sym2.out_snd_mem e.1⟩).1, ?_,
            (g ⟨c₁, Sym2.out_fst_mem e.1⟩).1, ?_, Sym2.eq_swap⟩
        · rw [hc_eq]; exact (g ⟨c₂, Sym2.out_snd_mem e.1⟩).2
        · rw [hc1]; exact (g ⟨c₁, Sym2.out_fst_mem e.1⟩).2
    set u := hex.choose
    have hu : u ∈ componentVertFinset hA t.1 c.1 := hex.choose_spec.1
    have hsuv : s((g ⟨c₁, Sym2.out_fst_mem e.1⟩).1, (g ⟨c₂, Sym2.out_snd_mem e.1⟩).1) =
        s(u, hex.choose_spec.2.choose) := hex.choose_spec.2.choose_spec.2
    have hspec : s(c, Sym2.Mem.other hc) = s(c₁, c₂) := (Sym2.other_spec hc).trans he_eq
    rcases Sym2.eq_iff.mp hspec with ⟨hc_eq, hc2⟩ | ⟨hc_eq, hc1⟩
    · have hu' : u ∈ componentVertFinset hA t.1 c₁.1 := hc_eq ▸ hu
      rcases Sym2.eq_iff.mp hsuv with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hg1 : (g ⟨c₁, Sym2.out_fst_mem e.1⟩).1 = (g ⟨c, hc⟩).1 :=
          congrArg (fun x : {y // y ∈ e.1} ↦ (g x).1) (Subtype.ext hc_eq.symm)
        exact h1.symm.trans hg1
      · exfalso
        have hu_c2 : u ∈ componentVertFinset hA t.1 c₂.1 :=
          h2 ▸ (g ⟨c₂, Sym2.out_snd_mem e.1⟩).2
        exact Finset.disjoint_left.mp
          (disjoint_componentVertFinset hA t.1 (fun h ↦ hne (Subtype.ext h))) hu' hu_c2
    · have hu' : u ∈ componentVertFinset hA t.1 c₂.1 := hc_eq ▸ hu
      rcases Sym2.eq_iff.mp hsuv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso
        have hu_c1 : u ∈ componentVertFinset hA t.1 c₁.1 :=
          h1 ▸ (g ⟨c₁, Sym2.out_fst_mem e.1⟩).2
        exact Finset.disjoint_left.mp
          (disjoint_componentVertFinset hA t.1 (fun h ↦ hne.symm (Subtype.ext h))) hu' hu_c1
      · have hg2 : (g ⟨c₂, Sym2.out_snd_mem e.1⟩).1 = (g ⟨c, hc⟩).1 :=
          congrArg (fun x : {y // y ∈ e.1} ↦ (g x).1) (Subtype.ext hc_eq.symm)
        exact h2.symm.trans hg2
  right_inv x := by
    classical
    apply Subtype.ext
    dsimp only [edgeChoiceToPair]
    set c₁ := e.1.out.1
    set c₂ := e.1.out.2
    have he_eq : e.1 = s(c₁, c₂) := (Sym2.mk_fst_out_snd_out e.1).symm
    have hnd : ¬ e.1.IsDiag := T.not_isDiag_of_mem_edgeSet e.2
    have hne : c₁ ≠ c₂ := fun h ↦ hnd (by rw [he_eq, h]; exact Sym2.diag_isDiag _)
    obtain ⟨a₁, a₂, he_a, _, u, hu, v, hv, hbx⟩ := x.2
    have hex1 : ∃ u₁ ∈ componentVertFinset hA t.1 c₁.1,
        ∃ v₁ ∈ componentVertFinset hA t.1 (Sym2.Mem.other (Sym2.out_fst_mem e.1)).1,
          x.1 = s(u₁, v₁) := by
      have hspec := (Sym2.other_spec (Sym2.out_fst_mem e.1)).trans he_a
      rcases Sym2.eq_iff.mp hspec with ⟨rfl, hc2⟩ | ⟨rfl, hc1⟩
      · exact ⟨u, hu, v, hc2 ▸ hv, hbx⟩
      · exact ⟨v, hv, u, hc1 ▸ hu, hbx.trans Sym2.eq_swap⟩
    have hex2 : ∃ u₂ ∈ componentVertFinset hA t.1 c₂.1,
        ∃ v₂ ∈ componentVertFinset hA t.1 (Sym2.Mem.other (Sym2.out_snd_mem e.1)).1,
          x.1 = s(u₂, v₂) := by
      have hspec := (Sym2.other_spec (Sym2.out_snd_mem e.1)).trans he_a
      rcases Sym2.eq_iff.mp hspec with ⟨rfl, hc2⟩ | ⟨rfl, hc1⟩
      · exact ⟨u, hu, v, hc2 ▸ hv, hbx⟩
      · exact ⟨v, hv, u, hc1 ▸ hu, hbx.trans Sym2.eq_swap⟩
    change s(hex1.choose, hex2.choose) = x.1
    have hu1 : hex1.choose ∈ componentVertFinset hA t.1 c₁.1 := hex1.choose_spec.1
    have hx1 : x.1 = s(hex1.choose, hex1.choose_spec.2.choose) :=
      hex1.choose_spec.2.choose_spec.2
    have hu2 : hex2.choose ∈ componentVertFinset hA t.1 c₂.1 := hex2.choose_spec.1
    have hx2 : x.1 = s(hex2.choose, hex2.choose_spec.2.choose) :=
      hex2.choose_spec.2.choose_spec.2
    have heq12 : s(hex1.choose, hex1.choose_spec.2.choose) =
        s(hex2.choose, hex2.choose_spec.2.choose) := hx1.symm.trans hx2
    rcases Sym2.eq_iff.mp heq12 with ⟨h12, _⟩ | ⟨_, h21⟩
    · exfalso
      exact Finset.disjoint_left.mp
        (disjoint_componentVertFinset hA t.1 (fun h ↦ hne (Subtype.ext h))) hu1 (h12 ▸ hu2)
    · rw [← h21, ← hx1]

/-- Equivalence between `TreeEdgeChoices (FiberCompVert hA t.1) T` and
`∀ e : T.edgeSet, AllMarkovEdgeChoice hA t e.1`. -/
private noncomputable def treeEdgeChoicesEquivAllMarkov {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) (t : GenFiber hA) (T : SimpleGraph (FiberComp hA t.1)) :
    TreeEdgeChoices (FiberCompVert hA t.1) T ≃ ∀ e : T.edgeSet, AllMarkovEdgeChoice hA t e.1 :=
  Equiv.piCongrRight fun e ↦ allMarkovEdgeChoiceEquivEdgeChoice hA t e

/-- The minimal Markov basis `Set (Sym2 (ι →₀ ℕ))` reconstructed from an `allMarkov` choice tuple
`x : AllMarkovChoices hA`. -/
@[expose] noncomputable def allMarkovBasis {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (x : AllMarkovChoices hA) : Set (Sym2 (ι →₀ ℕ)) :=
  {b | ∃ t : GenFiber hA, ∃ e : (x.1 t).1.edgeSet,
    (edgeChoiceToPair hA t e (x.2 t e)).1 = b}

/-- Explicit unfolding of `allMarkovBasis`. -/
theorem mem_allMarkovBasis_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (x : AllMarkovChoices hA) (b : Sym2 (ι →₀ ℕ)) :
    b ∈ allMarkovBasis hA x ↔
      ∃ t : GenFiber hA, ∃ e : (x.1 t).1.edgeSet, (edgeChoiceToPair hA t e (x.2 t e)).1 = b :=
  Iff.rfl

private lemma allMarkovBasis_pairCompGraph_eq {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (x : AllMarkovChoices hA) {t : κ → ℤ} (ht : t ∈ affineSemigroup A)
    [Decidable (t ∈ generatingFiberFinset hA)] :
    pairCompGraph hA (allMarkovBasis hA x) t =
      if h : t ∈ generatingFiberFinset hA then (x.1 ⟨t, h⟩).1 else ⊥ := by
  classical
  split_ifs with hgen
  · ext c₁ c₂
    rw [pairCompGraph_adj]
    constructor
    · rintro ⟨hne, u, hu, v, hv, t', e, hbe⟩
      have hcross_t : IsCrossCompPair hA s(u, v) t :=
        (isCrossCompPair_def hA s(u, v) t).mpr ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩
      have hcross_t' : IsCrossCompPair hA (edgeChoiceToPair hA t' e (x.2 t' e)).1 t'.1 := by
        obtain ⟨a₁, a₂, _, hne_a, p, hp, q, hq, hbq⟩ := (edgeChoiceToPair hA t' e (x.2 t' e)).2
        exact (isCrossCompPair_def hA _ t'.1).mpr ⟨a₁, a₂, hne_a, p, hp, q, hq, hbq⟩
      have htt' : t = t'.1 :=
        (isCrossCompPair_spec hA hcross_t).2.1.unique
          (hbe ▸ (isCrossCompPair_spec hA hcross_t').2.1)
      have ht_eq : t' = ⟨t, hgen⟩ := Subtype.ext htt'.symm
      subst ht_eq
      obtain ⟨a₁, a₂, he_eq, _, p, hp, q, hq, hbq⟩ := (edgeChoiceToPair hA ⟨t, hgen⟩ e _).2
      have he_c : s(c₁, c₂) = s(a₁, a₂) :=
        pairCompGraph_edge_unique hA hu hv hp hq (hbe.symm.trans hbq)
      have he_adj : (x.1 ⟨t, hgen⟩).1.Adj a₁ a₂ := by
        rw [← (x.1 ⟨t, hgen⟩).1.mem_edgeSet, ← he_eq]
        exact e.2
      rcases Sym2.eq_iff.mp he_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he_adj
      · exact he_adj.symm
    · intro hadj
      have he_mem : s(c₁, c₂) ∈ (x.1 ⟨t, hgen⟩).1.edgeSet :=
        (x.1 ⟨t, hgen⟩).1.mem_edgeSet.mpr hadj
      let e : (x.1 ⟨t, hgen⟩).1.edgeSet := ⟨s(c₁, c₂), he_mem⟩
      obtain ⟨a₁, a₂, he_eq, _, p, hp, q, hq, hbq⟩ :=
        (edgeChoiceToPair hA ⟨t, hgen⟩ e (x.2 ⟨t, hgen⟩ e)).2
      have hb_mem : (edgeChoiceToPair hA ⟨t, hgen⟩ e (x.2 ⟨t, hgen⟩ e)).1 ∈ allMarkovBasis hA x :=
        ⟨⟨t, hgen⟩, e, rfl⟩
      rcases Sym2.eq_iff.mp he_eq with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · refine ⟨(x.1 ⟨t, hgen⟩).1.ne_of_adj hadj, p, hc1.symm ▸ hp, q, hc2.symm ▸ hq, ?_⟩
        rwa [← hbq]
      · refine ⟨(x.1 ⟨t, hgen⟩).1.ne_of_adj hadj, q, hc1.symm ▸ hq, p, hc2.symm ▸ hp, ?_⟩
        rw [Sym2.eq_swap, ← hbq]
        exact hb_mem
  · have hsub : Subsingleton (FiberComp hA t) := by
      rw [mem_generatingFiberFinset_iff] at hgen
      push Not at hgen
      have hconn : (fiberGraph A t).Connected := hgen ht
      exact ⟨fun c₁ c₂ ↦ by
        obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c₁.1
        obtain ⟨v, hv⟩ := nonempty_componentVertFinset hA t c₂.1
        obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
        obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
        exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
          (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))⟩
    ext c₁ c₂
    simp only [pairCompGraph_adj, SimpleGraph.bot_adj, iff_false]
    intro ⟨hne, _⟩
    exact hne (Subsingleton.elim c₁ c₂)

/-- Every choice tuple `x : AllMarkovChoices hA` produces a valid minimal Markov basis of `A`
over any nontrivial commutative ring `k`. -/
theorem isMinimalMarkovBasis_allMarkovBasis {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (x : AllMarkovChoices hA) :
    IsMinimalMarkovBasis k A (allMarkovBasis hA x) := by
  classical
  rw [isMinimalMarkovBasis_iff_fiber_trees hA]
  refine ⟨?_, ?_, ?_⟩
  · rintro b ⟨t, e, rfl⟩
    obtain ⟨c₁, c₂, _, hne, u, hu, v, hv, hbq⟩ := (edgeChoiceToPair hA t e (x.2 t e)).2
    exact ⟨t.1, (mem_generatingFiberFinset_iff hA).mp t.2 |>.1,
      (isCrossCompPair_def hA _ t.1).mpr ⟨c₁, c₂, hne, u, hu, v, hv, hbq⟩⟩
  · intro t ht
    rw [allMarkovBasis_pairCompGraph_eq hA x ht]
    split_ifs with hgen
    · exact (mem_spanningTreeFinset_top_iff.mp (x.1 ⟨t, hgen⟩).2)
    · rw [mem_generatingFiberFinset_iff] at hgen
      push Not at hgen
      have hconn : (fiberGraph A t).Connected := hgen ht
      have hne : Nonempty (FiberComp hA t) := by
        obtain ⟨u, hu⟩ := nonempty_fiberSet_iff.mpr ht
        exact ⟨⟨(fiberGraph A t).connectedComponentMk ⟨u, hu⟩, mem_componentFinset hA t _⟩⟩
      have hsub : Subsingleton (FiberComp hA t) := ⟨fun c₁ c₂ ↦ by
        obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c₁.1
        obtain ⟨v, hv⟩ := nonempty_componentVertFinset hA t c₂.1
        obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
        obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
        exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
          (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))⟩
      exact SimpleGraph.IsTree.of_subsingleton
  · intro t ht c₁ c₂ hadj
    have hgen : t ∈ generatingFiberFinset hA := by
      rw [mem_generatingFiberFinset_iff]
      refine ⟨ht, fun hconn ↦ ?_⟩
      obtain ⟨hne, u, hu, v, hv, _⟩ := hadj
      obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
      obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
      exact hne (Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
        (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂)))
    have hadj_tree : (x.1 ⟨t, hgen⟩).1.Adj c₁ c₂ := by
      have hgr := allMarkovBasis_pairCompGraph_eq hA x ht
      split_ifs at hgr
      rwa [hgr] at hadj
    let e : (x.1 ⟨t, hgen⟩).1.edgeSet :=
      ⟨s(c₁, c₂), (x.1 ⟨t, hgen⟩).1.mem_edgeSet.mpr hadj_tree⟩
    obtain ⟨a₁, a₂, he_eq, _, p, hp, q, hq, hbq⟩ :=
      (edgeChoiceToPair hA ⟨t, hgen⟩ e (x.2 ⟨t, hgen⟩ e)).2
    refine ⟨(edgeChoiceToPair hA ⟨t, hgen⟩ e (x.2 ⟨t, hgen⟩ e)).1, ⟨⟨⟨t, hgen⟩, e, rfl⟩, ?_⟩, ?_⟩
    · rcases Sym2.eq_iff.mp he_eq with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · exact ⟨p, hc1.symm ▸ hp, q, hc2.symm ▸ hq, hbq⟩
      · exact ⟨q, hc1.symm ▸ hq, p, hc2.symm ▸ hp, hbq.trans Sym2.eq_swap⟩
    · rintro b ⟨⟨t', e', rfl⟩, u', hu', v', hv', hb_eq⟩
      have hcross_t : IsCrossCompPair hA (edgeChoiceToPair hA t' e' (x.2 t' e')).1 t :=
        (isCrossCompPair_def hA _ t).mpr ⟨c₁, c₂, hadj.1, u', hu', v', hv', hb_eq⟩
      have hcross_t' : IsCrossCompPair hA (edgeChoiceToPair hA t' e' (x.2 t' e')).1 t'.1 := by
        obtain ⟨b₁, b₂, _, hne_b, x₁, hx₁, x₂, hx₂, hbx⟩ :=
          (edgeChoiceToPair hA t' e' (x.2 t' e')).2
        exact (isCrossCompPair_def hA _ t'.1).mpr ⟨b₁, b₂, hne_b, x₁, hx₁, x₂, hx₂, hbx⟩
      have htt' : t' = ⟨t, hgen⟩ := Subtype.ext
        ((isCrossCompPair_spec hA hcross_t').2.1.unique (isCrossCompPair_spec hA hcross_t).2.1)
      subst htt'
      obtain ⟨b₁, b₂, he'_eq, _, x₁, hx₁, x₂, hx₂, hbx⟩ :=
        (edgeChoiceToPair hA ⟨t, hgen⟩ e' (x.2 ⟨t, hgen⟩ e')).2
      have he_eq' : s(b₁, b₂) = s(c₁, c₂) :=
        pairCompGraph_edge_unique hA hx₁ hx₂ hu' hv' (hbx.symm.trans hb_eq)
      have he_sub : e' = e := Subtype.ext (he'_eq.trans he_eq')
      subst he_sub
      rfl

/-- Bijection between `AllMarkovChoices hA` and
`{B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B}`, showing that `allMarkovBasis`
enumerates every minimal Markov basis without duplication. -/
noncomputable def allMarkovEquiv (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    AllMarkovChoices hA ≃ {B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B} where
  toFun x := ⟨allMarkovBasis hA x, isMinimalMarkovBasis_allMarkovBasis hA x⟩
  invFun B := by
    classical
    have hspec := (isMinimalMarkovBasis_iff_fiber_trees hA).mp B.2
    let T : ComponentTreeFamily hA := fun t ↦
      ⟨pairCompGraph hA B.1 t.1, mem_spanningTreeFinset_top_iff.mpr
        (hspec.2.1 t.1 ((mem_generatingFiberFinset_iff hA).mp t.2).1)⟩
    refine ⟨T, fun t e ↦ ?_⟩
    have hex : ∃ b, b ∈ B.1 ∧ ∃ c₁ c₂ : FiberComp hA t.1, e.1 = s(c₁, c₂) ∧ c₁ ≠ c₂ ∧
        ∃ u ∈ componentVertFinset hA t.1 c₁.1, ∃ v ∈ componentVertFinset hA t.1 c₂.1,
          b = s(u, v) := by
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ c₁ c₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₀
        obtain ⟨hne, u, hu, v, hv, huv⟩ := he₀
        exact ⟨s(u, v), huv, c₁, c₂, rfl, hne, u, hu, v, hv, rfl⟩
    exact (allMarkovEdgeChoiceEquivEdgeChoice hA t e).symm ⟨hex.choose, hex.choose_spec.2⟩
  left_inv x := by
    classical
    rcases x with ⟨T, f⟩
    have htree_eq : ∀ t : GenFiber hA, pairCompGraph hA (allMarkovBasis hA ⟨T, f⟩) t.1 = (T t).1 :=
      fun t ↦ by
        have hgr := allMarkovBasis_pairCompGraph_eq hA ⟨T, f⟩
          ((mem_generatingFiberFinset_iff hA).mp t.2).1
        split_ifs at hgr with hmem
        · exact hgr
        · exact (hmem t.2).elim
    have hT_eq : (fun t : GenFiber hA ↦
        (⟨pairCompGraph hA (allMarkovBasis hA ⟨T, f⟩) t.1,
          mem_spanningTreeFinset_top_iff.mpr
            (((isMinimalMarkovBasis_iff_fiber_trees hA).mp
              (isMinimalMarkovBasis_allMarkovBasis (k := k) hA ⟨T, f⟩)).2.1 t.1
                ((mem_generatingFiberFinset_iff hA).mp t.2).1)⟩ :
          spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)))) = T := by
      funext t
      exact Subtype.ext (htree_eq t)
    refine Sigma.ext hT_eq ?_
    have haux : ∀ (T' : ComponentTreeFamily hA) (hT' : T' = T)
        (g : ∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T' t).1),
        (∀ t : GenFiber hA, ∀ (e' : (T' t).1.edgeSet) (e : (T t).1.edgeSet),
          e'.1 = e.1 → g t e' ≍ f t e) →
        g ≍ f := by
      rintro _ rfl g hg
      refine heq_of_eq (funext fun t ↦ funext fun e ↦ eq_of_heq (hg t e e rfl))
    refine haux _ hT_eq _ fun t e' e he'e ↦ ?_
    dsimp only
    have hex : ∃ b, b ∈ allMarkovBasis hA ⟨T, f⟩ ∧ ∃ c₁ c₂ : FiberComp hA t.1,
        e'.1 = s(c₁, c₂) ∧ c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t.1 c₁.1,
        ∃ v ∈ componentVertFinset hA t.1 c₂.1, b = s(u, v) := by
      rcases e' with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ c₁ c₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₀
        obtain ⟨hne, u, hu, v, hv, huv⟩ := he₀
        exact ⟨s(u, v), huv, c₁, c₂, rfl, hne, u, hu, v, hv, rfl⟩
    have hspec := (isMinimalMarkovBasis_iff_fiber_trees hA).mp
      (isMinimalMarkovBasis_allMarkovBasis (k := k) hA ⟨T, f⟩)
    obtain ⟨b_mem, a₁, a₂, he_eq, _, u, hu, v, hv, hb_eq⟩ := hex.choose_spec
    have hadj_a : (pairCompGraph hA (allMarkovBasis hA ⟨T, f⟩) t.1).Adj a₁ a₂ := by
      rw [← SimpleGraph.mem_edgeSet, ← he_eq]
      exact e'.2
    have huniq_a := hspec.2.2 t.1 ((mem_generatingFiberFinset_iff hA).mp t.2).1 a₁ a₂ hadj_a
    have h1 : hex.choose = huniq_a.choose :=
      huniq_a.choose_spec.2 hex.choose ⟨b_mem, u, hu, v, hv, hb_eq⟩
    obtain ⟨c₁, c₂, he''_eq, _, p, hp, q, hq, hfpq⟩ :=
      (edgeChoiceToPair hA t e (f t e)).2
    have h2 : (edgeChoiceToPair hA t e (f t e)).1 = huniq_a.choose := by
      have he12 : s(a₁, a₂) = s(c₁, c₂) := he_eq.symm.trans (he'e.trans he''_eq)
      rcases Sym2.eq_iff.mp he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huniq_a.choose_spec.2 _ ⟨⟨t, e, rfl⟩, p, hp, q, hq, hfpq⟩
      · exact huniq_a.choose_spec.2 _ ⟨⟨t, e, rfl⟩, q, hq, p, hp, hfpq.trans Sym2.eq_swap⟩
    have hfun : ∀ (T' : SimpleGraph (FiberComp hA t.1)) (hT' : T' = (T t).1)
        (a' : T'.edgeSet) (a : (T t).1.edgeSet) (haa : a'.1 = a.1)
        (x' : AllMarkovEdgeChoice hA t a'.1),
        x'.1 = (edgeChoiceToPair hA t a (f t a)).1 →
        (allMarkovEdgeChoiceEquivEdgeChoice hA t a').symm x' ≍ f t a := by
      rintro _ rfl ⟨_, _⟩ ⟨_, _⟩ rfl x' hx'
      have hx_eq : x' = edgeChoiceToPair hA t _ (f t _) := Subtype.ext hx'
      rw [hx_eq]
      exact heq_of_eq ((allMarkovEdgeChoiceEquivEdgeChoice hA t _).left_inv (f t _))
    exact hfun _ (htree_eq t) e' e he'e ⟨hex.choose, hex.choose_spec.2⟩ (h1.trans h2.symm)
  right_inv B := by
    classical
    apply Subtype.ext
    ext b
    rw [mem_allMarkovBasis_iff]
    have hspec := (isMinimalMarkovBasis_iff_fiber_trees hA).mp B.2
    constructor
    · rintro ⟨t, e, rfl⟩
      dsimp only
      set hex : ∃ b, b ∈ B.1 ∧ ∃ c₁ c₂ : FiberComp hA t.1, e.1 = s(c₁, c₂) ∧ c₁ ≠ c₂ ∧
          ∃ u ∈ componentVertFinset hA t.1 c₁.1, ∃ v ∈ componentVertFinset hA t.1 c₂.1,
            b = s(u, v) := by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ c₁ c₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₀
          obtain ⟨hne, u, hu, v, hv, huv⟩ := he₀
          exact ⟨s(u, v), huv, c₁, c₂, rfl, hne, u, hu, v, hv, rfl⟩
      have happ : (edgeChoiceToPair hA t e ((allMarkovEdgeChoiceEquivEdgeChoice hA t e).symm
          ⟨hex.choose, hex.choose_spec.2⟩)).1 = hex.choose :=
        congrArg Subtype.val ((allMarkovEdgeChoiceEquivEdgeChoice hA t e).apply_symm_apply
          ⟨hex.choose, hex.choose_spec.2⟩)
      rw [happ]
      exact hex.choose_spec.1
    · intro hbB
      obtain ⟨t, ht_semi, hcross⟩ := hspec.1 b hbB
      obtain ⟨c₁, c₂, hne, u, hu, v, hv, hb_eq⟩ := (isCrossCompPair_def hA b t).mp hcross
      have hgen : t ∈ generatingFiberFinset hA := by
        rw [mem_generatingFiberFinset_iff]
        refine ⟨ht_semi, fun hconn ↦ hne ?_⟩
        obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
        obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
        exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
          (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))
      have hadj : (pairCompGraph hA B.1 t).Adj c₁ c₂ := ⟨hne, u, hu, v, hv, hb_eq ▸ hbB⟩
      let e : (pairCompGraph hA B.1 t).edgeSet :=
        ⟨s(c₁, c₂), (pairCompGraph hA B.1 t).mem_edgeSet.mpr hadj⟩
      refine ⟨⟨t, hgen⟩, e, ?_⟩
      dsimp only
      set hex : ∃ b', b' ∈ B.1 ∧ ∃ a₁ a₂ : FiberComp hA t, e.1 = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
          ∃ p ∈ componentVertFinset hA t a₁.1, ∃ q ∈ componentVertFinset hA t a₂.1,
            b' = s(p, q) := ⟨b, hbB, c₁, c₂, rfl, hne, u, hu, v, hv, hb_eq⟩
      have happ : (edgeChoiceToPair hA ⟨t, hgen⟩ e
          ((allMarkovEdgeChoiceEquivEdgeChoice hA ⟨t, hgen⟩ e).symm
            ⟨hex.choose, hex.choose_spec.2⟩)).1 = hex.choose :=
        congrArg Subtype.val ((allMarkovEdgeChoiceEquivEdgeChoice hA ⟨t, hgen⟩ e).apply_symm_apply
          ⟨hex.choose, hex.choose_spec.2⟩)
      rw [happ]
      obtain ⟨hb'_mem, a₁, a₂, he_eq, _, p, hp, q, hq, hb'_eq⟩ := hex.choose_spec
      have huniq_c := hspec.2.2 t ht_semi c₁ c₂ hadj
      have h1 : b = huniq_c.choose := huniq_c.choose_spec.2 b ⟨hbB, u, hu, v, hv, hb_eq⟩
      have h2 : hex.choose = huniq_c.choose := by
        rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huniq_c.choose_spec.2 _ ⟨hb'_mem, p, hp, q, hq, hb'_eq⟩
        · exact huniq_c.choose_spec.2 _ ⟨hb'_mem, q, hq, p, hp, hb'_eq.trans Sym2.eq_swap⟩
      exact h2.trans h1.symm

/-- The generating-fiber factor in the counting formula for minimal Markov bases
(Charalambous--Katsabekis--Thoma; `countMarkov`):
$\lvert\mathcal{F}_t\rvert^{n_t - 2} \prod_{c \in \pi_0(G_t)} \lvert c\rvert$,
where $n_t = \lvert \pi_0(G_t)\rvert \ge 2$ and $\lvert\mathcal{F}_t\rvert = \sum_c \lvert c\rvert$.
-/
@[expose] noncomputable def fiberMarkovFactor {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) : ℕ :=
  (fiberFinset hA t).card ^ (Fintype.card (FiberComp hA t) - 2) *
    ∏ c : FiberComp hA t, (componentVertFinset hA t c.1).card

/-- Explicit unfolding of `fiberMarkovFactor`. -/
theorem fiberMarkovFactor_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ) :
    fiberMarkovFactor hA t = (fiberFinset hA t).card ^ (Fintype.card (FiberComp hA t) - 2) *
      ∏ c : FiberComp hA t, (componentVertFinset hA t c.1).card :=
  rfl

/-- The total number of minimal Markov bases of `A` (`countMarkov`):
$\prod_{t \in \mathrm{generatingFibers}(A)} \lvert\mathcal{F}_t\rvert^{n_t - 2}
\prod_{c \in \pi_0(G_t)} \lvert c\rvert$. -/
@[expose] noncomputable def countMarkov {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : ℕ :=
  ∏ t ∈ generatingFiberFinset hA, fiberMarkovFactor hA t

/-- Explicit unfolding of `countMarkov`. -/
theorem countMarkov_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    countMarkov hA = ∏ t ∈ generatingFiberFinset hA, fiberMarkovFactor hA t :=
  rfl

/-- For every generating fiber `t`, the number of spanning-tree-and-representative choices on
`FiberComp hA t.1` equals `fiberMarkovFactor hA t.1`. -/
theorem natCard_fiberChoices_eq_fiberMarkovFactor {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : GenFiber hA) :
    Nat.card (Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
      TreeEdgeChoices (FiberCompVert hA t.1) T.1) = fiberMarkovFactor hA t.1 := by
  classical
  have h2 : 2 ≤ Fintype.card (FiberComp hA t.1) :=
    two_le_card_fiberComp_of_mem_generatingFiberFinset hA t.2
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Finset.sum_coe_sort (spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)))
    (fun T ↦ Fintype.card (TreeEdgeChoices (FiberCompVert hA t.1) T))]
  have hsum_eq :
      ∑ T ∈ spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
        Fintype.card (TreeEdgeChoices (FiberCompVert hA t.1) T) =
      ∑ T ∈ spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
        Nat.card (TreeEdgeChoices (FiberCompVert hA t.1) T) :=
    Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
  rw [hsum_eq, sum_spanningTreeFinset_card_treeEdgeChoices (FiberCompVert hA t.1) h2]
  have hsum_w : ∑ c : FiberComp hA t.1, Fintype.card (FiberCompVert hA t.1 c) =
      (fiberFinset hA t.1).card := by
    rw [← sum_card_componentVertFinset_eq_card_fiberFinset hA t.1]
    simp_rw [Fintype.card_coe]
    exact Finset.sum_coe_sort (componentFinset hA t.1) fun c ↦ (componentVertFinset hA t.1 c).card
  rw [hsum_w, mul_comm, fiberMarkovFactor_def]
  simp_rw [Fintype.card_coe]

/-- **Exact counting formula for minimal Markov bases** (Charalambous--Katsabekis--Thoma,
`countMarkov`): over any nontrivial commutative ring `k`, there are finitely many minimal Markov
bases of `A`, and their cardinality equals `countMarkov hA`. -/
theorem natCard_minimalMarkovBases_eq_countMarkov (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Finite {B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B} ∧
      Nat.card {B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B} = countMarkov hA := by
  classical
  let F : Type _ :=
    ∀ t : GenFiber hA, Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
      TreeEdgeChoices (FiberCompVert hA t.1) T.1
  let e_split : AllMarkovChoices hA ≃ F :=
    { toFun := fun ⟨T, f⟩ t ↦ ⟨T t, f t⟩
      invFun := fun g ↦ ⟨fun t ↦ (g t).1, fun t ↦ (g t).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_F : Finite F := Pi.finite
  have hfin_B : Finite {B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B} :=
    Finite.of_equiv F (e_split.symm.trans (allMarkovEquiv k hA))
  refine ⟨hfin_B, ?_⟩
  rw [← Nat.card_congr (allMarkovEquiv k hA), Nat.card_congr e_split, Nat.card_pi]
  simp_rw [natCard_fiberChoices_eq_fiberMarkovFactor hA]
  rw [countMarkov_def]
  exact Finset.prod_coe_sort (generatingFiberFinset hA) (fiberMarkovFactor hA)

/-- Every configuration matrix has finitely many minimal Markov bases. -/
theorem finite_minimalMarkovBases (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    {B : Set (Sym2 (ι →₀ ℕ)) | IsMinimalMarkovBasis k A B}.Finite :=
  (natCard_minimalMarkovBases_eq_countMarkov k hA).1

/-- The finite set of all minimal Markov bases of `A` (as finite sets of toric pairs). -/
@[expose] noncomputable def minimalMarkovBasesFinset (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : Finset (Set (Sym2 (ι →₀ ℕ))) :=
  (finite_minimalMarkovBases k hA).toFinset

/-- Explicit unfolding of `minimalMarkovBasesFinset`. -/
theorem minimalMarkovBasesFinset_def (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    minimalMarkovBasesFinset k hA = (finite_minimalMarkovBases k hA).toFinset :=
  rfl

/-- Membership in `minimalMarkovBasesFinset k hA` holds iff `IsMinimalMarkovBasis k A B`. -/
@[simp]
theorem mem_minimalMarkovBasesFinset_iff (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))} :
    B ∈ minimalMarkovBasesFinset k hA ↔ IsMinimalMarkovBasis k A B := by
  rw [minimalMarkovBasesFinset_def, Set.Finite.mem_toFinset]
  rfl

/-- The cardinality of `minimalMarkovBasesFinset k hA` equals `countMarkov hA`. -/
theorem card_minimalMarkovBasesFinset (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (minimalMarkovBasesFinset k hA).card = countMarkov hA := by
  rw [minimalMarkovBasesFinset_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    ← Nat.card_coe_set_eq]
  exact (natCard_minimalMarkovBases_eq_countMarkov k hA).2

end AllMarkovCounting

/-! ### 2. Algorithm 2 (`universalMarkov`) and Indispensable Pairs -/

section UniversalAndIndispensable

variable {κ ι : Type*} [Fintype ι]

/-- Combinatorial characterization of the indispensable set of `A`:
a pair `b = s(u, v)` belongs to `toricIndispensableSet hA` iff for some generating fiber
`t ∈ generatingFiberFinset hA`, the fiber `fiberFinset hA t` has exactly two elements `u ≠ v`
(whose `fiberGraph A t` connected components are singletons `{u}` and `{v}`). -/
@[expose] def toricIndispensableSet {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Set (Sym2 (ι →₀ ℕ)) :=
  {b | ∃ t ∈ generatingFiberFinset hA, (fiberFinset hA t).card = 2 ∧
    ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v ∧ b = s(u, v)}

/-- Explicit unfolding of `toricIndispensableSet`. -/
theorem toricIndispensableSet_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    toricIndispensableSet hA =
      {b | ∃ t ∈ generatingFiberFinset hA, (fiberFinset hA t).card = 2 ∧
        ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v ∧ b = s(u, v)} :=
  rfl

/-- Membership characterization for `toricIndispensableSet hA`. -/
@[simp, grind =]
theorem mem_toricIndispensableSet_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {b : Sym2 (ι →₀ ℕ)} :
    b ∈ toricIndispensableSet hA ↔
      ∃ t ∈ generatingFiberFinset hA, (fiberFinset hA t).card = 2 ∧
        ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v ∧ b = s(u, v) :=
  Iff.rfl

private lemma exists_crossCompPair_of_two_comps {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} (_ : Fintype.card (FiberComp hA t) = 2)
    {u v : ι →₀ ℕ} (hu : u ∈ fiberFinset hA t) (hv : v ∈ fiberFinset hA t)
    (hdiff :
      (fiberGraph A t).connectedComponentMk
        ⟨u, mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hu)⟩ ≠
      (fiberGraph A t).connectedComponentMk
        ⟨v, mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hv)⟩) :
    ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧ u ∈ componentVertFinset hA t c₁.1 ∧
      v ∈ componentVertFinset hA t c₂.1 := by
  have hu' : u ∈ fiberSet A t := mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hu)
  have hv' : v ∈ fiberSet A t := mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hv)
  let c₁ : FiberComp hA t :=
    ⟨(fiberGraph A t).connectedComponentMk ⟨u, hu'⟩, mem_componentFinset hA t _⟩
  let c₂ : FiberComp hA t :=
    ⟨(fiberGraph A t).connectedComponentMk ⟨v, hv'⟩, mem_componentFinset hA t _⟩
  refine ⟨c₁, c₂, fun h ↦ hdiff (congrArg Subtype.val h),
    (mem_componentVertFinset_iff hA t c₁.1 u).mpr ⟨hu', rfl⟩,
    (mem_componentVertFinset_iff hA t c₂.1 v).mpr ⟨hv', rfl⟩⟩

private lemma two_card_fiberFinset_of_two_comps_and_indisp {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) {t : κ → ℤ} (_ht : t ∈ generatingFiberFinset hA)
    (h2 : Fintype.card (FiberComp hA t) = 2)
    (hsingle : ∀ c : FiberComp hA t, (componentVertFinset hA t c.1).card = 1) :
    (fiberFinset hA t).card = 2 := by
  rw [← sum_card_componentVertFinset_eq_card_fiberFinset hA t,
    ← Finset.sum_coe_sort (componentFinset hA t) fun c ↦ (componentVertFinset hA t c).card]
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, h2]

/-- Overrides the spanning tree and edge-choice function of an `allMarkov` tuple `x` at a
single generating fiber `t₀ : GenFiber hA`, returning the updated dependent pair at `s`. -/
private noncomputable def overridePair {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) (t₀ : GenFiber hA)
    (T₀ : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)))
    (f₀ : TreeEdgeChoices (FiberCompVert hA t₀.1) T₀.1) (s : GenFiber hA) :
    Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA s.1)),
      TreeEdgeChoices (FiberCompVert hA s.1) T.1 :=
  match decEq s t₀ with
  | isTrue rfl => ⟨T₀, f₀⟩
  | isFalse _ => ⟨x.1 s, x.2 s⟩

private lemma overridePair_self {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) (t₀ : GenFiber hA)
    (T₀ : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)))
    (f₀ : TreeEdgeChoices (FiberCompVert hA t₀.1) T₀.1) :
    overridePair hA x t₀ T₀ f₀ t₀ = ⟨T₀, f₀⟩ := by
  dsimp only [overridePair]
  cases decEq t₀ t₀ with
  | isTrue h => rfl
  | isFalse h => exact (h rfl).elim

private noncomputable def overrideAllMarkovChoices {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) (t₀ : GenFiber hA)
    (T₀ : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)))
    (f₀ : TreeEdgeChoices (FiberCompVert hA t₀.1) T₀.1) : AllMarkovChoices hA :=
  ⟨fun s ↦ (overridePair hA x t₀ T₀ f₀ s).1, fun s ↦ (overridePair hA x t₀ T₀ f₀ s).2⟩

private lemma overrideAllMarkovChoices_tree_self {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) (t₀ : GenFiber hA)
    (T₀ : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)))
    (f₀ : TreeEdgeChoices (FiberCompVert hA t₀.1) T₀.1) :
    ((overrideAllMarkovChoices hA x t₀ T₀ f₀).1 t₀).1 = T₀.1 :=
  congrArg (fun p ↦ p.1.1) (overridePair_self hA x t₀ T₀ f₀)

private lemma overrideAllMarkovChoices_eval_self {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) (t₀ : GenFiber hA)
    (T₀ : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)))
    (f₀ : TreeEdgeChoices (FiberCompVert hA t₀.1) T₀.1)
    {c₁ c₂ : FiberComp hA t₀.1} (hadj : T₀.1.Adj c₁ c₂) :
    (edgeChoiceToPair hA t₀
      ⟨s(c₁, c₂), by
        rw [overrideAllMarkovChoices_tree_self hA x t₀ T₀ f₀, T₀.1.mem_edgeSet]
        exact hadj⟩
      ((overrideAllMarkovChoices hA x t₀ T₀ f₀).2 t₀
        ⟨s(c₁, c₂), by
          rw [overrideAllMarkovChoices_tree_self hA x t₀ T₀ f₀, T₀.1.mem_edgeSet]
          exact hadj⟩)).1 =
      (edgeChoiceToPair hA t₀ ⟨s(c₁, c₂), T₀.1.mem_edgeSet.mpr hadj⟩
        (f₀ ⟨s(c₁, c₂), T₀.1.mem_edgeSet.mpr hadj⟩)).1 := by
  have haux : ∀ (p : Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀.1)),
      TreeEdgeChoices (FiberCompVert hA t₀.1) T.1) (hp : p = ⟨T₀, f₀⟩),
      (edgeChoiceToPair hA t₀
        ⟨s(c₁, c₂), by
          rw [congrArg (fun q ↦ q.1.1) hp, T₀.1.mem_edgeSet]
          exact hadj⟩
        (p.2 ⟨s(c₁, c₂), by
          rw [congrArg (fun q ↦ q.1.1) hp, T₀.1.mem_edgeSet]
          exact hadj⟩)).1 =
      (edgeChoiceToPair hA t₀ ⟨s(c₁, c₂), T₀.1.mem_edgeSet.mpr hadj⟩
        (f₀ ⟨s(c₁, c₂), T₀.1.mem_edgeSet.mpr hadj⟩)).1 := by
    rintro _ rfl
    rfl
  exact haux (overridePair hA x t₀ T₀ f₀ t₀) (overridePair_self hA x t₀ T₀ f₀)

/-- **Characterization of the indispensable set** (Charalambous--Katsabekis--Thoma): over any
nontrivial commutative ring `k`, `b ∈ indispensableSet k A` iff `b` connects the two vertices of a
2-element generating fiber `t` whose two `fiberGraph A t` components are both singletons
(equivalently `Fintype.card (FiberComp hA t) = 2` and `(fiberFinset hA t).card = 2`). -/
theorem mem_indispensableSet_iff_two_singleton_fiber {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (b : Sym2 (ι →₀ ℕ)) :
    b ∈ indispensableSet k A ↔
      ∃ t ∈ generatingFiberFinset hA,
        Fintype.card (FiberComp hA t) = 2 ∧ (fiberFinset hA t).card = 2 ∧
          ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v ∧ b = s(u, v) := by
  classical
  constructor
  · intro hb
    rw [mem_indispensableSet_iff] at hb
    obtain ⟨B₀, hmin₀⟩ := exists_isMinimalMarkovBasis k A
    have hb₀ : b ∈ B₀ := hb B₀ hmin₀
    have hspec₀ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin₀
    obtain ⟨t, ht_semi, hcross⟩ := hspec₀.1 b hb₀
    obtain ⟨c₁, c₂, hne, u, hu, v, hv, hb_eq⟩ := (isCrossCompPair_def hA b t).mp hcross
    have hgen : t ∈ generatingFiberFinset hA := by
      rw [mem_generatingFiberFinset_iff]
      refine ⟨ht_semi, fun hconn ↦ hne ?_⟩
      obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
      obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
      exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
        (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))
    have hcard_ge2 : 2 ≤ Fintype.card (FiberComp hA t) :=
      two_le_card_fiberComp_of_mem_generatingFiberFinset hA hgen
    have hcard_eq2 : Fintype.card (FiberComp hA t) = 2 := by
      by_contra hne2
      have hge3 : 3 ≤ Fintype.card (FiberComp hA t) := by omega
      let x₀ := (allMarkovEquiv k hA).symm ⟨B₀, hmin₀⟩
      obtain ⟨T', hT'mem, hnot_edge⟩ :=
        exists_mem_spanningTreeFinset_top_notMem_edgeSet hge3 s(c₁, c₂)
      let f_t : TreeEdgeChoices (FiberCompVert hA t) T' := fun _ c ↦
        ⟨(nonempty_componentVertFinset hA t c.1.1).choose,
         (nonempty_componentVertFinset hA t c.1.1).choose_spec⟩
      let x₁ := overrideAllMarkovChoices hA x₀ ⟨t, hgen⟩ ⟨T', hT'mem⟩ f_t
      have hb₁ : b ∈ allMarkovBasis hA x₁ :=
        hb (allMarkovBasis hA x₁) (isMinimalMarkovBasis_allMarkovBasis hA x₁)
      obtain ⟨s, e₁, hbe₁⟩ := (mem_allMarkovBasis_iff hA x₁ b).mp hb₁
      obtain ⟨a₁, a₂, he₁, _, p, hp, q, hq, hbpq⟩ := (edgeChoiceToPair hA s e₁ (x₁.2 s e₁)).2
      have hcross_b_t : IsCrossCompPair hA b t :=
        (isCrossCompPair_def hA b t).mpr ⟨c₁, c₂, hne, u, hu, v, hv, hb_eq⟩
      have hhadj_e₁ : (x₁.1 s).1.Adj a₁ a₂ := by
        rw [← (x₁.1 s).1.mem_edgeSet, ← he₁]
        exact e₁.2
      have hcross_b_s : IsCrossCompPair hA b s.1 :=
        (isCrossCompPair_def hA b s.1).mpr ⟨a₁, a₂, (x₁.1 s).1.ne_of_adj hhadj_e₁,
          p, hp, q, hq, hbe₁.symm.trans hbpq⟩
      have hs_eq : s = ⟨t, hgen⟩ := Subtype.ext
        ((isCrossCompPair_spec hA hcross_b_s).2.1.unique (isCrossCompPair_spec hA hcross_b_t).2.1)
      subst hs_eq
      have he_eq : s(a₁, a₂) = s(c₁, c₂) :=
        pairCompGraph_edge_unique hA hp hq hu hv ((hbe₁.symm.trans hbpq).symm.trans hb_eq)
      have he_in_T₁ : s(c₁, c₂) ∈ (x₁.1 ⟨t, hgen⟩).1.edgeSet := by
        rw [← he_eq, ← he₁]
        exact e₁.2
      rw [overrideAllMarkovChoices_tree_self] at he_in_T₁
      exact hnot_edge he_in_T₁
    have hsingle : ∀ c : FiberComp hA t, (componentVertFinset hA t c.1).card = 1 := by
      intro c
      have hpos : 0 < (componentVertFinset hA t c.1).card :=
        Finset.card_pos.mpr (nonempty_componentVertFinset hA t c.1)
      by_contra hne1
      have hge2 : 2 ≤ (componentVertFinset hA t c.1).card := by omega
      obtain ⟨u', hu', v', hv', huv'⟩ := Finset.one_lt_card.mp hge2
      have hother_ne : ∃ d : FiberComp hA t, d ≠ c := by
        have hnt : Nontrivial (FiberComp hA t) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne (FiberComp hA t)
        by_cases hxc : x = c
        · exact ⟨y, fun hy ↦ hxy (hxc.trans hy.symm)⟩
        · exact ⟨x, hxc⟩
      obtain ⟨d, hdc⟩ := hother_ne
      have hsub_t : ∀ x : FiberComp hA t, x = c ∨ x = d := by
        intro x
        have hcard_univ : ({c, d} : Finset (FiberComp hA t)).card = 2 := Finset.card_pair hdc.symm
        have hsub_eq : ({c, d} : Finset (FiberComp hA t)) = Finset.univ :=
          Finset.eq_univ_of_card _ (hcard_univ.trans hcard_eq2.symm)
        have hx : x ∈ ({c, d} : Finset (FiberComp hA t)) := hsub_eq ▸ Finset.mem_univ x
        simpa using hx
      let x₀ := (allMarkovEquiv k hA).symm ⟨B₀, hmin₀⟩
      let f_w : FiberCompVert hA t c → TreeEdgeChoices (FiberCompVert hA t) (starTree c) :=
        fun w _ c' ↦
          if hcc' : c'.1 = c then ⟨w.1, hcc'.symm ▸ w.2⟩
          else ⟨(nonempty_componentVertFinset hA t c'.1.1).choose,
            (nonempty_componentVertFinset hA t c'.1.1).choose_spec⟩
      let x_w : FiberCompVert hA t c → AllMarkovChoices hA := fun w ↦
        overrideAllMarkovChoices hA x₀ ⟨t, hgen⟩
          ⟨starTree c, mem_spanningTreeFinset_top_starTree c⟩ (f_w w)
      have hb_w : ∀ w : FiberCompVert hA t c, b ∈ allMarkovBasis hA (x_w w) := fun w ↦
        hb (allMarkovBasis hA (x_w w)) (isMinimalMarkovBasis_allMarkovBasis hA (x_w w))
      have hmem_c : ∀ w : FiberCompVert hA t c, ∃ q ∈ componentVertFinset hA t d.1,
          b = s(w.1, q) := by
        intro w
        obtain ⟨s, e₁, hbe₁⟩ := (mem_allMarkovBasis_iff hA (x_w w) b).mp (hb_w w)
        obtain ⟨a₁, a₂, he₁, _, p, hp, q, hq, hbpq⟩ :=
          (edgeChoiceToPair hA s e₁ ((x_w w).2 s e₁)).2
        have hcross_b_t : IsCrossCompPair hA b t :=
          (isCrossCompPair_def hA b t).mpr ⟨c₁, c₂, hne, u, hu, v, hv, hb_eq⟩
        have hhadj_e₁ : ((x_w w).1 s).1.Adj a₁ a₂ := by
          rw [← ((x_w w).1 s).1.mem_edgeSet, ← he₁]
          exact e₁.2
        have hcross_b_s : IsCrossCompPair hA b s.1 :=
          (isCrossCompPair_def hA b s.1).mpr ⟨a₁, a₂, ((x_w w).1 s).1.ne_of_adj hhadj_e₁,
            p, hp, q, hq, hbe₁.symm.trans hbpq⟩
        have hs_eq : s = ⟨t, hgen⟩ := Subtype.ext
          ((isCrossCompPair_spec hA hcross_b_s).2.1.unique (isCrossCompPair_spec hA hcross_b_t).2.1)
        subst hs_eq
        have he_sub_star : e₁.1 ∈ (starTree c).edgeSet := by
          have htree := overrideAllMarkovChoices_tree_self hA x₀ ⟨t, hgen⟩
            ⟨starTree c, mem_spanningTreeFinset_top_starTree c⟩ (f_w w)
          change ((x_w w).1 ⟨t, hgen⟩).1 = starTree c at htree
          rw [← htree]
          exact e₁.2
        have hc_mem_e₁ : c ∈ e₁.1 := by
          have hadj_star : (starTree c).Adj a₁ a₂ := by
            rw [← (starTree c).mem_edgeSet, ← he₁]
            exact he_sub_star
          rw [he₁]
          by_contra hc_nmem
          have ha1 : a₁ ≠ c := fun h ↦ hc_nmem (h ▸ Sym2.mem_mk_left _ _)
          have ha2 : a₂ ≠ c := fun h ↦ hc_nmem (h ▸ Sym2.mem_mk_right _ _)
          exact not_adj_starTree_of_ne ha1 ha2 hadj_star
        have hother_d : Sym2.Mem.other hc_mem_e₁ = d := by
          have hne_o : Sym2.Mem.other hc_mem_e₁ ≠ c :=
            (Sym2.other_ne ((starTree c).not_isDiag_of_mem_edgeSet he_sub_star) hc_mem_e₁)
          rcases hsub_t (Sym2.Mem.other hc_mem_e₁) with h | h
          · exact (hne_o h).elim
          · exact h
        have hadj_cd : (starTree c).Adj c d := by
          have he_eq_cd' : e₁.1 = s(c, d) :=
            (Sym2.other_spec hc_mem_e₁).symm.trans (by rw [hother_d])
          rw [← (starTree c).mem_edgeSet, ← he_eq_cd']
          exact he_sub_star
        have he_eq_cd : e₁.1 = s(c, d) := (Sym2.other_spec hc_mem_e₁).symm.trans (by rw [hother_d])
        have he₁_sub_eq :
            e₁ = ⟨s(c, d), by
              rw [overrideAllMarkovChoices_tree_self, (starTree c).mem_edgeSet]
              exact hadj_cd⟩ := Subtype.ext he_eq_cd
        rw [he₁_sub_eq] at hbe₁
        rw [overrideAllMarkovChoices_eval_self hA x₀ ⟨t, hgen⟩
          ⟨starTree c, mem_spanningTreeFinset_top_starTree c⟩ (f_w w) hadj_cd] at hbe₁
        let e' : (starTree c).edgeSet := ⟨s(c, d), (starTree c).mem_edgeSet.mpr hadj_cd⟩
        have h_f_w_eq : ∀ {z : FiberComp hA t} (hz : z ∈ e'.1),
            z = c → (f_w w e' ⟨z, hz⟩).1 = w.1 := by
          rintro _ _ rfl
          dsimp only [f_w]
          split_ifs with h
          · rfl
          · exact (h rfl).elim
        dsimp only [edgeChoiceToPair] at hbe₁
        set x₁ := e'.1.out.1
        set x₂ := e'.1.out.2
        have hex : s(c, d) = s(x₁, x₂) := (Sym2.mk_fst_out_snd_out e'.1).symm
        rcases Sym2.eq_iff.mp hex with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have h1 : (f_w w e' ⟨x₁, Sym2.out_fst_mem e'.1⟩).1 = w.1 := h_f_w_eq _ hx1.symm
          have hq_mem : (f_w w e' ⟨x₂, Sym2.out_snd_mem e'.1⟩).1 ∈ componentVertFinset hA t d.1 :=
            hx2.symm ▸ (f_w w e' ⟨x₂, Sym2.out_snd_mem e'.1⟩).2
          exact ⟨_, hq_mem, hbe₁.symm.trans (by rw [h1])⟩
        · have h2 : (f_w w e' ⟨x₂, Sym2.out_snd_mem e'.1⟩).1 = w.1 := h_f_w_eq _ hx1.symm
          have hq_mem : (f_w w e' ⟨x₁, Sym2.out_fst_mem e'.1⟩).1 ∈ componentVertFinset hA t d.1 :=
            hx2.symm ▸ (f_w w e' ⟨x₁, Sym2.out_fst_mem e'.1⟩).2
          exact ⟨_, hq_mem, hbe₁.symm.trans (by rw [h2, Sym2.eq_swap])⟩
      obtain ⟨q₁, hq₁, hbu'⟩ := hmem_c ⟨u', hu'⟩
      obtain ⟨q₂, hq₂, hbv'⟩ := hmem_c ⟨v', hv'⟩
      have hsuv_eq : s(u', q₁) = s(v', q₂) := hbu'.symm.trans hbv'
      rcases Sym2.eq_iff.mp hsuv_eq with ⟨huv_eq, _⟩ | ⟨huq2, _⟩
      · exact huv' huv_eq
      · exact Finset.disjoint_left.mp
          (disjoint_componentVertFinset hA t (fun h ↦ hdc (Subtype.ext h).symm))
          hu' (huq2 ▸ hq₂)
    have hcard_fiber : (fiberFinset hA t).card = 2 :=
      two_card_fiberFinset_of_two_comps_and_indisp hA hgen hcard_eq2 hsingle
    have hu_mem : u ∈ fiberFinset hA t := (mem_fiberFinset_iff hA).mpr
      (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₁.1 u).mp hu).1)
    have hv_mem : v ∈ fiberFinset hA t := (mem_fiberFinset_iff hA).mpr
      (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₂.1 v).mp hv).1)
    have huv_ne : u ≠ v := fun h ↦ hne (by
      have hu_c2 : u ∈ componentVertFinset hA t c₂.1 := h ▸ hv
      exact Subtype.ext (by
        by_contra hne'
        exact Finset.disjoint_left.mp (disjoint_componentVertFinset hA t hne') hu hu_c2))
    exact ⟨t, hgen, hcard_eq2, hcard_fiber, u, hu_mem, v, hv_mem, huv_ne, hb_eq⟩
  · rintro ⟨t, ht_gen, _, hcard_fiber, u, hu, v, hv, huv_ne, rfl⟩
    rw [mem_indispensableSet_iff]
    intro B hmin
    have hspec := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
    have hsub_eq : ({u, v} : Finset (ι →₀ ℕ)) = fiberFinset hA t :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
        (by rw [Finset.card_pair huv_ne, hcard_fiber])
    have hpair_B := generatingFiberFinset_subset_of_isMarkovBasis hA
      (isMinimalMarkovBasis_iff.mp hmin).1 ht_gen
    obtain ⟨b', hb'B, hdeg'⟩ := hpair_B
    obtain ⟨t', _, hcross'⟩ := hspec.1 b' hb'B
    have htt' : t = t' := hdeg'.unique (isCrossCompPair_spec hA hcross').2.1
    subst htt'
    obtain ⟨a₁, a₂, hne_a, p, hp, q, hq, hb'_eq⟩ := (isCrossCompPair_def hA b' t).mp hcross'
    have hp_mem : p ∈ ({u, v} : Finset (ι →₀ ℕ)) := hsub_eq ▸ (mem_fiberFinset_iff hA).mpr
      (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t a₁.1 p).mp hp).1)
    have hq_mem : q ∈ ({u, v} : Finset (ι →₀ ℕ)) := hsub_eq ▸ (mem_fiberFinset_iff hA).mpr
      (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t a₂.1 q).mp hq).1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
    rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
    · exact (hne_a (Subtype.ext (by
        have hc1 := ((mem_componentVertFinset_iff hA t a₁.1 _).mp hp).2
        have hc2 := ((mem_componentVertFinset_iff hA t a₂.1 _).mp hq).2
        exact hc1.symm.trans hc2))).elim
    · rwa [hb'_eq] at hb'B
    · rw [hb'_eq, Sym2.eq_swap] at hb'B
      exact hb'B
    · exact (hne_a (Subtype.ext (by
        have hc1 := ((mem_componentVertFinset_iff hA t a₁.1 _).mp hp).2
        have hc2 := ((mem_componentVertFinset_iff hA t a₂.1 _).mp hq).2
        exact hc1.symm.trans hc2))).elim

/-- On a 2-component generating fiber, both components are singletons iff `(fiberFinset hA t).card
= 2`. -/
theorem card_fiberFinset_eq_two_of_two_comps {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} (ht : t ∈ generatingFiberFinset hA)
    (h2 : Fintype.card (FiberComp hA t) = 2) :
    (fiberFinset hA t).card = 2 ↔
      ∀ c : FiberComp hA t, (componentVertFinset hA t c.1).card = 1 := by
  classical
  constructor
  · intro hcard c
    have hpos : ∀ d : FiberComp hA t, 1 ≤ (componentVertFinset hA t d.1).card := fun d ↦
      Finset.card_pos.mpr (nonempty_componentVertFinset hA t d.1)
    have hsum : ∑ d : FiberComp hA t, (componentVertFinset hA t d.1).card = 2 := by
      rw [← hcard, ← sum_card_componentVertFinset_eq_card_fiberFinset hA t,
        Finset.sum_coe_sort (componentFinset hA t) fun d ↦ (componentVertFinset hA t d).card]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun d : FiberComp hA t ↦ (componentVertFinset hA t d.1).card) (Finset.mem_univ c)
    have herase_card : (Finset.univ.erase c : Finset (FiberComp hA t)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, h2]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp herase_card
    rw [hd, Finset.sum_singleton] at hsplit
    have hc1 := hpos c
    have hd1 := hpos d
    omega
  · intro hsingle
    exact two_card_fiberFinset_of_two_comps_and_indisp hA ht h2 hsingle

/-- **Correctness of `toricIndispensableSet`** (Charalambous--Katsabekis--Thoma, Corollary 2.10):
over any nontrivial commutative ring `k`, `indispensableSet k A = toricIndispensableSet hA`. -/
theorem indispensableSet_eq_toricIndispensableSet {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    indispensableSet k A = toricIndispensableSet hA := by
  ext b
  rw [mem_indispensableSet_iff_two_singleton_fiber hA, mem_toricIndispensableSet_iff]
  constructor
  · rintro ⟨t, ht, _, hcard, u, hu, v, hv, huv, rfl⟩
    exact ⟨t, ht, hcard, u, hu, v, hv, huv, rfl⟩
  · rintro ⟨t, ht, hcard, u, hu, v, hv, huv, rfl⟩
    have hge2 : 2 ≤ Fintype.card (FiberComp hA t) :=
      two_le_card_fiberComp_of_mem_generatingFiberFinset hA ht
    have hle2 : Fintype.card (FiberComp hA t) ≤ 2 := by
      have hsum : ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card = 2 := by
        rw [← hcard, ← sum_card_componentVertFinset_eq_card_fiberFinset hA t,
          Finset.sum_coe_sort (componentFinset hA t) fun c ↦ (componentVertFinset hA t c).card]
      have hpos : ∀ c : FiberComp hA t, 1 ≤ (componentVertFinset hA t c.1).card := fun c ↦
        Finset.card_pos.mpr (nonempty_componentVertFinset hA t c.1)
      have hle_sum : Fintype.card (FiberComp hA t) ≤
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card := by
        calc Fintype.card (FiberComp hA t)
            = ∑ _ : FiberComp hA t, 1 := by simp
          _ ≤ ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card :=
              Finset.sum_le_sum fun c _ ↦ hpos c
      omega
    exact ⟨t, ht, by omega, hcard, u, hu, v, hv, huv, rfl⟩

/-- Combinatorial characterization of the universal Markov basis (`universalMarkov`): the union of
all cross-component pairs `s(u, v)` over all generating fibers `t ∈ generatingFiberFinset hA`. -/
@[expose] def universalMarkovSet {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Set (Sym2 (ι →₀ ℕ)) :=
  {b | ∃ t ∈ generatingFiberFinset hA, IsCrossCompPair hA b t}

/-- Explicit unfolding of `universalMarkovSet`. -/
theorem mem_universalMarkovSet_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (b : Sym2 (ι →₀ ℕ)) :
    b ∈ universalMarkovSet hA ↔ ∃ t ∈ generatingFiberFinset hA, IsCrossCompPair hA b t :=
  Iff.rfl

/-- **Correctness of `universalMarkov`** (Charalambous--Katsabekis--Thoma): over any
nontrivial commutative ring `k`, `universalMarkovBasis k A = universalMarkovSet hA`, i.e., a
toric pair belongs to some minimal Markov basis iff it connects two distinct connected
components of `fiberGraph A t` for some generating fiber `t`. -/
theorem universalMarkovBasis_eq_universalMarkovSet {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    universalMarkovBasis k A = universalMarkovSet hA := by
  classical
  ext b
  rw [mem_universalMarkovBasis_iff, mem_universalMarkovSet_iff]
  constructor
  · rintro ⟨B, hmin, hbB⟩
    have hspec := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
    obtain ⟨t, ht_semi, hcross⟩ := hspec.1 b hbB
    obtain ⟨c₁, c₂, hne, u, hu, v, hv, _⟩ := (isCrossCompPair_def hA b t).mp hcross
    have hgen : t ∈ generatingFiberFinset hA := by
      rw [mem_generatingFiberFinset_iff]
      refine ⟨ht_semi, fun hconn ↦ hne ?_⟩
      obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
      obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
      exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
        (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))
    exact ⟨t, hgen, hcross⟩
  · rintro ⟨t, ht_gen, hcross⟩
    obtain ⟨c₁, c₂, hne, u, hu, v, hv, hb_eq⟩ := (isCrossCompPair_def hA b t).mp hcross
    obtain ⟨B₀, hmin₀⟩ := exists_isMinimalMarkovBasis k A
    let x₀ := (allMarkovEquiv k hA).symm ⟨B₀, hmin₀⟩
    let f₁_t : TreeEdgeChoices (FiberCompVert hA t) (starTree c₁) := fun _ c' ↦
      if hc₁ : c'.1 = c₁ then ⟨u, hc₁.symm ▸ hu⟩
      else if hc₂ : c'.1 = c₂ then ⟨v, hc₂.symm ▸ hv⟩
      else ⟨(nonempty_componentVertFinset hA t c'.1.1).choose,
        (nonempty_componentVertFinset hA t c'.1.1).choose_spec⟩
    let x₁ := overrideAllMarkovChoices hA x₀ ⟨t, ht_gen⟩
      ⟨starTree c₁, mem_spanningTreeFinset_top_starTree c₁⟩ f₁_t
    refine ⟨allMarkovBasis hA x₁, isMinimalMarkovBasis_allMarkovBasis hA x₁, ?_⟩
    rw [mem_allMarkovBasis_iff]
    have hadj_star : (starTree c₁).Adj c₁ c₂ := (starTree_adj c₁ c₁ c₂).mpr ⟨hne, Or.inl rfl⟩
    have hadj_T : (x₁.1 ⟨t, ht_gen⟩).1.Adj c₁ c₂ := by
      rw [overrideAllMarkovChoices_tree_self]; exact hadj_star
    let e : (x₁.1 ⟨t, ht_gen⟩).1.edgeSet := ⟨s(c₁, c₂), (x₁.1 ⟨t, ht_gen⟩).1.mem_edgeSet.mpr hadj_T⟩
    refine ⟨⟨t, ht_gen⟩, e, ?_⟩
    rw [overrideAllMarkovChoices_eval_self hA x₀ ⟨t, ht_gen⟩
      ⟨starTree c₁, mem_spanningTreeFinset_top_starTree c₁⟩ f₁_t hadj_star]
    let e' : (starTree c₁).edgeSet := ⟨s(c₁, c₂), (starTree c₁).mem_edgeSet.mpr hadj_star⟩
    have hf1_eq1 : ∀ {z : FiberComp hA t} (hz : z ∈ e'.1),
        z = c₁ → (f₁_t e' ⟨z, hz⟩).1 = u := by
      rintro _ _ rfl
      dsimp only [f₁_t]
      split_ifs with h
      · rfl
      · exact (h rfl).elim
    have hf1_eq2 : ∀ {z : FiberComp hA t} (hz : z ∈ e'.1),
        z = c₂ → (f₁_t e' ⟨z, hz⟩).1 = v := by
      rintro _ _ rfl
      dsimp only [f₁_t]
      split_ifs with h₁ h₂
      · exact (hne h₁.symm).elim
      · rfl
      · exact (h₂ rfl).elim
    have hpair : (edgeChoiceToPair hA ⟨t, ht_gen⟩ e' (f₁_t e')).1 = s(u, v) := by
      dsimp only [edgeChoiceToPair]
      set x₁' := e'.1.out.1
      set x₂' := e'.1.out.2
      have hex : e'.1 = s(x₁', x₂') := (Sym2.mk_fst_out_snd_out e'.1).symm
      rcases Sym2.eq_iff.mp hex.symm with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rw [hf1_eq1 _ hx1, hf1_eq2 _ hx2]
      · rw [hf1_eq2 _ hx1, hf1_eq1 _ hx2, Sym2.eq_swap]
    exact hpair.trans hb_eq.symm

/-- Every configuration matrix has a finite universal Markov basis. -/
theorem IsConfigMatrix.finite_universalMarkovBasis {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : (universalMarkovBasis k A).Finite := by
  classical
  rw [universalMarkovBasis_eq_universalMarkovSet hA]
  have hsub : universalMarkovSet hA ⊆
      (generatingFiberFinset hA).biUnion (fun t ↦
        (fiberFinset hA t ×ˢ fiberFinset hA t).image
          fun p : (ι →₀ ℕ) × (ι →₀ ℕ) ↦ s(p.1, p.2)) := by
    intro b hb
    obtain ⟨t, ht, hcross⟩ := (mem_universalMarkovSet_iff hA b).mp hb
    obtain ⟨c₁, c₂, _, u, hu, v, hv, rfl⟩ := (isCrossCompPair_def hA b t).mp hcross
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨t, ht, Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
      ⟨(mem_fiberFinset_iff hA).mpr
          (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₁.1 u).mp hu).1),
       (mem_fiberFinset_iff hA).mpr
          (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₂.1 v).mp hv).1)⟩,
      rfl⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/-- The finite universal Markov basis of `A` as a `Finset (Sym2 (ι →₀ ℕ))`. -/
@[expose] noncomputable def universalMarkovFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Finset (Sym2 (ι →₀ ℕ)) :=
  (hA.finite_universalMarkovBasis (k := ℤ)).toFinset

/-- Explicit unfolding of `universalMarkovFinset`. -/
theorem universalMarkovFinset_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    universalMarkovFinset hA = (hA.finite_universalMarkovBasis (k := ℤ)).toFinset :=
  rfl

/-- Coercion of `universalMarkovFinset hA` equals `universalMarkovBasis k A` for any nontrivial
commutative ring `k`. -/
theorem coe_universalMarkovFinset_eq_universalMarkovBasis {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (universalMarkovFinset hA : Set (Sym2 (ι →₀ ℕ))) = universalMarkovBasis k A := by
  rw [universalMarkovFinset_def, Set.Finite.coe_toFinset]
  exact universalMarkovBasis_ring_independent hA

/-- Membership characterization for `universalMarkovFinset hA`. -/
@[simp]
theorem mem_universalMarkovFinset_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {b : Sym2 (ι →₀ ℕ)} :
    b ∈ universalMarkovFinset hA ↔ ∃ t ∈ generatingFiberFinset hA, IsCrossCompPair hA b t := by
  rw [← Finset.mem_coe, coe_universalMarkovFinset_eq_universalMarkovBasis (k := ℤ) hA,
    universalMarkovBasis_eq_universalMarkovSet hA, mem_universalMarkovSet_iff]

/-- Exact cardinality of the degree-`t` slice of the universal Markov basis
(Charalambous--Katsabekis--Thoma, `universalMarkov`):
`((fiberFinset hA t).card ^ 2 - ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2`
when `t ∈ generatingFiberFinset hA`. -/
theorem card_universalMarkovFinset_degSlice {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} (ht : t ∈ generatingFiberFinset hA)
    [DecidablePred fun b ↦ HasPairDeg A b t] :
    (universalMarkovFinset hA |>.filter fun b ↦
      HasPairDeg A b t).card =
      ((fiberFinset hA t).card ^ 2 -
        ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 := by
  classical
  let slice : Finset (Sym2 (ι →₀ ℕ)) :=
    Finset.biUnion (Finset.univ.offDiag.filter
      (fun p : FiberComp hA t × FiberComp hA t ↦ p.1 ≠ p.2)) fun p ↦
      (componentVertFinset hA t p.1.1 ×ˢ componentVertFinset hA t p.2.1).image
        fun uv : (ι →₀ ℕ) × (ι →₀ ℕ) ↦ s(uv.1, uv.2)
  have hslice_eq : (universalMarkovFinset hA |>.filter fun b ↦ HasPairDeg A b t) = slice := by
    ext b
    simp only [Finset.mem_filter, mem_universalMarkovFinset_iff, slice, Finset.mem_biUnion,
      Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨⟨t', _, hcross⟩, hdeg⟩
      have htt' : t = t' := hdeg.unique (isCrossCompPair_spec hA hcross).2.1
      subst htt'
      obtain ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩ := (isCrossCompPair_def hA b t).mp hcross
      exact ⟨c₁, c₂, ⟨⟨hne, hne⟩, u, v, ⟨hu, hv⟩, rfl⟩⟩
    · rintro ⟨c₁, c₂, ⟨⟨hne, _⟩, u, v, ⟨hu, hv⟩, rfl⟩⟩
      have hcross : IsCrossCompPair hA s(u, v) t :=
        (isCrossCompPair_def hA s(u, v) t).mpr ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩
      exact ⟨⟨t, ht, hcross⟩, (isCrossCompPair_spec hA hcross).2.1⟩
  rw [hslice_eq]
  have hordered_card :
      2 * slice.card =
        (fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 := by
    let allPairs : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
      fiberFinset hA t ×ˢ fiberFinset hA t
    let sameComp : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
      Finset.univ.biUnion fun c : FiberComp hA t ↦
        componentVertFinset hA t c.1 ×ˢ componentVertFinset hA t c.1
    let diffPairs := (fiberFinset hA t).offDiag.filter fun p ↦
      ∀ c : FiberComp hA t, ¬ (p.1 ∈ componentVertFinset hA t c.1 ∧
        p.2 ∈ componentVertFinset hA t c.1)
    have hsame_sub : sameComp ⊆ allPairs := by
      intro p hp
      simp only [sameComp, allPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product] at hp ⊢
      obtain ⟨c, hp1, hp2⟩ := hp
      exact ⟨(mem_fiberFinset_iff hA).mpr (mem_fiberSet_iff.mp
          ((mem_componentVertFinset_iff hA t c.1 p.1).mp hp1).1),
        (mem_fiberFinset_iff hA).mpr (mem_fiberSet_iff.mp
          ((mem_componentVertFinset_iff hA t c.1 p.2).mp hp2).1)⟩
    have hdiff_eq : allPairs \ sameComp = diffPairs := by
      ext p
      simp only [Finset.mem_sdiff, allPairs, sameComp, diffPairs, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, not_and, Finset.mem_filter,
        Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hnot⟩
        refine ⟨⟨hp1, hp2, fun heq ↦ ?_⟩, hnot⟩
        have hc : (fiberGraph A t).connectedComponentMk
            ⟨p.1, mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hp1)⟩ ∈
            componentFinset hA t := mem_componentFinset hA t _
        let c : FiberComp hA t := ⟨_, hc⟩
        have hm := (mem_componentVertFinset_iff hA t c.1 p.1).mpr
          ⟨mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp hp1), rfl⟩
        exact hnot c hm (heq ▸ hm)
      · rintro ⟨⟨hp1, hp2, _⟩, hnot⟩
        exact ⟨⟨hp1, hp2⟩, hnot⟩
    have hcard_same : sameComp.card =
        ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro c₁ _ c₂ _ hne
        change Disjoint (componentVertFinset hA t c₁.1 ×ˢ componentVertFinset hA t c₁.1)
          (componentVertFinset hA t c₂.1 ×ˢ componentVertFinset hA t c₂.1)
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_product] at hp1 hp2
        exact Finset.disjoint_left.mp
          (disjoint_componentVertFinset hA t (fun h ↦ hne (Subtype.ext h))) hp1.1 hp2.1
    have hcard_diff : diffPairs.card =
        (fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 := by
      rw [← hdiff_eq, Finset.card_sdiff_of_subset hsame_sub, Finset.card_product, ← sq, hcard_same]
    have hbij : slice.card * 2 = diffPairs.card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_bool, ← Fintype.card_prod]
      have hhex_of_mem : ∀ b ∈ slice, ∃ p ∈ diffPairs, b = s(p.1, p.2) := by
        intro b hb
        simp only [slice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product, Prod.exists] at hb
        obtain ⟨c₁, c₂, ⟨⟨hne, _⟩, u, v, ⟨hu, hv⟩, rfl⟩⟩ := hb
        have hu_f : u ∈ fiberFinset hA t := (mem_fiberFinset_iff hA).mpr
          (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₁.1 u).mp hu).1)
        have hv_f : v ∈ fiberFinset hA t := (mem_fiberFinset_iff hA).mpr
          (mem_fiberSet_iff.mp ((mem_componentVertFinset_iff hA t c₂.1 v).mp hv).1)
        have huv_ne : u ≠ v := fun heq ↦
          Finset.disjoint_left.mp
            (disjoint_componentVertFinset hA t (fun h ↦ hne (Subtype.ext h)))
            hu (heq ▸ hv)
        refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu_f, hv_f, huv_ne⟩,
          fun c ⟨hc1, hc2⟩ ↦ ?_⟩, rfl⟩
        have h1 := ((mem_componentVertFinset_iff hA t c₁.1 u).mp hu).2
        have h2 := ((mem_componentVertFinset_iff hA t c.1 u).mp hc1).2
        have h3 := ((mem_componentVertFinset_iff hA t c₂.1 v).mp hv).2
        have h4 := ((mem_componentVertFinset_iff hA t c.1 v).mp hc2).2
        exact hne (Subtype.ext ((h1.symm.trans h2).trans (h4.symm.trans h3)))
      have hmem_slice : ∀ p ∈ diffPairs, s(p.1, p.2) ∈ slice := by
        intro p hp
        obtain ⟨hp_off, hnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hp_off
        have h1' : p.1 ∈ fiberSet A t := mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp h1)
        have h2' : p.2 ∈ fiberSet A t := mem_fiberSet_iff.mpr ((mem_fiberFinset_iff hA).mp h2)
        let c₁ : FiberComp hA t :=
          ⟨(fiberGraph A t).connectedComponentMk ⟨p.1, h1'⟩, mem_componentFinset hA t _⟩
        let c₂ : FiberComp hA t :=
          ⟨(fiberGraph A t).connectedComponentMk ⟨p.2, h2'⟩, mem_componentFinset hA t _⟩
        have hne : c₁ ≠ c₂ := fun h ↦ hnot c₁
          ⟨(mem_componentVertFinset_iff hA t c₁.1 p.1).mpr ⟨h1', rfl⟩,
           (mem_componentVertFinset_iff hA t c₁.1 p.2).mpr ⟨h2', congrArg Subtype.val h.symm⟩⟩
        simp only [slice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product, Prod.exists]
        exact ⟨c₁, c₂, ⟨⟨hne, hne⟩, p.1, p.2,
          ⟨(mem_componentVertFinset_iff hA t c₁.1 p.1).mpr ⟨h1', rfl⟩,
           (mem_componentVertFinset_iff hA t c₂.1 p.2).mpr ⟨h2', rfl⟩⟩, rfl⟩⟩
      let pick : Sym2 (ι →₀ ℕ) → (ι →₀ ℕ) × (ι →₀ ℕ) := fun b ↦
        if h : b ∈ slice then (hhex_of_mem b h).choose else (0, 0)
      have hpick_mem : ∀ {b} (hb : b ∈ slice), pick b ∈ diffPairs := fun {b} hb ↦ by
        simp only [pick, hb, ↓reduceDIte]
        exact (hhex_of_mem b hb).choose_spec.1
      have hpick_eq : ∀ {b} (hb : b ∈ slice), b = s((pick b).1, (pick b).2) := fun {b} hb ↦ by
        simp only [pick, hb, ↓reduceDIte]
        exact (hhex_of_mem b hb).choose_spec.2
      have hpick_ne : ∀ {b} (hb : b ∈ slice), (pick b).1 ≠ (pick b).2 := fun {b} hb ↦
        (Finset.mem_offDiag.mp (Finset.mem_filter.mp (hpick_mem hb)).1).2.2
      let eEquiv : ↥slice × Bool ≃ ↥diffPairs :=
        { toFun := fun ⟨⟨b, hb⟩, flag⟩ ↦
            if flag then ⟨pick b, hpick_mem hb⟩
            else ⟨((pick b).2, (pick b).1), by
              obtain ⟨hp_off, hnot⟩ := Finset.mem_filter.mp (hpick_mem hb)
              obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp_off
              exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩,
                fun c ⟨hc1, hc2⟩ ↦ hnot c ⟨hc2, hc1⟩⟩⟩
          invFun := fun ⟨p, hp⟩ ↦
            (⟨s(p.1, p.2), hmem_slice p hp⟩, decide (p = pick s(p.1, p.2)))
          left_inv := fun ⟨⟨b, hb⟩, flag⟩ ↦ by
            cases flag
            · dsimp only
              have hs_eq : s((pick b).2, (pick b).1) = b :=
                Sym2.eq_swap.trans (hpick_eq hb).symm
              have hne_swap : ((pick b).2, (pick b).1) ≠ pick b := fun h ↦
                hpick_ne hb (congrArg Prod.snd h)
              simp only [Bool.false_eq_true, ↓reduceIte, hs_eq]
              exact Prod.ext rfl (decide_eq_false hne_swap)
            · dsimp only
              have hs_eq : s((pick b).1, (pick b).2) = b := (hpick_eq hb).symm
              simp only [↓reduceIte, hs_eq, decide_true]
          right_inv := fun ⟨p, hp⟩ ↦ by
            dsimp only
            set q := pick s(p.1, p.2)
            have hq_eq : s(p.1, p.2) = s(q.1, q.2) := hpick_eq (hmem_slice p hp)
            by_cases hpq : p = q
            · rw [decide_eq_true (hpq : p = pick s(p.1, p.2))]
              simp only [↓reduceIte]
              exact Subtype.ext hpq.symm
            · simp only [show ¬(p = pick s(p.1, p.2)) from hpq, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              apply Subtype.ext
              rcases Sym2.eq_iff.mp hq_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact (hpq (Prod.ext h1 h2)).elim
              · exact Prod.ext h1.symm h2.symm }
      exact Fintype.card_congr eEquiv
    omega
  rw [← hordered_card]
  omega

/-- Exact cardinality formula for `universalMarkovFinset hA`: sum over all generating fibers `t`
of the number of unordered pairs from distinct connected components of `fiberGraph A t`. -/
theorem card_universalMarkovFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (universalMarkovFinset hA).card =
      ∑ t ∈ generatingFiberFinset hA,
        ((fiberFinset hA t).card ^ 2 -
          ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2) / 2 := by
  classical
  have hpart : universalMarkovFinset hA =
      (generatingFiberFinset hA).biUnion fun t ↦
        (universalMarkovFinset hA).filter fun b ↦ HasPairDeg A b t := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_universalMarkovFinset_iff]
    constructor
    · rintro ⟨t, ht, hcross⟩
      exact ⟨t, ht, ⟨t, ht, hcross⟩, (isCrossCompPair_spec hA hcross).2.1⟩
    · rintro ⟨t, _, hb, _⟩
      exact hb
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t ht ↦ card_universalMarkovFinset_degSlice hA ht
  · intro t₁ _ t₂ _ hne
    change Disjoint ((universalMarkovFinset hA).filter fun b ↦ HasPairDeg A b t₁)
      ((universalMarkovFinset hA).filter fun b ↦ HasPairDeg A b t₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_filter] at hb₁ hb₂
    exact hne (hb₁.2.unique hb₂.2)

end UniversalAndIndispensable

/-! ### 3. Partition Evaluation Helpers for Concrete Configurations -/

section PartitionHelpers

variable {κ ι : Type*} [Fintype ι]

/-- Given a partition of `fiberFinset hA t` into nonempty connected-component finsets
`parts : Finset (Finset (ι →₀ ℕ))` (each corresponding to one component of `fiberGraph A t`),
`fiberMarkovFactor hA t` equals `(∑ S ∈ parts, S.card) ^ (parts.card - 2) * ∏ S ∈ parts,
S.card`. -/
theorem fiberMarkovFactor_eq_of_partition {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} {n : ℕ} (e : FiberComp hA t ≃ Fin n)
    (sizes : Fin n → ℕ)
    (hsizes : ∀ c : FiberComp hA t, (componentVertFinset hA t c.1).card = sizes (e c)) :
    fiberMarkovFactor hA t = (∑ i : Fin n, sizes i) ^ (n - 2) * ∏ i : Fin n, sizes i := by
  rw [fiberMarkovFactor_def, Fintype.card_congr e, Fintype.card_fin]
  have hprod : ∏ c : FiberComp hA t, (componentVertFinset hA t c.1).card =
      ∏ i : Fin n, sizes i := by
    rw [Finset.prod_congr rfl fun c _ ↦ hsizes c]
    exact Fintype.prod_equiv e (fun c ↦ sizes (e c)) sizes fun _ ↦ rfl
  have hsum : (fiberFinset hA t).card = ∑ i : Fin n, sizes i := by
    rw [← sum_card_componentVertFinset_eq_card_fiberFinset hA t,
      ← Finset.sum_coe_sort (componentFinset hA t) fun c ↦ (componentVertFinset hA t c).card]
    rw [Finset.sum_congr rfl fun c _ ↦ hsizes c]
    exact Fintype.sum_equiv e (fun c ↦ sizes (e c)) sizes fun _ ↦ rfl
  rw [hprod, hsum]

end PartitionHelpers

end Papers.arxiv_2502_19031

end
