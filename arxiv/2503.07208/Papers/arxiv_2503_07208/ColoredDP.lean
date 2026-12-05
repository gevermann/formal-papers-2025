module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.ChromaticCoding

/-!
# Section 7 (Part II): Dynamic Programming for `Colorful Subset-FAST`

This module formalizes the dynamic programming recurrence and algorithm of Section 7.2
(`main.tex:1690-1805`, `\label{equ:onee}` and `\label{lem:DP}`) of Jana, Kanesh, Kundu,
Lokshtanov, and Saurabh (`arXiv:2503.07208v1`) under standard Lean axioms:

1. **Computable color-feasibility & monochromatic block ordering**:
   `checkColorFeasible` (exact `$S$-triangle` check per color class) and `colorSCCList` (ordering
   the monochromatic SCCs `C^i_0, …, C^i_{n_i - 1}` of `T[V_i]` along the unique `$S$-topological
   ordering` of each color class).
2. **Prefix vectors `mathscrZ`, induced subtournaments, and backward arcs**:
   `mathscrZ`, `prefixVertexFinset`, `Respects`, `backwardArcFinset`, `outArcFinsetIn`, and
   `prefixColorfulSfas`.
3. **Counterexample to unguarded `\label{equ:onee}` and repaired recurrence**:
   `not_equ_onee_unguarded_fin_four` shows on a 4-vertex color-feasible tournament (with all
   monochromatic SCCs already singletons) that taking Term 2 of `\label{equ:onee}` over arbitrary
   `s ∈ V(pVec)` can drop below `colorfulSfas` by counting a forbidden monochromatic out-arc;
   `equ_onee_repaired` proves the exact recurrence restricting Term 2 to terminals `s ∈ S` that
   form the last block of their color class in `V(pVec)`.
4. **Executable DP algorithm and complexity bounds**:
   fully computable `solveColoredDPSet`, `solveColoredDP`, and `decideColoredSubsetFAST`, proved
   sound and complete (`solveColoredDPSet_spec`, `decideColoredSubsetFAST_eq_true_iff`), together
   with `card_mathscrZ_le` and `dpTransitionCount_le`.

## Main declarations

- `Papers.arxiv_2503_07208.checkColorFeasible`, `Papers.arxiv_2503_07208.colorSCCList`,
  `Papers.arxiv_2503_07208.mathscrZ`, `Papers.arxiv_2503_07208.Respects`,
  `Papers.arxiv_2503_07208.backwardArcFinset`, `Papers.arxiv_2503_07208.prefixColorfulSfas`
- `Papers.arxiv_2503_07208.not_equ_onee_unguarded_fin_four`,
  `Papers.arxiv_2503_07208.equ_onee_repaired`
- `Papers.arxiv_2503_07208.solveColoredDPSet`, `Papers.arxiv_2503_07208.solveColoredDPSet_spec`,
  `Papers.arxiv_2503_07208.decideColoredSubsetFAST`,
  `Papers.arxiv_2503_07208.decideColoredSubsetFAST_eq_true_iff`,
  `Papers.arxiv_2503_07208.card_mathscrZ_le`, `Papers.arxiv_2503_07208.dpTransitionCount_le`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 1690–1805):
  `\label{equ:onee}`, `\label{lem:DP}`.

## Formalization Notes

- In `\label{equ:onee}` (`main.tex:1738`), the second minimization ranges over all `s ∈ V(pVec)`
  without requiring `s ∈ S` to be the last vertex of its color class in `V(pVec)`. When `s` has
  an out-neighbor of the same color in `V(pVec)`, placing `s` last would reverse a monochromatic
  arc (`not_equ_onee_unguarded_fin_four`). Restricting the second minimization to color indices `i`
  whose last prefix block is a terminal singleton `{s}` (`s ∈ S`) makes the recurrence exact
  (`equ_onee_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Computable Feasibility Check and Ordered Monochromatic SCC Blocks -/

section MonochromaticBlocks
variable {V : Type*}

/-- Computable test for color-feasibility (`IsColorFeasible`): checks that no monochromatic
`$S$-triangle` exists in `T`. -/
def checkColorFeasible [Fintype V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) : Bool :=
  decide (∀ u v w : V, c u = c v → c v = c w → u ∈ S → T.Adj u v → T.Adj v w → ¬ T.Adj w u)

/-- On any finite tournament, `checkColorFeasible T S c = true` if and only if
`IsColorFeasible T S c`. -/
theorem checkColorFeasible_eq_true_iff [Fintype V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q} :
    checkColorFeasible T S c = true ↔ IsColorFeasible T S c := by
  simp only [checkColorFeasible, decide_eq_true_eq]
  constructor
  · intro h i
    rw [isSAcyclic_iff_not_exists_isSTriangle (hT.induce (colorClass c i))]
    rintro ⟨Δ, ⟨a, b, d, _, _, _, rfl, hab, hbd, hda⟩, x, hxΔ, hxS⟩
    have hab' : T.Adj a.1 b.1 := Digraph.induce_adj.mp hab
    have hbd' : T.Adj b.1 d.1 := Digraph.induce_adj.mp hbd
    have hda' : T.Adj d.1 a.1 := Digraph.induce_adj.mp hda
    rcases hxΔ with hxa | hxb | hxd
    · exact h a.1 b.1 d.1 (a.2.trans b.2.symm) (b.2.trans d.2.symm) (hxa ▸ hxS) hab' hbd' hda'
    · exact h b.1 d.1 a.1 (b.2.trans d.2.symm) (d.2.trans a.2.symm) (hxb ▸ hxS) hbd' hda' hab'
    · exact h d.1 a.1 b.1 (d.2.trans a.2.symm) (a.2.trans b.2.symm) (hxd ▸ hxS) hda' hab' hbd'
  · intro hfeas u v w huv hvw huS h1 h2 h3
    have htr : TransGen (T.induce (colorClass c (c u))).Adj ⟨u, rfl⟩ ⟨u, rfl⟩ :=
      ((TransGen.single (b := ⟨v, huv.symm⟩) (Digraph.induce_adj.mpr h1)).tail
        (c := ⟨w, (huv.trans hvw).symm⟩) (Digraph.induce_adj.mpr h2)).tail
        (Digraph.induce_adj.mpr h3)
    exact (isSAcyclic_iff_forall_not_transGen.mp (hfeas (c u))) ⟨u, rfl⟩ huS htr

/-- Computable reachability closure inside color class `V_i = {v | c v = i}`. -/
def colorReachSet [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (i : Fin q) (u : V) : Finset V :=
  (fun X : Finset V ↦
    X ∪ Finset.univ.filter fun y ↦ c y = i ∧ ∃ x ∈ X, T.Adj x y)^[Fintype.card V] {u}

theorem mem_colorReachSet_iff [Fintype V] [DecidableEq V] {T : Digraph V} [DecidableRel T.Adj]
    {q : ℕ} {c : V → Fin q} {i : Fin q} {u v : V} (hu : c u = i) :
    v ∈ colorReachSet T c i u ↔
      ∃ hv : c v = i, ReflTransGen (T.induce (colorClass c i)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  let step : Finset V → Finset V := fun X ↦
    X ∪ Finset.univ.filter fun y ↦ c y = i ∧ ∃ x ∈ X, T.Adj x y
  have hsound : ∀ n w, w ∈ step^[n] {u} →
      ∃ hw : c w = i, ReflTransGen (T.induce (colorClass c i)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro n; induction n with
    | zero =>
      intro w hw; rw [Function.iterate_zero_apply, Finset.mem_singleton] at hw
      subst hw; exact ⟨hu, .refl⟩
    | succ n ih =>
      intro w hw; rw [Function.iterate_succ_apply'] at hw
      rcases Finset.mem_union.mp hw with hw' | hw'
      · exact ih w hw'
      · obtain ⟨_, hwi, x, hx, hxw⟩ := Finset.mem_filter.mp hw'
        exact ⟨hwi, (ih x hx).2.tail (Digraph.induce_adj.mpr hxw)⟩
  refine ⟨hsound (Fintype.card V) v, fun ⟨hv, huv⟩ ↦ ?_⟩
  obtain ⟨P, hP, hhead, hlast⟩ := exists_isDirectedPathFromTo_of_reflTransGen huv
  have hlen : P.length ≤ Fintype.card V := by
    simpa using (hP.nodup.map Subtype.val_injective).length_le_card
  have hmem_idx : ∀ (k : ℕ) (hk : k < P.length), (P[k]'hk).1 ∈ step^[k] {u} := by
    intro k; induction k with
    | zero =>
      intro hk
      have h0 : P[0]'hk = ⟨u, hu⟩ := by
        cases P with | nil => simp at hk | cons _ _ => simpa using hhead
      simp [h0]
    | succ k ih =>
      intro hk; rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P[k + 1]'hk).2,
        (P[k]'(Nat.lt_of_succ_lt hk)).1, ih _,
        Digraph.induce_adj.mp (List.IsChain.getElem hP.isChain k hk)⟩)
  have hmono : ∀ a b, a ≤ b → step^[a] {u} ⊆ step^[b] {u} := by
    intro a b hab; induction hab with
    | refl => exact Finset.Subset.rfl
    | step _ ihm =>
      exact ihm.trans (by rw [Function.iterate_succ_apply']; exact Finset.subset_union_left)
  have hpos : 0 < P.length := hP.length_pos
  have hv_last : (P[P.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).1 = v := by
    have h1 := Option.some.inj ((List.getLast?_eq_some_getLast hP.ne_nil).symm.trans hlast)
    rw [List.getLast_eq_getElem] at h1; exact congrArg Subtype.val h1
  exact hmono (P.length - 1) (Fintype.card V) (by omega)
    (hv_last ▸ hmem_idx (P.length - 1) (Nat.sub_lt hpos Nat.one_pos))

/-- Computable ordered list of monochromatic SCCs `C^i_0, …, C^i_{n_i - 1}` of `T[V_i]`, sorted
in topological condensation order (`main.tex:1692, 1700-1701`). -/
def colorSCCList [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (i : Fin q) : List (Finset V) :=
  let Vi : Finset V := Finset.univ.filter fun v ↦ c v = i
  let sccOf : V → Finset V := fun u ↦ Vi.filter fun v ↦
    v ∈ colorReachSet T c i u ∧ u ∈ colorReachSet T c i v
  let reps : Finset V := Vi.filter fun u ↦ ∀ v ∈ sccOf u, u ≤ v
  let rankRep : V → ℕ := fun r ↦ (reps.filter fun r' ↦ r' ≠ r ∧ T.Adj r' r).card
  ((List.range reps.card).flatMap fun k ↦
    (reps.filter fun r ↦ rankRep r = k).sort (· ≤ ·)).map sccOf

/-- Number of monochromatic SCC blocks in color class `i`. -/
def colorBlockCount [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (i : Fin q) : ℕ :=
  (colorSCCList T c i).length

/-- Exact correspondence between `colorSCCList T c i` and any `$S$-topological ordering` of
`T[V_i]` (`main.tex:1700-1701`). -/
theorem colorSCCList_eq_ofFn_sTopologicalOrdering [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q} (i : Fin q)
    (ord : STopologicalOrdering (T.induce (colorClass c i)) {v | (v : V) ∈ S}) :
    colorSCCList T c i =
      List.ofFn fun j : Fin ord.length ↦ (Set.toFinite (Subtype.val '' ord.part j)).toFinset := by
  classical
  let Vi : Finset V := Finset.univ.filter fun v ↦ c v = i
  let sccOf : V → Finset V := fun u ↦ Vi.filter fun v ↦
    v ∈ colorReachSet T c i u ∧ u ∈ colorReachSet T c i v
  let reps : Finset V := Vi.filter fun u ↦ ∀ v ∈ sccOf u, u ≤ v
  let rankRep : V → ℕ := fun r ↦ (reps.filter fun r' ↦ r' ≠ r ∧ T.Adj r' r).card
  let partFin : Fin ord.length → Finset V := fun j ↦
    (Set.toFinite (Subtype.val '' ord.part j)).toFinset
  have hmem_partFin : ∀ j v,
      v ∈ partFin j ↔ ∃ hv : c v = i, (⟨v, hv⟩ : colorClass c i) ∈ ord.part j := fun j v ↦ by
    simp only [partFin, Set.Finite.mem_toFinset, Set.mem_image]
    exact ⟨fun ⟨⟨_, hx⟩, hp, h⟩ ↦ h ▸ ⟨hx, hp⟩, fun ⟨hv, hp⟩ ↦ ⟨⟨v, hv⟩, hp, rfl⟩⟩
  choose cOrd hcOrd using ord.is_scc
  have hsccOf_eq : ∀ (u : V) (hu : c u = i), sccOf u = partFin (ord.idx ⟨u, hu⟩) := by
    intro u hu; ext v; rw [hmem_partFin]
    simp only [sccOf, Vi, Finset.mem_filter, Finset.mem_univ, true_and]
    have hu_mem : (⟨u, hu⟩ : colorClass c i) ∈ (cOrd (ord.idx ⟨u, hu⟩)).carrier :=
      hcOrd _ ▸ ord.mem_part_idx ⟨u, hu⟩
    refine ⟨fun ⟨hv, h1, h2⟩ ↦ ?_, fun ⟨hv, hv_part⟩ ↦ ?_⟩
    · obtain ⟨_, hr1⟩ := (mem_colorReachSet_iff hu).mp h1
      obtain ⟨_, hr2⟩ := (mem_colorReachSet_iff hv).mp h2
      have hv_mem : (⟨v, hv⟩ : colorClass c i) ∈ (cOrd (ord.idx ⟨u, hu⟩)).carrier := by
        rw [Digraph.SCC.mem_carrier] at hu_mem ⊢
        exact (Digraph.toSCC_eq_iff.mpr ⟨hr1, hr2⟩).symm.trans hu_mem
      exact ⟨hv, (hcOrd _).symm ▸ hv_mem⟩
    · have hv_mem : (⟨v, hv⟩ : colorClass c i) ∈ (cOrd (ord.idx ⟨u, hu⟩)).carrier :=
        hcOrd _ ▸ hv_part
      exact ⟨hv, (mem_colorReachSet_iff hu).mpr
        ⟨hv, Digraph.SCC.reflTransGen_of_mem_carrier hu_mem hv_mem⟩,
        (mem_colorReachSet_iff hv).mpr
        ⟨hu, Digraph.SCC.reflTransGen_of_mem_carrier hv_mem hu_mem⟩⟩
  have hpartFin_ne : ∀ j, (partFin j).Nonempty := fun j ↦ by
    obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty (cOrd j)
    exact ⟨u.1, (hmem_partFin j u.1).mpr ⟨u.2, (hcOrd j).symm ▸ hu⟩⟩
  let repOf : Fin ord.length → V := fun j ↦ (partFin j).min' (hpartFin_ne j)
  have hrep_mem : ∀ j, repOf j ∈ partFin j := fun j ↦ Finset.min'_mem _ _
  have hrep_col : ∀ j, c (repOf j) = i := fun j ↦ ((hmem_partFin j _).mp (hrep_mem j)).1
  have hrep_idx : ∀ j, ord.idx ⟨repOf j, hrep_col j⟩ = j := fun j ↦
    ord.idx_eq_iff.mpr ((hmem_partFin j _).mp (hrep_mem j)).2
  have hscc_rep : ∀ j, sccOf (repOf j) = partFin j := fun j ↦ by
    rw [hsccOf_eq (repOf j) (hrep_col j), hrep_idx j]
  have hrep_inj : Function.Injective repOf := fun a b hab ↦ by
    rw [← hrep_idx a, ← hrep_idx b, show (⟨repOf a, hrep_col a⟩ : colorClass c i) =
      ⟨repOf b, hrep_col b⟩ from Subtype.ext hab]
  have hreps_eq : reps = Finset.univ.image repOf := by
    ext u; simp only [reps, Vi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hu, hmin⟩ ↦ ⟨ord.idx ⟨u, hu⟩, le_antisymm
        (Finset.min'_le _ u ((hmem_partFin _ u).mpr ⟨hu, ord.mem_part_idx _⟩))
        (hmin _ (hsccOf_eq u hu ▸ hrep_mem _))⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ ⟨hrep_col j, fun v hv ↦ Finset.min'_le _ v (hscc_rep j ▸ hv)⟩⟩
  have hreps_card : reps.card = ord.length := by
    rw [hreps_eq, Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  have hrank : ∀ j : Fin ord.length, rankRep (repOf j) = j.val := fun j ↦ by
    have hfilt : reps.filter (fun r' ↦ r' ≠ repOf j ∧ T.Adj r' (repOf j)) =
        (Finset.Iio j).image repOf := by
      ext r'; simp only [hreps_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_Iio]
      refine ⟨fun ⟨⟨a, ha⟩, hne, hadj⟩ ↦ ?_, fun ⟨a, halt, ha⟩ ↦ ha ▸
        ⟨⟨a, rfl⟩, hrep_inj.ne halt.ne, Digraph.induce_adj.mp (ord.adj_of_lt halt
          ((hmem_partFin a _).mp (hrep_mem a)).2 ((hmem_partFin j _).mp (hrep_mem j)).2)⟩⟩
      subst ha
      have hle := ord.idx_le_of_adj (hT.induce (colorClass c i)).isOriented
        (Digraph.induce_adj.mpr hadj :
          (T.induce (colorClass c i)).Adj ⟨repOf a, hrep_col a⟩ ⟨repOf j, hrep_col j⟩)
      rw [hrep_idx a, hrep_idx j] at hle
      exact ⟨a, lt_of_le_of_ne hle fun h ↦ hne (congrArg repOf h), rfl⟩
    change (reps.filter _).card = j.val
    rw [hfilt, Finset.card_image_of_injective _ hrep_inj, Fin.card_Iio]
  have hbucket : ∀ j : Fin ord.length,
      (reps.filter fun r ↦ rankRep r = j.val).sort (· ≤ ·) = [repOf j] := fun j ↦ by
    have hsing : reps.filter (fun r ↦ rankRep r = j.val) = {repOf j} := by
      ext r; simp only [hreps_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨⟨a, ha⟩, hr⟩ ↦ by subst ha; rw [hrank a] at hr; exact congrArg repOf (Fin.ext hr),
        fun h ↦ h ▸ ⟨⟨j, rfl⟩, hrank j⟩⟩
    rw [hsing, Finset.sort_singleton]
  have hflat_sing : ∀ L : List (Fin ord.length), L.flatMap (fun j ↦ [repOf j]) = L.map repOf := by
    intro L; induction L with | nil => rfl | cons x xs ih => simp [ih]
  change (((List.range reps.card).flatMap fun k ↦
    (reps.filter fun r ↦ rankRep r = k).sort (· ≤ ·)).map sccOf) = List.ofFn partFin
  have hrange : List.range ord.length =
      (List.finRange ord.length).map (fun j : Fin ord.length ↦ j.val) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hreps_card, hrange, List.flatMap_map, List.flatMap_congr (fun j _ ↦ hbucket j), hflat_sing,
    List.map_map, List.ofFn_eq_map]
  exact List.map_congr_left fun j _ ↦ hscc_rep j

/-- Summary specification of `colorSCCList T c i` for a color-feasible tournament `T`. -/
theorem colorSCCList_spec [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q} (hfeas : IsColorFeasible T S c)
    (i : Fin q) :
    let L := colorSCCList T c i
    (∀ a (ha : a < L.length), (L[a]'ha).Nonempty ∧ ∀ v ∈ L[a]'ha, c v = i) ∧
    (∀ a b (ha : a < L.length) (hb : b < L.length), a < b →
      Disjoint (L[a]'ha) (L[b]'hb) ∧ ∀ u ∈ L[a]'ha, ∀ v ∈ L[b]'hb, T.Adj u v) ∧
    (∀ a (ha : a < L.length) u (_hu : u ∈ L[a]'ha) v (_hv : v ∈ L[a]'ha),
      ∃ hu' : c u = i, ∃ hv' : c v = i,
        ReflTransGen (T.induce (colorClass c i)).Adj ⟨u, hu'⟩ ⟨v, hv'⟩) ∧
    (∀ v : V, c v = i → ∃ a : Fin L.length, v ∈ L[a.val]'a.isLt) ∧
    (∀ a (ha : a < L.length) s, s ∈ L[a]'ha → s ∈ S → L[a]'ha = {s}) := by
  classical
  obtain ⟨ord⟩ := (nonempty_sTopologicalOrdering_iff (hT.induce (colorClass c i))
    (S := {v | (v : V) ∈ S})).mpr
    ((isSAcyclic_iff_not_exists_isSTriangle (hT.induce (colorClass c i))).mp (hfeas i))
  have hEq := colorSCCList_eq_ofFn_sTopologicalOrdering hT i ord
  have hlen : (colorSCCList T c i).length = ord.length := by rw [hEq, List.length_ofFn]
  dsimp only; simp only [hEq, List.length_ofFn, List.getElem_ofFn]
  have hmem : ∀ (j : Fin ord.length) (v : V),
      v ∈ (Set.toFinite (Subtype.val '' ord.part j)).toFinset ↔
        ∃ hv : c v = i, (⟨v, hv⟩ : colorClass c i) ∈ ord.part j := fun j v ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_image]
    exact ⟨fun ⟨⟨_, hx⟩, hp, h⟩ ↦ h ▸ ⟨hx, hp⟩, fun ⟨hv, hp⟩ ↦ ⟨⟨v, hv⟩, hp, rfl⟩⟩
  refine ⟨fun a ha ↦ ?_, fun a b ha hb hab ↦ ?_, fun a ha u hu v hv ↦ ?_,
    fun v hv ↦ ?_, fun a ha s hs hsS ↦ ?_⟩
  · obtain ⟨C, hC⟩ := ord.is_scc ⟨a, ha⟩; obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty C
    exact ⟨⟨u.1, (hmem ⟨a, ha⟩ u.1).mpr ⟨u.2, hC.symm ▸ hu⟩⟩,
      fun v hv ↦ ((hmem ⟨a, ha⟩ v).mp hv).1⟩
  · have hlt : (⟨a, ha⟩ : Fin ord.length) < ⟨b, hb⟩ := hab
    exact ⟨Finset.disjoint_left.mpr fun v hv1 hv2 ↦ Set.disjoint_left.mp
        (ord.pairwise_disjoint (Fin.ne_of_lt hlt)) ((hmem _ v).mp hv1).2 ((hmem _ v).mp hv2).2,
      fun u hu v hv ↦ Digraph.induce_adj.mp (ord.adj_of_lt hlt ((hmem _ u).mp hu).2
        ((hmem _ v).mp hv).2)⟩
  · obtain ⟨C, hC⟩ := ord.is_scc ⟨a, ha⟩
    obtain ⟨hui, hu'⟩ := (hmem ⟨a, ha⟩ u).mp hu; obtain ⟨hvi, hv'⟩ := (hmem ⟨a, ha⟩ v).mp hv
    exact ⟨hui, hvi, Digraph.SCC.reflTransGen_of_mem_carrier (hC ▸ hu') (hC ▸ hv')⟩
  · exact ⟨⟨(ord.idx ⟨v, hv⟩).val, hlen.symm ▸ (ord.idx ⟨v, hv⟩).isLt⟩,
      (hmem (ord.idx ⟨v, hv⟩) v).mpr ⟨hv, ord.mem_part_idx _⟩⟩
  · obtain ⟨hsi, hs'⟩ := (hmem ⟨a, ha⟩ s).mp hs
    have hpart : ord.part ⟨a, ha⟩ = {⟨s, hsi⟩} :=
      ord.idx_eq_iff.mpr hs' ▸ ord.part_idx_of_mem_S hsS
    ext v; rw [hmem ⟨a, ha⟩ v, hpart, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp h),
      fun h ↦ by subst h; exact ⟨hsi, Set.mem_singleton _⟩⟩

theorem colorBlockCount_le_card [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q} (hfeas : IsColorFeasible T S c)
    (i : Fin q) : colorBlockCount T c i ≤ (Finset.univ.filter fun v : V ↦ c v = i).card := by
  classical
  have hspec := colorSCCList_spec hT hfeas i
  choose f hf using fun j : Fin (colorSCCList T c i).length ↦ (hspec.1 j.val j.isLt).1
  refine (Finset.card_le_card_of_injOn (s := Finset.univ) f (fun j _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hspec.1 j.val j.isLt).2 (f j) (hf j)⟩) fun a _ b _ hab ↦ ?_).trans_eq'
    (by simp [colorBlockCount])
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Finset.disjoint_left.mp (hspec.2.1 a.val b.val a.isLt b.isLt hlt).1 (hf a) (hab ▸ hf b)
  · exact Finset.disjoint_left.mp (hspec.2.1 b.val a.val b.isLt a.isLt hgt).1 (hf b) (hab ▸ hf a)

theorem sum_colorBlockCount_le_card [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q} (hfeas : IsColorFeasible T S c) :
    ∑ i : Fin q, colorBlockCount T c i ≤ Fintype.card V :=
  (Finset.sum_le_sum fun i _ ↦ colorBlockCount_le_card hT hfeas i).trans_eq (by
    rw [← Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ])

end MonochromaticBlocks

/-! ### 2. Prefix Vectors `mathscrZ`, Induced Subtournaments, and Backward Arcs -/

section PrefixDPDefs
variable {V : Type*}

/-- Full prefix vector `n̂ = [n_1, …, n_q]` covering all blocks of every color class. -/
def topPrefixVec [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) : Fin q → ℕ :=
  colorBlockCount T c

/-- State space `mathscrZ` of all prefix vectors `pVec : Fin q → ℕ` with `pVec i ≤ n_i`
(`main.tex:1692`). -/
def mathscrZ [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) : Finset (Fin q → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (colorBlockCount T c i + 1)

theorem mem_mathscrZ_iff [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    {q : ℕ} {c : V → Fin q} {pVec : Fin q → ℕ} :
    pVec ∈ mathscrZ T c ↔ ∀ i : Fin q, pVec i ≤ colorBlockCount T c i := by
  simp [mathscrZ, Fintype.mem_piFinset]

/-- Prefix vertex set `V(pVec)` uniting the first `pVec i` monochromatic SCC blocks of each color
`i` (`main.tex:1692`). -/
def prefixVertexFinset [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (pVec : Fin q → ℕ) : Finset V :=
  Finset.univ.biUnion fun i : Fin q ↦ ((colorSCCList T c i).take (pVec i)).foldr (· ∪ ·) ∅

private lemma mem_foldr_union_iff [DecidableEq V] {L : List (Finset V)} {v : V} :
    v ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, v ∈ B := by
  induction L with | nil => simp | cons B rest ih => simp [ih]

theorem mem_prefixVertexFinset_iff [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    {q : ℕ} {c : V → Fin q} {pVec : Fin q → ℕ} {v : V} :
    v ∈ prefixVertexFinset T c pVec ↔
      ∃ i : Fin q, ∃ j : ℕ, ∃ hj : j < (colorSCCList T c i).length,
        j < pVec i ∧ v ∈ (colorSCCList T c i)[j]'hj := by
  simp only [prefixVertexFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_foldr_union_iff,
    List.mem_iff_getElem, List.length_take, List.getElem_take]
  constructor
  · rintro ⟨i, B, ⟨j, hj, rfl⟩, hv⟩
    exact ⟨i, j, (lt_min_iff.mp hj).2, (lt_min_iff.mp hj).1, hv⟩
  · rintro ⟨i, j, hj, hjp, hv⟩
    exact ⟨i, (colorSCCList T c i)[j]'hj, ⟨j, lt_min_iff.mpr ⟨hjp, hj⟩, rfl⟩, hv⟩

theorem prefixVertexFinset_mono [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    {q : ℕ} {c : V → Fin q} {qVec pVec : Fin q → ℕ} (hle : ∀ i, qVec i ≤ pVec i) :
    prefixVertexFinset T c qVec ⊆ prefixVertexFinset T c pVec := fun _ hv ↦ by
  obtain ⟨i, j, hj, hjq, hmem⟩ := mem_prefixVertexFinset_iff.mp hv
  exact mem_prefixVertexFinset_iff.mpr ⟨i, j, hj, lt_of_lt_of_le hjq (hle i), hmem⟩

theorem prefixVertexFinset_topPrefixVec [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) :
    prefixVertexFinset T c (topPrefixVec T c) = Finset.univ := by
  ext v; simp only [Finset.mem_univ, iff_true, mem_prefixVertexFinset_iff, topPrefixVec,
    colorBlockCount]
  obtain ⟨a, ha⟩ := (colorSCCList_spec hT hfeas (c v)).2.2.2.1 v rfl
  exact ⟨c v, a.val, a.isLt, a.isLt, ha⟩

/-- Prefix respect relation `qVec ⊥ pVec` (`main.tex:1735`): `qVec ≤ pVec` coordinatewise and
`V(pVec) \ V(qVec)` contains no terminal from `S`. -/
def Respects [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj] (S : Set V)
    {q : ℕ} (c : V → Fin q) (qVec pVec : Fin q → ℕ) : Prop :=
  (∀ i : Fin q, qVec i ≤ pVec i) ∧
    ∀ v ∈ prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec, v ∉ S

/-- Backward arcs `A^←(qVec, pVec)` from `V(pVec) \ V(qVec)` into `V(qVec)` (`main.tex:1735`). -/
def backwardArcFinset [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (qVec pVec : Fin q → ℕ) : Finset (V × V) :=
  ((prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec) ×ˢ
    prefixVertexFinset T c qVec).filter fun e ↦ T.Adj e.1 e.2

/-- Out-arcs `{(s, v) | v ∈ V(pVec), T.Adj s v}` of `s` inside `V(pVec)` (`main.tex:1738`). -/
def outArcFinsetIn [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    {q : ℕ} (c : V → Fin q) (pVec : Fin q → ℕ) (s : V) : Finset (V × V) :=
  ((prefixVertexFinset T c pVec).filter (T.Adj s)).image fun v ↦ (s, v)

/-- Every backward arc in `backwardArcFinset T c qVec pVec` is automatically colorful. -/
theorem backwardArcFinset_colorful [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {qVec pVec : Fin q → ℕ} :
    IsColorfulArcSet c (backwardArcFinset T c qVec pVec : Set (V × V)) := by
  intro ⟨u, v⟩ he heq
  simp only [backwardArcFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_sdiff] at he
  obtain ⟨⟨⟨hu_p, hu_notq⟩, hv_q⟩, huv⟩ := he
  obtain ⟨iu, ju, hju_len, _, hu_blk⟩ := mem_prefixVertexFinset_iff.mp hu_p
  obtain ⟨iv, jv, hjv_len, hjv_q, hv_blk⟩ := mem_prefixVertexFinset_iff.mp hv_q
  have hiu_eq : iu = iv := ((colorSCCList_spec hT hfeas iu).1 ju hju_len).2 u hu_blk |>.symm.trans
    (heq.trans (((colorSCCList_spec hT hfeas iv).1 jv hjv_len).2 v hv_blk))
  subst hiu_eq
  have hjv_lt_ju : jv < ju := not_le.mp fun hle ↦
    hu_notq (mem_prefixVertexFinset_iff.mpr ⟨iu, ju, hju_len, by omega, hu_blk⟩)
  exact hT.isOriented.not_adj_symm huv
    (((colorSCCList_spec hT hfeas iu).2.1 jv ju hjv_len hju_len hjv_lt_ju).2 v hv_blk u hu_blk)

/-- Decrementing a color `i` whose last block in `V(pVec)` is `{s}` deletes exactly `{s}` from
`V(pVec)`. -/
theorem prefixVertexFinset_sdiff_update_singleton [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {pVec : Fin q → ℕ} {i : Fin q}
    (hpos : 0 < pVec i) (hlt : pVec i - 1 < (colorSCCList T c i).length) {s : V}
    (hsing : (colorSCCList T c i)[pVec i - 1]'hlt = {s}) :
    prefixVertexFinset T c pVec \ prefixVertexFinset T c (Function.update pVec i (pVec i - 1)) =
      {s} := by
  have hs_mem : s ∈ (colorSCCList T c i)[pVec i - 1]'hlt := by
    rw [hsing]; exact Finset.mem_singleton_self s
  ext v; simp only [Finset.mem_sdiff, mem_prefixVertexFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨⟨iv, jv, hjv_len, hjv_p, hv_blk⟩, hnot⟩ ↦ ?_, fun hvs ↦ ?_⟩
  · by_cases hiv : iv = i
    · subst hiv
      have hjv_eq : jv = pVec iv - 1 := by
        by_contra hne; exact hnot ⟨iv, jv, hjv_len, by simp [Function.update]; omega, hv_blk⟩
      subst hjv_eq; rwa [hsing, Finset.mem_singleton] at hv_blk
    · exact (hnot ⟨iv, jv, hjv_len, by simp [Function.update, hiv, hjv_p], hv_blk⟩).elim
  · rw [hvs]
    refine ⟨⟨i, pVec i - 1, hlt, by omega, hs_mem⟩, fun ⟨iv, jv, hjv_len, hjv_u, hv_blk⟩ ↦ ?_⟩
    have hsi : c s = i := (colorSCCList_spec hT hfeas i).1 (pVec i - 1) hlt |>.2 s hs_mem
    have hiv : iv = i :=
      ((colorSCCList_spec hT hfeas iv).1 jv hjv_len |>.2 s hv_blk).symm.trans hsi
    subst hiv; simp only [Function.update_self] at hjv_u
    exact Finset.disjoint_left.mp
      ((colorSCCList_spec hT hfeas iv).2.1 jv (pVec iv - 1) hjv_len hlt hjv_u).1 hv_blk hs_mem

/-- When the last block of color `i` in `V(pVec)` is `{s}`, `backwardArcFinset` for
`Function.update pVec i (pVec i - 1)` coincides with `outArcFinsetIn T c pVec s`. -/
theorem backwardArcFinset_update_eq_outArcFinsetIn [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {pVec : Fin q → ℕ} {i : Fin q}
    (hpos : 0 < pVec i) (hlt : pVec i - 1 < (colorSCCList T c i).length) {s : V}
    (hsing : (colorSCCList T c i)[pVec i - 1]'hlt = {s}) :
    backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec =
      outArcFinsetIn T c pVec s := by
  have hsdiff := prefixVertexFinset_sdiff_update_singleton hT hfeas hpos hlt hsing
  have hsub : prefixVertexFinset T c (Function.update pVec i (pVec i - 1)) ⊆
      prefixVertexFinset T c pVec := prefixVertexFinset_mono fun j ↦ by
    by_cases hj : j = i <;> simp [Function.update, hj]
  ext ⟨u, v⟩
  simp only [backwardArcFinset, outArcFinsetIn, hsdiff, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨⟨hu, hv⟩, huv⟩ ↦ ⟨v, ⟨hsub hv, hu ▸ huv⟩, hu.symm, rfl⟩,
    fun ⟨w, ⟨hw_p, hsw⟩, hu, hw⟩ ↦ ⟨⟨hu.symm, ?_⟩, hu ▸ hw ▸ hsw⟩⟩
  by_contra hnot
  have hw_in := hsdiff ▸ Finset.mem_sdiff.mpr ⟨hw_p, hw ▸ hnot⟩
  exact hT.isLoopless s ((Finset.mem_singleton.mp hw_in) ▸ hsw)

/-- Minimum size of a colorful `$S$-feedback arc set` of `T[V(pVec)]` (`main.tex:1735`). -/
noncomputable def prefixColorfulSfas [Fintype V] [LinearOrder V] (T : Digraph V)
    [DecidableRel T.Adj] (S : Set V) {q : ℕ} (c : V → Fin q) (pVec : Fin q → ℕ) : ℕ :=
  colorfulSfas (T.induce (prefixVertexFinset T c pVec : Set V)) {v | (v : V) ∈ S} (fun v ↦ c v.1)

/-- Computable set of strict respecting predecessors `qVec ⊥ pVec` (`qVec ≠ pVec`). -/
def respectingPredecessors [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) (pVec : Fin q → ℕ) :
    Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun i ↦ Finset.range (pVec i + 1)).filter fun qVec ↦
    qVec ≠ pVec ∧ ∀ v ∈ prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec, v ∉ S

/-- Computable set of color indices `i` whose last block in `V(pVec)` contains a terminal `s ∈ S`
(hence is a terminal singleton `{s}` under `IsColorFeasible`). -/
def terminalLastColors [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) (pVec : Fin q → ℕ) :
    Finset (Fin q) :=
  Finset.univ.filter fun i ↦
    0 < pVec i ∧ ∃ hlt : pVec i - 1 < (colorSCCList T c i).length,
      ∃ s ∈ (colorSCCList T c i)[pVec i - 1]'hlt, s ∈ S

theorem mem_respectingPredecessors_iff [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q}
    {pVec qVec : Fin q → ℕ} :
    qVec ∈ respectingPredecessors T S c pVec ↔ qVec ≠ pVec ∧ Respects T S c qVec pVec := by
  simp only [respectingPredecessors, Respects, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff]; tauto

theorem respectingPredecessors_subset_mathscrZ [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q}
    {pVec : Fin q → ℕ} (hp : pVec ∈ mathscrZ T c) :
    respectingPredecessors T S c pVec ⊆ mathscrZ T c := fun _ hq ↦
  mem_mathscrZ_iff.mpr fun i ↦
    ((mem_respectingPredecessors_iff.mp hq).2.1 i).trans (mem_mathscrZ_iff.mp hp i)

end PrefixDPDefs

/-! ### 3. Counterexample to Unguarded `\label{equ:onee}` on `Fin 4` -/

section EquOneeCounterexample

/-- Concrete 4-vertex tournament with `0 → 1`, `1 → 2`, `1 → 3`, `2 → 3`, `2 → 0`, `3 → 0`
witnessing that Term 2 of `\label{equ:onee}` (`main.tex:1738`) fails without restricting `s` to be
the last vertex of its color class. -/
def equOneeCounterexampleDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0)

instance instDecidableRelEquOneeCounterexample : DecidableRel equOneeCounterexampleDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- **Concrete `Fin 4` counterexample to unguarded `\label{equ:onee}`** (`main.tex:1738`):
on `T = equOneeCounterexampleDigraph`, `S = {0}`, and `c = ![0, 0, 1, 2]`, `T` is a color-feasible
tournament whose monochromatic SCCs are all singletons, `colorfulSfas T S c = 2`, yet the
unguarded second term of `\label{equ:onee}` at `s = 0` evaluates to
`colorfulSfas(T[V \ {0}]) + |N⁺(0) ∩ V| = 0 + 1 = 1 ≠ 2`. -/
theorem not_equ_onee_unguarded_fin_four :
    let T := equOneeCounterexampleDigraph
    let S : Set (Fin 4) := {0}
    let c : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    T.IsTournament ∧ IsColorFeasible T S c ∧
      (∀ i : Fin 3, ∀ B ∈ colorSCCList T c i, B.card = 1) ∧
      colorfulSfas T S c = 2 ∧
      colorfulSfas (T.induce (Set.univ \ {0})) {v | (v : Fin 4) ∈ S} (fun v ↦ c v.1) +
        (Finset.univ.filter fun v : Fin 4 ↦ T.Adj 0 v).card = 1 := by
  dsimp only
  let T := equOneeCounterexampleDigraph
  let S : Set (Fin 4) := {0}
  let c : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  have hT : T.IsTournament := (Digraph.isTournament_iff_isLoopless_and_forall_ne).mpr
    ⟨fun u ↦ by fin_cases u <;> decide, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hfeas : IsColorFeasible T S c := (checkColorFeasible_eq_true_iff hT).mp (by decide)
  have hmono_lt : ∀ x y : Fin 4, c x = c y → T.Adj x y → x < y := by decide
  have hsing : ∀ i : Fin 3, ∀ B ∈ colorSCCList T c i, B.card = 1 := by
    intro i B hB; obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hB
    obtain ⟨u, hu⟩ := (colorSCCList_spec hT hfeas i).1 a ha |>.1
    have hle_of_rt : ∀ {x y : colorClass c i},
        ReflTransGen (T.induce (colorClass c i)).Adj x y → x.1 ≤ y.1 := by
      intro x y hxy; induction hxy with
      | refl => exact le_rfl
      | @tail p r _ hpr ih =>
        exact ih.trans (hmono_lt p.1 r.1 (p.2.trans r.2.symm) (Digraph.induce_adj.mp hpr)).le
    have hBeq : (colorSCCList T c i)[a]'ha = {u} := by
      ext v; simp only [Finset.mem_singleton]
      refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hu⟩
      obtain ⟨_, _, h1⟩ := (colorSCCList_spec hT hfeas i).2.2.1 a ha u hu v hv
      obtain ⟨_, _, h2⟩ := (colorSCCList_spec hT hfeas i).2.2.1 a ha v hv u hu
      exact le_antisymm (hle_of_rt h2) (hle_of_rt h1)
    rw [hBeq, Finset.card_singleton]
  have hF0_del : IsColoredSFeedbackArcSet T S c {(1, 2), (1, 3)} := by
    have h0_out : ∀ v : Fin 4, T.Adj 0 v → v = 1 := by decide
    have h1_out : ∀ v : Fin 4, T.Adj 1 v → v = 2 ∨ v = 3 := by decide
    refine ⟨⟨fun e he ↦ ?_, ?_⟩, fun e he ↦ by rcases he with rfl | rfl <;> decide⟩
    · rcases he with rfl | rfl
      exacts [(by decide : T.Adj 1 2), (by decide : T.Adj 1 3)]
    · rw [isSAcyclic_iff_forall_not_transGen]
      intro s hs htr; rw [Set.mem_singleton_iff] at hs; subst hs
      rcases TransGen.head'_iff.mp htr with ⟨w, h0w, hw0⟩
      obtain rfl : w = 1 := h0_out w h0w.1
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hw0 with h10 | htr1
      · exact absurd h10 (by decide)
      · rcases TransGen.head'_iff.mp htr1 with ⟨z, h1z, _⟩
        rcases h1_out z h1z.1 with rfl | rfl
        exacts [h1z.2 (Set.mem_insert _ _), h1z.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  have hsfas_eq : colorfulSfas T S c = 2 := by
    refine le_antisymm ((colorfulSfas_le_of_isColoredSFeedbackArcSet hT.isLoopless
      hF0_del).trans_eq (Set.ncard_pair (by decide))) ?_
    rw [colorfulSfas_eq_sInf_del hT.isLoopless S c]
    refine le_csInf ⟨2, {(1, 2), (1, 3)}, Set.toFinite _, Set.ncard_pair (by decide), hF0_del⟩ ?_
    rintro m ⟨F, hFfin, rfl, ⟨_, hFacyc⟩, hFcol⟩
    have h01_not : (0, 1) ∉ F := fun h ↦ hFcol h (by decide)
    have hhit : ∀ k : Fin 4, T.Adj 1 k → T.Adj k 0 → (1, k) ∈ F ∨ (k, 0) ∈ F := fun k h1k hk0 ↦ by
      by_contra h; push Not at h
      exact (isSAcyclic_iff_forall_not_transGen.mp hFacyc) 0 rfl
        (((TransGen.single ⟨by decide, h01_not⟩).tail ⟨h1k, h.1⟩).tail ⟨hk0, h.2⟩)
    rcases hhit 2 (by decide) (by decide) with h2 | h2 <;>
      rcases hhit 3 (by decide) (by decide) with h3 | h3
    all_goals
      have hcard2 := Set.ncard_le_ncard (Set.pair_subset_iff.mpr ⟨h2, h3⟩) hFfin
      rwa [Set.ncard_pair (by decide)] at hcard2
  have hzero :
      colorfulSfas (T.induce (Set.univ \ {0})) {v | (v : Fin 4) ∈ S} (fun v ↦ c v.1) = 0 :=
    Nat.eq_zero_of_le_zero ((colorfulSfas_le_of_isColoredSFeedbackArcSetRev (F := ∅)
      ⟨⟨Set.empty_subset _, isSAcyclic_iff_forall_not_transGen.mpr fun s hs _ ↦ s.2.2 hs⟩,
        isColorfulArcSet_empty _⟩).trans_eq (Set.ncard_empty _))
  have hout : (Finset.univ.filter fun v : Fin 4 ↦ T.Adj 0 v).card = 1 := by decide
  exact ⟨hT, hfeas, hsing, hsfas_eq, by rw [hzero, hout]⟩

end EquOneeCounterexample

/-! ### 4. Repaired Dynamic Programming Recurrence (`equ:onee`) -/

section RepairedRecurrence
variable {V : Type*}

private def liftArcSet (U : Set V) (F : Set (↥U × ↥U)) : Set (V × V) :=
  (fun e : ↥U × ↥U ↦ (e.1.1, e.2.1)) '' F

private def restrictArcSet (U : Set V) (F : Set (V × V)) : Set (↥U × ↥U) :=
  {e : ↥U × ↥U | (e.1.1, e.2.1) ∈ F}

private lemma ncard_liftArcSet {U : Set V} (F : Set (↥U × ↥U)) :
    (liftArcSet U F).ncard = F.ncard :=
  Set.ncard_image_of_injective F fun _ _ h ↦
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)

private lemma ncard_restrictArcSet_of_subset {U : Set V} {F : Set (V × V)}
    (hsub : F ⊆ U ×ˢ U) : (restrictArcSet U F).ncard = F.ncard := by
  have heq : liftArcSet U (restrictArcSet U F) = F := by
    ext ⟨a, b⟩
    simp only [liftArcSet, restrictArcSet, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, _⟩, h, ha, hb⟩ ↦ ha ▸ hb ▸ h,
      fun h ↦ ⟨(⟨a, (hsub h).1⟩, ⟨b, (hsub h).2⟩), h, rfl, rfl⟩⟩
  rw [← ncard_liftArcSet, heq]

private lemma deleteArcs_induce_liftArcSet (D : Digraph V) (U : Set V) (F₀ : Set (↥U × ↥U)) :
    (deleteArcs D (liftArcSet U F₀)).induce U = deleteArcs (D.induce U) F₀ := by
  ext a b; simp only [Digraph.induce_adj, deleteArcs_adj, liftArcSet, Set.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hf ↦ h2 ⟨(a, b), hf, rfl, rfl⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨⟨a', b'⟩, hf, ha, hb⟩ ↦
      h2 (by convert hf using 1; exact Prod.ext (Subtype.ext ha.symm) (Subtype.ext hb.symm))⟩⟩

private lemma isSAcyclic_induce_univ_iff {D : Digraph V} {S : Set V} :
    IsSAcyclic (D.induce Set.univ) {v | (v : V) ∈ S} ↔ IsSAcyclic D S := by
  simp only [isSAcyclic_iff_forall_not_transGen]
  refine ⟨fun h s hs htr ↦ ?_, fun h s hs htr ↦ ?_⟩
  · have hlift : ∀ {a b : V}, TransGen D.Adj a b →
        TransGen (D.induce Set.univ).Adj ⟨a, trivial⟩ ⟨b, trivial⟩ := by
      intro a b hab; induction hab with
      | single h1 => exact .single (Digraph.induce_adj.mpr h1)
      | tail _ h1 ih => exact ih.tail (Digraph.induce_adj.mpr h1)
    exact h ⟨s, trivial⟩ hs (hlift htr)
  · have hlift : ∀ {a b : (Set.univ : Set V)}, TransGen (D.induce Set.univ).Adj a b →
        TransGen D.Adj a.1 b.1 := by
      intro a b hab; induction hab with
      | single h1 => exact .single (Digraph.induce_adj.mp h1)
      | tail _ h1 ih => exact ih.tail (Digraph.induce_adj.mp h1)
    exact h s.1 hs (hlift htr)

/-- Any colorful deletion `$S$-FAS` of `T[U]` represented as a subset `F ⊆ (U ×ˢ U) ∩ T.arcSet`
bounds `colorfulSfas (T.induce U)` from above. -/
private lemma colorfulSfas_induce_le_of_set [Finite V] {T : Digraph V} (hT : T.IsLoopless)
    {S : Set V} {q : ℕ} {c : V → Fin q} {U : Set V} {F : Set (V × V)}
    (hFU : F ⊆ U ×ˢ U) (hFT : F ⊆ T.arcSet) (hFcol : IsColorfulArcSet c F)
    (hFacyc : IsSAcyclic ((deleteArcs T F).induce U) {v | (v : V) ∈ S}) :
    colorfulSfas (T.induce U) {v | (v : V) ∈ S} (fun v ↦ c v.1) ≤ F.ncard := by
  have hdel : IsColoredSFeedbackArcSet (T.induce U) {v | (v : V) ∈ S} (fun v ↦ c v.1)
      (restrictArcSet U F) := by
    refine ⟨⟨fun e he ↦ Digraph.induce_adj.mpr (hFT he), ?_⟩, fun e he ↦ hFcol he⟩
    have heq : deleteArcs (T.induce U) (restrictArcSet U F) = (deleteArcs T F).induce U := by
      ext a b; simp [deleteArcs_adj, Digraph.induce_adj, restrictArcSet]
    rwa [heq]
  exact (colorfulSfas_le_of_isColoredSFeedbackArcSet (fun v h ↦ hT v.1 (Digraph.induce_adj.mp h))
    hdel).trans_eq (ncard_restrictArcSet_of_subset hFU)

/-- Color-feasibility is hereditary on every induced subtournament `T[U]`. -/
theorem isColorFeasible_induce {T : Digraph V} {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) (U : Set V) :
    IsColorFeasible (T.induce U) {v | (v : V) ∈ S} (fun v ↦ c v.1) := by
  intro i; rw [isSAcyclic_iff_forall_not_transGen]
  intro s hs htr
  have hlift : ∀ {a b : colorClass (fun v : U ↦ c v.1) i},
      TransGen ((T.induce U).induce (colorClass (fun v : U ↦ c v.1) i)).Adj a b →
      TransGen (T.induce (colorClass c i)).Adj ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩ := by
    intro a b hab; induction hab with
    | @single y h =>
      have h1 := Digraph.induce_adj.mp h
      have h2 := Digraph.induce_adj.mp h1
      exact .single (Digraph.induce_adj.mpr h2)
    | @tail x y _ h ih =>
      have h1 := Digraph.induce_adj.mp h
      have h2 := Digraph.induce_adj.mp h1
      exact ih.tail (Digraph.induce_adj.mpr h2)
  exact (isSAcyclic_iff_forall_not_transGen.mp (hfeas i)) ⟨s.1.1, s.2⟩ hs (hlift htr)

/-- At `topPrefixVec T c`, `prefixColorfulSfas` equals `colorfulSfas T S c`. -/
theorem prefixColorfulSfas_topPrefixVec [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) :
    prefixColorfulSfas T S c (topPrefixVec T c) = colorfulSfas T S c := by
  have huniv : (prefixVertexFinset T c (topPrefixVec T c) : Set V) = Set.univ := by
    rw [prefixVertexFinset_topPrefixVec hT hfeas, Finset.coe_univ]
  unfold prefixColorfulSfas; rw [huniv]
  apply le_antisymm
  · obtain ⟨F, hcard, hF⟩ := exists_isColoredSFeedbackArcSetRev_ncard_eq hT.isLoopless hfeas
    have hFdel := hF.to_del
    exact (colorfulSfas_induce_le_of_set hT.isLoopless (fun _ _ ↦ ⟨trivial, trivial⟩)
      hFdel.1.1 hFdel.2 (isSAcyclic_induce_univ_iff.mpr hFdel.1.2)).trans_eq hcard
  · obtain ⟨F, hcard, hF⟩ := exists_isColoredSFeedbackArcSetRev_ncard_eq
      (hT.induce Set.univ).isLoopless (isColorFeasible_induce hfeas Set.univ)
    have hFdel := hF.to_del
    have hdel : IsColoredSFeedbackArcSet T S c (liftArcSet Set.univ F) :=
      ⟨⟨fun e ⟨e', he', heq⟩ ↦ heq ▸ Digraph.induce_adj.mp (hFdel.1.1 he'),
        isSAcyclic_induce_univ_iff.mp (by rw [deleteArcs_induce_liftArcSet]; exact hFdel.1.2)⟩,
        fun e ⟨e', he', heq⟩ ↦ heq ▸ hFdel.2 he'⟩
    exact (colorfulSfas_le_of_isColoredSFeedbackArcSet hT.isLoopless hdel).trans_eq
      ((ncard_liftArcSet F).trans hcard)

/-- Base case of `\label{equ:onee}` (`main.tex:1735`): when `V(pVec) ∩ S = ∅`,
`prefixColorfulSfas T S c pVec = 0`. -/
theorem prefixColorfulSfas_eq_zero_of_disjoint_S [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] {S : Set V} {q : ℕ} {c : V → Fin q} {pVec : Fin q → ℕ}
    (hdisj : ∀ v ∈ prefixVertexFinset T c pVec, v ∉ S) :
    prefixColorfulSfas T S c pVec = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hemp : IsColoredSFeedbackArcSetRev (T.induce (prefixVertexFinset T c pVec : Set V))
      {v | (v : V) ∈ S} (fun v ↦ c v.1) ∅ :=
    ⟨⟨Set.empty_subset _, isSAcyclic_iff_forall_not_transGen.mpr fun s hs _ ↦ hdisj s.1 s.2 hs⟩,
      isColorfulArcSet_empty _⟩
  simpa [prefixColorfulSfas] using colorfulSfas_le_of_isColoredSFeedbackArcSetRev hemp

/-- Unified upper-bound step (`LHS ≤ RHS`) for both cases of `\label{equ:onee}`:
combining any colorful deletion solution `F_q` on `V(qVec)` with `backwardArcFinset T c qVec pVec`
yields a colorful deletion solution on `V(pVec)` whenever `V(pVec) \ V(qVec)` either contains no
terminal or is a singleton `{s}`. -/
private lemma union_backwardArcFinset_isColoredSFAS [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {qVec pVec : Fin q → ℕ} (hle : ∀ i, qVec i ≤ pVec i)
    (hsuff : (∀ v ∈ prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec, v ∉ S) ∨
      ∃ s : V, prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec = {s})
    {F_q : Set (V × V)}
    (hFqU : F_q ⊆ (prefixVertexFinset T c qVec : Set V) ×ˢ (prefixVertexFinset T c qVec : Set V))
    (hFqT : F_q ⊆ T.arcSet) (hFqCol : IsColorfulArcSet c F_q)
    (hFqAcyc : IsSAcyclic ((deleteArcs T F_q).induce (prefixVertexFinset T c qVec : Set V))
      {v | (v : V) ∈ S}) :
    let F := F_q ∪ (backwardArcFinset T c qVec pVec : Set (V × V))
    F ⊆ (prefixVertexFinset T c pVec : Set V) ×ˢ (prefixVertexFinset T c pVec : Set V) ∧
    F ⊆ T.arcSet ∧ IsColorfulArcSet c F ∧
    IsSAcyclic ((deleteArcs T F).induce (prefixVertexFinset T c pVec : Set V)) {v | (v : V) ∈ S} ∧
    Disjoint F_q (backwardArcFinset T c qVec pVec : Set (V × V)) := by
  let U := prefixVertexFinset T c pVec
  let W := prefixVertexFinset T c qVec
  let B := backwardArcFinset T c qVec pVec
  have hWU : W ⊆ U := prefixVertexFinset_mono hle
  have hB_sub : (B : Set (V × V)) ⊆ (U : Set V) ×ˢ (U : Set V) := fun ⟨a, b⟩ hab ↦ by
    simp only [B, backwardArcFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff] at hab
    exact ⟨hab.1.1.1, hWU hab.1.2⟩
  have hB_T : (B : Set (V × V)) ⊆ T.arcSet := fun ⟨a, b⟩ hab ↦ by
    simp only [B, backwardArcFinset, Finset.mem_coe, Finset.mem_filter] at hab; exact hab.2
  have hdisj : Disjoint F_q (B : Set (V × V)) := Set.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
    simp only [B, backwardArcFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff] at h2
    exact h2.1.1.2 (hFqU h1).1
  refine ⟨Set.union_subset (hFqU.trans (Set.prod_mono hWU hWU)) hB_sub,
    Set.union_subset hFqT hB_T,
    fun e he ↦ he.elim (fun h ↦ hFqCol h) (fun h ↦ backwardArcFinset_colorful hT hfeas h),
    ?_, hdisj⟩
  rw [isSAcyclic_iff_forall_not_transGen]; intro s hs htr
  have hno_back : ∀ {a b : ↥(U : Set V)},
      ((deleteArcs T (F_q ∪ (B : Set (V × V)))).induce (U : Set V)).Adj a b →
      a.1 ∉ W → b.1 ∉ W := fun {a b} hab ha hb ↦ by
    have h1 := Digraph.induce_adj.mp hab
    exact h1.2 (.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨a.2, ha⟩, hb⟩, h1.1⟩))
  by_cases hsW : s.1 ∈ W
  · have htr_W : ∀ {a b : ↥(U : Set V)},
        TransGen ((deleteArcs T (F_q ∪ (B : Set (V × V)))).induce (U : Set V)).Adj a b →
        (ha : a.1 ∈ W) → (hb : b.1 ∈ W) →
        TransGen ((deleteArcs T F_q).induce (W : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b hab; induction hab with
      | @single y h =>
        intro ha hy; have h1 := Digraph.induce_adj.mp h
        exact .single (Digraph.induce_adj.mpr ⟨h1.1, fun hf ↦ h1.2 (.inl hf)⟩)
      | @tail x y _ hxy ih =>
        intro ha hy
        have hx : x.1 ∈ W := by by_contra hx; exact hno_back hxy hx hy
        have h1 := Digraph.induce_adj.mp hxy
        exact (ih ha hx).tail (Digraph.induce_adj.mpr ⟨h1.1, fun hf ↦ h1.2 (.inl hf)⟩)
    exact (isSAcyclic_iff_forall_not_transGen.mp hFqAcyc) ⟨s.1, hsW⟩ hs (htr_W htr hsW hsW)
  · rcases hsuff with hnoS | ⟨s₀, hs₀⟩
    · exact hnoS s.1 (Finset.mem_sdiff.mpr ⟨s.2, hsW⟩) hs
    · rcases TransGen.head'_iff.mp htr with ⟨w, hsw, _⟩
      have hw_notW : w.1 ∉ W := hno_back hsw hsW
      have hs_eq : s.1 = s₀ := Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_sdiff.mpr ⟨s.2, hsW⟩)
      have hw_eq : w.1 = s₀ := Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_sdiff.mpr ⟨w.2, hw_notW⟩)
      have h1 := (Digraph.induce_adj.mp hsw).1
      rw [hs_eq, hw_eq] at h1
      exact hT.isLoopless s₀ h1

private lemma prefixColorfulSfas_le_of_cut [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {qVec pVec : Fin q → ℕ} (hle : ∀ i, qVec i ≤ pVec i)
    (hsuff : (∀ v ∈ prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec, v ∉ S) ∨
      ∃ s : V, prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec = {s}) :
    prefixColorfulSfas T S c pVec ≤
      prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card := by
  let W := prefixVertexFinset T c qVec
  obtain ⟨F₀, hcard₀, hF₀⟩ := exists_isColoredSFeedbackArcSetRev_ncard_eq
    (hT.induce (W : Set V)).isLoopless (isColorFeasible_induce hfeas (W : Set V))
  let F_q := liftArcSet (W : Set V) F₀
  have hF₀del := hF₀.to_del
  have hFqU : F_q ⊆ (W : Set V) ×ˢ (W : Set V) := fun _ ⟨e, _, heq⟩ ↦ heq ▸ ⟨e.1.2, e.2.2⟩
  have hFqT : F_q ⊆ T.arcSet := fun _ ⟨e, he, heq⟩ ↦ heq ▸ Digraph.induce_adj.mp (hF₀del.1.1 he)
  have hFqCol : IsColorfulArcSet c F_q := fun _ ⟨e, he, heq⟩ ↦ heq ▸ hF₀del.2 he
  have hFqAcyc : IsSAcyclic ((deleteArcs T F_q).induce (W : Set V)) {v | (v : V) ∈ S} := by
    rw [deleteArcs_induce_liftArcSet]; exact hF₀del.1.2
  obtain ⟨hFU, hFT, hFcol, hFacyc, hdisj⟩ := union_backwardArcFinset_isColoredSFAS hT hfeas hle
    hsuff hFqU hFqT hFqCol hFqAcyc
  have hle' := colorfulSfas_induce_le_of_set hT.isLoopless hFU hFT hFcol hFacyc
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ncard_liftArcSet, hcard₀,
    Set.ncard_coe_finset] at hle'
  exact hle'

/-- Type-1 upper bound (`LHS ≤ RHS`): for any `qVec` respecting `pVec`,
`prefixColorfulSfas pVec ≤ prefixColorfulSfas qVec + |A^←(qVec, pVec)|`. -/
theorem prefixColorfulSfas_le_of_respects [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {q : ℕ}
    {c : V → Fin q} (hfeas : IsColorFeasible T S c) {qVec pVec : Fin q → ℕ}
    (hq : Respects T S c qVec pVec) :
    prefixColorfulSfas T S c pVec ≤
      prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card :=
  prefixColorfulSfas_le_of_cut hT hfeas hq.1 (.inl hq.2)

/-- Type-2 upper bound (`LHS ≤ RHS`): for any color `i ∈ terminalLastColors T S c pVec`,
`prefixColorfulSfas pVec ≤ prefixColorfulSfas (update pVec i (pVec i - 1)) + |N⁺(s) ∩ V(pVec)|`. -/
theorem prefixColorfulSfas_le_of_terminalLast [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ}
    {c : V → Fin q} (hfeas : IsColorFeasible T S c) {pVec : Fin q → ℕ} {i : Fin q}
    (hi : i ∈ terminalLastColors T S c pVec) :
    prefixColorfulSfas T S c pVec ≤
      prefixColorfulSfas T S c (Function.update pVec i (pVec i - 1)) +
        (backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec).card := by
  obtain ⟨_, hpos, hlt, s, hs_blk, hsS⟩ := Finset.mem_filter.mp hi
  have hsing : (colorSCCList T c i)[pVec i - 1]'hlt = {s} :=
    (colorSCCList_spec hT hfeas i).2.2.2.2 (pVec i - 1) hlt s hs_blk hsS
  exact prefixColorfulSfas_le_of_cut hT hfeas
    (fun j ↦ by by_cases hj : j = i <;> simp [hj])
    (.inr ⟨s, prefixVertexFinset_sdiff_update_singleton hT hfeas hpos hlt hsing⟩)

/-- Lower-bound decomposition (`RHS ≤ LHS`) of `\label{equ:onee}` (`main.tex:1799-1802`):
whenever `V(pVec) ∩ S` is nonempty and `pVec ∈ mathscrZ T c`, some valid Type-1 or Type-2
predecessor achieves cost at most `prefixColorfulSfas T S c pVec`. -/
theorem exists_transition_le_prefixColorfulSfas [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ}
    {c : V → Fin q} (hfeas : IsColorFeasible T S c) {pVec : Fin q → ℕ}
    (hp : pVec ∈ mathscrZ T c) (hS : ∃ s ∈ prefixVertexFinset T c pVec, s ∈ S) :
    (∃ qVec ∈ respectingPredecessors T S c pVec,
      prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card ≤
        prefixColorfulSfas T S c pVec) ∨
    (∃ i ∈ terminalLastColors T S c pVec,
      prefixColorfulSfas T S c (Function.update pVec i (pVec i - 1)) +
        (backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec).card ≤
        prefixColorfulSfas T S c pVec) := by
  classical
  let U := prefixVertexFinset T c pVec
  have hT_U : (T.induce (U : Set V)).IsTournament := hT.induce (U : Set V)
  obtain ⟨F, hFcard, hF⟩ := exists_isColoredSFeedbackArcSetRev_ncard_eq hT_U.isLoopless
    (isColorFeasible_induce hfeas (U : Set V))
  let T' := reverseArcs (T.induce (U : Set V)) F
  have hT' : T'.IsTournament := isTournament_reverseArcs hT_U hF.1.1
  obtain ⟨ord⟩ := (nonempty_sTopologicalOrdering_iff hT' (S := {v | (v : V) ∈ S})).mpr
    ((isSAcyclic_iff_not_exists_isSTriangle hT').mp hF.1.2)
  obtain ⟨s₀, hs₀U, _⟩ := hS
  have hlen_pos : 0 < ord.length := by have := (ord.idx ⟨s₀, hs₀U⟩).isLt; omega
  let lastIdx : Fin ord.length := ⟨ord.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
  have hidx_le_last : ∀ x : ↥(U : Set V), ord.idx x ≤ lastIdx := fun x ↦ by
    change (ord.idx x).val ≤ ord.length - 1; have := (ord.idx x).isLt; omega
  have hmono_T' : ∀ {a b : ↥(U : Set V)}, c a.1 = c b.1 → T.Adj a.1 b.1 → T'.Adj a b :=
    fun {a b} hcol hab ↦ by
      rw [reverseArcs_adj]; exact ⟨.inl (Digraph.induce_adj.mpr hab), fun hmem ↦ hF.2 hmem hcol⟩
  have hcost_of_cut : ∀ qVec : Fin q → ℕ, (∀ i, qVec i ≤ pVec i) →
      (∀ v : V, v ∈ prefixVertexFinset T c qVec ↔
        ∃ hv : v ∈ U, ord.idx ⟨v, hv⟩ < lastIdx) →
      prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card ≤
        prefixColorfulSfas T S c pVec := by
    intro qVec hqle hW_iff
    let W := prefixVertexFinset T c qVec
    have hWU : W ⊆ U := prefixVertexFinset_mono hqle
    let F_W : Set (↥(W : Set V) × ↥(W : Set V)) :=
      {e | ((⟨e.1.1, hWU e.1.2⟩, ⟨e.2.1, hWU e.2.2⟩) : ↥(U : Set V) × ↥(U : Set V)) ∈ F}
    have hF_W_rev : IsColoredSFeedbackArcSetRev (T.induce (W : Set V)) {v | (v : V) ∈ S}
        (fun v ↦ c v.1) F_W := by
      refine ⟨⟨fun e he ↦ by
        have h1 := Digraph.induce_adj.mp (hF.1.1 he)
        exact Digraph.induce_adj.mpr h1, ?_⟩, fun e he ↦ hF.2 he⟩
      rw [isSAcyclic_iff_forall_not_transGen]; intro s hs htr
      have hlift : ∀ {a b : ↥(W : Set V)},
          TransGen (reverseArcs (T.induce (W : Set V)) F_W).Adj a b →
          TransGen T'.Adj ⟨a.1, hWU a.2⟩ ⟨b.1, hWU b.2⟩ := by
        intro a b hab; induction hab with
        | @single y h =>
          rw [reverseArcs_adj] at h
          refine .single ?_; rw [reverseArcs_adj]
          exact ⟨h.1.imp (fun h1 ↦ by
            have h2 := Digraph.induce_adj.mp h1; exact Digraph.induce_adj.mpr h2) id, h.2⟩
        | @tail x y _ h ih =>
          rw [reverseArcs_adj] at h
          refine ih.tail ?_; rw [reverseArcs_adj]
          exact ⟨h.1.imp (fun h1 ↦ by
            have h2 := Digraph.induce_adj.mp h1; exact Digraph.induce_adj.mpr h2) id, h.2⟩
      exact (isSAcyclic_iff_forall_not_transGen.mp hF.1.2) ⟨s.1, hWU s.2⟩ hs (hlift htr)
    have hB_sub : (backwardArcFinset T c qVec pVec : Set (V × V)) ⊆ liftArcSet (U : Set V) F := by
      intro ⟨u, v⟩ huv
      simp only [backwardArcFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff] at huv
      obtain ⟨⟨⟨huU, hu_notW⟩, hvW⟩, hadj⟩ := huv
      have hu_last : ord.idx ⟨u, huU⟩ = lastIdx :=
        le_antisymm (hidx_le_last ⟨u, huU⟩)
          (not_lt.mp fun hlt ↦ hu_notW ((hW_iff u).mpr ⟨huU, hlt⟩))
      obtain ⟨hvU, hv_lt⟩ := (hW_iff v).mp hvW
      have hmemF : ((⟨u, huU⟩, ⟨v, hvU⟩) : ↥(U : Set V) × ↥(U : Set V)) ∈ F := by
        by_contra hnotF
        have hT'uv : T'.Adj ⟨u, huU⟩ ⟨v, hvU⟩ := by
          rw [reverseArcs_adj]; exact ⟨.inl (Digraph.induce_adj.mpr hadj), hnotF⟩
        have hle' := ord.idx_le_of_adj hT'.isOriented hT'uv
        rw [hu_last] at hle'; exact not_le_of_gt hv_lt hle'
      exact ⟨(⟨u, huU⟩, ⟨v, hvU⟩), hmemF, rfl⟩
    have hFW_sub : liftArcSet (W : Set V) F_W ⊆ liftArcSet (U : Set V) F :=
      fun _ ⟨e, he, heq⟩ ↦ ⟨(⟨e.1.1, hWU e.1.2⟩, ⟨e.2.1, hWU e.2.2⟩), he, heq⟩
    have hdisj : Disjoint (liftArcSet (W : Set V) F_W)
        (backwardArcFinset T c qVec pVec : Set (V × V)) :=
      Set.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
        obtain ⟨e, _, heq⟩ := h1
        have haW : a ∈ W := (Prod.mk.inj heq).1 ▸ e.1.2
        simp only [backwardArcFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_sdiff] at h2
        exact h2.1.1.2 haW
    have hcard_le : (liftArcSet (W : Set V) F_W).ncard + (backwardArcFinset T c qVec pVec).card ≤
        (liftArcSet (U : Set V) F).ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact Set.ncard_le_ncard (Set.union_subset hFW_sub hB_sub) (Set.toFinite _)
    rw [ncard_liftArcSet, ncard_liftArcSet, hFcard] at hcard_le
    exact (Nat.add_le_add_right (colorfulSfas_le_of_isColoredSFeedbackArcSetRev hF_W_rev) _).trans
      hcard_le
  by_cases hlastS : ∃ s : ↥(U : Set V), s ∈ ord.part lastIdx ∧ s.1 ∈ S
  · obtain ⟨s, hs_part, hsS⟩ := hlastS
    have hs_idx : ord.idx s = lastIdx := ord.idx_eq_iff.mpr hs_part
    have hpart_sing : ord.part lastIdx = {s} := hs_idx ▸ ord.part_idx_of_mem_S hsS
    obtain ⟨i, j, hj_len, hj_p, hs_blk⟩ := mem_prefixVertexFinset_iff.mp s.2
    have hsi : c s.1 = i := (colorSCCList_spec hT hfeas i).1 j hj_len |>.2 s.1 hs_blk
    have hj_last : j = pVec i - 1 := by
      by_contra hne
      have hj1_lt : j + 1 < pVec i := by omega
      have hj1_len : j + 1 < (colorSCCList T c i).length :=
        lt_of_lt_of_le hj1_lt (mem_mathscrZ_iff.mp hp i)
      obtain ⟨v, hv_blk⟩ := (colorSCCList_spec hT hfeas i).1 (j + 1) hj1_len |>.1
      have hvU : v ∈ U := mem_prefixVertexFinset_iff.mpr ⟨i, j + 1, hj1_len, hj1_lt, hv_blk⟩
      have hvi : c v = i := (colorSCCList_spec hT hfeas i).1 (j + 1) hj1_len |>.2 v hv_blk
      have hsv : T.Adj s.1 v :=
        (colorSCCList_spec hT hfeas i).2.1 j (j + 1) hj_len hj1_len (Nat.lt_succ_self j) |>.2
          s.1 hs_blk v hv_blk
      have hlt' := ord.idx_lt_of_adj_of_mem_left hT'.isOriented hsS
        (hmono_T' (hsi.trans hvi.symm) hsv : T'.Adj s ⟨v, hvU⟩)
      rw [hs_idx] at hlt'; exact not_lt_of_ge (hidx_le_last ⟨v, hvU⟩) hlt'
    have hpos : 0 < pVec i := by omega
    have hlt_len : pVec i - 1 < (colorSCCList T c i).length := hj_last ▸ hj_len
    have hs_blk' : s.1 ∈ (colorSCCList T c i)[pVec i - 1]'hlt_len := by
      simpa [← hj_last] using hs_blk
    have hsing : (colorSCCList T c i)[pVec i - 1]'hlt_len = {s.1} :=
      (colorSCCList_spec hT hfeas i).2.2.2.2 (pVec i - 1) hlt_len s.1 hs_blk' hsS
    refine .inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt_len, s.1, hs_blk', hsS⟩, ?_⟩
    let qVec := Function.update pVec i (pVec i - 1)
    have hqle : ∀ r, qVec r ≤ pVec r := fun r ↦ by by_cases hr : r = i <;> simp [qVec, hr]
    have hsdiff := prefixVertexFinset_sdiff_update_singleton hT hfeas hpos hlt_len hsing
    refine hcost_of_cut qVec hqle fun v ↦ ⟨fun hvW ↦ ?_, fun ⟨hvU, hv_lt⟩ ↦ ?_⟩
    · have hvU : v ∈ U := prefixVertexFinset_mono hqle hvW
      refine ⟨hvU, lt_of_le_of_ne (hidx_le_last ⟨v, hvU⟩) fun heq ↦ ?_⟩
      have hv_in : (⟨v, hvU⟩ : ↥(U : Set V)) ∈ ord.part lastIdx := ord.idx_eq_iff.mp heq
      rw [hpart_sing, Set.mem_singleton_iff] at hv_in
      have hnot : s.1 ∉ prefixVertexFinset T c qVec :=
        (Finset.mem_sdiff.mp (hsdiff.symm ▸ Finset.mem_singleton_self s.1)).2
      exact hnot (congrArg Subtype.val hv_in ▸ hvW)
    · by_contra hv_notW
      have hveq : v = s.1 := Finset.mem_singleton.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hvU, hv_notW⟩)
      have hsub : (⟨v, hvU⟩ : ↥(U : Set V)) = s := Subtype.ext hveq
      exact lt_irrefl lastIdx (by rw [hsub, hs_idx] at hv_lt; exact hv_lt)
  · push Not at hlastS
    -- Each monochromatic SCC block L_i[a] (a < pVec i) has constant `ord.idx` inside T'
    have hblk_const : ∀ (i : Fin q) (a : ℕ) (ha : a < (colorSCCList T c i).length)
        (hap : a < pVec i) (u v : V) (hu : u ∈ (colorSCCList T c i)[a]'ha)
        (hv : v ∈ (colorSCCList T c i)[a]'ha),
        ord.idx ⟨u, mem_prefixVertexFinset_iff.mpr ⟨i, a, ha, hap, hu⟩⟩ =
          ord.idx ⟨v, mem_prefixVertexFinset_iff.mpr ⟨i, a, ha, hap, hv⟩⟩ := by
      intro i a ha hap u v hu hv
      have hspec := colorSCCList_spec hT hfeas i
      have hstep_in : ∀ {r t : colorClass c i},
          (T.induce (colorClass c i)).Adj r t → (ht : t.1 ∈ U) →
          ∃ hr : r.1 ∈ U, ord.idx ⟨r.1, hr⟩ ≤ ord.idx ⟨t.1, ht⟩ := by
        intro r t hrt ht
        have hrt' := Digraph.induce_adj.mp hrt
        obtain ⟨it, b, hb_len, hb_p, ht_blk⟩ := mem_prefixVertexFinset_iff.mp ht
        have hit : it = i :=
          ((colorSCCList_spec hT hfeas it).1 b hb_len |>.2 t.1 ht_blk).symm.trans t.2
        subst it
        obtain ⟨b', hb'_blk⟩ := hspec.2.2.2.1 r.1 r.2
        have hb'_le : b'.val ≤ b := not_lt.mp fun hlt ↦ hT.isOriented.not_adj_symm hrt'
          ((hspec.2.1 b b'.val hb_len b'.isLt hlt).2 t.1 ht_blk r.1 hb'_blk)
        have hr : r.1 ∈ U := mem_prefixVertexFinset_iff.mpr
          ⟨i, b'.val, b'.isLt, lt_of_le_of_lt hb'_le hb_p, hb'_blk⟩
        exact ⟨hr, ord.idx_le_of_adj hT'.isOriented (hmono_T' (r.2.trans t.2.symm) hrt')⟩
      have hrt_le : ∀ {x y : colorClass c i},
          ReflTransGen (T.induce (colorClass c i)).Adj x y → (hy : y.1 ∈ U) →
          ∃ hx : x.1 ∈ U, ord.idx ⟨x.1, hx⟩ ≤ ord.idx ⟨y.1, hy⟩ := by
        intro x y hxy hy
        induction hxy using ReflTransGen.head_induction_on with
        | refl => exact ⟨hy, le_rfl⟩
        | head hstep _ ih =>
          obtain ⟨hr, hr_le⟩ := ih
          obtain ⟨hx, hx_le⟩ := hstep_in hstep hr
          exact ⟨hx, hx_le.trans hr_le⟩
      obtain ⟨_, _, huv⟩ := hspec.2.2.1 a ha u hu v hv
      obtain ⟨_, _, hvu⟩ := hspec.2.2.1 a ha v hv u hu
      have huU : u ∈ U := mem_prefixVertexFinset_iff.mpr ⟨i, a, ha, hap, hu⟩
      have hvU : v ∈ U := mem_prefixVertexFinset_iff.mpr ⟨i, a, ha, hap, hv⟩
      exact le_antisymm (hrt_le huv hvU).2 (hrt_le hvu huU).2
    let isBefore : Fin q → ℕ → Prop := fun i a ↦
      ∃ ha : a < (colorSCCList T c i).length, ∃ hap : a < pVec i,
        ∀ v (hv : v ∈ (colorSCCList T c i)[a]'ha),
          ord.idx ⟨v, mem_prefixVertexFinset_iff.mpr ⟨i, a, ha, hap, hv⟩⟩ < lastIdx
    have hdown : ∀ (i : Fin q) (a b : ℕ), a < b → isBefore i b → isBefore i a := by
      intro i a b hab ⟨hb_len, hb_p, hb_lt⟩
      have ha_len : a < (colorSCCList T c i).length := hab.trans hb_len
      have ha_p : a < pVec i := hab.trans hb_p
      refine ⟨ha_len, ha_p, fun u hu ↦ ?_⟩
      obtain ⟨v, hv⟩ := (colorSCCList_spec hT hfeas i).1 b hb_len |>.1
      have hui : c u = i := (colorSCCList_spec hT hfeas i).1 a ha_len |>.2 u hu
      have hvi : c v = i := (colorSCCList_spec hT hfeas i).1 b hb_len |>.2 v hv
      have huv : T.Adj u v :=
        (colorSCCList_spec hT hfeas i).2.1 a b ha_len hb_len hab |>.2 u hu v hv
      have hle' := ord.idx_le_of_adj hT'.isOriented (hmono_T' (hui.trans hvi.symm) huv :
        T'.Adj ⟨u, mem_prefixVertexFinset_iff.mpr ⟨i, a, ha_len, ha_p, hu⟩⟩
          ⟨v, mem_prefixVertexFinset_iff.mpr ⟨i, b, hb_len, hb_p, hv⟩⟩)
      exact lt_of_le_of_lt hle' (hb_lt v hv)
    let qVec : Fin q → ℕ := fun i ↦ ((Finset.range (pVec i)).filter (isBefore i)).card
    have hqle : ∀ i, qVec i ≤ pVec i := fun i ↦
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (pVec i))
    have hfilter_eq : ∀ i, (Finset.range (pVec i)).filter (isBefore i) = Finset.range (qVec i) := by
      have hseg : ∀ (m : ℕ) (P : ℕ → Prop) [DecidablePred P],
          (∀ a b, a < b → P b → P a) →
          (Finset.range m).filter P = Finset.range ((Finset.range m).filter P).card := by
        intro m P _ hP; induction m with
        | zero => simp
        | succ m ih =>
          by_cases hPm : P m
          · have hfilt : (Finset.range (m + 1)).filter P = Finset.range (m + 1) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
              exact fun ha ↦ (Nat.lt_succ_iff_lt_or_eq.mp ha).elim (fun h ↦ hP a m h hPm) (· ▸ hPm)
            rw [hfilt, Finset.card_range]
          · have hfilt : (Finset.range (m + 1)).filter P = (Finset.range m).filter P := by
              ext a; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
              exact ⟨fun ⟨hle, hPa⟩ ↦ ⟨lt_of_le_of_ne hle (fun h ↦ hPm (h ▸ hPa)), hPa⟩,
                fun ⟨hlt, hPa⟩ ↦ ⟨hlt.le, hPa⟩⟩
            rw [hfilt]; exact ih
      intro i; exact hseg (pVec i) (isBefore i) (hdown i)
    have hW_iff : ∀ v : V, v ∈ prefixVertexFinset T c qVec ↔
        ∃ hv : v ∈ U, ord.idx ⟨v, hv⟩ < lastIdx := by
      intro v; constructor
      · intro hvW
        obtain ⟨i, a, ha_len, ha_q, hv_blk⟩ := mem_prefixVertexFinset_iff.mp hvW
        have ha_mem : a ∈ (Finset.range (pVec i)).filter (isBefore i) := by
          rw [hfilter_eq i, Finset.mem_range]; exact ha_q
        obtain ⟨_, _, hlt⟩ := (Finset.mem_filter.mp ha_mem).2
        exact ⟨prefixVertexFinset_mono hqle hvW, hlt v hv_blk⟩
      · rintro ⟨hvU, hv_lt⟩
        obtain ⟨i, a, ha_len, ha_p, hv_blk⟩ := mem_prefixVertexFinset_iff.mp hvU
        have hbef : isBefore i a := ⟨ha_len, ha_p, fun w hw ↦ by
          rw [← hblk_const i a ha_len ha_p v w hv_blk hw]; exact hv_lt⟩
        have ha_q : a < qVec i := by
          rw [← Finset.mem_range, ← hfilter_eq i, Finset.mem_filter, Finset.mem_range]
          exact ⟨ha_p, hbef⟩
        exact mem_prefixVertexFinset_iff.mpr ⟨i, a, ha_len, ha_q, hv_blk⟩
    have hq_ne : qVec ≠ pVec := by
      intro heq
      obtain ⟨C, hC⟩ := ord.is_scc lastIdx
      obtain ⟨x, hx⟩ := Digraph.SCC.carrier_nonempty C
      have hx_last : ord.idx x = lastIdx := ord.idx_eq_iff.mpr (hC.symm ▸ hx)
      obtain ⟨_, hlt⟩ := (hW_iff x.1).mp (heq ▸ x.2 : x.1 ∈ prefixVertexFinset T c qVec)
      exact lt_irrefl lastIdx (hx_last ▸ hlt)
    have hq_resp : Respects T S c qVec pVec := by
      refine ⟨hqle, fun v hv hvS ↦ ?_⟩
      obtain ⟨hvU, hv_notW⟩ := Finset.mem_sdiff.mp hv
      have hv_last : ord.idx ⟨v, hvU⟩ = lastIdx :=
        le_antisymm (hidx_le_last ⟨v, hvU⟩)
          (not_lt.mp fun hlt ↦ hv_notW ((hW_iff v).mpr ⟨hvU, hlt⟩))
      exact hlastS ⟨v, hvU⟩ (ord.idx_eq_iff.mp hv_last) hvS
    exact .inl ⟨qVec, mem_respectingPredecessors_iff.mpr ⟨hq_ne, hq_resp⟩,
      hcost_of_cut qVec hqle hW_iff⟩

/-- **Repaired dynamic programming recurrence** (`\label{equ:onee}`, `main.tex:1738, 1790-1802`):
for any color-feasible tournament `T` and prefix vector `pVec ∈ mathscrZ T c` with
`V(pVec) ∩ S ≠ ∅`, `prefixColorfulSfas T S c pVec` is the exact minimum over all strict respecting
predecessors `qVec ⊥ pVec` (`qVec ≠ pVec`) and all terminal last blocks
`i ∈ terminalLastColors`. -/
theorem equ_onee_repaired [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) {pVec : Fin q → ℕ} (hp : pVec ∈ mathscrZ T c)
    (hS : ∃ s ∈ prefixVertexFinset T c pVec, s ∈ S) :
    (∀ qVec ∈ respectingPredecessors T S c pVec,
      prefixColorfulSfas T S c pVec ≤
        prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card) ∧
    (∀ i ∈ terminalLastColors T S c pVec,
      prefixColorfulSfas T S c pVec ≤
        prefixColorfulSfas T S c (Function.update pVec i (pVec i - 1)) +
          (backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec).card) ∧
    ((∃ qVec ∈ respectingPredecessors T S c pVec,
      prefixColorfulSfas T S c pVec =
        prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card) ∨
     (∃ i ∈ terminalLastColors T S c pVec,
      prefixColorfulSfas T S c pVec =
        prefixColorfulSfas T S c (Function.update pVec i (pVec i - 1)) +
          (backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec).card)) := by
  have h1 : ∀ qVec ∈ respectingPredecessors T S c pVec, prefixColorfulSfas T S c pVec ≤
      prefixColorfulSfas T S c qVec + (backwardArcFinset T c qVec pVec).card := fun qVec hq ↦
    prefixColorfulSfas_le_of_respects hT hfeas (mem_respectingPredecessors_iff.mp hq).2
  have h2 : ∀ i ∈ terminalLastColors T S c pVec, prefixColorfulSfas T S c pVec ≤
      prefixColorfulSfas T S c (Function.update pVec i (pVec i - 1)) +
        (backwardArcFinset T c (Function.update pVec i (pVec i - 1)) pVec).card :=
    fun i hi ↦ prefixColorfulSfas_le_of_terminalLast hT hfeas hi
  refine ⟨h1, h2, ?_⟩
  rcases exists_transition_le_prefixColorfulSfas hT hfeas hp hS with
    ⟨qVec, hq, hle⟩ | ⟨i, hi, hle⟩
  · exact .inl ⟨qVec, hq, le_antisymm (h1 qVec hq) hle⟩
  · exact .inr ⟨i, hi, le_antisymm (h2 i hi) hle⟩

end RepairedRecurrence

/-! ### 5. Executable Bottom-Up DP Algorithm and Complexity Bounds (`lem:DP`) -/

section DPAlgorithm
variable {V : Type*}

/-- Computable enumeration of all vectors `qVec : Fin q → ℕ` satisfying `∀ i, qVec i ≤ bound i`. -/
def prefixVecList : ∀ {q : ℕ}, (Fin q → ℕ) → List (Fin q → ℕ)
  | 0, _ => [Fin.elim0]
  | _ + 1, bound =>
      (List.range (bound 0 + 1)).flatMap fun a ↦
        (prefixVecList (fun i ↦ bound i.succ)).map fun rest ↦ Fin.cons a rest

theorem mem_prefixVecList_iff : ∀ {q : ℕ} {bound qVec : Fin q → ℕ},
    qVec ∈ prefixVecList bound ↔ ∀ i : Fin q, qVec i ≤ bound i
  | 0, _, qVec => by
    simp only [prefixVecList, List.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | _ + 1, bound, qVec => by
    simp only [prefixVecList, List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff,
      mem_prefixVecList_iff]
    exact ⟨fun ⟨a, ha, rest, hrest, hq⟩ i ↦ hq ▸ Fin.cases ha (fun j ↦ hrest j) i,
      fun hle ↦ ⟨qVec 0, hle 0, Fin.tail qVec, fun j ↦ hle j.succ, Fin.cons_self_tail qVec⟩⟩

/-- Select a minimum-cardinality finset from a list of candidate finsets (returning `∅` on `[]`). -/
def minCardFinset {α : Type*} : List (Finset α) → Finset α
  | [] => ∅
  | [A] => A
  | A :: B :: rest =>
    let best := minCardFinset (B :: rest)
    if A.card ≤ best.card then A else best

theorem minCardFinset_mem {α : Type*} {L : List (Finset α)} (hne : L ≠ []) :
    minCardFinset L ∈ L := by
  match L with
  | [] => exact absurd rfl hne
  | [A] => simp [minCardFinset]
  | A :: B :: rest =>
    simp only [minCardFinset]; split_ifs
    exacts [List.mem_cons_self ..,
      List.mem_cons_of_mem A (minCardFinset_mem (List.cons_ne_nil B rest))]

theorem minCardFinset_card_le {α : Type*} {L : List (Finset α)} {X : Finset α} (hX : X ∈ L) :
    (minCardFinset L).card ≤ X.card := by
  match L with
  | [] => cases hX
  | [A] => simp only [List.mem_singleton] at hX; subst hX; simp [minCardFinset]
  | A :: B :: rest =>
    simp only [minCardFinset]
    rcases List.mem_cons.mp hX with rfl | hrest
    · split_ifs <;> omega
    · have ih := minCardFinset_card_le hrest; split_ifs <;> omega

/-- Computable single DP transition step computing an optimal colorful arc set for `pVec`. -/
def dpStep [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q)
    (prev : (Fin q → ℕ) → Finset (V × V)) (pVec : Fin q → ℕ) : Finset (V × V) :=
  if ∀ v ∈ prefixVertexFinset T c pVec, v ∉ S then ∅
  else
    let cands1 := ((prefixVecList pVec).filter fun qVec ↦
      decide (qVec ∈ respectingPredecessors T S c pVec)).map fun qVec ↦
        prev qVec ∪ backwardArcFinset T c qVec pVec
    let cands2 := ((List.finRange q).filter fun i ↦
      decide (i ∈ terminalLastColors T S c pVec)).map fun i ↦
        let qVec := Function.update pVec i (pVec i - 1)
        prev qVec ∪ backwardArcFinset T c qVec pVec
    minCardFinset (cands1 ++ cands2)

/-- Computable level-by-level bottom-up DP iteration up to coordinate sum `m`. -/
def dpIter [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) :
    ℕ → (Fin q → ℕ) → Finset (V × V)
  | 0 => fun _ ↦ ∅
  | m + 1 => fun pVec ↦
      if ∑ i : Fin q, pVec i ≤ m then dpIter T S c m pVec
      else dpStep T S c (dpIter T S c m) pVec

private lemma sum_lt_of_le_of_ne {q : ℕ} {qVec pVec : Fin q → ℕ}
    (hle : ∀ i, qVec i ≤ pVec i) (hne : qVec ≠ pVec) :
    ∑ i : Fin q, qVec i < ∑ i : Fin q, pVec i := by
  have hex : ∃ i, qVec i < pVec i := by
    by_contra hall; push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Correctness invariant of `dpIter`: for every `m` and every `pVec ∈ mathscrZ T c` with
`∑ i, pVec i ≤ m`, `F := dpIter T S c m pVec` is a minimum-size colorful deletion `$S$-FAS` of
`T[V(pVec)]`. -/
theorem dpIter_spec [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) :
    ∀ (m : ℕ) (pVec : Fin q → ℕ), pVec ∈ mathscrZ T c → ∑ i : Fin q, pVec i ≤ m →
      let F := dpIter T S c m pVec
      (F : Set (V × V)) ⊆
        (prefixVertexFinset T c pVec : Set V) ×ˢ (prefixVertexFinset T c pVec : Set V) ∧
      (F : Set (V × V)) ⊆ T.arcSet ∧
      IsColorfulArcSet c (F : Set (V × V)) ∧
      IsSAcyclic ((deleteArcs T (F : Set (V × V))).induce (prefixVertexFinset T c pVec : Set V))
        {v | (v : V) ∈ S} ∧
      F.card = prefixColorfulSfas T S c pVec := by
  intro m; induction m with
  | zero =>
    intro pVec _ hsum
    have hzero : ∀ i, pVec i = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := pVec) (fun j _ ↦ Nat.zero_le (pVec j)) (Finset.mem_univ i)
      omega
    have hempty : prefixVertexFinset T c pVec = ∅ := by
      ext v; simp only [mem_prefixVertexFinset_iff, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      intro i j _ hj; rw [hzero i] at hj; omega
    have hdisj : ∀ v ∈ prefixVertexFinset T c pVec, v ∉ S := fun v hv ↦ by simp [hempty] at hv
    refine ⟨by simp [dpIter], by simp [dpIter], by simp [dpIter], ?_,
      by simp [dpIter, prefixColorfulSfas_eq_zero_of_disjoint_S hdisj]⟩
    rw [isSAcyclic_iff_forall_not_transGen]; intro s hs _; exact hdisj s.1 s.2 hs
  | succ m ih =>
    intro pVec hp hsum
    dsimp only [dpIter]
    split_ifs with hle_m
    · exact ih pVec hp hle_m
    · have hsum_eq : ∑ i : Fin q, pVec i = m + 1 := by omega
      dsimp only [dpStep]
      split_ifs with hdisj
      · refine ⟨by simp, by simp, by simp, ?_,
          by simp [prefixColorfulSfas_eq_zero_of_disjoint_S hdisj]⟩
        rw [isSAcyclic_iff_forall_not_transGen]; intro s hs _; exact hdisj s.1 s.2 hs
      · have hS : ∃ s ∈ prefixVertexFinset T c pVec, s ∈ S := by push Not at hdisj; exact hdisj
        let cands1 := ((prefixVecList pVec).filter fun qVec ↦
          decide (qVec ∈ respectingPredecessors T S c pVec)).map fun qVec ↦
            dpIter T S c m qVec ∪ backwardArcFinset T c qVec pVec
        let cands2 := ((List.finRange q).filter fun i ↦
          decide (i ∈ terminalLastColors T S c pVec)).map fun i ↦
            let qVec := Function.update pVec i (pVec i - 1)
            dpIter T S c m qVec ∪ backwardArcFinset T c qVec pVec
        have htl_step : ∀ {i}, i ∈ terminalLastColors T S c pVec →
            let qVec := Function.update pVec i (pVec i - 1)
            (∀ j, qVec j ≤ pVec j) ∧ qVec ∈ mathscrZ T c ∧ ∑ j : Fin q, qVec j ≤ m ∧
              ∃ s, prefixVertexFinset T c pVec \ prefixVertexFinset T c qVec = {s} := by
          intro i hi_tl
          obtain ⟨_, hpos, hlt, s, hs_blk, hsS⟩ := Finset.mem_filter.mp hi_tl
          have hsing := (colorSCCList_spec hT hfeas i).2.2.2.2 (pVec i - 1) hlt s hs_blk hsS
          have hq_le : ∀ j, Function.update pVec i (pVec i - 1) j ≤ pVec j := fun j ↦ by
            by_cases hj : j = i <;> simp [hj]
          have hq_ne : Function.update pVec i (pVec i - 1) ≠ pVec := fun heq ↦ by
            have := congrFun heq i; simp at this; omega
          have hlt_sum := sum_lt_of_le_of_ne hq_le hq_ne
          exact ⟨hq_le, mem_mathscrZ_iff.mpr fun j ↦ (hq_le j).trans (mem_mathscrZ_iff.mp hp j),
            by omega, s, prefixVertexFinset_sdiff_update_singleton hT hfeas hpos hlt hsing⟩
        have hvalid_cands : ∀ F ∈ cands1 ++ cands2,
            (F : Set (V × V)) ⊆
              (prefixVertexFinset T c pVec : Set V) ×ˢ (prefixVertexFinset T c pVec : Set V) ∧
            (F : Set (V × V)) ⊆ T.arcSet ∧ IsColorfulArcSet c (F : Set (V × V)) ∧
            IsSAcyclic ((deleteArcs T (F : Set (V × V))).induce
              (prefixVertexFinset T c pVec : Set V)) {v | (v : V) ∈ S} := by
          intro F hF
          rcases List.mem_append.mp hF with h1 | h2
          · obtain ⟨qVec, hq_mem, rfl⟩ := List.mem_map.mp h1
            have hq_rp : qVec ∈ respectingPredecessors T S c pVec :=
              of_decide_eq_true (List.mem_filter.mp hq_mem).2
            have ⟨hq_ne, hq_resp⟩ := mem_respectingPredecessors_iff.mp hq_rp
            have hq_sum : ∑ i : Fin q, qVec i ≤ m := by
              have := sum_lt_of_le_of_ne hq_resp.1 hq_ne; omega
            obtain ⟨h1, h2, h3, h4, -⟩ := ih qVec
              (respectingPredecessors_subset_mathscrZ hp hq_rp) hq_sum
            obtain ⟨a, b, d, e, -⟩ := union_backwardArcFinset_isColoredSFAS hT hfeas hq_resp.1
              (.inl hq_resp.2) h1 h2 h3 h4
            rw [Finset.coe_union]; exact ⟨a, b, d, e⟩
          · obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp h2
            obtain ⟨hq_le, hq_Z, hq_sum, hs⟩ :=
              htl_step (of_decide_eq_true (List.mem_filter.mp hi_mem).2)
            obtain ⟨h1, h2, h3, h4, -⟩ := ih _ hq_Z hq_sum
            obtain ⟨a, b, d, e, -⟩ :=
              union_backwardArcFinset_isColoredSFAS hT hfeas hq_le (.inr hs) h1 h2 h3 h4
            rw [Finset.coe_union]; exact ⟨a, b, d, e⟩
        have hex_opt : ∃ F ∈ cands1 ++ cands2, F.card ≤ prefixColorfulSfas T S c pVec := by
          rcases exists_transition_le_prefixColorfulSfas hT hfeas hp hS with
            ⟨qVec, hq_rp, hopt⟩ | ⟨i, hi_tl, hopt⟩
          · have ⟨hq_ne, hq_resp⟩ := mem_respectingPredecessors_iff.mp hq_rp
            have hq_sum : ∑ j : Fin q, qVec j ≤ m := by
              have := sum_lt_of_le_of_ne hq_resp.1 hq_ne; omega
            have hq_card :=
              (ih qVec (respectingPredecessors_subset_mathscrZ hp hq_rp) hq_sum).2.2.2.2
            refine ⟨dpIter T S c m qVec ∪ backwardArcFinset T c qVec pVec,
              List.mem_append_left _ (List.mem_map.mpr ⟨qVec, List.mem_filter.mpr
                ⟨mem_prefixVecList_iff.mpr hq_resp.1, decide_eq_true hq_rp⟩, rfl⟩),
              (Finset.card_union_le _ _).trans (by omega)⟩
          · obtain ⟨_, hq_Z, hq_sum, -⟩ := htl_step hi_tl
            have hq_card := (ih _ hq_Z hq_sum).2.2.2.2
            refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr
              ⟨List.mem_finRange i, decide_eq_true hi_tl⟩, rfl⟩),
              (Finset.card_union_le _ _).trans (by omega)⟩
        obtain ⟨F_opt, hF_opt_mem, hF_opt_le⟩ := hex_opt
        have hne_cands : cands1 ++ cands2 ≠ [] := fun h ↦ by simp [h] at hF_opt_mem
        have hbest_mem := minCardFinset_mem hne_cands
        obtain ⟨hFU, hFT, hFcol, hFacyc⟩ := hvalid_cands _ hbest_mem
        have hge : prefixColorfulSfas T S c pVec ≤ (minCardFinset (cands1 ++ cands2)).card := by
          have := colorfulSfas_induce_le_of_set hT.isLoopless hFU hFT hFcol hFacyc
          rwa [Set.ncard_coe_finset] at this
        have hle : (minCardFinset (cands1 ++ cands2)).card ≤ prefixColorfulSfas T S c pVec :=
          (minCardFinset_card_le hF_opt_mem).trans hF_opt_le
        exact ⟨hFU, hFT, hFcol, hFacyc, le_antisymm hle hge⟩

/-- Executable DP solver (`\label{lem:DP}`, `main.tex:1725-1729, 1803`) returning an optimal
colorful reversal `$S$-feedback arc set` when `c` is color-feasible, or `none` otherwise. -/
def solveColoredDPSet [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) : Option (Finset (V × V)) :=
  if checkColorFeasible T S c then
    some (dpIter T S c (Fintype.card V) (topPrefixVec T c))
  else
    none

/-- Minimum colorful `$S$-FAS` size computed by the DP (`none` if infeasible). -/
def solveColoredDP [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) : Option ℕ :=
  (solveColoredDPSet T S c).map Finset.card

/-- Computable decision procedure for `Colorful Subset-FAST`. -/
def decideColoredSubsetFAST [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) (k : ℤ) : Bool :=
  match solveColoredDP T S c with
  | some m => decide ((m : ℤ) ≤ k)
  | none => false

/-- Any minimum-cardinality colorful deletion `$S$-FAS` of a finite loopless digraph is
inclusion-wise minimal for `IsSFeedbackArcSet` and hence also a reversal `$S$-FAS`. -/
theorem isColoredSFeedbackArcSetRev_of_ncard_eq_colorfulSfas [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {S : Set V} {q : ℕ} {c : V → Fin q} {F : Set (V × V)}
    (hF : IsColoredSFeedbackArcSet D S c F) (hcard : F.ncard = colorfulSfas D S c) :
    IsColoredSFeedbackArcSetRev D S c F := by
  have hmin : Minimal (IsSFeedbackArcSet D S) F := by
    refine ⟨hF.1, fun G hG hGF ↦ ?_⟩
    have hGle : F.ncard ≤ G.ncard :=
      hcard ▸ colorfulSfas_le_of_isColoredSFeedbackArcSet hD ⟨hG, hF.2.subset hGF⟩
    exact (Set.eq_of_subset_of_ncard_le hGF hGle (Set.toFinite F)).symm.subset
  exact ⟨isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hmin, hF.2⟩

/-- **Correctness of `solveColoredDPSet`** (`\label{lem:DP}`, `main.tex:1725-1729`):
returns `some F` with `F` an optimal colorful reversal `$S$-FAS` (`F.card = colorfulSfas T S c`)
when `IsColorFeasible T S c`, and `none` when `¬ IsColorFeasible T S c`. -/
theorem solveColoredDPSet_spec [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q} :
    (IsColorFeasible T S c →
      ∃ F : Finset (V × V), solveColoredDPSet T S c = some F ∧
        IsColoredSFeedbackArcSetRev T S c (F : Set (V × V)) ∧
        F.card = colorfulSfas T S c) ∧
    (¬ IsColorFeasible T S c → solveColoredDPSet T S c = none) := by
  refine ⟨fun hfeas ↦ ?_, fun hnot ↦ ?_⟩
  · have hchk : checkColorFeasible T S c = true := (checkColorFeasible_eq_true_iff hT).mpr hfeas
    let F := dpIter T S c (Fintype.card V) (topPrefixVec T c)
    have htopZ : topPrefixVec T c ∈ mathscrZ T c := mem_mathscrZ_iff.mpr fun _ ↦ le_rfl
    have hsum : ∑ i : Fin q, topPrefixVec T c i ≤ Fintype.card V :=
      sum_colorBlockCount_le_card hT hfeas
    obtain ⟨_, hFT, hFcol, hFacyc_ind, hFcard⟩ := dpIter_spec hT hfeas (Fintype.card V) _ htopZ hsum
    have hFcard' : F.card = colorfulSfas T S c :=
      hFcard.trans (prefixColorfulSfas_topPrefixVec hT hfeas)
    have hFacyc : IsSAcyclic (deleteArcs T (F : Set (V × V))) S := by
      rw [prefixVertexFinset_topPrefixVec hT hfeas, Finset.coe_univ] at hFacyc_ind
      exact isSAcyclic_induce_univ_iff.mp hFacyc_ind
    have hFrev := isColoredSFeedbackArcSetRev_of_ncard_eq_colorfulSfas hT.isLoopless
      ⟨⟨hFT, hFacyc⟩, hFcol⟩ (by rwa [Set.ncard_coe_finset])
    exact ⟨F, by simp [solveColoredDPSet, hchk, F], hFrev, hFcard'⟩
  · have hchk : checkColorFeasible T S c = false := by
      cases h : checkColorFeasible T S c
      · rfl
      · exact absurd ((checkColorFeasible_eq_true_iff hT).mp h) hnot
    simp [solveColoredDPSet, hchk]

/-- **Soundness and completeness of `decideColoredSubsetFAST`**. -/
theorem decideColoredSubsetFAST_eq_true_iff [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ}
    {c : V → Fin q} {k : ℤ} :
    decideColoredSubsetFAST T S c k = true ↔ IsColoredSubsetFASTYes T S c k := by
  rw [isColoredSubsetFASTYes_iff_colorfulSfas_le hT.isLoopless]
  by_cases hfeas : IsColorFeasible T S c
  · obtain ⟨F, hset, _, hcard⟩ := (solveColoredDPSet_spec hT (S := S) (c := c)).1 hfeas
    simp [decideColoredSubsetFAST, solveColoredDP, hset, hcard, hfeas]
  · have hnone := (solveColoredDPSet_spec hT (S := S) (c := c)).2 hfeas
    simp [decideColoredSubsetFAST, solveColoredDP, hnone, hfeas]

/-- **DP state-space bound** (`main.tex:1692, 1803`):
`|mathscrZ| = ∏ i, (n_i + 1) ≤ (|V| + 1)^q`. -/
theorem card_mathscrZ_le [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} {q : ℕ} {c : V → Fin q} (hfeas : IsColorFeasible T S c) :
    (mathscrZ T c).card ≤ (Fintype.card V + 1) ^ q := by
  simp only [mathscrZ, Fintype.card_piFinset, Finset.card_range]
  exact (Finset.prod_le_prod fun i _ ↦ Nat.succ_le_succ ((colorBlockCount_le_card hT hfeas i).trans
    (Finset.card_filter_le _ _))).trans_eq (by simp)

/-- Total number of DP transitions evaluated across all states in `mathscrZ T c`. -/
def dpTransitionCount [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] {q : ℕ} (c : V → Fin q) : ℕ :=
  ∑ pVec ∈ mathscrZ T c,
    ((respectingPredecessors T S c pVec).card + (terminalLastColors T S c pVec).card)

/-- **DP transition count bound** (`\label{lem:DP}`, `main.tex:1725-1729, 1803`):
total DP transitions evaluated are at most `2 * (|V| + 1)^(2q)` whenever `1 ≤ |V|`. -/
theorem dpTransitionCount_le [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {q : ℕ} {c : V → Fin q}
    (hfeas : IsColorFeasible T S c) (hV : 1 ≤ Fintype.card V) :
    dpTransitionCount T S c ≤ 2 * (Fintype.card V + 1) ^ (2 * q) := by
  have hZ := card_mathscrZ_le hT hfeas
  have hq_le : q ≤ (Fintype.card V + 1) ^ q :=
    (Nat.lt_two_pow_self (n := q)).le.trans (Nat.pow_le_pow_left (by omega) q)
  have hterm : ∀ pVec ∈ mathscrZ T c,
      (respectingPredecessors T S c pVec).card + (terminalLastColors T S c pVec).card ≤
        2 * (Fintype.card V + 1) ^ q := fun pVec hp ↦ by
    have h1 := (Finset.card_le_card (respectingPredecessors_subset_mathscrZ (S := S) hp)).trans hZ
    have h2 : (terminalLastColors T S c pVec).card ≤ q :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  calc dpTransitionCount T S c
      ≤ (mathscrZ T c).card * (2 * (Fintype.card V + 1) ^ q) :=
        (Finset.sum_le_sum hterm).trans_eq (by simp)
    _ ≤ (Fintype.card V + 1) ^ q * (2 * (Fintype.card V + 1) ^ q) := Nat.mul_le_mul_right _ hZ
    _ = 2 * (Fintype.card V + 1) ^ (2 * q) := by rw [mul_left_comm, ← pow_add, ← two_mul]

end DPAlgorithm

end Papers.arxiv_2503_07208
