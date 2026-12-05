module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Circular.Defs
public import Papers.arxiv_2504_00301.CircularOrders
public import Papers.arxiv_2504_00301.EdgeAntichain
public import Papers.arxiv_2504_00301.FrontSpeed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Partial Cyclic Closures, Literal $Z'_G$, $N = 5$ Refutation, and Sharp Repair $Z''_G$

This module formalizes the partial-cyclic-order analysis in Subsection 1.3
(`main.tex` lines 317–322) of `arXiv:2504.00301v2` under standard Lean axioms, building on
`Papers.arxiv_2504_00301.CircularOrders`:

1. **Partial cyclic closure**: `partialCyclicClosure`,
   `partialCyclicClosure_le_of_isPartialCyclicOrder`, and
   `isPartialCyclicOrder_partialCyclicClosure_of_exists`.
2. **Literal $Z'_G$ and $N = 5$ refutation**: `LiteralSeed`, `literalPartialCyclicOrder` ($Z'_G$),
   the explicit $N = 5$ counterexample (`graphFiveCounter`, `cyclicFiveCounter`,
   `exists_literal_extension_ne_at_five`), and the standard-Lean-axioms disproofs
   `not_exists_paramRegion_jumpCyclicOrder_cyclicFiveCounter` and
   `not_literalCyclicOrderRealizabilityConjecture_five` of literal Conjecture 1.8.
3. **Sharp repair $Z''_G$ and repaired Conjecture 1.8**: `SharpSeed`, `sharpPartialCyclicOrder`,
   `mem_fiber_iff_extends_sharpPartialCyclicOrder`, `sharpPartialCyclicOrder_eq_repairedLiteral`,
   and `SharpCyclicOrderRealizabilityConjecture` with base case $N = 1$.

## Main declarations

- `Papers.arxiv_2504_00301.partialCyclicClosure`
- `Papers.arxiv_2504_00301.LiteralSeed`,
  `Papers.arxiv_2504_00301.literalPartialCyclicOrder`
- `Papers.arxiv_2504_00301.graphFiveCounter`,
  `Papers.arxiv_2504_00301.cyclicFiveCounter`,
  `Papers.arxiv_2504_00301.exists_literal_extension_ne_at_five`,
  `Papers.arxiv_2504_00301.LiteralCyclicOrderRealizabilityConjecture`,
  `Papers.arxiv_2504_00301.literalCyclicOrderRealizabilityConjecture_iff_connectedParamSpace`,
  `Papers.arxiv_2504_00301.not_exists_paramRegion_jumpCyclicOrder_cyclicFiveCounter`,
  `Papers.arxiv_2504_00301.not_literalCyclicOrderRealizabilityConjecture_five`
- `Papers.arxiv_2504_00301.SharpSeed`,
  `Papers.arxiv_2504_00301.sharpPartialCyclicOrder`,
  `Papers.arxiv_2504_00301.mem_fiber_iff_extends_sharpPartialCyclicOrder`,
  `Papers.arxiv_2504_00301.sharpPartialCyclicOrder_eq_repairedLiteral`,
  `Papers.arxiv_2504_00301.SharpCyclicOrderRealizabilityConjecture`,
  `Papers.arxiv_2504_00301.sharpCyclicOrderRealizabilityConjecture_iff_connectedParamSpace`,
  `Papers.arxiv_2504_00301.sharpCyclicOrderRealizabilityConjecture_one`

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`, Subsection 1.3, lines 317–322):
  literal $Z'_G$, refutation at $N = 5$, sharp repair $Z''_G$, and `\label{conj:cyclicorder}`.

## Formalization Notes

- `main.tex` lines 317, 319–322: see `Papers/arxiv_2504_00301/README.md` (`## Formalization Notes`)
  for the $N = 5$ refutation of the literal fiber claim for $Z'_G$ and literal Conjecture 1.8,
  and the sharp repair `sharpPartialCyclicOrder` ($Z''_G$).
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set

section PartialCyclicOrders

/-- Inductively generated partial cyclic closure of a ternary seed relation `R` on `X`, closed
under all Huntington--Novák partial cyclic order axioms. -/
inductive partialCyclicClosure {X : Type*} (R : X → X → X → Prop) : X → X → X → Prop
  | base {a b c : X} : R a b c → partialCyclicClosure R a b c
  | refl (a : X) : partialCyclicClosure R a a a
  | cycle {a b c : X} : partialCyclicClosure R a b c → partialCyclicClosure R b c a
  | trans_left {a b c d : X} :
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      partialCyclicClosure R a b c → partialCyclicClosure R a c d →
      partialCyclicClosure R a b d
  | trans_right {a b c d : X} :
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      partialCyclicClosure R a b c → partialCyclicClosure R a c d →
      partialCyclicClosure R b c d
  | diag_left {a b c : X} : partialCyclicClosure R a b c → partialCyclicClosure R a a c

/-- Every partial cyclic order `Z` extending `R` extends `partialCyclicClosure R`. -/
theorem partialCyclicClosure_le_of_isPartialCyclicOrder {X : Type*}
    {R Z : X → X → X → Prop} (hZ : Order.Circular.IsPartialCyclicOrder Z)
    (hR : ∀ a b c : X, R a b c → Z a b c) :
    ∀ a b c : X, partialCyclicClosure R a b c → Z a b c := by
  intro a b c h
  induction h with
  | base h0 => exact hR _ _ _ h0
  | refl x => exact hZ.refl x
  | cycle _ ih => exact hZ.cyclic_left ih
  | trans_left h1 h2 h3 h4 h5 h6 _ _ ih1 ih2 =>
    exact (hZ.trans_distinct h1 h2 h3 h4 h5 h6 ih1 ih2).1
  | trans_right h1 h2 h3 h4 h5 h6 _ _ ih1 ih2 =>
    exact (hZ.trans_distinct h1 h2 h3 h4 h5 h6 ih1 ih2).2
  | diag_left _ ih => exact hZ.diag_left_of_rel ih

/-- A partial cyclic order extends `partialCyclicClosure R` iff it extends the seed `R`. -/
theorem forall_partialCyclicClosure_imp_iff {X : Type*} {R Z : X → X → X → Prop}
    (hZ : Order.Circular.IsPartialCyclicOrder Z) :
    (∀ a b c : X, partialCyclicClosure R a b c → Z a b c) ↔ (∀ a b c : X, R a b c → Z a b c) :=
  ⟨fun h a b c hr ↦ h a b c (.base hr), partialCyclicClosure_le_of_isPartialCyclicOrder hZ⟩

/-- If some partial cyclic order extends `R`, then `partialCyclicClosure R` is itself a partial
cyclic order. -/
theorem isPartialCyclicOrder_partialCyclicClosure_of_exists {X : Type*}
    {R : X → X → X → Prop}
    (hex : ∃ Z : X → X → X → Prop,
      Order.Circular.IsPartialCyclicOrder Z ∧ ∀ a b c : X, R a b c → Z a b c) :
    Order.Circular.IsPartialCyclicOrder (partialCyclicClosure R) := by
  rcases hex with ⟨Z, hZ, hR⟩
  rw [Order.Circular.isPartialCyclicOrder_iff]
  refine ⟨partialCyclicClosure.refl, ?_, ?_, ?_, ?_⟩
  · intro a b c h1 h2
    exact hZ.antisymm (partialCyclicClosure_le_of_isPartialCyclicOrder hZ hR _ _ _ h1)
      (partialCyclicClosure_le_of_isPartialCyclicOrder hZ hR _ _ _ h2)
  · intro a b c d h1 h2 h3 h4 h5 h6 ha hb
    exact ⟨partialCyclicClosure.trans_left h1 h2 h3 h4 h5 h6 ha hb,
      partialCyclicClosure.trans_right h1 h2 h3 h4 h5 h6 ha hb⟩
  · intro a b c h; exact partialCyclicClosure.cycle h
  · intro a b c h; exact partialCyclicClosure.diag_left h

/-- Seed triples of the literal partial cyclic order $Z'_G$ from `main.tex:317`:
for every maximal edge $(i, j)$ of $G$, the $Z$-chain triples of $(i, \ldots, j)$, $(i, i-1, j)$,
and $(j, i, j+1)$. -/
inductive LiteralSeed {N : ℕ} (G : DCGraph N) : Fin N → Fin N → Fin N → Prop
  | chain {e : DirectedEdge N} (he : e ∈ G.maximalEdges) (k : ℕ)
      (hk0 : e.src.val < k) (hk1 : k + 1 ≤ e.dst.val) :
      LiteralSeed G e.src ⟨k, by omega⟩ ⟨k + 1, by omega⟩
  | pred_src {e : DirectedEdge N} (he : e ∈ G.maximalEdges) (h0 : 0 < e.src.val) :
      LiteralSeed G e.src
        ⟨e.src.val - 1, Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) e.src.isLt⟩ e.dst
  | succ_dst {e : DirectedEdge N} (he : e ∈ G.maximalEdges) (hN : e.dst.val + 1 < N) :
      LiteralSeed G e.dst e.src ⟨e.dst.val + 1, hN⟩

/-- The literal partial cyclic order $Z'_G$ (`main.tex:317`) generated by `LiteralSeed G`. -/
def literalPartialCyclicOrder {N : ℕ} (G : DCGraph N) : Fin N → Fin N → Fin N → Prop :=
  partialCyclicClosure (LiteralSeed G)

/-- Definitional formula for `literalPartialCyclicOrder`. -/
theorem literalPartialCyclicOrder_def {N : ℕ} (G : DCGraph N) :
    literalPartialCyclicOrder G = partialCyclicClosure (LiteralSeed G) := by
  unfold literalPartialCyclicOrder; rfl

/-- Counterexample DC graph $G_5$ on `Fin 5` with rightmost neighbors `![2, 2, 4, 4, 4]` and
maximal edges `(0, 2)` and `(2, 4)`. -/
def graphFiveCounter : DCGraph 5 :=
  DCGraph.ofRightEnd ![2, 2, 4, 4, 4] (by decide) (by decide)

/-- Definitional formula for `graphFiveCounter`. -/
theorem graphFiveCounter_def :
    graphFiveCounter = DCGraph.ofRightEnd ![2, 2, 4, 4, 4] (by decide) (by decide) := by
  unfold graphFiveCounter; rfl

/-- Rightmost neighbor map of `graphFiveCounter`. -/
@[simp, grind =]
theorem rightEnd_graphFiveCounter :
    graphFiveCounter.rightEnd = (![2, 2, 4, 4, 4] : Fin 5 → Fin 5) := by
  rw [graphFiveCounter_def, DCGraph.rightEnd_ofRightEnd]

/-- `graphFiveCounter` is connected. -/
theorem graphFiveCounter_isConnected : graphFiveCounter.IsConnected := by
  rw [DCGraph.isConnected_iff_lt_rightEnd (by omega), rightEnd_graphFiveCounter]
  intro i hi
  fin_cases i <;> first | exact absurd hi (by decide) | decide

/-- The total cyclic order on `Fin 5` defined by the cyclic word `[0, 3, 1, 4, 2]`. -/
def cyclicFiveCounter : Fin 5 → Fin 5 → Fin 5 → Prop :=
  Order.Circular.comapRel (fun x : Fin 5 ↦ ([0, 3, 1, 4, 2] : List (Fin 5)).idxOf x)
    (Order.Circular.linearToCyclicRel (A := ℕ))

/-- Definitional formula for `cyclicFiveCounter`. -/
theorem cyclicFiveCounter_def :
    cyclicFiveCounter =
      Order.Circular.comapRel (fun x : Fin 5 ↦ ([0, 3, 1, 4, 2] : List (Fin 5)).idxOf x)
        (Order.Circular.linearToCyclicRel (A := ℕ)) := by
  unfold cyclicFiveCounter; rfl

/-- Unfolding characterization of `cyclicFiveCounter`. -/
@[simp, grind =]
theorem cyclicFiveCounter_iff {a b c : Fin 5} :
    cyclicFiveCounter a b c ↔
      Order.Circular.linearToCyclicRel
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf a)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf b)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf c) := by
  rw [cyclicFiveCounter_def, Order.Circular.comapRel_iff]

/-- `cyclicFiveCounter` is a total cyclic order on `Fin 5`. -/
theorem isTotalCyclicOrder_cyclicFiveCounter :
    Order.Circular.IsTotalCyclicOrder cyclicFiveCounter := by
  have hinj : Function.Injective (fun x : Fin 5 ↦ ([0, 3, 1, 4, 2] : List (Fin 5)).idxOf x) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  rw [cyclicFiveCounter_def]
  exact (Order.Circular.linearToCyclicRel_isTotalCyclicOrder ℕ).comap hinj

private lemma mem_maximalEdges_graphFiveCounter {e : DirectedEdge 5}
    (he : e ∈ graphFiveCounter.maximalEdges) :
    (e.src = 0 ∧ e.dst = 2) ∨ (e.src = 2 ∧ e.dst = 4) := by
  rw [DCGraph.mem_maximalEdges_iff_rightEnd, DCGraph.prevRightEnd_def,
    rightEnd_graphFiveCounter] at he
  rcases he with ⟨hd, hp⟩
  have hsd : ∀ s : Fin 5, e.src = s → (s = 0 ∧ e.dst = 2) ∨ (s = 2 ∧ e.dst = 4) := by
    intro s hs
    rw [hs] at hd hp
    fin_cases s
    · exact Or.inl ⟨rfl, by simpa using hd⟩
    · exact absurd hp (by decide)
    · exact Or.inr ⟨rfl, by simpa using hd⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  exact hsd e.src rfl

private lemma cyclicFiveCounter_extends_literalSeed (a b c : Fin 5)
    (h : LiteralSeed graphFiveCounter a b c) : cyclicFiveCounter a b c := by
  rw [cyclicFiveCounter_iff, Order.Circular.linearToCyclicRel_iff]
  cases h with
  | @chain e he k hk0 hk1 =>
    rcases mem_maximalEdges_graphFiveCounter he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs] at hk0; rw [hd] at hk1
      have hk : k = 1 := by dsimp at hk0 hk1; omega
      subst hk; rw [hs]
      change Order.Circular.linearToCyclicRel
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 0)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 1)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 2)
      rw [Order.Circular.linearToCyclicRel_iff]; decide
    · rw [hs] at hk0; rw [hd] at hk1
      have hk : k = 3 := by dsimp at hk0 hk1; omega
      subst hk; rw [hs]
      change Order.Circular.linearToCyclicRel
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 2)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 3)
        (([0, 3, 1, 4, 2] : List (Fin 5)).idxOf 4)
      rw [Order.Circular.linearToCyclicRel_iff]; decide
  | @pred_src e he h0 =>
    rcases mem_maximalEdges_graphFiveCounter he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs] at h0; exfalso; revert h0; decide
    · have hp : (⟨e.src.val - 1, Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) e.src.isLt⟩ : Fin 5) =
          1 := Fin.ext (by dsimp; rw [hs]; decide)
      rw [hp, hs, hd]; decide
  | @succ_dst e he hN =>
    rcases mem_maximalEdges_graphFiveCounter he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have hq : (⟨e.dst.val + 1, hN⟩ : Fin 5) = 3 := Fin.ext (by dsimp; rw [hd]; decide)
      rw [hq, hs, hd]; decide
    · rw [hd] at hN; exfalso; revert hN; decide

/-- Refutation of the literal fiber claim (`main.tex:317`) at $N = 5$: `cyclicFiveCounter` is a
total cyclic order extending `literalPartialCyclicOrder graphFiveCounter`, yet
`circularDCGraph cyclicFiveCounter _ ≠ graphFiveCounter` because its rightmost neighbor at vertex
`1` is `3 ≠ 2`. -/
theorem exists_literal_extension_ne_at_five :
    graphFiveCounter.IsConnected ∧
      Order.Circular.IsTotalCyclicOrder cyclicFiveCounter ∧
      (∀ a b c : Fin 5, literalPartialCyclicOrder graphFiveCounter a b c →
        cyclicFiveCounter a b c) ∧
      (circularDCGraph cyclicFiveCounter isTotalCyclicOrder_cyclicFiveCounter).rightEnd 1 = 3 ∧
      graphFiveCounter.rightEnd 1 = 2 ∧
      circularDCGraph cyclicFiveCounter isTotalCyclicOrder_cyclicFiveCounter ≠
        graphFiveCounter := by
  have hext : ∀ a b c : Fin 5,
      literalPartialCyclicOrder graphFiveCounter a b c → cyclicFiveCounter a b c := by
    rw [literalPartialCyclicOrder_def]
    exact partialCyclicClosure_le_of_isPartialCyclicOrder
      isTotalCyclicOrder_cyclicFiveCounter.isPartialCyclicOrder
      cyclicFiveCounter_extends_literalSeed
  have hbeta1 : (circularDCGraph cyclicFiveCounter
      isTotalCyclicOrder_cyclicFiveCounter).rightEnd 1 = 3 := by
    rw [rightEnd_circularDCGraph]
    refine betaZ_eq_of_wrap isTotalCyclicOrder_cyclicFiveCounter (by decide) ?_
      (Or.inr ⟨by decide, by decide, ?_⟩)
    · rw [isZChain_intervalList_iff cyclicFiveCounter (by decide)]
      intro k hk0 hk1
      have hk : k = 2 := by dsimp at hk0 hk1; omega
      have hk_eq : (⟨k, by omega⟩ : Fin 5) = 2 := by ext; exact hk
      have hk1_eq : (⟨k + 1, by omega⟩ : Fin 5) = 3 := by ext; dsimp; omega
      rw [hk_eq, hk1_eq, cyclicFiveCounter_iff, Order.Circular.linearToCyclicRel_iff]
      decide
    · rw [cyclicFiveCounter_iff, Order.Circular.linearToCyclicRel_iff]
      decide
  have hre1 : graphFiveCounter.rightEnd 1 = 2 := by
    rw [rightEnd_graphFiveCounter]; rfl
  have hne : circularDCGraph cyclicFiveCounter isTotalCyclicOrder_cyclicFiveCounter ≠
      graphFiveCounter := by
    intro heq
    have h1 := congrArg (fun G : DCGraph 5 ↦ G.rightEnd 1) heq
    rw [hbeta1, hre1] at h1
    revert h1; decide
  exact ⟨graphFiveCounter_isConnected, isTotalCyclicOrder_cyclicFiveCounter,
    hext, hbeta1, hre1, hne⟩

/-- Literal statement of Conjecture 1.8 (`\label{conj:cyclicorder}`, `main.tex:319–322`) using
the un-repaired partial cyclic order `literalPartialCyclicOrder G` ($Z'_G$) and the distinct-jump
realization condition on $Q^{2N}$ (`main.tex:304`). -/
def LiteralCyclicOrderRealizabilityConjecture (N : ℕ) : Prop :=
  ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
    ∀ Z : Fin N → Fin N → Fin N → Prop,
      Order.Circular.IsTotalCyclicOrder Z →
      (∀ a b c : Fin N, literalPartialCyclicOrder G a b c → Z a b c) →
      ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z

/-- Definitional formula for `LiteralCyclicOrderRealizabilityConjecture`. -/
theorem literalCyclicOrderRealizabilityConjecture_def (N : ℕ) :
    LiteralCyclicOrderRealizabilityConjecture N =
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, literalPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z := by
  unfold LiteralCyclicOrderRealizabilityConjecture; rfl

/-- Unfolding characterization of `LiteralCyclicOrderRealizabilityConjecture`. -/
@[simp, grind =]
theorem literalCyclicOrderRealizabilityConjecture_iff (N : ℕ) :
    LiteralCyclicOrderRealizabilityConjecture N ↔
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, literalPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z := by
  rw [literalCyclicOrderRealizabilityConjecture_def]

/-- Equivalence of `LiteralCyclicOrderRealizabilityConjecture` with realization on
$P_G \cap Q^{2N}$ via `strictJumpCyclicOrder`. -/
theorem literalCyclicOrderRealizabilityConjecture_iff_connectedParamSpace (N : ℕ) :
    LiteralCyclicOrderRealizabilityConjecture N ↔
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, literalPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN ∩ connectedParamSpace N hN,
            strictJumpCyclicOrder w hN = Z := by
  rw [literalCyclicOrderRealizabilityConjecture_iff]
  refine forall₄_congr fun hN G hG Z ↦ forall₂_congr fun _ _ ↦ ?_
  constructor
  · rintro ⟨w, hw_reg, hw_dist, hw_eq⟩
    refine ⟨w, ⟨hw_reg, paramRegion_inter_distinctJump_subset_connectedParamSpace
      hN hG ⟨hw_reg, hw_dist⟩⟩, ?_⟩
    exact hw_dist.strictJumpCyclicOrder_eq_jumpCyclicOrder.trans hw_eq
  · rintro ⟨w, ⟨hw_reg, hw_conn⟩, hw_eq⟩
    have hw_dist : HasDistinctJumpPhases w hN := (mem_connectedParamSpace_iff.mp hw_conn).2
    refine ⟨w, hw_reg, hw_dist, ?_⟩
    exact hw_dist.strictJumpCyclicOrder_eq_jumpCyclicOrder.symm.trans hw_eq

/-- `cyclicFiveCounter` cannot arise as `jumpCyclicOrder w _` for any $w \in P_{G_5}$, even
without requiring distinct jump phases. -/
theorem not_exists_paramRegion_jumpCyclicOrder_cyclicFiveCounter :
    ¬ ∃ w ∈ paramRegion graphFiveCounter (by omega),
      jumpCyclicOrder w (by omega) = cyclicFiveCounter := by
  rintro ⟨w, hw_reg, hw_eq⟩
  obtain ⟨hconn, htot, _, _, _, hne⟩ := exists_literal_extension_ne_at_five
  have hstat_conn : (stationaryDCGraph w (by omega)).IsConnected := by
    rwa [mem_paramRegion_iff.mp hw_reg]
  have hF := circularDCGraph_jumpCyclicOrder_eq_of_isConnected hstat_conn
  rw [mem_paramRegion_iff.mp hw_reg] at hF
  have hF' : circularDCGraph cyclicFiveCounter htot = graphFiveCounter := by
    rw [← hF, ← (circularDCGraph cyclicFiveCounter htot).ofRightEnd_rightEnd,
      ← (circularDCGraph (jumpCyclicOrder w (by omega))
        (isTotalCyclicOrder_jumpCyclicOrder w (by omega))).ofRightEnd_rightEnd]
    congr 1; funext i
    rw [rightEnd_circularDCGraph, rightEnd_circularDCGraph, hw_eq]
  exact hne hF'

/-- Standard-Lean-axioms disproof of literal Conjecture 1.8 at $N = 5$. -/
theorem not_literalCyclicOrderRealizabilityConjecture_five :
    ¬ LiteralCyclicOrderRealizabilityConjecture 5 := by
  intro hconj
  obtain ⟨hconn, htot, hext, _, _, _⟩ := exists_literal_extension_ne_at_five
  obtain ⟨w, hw_reg, _, hw_eq⟩ :=
    hconj (by omega) graphFiveCounter hconn cyclicFiveCounter htot hext
  exact not_exists_paramRegion_jumpCyclicOrder_cyclicFiveCounter ⟨w, hw_reg, hw_eq⟩

/-- Sharp seed triples defining the repaired partial cyclic order $Z''_G$:
for every vertex $i$, the chain triples of $(i, \ldots, b_G(i))$ and the wrap-around triple
$(b_G(i), i, b_G(i) + 1)$ whenever $b_G(i) + 1 < N$. -/
inductive SharpSeed {N : ℕ} (G : DCGraph N) : Fin N → Fin N → Fin N → Prop
  | chain {i : Fin N} {k : ℕ} (hk0 : i.val < k) (hk1 : k + 1 ≤ (G.rightEnd i).val) :
      SharpSeed G i ⟨k, by omega⟩ ⟨k + 1, by omega⟩
  | wrap {i : Fin N} (hN : (G.rightEnd i).val + 1 < N) :
      SharpSeed G (G.rightEnd i) i ⟨(G.rightEnd i).val + 1, hN⟩

/-- Sharp repaired partial cyclic order $Z''_G$ whose circular extensions are precisely the fiber
$F_N^{-1}(G)$ for every connected $G$. -/
def sharpPartialCyclicOrder {N : ℕ} (G : DCGraph N) : Fin N → Fin N → Fin N → Prop :=
  partialCyclicClosure (SharpSeed G)

/-- Definitional formula for `sharpPartialCyclicOrder`. -/
theorem sharpPartialCyclicOrder_def {N : ℕ} (G : DCGraph N) :
    sharpPartialCyclicOrder G = partialCyclicClosure (SharpSeed G) := by
  unfold sharpPartialCyclicOrder; rfl

/-- Exact fiber characterization: for every connected DC graph $G$ on `Fin N` ($0 < N$) and total
cyclic order $Z$, $F_N(Z) = G$ if and only if $Z$ extends `sharpPartialCyclicOrder G` ($Z''_G$). -/
theorem mem_fiber_iff_extends_sharpPartialCyclicOrder {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected)
    (Z : Fin N → Fin N → Fin N → Prop) (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    circularDCGraph Z hZ = G ↔
      ∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → Z a b c := by
  rw [sharpPartialCyclicOrder_def,
    forall_partialCyclicClosure_imp_iff hZ.isPartialCyclicOrder]
  constructor
  · intro hfg a b c hs
    have hb : ∀ i : Fin N, betaZ Z i = G.rightEnd i := fun i ↦ by
      rw [← hfg, rightEnd_circularDCGraph]
    cases hs with
    | chain hk0 hk1 =>
      have hc := isZChain_intervalList_betaZ Z a
      rw [hb a] at hc
      exact (isZChain_intervalList_iff Z (G.le_rightEnd a)).mp hc _ hk0 hk1
    | wrap hlt =>
      have hbi := hb b
      have hw := (betaZ_wrap hZ b (by rw [hbi]; exact hlt)).2
      have hj1 : (⟨(betaZ Z b).val + 1, by rw [hbi]; exact hlt⟩ : Fin N) =
          ⟨(G.rightEnd b).val + 1, hlt⟩ := Fin.ext (by dsimp; rw [hbi])
      rw [hj1] at hw
      rwa [hbi] at hw
  · intro hseed
    rw [← G.ofRightEnd_rightEnd, circularDCGraph_def]
    congr 1
    funext i
    let j := G.rightEnd i
    have hchain : IsZChain Z (intervalList N i j) := by
      rw [isZChain_intervalList_iff Z (G.le_rightEnd i)]
      intro k hk0 hk1
      exact hseed _ _ _ (SharpSeed.chain hk0 hk1)
    refine betaZ_eq_of_wrap hZ (G.le_rightEnd i) hchain ?_
    by_cases hjN : j.val + 1 = N
    · exact Or.inl hjN
    · have hjN' : j.val + 1 < N := by omega
      have hij : i < j := (DCGraph.isConnected_iff_lt_rightEnd hN).mp hG i (by
        have := Fin.le_def.mp (G.le_rightEnd i); omega)
      exact Or.inr ⟨hjN', hij, hseed _ _ _ (SharpSeed.wrap hjN')⟩

/-- For every connected $G$ ($0 < N$), `sharpPartialCyclicOrder G` is a valid partial cyclic
order. -/
theorem isPartialCyclicOrder_sharpPartialCyclicOrder {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) :
    Order.Circular.IsPartialCyclicOrder (sharpPartialCyclicOrder G) := by
  obtain ⟨Z, hZ, hfg⟩ := surjective_circularDCGraph hN hG
  rw [sharpPartialCyclicOrder_def]
  refine isPartialCyclicOrder_partialCyclicClosure_of_exists ⟨Z, hZ.isPartialCyclicOrder, ?_⟩
  exact (forall_partialCyclicClosure_imp_iff hZ.isPartialCyclicOrder).mp
    ((mem_fiber_iff_extends_sharpPartialCyclicOrder hN hG Z hZ).mp hfg)

/-- Seed triples obtained by augmenting `LiteralSeed G` with `(e.dst - 1, e.src, e.dst)` for
every minimal missing edge `e ∈ G.minimalMissingEdges`. -/
inductive RepairedLiteralSeed {N : ℕ} (G : DCGraph N) : Fin N → Fin N → Fin N → Prop
  | literal {a b c : Fin N} : LiteralSeed G a b c → RepairedLiteralSeed G a b c
  | minimalMissing {e : DirectedEdge N} (he : e ∈ G.minimalMissingEdges) :
      RepairedLiteralSeed G
        ⟨e.dst.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt (Fin.lt_def.mp e.src_lt_dst))
          Nat.one_pos) e.dst.isLt⟩ e.src e.dst

private lemma sharp_chain_rel {N : ℕ} (hN : 0 < N) {G : DCGraph N} (hG : G.IsConnected)
    {i a b c : Fin N} (hia : i ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ G.rightEnd i) :
    sharpPartialCyclicOrder G a b c := by
  have hpo := isPartialCyclicOrder_sharpPartialCyclicOrder hN hG
  have hchain : IsZChain (sharpPartialCyclicOrder G) (intervalList N i (G.rightEnd i)) := by
    rw [isZChain_intervalList_iff _ (G.le_rightEnd i)]
    intro k hk0 hk1
    exact partialCyclicClosure.base (SharpSeed.chain hk0 hk1)
  have hrel := isZChain_rel_of_lt hpo (nodup_intervalList N i (G.rightEnd i)) hchain
    (r := a.val - i.val) (s := b.val - i.val) (t := c.val - i.val)
    (by have : i.val ≤ a.val := hia; have : a.val < b.val := hab; omega)
    (by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega)
    (by rw [length_intervalList (G.le_rightEnd i)]
        have : i.val ≤ (G.rightEnd i).val := G.le_rightEnd i
        have : c.val ≤ (G.rightEnd i).val := hc
        omega)
  simp only [getElem_intervalList] at hrel
  have ha_eq : (⟨i.val + (a.val - i.val), by omega⟩ : Fin N) = a := by
    ext; have : i.val ≤ a.val := hia; dsimp; omega
  have hb_eq : (⟨i.val + (b.val - i.val), by omega⟩ : Fin N) = b := by
    ext; have : i.val ≤ a.val := hia; have : a.val < b.val := hab; dsimp; omega
  have hc_eq : (⟨i.val + (c.val - i.val), by omega⟩ : Fin N) = c := by
    ext; have : i.val ≤ a.val := hia; have : a.val < b.val := hab
    have : b.val < c.val := hbc; dsimp; omega
  rwa [ha_eq, hb_eq, hc_eq] at hrel

private lemma repairedLiteralSeed_subset_sharp {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) (a b c : Fin N)
    (h : RepairedLiteralSeed G a b c) : sharpPartialCyclicOrder G a b c := by
  have hpo := isPartialCyclicOrder_sharpPartialCyclicOrder hN hG
  cases h with
  | literal hl =>
    cases hl with
    | @chain e he k hk0 hk1 =>
      have hdst := (DCGraph.mem_maximalEdges_iff_rightEnd.mp he).1
      rw [hdst] at hk1
      exact partialCyclicClosure.base (SharpSeed.chain hk0 hk1)
    | @succ_dst e he hlt =>
      have hdst := (DCGraph.mem_maximalEdges_iff_rightEnd.mp he).1
      have hlt' : (G.rightEnd e.src).val + 1 < N := by rw [← hdst]; exact hlt
      have hw := partialCyclicClosure.base (SharpSeed.wrap (G := G) hlt')
      have hj : (⟨(G.rightEnd e.src).val + 1, hlt'⟩ : Fin N) = ⟨e.dst.val + 1, hlt⟩ :=
        Fin.ext (by dsimp; rw [hdst])
      rw [hj] at hw
      rwa [← hdst] at hw
    | @pred_src e he h0 =>
      have hmax := DCGraph.mem_maximalEdges_iff_rightEnd.mp he
      have hdst : e.dst = G.rightEnd e.src := hmax.1
      have hprev : G.prevRightEnd e.src < G.rightEnd e.src := hmax.2
      let i := e.src
      let i' : Fin N := ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) i.isLt⟩
      let r := G.rightEnd i'
      have hr_eq : r = G.prevRightEnd i := by
        dsimp [r, i', i]
        rw [DCGraph.prevRightEnd_def]
        simp only [Nat.ne_of_gt h0, ↓reduceDIte]
      have hr_lt_j : r < G.rightEnd i := hr_eq ▸ hprev
      have hi'_lt_r : i' < r := (DCGraph.isConnected_iff_lt_rightEnd hN).mp hG i'
        (by dsimp [i']; omega)
      have hi_le_r : i ≤ r := Fin.le_def.mpr (by
        have : i'.val < r.val := hi'_lt_r; dsimp [i'] at this; omega)
      have hr1_lt : r.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hr_lt_j)
        (G.rightEnd i).isLt
      let r1 : Fin N := ⟨r.val + 1, hr1_lt⟩
      have hr1_le : r1 ≤ G.rightEnd i :=
        Fin.le_def.mpr (show r1.val ≤ (G.rightEnd i).val from Nat.succ_le_of_lt hr_lt_j)
      have hwrap : sharpPartialCyclicOrder G r i' r1 :=
        partialCyclicClosure.base (SharpSeed.wrap hr1_lt)
      have h_ir1 : sharpPartialCyclicOrder G i i' r1 := by
        rcases eq_or_lt_of_le hi_le_r with hir | hir
        · rwa [hir]
        · have hchain1 := sharp_chain_rel hN hG le_rfl hir
            (Fin.lt_def.mpr (show r.val < r1.val from Nat.lt_succ_self _)) hr1_le
          have hc1 : sharpPartialCyclicOrder G r1 i r := hpo.cyclic_right hchain1
          have hc2 : sharpPartialCyclicOrder G r1 r i' := hpo.cyclic_right hwrap
          have htr := (hpo.trans_distinct
            (Fin.ne_of_val_ne (by dsimp [r1]; have : i.val < r.val := hir; omega))
            (Fin.ne_of_val_ne (by dsimp [r1]; omega))
            (Fin.ne_of_val_ne (by dsimp [r1, i']; have : i'.val < r.val := hi'_lt_r; omega))
            hir.ne
            (Fin.ne_of_val_ne (by dsimp [i']; omega))
            hi'_lt_r.ne'
            hc1 hc2).1
          exact hpo.cyclic_left htr
      have h_i_j : sharpPartialCyclicOrder G i i' (G.rightEnd i) := by
        rcases eq_or_lt_of_le hr1_le with h1 | h1
        · rwa [h1] at h_ir1
        · have hchain2 := sharp_chain_rel hN hG le_rfl
            (Fin.lt_def.mpr (by have : i.val ≤ r.val := hi_le_r; dsimp [r1]; omega))
            h1 le_rfl
          exact (hpo.trans_distinct
            (Fin.ne_of_val_ne (by dsimp [i']; omega))
            (Fin.ne_of_val_ne (by dsimp [r1]; omega))
            (Fin.lt_of_le_of_lt hi_le_r hr_lt_j).ne
            (Fin.ne_of_val_ne (by dsimp [i', r1]; omega))
            (Fin.ne_of_val_ne (by dsimp [i']; omega))
            h1.ne h_ir1 hchain2).1
      rwa [hdst]
  | @minimalMissing e he =>
    have hmin := (DCGraph.mem_minimalMissingEdges_iff_rightEnd.mp he).1
    have hlt : (G.rightEnd e.src).val + 1 < N := by rw [← hmin]; exact e.dst.isLt
    have hw := partialCyclicClosure.base (SharpSeed.wrap (G := G) hlt)
    have h1 : G.rightEnd e.src = ⟨e.dst.val - 1, Nat.lt_trans
        (Nat.sub_lt (Nat.zero_lt_of_lt (Fin.lt_def.mp e.src_lt_dst)) Nat.one_pos) e.dst.isLt⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨(G.rightEnd e.src).val + 1, hlt⟩ : Fin N) = e.dst :=
      Fin.ext (by dsimp; rw [← hmin])
    rw [h2] at hw
    rwa [h1] at hw

private lemma intervalList_drop_eq_local {N : ℕ} {i i' m : Fin N}
    (hi : i ≤ i') (him : i' ≤ m) :
    (intervalList N i m).drop (i'.val - i.val) = intervalList N i' m := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · rw [List.length_drop, length_intervalList (hi.trans him), length_intervalList him]
    have h1 : i.val ≤ i'.val := hi; have h2 : i'.val ≤ m.val := him; omega
  · simp only [List.getElem_drop, getElem_intervalList]
    have h1 : i.val ≤ i'.val := hi; ext; dsimp; omega

private lemma repaired_chain_of_le_rightEnd {N : ℕ} {G : DCGraph N}
    (hP : Order.Circular.IsPartialCyclicOrder (partialCyclicClosure (RepairedLiteralSeed G)))
    (i : Fin N) :
    IsZChain (partialCyclicClosure (RepairedLiteralSeed G)) (intervalList N i (G.rightEnd i)) := by
  rcases eq_or_lt_of_le (G.le_rightEnd i) with heq | hlt
  · rw [← heq]; exact isZChain_intervalList_self _ i
  · let S : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ G.rightEnd x = G.rightEnd i
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    let i₀ : Fin N := S.min' hS
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hi₀_le : i₀ ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
    have hi₀_lt : i₀ < G.rightEnd i₀ := by
      rw [hi₀_mem.2]
      exact hi₀_le.trans_lt hlt
    have hprev : G.prevRightEnd i₀ < G.rightEnd i₀ := by
      rw [DCGraph.prevRightEnd_def]
      split_ifs with hz
      · have : (⟨0, Nat.zero_lt_of_lt i₀.isLt⟩ : Fin N) = i₀ := Fin.ext hz.symm
        rwa [this]
      · have hlt_i₀ : (⟨i₀.val - 1, by omega⟩ : Fin N) < i₀ :=
          Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
        have hnot : (⟨i₀.val - 1, by omega⟩ : Fin N) ∉ S := fun hm ↦
          not_le_of_gt hlt_i₀ (Finset.min'_le S _ hm)
        rw [Finset.mem_filter] at hnot
        have hne : G.rightEnd ⟨i₀.val - 1, by omega⟩ ≠ G.rightEnd i := fun he ↦
          hnot ⟨Finset.mem_univ _, he⟩
        rw [← hi₀_mem.2] at hne
        exact lt_of_le_of_ne (G.rightEnd_mono hlt_i₀.le) hne
    let e : DirectedEdge N := DirectedEdge.mk' i₀ (G.rightEnd i) (hi₀_mem.2 ▸ hi₀_lt)
    have he_max : e ∈ G.maximalEdges := by
      rw [DCGraph.mem_maximalEdges_iff_rightEnd]
      simp only [e, DirectedEdge.src_mk', DirectedEdge.dst_mk']
      exact ⟨hi₀_mem.2.symm, hi₀_mem.2.symm ▸ hprev⟩
    have hc₀ : IsZChain (partialCyclicClosure (RepairedLiteralSeed G))
        (intervalList N i₀ (G.rightEnd i)) := by
      rw [isZChain_intervalList_iff _ (hi₀_le.trans (G.le_rightEnd i))]
      intro k hk0 hk1
      have hch := partialCyclicClosure.base
        (RepairedLiteralSeed.literal (LiteralSeed.chain he_max k
          (by simpa only [e, DirectedEdge.src_mk'] using hk0)
          (by simpa only [e, DirectedEdge.dst_mk'] using hk1)))
      simpa only [e, DirectedEdge.src_mk'] using hch
    have hdrop := isZChain_drop hP (nodup_intervalList N i₀ (G.rightEnd i)) hc₀ (i.val - i₀.val)
    rwa [intervalList_drop_eq_local hi₀_le (G.le_rightEnd i)] at hdrop

/-- Equivalence of partial cyclic orders: for every connected DC graph $G$ on `Fin N` ($0 < N$),
`sharpPartialCyclicOrder G` ($Z''_G$) equals the partial cyclic closure of `LiteralSeed G` augmented
with the minimal-missing-edge triples `(e.dst - 1, e.src, e.dst)`. -/
theorem sharpPartialCyclicOrder_eq_repairedLiteral {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) :
    sharpPartialCyclicOrder G = partialCyclicClosure (RepairedLiteralSeed G) := by
  let P := partialCyclicClosure (RepairedLiteralSeed G)
  obtain ⟨Z, hZ, hfg⟩ := surjective_circularDCGraph hN hG
  have hZ_sharp := (mem_fiber_iff_extends_sharpPartialCyclicOrder hN hG Z hZ).mp hfg
  have hP_po : Order.Circular.IsPartialCyclicOrder P :=
    isPartialCyclicOrder_partialCyclicClosure_of_exists ⟨Z, hZ.isPartialCyclicOrder,
      fun a b c hr ↦ hZ_sharp a b c (repairedLiteralSeed_subset_sharp hN hG a b c hr)⟩
  have hP_le_sharp : ∀ a b c : Fin N, P a b c → sharpPartialCyclicOrder G a b c :=
    partialCyclicClosure_le_of_isPartialCyclicOrder
      (isPartialCyclicOrder_sharpPartialCyclicOrder hN hG) (repairedLiteralSeed_subset_sharp hN hG)
  have hsharp_le_P : ∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → P a b c := by
    refine partialCyclicClosure_le_of_isPartialCyclicOrder hP_po fun a b c hs ↦ ?_
    cases hs with
    | chain hk0 hk1 =>
      exact (isZChain_intervalList_iff P (G.le_rightEnd a)).mp
        (repaired_chain_of_le_rightEnd hP_po a) _ hk0 hk1
    | wrap hjN =>
      let j := G.rightEnd b
      have hjN' : j.val + 1 < N := hjN
      let j₁ : Fin N := ⟨j.val + 1, hjN'⟩
      let S : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ G.rightEnd x = j
      have hS : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
      let k₀ : Fin N := S.max' hS
      have hk₀_mem := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hbk₀ : b ≤ k₀ := Finset.le_max' S b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)
      have hj_lt : j < G.rightEnd j := (DCGraph.isConnected_iff_lt_rightEnd hN).mp hG j hjN'
      have hk₀_lt_j : k₀ < j := by
        by_contra! hjk
        have hj_le := G.rightEnd_mono hjk
        rw [hk₀_mem] at hj_le
        exact not_le_of_gt hj_lt hj_le
      have hk₀_lt_j1 : k₀ < j₁ := hk₀_lt_j.trans (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
      let e : DirectedEdge N := DirectedEdge.mk' k₀ j₁ hk₀_lt_j1
      have he_min : e ∈ G.minimalMissingEdges := by
        rw [DCGraph.mem_minimalMissingEdges_iff_rightEnd]
        simp only [e, DirectedEdge.src_mk', DirectedEdge.dst_mk']
        refine ⟨by dsimp [j₁]; rw [hk₀_mem], fun hk1 ↦ ?_⟩
        have hnot : (⟨k₀.val + 1, hk1⟩ : Fin N) ∉ S := fun hm ↦
          not_lt_of_ge (Finset.le_max' S _ hm) (Fin.lt_def.mpr (Nat.lt_succ_self k₀.val))
        rw [Finset.mem_filter] at hnot
        have hne : G.rightEnd ⟨k₀.val + 1, hk1⟩ ≠ j := fun he ↦ hnot ⟨Finset.mem_univ _, he⟩
        have hlt_r : j < G.rightEnd ⟨k₀.val + 1, hk1⟩ :=
          lt_of_le_of_ne (hk₀_mem ▸ G.rightEnd_mono (Fin.le_def.mpr (Nat.le_succ _))) hne.symm
        exact Fin.le_def.mpr (Nat.succ_le_of_lt hlt_r)
      have hminP : P j k₀ j₁ := by
        have hm := partialCyclicClosure.base (RepairedLiteralSeed.minimalMissing he_min)
        simp only [e, DirectedEdge.src_mk', DirectedEdge.dst_mk'] at hm
        have hfj : (⟨j₁.val - 1, Nat.lt_trans (Nat.sub_lt
            (Nat.zero_lt_of_lt (Fin.lt_def.mp hk₀_lt_j1)) Nat.one_pos) j₁.isLt⟩ : Fin N) = j :=
          Fin.ext (by dsimp [j₁])
        rwa [hfj] at hm
      rcases eq_or_lt_of_le hbk₀ with hbk_eq | hbk₀_lt
      · change P j b j₁; rw [hbk_eq]; exact hminP
      · have hchain_b := repaired_chain_of_le_rightEnd hP_po b
        have hrel := isZChain_rel_of_lt hP_po (nodup_intervalList N b j) hchain_b
          (r := 0) (s := k₀.val - b.val) (t := j.val - b.val)
          (by have : b.val < k₀.val := hbk₀_lt; omega)
          (by have : k₀.val < j.val := hk₀_lt_j; omega)
          (by rw [length_intervalList (G.le_rightEnd b)]
              have : b.val ≤ j.val := G.le_rightEnd b; omega)
        simp only [getElem_intervalList] at hrel
        have hb0 : (⟨b.val + 0, by omega⟩ : Fin N) = b := by ext; simp
        have hk0 : (⟨b.val + (k₀.val - b.val), by omega⟩ : Fin N) = k₀ := by
          ext; have : b.val < k₀.val := hbk₀_lt; dsimp; omega
        have hj0 : (⟨b.val + (j.val - b.val), by omega⟩ : Fin N) = j := by
          ext; have : b.val ≤ j.val := G.le_rightEnd b; dsimp; omega
        rw [hb0, hk0, hj0] at hrel
        have hrot := hP_po.cyclic_left (hP_po.cyclic_left hrel)
        have hbj_lt : b.val < j.val := hbk₀_lt.trans hk₀_lt_j
        exact (hP_po.trans_distinct
          (Fin.ne_of_val_ne (by omega))
          hk₀_lt_j.ne'
          (Fin.ne_of_val_ne (by dsimp [j₁]; omega))
          hbk₀_lt.ne
          (Fin.ne_of_val_ne (by dsimp [j₁]; omega))
          hk₀_lt_j1.ne hrot hminP).1
  ext a b c
  exact ⟨hsharp_le_P a b c, hP_le_sharp a b c⟩

/-- Every triple of `literalPartialCyclicOrder G` belongs to `sharpPartialCyclicOrder G` for
connected $G$. -/
theorem literalPartialCyclicOrder_le_sharpPartialCyclicOrder {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) {a b c : Fin N}
    (h : literalPartialCyclicOrder G a b c) : sharpPartialCyclicOrder G a b c := by
  have heq := sharpPartialCyclicOrder_eq_repairedLiteral hN hG
  have hpo :
      Order.Circular.IsPartialCyclicOrder (partialCyclicClosure (RepairedLiteralSeed G)) := by
    rw [← heq]
    exact isPartialCyclicOrder_sharpPartialCyclicOrder hN hG
  rw [heq]
  exact partialCyclicClosure_le_of_isPartialCyclicOrder hpo
    (fun _ _ _ hl ↦ partialCyclicClosure.base (RepairedLiteralSeed.literal hl))
    a b c h

/-- For every connected $G$ ($0 < N$), `literalPartialCyclicOrder G` ($Z'_G$) is a valid partial
cyclic order. -/
theorem isPartialCyclicOrder_literalPartialCyclicOrder {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) :
    Order.Circular.IsPartialCyclicOrder (literalPartialCyclicOrder G) := by
  rw [literalPartialCyclicOrder_def]
  exact isPartialCyclicOrder_partialCyclicClosure_of_exists
    ⟨sharpPartialCyclicOrder G, isPartialCyclicOrder_sharpPartialCyclicOrder hN hG,
      fun a b c hl ↦ literalPartialCyclicOrder_le_sharpPartialCyclicOrder hN hG
        (partialCyclicClosure.base hl)⟩

/-- Repaired statement of Conjecture 1.8 (`\label{conj:cyclicorder}`, `main.tex:319–322`):
for every connected DC graph $G$ on `Fin N` ($0 < N$), every circular extension $Z$ of
`sharpPartialCyclicOrder G` ($Z''_G$) arises as the cursor jump cyclic order for some
$w \in P_G \cap Q^{2N}$ (i.e. $w \in P_G$ with distinct cursor jump phases, `main.tex:304`). -/
def SharpCyclicOrderRealizabilityConjecture (N : ℕ) : Prop :=
  ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
    ∀ Z : Fin N → Fin N → Fin N → Prop,
      Order.Circular.IsTotalCyclicOrder Z →
      (∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → Z a b c) →
      ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z

/-- Definitional formula for `SharpCyclicOrderRealizabilityConjecture`. -/
theorem sharpCyclicOrderRealizabilityConjecture_def (N : ℕ) :
    SharpCyclicOrderRealizabilityConjecture N =
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z := by
  unfold SharpCyclicOrderRealizabilityConjecture; rfl

/-- Unfolding characterization of `SharpCyclicOrderRealizabilityConjecture`. -/
@[simp, grind =]
theorem sharpCyclicOrderRealizabilityConjecture_iff (N : ℕ) :
    SharpCyclicOrderRealizabilityConjecture N ↔
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN, HasDistinctJumpPhases w hN ∧ jumpCyclicOrder w hN = Z := by
  rw [sharpCyclicOrderRealizabilityConjecture_def]

/-- Equivalence of `SharpCyclicOrderRealizabilityConjecture` with realization on
$P_G \cap Q^{2N}$ via `strictJumpCyclicOrder`. -/
theorem sharpCyclicOrderRealizabilityConjecture_iff_connectedParamSpace (N : ℕ) :
    SharpCyclicOrderRealizabilityConjecture N ↔
      ∀ (hN : 0 < N) (G : DCGraph N), G.IsConnected →
        ∀ Z : Fin N → Fin N → Fin N → Prop,
          Order.Circular.IsTotalCyclicOrder Z →
          (∀ a b c : Fin N, sharpPartialCyclicOrder G a b c → Z a b c) →
          ∃ w ∈ paramRegion G hN ∩ connectedParamSpace N hN,
            strictJumpCyclicOrder w hN = Z := by
  rw [sharpCyclicOrderRealizabilityConjecture_iff]
  refine forall₄_congr fun hN G hG Z ↦ forall₂_congr fun _ _ ↦ ?_
  constructor
  · rintro ⟨w, hw_reg, hw_dist, hw_eq⟩
    refine ⟨w, ⟨hw_reg, paramRegion_inter_distinctJump_subset_connectedParamSpace
      hN hG ⟨hw_reg, hw_dist⟩⟩, ?_⟩
    exact hw_dist.strictJumpCyclicOrder_eq_jumpCyclicOrder.trans hw_eq
  · rintro ⟨w, ⟨hw_reg, hw_conn⟩, hw_eq⟩
    have hw_dist : HasDistinctJumpPhases w hN := (mem_connectedParamSpace_iff.mp hw_conn).2
    refine ⟨w, hw_reg, hw_dist, ?_⟩
    exact hw_dist.strictJumpCyclicOrder_eq_jumpCyclicOrder.symm.trans hw_eq

/-- Base case $N = 1$ of the repaired Conjecture 1.8 (`HasDistinctJumpPhases` holds vacuously
on `Fin 1`). -/
theorem sharpCyclicOrderRealizabilityConjecture_one :
    SharpCyclicOrderRealizabilityConjecture 1 := by
  intro hN G _ Z hZ _
  obtain ⟨w, hw⟩ := nonempty_interior_paramRegion 1 hN G
  refine ⟨w, interior_subset hw, hasDistinctJumpPhases_iff.mpr fun a b _ ↦ Subsingleton.elim a b,
    ?_⟩
  rw [(isTotalCyclicOrder_jumpCyclicOrder w hN).eq_true_of_subsingleton,
    hZ.eq_true_of_subsingleton]

end PartialCyclicOrders

end Papers.arxiv_2504_00301

end
