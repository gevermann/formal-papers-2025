module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15148.Defs

import Mathlib.Tactic.Ring

/-!
# Almost Uniformly Resolvable $1$-Factorizations of Weighted Cycles

Explicit construction of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 2n, 0)$ for every odd
integer $n$ and every integer $m \ge 3$, decomposing the nonzero-difference subgraph of the
weighted $m$-cycle over $\mathbb{Z}_{n + 1}$ into $2n$ edge-disjoint $1$-factors under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15148.zmodCycleGraph`, `Papers.arxiv_2504_15148.zmodCycleGraphIso`:
  the $m$-cycle graph on `ZMod m` and its graph isomorphism with `SimpleGraph.cycleGraph m` for
  $m \ge 2$.
- `Papers.arxiv_2504_15148.diffSubgraph`,
  `Papers.arxiv_2504_15148.pairwise_disjoint_diffSubgraph`,
  `Papers.arxiv_2504_15148.iSup_nonzero_diffSubgraph_eq_nonzeroDiffGraph`: difference-$d$
  spanning subgraphs of $C_{m(t)}$ and their edge-disjoint decomposition of
  `nonzeroDiffGraph (zmodCycleGraph m) t` for $m \ge 3$.
- `Papers.arxiv_2504_15148.isKFactorable_diffSubgraph_of_odd`,
  `Papers.arxiv_2504_15148.isKFactorable_diffSubgraph_of_even_m`,
  `Papers.arxiv_2504_15148.isKFactorable_diffSubgraph_two_of_dvd_four`,
  `Papers.arxiv_2504_15148.isKFactorable_diffTriple_of_odd_m`: explicit $1$-factorization blocks
  for odd differences, even-$m$ even differences, difference $2$ when $4 \mid n + 1$, and paired
  difference triples $\{d - 1, d, d + 1\}$ when $m \ge 3$ is odd.
- `Papers.arxiv_2504_15148.weightedCycle_aurd_oneFactors`,
  `Papers.arxiv_2504_15148.weightedCycle_aurd_oneFactors_of_iso`: existence of
  $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 2n, 0)$ for odd $n$ and $m \ge 3$.

## Source correspondence

- Section 3.1, Lemma 3.3 (`\label{oneF}`, lines 238--368) of
  `main.tex` (`arXiv:2504.15148v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Cycle Graphs over `ZMod m` and Difference Subgraphs -/

/-- The cycle graph on `ZMod m`, joining distinct `x` and `y` when `y = x + 1` or `x = y + 1`. -/
def zmodCycleGraph (m : ℕ) : SimpleGraph (ZMod m) where
  Adj x y := x ≠ y ∧ (y = x + 1 ∨ x = y + 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem zmodCycleGraph_def (m : ℕ) :
    (zmodCycleGraph m).Adj = fun x y ↦ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := by rfl

@[simp, grind =]
theorem zmodCycleGraph_adj {m : ℕ} {x y : ZMod m} :
    (zmodCycleGraph m).Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := by rfl

private theorem zmod_val_one_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m).val = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem zmod_val_two_of_three_le {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m).val = 2 := by
  have : NeZero m := ⟨by omega⟩
  rw [← Nat.cast_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem zmod_one_ne_zero {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [zmod_val_one_of_two_le hm, ZMod.val_zero] at hv; omega

private theorem zmod_two_ne_zero {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [zmod_val_two_of_three_le hm, ZMod.val_zero] at hv; omega

private theorem zmod_add_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x := fun h ↦
  zmod_one_ne_zero hm (add_left_cancel (h.trans (add_zero x).symm))

private theorem zmod_add_one_ne_sub_one {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    x + 1 ≠ x - 1 := fun h ↦
  zmod_two_ne_zero hm <| (by ring : (2 : ZMod m) = (x + 1) - (x - 1)).trans (sub_eq_zero.mpr h)

private theorem zmod_not_both_steps {m : ℕ} (hm : 3 ≤ m) {x y : ZMod m}
    (h1 : y = x + 1) (h2 : x = y + 1) : False :=
  zmod_add_one_ne_sub_one hm x <| h1.symm.trans (by rw [h2]; ring)

private theorem zmodCycleGraph_adj_of_two_le {m : ℕ} (hm : 2 ≤ m) {x y : ZMod m} :
    (zmodCycleGraph m).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  rw [zmodCycleGraph_adj, and_iff_right_iff_imp]
  rintro (rfl | rfl)
  · exact (zmod_add_one_ne_self hm x).symm
  · exact zmod_add_one_ne_self hm y

/-- Graph isomorphism between `zmodCycleGraph m` and `SimpleGraph.cycleGraph m` for `2 ≤ m`. -/
def zmodCycleGraphIso {m : ℕ} (hm : 2 ≤ m) : zmodCycleGraph m ≃g cycleGraph m := by
  have : NeZero m := ⟨by omega⟩
  let e : ZMod m ≃+* Fin m := (ZMod.finEquiv m).symm
  refine { toEquiv := e.toEquiv, map_rel_iff' := ?_ }
  intro x y
  change (cycleGraph m).Adj (e x) (e y) ↔ (zmodCycleGraph m).Adj x y
  rw [cycleGraph_adj', zmodCycleGraph_adj_of_two_le hm]
  have hone : ∀ w : Fin m, w.val = 1 ↔ w = 1 := fun w ↦ by
    rw [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hsub1 : e x - e y = 1 ↔ x = y + 1 := by
    rw [← map_sub, ← map_one e, e.injective.eq_iff, sub_eq_iff_eq_add']
  have hsub2 : e y - e x = 1 ↔ y = x + 1 := by
    rw [← map_sub, ← map_one e, e.injective.eq_iff, sub_eq_iff_eq_add']
  rw [hone, hone, hsub1, hsub2, or_comm]

/-- The difference-`d` spanning subgraph of the weighted cycle on `ZMod m × ZMod t`, joining
distinct `(x, i)` and `(y, j)` when `(y = x + 1 ∧ j = i + d)` or `(x = y + 1 ∧ i = j + d)`. -/
def diffSubgraph (m t : ℕ) (d : ZMod t) : SimpleGraph (ZMod m × ZMod t) where
  Adj p q := p ≠ q ∧ ((q.1 = p.1 + 1 ∧ q.2 = p.2 + d) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + d))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem diffSubgraph_def (m t : ℕ) (d : ZMod t) :
    (diffSubgraph m t d).Adj = fun p q ↦
      p ≠ q ∧ ((q.1 = p.1 + 1 ∧ q.2 = p.2 + d) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + d)) := by rfl

@[simp, grind =]
theorem diffSubgraph_adj {m t : ℕ} {d : ZMod t} {p q : ZMod m × ZMod t} :
    (diffSubgraph m t d).Adj p q ↔
      p ≠ q ∧ ((q.1 = p.1 + 1 ∧ q.2 = p.2 + d) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + d)) := by rfl

private def stepDiffGraph (m t : ℕ) (δ : ZMod m → ZMod t) : SimpleGraph (ZMod m × ZMod t) where
  Adj p q := p ≠ q ∧
    ((q.1 = p.1 + 1 ∧ q.2 = p.2 + δ p.1) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + δ q.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem stepDiffGraph_const (m t : ℕ) (d : ZMod t) :
    stepDiffGraph m t (fun _ ↦ d) = diffSubgraph m t d := rfl

private theorem stepDiffGraph_adj_of_two_le {m t : ℕ} (hm : 2 ≤ m) {δ : ZMod m → ZMod t}
    {p q : ZMod m × ZMod t} :
    (stepDiffGraph m t δ).Adj p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + δ p.1) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + δ q.1) := by
  change (p ≠ q ∧ _) ↔ _
  rw [and_iff_right_iff_imp]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩) hpq
  · exact zmod_add_one_ne_self hm p.1 (h1.symm.trans (congrArg Prod.fst hpq.symm))
  · exact zmod_add_one_ne_self hm q.1 (h1.symm.trans (congrArg Prod.fst hpq))

private theorem diffSubgraph_adj_of_two_le {m t : ℕ} (hm : 2 ≤ m) {d : ZMod t}
    {p q : ZMod m × ZMod t} :
    (diffSubgraph m t d).Adj p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + d) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + d) :=
  @stepDiffGraph_adj_of_two_le m t hm (fun _ ↦ d) p q

private theorem disjoint_stepDiffGraph {m t : ℕ} (hm : 3 ≤ m) {δ₁ δ₂ : ZMod m → ZMod t}
    (hne : ∀ x, δ₁ x ≠ δ₂ x) : Disjoint (stepDiffGraph m t δ₁) (stepDiffGraph m t δ₂) := by
  rw [SimpleGraph.disjoint_left]
  intro p q h₁ h₂
  rw [stepDiffGraph_adj_of_two_le (by omega)] at h₁ h₂
  rcases h₁ with ⟨hq1, hq2⟩ | ⟨hp1, hp2⟩ <;> rcases h₂ with ⟨hq1', hq2'⟩ | ⟨hp1', hp2'⟩
  · exact hne p.1 (add_left_cancel (hq2.symm.trans hq2'))
  · exact zmod_not_both_steps hm hq1 hp1'
  · exact zmod_not_both_steps hm hq1' hp1
  · exact hne q.1 (add_left_cancel (hp2.symm.trans hp2'))

/-- For `3 ≤ m`, the difference subgraphs `diffSubgraph m t d` are pairwise edge-disjoint across
all `d : ZMod t`. -/
theorem pairwise_disjoint_diffSubgraph {m t : ℕ} (hm : 3 ≤ m) :
    Pairwise (fun d₁ d₂ : ZMod t ↦ Disjoint (diffSubgraph m t d₁) (diffSubgraph m t d₂)) :=
  fun _ _ hne ↦ disjoint_stepDiffGraph hm fun _ ↦ hne

/-- For `2 ≤ m`, the supremum of `diffSubgraph m t d` over all nonzero `d : ZMod t` equals
`nonzeroDiffGraph (zmodCycleGraph m) t`. -/
theorem iSup_nonzero_diffSubgraph_eq_nonzeroDiffGraph {m t : ℕ} (hm : 2 ≤ m) :
    (⨆ d : {d : ZMod t // d ≠ 0}, diffSubgraph m t d.1) =
      nonzeroDiffGraph (zmodCycleGraph m) t := by
  ext p q
  rw [SimpleGraph.iSup_adj, nonzeroDiffGraph_adj, zmodCycleGraph_adj_of_two_le hm]
  constructor
  · rintro ⟨⟨d, hd⟩, hpq⟩
    rw [diffSubgraph_adj_of_two_le hm] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, fun heq ↦ hd (add_left_cancel ((h2.symm.trans heq.symm).trans
        (add_zero p.2).symm))⟩
    · exact ⟨Or.inr h1, fun heq ↦ hd (add_left_cancel ((h2.symm.trans heq).trans
        (add_zero q.2).symm))⟩
  · rintro ⟨h1 | h1, hne⟩
    · exact ⟨⟨q.2 - p.2, sub_ne_zero.mpr hne.symm⟩,
        (diffSubgraph_adj_of_two_le hm).mpr (Or.inl ⟨h1, by ring⟩)⟩
    · exact ⟨⟨p.2 - q.2, sub_ne_zero.mpr hne⟩,
        (diffSubgraph_adj_of_two_le hm).mpr (Or.inr ⟨h1, by ring⟩)⟩

/-! ### General Flip-Involution $1$-Factorization Engine -/

private def stepDiffPartner {m t : ℕ} (δ : ZMod m → ZMod t) (P : ZMod m × ZMod t → Bool)
    (b : Bool) (p : ZMod m × ZMod t) : ZMod m × ZMod t :=
  if P p == b then (p.1 + 1, p.2 + δ p.1) else (p.1 - 1, p.2 - δ (p.1 - 1))

private theorem isOneFactor_stepDiffPartner {m t : ℕ} (hm : 2 ≤ m) {δ : ZMod m → ZMod t}
    {P : ZMod m × ZMod t → Bool} (hflip : ∀ p, P (p.1 + 1, p.2 + δ p.1) = !P p) (b : Bool) :
    (stepDiffGraph m t δ).IsOneFactor (stepDiffPartner δ P b) := by
  have hflip_sub : ∀ p : ZMod m × ZMod t, P (p.1 - 1, p.2 - δ (p.1 - 1)) = !P p := fun p ↦ by
    have h := hflip (p.1 - 1, p.2 - δ (p.1 - 1))
    have heq : (p.1 - 1 + 1, p.2 - δ (p.1 - 1) + δ (p.1 - 1)) = p := by ext <;> ring
    rw [heq] at h
    simpa using (congrArg Bool.not h).symm
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [stepDiffPartner]
    cases hpb : P p == b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : (P (p.1 - 1, p.2 - δ (p.1 - 1)) == b) = true := by
        rw [hflip_sub]
        cases hp : P p <;> cases b <;> simp_all
      rw [heq]; simp only [↓reduceIte]
      ext <;> simp
    · simp only [↓reduceIte]
      have hne : (P (p.1 + 1, p.2 + δ p.1) == b) = false := by
        rw [hflip]
        cases hp : P p <;> cases b <;> simp_all
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub1 : p.1 + 1 - 1 = p.1 := by ring
      ext
      · exact hsub1
      · rw [hsub1]; ring
  · rw [stepDiffGraph_adj_of_two_le hm]
    dsimp only [stepDiffPartner]
    cases hpb : P p == b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨by ring, by ring⟩
    · exact Or.inl ⟨rfl, rfl⟩

private theorem isKFactorable_stepDiffGraph_of_flip {m t : ℕ} (hm : 3 ≤ m) {δ : ZMod m → ZMod t}
    {P : ZMod m × ZMod t → Bool} (hflip : ∀ p, P (p.1 + 1, p.2 + δ p.1) = !P p) :
    (stepDiffGraph m t δ).IsKFactorable 1 2 := by
  let hμ : (b : Bool) → (stepDiffGraph m t δ).IsOneFactor (stepDiffPartner δ P b) :=
    fun b ↦ isOneFactor_stepDiffPartner (by omega) hflip b
  refine ⟨fun i ↦ (hμ (i == 0)).toSimpleGraph, fun i ↦ (hμ (i == 0)).isKFactor_toSimpleGraph,
    fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [SimpleGraph.disjoint_left]
    intro p q hi hj
    rw [IsOneFactor.toSimpleGraph_adj] at hi hj
    have hbi : (i == (0 : Fin 2)) ≠ (j == (0 : Fin 2)) := by
      fin_cases i <;> fin_cases j <;> simp_all
    have heq1 := congrArg Prod.fst (hi.trans hj.symm)
    dsimp only [stepDiffPartner] at heq1
    rcases Bool.eq_false_or_eq_true (i == (0 : Fin 2)) with hi0 | hi0 <;>
      rcases Bool.eq_false_or_eq_true (j == (0 : Fin 2)) with hj0 | hj0 <;>
      rcases Bool.eq_false_or_eq_true (P p) with hp | hp
    all_goals simp only [hi0, hj0, hp, Bool.true_beq, Bool.false_beq, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hbi heq1
    all_goals first
      | exact hbi rfl
      | exact zmod_add_one_ne_sub_one hm p.1 heq1
      | exact zmod_add_one_ne_sub_one hm p.1 heq1.symm
  · refine le_antisymm (iSup_le fun i ↦ (hμ (i == 0)).isKFactor_toSimpleGraph.le) fun p q hpq ↦ ?_
    suffices hfwd : ∀ u : ZMod m × ZMod t, ∃ c : Fin 2,
        ((hμ (c == 0)).toSimpleGraph).Adj u (u.1 + 1, u.2 + δ u.1) by
      rw [SimpleGraph.iSup_adj]
      rw [stepDiffGraph_adj_of_two_le (by omega)] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨c, hc⟩ := hfwd p
        exact ⟨c, (Prod.ext h1.symm h2.symm : (p.1 + 1, p.2 + δ p.1) = q) ▸ hc⟩
      · obtain ⟨c, hc⟩ := hfwd q
        exact ⟨c, ((Prod.ext h1.symm h2.symm : (q.1 + 1, q.2 + δ q.1) = p) ▸ hc).symm⟩
    intro u
    refine ⟨if P u then 0 else 1, ?_⟩
    rw [IsOneFactor.toSimpleGraph_adj]
    dsimp only [stepDiffPartner]
    cases P u <;> simp

/-! ### Individual Difference Blocks ($B_1, B_2, B_6, B_7, B_{11}$) -/

private theorem zmod_val_add_mod_two {t : ℕ} (ht : Even t) [NeZero t] (a b : ZMod t) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  obtain ⟨k, hk⟩ := ht
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨k, by omega⟩]

/-- For `3 ≤ m`, odd `n`, and any `d : ZMod (n + 1)` with `Odd d.val`, the difference subgraph
`diffSubgraph m (n + 1) d` decomposes into two edge-disjoint $1$-factors. -/
theorem isKFactorable_diffSubgraph_of_odd {m n : ℕ} (hm : 3 ≤ m) (hn : Odd n)
    {d : ZMod (n + 1)} (hd : Odd d.val) :
    (diffSubgraph m (n + 1) d).IsKFactorable 1 2 := by
  have : NeZero (n + 1) := inferInstance
  rw [← stepDiffGraph_const]
  refine isKFactorable_stepDiffGraph_of_flip hm (P := fun p ↦ p.2.val % 2 == 0) fun p ↦ ?_
  have hmod := zmod_val_add_mod_two hn.add_one p.2 d
  have hd1 : d.val % 2 = 1 := Nat.odd_iff.mp hd
  have hflip_nat : (p.2.val + d.val) % 2 = 1 - p.2.val % 2 := by omega
  rw [hmod, hflip_nat]
  rcases Nat.mod_two_eq_zero_or_one p.2.val with hp | hp <;> simp [hp]

/-- For even `m ≥ 3`, odd `n`, and any `d : ZMod (n + 1)` with `Even d.val`, the difference
subgraph `diffSubgraph m (n + 1) d` decomposes into two edge-disjoint $1$-factors. -/
theorem isKFactorable_diffSubgraph_of_even_m {m n : ℕ} (hm : 3 ≤ m) (hm_even : Even m)
    (hn : Odd n) {d : ZMod (n + 1)} (hd : Even d.val) :
    (diffSubgraph m (n + 1) d).IsKFactorable 1 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (n + 1) := inferInstance
  rw [← stepDiffGraph_const]
  refine isKFactorable_stepDiffGraph_of_flip hm
    (P := fun p ↦ (p.1.val % 2 == 0) == (p.2.val % 2 == 0)) fun p ↦ ?_
  have hx : (p.1 + 1).val % 2 = 1 - p.1.val % 2 := by
    rw [zmod_val_add_mod_two hm_even p.1 1, zmod_val_one_of_two_le (by omega)]
    omega
  have hi : (p.2 + d).val % 2 = p.2.val % 2 := by
    rw [zmod_val_add_mod_two hn.add_one p.2 d]
    have hd0 : d.val % 2 = 0 := Nat.even_iff.mp hd
    omega
  rw [hx, hi]
  rcases Nat.mod_two_eq_zero_or_one p.1.val with hp1 | hp1 <;>
    rcases Nat.mod_two_eq_zero_or_one p.2.val with hp2 | hp2 <;> simp [hp1, hp2]

/-- For `3 ≤ m` and `4 ∣ n + 1`, the difference-$2$ subgraph `diffSubgraph m (n + 1) 2`
decomposes into two edge-disjoint $1$-factors. -/
theorem isKFactorable_diffSubgraph_two_of_dvd_four {m n : ℕ} (hm : 3 ≤ m) (h4 : 4 ∣ n + 1) :
    (diffSubgraph m (n + 1) 2).IsKFactorable 1 2 := by
  have : NeZero (n + 1) := inferInstance
  have ht4 : 4 ≤ n + 1 := Nat.le_of_dvd (by omega) h4
  rw [← stepDiffGraph_const]
  refine isKFactorable_stepDiffGraph_of_flip hm
    (P := fun p ↦ decide (p.2.val % 4 < 2)) fun p ↦ ?_
  have hmod : (p.2 + 2).val % 4 = (p.2.val + 2) % 4 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h4, zmod_val_two_of_three_le (by omega)]
  rw [hmod]
  by_cases hlt : p.2.val % 4 < 2
  · have hge : ¬ ((p.2.val + 2) % 4 < 2) := by omega
    simp [hlt, hge]
  · have hlt' : (p.2.val + 2) % 4 < 2 := by omega
    simp [hlt, hlt']

/-! ### Difference-Triple Decomposition for Odd $m \ge 3$ ($B_3$--$B_5$, $B_8$--$B_{10}$) -/

private theorem isKFactorable_b3StepGraph {m t : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    (ht : Even t) [NeZero t] {d₁ d₂ : ZMod t} (hd₁ : d₁.val % 2 = 1) (hd₂ : d₂.val % 2 = 0) :
    (stepDiffGraph m t (fun x ↦ if x = 0 then d₁ else d₂)).IsKFactorable 1 2 := by
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : ZMod m).val = 1 := zmod_val_one_of_two_le (by omega)
  let isEP : ZMod m → Bool := fun u ↦ (u != 0) && (u.val % 2 == 0)
  refine isKFactorable_stepDiffGraph_of_flip hm
    (P := fun p ↦ xor (isEP p.1) (p.2.val % 2 == 0)) fun ⟨u, k⟩ ↦ ?_
  dsimp only [isEP]
  by_cases hu0 : u = 0
  · subst hu0
    have h1ep : (((0 : ZMod m) + 1 != 0) && (((0 : ZMod m) + 1).val % 2 == 0)) = false := by
      rw [zero_add]; simp [h1val]
    have h0ep : (((0 : ZMod m) != 0) && ((0 : ZMod m).val % 2 == 0)) = false := by simp
    have hk1 : (k + (if (0 : ZMod m) = 0 then d₁ else d₂)).val % 2 = 1 - k.val % 2 := by
      simp only [↓reduceIte]; rw [zmod_val_add_mod_two ht k d₁]; omega
    rw [h1ep, h0ep, hk1]
    rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk <;> simp [hk]
  · have hk2 : (k + (if u = 0 then d₁ else d₂)).val % 2 = k.val % 2 := by
      simp only [hu0, ↓reduceIte]; rw [zmod_val_add_mod_two ht k d₂]; omega
    have hlt : u.val < m := ZMod.val_lt u
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
    rcases Nat.mod_two_eq_zero_or_one u.val with huev | huodd
    · have huep : ((u != 0) && (u.val % 2 == 0)) = true := by simp [hu0, huev]
      have hnep : ((u + 1 != 0) && ((u + 1).val % 2 == 0)) = false := by
        by_cases htop : u.val + 1 = m
        · have hcast : u + 1 = ((u.val + 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [htop, ZMod.natCast_self] at hcast
          simp [hcast]
        · have hv : (u + 1).val = u.val + 1 := by
            rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          have hodd1 : (u + 1).val % 2 = 1 := by omega
          simp [hodd1]
      rw [huep, hnep, hk2]; simp
    · have huep : ((u != 0) && (u.val % 2 == 0)) = false := by simp [huodd]
      have hv : (u + 1).val = u.val + 1 := by
        rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hne0 : u + 1 ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hv; omega
      have hev1 : (u + 1).val % 2 = 0 := by omega
      have hpep : ((u + 1 != 0) && ((u + 1).val % 2 == 0)) = true := by simp [hne0, hev1]
      rw [huep, hpep, hk2]; simp

private def b3ToB4StepIso {m t : ℕ} (hm : 2 ≤ m) (d₁ d₂ : ZMod t) :
    stepDiffGraph m t (fun x ↦ if x = 0 then d₁ else d₂) ≃g
      stepDiffGraph m t (fun x ↦ if x = 1 then d₁ else d₂) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by
    intro p q
    change (stepDiffGraph m t (fun x ↦ if x = 1 then d₁ else d₂)).Adj
      (p.1 + 1, p.2) (q.1 + 1, q.2) ↔
      (stepDiffGraph m t (fun x ↦ if x = 0 then d₁ else d₂)).Adj p q
    rw [stepDiffGraph_adj_of_two_le hm, stepDiffGraph_adj_of_two_le hm]
    dsimp only
    have h1 : p.1 + 1 = 1 ↔ p.1 = 0 :=
      ⟨fun h ↦ add_right_cancel (h.trans (zero_add 1).symm), fun h ↦ by rw [h, zero_add]⟩
    have h2 : q.1 + 1 = 1 ↔ q.1 = 0 :=
      ⟨fun h ↦ add_right_cancel (h.trans (zero_add 1).symm), fun h ↦ by rw [h, zero_add]⟩
    have ha1 : q.1 + 1 = p.1 + 1 + 1 ↔ q.1 = p.1 + 1 :=
      ⟨fun h ↦ add_right_cancel h, fun h ↦ by rw [h]⟩
    have ha2 : p.1 + 1 = q.1 + 1 + 1 ↔ p.1 = q.1 + 1 :=
      ⟨fun h ↦ add_right_cancel h, fun h ↦ by rw [h]⟩
    simp only [h1, h2, ha1, ha2]

private theorem isKFactorable_b4StepGraph {m t : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    (ht : Even t) [NeZero t] {d₁ d₂ : ZMod t} (hd₁ : d₁.val % 2 = 1) (hd₂ : d₂.val % 2 = 0) :
    (stepDiffGraph m t (fun x ↦ if x = 1 then d₁ else d₂)).IsKFactorable 1 2 :=
  (isKFactorable_b3StepGraph hm hm_odd ht hd₁ hd₂).congr (b3ToB4StepIso (by omega) d₁ d₂)

private theorem isKFactorable_b5StepGraph {m t : ℕ} (hm : 3 ≤ m) (ht : Even t) [NeZero t]
    {dm d dp : ZMod t} (hdm : dm.val % 2 = 0) (hd : d.val % 2 = 1) (hdp : dp.val % 2 = 0) :
    (stepDiffGraph m t
      (fun x ↦ if x = 0 then dm else if x = 1 then dp else d)).IsKFactorable 1 2 := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  refine isKFactorable_stepDiffGraph_of_flip hm
    (P := fun p ↦ xor (p.1 == 1) (p.2.val % 2 == 0)) fun ⟨u, k⟩ ↦ ?_
  dsimp only
  by_cases hu0 : u = 0
  · subst hu0
    have h01 : ((0 : ZMod m) == 1) = false := beq_false_of_ne h10.symm
    have h11 : (((0 : ZMod m) + 1) == 1) = true := by simp
    have hkm : (k + (if (0 : ZMod m) = 0 then dm else if (0 : ZMod m) = 1 then dp else d)).val % 2
        = k.val % 2 := by
      simp only [↓reduceIte]; rw [zmod_val_add_mod_two ht k dm]; omega
    rw [h01, h11, hkm]; simp
  · by_cases hu1 : u = 1
    · subst hu1
      have h21 : ((1 : ZMod m) + 1 == 1) = false :=
        beq_false_of_ne (zmod_add_one_ne_self (by omega) 1)
      have hkp : (k + (if (1 : ZMod m) = 0 then dm else if (1 : ZMod m) = 1 then dp else d)).val % 2
          = k.val % 2 := by
        simp only [h10, ↓reduceIte]; rw [zmod_val_add_mod_two ht k dp]; omega
      rw [h21, beq_self_eq_true, hkp]; simp
    · have hu1b : (u == 1) = false := beq_false_of_ne hu1
      have hup1b : (u + 1 == 1) = false :=
        beq_false_of_ne fun h ↦ hu0 (add_right_cancel (h.trans (zero_add 1).symm))
      have hkd :
          (k + (if u = 0 then dm else if u = 1 then dp else d)).val % 2 = 1 - k.val % 2 := by
        simp only [hu0, hu1, ↓reduceIte]; rw [zmod_val_add_mod_two ht k d]; omega
      rw [hu1b, hup1b, hkd]
      rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk <;> simp [hk]

private theorem sup3_step_iff (A B X₁ Y₁ X₂ Y₂ X₃ Y₃ : Prop) :
    ((A ∧ X₁ ∨ B ∧ Y₁) ∨ A ∧ X₂ ∨ B ∧ Y₂) ∨ A ∧ X₃ ∨ B ∧ Y₃ ↔
      (A ∧ ((X₁ ∨ X₂) ∨ X₃)) ∨ (B ∧ ((Y₁ ∨ Y₂) ∨ Y₃)) := by tauto

/-- For odd `m ≥ 3`, odd `n`, and any `d : ZMod (n + 1)` with `1 < d.val`, `d.val < n`, and
`Odd d.val`, the union of the three difference subgraphs for `d - 1`, `d`, and `d + 1` decomposes
into six edge-disjoint $1$-factors. -/
theorem isKFactorable_diffTriple_of_odd_m {m n : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (hn : Odd n)
    {d : ZMod (n + 1)} (hd1 : 1 < d.val) (hdn : d.val < n) (hd_odd : Odd d.val) :
    (diffSubgraph m (n + 1) (d - 1) ⊔ diffSubgraph m (n + 1) d ⊔
      diffSubgraph m (n + 1) (d + 1)).IsKFactorable 1 6 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (n + 1) := inferInstance
  have hm2 : 2 ≤ m := by omega
  have ht_even : Even (n + 1) := hn.add_one
  have hd_mod : d.val % 2 = 1 := Nat.odd_iff.mp hd_odd
  have hdm_val : (d - 1).val = d.val - 1 := by
    have heq : d - 1 = ((d.val - 1 : ℕ) : ZMod (n + 1)) := (eq_sub_of_add_eq <| by
      calc
        ((d.val - 1 : ℕ) : ZMod (n + 1)) + 1 = ((d.val - 1 + 1 : ℕ) : ZMod (n + 1)) := by
          push_cast; ring
        _ = (d.val : ZMod (n + 1)) := by congr 1; omega
        _ = d := ZMod.natCast_zmod_val d).symm
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdp_val : (d + 1).val = d.val + 1 := by
    have heq : d + 1 = ((d.val + 1 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdm_mod : (d - 1).val % 2 = 0 := by omega
  have hdp_mod : (d + 1).val % 2 = 0 := by omega
  have hne_dm_d : d - 1 ≠ d := fun h ↦ by have := congrArg ZMod.val h; omega
  have hne_dp_d : d + 1 ≠ d := fun h ↦ by have := congrArg ZMod.val h; omega
  have hne_dm_dp : d - 1 ≠ d + 1 := fun h ↦ by have := congrArg ZMod.val h; omega
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero hm2
  let δ₃ : ZMod m → ZMod (n + 1) := fun x ↦ if x = 0 then d else d - 1
  let δ₄ : ZMod m → ZMod (n + 1) := fun x ↦ if x = 1 then d else d + 1
  let δ₅ : ZMod m → ZMod (n + 1) := fun x ↦ if x = 0 then d - 1 else if x = 1 then d + 1 else d
  have hd34 : Disjoint (stepDiffGraph m (n + 1) δ₃) (stepDiffGraph m (n + 1) δ₄) :=
    disjoint_stepDiffGraph hm fun x ↦ by
      dsimp only [δ₃, δ₄]
      by_cases hx0 : x = 0
      · subst hx0; simp [h10.symm, hne_dp_d.symm]
      · by_cases hx1 : x = 1
        · subst hx1; simp [h10, hne_dm_d]
        · simp [hx0, hx1, hne_dm_dp]
  have hd35 : Disjoint (stepDiffGraph m (n + 1) δ₃) (stepDiffGraph m (n + 1) δ₅) :=
    disjoint_stepDiffGraph hm fun x ↦ by
      dsimp only [δ₃, δ₅]
      by_cases hx0 : x = 0
      · subst hx0; simp [hne_dm_d.symm]
      · by_cases hx1 : x = 1
        · subst hx1; simp [h10, hne_dm_dp]
        · simp [hx0, hx1, hne_dm_d]
  have hd45 : Disjoint (stepDiffGraph m (n + 1) δ₄) (stepDiffGraph m (n + 1) δ₅) :=
    disjoint_stepDiffGraph hm fun x ↦ by
      dsimp only [δ₄, δ₅]
      by_cases hx0 : x = 0
      · subst hx0; simp [h10.symm, hne_dm_dp.symm]
      · by_cases hx1 : x = 1
        · subst hx1; simp [h10, hne_dp_d.symm]
        · simp [hx0, hx1, hne_dp_d]
  have hsup : stepDiffGraph m (n + 1) δ₃ ⊔ stepDiffGraph m (n + 1) δ₄ ⊔
      stepDiffGraph m (n + 1) δ₅ =
        diffSubgraph m (n + 1) (d - 1) ⊔ diffSubgraph m (n + 1) d ⊔
          diffSubgraph m (n + 1) (d + 1) := by
    have hset : ∀ (x : ZMod m) (u v : ZMod (n + 1)),
        ((v = u + δ₃ x ∨ v = u + δ₄ x) ∨ v = u + δ₅ x) ↔
          (v = u + (d - 1) ∨ v = u + d) ∨ v = u + (d + 1) := fun x u v ↦ by
      have heq : ∀ c : ZMod (n + 1), v = u + c ↔ v - u = c :=
        fun _ ↦ ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [← h]; ring⟩
      simp only [heq, δ₃, δ₄, δ₅]
      by_cases hx0 : x = 0
      · subst hx0; simp only [↓reduceIte, h10.symm]; tauto
      · by_cases hx1 : x = 1
        · subst hx1; simp only [h10, ↓reduceIte]
        · simp only [hx0, hx1, ↓reduceIte]; tauto
    ext p q
    simp only [sup_adj, stepDiffGraph_adj_of_two_le hm2, diffSubgraph_adj_of_two_le hm2]
    rw [sup3_step_iff, sup3_step_iff, hset p.1 p.2 q.2, hset q.1 q.2 p.2]
  have hurd3 : HasURD (stepDiffGraph m (n + 1) δ₃) k2Graph (starK1n n) 2 0 :=
    hasURD_k2Graph_zero_right_iff.mpr (isKFactorable_b3StepGraph hm hm_odd ht_even hd_mod hdm_mod)
  have hurd4 : HasURD (stepDiffGraph m (n + 1) δ₄) k2Graph (starK1n n) 2 0 :=
    hasURD_k2Graph_zero_right_iff.mpr (isKFactorable_b4StepGraph hm hm_odd ht_even hd_mod hdp_mod)
  have hurd5 : HasURD (stepDiffGraph m (n + 1) δ₅) k2Graph (starK1n n) 2 0 :=
    hasURD_k2Graph_zero_right_iff.mpr (isKFactorable_b5StepGraph hm ht_even hdm_mod hd_mod hdp_mod)
  have hurd := (hurd3.sup_of_disjoint hd34 hurd4).sup_of_disjoint
    (disjoint_sup_left.mpr ⟨hd35, hd45⟩) hurd5
  rw [hsup] at hurd
  exact hasURD_k2Graph_zero_right_iff.mp hurd

/-! ### Difference-Support Bookkeeping and Full AURD Assembly -/

private def hasDiffValIn {m t : ℕ} (S : ℕ → Prop) (G : SimpleGraph (ZMod m × ZMod t)) : Prop :=
  ∀ ⦃p q⦄, G.Adj p q → ∃ d : ZMod t, S d.val ∧ (diffSubgraph m t d).Adj p q

private theorem hasDiffValIn_single {m t : ℕ} {x : ℕ} (hx : x < t) :
    hasDiffValIn (m := m) (t := t) (fun v ↦ v = x) (diffSubgraph m t x) := by
  intro p q hpq
  refine ⟨x, ?_, hpq⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

private theorem hasDiffValIn_sup {m t : ℕ} {S₁ S₂ : ℕ → Prop}
    {G₁ G₂ : SimpleGraph (ZMod m × ZMod t)}
    (h₁ : hasDiffValIn S₁ G₁) (h₂ : hasDiffValIn S₂ G₂) :
    hasDiffValIn (fun v ↦ S₁ v ∨ S₂ v) (G₁ ⊔ G₂) := by
  rintro p q (hpq | hpq)
  · obtain ⟨d, hd, hpq'⟩ := h₁ hpq; exact ⟨d, Or.inl hd, hpq'⟩
  · obtain ⟨d, hd, hpq'⟩ := h₂ hpq; exact ⟨d, Or.inr hd, hpq'⟩

private theorem hasDiffValIn_iSup {m t : ℕ} {ι : Type*} {S : ι → ℕ → Prop}
    {G : ι → SimpleGraph (ZMod m × ZMod t)} (h : ∀ i, hasDiffValIn (S i) (G i)) :
    hasDiffValIn (fun v ↦ ∃ i, S i v) (⨆ i, G i) := by
  intro p q hpq
  rw [SimpleGraph.iSup_adj] at hpq
  obtain ⟨i, hi⟩ := hpq
  obtain ⟨d, hd, hpq'⟩ := h i hi
  exact ⟨d, ⟨i, hd⟩, hpq'⟩

private theorem disjoint_of_hasDiffValIn {m t : ℕ} (hm : 3 ≤ m) {S₁ S₂ : ℕ → Prop}
    {G₁ G₂ : SimpleGraph (ZMod m × ZMod t)} (h₁ : hasDiffValIn S₁ G₁) (h₂ : hasDiffValIn S₂ G₂)
    (hdisj : ∀ v, S₁ v → S₂ v → False) : Disjoint G₁ G₂ := by
  rw [SimpleGraph.disjoint_left]
  intro p q e₁ e₂
  obtain ⟨d₁, hs₁, hd₁⟩ := h₁ e₁
  obtain ⟨d₂, hs₂, hd₂⟩ := h₂ e₂
  by_cases heq : d₁ = d₂
  · subst heq; exact hdisj d₁.val hs₁ hs₂
  · exact SimpleGraph.disjoint_left.mp (pairwise_disjoint_diffSubgraph hm heq) p q hd₁ hd₂

private theorem le_nonzeroDiffGraph_of_hasDiffValIn {m t : ℕ} (hm : 2 ≤ m)
    {S : ℕ → Prop} {G : SimpleGraph (ZMod m × ZMod t)} (hG : hasDiffValIn S G)
    (hpos : ∀ v, S v → 0 < v) : G ≤ nonzeroDiffGraph (zmodCycleGraph m) t := by
  rw [← iSup_nonzero_diffSubgraph_eq_nonzeroDiffGraph hm]
  intro p q hpq
  obtain ⟨d, hs, hd⟩ := hG hpq
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have := hpos d.val hs
    rw [h0, ZMod.val_zero] at this
    omega
  exact SimpleGraph.iSup_adj.mpr ⟨⟨d, hd0⟩, hd⟩

/-- For even `m ≥ 3` and odd `n`, `zmodCycleGraph m` admits a
$(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 2n, 0)$. -/
theorem zmodCycle_aurd_oneFactors_even_m {m n : ℕ} (hm : 3 ≤ m) (hm_even : Even m)
    (hn : Odd n) : HasAURD (zmodCycleGraph m) (n + 1) k2Graph (starK1n n) (2 * n) 0 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (n + 1) := inferInstance
  let dOf : Fin n → ZMod (n + 1) := fun i ↦ ((i.val + 1 : ℕ) : ZMod (n + 1))
  have hdOf : ∀ i : Fin n,
      hasDiffValIn (m := m) (t := n + 1) (fun v ↦ v = i.val + 1)
        (diffSubgraph m (n + 1) (dOf i)) :=
    fun i ↦ hasDiffValIn_single (by omega)
  have hdisj : Pairwise (fun i j : Fin n ↦
      Disjoint (diffSubgraph m (n + 1) (dOf i)) (diffSubgraph m (n + 1) (dOf j))) :=
    fun i j hij ↦ disjoint_of_hasDiffValIn hm (hdOf i) (hdOf j) fun _ h1 h2 ↦
      hij (Fin.ext (by omega))
  have hsup : (⨆ i : Fin n, diffSubgraph m (n + 1) (dOf i)) =
      nonzeroDiffGraph (zmodCycleGraph m) (n + 1) := by
    refine le_antisymm
      (le_nonzeroDiffGraph_of_hasDiffValIn (by omega) (hasDiffValIn_iSup hdOf)
        fun _ ⟨i, hv⟩ ↦ by omega) ?_
    rw [← iSup_nonzero_diffSubgraph_eq_nonzeroDiffGraph (by omega)]
    refine iSup_le fun ⟨d, hd0⟩ ↦ ?_
    have hd_pos : 0 < d.val :=
      Nat.pos_of_ne_zero fun h ↦ hd0 (ZMod.val_injective (n + 1) (by simpa using h))
    have hd_lt : d.val < n + 1 := ZMod.val_lt d
    let i : Fin n := ⟨d.val - 1, by omega⟩
    have hdi : dOf i = d := by
      dsimp only [dOf, i]; rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    dsimp only
    rw [← hdi]
    exact le_iSup (fun j ↦ diffSubgraph m (n + 1) (dOf j)) i
  have hurd_piece : ∀ i : Fin n,
      HasURD (diffSubgraph m (n + 1) (dOf i)) k2Graph (starK1n n) 2 0 := fun i ↦ by
    rw [hasURD_k2Graph_zero_right_iff]
    rcases Nat.even_or_odd (dOf i).val with hev | hodd
    · exact isKFactorable_diffSubgraph_of_even_m hm hm_even hn hev
    · exact isKFactorable_diffSubgraph_of_odd hm hn hodd
  rw [hasAURD_iff, ← hsup]
  exact (HasURD.iSup_fin hdisj hurd_piece).cast_counts (by simp [mul_comm]) (by simp)

private theorem zmodCycle_aurd_oneFactors_odd_m_shifted {m k r₀ : ℕ} (hm : 3 ≤ m)
    (hm_odd : Odd m) (hr₀ : Even r₀)
    {B₀ : SimpleGraph (ZMod m × ZMod (4 * k + r₀ + 1 + 1))}
    (hB0_urd : HasURD B₀ k2Graph (starK1n (4 * k + r₀ + 1)) (2 * r₀) 0)
    (hB0_supp : hasDiffValIn (fun v ↦ 0 < v ∧ v ≤ r₀) B₀)
    (hB0_cov : ∀ d : ZMod (4 * k + r₀ + 1 + 1), 0 < d.val → d.val ≤ r₀ →
      diffSubgraph m (4 * k + r₀ + 1 + 1) d ≤ B₀) :
    HasAURD (zmodCycleGraph m) (4 * k + r₀ + 1 + 1) k2Graph (starK1n (4 * k + r₀ + 1))
      (2 * (4 * k + r₀ + 1)) 0 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨r, rfl⟩ := hr₀
  have hn : Odd (4 * k + (r + r) + 1) := ⟨2 * k + r, by omega⟩
  let dT : Fin k → ZMod (4 * k + (r + r) + 1 + 1) :=
    fun a ↦ ((4 * a.val + (r + r) + 3 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1))
  let T : Fin k → SimpleGraph (ZMod m × ZMod (4 * k + (r + r) + 1 + 1)) := fun a ↦
    diffSubgraph m (4 * k + (r + r) + 1 + 1) (dT a - 1) ⊔
      diffSubgraph m (4 * k + (r + r) + 1 + 1) (dT a) ⊔
      diffSubgraph m (4 * k + (r + r) + 1 + 1) (dT a + 1)
  let dS : Fin (k + 1) → ZMod (4 * k + (r + r) + 1 + 1) :=
    fun b ↦ ((4 * b.val + (r + r) + 1 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1))
  let S : Fin (k + 1) → SimpleGraph (ZMod m × ZMod (4 * k + (r + r) + 1 + 1)) :=
    fun b ↦ diffSubgraph m (4 * k + (r + r) + 1 + 1) (dS b)
  have hdT_m : ∀ a : Fin k,
      dT a - 1 = ((4 * a.val + (r + r) + 2 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1)) := fun a ↦ by
    dsimp only [dT]; push_cast; ring
  have hdT_p : ∀ a : Fin k,
      dT a + 1 = ((4 * a.val + (r + r) + 4 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1)) := fun a ↦ by
    dsimp only [dT]; push_cast; ring
  have hT_supp : ∀ a : Fin k, hasDiffValIn
      (fun v ↦ (v = 4 * a.val + (r + r) + 2 ∨ v = 4 * a.val + (r + r) + 3) ∨
        v = 4 * a.val + (r + r) + 4) (T a) := fun a ↦ by
    dsimp only [T]; rw [hdT_m, hdT_p]
    exact hasDiffValIn_sup (hasDiffValIn_sup (hasDiffValIn_single (by omega))
      (hasDiffValIn_single (by omega))) (hasDiffValIn_single (by omega))
  have hS_supp : ∀ b : Fin (k + 1), hasDiffValIn (fun v ↦ v = 4 * b.val + (r + r) + 1) (S b) :=
    fun b ↦ hasDiffValIn_single (by omega)
  have hdT_disj : Pairwise (fun a₁ a₂ : Fin k ↦ Disjoint (T a₁) (T a₂)) := fun a₁ a₂ hne ↦
    disjoint_of_hasDiffValIn hm (hT_supp a₁) (hT_supp a₂) fun _ h1 h2 ↦
      Fin.val_ne_of_ne hne (by omega)
  have hdS_disj : Pairwise (fun b₁ b₂ : Fin (k + 1) ↦ Disjoint (S b₁) (S b₂)) := fun b₁ b₂ hne ↦
    disjoint_of_hasDiffValIn hm (hS_supp b₁) (hS_supp b₂) fun _ h1 h2 ↦
      Fin.val_ne_of_ne hne (by omega)
  have hdB0_T : Disjoint B₀ (⨆ a, T a) :=
    disjoint_of_hasDiffValIn hm hB0_supp (hasDiffValIn_iSup hT_supp)
      fun _ _ ⟨_, _⟩ ↦ by omega
  have hdB0T_S : Disjoint (B₀ ⊔ ⨆ a, T a) (⨆ b, S b) :=
    disjoint_of_hasDiffValIn hm (hasDiffValIn_sup hB0_supp (hasDiffValIn_iSup hT_supp))
      (hasDiffValIn_iSup hS_supp) fun _ h1 ⟨_, _⟩ ↦ by
        rcases h1 with _ | ⟨_, _⟩ <;> omega
  have hsup : B₀ ⊔ (⨆ a, T a) ⊔ (⨆ b, S b) =
      nonzeroDiffGraph (zmodCycleGraph m) (4 * k + (r + r) + 1 + 1) := by
    refine le_antisymm
      (le_nonzeroDiffGraph_of_hasDiffValIn (by omega)
        (hasDiffValIn_sup (hasDiffValIn_sup hB0_supp (hasDiffValIn_iSup hT_supp))
          (hasDiffValIn_iSup hS_supp))
        fun _ hv ↦ by rcases hv with (_ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega) ?_
    rw [← iSup_nonzero_diffSubgraph_eq_nonzeroDiffGraph (by omega)]
    refine iSup_le fun ⟨d, hd0⟩ ↦ ?_
    dsimp only
    have hd_pos : 0 < d.val :=
      Nat.pos_of_ne_zero fun h ↦ hd0 (ZMod.val_injective _ (by simpa using h))
    have hd_lt : d.val < 4 * k + (r + r) + 1 + 1 := ZMod.val_lt d
    have hd_cast : ((d.val : ℕ) : ZMod (4 * k + (r + r) + 1 + 1)) = d := ZMod.natCast_zmod_val d
    by_cases hdr : d.val ≤ r + r
    · exact le_sup_of_le_left (le_sup_of_le_left (hB0_cov d hd_pos hdr))
    · let q := (d.val - (r + r) - 1) / 4
      by_cases hmod0 : (d.val - (r + r) - 1) % 4 = 0
      · have hdv : 4 * q + (r + r) + 1 = d.val := by omega
        let b : Fin (k + 1) := ⟨q, by omega⟩
        have hb : S b = diffSubgraph m (4 * k + (r + r) + 1 + 1) d := by
          dsimp only [S, dS, b]; rw [hdv, hd_cast]
        rw [← hb]; exact le_sup_of_le_right (le_iSup S b)
      · let a : Fin k := ⟨q, by omega⟩
        refine le_sup_of_le_left (le_sup_of_le_right (le_iSup_of_le a ?_))
        dsimp only [T]; rw [hdT_m, hdT_p]
        have hr123 : 4 * q + (r + r) + 2 = d.val ∨ 4 * q + (r + r) + 3 = d.val ∨
            4 * q + (r + r) + 4 = d.val := by omega
        rcases hr123 with hdv | hdv | hdv
        · have heq : ((4 * a.val + (r + r) + 2 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1)) = d := by
            dsimp only [a]; rw [hdv, hd_cast]
          rw [← heq]; exact le_sup_of_le_left le_sup_left
        · have heq : dT a = d := by dsimp only [dT, a]; rw [hdv, hd_cast]
          rw [← heq]; exact le_sup_of_le_left le_sup_right
        · have heq : ((4 * a.val + (r + r) + 4 : ℕ) : ZMod (4 * k + (r + r) + 1 + 1)) = d := by
            dsimp only [a]; rw [hdv, hd_cast]
          rw [← heq]; exact le_sup_right
  have hurdT : ∀ a : Fin k, HasURD (T a) k2Graph (starK1n (4 * k + (r + r) + 1)) 6 0 := fun a ↦ by
    rw [hasURD_k2Graph_zero_right_iff]
    have hv : (dT a).val = 4 * a.val + (r + r) + 3 := by
      dsimp only [dT]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact isKFactorable_diffTriple_of_odd_m hm hm_odd hn (by omega) (by omega)
      ⟨2 * a.val + r + 1, by omega⟩
  have hurdS : ∀ b : Fin (k + 1), HasURD (S b) k2Graph (starK1n (4 * k + (r + r) + 1)) 2 0 :=
    fun b ↦ by
      rw [hasURD_k2Graph_zero_right_iff]
      have hv : (dS b).val = 4 * b.val + (r + r) + 1 := by
        dsimp only [dS]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact isKFactorable_diffSubgraph_of_odd hm hn ⟨2 * b.val + r, by omega⟩
  rw [hasAURD_iff, ← hsup]
  exact ((hB0_urd.sup_of_disjoint hdB0_T (HasURD.iSup_fin hdT_disj hurdT)).sup_of_disjoint
    hdB0T_S (HasURD.iSup_fin hdS_disj hurdS)).cast_counts (by simp; omega) (by simp)

/-- For odd `m ≥ 3` and odd `n`, `zmodCycleGraph m` admits a
$(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 2n, 0)$. -/
theorem zmodCycle_aurd_oneFactors_odd_m {m n : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (hn : Odd n) :
    HasAURD (zmodCycleGraph m) (n + 1) k2Graph (starK1n n) (2 * n) 0 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q, rfl⟩ := hn
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : 2 * (k + k) + 1 = 4 * k + 0 + 1 := by omega
    rw [heq]
    exact zmodCycle_aurd_oneFactors_odd_m_shifted hm hm_odd ⟨0, rfl⟩
      (hasURD_bot_zero_zero _ _) (fun _ _ h ↦ False.elim h) (fun _ hpos hle ↦ by omega)
  · have heq : 2 * (2 * k + 1) + 1 = 4 * k + 2 + 1 := by omega
    rw [heq]
    set t := 4 * k + 2 + 1 + 1
    have : NeZero t := ⟨by omega⟩
    have hn' : Odd (4 * k + 2 + 1) := ⟨2 * k + 1, by omega⟩
    let G₁ := diffSubgraph m t ((1 : ℕ) : ZMod t)
    let G₂ := diffSubgraph m t ((2 : ℕ) : ZMod t)
    have hd12 : Disjoint G₁ G₂ :=
      disjoint_of_hasDiffValIn hm (hasDiffValIn_single (by omega))
        (hasDiffValIn_single (by omega)) (by omega)
    have hurd1 : HasURD G₁ k2Graph (starK1n (4 * k + 2 + 1)) 2 0 := by
      rw [hasURD_k2Graph_zero_right_iff]
      have hv1 : ((1 : ℕ) : ZMod t).val = 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact isKFactorable_diffSubgraph_of_odd hm hn' ⟨0, by omega⟩
    have hurd2 : HasURD G₂ k2Graph (starK1n (4 * k + 2 + 1)) 2 0 := by
      rw [hasURD_k2Graph_zero_right_iff]
      simpa [G₂, t] using isKFactorable_diffSubgraph_two_of_dvd_four (m := m) (n := 4 * k + 2 + 1)
        hm ⟨k + 1, by omega⟩
    refine zmodCycle_aurd_oneFactors_odd_m_shifted hm hm_odd ⟨1, rfl⟩
      (hurd1.sup_of_disjoint hd12 hurd2) ?_ ?_
    · intro p q hpq
      obtain ⟨d, hd, hpq'⟩ := (hasDiffValIn_sup (hasDiffValIn_single (x := 1) (by omega))
        (hasDiffValIn_single (x := 2) (by omega))) hpq
      exact ⟨d, by omega, hpq'⟩
    · intro d hdpos hdle
      have hd_cast : ((d.val : ℕ) : ZMod t) = d := ZMod.natCast_zmod_val d
      have h12 : 1 = d.val ∨ 2 = d.val := by omega
      rcases h12 with h1 | h2
      · have heq1 : ((1 : ℕ) : ZMod t) = d := by rw [h1, hd_cast]
        rw [← heq1]; exact le_sup_left
      · have heq2 : ((2 : ℕ) : ZMod t) = d := by rw [h2, hd_cast]
        rw [← heq2]; exact le_sup_right

/-- Existence of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 2n, 0)$ on
`SimpleGraph.cycleGraph m` for every odd integer $n$ and every integer $m \ge 3$. -/
theorem weightedCycle_aurd_oneFactors {m n : ℕ} (hn_odd : Odd n) (hm3 : 3 ≤ m) :
    HasAURD (cycleGraph m) (n + 1) k2Graph (starK1n n) (2 * n) 0 := by
  rw [← HasAURD.congr (zmodCycleGraphIso (by omega))]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · exact zmodCycle_aurd_oneFactors_even_m hm3 hm_even hn_odd
  · exact zmodCycle_aurd_oneFactors_odd_m hm3 hm_odd hn_odd

/-- Any graph `C` isomorphic to `SimpleGraph.cycleGraph m` with $m \ge 3$ and odd $n$ admits a
$(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{(n + 1)}; 2n, 0)$. -/
theorem weightedCycle_aurd_oneFactors_of_iso {V : Type*} {C : SimpleGraph V} {m n : ℕ}
    (hiso : Nonempty (C ≃g cycleGraph m)) (hn_odd : Odd n) (hm3 : 3 ≤ m) :
    HasAURD C (n + 1) k2Graph (starK1n n) (2 * n) 0 := by
  obtain ⟨e⟩ := hiso
  exact (HasAURD.congr e).mpr (weightedCycle_aurd_oneFactors hn_odd hm3)

end Papers.arxiv_2504_15148
