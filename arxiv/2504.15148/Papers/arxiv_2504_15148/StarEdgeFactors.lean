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
import Papers.arxiv_2504_15148.WeightedCycleOneFactors

/-!
# Star-Factor Decompositions of Weighted Cycles and $1$-Factorizations of Weighted Matchings

Explicit construction of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 0, n + 1)$ for every
$n \in \mathbb{N}$ and every integer $m \ge 3$ by partitioning the nonzero-difference subgraph of
the weighted $m$-cycle over $\mathbb{Z}_{n + 1}$ into $n + 1$ edge-disjoint $K_{1, n}$-factors,
and of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(I_{(n + 1)}; n, 0)$ for every $1$-factor $I$ on a
finite vertex set and every $n \in \mathbb{N}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15148.cycleStarFactor`,
  `Papers.arxiv_2504_15148.pairwise_disjoint_cycleStarFactor`: the explicit $n$-star factors
  $S_j$ ($j \in \mathbb{Z}_{n + 1}$) on `ZMod m × ZMod (n + 1)` and their pairwise
  edge-disjointness for $m \ge 3$.
- `Papers.arxiv_2504_15148.weightedCycle_aurd_starFactors`,
  `Papers.arxiv_2504_15148.weightedCycle_aurd_starFactors_of_iso`: existence of
  $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 0, n + 1)$ for $m \ge 3$.
- `Papers.arxiv_2504_15148.isKFactorable_nonzeroDiffGraph_of_isKFactor_one`,
  `Papers.arxiv_2504_15148.weightedOneFactor_aurd_oneFactors`,
  `Papers.arxiv_2504_15148.weightedCompleteOneFactor_aurd_oneFactors`: decomposition of the
  nonzero-difference subgraph of a weighted $1$-factor into $n$ edge-disjoint $1$-factors and
  existence of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(I_{(n + 1)}; n, 0)$.

## Source correspondence

- Section 3.2, Lemma 3.4 (`\label{starF}`, lines 379--395) and Section 3.3, Lemma 3.5
  (`\label{edgeF}`, lines 405--416) of `main.tex`
  (`arXiv:2504.15148v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Star-Factor Decompositions of Weighted Cycles -/

/-- The $j$-th $n$-star factor $S_j$ on `ZMod m × ZMod (n + 1)`, joining each center `(x, j)` to
`(x + 1, k)` for all `k ≠ j` across `x : ZMod m`. -/
def cycleStarFactor (m n : ℕ) (j : ZMod (n + 1)) : SimpleGraph (ZMod m × ZMod (n + 1)) where
  Adj p q := (p.2 = j ∧ q.1 = p.1 + 1 ∧ q.2 ≠ j) ∨ (q.2 = j ∧ p.1 = q.1 + 1 ∧ p.2 ≠ j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> exact h3 h1⟩

theorem cycleStarFactor_def (m n : ℕ) (j : ZMod (n + 1)) :
    (cycleStarFactor m n j).Adj = fun p q ↦
      (p.2 = j ∧ q.1 = p.1 + 1 ∧ q.2 ≠ j) ∨ (q.2 = j ∧ p.1 = q.1 + 1 ∧ p.2 ≠ j) := by rfl

@[simp, grind =]
theorem cycleStarFactor_adj {m n : ℕ} {j : ZMod (n + 1)} {p q : ZMod m × ZMod (n + 1)} :
    (cycleStarFactor m n j).Adj p q ↔
      (p.2 = j ∧ q.1 = p.1 + 1 ∧ q.2 ≠ j) ∨ (q.2 = j ∧ p.1 = q.1 + 1 ∧ p.2 ≠ j) := by rfl

private theorem zmod_one_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

private theorem zmod_two_ne_zero_of_three_le {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [← Nat.cast_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

private def finShiftZModEquiv (n : ℕ) (j : ZMod (n + 1)) : Fin (n + 1) ≃ ZMod (n + 1) where
  toFun i := j + (i.val : ZMod (n + 1))
  invFun k := ⟨(k - j).val, ZMod.val_lt (k - j)⟩
  left_inv i := by
    ext
    dsimp only
    have heq : j + (i.val : ZMod (n + 1)) - j = (i.val : ZMod (n + 1)) := by ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv k := by
    dsimp only
    rw [ZMod.natCast_zmod_val]
    ring

private theorem finShiftZModEquiv_zero (n : ℕ) (j : ZMod (n + 1)) :
    finShiftZModEquiv n j 0 = j := by
  simp [finShiftZModEquiv]

private theorem finShiftZModEquiv_eq_self_iff {n : ℕ} {j : ZMod (n + 1)} {i : Fin (n + 1)} :
    finShiftZModEquiv n j i = j ↔ i = 0 :=
  ⟨fun h ↦ (finShiftZModEquiv n j).injective (h.trans (finShiftZModEquiv_zero n j).symm),
    fun h ↦ h ▸ finShiftZModEquiv_zero n j⟩

private theorem finShiftZModEquiv_symm_self (n : ℕ) (j : ZMod (n + 1)) :
    (finShiftZModEquiv n j).symm j = 0 :=
  (finShiftZModEquiv n j).injective (by rw [Equiv.apply_symm_apply, finShiftZModEquiv_zero])

private def cycleStarBlock (m n : ℕ) (j : ZMod (n + 1)) (x : ZMod m) :
    Set (ZMod m × ZMod (n + 1)) :=
  {p | (p.1 = x ∧ p.2 = j) ∨ (p.1 = x + 1 ∧ p.2 ≠ j)}

private def cycleStarBlockIso (m n : ℕ) (j : ZMod (n + 1)) (x : ZMod m) :
    (cycleStarFactor m n j).induce (cycleStarBlock m n j x) ≃g starK1n n :=
  SimpleGraph.Iso.symm
    { toFun := fun i ↦
        if hi : i = 0 then ⟨(x, j), Or.inl ⟨rfl, rfl⟩⟩
        else ⟨(x + 1, finShiftZModEquiv n j i),
          Or.inr ⟨rfl, finShiftZModEquiv_eq_self_iff.not.mpr hi⟩⟩
      invFun := fun u ↦ (finShiftZModEquiv n j).symm u.1.2
      left_inv := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [finShiftZModEquiv_symm_self]
        · simp [hi]
      right_inv := fun u ↦ by
        rcases u.2 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · ext <;> simp [hu1, hu2, finShiftZModEquiv_symm_self]
        · have hne0 : (finShiftZModEquiv n j).symm u.1.2 ≠ 0 := fun h ↦ hu2 <| by
            rw [← (finShiftZModEquiv n j).apply_symm_apply u.1.2, h, finShiftZModEquiv_zero]
          ext <;> simp [hne0, hu1]
      map_rel_iff' := fun {a b} ↦ by
        change (cycleStarFactor m n j).Adj _ _ ↔ (starK1n n).Adj a b
        rw [cycleStarFactor_adj, starK1n_adj]
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · subst ha hb; simp
        · subst ha
          have hbj : finShiftZModEquiv n j b ≠ j := finShiftZModEquiv_eq_self_iff.not.mpr hb
          simp [hb, Ne.symm hb, hbj]
        · subst hb
          have haj : finShiftZModEquiv n j a ≠ j := finShiftZModEquiv_eq_self_iff.not.mpr ha
          simp [ha, haj]
        · have haj : finShiftZModEquiv n j a ≠ j := finShiftZModEquiv_eq_self_iff.not.mpr ha
          have hbj : finShiftZModEquiv n j b ≠ j := finShiftZModEquiv_eq_self_iff.not.mpr hb
          simp [ha, hb, haj, hbj] }

private theorem cycleStarFactor_le_nonzeroDiffGraph {m n : ℕ} (hm : 2 ≤ m) (j : ZMod (n + 1)) :
    cycleStarFactor m n j ≤ nonzeroDiffGraph (zmodCycleGraph m) (n + 1) := by
  intro p q hpq
  rw [nonzeroDiffGraph_adj, zmodCycleGraph_adj]
  rcases cycleStarFactor_adj.mp hpq with ⟨hp2, hq1, hq2⟩ | ⟨hq2, hp1, hp2⟩
  · refine ⟨⟨fun h1 ↦ zmod_one_ne_zero_of_two_le hm ?_, Or.inl hq1⟩,
      fun h2 ↦ hq2 (h2.symm.trans hp2)⟩
    exact add_left_cancel (hq1.symm.trans (h1.symm.trans (add_zero p.1).symm))
  · refine ⟨⟨fun h1 ↦ zmod_one_ne_zero_of_two_le hm ?_, Or.inr hp1⟩,
      fun h2 ↦ hp2 (h2.trans hq2)⟩
    exact add_left_cancel (hp1.symm.trans (h1.trans (add_zero q.1).symm))

private theorem isHFactor_cycleStarFactor {m n : ℕ} (hm : 2 ≤ m) (j : ZMod (n + 1)) :
    IsHFactor (nonzeroDiffGraph (zmodCycleGraph m) (n + 1)) (starK1n n)
      (cycleStarFactor m n j) := by
  have : NeZero m := ⟨by omega⟩
  refine IsHFactor.of_partition (cycleStarBlock m n j) (cycleStarFactor_le_nonzeroDiffGraph hm j)
    (fun x₁ x₂ hne ↦ ?_) ?_ (fun p q hpq ↦ ?_) (fun x ↦ ⟨cycleStarBlockIso m n j x⟩)
  · dsimp only
    rw [Set.disjoint_left]
    rintro p (⟨hx₁, hpj⟩ | ⟨hx₁, hpnj⟩) (⟨hx₂, hpj'⟩ | ⟨hx₂, hpnj'⟩)
    · exact hne (hx₁.symm.trans hx₂)
    · exact hpnj' hpj
    · exact hpnj hpj'
    · exact hne (add_right_cancel (hx₁.symm.trans hx₂))
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hpj : p.2 = j
    · exact ⟨p.1, Or.inl ⟨rfl, hpj⟩⟩
    · exact ⟨p.1 - 1, Or.inr ⟨by ring, hpj⟩⟩
  · rcases cycleStarFactor_adj.mp hpq with ⟨hp2, hq1, hq2⟩ | ⟨hq2, hp1, hp2⟩
    · exact ⟨p.1, Or.inl ⟨rfl, hp2⟩, Or.inr ⟨hq1, hq2⟩⟩
    · exact ⟨q.1, Or.inr ⟨hp1, hp2⟩, Or.inl ⟨rfl, hq2⟩⟩

/-- For `3 ≤ m`, the $n$-star factors `cycleStarFactor m n j` are pairwise edge-disjoint across
all `j : ZMod (n + 1)`. -/
theorem pairwise_disjoint_cycleStarFactor {m n : ℕ} (hm3 : 3 ≤ m) :
    Pairwise (fun j₁ j₂ : ZMod (n + 1) ↦
      Disjoint (cycleStarFactor m n j₁) (cycleStarFactor m n j₂)) := by
  intro j₁ j₂ hne
  rw [SimpleGraph.disjoint_left]
  intro p q h₁ h₂
  rcases cycleStarFactor_adj.mp h₁ with ⟨hp₁, hq₁, -⟩ | ⟨hq₁, hp₁, -⟩ <;>
    rcases cycleStarFactor_adj.mp h₂ with ⟨hp₂, hq₂, -⟩ | ⟨hq₂, hp₂, -⟩
  · exact hne (hp₁.symm.trans hp₂)
  · exact zmod_two_ne_zero_of_three_le hm3 <|
      (by ring : (2 : ZMod m) = p.1 + 1 + 1 - p.1).trans
        (sub_eq_zero.mpr (congrArg (· + 1) hq₁.symm |>.trans hp₂.symm))
  · exact zmod_two_ne_zero_of_three_le hm3 <|
      (by ring : (2 : ZMod m) = p.1 + 1 + 1 - p.1).trans
        (sub_eq_zero.mpr (congrArg (· + 1) hq₂.symm |>.trans hp₁.symm))
  · exact hne (hq₁.symm.trans hq₂)

private theorem iSup_cycleStarFactor_eq_nonzeroDiffGraph {m n : ℕ} (hm : 2 ≤ m) :
    (⨆ j : ZMod (n + 1), cycleStarFactor m n j) =
      nonzeroDiffGraph (zmodCycleGraph m) (n + 1) := by
  refine le_antisymm (iSup_le (cycleStarFactor_le_nonzeroDiffGraph hm)) fun p q hpq ↦ ?_
  rw [SimpleGraph.iSup_adj]
  obtain ⟨hadj, hpq2⟩ := nonzeroDiffGraph_adj.mp hpq
  obtain ⟨_, hq1 | hp1⟩ := zmodCycleGraph_adj.mp hadj
  · exact ⟨p.2, cycleStarFactor_adj.mpr (Or.inl ⟨rfl, hq1, hpq2.symm⟩)⟩
  · exact ⟨q.2, cycleStarFactor_adj.mpr (Or.inr ⟨rfl, hp1, hpq2⟩)⟩

private theorem zmodCycle_aurd_starFactors {m n : ℕ} (hm3 : 3 ≤ m) :
    HasAURD (zmodCycleGraph m) (n + 1) k2Graph (starK1n n) 0 (n + 1) := by
  rw [hasAURD_iff, hasURD_zero_left_iff]
  let e : Fin (n + 1) ≃ ZMod (n + 1) := finShiftZModEquiv n 0
  refine ⟨fun i ↦ cycleStarFactor m n (e i),
    fun i ↦ isHFactor_cycleStarFactor (by omega) (e i),
    fun i₁ i₂ hne ↦ pairwise_disjoint_cycleStarFactor hm3 (e.injective.ne hne), ?_⟩
  rw [e.iSup_comp]
  exact iSup_cycleStarFactor_eq_nonzeroDiffGraph (by omega)

/-- Existence of $(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{m(n + 1)}; 0, n + 1)$ on
`SimpleGraph.cycleGraph m` for every $n \in \mathbb{N}$ and every integer $m \ge 3$. -/
theorem weightedCycle_aurd_starFactors {m n : ℕ} (hm3 : 3 ≤ m) :
    HasAURD (cycleGraph m) (n + 1) k2Graph (starK1n n) 0 (n + 1) := by
  rw [← HasAURD.congr (zmodCycleGraphIso (by omega))]
  exact zmodCycle_aurd_starFactors hm3

/-- Any graph `C` isomorphic to `SimpleGraph.cycleGraph m` with $m \ge 3$ admits a
$(K_2, K_{1, n})\text{-}\mathrm{AURD}(C_{(n + 1)}; 0, n + 1)$ for every $n \in \mathbb{N}$. -/
theorem weightedCycle_aurd_starFactors_of_iso {V : Type*} {C : SimpleGraph V} {m n : ℕ}
    (hC : Nonempty (C ≃g cycleGraph m)) (hm3 : 3 ≤ m) :
    HasAURD C (n + 1) k2Graph (starK1n n) 0 (n + 1) := by
  obtain ⟨e⟩ := hC
  exact (HasAURD.congr e).mpr (weightedCycle_aurd_starFactors hm3)

/-! ### $1$-Factorizations of Weighted $1$-Factors -/

private def matchingDiffPartner {V : Type*} {k : ℕ} (μ : V → V) (ord : V ≃ Fin k)
    (t : ℕ) (d : ZMod t) (p : V × ZMod t) : V × ZMod t :=
  if ord p.1 < ord (μ p.1) then (μ p.1, p.2 + d) else (μ p.1, p.2 - d)

private theorem isOneFactor_matchingDiffPartner {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {μ : V → V} (hμ : G.IsOneFactor μ) (ord : V ≃ Fin k) {t : ℕ} {d : ZMod t} (hd : d ≠ 0) :
    (nonzeroDiffGraph hμ.toSimpleGraph t).IsOneFactor (matchingDiffPartner μ ord t d) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [matchingDiffPartner]
    by_cases hlt : ord p.1 < ord (μ p.1)
    · have hnlt : ¬ ord (μ p.1) < ord (μ (μ p.1)) := by
        rw [hμ.apply_apply]; exact lt_asymm hlt
      simp only [hlt, ↓reduceIte, hnlt]
      ext
      · exact hμ.apply_apply p.1
      · ring
    · have hlt' : ord (μ p.1) < ord (μ (μ p.1)) := by
        rw [hμ.apply_apply]
        exact lt_of_le_of_ne (not_lt.mp hlt) (ord.injective.ne (hμ.ne p.1))
      simp only [hlt, ↓reduceIte, hlt']
      ext
      · exact hμ.apply_apply p.1
      · ring
  · rw [nonzeroDiffGraph_adj, IsOneFactor.toSimpleGraph_adj]
    dsimp only [matchingDiffPartner]
    split_ifs with hlt
    · refine ⟨rfl, fun heq ↦ hd ?_⟩
      dsimp only at heq
      exact add_left_cancel (heq.symm.trans (add_zero p.2).symm)
    · refine ⟨rfl, fun heq ↦ hd ?_⟩
      dsimp only at heq
      exact sub_eq_self.mp heq.symm

/-- For any $1$-factor `I` of a graph `G` on a finite vertex type `V` and any $n \in \mathbb{N}$,
the nonzero-difference subgraph `nonzeroDiffGraph I (n + 1)` decomposes into `n` edge-disjoint
$1$-factors. -/
theorem isKFactorable_nonzeroDiffGraph_of_isKFactor_one {V : Type*} [Finite V]
    {G I : SimpleGraph V} (n : ℕ) (hI : G.IsKFactor I 1) :
    (nonzeroDiffGraph I (n + 1)).IsKFactorable 1 n := by
  cases nonempty_fintype V
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hI
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let dOf : Fin n → ZMod (n + 1) := fun a ↦ ((a.val + 1 : ℕ) : ZMod (n + 1))
  have hdOf_val : ∀ a : Fin n, (dOf a).val = a.val + 1 := fun a ↦ by
    dsimp only [dOf]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdOf_ne : ∀ a : Fin n, dOf a ≠ 0 := fun a h0 ↦ by
    have hv := hdOf_val a
    rw [h0, ZMod.val_zero] at hv
    omega
  let hB : ∀ a : Fin n,
      (nonzeroDiffGraph hμ.toSimpleGraph (n + 1)).IsOneFactor
        (matchingDiffPartner μ ord (n + 1) (dOf a)) :=
    fun a ↦ isOneFactor_matchingDiffPartner hμ ord (hdOf_ne a)
  refine ⟨fun a ↦ (hB a).toSimpleGraph, fun a ↦ (hB a).isKFactor_toSimpleGraph,
    fun a₁ a₂ hne ↦ ?_, ?_⟩
  · dsimp only
    rw [SimpleGraph.disjoint_left]
    intro p q h₁ h₂
    rw [IsOneFactor.toSimpleGraph_adj] at h₁ h₂
    have heq2 := congrArg Prod.snd (h₁.trans h₂.symm)
    dsimp only [matchingDiffPartner] at heq2
    have hd_eq : dOf a₁ = dOf a₂ := by
      split_ifs at heq2 <;> dsimp only at heq2
      · exact add_left_cancel heq2
      · exact sub_eq_zero.mp <|
          (by ring : dOf a₁ - dOf a₂ = (p.2 - dOf a₂) - (p.2 - dOf a₁)).trans
            (sub_eq_zero.mpr heq2.symm)
    have hval := (hdOf_val a₁).symm.trans (congrArg ZMod.val hd_eq |>.trans (hdOf_val a₂))
    exact hne (Fin.ext (by omega))
  · refine le_antisymm (iSup_le fun a ↦ (hB a).isKFactor_toSimpleGraph.le) fun p q hpq ↦ ?_
    rw [SimpleGraph.iSup_adj]
    obtain ⟨hadj, hpq2⟩ := nonzeroDiffGraph_adj.mp hpq
    rw [IsOneFactor.toSimpleGraph_adj] at hadj
    have hex : ∀ {d : ZMod (n + 1)}, d ≠ 0 → ∃ a : Fin n, dOf a = d := fun {d} hd0 ↦ by
      have hd_pos : 0 < d.val :=
        Nat.pos_of_ne_zero fun h ↦ hd0 (ZMod.val_injective (n + 1) (by simpa using h))
      have hd_lt : d.val < n + 1 := ZMod.val_lt d
      refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
      dsimp only [dOf]
      rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    by_cases hlt : ord p.1 < ord (μ p.1)
    · obtain ⟨a, ha⟩ := hex (sub_ne_zero.mpr hpq2.symm)
      refine ⟨a, ?_⟩
      rw [IsOneFactor.toSimpleGraph_adj]
      dsimp only [matchingDiffPartner]
      simp only [hlt, ↓reduceIte, ha]
      ext
      · exact hadj
      · ring
    · obtain ⟨a, ha⟩ := hex (sub_ne_zero.mpr hpq2)
      refine ⟨a, ?_⟩
      rw [IsOneFactor.toSimpleGraph_adj]
      dsimp only [matchingDiffPartner]
      simp only [hlt, ↓reduceIte, ha]
      ext
      · exact hadj
      · ring

/-- For any $1$-factor `I` of a graph `G` on a finite vertex type `V` and any $n \in \mathbb{N}$,
`I` admits a $(K_2, K_{1, n})\text{-}\mathrm{AURD}(I_{(n + 1)}; n, 0)$. -/
theorem weightedOneFactor_aurd_oneFactors {V : Type*} [Finite V] {G I : SimpleGraph V} (n : ℕ)
    (hI : G.IsKFactor I 1) : HasAURD I (n + 1) k2Graph (starK1n n) n 0 :=
  hasAURD_iff.mpr (hasURD_k2Graph_zero_right_iff.mpr
    (isKFactorable_nonzeroDiffGraph_of_isKFactor_one n hI))

/-- For any $1$-factor `I` of `completeGraph (Fin m)` and any $n \in \mathbb{N}$, `I` admits a
$(K_2, K_{1, n})\text{-}\mathrm{AURD}(I_{(n + 1)}; n, 0)$. -/
theorem weightedCompleteOneFactor_aurd_oneFactors {m : ℕ} (n : ℕ) {I : SimpleGraph (Fin m)}
    (hI : (completeGraph (Fin m)).IsKFactor I 1) :
    HasAURD I (n + 1) k2Graph (starK1n n) n 0 :=
  weightedOneFactor_aurd_oneFactors n hI

end Papers.arxiv_2504_15148
