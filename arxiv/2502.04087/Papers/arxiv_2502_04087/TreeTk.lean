module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.Basic
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Leaf-Support Observation, Bicentral Trees $T_k$, and Broadcast Uniqueness

Formalization of `m.tex` Section 3.1 (under standard Lean axioms):
leaves and support vertices (`SimpleGraph.IsLeaf`, `SimpleGraph.IsSupportVertex`, `obs_oTk`
counterexample on $K_2$, repaired ambient-graph lemmas), the bicentral trees $T_k$
(`Construction 1`, `Tk1.png`), and broadcast uniqueness (`Lemma 3.1`, $\mathrm{mcr}(T_k) = k$,
$\gamma_{ebk}(T_k) = k$), plus ambient-graph center forcing for $T_k$.

## Main declarations

- **Observation 3.1 (`m.tex:565-569`)**: `not_obs_oTk_completeGraph_two`,
  `dominates_support_of_dominates_leaf`, `obs_oTk_repaired`, `obs_oTk_twin_leaf`,
  `obs_oTk_twin_leaf_lt`, `dominates_twin_leaf_of_dominates_leaf`.
- **Construction 1 ($T_k$, `m.tex:571-587`, `Tk1.png`)**: `TkVertex`, `treeTk`, `card_tkVertex`,
  `isTree_treeTk`, `eccent_spine_zero`, `isDiametralPair_treeTk`, `ediam_treeTk`,
  `isEfficientKLimitedBroadcast_treeTk_spine_zero`, `treeTkOneIsoCompleteGraph`, `tkLift`,
  `tkLiftInduceIso`, `tkLift_compl_eq`, `tkAttachP3Iso`.
- **Lemma 3.1 (`Tklemma`, `m.tex:588-595`)**: `treeTk_embed_centers_forced`,
  `isEfficientKLimitedBroadcast_treeTk_iff`, `mcr_treeTk`, `gammaEB_treeTk`.

## Formalization notes

- `Observation 3.1` (`m.tex:567-569`): literally fails on $K_2$ with `f 0 = 0`, `f 1 = 1`
  (`not_obs_oTk_completeGraph_two`). Repaired (`obs_oTk_repaired`): if leaf `ℓ` has unique
  neighbor `s` and `G.edist s v = f v`, then `v = ℓ` and `f ℓ = 1`; thus at any twin-leaf
  support vertex `s`, no broadcaster satisfies `G.edist s v = f v` (`obs_oTk_twin_leaf`).
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph

/-! ### 1. Leaves, Support Vertices, and Observation 3.1 (`obs_oTk`) -/

section LeafSupport

variable {V : Type*}

/-- Counterexample to the literal wording of Observation 3.1 (`m.tex:567-569`) on $K_2$. -/
theorem not_obs_oTk_completeGraph_two :
    let f : Fin 2 → ℕ := fun v ↦ if v = 1 then 1 else 0
    (completeGraph (Fin 2)).IsSupportVertex 0 ∧
      IsEfficientKLimitedBroadcast (completeGraph (Fin 2)) 1 f ∧
      1 ≤ f 1 ∧ (completeGraph (Fin 2)).edist 0 1 = f 1 := by
  intro f
  refine ⟨SimpleGraph.isSupportVertex_iff.mpr ⟨1, by decide,
      SimpleGraph.isLeaf_iff_exists_neighborSet_eq_singleton.mpr
        ⟨0, by ext w; fin_cases w <;> simp⟩⟩,
    isEfficientKLimitedBroadcast_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [f], fun u ↦ ?_⟩,
    by simp [f], by simp [f, edist_top_of_ne]⟩
  refine ⟨1, dominatesVertex_iff.mpr ⟨by simp [f], by fin_cases u <;> simp [f, edist_top_of_ne]⟩,
    fun v hv ↦ by dsimp only at hv; rw [dominatesVertex_iff] at hv; fin_cases v <;> simp_all [f]⟩

private lemma adj_of_neighborSet_eq_singleton {G : SimpleGraph V} {ℓ s : V}
    (hℓ : G.neighborSet ℓ = {s}) : G.Adj ℓ s := by
  change s ∈ G.neighborSet ℓ; rw [hℓ]; exact Set.mem_singleton s

/-- If `ℓ` has unique neighbor `s` and `v` $f$-dominates `ℓ`, then `v` also $f$-dominates `s`, and
either `v = ℓ` or `G.edist s v < f v`. -/
theorem dominates_support_of_dominates_leaf {G : SimpleGraph V} {f : V → ℕ} {v ℓ s : V}
    (hℓ : G.neighborSet ℓ = {s}) (hdom : DominatesVertex G f v ℓ) :
    DominatesVertex G f v s ∧ (v = ℓ ∨ G.edist s v < f v) := by
  rw [dominatesVertex_iff] at hdom
  have hadj : G.Adj ℓ s := adj_of_neighborSet_eq_singleton hℓ
  rcases eq_or_ne v ℓ with rfl | hvne
  · exact ⟨dominatesVertex_iff.mpr ⟨hdom.1, by
      rw [edist_eq_one_iff_adj.mpr hadj.symm]; exact_mod_cast hdom.1⟩, Or.inl rfl⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdom.2)
    cases p with
    | nil => exact absurd rfl hvne.symm
    | @cons _ w _ haw q =>
      have hw : w = s := by
        have hmem : w ∈ G.neighborSet ℓ := haw; rwa [hℓ, Set.mem_singleton_iff] at hmem
      subst w
      have hlt : G.edist s v < f v := calc
        G.edist s v ≤ q.length := edist_le q
        _ < ((q.length + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
        _ = G.edist ℓ v := by rw [← hp, Walk.length_cons]
        _ ≤ f v := hdom.2
      exact ⟨dominatesVertex_iff.mpr ⟨hdom.1, hlt.le⟩, Or.inr hlt⟩

/-- **Repaired Observation 3.1**: if leaf `ℓ` has unique neighbor `s` and `1 ≤ f v` with
`G.edist s v = f v` in a $k$-ELDB `f`, then `v = ℓ` and `f ℓ = 1`. -/
theorem obs_oTk_repaired {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) {ℓ s v : V}
    (hℓ : G.neighborSet ℓ = {s}) (hv : 1 ≤ f v) (hdist : G.edist s v = f v) :
    v = ℓ ∧ f ℓ = 1 := by
  have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
  obtain ⟨v₀, hv₀, _⟩ := hu ℓ
  obtain ⟨hv₀s, hcase⟩ := dominates_support_of_dominates_leaf hℓ hv₀
  have heq : v₀ = v := (hu s).unique hv₀s (dominatesVertex_iff.mpr ⟨hv, hdist.le⟩)
  subst heq
  have hvℓ : v₀ = ℓ := hcase.resolve_right (fun hlt ↦ absurd hdist hlt.ne)
  subst hvℓ; refine ⟨rfl, ?_⟩
  rw [edist_eq_one_iff_adj.mpr (adj_of_neighborSet_eq_singleton hℓ).symm] at hdist
  exact_mod_cast hdist.symm

/-- **Twin-leaf specialization of Observation 3.1**: if `s` has two distinct leaves `ℓ₁ ≠ ℓ₂`,
no broadcasting vertex `v` in a $k$-ELDB `f` satisfies `G.edist s v = f v`. -/
theorem obs_oTk_twin_leaf {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) {s ℓ₁ ℓ₂ : V}
    (hne : ℓ₁ ≠ ℓ₂) (hℓ₁ : G.neighborSet ℓ₁ = {s}) (hℓ₂ : G.neighborSet ℓ₂ = {s})
    {v : V} (hv : 1 ≤ f v) : G.edist s v ≠ f v :=
  fun hdist ↦ hne ((obs_oTk_repaired hf hℓ₁ hv hdist).1.symm.trans
    (obs_oTk_repaired hf hℓ₂ hv hdist).1)

/-- If `s` has two distinct leaves `ℓ₁ ≠ ℓ₂`, any broadcaster $f$-dominating `s` strictly
overdominates `s`. -/
theorem obs_oTk_twin_leaf_lt {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) {s ℓ₁ ℓ₂ : V}
    (hne : ℓ₁ ≠ ℓ₂) (hℓ₁ : G.neighborSet ℓ₁ = {s}) (hℓ₂ : G.neighborSet ℓ₂ = {s})
    {v : V} (hdom : DominatesVertex G f v s) : G.edist s v < f v := by
  rw [dominatesVertex_iff] at hdom
  exact lt_of_le_of_ne hdom.2 (obs_oTk_twin_leaf hf hne hℓ₁ hℓ₂ hdom.1)

/-- If `ℓ₁` and `ℓ₂` are leaves attached to `s`, any broadcaster `v` $f$-dominating `ℓ₁` also
$f$-dominates both `s` and `ℓ₂`. -/
theorem dominates_twin_leaf_of_dominates_leaf {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) {s ℓ₁ ℓ₂ v : V}
    (hℓ₁ : G.neighborSet ℓ₁ = {s}) (hℓ₂ : G.neighborSet ℓ₂ = {s})
    (hdom : DominatesVertex G f v ℓ₁) :
    DominatesVertex G f v s ∧ DominatesVertex G f v ℓ₂ := by
  have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
  have hvs := (dominates_support_of_dominates_leaf hℓ₁ hdom).1
  obtain ⟨v₂, hv₂, _⟩ := hu ℓ₂
  exact ⟨hvs, ((hu s).unique (dominates_support_of_dominates_leaf hℓ₂ hv₂).1 hvs) ▸ hv₂⟩

end LeafSupport

/-! ### 2. Construction 1: The Bicentral Trees $T_k$ -/

section TreeTkConstruction

/-- Vertices of the bicentral tree $T_k$: two spine paths `spine side lvl` (`lvl < k`) joined at
level `0`, plus pendant leaves `leaf side lvl` (`lvl < k - 1`) at each `spine side lvl`. -/
inductive TkVertex (k : ℕ) : Type
  | spine (side : Bool) (lvl : Fin k)
  | leaf (side : Bool) (lvl : Fin (k - 1))
  deriving DecidableEq

/-- The side (`false` or `true`) of a vertex in $T_k$. -/
@[expose] def TkVertex.side {k : ℕ} : TkVertex k → Bool
  | .spine b _ => b | .leaf b _ => b

@[simp] lemma TkVertex.side_spine {k : ℕ} (b : Bool) (j : Fin k) :
    (TkVertex.spine b j).side = b := rfl

@[simp] lemma TkVertex.side_leaf {k : ℕ} (b : Bool) (j : Fin (k - 1)) :
    (TkVertex.leaf b j).side = b := rfl

/-- Equivalence decomposing `TkVertex k` into `(Bool × Fin k) ⊕ (Bool × Fin (k - 1))`. -/
def tkVertexEquiv (k : ℕ) : TkVertex k ≃ (Bool × Fin k) ⊕ (Bool × Fin (k - 1)) where
  toFun | .spine b j => Sum.inl (b, j) | .leaf b j => Sum.inr (b, j)
  invFun | Sum.inl (b, j) => .spine b j | Sum.inr (b, j) => .leaf b j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨b, j⟩ | ⟨b, j⟩ <;> rfl

instance (k : ℕ) : Fintype (TkVertex k) := Fintype.ofEquiv _ (tkVertexEquiv k).symm

lemma nonempty_tkVertex {k : ℕ} (hk : 1 ≤ k) : Nonempty (TkVertex k) := ⟨.spine false ⟨0, hk⟩⟩

/-- Order of $T_k$: $|V(T_k)| = 4k - 2$ for every $k \ge 1$. -/
theorem card_tkVertex {k : ℕ} (hk : 1 ≤ k) : Fintype.card (TkVertex k) = 4 * k - 2 := by
  rw [Fintype.card_congr (tkVertexEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega

/-- Adjacency predicate for $T_k$. -/
@[expose] def treeTkAdj {k : ℕ} (u v : TkVertex k) : Prop :=
  match u, v with
  | .spine b₁ j₁, .spine b₂ j₂ => (b₁ ≠ b₂ ∧ j₁.val = 0 ∧ j₂.val = 0) ∨
      (b₁ = b₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val))
  | .spine b₁ j₁, .leaf b₂ j₂ => b₁ = b₂ ∧ j₁.val = j₂.val
  | .leaf b₁ j₁, .spine b₂ j₂ => b₁ = b₂ ∧ j₁.val = j₂.val
  | .leaf _ _, .leaf _ _ => False

instance {k : ℕ} : DecidableRel (treeTkAdj (k := k)) := fun u v ↦ by
  cases u <;> cases v <;> dsimp [treeTkAdj] <;> infer_instance

/-- The bicentral tree $T_k$ (`Construction 1` of `m.tex:571-587`). -/
@[expose] def treeTk (k : ℕ) : SimpleGraph (TkVertex k) where
  Adj := treeTkAdj
  symm := ⟨fun {u v} h ↦ by
    cases u <;> cases v
    · rcases h with ⟨hb, h1, h2⟩ | ⟨hb, h1 | h2⟩ <;> tauto
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | spine _ _ => rcases h with ⟨hb, _⟩ | ⟨_, h1 | h2⟩ <;> [exact hb rfl; omega; omega]
    | leaf _ _ => exact h⟩

instance (k : ℕ) : DecidableRel (treeTk k).Adj :=
  inferInstanceAs (DecidableRel (treeTkAdj (k := k)))

@[simp] lemma treeTk_adj_spine_spine {k : ℕ} {b₁ b₂ : Bool} {j₁ j₂ : Fin k} :
    (treeTk k).Adj (.spine b₁ j₁) (.spine b₂ j₂) ↔
      (b₁ ≠ b₂ ∧ j₁.val = 0 ∧ j₂.val = 0) ∨
      (b₁ = b₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)) := Iff.rfl

@[simp] lemma treeTk_adj_spine_leaf {k : ℕ} {b₁ b₂ : Bool} {j₁ : Fin k} {j₂ : Fin (k - 1)} :
    (treeTk k).Adj (.spine b₁ j₁) (.leaf b₂ j₂) ↔ b₁ = b₂ ∧ j₁.val = j₂.val := Iff.rfl

@[simp] lemma treeTk_adj_leaf_spine {k : ℕ} {b₁ b₂ : Bool} {j₁ : Fin (k - 1)} {j₂ : Fin k} :
    (treeTk k).Adj (.leaf b₁ j₁) (.spine b₂ j₂) ↔ b₁ = b₂ ∧ j₁.val = j₂.val := Iff.rfl

@[simp] lemma treeTk_adj_leaf_leaf {k : ℕ} {b₁ b₂ : Bool} {j₁ j₂ : Fin (k - 1)} :
    ¬ (treeTk k).Adj (.leaf b₁ j₁) (.leaf b₂ j₂) := id

lemma neighborSet_treeTk_leaf {k : ℕ} (b : Bool) (j : Fin (k - 1)) :
    (treeTk k).neighborSet (.leaf b j) = {.spine b ⟨j.val, by omega⟩} := by
  ext w; cases w <;> simp [mem_neighborSet, TkVertex.spine.injEq, Fin.ext_iff]; tauto

lemma neighborSet_treeTk_spine_last {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    (treeTk k).neighborSet (.spine b ⟨k - 1, by omega⟩) = {.spine b ⟨k - 2, by omega⟩} := by
  ext w; cases w with
  | spine b' _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_spine, Set.mem_singleton_iff,
      TkVertex.spine.injEq, Fin.ext_iff]; cases b <;> cases b' <;> simp <;> omega
  | leaf _ _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_leaf, Set.mem_singleton_iff, reduceCtorEq,
      iff_false]; rintro ⟨_, h⟩; omega

lemma neighborSet_treeTk_spine_zero {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    (treeTk k).neighborSet (.spine b ⟨0, by omega⟩) =
      {.spine (!b) ⟨0, by omega⟩, .spine b ⟨1, by omega⟩, .leaf b ⟨0, by omega⟩} := by
  ext w; cases w with
  | spine b' _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_spine, Set.mem_insert_iff,
      Set.mem_singleton_iff, TkVertex.spine.injEq, Fin.ext_iff, reduceCtorEq, or_false]
    cases b <;> cases b' <;> simp <;> omega
  | leaf _ _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_leaf, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, TkVertex.leaf.injEq, Fin.ext_iff, false_or]; tauto

lemma neighborSet_treeTk_spine_mid {k : ℕ} {b : Bool} {j : Fin k}
    (hj0 : 0 < j.val) (hjk : j.val + 1 < k) :
    (treeTk k).neighborSet (.spine b j) =
      {.spine b ⟨j.val - 1, by omega⟩, .spine b ⟨j.val + 1, by omega⟩,
        .leaf b ⟨j.val, by omega⟩} := by
  ext w; cases w with
  | spine b' _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_spine, Set.mem_insert_iff,
      Set.mem_singleton_iff, TkVertex.spine.injEq, Fin.ext_iff, reduceCtorEq, or_false]
    cases b <;> cases b' <;> simp <;> omega
  | leaf _ _ =>
    simp only [mem_neighborSet, treeTk_adj_spine_leaf, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, TkVertex.leaf.injEq, Fin.ext_iff, false_or]; tauto

private lemma neighborSet_treeTk_one_spine (b : Bool) (j : Fin 1) :
    (treeTk 1).neighborSet (.spine b j) = {.spine (!b) 0} := by
  ext w; cases w with
  | spine b' j' => fin_cases j; fin_cases j'; cases b <;> cases b' <;> simp
  | leaf _ j' => exact Fin.elim0 j'

private lemma degree_treeTk_leaf {k : ℕ} (b : Bool) (j : Fin (k - 1)) :
    (treeTk k).degree (.leaf b j) = 1 :=
  SimpleGraph.isLeaf_iff_degree_eq_one.mp
    (SimpleGraph.isLeaf_iff_exists_neighborSet_eq_singleton.mpr ⟨_, neighborSet_treeTk_leaf b j⟩)

private lemma card_toFinset_triple {α : Type*} {s : Set α} [Fintype s]
    {a b c : α} (hs : s = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fintype.card s = 3 := by
  classical
  have hfin : s.toFinset = {a, b, c} := by ext w; simp [hs]
  rw [← Set.toFinset_card, hfin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [hab, hac, hbc]

private lemma degree_treeTk_spine_ge_two {k : ℕ} (hk : 2 ≤ k) (b : Bool) (j : Fin k) :
    (treeTk k).degree (.spine b j) = if j.val + 1 = k then 1 else 3 := by
  by_cases hlast : j.val + 1 = k
  · have hdeg : (treeTk k).degree (.spine b ⟨k - 1, by omega⟩) = 1 :=
      SimpleGraph.isLeaf_iff_degree_eq_one.mp
        (SimpleGraph.isLeaf_iff_exists_neighborSet_eq_singleton.mpr
          ⟨_, neighborSet_treeTk_spine_last hk b⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h),
      show j = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), hdeg]
  · rw [← card_neighborSet_eq_degree, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)]
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext (by dsimp; exact hj0)]
      exact card_toFinset_triple (neighborSet_treeTk_spine_zero hk b)
        (by cases b <;> simp) (by simp) (by simp)
    · refine card_toFinset_triple
        (neighborSet_treeTk_spine_mid (Nat.pos_of_ne_zero hj0) (by omega))
        (fun h ↦ by have := Fin.ext_iff.mp (TkVertex.spine.inj h).2; dsimp at this; omega)
        (by simp) (by simp)

private lemma walk_spine_zero_to_spine {k : ℕ} (hk : 1 ≤ k) (b : Bool) (n : ℕ) (hn : n < k) :
    ∃ p : (treeTk k).Walk (.spine b ⟨0, hk⟩) (.spine b ⟨n, hn⟩), p.length = n := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (Nat.lt_of_succ_lt hn); exact ⟨p.concat (by simp), by simp [hp]⟩

/-- Every vertex in $T_k$ is within distance `k - 1` of the level-`0` spine vertex on its side. -/
lemma edist_treeTk_spine_zero_same_side_le {k : ℕ} (hk : 1 ≤ k) (v : TkVertex k) :
    (treeTk k).edist (.spine v.side ⟨0, hk⟩) v ≤ ((k - 1 : ℕ) : ℕ∞) := by
  cases v with
  | spine b j =>
    obtain ⟨p, hp⟩ := walk_spine_zero_to_spine hk b j.val j.isLt
    exact (edist_le p).trans (by rw [hp]; exact Nat.cast_le.mpr (by omega))
  | leaf b j =>
    have hj : j.val < k := by omega
    obtain ⟨p, hp⟩ := walk_spine_zero_to_spine hk b j.val hj
    exact (edist_le (p.concat (by simp : (treeTk k).Adj (.spine b ⟨j.val, hj⟩) (.leaf b j)))).trans
      (by simp only [Walk.length_concat, hp]; exact Nat.cast_le.mpr (by have := j.isLt; omega))

/-- Every vertex in $T_k$ is within distance `k` of either center `.spine b ⟨0, hk⟩`. -/
lemma edist_treeTk_spine_zero_le {k : ℕ} (hk : 1 ≤ k) (b : Bool) (v : TkVertex k) :
    (treeTk k).edist (.spine b ⟨0, hk⟩) v ≤ k := by
  have hsame := edist_treeTk_spine_zero_same_side_le hk v
  rcases eq_or_ne v.side b with hside | hside
  · rw [hside] at hsame; exact hsame.trans (Nat.cast_le.mpr (by omega))
  · calc (treeTk k).edist (.spine b ⟨0, hk⟩) v
        ≤ (treeTk k).edist (.spine b ⟨0, hk⟩) (.spine v.side ⟨0, hk⟩) +
            (treeTk k).edist (.spine v.side ⟨0, hk⟩) v := SimpleGraph.edist_triangle
      _ ≤ 1 + ((k - 1 : ℕ) : ℕ∞) := by
          rw [edist_eq_one_iff_adj.mpr (by simp [hside.symm])]; exact add_le_add_right hsame 1
      _ = k := by norm_cast; omega

/-- For $k \ge 1$, the bicentral tree $T_k$ is connected. -/
theorem connected_treeTk {k : ℕ} (hk : 1 ≤ k) : (treeTk k).Connected :=
  { preconnected := fun u v ↦
      have hreach : ∀ w : TkVertex k, (treeTk k).Reachable (.spine false ⟨0, hk⟩) w := fun w ↦
        reachable_of_edist_ne_top <|
          ne_top_of_le_ne_top (ENat.natCast_ne_top k) (edist_treeTk_spine_zero_le hk false w)
      (hreach u).symm.trans (hreach v)
    nonempty := nonempty_tkVertex hk }

/-- For $k \ge 1$, $T_k$ is a tree. -/
theorem isTree_treeTk {k : ℕ} (hk : 1 ≤ k) : (treeTk k).IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨connected_treeTk hk, ?_⟩
  have hdeg_sum := (treeTk k).sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_tkVertex hk, ← edgeFinset_card]
  have hsum_split : ∑ v : TkVertex k, (treeTk k).degree v =
      (∑ j : Fin k, (treeTk k).degree (.spine true j)) +
      (∑ j : Fin k, (treeTk k).degree (.spine false j)) +
      (∑ j : Fin (k - 1), (treeTk k).degree (.leaf true j)) +
      (∑ j : Fin (k - 1), (treeTk k).degree (.leaf false j)) := by
    rw [Fintype.sum_equiv (tkVertexEquiv k) _
      (fun x ↦ (treeTk k).degree ((tkVertexEquiv k).symm x)) (fun v ↦ by cases v <;> rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, tkVertexEquiv,
      Equiv.coe_fn_symm_mk]
    rw [← add_assoc]; convert rfl <;> rfl
  by_cases hk2 : 2 ≤ k
  · have hspine : ∀ b : Bool, ∑ j : Fin k, (treeTk k).degree (.spine b j) = 3 * k - 2 := fun b ↦ by
      have hkm1 : k - 1 < k := by omega
      have hstep : ∑ j : Fin k, ((treeTk k).degree (.spine b j) +
          if j = (⟨k - 1, hkm1⟩ : Fin k) then 2 else 0) = ∑ _j : Fin k, 3 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [degree_treeTk_spine_ge_two hk2 b j]
        split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (Fin.ext (by dsimp; omega)) h2 |
          exact absurd (by subst h2; dsimp; omega) h1
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨k - 1, hkm1⟩ : Fin k)
        (fun _ ↦ (2 : ℕ)), ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstep; omega
    have hleaf : ∀ b : Bool, ∑ j : Fin (k - 1), (treeTk k).degree (.leaf b j) = k - 1 := fun b ↦ by
      simp [degree_treeTk_leaf]
    rw [hspine true, hspine false, hleaf true, hleaf false] at hsum_split; omega
  · have hk1 : k = 1 := by omega
    subst hk1
    have hdeg1 : ∀ b : Bool, ∑ j : Fin 1, (treeTk 1).degree (.spine b j) = 1 := fun b ↦ by
      rw [Fin.sum_univ_one]
      exact SimpleGraph.isLeaf_iff_degree_eq_one.mp
        (SimpleGraph.isLeaf_iff_exists_neighborSet_eq_singleton.mpr
          ⟨_, neighborSet_treeTk_one_spine b 0⟩)
    have hleaf0 : ∀ b : Bool, ∑ j : Fin (1 - 1), (treeTk 1).degree (.leaf b j) = 0 :=
      fun _ ↦ by simp
    rw [hdeg1 true, hdeg1 false, hleaf0 true, hleaf0 false] at hsum_split; omega

private def tkPot {k : ℕ} (b₀ : Bool) : TkVertex k → ℤ
  | .spine b j => if b = b₀ then -(j.val : ℤ) else (j.val : ℤ) + 1
  | .leaf b j => if b = b₀ then -((j.val : ℤ) + 1) else (j.val : ℤ) + 2

private lemma abs_sub_tkPot_le_one_of_adj {k : ℕ} (b₀ : Bool) {u v : TkVertex k}
    (hadj : (treeTk k).Adj u v) : Int.natAbs (tkPot b₀ v - tkPot b₀ u) ≤ 1 := by
  cases u <;> cases v <;> dsimp [tkPot]
  · simp only [treeTk_adj_spine_spine] at hadj
    rcases hadj with ⟨hb, h1, h2⟩ | ⟨rfl, h1 | h2⟩
    · rename_i b₁ _ b₂ _; cases b₁ <;> cases b₂ <;> cases b₀ <;> simp at hb ⊢ <;> omega
    · zify at h1; split_ifs <;> omega
    · zify at h2; split_ifs <;> omega
  · simp only [treeTk_adj_spine_leaf] at hadj
    rcases hadj with ⟨rfl, h⟩; zify at h; split_ifs <;> omega
  · simp only [treeTk_adj_leaf_spine] at hadj
    rcases hadj with ⟨rfl, h⟩; zify at h; split_ifs <;> omega
  · exact absurd hadj treeTk_adj_leaf_leaf

private lemma natAbs_sub_tkPot_le_edist {k : ℕ} (b₀ : Bool) (u v : TkVertex k) :
    (Int.natAbs (tkPot b₀ v - tkPot b₀ u) : ℕ∞) ≤ (treeTk k).edist u v := by
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  induction p with
  | nil => simp
  | @cons _ _ _ hadj _ ih =>
    have := abs_sub_tkPot_le_one_of_adj b₀ hadj; simp only [Walk.length_cons]; omega

/-- Each central vertex `.spine b ⟨0, hk⟩` of $T_k$ has eccentricity `k`. -/
theorem eccent_spine_zero {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (treeTk k).eccent (.spine b ⟨0, hk⟩) = k := by
  refine le_antisymm (eccent_le_iff _ _ |>.mpr (edist_treeTk_spine_zero_le hk b)) ?_
  have hpot := natAbs_sub_tkPot_le_edist b (.spine b ⟨0, hk⟩) (.spine (!b) ⟨k - 1, by omega⟩)
  rw [show Int.natAbs (tkPot b (.spine (!b) ⟨k - 1, by omega⟩) -
      tkPot b (.spine b ⟨0, hk⟩)) = k by dsimp [tkPot]; cases b <;> simp <;> omega] at hpot
  exact hpot.trans edist_le_eccent

/-- The extended diameter of $T_k$ is `2 * k - 1`, attained between the two opposite spine tips. -/
theorem isDiametralPair_treeTk {k : ℕ} (hk : 1 ≤ k) :
    (treeTk k).edist (.spine false ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
        (.spine true ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) = ((2 * k - 1 : ℕ) : ℕ∞) ∧
      (treeTk k).ediam = ((2 * k - 1 : ℕ) : ℕ∞) := by
  have hub : ∀ u v : TkVertex k, (treeTk k).edist u v ≤ ((2 * k - 1 : ℕ) : ℕ∞) := fun u v ↦ by
    have hu := edist_treeTk_spine_zero_same_side_le hk u
    have hv := edist_treeTk_spine_zero_same_side_le hk v
    have hcomm : (treeTk k).edist u (.spine u.side ⟨0, hk⟩) =
        (treeTk k).edist (.spine u.side ⟨0, hk⟩) u := edist_comm
    rcases eq_or_ne u.side v.side with hside | hside
    · rw [← hside] at hv
      calc (treeTk k).edist u v
          ≤ (treeTk k).edist u (.spine u.side ⟨0, hk⟩) +
              (treeTk k).edist (.spine u.side ⟨0, hk⟩) v := SimpleGraph.edist_triangle
        _ ≤ ((k - 1 : ℕ) : ℕ∞) + ((k - 1 : ℕ) : ℕ∞) := by rw [hcomm]; exact add_le_add hu hv
        _ ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by norm_cast; omega
    · have hadj : (treeTk k).Adj (.spine u.side ⟨0, hk⟩) (.spine v.side ⟨0, hk⟩) := by simp [hside]
      calc (treeTk k).edist u v
          ≤ (treeTk k).edist u (.spine u.side ⟨0, hk⟩) +
              ((treeTk k).edist (.spine u.side ⟨0, hk⟩) (.spine v.side ⟨0, hk⟩) +
              (treeTk k).edist (.spine v.side ⟨0, hk⟩) v) :=
            SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)
        _ ≤ ((k - 1 : ℕ) : ℕ∞) + (1 + ((k - 1 : ℕ) : ℕ∞)) := by
            rw [hcomm, edist_eq_one_iff_adj.mpr hadj]; exact add_le_add hu (add_le_add le_rfl hv)
        _ = ((2 * k - 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have hkm1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  have hlb := natAbs_sub_tkPot_le_edist false (.spine false ⟨k - 1, hkm1⟩)
    (.spine true ⟨k - 1, hkm1⟩)
  rw [show Int.natAbs (tkPot false (.spine true ⟨k - 1, hkm1⟩) -
      tkPot false (.spine false ⟨k - 1, hkm1⟩)) = 2 * k - 1 by dsimp [tkPot]; simp; omega] at hlb
  exact ⟨le_antisymm (hub _ _) hlb,
    le_antisymm (ediam_le_of_edist_le hub) (hlb.trans edist_le_ediam)⟩

theorem ediam_treeTk {k : ℕ} (hk : 1 ≤ k) : (treeTk k).ediam = ((2 * k - 1 : ℕ) : ℕ∞) :=
  (isDiametralPair_treeTk hk).2

/-- Placing weight `k` at either central vertex `.spine b ⟨0, hk⟩` and `0` elsewhere yields an
efficient $k$-limited dominating broadcast on $T_k$. -/
theorem isEfficientKLimitedBroadcast_treeTk_spine_zero {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    IsEfficientKLimitedBroadcast (treeTk k) k (fun v ↦ if v = .spine b ⟨0, hk⟩ then k else 0) := by
  have hecc : (treeTk k).eccent (.spine b ⟨0, hk⟩) ≤ k := (eccent_spine_zero hk b).le
  simpa [max_eq_right hk] using exists_isEfficientKLimitedBroadcast_of_eccent_le hecc

/-- Base case of Construction 1: $T_1 \cong K_2$. -/
def treeTkOneIsoCompleteGraph : treeTk 1 ≃g completeGraph (Fin 2) where
  toFun | .spine false _ => 0 | .spine true _ => 1 | .leaf _ j => Fin.elim0 j
  invFun i := if i = 0 then .spine false 0 else .spine true 0
  left_inv v := by
    cases v with | spine b j => cases b <;> fin_cases j <;> simp | leaf _ j => exact Fin.elim0 j
  right_inv i := by fin_cases i <;> simp
  map_rel_iff' {u v} := by
    cases u with
    | spine b₁ j₁ => cases v with
      | spine b₂ j₂ => cases b₁ <;> cases b₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp
      | leaf _ j₂ => exact Fin.elim0 j₂
    | leaf _ j₁ => exact Fin.elim0 j₁

/-- Canonical graph embedding of $T_k$ into $T_{k+1}$ preserving spine and leaf levels. -/
@[expose] def tkLift (k : ℕ) : treeTk k ↪g treeTk (k + 1) where
  toFun
    | .spine b j => .spine b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    | .leaf b j => .leaf b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩
  inj' u v h := by
    cases u <;> cases v <;>
      simp only [TkVertex.spine.injEq, TkVertex.leaf.injEq, Fin.ext_iff, reduceCtorEq] at h <;>
      simp [h.1, Fin.ext h.2]
  map_rel_iff' {u v} := by cases u <;> cases v <;> rfl

@[simp] lemma tkLift_spine (k : ℕ) (b : Bool) (j : Fin k) :
    tkLift k (.spine b j) = .spine b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl

@[simp] lemma tkLift_leaf (k : ℕ) (b : Bool) (j : Fin (k - 1)) :
    tkLift k (.leaf b j) = .leaf b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩ := rfl

/-- The induced subgraph of $T_{k+1}$ on the image of `tkLift k` is isomorphic to $T_k$. -/
noncomputable def tkLiftInduceIso (k : ℕ) :
    (treeTk (k + 1)).induce (Set.range (tkLift k)) ≃g treeTk k where
  toFun x := x.2.choose
  invFun u := ⟨tkLift k u, u, rfl⟩
  left_inv x := Subtype.ext x.2.choose_spec
  right_inv u := (tkLift k).injective (Set.mem_range.mp ⟨u, rfl⟩).choose_spec
  map_rel_iff' {x y} := by
    have hx := x.2.choose_spec; have hy := y.2.choose_spec
    change (treeTk k).Adj x.2.choose y.2.choose ↔ (treeTk (k + 1)).Adj x.1 y.1
    rw [← (tkLift k).map_rel_iff, hx, hy]

/-- The complement of $T_k$ inside $T_{k+1}$ consists precisely of the four new vertices attached
at the two diametrical endpoints of $T_k$. -/
theorem tkLift_compl_eq {k : ℕ} (hk : 1 ≤ k) :
    (Set.range (tkLift k))ᶜ =
      ({.spine false ⟨k, Nat.lt_succ_self k⟩, .leaf false ⟨k - 1, by omega⟩,
        .spine true ⟨k, Nat.lt_succ_self k⟩, .leaf true ⟨k - 1, by omega⟩} :
          Set (TkVertex (k + 1))) := by
  have hkm1 : k - 1 < k + 1 - 1 := by omega
  ext w; simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hnot; cases w with
    | spine b j =>
      have hj : j.val = k := by by_contra hlt; exact hnot ⟨.spine b ⟨j.val, by omega⟩, rfl⟩
      cases b <;> simp [show j = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hj]
    | leaf b j =>
      have hj : j.val = k - 1 := by
        by_contra hlt; have := j.isLt; exact hnot ⟨.leaf b ⟨j.val, by omega⟩, rfl⟩
      cases b <;> simp [show j = ⟨k - 1, hkm1⟩ from Fin.ext hj]
  · rintro (rfl | rfl | rfl | rfl) ⟨u, hu⟩ <;>
      (cases u <;> simp only [tkLift_spine, tkLift_leaf, TkVertex.spine.injEq,
        TkVertex.leaf.injEq, Fin.ext_iff, reduceCtorEq] at hu; omega)

/-- On each side `b`, the diametrical endpoint `.spine b ⟨k - 1, _⟩` of $T_k$ together with its
two new leaves `.spine b k` and `.leaf b (k - 1)` in $T_{k+1}$ induces a copy of $P_3$. -/
def tkAttachP3Iso {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (treeTk (k + 1)).induce
      ({tkLift k (.spine b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩),
        .spine b ⟨k, Nat.lt_succ_self k⟩,
        .leaf b ⟨k - 1, by omega⟩} : Set (TkVertex (k + 1))) ≃g pathGraph 3 where
  toEquiv :=
    { toFun := fun x ↦ match x.1 with
        | .spine _ l => if l.val = k then 0 else 1 | .leaf _ _ => 2
      invFun := fun
        | ⟨0, _⟩ => ⟨.spine b ⟨k, Nat.lt_succ_self k⟩, by simp⟩
        | ⟨1, _⟩ => ⟨tkLift k (.spine b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩), by simp⟩
        | ⟨2, _⟩ => ⟨.leaf b ⟨k - 1, by omega⟩, by simp⟩
      left_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · simp only [tkLift_spine]; split_ifs with h <;> [omega; rfl]
        · simp
        · rfl
      right_inv := fun i ↦ by fin_cases i <;> simp [show k - 1 ≠ k by omega] }
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk] <;>
      simp [pathGraph_adj, show k - 1 ≠ k by omega] <;> omega

end TreeTkConstruction

/-! ### 3. Lemma 3.1 (`Tklemma`) and Ambient-Graph Center Forcing -/

section TkUniqueness

private def tkSubtree {k : ℕ} {V : Type*} (ι : TkVertex k → V) (b : Bool) (m : ℕ) : Set V :=
  {x : V | ∃ j : Fin k, m ≤ j.val ∧ x = ι (.spine b j)} ∪
    {x : V | ∃ j : Fin (k - 1), m ≤ j.val ∧ x = ι (.leaf b j)}

private lemma mem_tkSubtree_mono {k : ℕ} {V : Type*} {ι : TkVertex k → V} {b : Bool}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : tkSubtree ι b m₂ ⊆ tkSubtree ι b m₁ := by
  rintro x (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;>
    [exact Or.inl ⟨j, hle.trans hj, rfl⟩; exact Or.inr ⟨j, hle.trans hj, rfl⟩]

private lemma tkSubtree_exit_eq {k : ℕ} (hk : 2 ≤ k) {V : Type*} {G : SimpleGraph V}
    {ι : TkVertex k → V}
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    {b : Bool} {m : ℕ} (hm : m + 1 < k) {x y : V}
    (hx : x ∈ tkSubtree ι b (m + 1)) (hxy : G.Adj x y) (hy : y ∉ tkSubtree ι b (m + 1)) :
    y = ι (.spine b ⟨m, by omega⟩) := by
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hne0 : ∀ b₀ : Bool, TkVertex.spine b j ≠ .spine b₀ ⟨0, by omega⟩ := fun _ h ↦ by
      have := Fin.ext_iff.mp (TkVertex.spine.inj h).2; dsimp at this; omega
    obtain ⟨v, hv, rfl⟩ : y ∈ ι '' (treeTk k).neighborSet (.spine b j) := by
      rw [← hnb (.spine b j) (hne0 false) (hne0 true)]; exact hxy
    change (treeTk k).Adj (.spine b j) v at hv
    cases v with
    | spine _ j' =>
      simp only [treeTk_adj_spine_spine] at hv
      rcases hv with ⟨_, h1, _⟩ | ⟨rfl, h1 | h2⟩
      · omega
      · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hy
      · by_cases hlt : m + 1 < j.val
        · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hy
        · rw [show j' = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)]
    | leaf _ j' =>
      simp only [treeTk_adj_spine_leaf] at hv
      exact absurd (Or.inr ⟨j', by omega, hv.1 ▸ rfl⟩) hy
  · have hymem : y ∈ ι '' (treeTk k).neighborSet (.leaf b j) := by
      rw [← hnb (.leaf b j) (by simp) (by simp)]; exact hxy
    rw [neighborSet_treeTk_leaf, Set.image_singleton, Set.mem_singleton_iff] at hymem
    subst hymem; exact absurd (Or.inl ⟨⟨j.val, by omega⟩, hj, rfl⟩) hy

private lemma add_edist_spine_zero_le_edist_spine {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    {G : SimpleGraph V} {ι : TkVertex k → V} (hinj : Function.Injective ι)
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    (b : Bool) (m : ℕ) (hm : m < k) {z : V} (hz : z ∉ tkSubtree ι b 1) :
    (m : ℕ∞) + G.edist (ι (.spine b ⟨0, by omega⟩)) z ≤ G.edist (ι (.spine b ⟨m, hm⟩)) z := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_lt hm
    refine le_iInf fun p ↦ ?_
    obtain ⟨d, hdmem, hdx, hdy⟩ := p.exists_boundary_dart (tkSubtree ι b (m + 1))
      (Or.inl ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩) (fun h ↦ hz (mem_tkSubtree_mono (by omega) h))
    have hsupp : ι (.spine b ⟨m, hm'⟩) ∈ p.support := by
      rw [← tkSubtree_exit_eq hk hnb hm hdx d.adj hdy]
      exact p.dart_snd_mem_support_of_mem_darts hdmem
    let p₁ := p.takeUntil (ι (.spine b ⟨m, hm'⟩)) hsupp
    let p₂ := p.dropUntil (ι (.spine b ⟨m, hm'⟩)) hsupp
    have hne : ι (.spine b ⟨m + 1, hm⟩) ≠ ι (.spine b ⟨m, hm'⟩) := fun heq ↦ by
      have := Fin.ext_iff.mp (TkVertex.spine.inj (hinj heq)).2; dsimp at this; omega
    calc ((m + 1 : ℕ) : ℕ∞) + G.edist (ι (.spine b ⟨0, by omega⟩)) z
        = 1 + ((m : ℕ∞) + G.edist (ι (.spine b ⟨0, by omega⟩)) z) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
      _ ≤ 1 + G.edist (ι (.spine b ⟨m, hm'⟩)) z := add_le_add_right (ih hm') 1
      _ ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) :=
          add_le_add (Nat.cast_le.mpr (Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)))
            (edist_le p₂)
      _ = (p.length : ℕ∞) := by
          rw [← Nat.cast_add, ← Walk.length_append, p.take_spec hsupp]

private lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (hnadj : ¬ G.Adj x y) : (2 : ℕ∞) ≤ G.edist x y := by
  by_contra hlt; push Not at hlt
  exact (edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one
    (lt_of_lt_of_eq hlt (by norm_num)))).elim hnadj hne

private lemma two_le_edist_embed_spine_leaf {k : ℕ} (hk : 2 ≤ k) {V : Type*} {G : SimpleGraph V}
    {ι : TkVertex k → V} (hinj : Function.Injective ι)
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    {b : Bool} {j : Fin (k - 1)} {u : TkVertex k}
    (hne_leaf : u ≠ .leaf b j) (hne_supp : u ≠ .spine b ⟨j.val, by omega⟩) :
    (2 : ℕ∞) ≤ G.edist (ι u) (ι (.leaf b j)) := by
  refine two_le_edist_of_ne_of_not_adj (fun h ↦ hne_leaf (hinj h)) fun hadj ↦ ?_
  have hmem : ι u ∈ G.neighborSet (ι (.leaf b j)) := hadj.symm
  rw [hnb (.leaf b j) (by simp) (by simp), neighborSet_treeTk_leaf, Set.image_singleton,
    Set.mem_singleton_iff] at hmem
  exact hne_supp (hinj hmem)

private lemma dominates_prev_of_leaf_and_sibling {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    {G : SimpleGraph V} {f : V → ℕ} {ι : TkVertex k → V} (hinj : Function.Injective ι)
    (hadj : ∀ u w : TkVertex k, (treeTk k).Adj u w → G.Adj (ι u) (ι w))
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    {v : V} {b : Bool} {m : Fin (k - 1)} {sib x : TkVertex k}
    (hsib_ne_l : sib ≠ .leaf b m) (hsib_ne_s : sib ≠ .spine b ⟨m.val, by omega⟩)
    (hdom_l : DominatesVertex G f v (ι (.leaf b m)))
    (hdom_sib : DominatesVertex G f v (ι sib))
    (hx_adj : (treeTk k).Adj x (.spine b ⟨m.val, by omega⟩)) :
    DominatesVertex G f v (ι x) := by
  have hleaf_nb : G.neighborSet (ι (.leaf b m)) = {ι (.spine b ⟨m.val, by omega⟩)} := by
    rw [hnb (.leaf b m) (by simp) (by simp), neighborSet_treeTk_leaf, Set.image_singleton]
  refine dominatesVertex_iff.mpr ⟨(dominatesVertex_iff.mp hdom_l).1, ?_⟩
  by_cases hv_leaf : v = ι (.leaf b m)
  · have h2 : (2 : ℕ∞) ≤ f v := by
      have hd2 := two_le_edist_embed_spine_leaf hk hinj hnb hsib_ne_l hsib_ne_s
      rw [← hv_leaf] at hd2; exact hd2.trans (dominatesVertex_iff.mp hdom_sib).2
    calc G.edist (ι x) v
        ≤ G.edist (ι x) (ι (.spine b ⟨m.val, by omega⟩)) +
            G.edist (ι (.spine b ⟨m.val, by omega⟩)) (ι (.leaf b m)) := by
          simpa [hv_leaf] using SimpleGraph.edist_triangle
      _ = (2 : ℕ∞) := by
          rw [edist_eq_one_iff_adj.mpr (hadj _ _ hx_adj),
            edist_eq_one_iff_adj.mpr (hadj _ _ (by simp))]; norm_num
      _ ≤ f v := h2
  · have hlt : G.edist (ι (.spine b ⟨m.val, by omega⟩)) v < f v :=
      (dominates_support_of_dominates_leaf hleaf_nb hdom_l).2.resolve_left hv_leaf
    calc G.edist (ι x) v
        ≤ G.edist (ι x) (ι (.spine b ⟨m.val, by omega⟩)) +
            G.edist (ι (.spine b ⟨m.val, by omega⟩)) v := SimpleGraph.edist_triangle
      _ = G.edist (ι (.spine b ⟨m.val, by omega⟩)) v + 1 := by
          rw [edist_eq_one_iff_adj.mpr (hadj _ _ hx_adj), add_comm]
      _ ≤ f v := Order.add_one_le_of_lt hlt

private lemma dominates_center_from_tip {k : ℕ} (hk : 2 ≤ k) {V : Type*} {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsEfficientKLimitedBroadcast G k f) {ι : TkVertex k → V}
    (hinj : Function.Injective ι)
    (hadj : ∀ u w : TkVertex k, (treeTk k).Adj u w → G.Adj (ι u) (ι w))
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    (b : Bool) :
    ∃ v : V, DominatesVertex G f v (ι (.spine b ⟨k - 1, by omega⟩)) ∧
      DominatesVertex G f v (ι (.spine false ⟨0, by omega⟩)) := by
  have hk0 : 0 < k := by omega
  have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
  obtain ⟨v, hv_tip, _⟩ := hu (ι (.spine b ⟨k - 1, by omega⟩))
  have hleaf_nb : ∀ j : Fin (k - 1),
      G.neighborSet (ι (.leaf b j)) = {ι (.spine b ⟨j.val, by omega⟩)} := fun j ↦ by
    rw [hnb (.leaf b j) (by simp) (by simp), neighborSet_treeTk_leaf, Set.image_singleton]
  have htip_nb :
      G.neighborSet (ι (.spine b ⟨k - 1, by omega⟩)) = {ι (.spine b ⟨k - 2, by omega⟩)} := by
    have hne : ∀ b₀ : Bool, TkVertex.spine b ⟨k - 1, by omega⟩ ≠ .spine b₀ ⟨0, hk0⟩ := fun _ h ↦ by
      simp only [TkVertex.spine.injEq, Fin.ext_iff] at h; omega
    rw [hnb _ (hne false) (hne true), neighborSet_treeTk_spine_last hk b, Set.image_singleton]
  have hbase := dominates_twin_leaf_of_dominates_leaf hf htip_nb (hleaf_nb ⟨k - 2, by omega⟩) hv_tip
  have hind : ∀ d : ℕ, d ≤ k - 2 →
      DominatesVertex G f v (ι (.spine b ⟨k - 2 - d, by omega⟩)) ∧
      DominatesVertex G f v (ι (.leaf b ⟨k - 2 - d, by omega⟩)) ∧
      DominatesVertex G f v (ι (.spine b ⟨k - 2 - d + 1, by omega⟩)) := by
    intro d hd; induction d with
    | zero =>
      refine ⟨hbase.1, hbase.2, ?_⟩
      convert hv_tip using 2; exact congrArg (TkVertex.spine b) (Fin.ext (by dsimp; omega))
    | succ d ih =>
      obtain ⟨ih_s, ih_l, _⟩ := ih (Nat.le_of_succ_le hd); set j := k - 2 - (d + 1)
      have hdom_l1 : DominatesVertex G f v (ι (.leaf b ⟨j + 1, by omega⟩)) := by
        convert ih_l using 2; exact congrArg (TkVertex.leaf b) (Fin.ext (by dsimp; omega))
      have hdom_s := dominates_prev_of_leaf_and_sibling hk hinj hadj hnb
        (m := ⟨j + 1, by omega⟩) (sib := .spine b ⟨k - 2 - d + 1, by omega⟩)
        (x := .spine b ⟨j, by omega⟩) (by simp)
        (fun h ↦ by simp only [TkVertex.spine.injEq, Fin.ext_iff] at h; omega)
        hdom_l1 ‹_› (by simp)
      obtain ⟨v', hv', _⟩ := hu (ι (.leaf b ⟨j, by omega⟩))
      have hv's := (dominates_support_of_dominates_leaf (hleaf_nb ⟨j, by omega⟩) hv').1
      refine ⟨hdom_s, ((hu (ι (.spine b ⟨j, by omega⟩))).unique hv's hdom_s) ▸ hv', ?_⟩
      convert ih_s using 2; exact congrArg (TkVertex.spine b) (Fin.ext (by dsimp; omega))
  obtain ⟨hdom_s0, hdom_l0, hdom_s1⟩ := hind (k - 2) le_rfl
  rw [show (⟨k - 2 - (k - 2), by omega⟩ : Fin k) = ⟨0, hk0⟩ from Fin.ext (by dsimp; omega)]
    at hdom_s0
  rw [show (⟨k - 2 - (k - 2), by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ from
    Fin.ext (by dsimp; omega)] at hdom_l0
  rw [show (⟨k - 2 - (k - 2) + 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ from
    Fin.ext (by dsimp; omega)] at hdom_s1
  cases b
  · exact ⟨v, hv_tip, hdom_s0⟩
  · exact ⟨v, hv_tip, dominates_prev_of_leaf_and_sibling hk hinj hadj hnb
      (sib := .spine true ⟨1, by omega⟩) (x := .spine false ⟨0, hk0⟩) (by simp)
      (fun h ↦ by simp only [TkVertex.spine.injEq, Fin.ext_iff] at h; omega)
      hdom_l0 hdom_s1 (by simp)⟩

/-- **Ambient-graph center-forcing theorem for $T_k$ ($k \ge 2$)**: if `ι : TkVertex k → V`
injectively embeds $T_k$ into any graph `G` such that non-central vertices of $T_k$ have no
external neighbors and no external vertex is adjacent to both central vertices, then in every
$k$-ELDB `f` of `G`, one center has weight `k`, the other center and all other $T_k$-vertices have
weight `0`, and every $T_k$-vertex is dominated solely by a center. -/
theorem treeTk_embed_centers_forced {k : ℕ} (hk : 2 ≤ k) {V : Type*} {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsEfficientKLimitedBroadcast G k f) {ι : TkVertex k → V}
    (hinj : Function.Injective ι)
    (hadj : ∀ u w : TkVertex k, (treeTk k).Adj u w → G.Adj (ι u) (ι w))
    (hnb : ∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ →
        G.neighborSet (ι u) = ι '' (treeTk k).neighborSet u)
    (hno_common : ∀ v : V, v ∉ Set.range ι →
      ¬ (G.Adj v (ι (.spine false ⟨0, by omega⟩)) ∧ G.Adj v (ι (.spine true ⟨0, by omega⟩)))) :
    ((f (ι (.spine false ⟨0, by omega⟩)) = k ∧ f (ι (.spine true ⟨0, by omega⟩)) = 0) ∨
     (f (ι (.spine false ⟨0, by omega⟩)) = 0 ∧ f (ι (.spine true ⟨0, by omega⟩)) = k)) ∧
    (∀ u : TkVertex k,
      u ≠ .spine false ⟨0, by omega⟩ → u ≠ .spine true ⟨0, by omega⟩ → f (ι u) = 0) ∧
    (∀ u : TkVertex k, ∀ v : V, DominatesVertex G f v (ι u) →
      v = ι (.spine false ⟨0, by omega⟩) ∨ v = ι (.spine true ⟨0, by omega⟩)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hb_le, hu⟩ := isEfficientKLimitedBroadcast_iff.mp hf
  obtain ⟨vf, hvf_tip, hvf_c0⟩ := dominates_center_from_tip hk hf hinj hadj hnb false
  obtain ⟨vt, hvt_tip, hvt_c0⟩ := dominates_center_from_tip hk hf hinj hadj hnb true
  have hveq : vf = vt := (hu (ι (.spine false ⟨0, by omega⟩))).unique hvf_c0 hvt_c0
  subst hveq
  have hadj_of_sum : ∀ {b : Bool} {z : V},
      z ≠ ι (.spine b ⟨0, by omega⟩) → z ∉ tkSubtree ι b 1 →
        DominatesVertex G f z (ι (.spine b ⟨k - 1, by omega⟩)) →
        G.Adj (ι (.spine b ⟨0, by omega⟩)) z := fun {b z} hne hnot htip ↦ by
    have hsum : ((k - 1 : ℕ) : ℕ∞) + G.edist (ι (.spine b ⟨0, by omega⟩)) z ≤ k :=
      (add_edist_spine_zero_le_edist_spine hk hinj hnb b (k - 1) (by omega) hnot).trans <|
        (dominatesVertex_iff.mp htip).2.trans (Nat.cast_le.mpr (hb_le z))
    have hle1 : G.edist (ι (.spine b ⟨0, by omega⟩)) z ≤ 1 := by
      cases hd : G.edist (ι (.spine b ⟨0, by omega⟩)) z with
      | top => rw [hd] at hsum; simp at hsum
      | coe n => rw [hd] at hsum; have hn : (k - 1) + n ≤ k := by exact_mod_cast hsum
                 norm_cast; omega
    exact (edist_le_one_iff_adj_or_eq.mp hle1).resolve_right hne.symm
  have hcenter : ∃ b₀ : Bool, f (ι (.spine b₀ ⟨0, by omega⟩)) = k := by
    by_cases hmem : vf ∈ Set.range ι
    · obtain ⟨u, rfl⟩ := hmem
      have hnot : ι u ∉ tkSubtree ι (!u.side) 1 := by
        rintro (⟨j, _, heq⟩ | ⟨j, _, heq⟩) <;>
          have := congrArg TkVertex.side (hinj heq) <;> simp at this
      have htip_opp : DominatesVertex G f (ι u) (ι (.spine (!u.side) ⟨k - 1, by omega⟩)) := by
        cases hside : u.side <;> [exact hvt_tip; exact hvf_tip]
      have hne_opp : u ≠ .spine (!u.side) ⟨0, by omega⟩ :=
        fun h ↦ by have := congrArg TkVertex.side h; simp at this
      have hadj_opp := hadj_of_sum (fun h ↦ hne_opp (hinj h)) hnot htip_opp
      have hu_eq : u = .spine u.side ⟨0, by omega⟩ := by
        by_contra hu_ne
        have hmem' : ι (.spine (!u.side) ⟨0, by omega⟩) ∈ ι '' (treeTk k).neighborSet u := by
          cases hside : u.side
          · rw [← hnb u (by simpa [hside] using hu_ne) (by simpa [hside] using hne_opp)]
            simpa [hside] using hadj_opp.symm
          · rw [← hnb u (by simpa [hside] using hne_opp) (by simpa [hside] using hu_ne)]
            simpa [hside] using hadj_opp.symm
        rcases hmem' with ⟨w, hw, heq⟩; rw [hinj heq] at hw
        change (treeTk k).Adj u (.spine (!u.side) ⟨0, by omega⟩) at hw
        cases u with
        | spine b j =>
          simp only [TkVertex.side_spine, treeTk_adj_spine_spine] at hw
          rcases hw with ⟨_, h1, _⟩ | ⟨hb, _⟩
          · exact hu_ne (congrArg (TkVertex.spine b) (Fin.ext (by dsimp; exact h1)))
          · exact absurd hb (by cases b <;> simp)
        | leaf b j => simp at hw
      refine ⟨u.side, le_antisymm (hb_le _) ?_⟩
      have hlb := add_edist_spine_zero_le_edist_spine hk hinj hnb (!u.side) (k - 1) (by omega) hnot
      rw [edist_eq_one_iff_adj.mpr hadj_opp] at hlb
      have hle : (k : ℕ∞) ≤ f (ι u) :=
        (by norm_cast; omega : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1).le.trans
          (hlb.trans (dominatesVertex_iff.mp htip_opp).2)
      rw [← hu_eq]; exact_mod_cast hle
    · have hadj_both : ∀ b : Bool, G.Adj vf (ι (.spine b ⟨0, by omega⟩)) := fun b ↦
        (hadj_of_sum (fun heq ↦ hmem ⟨_, heq.symm⟩)
          (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> exact hmem ⟨_, rfl⟩)
          (by cases b <;> [exact hvf_tip; exact hvt_tip])).symm
      exact absurd ⟨hadj_both false, hadj_both true⟩ (hno_common vf hmem)
  obtain ⟨b₀, hb₀⟩ := hcenter
  have hdom_all : ∀ u : TkVertex k, DominatesVertex G f (ι (.spine b₀ ⟨0, by omega⟩)) (ι u) :=
    fun u ↦ dominatesVertex_iff.mpr ⟨by rw [hb₀]; omega, by
      have hgraph := Hom.edist_le ⟨ι, @hadj⟩ u (.spine b₀ ⟨0, by omega⟩)
      rw [SimpleGraph.edist_comm (u := u)] at hgraph
      exact hgraph.trans ((edist_treeTk_spine_zero_le hk1 b₀ u).trans (by rw [hb₀]))⟩
  have huniq : ∀ u : TkVertex k, ∀ v : V, DominatesVertex G f v (ι u) →
      v = ι (.spine b₀ ⟨0, by omega⟩) := fun u v hv ↦ (hu (ι u)).unique hv (hdom_all u)
  have hzero : ∀ u : TkVertex k, u ≠ .spine b₀ ⟨0, by omega⟩ → f (ι u) = 0 := fun u hne ↦ by
    by_contra hpos
    exact hne (hinj (huniq u (ι u) (dominatesVertex_self (Nat.pos_of_ne_zero hpos))))
  refine ⟨?_, fun u hf0 ht0 ↦ ?_, fun u v hv ↦ ?_⟩
  · cases b₀
    · exact Or.inl ⟨hb₀, hzero (.spine true ⟨0, by omega⟩) (by simp)⟩
    · exact Or.inr ⟨hzero (.spine false ⟨0, by omega⟩) (by simp), hb₀⟩
  · cases b₀ <;> [exact hzero u hf0; exact hzero u ht0]
  · cases b₀ <;> [exact Or.inl (huniq u v hv); exact Or.inr (huniq u v hv)]

/-- **Lemma 3.1 (`Tklemma`, `m.tex:588-595`)**: for $k \ge 1$, the bicentral tree $T_k$ has
exactly two $k$-ELDBs, namely assigning weight `k` to either central vertex `.spine false 0` or
`.spine true 0` and `0` everywhere else. -/
theorem isEfficientKLimitedBroadcast_treeTk_iff {k : ℕ} (hk : 1 ≤ k) (f : TkVertex k → ℕ) :
    IsEfficientKLimitedBroadcast (treeTk k) k f ↔
      (f = fun v ↦ if v = .spine false ⟨0, hk⟩ then k else 0) ∨
      (f = fun v ↦ if v = .spine true ⟨0, hk⟩ then k else 0) := by
  constructor
  · intro hf
    by_cases hk2 : 2 ≤ k
    · obtain ⟨hc, hzero, _⟩ := treeTk_embed_centers_forced hk2 hf Function.injective_id
        (fun _ _ h ↦ h) (fun _ _ _ ↦ by simp) (fun v hv ↦ False.elim (hv ⟨v, rfl⟩))
      have mk_eq : ∀ b₀ : Bool, f (.spine b₀ ⟨0, hk⟩) = k → f (.spine (!b₀) ⟨0, hk⟩) = 0 →
          f = fun v ↦ if v = .spine b₀ ⟨0, hk⟩ then k else 0 := fun b₀ h1 h2 ↦ funext fun v ↦ by
        by_cases hv : v = .spine b₀ ⟨0, hk⟩
        · subst hv; simpa using h1
        · by_cases hvo : v = .spine (!b₀) ⟨0, hk⟩
          · subst hvo; simpa [hv] using h2
          · cases b₀ <;> [simpa [hv] using hzero v hv hvo; simpa [hv] using hzero v hvo hv]
      rcases hc with ⟨hf0, ht0⟩ | ⟨hf0, ht0⟩
      · exact Or.inl (mk_eq false hf0 ht0)
      · exact Or.inr (mk_eq true ht0 hf0)
    · have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨hb1, hu1⟩ := isEfficientKLimitedBroadcast_iff.mp hf
      have hnot_both : ¬ (1 ≤ f (.spine false 0) ∧ 1 ≤ f (.spine true 0)) := by
        rintro ⟨hf0, ht0⟩
        have hdom2 := dominatesVertex_iff.mpr ⟨ht0, by
          rw [edist_eq_one_iff_adj.mpr (by simp : (treeTk 1).Adj (.spine false 0) (.spine true 0))]
          exact_mod_cast ht0⟩
        have heq := (hu1 (.spine false 0)).unique (dominatesVertex_self hf0) hdom2; simp at heq
      obtain ⟨v, hv, _⟩ := hu1 (.spine false 0)
      have hv1 := (dominatesVertex_iff.mp hv).1
      cases v with
      | spine b j =>
        fin_cases j
        have hfb : f (.spine b 0) = 1 := le_antisymm (hb1 _) hv1
        have hother : f (.spine (!b) 0) = 0 := by
          by_contra hpos; have hpos' : 1 ≤ f (.spine (!b) 0) := Nat.pos_of_ne_zero hpos
          cases b <;> [exact hnot_both ⟨by simpa using hv1, by simpa using hpos'⟩;
            exact hnot_both ⟨by simpa using hpos', by simpa using hv1⟩]
        have hf_eq : f = fun w ↦ if w = .spine b 0 then 1 else 0 := funext fun w ↦ by
          cases w with
          | spine b' j' =>
            fin_cases j'; rcases eq_or_ne b' b with rfl | hne
            · simpa using hfb
            · have : b' = !b := by cases b <;> cases b' <;> simp_all
              subst this; simpa [hne] using hother
          | leaf _ j' => exact Fin.elim0 j'
        cases b <;> [exact Or.inl hf_eq; exact Or.inr hf_eq]
      | leaf _ j => exact Fin.elim0 j
  · rintro (rfl | rfl) <;> exact isEfficientKLimitedBroadcast_treeTk_spine_zero hk _

/-- For $k \ge 1$, $\mathrm{mcr}(T_k) = k$. -/
theorem mcr_treeTk {k : ℕ} (hk : 1 ≤ k) : mcr (treeTk k) = k := by
  have hex : IsKEfficientlyDominatable (treeTk k) k :=
    isKEfficientlyDominatable_iff.mpr ⟨_, isEfficientKLimitedBroadcast_treeTk_spine_zero hk false⟩
  refine le_antisymm (mcr_le_of_isKEfficientlyDominatable hex) ?_
  by_contra hlt; have hmcr_lt : mcr (treeTk k) < k := Nat.lt_of_not_ge hlt
  obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp (isKEfficientlyDominatable_mcr ⟨k, hex⟩)
  have hb := (isEfficientKLimitedBroadcast_iff.mp hf).1
  rcases (isEfficientKLimitedBroadcast_treeTk_iff hk f).mp (hf.mono hmcr_lt.le) with rfl | rfl
  · have hle := hb (.spine false ⟨0, hk⟩); simp at hle; omega
  · have hle := hb (.spine true ⟨0, hk⟩); simp at hle; omega

/-- For $k \ge 1$, $\gamma_{ebk}(T_k) = k$. -/
theorem gammaEB_treeTk {k : ℕ} (hk : 1 ≤ k) : gammaEB (treeTk k) k = k := by
  have hex : IsKEfficientlyDominatable (treeTk k) k :=
    isKEfficientlyDominatable_iff.mpr ⟨_, isEfficientKLimitedBroadcast_treeTk_spine_zero hk false⟩
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB hex
  rw [← hcost, broadcastCost_def]
  rcases (isEfficientKLimitedBroadcast_treeTk_iff hk f).mp hf with rfl | rfl <;> simp

end TkUniqueness

end Papers.arxiv_2502_04087
