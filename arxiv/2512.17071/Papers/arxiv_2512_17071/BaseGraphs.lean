module

public import PaperLib.Combinatorics.Graphing.EdgeColoring
public import PaperLib.Combinatorics.Graphing.Schreier
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2512_17071.SurgeryColorComb

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Explicit Finite Base Graphs for Kun–Tóth (`arXiv:2512.17071`)

Constructs the explicit finite starting graphs `G₁` (indexed at `n = 0` in 0-based `ℕ`) for all
four main theorems of Kun–Tóth (`arXiv:2512.17071`):
1. `baseFlowGraph d k` and `baseFlowCirc d k` (`d ≥ 3`, `k : ℕ`) for `thm:finitely_many_circ`:
   connected non-bipartite `d`-regular graph with `k` pairwise orthogonal integer-valued unit-norm
   circulations.
2. `baseBalancedGraph d` and `baseBalancedOrient d` (`d ≥ 2`) for `thm:balanced_orientation`:
   connected non-bipartite `2d`-regular graph `K_{2d+1}` with an explicit balanced orientation.
3. `baseSchreierGraph d` and `baseSchreierFlow d` (`d ≥ 2`) for `thm:Schreier_graphing`:
   connected non-bipartite `2d`-regular graph `K_{2d+1}` with an explicit `d`-label Schreier
   decoration.
4. `baseColorGraph d`, `baseColorBicol d`, and `baseColorEdgeCol d` (`d ≥ 3`) for
   `thm:perfect_matching`: connected bipartite `d`-regular graph `K_{d,d}` with a proper
   2-coloring and proper `d`-edge coloring.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section FlowBaseGraph

/-- Vertex type of the base graph for `thm:finitely_many_circ`: `R = 6 * d * (d + 1) * (k + 1)^2`
blocks of `K_{d+1} \ {(0, 1)}` arranged in a cycle. -/
abbrev BaseFlowVert (d k : ℕ) : Type :=
  Fin (6 * d * (d + 1) * (k + 1) ^ 2) × Fin (d + 1)

lemma baseFlowVert_nonempty {d : ℕ} (k : ℕ) (hd : 3 ≤ d) : Nonempty (BaseFlowVert d k) :=
  ⟨(⟨0, by positivity⟩, ⟨0, Nat.succ_pos d⟩)⟩

lemma card_baseFlowVert (d k : ℕ) :
    Fintype.card (BaseFlowVert d k) = 6 * d * (d + 1) * (k + 1) ^ 2 * (d + 1) := by
  simp [BaseFlowVert]

theorem baseFlowVert_card_ineq {d k : ℕ} (hd : 3 ≤ d) :
    2 * k < (d - 2) * Fintype.card (BaseFlowVert d k) + 2 := by
  rw [card_baseFlowVert]
  have hd2 : 1 ≤ d - 2 := by omega
  have h1 : 1 ≤ 6 * d * (d + 1) * (d + 1) := Nat.succ_le_of_lt (by positivity)
  have h2 : (k + 1) ^ 2 ≤ 6 * d * (d + 1) * (k + 1) ^ 2 * (d + 1) := by
    calc (k + 1) ^ 2 = (k + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) ^ 2 * (6 * d * (d + 1) * (d + 1)) := Nat.mul_le_mul_left _ h1
      _ = 6 * d * (d + 1) * (k + 1) ^ 2 * (d + 1) := by ring
  have h3 : (k + 1) ^ 2 ≤ (d - 2) * (6 * d * (d + 1) * (k + 1) ^ 2 * (d + 1)) :=
    (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul hd2 h2)
  nlinarith

private lemma baseFlow_R_ge_two {d k : ℕ} (hd : 1 ≤ d) :
    2 ≤ 6 * d * (d + 1) * (k + 1) ^ 2 := by
  have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
  have h2 : 2 ≤ 6 * d * (d + 1) := by nlinarith
  exact (Nat.mul_one 2).symm.trans_le (Nat.mul_le_mul h2 h1)

private lemma fin_val_add_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : Fin N) :
    (r + 1).1 = (r.1 + 1) % N := by
  rw [Fin.val_add, Fin.val_one' (n := N), Nat.mod_eq_of_lt (show 1 < N by omega)]

private lemma fin_add_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : Fin N) :
    r + 1 ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_val_add_one hN] at hv
  have hr := r.isLt
  by_cases htop : r.1 + 1 < N
  · rw [Nat.mod_eq_of_lt htop] at hv; omega
  · rw [show r.1 + 1 = N by omega, Nat.mod_self] at hv; omega

/-- Adjacency predicate for `baseFlowGraph d k`. -/
def baseFlowAdj {d k : ℕ} (u v : BaseFlowVert d k) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬(u.2.1 = 0 ∧ v.2.1 = 1) ∧ ¬(u.2.1 = 1 ∧ v.2.1 = 0)) ∨
  (v.1.1 = (u.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 1 ∧ v.2.1 = 0) ∨
  (u.1.1 = (v.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 0 ∧ v.2.1 = 1)

lemma baseFlowAdj_def {d k : ℕ} (u v : BaseFlowVert d k) :
    baseFlowAdj u v =
      ((u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬(u.2.1 = 0 ∧ v.2.1 = 1) ∧ ¬(u.2.1 = 1 ∧ v.2.1 = 0)) ∨
      (v.1.1 = (u.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 1 ∧ v.2.1 = 0) ∨
      (u.1.1 = (v.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 0 ∧ v.2.1 = 1)) := by
  rfl

instance instDecidableRelBaseFlowAdj (d k : ℕ) :
    DecidableRel (baseFlowAdj (d := d) (k := k)) :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬(u.2.1 = 0 ∧ v.2.1 = 1) ∧ ¬(u.2.1 = 1 ∧ v.2.1 = 0)) ∨
    (v.1.1 = (u.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 1 ∧ v.2.1 = 0) ∨
    (u.1.1 = (v.1.1 + 1) % (6 * d * (d + 1) * (k + 1) ^ 2) ∧ u.2.1 = 0 ∧ v.2.1 = 1)))

/-- Finite connected non-bipartite `d`-regular base graph for `thm:finitely_many_circ`. -/
def baseFlowGraph (d k : ℕ) : SimpleGraph (BaseFlowVert d k) where
  Adj := baseFlowAdj
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, fun ⟨a, b⟩ ↦ h4 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h2 rfl
    all_goals
      rcases eq_or_ne d 0 with rfl | hd0
      · have := u.1.isLt; simp at this
      · have hR := baseFlow_R_ge_two (k := k) (Nat.pos_of_ne_zero hd0)
        let _ : NeZero (6 * d * (d + 1) * (k + 1) ^ 2) := ⟨by omega⟩
        exact fin_add_one_ne_self hR u.1 (Fin.ext (by rw [fin_val_add_one hR]; exact h1.symm))⟩

@[simp] lemma baseFlowGraph_adj (d k : ℕ) (u v : BaseFlowVert d k) :
    (baseFlowGraph d k).Adj u v ↔ baseFlowAdj u v := by rfl

lemma baseFlowGraph_def (d k : ℕ) :
    baseFlowGraph d k =
      { Adj := baseFlowAdj,
        symm := (funext fun u ↦ funext fun v ↦ propext (baseFlowGraph_adj d k u v)) ▸
          (baseFlowGraph d k).symm,
        loopless := (funext fun u ↦ funext fun v ↦ propext (baseFlowGraph_adj d k u v)) ▸
          (baseFlowGraph d k).loopless } := by rfl

instance instDecidableRelBaseFlowGraphAdj (d k : ℕ) :
    DecidableRel (baseFlowGraph d k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (baseFlowAdj u v))

private def baseFlowNeighborTo {d k : ℕ} (hd : 3 ≤ d) (u : BaseFlowVert d k) (i : Fin d) :
    BaseFlowVert d k :=
  let _ : NeZero (6 * d * (d + 1) * (k + 1) ^ 2) := ⟨by positivity⟩
  if u.2.1 = 0 then
    if i.1 = 0 then (u.1 - 1, ⟨1, by omega⟩) else (u.1, ⟨i.1 + 1, by omega⟩)
  else if u.2.1 = 1 then
    if i.1 = 0 then (u.1 + 1, ⟨0, by omega⟩) else (u.1, ⟨i.1 + 1, by omega⟩)
  else (u.1, u.2.succAbove i)

private lemma baseFlowNeighborTo_adj {d k : ℕ} (hd : 3 ≤ d) (u : BaseFlowVert d k) (i : Fin d) :
    (baseFlowGraph d k).Adj u (baseFlowNeighborTo hd u i) := by
  let R := 6 * d * (d + 1) * (k + 1) ^ 2
  have hR : 2 ≤ R := baseFlow_R_ge_two (by omega)
  have hi := i.isLt
  let _ : NeZero R := ⟨by omega⟩
  rw [baseFlowGraph_adj, baseFlowAdj_def]
  dsimp only [baseFlowNeighborTo]
  by_cases ha0 : u.2.1 = 0
  · rw [ite_eq_left ha0]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0]
      refine Or.inr (Or.inr ⟨?_, ha0, rfl⟩)
      have hsub : ((u.1 - 1 + 1 : Fin R)).1 = u.1.1 := by rw [sub_add_cancel]
      rw [fin_val_add_one hR] at hsub
      exact hsub.symm
    · rw [ite_eq_right hi0]
      exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        by dsimp; omega, by dsimp; omega⟩
  · rw [ite_eq_right ha0]
    by_cases ha1 : u.2.1 = 1
    · rw [ite_eq_left ha1]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0]
        exact Or.inr (Or.inl ⟨fin_val_add_one hR u.1, ha1, rfl⟩)
      · rw [ite_eq_right hi0]
        exact Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          by dsimp; omega, by dsimp; omega⟩
    · rw [ite_eq_right ha1]
      refine Or.inl ⟨rfl, (Fin.succAbove_ne u.2 i).symm, ?_, ?_⟩
      · intro ⟨h0, _⟩; omega
      · intro ⟨h1, _⟩; omega

private def baseFlowNeighborFrom {d k : ℕ} (hd : 3 ≤ d) (u v : BaseFlowVert d k) : Fin d :=
  if u.2.1 = 0 then
    if v.1 = u.1 then ⟨v.2.1 - 1, by have := v.2.isLt; omega⟩ else ⟨0, by omega⟩
  else if u.2.1 = 1 then
    if v.1 = u.1 then ⟨v.2.1 - 1, by have := v.2.isLt; omega⟩ else ⟨0, by omega⟩
  else if hlt : v.2.1 < u.2.1 then ⟨v.2.1, by have := u.2.isLt; omega⟩
  else ⟨v.2.1 - 1, by have := v.2.isLt; omega⟩

private def baseFlowNeighborEquiv {d k : ℕ} (hd : 3 ≤ d) (u : BaseFlowVert d k) :
    Fin d ≃ (baseFlowGraph d k).neighborSet u where
  toFun i := ⟨baseFlowNeighborTo hd u i, baseFlowNeighborTo_adj hd u i⟩
  invFun v := baseFlowNeighborFrom hd u v.1
  left_inv i := by
    let R := 6 * d * (d + 1) * (k + 1) ^ 2
    have hR : 2 ≤ R := baseFlow_R_ge_two (by omega)
    have hi := i.isLt
    let _ : NeZero R := ⟨by omega⟩
    change baseFlowNeighborFrom hd u (baseFlowNeighborTo hd u i) = i
    dsimp only [baseFlowNeighborFrom, baseFlowNeighborTo]
    by_cases ha0 : u.2.1 = 0
    · rw [ite_eq_left ha0, ite_eq_left ha0]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0]
        have hne : u.1 - 1 ≠ u.1 := fun h ↦
          fin_add_one_ne_self hR u.1 (by conv_lhs => rw [← h]; exact sub_add_cancel u.1 1)
        rw [ite_eq_right hne]; exact Fin.ext hi0.symm
      · rw [ite_eq_right hi0, ite_eq_left rfl]; exact Fin.ext rfl
    · rw [ite_eq_right ha0, ite_eq_right ha0]
      by_cases ha1 : u.2.1 = 1
      · rw [ite_eq_left ha1, ite_eq_left ha1]
        by_cases hi0 : i.1 = 0
        · rw [ite_eq_left hi0, ite_eq_right (fin_add_one_ne_self hR u.1)]
          exact Fin.ext hi0.symm
        · rw [ite_eq_right hi0, ite_eq_left rfl]; exact Fin.ext rfl
      · rw [ite_eq_right ha1, ite_eq_right ha1]
        by_cases hlt : i.castSucc < u.2
        · have hs : (u.2.succAbove i).1 = i.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
          have hlt' : (u.2.succAbove i).1 < u.2.1 := by rw [hs]; exact hlt
          simp only [hlt', ↓reduceDIte]; exact Fin.ext hs
        · have hs : (u.2.succAbove i).1 = i.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]; rfl
          have hge : ¬(u.2.succAbove i).1 < u.2.1 := by
            have : u.2.1 ≤ i.1 := le_of_not_gt hlt; omega
          simp only [hge, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv v := by
    let R := 6 * d * (d + 1) * (k + 1) ^ 2
    have hR : 2 ≤ R := baseFlow_R_ge_two (by omega)
    let _ : NeZero R := ⟨by omega⟩
    have hadj : (baseFlowGraph d k).Adj u v.1 := v.2
    rw [baseFlowGraph_adj, baseFlowAdj_def] at hadj
    ext1
    dsimp only [baseFlowNeighborFrom, baseFlowNeighborTo]
    by_cases ha0 : u.2.1 = 0
    · rw [ite_eq_left ha0, ite_eq_left ha0]
      by_cases hv : v.1.1 = u.1
      · rw [ite_eq_left hv]
        rcases hadj with ⟨_, hne, h01, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv0 : v.1.2.1 ≠ 0 := fun h ↦ hne (Fin.ext (by omega))
          have hv1 : v.1.2.1 ≠ 1 := fun h ↦ h01 ⟨ha0, h⟩
          rw [ite_eq_right (show v.1.2.1 - 1 ≠ 0 by omega)]
          exact Prod.ext hv.symm (Fin.ext (by dsimp; omega))
        · exfalso; apply fin_add_one_ne_self hR u.1
          ext; rw [fin_val_add_one hR, ← h1, hv]
        · exfalso; apply fin_add_one_ne_self hR u.1
          ext; rw [fin_val_add_one hR, hv] at *; exact h1.symm
      · rw [ite_eq_right hv, ite_eq_left rfl]
        rcases hadj with ⟨h1, _⟩ | ⟨_, ha1, _⟩ | ⟨h1, _, hb1⟩
        · exact absurd h1.symm hv
        · omega
        · have hv1 : v.1.1 + 1 = u.1 := Fin.ext (by rw [fin_val_add_one hR, ← h1])
          exact Prod.ext (eq_sub_of_add_eq hv1).symm (Fin.ext hb1.symm)
    · rw [ite_eq_right ha0, ite_eq_right ha0]
      by_cases ha1 : u.2.1 = 1
      · rw [ite_eq_left ha1, ite_eq_left ha1]
        by_cases hv : v.1.1 = u.1
        · rw [ite_eq_left hv]
          rcases hadj with ⟨_, hne, _, h10⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · have hv1 : v.1.2.1 ≠ 1 := fun h ↦ hne (Fin.ext (by omega))
            have hv0 : v.1.2.1 ≠ 0 := fun h ↦ h10 ⟨ha1, h⟩
            rw [ite_eq_right (show v.1.2.1 - 1 ≠ 0 by omega)]
            exact Prod.ext hv.symm (Fin.ext (by dsimp; omega))
          · exfalso; apply fin_add_one_ne_self hR u.1
            ext; rw [fin_val_add_one hR, ← h1, hv]
          · exfalso; apply fin_add_one_ne_self hR u.1
            ext; rw [fin_val_add_one hR, hv] at *; exact h1.symm
        · rw [ite_eq_right hv, ite_eq_left rfl]
          rcases hadj with ⟨h1, _⟩ | ⟨h1, _, hb0⟩ | ⟨_, ha0', _⟩
          · exact absurd h1.symm hv
          · have hu1 : u.1 + 1 = v.1.1 := Fin.ext (by rw [fin_val_add_one hR, ← h1])
            exact Prod.ext hu1 (Fin.ext hb0.symm)
          · omega
      · rw [ite_eq_right ha1, ite_eq_right ha1]
        rcases hadj with ⟨h1, hne, _⟩ | ⟨_, ha1', _⟩ | ⟨_, ha0', _⟩
        · refine Prod.ext h1 ?_
          by_cases hlt : v.1.2.1 < u.2.1
          · simp only [hlt, ↓reduceDIte]
            exact Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl)
          · simp only [hlt, ↓reduceDIte]
            have hne' : u.2.1 ≠ v.1.2.1 := fun h ↦ hne (Fin.ext h)
            have hle : u.2 ≤ (⟨v.1.2.1 - 1, by have := v.1.2.isLt; omega⟩ : Fin d).castSucc := by
              change u.2.1 ≤ v.1.2.1 - 1; omega
            ext; rw [Fin.succAbove_of_le_castSucc _ _ hle]; dsimp; omega
        · omega
        · omega

theorem baseFlowGraph_degree {d k : ℕ} (hd : 3 ≤ d) (u : BaseFlowVert d k) :
    (baseFlowGraph d k).degree u = d := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (baseFlowNeighborEquiv hd u), Fintype.card_fin]

theorem baseFlowGraph_ncard_neighborSet {d k : ℕ} (hd : 3 ≤ d) (u : BaseFlowVert d k) :
    ((baseFlowGraph d k).neighborSet u).ncard = d := by
  rw [SimpleGraph.ncard_neighborSet, baseFlowGraph_degree hd u]

theorem baseFlowGraph_connected {d k : ℕ} (hd : 3 ≤ d) : (baseFlowGraph d k).Connected := by
  let R := 6 * d * (d + 1) * (k + 1) ^ 2
  have hR2 : 2 ≤ R := baseFlow_R_ge_two (by omega)
  have hR : 0 < R := by omega
  let _ : NeZero R := ⟨hR.ne'⟩
  have hblock : ∀ (r : Fin R) (a : Fin (d + 1)),
      (baseFlowGraph d k).Reachable (r, ⟨2, by omega⟩) (r, a) := by
    intro r a
    by_cases ha : a = ⟨2, by omega⟩
    · subst ha; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [baseFlowGraph_adj, baseFlowAdj_def]
      exact Or.inl ⟨rfl, fun h ↦ ha h.symm, by dsimp; omega, by dsimp; omega⟩
  have hstep : ∀ (r : Fin R),
      (baseFlowGraph d k).Reachable (r, ⟨0, by omega⟩) (r + 1, ⟨0, by omega⟩) := by
    intro r
    refine (hblock r ⟨0, by omega⟩).symm.trans ((hblock r ⟨1, by omega⟩).trans ?_)
    refine SimpleGraph.Adj.reachable ?_
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    exact Or.inr (Or.inl ⟨fin_val_add_one hR2 r, rfl, rfl⟩)
  have hchain : ∀ m : ℕ, (baseFlowGraph d k).Reachable
      (⟨0, hR⟩, ⟨0, by omega⟩) (⟨m % R, Nat.mod_lt m hR⟩, ⟨0, by omega⟩) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have heq : (⟨m % R, Nat.mod_lt m hR⟩ : Fin R) + 1 = ⟨(m + 1) % R, Nat.mod_lt _ hR⟩ := by
        ext; rw [fin_val_add_one hR2, Nat.mod_add_mod]
      rw [← heq]; exact hstep _
  have hroot : ∀ u : BaseFlowVert d k,
      (baseFlowGraph d k).Reachable (⟨0, hR⟩, ⟨0, by omega⟩) u := by
    rintro ⟨r, a⟩
    have hr : (⟨r.1 % R, Nat.mod_lt r.1 hR⟩ : Fin R) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have h0r : (baseFlowGraph d k).Reachable (⟨0, hR⟩, ⟨0, by omega⟩) (r, ⟨0, by omega⟩) := by
      have hc := hchain r.1
      rwa [hr] at hc
    exact h0r.trans ((hblock r ⟨0, by omega⟩).symm.trans (hblock r a))
  exact ⟨fun u v ↦ (hroot u).symm.trans (hroot v)⟩

theorem not_isBipartiteGraph_baseFlowGraph {d k : ℕ} (hd : 3 ≤ d) :
    ¬ IsBipartiteGraph (baseFlowGraph d k) := by
  have hR : 0 < 6 * d * (d + 1) * (k + 1) ^ 2 := by positivity
  let r0 : Fin (6 * d * (d + 1) * (k + 1) ^ 2) := ⟨0, hR⟩
  let v0 : BaseFlowVert d k := (r0, ⟨0, by omega⟩)
  let v2 : BaseFlowVert d k := (r0, ⟨2, by omega⟩)
  let v3 : BaseFlowVert d k := (r0, ⟨3, by omega⟩)
  have h02 : (baseFlowGraph d k).Adj v0 v2 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v2] at *; omega, ?_, ?_⟩
      <;> (dsimp [v0, v2]; omega)
  have h23 : (baseFlowGraph d k).Adj v2 v3 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; dsimp [v2, v3] at *; omega, ?_, ?_⟩
      <;> (dsimp [v2, v3]; omega)
  have h30 : (baseFlowGraph d k).Adj v3 v0 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun h ↦ by have := congrArg Fin.val h; dsimp [v3, v0] at *; omega, ?_, ?_⟩
      <;> (dsimp [v3, v0]; omega)
  let w : (baseFlowGraph d k).Walk v0 v0 :=
    SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h30 .nil))
  exact not_isBipartiteGraph_of_oddWalk w ⟨1, rfl⟩

/-- `k` pairwise orthogonal integer-valued unit-norm circulations on `baseFlowGraph d k`. -/
def baseFlowCirc (d k : ℕ) (i : Fin k) (e : BaseFlowVert d k × BaseFlowVert d k) : ℚ :=
  let R := 6 * d * (d + 1) * (k + 1) ^ 2
  let c : ℚ := ((d * (d + 1) * (k + 1) : ℕ) : ℚ)
  let ri : Fin R := ⟨i.1 % R, Nat.mod_lt _ (Fin.pos e.1.1)⟩
  let v0 : BaseFlowVert d k := (ri, ⟨0, Nat.succ_pos d⟩)
  let v2 : BaseFlowVert d k := (ri, ⟨2 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)
  let v3 : BaseFlowVert d k := (ri, ⟨3 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)
  if e = (v0, v2) ∨ e = (v2, v3) ∨ e = (v3, v0) then c
  else if e = (v2, v0) ∨ e = (v3, v2) ∨ e = (v0, v3) then -c
  else 0

lemma baseFlowCirc_def (d k : ℕ) (i : Fin k) (e : BaseFlowVert d k × BaseFlowVert d k) :
    baseFlowCirc d k i e =
      let R := 6 * d * (d + 1) * (k + 1) ^ 2
      let c : ℚ := ((d * (d + 1) * (k + 1) : ℕ) : ℚ)
      let ri : Fin R := ⟨i.1 % R, Nat.mod_lt _ (Fin.pos e.1.1)⟩
      let v0 : BaseFlowVert d k := (ri, ⟨0, Nat.succ_pos d⟩)
      let v2 : BaseFlowVert d k := (ri, ⟨2 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)
      let v3 : BaseFlowVert d k := (ri, ⟨3 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)
      if e = (v0, v2) ∨ e = (v2, v3) ∨ e = (v3, v0) then c
      else if e = (v2, v0) ∨ e = (v3, v2) ∨ e = (v0, v3) then -c
      else 0 := by rfl

private lemma baseFlowCirc_block_lt {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) :
    i.1 < 6 * d * (d + 1) * (k + 1) ^ 2 := by
  have hi : i.1 < k := i.isLt
  have hk : k < (k + 1) ^ 2 := by nlinarith
  have hd1 : 1 ≤ 6 * d * (d + 1) := by nlinarith
  exact lt_of_lt_of_le (lt_trans hi hk) (Nat.le_mul_of_pos_left _ hd1)

private def baseFlowV {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) (a : Fin 4) : BaseFlowVert d k :=
  (⟨i.1, baseFlowCirc_block_lt hd i⟩, ⟨a.1, by omega⟩)

private lemma baseFlowCirc_triplet_ne {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) :
    baseFlowV hd i 0 ≠ baseFlowV hd i 2 ∧
    baseFlowV hd i 2 ≠ baseFlowV hd i 3 ∧
    baseFlowV hd i 3 ≠ baseFlowV hd i 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro h; have hv := congrArg (fun x : BaseFlowVert d k ↦ x.2.1) h;
      dsimp [baseFlowV] at hv; omega)

private lemma baseFlowCirc_apply {d k : ℕ} (hd : 3 ≤ d) (i : Fin k)
    (u v : BaseFlowVert d k) :
    baseFlowCirc d k i (u, v) =
      let v0 := baseFlowV hd i 0
      let v2 := baseFlowV hd i 2
      let v3 := baseFlowV hd i 3
      if (u, v) = (v0, v2) ∨ (u, v) = (v2, v3) ∨ (u, v) = (v3, v0) then
        ((d * (d + 1) * (k + 1) : ℕ) : ℚ)
      else if (u, v) = (v2, v0) ∨ (u, v) = (v3, v2) ∨ (u, v) = (v0, v3) then
        -((d * (d + 1) * (k + 1) : ℕ) : ℚ)
      else 0 := by
  rw [baseFlowCirc_def]
  dsimp only [baseFlowV]
  have hmodR : (⟨i.1 % (6 * d * (d + 1) * (k + 1) ^ 2), Nat.mod_lt _ (Fin.pos u.1)⟩ :
      Fin (6 * d * (d + 1) * (k + 1) ^ 2)) = ⟨i.1, baseFlowCirc_block_lt hd i⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (baseFlowCirc_block_lt hd i))
  have hmod2 : (⟨2 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = ⟨2, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hmod3 : (⟨3 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = ⟨3, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hmodR, hmod2, hmod3]; rfl

theorem baseFlowCirc_antisymm {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) (u v : BaseFlowVert d k) :
    baseFlowCirc d k i (v, u) = -baseFlowCirc d k i (u, v) := by
  obtain ⟨h02, h23, h30⟩ := baseFlowCirc_triplet_ne hd i
  rw [baseFlowCirc_apply hd i v u, baseFlowCirc_apply hd i u v]
  dsimp only
  set v0 := baseFlowV hd i 0; set v2 := baseFlowV hd i 2; set v3 := baseFlowV hd i 3
  by_cases h1 : (u, v) = (v0, v2) ∨ (u, v) = (v2, v3) ∨ (u, v) = (v3, v0)
  · rw [ite_eq_left h1]
    rcases h1 with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · have hf : ¬((v2, v0) = (v0, v2) ∨ (v2, v0) = (v2, v3) ∨ (v2, v0) = (v3, v0)) := by
        rintro (heq | heq | heq) <;> obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        · exact h02 ha.symm
        · exact h30 hb.symm
        · exact h23 ha
      rw [ite_eq_right hf, ite_eq_left (Or.inl rfl)]
    · have hf : ¬((v3, v2) = (v0, v2) ∨ (v3, v2) = (v2, v3) ∨ (v3, v2) = (v3, v0)) := by
        rintro (heq | heq | heq) <;> obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        · exact h30 ha
        · exact h23 ha.symm
        · exact h02 hb.symm
      rw [ite_eq_right hf, ite_eq_left (Or.inr (Or.inl rfl))]
    · have hf : ¬((v0, v3) = (v0, v2) ∨ (v0, v3) = (v2, v3) ∨ (v0, v3) = (v3, v0)) := by
        rintro (heq | heq | heq) <;> obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        · exact h23 hb.symm
        · exact h02 ha
        · exact h30 ha.symm
      rw [ite_eq_right hf, ite_eq_left (Or.inr (Or.inr rfl))]
  · rw [ite_eq_right h1]
    by_cases h2 : (u, v) = (v2, v0) ∨ (u, v) = (v3, v2) ∨ (u, v) = (v0, v3)
    · rw [ite_eq_left h2]
      rcases h2 with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · rw [ite_eq_left (Or.inl rfl), neg_neg]
      · rw [ite_eq_left (Or.inr (Or.inl rfl)), neg_neg]
      · rw [ite_eq_left (Or.inr (Or.inr rfl)), neg_neg]
    · rw [ite_eq_right h2]
      have h1' : ¬((v, u) = (v0, v2) ∨ (v, u) = (v2, v3) ∨ (v, u) = (v3, v0)) := by
        rintro (h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · exact h2 (Or.inl rfl)
        · exact h2 (Or.inr (Or.inl rfl))
        · exact h2 (Or.inr (Or.inr rfl))
      have h2' : ¬((v, u) = (v2, v0) ∨ (v, u) = (v3, v2) ∨ (v, u) = (v0, v3)) := by
        rintro (h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · exact h1 (Or.inl rfl)
        · exact h1 (Or.inr (Or.inl rfl))
        · exact h1 (Or.inr (Or.inr rfl))
      rw [ite_eq_right h1', ite_eq_right h2', neg_zero]

theorem baseFlowCirc_eq_zero_of_not_adj {d k : ℕ} (hd : 3 ≤ d) (i : Fin k)
    {u v : BaseFlowVert d k} (h : ¬ (baseFlowGraph d k).Adj u v) :
    baseFlowCirc d k i (u, v) = 0 := by
  obtain ⟨h02, h23, h30⟩ := baseFlowCirc_triplet_ne hd i
  let v0 := baseFlowV hd i 0; let v2 := baseFlowV hd i 2; let v3 := baseFlowV hd i 3
  have hadj02 : (baseFlowGraph d k).Adj v0 v2 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun heq ↦ h02 (Prod.ext rfl heq), ?_, ?_⟩ <;>
      (dsimp [v0, v2, baseFlowV]; omega)
  have hadj23 : (baseFlowGraph d k).Adj v2 v3 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun heq ↦ h23 (Prod.ext rfl heq), ?_, ?_⟩ <;>
      (dsimp [v2, v3, baseFlowV]; omega)
  have hadj30 : (baseFlowGraph d k).Adj v3 v0 := by
    rw [baseFlowGraph_adj, baseFlowAdj_def]
    refine Or.inl ⟨rfl, fun heq ↦ h30 (Prod.ext rfl heq), ?_, ?_⟩ <;>
      (dsimp [v3, v0, baseFlowV]; omega)
  rw [baseFlowCirc_apply hd i u v]
  dsimp only
  have h1 : ¬((u, v) = (v0, v2) ∨ (u, v) = (v2, v3) ∨ (u, v) = (v3, v0)) := by
    rintro (heq | heq | heq) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact h hadj02
    · exact h hadj23
    · exact h hadj30
  have h2 : ¬((u, v) = (v2, v0) ∨ (u, v) = (v3, v2) ∨ (u, v) = (v0, v3)) := by
    rintro (heq | heq | heq) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact h hadj02.symm
    · exact h hadj23.symm
    · exact h hadj30.symm
  rw [ite_eq_right h1, ite_eq_right h2]

theorem baseFlowCirc_isInt (d k : ℕ) (i : Fin k) (e : BaseFlowVert d k × BaseFlowVert d k) :
    ∃ z : ℤ, baseFlowCirc d k i e = z := by
  dsimp only [baseFlowCirc]
  split_ifs
  · exact ⟨((d * (d + 1) * (k + 1) : ℕ) : ℤ), by push_cast; rfl⟩
  · exact ⟨-((d * (d + 1) * (k + 1) : ℕ) : ℤ), by push_cast; rfl⟩
  · exact ⟨0, by simp⟩

theorem baseFlowCirc_real_denom (d k : ℕ) (i : Fin k)
    (e : BaseFlowVert d k × BaseFlowVert d k) :
    ∃ z : ℤ, (baseFlowCirc d k i e : ℝ) = (z : ℝ) / ((1 : ℕ) : ℝ) := by
  obtain ⟨z, hz⟩ := baseFlowCirc_isInt d k i e
  exact ⟨z, by rw [hz]; norm_num⟩

theorem baseFlowCirc_abs_le (d k : ℕ) (i : Fin k) (e : BaseFlowVert d k × BaseFlowVert d k) :
    |(baseFlowCirc d k i e : ℝ)| ≤ ((d * (d + 1) * (k + 1) : ℕ) : ℝ) := by
  dsimp only [baseFlowCirc]
  split_ifs
  · push_cast; rw [abs_of_nonneg (by positivity)]
  · push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  · simp only [Rat.cast_zero, abs_zero]; positivity

private lemma sum_triangle_flow {α : Type*} [Fintype α] [DecidableEq α]
    (a b c u : α) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (w : ℝ) :
    ∑ v : α, (if (u, v) = (a, b) ∨ (u, v) = (b, c) ∨ (u, v) = (c, a) then w
      else if (u, v) = (b, a) ∨ (u, v) = (c, b) ∨ (u, v) = (a, c) then -w else 0) = 0 := by
  have hsum : ∀ x y : α, x ≠ y → ∀ f : α → ℝ,
      f x = w → f y = -w → (∀ v, v ≠ x → v ≠ y → f v = 0) → ∑ v : α, f v = 0 := by
    intro x y hxy f hx hy hz
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      Finset.sum_eq_zero fun v hv ↦ hz v (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))
        (Finset.ne_of_mem_erase hv), hx, hy]; ring
  by_cases ha : u = a
  · subst ha
    refine hsum b c hbc _ (ite_eq_left (Or.inl rfl)) (by simp [hab, hca.symm, hbc.symm]) ?_
    intro v hvb hvc; simp [hab, hca.symm, hvb, hvc]
  · by_cases hb : u = b
    · subst hb
      refine hsum c a hca _ (ite_eq_left (Or.inr (Or.inl rfl)))
        (by simp [hab.symm, hbc, hca.symm]) ?_
      intro v hvc hva; simp [hab.symm, hbc, hvc, hva]
    · by_cases hc : u = c
      · subst hc
        refine hsum a b hab _ (ite_eq_left (Or.inr (Or.inr rfl)))
          (by simp [hca, hbc.symm, hab.symm]) ?_
        intro v hva hvb; simp [hca, hbc.symm, hva, hvb]
      · exact Finset.sum_eq_zero fun v _ ↦ by simp [ha, hb, hc]

theorem isFiniteCirculation_baseFlowCirc {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) :
    IsFiniteCirculation (baseFlowGraph d k) (fun e ↦ (baseFlowCirc d k i e : ℝ)) := by
  classical
  refine isFiniteCirculation_iff.mpr
    ⟨fun u v _ ↦ by exact_mod_cast baseFlowCirc_antisymm hd i u v, fun u ↦ ?_⟩
  rw [finiteVertexSum_def]
  have hsum : (∑ v : BaseFlowVert d k,
      @ite ℝ ((baseFlowGraph d k).Adj u v) (Classical.dec _)
        (baseFlowCirc d k i (u, v) : ℝ) 0) =
      ∑ v : BaseFlowVert d k, (baseFlowCirc d k i (u, v) : ℝ) :=
    Finset.sum_congr rfl fun v _ ↦ by
      split_ifs with hadj
      · rfl
      · rw [baseFlowCirc_eq_zero_of_not_adj hd i hadj, Rat.cast_zero]
  rw [hsum]
  obtain ⟨h02, h23, h30⟩ := baseFlowCirc_triplet_ne hd i
  let v0 := baseFlowV hd i 0; let v2 := baseFlowV hd i 2; let v3 := baseFlowV hd i 3
  have hval : ∀ x y : BaseFlowVert d k, (baseFlowCirc d k i (x, y) : ℝ) =
      if (x, y) = (v0, v2) ∨ (x, y) = (v2, v3) ∨ (x, y) = (v3, v0) then
        ((d * (d + 1) * (k + 1) : ℕ) : ℝ)
      else if (x, y) = (v2, v0) ∨ (x, y) = (v3, v2) ∨ (x, y) = (v0, v3) then
        -((d * (d + 1) * (k + 1) : ℕ) : ℝ)
      else 0 := fun x y ↦ by
    rw [baseFlowCirc_apply hd i x y]; dsimp only; split_ifs <;> simp
  simp_rw [hval]
  exact sum_triangle_flow v0 v2 v3 u h02 h23 h30 _

theorem finiteEdgeInner_baseFlowCirc_ne {d k : ℕ} (hd : 3 ≤ d) {i j : Fin k} (hij : i ≠ j) :
    finiteEdgeInner (baseFlowGraph d k)
      (fun e ↦ (baseFlowCirc d k i e : ℝ)) (fun e ↦ (baseFlowCirc d k j e : ℝ)) = 0 := by
  classical
  rw [finiteEdgeInner_def, div_eq_zero_iff]; left
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs
  · have hzero : baseFlowCirc d k i (u, v) = 0 ∨ baseFlowCirc d k j (u, v) = 0 := by
      by_contra h
      push Not at h
      have hfst : ∀ (m : Fin k), baseFlowCirc d k m (u, v) ≠ 0 → u.1.1 = m.1 := fun m hm ↦ by
        rw [baseFlowCirc_apply hd m u v] at hm
        dsimp only [baseFlowV] at hm
        split_ifs at hm with h1 h2
        · rcases h1 with heq | heq | heq <;>
            exact congrArg (fun x : BaseFlowVert d k ↦ x.1.1) (Prod.mk.inj heq).1
        · rcases h2 with heq | heq | heq <;>
            exact congrArg (fun x : BaseFlowVert d k ↦ x.1.1) (Prod.mk.inj heq).1
        · exact absurd rfl hm
      exact hij (Fin.ext ((hfst i h.1).symm.trans (hfst j h.2)))
    rcases hzero with hi | hj
    · simp [hi]
    · simp [hj]
  · rfl

private lemma card_six_edges {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({(a, b), (b, c), (c, a), (b, a), (c, b), (a, c)} : Finset (α × α)).card = 6 := by
  have h1 : (a, b) ∉ ({(b, c), (c, a), (b, a), (c, b), (a, c)} : Finset (α × α)) := by
    simp [hab, hbc, hab.symm, hca.symm]
  have h2 : (b, c) ∉ ({(c, a), (b, a), (c, b), (a, c)} : Finset (α × α)) := by
    simp [hbc, hca, hab.symm, hbc.symm]
  have h3 : (c, a) ∉ ({(b, a), (c, b), (a, c)} : Finset (α × α)) := by
    simp [hab, hca, hbc.symm, hca.symm]
  have h4 : (b, a) ∉ ({(c, b), (a, c)} : Finset (α × α)) := by
    simp [hab, hbc, hab.symm, hca.symm]
  have h5 : (c, b) ∉ ({(a, c)} : Finset (α × α)) := by simp [hca]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem h5, Finset.card_singleton]

private lemma baseFlowCirc_sq_eq {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) (u v : BaseFlowVert d k) :
    ((baseFlowCirc d k i (u, v) : ℝ) * (baseFlowCirc d k i (u, v) : ℝ)) =
      let v0 := baseFlowV hd i 0; let v2 := baseFlowV hd i 2; let v3 := baseFlowV hd i 3
      if (u, v) ∈ ({(v0, v2), (v2, v3), (v3, v0), (v2, v0), (v3, v2), (v0, v3)} :
          Finset (BaseFlowVert d k × BaseFlowVert d k)) then
        ((d * (d + 1) * (k + 1) : ℕ) : ℝ) ^ 2
      else 0 := by
  let v0 := baseFlowV hd i 0; let v2 := baseFlowV hd i 2; let v3 := baseFlowV hd i 3
  rw [baseFlowCirc_apply hd i u v]
  dsimp only
  by_cases h1 : (u, v) = (v0, v2) ∨ (u, v) = (v2, v3) ∨ (u, v) = (v3, v0)
  · have hm : (u, v) ∈ ({(v0, v2), (v2, v3), (v3, v0), (v2, v0), (v3, v2), (v0, v3)} :
        Finset (BaseFlowVert d k × BaseFlowVert d k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    rw [ite_eq_left h1, ite_eq_left hm]; push_cast; ring
  · rw [ite_eq_right h1]
    by_cases h2 : (u, v) = (v2, v0) ∨ (u, v) = (v3, v2) ∨ (u, v) = (v0, v3)
    · have hm : (u, v) ∈ ({(v0, v2), (v2, v3), (v3, v0), (v2, v0), (v3, v2), (v0, v3)} :
          Finset (BaseFlowVert d k × BaseFlowVert d k)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h2 with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rw [ite_eq_left h2, ite_eq_left hm]; push_cast; ring
    · have hm : (u, v) ∉ ({(v0, v2), (v2, v3), (v3, v0), (v2, v0), (v3, v2), (v0, v3)} :
          Finset (BaseFlowVert d k × BaseFlowVert d k)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h | h)
        · exact h1 (Or.inl h)
        · exact h1 (Or.inr (Or.inl h))
        · exact h1 (Or.inr (Or.inr h))
        · exact h2 (Or.inl h)
        · exact h2 (Or.inr (Or.inl h))
        · exact h2 (Or.inr (Or.inr h))
      rw [ite_eq_right h2, ite_eq_right hm, Rat.cast_zero, mul_zero]

theorem finiteEdgeNormSq_baseFlowCirc {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) :
    finiteEdgeNormSq (baseFlowGraph d k) (fun e ↦ (baseFlowCirc d k i e : ℝ)) = 1 := by
  classical
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def]
  obtain ⟨h02, h23, h30⟩ := baseFlowCirc_triplet_ne hd i
  let v0 := baseFlowV hd i 0; let v2 := baseFlowV hd i 2; let v3 := baseFlowV hd i 3
  let c : ℝ := ((d * (d + 1) * (k + 1) : ℕ) : ℝ)
  have hdir : (dirEdgeCount (baseFlowGraph d k) : ℝ) = 6 * c ^ 2 := by
    rw [dirEdgeCount_eq_mul_of_regular (baseFlowGraph d k) (baseFlowGraph_ncard_neighborSet hd),
      card_baseFlowVert]
    dsimp [c]; push_cast; ring
  have hc_pos : (0 : ℝ) < c := by dsimp [c]; positivity
  have hdir_ne : (dirEdgeCount (baseFlowGraph d k) : ℝ) ≠ 0 := by
    rw [hdir]; positivity
  rw [div_eq_iff hdir_ne, one_mul]
  trans ∑ u : BaseFlowVert d k, ∑ v : BaseFlowVert d k,
      if (u, v) ∈ ({(v0, v2), (v2, v3), (v3, v0), (v2, v0), (v3, v2), (v0, v3)} :
          Finset (BaseFlowVert d k × BaseFlowVert d k)) then c ^ 2 else 0
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : (baseFlowGraph d k).Adj u v
    · simp only [hadj, ↓reduceIte]; exact baseFlowCirc_sq_eq hd i u v
    · simp only [hadj, ↓reduceIte]
      have h0 : (baseFlowCirc d k i (u, v) : ℝ) * (baseFlowCirc d k i (u, v) : ℝ) = 0 := by
        rw [baseFlowCirc_eq_zero_of_not_adj hd i hadj, Rat.cast_zero, mul_zero]
      exact h0.symm.trans (baseFlowCirc_sq_eq hd i u v)
  · rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, card_six_edges h02 h23 h30, hdir]
    norm_num

theorem finiteEdgeNorm_baseFlowCirc {d k : ℕ} (hd : 3 ≤ d) (i : Fin k) :
    finiteEdgeNorm (baseFlowGraph d k) (fun e ↦ (baseFlowCirc d k i e : ℝ)) = 1 := by
  rw [finiteEdgeNorm_def, finiteEdgeNormSq_baseFlowCirc hd i, Real.sqrt_one]

end FlowBaseGraph

section BalancedAndSchreierBaseGraphs

/-- Finite `2d`-regular base graph `K_{2d+1}` on `ZMod (2 * d + 1)` for
`thm:balanced_orientation`. -/
def baseBalancedGraph (d : ℕ) : SimpleGraph (ZMod (2 * d + 1)) := ⊤

lemma baseBalancedGraph_def (d : ℕ) : baseBalancedGraph d = ⊤ := by rfl

@[simp] lemma baseBalancedGraph_adj (d : ℕ) (x y : ZMod (2 * d + 1)) :
    (baseBalancedGraph d).Adj x y ↔ x ≠ y := by rfl

instance instDecidableRelBaseBalancedGraphAdj (d : ℕ) :
    DecidableRel (baseBalancedGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y))

/-- Finite `2d`-regular base graph `K_{2d+1}` on `ZMod (2 * d + 1)` for `thm:Schreier_graphing`. -/
def baseSchreierGraph (d : ℕ) : SimpleGraph (ZMod (2 * d + 1)) := ⊤

lemma baseSchreierGraph_def (d : ℕ) : baseSchreierGraph d = ⊤ := by rfl

@[simp] lemma baseSchreierGraph_adj (d : ℕ) (x y : ZMod (2 * d + 1)) :
    (baseSchreierGraph d).Adj x y ↔ x ≠ y := by rfl

instance instDecidableRelBaseSchreierGraphAdj (d : ℕ) :
    DecidableRel (baseSchreierGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y))

theorem baseBalancedGraph_degree (d : ℕ) (x : ZMod (2 * d + 1)) :
    (baseBalancedGraph d).degree x = 2 * d := by
  rw [← SimpleGraph.ncard_neighborSet]
  have heq : (baseBalancedGraph d).neighborSet x = ({x} : Set (ZMod (2 * d + 1)))ᶜ := by
    ext y; simp [baseBalancedGraph_adj, eq_comm]
  rw [heq, Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod]
  omega

theorem baseBalancedGraph_ncard_neighborSet (d : ℕ) (x : ZMod (2 * d + 1)) :
    ((baseBalancedGraph d).neighborSet x).ncard = 2 * d := by
  rw [SimpleGraph.ncard_neighborSet, baseBalancedGraph_degree]

theorem baseBalancedGraph_connected (d : ℕ) : (baseBalancedGraph d).Connected :=
  SimpleGraph.connected_top

theorem not_isBipartiteGraph_baseBalancedGraph {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsBipartiteGraph (baseBalancedGraph d) := by
  have h5 : 5 ≤ 2 * d + 1 := by omega
  have h01 : (baseBalancedGraph d).Adj 0 1 := by
    rw [baseBalancedGraph_adj]; intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (1 : ZMod (2 * d + 1)) = ((1 : ℕ) : ZMod (2 * d + 1)) by rfl,
      ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have h12 : (baseBalancedGraph d).Adj 1 2 := by
    rw [baseBalancedGraph_adj]; intro h
    have hv := congrArg ZMod.val h
    rw [show (1 : ZMod (2 * d + 1)) = ((1 : ℕ) : ZMod (2 * d + 1)) by rfl,
      show (2 : ZMod (2 * d + 1)) = ((2 : ℕ) : ZMod (2 * d + 1)) by rfl,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have h20 : (baseBalancedGraph d).Adj 2 0 := by
    rw [baseBalancedGraph_adj]; intro h
    have hv := congrArg ZMod.val h
    rw [show (2 : ZMod (2 * d + 1)) = ((2 : ℕ) : ZMod (2 * d + 1)) by rfl,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  let w : (baseBalancedGraph d).Walk 0 0 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
  exact not_isBipartiteGraph_of_oddWalk w ⟨1, rfl⟩

theorem baseBalancedVert_card_ineq {d : ℕ} (hd : 2 ≤ d) :
    2 * 1 < (2 * d - 2) * Fintype.card (ZMod (2 * d + 1)) + 2 := by
  rw [ZMod.card]
  have hd2 : 2 ≤ 2 * d - 2 := by omega
  nlinarith

theorem baseSchreierGraph_degree (d : ℕ) (x : ZMod (2 * d + 1)) :
    (baseSchreierGraph d).degree x = 2 * d :=
  baseBalancedGraph_degree d x

theorem baseSchreierGraph_ncard_neighborSet (d : ℕ) (x : ZMod (2 * d + 1)) :
    ((baseSchreierGraph d).neighborSet x).ncard = 2 * d :=
  baseBalancedGraph_ncard_neighborSet d x

theorem baseSchreierGraph_connected (d : ℕ) : (baseSchreierGraph d).Connected :=
  SimpleGraph.connected_top

theorem not_isBipartiteGraph_baseSchreierGraph {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsBipartiteGraph (baseSchreierGraph d) :=
  not_isBipartiteGraph_baseBalancedGraph hd

theorem baseSchreierVert_card_ineq {d : ℕ} (hd : 2 ≤ d) :
    2 * d < (2 * d - 2) * Fintype.card (ZMod (2 * d + 1)) + 2 := by
  rw [ZMod.card]
  have hd2 : 2 ≤ 2 * d - 2 := by omega
  nlinarith

/-- Explicit `d`-label Schreier decoration on `baseSchreierGraph d = K_{2d+1}`:
label `c : Fin d` assigns `+1` to `(x, x + (c + 1))` and `-1` to `(x + (c + 1), x)`. -/
def baseSchreierFlow (d : ℕ) (c : Fin d) (e : ZMod (2 * d + 1) × ZMod (2 * d + 1)) : ℝ :=
  if e.2 = e.1 + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) then 1
  else if e.1 = e.2 + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) then -1
  else 0

lemma baseSchreierFlow_def (d : ℕ) (c : Fin d)
    (e : ZMod (2 * d + 1) × ZMod (2 * d + 1)) :
    baseSchreierFlow d c e =
      if e.2 = e.1 + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) then 1
      else if e.1 = e.2 + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) then -1
      else 0 := by rfl

private lemma schreierStep_ne_zero (d : ℕ) (c : Fin d) :
    ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := c.isLt; omega), ZMod.val_zero] at hv
  omega

private lemma schreierStep_add_self_ne_zero (d : ℕ) (c : Fin d) :
    ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) ≠ 0 := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := c.isLt; omega), ZMod.val_zero] at hv
  omega

private lemma schreierStep_disjoint (d : ℕ) (c : Fin d) (x y : ZMod (2 * d + 1)) :
    ¬(y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) ∧
      x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) := by
  rintro ⟨rfl, h⟩
  apply schreierStep_add_self_ne_zero d c
  have h1 : x + (((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) +
      ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) = x + 0 := by
    rw [← add_assoc, ← h, add_zero]
  exact add_left_cancel h1

theorem baseSchreierFlow_antisymm (d : ℕ) (c : Fin d) (x y : ZMod (2 * d + 1)) :
    baseSchreierFlow d c (y, x) = -baseSchreierFlow d c (x, y) := by
  simp only [baseSchreierFlow_def]
  have hdisj := schreierStep_disjoint d c x y
  by_cases h1 : y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
  · have h2 : ¬(x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) := fun h ↦ hdisj ⟨h1, h⟩
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, neg_neg]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, neg_zero]

theorem baseSchreierFlow_eq_zero_of_not_adj (d : ℕ) (c : Fin d)
    {x y : ZMod (2 * d + 1)} (h : ¬ (baseSchreierGraph d).Adj x y) :
    baseSchreierFlow d c (x, y) = 0 := by
  rw [baseSchreierGraph_adj, not_not] at h
  subst h
  have hs := schreierStep_ne_zero d c
  have hne : x ≠ x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) := fun heq ↦
    hs (add_left_cancel (a := x) (by rw [add_zero]; exact heq.symm))
  rw [baseSchreierFlow_def, ite_eq_right hne, ite_eq_right hne]

theorem baseSchreierFlow_mem (d : ℕ) (c : Fin d)
    (e : ZMod (2 * d + 1) × ZMod (2 * d + 1)) :
    baseSchreierFlow d c e ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp only [baseSchreierFlow]
  split_ifs <;> simp

private lemma schreierStep_inj (d : ℕ) {c₁ c₂ : Fin d}
    (h : ((c₁.1 + 1 : ℕ) : ZMod (2 * d + 1)) = ((c₂.1 + 1 : ℕ) : ZMod (2 * d + 1))) :
    c₁ = c₂ := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := c₁.isLt; omega),
    ZMod.val_natCast_of_lt (by have := c₂.isLt; omega)] at hv
  exact Fin.ext (by omega)

private lemma schreierStep_add_ne_zero (d : ℕ) (c₁ c₂ : Fin d) :
    ((c₁.1 + 1 : ℕ) : ZMod (2 * d + 1)) + ((c₂.1 + 1 : ℕ) : ZMod (2 * d + 1)) ≠ 0 := by
  intro h
  rw [← Nat.cast_add] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := c₁.isLt; have := c₂.isLt; omega), ZMod.val_zero] at hv
  omega

private lemma existsUnique_schreierStep (d : ℕ) {x y : ZMod (2 * d + 1)} (hne : x ≠ y) :
    (∃! c : Fin d, y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) ∧
      (¬ ∃ c : Fin d, x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) ∨
    (∃! c : Fin d, x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) ∧
      (¬ ∃ c : Fin d, y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) := by
  let δ : ZMod (2 * d + 1) := y - x
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hδ_val0 : δ.val ≠ 0 := fun h ↦
    hδ0 (by rw [← ZMod.natCast_zmod_val δ, h, Nat.cast_zero])
  have hδ_lt : δ.val < 2 * d + 1 := ZMod.val_lt δ
  have hno_both : ∀ c₁ c₂ : Fin d,
      y = x + ((c₁.1 + 1 : ℕ) : ZMod (2 * d + 1)) →
      x = y + ((c₂.1 + 1 : ℕ) : ZMod (2 * d + 1)) → False := by
    intro c₁ c₂ h1 h2
    apply schreierStep_add_ne_zero d c₁ c₂
    have hsum : x + (((c₁.1 + 1 : ℕ) : ZMod (2 * d + 1)) +
        ((c₂.1 + 1 : ℕ) : ZMod (2 * d + 1))) = x + 0 := by
      rw [← add_assoc, ← h1, ← h2, add_zero]
    exact add_left_cancel hsum
  by_cases hle : δ.val ≤ d
  · left
    let c₀ : Fin d := ⟨δ.val - 1, by omega⟩
    have hc₀ : y = x + ((c₀.1 + 1 : ℕ) : ZMod (2 * d + 1)) := by
      have hc : ((c₀.1 + 1 : ℕ) : ZMod (2 * d + 1)) = δ := by
        rw [show c₀.1 + 1 = δ.val by dsimp [c₀]; omega, ZMod.natCast_zmod_val]
      rw [hc]; exact (add_sub_cancel x y).symm
    refine ⟨⟨c₀, hc₀, fun c hc ↦ schreierStep_inj d (add_left_cancel (a := x) (hc.symm.trans hc₀))⟩,
      fun ⟨c, hc⟩ ↦ hno_both c₀ c hc₀ hc⟩
  · right
    have hneg_eq : -δ = ((2 * d + 1 - δ.val : ℕ) : ZMod (2 * d + 1)) := by
      refine (eq_neg_of_add_eq_zero_left ?_).symm
      calc ((2 * d + 1 - δ.val : ℕ) : ZMod (2 * d + 1)) + δ
          = ((2 * d + 1 - δ.val : ℕ) : ZMod (2 * d + 1)) +
              ((δ.val : ℕ) : ZMod (2 * d + 1)) := by rw [ZMod.natCast_zmod_val]
        _ = ((2 * d + 1 : ℕ) : ZMod (2 * d + 1)) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
        _ = 0 := ZMod.natCast_self (2 * d + 1)
    let c₀ : Fin d := ⟨2 * d + 1 - δ.val - 1, by omega⟩
    have hc₀ : x = y + ((c₀.1 + 1 : ℕ) : ZMod (2 * d + 1)) := by
      have hc : ((c₀.1 + 1 : ℕ) : ZMod (2 * d + 1)) = -δ := by
        rw [show c₀.1 + 1 = 2 * d + 1 - δ.val by dsimp [c₀]; omega, ← hneg_eq]
      rw [hc]; dsimp [δ]; ring
    refine ⟨⟨c₀, hc₀, fun c hc ↦ schreierStep_inj d (add_left_cancel (a := y) (hc.symm.trans hc₀))⟩,
      fun ⟨c, hc⟩ ↦ hno_both c c₀ hc hc₀⟩

theorem baseSchreierFlow_unique_label (d : ℕ) {x y : ZMod (2 * d + 1)}
    (h : (baseSchreierGraph d).Adj x y) :
    ∃! c : Fin d, baseSchreierFlow d c (x, y) ≠ 0 := by
  rw [baseSchreierGraph_adj] at h
  rcases existsUnique_schreierStep d h with ⟨⟨c₀, hc₀, huniq⟩, hno⟩ | ⟨⟨c₀, hc₀, huniq⟩, hno⟩
  · refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
    · dsimp only; rw [baseSchreierFlow_def, ite_eq_left hc₀]; exact one_ne_zero
    · dsimp only at hc
      by_cases h1 : y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
      · exact huniq c h1
      · have h2 : ¬(x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) := fun h' ↦ hno ⟨c, h'⟩
        rw [baseSchreierFlow_def, ite_eq_right h1, ite_eq_right h2] at hc
        exact absurd rfl hc
  · refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
    · dsimp only
      have h1 : ¬(y = x + ((c₀.1 + 1 : ℕ) : ZMod (2 * d + 1))) := fun h' ↦ hno ⟨c₀, h'⟩
      rw [baseSchreierFlow_def, ite_eq_right h1, ite_eq_left hc₀]
      exact neg_ne_zero.mpr one_ne_zero
    · dsimp only at hc
      have h1 : ¬(y = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) := fun h' ↦ hno ⟨c, h'⟩
      by_cases h2 : x = y + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
      · exact huniq c h2
      · rw [baseSchreierFlow_def, ite_eq_right h1, ite_eq_right h2] at hc
        exact absurd rfl hc

theorem baseSchreierFlow_unique_pos (d : ℕ) (x : ZMod (2 * d + 1)) (c : Fin d) :
    ∃! y : ZMod (2 * d + 1),
      (baseSchreierGraph d).Adj x y ∧ baseSchreierFlow d c (x, y) = 1 := by
  let y₀ := x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
  have hadj : (baseSchreierGraph d).Adj x y₀ := by
    rw [baseSchreierGraph_adj]; intro h
    exact schreierStep_ne_zero d c (add_left_cancel (a := x) (by rw [add_zero]; exact h.symm))
  refine ⟨y₀, ⟨hadj, by rw [baseSchreierFlow_def, ite_eq_left rfl]⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
  rw [baseSchreierFlow_def] at hy
  split_ifs at hy with h1
  · exact h1
  · norm_num at hy
  · norm_num at hy

theorem baseSchreierFlow_unique_neg (d : ℕ) (x : ZMod (2 * d + 1)) (c : Fin d) :
    ∃! y : ZMod (2 * d + 1),
      (baseSchreierGraph d).Adj x y ∧ baseSchreierFlow d c (x, y) = -1 := by
  let y₀ := x - ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))
  have hadj : (baseSchreierGraph d).Adj x y₀ := by
    rw [baseSchreierGraph_adj]; intro h
    have h1 : y₀ + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) =
        x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) := by rw [← h]
    dsimp [y₀] at h1
    rw [sub_add_cancel] at h1
    exact schreierStep_ne_zero d c (add_left_cancel (a := x) (by rw [add_zero]; exact h1.symm))
  have hxy₀ : x = y₀ + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1)) := (sub_add_cancel x _).symm
  have hno : ¬(y₀ = x + ((c.1 + 1 : ℕ) : ZMod (2 * d + 1))) :=
    fun h ↦ schreierStep_disjoint d c x y₀ ⟨h, hxy₀⟩
  refine ⟨y₀, ⟨hadj, by rw [baseSchreierFlow_def, ite_eq_right hno, ite_eq_left hxy₀]⟩,
    fun y ⟨_, hy⟩ ↦ ?_⟩
  rw [baseSchreierFlow_def] at hy
  split_ifs at hy with h1 h2
  · norm_num at hy
  · exact eq_sub_of_add_eq h2.symm
  · norm_num at hy

theorem isFiniteCirculation_baseSchreierFlow (d : ℕ) (c : Fin d) :
    IsFiniteCirculation (baseSchreierGraph d) (baseSchreierFlow d c) := by
  classical
  refine isFiniteCirculation_iff.mpr
    ⟨fun x y _ ↦ baseSchreierFlow_antisymm d c x y, fun x ↦ ?_⟩
  rw [finiteVertexSum_def]
  have hsum : (∑ y : ZMod (2 * d + 1),
      @ite ℝ ((baseSchreierGraph d).Adj x y) (Classical.dec _)
        (baseSchreierFlow d c (x, y)) 0) =
      ∑ y : ZMod (2 * d + 1), baseSchreierFlow d c (x, y) :=
    Finset.sum_congr rfl fun y _ ↦ by
      split_ifs with hadj
      · rfl
      · exact (baseSchreierFlow_eq_zero_of_not_adj d c hadj).symm
  rw [hsum]
  obtain ⟨y₁, ⟨_, hy₁⟩, hu₁⟩ := baseSchreierFlow_unique_pos d x c
  obtain ⟨y₂, ⟨_, hy₂⟩, hu₂⟩ := baseSchreierFlow_unique_neg d x c
  have hne : y₁ ≠ y₂ := fun h ↦ by subst h; linarith [hy₁, hy₂]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
  have hz : ∑ y ∈ (Finset.univ.erase y₁).erase y₂, baseSchreierFlow d c (x, y) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hne2 : y ≠ y₂ := Finset.ne_of_mem_erase hy
      have hne1 : y ≠ y₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      rcases baseSchreierFlow_mem d c (x, y) with h | h | h
      · have hadj : (baseSchreierGraph d).Adj x y := by
          by_contra hn; linarith [baseSchreierFlow_eq_zero_of_not_adj d c hn]
        exact absurd (hu₂ y ⟨hadj, h⟩) hne2
      · exact h
      · rw [Set.mem_singleton_iff] at h
        have hadj : (baseSchreierGraph d).Adj x y := by
          by_contra hn; linarith [baseSchreierFlow_eq_zero_of_not_adj d c hn]
        exact absurd (hu₁ y ⟨hadj, h⟩) hne1
  rw [hy₁, hy₂, hz]; ring

theorem finiteEdgeNormSq_baseSchreierFlow {d : ℕ} (hd : 1 ≤ d) (c : Fin d) :
    finiteEdgeNormSq (baseSchreierGraph d) (baseSchreierFlow d c) = 1 / (d : ℝ) := by
  classical
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def]
  have hdir : (dirEdgeCount (baseSchreierGraph d) : ℝ) = (2 * d : ℝ) * (2 * d + 1 : ℝ) := by
    rw [dirEdgeCount_eq_mul_of_regular (baseSchreierGraph d)
      (baseSchreierGraph_ncard_neighborSet d),
      ZMod.card]
    push_cast; ring
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d1 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hdir_ne : (dirEdgeCount (baseSchreierGraph d) : ℝ) ≠ 0 := by
    rw [hdir]; positivity
  have hsum : (∑ u : ZMod (2 * d + 1), ∑ v : ZMod (2 * d + 1),
      @ite ℝ ((baseSchreierGraph d).Adj u v) (Classical.dec _)
        (baseSchreierFlow d c (u, v) * baseSchreierFlow d c (u, v)) 0) =
      ∑ _u : ZMod (2 * d + 1), (2 : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by
      obtain ⟨y₁, ⟨hadj₁, hy₁⟩, hu₁⟩ := baseSchreierFlow_unique_pos d u c
      obtain ⟨y₂, ⟨hadj₂, hy₂⟩, hu₂⟩ := baseSchreierFlow_unique_neg d u c
      have hne : y₁ ≠ y₂ := fun h ↦ by subst h; linarith [hy₁, hy₂]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
      have hz : ∑ y ∈ (Finset.univ.erase y₁).erase y₂,
          @ite ℝ ((baseSchreierGraph d).Adj u y) (Classical.dec _)
            (baseSchreierFlow d c (u, y) * baseSchreierFlow d c (u, y)) 0 = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hne2 : y ≠ y₂ := Finset.ne_of_mem_erase hy
          have hne1 : y ≠ y₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
          split_ifs with hadj
          · rcases baseSchreierFlow_mem d c (u, y) with h | h | h
            · exact absurd (hu₂ y ⟨hadj, h⟩) hne2
            · simp [h]
            · exact absurd (hu₁ y ⟨hadj, h⟩) hne1
          · rfl
      rw [ite_eq_left hadj₁, ite_eq_left hadj₂, hy₁, hy₂, hz]; norm_num
  rw [div_eq_iff hdir_ne, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hdir]
  push_cast; field_simp [hd0, h2d1]

theorem finiteEdgeInner_baseSchreierFlow_ne (d : ℕ) {c c' : Fin d} (hcc' : c ≠ c') :
    finiteEdgeInner (baseSchreierGraph d)
      (baseSchreierFlow d c) (baseSchreierFlow d c') = 0 := by
  classical
  rw [finiteEdgeInner_def, div_eq_zero_iff]; left
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  split_ifs with hadj
  · obtain ⟨c₀, _, huniq⟩ := baseSchreierFlow_unique_label d hadj
    by_cases hc : baseSchreierFlow d c (x, y) = 0
    · simp [hc]
    · have hc' : baseSchreierFlow d c' (x, y) = 0 := by
        by_contra hn
        exact hcc' ((huniq c hc).trans (huniq c' hn).symm)
      simp [hc']
  · rfl

theorem isSchreierDecoration_ofFiniteGraph_baseSchreierGraph {d : ℕ} (_hd : 1 ≤ d) :
    (SimpleGraph.Graphing.ofFiniteGraph (baseSchreierGraph d)).IsSchreierDecoration
      d (baseSchreierFlow d) := by
  refine SimpleGraph.Graphing.IsSchreierDecoration.of_aestronglyMeasurable
    (SimpleGraph.Graphing.ofFiniteGraph (baseSchreierGraph d))
    (fun i ↦ (measurable_of_countable _).aestronglyMeasurable)
    (fun i ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ baseSchreierFlow_antisymm d i x y)
    (fun i ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
      rcases baseSchreierFlow_mem d i (x, y) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h)
    (fun i j hij ↦ Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
      by_cases hadj : (baseSchreierGraph d).Adj x y
      · obtain ⟨_, _, huniq⟩ := baseSchreierFlow_unique_label d hadj
        by_cases hi : baseSchreierFlow d i (x, y) = 0
        · exact Or.inl hi
        · right; by_contra hj; exact hij ((huniq i hi).trans (huniq j hj).symm)
      · exact Or.inl (baseSchreierFlow_eq_zero_of_not_adj d i hadj))
    (SimpleGraph.Graphing.ae_edgeMeasure_of_ae_forall_neighbor _
      (Filter.Eventually.of_forall fun x y hadj ↦ by
        rw [SimpleGraph.Graphing.ofFiniteGraph_graph] at hadj
        obtain ⟨c₀, hc₀, huniq⟩ := baseSchreierFlow_unique_label d hadj
        have hsum : ∑ c : Fin d, baseSchreierFlow d c (x, y) = baseSchreierFlow d c₀ (x, y) :=
          Finset.sum_eq_single c₀ (fun c _ hc ↦ by
            by_contra hn; exact hc (huniq c hn)) (fun h ↦ absurd (Finset.mem_univ c₀) h)
        rw [hsum]
        rcases baseSchreierFlow_mem d c₀ (x, y) with h | h | h
        · exact Or.inr h
        · exact absurd h hc₀
        · exact Or.inl h))
    (Filter.Eventually.of_forall fun x i ↦
      ⟨baseSchreierFlow_unique_pos d x i, baseSchreierFlow_unique_neg d x i⟩)

/-- Explicit balanced orientation on `baseBalancedGraph d = K_{2d+1}`, obtained by summing the
`d` labels of `baseSchreierFlow d`. -/
def baseBalancedOrient (d : ℕ) (e : ZMod (2 * d + 1) × ZMod (2 * d + 1)) : ℝ :=
  ∑ c : Fin d, baseSchreierFlow d c e

lemma baseBalancedOrient_def (d : ℕ) (e : ZMod (2 * d + 1) × ZMod (2 * d + 1)) :
    baseBalancedOrient d e = ∑ c : Fin d, baseSchreierFlow d c e := by rfl

theorem baseBalancedOrient_antisymm (d : ℕ) (x y : ZMod (2 * d + 1)) :
    baseBalancedOrient d (y, x) = -baseBalancedOrient d (x, y) := by
  rw [baseBalancedOrient_def, baseBalancedOrient_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ baseSchreierFlow_antisymm d c x y

theorem baseBalancedOrient_eq_zero_of_not_adj (d : ℕ) {x y : ZMod (2 * d + 1)}
    (h : ¬ (baseBalancedGraph d).Adj x y) : baseBalancedOrient d (x, y) = 0 := by
  rw [baseBalancedOrient_def]
  exact Finset.sum_eq_zero fun c _ ↦ baseSchreierFlow_eq_zero_of_not_adj d c h

theorem baseBalancedOrient_mem_pm_one (d : ℕ) {x y : ZMod (2 * d + 1)}
    (h : (baseBalancedGraph d).Adj x y) :
    baseBalancedOrient d (x, y) ∈ ({1, -1} : Set ℝ) := by
  obtain ⟨c₀, hc₀, huniq⟩ := baseSchreierFlow_unique_label d h
  rw [baseBalancedOrient_def, Finset.sum_eq_single c₀
    (fun c _ hc ↦ by by_contra hn; exact hc (huniq c hn)) (fun hm ↦ absurd (Finset.mem_univ c₀) hm)]
  rcases baseSchreierFlow_mem d c₀ (x, y) with hm | hm | hm
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hm)
  · exact absurd hm hc₀
  · exact Set.mem_insert_iff.mpr (Or.inl hm)

theorem finiteVertexSum_baseBalancedOrient (d : ℕ) (x : ZMod (2 * d + 1)) :
    finiteVertexSum (baseBalancedGraph d) (baseBalancedOrient d) x = 0 := by
  classical
  have hswap : finiteVertexSum (baseBalancedGraph d) (baseBalancedOrient d) x =
      ∑ c : Fin d, finiteVertexSum (baseSchreierGraph d) (baseSchreierFlow d c) x := by
    simp_rw [finiteVertexSum_def, baseBalancedOrient_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : x ≠ y <;> simp [baseBalancedGraph_adj, baseSchreierGraph_adj, h]
  rw [hswap]
  exact Finset.sum_eq_zero fun c _ ↦
    (isFiniteCirculation_iff.mp (isFiniteCirculation_baseSchreierFlow d c)).2 x

theorem isBalancedOrientation_baseBalancedGraph (d : ℕ) :
    (baseBalancedGraph d).IsBalancedOrientation (baseBalancedOrient d) := by
  refine (SimpleGraph.isBalancedOrientation_iff_locallyFinite _ _).mpr
    ⟨baseBalancedOrient_antisymm d, fun x y h ↦ ?_, fun x ↦ ?_⟩
  · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using baseBalancedOrient_mem_pm_one d h
  · rw [← finiteVertexSum_eq_sum_neighborFinset]
    exact finiteVertexSum_baseBalancedOrient d x

theorem isBalancedOrientation_ofFiniteGraph_baseBalancedGraph (d : ℕ) :
    (SimpleGraph.Graphing.ofFiniteGraph (baseBalancedGraph d)).IsBalancedOrientation
      (baseBalancedOrient d) :=
  (isBalancedOrientation_baseBalancedGraph d).ofFiniteGraph

theorem isFiniteCirculation_baseBalancedOrient (d : ℕ) :
    IsFiniteCirculation (baseBalancedGraph d) (baseBalancedOrient d) :=
  isFiniteCirculation_iff.mpr
    ⟨fun x y _ ↦ baseBalancedOrient_antisymm d x y, finiteVertexSum_baseBalancedOrient d⟩

theorem finiteEdgeNormSq_baseBalancedOrient {d : ℕ} (hd : 1 ≤ d) :
    finiteEdgeNormSq (baseBalancedGraph d) (baseBalancedOrient d) = 1 := by
  classical
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def]
  have hdir_pos : (0 : ℝ) < dirEdgeCount (baseBalancedGraph d) := by
    rw [dirEdgeCount_eq_mul_of_regular (baseBalancedGraph d)
      (baseBalancedGraph_ncard_neighborSet d),
      ZMod.card]
    positivity
  rw [div_eq_iff hdir_pos.ne', one_mul, dirEdgeCount_eq_sum_degree]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hnb : (baseBalancedGraph d).neighborFinset u =
      Finset.univ.filter fun v ↦ (baseBalancedGraph d).Adj u v := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hadj
  · rcases baseBalancedOrient_mem_pm_one d hadj with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  · simp only [Nat.cast_zero]

end BalancedAndSchreierBaseGraphs

section ColorBaseGraph

/-- Vertex type `Fin d ⊕ Fin d` of the bipartite `d`-regular base graph `K_{d,d}` for
`thm:perfect_matching`. -/
abbrev BaseColorVert (d : ℕ) : Type := Fin d ⊕ Fin d

lemma baseColorVert_nonempty {d : ℕ} (hd : 1 ≤ d) : Nonempty (BaseColorVert d) :=
  ⟨Sum.inl ⟨0, hd⟩⟩

lemma card_baseColorVert (d : ℕ) : Fintype.card (BaseColorVert d) = 2 * d := by
  simp; omega

theorem baseColorVert_card_ineq {d : ℕ} (hd : 3 ≤ d) :
    2 * (d - 1) < (d - 2) * Fintype.card (BaseColorVert d) + 2 := by
  rw [card_baseColorVert]
  have hd2 : 1 ≤ d - 2 := by omega
  calc 2 * (d - 1) < 1 * (2 * d) + 2 := by omega
    _ ≤ (d - 2) * (2 * d) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hd2) 2

/-- Connected bipartite `d`-regular base graph `K_{d,d}` for `thm:perfect_matching`. -/
def baseColorGraph (d : ℕ) : SimpleGraph (BaseColorVert d) :=
  completeBipartiteGraph (Fin d) (Fin d)

lemma baseColorGraph_def (d : ℕ) :
    baseColorGraph d = completeBipartiteGraph (Fin d) (Fin d) := by rfl

instance instDecidableRelBaseColorGraphAdj (d : ℕ) :
    DecidableRel (baseColorGraph d).Adj
  | Sum.inl _, Sum.inl _ => isFalse (by simp [baseColorGraph_def])
  | Sum.inl _, Sum.inr _ => isTrue (by simp [baseColorGraph_def])
  | Sum.inr _, Sum.inl _ => isTrue (by simp [baseColorGraph_def])
  | Sum.inr _, Sum.inr _ => isFalse (by simp [baseColorGraph_def])

theorem baseColorGraph_ncard_neighborSet (d : ℕ) (x : BaseColorVert d) :
    ((baseColorGraph d).neighborSet x).ncard = d := by
  rcases x with a | b
  · have heq : (baseColorGraph d).neighborSet (Sum.inl a) = Set.range Sum.inr := by
      ext y; rcases y with a' | b' <;> simp [baseColorGraph_def]
    rw [heq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have heq : (baseColorGraph d).neighborSet (Sum.inr b) = Set.range Sum.inl := by
      ext y; rcases y with a' | b' <;> simp [baseColorGraph_def]
    rw [heq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

theorem baseColorGraph_degree (d : ℕ) (x : BaseColorVert d) :
    (baseColorGraph d).degree x = d := by
  rw [← SimpleGraph.ncard_neighborSet, baseColorGraph_ncard_neighborSet]

theorem baseColorGraph_connected {d : ℕ} (hd : 1 ≤ d) : (baseColorGraph d).Connected := by
  have : Nonempty (BaseColorVert d) := baseColorVert_nonempty hd
  let z : Fin d := ⟨0, hd⟩
  have hroot : ∀ u : BaseColorVert d, (baseColorGraph d).Reachable (Sum.inl z) u := by
    rintro (a | b)
    · have h1 : (baseColorGraph d).Adj (Sum.inl z) (Sum.inr z) := by simp [baseColorGraph_def]
      have h2 : (baseColorGraph d).Adj (Sum.inr z) (Sum.inl a) := by simp [baseColorGraph_def]
      exact h1.reachable.trans h2.reachable
    · exact SimpleGraph.Adj.reachable (by simp [baseColorGraph_def])
  exact ⟨fun u v ↦ (hroot u).symm.trans (hroot v)⟩

/-- Vertex 2-coloring of `baseColorGraph d = K_{d,d}`. -/
def baseColorBicol (d : ℕ) : BaseColorVert d → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

lemma baseColorBicol_def (d : ℕ) :
    baseColorBicol d = Sum.elim (fun _ ↦ false) (fun _ ↦ true) := by
  ext x; rcases x with _ | _ <;> rfl

@[simp] lemma baseColorBicol_inl (d : ℕ) (a : Fin d) :
    baseColorBicol d (Sum.inl a) = false := by rfl

@[simp] lemma baseColorBicol_inr (d : ℕ) (b : Fin d) :
    baseColorBicol d (Sum.inr b) = true := by rfl

theorem baseColorBicol_proper (d : ℕ) (u v : BaseColorVert d)
    (h : (baseColorGraph d).Adj u v) : baseColorBicol d u ≠ baseColorBicol d v := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all [baseColorGraph_def]

theorem isBipartiteGraph_baseColorGraph (d : ℕ) : IsBipartiteGraph (baseColorGraph d) :=
  (isBipartiteGraph_iff (baseColorGraph d)).mpr ⟨baseColorBicol d, baseColorBicol_proper d⟩

theorem isBipartite_ofFiniteGraph_baseColorGraph (d : ℕ) [NeZero d]
    [MeasurableSpace (BaseColorVert d)] [DiscreteMeasurableSpace (BaseColorVert d)] :
    (SimpleGraph.Graphing.ofFiniteGraph (baseColorGraph d)).IsBipartite
      {u : BaseColorVert d | baseColorBicol d u = false}
      {u : BaseColorVert d | baseColorBicol d u = true} := by
  refine ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete, ⟨?_, fun u v h ↦ ?_⟩⟩
  · rw [Set.disjoint_left]; intro u h1 h2; simp_all
  · rw [SimpleGraph.Graphing.ofFiniteGraph_graph] at h
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all [baseColorGraph_def]

/-- Explicit proper `d`-edge coloring of `baseColorGraph d = K_{d,d}`, assigning `a + b : Fin d`
to the edge between `Sum.inl a` and `Sum.inr b`. -/
def baseColorEdgeCol (d : ℕ) : (baseColorGraph d).EdgeLabeling (Fin d) :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inr b => a + b
    | Sum.inr b, Sum.inl a => a + b
    | Sum.inl a, Sum.inl a' => a + a'
    | Sum.inr b, Sum.inr b' => b + b',
    fun x y ↦ by rcases x with a | b <;> rcases y with a' | b' <;> simp [add_comm]⟩ e.1

lemma baseColorEdgeCol_def (d : ℕ) :
    baseColorEdgeCol d = (fun e : (baseColorGraph d).edgeSet ↦
      Sym2.lift ⟨fun x y ↦ match x, y with
        | Sum.inl a, Sum.inr b => a + b
        | Sum.inr b, Sum.inl a => a + b
        | Sum.inl a, Sum.inl a' => a + a'
        | Sum.inr b, Sum.inr b' => b + b',
        fun x y ↦ by rcases x with a | b <;> rcases y with a' | b' <;> simp [add_comm]⟩ e.1) := by
  rfl

@[simp] lemma baseColorEdgeCol_get_inl_inr (d : ℕ) (a b : Fin d)
    (h : (baseColorGraph d).Adj (Sum.inl a) (Sum.inr b)) :
    (baseColorEdgeCol d).get (Sum.inl a) (Sum.inr b) h = a + b := by
  rfl

@[simp] lemma baseColorEdgeCol_get_inr_inl (d : ℕ) (b a : Fin d)
    (h : (baseColorGraph d).Adj (Sum.inr b) (Sum.inl a)) :
    (baseColorEdgeCol d).get (Sum.inr b) (Sum.inl a) h = a + b := by
  rfl

theorem isProperEdgeColoring_baseColorEdgeCol (d : ℕ) :
    (baseColorGraph d).IsProperEdgeColoring (baseColorEdgeCol d) := by
  refine SimpleGraph.isProperEdgeColoring_iff_forall_adj.mpr fun x y z hy hz hcol ↦ ?_
  simp only [baseColorEdgeCol_def, Sym2.lift_mk] at hcol
  rcases x with a | b <;> rcases y with a₁ | b₁ <;> rcases z with a₂ | b₂ <;>
    simp_all [baseColorGraph_def]

theorem isProperEdgeColoring_ofFiniteGraph_baseColorGraph (d : ℕ) [NeZero d]
    [MeasurableSpace (BaseColorVert d)] [DiscreteMeasurableSpace (BaseColorVert d)] :
    (SimpleGraph.Graphing.ofFiniteGraph (baseColorGraph d)).IsProperEdgeColoring
      (baseColorEdgeCol d) :=
  SimpleGraph.Graphing.IsProperEdgeColoring.of_simpleGraph
    (isProperEdgeColoring_baseColorEdgeCol d) (fun _ ↦ MeasurableSet.of_discrete)

/-- The `d` bipartite edge-coloring circulations on `baseColorGraph d = K_{d,d}`. -/
noncomputable def baseColorCirc (d : ℕ) : Fin d → BaseColorVert d × BaseColorVert d → ℝ :=
  bipartiteColorCirc (baseColorGraph d) (baseColorBicol d) (baseColorEdgeCol d)

lemma baseColorCirc_def (d : ℕ) :
    baseColorCirc d =
      bipartiteColorCirc (baseColorGraph d) (baseColorBicol d) (baseColorEdgeCol d) := by rfl

theorem isFiniteCirculation_baseColorCirc {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    IsFiniteCirculation (baseColorGraph d) (baseColorCirc d i) :=
  isFiniteCirculation_bipartiteColorCirc hd (baseColorGraph d) (baseColorGraph_degree d)
    (baseColorBicol d) (baseColorBicol_proper d) (baseColorEdgeCol d)
    (isProperEdgeColoring_baseColorEdgeCol d) i

theorem sum_baseColorCirc_eq_zero {d : ℕ} (hd : 3 ≤ d)
    (e : BaseColorVert d × BaseColorVert d) :
    ∑ i : Fin d, baseColorCirc d i e = 0 :=
  sum_bipartiteColorCirc_eq_zero hd (baseColorGraph d) (baseColorBicol d)
    (baseColorEdgeCol d) e

theorem finiteEdgeNormSq_baseColorCirc {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    finiteEdgeNormSq (baseColorGraph d) (baseColorCirc d i) = 1 / ((d - 1 : ℕ) : ℝ) := by
  have : Nonempty (BaseColorVert d) := baseColorVert_nonempty (by omega)
  exact bipartiteColorCirc_normSq hd (baseColorGraph d) (baseColorGraph_degree d)
    (baseColorBicol d) (baseColorBicol_proper d) (baseColorEdgeCol d)
    (isProperEdgeColoring_baseColorEdgeCol d) i

theorem finiteEdgeInner_baseColorCirc_ne {d : ℕ} (hd : 3 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    finiteEdgeInner (baseColorGraph d) (baseColorCirc d i) (baseColorCirc d j) =
      -(1 / (((d - 1 : ℕ) : ℝ) ^ 2)) := by
  have : Nonempty (BaseColorVert d) := baseColorVert_nonempty (by omega)
  exact bipartiteColorCirc_inner_ne hd (baseColorGraph d) (baseColorGraph_degree d)
    (baseColorBicol d) (baseColorBicol_proper d) (baseColorEdgeCol d)
    (isProperEdgeColoring_baseColorEdgeCol d) hij

theorem baseColorCirc_last_eq_neg_sum {d : ℕ} (hd : 3 ≤ d) :
    baseColorCirc d ⟨d - 1, by omega⟩ =
      -∑ i : Fin (d - 1), baseColorCirc d ⟨i.1, by omega⟩ := by
  ext e
  have h0 := sum_baseColorCirc_eq_zero hd e
  have hsplit : ∑ i : Fin d, baseColorCirc d i e =
      (∑ i : Fin (d - 1), baseColorCirc d ⟨i.1, by omega⟩ e) +
        baseColorCirc d ⟨d - 1, by omega⟩ e := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hsplit] at h0
  simp only [Pi.neg_apply, Finset.sum_apply]
  linarith

end ColorBaseGraph

end Papers.arxiv_2512_17071
