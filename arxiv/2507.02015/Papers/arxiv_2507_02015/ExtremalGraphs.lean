module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.BasicTheory
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Extremal Graphs: Disjoint Unions and Joins of Complete and Null Graphs

This module formalizes Section 2.1 (*The two extremes*, L266--369) of Johan Kok, *Marcello's
completion of graphs* (`arXiv:2507.02015`, `Rev5-Marcello_s_completion_of_Graph_Revised.tex`):
Theorem 2 (`\label{thm2}`, `K_n ∪ K_m`), Corollary 2 (`\label{cor2}`, `G ∪ H`), Proposition 2
(`\label{prop2}`, `K_{m,n} = \mathfrak{N}_m + \mathfrak{N}_n`), Corollary 3 (`\label{cor3}`,
`G + H`), Theorem 3 (`\label{thm3}`, minimum `n` for `\varpi(K_n + \mathfrak{N}_m) = 1`), and
Theorem 4 (`\label{thm4}`, minimum `n` for `\varpi(K_n ∪ \mathfrak{N}_m) = 2`).

## Main declarations

* `theorem2_top_sum_top_fin`, `theorem2_top_sum_top`: Theorem 2 (`\label{thm2}`, L267--306).
* `corollary2_sum`: Corollary 2 (`\label{cor2}`, L308--313) for graphs of total order `≥ 3`.
* `proposition2_bot_join_bot`: Proposition 2 (`\label{prop2}`, L314--349).
* `corollary3_join`: Corollary 3 (`\label{cor3}`, L351--356).
* `theorem3_exists_min_join_bot`: Theorem 3 (`\label{thm3}`, L358--363).
* `theorem4_exists_min_sum_bot`: Theorem 4 (`\label{thm4}`, L364--369).

## Formalization Notes

None in this module (note that Corollary 2 requires total order `|V| + |W| ≥ 3`, matching the
paper's standing assumption `n ≥ 3` in Section 1/2, since `K_1 ⊕g K_1 = \mathfrak{N}_2` has
`\varpi = ∞`).
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph
open scoped Papers.arxiv_2507_02015

section Theorem2AndCorollary2

private lemma card_filter_top_sum_top_inl {n m : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun w : Fin n ⊕ Fin m ↦
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).Adj (.inl i) w)).card = n - 1 := by
  have heq : Finset.univ.filter (fun w : Fin n ⊕ Fin m ↦
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).Adj (.inl i) w) =
      (Finset.univ.erase i).image Sum.inl := by
    ext w
    rcases w with i' | j <;> simp [Finset.mem_erase, ne_comm]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma card_filter_top_sum_top_inr {n m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun w : Fin n ⊕ Fin m ↦
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).Adj (.inr j) w)).card = m - 1 := by
  have heq : Finset.univ.filter (fun w : Fin n ⊕ Fin m ↦
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))).Adj (.inr j) w) =
      (Finset.univ.erase j).image Sum.inr := by
    ext w
    rcases w with i | j' <;> simp [Finset.mem_erase, ne_comm]
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

/-- Theorem 2 (`\label{thm2}`, L267--306) on `Fin n ⊕ Fin m`: for `n ≥ 2` and `m ≥ 1`,
`\varpi(K_n ∪ K_m) = 1`. -/
theorem theorem2_top_sum_top_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    marcelloNumber ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))) = 1 := by
  let G : SimpleGraph (Fin n ⊕ Fin m) := (⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin n ⊕ Fin m)).Adj
        (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) := by simp
    rw [← h] at hadj
    exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top hne_top)
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have h1 : MarcelloGlobalStep G ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with | .inl _ => Finset.univ.image Sum.inr | .inr _ => ∅) ?_ ?_ ?_
      · rintro (i | j) ⟨w, hw⟩
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inl, Fintype.card_sum,
            Fintype.card_fin n, Fintype.card_fin m]
          omega
        · simp at hw
      · rintro (i | j)
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inl,
            Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin m]
          omega
        · simp
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · exact Or.inl (SimpleGraph.sum_adj_inl.mpr (by simpa using hne))
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)))
        · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))
        · exact Or.inl (SimpleGraph.sum_adj_inr.mpr (by simpa using hne))
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have h1 : MarcelloGlobalStep G ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with
          | .inl i => (Finset.univ.erase i).image Sum.inr
          | .inr i => {.inl i}) ?_ ?_ ?_
      · rintro (i | i) _
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inl, Fintype.card_sum,
            Fintype.card_fin m]
          omega
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inr, Fintype.card_sum,
            Fintype.card_fin m]
          omega
      · rintro (i | i)
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inl,
            Finset.card_image_of_injective _ Sum.inr_injective,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin m]
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inr, Finset.card_singleton]
          omega
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · exact Or.inl (SimpleGraph.sum_adj_inl.mpr (by simpa using hne))
        · by_cases hij : i₁ = j₂
          · subst hij; exact Or.inr (Or.inr (Finset.mem_singleton_self _))
          · exact Or.inr (Or.inl (Finset.mem_image.mpr
              ⟨j₂, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩, rfl⟩))
        · by_cases hij : j₁ = i₂
          · subst hij; exact Or.inr (Or.inl (Finset.mem_singleton_self _))
          · exact Or.inr (Or.inr (Finset.mem_image.mpr
              ⟨j₁, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, rfl⟩))
        · exact Or.inl (SimpleGraph.sum_adj_inr.mpr (by simpa using hne))
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have h1 : MarcelloGlobalStep G ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with | .inl _ => ∅ | .inr _ => Finset.univ.image Sum.inl) ?_ ?_ ?_
      · rintro (i | j) ⟨w, hw⟩
        · simp at hw
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inr, Fintype.card_sum,
            Fintype.card_fin n, Fintype.card_fin m]
          omega
      · rintro (i | j)
        · simp
        · dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_top_sum_top_inr,
            Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin n]
          omega
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · exact Or.inl (SimpleGraph.sum_adj_inl.mpr (by simpa using hne))
        · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i₁)))
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i₂)))
        · exact Or.inl (SimpleGraph.sum_adj_inr.mpr (by simpa using hne))
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)

/-- Theorem 2 (`\label{thm2}`, L267--306) on arbitrary finite vertex types: if
`max |V| |W| ≥ 2` and `min |V| |W| ≥ 1`, then `\varpi(K_V ∪ K_W) = 1`. -/
theorem theorem2_top_sum_top {V W : Type*} [Finite V] [Finite W]
    (h1 : 1 ≤ Nat.card V) (h2 : 1 ≤ Nat.card W) (h3 : 3 ≤ Nat.card V + Nat.card W) :
    marcelloNumber ((⊤ : SimpleGraph V) ⊕g (⊤ : SimpleGraph W)) = 1 := by
  have hfV : Fintype V := Fintype.ofFinite V
  have hfW : Fintype W := Fintype.ofFinite W
  simp only [Nat.card_eq_fintype_card] at h1 h2 h3
  let eV : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    ⟨Fintype.equivFin V, by simp⟩
  let eW : (⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph (Fin (Fintype.card W))) :=
    ⟨Fintype.equivFin W, by simp⟩
  rw [Iso.marcelloNumber_eq (SimpleGraph.Iso.sumCongr eV eW)]
  by_cases hV2 : 2 ≤ Fintype.card V
  · exact theorem2_top_sum_top_fin hV2 h2
  · rw [Iso.marcelloNumber_eq SimpleGraph.Iso.sumComm]
    exact theorem2_top_sum_top_fin (by omega) h1

private lemma marcelloReachable_sum_parallel {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₀ G₁ : SimpleGraph V} {H₀ H₁ : SimpleGraph W} {k : ℕ}
    (hG : MarcelloReachable G₀ k G₁) (hH : MarcelloReachable H₀ k H₁) :
    ∃ K : SimpleGraph (V ⊕ W), MarcelloReachable (G₀ ⊕g H₀) k K ∧ G₁ ⊕g H₁ ≤ K := by
  classical
  induction k generalizing G₀ H₀ with
  | zero =>
    rw [marcelloReachable_zero_iff] at hG hH
    rw [hG, hH]
    exact ⟨G₀ ⊕g H₀, MarcelloReachable.zero, le_rfl⟩
  | succ k ih =>
    cases hG with
    | @succ _ _ G' _ hstepG hrestG =>
      cases hH with
      | @succ _ _ H' _ hstepH hrestH =>
        obtain ⟨fG, hfG_mem, hfG_card, _, hG'⟩ := hstepG.exists_edgeMap
        obtain ⟨fH, hfH_mem, hfH_card, _, hH'⟩ := hstepH.exists_edgeMap
        let f : V ⊕ W → Set (V ⊕ W) :=
          Sum.elim (fun v ↦ Sum.inl '' fG v) (fun w ↦ Sum.inr '' fH w)
        have hf_mem : ∀ x, (f x).Nonempty → x ∈ activeVertices (G₀ ⊕g H₀) := by
          rintro (v | w) hx
          · simp only [f, Sum.elim_inl, Set.image_nonempty] at hx
            have hv := (mem_activeVertices_iff_not_isIsolated_not_isUniversal G₀ v).mp
              (hfG_mem v hx)
            rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
            refine ⟨fun hiso ↦ hv.1 fun u hu ↦ hiso (.inl u) (SimpleGraph.sum_adj_inl.mpr hu),
              fun huniv ↦ ?_⟩
            obtain ⟨w₀⟩ := ‹Nonempty W›
            exact SimpleGraph.not_adj_sum_inl_inr v w₀ (huniv (by simp))
          · simp only [f, Sum.elim_inr, Set.image_nonempty] at hx
            have hw := (mem_activeVertices_iff_not_isIsolated_not_isUniversal H₀ w).mp
              (hfH_mem w hx)
            rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
            refine ⟨fun hiso ↦ hw.1 fun u hu ↦ hiso (.inr u) (SimpleGraph.sum_adj_inr.mpr hu),
              fun huniv ↦ ?_⟩
            obtain ⟨v₀⟩ := ‹Nonempty V›
            exact SimpleGraph.not_adj_sum_inl_inr v₀ w (huniv (by simp)).symm
        have hf_card : ∀ x, (f x).ncard ≤ ((G₀ ⊕g H₀).neighborSet x).ncard := by
          rintro (v | w)
          · simp only [f, Sum.elim_inl, SimpleGraph.neighborSet_sum_inl,
              Set.ncard_image_of_injective _ Sum.inl_injective]
            exact hfG_card v
          · simp only [f, Sum.elim_inr, SimpleGraph.neighborSet_sum_inr,
              Set.ncard_image_of_injective _ Sum.inr_injective]
            exact hfH_card w
        obtain ⟨K₁, hK₁_step, hK₁_le⟩ := exists_marcelloGlobalStep_of_edgeMap (G₀ ⊕g H₀) f
          hf_mem hf_card
        have hsub₁ : G' ⊕g H' ≤ K₁ := by
          refine le_trans ?_ hK₁_le
          rintro (v₁ | w₁) (v₂ | w₂) hadj
          · rw [SimpleGraph.sum_adj_inl, hG', SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
            rcases hadj with h0 | ⟨hne, hv₂ | hv₁⟩
            · exact Or.inl (SimpleGraph.sum_adj_inl.mpr h0)
            · exact Or.inr ⟨Sum.inl_injective.ne hne, Or.inl ⟨v₂, hv₂, rfl⟩⟩
            · exact Or.inr ⟨Sum.inl_injective.ne hne, Or.inr ⟨v₁, hv₁, rfl⟩⟩
          · exact absurd hadj (SimpleGraph.not_adj_sum_inl_inr _ _)
          · exact absurd hadj.symm (SimpleGraph.not_adj_sum_inl_inr _ _)
          · rw [SimpleGraph.sum_adj_inr, hH', SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
            rcases hadj with h0 | ⟨hne, hw₂ | hw₁⟩
            · exact Or.inl (SimpleGraph.sum_adj_inr.mpr h0)
            · exact Or.inr ⟨Sum.inr_injective.ne hne, Or.inl ⟨w₂, hw₂, rfl⟩⟩
            · exact Or.inr ⟨Sum.inr_injective.ne hne, Or.inr ⟨w₁, hw₁, rfl⟩⟩
        obtain ⟨K₂, hK₂_reach, hK₂_le⟩ := ih hrestG hrestH
        obtain ⟨K, hK_reach, hK_le⟩ := exists_marcelloReachable_of_le hsub₁ hK₂_reach
        exact ⟨K, MarcelloReachable.succ hK₁_step hK_reach, hK₂_le.trans hK_le⟩

/-- Corollary 2 (`\label{cor2}`, L308--313): for disjoint union `G ⊕g H` of total order `≥ 3`,
`\varpi(G ∪ H) ≤ max(\varpi(G) + 1, \varpi(H) + 1)`. -/
theorem corollary2_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (h3 : 3 ≤ Nat.card (V ⊕ W)) :
    marcelloNumber (G ⊕g H) ≤ max (marcelloNumber G + 1) (marcelloNumber H + 1) := by
  by_cases hGt : marcelloNumber G = ⊤
  · simp [hGt]
  by_cases hHt : marcelloNumber H = ⊤
  · simp [hHt]
  cases isEmpty_or_nonempty V with
  | inl hemptyV =>
    have e : G ⊕g H ≃g H :=
      ⟨Equiv.emptySum V W, fun {x y} ↦ by
        rcases x with v | w
        · exact isEmptyElim v
        · rcases y with v' | w'
          · exact isEmptyElim v'
          · simp⟩
    rw [Iso.marcelloNumber_eq e]
    exact le_trans le_self_add (le_max_right _ _)
  | inr hneV =>
    cases isEmpty_or_nonempty W with
    | inl hemptyW =>
      have e : G ⊕g H ≃g G :=
        ⟨Equiv.sumEmpty V W, fun {x y} ↦ by
          rcases x with v | w
          · rcases y with v' | w'
            · simp
            · exact isEmptyElim w'
          · exact isEmptyElim w⟩
      rw [Iso.marcelloNumber_eq e]
      exact le_trans le_self_add (le_max_left _ _)
    | inr hneW =>
      have hG_eq : marcelloNumber G = (marcelloNumber G).toNat := (ENat.natCast_toNat hGt).symm
      have hH_eq : marcelloNumber H = (marcelloNumber H).toNat := (ENat.natCast_toNat hHt).symm
      obtain ⟨hG_reach, _⟩ := marcelloNumber_eq_natCast_iff.mp hG_eq
      obtain ⟨hH_reach, _⟩ := marcelloNumber_eq_natCast_iff.mp hH_eq
      let k := max (marcelloNumber G).toNat (marcelloNumber H).toNat
      obtain ⟨K, hK_reach, htop_le⟩ := marcelloReachable_sum_parallel
        (hG_reach.mono_steps (le_max_left _ _)) (hH_reach.mono_steps (le_max_right _ _))
      have hV1 : 1 ≤ Nat.card V := Nat.card_pos
      have hW1 : 1 ≤ Nat.card W := Nat.card_pos
      have hsum3 : 3 ≤ Nat.card V + Nat.card W := by rwa [Nat.card_sum] at h3
      have hK_le1 : marcelloNumber K ≤ 1 :=
        (marcelloNumber_mono htop_le).trans_eq (theorem2_top_sum_top hV1 hW1 hsum3)
      have hK_reach1 : MarcelloReachable K 1 ⊤ := marcelloNumber_le_natCast_iff.mp hK_le1
      have hGH_le : marcelloNumber (G ⊕g H) ≤ ((k + 1 : ℕ) : ℕ∞) :=
        marcelloNumber_le_natCast (hK_reach.trans hK_reach1)
      have hmax : ((k + 1 : ℕ) : ℕ∞) = max (marcelloNumber G + 1) (marcelloNumber H + 1) := by
        rw [hG_eq, hH_eq]
        dsimp only [k]
        rcases le_total (marcelloNumber G).toNat (marcelloNumber H).toNat with h | h
        · have hc : ((marcelloNumber G).toNat : ℕ∞) + 1 ≤ ((marcelloNumber H).toNat : ℕ∞) + 1 := by
            exact_mod_cast Nat.add_le_add_right h 1
          rw [max_eq_right h, max_eq_right hc, Nat.cast_add, Nat.cast_one]
        · have hc : ((marcelloNumber H).toNat : ℕ∞) + 1 ≤ ((marcelloNumber G).toNat : ℕ∞) + 1 := by
            exact_mod_cast Nat.add_le_add_right h 1
          rw [max_eq_left h, max_eq_left hc, Nat.cast_add, Nat.cast_one]
      rwa [hmax] at hGH_le

end Theorem2AndCorollary2

section Proposition2AndCorollary3

private lemma card_filter_bot_join_bot_inl {m n : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun w : Fin m ⊕ Fin n ↦
      ((⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))).Adj (.inl i) w)).card = n := by
  have heq : Finset.univ.filter (fun w : Fin m ⊕ Fin n ↦
      ((⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))).Adj (.inl i) w) =
      Finset.univ.image Sum.inr := by
    ext w
    rcases w with i' | j <;> simp
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

private lemma card_filter_bot_join_bot_inr {m n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun w : Fin m ⊕ Fin n ↦
      ((⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))).Adj (.inr j) w)).card = m := by
  have heq : Finset.univ.filter (fun w : Fin m ⊕ Fin n ↦
      ((⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))).Adj (.inr j) w) =
      Finset.univ.image Sum.inl := by
    ext w
    rcases w with i | j' <;> simp
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]

private def finShift {k : ℕ} (hk : 0 < k) (x : Fin k) (d : ℕ) : Fin k :=
  x + ⟨d % k, Nat.mod_lt d hk⟩

private lemma finShift_injective_on_Ico {k r : ℕ} (hk : 0 < k) (hr : r < k) (x : Fin k) :
    Set.InjOn (finShift hk x) (Finset.Ico 1 (r + 1)) := by
  intro d₁ hd₁ d₂ hd₂ heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hd₁ hd₂
  have h1 : d₁ % k = d₁ := Nat.mod_eq_of_lt (by omega)
  have h2 : d₂ % k = d₂ := Nat.mod_eq_of_lt (by omega)
  have hfin : (⟨d₁ % k, Nat.mod_lt d₁ hk⟩ : Fin k) = ⟨d₂ % k, Nat.mod_lt d₂ hk⟩ :=
    add_left_cancel heq
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

private lemma finShift_diff_eq {k : ℕ} (hk : 0 < k) (x y : Fin k) :
    finShift hk x (y - x).val = y := by
  ext
  simp only [finShift, Fin.val_add, Fin.val_sub, Nat.mod_mod]
  have hx : x.val < k := x.isLt
  have hy : y.val < k := y.isLt
  by_cases hxy : x.val ≤ y.val
  · have hmod : (k - x.val + y.val) % k = y.val - x.val := by
      have h1 : k - x.val + y.val = (y.val - x.val) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : x.val + (y.val - x.val) = y.val := by omega
    rw [h2, Nat.mod_eq_of_lt hy]
  · have hmod : (k - x.val + y.val) % k = k - x.val + y.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h2 : x.val + (k - x.val + y.val) = y.val + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma fin_sub_val_eq_zero_iff {k : ℕ} (x y : Fin k) :
    (y - x).val = 0 ↔ y = x := by
  rw [Fin.val_sub, Fin.ext_iff]
  have hx : x.val < k := x.isLt
  have hy : y.val < k := y.isLt
  by_cases hxy : x.val ≤ y.val
  · have h1 : k - x.val + y.val = (y.val - x.val) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma fin_sub_val_add_symm {k : ℕ} {x y : Fin k} (hne : x ≠ y) :
    (y - x).val + (x - y).val = k := by
  rw [Fin.val_sub, Fin.val_sub]
  have hx : x.val < k := x.isLt
  have hy : y.val < k := y.isLt
  have hxy : x.val ≠ y.val := Fin.val_ne_of_ne hne
  by_cases hle : x.val ≤ y.val
  · have h1 : k - x.val + y.val = (y.val - x.val) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 : k - y.val + x.val = (x.val - y.val) + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Proposition 2 (`\label{prop2}`, L314--349): for `1 ≤ m ≤ n`, the complete bipartite graph
`K_{m,n} = \mathfrak{N}_m + \mathfrak{N}_n` has `\varpi(K_{m,n}) = 1` if and only if
`(m, n) ≠ (1, 1)` and `n ≤ 2m + 1`. -/
theorem proposition2_bot_join_bot {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    marcelloNumber ((⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))) = 1 ↔
      ¬(m = 1 ∧ n = 1) ∧ n ≤ 2 * m + 1 := by
  let G : SimpleGraph (Fin m ⊕ Fin n) := (⊥ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin n))
  change marcelloNumber G = 1 ↔ _
  constructor
  · intro hvarpi
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      have htop : G = ⊤ := by
        ext (i | j) (i' | j') <;> simp [G, Fin.eq_zero]
      rw [htop, marcelloNumber_top] at hvarpi
      exact absurd hvarpi (by decide)
    · by_contra hgt
      push Not at hgt
      have hreach : MarcelloReachable G 1 ⊤ := marcelloNumber_le_natCast_iff.mp (hvarpi ▸ le_rfl)
      cases hreach with
      | succ hstep hrest =>
        rw [marcelloReachable_zero_iff] at hrest
        subst hrest
        classical
        obtain ⟨f, _, hf_card, _, heq⟩ := hstep.exists_edgeMap
        let E_inr : Finset (Sym2 (Fin n)) :=
          Finset.univ.biUnion (fun j : Fin n ↦
            (Finset.univ.filter (fun j' : Fin n ↦ (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).image
              (fun j' ↦ s(j, j')))
        have hsub : (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆ E_inr := by
          intro e he
          induction e using Sym2.ind with
          | _ j₁ j₂ =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
            have hadj : (⊤ : SimpleGraph (Fin m ⊕ Fin n)).Adj (.inr j₁) (.inr j₂) :=
              Sum.inr_injective.ne he
            rw [heq, SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
            rcases hadj with h0 | ⟨_, hj₂ | hj₁⟩
            · exact absurd h0 (by simp [G])
            · exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩, rfl⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _,
                Finset.mem_image.mpr
                  ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩, Sym2.eq_swap⟩⟩
        have hcard_le : E_inr.card ≤ n * m := by
          refine (Finset.card_biUnion_le).trans ?_
          have hterm : ∀ j : Fin n,
              ((Finset.univ.filter (fun j' : Fin n ↦
                (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).image (fun j' ↦ s(j, j'))).card ≤ m := by
            intro j
            refine (Finset.card_image_le).trans ?_
            have hinj : ((Finset.univ.filter (fun j' : Fin n ↦
                (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).image
                (Sum.inr : Fin n → Fin m ⊕ Fin n)).card =
                (Finset.univ.filter (fun j' : Fin n ↦
                  (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).card :=
              Finset.card_image_of_injective _ Sum.inr_injective
            rw [← hinj, ← Set.ncard_coe_finset]
            have hsubf : (↑((Finset.univ.filter (fun j' : Fin n ↦
                (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).image
                (Sum.inr : Fin n → Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n)) ⊆ f (.inr j) := by
              intro z hz
              simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
                Set.mem_image, Set.mem_ofPred_eq] at hz
              rcases hz with ⟨j', hj', rfl⟩
              exact hj'
            have hle := (Set.ncard_le_ncard hsubf (Set.toFinite _)).trans (hf_card (.inr j))
            dsimp only [G] at hle
            rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj] at hle
            have hdeg := card_filter_bot_join_bot_inr (m := m) j
            omega
          calc ∑ j : Fin n, ((Finset.univ.filter (fun j' : Fin n ↦
                (.inr j' : Fin m ⊕ Fin n) ∈ f (.inr j))).image (fun j' ↦ s(j, j'))).card
              ≤ ∑ _ : Fin n, m := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = n * m := by simp
        have htop_n : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = (Fintype.card (Fin n)).choose 2 :=
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two
        have hc := Finset.card_le_card hsub
        rw [htop_n, Fintype.card_fin n, Nat.choose_two_right] at hc
        have hdiv : n * (n - 1) ≤ 2 * (n * (n - 1) / 2) + 1 := by omega
        have hn1 : 1 ≤ n := by omega
        zify [hn1] at hc hdiv hgt hcard_le
        nlinarith
  · rintro ⟨hne11, hle2m1⟩
    have hn2 : 2 ≤ n := by omega
    have hne_top : G ≠ ⊤ := fun h ↦ by
      have hadj : (⊤ : SimpleGraph (Fin m ⊕ Fin n)).Adj
          (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) := by simp
      rw [← h] at hadj
      exact hadj
    refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top hne_top)
    let r₁ := min n (m - 1)
    let r₂ := min m (n - 1)
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < n := by omega
    have hr₁_lt : r₁ < m := by omega
    have hr₂_lt : r₂ < n := by omega
    let S : Fin m ⊕ Fin n → Finset (Fin m ⊕ Fin n) := fun v ↦
      match v with
      | .inl i => (Finset.Ico 1 (r₁ + 1)).image (fun d ↦ Sum.inl (finShift hm_pos i d))
      | .inr j => (Finset.Ico 1 (r₂ + 1)).image (fun d ↦ Sum.inr (finShift hn_pos j d))
    have h1 : MarcelloGlobalStep G ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap S ?_ ?_ ?_
      · rintro (i | j) ⟨w, hw⟩
        · simp only [S, Finset.mem_image, Finset.mem_Ico] at hw
          rcases hw with ⟨d, ⟨hd1, hdr⟩, _⟩
          dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_bot_join_bot_inl, Fintype.card_sum,
            Fintype.card_fin m, Fintype.card_fin n]
          omega
        · simp only [S, Finset.mem_image, Finset.mem_Ico] at hw
          rcases hw with ⟨d, ⟨hd1, hdr⟩, _⟩
          dsimp only [G]
          rw [degree_eq_card_filter_adj, card_filter_bot_join_bot_inr, Fintype.card_sum,
            Fintype.card_fin m, Fintype.card_fin n]
          omega
      · rintro (i | j)
        · dsimp only [G, S]
          rw [degree_eq_card_filter_adj, card_filter_bot_join_bot_inl,
            Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ h ↦
              finShift_injective_on_Ico hm_pos hr₁_lt i hd₁ hd₂ (Sum.inl_injective h)),
            Nat.card_Ico]
          omega
        · dsimp only [G, S]
          rw [degree_eq_card_filter_adj, card_filter_bot_join_bot_inr,
            Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ h ↦
              finShift_injective_on_Ico hn_pos hr₂_lt j hd₁ hd₂ (Sum.inr_injective h)),
            Nat.card_Ico]
          omega
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
          have hm2 : 2 ≤ m := by
            by_contra hm1
            have : m = 1 := by omega
            subst this
            exact hi_ne (Fin.ext (by omega))
          have hd_pos : 0 < (i₂ - i₁).val := by
            by_contra hd0
            exact hi_ne ((fin_sub_val_eq_zero_iff i₁ i₂).mp (by omega)).symm
          have hd_lt : (i₂ - i₁).val < m := (i₂ - i₁).isLt
          refine Or.inr (Or.inl ?_)
          simp only [S, Finset.mem_image, Finset.mem_Ico]
          exact ⟨(i₂ - i₁).val, ⟨by omega, by omega⟩,
            congrArg Sum.inl (finShift_diff_eq hm_pos i₁ i₂)⟩
        · exact Or.inl (SimpleGraph.join_adj_inl_inr i₁ j₂)
        · exact Or.inl (SimpleGraph.join_adj_inr_inl j₁ i₂)
        · have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
          let d₁ := (j₂ - j₁).val
          let d₂ := (j₁ - j₂).val
          have hd₁_pos : 0 < d₁ := by
            by_contra hd0
            exact hj_ne ((fin_sub_val_eq_zero_iff j₁ j₂).mp (by omega)).symm
          have hd₂_pos : 0 < d₂ := by
            by_contra hd0
            exact hj_ne ((fin_sub_val_eq_zero_iff j₂ j₁).mp (by omega))
          have hd_sum : d₁ + d₂ = n := fin_sub_val_add_symm hj_ne
          have hcov_r : d₁ ≤ r₂ ∨ d₂ ≤ r₂ := by omega
          rcases hcov_r with hle1 | hle2
          · refine Or.inr (Or.inl ?_)
            simp only [S, Finset.mem_image, Finset.mem_Ico]
            exact ⟨d₁, ⟨hd₁_pos, by omega⟩, congrArg Sum.inr (finShift_diff_eq hn_pos j₁ j₂)⟩
          · refine Or.inr (Or.inr ?_)
            simp only [S, Finset.mem_image, Finset.mem_Ico]
            exact ⟨d₂, ⟨hd₂_pos, by omega⟩, congrArg Sum.inr (finShift_diff_eq hn_pos j₂ j₁)⟩
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)

private lemma marcelloReachable_join_parallel {V W : Type*} [Finite V] [Finite W]
    {G₀ G₁ : SimpleGraph V} {H₀ H₁ : SimpleGraph W} {k : ℕ}
    (hG : MarcelloReachable G₀ k G₁) (hH : MarcelloReachable H₀ k H₁) :
    ∃ K : SimpleGraph (V ⊕ W), MarcelloReachable (G₀.join H₀) k K ∧ G₁.join H₁ ≤ K := by
  classical
  induction k generalizing G₀ H₀ with
  | zero =>
    rw [marcelloReachable_zero_iff] at hG hH
    rw [hG, hH]
    exact ⟨G₀.join H₀, MarcelloReachable.zero, le_rfl⟩
  | succ k ih =>
    cases hG with
    | @succ _ _ G' _ hstepG hrestG =>
      cases hH with
      | @succ _ _ H' _ hstepH hrestH =>
        obtain ⟨fG, hfG_mem, hfG_card, _, hG'⟩ := hstepG.exists_edgeMap
        obtain ⟨fH, hfH_mem, hfH_card, _, hH'⟩ := hstepH.exists_edgeMap
        let f : V ⊕ W → Set (V ⊕ W) :=
          Sum.elim (fun v ↦ Sum.inl '' fG v) (fun w ↦ Sum.inr '' fH w)
        have hf_mem : ∀ x, (f x).Nonempty → x ∈ activeVertices (G₀.join H₀) := by
          rintro (v | w) hx
          · simp only [f, Sum.elim_inl, Set.image_nonempty] at hx
            have hv := (mem_activeVertices_iff_not_isIsolated_not_isUniversal G₀ v).mp
              (hfG_mem v hx)
            rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
            refine ⟨fun hiso ↦ hv.1 fun u hu ↦ hiso (.inl u) (SimpleGraph.join_adj_inl.mpr hu),
              fun huniv ↦ hv.2 fun u hne ↦ ?_⟩
            simpa using huniv (Sum.inl_injective.ne hne)
          · simp only [f, Sum.elim_inr, Set.image_nonempty] at hx
            have hw := (mem_activeVertices_iff_not_isIsolated_not_isUniversal H₀ w).mp
              (hfH_mem w hx)
            rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
            refine ⟨fun hiso ↦ hw.1 fun u hu ↦ hiso (.inr u) (SimpleGraph.join_adj_inr.mpr hu),
              fun huniv ↦ hw.2 fun u hne ↦ ?_⟩
            simpa using huniv (Sum.inr_injective.ne hne)
        have hf_card : ∀ x, (f x).ncard ≤ ((G₀.join H₀).neighborSet x).ncard := by
          rintro (v | w)
          · have hnc : (f (.inl v)).ncard = (fG v).ncard :=
              Set.ncard_image_of_injective (fG v) Sum.inl_injective
            rw [hnc]
            have hsub : (Sum.inl '' G₀.neighborSet v : Set (V ⊕ W)) ⊆
                (G₀.join H₀).neighborSet (.inl v) := by
              rintro _ ⟨u, hu, rfl⟩
              exact SimpleGraph.join_adj_inl (H := H₀) |>.mpr hu
            have hnc2 : (Sum.inl '' G₀.neighborSet v : Set (V ⊕ W)).ncard =
                (G₀.neighborSet v).ncard :=
              Set.ncard_image_of_injective (G₀.neighborSet v) Sum.inl_injective
            exact (hfG_card v).trans (hnc2.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _)))
          · have hnc : (f (.inr w)).ncard = (fH w).ncard :=
              Set.ncard_image_of_injective (fH w) Sum.inr_injective
            rw [hnc]
            have hsub : (Sum.inr '' H₀.neighborSet w : Set (V ⊕ W)) ⊆
                (G₀.join H₀).neighborSet (.inr w) := by
              rintro _ ⟨u, hu, rfl⟩
              exact SimpleGraph.join_adj_inr (G := G₀) |>.mpr hu
            have hnc2 : (Sum.inr '' H₀.neighborSet w : Set (V ⊕ W)).ncard =
                (H₀.neighborSet w).ncard :=
              Set.ncard_image_of_injective (H₀.neighborSet w) Sum.inr_injective
            exact (hfH_card w).trans (hnc2.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _)))
        obtain ⟨K₁, hK₁_step, hK₁_le⟩ := exists_marcelloGlobalStep_of_edgeMap (G₀.join H₀) f
          hf_mem hf_card
        have hsub₁ : G'.join H' ≤ K₁ := by
          refine le_trans ?_ hK₁_le
          rintro (v₁ | w₁) (v₂ | w₂) hadj
          · rw [SimpleGraph.join_adj_inl, hG', SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
            rcases hadj with h0 | ⟨hne, hv₂ | hv₁⟩
            · exact Or.inl (SimpleGraph.join_adj_inl.mpr h0)
            · exact Or.inr ⟨Sum.inl_injective.ne hne, Or.inl ⟨v₂, hv₂, rfl⟩⟩
            · exact Or.inr ⟨Sum.inl_injective.ne hne, Or.inr ⟨v₁, hv₁, rfl⟩⟩
          · exact Or.inl (SimpleGraph.join_adj_inl_inr v₁ w₂)
          · exact Or.inl (SimpleGraph.join_adj_inr_inl w₁ v₂)
          · rw [SimpleGraph.join_adj_inr, hH', SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
            rcases hadj with h0 | ⟨hne, hw₂ | hw₁⟩
            · exact Or.inl (SimpleGraph.join_adj_inr.mpr h0)
            · exact Or.inr ⟨Sum.inr_injective.ne hne, Or.inl ⟨w₂, hw₂, rfl⟩⟩
            · exact Or.inr ⟨Sum.inr_injective.ne hne, Or.inr ⟨w₁, hw₁, rfl⟩⟩
        obtain ⟨K₂, hK₂_reach, hK₂_le⟩ := ih hrestG hrestH
        obtain ⟨K, hK_reach, hK_le⟩ := exists_marcelloReachable_of_le hsub₁ hK₂_reach
        exact ⟨K, MarcelloReachable.succ hK₁_step hK_reach, hK₂_le.trans hK_le⟩

/-- Corollary 3 (`\label{cor3}`, L351--356): for the join `G.join H` of two finite graphs,
`\varpi(G + H) ≤ max(\varpi(G), \varpi(H))`. -/
theorem corollary3_join {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    marcelloNumber (G.join H) ≤ max (marcelloNumber G) (marcelloNumber H) := by
  by_cases hGt : marcelloNumber G = ⊤
  · simp [hGt]
  by_cases hHt : marcelloNumber H = ⊤
  · simp [hHt]
  cases isEmpty_or_nonempty V with
  | inl hemptyV =>
    have e : G.join H ≃g H :=
      ⟨Equiv.emptySum V W, fun {x y} ↦ by
        rcases x with v | w
        · exact isEmptyElim v
        · rcases y with v' | w'
          · exact isEmptyElim v'
          · simp⟩
    rw [Iso.marcelloNumber_eq e]
    exact le_max_right _ _
  | inr hneV =>
    cases isEmpty_or_nonempty W with
    | inl hemptyW =>
      have e : G.join H ≃g G :=
        ⟨Equiv.sumEmpty V W, fun {x y} ↦ by
          rcases x with v | w
          · rcases y with v' | w'
            · simp
            · exact isEmptyElim w'
          · exact isEmptyElim w⟩
      rw [Iso.marcelloNumber_eq e]
      exact le_max_left _ _
    | inr hneW =>
      have hG_eq : marcelloNumber G = (marcelloNumber G).toNat := (ENat.natCast_toNat hGt).symm
      have hH_eq : marcelloNumber H = (marcelloNumber H).toNat := (ENat.natCast_toNat hHt).symm
      obtain ⟨hG_reach, _⟩ := marcelloNumber_eq_natCast_iff.mp hG_eq
      obtain ⟨hH_reach, _⟩ := marcelloNumber_eq_natCast_iff.mp hH_eq
      let k := max (marcelloNumber G).toNat (marcelloNumber H).toNat
      obtain ⟨K, hK_reach, htop_le⟩ := marcelloReachable_join_parallel
        (hG_reach.mono_steps (le_max_left _ _)) (hH_reach.mono_steps (le_max_right _ _))
      have htop_join : (⊤ : SimpleGraph (V ⊕ W)) =
          (⊤ : SimpleGraph V).join (⊤ : SimpleGraph W) := by
        ext (v₁ | w₁) (v₂ | w₂) <;> simp
      have hK_top : K = ⊤ := top_le_iff.mp (htop_join ▸ htop_le)
      subst hK_top
      have hGH_le : marcelloNumber (G.join H) ≤ (k : ℕ∞) := marcelloNumber_le_natCast hK_reach
      have hmax : (k : ℕ∞) = max (marcelloNumber G) (marcelloNumber H) := by
        rw [hG_eq, hH_eq]
        norm_cast
      rwa [hmax] at hGH_le

end Proposition2AndCorollary3

section Theorems3And4

private lemma marcelloNumber_top_join_bot_eq_one {n m : ℕ} (hm : 2 ≤ m)
    (hprop : marcelloNumber ((⊥ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m))) = 1) :
    marcelloNumber ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m))) = 1 := by
  have hle : (⊥ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m)) ≤
      (⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m)) := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp_all
  have hne_top : (⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m)) ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin n ⊕ Fin m)).Adj
        (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) := by simp
    rw [← h] at hadj
    exact hadj
  exact le_antisymm ((marcelloNumber_mono hle).trans_eq hprop)
    (one_le_marcelloNumber_of_ne_top hne_top)

/-- Theorem 3 (`\label{thm3}`, L358--363): for every `m ≥ 2`, there exists a minimum `n ≥ 1`
such that `\varpi(K_n + \mathfrak{N}_m) = 1`. -/
theorem theorem3_exists_min_join_bot {m : ℕ} (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      marcelloNumber ((⊤ : SimpleGraph (Fin n₀)).join (⊥ : SimpleGraph (Fin m))) = 1 ∧
      ∀ n, 1 ≤ n →
        marcelloNumber ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m))) = 1 → n₀ ≤ n := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧
      marcelloNumber ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin m))) = 1 := by
    refine ⟨m, by omega, marcelloNumber_top_join_bot_eq_one hm ?_⟩
    exact (proposition2_bot_join_bot (by omega) le_rfl).mpr ⟨by omega, by omega⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun n hn1 hn ↦ Nat.find_min' hex ⟨hn1, hn⟩⟩

private lemma marcelloNumber_top_sum_bot_succ_eq_two {m : ℕ} (hm : 2 ≤ m) :
    marcelloNumber ((⊤ : SimpleGraph (Fin (m + 1))) ⊕g (⊥ : SimpleGraph (Fin m))) = 2 := by
  classical
  let G : SimpleGraph (Fin (m + 1) ⊕ Fin m) :=
    (⊤ : SimpleGraph (Fin (m + 1))) ⊕g (⊥ : SimpleGraph (Fin m))
  change marcelloNumber G = 2
  refine le_antisymm ?_ ?_
  · let f : Fin (m + 1) ⊕ Fin m → Set (Fin (m + 1) ⊕ Fin m) :=
      fun v ↦ match v with | .inl _ => Set.range Sum.inr | .inr _ => ∅
    have hf_mem : ∀ v, (f v).Nonempty → v ∈ activeVertices G := by
      rintro (i | j) hv
      · rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
        refine ⟨fun hiso ↦ ?_, fun huniv ↦ ?_⟩
        · by_cases hi : i.1 + 1 < m + 1
          · refine hiso (.inl ⟨i.1 + 1, hi⟩) (SimpleGraph.sum_adj_inl.mpr ?_)
            simp only [top_adj, ne_eq, Fin.ext_iff]
            omega
          · refine hiso (.inl ⟨0, by omega⟩) (SimpleGraph.sum_adj_inl.mpr ?_)
            simp only [top_adj, ne_eq, Fin.ext_iff]
            omega
        · exact SimpleGraph.not_adj_sum_inl_inr i ⟨0, by omega⟩ (huniv (by simp))
      · simp [f] at hv
    have hf_card : ∀ v, (f v).ncard ≤ (G.neighborSet v).ncard := by
      rintro (i | j)
      · simp only [f, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin m]
        rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj]
        have heq : Finset.univ.filter (fun w : Fin (m + 1) ⊕ Fin m ↦ G.Adj (.inl i) w) =
            (Finset.univ.erase i).image Sum.inl := by
          ext (i' | j') <;> simp [G, Finset.mem_erase, ne_comm]
        rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin (m + 1)]
        omega
      · simp [f]
    obtain ⟨G₁, hG₁_step, hG₁_le⟩ := exists_marcelloGlobalStep_of_edgeMap G f hf_mem hf_card
    have hjoin_le : (⊤ : SimpleGraph (Fin (m + 1))).join (⊥ : SimpleGraph (Fin m)) ≤ G₁ := by
      refine le_trans ?_ hG₁_le
      rintro (i₁ | j₁) (i₂ | j₂) hadj
      · exact Or.inl (SimpleGraph.sum_adj_inl.mpr (SimpleGraph.join_adj_inl.mp hadj))
      · exact Or.inr ⟨by simp, Or.inl ⟨j₂, rfl⟩⟩
      · exact Or.inr ⟨by simp, Or.inr ⟨j₁, rfl⟩⟩
      · exact absurd hadj (by simp)
    have hG₁_le1 : marcelloNumber G₁ ≤ 1 := by
      refine (marcelloNumber_mono hjoin_le).trans_eq ?_
      refine marcelloNumber_top_join_bot_eq_one hm ?_
      rw [Iso.marcelloNumber_eq SimpleGraph.Iso.joinComm]
      exact (proposition2_bot_join_bot (by omega) (by omega)).mpr ⟨by omega, by omega⟩
    have hG₁_reach : MarcelloReachable G₁ 1 ⊤ := marcelloNumber_le_natCast_iff.mp hG₁_le1
    exact marcelloNumber_le_natCast (MarcelloReachable.succ hG₁_step hG₁_reach)
  · refine claim4_two_isolated ?_
    have hsub : Set.range (Sum.inr : Fin m → Fin (m + 1) ⊕ Fin m) ⊆
        {v : Fin (m + 1) ⊕ Fin m | G.IsIsolated v} := by
      rintro _ ⟨j, rfl⟩ (i | j') hadj
      · exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm
      · exact hadj
    have hcard : (Set.range (Sum.inr : Fin m → Fin (m + 1) ⊕ Fin m)).ncard = m := by
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin m]
    rw [← hcard] at hm
    exact hm.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Theorem 4 (`\label{thm4}`, L364--369): for every `m ≥ 2`, there exists a minimum `n ≥ 2`
such that `\varpi(K_n ∪ \mathfrak{N}_m) = 2`. -/
theorem theorem4_exists_min_sum_bot {m : ℕ} (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      marcelloNumber ((⊤ : SimpleGraph (Fin n₀)) ⊕g (⊥ : SimpleGraph (Fin m))) = 2 ∧
      ∀ n, 2 ≤ n →
        marcelloNumber ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m))) = 2 → n₀ ≤ n := by
  classical
  have hex : ∃ n : ℕ, 2 ≤ n ∧
      marcelloNumber ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m))) = 2 :=
    ⟨m + 1, by omega, marcelloNumber_top_sum_bot_succ_eq_two hm⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun n hn2 hn ↦ Nat.find_min' hex ⟨hn2, hn⟩⟩

end Theorems3And4

end Papers.arxiv_2507_02015
