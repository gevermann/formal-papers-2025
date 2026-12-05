module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.SpidersAndCycles

import Mathlib.Tactic.FinCases

/-!
# Pairwise Incomparability Among 6-Vertex Trees in the Rainbow-Forbidden Preorder

Formalizes Section 4.3 (`Theorem \ref{P6C4S311S221}`) of `arXiv:2502.00667`, establishing all six
non-comparability directions among the three $6$-vertex trees $S_{2,2,1}$, $S_{3,1,1}$, and $P_6$:
- $S_{3,1,1} \not\le S_{2,2,1}$ (`not_rainbowPreorder_spider311_spider221`);
- $P_6 \not\le S_{2,2,1}$ (`not_rainbowPreorder_pathGraph_six_spider221`);
- $S_{2,2,1} \not\le S_{3,1,1}$ (`not_rainbowPreorder_spider221_spider311`);
- $P_6 \not\le S_{3,1,1}$ (`not_rainbowPreorder_pathGraph_six_spider311`);
- $S_{3,1,1} \not\le P_6$ (`not_rainbowPreorder_spider311_pathGraph_six`);
- $S_{2,2,1} \not\le P_6$ (`not_rainbowPreorder_spider221_pathGraph_six`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider311_spider221`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_six_spider221`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider221_spider311`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_six_spider311`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider311_pathGraph_six`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider221_pathGraph_six`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 4.3
(lines 1783–1952): Theorem `\label{P6C4S311S221}`.

## Formalization Notes

- In the proof of Theorem `\label{P6C4S311S221}` (1) (L1825, L1839) and (2) (L1855, L1874), the
  without-loss-of-generality assumptions $t \ge 4$ and $t \ge 5$ require $t \ge 5$ and $t \ge 6$
  respectively so that $x_3$ is distinct from $y$ and $x_{t-2}$; replacing $t$ by $\max(t, 5)$ and
  $\max(t, 6)$ leaves both statements unchanged.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

private lemma topGet_comm {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (huv : u ≠ v) (hvu : v ≠ u) : C.get u v huv = C.get v u hvu :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma topGet_congr {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

private lemma topGet_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := (topGet_congr C h₁ h₂ hu hv).trans hc

private lemma topGet_swap_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = v₂) (hv : v₁ = u₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := by subst hu; subst hv; exact (topGet_comm C h₁ h₂).trans hc

private lemma not_isRainbowFree_pathGraph_six_of_inj {V : Type*} (C : TopEdgeLabeling V ℕ)
    (x : Fin 6 → V) (hx : Function.Injective x)
    (hcol : ∀ i : Fin 5, C.get (x i.castSucc) (x i.succ)
      (hx.ne (by fin_cases i <;> decide)) = i.val + 1) : ¬ C.IsRainbowFree (pathGraph 6) := by
  rw [EdgeLabeling.not_isRainbowFree_iff]
  let g := copyPathTop x hx
  have hg : ∀ a : Fin 6, g a = x a := copyPathTop_apply x hx
  refine ⟨g, isRainbowCopy_of_five_edges C g (s₁ := s(0, 1)) (s₂ := s(1, 2)) (s₃ := s(2, 3))
    (s₄ := s(3, 4)) (s₅ := s(4, 5)) (c₁ := 1) (c₂ := 2) (c₃ := 3) (c₄ := 4) (c₅ := 5) ?_
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ i j =>
  change (pathGraph 6).Adj i j at hs
  change _ ∧ C.get (g i) (g j) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ _ (hg 0) (hg 1) (hcol 0)⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ _ (hg 1) (hg 0) (hcol 0)⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ _ (hg 1) (hg 2) (hcol 1)⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ _ (hg 2) (hg 1) (hcol 1)⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ _ (hg 2) (hg 3) (hcol 2)⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ _ (hg 3) (hg 2) (hcol 2)⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ _ (hg 3) (hg 4) (hcol 3)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap,
        topGet_swap_eq C _ _ (hg 4) (hg 3) (hcol 3)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, topGet_eq C _ _ (hg 4) (hg 5) (hcol 4)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap,
        topGet_swap_eq C _ _ (hg 5) (hg 4) (hcol 4)⟩)))

/-- The spider $S_{3,1,1}$ does not precede $S_{2,2,1}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider311_spider221 :
    ¬ RainbowPreorder (spiderGraph 3 1 1) (spiderGraph 2 2 1) :=
  fun h ↦ not_rainbowPreorder_spider311_cycleGraph_four
    (h.trans (rainbowPreorder_spider221_cycleGraph (by omega)))

private def starPlusSingleEdgeVal (m a b : ℕ) : ℕ :=
  if a = 0 ∧ 1 ≤ b ∧ b ≤ m - 1 then b
  else if b = 0 ∧ 1 ≤ a ∧ a ≤ m - 1 then a
  else if (a = m - 1 ∧ b = m) ∨ (b = m - 1 ∧ a = m) then m
  else m + 1

private lemma exists_starPlusSingleEdge_labeling {m : ℕ} (hm : 5 ≤ m) :
    ∃ C : TopEdgeLabeling (Fin (m + 1)) ℕ, m + 1 ≤ C.colorCount ∧
      C.IsRainbowFree (pathGraph 6) ∧
      ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
        C.get u v huv = starPlusSingleEdgeVal m u.val v.val := by
  let c0 : Sym2 (Fin (m + 1)) → ℕ := Sym2.lift ⟨fun u v ↦ starPlusSingleEdgeVal m u.val v.val,
    fun u v ↦ by dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega⟩
  let C : TopEdgeLabeling (Fin (m + 1)) ℕ := EdgeLabeling.ofSym2 ⊤ c0
  have hget : ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
      C.get u v huv = starPlusSingleEdgeVal m u.val v.val :=
    fun _ _ _ ↦ EdgeLabeling.ofSym2_get ⊤ _ _
  have edge_real : ∀ (a b c : ℕ), a < m + 1 → b < m + 1 → a ≠ b →
      starPlusSingleEdgeVal m a b = c →
      ∃ e : (⊤ : SimpleGraph (Fin (m + 1))).edgeSet, C e = c := by
    intro a b c ha hb hab hval
    obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1), u.val = a := ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin (m + 1), v.val = b := ⟨⟨b, hb⟩, rfl⟩
    have huv : u ≠ v := fun h ↦ hab (hu ▸ hv ▸ congrArg Fin.val h)
    exact ⟨⟨s(u, v), huv⟩, (hget u v huv).trans (by rw [hu, hv]; exact hval)⟩
  refine ⟨C, C.le_colorCount_of_injective_fin C.finite_usedColors
    (fun i : Fin (m + 1) ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_,
    fun f hf ↦ ?_, hget⟩
  · have hi := i.isLt
    by_cases hi1 : i.val + 1 ≤ m - 1
    · exact edge_real 0 (i.val + 1) (i.val + 1) (by omega) (by omega) (by omega)
        (by dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    · by_cases hi2 : i.val + 1 = m
      · exact edge_real (m - 1) m (i.val + 1) (by omega) (by omega) (by omega)
          (by dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
      · exact edge_real 1 2 (i.val + 1) (by omega) (by omega) (by omega)
          (by dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
  · have hnon0 : ∀ {i j : Fin 6} (hij : (pathGraph 6).Adj i j), (f i).val ≠ 0 → (f j).val ≠ 0 →
        C.get (f i) (f j) (f.toHom.map_adj hij) = m ∨
        C.get (f i) (f j) (f.toHom.map_adj hij) = m + 1 := fun hij hi hj ↦ by
      rw [hget]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega
    let s := Finset.univ.filter fun i : Fin 5 ↦ (f i.castSucc).val ≠ 0 ∧ (f i.succ).val ≠ 0
    let sc := Finset.univ.filter fun i : Fin 5 ↦ (f i.castSucc).val = 0 ∨ (f i.succ).val = 0
    have hcompl : sc.card ≤ 2 := by
      by_cases h0 : ∃ a : Fin 6, (f a).val = 0
      · obtain ⟨a, ha⟩ := h0
        have hsub : sc ⊆ Finset.univ.filter fun i : Fin 5 ↦ i.castSucc = a ∨ i.succ = a := by
          intro i hi; simp only [sc, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.imp (fun h ↦ f.injective (Fin.ext (h.trans ha.symm)))
            (fun h ↦ f.injective (Fin.ext (h.trans ha.symm)))
        exact (Finset.card_le_card hsub).trans (by fin_cases a <;> decide)
      · push Not at h0
        rw [show sc = ∅ by ext i; simp [sc, h0]]; decide
    have hdisj : Disjoint s sc := by
      rw [Finset.disjoint_filter]; intro _ _ _ h2; rcases h2 with h | h <;> tauto
    have hunion : s ∪ sc = Finset.univ := by
      ext i; simp only [s, sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h1 : (f i.castSucc).val = 0 <;> by_cases h2 : (f i.succ).val = 0 <;> tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at hsum
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < s.card)
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂ hi₃
    have hadj : ∀ i : Fin 5, (pathGraph 6).Adj i.castSucc i.succ :=
      fun i ↦ pathGraph_adj.mpr (Or.inl rfl)
    have hs_ne : ∀ {i j : Fin 5}, i ≠ j → s(i.castSucc, i.succ) ≠ s(j.castSucc, j.succ) := by
      intro i j hij h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hij (Fin.castSucc_injective 5 h1)
      · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at v1 v2; omega
    rcases hnon0 (hadj i₁) hi₁.1 hi₁.2 with c1 | c1 <;>
      rcases hnon0 (hadj i₂) hi₂.1 hi₂.2 with c2 | c2 <;>
      rcases hnon0 (hadj i₃) hi₃.1 hi₃.2 with c3 | c3 <;>
      first
      | exact hf.ne_of_adj (hadj i₁) (hadj i₂) (hs_ne h12) (c1.trans c2.symm)
      | exact hf.ne_of_adj (hadj i₁) (hadj i₃) (hs_ne h13) (c1.trans c3.symm)
      | exact hf.ne_of_adj (hadj i₂) (hadj i₃) (hs_ne h23) (c2.trans c3.symm)

/-- The $6$-vertex path $P_6$ does not precede $S_{2,2,1}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_pathGraph_six_spider221 :
    ¬ RainbowPreorder (pathGraph 6) (spiderGraph 2 2 1) := by
  intro hpre
  refine not_rainbowPreorder_of_forall_finite (fun t _ ↦ ?_)
    (hpre.trans (rainbowPreorder_spider221_cycleGraph (by omega : 4 ≤ 4)))
  obtain ⟨m, hm, htm⟩ : ∃ m : ℕ, 5 ≤ m ∧ t ≤ m := ⟨max t 5, le_max_right t 5, le_max_left t 5⟩
  obtain ⟨C, hcnt, hfree, hget⟩ := exists_starPlusSingleEdge_labeling hm
  refine ⟨Fin (m + 1), inferInstance, ℕ, C, le_trans htm (le_trans (Nat.le_succ m) hcnt),
    hfree, ?_⟩
  rw [EdgeLabeling.not_isRainbowFree_iff]
  obtain ⟨u0, hu0⟩ : ∃ u : Fin (m + 1), u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u : Fin (m + 1), u.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨um, hum⟩ : ∃ u : Fin (m + 1), u.val = m := ⟨⟨m, by omega⟩, rfl⟩
  obtain ⟨um1, hum1⟩ : ∃ u : Fin (m + 1), u.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  let xs : Fin 4 → Fin (m + 1) := ![u0, u1, um, um1]
  have hxs_inj : Function.Injective xs := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> dsimp [xs] at hv <;> first | rfl | omega
  let g := copyCycleTop xs hxs_inj
  refine ⟨g, isRainbowCopy_cycle_of_injective (by omega) C g ?_⟩
  have hnext4 : ∀ a : Fin 4, cycNext a =
      match a with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := fun a ↦ by
    apply Fin.ext; rw [cycNext_val]; fin_cases a <;> decide
  have hcol : ∀ a : Fin 4, cycEdgeColorFin (by omega) C g a =
      match a with | 0 => 1 | 1 => m + 1 | 2 => m | 3 => m - 1 := fun a ↦ by
    have hne : xs a ≠ xs (cycNext a) := hxs_inj.ne (cycNext_ne (by omega) a).symm
    rw [cycEdgeColorFin_eq (by omega) C g a (by
      rw [copyCycleTop_apply, copyCycleTop_apply]; exact hne),
      topGet_congr C _ hne (copyCycleTop_apply _ _ a) (copyCycleTop_apply _ _ (cycNext a)),
      hget, hnext4 a]
    fin_cases a
    · change starPlusSingleEdgeVal m u0.val u1.val = 1
      rw [hu0, hu1]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega
    · change starPlusSingleEdgeVal m u1.val um.val = m + 1
      rw [hu1, hum]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega
    · change starPlusSingleEdgeVal m um.val um1.val = m
      rw [hum, hum1]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega
    · change starPlusSingleEdgeVal m um1.val u0.val = m - 1
      rw [hum1, hu0]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega
  intro a b hab; rw [hcol a, hcol b] at hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | omega

private def starPlusSingleEdge2Val (m a b : ℕ) : ℕ :=
  if a = 0 ∧ 1 ≤ b ∧ b ≤ m - 2 then b
  else if b = 0 ∧ 1 ≤ a ∧ a ≤ m - 2 then a
  else if (a = m - 1 ∧ b = m) ∨ (b = m - 1 ∧ a = m) then m - 1
  else m

private lemma exists_starPlusSingleEdge2_labeling {m : ℕ} (hm : 5 ≤ m) :
    ∃ C : TopEdgeLabeling (Fin (m + 1)) ℕ, m ≤ C.colorCount ∧
      ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
        C.get u v huv = starPlusSingleEdge2Val m u.val v.val := by
  let c0 : Sym2 (Fin (m + 1)) → ℕ := Sym2.lift ⟨fun u v ↦ starPlusSingleEdge2Val m u.val v.val,
    fun u v ↦ by dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega⟩
  let C : TopEdgeLabeling (Fin (m + 1)) ℕ := EdgeLabeling.ofSym2 ⊤ c0
  have hget : ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
      C.get u v huv = starPlusSingleEdge2Val m u.val v.val :=
    fun _ _ _ ↦ EdgeLabeling.ofSym2_get ⊤ _ _
  have edge_real : ∀ (a b c : ℕ), a < m + 1 → b < m + 1 → a ≠ b →
      starPlusSingleEdge2Val m a b = c →
      ∃ e : (⊤ : SimpleGraph (Fin (m + 1))).edgeSet, C e = c := by
    intro a b c ha hb hab hval
    obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1), u.val = a := ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin (m + 1), v.val = b := ⟨⟨b, hb⟩, rfl⟩
    have huv : u ≠ v := fun h ↦ hab (hu ▸ hv ▸ congrArg Fin.val h)
    exact ⟨⟨s(u, v), huv⟩, (hget u v huv).trans (by rw [hu, hv]; exact hval)⟩
  refine ⟨C, C.le_colorCount_of_injective_fin C.finite_usedColors
    (fun i : Fin m ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_, hget⟩
  have hi := i.isLt
  by_cases hi1 : i.val + 1 ≤ m - 2
  · exact edge_real 0 (i.val + 1) (i.val + 1) (by omega) (by omega) (by omega)
      (by dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
  · by_cases hi2 : i.val + 1 = m - 1
    · exact edge_real (m - 1) m (i.val + 1) (by omega) (by omega) (by omega)
        (by dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
    · exact edge_real 1 2 (i.val + 1) (by omega) (by omega) (by omega)
        (by dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)

/-- The spider $S_{2,2,1}$ does not precede $S_{3,1,1}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider221_spider311 :
    ¬ RainbowPreorder (spiderGraph 2 2 1) (spiderGraph 3 1 1) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  obtain ⟨m, hm, htm⟩ : ∃ m : ℕ, 5 ≤ m ∧ t ≤ m := ⟨max t 5, le_max_right t 5, le_max_left t 5⟩
  obtain ⟨C0, hcnt, hget⟩ := exists_starPlusSingleEdge2_labeling hm
  refine ⟨Fin (m + 1), inferInstance, ℕ, C0, le_trans htm hcnt, fun f hf ↦ ?_, fun hfree ↦ ?_⟩
  · have hf0 : (f (s221Vert 0)).val = 0 := by
      by_contra hne0; have hf0_lt := (f (s221Vert 0)).isLt
      have huniq : ∃ y₀ : Fin (m + 1), ∀ y (hxy : f (s221Vert 0) ≠ y),
          C0.get (f (s221Vert 0)) y hxy ≠ m → y = y₀ := by
        by_cases h1 : (f (s221Vert 0)).val ≤ m - 2
        · refine ⟨⟨0, by omega⟩, fun y hxy hc ↦ Fin.ext ?_⟩
          have := y.isLt; rw [hget] at hc; dsimp [starPlusSingleEdge2Val] at hc ⊢
          split_ifs at hc <;> omega
        · by_cases h2 : (f (s221Vert 0)).val = m - 1
          · refine ⟨⟨m, by omega⟩, fun y hxy hc ↦ Fin.ext ?_⟩
            have := y.isLt; rw [hget] at hc; dsimp [starPlusSingleEdge2Val] at hc ⊢
            split_ifs at hc <;> omega
          · refine ⟨⟨m - 1, by omega⟩, fun y hxy hc ↦ Fin.ext ?_⟩
            have := y.isLt; rw [hget] at hc; dsimp [starPlusSingleEdge2Val] at hc ⊢
            split_ifs at hc <;> omega
      obtain ⟨y₀, hy₀⟩ := huniq
      exact false_of_three_rainbow_of_unique C0 hf
        (w := s221Vert 0) (w₁ := s221Vert 1) (w₂ := s221Vert 3) (w₃ := s221Vert 5)
        (s221Vert_ne (by decide)) (s221Vert_ne (by decide)) (s221Vert_ne (by decide))
        s221Vert_adj_01 s221Vert_adj_03 s221Vert_adj_05 hy₀
    have hleg2 : ∀ {a b : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
        (h0a : (spiderGraph 2 2 1).Adj (s221Vert 0) a)
        (hab : (spiderGraph 2 2 1).Adj a b), s221Vert 0 ≠ b →
        C0.get (f (s221Vert 0)) (f a) (f.toHom.map_adj h0a) = m ∨
        C0.get (f a) (f b) (f.toHom.map_adj hab) = m := fun {a b} h0a hab h0b ↦ by
      have hfa0 : (f a).val ≠ 0 := fun h ↦ f.injective.ne h0a.ne (Fin.ext (hf0.trans h.symm))
      have hfb0 : (f b).val ≠ 0 := fun h ↦ f.injective.ne h0b (Fin.ext (hf0.trans h.symm))
      by_cases hfa_le : (f a).val ≤ m - 2
      · right; rw [hget]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega
      · left; rw [hget]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega
    rcases hleg2 (a := s221Vert 1) (b := s221Vert 2)
        s221Vert_adj_01 s221Vert_adj_12 (s221Vert_ne (by decide)) with h1 | h1 <;>
      rcases hleg2 (a := s221Vert 3) (b := s221Vert 4)
        s221Vert_adj_03 s221Vert_adj_34 (s221Vert_ne (by decide)) with h2 | h2 <;>
      first
      | exact hf.ne_of_adj s221Vert_adj_01 s221Vert_adj_03
          (by simp [Sigma.ext_iff]) (h1.trans h2.symm)
      | exact hf.ne_of_adj s221Vert_adj_01 s221Vert_adj_34
          (by simp [Sigma.ext_iff]) (h1.trans h2.symm)
      | exact hf.ne_of_adj s221Vert_adj_12 s221Vert_adj_03
          (by simp [Sigma.ext_iff]) (h1.trans h2.symm)
      | exact hf.ne_of_adj s221Vert_adj_12 s221Vert_adj_34
          (by simp [Sigma.ext_iff]) (h1.trans h2.symm)
  · obtain ⟨u0, hu0⟩ : ∃ u : Fin (m + 1), u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨u1, hu1⟩ : ∃ u : Fin (m + 1), u.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u : Fin (m + 1), u.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
    obtain ⟨u3, hu3⟩ : ∃ u : Fin (m + 1), u.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
    obtain ⟨um1, hum1⟩ : ∃ u : Fin (m + 1), u.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
    obtain ⟨um, hum⟩ : ∃ u : Fin (m + 1), u.val = m := ⟨⟨m, by omega⟩, rfl⟩
    have vne : ∀ {x y : Fin (m + 1)}, x.val ≠ y.val → x ≠ y := fun h he ↦ h (congrArg Fin.val he)
    exact false_of_spider311 C0 hfree (v₀ := u0) (v₁ := u3) (v₂ := um1) (v₃ := um) (v₄ := u1)
      (v₅ := u2) (c₁ := 3) (c₂ := m) (c₃ := m - 1) (c₄ := 1) (c₅ := 2)
      (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
      (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
      (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
      (by rw [hget, hu0, hu3]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
      (by rw [hget, hu3, hum1]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
      (by rw [hget, hum1, hum]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
      (by rw [hget, hu0, hu1]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
      (by rw [hget, hu0, hu2]; dsimp [starPlusSingleEdge2Val]; split_ifs <;> omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The $6$-vertex path $P_6$ does not precede $S_{3,1,1}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_pathGraph_six_spider311 :
    ¬ RainbowPreorder (pathGraph 6) (spiderGraph 3 1 1) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  obtain ⟨m, hm, htm⟩ : ∃ m : ℕ, 5 ≤ m ∧ t ≤ m := ⟨max t 5, le_max_right t 5, le_max_left t 5⟩
  obtain ⟨C, hcnt, hfreeP6, hget⟩ := exists_starPlusSingleEdge_labeling hm
  refine ⟨Fin (m + 1), inferInstance, ℕ, C, le_trans htm (le_trans (Nat.le_succ m) hcnt),
    hfreeP6, fun hfree ↦ ?_⟩
  obtain ⟨u0, hu0⟩ : ∃ u : Fin (m + 1), u.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u : Fin (m + 1), u.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u : Fin (m + 1), u.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u : Fin (m + 1), u.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
  obtain ⟨um1, hum1⟩ : ∃ u : Fin (m + 1), u.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  obtain ⟨um, hum⟩ : ∃ u : Fin (m + 1), u.val = m := ⟨⟨m, by omega⟩, rfl⟩
  have vne : ∀ {x y : Fin (m + 1)}, x.val ≠ y.val → x ≠ y := fun h he ↦ h (congrArg Fin.val he)
  exact false_of_spider311 C hfree (v₀ := u0) (v₁ := um1) (v₂ := um) (v₃ := u3) (v₄ := u1)
    (v₅ := u2) (c₁ := m - 1) (c₂ := m) (c₃ := m + 1) (c₄ := 1) (c₅ := 2)
    (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
    (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
    (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega)) (vne (by omega))
    (by rw [hget, hu0, hum1]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    (by rw [hget, hum1, hum]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    (by rw [hget, hum, hu3]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    (by rw [hget, hu0, hu1]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    (by rw [hget, hu0, hu2]; dsimp [starPlusSingleEdgeVal]; split_ifs <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The spider $S_{3,1,1}$ does not precede $P_6$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider311_pathGraph_six :
    ¬ RainbowPreorder (spiderGraph 3 1 1) (pathGraph 6) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  let c0 : Sym2 (Fin 6 ⊕ (Fin t × Bool)) → ℕ := Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl a, .inl b =>
        if b.val = a.val + 1 then a.val + 1 else if a.val = b.val + 1 then b.val + 1 else 2
    | .inr p, .inr q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 6 + p.1.val else 2
    | _, _ => 2, by
    intro u v; rcases u with a | p <;> rcases v with b | q
    · dsimp; split_ifs <;> omega
    · rfl
    · rfl
    · dsimp; by_cases hpq : p.1 = q.1
      · rw [hpq]; by_cases hb : p.2 = q.2 <;> simp [hb, eq_comm]
      · simp [hpq, Ne.symm hpq]⟩
  let C : TopEdgeLabeling (Fin 6 ⊕ (Fin t × Bool)) ℕ := EdgeLabeling.ofSym2 ⊤ c0
  have hcnt : 5 + t ≤ C.colorCount := by
    refine C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun i : Fin (5 + t) ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_
    by_cases hi : i.val < 5
    · refine ⟨⟨s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩),
        fun h ↦ by injection h with h; have := congrArg Fin.val h; dsimp at this; omega⟩, ?_⟩
      change c0 s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩) = i.val + 1
      dsimp [c0]; simp
    · let j : Fin t := ⟨i.val - 5, by omega⟩
      refine ⟨⟨s(.inr (j, false), .inr (j, true)), by simp⟩, ?_⟩
      change c0 s(.inr (j, false), .inr (j, true)) = i.val + 1
      simpa [c0, j] using (by omega : 6 + (i.val - 5) = i.val + 1)
  refine ⟨Fin 6 ⊕ (Fin t × Bool), inferInstance, ℕ, C,
    le_trans (by omega : t ≤ 5 + t) hcnt, fun f hf ↦ ?_,
    not_isRainbowFree_pathGraph_six_of_inj C Sum.inl Sum.inl_injective fun i ↦ by
      rw [EdgeLabeling.ofSym2_get]; dsimp [c0]; simp⟩
  have hne2 : ∀ {u v : Fin 6 ⊕ (Fin t × Bool)} (huv : u ≠ v), C.get u v huv ≠ 2 →
      (∃ a b : Fin 6, u = .inl a ∧ v = .inl b ∧
        ((b.val = a.val + 1 ∧ a.val ≠ 1) ∨ (a.val = b.val + 1 ∧ b.val ≠ 1))) ∨
      (∃ (j : Fin t) (b : Bool), u = .inr (j, b) ∧ v = .inr (j, !b)) := by
    intro u v huv hc; rw [EdgeLabeling.ofSym2_get] at hc
    rcases u with a | ⟨j₁, b₁⟩ <;> rcases v with b | ⟨j₂, b₂⟩
    · left; refine ⟨a, b, rfl, rfl, ?_⟩; dsimp [c0] at hc; split_ifs at hc with h1 h2
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h2, by omega⟩
      · exact (hc rfl).elim
    · exact (hc rfl).elim
    · exact (hc rfl).elim
    · right; dsimp [c0] at hc; split_ifs at hc with h
      · obtain ⟨rfl, hb⟩ := h; refine ⟨j₁, b₁, rfl, ?_⟩; cases b₁ <;> cases b₂ <;> simp_all
      · exact (hc rfl).elim
  have huniq_non34 : ∀ {x : Fin 6 ⊕ (Fin t × Bool)}, x ≠ .inl 3 → x ≠ .inl 4 →
      ∃ y₀, ∀ y (hxy : x ≠ y), C.get x y hxy ≠ 2 → y = y₀ := by
    intro x hx3 hx4; rcases x with a | ⟨j, b⟩
    · fin_cases a
      · refine ⟨.inl 1, fun y hxy hc ↦ ?_⟩
        rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨hb', _⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
        · cases ha'; exact congrArg Sum.inl (Fin.ext (by dsimp at hb'; omega))
        · cases ha'; dsimp at hb'; omega
        · cases h
      · refine ⟨.inl 0, fun y hxy hc ↦ ?_⟩
        rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨_, hne1⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
        · cases ha'; dsimp at hne1; omega
        · cases ha'; exact congrArg Sum.inl (Fin.ext (by dsimp at hb'; omega))
        · cases h
      · refine ⟨.inl 3, fun y hxy hc ↦ ?_⟩
        rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨hb', _⟩ | ⟨hb', hne1⟩⟩ | ⟨_, _, h, _⟩
        · cases ha'; exact congrArg Sum.inl (Fin.ext (by dsimp at hb'; omega))
        · cases ha'; dsimp at hb' hne1; omega
        · cases h
      · exact (hx3 rfl).elim
      · exact (hx4 rfl).elim
      · refine ⟨.inl 4, fun y hxy hc ↦ ?_⟩
        rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨hb', _⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
        · cases ha'; dsimp at hb'; omega
        · cases ha'; exact congrArg Sum.inl (Fin.ext (by dsimp at hb'; omega))
        · cases h
    · refine ⟨.inr (j, !b), fun y hxy hc ↦ ?_⟩
      rcases hne2 hxy hc with ⟨_, _, h, _⟩ | ⟨_, _, h1, h2⟩
      · cases h
      · injection h1 with hp; injection hp with hj hb; subst hj; subst hb; exact h2
  have htwo_3 : ∀ y (hxy : (Sum.inl 3 : Fin 6 ⊕ (Fin t × Bool)) ≠ y),
      C.get (.inl 3) y hxy ≠ 2 → y = .inl 2 ∨ y = .inl 4 := fun y hxy hc ↦ by
    rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨hb', _⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
    · injection ha' with ha'; subst ha'; exact Or.inr (congrArg Sum.inl (Fin.ext hb'))
    · injection ha' with ha'; subst ha'
      exact Or.inl (congrArg Sum.inl (Fin.ext (by change b'.val = 2; dsimp at hb'; omega)))
    · cases h
  have htwo_4 : ∀ y (hxy : (Sum.inl 4 : Fin 6 ⊕ (Fin t × Bool)) ≠ y),
      C.get (.inl 4) y hxy ≠ 2 → y = .inl 3 ∨ y = .inl 5 := fun y hxy hc ↦ by
    rcases hne2 hxy hc with ⟨_, b', ha', rfl, ⟨hb', _⟩ | ⟨hb', _⟩⟩ | ⟨_, _, h, _⟩
    · injection ha' with ha'; subst ha'; exact Or.inr (congrArg Sum.inl (Fin.ext hb'))
    · injection ha' with ha'; subst ha'
      exact Or.inl (congrArg Sum.inl (Fin.ext (by change b'.val = 3; dsimp at hb'; omega)))
    · cases h
  have hf0 : f (s311Vert 0) = .inl 3 ∨ f (s311Vert 0) = .inl 4 := by
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀⟩ := huniq_non34 hnot.1 hnot.2
    exact false_of_three_rainbow_of_unique C hf
      (w := s311Vert 0) (w₁ := s311Vert 1) (w₂ := s311Vert 4) (w₃ := s311Vert 5)
      (s311Vert_ne (by decide)) (s311Vert_ne (by decide)) (s311Vert_ne (by decide))
      s311Vert_adj_01 s311Vert_adj_04 s311Vert_adj_05 hy₀
  have h2_at_0 : C.get (f (s311Vert 0)) (f (s311Vert 1)) (f.toHom.map_adj s311Vert_adj_01) = 2 ∨
      C.get (f (s311Vert 0)) (f (s311Vert 4)) (f.toHom.map_adj s311Vert_adj_04) = 2 ∨
      C.get (f (s311Vert 0)) (f (s311Vert 5)) (f.toHom.map_adj s311Vert_adj_05) = 2 := by
    rcases hf0 with h0 | h0
    · exact exists_default_of_three_of_two_nondefault C (.inl 2) (.inl 4)
        (f.injective.ne (s311Vert_ne (by decide)))
        (f.injective.ne (s311Vert_ne (by decide)))
        (f.injective.ne (s311Vert_ne (by decide)))
        _ _ _ fun y hxy hc ↦
          htwo_3 y (h0 ▸ hxy) (fun h ↦ hc ((topGet_congr C hxy (h0 ▸ hxy) h0 rfl).trans h))
    · exact exists_default_of_three_of_two_nondefault C (.inl 3) (.inl 5)
        (f.injective.ne (s311Vert_ne (by decide)))
        (f.injective.ne (s311Vert_ne (by decide)))
        (f.injective.ne (s311Vert_ne (by decide)))
        _ _ _ fun y hxy hc ↦
          htwo_4 y (h0 ▸ hxy) (fun h ↦ hc ((topGet_congr C hxy (h0 ▸ hxy) h0 rfl).trans h))
  have not_two : ∀ {p q : Option (Σ i : Fin 3, Fin (![3, 1, 1] i))}
      (hpq : (spiderGraph 3 1 1).Adj p q),
      s(p, q) ≠ s(s311Vert 0, s311Vert 1) →
      s(p, q) ≠ s(s311Vert 0, s311Vert 4) →
      s(p, q) ≠ s(s311Vert 0, s311Vert 5) →
      C.get (f p) (f q) (f.toHom.map_adj hpq) ≠ 2 := fun hpq h1 h4 h5 hc ↦ by
    rcases h2_at_0 with h | h | h
    · exact hf.ne_of_adj s311Vert_adj_01 hpq h1.symm (h.trans hc.symm)
    · exact hf.ne_of_adj s311Vert_adj_04 hpq h4.symm (h.trans hc.symm)
    · exact hf.ne_of_adj s311Vert_adj_05 hpq h5.symm (h.trans hc.symm)
  have hc21 : C.get (f (s311Vert 2)) (f (s311Vert 1))
      (f.injective.ne (s311Vert_ne (by decide))) ≠ 2 := fun h ↦
    not_two s311Vert_adj_12 (by simp) (by simp) (by simp) ((topGet_comm C _ _).trans h)
  have hc23 := not_two s311Vert_adj_23 (by simp) (by simp) (by simp)
  have hf2 : f (s311Vert 2) = .inl 3 ∨ f (s311Vert 2) = .inl 4 := by
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀⟩ := huniq_non34 hnot.1 hnot.2
    exact f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3))
      ((hy₀ _ _ hc21).trans (hy₀ _ _ hc23).symm)
  rcases hf0 with h0 | h0 <;> rcases hf2 with h2 | h2
  · exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 2)) (h0.trans h2.symm)
  · rcases htwo_4 (f (s311Vert 1))
        (h2 ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 1)))
        (fun h ↦ hc21 ((topGet_congr C _ _ h2 rfl).trans h)) with h1 | h1 <;>
      rcases htwo_4 (f (s311Vert 3)) (h2 ▸ f.toHom.map_adj s311Vert_adj_23)
        (fun h ↦ hc23 ((topGet_congr C _ _ h2 rfl).trans h)) with h3 | h3 <;>
      first
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 1)) (h0.trans h1.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 3)) (h0.trans h3.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3)) (h1.trans h3.symm)
  · rcases htwo_3 (f (s311Vert 1))
        (h2 ▸ f.injective.ne (s311Vert_ne (by decide : (2 : Fin 6) ≠ 1)))
        (fun h ↦ hc21 ((topGet_congr C _ _ h2 rfl).trans h)) with h1 | h1 <;>
      rcases htwo_3 (f (s311Vert 3)) (h2 ▸ f.toHom.map_adj s311Vert_adj_23)
        (fun h ↦ hc23 ((topGet_congr C _ _ h2 rfl).trans h)) with h3 | h3 <;>
      first
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 1)) (h0.trans h1.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 3)) (h0.trans h3.symm)
      | exact f.injective.ne (s311Vert_ne (by decide : (1 : Fin 6) ≠ 3)) (h1.trans h3.symm)
  · exact f.injective.ne (s311Vert_ne (by decide : (0 : Fin 6) ≠ 2)) (h0.trans h2.symm)

/-- The spider $S_{2,2,1}$ does not precede $P_6$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider221_pathGraph_six :
    ¬ RainbowPreorder (spiderGraph 2 2 1) (pathGraph 6) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  let c0 : Sym2 (Fin 6 ⊕ Fin t) → ℕ := Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl a, .inl b =>
        if b.val = a.val + 1 then a.val + 1 else if a.val = b.val + 1 then b.val + 1 else 3
    | .inl a, .inr j => if a.val = 1 then 6 + j.val else 3
    | .inr j, .inl a => if a.val = 1 then 6 + j.val else 3
    | .inr _, .inr _ => 3, by
    intro u v; rcases u with a | j₁ <;> rcases v with b | j₂
    · dsimp; split_ifs <;> omega
    · rfl
    · rfl
    · rfl⟩
  let C : TopEdgeLabeling (Fin 6 ⊕ Fin t) ℕ := EdgeLabeling.ofSym2 ⊤ c0
  have hcnt : 5 + t ≤ C.colorCount := by
    refine C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun i : Fin (5 + t) ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_
    by_cases hi : i.val < 5
    · refine ⟨⟨s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩),
        fun h ↦ by injection h with h; have := congrArg Fin.val h; dsimp at this; omega⟩, ?_⟩
      change c0 s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩) = i.val + 1
      dsimp [c0]; simp
    · let j : Fin t := ⟨i.val - 5, by omega⟩
      refine ⟨⟨s(.inl 1, .inr j), by simp⟩, ?_⟩
      change c0 s(.inl 1, .inr j) = i.val + 1
      simpa [c0, j] using (by omega : 6 + (i.val - 5) = i.val + 1)
  refine ⟨Fin 6 ⊕ Fin t, inferInstance, ℕ, C, le_trans (by omega : t ≤ 5 + t) hcnt, fun f hf ↦ ?_,
    not_isRainbowFree_pathGraph_six_of_inj C Sum.inl Sum.inl_injective fun i ↦ by
      rw [EdgeLabeling.ofSym2_get]; dsimp [c0]; simp⟩
  have hstar : ∀ {u v : Fin 6 ⊕ Fin t} (huv : u ≠ v), C.get u v huv ≠ 3 →
      u = .inl 1 ∨ v = .inl 1 ∨ u = .inl 4 ∨ v = .inl 4 := by
    intro u v huv hc; rw [EdgeLabeling.ofSym2_get] at hc
    rcases u with a | _ <;> rcases v with b | _
    · dsimp [c0] at hc; fin_cases a <;> fin_cases b <;> simp_all
    · dsimp [c0] at hc; split_ifs at hc with h
      · exact Or.inl (congrArg Sum.inl (Fin.ext h))
      · exact (hc rfl).elim
    · dsimp [c0] at hc; split_ifs at hc with h
      · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext h)))
      · exact (hc rfl).elim
    · exact (hc rfl).elim
  have hno_common : ∀ {x : Fin 6 ⊕ Fin t} (h1 : (Sum.inl 1 : Fin 6 ⊕ Fin t) ≠ x)
      (h4 : (Sum.inl 4 : Fin 6 ⊕ Fin t) ≠ x),
      C.get (.inl 1) x h1 ≠ 3 → C.get (.inl 4) x h4 ≠ 3 → False := by
    intro x h1 h4 hc1 hc4; rw [EdgeLabeling.ofSym2_get] at hc1 hc4
    rcases x with c | _
    · dsimp [c0] at hc1 hc4; fin_cases c <;> simp_all
    · dsimp [c0] at hc4; exact hc4 rfl
  have h14_ne : (Sum.inl 1 : Fin 6 ⊕ Fin t) ≠ .inl 4 := Sum.inl_injective.ne (by decide)
  have h14_col : C.get (.inl 1) (.inl 4) h14_ne = 3 := by rw [EdgeLabeling.ofSym2_get]; rfl
  have hpath2_mid : ∀ {u v w : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
      (huv : (spiderGraph 2 2 1).Adj u v) (hvw : (spiderGraph 2 2 1).Adj v w), u ≠ w →
      C.get (f u) (f v) (f.toHom.map_adj huv) ≠ 3 →
      C.get (f v) (f w) (f.toHom.map_adj hvw) ≠ 3 → f v = .inl 1 ∨ f v = .inl 4 := by
    intro u v w huv hvw huw hc1 hc2; by_contra hv; push Not at hv
    have hu : f u = .inl 1 ∨ f u = .inl 4 := by
      rcases hstar (f.toHom.map_adj huv) hc1 with h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | exact (hv.1 h).elim | exact (hv.2 h).elim
    have hw : f w = .inl 1 ∨ f w = .inl 4 := by
      rcases hstar (f.toHom.map_adj hvw) hc2 with h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | exact (hv.1 h).elim | exact (hv.2 h).elim
    rcases hu with hu1 | hu4 <;> rcases hw with hw1 | hw4
    · exact f.injective.ne huw (hu1.trans hw1.symm)
    · exact hno_common (hu1 ▸ f.toHom.map_adj huv) (hw4 ▸ (f.toHom.map_adj hvw).symm)
        (fun h ↦ hc1 (topGet_eq C _ _ hu1 rfl h)) (fun h ↦ hc2 (topGet_swap_eq C _ _ rfl hw4 h))
    · exact hno_common (hw1 ▸ (f.toHom.map_adj hvw).symm) (hu4 ▸ f.toHom.map_adj huv)
        (fun h ↦ hc2 (topGet_swap_eq C _ _ rfl hw1 h)) (fun h ↦ hc1 (topGet_eq C _ _ hu4 rfl h))
    · exact f.injective.ne huw (hu4.trans hw4.symm)
  have hnot_14_adj : ∀ {u v : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
      (huv : (spiderGraph 2 2 1).Adj u v),
      (f u = .inl 1 ∧ f v = .inl 4) ∨ (f u = .inl 4 ∧ f v = .inl 1) →
      C.get (f u) (f v) (f.toHom.map_adj huv) = 3 := by
    rintro u v huv (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact topGet_eq C _ h14_ne hu hv h14_col
    · exact topGet_swap_eq C _ h14_ne hu hv h14_col
  have h01 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 1) := s221Vert_adj_01
  have h12 : (spiderGraph 2 2 1).Adj (s221Vert 1) (s221Vert 2) := s221Vert_adj_12
  have h03 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 3) := s221Vert_adj_03
  have h34 : (spiderGraph 2 2 1).Adj (s221Vert 3) (s221Vert 4) := s221Vert_adj_34
  have h05 : (spiderGraph 2 2 1).Adj (s221Vert 0) (s221Vert 5) := s221Vert_adj_05
  by_cases h0c : f (s221Vert 0) = .inl 1 ∨ f (s221Vert 0) = .inl 4
  · have hleg_has3 : ∀ {a b : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
        (h0a : (spiderGraph 2 2 1).Adj (s221Vert 0) a)
        (hab : (spiderGraph 2 2 1).Adj a b), s221Vert 0 ≠ b →
        C.get (f (s221Vert 0)) (f a) (f.toHom.map_adj h0a) = 3 ∨
        C.get (f a) (f b) (f.toHom.map_adj hab) = 3 := fun {a b} h0a hab h0b ↦ by
      by_contra hn; push Not at hn
      rcases hpath2_mid h0a hab h0b hn.1 hn.2 with ha1 | ha4 <;> rcases h0c with h01' | h04'
      · exact f.injective.ne h0a.ne (h01'.trans ha1.symm)
      · exact hn.1 (hnot_14_adj h0a (Or.inr ⟨h04', ha1⟩))
      · exact hn.1 (hnot_14_adj h0a (Or.inl ⟨h01', ha4⟩))
      · exact f.injective.ne h0a.ne (h04'.trans ha4.symm)
    rcases hleg_has3 h01 h12 (s221Vert_ne (by decide)) with c1 | c1 <;>
      rcases hleg_has3 h03 h34 (s221Vert_ne (by decide)) with c2 | c2 <;>
      first
      | exact hf.ne_of_adj h01 h03 (by simp [Sigma.ext_iff]) (c1.trans c2.symm)
      | exact hf.ne_of_adj h01 h34 (by simp [Sigma.ext_iff]) (c1.trans c2.symm)
      | exact hf.ne_of_adj h12 h03 (by simp [Sigma.ext_iff]) (c1.trans c2.symm)
      | exact hf.ne_of_adj h12 h34 (by simp [Sigma.ext_iff]) (c1.trans c2.symm)
  · push Not at h0c
    have hpair_contra : ∀ {a b : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
        (h0a : (spiderGraph 2 2 1).Adj (s221Vert 0) a)
        (h0b : (spiderGraph 2 2 1).Adj (s221Vert 0) b), a ≠ b →
        C.get (f (s221Vert 0)) (f a) (f.toHom.map_adj h0a) ≠ 3 →
        C.get (f (s221Vert 0)) (f b) (f.toHom.map_adj h0b) ≠ 3 → False :=
      fun {a b} h0a h0b hab hca hcb ↦ by
      have ha : f a = .inl 1 ∨ f a = .inl 4 := by
        rcases hstar (f.toHom.map_adj h0a) hca with h | h | h | h <;>
          first | exact Or.inl h | exact Or.inr h | exact (h0c.1 h).elim | exact (h0c.2 h).elim
      have hb : f b = .inl 1 ∨ f b = .inl 4 := by
        rcases hstar (f.toHom.map_adj h0b) hcb with h | h | h | h <;>
          first | exact Or.inl h | exact Or.inr h | exact (h0c.1 h).elim | exact (h0c.2 h).elim
      rcases ha with ha1 | ha4 <;> rcases hb with hb1 | hb4
      · exact f.injective.ne hab (ha1.trans hb1.symm)
      · exact hno_common (ha1 ▸ (f.toHom.map_adj h0a).symm) (hb4 ▸ (f.toHom.map_adj h0b).symm)
          (fun h ↦ hca (topGet_swap_eq C _ _ rfl ha1 h))
          (fun h ↦ hcb (topGet_swap_eq C _ _ rfl hb4 h))
      · exact hno_common (hb1 ▸ (f.toHom.map_adj h0b).symm) (ha4 ▸ (f.toHom.map_adj h0a).symm)
          (fun h ↦ hcb (topGet_swap_eq C _ _ rfl hb1 h))
          (fun h ↦ hca (topGet_swap_eq C _ _ rfl ha4 h))
      · exact f.injective.ne hab (ha4.trans hb4.symm)
    by_cases c01 : C.get (f (s221Vert 0)) (f (s221Vert 1)) (f.toHom.map_adj h01) = 3
    · exact hpair_contra h03 h05 (s221Vert_ne (by decide))
        (fun h ↦ hf.ne_of_adj h01 h03 (by simp [Sigma.ext_iff]) (c01.trans h.symm))
        (fun h ↦ hf.ne_of_adj h01 h05 (by simp [Sigma.ext_iff]) (c01.trans h.symm))
    · by_cases c03 : C.get (f (s221Vert 0)) (f (s221Vert 3)) (f.toHom.map_adj h03) = 3
      · exact hpair_contra h01 h05 (s221Vert_ne (by decide)) c01
          (fun h ↦ hf.ne_of_adj h03 h05 (by simp [Sigma.ext_iff]) (c03.trans h.symm))
      · exact hpair_contra h01 h03 (s221Vert_ne (by decide)) c01 c03

end Papers.arxiv_2502_00667
