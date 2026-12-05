module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.GeneralBounds

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worst-Case Unrestricted Bipartite Turán Ratio for Trees (Theorem 11)

This module formalizes Theorem 11 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`), establishing that $\gamma_b = 2 / 3$. It also provides the greedy
classical and bipartite tree bounds $\mathrm{ex}(2n, T), \mathrm{ex}_b(n, T) \le 2(|V(T)| - 2)n$,
the unbalanced double-star upper bound $\mathrm{ex}_b(n, D_{s,2s}) \le 2sn$, and asymptotic
`limsup`/`liminf` helpers.

## Main declarations

- `Papers.arxiv_2502_09052.exists_tree_bipartite_iso`: canonical spanning bipartite embedding
  of any finite tree `T` with parts `s ≤ L`.
- `Papers.arxiv_2502_09052.extremalNumber_two_mul_le_two_mul_card_sub_two_mul`:
  classical greedy bound `T.extremalNumber (2 * n) ≤ 2 * (card W - 2) * n`.
- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul`:
  greedy bound `bipartiteExtremalNumberSymm n T ≤ 2 * (card W - 2) * n`.
- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_doubleStar_le`:
  `bipartiteExtremalNumberSymm n (doubleStar s (2 * s)) ≤ 2 * s * n`.
- `Papers.arxiv_2502_09052.two_thirds_le_gammaBTree`,
  `Papers.arxiv_2502_09052.gammaBTree_doubleStar_le_two_thirds`,
  `Papers.arxiv_2502_09052.sInf_gammaBTree_eq_two_thirds`,
  `Papers.arxiv_2502_09052.gammaB_eq_two_thirds`: Theorem 11.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.4
(lines 458–478) and Section 2 (lines 695–701).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Asymptotic `limsup`/`liminf` Helpers and Tree Bipartition -/

section Helpers

private lemma exists_nat_div_lt_of_pos (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, max N 1 ≤ n → C / (n : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ); refine ⟨N, fun n hnN ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hnN
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hnN
  have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN hN_le)
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-- If `u n ≤ B` eventually and `c - C / n ≤ u n` eventually, then `c ≤ limsup u atTop`. -/
theorem le_limsup_of_eventually_sub_div {u : ℕ → ℝ} {c C B : ℝ}
    (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ B)
    (heq : ∀ᶠ (n : ℕ) in atTop, c - C / (n : ℝ) ≤ u n) : c ≤ limsup u atTop := by
  rw [Filter.limsup_eq]; refine le_csInf ⟨B, hhi⟩ fun a ha ↦ ?_
  by_contra hlt; push Not at hlt; obtain ⟨N, hN⟩ := exists_nat_div_lt_of_pos C (sub_pos.mpr hlt)
  obtain ⟨n, hnN, hne_n, ha_n⟩ := ((eventually_ge_atTop (max N 1)).and (heq.and ha)).exists
  have := hN n hnN; linarith

/-- If `0 ≤ u n` and `u n ≤ B` eventually, then `0 ≤ limsup u atTop`. -/
theorem limsup_nonneg_of_eventually {u : ℕ → ℝ} {B : ℝ}
    (hlo : ∀ᶠ (n : ℕ) in atTop, 0 ≤ u n) (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ B) :
    0 ≤ limsup u atTop :=
  le_limsup_of_eventually_sub_div (c := 0) (C := 0) hhi (hlo.mono fun _ hn ↦ by simpa using hn)

/-- If `0 ≤ u n` and `u n ≤ b` eventually, then `limsup u atTop ≤ b`. -/
theorem limsup_le_of_eventually {u : ℕ → ℝ} {b : ℝ}
    (hlo : ∀ᶠ (n : ℕ) in atTop, 0 ≤ u n) (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ b) :
    limsup u atTop ≤ b := by
  rw [Filter.limsup_eq]; refine csInf_le ⟨0, fun a ha ↦ ?_⟩ hhi
  obtain ⟨n, hn1, hn2⟩ := (hlo.and ha).exists; linarith

/-- Scaling `limsup` by a positive constant on bounded nonnegative sequences. -/
theorem limsup_const_mul_of_pos {u : ℕ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hlo : ∀ᶠ (n : ℕ) in atTop, 0 ≤ u n) (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ B) :
    limsup (fun n ↦ a * u n) atTop = a * limsup u atTop := by
  have hbdd_u : BddBelow { x : ℝ | ∀ᶠ (n : ℕ) in atTop, u n ≤ x } :=
    ⟨0, fun _ hx ↦ by obtain ⟨_, hn1, hn2⟩ := (hlo.and hx).exists; linarith⟩
  have hbdd_au : BddBelow { x : ℝ | ∀ᶠ (n : ℕ) in atTop, a * u n ≤ x } :=
    ⟨0, fun _ hx ↦ by
      obtain ⟨_, hn1, hn2⟩ := (hlo.and hx).exists
      have : 0 ≤ a * u _ := mul_nonneg (le_of_lt ha) hn1; linarith⟩
  rw [Filter.limsup_eq, Filter.limsup_eq]; refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' ha]; exact le_csInf ⟨B, hhi⟩ fun _ hx ↦ (div_le_iff₀' ha).mpr
      (csInf_le hbdd_au (hx.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn (le_of_lt ha)))
  · refine le_csInf ⟨a * B, hhi.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn (le_of_lt ha)⟩
      fun _ hx ↦ ?_
    rw [← le_div_iff₀' ha]; exact csInf_le hbdd_u (hx.mono fun _ hn ↦ (le_div_iff₀' ha).mpr hn)

/-- If `u n ≤ B` eventually and `c - C / n ≤ u n` eventually, then `c ≤ liminf u atTop`. -/
theorem le_liminf_of_eventually_sub_div {u : ℕ → ℝ} {c C B : ℝ}
    (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ B)
    (heq : ∀ᶠ (n : ℕ) in atTop, c - C / (n : ℝ) ≤ u n) : c ≤ liminf u atTop := by
  by_contra hlt; push Not at hlt
  have hmem : (c + liminf u atTop) / 2 ∈ { a : ℝ | ∀ᶠ (n : ℕ) in atTop, a ≤ u n } := by
    obtain ⟨N, hN⟩ := exists_nat_div_lt_of_pos C (by linarith : 0 < (c - liminf u atTop) / 2)
    refine ((eventually_ge_atTop (max N 1)).and heq).mono fun n ⟨hnN, hne_n⟩ ↦ ?_
    have := hN n hnN; linarith
  have hle : (c + liminf u atTop) / 2 ≤ liminf u atTop := by
    rw [Filter.liminf_eq]
    exact le_csSup ⟨B, fun _ ha ↦ by obtain ⟨_, hn1, hn2⟩ := (ha.and hhi).exists; linarith⟩ hmem
  linarith

/-- Scaling `liminf` by a positive constant on bounded nonnegative sequences. -/
theorem liminf_const_mul_of_pos {u : ℕ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hlo : ∀ᶠ (n : ℕ) in atTop, 0 ≤ u n) (hhi : ∀ᶠ (n : ℕ) in atTop, u n ≤ B) :
    liminf (fun n ↦ a * u n) atTop = a * liminf u atTop := by
  have hbdd_u : BddAbove { x : ℝ | ∀ᶠ (n : ℕ) in atTop, x ≤ u n } :=
    ⟨B, fun _ hx ↦ by obtain ⟨_, hn1, hn2⟩ := (hx.and hhi).exists; linarith⟩
  have hbdd_au : BddAbove { x : ℝ | ∀ᶠ (n : ℕ) in atTop, x ≤ a * u n } :=
    ⟨a * B, fun _ hx ↦ by
      obtain ⟨_, hn1, hn2⟩ := (hx.and hhi).exists
      have : a * u _ ≤ a * B := mul_le_mul_of_nonneg_left hn2 (le_of_lt ha); linarith⟩
  rw [Filter.liminf_eq, Filter.liminf_eq]; refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, hlo.mono fun _ hn ↦ mul_nonneg (le_of_lt ha) hn⟩ fun _ hx ↦ ?_
    exact (div_le_iff₀' ha).mp (le_csSup hbdd_u (hx.mono fun _ hn ↦ (div_le_iff₀' ha).mpr hn))
  · rw [← le_div_iff₀' ha]; refine csSup_le ⟨0, hlo⟩ fun _ hx ↦ ?_; rw [le_div_iff₀' ha]
    exact le_csSup hbdd_au (hx.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn (le_of_lt ha))

/-- Monotonicity of `pathGraph` under vertex count. -/
theorem pathGraph_sub_of_le {a b : ℕ} (hab : a ≤ b) : pathGraph a ⊑ pathGraph b :=
  ⟨⟨⟨Fin.castLE hab, fun h ↦ by simp only [pathGraph_adj, Fin.val_castLE] at h ⊢; exact h⟩,
    Fin.castLE_injective hab⟩⟩

/-- Every finite tree `T` on `Fin m` is isomorphic to a connected spanning subgraph
`T' ≤ completeBipartiteGraph (Fin s) (Fin L)` with `s ≤ L`, `s + L = m`, and `1 ≤ s` when
`2 ≤ m`. -/
theorem exists_tree_bipartite_iso {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    ∃ (s L : ℕ) (T' : SimpleGraph (Fin s ⊕ Fin L)),
      s ≤ L ∧ s + L = m ∧ (2 ≤ m → 1 ≤ s) ∧
      Nonempty (T ≃g T') ∧ T'.IsTree ∧ T'.Connected ∧
      T' ≤ completeBipartiteGraph (Fin s) (Fin L) := by
  classical
  obtain ⟨A, B, hAB⟩ := isBipartite_iff_exists_isBipartiteWith.mp hT.isBipartite
  let Af : Finset (Fin m) := univ.filter (· ∈ A); let Bf : Finset (Fin m) := univ.filter (· ∉ A)
  have hsum : #Af + #Bf = m := by
    simpa [Af, Bf] using Finset.card_filter_add_card_filter_not (s := univ) (· ∈ A)
  have mk_iso : ∀ (P Q : Finset (Fin m)), #P + #Q = m → Disjoint P Q →
      (∀ a b, T.Adj a b → (a ∈ P ∧ b ∈ Q) ∨ (a ∈ Q ∧ b ∈ P)) →
      ∃ T' : SimpleGraph (Fin #P ⊕ Fin #Q),
        Nonempty (T ≃g T') ∧ T'.IsTree ∧ T'.Connected ∧
        T' ≤ completeBipartiteGraph (Fin #P) (Fin #Q) := by
    intro P Q hPQ hdisj hadj_PQ
    let eP : Fin #P ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let eQ : Fin #Q ≃ Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    let g : Fin #P ⊕ Fin #Q → Fin m | .inl i => (eP i).1 | .inr j => (eQ j).1
    have hginj : Function.Injective g := fun x y hxy ↦ by
      rcases x with i | j <;> rcases y with i' | j' <;> simp only [g] at hxy
      · exact congrArg Sum.inl (eP.injective (Subtype.ext hxy))
      · exact absurd (hxy ▸ (eP i).2) (Finset.disjoint_right.mp hdisj (eQ j').2)
      · exact absurd (hxy.symm ▸ (eP i').2) (Finset.disjoint_right.mp hdisj (eQ j).2)
      · exact congrArg Sum.inr (eQ.injective (Subtype.ext hxy))
    let e : Fin m ≃ Fin #P ⊕ Fin #Q := (Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hPQ]⟩)).symm
    let T₀ : SimpleGraph (Fin #P ⊕ Fin #Q) := T.map e.toEmbedding
    have hT₀_tree : T₀.IsTree := (Iso.map e T).isTree_iff.mp hT
    refine ⟨T₀, ⟨Iso.map e T⟩, hT₀_tree, hT₀_tree.connected, ?_⟩
    rintro x y ⟨_, a, b, hab, rfl, rfl⟩
    have ha : g (e a) = a := e.symm_apply_apply a; have hb : g (e b) = b := e.symm_apply_apply b
    rcases hea : e a with i | j <;> rcases heb : e b with i' | j'
    · exfalso; have hu : a ∈ P := by rw [← ha, hea]; exact (eP i).2
      have hv : b ∈ P := by rw [← hb, heb]; exact (eP i').2
      rcases hadj_PQ a b hab with ⟨_, hvQ⟩ | ⟨huQ, _⟩ <;>
        [exact Finset.disjoint_left.mp hdisj hv hvQ; exact Finset.disjoint_left.mp hdisj hu huQ]
    · simp [completeBipartiteGraph]
    · simp [completeBipartiteGraph]
    · exfalso; have hu : a ∈ Q := by rw [← ha, hea]; exact (eQ j).2
      have hv : b ∈ Q := by rw [← hb, heb]; exact (eQ j').2
      rcases hadj_PQ a b hab with ⟨huP, _⟩ | ⟨_, hvP⟩ <;>
        [exact Finset.disjoint_left.mp hdisj huP hu; exact Finset.disjoint_left.mp hdisj hvP hv]
  have hpos : ∀ {p q : ℕ} {H : SimpleGraph (Fin p ⊕ Fin q)},
      H.Connected → H ≤ completeBipartiteGraph (Fin p) (Fin q) → 2 ≤ p + q → 1 ≤ p := by
    intro p q H hconn hH hpq; by_contra hp0; push Not at hp0; have hp_eq : p = 0 := by omega
    subst hp_eq; have hH_bot : H = ⊥ := by
      ext x y; refine ⟨fun h ↦ ?_, False.elim⟩; have hcb := hH h
      rcases x with i | j <;> rcases y with i' | j' <;>
        first | exact i.elim0 | exact i'.elim0 | simp at hcb
    rw [hH_bot] at hconn; have hcard := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ by
      obtain ⟨w⟩ := hconn.preconnected x y; cases w with | nil => rfl | cons h _ => exact h.elim⟩
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  have hdisjAB : Disjoint Af Bf := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hadjAB : ∀ a b, T.Adj a b → (a ∈ Af ∧ b ∈ Bf) ∨ (a ∈ Bf ∧ b ∈ Af) := fun a b hab ↦ by
    rcases hAB.mem_of_adj hab with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, haA⟩,
        mem_filter.mpr ⟨mem_univ _, Set.disjoint_right.mp hAB.disjoint hbB⟩⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _, Set.disjoint_right.mp hAB.disjoint haB⟩,
        mem_filter.mpr ⟨mem_univ _, hbA⟩⟩
  by_cases hle : #Af ≤ #Bf
  · obtain ⟨T₀, he, ht, hc, hl⟩ := mk_iso Af Bf hsum hdisjAB hadjAB
    exact ⟨#Af, #Bf, T₀, hle, hsum, fun hm ↦ hpos hc hl (by omega), he, ht, hc, hl⟩
  · push Not at hle; obtain ⟨T₁, he, ht, hc, hl⟩ := mk_iso Bf Af (by omega) hdisjAB.symm
      fun a b hab ↦ (hadjAB a b hab).symm
    exact ⟨#Bf, #Af, T₁, Nat.le_of_lt hle, by omega, fun hm ↦ hpos hc hl (by omega), he, ht, hc, hl⟩

end Helpers

/-! ### 2. Greedy Tree Upper Bound and Double-Star Upper Bound -/

section UpperBounds

private theorem card_edgeFinset_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.induce { u : V | u ≠ v }).edgeFinset + G.degree v = #G.edgeFinset := by
  classical
  let V' := { u : V // u ≠ v }; let G' : SimpleGraph V' := G.induce { u : V | u ≠ v }
  let S₁ : Finset (Sym2 V) :=
    G'.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let S₂ : Finset (Sym2 V) := (G.neighborFinset v).attach.map
    ⟨fun w ↦ s(v, w.1), fun w₁ w₂ h ↦ Subtype.ext (by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v _).mp w₂.2)))⟩
  have hunion : S₁ ∪ S₂ = G.edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_map, mem_edgeFinset,
        Function.Embedding.coeFn_mk, Finset.mem_attach, true_and, Subtype.exists,
        SimpleGraph.mem_neighborFinset]
      refine ⟨?_, fun hadj ↦ ?_⟩
      · rintro (⟨e', hadj', he'⟩ | ⟨w, hw, hw_eq⟩)
        · induction e' using Sym2.ind with
          | _ a' b' =>
            change s(a'.1, b'.1) = s(a, b) at he'
            rw [Sym2.eq_iff] at he'
            rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj'; exact hadj'.symm]
        · change s(v, w) = s(a, b) at hw_eq
          rw [Sym2.eq_iff] at hw_eq
          rcases hw_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw; exact hw.symm]
      · by_cases hav : a = v
        · subst hav; exact Or.inr ⟨b, hadj, rfl⟩
        · by_cases hbv : b = v
          · subst hbv; exact Or.inr ⟨a, hadj.symm, Sym2.eq_swap⟩
          · exact Or.inl ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), hadj, rfl⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h2
    induction e' using Sym2.ind with
    | _ a b =>
      dsimp only [Function.Embedding.coeFn_mk] at hw
      have hw' : s(a.1, b.1) = s(v, w.1) := hw.symm
      rw [Sym2.eq_iff] at hw'
      rcases hw' with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact a.2 h; exact b.2 h]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_attach, card_neighborFinset_eq_degree]

private theorem isContained_of_tree_of_mul_card_lt_edges.{u} {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hW : 2 ≤ card W) :
    ∀ (N : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      card V = N → (card W - 2) * N < #G.edgeFinset → T ⊑ G := by
  intro N; induction N with
  | zero =>
    intro V _ G _ hV hedge; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have : #G.edgeFinset = 0 :=
      Finset.card_eq_zero.mpr (edgeFinset_eq_empty.mpr (Subsingleton.elim G ⊥))
    omega
  | succ N ih =>
    intro V _ G _ hV hedge
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hmindeg : card W - 1 ≤ G.minDegree
    · exact hT.isContained_of_le_minDegree hmindeg
    · obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
      have hv : G.degree v ≤ card W - 2 := by omega
      let V' := { u : V // u ≠ v }; let G' : SimpleGraph V' := G.induce { u : V | u ≠ v }
      have hV' : card V' = N := by
        have h1 : card V' = #(univ.erase v) := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, mem_univ _⟩⟩,
             fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_erase_of_mem (mem_univ v), card_univ, hV, Nat.add_sub_cancel]
      have hedge_rel := card_edgeFinset_induce_ne G v
      have hG'_eq : #(G.induce { u : V | u ≠ v }).edgeFinset = #G'.edgeFinset := rfl
      have hedge' : (card W - 2) * N < #G'.edgeFinset := by
        have : (card W - 2) * (N + 1) = (card W - 2) * N + (card W - 2) := by ring
        omega
      exact (ih G' hV' hedge').trans ⟨⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩⟩

/-- **Greedy classical tree bound (`main.tex` line 473)**:
`ex(2n, T) ≤ 2 * (|W| - 2) * n` for every tree `T` on `W` (`2 ≤ card W`). -/
theorem extremalNumber_two_mul_le_two_mul_card_sub_two_mul {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hW : 2 ≤ card W) (n : ℕ) :
    T.extremalNumber (2 * n) ≤ 2 * (card W - 2) * n := by
  rw [← Fintype.card_fin (2 * n), extremalNumber_le_iff]
  intro G _ hfree
  by_contra hlt
  push Not at hlt
  exact hfree (isContained_of_tree_of_mul_card_lt_edges hT hW (2 * n) G
    (Fintype.card_fin _) (by linarith))

/-- **Greedy bipartite tree bound (`main.tex` line 473)**:
`ex_b(n, T) ≤ 2 * (|W| - 2) * n` for every tree `T` on `W` (`2 ≤ card W`). -/
theorem bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hW : 2 ≤ card W) (n : ℕ) :
    bipartiteExtremalNumberSymm n T ≤ 2 * (card W - 2) * n := by
  rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
  intro G _ _ hfree; rw [Fintype.card_fin]; by_contra hlt; push Not at hlt
  exact hfree (isContained_of_tree_of_mul_card_lt_edges hT hW (2 * n) G
    (by simp [two_mul]) (by linarith))

private noncomputable def fin_erase_equiv {m : ℕ} (i₀ : Fin m) (hm : 1 ≤ m) :
    Fin (m - 1) ≃ { i : Fin m // i ≠ i₀ } := by
  let i₀' : Fin ((m - 1) + 1) := i₀.cast (by omega)
  let f : Fin (m - 1) → { i : Fin m // i ≠ i₀ } := fun k ↦ ⟨(i₀'.succAbove k).cast (by omega),
    fun h ↦ Fin.succAbove_ne i₀' k (Fin.ext (Fin.mk.injEq .. ▸ h))⟩
  have hfinj : Function.Injective f :=
    fun _ _ h ↦ Fin.succAbove_right_injective (Fin.ext (Fin.mk.injEq .. ▸ Subtype.mk.inj h))
  have h1 : Fintype.card { x : Fin m // x = i₀ } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, h1]⟩)

private lemma card_edgeFinset_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj] :
    #(G.comap e).edgeFinset = #G.edgeFinset := by
  classical
  refine Finset.card_bij (fun x _ ↦ x.map e)
    (fun x hx ↦ by
      induction x using Sym2.ind with
      | _ u v => simpa [mem_edgeFinset] using hx)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun y hy ↦ by
      induction y using Sym2.ind with
      | _ u v =>
        refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
        · simpa [mem_edgeFinset] using hy
        · change s(e (e.symm u), e (e.symm v)) = s(u, v)
          rw [e.apply_symm_apply, e.apply_symm_apply])

private theorem doubleStar_isContained_of_mul_lt_edges (s : ℕ) (hs : 1 ≤ s) :
    ∀ (M a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj],
      a + b = M → G ≤ completeBipartiteGraph (Fin a) (Fin b) →
      s * M < #G.edgeFinset → doubleStar s (2 * s) ⊑ G := by
  intro M; induction M with
  | zero =>
    intro a b G _ hM hle hedge
    have hemp : IsEmpty (Fin a ⊕ Fin b) :=
      isEmpty_sum.mpr ⟨Fin.isEmpty_iff.mpr (by omega), Fin.isEmpty_iff.mpr (by omega)⟩
    have : #G.edgeFinset = 0 :=
      Finset.card_eq_zero.mpr (edgeFinset_eq_empty.mpr (Subsingleton.elim G ⊥))
    omega
  | succ M ih =>
    intro a b G _ hM hle hedge
    classical
    by_cases hlow : ∃ v : Fin a ⊕ Fin b, G.degree v ≤ s
    · obtain ⟨v, hv⟩ := hlow
      let V' := { u : Fin a ⊕ Fin b // u ≠ v }; let G' : SimpleGraph V' := G.induce { u | u ≠ v }
      have hedge_rel := card_edgeFinset_induce_ne G v
      have hedge_eq : #(G.induce { u | u ≠ v }).edgeFinset = #G'.edgeFinset := rfl
      have hgt_step : ∀ {a' b' : ℕ} (e : Fin a' ⊕ Fin b' ≃ V'), a' + b' = M →
          (∀ x, (e x).1.isLeft = x.isLeft) → doubleStar s (2 * s) ⊑ G :=
        fun e hsum' hpres ↦ by
          have hc_eq := card_edgeFinset_comap_equiv e G'
          have hgt' : s * M < #(G'.comap e).edgeFinset := by
            have : s * (M + 1) = s * M + s := by ring
            omega
          have hle'' : G'.comap e ≤ completeBipartiteGraph _ _ := fun x y hadj ↦ by
            have hcb : (completeBipartiteGraph (Fin a) (Fin b)).Adj (e x).1 (e y).1 := hle hadj
            have hx := hpres x; have hy := hpres y
            rcases x with i | j <;> rcases y with i' | j'
            · simp only [Sum.isLeft_inl] at hx hy
              rcases h1 : (e (.inl i)).1 with _ | _ <;>
                rcases h2 : (e (.inl i')).1 with _ | _ <;> simp_all
            · simp
            · simp
            · simp only [Sum.isLeft_inr] at hx hy
              rcases h1 : (e (.inr j)).1 with _ | _ <;>
                rcases h2 : (e (.inr j')).1 with _ | _ <;> simp_all
          exact ((ih _ _ (G'.comap e) hsum' hle'' hgt').trans ⟨(Iso.comap e G').toCopy⟩).trans
            ⟨⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩⟩
      rcases v with i₀ | j₀
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i₀.elim0
        let eL := fin_erase_equiv i₀ ha1
        exact hgt_step
          { toFun := (fun | .inl k => ⟨.inl (eL k).1, fun h ↦ (eL k).2 (Sum.inl.inj h)⟩
                          | .inr j => ⟨.inr j, by simp⟩)
            invFun := fun u ↦ match hu : u.1 with
              | .inl i => .inl (eL.symm ⟨i, fun h ↦ u.2 (by rw [hu, h])⟩) | .inr j => .inr j
            left_inv := fun x ↦ by rcases x with k | j <;> simp
            right_inv := fun ⟨u, hu⟩ ↦ by rcases u with i | j <;> simp }
          (by omega) fun x ↦ by rcases x with _ | _ <;> rfl
      · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h ↦ by subst h; exact j₀.elim0
        let eR := fin_erase_equiv j₀ hb1
        exact hgt_step
          { toFun := (fun | .inl i => ⟨.inl i, by simp⟩
                          | .inr k => ⟨.inr (eR k).1, fun h ↦ (eR k).2 (Sum.inr.inj h)⟩)
            invFun := fun u ↦ match hu : u.1 with
              | .inl i => .inl i | .inr j => .inr (eR.symm ⟨j, fun h ↦ u.2 (by rw [hu, h])⟩)
            left_inv := fun x ↦ by rcases x with i | k <;> simp
            right_inv := fun ⟨u, hu⟩ ↦ by rcases u with i | j <;> simp }
          (by omega) fun x ↦ by rcases x with _ | _ <;> rfl
    · push Not at hlow; have hsum_deg := G.sum_degrees_eq_twice_card_edges
      have hcard_V : card (Fin a ⊕ Fin b) = M + 1 := by simp [hM]
      have hex_hi : ∃ u : Fin a ⊕ Fin b, 2 * s + 1 ≤ G.degree u := by
        by_contra hno; push Not at hno
        have hle_sum : ∑ v : Fin a ⊕ Fin b, G.degree v ≤ (M + 1) * (2 * s) := by
          calc ∑ v : Fin a ⊕ Fin b, G.degree v
            _ ≤ #(univ : Finset (Fin a ⊕ Fin b)) • (2 * s) :=
                Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ by have := hno v; omega
            _ = (M + 1) * (2 * s) := by simp [hcard_V]
        have : (M + 1) * (2 * s) = 2 * (s * (M + 1)) := by ring
        omega
      obtain ⟨u, hu⟩ := hex_hi; obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp
        (by rw [card_neighborFinset_eq_degree]; omega : 0 < #(G.neighborFinset u))
      have hw_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw_mem
      have hw_deg : s + 1 ≤ G.degree w := hlow w
      have hcard_Nu2 : 2 * s ≤ #((G.neighborFinset u).erase w) := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw_adj),
          card_neighborFinset_eq_degree]; omega
      have hcard_Nw1 : s ≤ #((G.neighborFinset w).erase u) := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw_adj.symm),
          card_neighborFinset_eq_degree]; omega
      let embX : Fin s ↪ (G.neighborFinset w).erase u := (Fin.castLEEmb hcard_Nw1).trans
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm.toEmbedding
      let embY : Fin (2 * s) ↪ (G.neighborFinset u).erase w := (Fin.castLEEmb hcard_Nu2).trans
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm.toEmbedding
      let f : Option (Fin s) ⊕ Option (Fin (2 * s)) → Fin a ⊕ Fin b
        | .inl none => w | .inl (some i) => (embX i).1
        | .inr none => u | .inr (some j) => (embY j).1
      have hside_adj : ∀ {x y : Fin a ⊕ Fin b}, G.Adj x y → y.isLeft = !x.isLeft := by
        intro x y hadj
        have hcb := hle hadj; rcases x with x | x <;> rcases y with y | y <;> simp at hcb ⊢
      have hside_uw := hside_adj hw_adj
      have hside_X : ∀ i : Fin s, (embX i).1.isLeft = u.isLeft := fun i ↦ by
        have h := hside_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_of_mem_erase (embX i).2))
        cases huL : u.isLeft <;> cases hwL : w.isLeft <;> simp_all
      have hside_Y : ∀ j : Fin (2 * s), (embY j).1.isLeft = w.isLeft := fun j ↦ by
        have h := hside_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_of_mem_erase (embY j).2))
        cases huL : u.isLeft <;> cases hwL : w.isLeft <;> simp_all
      have hfinj : Function.Injective f := fun x y hxy ↦ by
        have hL := congrArg Sum.isLeft hxy
        rcases x with (none | i) | (none | j) <;> rcases y with (none | i') | (none | j') <;>
          dsimp only [f] at hxy hL
        · rfl
        · exact absurd hL (by rw [hside_X i', hside_uw]; cases u.isLeft <;> simp)
        · exact absurd hL (by rw [hside_uw]; cases u.isLeft <;> simp)
        · exact absurd hxy (Finset.ne_of_mem_erase (embY j').2).symm
        · exact absurd hL (by rw [hside_X i, hside_uw]; cases u.isLeft <;> simp)
        · exact congrArg (Sum.inl ∘ some) (embX.injective (Subtype.ext hxy))
        · exact absurd hxy (Finset.ne_of_mem_erase (embX i).2)
        · exact absurd hL (by
            rw [hside_X i, hside_Y j']; rcases u with _ | _ <;> rcases w with _ | _ <;> simp_all)
        · exact absurd hL (by rw [hside_uw]; cases u.isLeft <;> simp)
        · exact absurd hxy (Finset.ne_of_mem_erase (embX i').2).symm
        · rfl
        · exact absurd hL (by rw [hside_Y j', hside_uw]; cases u.isLeft <;> simp)
        · exact absurd hxy (Finset.ne_of_mem_erase (embY j).2)
        · exact absurd hL (by
            rw [hside_Y j, hside_X i']; rcases u with _ | _ <;> rcases w with _ | _ <;> simp_all)
        · exact absurd hL (by rw [hside_Y j, hside_uw]; cases u.isLeft <;> simp)
        · exact congrArg (Sum.inr ∘ some) (embY.injective (Subtype.ext hxy))
      refine ⟨⟨⟨f, fun {x y} hadj ↦ ?_⟩, hfinj⟩⟩
      rcases x with (none | i) | (none | j) <;> rcases y with (none | i') | (none | j') <;>
        simp [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr,
          doubleStar_adj_inr_inl, doubleStar_adj_inr_inr] at hadj
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (embX i').2)
      · exact hw_adj.symm
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (embX i).2)).symm
      · exact hw_adj
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (embY j').2)
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (embY j).2)).symm

/-- Upper bound for the unbalanced double star $D_{s, 2s}$ (`main.tex` line 700):
`ex_b(n, doubleStar s (2 * s)) ≤ 2 * s * n` for all `1 ≤ s` and `n`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    bipartiteExtremalNumberSymm n (doubleStar s (2 * s)) ≤ 2 * s * n := by
  rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
  intro G _ hle hfree; rw [Fintype.card_fin]; by_contra hlt; push Not at hlt
  exact hfree (doubleStar_isContained_of_mul_lt_edges s hs (n + n) n n G rfl hle (by linarith))

end UpperBounds

/-! ### 3. Theorem 11: `gammaB = 2 / 3` -/

section Theorem11

/-- **Theorem 11, lower bound**: For every tree `T` on `Fin m` (`3 ≤ m`),
`2 / 3 ≤ gammaBTree T`. -/
theorem two_thirds_le_gammaBTree {m : ℕ} (hm : 3 ≤ m) {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    (2 : ℝ) / 3 ≤ gammaBTree T := by
  change (2 : ℝ) / 3 ≤ limsup (fun n : ℕ ↦ (bipartiteExtremalNumberSymm n T : ℝ) /
    (((card (Fin m) : ℝ) - 2) * (n : ℝ))) atTop
  rw [Fintype.card_fin]
  obtain ⟨s, L, T', hsL, hsum, hs_pos, he, _, hconn, hT'⟩ := exists_tree_bipartite_iso hT
  have hs1 : 1 ≤ s := hs_pos (by omega); have hL2 : 2 ≤ L := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hhi : ∀ᶠ (n : ℕ) in atTop,
      (bipartiteExtremalNumberSymm n T : ℝ) / (((m : ℝ) - 2) * (n : ℝ)) ≤ 2 :=
    (eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn ↦ by
      rw [div_le_iff₀ (mul_pos hm_pos (Nat.cast_pos.mpr (by omega)))]
      have hnat := bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul hT
        (by rw [Fintype.card_fin]; omega) n
      rw [Fintype.card_fin] at hnat
      have hreal : (bipartiteExtremalNumberSymm n T : ℝ) ≤ ((2 * (m - 2) * n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m)] at hreal
      push_cast at hreal; linarith
  have hlim_of : ∀ (C : ℝ) (N₀ : ℕ), (∀ n : ℕ, max N₀ 1 ≤ n →
      (2 / 3) * ((m : ℝ) - 2) * (n : ℝ) - C * ((m : ℝ) - 2) ≤
        (bipartiteExtremalNumberSymm n T : ℝ)) →
      (2 : ℝ) / 3 ≤ limsup (fun n : ℕ ↦ (bipartiteExtremalNumberSymm n T : ℝ) /
        (((m : ℝ) - 2) * (n : ℝ))) atTop :=
    fun C N₀ hstep ↦ le_limsup_of_eventually_sub_div (C := C) (B := 2) hhi
      ((eventually_ge_atTop (max N₀ 1)).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ (mul_pos hm_pos hn_pos)]
        have h1 : ((2 : ℝ) / 3 - C / (n : ℝ)) * (((m : ℝ) - 2) * (n : ℝ)) =
            (2 / 3) * ((m : ℝ) - 2) * (n : ℝ) - C * ((m : ℝ) - 2) := by
          field_simp [ne_of_gt hn_pos]
        linarith [hstep n hn])
  by_cases hcase : L < 2 * s
  · refine hlim_of (2 * ((s : ℝ) - 1) ^ 2 / ((m : ℝ) - 2)) (s - 1) fun n hn ↦ ?_
    have hn_s : s - 1 ≤ n := le_of_max_le_left hn
    have hreal : ((2 * (s - 1) * (n - (s - 1)) : ℕ) : ℝ) ≤
        (bipartiteExtremalNumberSymm n T : ℝ) := by
      exact_mod_cast bipartiteExtremalNumberSymm_ge_of_smallerPart he hconn hT' hs1 hsL hn_s
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs1, Nat.cast_sub hn_s, Nat.cast_sub hs1] at hreal
    push_cast at hreal; have hm_le : (m : ℝ) - 2 ≤ 3 * ((s : ℝ) - 1) := by
      have h1 : (m : ℝ) ≤ ((3 * s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * s - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * s)] at h1; push_cast at h1; linarith
    have hc : (2 * ((s : ℝ) - 1) ^ 2 / ((m : ℝ) - 2)) * ((m : ℝ) - 2) = 2 * ((s : ℝ) - 1) ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hm_pos)
    nlinarith
  · push Not at hcase
    refine hlim_of (((L : ℝ) - 1) ^ 2 / ((m : ℝ) - 2)) 1 fun n _ ↦ ?_
    have hreal : (((n / (L - 1)) * (L - 1) ^ 2 : ℕ) : ℝ) ≤
        (bipartiteExtremalNumberSymm n T : ℝ) := by
      exact_mod_cast bipartiteExtremalNumberSymm_ge_of_largerPart he hconn hT' hL2 n
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ L)] at hreal; push_cast at hreal
    have hdiv_real : (n : ℝ) - ((L : ℝ) - 1) ≤ ((n / (L - 1) : ℕ) : ℝ) * ((L : ℝ) - 1) := by
      have hnat : n ≤ (n / (L - 1) + 1) * (L - 1) := by
        have := Nat.lt_div_mul_add (a := n) (by omega : 0 < L - 1)
        have : (n / (L - 1) + 1) * (L - 1) = n / (L - 1) * (L - 1) + (L - 1) := by ring
        omega
      have h1 : (n : ℝ) ≤ (((n / (L - 1) + 1) * (L - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ L)] at h1
      push_cast at h1; linarith
    have hm_le : 2 * ((m : ℝ) - 2) ≤ 3 * ((L : ℝ) - 1) := by
      have : 2 * (m : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ 3 * L)
      linarith
    have hc : (((L : ℝ) - 1) ^ 2 / ((m : ℝ) - 2)) * ((m : ℝ) - 2) = ((L : ℝ) - 1) ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hm_pos)
    nlinarith

/-- **Theorem 11, upper bound witness**: For every `1 ≤ s`,
`gammaBTree (doubleStar s (2 * s)) ≤ 2 / 3`. -/
theorem gammaBTree_doubleStar_le_two_thirds {s : ℕ} (hs : 1 ≤ s) :
    gammaBTree (doubleStar s (2 * s)) ≤ (2 : ℝ) / 3 := by
  have hcard : card (Option (Fin s) ⊕ Option (Fin (2 * s))) = 3 * s + 2 := by simp; ring
  refine limsup_le_of_eventually (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by have : (2 : ℝ) ≤ (card (Option (Fin s) ⊕ Option (Fin (2 * s))) : ℝ) := by
                      rw [hcard]; exact_mod_cast (by omega : 2 ≤ 3 * s + 2)
                    linarith) (Nat.cast_nonneg _)))
    ((eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn1 ↦ ?_)
  rw [hcard]; have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_cast : (((3 * s + 2 : ℕ) : ℝ) - 2) * (n : ℝ) = (3 * (s : ℝ)) * (n : ℝ) := by
    push_cast; ring
  rw [hcard_cast, div_le_iff₀ (mul_pos (mul_pos (by norm_num) hs_pos) hn_pos)]
  have hreal : (bipartiteExtremalNumberSymm n (doubleStar s (2 * s)) : ℝ) ≤
      ((2 * s * n : ℕ) : ℝ) := by exact_mod_cast bipartiteExtremalNumberSymm_doubleStar_le hs n
  push_cast at hreal ⊢; nlinarith

/-- **Theorem 11, infimum over $\mathcal{T}_k$**: For every `3 ≤ k`,
`sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } = 2 / 3`. -/
theorem sInf_gammaBTree_eq_two_thirds {k : ℕ} (hk : 3 ≤ k) :
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } = (2 : ℝ) / 3 := by
  let S := { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r }
  have hcard : card (Option (Fin k) ⊕ Option (Fin (2 * k))) = 3 * k + 2 := by simp; ring
  let e : Fin (3 * k + 2) ≃ Option (Fin k) ⊕ Option (Fin (2 * k)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let Tk : SimpleGraph (Fin (3 * k + 2)) := (doubleStar k (2 * k)).comap e
  have hTk_iso : Tk ≃g doubleStar k (2 * k) := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hTk_gamma : gammaBTree Tk = gammaBTree (doubleStar k (2 * k)) := by
    change limsup (fun n : ℕ ↦ (bipartiteExtremalNumberSymm n Tk : ℝ) /
      (((card (Fin (3 * k + 2)) : ℝ) - 2) * (n : ℝ))) atTop =
      limsup (fun n : ℕ ↦ (bipartiteExtremalNumberSymm n (doubleStar k (2 * k)) : ℝ) /
        (((card (Option (Fin k) ⊕ Option (Fin (2 * k))) : ℝ) - 2) * (n : ℝ))) atTop
    congr 1; ext n; rw [hcard, Fintype.card_fin]; congr 1
    exact_mod_cast bipartiteExtremalNumber_congr rfl rfl hTk_iso
  have hmem : gammaBTree Tk ∈ S :=
    ⟨⟨3 * k + 2, ⟨Tk, by omega, (hTk_iso.isTree_iff).mpr (isTree_doubleStar k (2 * k))⟩⟩, rfl⟩
  have hlo : ∀ r ∈ S, (2 : ℝ) / 3 ≤ r := by
    rintro r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩; exact two_thirds_le_gammaBTree (hk.trans hm_ge) hT
  exact le_antisymm
    ((csInf_le ⟨(2 : ℝ) / 3, hlo⟩ hmem).trans
      (hTk_gamma.trans_le (gammaBTree_doubleStar_le_two_thirds (by omega))))
    (le_csInf ⟨gammaBTree Tk, hmem⟩ hlo)

/-- **Theorem 11**: The worst-case bipartite Turán ratio is `gammaB = 2 / 3`. -/
theorem gammaB_eq_two_thirds : gammaB = (2 : ℝ) / 3 :=
  (Filter.liminf_congr ((eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦
    sInf_gammaBTree_eq_two_thirds hk)).trans (Filter.liminf_const ((2 : ℝ) / 3))

end Theorem11

end Papers.arxiv_2502_09052
