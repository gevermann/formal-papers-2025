module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.SimpleGraph.RecoloringProduct
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2504_20978.Townhouse

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Basement Townhouse Graphs and Non-Uniqueness at Chromatic Level

This module formalizes the basement townhouse construction `TH̲_n`, Corollaries
`cor:3-chromatic-isolated` and `cor:k-chromatic-isolated`, Theorem `thm:townhouse`, and the
disconnected-versus-connected theorem from Section 3 of Shamil Asgarli, Sara Krehbiel, and
Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`):

- `basementTownhouseGraph`, `basementTownhouseGraph_connected`,
  `basementTownhouseGraph_chromaticNumber`, `recoloringGraph_basementTownhouseGraph_iso`: for
  `n ≥ 1`, `TH̲_n` is connected, `3`-chromatic, and has `3`-recoloring graph isomorphic to the
  edgeless graph on `6 * (n + 2)` vertices.
- `exists_connected_chromaticThree_recoloringGraph_edgeless` (`cor:3-chromatic-isolated`): for
  `r ≥ 1`, there exists a connected `3`-chromatic graph whose `3`-coloring graph is `N_{6r}`.
- `exists_connected_chromatic_recoloringGraph_edgeless` (`cor:k-chromatic-isolated`): for
  `r ≥ 1` and `k ≥ 3`, there exists a connected `k`-chromatic graph whose `k`-coloring graph is
  `N_{k! * r}`.
- `exists_distinct_chromatic_iso_recoloringGraph` (`thm:townhouse`): for all `χ₁, χ₂ ≥ 3`, there
  exist nonisomorphic graphs `G₁, G₂` with `χ(G₁) = χ₁`, `χ(G₂) = χ₂`, and
  `C_{χ₁}(G₁) ≃g C_{χ₂}(G₂)`.
- `exists_disconnected_connected_iso_recoloringGraph`: for `3 ≤ χ₁ ≤ χ₂`, one can additionally
  choose `G₁` disconnected and `G₂` connected.

All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 1: Basement Townhouse Graph `TH̲_n` and Triangle-Frozen `3`-Coloring Graph -/

section BasementTownhouse

/-- The basement townhouse graph `TH̲_n`, obtained from `TH_n` by attaching `n` basement
vertices `inr k` adjacent to `inl (floor k.castSucc)` and `inl (floor k.succ)`. -/
def basementTownhouseGraph (n : ℕ) : SimpleGraph (TownhouseVertex n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl u, .inl v => (townhouseGraph n).Adj u v
    | .inl u, .inr k => u = .floor k.castSucc ∨ u = .floor k.succ
    | .inr k, .inl u => u = .floor k.castSucc ∨ u = .floor k.succ
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact h.symm
      | inr k => exact h
    | inr k =>
      cases y with
      | inl u => exact h
      | inr l => exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact (townhouseGraph n).loopless.irrefl _ h
    | inr k => exact h⟩

theorem basementTownhouseGraph_def (n : ℕ) :
    (basementTownhouseGraph n).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => (townhouseGraph n).Adj u v
      | .inl u, .inr k => u = .floor k.castSucc ∨ u = .floor k.succ
      | .inr k, .inl u => u = .floor k.castSucc ∨ u = .floor k.succ
      | .inr _, .inr _ => False := by rfl

@[simp]
theorem basementTownhouseGraph_adj_inl_inl {n : ℕ} (u v : TownhouseVertex n) :
    (basementTownhouseGraph n).Adj (.inl u) (.inl v) ↔ (townhouseGraph n).Adj u v := by rfl

@[simp]
theorem basementTownhouseGraph_adj_inl_inr {n : ℕ} (u : TownhouseVertex n) (k : Fin n) :
    (basementTownhouseGraph n).Adj (.inl u) (.inr k) ↔
      u = .floor k.castSucc ∨ u = .floor k.succ := by rfl

@[simp]
theorem basementTownhouseGraph_adj_inr_inl {n : ℕ} (k : Fin n) (u : TownhouseVertex n) :
    (basementTownhouseGraph n).Adj (.inr k) (.inl u) ↔
      u = .floor k.castSucc ∨ u = .floor k.succ := by rfl

@[simp]
theorem basementTownhouseGraph_adj_inr_inr {n : ℕ} (k l : Fin n) :
    ¬(basementTownhouseGraph n).Adj (.inr k) (.inr l) := by exact id

instance instDecidableRelBasementTownhouseGraphAdj (n : ℕ) :
    DecidableRel (basementTownhouseGraph n).Adj
  | .inl u, .inl v => decidable_of_iff _ (basementTownhouseGraph_adj_inl_inl u v).symm
  | .inl u, .inr k => decidable_of_iff _ (basementTownhouseGraph_adj_inl_inr u k).symm
  | .inr k, .inl u => decidable_of_iff _ (basementTownhouseGraph_adj_inr_inl k u).symm
  | .inr k, .inr l => isFalse (basementTownhouseGraph_adj_inr_inr k l)

/-- Canonical inclusion homomorphism from `TH_n` into `TH̲_n`. -/
def townhouseToBasementHom (n : ℕ) : townhouseGraph n →g basementTownhouseGraph n where
  toFun := .inl
  map_rel' h := by simp [h]

@[simp]
theorem townhouseToBasementHom_apply {n : ℕ} (u : TownhouseVertex n) :
    townhouseToBasementHom n u = .inl u := by rfl

/-- Every basement townhouse graph `TH̲_n` is connected. -/
theorem basementTownhouseGraph_connected (n : ℕ) : (basementTownhouseGraph n).Connected := by
  have : Nonempty (TownhouseVertex n ⊕ Fin n) := ⟨.inl (.floor 0)⟩
  have hinl : ∀ u : TownhouseVertex n,
      (basementTownhouseGraph n).Reachable (.inl (.floor 0)) (.inl u) := fun u ↦
    ((townhouseGraph_connected n).preconnected (.floor 0) u).map (townhouseToBasementHom n)
  have hreach : ∀ x : TownhouseVertex n ⊕ Fin n,
      (basementTownhouseGraph n).Reachable (.inl (.floor 0)) x := by
    intro x
    cases x with
    | inl u => exact hinl u
    | inr k =>
      have hadj : (basementTownhouseGraph n).Adj (.inl (.floor k.castSucc)) (.inr k) := by simp
      exact (hinl (.floor k.castSucc)).trans hadj.reachable
  exact Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)

private lemma fin3_neg_add_ne :
    ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide

private lemma fin3_eq_neg_add_of_ne :
    ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → c = -(a + b) := by decide

private lemma fin3_eq_of_ne_pair :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

private lemma recoloringGraph_eq_bot_of_forall_triangle {V : Type*} {G : SimpleGraph V}
    (htri : ∀ v : V, ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w) :
    G.recoloringGraph (Fin 3) = ⊥ := by
  classical
  ext α β
  simp only [recoloringGraph_adj, bot_adj, iff_false, not_and, not_exists]
  intro hne v hv
  obtain ⟨u, w, hvu, hvw, huw⟩ := htri v
  have hαβ_u : α u = β u := hv u (G.ne_of_adj hvu).symm
  have hαβ_w : α w = β w := hv w (G.ne_of_adj hvw).symm
  have hdiff : α v ≠ β v := by
    intro heq
    apply hne
    apply DFunLike.ext
    intro x
    by_cases hx : x = v
    · subst hx; exact heq
    · exact hv x hx
  exact hdiff (fin3_eq_of_ne_pair (α u) (α w) (α v) (β v) (α.valid huw)
    (α.valid hvu) (α.valid hvw) (hαβ_u ▸ β.valid hvu) (hαβ_w ▸ β.valid hvw))

/-- Bijection between proper `3`-colorings of `TH_n` and proper `3`-colorings of `TH̲_n`: each
basement vertex receives the unique color distinct from its two floor neighbors. -/
def basementTownhouseColoringEquiv (n : ℕ) :
    (townhouseGraph n).Coloring (Fin 3) ≃ (basementTownhouseGraph n).Coloring (Fin 3) where
  toFun α := Coloring.mk
    (fun x ↦ match x with
      | .inl u => α u
      | .inr k => -(α (.floor k.castSucc) + α (.floor k.succ)))
    fun {x y} h ↦ by
      cases x with
      | inl u =>
        cases y with
        | inl v => exact α.valid (by simpa using h)
        | inr k =>
          simp only [basementTownhouseGraph_adj_inl_inr] at h
          have hpair : (townhouseGraph n).Adj (.floor k.castSucc) (.floor k.succ) := by simp
          have hne := (fin3_neg_add_ne _ _ (α.valid hpair))
          rcases h with rfl | rfl
          · exact hne.1.symm
          · exact hne.2.symm
      | inr k =>
        cases y with
        | inl u =>
          simp only [basementTownhouseGraph_adj_inr_inl] at h
          have hpair : (townhouseGraph n).Adj (.floor k.castSucc) (.floor k.succ) := by simp
          have hne := (fin3_neg_add_ne _ _ (α.valid hpair))
          rcases h with rfl | rfl
          · exact hne.1
          · exact hne.2
        | inr l => exact False.elim (basementTownhouseGraph_adj_inr_inr k l h)
  invFun β := β.comap (townhouseToBasementHom n)
  left_inv α := by
    apply DFunLike.ext
    intro u
    rfl
  right_inv β := by
    apply DFunLike.ext
    intro x
    cases x with
    | inl u => rfl
    | inr k =>
      have hadj0 :
          (basementTownhouseGraph n).Adj (.inl (.floor k.castSucc)) (.inl (.floor k.succ)) := by
        simp
      have hadj1 : (basementTownhouseGraph n).Adj (.inr k) (.inl (.floor k.castSucc)) := by simp
      have hadj2 : (basementTownhouseGraph n).Adj (.inr k) (.inl (.floor k.succ)) := by simp
      exact (fin3_eq_neg_add_of_ne _ _ _ (β.valid hadj0) (β.valid hadj1) (β.valid hadj2)).symm

@[simp]
theorem basementTownhouseColoringEquiv_symm_apply (n : ℕ)
    (β : (basementTownhouseGraph n).Coloring (Fin 3)) (u : TownhouseVertex n) :
    (basementTownhouseColoringEquiv n).symm β u = β (.inl u) := by rfl

/-- For `n ≥ 1`, the basement townhouse graph `TH̲_n` has chromatic number `3`. -/
theorem basementTownhouseGraph_chromaticNumber {n : ℕ} (hn : 1 ≤ n) :
    (basementTownhouseGraph n).chromaticNumber = 3 := by
  have hle : (basementTownhouseGraph n).chromaticNumber ≤ 3 :=
    (basementTownhouseColoringEquiv n
      (townhouseColoring n (Equiv.refl _) 0)).colorable.chromaticNumber_le
  have hge : (3 : ℕ∞) ≤ (basementTownhouseGraph n).chromaticNumber := by
    rw [← townhouseGraph_chromaticNumber hn]
    exact chromaticNumber_mono_of_hom (townhouseToBasementHom n)
  exact le_antisymm hle (by simpa using hge)

private lemma basementTownhouseGraph_forall_triangle {n : ℕ} (hn : 1 ≤ n)
    (x : TownhouseVertex n ⊕ Fin n) :
    ∃ y z : TownhouseVertex n ⊕ Fin n,
      (basementTownhouseGraph n).Adj x y ∧
      (basementTownhouseGraph n).Adj x z ∧
      (basementTownhouseGraph n).Adj y z := by
  cases x with
  | inr k =>
    refine ⟨.inl (.floor k.castSucc), .inl (.floor k.succ), by simp, by simp, by simp⟩
  | inl u =>
    cases u with
    | floor i =>
      by_cases hi : i.1 < n
      · let k : Fin n := ⟨i.1, hi⟩
        have hik : i = k.castSucc := Fin.ext rfl
        refine ⟨.inl (.floor k.succ), .inr k, ?_, ?_, by simp⟩ <;> simp [hik]
      · have hin : i.1 = n := by omega
        let k : Fin n := ⟨n - 1, by omega⟩
        have hik : i = k.succ := Fin.ext (by simp [k]; omega)
        refine ⟨.inl (.floor k.castSucc), .inr k, ?_, ?_, by simp⟩ <;> simp [hik]
    | eave i =>
      by_cases hi : i.1 < n
      · let k : Fin n := ⟨i.1, hi⟩
        have hik : i = k.castSucc := Fin.ext rfl
        refine ⟨.inl (.eave k.succ), .inl (.roof k), ?_, ?_, by simp⟩ <;> simp [hik]
      · have hin : i.1 = n := by omega
        let k : Fin n := ⟨n - 1, by omega⟩
        have hik : i = k.succ := Fin.ext (by simp [k]; omega)
        refine ⟨.inl (.eave k.castSucc), .inl (.roof k), ?_, ?_, by simp⟩ <;> simp [hik]
    | roof k =>
      exact ⟨.inl (.eave k.castSucc), .inl (.eave k.succ), by simp, by simp, by simp⟩

/-- For `n ≥ 1`, every vertex of `TH̲_n` lies in a triangle, so its `3`-recoloring graph is
edgeless. -/
theorem recoloringGraph_basementTownhouseGraph_eq_bot {n : ℕ} (hn : 1 ≤ n) :
    (basementTownhouseGraph n).recoloringGraph (Fin 3) = ⊥ :=
  recoloringGraph_eq_bot_of_forall_triangle (basementTownhouseGraph_forall_triangle hn)

private lemma recoloringGraph_iso_bot_of_eq_bot {V : Type*} [Finite V] {G : SimpleGraph V}
    {k m : ℕ} (hbot : G.recoloringGraph (Fin k) = ⊥)
    (hcard : Nat.card (G.Coloring (Fin k)) = m) :
    Nonempty (G.recoloringGraph (Fin k) ≃g (⊥ : SimpleGraph (Fin m))) := by
  classical
  let _ := Fintype.ofFinite (G.Coloring (Fin k))
  have hfc : Fintype.card (G.Coloring (Fin k)) = m := by rwa [← Nat.card_eq_fintype_card]
  let e : G.Coloring (Fin k) ≃ Fin m := Fintype.equivFinOfCardEq hfc
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {α β} ↦ ?_ }⟩
  rw [hbot, bot_adj, bot_adj]

/-- For `n ≥ 1`, `(basementTownhouseGraph n).recoloringGraph (Fin 3)` is isomorphic to the
edgeless graph on `6 * (n + 2)` vertices. -/
theorem recoloringGraph_basementTownhouseGraph_iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((basementTownhouseGraph n).recoloringGraph (Fin 3) ≃g
      (⊥ : SimpleGraph (Fin (6 * (n + 2))))) := by
  have hbot := recoloringGraph_basementTownhouseGraph_eq_bot hn
  obtain ⟨e⟩ := recoloringGraph_townhouseGraph_iso hn
  have hcard : Nat.card ((basementTownhouseGraph n).Coloring (Fin 3)) = 6 * (n + 2) := by
    rw [← Nat.card_congr (basementTownhouseColoringEquiv n), Nat.card_congr e.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  exact recoloringGraph_iso_bot_of_eq_bot hbot hcard

end BasementTownhouse

/-! ### Part 2: Isolated `3`-Chromatic and `k`-Chromatic Realizations -/

section IsolatedChromatic

private lemma perm_eq_of_forall_ne_eq {k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin k)} (i₀ : Fin k)
    (h : ∀ i : Fin k, i ≠ i₀ → σ₁ i = σ₂ i) : σ₁ = σ₂ := by
  apply Equiv.ext
  intro i
  by_cases hi : i = i₀
  · subst hi
    by_contra hne
    obtain ⟨j, hj⟩ := σ₁.surjective (σ₂ i)
    have hji : j ≠ i := fun heq ↦ hne (by subst heq; exact hj)
    exact hji (σ₂.injective ((h j hji).symm.trans hj))
  · exact h i hi

private noncomputable def topFinColoringEquiv (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).Coloring (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun α := Equiv.ofBijective α
    ((Fintype.bijective_iff_injective_and_card α).mpr ⟨fun _ _ h ↦ by
      by_contra hne; exact α.valid hne h, rfl⟩)
  invFun σ := Coloring.mk σ fun h ↦ σ.injective.ne h
  left_inv _ := by apply DFunLike.ext; intro _; rfl
  right_inv _ := by apply Equiv.ext; intro _; rfl

private lemma top_fin_recoloringGraph_eq_bot (k : ℕ) :
    ((⊤ : SimpleGraph (Fin k)).recoloringGraph (Fin k)) = ⊥ := by
  ext α β
  simp only [recoloringGraph_adj, bot_adj, iff_false, not_and, not_exists]
  intro hne v hv
  apply hne
  have hperm : topFinColoringEquiv k α = topFinColoringEquiv k β :=
    perm_eq_of_forall_ne_eq v fun w hw ↦ hv w hw
  exact (topFinColoringEquiv k).injective hperm

private lemma card_top_fin_coloring (k : ℕ) :
    Nat.card ((⊤ : SimpleGraph (Fin k)).Coloring (Fin k)) = k.factorial := by
  rw [Nat.card_congr (topFinColoringEquiv k), Nat.card_perm, Nat.card_fin]

private def friendshipTwoGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelFriendshipTwoAdj : DecidableRel friendshipTwoGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma friendshipTwoGraph_connected : friendshipTwoGraph.Connected := by
  have h0 : ∀ v : Fin 5, friendshipTwoGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

private lemma friendshipTwoGraph_chromaticNumber : friendshipTwoGraph.chromaticNumber = 3 := by
  have hcol : friendshipTwoGraph.Colorable 3 := by
    let col : Fin 5 → Fin 3 := fun u ↦ match u with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 1
      | 4 => 2
    have hall : ∀ u v : Fin 5, friendshipTwoGraph.Adj u v → col u ≠ col v := by decide
    exact (Coloring.mk col fun {u v} h ↦ hall u v h).colorable
  have hge : (3 : ℕ∞) ≤ friendshipTwoGraph.chromaticNumber := by
    let f : Fin 3 → Fin 5 := fun i ↦ i.castAdd 2
    have hall : ∀ a b : Fin 3, a ≠ b → friendshipTwoGraph.Adj (f a) (f b) := by decide
    exact le_chromaticNumber_of_pairwise_adj (by simp) f (fun _ _ hab ↦ hall _ _ hab)
  exact le_antisymm hcol.chromaticNumber_le hge

private lemma friendshipTwo_pair_cases :
    ∀ a0 a1 a2 a3 a4 : Fin 3,
      a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a3 ≠ a4 →
      (a3 = a1 ∧ a4 = a2) ∨ (a3 = a2 ∧ a4 = a1) := by decide

private lemma friendshipTwo_from_tuple_valid :
    ∀ a0 a1 a2 : Fin 3, ∀ b : Bool, a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 →
      ∀ u v : Fin 5, friendshipTwoGraph.Adj u v →
        (match u with
          | 0 => a0 | 1 => a1 | 2 => a2
          | 3 => if b then a1 else a2 | 4 => if b then a2 else a1) ≠
        (match v with
          | 0 => a0 | 1 => a1 | 2 => a2
          | 3 => if b then a1 else a2 | 4 => if b then a2 else a1) := by decide

private lemma card_friendshipTwoGraph_coloring :
    Nat.card (friendshipTwoGraph.Coloring (Fin 3)) = 12 := by
  let e : friendshipTwoGraph.Coloring (Fin 3) ≃
      ((⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3) × Bool) :=
    { toFun := fun c ↦
        (Coloring.mk (fun i ↦ c (i.castAdd 2)) fun {i j} hij ↦ by
          apply c.valid
          have hall : ∀ x y : Fin 3, x ≠ y →
              friendshipTwoGraph.Adj (x.castAdd 2) (y.castAdd 2) := by decide
          exact hall i j hij,
         decide (c 3 = c 1))
      invFun := fun p ↦ Coloring.mk
        (fun x ↦ match x with
          | 0 => p.1 0
          | 1 => p.1 1
          | 2 => p.1 2
          | 3 => if p.2 then p.1 1 else p.1 2
          | 4 => if p.2 then p.1 2 else p.1 1)
        fun {u v} h ↦ friendshipTwo_from_tuple_valid (p.1 0) (p.1 1) (p.1 2) p.2
          (p.1.valid (by decide)) (p.1.valid (by decide)) (p.1.valid (by decide)) u v h
      left_inv := fun c ↦ by
        apply DFunLike.ext
        intro x
        have hcases := friendshipTwo_pair_cases (c 0) (c 1) (c 2) (c 3) (c 4)
          (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
          (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
        rcases hcases with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · fin_cases x
          · rfl
          · rfl
          · rfl
          · change (if decide (c 3 = c 1) = true then c 1 else c 2) = c 3
            simp [h3]
          · change (if decide (c 3 = c 1) = true then c 2 else c 1) = c 4
            simp [h3, h4]
        · have hne : c 2 ≠ c 1 := (c.valid (by decide)).symm
          fin_cases x
          · rfl
          · rfl
          · rfl
          · change (if decide (c 3 = c 1) = true then c 1 else c 2) = c 3
            simp [h3, hne]
          · change (if decide (c 3 = c 1) = true then c 2 else c 1) = c 4
            simp [h3, hne, h4]
      right_inv := fun ⟨g, b⟩ ↦ by
        refine Prod.ext ?_ ?_
        · apply DFunLike.ext; intro i; fin_cases i <;> rfl
        · cases b
          · change decide (g 2 = g 1) = false
            exact decide_eq_false (g.valid (by decide)).symm
          · change decide (g 1 = g 1) = true
            exact decide_eq_true rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_top_fin_coloring, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  decide

private lemma friendshipTwoGraph_recoloringGraph_eq_bot :
    friendshipTwoGraph.recoloringGraph (Fin 3) = ⊥ := by
  refine recoloringGraph_eq_bot_of_forall_triangle ?_
  have hall : ∀ v : Fin 5, ∃ u w : Fin 5,
      friendshipTwoGraph.Adj v u ∧ friendshipTwoGraph.Adj v w ∧
        friendshipTwoGraph.Adj u w := by decide
  exact hall

/-- For every `r ≥ 1`, there exists a connected finite graph `G` with `χ(G) = 3` whose
`3`-coloring graph is the edgeless graph on `6 * r` vertices (`cor:3-chromatic-isolated`). -/
theorem exists_connected_chromaticThree_recoloringGraph_edgeless (r : ℕ) (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.chromaticNumber = 3 ∧
      G.recoloringGraph (Fin 3) = ⊥ ∧ Nat.card (G.Coloring (Fin 3)) = 6 * r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨Fin 3, inferInstance, ⊤, ?_, ?_, top_fin_recoloringGraph_eq_bot 3, ?_⟩
    · exact Connected.mk fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact Reachable.refl u
        · exact Adj.reachable huv
    · rw [chromaticNumber_top, Fintype.card_fin]; norm_num
    · rw [card_top_fin_coloring]; decide
  · rcases eq_or_lt_of_le (show 2 ≤ r from hr2) with rfl | hr3
    · exact ⟨Fin 5, inferInstance, friendshipTwoGraph, friendshipTwoGraph_connected,
        friendshipTwoGraph_chromaticNumber, friendshipTwoGraph_recoloringGraph_eq_bot,
        by simpa using card_friendshipTwoGraph_coloring⟩
    · refine ⟨TownhouseVertex (r - 2) ⊕ Fin (r - 2), inferInstance,
        basementTownhouseGraph (r - 2), basementTownhouseGraph_connected (r - 2),
        basementTownhouseGraph_chromaticNumber (by omega),
        recoloringGraph_basementTownhouseGraph_eq_bot (by omega), ?_⟩
      obtain ⟨e⟩ := recoloringGraph_basementTownhouseGraph_iso (n := r - 2) (by omega)
      rw [Nat.card_congr e.toEquiv, Nat.card_fin]
      omega

private lemma completeJoin_unit_connected {V : Type*} (G : SimpleGraph V) :
    (G.completeJoin (⊤ : SimpleGraph Unit)).Connected := by
  have : Nonempty (V ⊕ Unit) := ⟨.inr ()⟩
  have hreach : ∀ x : V ⊕ Unit,
      (G.completeJoin (⊤ : SimpleGraph Unit)).Reachable (.inr ()) x := by
    intro x
    cases x with
    | inl v => exact (completeJoin_adj_inr_inl G (⊤ : SimpleGraph Unit) () v).reachable
    | inr u => cases u; exact Reachable.refl (Sum.inr ())
  exact Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)

private def swapLastPred {k : ℕ} (c x : Fin (k + 1)) (hx : x ≠ c) : Fin k :=
  ⟨(Equiv.swap c (Fin.last k) x).1, by
    refine Fin.lt_last_iff_ne_last.mpr ?_
    intro heq
    apply hx
    have hswap : Equiv.swap c (Fin.last k) x = Equiv.swap c (Fin.last k) c := by
      simpa [Equiv.swap_apply_left] using heq
    exact (Equiv.swap c (Fin.last k)).injective hswap⟩

private def swapLastSucc {k : ℕ} (c : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  Equiv.swap c (Fin.last k) i.castSucc

private lemma swapLastSucc_ne {k : ℕ} (c : Fin (k + 1)) (i : Fin k) :
    swapLastSucc c i ≠ c := by
  intro heq
  have hswap : Equiv.swap c (Fin.last k) i.castSucc =
      Equiv.swap c (Fin.last k) (Fin.last k) :=
    heq.trans (Equiv.swap_apply_right c (Fin.last k)).symm
  have hcast : i.castSucc = Fin.last k := (Equiv.swap c (Fin.last k)).injective hswap
  exact (Fin.castSucc_lt_last i).ne hcast

private lemma swapLastSucc_injective {k : ℕ} (c : Fin (k + 1)) :
    Function.Injective (swapLastSucc c) :=
  fun _ _ h ↦ Fin.castSucc_injective _ ((Equiv.swap c (Fin.last k)).injective h)

private lemma swapLastPred_inj {k : ℕ} {c x y : Fin (k + 1)} (hx : x ≠ c) (hy : y ≠ c)
    (h : swapLastPred c x hx = swapLastPred c y hy) : x = y := by
  have hval : (swapLastPred c x hx).1 = (swapLastPred c y hy).1 := congrArg Fin.val h
  exact (Equiv.swap c (Fin.last k)).injective (Fin.ext hval)

private lemma swap_twice {α : Type*} [DecidableEq α] (a b x : α) :
    Equiv.swap a b (Equiv.swap a b x) = x := by
  trans (Equiv.swap a b).symm (Equiv.swap a b x)
  · rw [Equiv.symm_swap]
  · exact (Equiv.swap a b).symm_apply_apply x

private lemma swapLastSucc_swapLastPred {k : ℕ} {c x : Fin (k + 1)} (hx : x ≠ c) :
    swapLastSucc c (swapLastPred c x hx) = x := by
  have hcast : (swapLastPred c x hx).castSucc = Equiv.swap c (Fin.last k) x := Fin.ext rfl
  simp only [swapLastSucc, hcast]
  exact swap_twice c (Fin.last k) x

private lemma swapLastPred_swapLastSucc {k : ℕ} (c : Fin (k + 1)) (i : Fin k) :
    swapLastPred c (swapLastSucc c i) (swapLastSucc_ne c i) = i := by
  apply Fin.ext
  change (Equiv.swap c (Fin.last k) (Equiv.swap c (Fin.last k) i.castSucc)).1 = i.1
  rw [swap_twice]
  rfl

private def completeJoinUnitColoringEquiv {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (G.completeJoin (⊤ : SimpleGraph Unit)).Coloring (Fin (k + 1)) ≃
      Fin (k + 1) × G.Coloring (Fin k) where
  toFun β :=
    let c := β (.inr ())
    (c, Coloring.mk
      (fun v ↦ swapLastPred c (β (.inl v)) (β.valid (completeJoin_adj_inl_inr G _ v ())))
      fun {v₁ v₂} hv h ↦ by
        have hne1 : β (.inl v₁) ≠ c := β.valid (completeJoin_adj_inl_inr G _ v₁ ())
        have hne2 : β (.inl v₂) ≠ c := β.valid (completeJoin_adj_inl_inr G _ v₂ ())
        have hadj : (G.completeJoin (⊤ : SimpleGraph Unit)).Adj (.inl v₁) (.inl v₂) :=
          (completeJoin_adj_inl G _ v₁ v₂).mpr hv
        exact β.valid hadj (swapLastPred_inj hne1 hne2 h))
  invFun p := Coloring.mk
    (fun x ↦ match x with | .inl v => swapLastSucc p.1 (p.2 v) | .inr () => p.1)
    fun {x y} h ↦ by
      cases x with
      | inl v₁ =>
        cases y with
        | inl v₂ =>
          have hv : G.Adj v₁ v₂ := (completeJoin_adj_inl G _ v₁ v₂).mp h
          exact (swapLastSucc_injective p.1).ne (p.2.valid hv)
        | inr u => cases u; exact swapLastSucc_ne p.1 (p.2 v₁)
      | inr u =>
        cases u
        cases y with
        | inl v₂ => exact (swapLastSucc_ne p.1 (p.2 v₂)).symm
        | inr u₂ => cases u₂; exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl () h)
  left_inv β := by
    apply DFunLike.ext
    intro x
    cases x with
    | inl v => exact swapLastSucc_swapLastPred (β.valid (completeJoin_adj_inl_inr G _ v ()))
    | inr u => cases u; rfl
  right_inv p := by
    rcases p with ⟨c, α⟩
    refine Prod.ext rfl ?_
    apply DFunLike.ext
    intro v
    exact swapLastPred_swapLastSucc c (α v)

private lemma completeJoin_unit_recoloringGraph_eq_bot {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hχ : G.chromaticNumber = k) (hbot : G.recoloringGraph (Fin k) = ⊥) :
    (G.completeJoin (⊤ : SimpleGraph Unit)).recoloringGraph (Fin (k + 1)) = ⊥ := by
  ext β₁ β₂
  simp only [recoloringGraph_adj, bot_adj, iff_false, not_and, not_exists]
  intro hne w hw
  have hcol : G.Colorable k := chromaticNumber_le_iff_colorable.mp hχ.le
  have hsurj : ∀ α : G.Coloring (Fin k), Function.Surjective α :=
    (chromaticNumber_eq_iff_forall_surjective hcol).mp hχ
  cases w with
  | inr u =>
    cases u
    have hneq_c : β₁ (.inr ()) ≠ β₂ (.inr ()) := by
      intro hc
      apply hne
      apply DFunLike.ext
      intro x
      cases x with
      | inl v => exact hw (.inl v) (by simp)
      | inr u => cases u; exact hc
    let c₁ := β₁ (.inr ())
    let c₂ := β₂ (.inr ())
    let α : G.Coloring (Fin k) := (completeJoinUnitColoringEquiv G k β₁).2
    have hsurjα := hsurj α
    obtain ⟨v, hv⟩ := hsurjα (swapLastPred c₁ c₂ hneq_c.symm)
    have hne1 : β₁ (.inl v) ≠ c₁ := β₁.valid (completeJoin_adj_inl_inr G _ v ())
    have hv_val : β₁ (.inl v) = c₂ := swapLastPred_inj hne1 hneq_c.symm hv
    have hv_eq : β₁ (.inl v) = β₂ (.inl v) := hw (.inl v) (by simp)
    exact β₂.valid (completeJoin_adj_inl_inr G _ v ()) (hv_eq.symm.trans hv_val)
  | inl v₀ =>
    have hc : β₁ (.inr ()) = β₂ (.inr ()) := hw (.inr ()) (by simp)
    let α₁ : G.Coloring (Fin k) := (completeJoinUnitColoringEquiv G k β₁).2
    let α₂ : G.Coloring (Fin k) := (completeJoinUnitColoringEquiv G k β₂).2
    have hdiff_v0 : β₁ (.inl v₀) ≠ β₂ (.inl v₀) := by
      intro heq
      apply hne
      apply DFunLike.ext
      intro x
      by_cases hx : x = .inl v₀
      · subst hx; exact heq
      · exact hw x hx
    have hα_ne : α₁ v₀ ≠ α₂ v₀ := by
      intro heq
      apply hdiff_v0
      have h1 : swapLastSucc (β₁ (.inr ())) (α₁ v₀) = β₁ (.inl v₀) :=
        swapLastSucc_swapLastPred (β₁.valid (completeJoin_adj_inl_inr G _ v₀ ()))
      have h2 : swapLastSucc (β₂ (.inr ())) (α₂ v₀) = β₂ (.inl v₀) :=
        swapLastSucc_swapLastPred (β₂.valid (completeJoin_adj_inl_inr G _ v₀ ()))
      rw [← h1, ← h2, hc, heq]
    have hadj : (G.recoloringGraph (Fin k)).Adj α₁ α₂ := by
      refine recoloringGraph_adj_of_ne v₀ hα_ne fun v hv ↦ ?_
      have hv_eq : β₁ (.inl v) = β₂ (.inl v) := hw (.inl v) (fun h ↦ hv (by injection h))
      apply Fin.ext
      change (Equiv.swap (β₁ (.inr ())) (Fin.last k) (β₁ (.inl v))).1 =
        (Equiv.swap (β₂ (.inr ())) (Fin.last k) (β₂ (.inl v))).1
      rw [hc, hv_eq]
    rw [hbot] at hadj
    exact hadj

/-- For every `r ≥ 1` and `k ≥ 3`, there exists a connected finite graph `G` with `χ(G) = k`
whose `k`-coloring graph is the edgeless graph on `k! * r` vertices
(`cor:k-chromatic-isolated`). -/
theorem exists_connected_chromatic_recoloringGraph_edgeless (r k : ℕ) (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.chromaticNumber = k ∧
      G.recoloringGraph (Fin k) = ⊥ ∧ Nat.card (G.Coloring (Fin k)) = Nat.factorial k * r := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨V, inst, G, hconn, hχ, hbot, hcard⟩ :=
      exists_connected_chromaticThree_recoloringGraph_edgeless r hr
    exact ⟨V, inst, G, hconn, hχ, hbot, by rw [hcard, show Nat.factorial 3 = 6 by decide]⟩
  | succ k _ ih =>
    obtain ⟨V, inst, G, _, hχ, hbot, hcard⟩ := ih
    let V' := V ⊕ Unit
    let G' := G.completeJoin (⊤ : SimpleGraph Unit)
    refine ⟨V', inferInstance, G', completeJoin_unit_connected G, ?_,
      completeJoin_unit_recoloringGraph_eq_bot hχ hbot, ?_⟩
    · rw [chromaticNumber_completeJoin, hχ, chromaticNumber_top, Fintype.card_unit]
      norm_cast
    · rw [Nat.card_congr (completeJoinUnitColoringEquiv G k), Nat.card_prod, Nat.card_fin, hcard,
        Nat.factorial_succ, mul_assoc]

end IsolatedChromatic

/-! ### Part 3: Chromatic-Level Non-Uniqueness (`thm:townhouse`) and Connectivity -/

section NonUniquenessTheorems

private def completeSubEdge (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v := u ≠ v ∧ ¬((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma completeSubEdge_chromaticNumber {k : ℕ} (hk : 3 ≤ k) :
    (completeSubEdge k).chromaticNumber = k := by
  have hcol : (completeSubEdge k).Colorable k := by
    let col : (completeSubEdge k).Coloring (Fin k) :=
      Coloring.mk (fun u : Fin (k + 1) ↦ (⟨u.1 - 1, by omega⟩ : Fin k))
        fun {u v} hadj h ↦ by
          obtain ⟨hne, h01⟩ := hadj
          have hval : u.1 - 1 = v.1 - 1 := congrArg Fin.val h
          have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
          omega
    simpa using col.colorable
  have hge : (k : ℕ∞) ≤ (completeSubEdge k).chromaticNumber := by
    let f : Fin k → Fin (k + 1) := fun i ↦ ⟨i.1 + 1, by omega⟩
    refine le_chromaticNumber_of_pairwise_adj (by simp) f fun a b hab ↦ ⟨?_, ?_⟩
    · intro h; exact hab (Fin.ext (by simp [f] at h; omega))
    · simp [f]
  exact le_antisymm hcol.chromaticNumber_le hge

private lemma completeSubEdge_coloring_zero_eq_one {k : ℕ} (hk : 3 ≤ k)
    (α : (completeSubEdge k).Coloring (Fin k)) :
    α ⟨0, by omega⟩ = α ⟨1, by omega⟩ := by
  let f : Fin k → Fin k := fun i ↦ α ⟨i.1 + 1, by omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hadj : (completeSubEdge k).Adj ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ :=
      ⟨fun h ↦ hne (Fin.ext (by simp at h; omega)), by simp⟩
    exact α.valid hadj hab
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2
  obtain ⟨i, hi⟩ := hsurj (α ⟨0, by omega⟩)
  by_cases hi0 : i.1 = 0
  · have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [← hi, ← hi_eq]
  · have hadj : (completeSubEdge k).Adj ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
      refine ⟨fun h ↦ by simp [Fin.ext_iff] at h, ?_⟩
      intro h
      rcases h with ⟨_, h1⟩ | ⟨h0, _⟩ <;> dsimp only at * <;> omega
    exact False.elim (α.valid hadj hi.symm)

private noncomputable def completeSubEdgeColoringEquiv {k : ℕ} (hk : 3 ≤ k) :
    (completeSubEdge k).Coloring (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun α :=
    let f : Fin k → Fin k := fun i ↦ α ⟨i.1 + 1, by omega⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun a b hab ↦ by
      by_contra hne
      have hadj : (completeSubEdge k).Adj ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ :=
        ⟨fun h ↦ hne (Fin.ext (by simp at h; omega)), by simp⟩
      exact α.valid hadj hab, rfl⟩)
  invFun σ := Coloring.mk (fun u ↦ σ ⟨u.1 - 1, by omega⟩) fun {u v} hadj h ↦ by
    obtain ⟨hne, h01⟩ := hadj
    have hval : u.1 - 1 = v.1 - 1 := congrArg Fin.val (σ.injective h)
    have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
    omega
  left_inv α := by
    apply DFunLike.ext
    intro u
    by_cases hu0 : u.1 = 0
    · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      have h1 : (⟨u.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      change α ⟨u.1 - 1 + 1, by omega⟩ = α u
      rw [h1, hu_eq]
      exact (completeSubEdge_coloring_zero_eq_one hk α).symm
    · have hsub : (⟨u.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      change α ⟨u.1 - 1 + 1, by omega⟩ = α u
      rw [hsub]
  right_inv σ := by
    apply Equiv.ext
    intro i
    have hsub : (⟨(i.1 + 1) - 1, by omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp only; omega)
    change σ ⟨(i.1 + 1) - 1, by omega⟩ = σ i
    rw [hsub]

private lemma completeSubEdge_recoloringGraph_eq_bot {k : ℕ} (hk : 3 ≤ k) :
    (completeSubEdge k).recoloringGraph (Fin k) = ⊥ := by
  ext α β
  simp only [recoloringGraph_adj, bot_adj, iff_false, not_and, not_exists]
  intro hne v hv
  apply hne
  apply (completeSubEdgeColoringEquiv hk).injective
  by_cases hv0 : v.1 = 0
  · apply Equiv.ext
    intro i
    exact hv ⟨i.1 + 1, by omega⟩ (fun h ↦ by simp [Fin.ext_iff] at h; omega)
  · let i₀ : Fin k := ⟨v.1 - 1, by omega⟩
    refine perm_eq_of_forall_ne_eq i₀ fun i hi ↦ ?_
    have hine : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) ≠ v := by
      intro h
      apply hi
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp only [i₀]
      dsimp only at this
      omega
    exact hv ⟨i.1 + 1, by omega⟩ hine

private lemma exists_distinct_chromatic_iso_recoloringGraph_lt (χ₁ χ₂ : ℕ)
    (h₁ : 3 ≤ χ₁) (hlt : χ₁ < χ₂) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticNumber = χ₁ ∧ G₂.chromaticNumber = χ₂ ∧ IsEmpty (G₁ ≃g G₂) ∧
      Nonempty (G₁.recoloringGraph (Fin χ₁) ≃g G₂.recoloringGraph (Fin χ₂)) := by
  have hdvd : χ₁.factorial ∣ χ₂.factorial := Nat.factorial_dvd_factorial hlt.le
  let r := χ₂.factorial / χ₁.factorial
  have hr : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) (Nat.factorial_pos _)
  have hmul : χ₁.factorial * r = χ₂.factorial := Nat.mul_div_cancel' hdvd
  obtain ⟨V₁, inst₁, G₁, _, hχ₁, hbot₁, hcard₁⟩ :=
    exists_connected_chromatic_recoloringGraph_edgeless r χ₁ hr h₁
  rw [hmul] at hcard₁
  let G₂ : SimpleGraph (Fin χ₂) := ⊤
  have hχ₂ : G₂.chromaticNumber = χ₂ := by
    rw [chromaticNumber_top, Fintype.card_fin]
  have hbot₂ : G₂.recoloringGraph (Fin χ₂) = ⊥ := top_fin_recoloringGraph_eq_bot χ₂
  have hcard₂ : Nat.card (G₂.Coloring (Fin χ₂)) = χ₂.factorial := card_top_fin_coloring χ₂
  obtain ⟨e₁⟩ := recoloringGraph_iso_bot_of_eq_bot hbot₁ hcard₁
  obtain ⟨e₂⟩ := recoloringGraph_iso_bot_of_eq_bot hbot₂ hcard₂
  refine ⟨V₁, Fin χ₂, inst₁, inferInstance, G₁, G₂, hχ₁, hχ₂, ⟨fun e ↦ ?_⟩, ⟨e₁.trans e₂.symm⟩⟩
  have hcongr := chromaticNumber_congr e
  rw [hχ₁, hχ₂] at hcongr
  exact hlt.ne (Nat.cast_injective hcongr)

/-- For every `χ₁, χ₂ ≥ 3`, there exist nonisomorphic finite graphs `G₁` and `G₂` with
`χ(G₁) = χ₁`, `χ(G₂) = χ₂`, and `C_{χ₁}(G₁) ≃g C_{χ₂}(G₂)` (`thm:townhouse`). -/
theorem exists_distinct_chromatic_iso_recoloringGraph (χ₁ χ₂ : ℕ) (h₁ : 3 ≤ χ₁) (h₂ : 3 ≤ χ₂) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticNumber = χ₁ ∧ G₂.chromaticNumber = χ₂ ∧ IsEmpty (G₁ ≃g G₂) ∧
      Nonempty (G₁.recoloringGraph (Fin χ₁) ≃g G₂.recoloringGraph (Fin χ₂)) := by
  rcases lt_trichotomy χ₁ χ₂ with hlt | rfl | hgt
  · exact exists_distinct_chromatic_iso_recoloringGraph_lt χ₁ χ₂ h₁ hlt
  · let G₁ : SimpleGraph (Fin χ₁) := ⊤
    let G₂ : SimpleGraph (Fin (χ₁ + 1)) := completeSubEdge χ₁
    have hχ₁ : G₁.chromaticNumber = χ₁ := by rw [chromaticNumber_top, Fintype.card_fin]
    have hχ₂ : G₂.chromaticNumber = χ₁ := completeSubEdge_chromaticNumber h₁
    have hcard₁ : Nat.card (G₁.Coloring (Fin χ₁)) = χ₁.factorial := card_top_fin_coloring χ₁
    have hcard₂ : Nat.card (G₂.Coloring (Fin χ₁)) = χ₁.factorial := by
      rw [Nat.card_congr (completeSubEdgeColoringEquiv h₁), Nat.card_perm, Nat.card_fin]
    obtain ⟨e₁⟩ := recoloringGraph_iso_bot_of_eq_bot (top_fin_recoloringGraph_eq_bot χ₁) hcard₁
    obtain ⟨e₂⟩ := recoloringGraph_iso_bot_of_eq_bot (completeSubEdge_recoloringGraph_eq_bot h₁)
      hcard₂
    refine ⟨Fin χ₁, Fin (χ₁ + 1), inferInstance, inferInstance, G₁, G₂, hχ₁, hχ₂, ⟨fun e ↦ ?_⟩,
      ⟨e₁.trans e₂.symm⟩⟩
    have hc := Fintype.card_congr e.toEquiv
    simp at hc
  · obtain ⟨V₂, V₁, inst₂, inst₁, G₂, G₁, hχ₂, hχ₁, hne, ⟨e⟩⟩ :=
      exists_distinct_chromatic_iso_recoloringGraph_lt χ₂ χ₁ h₂ hgt
    exact ⟨V₁, V₂, inst₁, inst₂, G₁, G₂, hχ₁, hχ₂, ⟨fun f ↦ hne.false f.symm⟩, ⟨e.symm⟩⟩

/-- For every `χ₁, χ₂ ≥ 3`, there exist a disconnected finite graph `G₁` with `χ(G₁) = χ₁` and
a connected finite graph `G₂` with `χ(G₂) = χ₂` such that `C_{χ₁}(G₁) ≃g C_{χ₂}(G₂)`. -/
theorem exists_disconnected_connected_iso_recoloringGraph (χ₁ χ₂ : ℕ)
    (h₁ : 3 ≤ χ₁) (h₂ : 3 ≤ χ₂) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      ¬G₁.Connected ∧ G₂.Connected ∧ G₁.chromaticNumber = χ₁ ∧ G₂.chromaticNumber = χ₂ ∧
      Nonempty (G₁.recoloringGraph (Fin χ₁) ≃g G₂.recoloringGraph (Fin χ₂)) := by
  obtain ⟨W, instW, H, hHconn, hHχ, hHbot, hHcard⟩ :=
    exists_connected_chromatic_recoloringGraph_edgeless (χ₂.factorial) χ₁
      (Nat.factorial_pos _) h₁
  have : Nonempty W := hHconn.nonempty
  let G₁ := H ⊕g H
  have hG₁_nconn : ¬G₁.Connected := not_connected_sum
  have hG₁_χ : G₁.chromaticNumber = χ₁ := by rw [chromaticNumber_sum, hHχ, max_self]
  have hG₁_bot : G₁.recoloringGraph (Fin χ₁) = ⊥ := by
    ext α β
    simp only [bot_adj, iff_false]
    intro hadj
    have hnot : ∀ x y, ¬(H.recoloringGraph (Fin χ₁)).Adj x y := fun x y h ↦ by
      rw [hHbot] at h
      exact h
    have hadj' := (recoloringGraphSumIso H H (Fin χ₁)).map_rel_iff.mpr hadj
    rw [boxProd_adj] at hadj'
    rcases hadj' with ⟨h, _⟩ | ⟨h, _⟩
    · exact hnot _ _ h
    · exact hnot _ _ h
  have hG₁_card :
      Nat.card (G₁.Coloring (Fin χ₁)) = χ₂.factorial * (χ₂.factorial * χ₁.factorial ^ 2) := by
    rw [Nat.card_congr (recoloringGraphSumIso H H (Fin χ₁)).toEquiv, Nat.card_prod, hHcard]
    ring
  obtain ⟨V₂, inst₂, G₂, hG₂_conn, hG₂_χ, hG₂_bot, hG₂_card⟩ :=
    exists_connected_chromatic_recoloringGraph_edgeless (χ₂.factorial * χ₁.factorial ^ 2) χ₂
      (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) 2)) h₂
  obtain ⟨e₁⟩ := recoloringGraph_iso_bot_of_eq_bot hG₁_bot hG₁_card
  obtain ⟨e₂⟩ := recoloringGraph_iso_bot_of_eq_bot hG₂_bot hG₂_card
  exact ⟨W ⊕ W, V₂, inferInstance, inst₂, G₁, G₂, hG₁_nconn, hG₂_conn, hG₁_χ, hG₂_χ,
    ⟨e₁.trans e₂.symm⟩⟩

end NonUniquenessTheorems

end Papers.arxiv_2504_20978
