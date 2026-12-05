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
public import Papers.arxiv_2502_09052.Constructions

import Papers.arxiv_2502_09052.GeneralBounds
import Papers.arxiv_2502_09052.ContainmentHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Numbers for $D_{2,2}$ and $S_{2,2,1}$ (Theorem 6 (2)–(3))

Formalizes Theorem 6 (2)–(3) of Caro, Patkós, and Tuza
(`arXiv:2502.09052`) and the bipartite realization `thetaThreeMatchingBipartite` of
$\theta_{(n-1)*3}$, proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.2 &
Section 3:
- Theorem 6 (2): $\mathrm{ex}_{\mathrm{b}}(n, D_{2,2}) = 4n - 8$ ($n \ge 5$, unique extremal
  graph $2K_{2, n-2}$ for $n \ge 6$), $\mathrm{ex}_{\mathrm{b}}(3, D_{2,2}) = 6$, and
  $\mathrm{ex}_{\mathrm{b}}(4, D_{2,2}) = 9$.
- Theorem 6 (3): $\mathrm{ex}_{\mathrm{b}}(3, S_{2,2,1}) = 6$ and
  $\mathrm{ex}_{\mathrm{b}}(n, S_{2,2,1}) = 4n - 8$ ($n \ge 4$).

## Formalization Notes

None.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Bipartite Realization of $\theta_{(n-1)*3}$ -/

section ThetaThreeMatching

/-- Bipartite spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)` realizing
$\theta_{(n-1)*3}$: `.inl 0` joins `.inr j` (`1 ≤ j`), `.inr 0` joins `.inl i` (`1 ≤ i`), and
`.inl i` joins `.inr j` for `1 ≤ i = j`. -/
def thetaThreeMatchingBipartite (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j | .inr j, .inl i =>
        (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) ∨ (1 ≤ i.1 ∧ i.1 = j.1)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

/-- Left-to-right adjacency in `thetaThreeMatchingBipartite n`. -/
@[simp, grind =] lemma thetaThreeMatchingBipartite_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (thetaThreeMatchingBipartite n).Adj (.inl i) (.inr j) ↔
      (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) ∨ (1 ≤ i.1 ∧ i.1 = j.1) := Iff.rfl

/-- Right-to-left adjacency in `thetaThreeMatchingBipartite n`. -/
@[simp, grind =] lemma thetaThreeMatchingBipartite_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (thetaThreeMatchingBipartite n).Adj (.inr j) (.inl i) ↔
      (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) ∨ (1 ≤ i.1 ∧ i.1 = j.1) := Iff.rfl

/-- Left vertices are non-adjacent in `thetaThreeMatchingBipartite n`. -/
@[simp, grind =] lemma thetaThreeMatchingBipartite_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (thetaThreeMatchingBipartite n).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

/-- Right vertices are non-adjacent in `thetaThreeMatchingBipartite n`. -/
@[simp, grind =] lemma thetaThreeMatchingBipartite_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (thetaThreeMatchingBipartite n).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- Definitional unfolding of `thetaThreeMatchingBipartite`. -/
theorem thetaThreeMatchingBipartite_def (n : ℕ) :
    (thetaThreeMatchingBipartite n).Adj = fun u v ↦ match u, v with
      | .inl i, .inr j | .inr j, .inl i =>
          (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) ∨ (1 ≤ i.1 ∧ i.1 = j.1)
      | .inl _, .inl _ | .inr _, .inr _ => False := by
  funext u v; rcases u with _ | _ <;> rcases v with _ | _ <;> simp

/-- Decidability of adjacency in `thetaThreeMatchingBipartite n`. -/
instance instDecidableRelThetaThreeMatchingBipartite (n : ℕ) :
    DecidableRel (thetaThreeMatchingBipartite n).Adj
  | .inl i, .inr j => decidable_of_iff' _ (thetaThreeMatchingBipartite_adj_inl_inr n i j)
  | .inr j, .inl i => decidable_of_iff' _ (thetaThreeMatchingBipartite_adj_inr_inl n j i)
  | .inl i, .inl j => decidable_of_iff' _ (thetaThreeMatchingBipartite_adj_inl_inl n i j)
  | .inr i, .inr j => decidable_of_iff' _ (thetaThreeMatchingBipartite_adj_inr_inr n i j)

/-- `thetaThreeMatchingBipartite n` is a spanning subgraph of `K_{n,n}`. -/
theorem thetaThreeMatchingBipartite_le (n : ℕ) :
    thetaThreeMatchingBipartite n ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj; rcases u with _ | _ <;> rcases v with _ | _ <;> simp at hadj ⊢

/-- `thetaThreeMatchingBipartite n` is connected whenever `2 ≤ n`. -/
theorem thetaThreeMatchingBipartite_connected {n : ℕ} (hn : 2 ≤ n) :
    (thetaThreeMatchingBipartite n).Connected := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, hn0⟩⟩
  refine Connected.mk fun x y ↦ ?_
  suffices hreach : ∀ z : Fin n ⊕ Fin n,
      (thetaThreeMatchingBipartite n).Reachable (.inl ⟨0, hn0⟩) z from
    (hreach x).symm.trans (hreach y)
  have hr0 : (thetaThreeMatchingBipartite n).Reachable (.inl ⟨0, hn0⟩) (.inr ⟨0, hn0⟩) :=
    (Adj.reachable (by simp) :
      (thetaThreeMatchingBipartite n).Reachable (.inl ⟨0, hn0⟩) (.inr ⟨1, by omega⟩)).trans
      ((Adj.reachable (by simp) :
        (thetaThreeMatchingBipartite n).Reachable (.inr ⟨1, by omega⟩) (.inl ⟨1, by omega⟩)).trans
        (Adj.reachable (by simp)))
  intro z; rcases z with i | j
  · rcases eq_or_ne i.1 0 with hi | hi
    · have : i = ⟨0, hn0⟩ := Fin.ext hi; subst this; exact Reachable.refl _
    · exact hr0.trans (Adj.reachable (by simp [show 1 ≤ i.1 by omega]))
  · rcases eq_or_ne j.1 0 with hj | hj
    · have : j = ⟨0, hn0⟩ := Fin.ext hj; subst this; exact hr0
    · exact Adj.reachable (by simp [show 1 ≤ j.1 by omega])

private lemma degree_thetaThreeMatchingBipartite_inl_zero {n : ℕ} (hn : 0 < n) :
    (thetaThreeMatchingBipartite n).degree (.inl ⟨0, hn⟩) = n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (thetaThreeMatchingBipartite n).neighborFinset (.inl ⟨0, hn⟩) =
      (univ.erase (⟨0, hn⟩ : Fin n)).map Function.Embedding.inr := by
    ext x; rcases x with _ | j
    · simp
    · simp only [mem_neighborFinset, thetaThreeMatchingBipartite_adj_inl_inr, Finset.mem_map,
        Function.Embedding.inr_apply, Sum.inr.injEq, Finset.mem_erase, mem_univ, and_true]
      refine ⟨fun h ↦ ⟨j, fun heq ↦ ?_, rfl⟩, fun ⟨j', hj', h⟩ ↦ ?_⟩
      · subst heq; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      · subst h; exact Or.inl ⟨trivial, Nat.pos_of_ne_zero fun h0 ↦ hj' (Fin.ext h0)⟩
  rw [heq, Finset.card_map, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private lemma degree_thetaThreeMatchingBipartite_inl_ne {n : ℕ} {i : Fin n} (hi : i.1 ≠ 0) :
    (thetaThreeMatchingBipartite n).degree (.inl i) = 2 := by
  have hn : 0 < n := i.pos; rw [← card_neighborFinset_eq_degree]
  have heq : (thetaThreeMatchingBipartite n).neighborFinset (.inl i) =
      ({.inr ⟨0, hn⟩, .inr i} : Finset (Fin n ⊕ Fin n)) := by
    ext x; rcases x with _ | j <;> simp [Fin.ext_iff]; omega
  rw [heq, Finset.card_pair]
  intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; exact hi h.symm

private lemma degree_thetaThreeMatchingBipartite_inr_ne {n : ℕ} {j : Fin n} (hj : j.1 ≠ 0) :
    (thetaThreeMatchingBipartite n).degree (.inr j) = 2 := by
  have hn : 0 < n := j.pos; rw [← card_neighborFinset_eq_degree]
  have heq : (thetaThreeMatchingBipartite n).neighborFinset (.inr j) =
      ({.inl ⟨0, hn⟩, .inl j} : Finset (Fin n ⊕ Fin n)) := by
    ext x; rcases x with i | _ <;> simp [Fin.ext_iff]; omega
  rw [heq, Finset.card_pair]
  intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; exact hj h.symm

/-- `thetaThreeMatchingBipartite n` has `3 * n - 3` edges. -/
theorem thetaThreeMatchingBipartite_card_edgeFinset (n : ℕ) :
    #(thetaThreeMatchingBipartite n).edgeFinset = 3 * n - 3 := by
  rw [← sum_degree_inl_eq_card_edgeFinset (thetaThreeMatchingBipartite_le n)]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, hn⟩ : Fin n)),
      degree_thetaThreeMatchingBipartite_inl_zero hn]
    have hrest : ∑ i ∈ univ.erase (⟨0, hn⟩ : Fin n),
        (thetaThreeMatchingBipartite n).degree (.inl i) =
        ∑ _ ∈ univ.erase (⟨0, hn⟩ : Fin n), 2 :=
      Finset.sum_congr rfl fun i hi ↦ degree_thetaThreeMatchingBipartite_inl_ne fun h0 ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- `thetaThreeMatchingBipartite n` is `doubleStar 2 2`-free for all `n`. -/
theorem thetaThreeMatchingBipartite_free_doubleStar (n : ℕ) :
    (doubleStar 2 2).Free (thetaThreeMatchingBipartite n) := by
  rintro ⟨f⟩
  have hn : 0 < n := by rcases f (.inl none) with i | j <;> exact Fin.pos ‹_›
  have hadj : (thetaThreeMatchingBipartite n).Adj (f (.inl none)) (f (.inr none)) :=
    f.toHom.map_adj (by simp)
  have hdeg_le : ∀ x, 3 ≤ (thetaThreeMatchingBipartite n).degree x →
      x = .inl ⟨0, hn⟩ ∨ x = .inr ⟨0, hn⟩ := fun x hx ↦ by
    rcases x with i | j
    · by_cases hi : i.1 = 0
      · exact Or.inl (congrArg Sum.inl (Fin.ext hi))
      · have := degree_thetaThreeMatchingBipartite_inl_ne hi; omega
    · by_cases hj : j.1 = 0
      · exact Or.inr (congrArg Sum.inr (Fin.ext hj))
      · have := degree_thetaThreeMatchingBipartite_inr_ne hj; omega
  have hdeg_map : ∀ c, (doubleStar 2 2).degree c ≤ (thetaThreeMatchingBipartite n).degree (f c) :=
    fun c ↦ by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn f (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
      rw [mem_coe, mem_neighborFinset] at hy ⊢; exact f.toHom.map_adj hy
  have hl := hdeg_le _ ((degree_doubleStar_inl_none 2 2).symm ▸ hdeg_map (.inl none))
  have hr := hdeg_le _ ((degree_doubleStar_inr_none 2 2).symm ▸ hdeg_map (.inr none))
  rcases hl with hl | hl <;> rcases hr with hr | hr <;> rw [hl, hr] at hadj <;> simp at hadj

open PaperLib.SimpleGraph in
/-- For `1 ≤ n`, `thetaThreeMatchingBipartite n` is isomorphic to `thetaThreeMatching (n - 1)`. -/
theorem thetaThreeMatchingBipartite_iso_thetaThreeMatching {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (thetaThreeMatchingBipartite n ≃g thetaThreeMatching (n - 1)) := by
  let V₁ := Fin n ⊕ Fin n
  let V₂ := Fin 2 ⊕ Σ _ : Fin (n - 1), Fin (3 - 1)
  let toFun : V₁ → V₂
    | .inl i => if hi : i.1 = 0 then .inl 0 else .inr ⟨⟨i.1 - 1, by omega⟩, 1⟩
    | .inr j => if hj : j.1 = 0 then .inl 1 else .inr ⟨⟨j.1 - 1, by omega⟩, 0⟩
  let invFun : V₂ → V₁
    | .inl b => if b.1 = 0 then .inl ⟨0, hn⟩ else .inr ⟨0, hn⟩
    | .inr ⟨e, k⟩ => if k.1 = 0 then .inr ⟨e.1 + 1, by omega⟩ else .inl ⟨e.1 + 1, by omega⟩
  have left_inv : Function.LeftInverse invFun toFun := fun x ↦ by
    rcases x with i | j <;> dsimp only [toFun]
    · by_cases hi : i.1 = 0
      · have : i = ⟨0, hn⟩ := Fin.ext hi; subst this; simp [invFun]
      · simp only [invFun, hi, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj : j.1 = 0
      · have : j = ⟨0, hn⟩ := Fin.ext hj; subst this; simp [invFun]
      · simp only [invFun, hj, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  have right_inv : Function.RightInverse invFun toFun := fun y ↦ by
    rcases y with b | ⟨e, k⟩
    · fin_cases b <;> simp [invFun, toFun]
    · fin_cases k <;> simp [invFun, toFun]
  refine ⟨{ toEquiv := ⟨toFun, invFun, left_inv, right_inv⟩, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> dsimp only [Equiv.coe_fn_mk, toFun]
  · by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
      simp [h1, h2, thetaGraph_adj_inl_inr, thetaGraph_adj_inr_inl, thetaGraph_adj_inr_inr]
  · by_cases h1 : i₁.1 = 0 <;> by_cases h2 : j₂.1 = 0 <;>
      simp [h1, h2, thetaGraph_adj_inl_inr, thetaGraph_adj_inr_inl, thetaGraph_adj_inr_inr,
        Fin.ext_iff] <;> omega
  · by_cases h1 : j₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
      simp [h1, h2, thetaGraph_adj_inl_inr, thetaGraph_adj_inr_inl, thetaGraph_adj_inr_inr,
        Fin.ext_iff] <;> omega
  · by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0 <;>
      simp [h1, h2, thetaGraph_adj_inl_inr, thetaGraph_adj_inr_inl, thetaGraph_adj_inr_inr]

/-- `thetaThreeMatching m` is `doubleStar 2 2`-free for all `m`. -/
theorem thetaThreeMatching_free_doubleStar_two_two (m : ℕ) :
    (doubleStar 2 2).Free (thetaThreeMatching m) := by
  obtain ⟨e⟩ := thetaThreeMatchingBipartite_iso_thetaThreeMatching (n := m + 1) (by omega)
  exact (free_congr (.refl (G := doubleStar 2 2))
    (e : thetaThreeMatchingBipartite (m + 1) ≃g thetaThreeMatching m)).mp
    (thetaThreeMatchingBipartite_free_doubleStar (m + 1))

end ThetaThreeMatching

/-! ### 2. Shared Bipartite Degree-Partition and Containment Helpers -/

section SmallTreeExtHelpers

private lemma exists_iso_bipartite_of_equiv {W : Type*} {F : SimpleGraph W} {p q : ℕ}
    (ψ : W ≃ Fin p ⊕ Fin q) (h_bip : ∀ u v, F.Adj u v → (ψ u).isLeft ≠ (ψ v).isLeft) :
    ∃ F' : SimpleGraph (Fin p ⊕ Fin q), Nonempty (F ≃g F') ∧
      (F.Connected → F'.Connected) ∧ F' ≤ completeBipartiteGraph (Fin p) (Fin q) := by
  refine ⟨F.map ψ.toEmbedding, ⟨Iso.map ψ F⟩,
    fun hc ↦ (Iso.map ψ F).connected_iff.mp hc, fun u v hadj ↦ ?_⟩
  obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj; have hne := h_bip a b hab
  rcases h1 : ψ a with _ | _ <;> rcases h2 : ψ b with _ | _ <;> simp_all

private lemma doubleStar_two_two_iso_bipartite :
    ∃ F' : SimpleGraph (Fin 3 ⊕ Fin 3), Nonempty (doubleStar 2 2 ≃g F') ∧
      F'.Connected ∧ F' ≤ completeBipartiteGraph (Fin 3) (Fin 3) := by
  let ψ : Option (Fin 2) ⊕ Option (Fin 2) ≃ Fin 3 ⊕ Fin 3 :=
    { toFun
        | .inl none => .inl 0 | .inr (some 0) => .inl 1 | .inr (some 1) => .inl 2
        | .inr none => .inr 0 | .inl (some 0) => .inr 1 | .inl (some 1) => .inr 2
      invFun
        | .inl 0 => .inl none | .inl 1 => .inr (some 0) | .inl 2 => .inr (some 1)
        | .inr 0 => .inr none | .inr 1 => .inl (some 0) | .inr 2 => .inl (some 1)
      left_inv := fun x ↦ by
        rcases x with (_ | i) | (_ | j)
        · exact rfl
        · fin_cases i <;> rfl
        · exact rfl
        · fin_cases j <;> rfl
      right_inv := fun y ↦ by
        rcases y with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl }
  obtain ⟨F', hF', hconn, hle⟩ := exists_iso_bipartite_of_equiv (F := doubleStar 2 2) ψ
    fun u v hadj ↦ by
      rcases u with (_ | i₁) | (_ | j₁) <;> rcases v with (_ | i₂) | (_ | j₂)
      all_goals try fin_cases i₁
      all_goals try fin_cases j₁
      all_goals try fin_cases i₂
      all_goals try fin_cases j₂
      all_goals dsimp; first | decide | exact absurd hadj (by decide)
  exact ⟨F', hF', hconn (isTree_doubleStar 2 2).connected, hle⟩

private def spiderTwoTwoOneEquiv :
    Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | none => .inl 0
    | some ⟨i, k⟩ =>
      if i.1 = 0 then (if k.1 = 0 then .inr 0 else .inl 1)
      else if i.1 = 1 then (if k.1 = 0 then .inr 1 else .inl 2)
      else .inr 2
  invFun
    | .inl 0 => none | .inl 1 => some ⟨0, ⟨1, by decide⟩⟩ | .inl 2 => some ⟨1, ⟨1, by decide⟩⟩
    | .inr 0 => some ⟨0, ⟨0, by decide⟩⟩ | .inr 1 => some ⟨1, ⟨0, by decide⟩⟩
    | .inr 2 => some ⟨2, ⟨0, by decide⟩⟩
  left_inv x := by
    rcases x with _ | ⟨i, k⟩
    · rfl
    · fin_cases i <;> fin_cases k <;> rfl
  right_inv y := by
    rcases y with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private lemma spiderTwoTwoOne_adj_imp {u v : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))}
    (h : spiderTwoTwoOne.Adj u v) :
    (u = none ∧ v = some ⟨0, ⟨0, by decide⟩⟩) ∨ (v = none ∧ u = some ⟨0, ⟨0, by decide⟩⟩) ∨
    (u = some ⟨0, ⟨0, by decide⟩⟩ ∧ v = some ⟨0, ⟨1, by decide⟩⟩) ∨
    (v = some ⟨0, ⟨0, by decide⟩⟩ ∧ u = some ⟨0, ⟨1, by decide⟩⟩) ∨
    (u = none ∧ v = some ⟨1, ⟨0, by decide⟩⟩) ∨ (v = none ∧ u = some ⟨1, ⟨0, by decide⟩⟩) ∨
    (u = some ⟨1, ⟨0, by decide⟩⟩ ∧ v = some ⟨1, ⟨1, by decide⟩⟩) ∨
    (v = some ⟨1, ⟨0, by decide⟩⟩ ∧ u = some ⟨1, ⟨1, by decide⟩⟩) ∨
    (u = none ∧ v = some ⟨2, ⟨0, by decide⟩⟩) ∨ (v = none ∧ u = some ⟨2, ⟨0, by decide⟩⟩) := by
  rcases u with _ | ⟨⟨i₁, hi₁⟩, ⟨k₁, hk₁⟩⟩ <;> rcases v with _ | ⟨⟨i₂, hi₂⟩, ⟨k₂, hk₂⟩⟩
  · exact absurd h (SimpleGraph.irrefl _)
  · rw [spiderGraph_adj_none_some] at h; dsimp only at h hi₂ hk₂; subst h
    interval_cases i₂ <;> simp
  · rw [spiderGraph_adj_some_none] at h; dsimp only at h hi₁ hk₁; subst h
    interval_cases i₁ <;> simp
  · rw [spiderGraph_adj_some_some] at h
    obtain ⟨hi_eq, hk_eq⟩ := h
    have hi : i₁ = i₂ := congrArg Fin.val hi_eq
    subst hi; dsimp only at hk₁ hk₂ hk_eq
    interval_cases i₁ <;> simp at hk₁ hk₂
    · interval_cases k₁ <;> interval_cases k₂ <;> simp at hk_eq ⊢
    · interval_cases k₁ <;> interval_cases k₂ <;> simp at hk_eq ⊢
    · omega

private lemma spiderTwoTwoOne_iso_bipartite :
    ∃ F' : SimpleGraph (Fin 3 ⊕ Fin 3), Nonempty (spiderTwoTwoOne ≃g F') ∧
      F'.Connected ∧ F' ≤ completeBipartiteGraph (Fin 3) (Fin 3) := by
  obtain ⟨F', hF', hconn, hle⟩ := exists_iso_bipartite_of_equiv (F := spiderTwoTwoOne)
    spiderTwoTwoOneEquiv fun u v hadj ↦ by
      rcases spiderTwoTwoOne_adj_imp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> decide
  exact ⟨F', hF', hconn (isTree_spiderGraph _).connected, hle⟩

private lemma spiderTwoTwoOne_isContained {V : Type*} {G : SimpleGraph V}
    {c a₁ a₂ b₁ b₂ d₁ : V} (hnodup : [c, a₁, a₂, b₁, b₂, d₁].Nodup)
    (hca1 : G.Adj c a₁) (ha12 : G.Adj a₁ a₂) (hcb1 : G.Adj c b₁)
    (hb12 : G.Adj b₁ b₂) (hcd1 : G.Adj c d₁) : spiderTwoTwoOne ⊑ G := by
  let arr : Fin 3 ⊕ Fin 3 → V
    | .inl 0 => c | .inr 0 => a₁ | .inl 1 => a₂
    | .inr 1 => b₁ | .inl 2 => b₂ | .inr 2 => d₁
  have harr_inj : Function.Injective arr := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup
    intro x y h; rcases x with i | j <;> rcases y with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp_all [arr]
    · fin_cases i <;> fin_cases j' <;> simp_all [arr]
    · fin_cases j <;> fin_cases i' <;> simp_all [arr]
    · fin_cases j <;> fin_cases j' <;> simp_all [arr]
  refine ⟨⟨⟨arr ∘ spiderTwoTwoOneEquiv, fun {u v} hadj ↦ ?_⟩,
    harr_inj.comp spiderTwoTwoOneEquiv.injective⟩⟩
  rcases spiderTwoTwoOne_adj_imp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hca1, hca1.symm, ha12, ha12.symm, hcb1, hcb1.symm, hb12, hb12.symm, hcd1, hcd1.symm]

private abbrev APlus {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n) := univ.filter fun i ↦ 3 ≤ G.degree (.inl i)

private abbrev BPlus {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n) := univ.filter fun j ↦ 3 ≤ G.degree (.inr j)

private lemma sum_split_filter {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = ∑ i ∈ S, f i + ∑ i ∈ univ \ S, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hx hxs ↦ (Finset.mem_sdiff.mp hxs).2 hx),
    Finset.union_sdiff_of_subset (Finset.subset_univ S)]

private lemma card_sdiff_univ {n : ℕ} (S : Finset (Fin n)) : #(univ \ S) = n - #S := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [card_univ, Fintype.card_fin] at h; omega

private lemma deg_inl_le_two {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    {i : Fin n} (hi : i ∈ univ \ APlus G) : G.degree (.inl i) ≤ 2 := by
  simp only [Finset.mem_sdiff, mem_univ, mem_filter, true_and] at hi; omega

private lemma deg_inr_le_two {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    {j : Fin n} (hj : j ∈ univ \ BPlus G) : G.degree (.inr j) ≤ 2 := by
  simp only [Finset.mem_sdiff, mem_univ, mem_filter, true_and] at hj; omega

private lemma sum_deg_sdiff_APlus_le {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] : ∑ i ∈ univ \ APlus G, G.degree (.inl i) ≤ 2 * #(univ \ APlus G) :=
  (Finset.sum_le_sum fun _ hi ↦ deg_inl_le_two hi).trans_eq (by simp [Nat.mul_comm])

private lemma sum_deg_sdiff_BPlus_le {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] : ∑ j ∈ univ \ BPlus G, G.degree (.inr j) ≤ 2 * #(univ \ BPlus G) :=
  (Finset.sum_le_sum fun _ hj ↦ deg_inr_le_two hj).trans_eq (by simp [Nat.mul_comm])

private lemma eq_of_sum_eq_card_mul {α : Type*} {S : Finset α} {f : α → ℕ} {c : ℕ}
    (hle : ∀ x ∈ S, f x ≤ c) (heq : ∑ x ∈ S, f x = c * #S) {x : α} (hx : x ∈ S) : f x = c := by
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun y hy ↦ hle y hy) ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hlt; omega

private lemma no_adj_of_three_le_degree {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (doubleStar 2 2).Free G) {u v : Fin n ⊕ Fin n}
    (hu : 3 ≤ G.degree u) (hv : 3 ≤ G.degree v) : ¬ G.Adj u v := by
  intro huv
  have h1 : 2 + #({v} : Finset (Fin n ⊕ Fin n)) ≤ #(G.neighborFinset u) := by
    simp only [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  have h2 : 2 + #({u} : Finset (Fin n ⊕ Fin n)) ≤ #(G.neighborFinset v) := by
    simp only [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  obtain ⟨xs, hxs_inj, hxs⟩ := exists_inj_mem_sdiff h1
  obtain ⟨ys, hys_inj, hys⟩ := exists_inj_mem_sdiff h2
  simp only [mem_neighborFinset, Finset.mem_singleton] at hxs hys
  exact h_free (doubleStar_isContained h_le huv hxs_inj (fun i ↦ (hxs i).1) (fun i ↦ (hxs i).2)
    hys_inj (fun j ↦ (hys j).1) (fun j ↦ (hys j).2))

private lemma neighborFinset_inl_subset_sdiff_BPlus {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (doubleStar 2 2).Free G) {i : Fin n} (hi : i ∈ APlus G) :
    G.neighborFinset (.inl i) ⊆ (univ \ BPlus G).map Function.Embedding.inr := by
  intro x hx; rw [mem_neighborFinset] at hx
  have hcb := h_le hx; rcases x with _ | j <;> simp at hcb
  exact Finset.mem_map.mpr ⟨j, Finset.mem_sdiff.mpr ⟨mem_univ _, fun hj ↦
    no_adj_of_three_le_degree h_le h_free (mem_filter.mp hi).2 (mem_filter.mp hj).2 hx⟩, rfl⟩

private lemma neighborFinset_inr_subset_sdiff_APlus {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (doubleStar 2 2).Free G) {j : Fin n} (hj : j ∈ BPlus G) :
    G.neighborFinset (.inr j) ⊆ (univ \ APlus G).map Function.Embedding.inl := by
  intro x hx; rw [mem_neighborFinset] at hx
  have hcb := h_le hx; rcases x with i | _ <;> simp at hcb
  exact Finset.mem_map.mpr ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ _, fun hi ↦
    no_adj_of_three_le_degree h_le h_free (mem_filter.mp hi).2 (mem_filter.mp hj).2 hx.symm⟩, rfl⟩

private lemma sum_deg_APlus_le {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (h_free : (doubleStar 2 2).Free G) :
    ∑ i ∈ APlus G, G.degree (.inl i) ≤ ∑ j ∈ univ \ BPlus G, G.degree (.inr j) ∧
    ((∑ i ∈ APlus G, G.degree (.inl i) = ∑ j ∈ univ \ BPlus G, G.degree (.inr j)) →
      ∀ j ∈ univ \ BPlus G, ∀ x ∈ G.neighborFinset (.inr j), ∃ i ∈ APlus G, x = .inl i) := by
  have hdeg_eq : ∀ i ∈ APlus G, G.degree (.inl i) =
      ∑ j ∈ univ \ BPlus G, if G.Adj (.inl i) (.inr j) then 1 else 0 := fun i hi ↦ by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (.inl i) =
        ((univ \ BPlus G).filter fun j ↦ G.Adj (.inl i) (.inr j)).map Function.Embedding.inr := by
      ext x; rcases x with _ | j
      · simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.inr_apply,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h; have hcb := h_le h; simp at hcb
      · simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.inr_apply,
          Sum.inr.injEq, Finset.mem_filter, Finset.mem_sdiff, mem_univ, true_and, exists_eq_right]
        exact ⟨fun h ↦ ⟨fun hj ↦ no_adj_of_three_le_degree h_le h_free
          (mem_filter.mp hi).2 hj h, h⟩, fun h ↦ h.2⟩
    rw [heq, Finset.card_map, Finset.card_filter]
  have hsum_comm : ∑ i ∈ APlus G, G.degree (.inl i) =
      ∑ j ∈ univ \ BPlus G, #((APlus G).filter fun i ↦ G.Adj (.inl i) (.inr j)) := by
    rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]
  have hterm_le : ∀ j ∈ univ \ BPlus G,
      #((APlus G).filter fun i ↦ G.Adj (.inl i) (.inr j)) ≤ G.degree (.inr j) := fun j _ ↦ by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map (f := Function.Embedding.inl)]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_neighborFinset _ _ _).mpr (mem_filter.mp hi).2.symm
  refine ⟨hsum_comm ▸ Finset.sum_le_sum hterm_le, fun heq j hj x hx ↦ ?_⟩
  have heq_j : #((APlus G).filter fun i ↦ G.Adj (.inl i) (.inr j)) = G.degree (.inr j) := by
    by_contra hne
    have hlt := Finset.sum_lt_sum hterm_le ⟨j, hj, lt_of_le_of_ne (hterm_le j hj) hne⟩; omega
  have heq_nb : ((APlus G).filter fun i ↦ G.Adj (.inl i) (.inr j)).map Function.Embedding.inl =
      G.neighborFinset (.inr j) :=
    Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      exact (mem_neighborFinset _ _ _).mpr (mem_filter.mp hi).2.symm)
      (by rw [Finset.card_map, card_neighborFinset_eq_degree, heq_j])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (heq_nb.symm ▸ hx)
  exact ⟨i, (mem_filter.mp hi).1, rfl⟩

private lemma doubleStar_free_left_bounds {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (doubleStar 2 2).Free G) :
    (#(APlus G) = 0 → #G.edgeFinset ≤ 2 * n) ∧
    (#(APlus G) = 1 → 1 ≤ #(BPlus G) → #G.edgeFinset ≤ 3 * n - 3) ∧
    #G.edgeFinset ≤ 2 * (n - #(APlus G)) + 2 * (n - #(BPlus G)) := by
  have hsplit : #G.edgeFinset =
      ∑ i ∈ APlus G, G.degree (.inl i) + ∑ i ∈ univ \ APlus G, G.degree (.inl i) := by
    rw [← sum_degree_inl_eq_card_edgeFinset h_le]; exact sum_split_filter (APlus G) _
  have hsumA := (sum_deg_sdiff_APlus_le G).trans_eq (by rw [card_sdiff_univ])
  have hsumB := (sum_deg_sdiff_BPlus_le G).trans_eq (by rw [card_sdiff_univ])
  have hmain := (sum_deg_APlus_le h_le h_free).1
  refine ⟨fun h0 ↦ ?_, fun h1 hB ↦ ?_, by omega⟩
  · have hsum0 : ∑ i ∈ APlus G, G.degree (.inl i) = 0 := by
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    omega
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hdeg_i0 : G.degree (.inl i₀) ≤ n - #(BPlus G) := by
      rw [← card_neighborFinset_eq_degree, ← card_sdiff_univ (BPlus G)]
      exact (Finset.card_le_card (neighborFinset_inl_subset_sdiff_BPlus h_le h_free
        (hi₀ ▸ Finset.mem_singleton_self i₀))).trans_eq (Finset.card_map _)
    have hsum_i0 : ∑ i ∈ APlus G, G.degree (.inl i) = G.degree (.inl i₀) := by
      rw [hi₀, Finset.sum_singleton]
    omega

private lemma doubleStar_free_bounds {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (doubleStar 2 2).Free G) :
    (#(APlus G) = 0 → #G.edgeFinset ≤ 2 * n) ∧ (#(BPlus G) = 0 → #G.edgeFinset ≤ 2 * n) ∧
    (#(APlus G) = 1 → 1 ≤ #(BPlus G) → #G.edgeFinset ≤ 3 * n - 3) ∧
    (#(BPlus G) = 1 → 1 ≤ #(APlus G) → #G.edgeFinset ≤ 3 * n - 3) ∧
    #G.edgeFinset ≤ 2 * (n - #(APlus G)) + 2 * (n - #(BPlus G)) := by
  obtain ⟨hA0, hA1, hboth⟩ := doubleStar_free_left_bounds h_le h_free
  let _ : DecidableRel (swapSides G).Adj := Classical.decRel _
  obtain ⟨hsw0, hsw1, _⟩ := doubleStar_free_left_bounds (swapSides_le h_le)
    ((swapSides_free_iff G (doubleStar 2 2)).mpr h_free)
  have hAB : APlus (swapSides G) = BPlus G := by ext j; simp [degree_swapSides_inl]
  have hBA : BPlus (swapSides G) = APlus G := by ext i; simp [degree_swapSides_inr]
  refine ⟨hA0, fun h0 ↦ ?_, hA1, fun h1 hA ↦ ?_, hboth⟩
  · rw [← card_edgeFinset_swapSides G]; exact hsw0 (hAB.symm ▸ h0)
  · rw [← card_edgeFinset_swapSides G]; exact hsw1 (hAB.symm ▸ h1) (hBA.symm ▸ hA)

private lemma exists_equiv_fin_lt_iff_mem {n s : ℕ} (S : Finset (Fin n)) (hS : #S = s) :
    ∃ ψ : Fin n ≃ Fin n, ∀ i : Fin n, (ψ i).1 < s ↔ i ∈ S := by
  classical
  have hsn : s ≤ n := hS ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let e1 : {i : Fin n // i ∈ S} ≃ Fin s := S.equivFinOfCardEq hS
  let e2 : {i : Fin n // ¬ i ∈ S} ≃ Fin (n - s) := (Equiv.subtypeEquivRight fun i ↦ by simp).trans
    ((univ \ S).equivFinOfCardEq (by rw [card_sdiff_univ, hS]))
  let ψ : Fin n ≃ Fin n := ((Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr e1 e2)).trans
    (finSumFinEquiv.trans (finCongr (by omega : s + (n - s) = n)))
  refine ⟨ψ, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have h1 : (Equiv.sumCompl (· ∈ S)).symm i = .inl ⟨i, hi⟩ :=
      (Equiv.sumCompl (· ∈ S)).symm_apply_eq.mpr rfl
    simp [ψ, h1, finSumFinEquiv, hi]
  · have h1 : (Equiv.sumCompl (· ∈ S)).symm i = .inr ⟨i, hi⟩ :=
      (Equiv.sumCompl (· ∈ S)).symm_apply_eq.mpr rfl
    simp [ψ, h1, finSumFinEquiv, hi]

end SmallTreeExtHelpers

/-! ### 3. Theorem 6 (2): Bipartite Turán Number and Extremal Graphs for $D_{2,2}$ -/

section Theorem6Part2

private lemma doubleStar_two_two_upper_bound {n : ℕ} :
    bipartiteExtremalNumberSymm n (doubleStar 2 2) ≤
      max (2 * n) (max (3 * n - 3) (4 * n - 8)) := by
  conv_lhs => rw [bipartiteExtremalNumberSymm_def, ← Fintype.card_fin n]
  rw [bipartiteExtremalNumber_le_iff]; intro G _ h_le h_free
  obtain ⟨hA0, hB0, hA1, hB1, hboth⟩ := doubleStar_free_bounds h_le h_free
  by_cases h0 : #(APlus G) = 0; · exact (hA0 h0).trans (le_max_left _ _)
  by_cases h0' : #(BPlus G) = 0; · exact (hB0 h0').trans (le_max_left _ _)
  by_cases h1 : #(APlus G) = 1
  · exact (hA1 h1 (Nat.pos_of_ne_zero h0')).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases h1' : #(BPlus G) = 1
  · exact (hB1 h1' (Nat.pos_of_ne_zero h0)).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (by omega : #G.edgeFinset ≤ 4 * n - 8).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- **Theorem 6 (2), upper bound**:
For `5 ≤ n`, `ex_b(n, D_{2,2}) ≤ 4n - 8`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_two_two_le_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    bipartiteExtremalNumberSymm n (doubleStar 2 2) ≤ 4 * n - 8 :=
  doubleStar_two_two_upper_bound.trans (by omega)

/-- **Theorem 6 (2), main equality**:
For `5 ≤ n`, `ex_b(n, D_{2,2}) = 4n - 8`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_two_two_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    bipartiteExtremalNumberSymm n (doubleStar 2 2) = 4 * n - 8 := by
  refine le_antisymm (bipartiteExtremalNumberSymm_doubleStar_two_two_le_of_ge_five hn) ?_
  obtain ⟨F', hF', hconn, hle⟩ := doubleStar_two_two_iso_bipartite
  have hlow := bipartiteExtremalNumberSymm_ge_of_smallerPart hF' hconn hle (by omega) le_rfl
    (n := n) (by omega)
  omega

/-- **Theorem 6 (2), extremal uniqueness**:
For `6 ≤ n`, every `D_{2,2}`-free spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`
with `4n - 8` edges is isomorphic to `twoCompleteBipartiteGraph 2 n n`. -/
theorem extremal_doubleStar_two_two_iso_twoCompleteBipartiteGraph {n : ℕ} (hn : 6 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (h_free : (doubleStar 2 2).Free G)
    (hedges : #G.edgeFinset = 4 * n - 8) :
    Nonempty (G ≃g twoCompleteBipartiteGraph 2 n n) := by
  obtain ⟨hA0, hB0, hA1, hB1, hboth⟩ := doubleStar_free_bounds h_le h_free
  have hA0' : #(APlus G) ≠ 0 := fun h ↦ by have := hA0 h; omega
  have hB0' : #(BPlus G) ≠ 0 := fun h ↦ by have := hB0 h; omega
  have hA1' : #(APlus G) ≠ 1 := fun h ↦ by have := hA1 h (Nat.pos_of_ne_zero hB0'); omega
  have hB1' : #(BPlus G) ≠ 1 := fun h ↦ by have := hB1 h (Nat.pos_of_ne_zero hA0'); omega
  have hAP_le : #(APlus G) ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hBP_le : #(BPlus G) ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hAP2 : #(APlus G) = 2 := by omega
  have hBP2 : #(BPlus G) = 2 := by omega
  have hAM_card : #(univ \ APlus G) = n - 2 := by rw [card_sdiff_univ, hAP2]
  have hBM_card : #(univ \ BPlus G) = n - 2 := by rw [card_sdiff_univ, hBP2]
  have hsplit : #G.edgeFinset =
      ∑ i ∈ APlus G, G.degree (.inl i) + ∑ i ∈ univ \ APlus G, G.degree (.inl i) := by
    rw [← sum_degree_inl_eq_card_edgeFinset h_le]; exact sum_split_filter (APlus G) _
  have hsumAM := (sum_deg_sdiff_APlus_le G).trans_eq (by rw [hAM_card])
  have hsumBM := (sum_deg_sdiff_BPlus_le G).trans_eq (by rw [hBM_card])
  obtain ⟨hle_sum, heq_nbr⟩ := sum_deg_APlus_le h_le h_free
  have hsumAM_eq : ∑ i ∈ univ \ APlus G, G.degree (.inl i) = 2 * #(univ \ APlus G) := by
    rw [hAM_card]; omega
  have hsumBM_eq : ∑ j ∈ univ \ BPlus G, G.degree (.inr j) = 2 * #(univ \ BPlus G) := by
    rw [hBM_card]; omega
  have heq_sums : ∑ i ∈ APlus G, G.degree (.inl i) =
      ∑ j ∈ univ \ BPlus G, G.degree (.inr j) := by omega
  have hno_MM : ∀ i ∈ univ \ APlus G, ∀ j ∈ univ \ BPlus G, ¬ G.Adj (.inl i) (.inr j) := by
    intro i hi j hj hadj
    obtain ⟨i', hi', hEq⟩ :=
      heq_nbr heq_sums j hj (.inl i) ((mem_neighborFinset _ _ _).mpr hadj.symm)
    cases hEq; exact (Finset.mem_sdiff.mp hi).2 hi'
  have hall_MP : ∀ i ∈ univ \ APlus G, ∀ j ∈ BPlus G, G.Adj (.inl i) (.inr j) := fun i hi j hj ↦ by
    have hsub : G.neighborFinset (.inl i) ⊆ (BPlus G).map Function.Embedding.inr := fun x hx ↦ by
      rw [mem_neighborFinset] at hx; have hcb := h_le hx; rcases x with _ | j' <;> simp at hcb
      exact Finset.mem_map.mpr ⟨j', by_contra fun hnot ↦
        hno_MM i hi j' (Finset.mem_sdiff.mpr ⟨mem_univ _, hnot⟩) hx, rfl⟩
    have hdeg_i : G.degree (.inl i) = 2 :=
      eq_of_sum_eq_card_mul (fun _ ↦ deg_inl_le_two) hsumAM_eq hi
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_i, hBP2])
    exact (mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  have hall_PM : ∀ i ∈ APlus G, ∀ j ∈ univ \ BPlus G, G.Adj (.inl i) (.inr j) := fun i hi j hj ↦ by
    have hsub : G.neighborFinset (.inr j) ⊆ (APlus G).map Function.Embedding.inl := fun x hx ↦ by
      obtain ⟨i', hi', rfl⟩ := heq_nbr heq_sums j hj x hx; exact Finset.mem_map.mpr ⟨i', hi', rfl⟩
    have hdeg_j : G.degree (.inr j) = 2 :=
      eq_of_sum_eq_card_mul (fun _ ↦ deg_inr_le_two) hsumBM_eq hj
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_j, hAP2])
    exact ((mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩)).symm
  obtain ⟨ψL, hψL⟩ := exists_equiv_fin_lt_iff_mem (APlus G) hAP2
  obtain ⟨ψR, hψR⟩ := exists_equiv_fin_lt_iff_mem (BPlus G) hBP2
  have hψL' : ∀ i : Fin n, 2 ≤ (ψL i).1 ↔ i ∉ APlus G := fun i ↦
    Nat.not_lt.symm.trans (not_congr (hψL i))
  have hψR' : ∀ j : Fin n, 2 ≤ (ψR j).1 ↔ j ∉ BPlus G := fun j ↦
    Nat.not_lt.symm.trans (not_congr (hψR j))
  have hadj_iff : ∀ i j : Fin n, G.Adj (.inl i) (.inr j) ↔
      ((ψL i).1 < 2 ∧ 2 ≤ (ψR j).1) ∨ (2 ≤ (ψL i).1 ∧ (ψR j).1 < 2) := fun i j ↦ by
    simp only [hψL, hψR, hψL', hψR']
    by_cases hi : i ∈ APlus G <;> by_cases hj : j ∈ BPlus G <;> simp only [hi, hj,
      and_true, and_false, or_false, false_or, iff_true, iff_false,
      not_false_eq_true, not_true_eq_false]
    · exact no_adj_of_three_le_degree h_le h_free (mem_filter.mp hi).2 (mem_filter.mp hj).2
    · exact hall_PM i hi j (Finset.mem_sdiff.mpr ⟨mem_univ _, hj⟩)
    · exact hall_MP i (Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩) j hj
    · exact hno_MM i (Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩) j
        (Finset.mem_sdiff.mpr ⟨mem_univ _, hj⟩)
  refine ⟨{ toEquiv := Equiv.sumCongr ψL ψR, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  rcases x with i | j <;> rcases y with i' | j'
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, twoCompleteBipartiteGraph_adj_inl_inl]
    exact ⟨False.elim, fun hadj ↦ by have := h_le hadj; simp at this⟩
  · simpa [Equiv.sumCongr_apply] using (hadj_iff i j').symm
  · simpa [Equiv.sumCongr_apply, G.adj_comm] using (hadj_iff i' j).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, twoCompleteBipartiteGraph_adj_inr_inr]
    exact ⟨False.elim, fun hadj ↦ by have := h_le hadj; simp at this⟩

/-- **Theorem 6 (2), `n = 3`**: `ex_b(3, D_{2,2}) = 6`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_two_two_three :
    bipartiteExtremalNumberSymm 3 (doubleStar 2 2) = 6 := by
  refine le_antisymm (doubleStar_two_two_upper_bound.trans (by omega)) ?_
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (thetaThreeMatchingBipartite_le 3) (thetaThreeMatchingBipartite_free_doubleStar 3)
  rw [Fintype.card_fin, thetaThreeMatchingBipartite_card_edgeFinset] at hle; exact hle

/-- **Theorem 6 (2), `n = 4`**: `ex_b(4, D_{2,2}) = 9`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_two_two_four :
    bipartiteExtremalNumberSymm 4 (doubleStar 2 2) = 9 := by
  refine le_antisymm (doubleStar_two_two_upper_bound.trans (by omega)) ?_
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (thetaThreeMatchingBipartite_le 4) (thetaThreeMatchingBipartite_free_doubleStar 4)
  rw [Fintype.card_fin, thetaThreeMatchingBipartite_card_edgeFinset] at hle; exact hle

private lemma spiderTwoTwoOne_of_doubleStar_free_four_deg1 {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph (Fin 4) (Fin 4))
    (h_free : (doubleStar 2 2).Free G) (hedges : 9 ≤ #G.edgeFinset)
    (hA1 : #(APlus G) = 1) : spiderTwoTwoOne ⊑ G := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hA1
  have hi₀_mem : i₀ ∈ APlus G := hi₀ ▸ Finset.mem_singleton_self i₀
  have hAM_card : #(univ \ APlus G) = 3 := by rw [card_sdiff_univ, hA1]
  have hdeg_i0 : G.degree (.inl i₀) ≤ #(univ \ BPlus G) := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card (neighborFinset_inl_subset_sdiff_BPlus h_le h_free hi₀_mem)).trans_eq
      (Finset.card_map _)
  have hsplitA : #G.edgeFinset =
      G.degree (.inl i₀) + ∑ i ∈ univ \ APlus G, G.degree (.inl i) := by
    rw [← sum_degree_inl_eq_card_edgeFinset h_le, sum_split_filter (APlus G),
      hi₀, Finset.sum_singleton]
  have hsumA := (sum_deg_sdiff_APlus_le G).trans_eq (by rw [hAM_card])
  have hBP1 : #(BPlus G) = 1 := by
    have := card_sdiff_univ (BPlus G)
    by_cases h0 : #(BPlus G) = 0
    · obtain ⟨_, hB0, _, _, _⟩ := doubleStar_free_bounds h_le h_free; have := hB0 h0; omega
    · omega
  have hBM3 : #(univ \ BPlus G) = 3 := by rw [card_sdiff_univ, hBP1]
  have hdeg_i0_eq : G.degree (.inl i₀) = 3 := by omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hBP1
  have hj₀_mem : j₀ ∈ BPlus G := hj₀ ▸ Finset.mem_singleton_self j₀
  have hall_i0 : ∀ j ∈ univ \ BPlus G, G.Adj (.inl i₀) (.inr j) := fun j hj ↦ by
    have heq := Finset.eq_of_subset_of_card_le
      (neighborFinset_inl_subset_sdiff_BPlus h_le h_free hi₀_mem)
      (by rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_i0_eq, hBM3])
    exact (mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  have hsplitB : #G.edgeFinset =
      G.degree (.inr j₀) + ∑ j ∈ univ \ BPlus G, G.degree (.inr j) := by
    rw [← sum_degree_inr_eq_card_edgeFinset h_le, sum_split_filter (BPlus G),
      hj₀, Finset.sum_singleton]
  have hsumB := (sum_deg_sdiff_BPlus_le G).trans_eq (by rw [hBM3])
  have hdeg_j0_le : G.degree (.inr j₀) ≤ 3 := by
    rw [← card_neighborFinset_eq_degree, ← hAM_card]
    exact (Finset.card_le_card (neighborFinset_inr_subset_sdiff_APlus h_le h_free hj₀_mem)).trans_eq
      (Finset.card_map _)
  have hdeg_j0_eq : G.degree (.inr j₀) = 3 := by omega
  have hdeg_BM : ∀ j ∈ univ \ BPlus G, G.degree (.inr j) = 2 := fun _ hj ↦
    eq_of_sum_eq_card_mul (fun _ ↦ deg_inr_le_two) (by rw [hBM3]; omega) hj
  have hall_j0 : ∀ i ∈ univ \ APlus G, G.Adj (.inl i) (.inr j₀) := fun i hi ↦ by
    have heq := Finset.eq_of_subset_of_card_le
      (neighborFinset_inr_subset_sdiff_APlus h_le h_free hj₀_mem)
      (by rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_j0_eq, hAM_card])
    exact ((mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩)).symm
  obtain ⟨b, hb_inj, hb_mem⟩ := exists_inj_mem_finset (S := univ \ BPlus G) (k := 3) (by omega)
  have hnbr : ∀ j ∈ univ \ BPlus G, ∃ a ∈ univ \ APlus G, G.Adj (.inr j) (.inl a) := fun j hj ↦ by
    have hpos : 0 < #(G.neighborFinset (.inr j) \ {.inl i₀}) := by
      have := Finset.le_card_sdiff ({.inl i₀} : Finset (Fin 4 ⊕ Fin 4)) (G.neighborFinset (.inr j))
      rw [card_neighborFinset_eq_degree, hdeg_BM j hj, Finset.card_singleton] at this; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx
    have hcb := h_le hx.1; rcases x with a | _ <;> simp at hcb
    exact ⟨a, Finset.mem_sdiff.mpr ⟨mem_univ _, fun ha ↦
      hx.2 (congrArg Sum.inl (Finset.mem_singleton.mp (hi₀ ▸ ha)))⟩, hx.1⟩
  obtain ⟨a1, ha1, hadj_b1a1⟩ := hnbr (b 0) (hb_mem 0)
  obtain ⟨a2, ha2, hadj_b2a2⟩ := hnbr (b 1) (hb_mem 1)
  have ha12 : a1 ≠ a2 := by
    rintro rfl
    have hb0_not : b 0 ∉ BPlus G := (Finset.mem_sdiff.mp (hb_mem 0)).2
    have hb1_not : b 1 ∉ BPlus G := (Finset.mem_sdiff.mp (hb_mem 1)).2
    have hne_j01 : j₀ ≠ b 0 := fun h ↦ hb0_not (h ▸ hj₀_mem)
    have hne_j02 : j₀ ≠ b 1 := fun h ↦ hb1_not (h ▸ hj₀_mem)
    have hsub : ({.inr j₀, .inr (b 0), .inr (b 1)} : Finset (Fin 4 ⊕ Fin 4)) ⊆
        G.neighborFinset (.inl a1) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mem_neighborFinset _ _ _).mpr (hall_j0 a1 ha1)
      · exact (mem_neighborFinset _ _ _).mpr hadj_b1a1.symm
      · exact (mem_neighborFinset _ _ _).mpr hadj_b2a2.symm
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne_j01, hne_j02]),
      Finset.card_pair (by simp [hb_inj.ne (by decide : (0 : Fin 3) ≠ 1)]),
      card_neighborFinset_eq_degree] at hc
    have := deg_inl_le_two ha1; omega
  have ha1_ne0 : a1 ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp ha1).2 (h ▸ hi₀_mem)
  have ha2_ne0 : a2 ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp ha2).2 (h ▸ hi₀_mem)
  refine spiderTwoTwoOne_isContained (c := .inl i₀) (a₁ := .inr (b 0)) (a₂ := .inl a1)
    (b₁ := .inr (b 1)) (b₂ := .inl a2) (d₁ := .inr (b 2)) ?_
    (hall_i0 _ (hb_mem 0)) hadj_b1a1 (hall_i0 _ (hb_mem 1)) hadj_b2a2 (hall_i0 _ (hb_mem 2))
  simp [ha1_ne0.symm, ha2_ne0.symm, ha12, hb_inj.ne (by decide : (0 : Fin 3) ≠ 1),
    hb_inj.ne (by decide : (0 : Fin 3) ≠ 2), hb_inj.ne (by decide : (1 : Fin 3) ≠ 2)]

/-- For `n = 4`, any `D_{2,2}`-free spanning subgraph of `completeBipartiteGraph (Fin 4) (Fin 4)`
with at least `9` edges contains `spiderTwoTwoOne`. -/
theorem spiderTwoTwoOne_isContained_of_doubleStar_two_two_free_four
    {G : SimpleGraph (Fin 4 ⊕ Fin 4)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin 4) (Fin 4)) (h_free : (doubleStar 2 2).Free G)
    (hedges : 9 ≤ #G.edgeFinset) : spiderTwoTwoOne ⊑ G := by
  obtain ⟨hA0, hB0, _, _, hboth⟩ := doubleStar_free_bounds h_le h_free
  have hA0' : #(APlus G) ≠ 0 := fun h ↦ by have := hA0 h; omega
  have hB0' : #(BPlus G) ≠ 0 := fun h ↦ by have := hB0 h; omega
  by_cases hA1 : #(APlus G) = 1
  · exact spiderTwoTwoOne_of_doubleStar_free_four_deg1 h_le h_free hedges hA1
  · by_cases hB1 : #(BPlus G) = 1
    · let _ : DecidableRel (swapSides G).Adj := Classical.decRel _
      have hAB : APlus (swapSides G) = BPlus G := by ext j; simp [degree_swapSides_inl]
      have hsub := spiderTwoTwoOne_of_doubleStar_free_four_deg1 (swapSides_le h_le)
        ((swapSides_free_iff G (doubleStar 2 2)).mpr h_free)
        (by rw [card_edgeFinset_swapSides G]; exact hedges) (hAB.symm ▸ hB1)
      by_contra hnot; exact (swapSides_free_iff G spiderTwoTwoOne).mpr hnot hsub
    · omega

end Theorem6Part2

/-! ### 4. Theorem 6 (3): Bipartite Turán Number for $S_{2,2,1}$ -/

section Theorem6Part3

private lemma spiderTwoTwoOne_of_fin3_deg3 {G : SimpleGraph (Fin 3 ⊕ Fin 3)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin 3) (Fin 3))
    {i₀ a b : Fin 3} (h0a : i₀ ≠ a) (h0b : i₀ ≠ b) (hab : a ≠ b)
    (hi0 : G.degree (.inl i₀) = 3) (ha : 2 ≤ G.degree (.inl a)) (hb : 1 ≤ G.degree (.inl b)) :
    spiderTwoTwoOne ⊑ G := by
  have hall0 : ∀ j : Fin 3, G.Adj (.inl i₀) (.inr j) := fun j ↦ by
    have hsub : G.neighborFinset (.inl i₀) ⊆ (univ : Finset (Fin 3)).map Function.Embedding.inr :=
      fun x hx ↦ by
        rw [mem_neighborFinset] at hx; have hcb := h_le hx; rcases x with _ | j' <;> simp at hcb ⊢
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_map, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree, hi0])
    exact (mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_map.mpr ⟨j, mem_univ j, rfl⟩)
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega :
    0 < #(G.neighborFinset (.inl b)))
  rw [mem_neighborFinset] at hx₂
  have hcb2 := h_le hx₂; rcases x₂ with _ | j₂ <;> simp at hcb2
  have hsdiff1 : 0 < #(G.neighborFinset (.inl a) \ {.inr j₂}) := by
    have := Finset.le_card_sdiff ({.inr j₂} : Finset (Fin 3 ⊕ Fin 3)) (G.neighborFinset (.inl a))
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hsdiff1
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx₁
  have hcb1 := h_le hx₁.1; rcases x₁ with _ | j₁ <;> simp at hcb1
  have hj12 : j₁ ≠ j₂ := fun h ↦ hx₁.2 (congrArg Sum.inr h)
  have hsdiff3 : 0 < #((univ : Finset (Fin 3)) \ {j₁, j₂}) := by
    have := Finset.le_card_sdiff ({j₁, j₂} : Finset (Fin 3)) univ
    have hcard : #({j₁, j₂} : Finset (Fin 3)) ≤ 2 := Finset.card_insert_le _ _
    rw [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp hsdiff3
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj₃
  refine spiderTwoTwoOne_isContained (c := .inl i₀) (a₁ := .inr j₁) (a₂ := .inl a)
    (b₁ := .inr j₂) (b₂ := .inl b) (d₁ := .inr j₃) ?_
    (hall0 j₁) hx₁.1.symm (hall0 j₂) hx₂.symm (hall0 j₃)
  simp [h0a, h0b, hab, hj12, Ne.symm hj₃.2.1, Ne.symm hj₃.2.2]

/-- **Theorem 6 (3), `n = 3`**: `ex_b(3, S_{2,2,1}) = 6`. -/
theorem bipartiteExtremalNumberSymm_spiderTwoTwoOne_three :
    bipartiteExtremalNumberSymm 3 spiderTwoTwoOne = 6 := by
  refine le_antisymm ?_ ?_
  · rw [bipartiteExtremalNumberSymm_def, show bipartiteExtremalNumber 3 3 spiderTwoTwoOne =
        bipartiteExtremalNumber (Fintype.card (Fin 3)) (Fintype.card (Fin 3)) spiderTwoTwoOne by
      simp]
    rw [bipartiteExtremalNumber_le_iff]; intro G _ h_le h_free; by_contra hgt
    have hex : ∃ i₀ : Fin 3, 3 ≤ G.degree (.inl i₀) := by
      by_contra hnone; push Not at hnone
      have := card_edgeFinset_le_card_mul_of_degree_inl_le h_le (k := 2) fun i ↦ by
        have := hnone i; omega
      rw [Fintype.card_fin] at this; omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hdeg_le : ∀ i : Fin 3, G.degree (.inl i) ≤ 3 := fun i ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (.inl i) ⊆ (univ : Finset (Fin 3)).map Function.Embedding.inr :=
        fun x hx ↦ by
          rw [mem_neighborFinset] at hx; have hcb := h_le hx; rcases x with _ | j <;> simp at hcb ⊢
      simpa using Finset.card_le_card hsub
    have hi₀_eq : G.degree (.inl i₀) = 3 := by have := hdeg_le i₀; omega
    let i₁ : Fin 3 := i₀ + 1; let i₂ : Fin 3 := i₀ + 2
    have h01 : i₀ ≠ i₁ := by fin_cases i₀ <;> decide
    have h02 : i₀ ≠ i₂ := by fin_cases i₀ <;> decide
    have h12 : i₁ ≠ i₂ := by fin_cases i₀ <;> decide
    have huniv : (univ : Finset (Fin 3)) = {i₀, i₁, i₂} := by fin_cases i₀ <;> decide
    have hsum : G.degree (.inl i₀) + G.degree (.inl i₁) + G.degree (.inl i₂) = #G.edgeFinset := by
      rw [← sum_degree_inl_eq_card_edgeFinset h_le, huniv,
        Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; omega
    have h1_le := hdeg_le i₁; have h2_le := hdeg_le i₂
    by_cases h1 : 2 ≤ G.degree (.inl i₁)
    · exact h_free (spiderTwoTwoOne_of_fin3_deg3 h_le h01 h02 h12 hi₀_eq h1 (by omega))
    · exact h_free (spiderTwoTwoOne_of_fin3_deg3 h_le h02 h01 h12.symm hi₀_eq (by omega) (by omega))
  · have hfree : spiderTwoTwoOne.Free (circulantBipartiteGraph 3 2) :=
      free_of_exists_degree_gt ⟨none, by
        rw [spiderGraph_degree_none (fun i ↦ by fin_cases i <;> decide)]; omega⟩ fun v ↦
        le_of_eq (degree_circulantBipartiteGraph (by omega) v)
    have hle := card_edgeFinset_le_bipartiteExtremalNumber (circulantBipartiteGraph_le 3 2) hfree
    rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph (by omega)] at hle; exact hle

private lemma spiderTwoTwoOne_of_doubleStar_leaf_deg {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {u v x₁ x₂ y₁ y₂ : Fin n ⊕ Fin n} (hnodup : [u, v, x₁, x₂, y₁, y₂].Nodup)
    (huv : G.Adj u v) (hux1 : G.Adj u x₁) (hux2 : G.Adj u x₂)
    (hvy1 : G.Adj v y₁) (hvy2 : G.Adj v y₂) (hdeg : 2 ≤ G.degree x₁) :
    spiderTwoTwoOne ⊑ G := by
  have hsdiff : 0 < #(G.neighborFinset x₁ \ {u}) := by
    have := Finset.le_card_sdiff ({u} : Finset (Fin n ⊕ Fin n)) (G.neighborFinset x₁)
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hw
  obtain ⟨hx1w, hwu⟩ := hw
  have hsv := side_ne_of_le_completeBipartiteGraph h_le huv
  have hsx1 := side_ne_of_le_completeBipartiteGraph h_le hux1
  have hsx2 := side_ne_of_le_completeBipartiteGraph h_le hux2
  have hsw := side_ne_of_le_completeBipartiteGraph h_le hx1w
  have hwv : w ≠ v := fun h ↦ by
    subst h; revert hsv hsx1 hsw; cases u.isLeft <;> cases w.isLeft <;> cases x₁.isLeft <;> decide
  have hwx2 : w ≠ x₂ := fun h ↦ by
    subst h; revert hsx1 hsx2 hsw; cases u.isLeft <;> cases w.isLeft <;> cases x₁.isLeft <;> decide
  have hwx1 : w ≠ x₁ := (G.ne_of_adj hx1w).symm
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨huv_ne, hux1_ne, hux2_ne, huy1_ne, huy2_ne, _⟩,
    ⟨hvx1_ne, hvx2_ne, hvy1_ne, hvy2_ne, _⟩, ⟨hx12_ne, hx1y1_ne, hx1y2_ne, _⟩,
    ⟨hx2y1_ne, hx2y2_ne, _⟩, ⟨hy12_ne, _⟩, _⟩
  by_cases hwy1 : w = y₁
  · refine spiderTwoTwoOne_isContained (c := u) (a₁ := x₁) (a₂ := y₁) (b₁ := v) (b₂ := y₂)
      (d₁ := x₂) ?_ hux1 (hwy1 ▸ hx1w) huv hvy2 hux2
    simp [hux1_ne, huy1_ne, huv_ne, huy2_ne, hux2_ne, hx1y1_ne, Ne.symm hvx1_ne, hx1y2_ne,
      hx12_ne, Ne.symm hvy1_ne, hy12_ne, Ne.symm hx2y1_ne, hvy2_ne, hvx2_ne, Ne.symm hx2y2_ne]
  · refine spiderTwoTwoOne_isContained (c := u) (a₁ := x₁) (a₂ := w) (b₁ := v) (b₂ := y₁)
      (d₁ := x₂) ?_ hux1 hx1w huv hvy1 hux2
    simp [hux1_ne, Ne.symm hwu, huv_ne, huy1_ne, hux2_ne, Ne.symm hwx1, Ne.symm hvx1_ne,
      hx1y1_ne, hx12_ne, hwv, hwy1, hwx2, hvy1_ne, hvx2_ne, Ne.symm hx2y1_ne]

@[instance_reducible]
private def comapDec {α β : Type*} (G : SimpleGraph β) [DecidableRel G.Adj] (f : α → β) :
    DecidableRel (G.comap f).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj (f u) (f v)))

private lemma delete_two_inl_two_inr_deg1 {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hda1 : G.degree (.inl a₁) ≤ 1) (hda2 : G.degree (.inl a₂) ≤ 1)
    (hdb1 : G.degree (.inr b₁) ≤ 1) (hdb2 : G.degree (.inr b₂) ≤ 1) :
    ∃ G' : SimpleGraph (Fin (n - 2) ⊕ Fin (n - 2)), ∃ _ : DecidableRel G'.Adj,
      G' ≤ completeBipartiteGraph (Fin (n - 2)) (Fin (n - 2)) ∧
      G' ⊑ G ∧ #G.edgeFinset ≤ 4 + #G'.edgeFinset := by
  let SL : Finset (Fin n) := univ \ {a₁, a₂}; let SR : Finset (Fin n) := univ \ {b₁, b₂}
  have hSL : #SL = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, Finset.card_pair ha]
  have hSR : #SR = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, Finset.card_pair hb]
  let eL := (SL.equivFinOfCardEq hSL).symm; let eR := (SR.equivFinOfCardEq hSR).symm
  let emb : Fin (n - 2) ⊕ Fin (n - 2) → Fin n ⊕ Fin n
    | .inl i => .inl (eL i).1 | .inr j => .inr (eR j).1
  have hemb_inj : Function.Injective emb := fun x y h ↦ by
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · exact eL.injective (Subtype.ext h)
    · exact eR.injective (Subtype.ext h)
  let instG' : DecidableRel (G.comap emb).Adj := comapDec G emb
  have hG'_le : G.comap emb ≤ completeBipartiteGraph (Fin (n - 2)) (Fin (n - 2)) := by
    intro u v hadj; have hcb := h_le (show G.Adj (emb u) (emb v) from hadj)
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp [emb] at hcb ⊢
  refine ⟨G.comap emb, instG', hG'_le, ⟨⟨⟨emb, fun h ↦ h⟩, hemb_inj⟩⟩, ?_⟩
  let mapped := (G.comap emb).edgeFinset.map ⟨Sym2.map emb, Sym2.map.injective hemb_inj⟩
  let bad := G.incidenceFinset (.inl a₁) ∪ G.incidenceFinset (.inl a₂) ∪
    G.incidenceFinset (.inr b₁) ∪ G.incidenceFinset (.inr b₂)
  have hcase : ∀ i j : Fin n, G.Adj (.inl i) (.inr j) → s(.inl i, .inr j) ∈ mapped ∪ bad := by
    intro i j he
    have hinc : ∀ v, v ∈ s(.inl i, .inr j) → s(.inl i, .inr j) ∈ G.incidenceFinset v :=
      fun v hv ↦ mem_incidenceFinset.mpr ⟨he, hv⟩
    by_cases hi1 : i = a₁; · subst hi1; simp [bad, hinc (.inl i) (by simp)]
    by_cases hi2 : i = a₂; · subst hi2; simp [bad, hinc (.inl i) (by simp)]
    by_cases hj1 : j = b₁; · subst hj1; simp [bad, hinc (.inr j) (by simp)]
    by_cases hj2 : j = b₂; · subst hj2; simp [bad, hinc (.inr j) (by simp)]
    refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
    let i0 : Fin (n - 2) := eL.symm ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ i, by simp [hi1, hi2]⟩⟩
    let j0 : Fin (n - 2) := eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨mem_univ j, by simp [hj1, hj2]⟩⟩
    have he' : (G.comap emb).Adj (.inl i0) (.inr j0) := by
      change G.Adj (emb (.inl i0)) (emb (.inr j0))
      simp only [emb, i0, j0, eL, eR, Equiv.apply_symm_apply]; exact he
    exact ⟨s(.inl i0, .inr j0), mem_edgeFinset.mpr he',
      by simp [Sym2.map_mk, emb, i0, j0, eL, eR]⟩
  have hsub : G.edgeFinset ⊆ mapped ∪ bad := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset] at he; have hcb := h_le he
      rcases x with i | j <;> rcases y with i' | j' <;> simp at hcb
      · exact hcase i j' he
      · rw [Sym2.eq_swap]; exact hcase i' j he.symm
  have hbad : #bad ≤ 4 := by
    have hu1 : #bad ≤
        #(G.incidenceFinset (.inl a₁) ∪ G.incidenceFinset (.inl a₂) ∪
          G.incidenceFinset (.inr b₁)) + #(G.incidenceFinset (.inr b₂)) :=
      Finset.card_union_le _ _
    have hu2 := Finset.card_union_le
      (G.incidenceFinset (.inl a₁) ∪ G.incidenceFinset (.inl a₂)) (G.incidenceFinset (.inr b₁))
    have hu3 := Finset.card_union_le (G.incidenceFinset (.inl a₁)) (G.incidenceFinset (.inl a₂))
    simp only [card_incidenceFinset_eq_degree] at hu1 hu2 hu3; omega
  have hcard := Finset.card_le_card hsub; have hu := Finset.card_union_le mapped bad
  rw [Finset.card_map] at hu; omega

/-- **Theorem 6 (3), `n ≥ 4`**: For `4 ≤ n`,
`ex_b(n, S_{2,2,1}) = 4n - 8`. -/
theorem bipartiteExtremalNumberSymm_spiderTwoTwoOne {n : ℕ} (hn : 4 ≤ n) :
    bipartiteExtremalNumberSymm n spiderTwoTwoOne = 4 * n - 8 := by
  refine le_antisymm ?_ ?_
  · suffices hmain : ∀ m : ℕ, 4 ≤ m →
        ∀ ⦃G : SimpleGraph (Fin m ⊕ Fin m)⦄ [DecidableRel G.Adj],
          G ≤ completeBipartiteGraph (Fin m) (Fin m) → spiderTwoTwoOne.Free G →
          #G.edgeFinset ≤ 4 * m - 8 by
      conv_lhs => rw [bipartiteExtremalNumberSymm_def, ← Fintype.card_fin n]
      rw [bipartiteExtremalNumber_le_iff]; intro G _ h_le h_free; exact hmain n hn h_le h_free
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm G _ h_le h_free; by_contra hgt
      have hmin : 4 * m - 7 ≤ #G.edgeFinset := by omega
      have hds : ¬ (doubleStar 2 2).Free G := by
        intro hds_free; rcases eq_or_lt_of_le hm with rfl | hm5
        · exact h_free
            (spiderTwoTwoOne_isContained_of_doubleStar_two_two_free_four h_le hds_free hmin)
        · have := bipartiteExtremalNumberSymm_doubleStar_two_two_le_of_ge_five hm5
          have hcard := card_edgeFinset_le_bipartiteExtremalNumber h_le hds_free
          rw [Fintype.card_fin, ← bipartiteExtremalNumberSymm_def] at hcard; omega
      obtain ⟨f⟩ := not_not.mp hds
      let u := f (.inl none); let v := f (.inr none)
      let u1 := f (.inl (some 0)); let u2 := f (.inl (some 1))
      let v1 := f (.inr (some 0)); let v2 := f (.inr (some 1))
      have huv : G.Adj u v := f.toHom.map_adj (by simp)
      have hu1 : G.Adj u u1 := f.toHom.map_adj (by simp)
      have hu2 : G.Adj u u2 := f.toHom.map_adj (by simp)
      have hv1 : G.Adj v v1 := f.toHom.map_adj (by simp)
      have hv2 : G.Adj v v2 := f.toHom.map_adj (by simp)
      let Vds := Option (Fin 2) ⊕ Option (Fin 2)
      by_cases hd_u1 : 2 ≤ G.degree u1
      · exact h_free (spiderTwoTwoOne_of_doubleStar_leaf_deg h_le (List.Nodup.map f.injective
          (by decide : ([.inl none, .inr none, .inl (some 0), .inl (some 1),
            .inr (some 0), .inr (some 1)] : List Vds).Nodup)) huv hu1 hu2 hv1 hv2 hd_u1)
      by_cases hd_u2 : 2 ≤ G.degree u2
      · exact h_free (spiderTwoTwoOne_of_doubleStar_leaf_deg h_le (List.Nodup.map f.injective
          (by decide : ([.inl none, .inr none, .inl (some 1), .inl (some 0),
            .inr (some 0), .inr (some 1)] : List Vds).Nodup)) huv hu2 hu1 hv1 hv2 hd_u2)
      by_cases hd_v1 : 2 ≤ G.degree v1
      · exact h_free (spiderTwoTwoOne_of_doubleStar_leaf_deg h_le (List.Nodup.map f.injective
          (by decide : ([.inr none, .inl none, .inr (some 0), .inr (some 1),
            .inl (some 0), .inl (some 1)] : List Vds).Nodup)) huv.symm hv1 hv2 hu1 hu2 hd_v1)
      by_cases hd_v2 : 2 ≤ G.degree v2
      · exact h_free (spiderTwoTwoOne_of_doubleStar_leaf_deg h_le (List.Nodup.map f.injective
          (by decide : ([.inr none, .inl none, .inr (some 1), .inr (some 0),
            .inl (some 0), .inl (some 1)] : List Vds).Nodup)) huv.symm hv2 hv1 hu1 hu2 hd_v2)
      have hle_u1 : G.degree u1 ≤ 1 := by omega
      have hle_u2 : G.degree u2 ≤ 1 := by omega
      have hle_v1 : G.degree v1 ≤ 1 := by omega
      have hle_v2 : G.degree v2 ≤ 1 := by omega
      have hu_ne : u1 ≠ u2 := fun h ↦ by have := f.injective h; simp at this
      have hv_ne : v1 ≠ v2 := fun h ↦ by have := f.injective h; simp at this
      have hsu1 := side_ne_of_le_completeBipartiteGraph h_le hu1
      have hsu2 := side_ne_of_le_completeBipartiteGraph h_le hu2
      have hsv1 := side_ne_of_le_completeBipartiteGraph h_le hv1
      have hsv2 := side_ne_of_le_completeBipartiteGraph h_le hv2
      have hsuv := side_ne_of_le_completeBipartiteGraph h_le huv
      have hdel : ∃ G' : SimpleGraph (Fin (m - 2) ⊕ Fin (m - 2)), ∃ _ : DecidableRel G'.Adj,
          G' ≤ completeBipartiteGraph (Fin (m - 2)) (Fin (m - 2)) ∧
          G' ⊑ G ∧ #G.edgeFinset ≤ 4 + #G'.edgeFinset := by
        rcases hvu : u with iu | ju <;> rcases hvv : v with iv | jv
        · simp [hvu, hvv] at hsuv
        · rcases hu1p : u1 with _ | b1 <;> rcases hu2p : u2 with _ | b2 <;>
            rcases hv1p : v1 with a1 | _ <;> rcases hv2p : v2 with a2 | _ <;>
            simp [hvu, hvv, hu1p, hu2p, hv1p, hv2p] at hsu1 hsu2 hsv1 hsv2
          exact delete_two_inl_two_inr_deg1 h_le
            (fun h ↦ hv_ne (hv1p.trans ((congrArg Sum.inl h).trans hv2p.symm)))
            (fun h ↦ hu_ne (hu1p.trans ((congrArg Sum.inr h).trans hu2p.symm)))
            (hv1p ▸ hle_v1) (hv2p ▸ hle_v2) (hu1p ▸ hle_u1) (hu2p ▸ hle_u2)
        · rcases hu1p : u1 with a1 | _ <;> rcases hu2p : u2 with a2 | _ <;>
            rcases hv1p : v1 with _ | b1 <;> rcases hv2p : v2 with _ | b2 <;>
            simp [hvu, hvv, hu1p, hu2p, hv1p, hv2p] at hsu1 hsu2 hsv1 hsv2
          exact delete_two_inl_two_inr_deg1 h_le
            (fun h ↦ hu_ne (hu1p.trans ((congrArg Sum.inl h).trans hu2p.symm)))
            (fun h ↦ hv_ne (hv1p.trans ((congrArg Sum.inr h).trans hv2p.symm)))
            (hu1p ▸ hle_u1) (hu2p ▸ hle_u2) (hv1p ▸ hle_v1) (hv2p ▸ hle_v2)
        · simp [hvu, hvv] at hsuv
      obtain ⟨G', _, hG'_le, hG'_sub, hG'_card⟩ := hdel
      have hG'_free : spiderTwoTwoOne.Free G' := fun hc ↦ h_free (hc.trans hG'_sub)
      rcases eq_or_lt_of_le hm with rfl | hm5
      · have hcb := card_edgeFinset_le_completeBipartiteGraph hG'_le
        rw [Fintype.card_fin] at hcb; omega
      · rcases eq_or_lt_of_le (show 5 ≤ m by omega) with rfl | hm6
        · have hle3 := card_edgeFinset_le_bipartiteExtremalNumber hG'_le hG'_free
          rw [Fintype.card_fin] at hle3
          have := bipartiteExtremalNumberSymm_spiderTwoTwoOne_three
          change #G'.edgeFinset ≤ bipartiteExtremalNumberSymm 3 spiderTwoTwoOne at hle3; omega
        · have hle_ih := ih (m - 2) (by omega) (by omega) hG'_le hG'_free; omega
  · obtain ⟨F', hF', hconn, hle⟩ := spiderTwoTwoOne_iso_bipartite
    have hlow := bipartiteExtremalNumberSymm_ge_of_smallerPart hF' hconn hle (by omega) le_rfl
      (n := n) (by omega)
    omega

end Theorem6Part3

end Papers.arxiv_2502_09052
