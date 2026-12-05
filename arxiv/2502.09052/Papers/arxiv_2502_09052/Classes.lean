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

import Papers.arxiv_2502_09052.ConnectedFeasibility
import Papers.arxiv_2502_09052.ContainmentHelpers
import Papers.arxiv_2502_09052.GeneralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Numbers for Double Stars, Even-Leg Spiders, and Caterpillars

This module formalizes Theorem 9 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`), proved under standard Lean axioms:

1. Exact asymmetric bipartite Turán number $\mathrm{ex}_{\mathrm{b}}(a, b, D_{s,t}) =
   s(a + b - 2s)$ and extremal uniqueness of $K_{s, a - s} \cup K_{s, b - s}$ for
   $s \le t < 2s$ and $a, b \ge 4(s + 1)^3$.
2. Connected bipartite Turán number $\mathrm{ex}_{\mathrm{b,c}}(a, b, D_{s,t}) =
   s(a + b - 2s) - 1$ for $s \ge 2$, $s \le t < 2s$, and $a, b \ge 4(s + 1)^3$, together
   with the Case-1 disproof at $s = t = 1$, $a = b = 32$.
3. Linear upper bound $2 \cdot \mathrm{ex}_{\mathrm{b}}(a, b, D_{s,t}) \le t(a + b)$ for
   $t \ge 1$ and $2s \le t$, sharp when $t \mid n$ and $a = b = n$.
4. Linear upper bound $\mathrm{ex}_{\mathrm{b}}(a, b, S_{2\ell, (\ell+1)*1}) \le \ell(a + b)$
   for $\ell \ge 2$, sharp when $2\ell \mid n$ and $a = b = n$.
5. Linear upper bound $\mathrm{ex}_{\mathrm{b}}(a, b, P_{r,s,t}) \le \max\{r, t\} (a + b)$
   for $s < \max\{r, t\}$.

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumber_doubleStar_of_lt_two_mul`,
  `Papers.arxiv_2502_09052.extremal_doubleStar_of_lt_two_mul_iso`: Theorem 9 (1).
- `Papers.arxiv_2502_09052.not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul`:
  Theorem 9 (2) disproof at `s = 1` and sharp repair for `2 ≤ s`.
- `Papers.arxiv_2502_09052.two_mul_bipartiteExtremalNumber_doubleStar_le`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_doubleStar_eq_of_dvd`: Theorem 9 (3).
- `Papers.arxiv_2502_09052.bipartiteExtremalNumber_spiderEvenLeg_le`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderEvenLeg_eq_of_dvd`: Theorem 9 (4).
- `Papers.arxiv_2502_09052.bipartiteExtremalNumber_caterpillarThree_le`: Theorem 9 (5).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.3 &
Section 2, Theorem 9.

## Formalization Notes

Theorem 9 (2) in `main.tex` claims
$\mathrm{ex}_{\mathrm{b,c}}(a, b, D_{s,t}) = s(a + b - 2s) - 1$ for all $s \le t < 2s$ and
$a, b \ge 4(s + 1)^3$. At $s = t = 1$ and $a = b = 32$, $D_{1,1} \cong P_4$, so no connected
spanning $D_{1,1}$-free subgraph of $K_{32, 32}$ exists and
$\mathrm{ex}_{\mathrm{b,c}}(32, 32, D_{1,1}) = 0 \ne 61$. This is refuted by
`not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq` and repaired under the sharp
hypothesis `2 ≤ s` by `bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul`.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Bipartition Embeddings and Degree-Sum Helpers -/

section ClassHelpers

private lemma doubleStar_iso_bipartite (s t : ℕ) :
    ∃ F' : SimpleGraph (Fin (s + 1) ⊕ Fin (t + 1)),
      Nonempty (doubleStar s t ≃g F') ∧ F'.Connected ∧
        F' ≤ completeBipartiteGraph (Fin (s + 1)) (Fin (t + 1)) := by
  let toFun : Option (Fin s) ⊕ Option (Fin t) → Fin (s + 1) ⊕ Fin (t + 1)
    | .inl none => .inr 0
    | .inl (some i) => .inl i.succ
    | .inr none => .inl 0
    | .inr (some j) => .inr j.succ
  let invFun : Fin (s + 1) ⊕ Fin (t + 1) → Option (Fin s) ⊕ Option (Fin t)
    | .inl i => Fin.cases (.inr none) (fun k ↦ .inl (some k)) i
    | .inr j => Fin.cases (.inl none) (fun k ↦ .inr (some k)) j
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    rcases x with (_ | i) | (_ | j) <;> rfl
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    rcases x with i | j
    · induction i using Fin.cases with | zero => rfl | succ _ => rfl
    · induction j using Fin.cases with | zero => rfl | succ _ => rfl
  let ψ : Option (Fin s) ⊕ Option (Fin t) ≃ Fin (s + 1) ⊕ Fin (t + 1) :=
    ⟨toFun, invFun, hleft, hright⟩
  let F' : SimpleGraph (Fin (s + 1) ⊕ Fin (t + 1)) := (doubleStar s t).map ψ.toEmbedding
  refine ⟨F', ⟨Iso.map ψ (doubleStar s t)⟩,
    (Iso.map ψ (doubleStar s t)).connected_iff.mp (isTree_doubleStar s t).connected,
    fun u v hadj ↦ ?_⟩
  obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
  rcases a with (_ | i) | (_ | j) <;> rcases b with (_ | i') | (_ | j') <;>
    simp [ψ, toFun] at hab ⊢

private lemma doubleStar_one_one_iso_pathGraph_four :
    Nonempty (doubleStar 1 1 ≃g pathGraph 4) :=
  ⟨(pathGraphTwoCoronaBotIsoDoubleStar 1).symm.trans pathGraphTwoCoronaBotFinOneIso⟩

private lemma spiderEvenLeg_iso_bipartite (l : ℕ) :
    ∃ F' : SimpleGraph (Fin (l + 1) ⊕ Fin (2 * l + 1)),
      Nonempty (spiderEvenLeg l ≃g F') ∧ F'.Connected ∧
        F' ≤ completeBipartiteGraph (Fin (l + 1)) (Fin (2 * l + 1)) := by
  let V := Option (Σ i : Fin (l + 2), Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) i))
  let toFun : V → Fin (l + 1) ⊕ Fin (2 * l + 1)
    | none => .inl 0
    | some ⟨⟨0, _⟩, k⟩ =>
      if k.1 % 2 = 1 then .inl ⟨k.1 / 2 + 1, by have hk : k.1 < 2 * l := k.isLt; omega⟩
      else .inr ⟨k.1 / 2, by have hk : k.1 < 2 * l := k.isLt; omega⟩
    | some ⟨⟨j + 1, _⟩, _⟩ => .inr ⟨l + j, by omega⟩
  let invFun : Fin (l + 1) ⊕ Fin (2 * l + 1) → V
    | .inl ⟨0, _⟩ => none
    | .inl ⟨q + 1, hq⟩ => some ⟨⟨0, by omega⟩, ⟨2 * q + 1, by change 2 * q + 1 < 2 * l; omega⟩⟩
    | .inr ⟨r, hr⟩ =>
      if hrl : r < l then some ⟨⟨0, by omega⟩, ⟨2 * r, by change 2 * r < 2 * l; omega⟩⟩
      else some ⟨⟨r - l + 1, by omega⟩, ⟨0, by change 0 < 1; omega⟩⟩
  have hsig : ∀ {a b : ℕ} (ha : a + 1 < l + 2) (hb : b + 1 < l + 2)
      (k₁ : Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) ⟨a + 1, ha⟩))
      (k₂ : Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) ⟨b + 1, hb⟩)),
      a = b → (⟨⟨a + 1, ha⟩, k₁⟩ : Σ i : Fin (l + 2),
        Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) i)) = ⟨⟨b + 1, hb⟩, k₂⟩ := by
    rintro a _ ha hb k₁ k₂ rfl
    cases Subsingleton.elim ha hb
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have h1 : k₁.1 < 1 := k₁.isLt
    have h2 : k₂.1 < 1 := k₂.isLt
    dsimp; omega
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    rcases x with _ | ⟨⟨_ | j, hi⟩, k⟩
    · rfl
    · have hk : k.1 < 2 * l := k.isLt
      dsimp only [toFun]
      by_cases hmod : k.1 % 2 = 1
      · simp only [hmod, ↓reduceIte, invFun]
        exact congrArg Option.some (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
      · have hklt : k.1 / 2 < l := by omega
        simp only [hmod, ↓reduceIte, invFun, hklt, ↓reduceDIte]
        exact congrArg Option.some (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
    · dsimp only [toFun]; have hnl : ¬ (l + j < l) := by omega
      simp only [invFun, hnl, ↓reduceDIte]
      exact congrArg Option.some (hsig _ _ _ _ (by omega))
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    rcases x with ⟨_ | q, hq⟩ | ⟨r, hr⟩
    · rfl
    · dsimp only [invFun, toFun]
      have hmod : (2 * q + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · dsimp only [invFun]; split_ifs with hrl
      · dsimp only [toFun]
        have hmod : (2 * r) % 2 ≠ 1 := by omega
        simp only [hmod, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · exact congrArg Sum.inr (Fin.ext (by dsimp [toFun]; omega))
  let ψ : V ≃ Fin (l + 1) ⊕ Fin (2 * l + 1) := ⟨toFun, invFun, hleft, hright⟩
  let F' : SimpleGraph (Fin (l + 1) ⊕ Fin (2 * l + 1)) := (spiderEvenLeg l).map ψ.toEmbedding
  refine ⟨F', ⟨Iso.map ψ (spiderEvenLeg l)⟩,
    (Iso.map ψ (spiderEvenLeg l)).connected_iff.mp (isTree_spiderGraph _).connected,
    fun u v hadj ↦ ?_⟩
  obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
  have hside : ∀ {x y : V}, (spiderEvenLeg l).Adj x y → (toFun x).isLeft ≠ (toFun y).isLeft := by
    intro x y hxy
    rcases x with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases y with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
    · simp at hxy
    · rw [spiderGraph_adj_none_some] at hxy
      have h0 : k₂.1 = 0 := hxy
      dsimp only [toFun]
      have hmod : k₂.1 % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte]; simp
    · dsimp only [toFun]; simp
    · rw [spiderGraph_adj_some_none] at hxy
      have h0 : k₁.1 = 0 := hxy
      dsimp only [toFun]
      have hmod : k₁.1 % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte]; simp
    · rw [spiderGraph_adj_some_some] at hxy
      have hd : k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 := hxy.2
      dsimp only [toFun]
      split_ifs with h1 h2 h3
      · exfalso; omega
      · simp
      · simp
      · exfalso; omega
    · rw [spiderGraph_adj_some_some] at hxy; have h0 := congrArg Fin.val hxy.1; dsimp at h0; omega
    · dsimp only [toFun]; simp
    · rw [spiderGraph_adj_some_some] at hxy; have h0 := congrArg Fin.val hxy.1; dsimp at h0; omega
    · rw [spiderGraph_adj_some_some] at hxy
      have h1 : k₁.1 < 1 := k₁.isLt
      have h2 : k₂.1 < 1 := k₂.isLt
      have hd : k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 := hxy.2
      omega
  have hsb : (ψ a).isLeft ≠ (ψ b).isLeft := hside hab
  rcases h1 : ψ a with _ | _ <;> rcases h2 : ψ b with _ | _ <;> simp [h1, h2] at hsb ⊢

private def caterpillarThreeCommIso (r s t : ℕ) :
    caterpillarThree r s t ≃g caterpillarThree t s r where
  toFun
    | .inl i => .inl i.rev
    | .inr ⟨⟨0, _⟩, k⟩ => .inr ⟨2, k⟩ | .inr ⟨⟨1, _⟩, k⟩ => .inr ⟨1, k⟩
    | .inr ⟨⟨2, _⟩, k⟩ => .inr ⟨0, k⟩ | .inr ⟨⟨_ + 3, hi⟩, _⟩ => absurd hi (by omega)
  invFun
    | .inl i => .inl i.rev
    | .inr ⟨⟨0, _⟩, k⟩ => .inr ⟨2, k⟩ | .inr ⟨⟨1, _⟩, k⟩ => .inr ⟨1, k⟩
    | .inr ⟨⟨2, _⟩, k⟩ => .inr ⟨0, k⟩ | .inr ⟨⟨_ + 3, hi⟩, _⟩ => absurd hi (by omega)
  left_inv | .inl i => by fin_cases i <;> rfl | .inr ⟨i, k⟩ => by fin_cases i <;> rfl
  right_inv | .inl i => by fin_cases i <;> rfl | .inr ⟨i, k⟩ => by fin_cases i <;> rfl
  map_rel_iff' {u v} := by
    change (caterpillarGraph ![t, s, r]).Adj _ _ ↔ (caterpillarGraph ![r, s, t]).Adj u v
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩ <;>
      fin_cases i <;> fin_cases j <;>
      simp [caterpillarGraph_adj_inl_inl, caterpillarGraph_adj_inl_inr,
        caterpillarGraph_adj_inr_inl, caterpillarGraph_adj_inr_inr, pathGraph_adj]

private lemma sum_ite_adj_inl_eq_degree {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (i : Fin a) :
    ∑ j : Fin b, (if G.Adj (.inl i) (.inr j) then (1 : ℕ) else 0) = G.degree (.inl i) := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
  have heq : G.neighborFinset (.inl i) =
      (univ.filter fun j : Fin b ↦ G.Adj (.inl i) (.inr j)).map Function.Embedding.inr := by
    ext x; rcases x with u | j <;> simp only [mem_neighborFinset, Finset.mem_map, mem_filter,
      mem_univ, true_and, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right]
    exact iff_of_false (fun h ↦ by have hcb := h_le h; simp at hcb) id
  rw [heq, Finset.card_map]

private lemma sum_ite_adj_inr_eq_degree {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (j : Fin b) :
    ∑ i : Fin a, (if G.Adj (.inl i) (.inr j) then (1 : ℕ) else 0) = G.degree (.inr j) := by
  classical
  have h := sum_ite_adj_inl_eq_degree (swapSides_le h_le) j
  simp only [degree_swapSides_inl, swapSides_adj_inl_inr] at h
  simpa [adj_comm G] using h

private lemma card_edgeFinset_le_of_forall_degree_le {a b k : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (hdeg : ∀ v : Fin a ⊕ Fin b, G.degree v ≤ k) :
    2 * #G.edgeFinset ≤ k * (a + b) := by
  have h1 := sum_degree_inl_eq_card_edgeFinset h_le
  have h2 := sum_degree_inr_eq_card_edgeFinset h_le
  have hs1 : ∑ i : Fin a, G.degree (.inl i) ≤ a * k :=
    (Finset.sum_le_sum fun _ _ ↦ hdeg _).trans_eq (by simp)
  have hs2 : ∑ j : Fin b, G.degree (.inr j) ≤ b * k :=
    (Finset.sum_le_sum fun _ _ ↦ hdeg _).trans_eq (by simp)
  nlinarith

private lemma two_mul_bipartiteExtremalNumber_le_of_forall {a b x : ℕ} {W : Type*}
    {F : SimpleGraph W}
    (h : ∀ ⦃G : SimpleGraph (Fin a ⊕ Fin b)⦄ [DecidableRel G.Adj],
      G ≤ completeBipartiteGraph (Fin a) (Fin b) → F.Free G → 2 * #G.edgeFinset ≤ x) :
    2 * bipartiteExtremalNumber a b F ≤ x := by
  have h1 : bipartiteExtremalNumber a b F ≤ x / 2 := by
    rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [h h_le h_free])
  omega

end ClassHelpers

/-! ### 2. Theorem 9 (1): Exact `ex_b(a, b, D_{s, t})` and Extremal Uniqueness -/

section Theorem9Part1

private lemma not_adj_of_high_mid {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) {u v : Fin a ⊕ Fin b} (huv : G.Adj u v)
    (hu : 2 * s ≤ G.degree u) : G.degree v ≤ s := by
  classical
  by_contra hgt
  have hdu : t + #{v} ≤ #(G.neighborFinset u) := by
    rw [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  have hdv : s + #{u} ≤ #(G.neighborFinset v) := by
    rw [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hdu
  obtain ⟨xs, hxs_inj, hxs_mem⟩ := exists_inj_mem_sdiff hdv
  exact h_free (doubleStar_isContained h_le huv.symm hxs_inj
    (fun i ↦ (mem_neighborFinset _ _ _).mp (hxs_mem i).1)
    (fun i hi ↦ (hxs_mem i).2 (Finset.mem_singleton.mpr hi)) hys_inj
    (fun j ↦ (mem_neighborFinset _ _ _).mp (hys_mem j).1)
    (fun j hj ↦ (hys_mem j).2 (Finset.mem_singleton.mpr hj)))

private noncomputable def doubleStarWeightL {s a b : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj] (i : Fin a) : ℕ :=
  if 2 * s ≤ G.degree (.inl i) then 0
  else G.degree (.inl i) +
    #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j))

private noncomputable def doubleStarWeightR {s a b : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj] (j : Fin b) : ℕ :=
  if 2 * s ≤ G.degree (.inr j) then 0
  else G.degree (.inr j) +
    #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i) ∧ G.Adj (.inl i) (.inr j))

private lemma doubleStarWeightR_eq_swapSides {s a b : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj]
    [DecidableRel (swapSides G).Adj] (j : Fin b) :
    doubleStarWeightR (s := s) G j = doubleStarWeightL (s := s) (swapSides G) j := by
  classical
  simp only [doubleStarWeightR, doubleStarWeightL, degree_swapSides_inl]
  split_ifs
  · rfl
  · rw [Nat.add_left_cancel_iff]; congr 1; ext i
    simp [degree_swapSides_inr, swapSides_adj_inl_inr, adj_comm G]

private lemma sum_doubleStarWeight_eq_two_mul {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) :
    ∑ i : Fin a, doubleStarWeightL (s := s) G i +
      ∑ j : Fin b, doubleStarWeightR (s := s) G j = 2 * #G.edgeFinset := by
  classical
  let wtL : Fin a → Fin b → ℕ := fun i j ↦ if G.Adj (.inl i) (.inr j) then
    (if 2 * s ≤ G.degree (.inl i) then 0 else if 2 * s ≤ G.degree (.inr j) then 2 else 1) else 0
  let wtR : Fin a → Fin b → ℕ := fun i j ↦ if G.Adj (.inl i) (.inr j) then
    (if 2 * s ≤ G.degree (.inr j) then 0 else if 2 * s ≤ G.degree (.inl i) then 2 else 1) else 0
  have hpt : ∀ i j, wtL i j + wtR i j = if G.Adj (.inl i) (.inr j) then 2 else 0 := fun i j ↦ by
    dsimp only [wtL, wtR]; by_cases hadj : G.Adj (.inl i) (.inr j)
    · simp only [hadj, ↓reduceIte]; by_cases hi : 2 * s ≤ G.degree (.inl i)
      · have hj : ¬ (2 * s ≤ G.degree (.inr j)) := by
          have := not_adj_of_high_mid ht h_le h_free hadj hi; omega
        simp [hi, hj]
      · by_cases hj : 2 * s ≤ G.degree (.inr j) <;> simp [hi, hj]
    · simp [hadj]
  have hsum_L : ∀ i : Fin a, ∑ j : Fin b, wtL i j = doubleStarWeightL (s := s) G i := fun i ↦ by
    dsimp only [wtL, doubleStarWeightL]; split_ifs with hi
    · simp
    · have htL : ∀ j : Fin b, (if G.Adj (.inl i) (.inr j) then
            (if 2 * s ≤ G.degree (.inr j) then 2 else 1) else 0) =
          (if G.Adj (.inl i) (.inr j) then 1 else 0) +
            (if 2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j) then 1 else 0) := fun j ↦ by
        by_cases hadj : G.Adj (.inl i) (.inr j) <;>
          by_cases hj : 2 * s ≤ G.degree (.inr j) <;> simp [hadj, hj]
      simp_rw [htL, Finset.sum_add_distrib, sum_ite_adj_inl_eq_degree h_le i,
        Finset.sum_boole, Nat.cast_id]
  have hsum_R : ∀ j : Fin b, ∑ i : Fin a, wtR i j = doubleStarWeightR (s := s) G j := fun j ↦ by
    dsimp only [wtR, doubleStarWeightR]; split_ifs with hj
    · simp
    · have htR : ∀ i : Fin a, (if G.Adj (.inl i) (.inr j) then
            (if 2 * s ≤ G.degree (.inl i) then 2 else 1) else 0) =
          (if G.Adj (.inl i) (.inr j) then 1 else 0) +
            (if 2 * s ≤ G.degree (.inl i) ∧ G.Adj (.inl i) (.inr j) then 1 else 0) := fun i ↦ by
        by_cases hadj : G.Adj (.inl i) (.inr j) <;>
          by_cases hi : 2 * s ≤ G.degree (.inl i) <;> simp [hadj, hi]
      simp_rw [htR, Finset.sum_add_distrib, sum_ite_adj_inr_eq_degree h_le j,
        Finset.sum_boole, Nat.cast_id]
  calc ∑ i : Fin a, doubleStarWeightL (s := s) G i +
        ∑ j : Fin b, doubleStarWeightR (s := s) G j
      = ∑ i : Fin a, ∑ j : Fin b, wtL i j + ∑ j : Fin b, ∑ i : Fin a, wtR i j := by
          simp_rw [hsum_L, hsum_R]
    _ = ∑ i : Fin a, ∑ j : Fin b, (wtL i j + wtR i j) := by
          rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j i ↦ wtR i j),
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin a, ∑ j : Fin b, (if G.Adj (.inl i) (.inr j) then 2 else 0) := by simp_rw [hpt]
    _ = 2 * ∑ i : Fin a, G.degree (.inl i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sum_ite_adj_inl_eq_degree h_le i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
    _ = 2 * #G.edgeFinset := by rw [sum_degree_inl_eq_card_edgeFinset h_le]

private lemma doubleStarWeightL_le_of_mid {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) {i : Fin a}
    (hlo : s < G.degree (.inl i)) (hhi : G.degree (.inl i) < 2 * s) :
    doubleStarWeightL (s := s) G i ≤ 2 * s - 1 := by
  classical
  dsimp only [doubleStarWeightL]
  have hnh : ¬ (2 * s ≤ G.degree (.inl i)) := by omega
  simp only [hnh, ↓reduceIte]
  have hempty : (univ.filter fun j : Fin b ↦
      2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have := not_adj_of_high_mid ht h_le h_free hj.2.symm hj.1; omega
  rw [hempty, Finset.card_empty, add_zero]; omega

private lemma doubleStarWeightL_le_low {s a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) {i : Fin a}
    (hlo : G.degree (.inl i) ≤ s) :
    doubleStarWeightL (s := s) G i ≤
      s + min s #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)) := by
  classical
  dsimp only [doubleStarWeightL]; split_ifs with hi
  · exact Nat.zero_le _
  · have hsub1 : #(univ.filter fun j : Fin b ↦
        2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j)) ≤ G.degree (.inl i) := by
      rw [← sum_ite_adj_inl_eq_degree h_le i, Finset.sum_boole, Nat.cast_id]
      exact Finset.card_le_card fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2
    have hsub2 : #(univ.filter fun j : Fin b ↦
        2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j)) ≤
        #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)) :=
      Finset.card_le_card fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
    omega

private lemma doubleStarWeightR_le_of_mid {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) {j : Fin b}
    (hlo : s < G.degree (.inr j)) (hhi : G.degree (.inr j) < 2 * s) :
    doubleStarWeightR (s := s) G j ≤ 2 * s - 1 := by
  classical
  rw [doubleStarWeightR_eq_swapSides]
  exact doubleStarWeightL_le_of_mid ht (swapSides_le h_le) ((swapSides_free_iff G _).mpr h_free)
    (by simpa [degree_swapSides_inl] using hlo) (by simpa [degree_swapSides_inl] using hhi)

private lemma doubleStarWeightR_le_low {s a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) {j : Fin b}
    (hlo : G.degree (.inr j) ≤ s) :
    doubleStarWeightR (s := s) G j ≤
      s + min s #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) := by
  classical
  rw [doubleStarWeightR_eq_swapSides]
  have hle := doubleStarWeightL_le_low (s := s) (swapSides_le h_le)
    (by simpa [degree_swapSides_inl] using hlo)
  rwa [show (univ.filter fun i : Fin a ↦ 2 * s ≤ (swapSides G).degree (.inr i)) =
    (univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) by
    ext i; simp [degree_swapSides_inr]] at hle

private lemma sum_weightL_AL_le {s a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    ∑ i ∈ univ.filter (fun i : Fin a ↦ G.degree (.inl i) ≤ s),
      doubleStarWeightL (s := s) G i ≤
      2 * s * #(univ.filter fun i : Fin a ↦ G.degree (.inl i) ≤ s) := by
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  have := doubleStarWeightL_le_low (s := s) h_le (mem_filter.mp hi).2; omega

private lemma sum_weightL_AM_le {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) :
    ∑ i ∈ univ.filter (fun i : Fin a ↦ s < G.degree (.inl i) ∧ G.degree (.inl i) < 2 * s),
      doubleStarWeightL (s := s) G i ≤
      (2 * s - 1) * #(univ.filter fun i : Fin a ↦
        s < G.degree (.inl i) ∧ G.degree (.inl i) < 2 * s) :=
  (Finset.sum_le_sum fun _ hi ↦ doubleStarWeightL_le_of_mid ht h_le h_free
    (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])

private lemma sum_weightR_BM_le {s t a b : ℕ} (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) :
    ∑ j ∈ univ.filter (fun j : Fin b ↦ s < G.degree (.inr j) ∧ G.degree (.inr j) < 2 * s),
      doubleStarWeightR (s := s) G j ≤
      (2 * s - 1) * #(univ.filter fun j : Fin b ↦
        s < G.degree (.inr j) ∧ G.degree (.inr j) < 2 * s) :=
  (Finset.sum_le_sum fun _ hj ↦ doubleStarWeightR_le_of_mid ht h_le h_free
    (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])

private lemma nat_case2_core {s a b E AL M : ℕ} (hs1 : 1 ≤ s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b)
    (hAL : AL ≤ a) (hALM : AL + M ≤ a + b)
    (h2E : 2 * E ≤ 2 * s * AL + (2 * s - 1) * M) :
    E < s * (a + b - 2 * s) := by
  by_contra hge; push Not at hge
  have hpow : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
  have hsa : 2 * s ≤ a := by nlinarith
  have hsub : (a + b - 2 * s) + 2 * s = a + b := Nat.sub_add_cancel (by omega)
  have h2s : (2 * s - 1) + 1 = 2 * s := by omega
  have hM_eq : (2 * s - 1) * M + M = 2 * s * M :=
    calc (2 * s - 1) * M + M = (2 * s - 1 + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * s * M := by rw [h2s]
  have hM_le : M ≤ 4 * s ^ 2 := by nlinarith [Nat.mul_le_mul_left (2 * s) hALM]
  have h1 : (2 * s - 1) * M ≤ (2 * s - 1) * (4 * s ^ 2) := Nat.mul_le_mul_left _ hM_le
  have h2 : (2 * s - 1) * (4 * s ^ 2) + 4 * s ^ 2 = 8 * s ^ 3 :=
    calc (2 * s - 1) * (4 * s ^ 2) + 4 * s ^ 2
        = (2 * s - 1 + 1) * (4 * s ^ 2) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * s * (4 * s ^ 2) := by rw [h2s]
      _ = 8 * s ^ 3 := by ring
  have hAL_mul : 2 * s * AL ≤ 2 * s * a := Nat.mul_le_mul_left _ hAL
  nlinarith

private lemma nat_case1_core {s a b E AH BH AL AM BL BM wAL wAM wBL wBM : ℕ}
    (hs1 : 1 ≤ s) (hsA : s ≤ AH) (hsB : s ≤ BH)
    (hcA : AH + AL + AM = a) (hcB : BH + BL + BM = b)
    (hwAL : wAL ≤ 2 * s * AL) (hwAM : wAM ≤ (2 * s - 1) * AM)
    (hwBL : wBL ≤ 2 * s * BL) (hwBM : wBM ≤ (2 * s - 1) * BM)
    (hsum : wAL + wAM + (wBL + wBM) = 2 * E) :
    E ≤ s * (a + b - 2 * s) ∧
      (E = s * (a + b - 2 * s) →
        AH = s ∧ BH = s ∧ AM = 0 ∧ BM = 0 ∧ wAL = 2 * s * AL ∧ wBL = 2 * s * BL) := by
  have h2s : (2 * s - 1) + 1 = 2 * s := by omega
  have hAM_eq : (2 * s - 1) * AM + AM = 2 * s * AM :=
    calc (2 * s - 1) * AM + AM = (2 * s - 1 + 1) * AM := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * s * AM := by rw [h2s]
  have hBM_eq : (2 * s - 1) * BM + BM = 2 * s * BM :=
    calc (2 * s - 1) * BM + BM = (2 * s - 1 + 1) * BM := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * s * BM := by rw [h2s]
  have hsub : (AL + AM + BL + BM) + (AH - s) + (BH - s) = a + b - 2 * s := by omega
  have hprod := congrArg (2 * s * ·) hsub
  have hmain : 2 * E + AM + BM + 2 * s * (AH - s) + 2 * s * (BH - s) ≤
      2 * s * (a + b - 2 * s) := by nlinarith
  have h2_eq : 2 * s * (a + b - 2 * s) = 2 * (s * (a + b - 2 * s)) := by ring
  refine ⟨by omega, fun hEeq ↦ ?_⟩
  have h2Eeq : 2 * E = 2 * s * (a + b - 2 * s) := by rw [hEeq]; ring
  have hAM0 : AM = 0 := by omega
  have hBM0 : BM = 0 := by omega
  have hAH0 : AH - s = 0 :=
    (mul_eq_zero.mp (by omega : 2 * s * (AH - s) = 0)).resolve_left (by omega)
  have hBH0 : BH - s = 0 :=
    (mul_eq_zero.mp (by omega : 2 * s * (BH - s) = 0)).resolve_left (by omega)
  rw [hAM0, mul_zero] at hwAM; rw [hBM0, mul_zero] at hwBM
  have : AL + BL = a + b - 2 * s := by omega
  have : wAL + wBL = 2 * s * AL + 2 * s * BL := by nlinarith
  exact ⟨by omega, by omega, hAM0, hBM0, by omega, by omega⟩

private lemma partition_three_deg {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (s : ℕ) (hs1 : 1 ≤ s) :
    let H := univ.filter fun x ↦ 2 * s ≤ d x
    let L := univ.filter fun x ↦ d x ≤ s
    let M := univ.filter fun x ↦ s < d x ∧ d x < 2 * s
    H ∪ L ∪ M = univ ∧ Disjoint L M ∧ Disjoint H (L ∪ M) ∧
      #H + #L + #M = Fintype.card α := by
  intro H L M
  have hpart : H ∪ L ∪ M = univ := by
    ext x; simp only [H, L, M, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hd1 : Disjoint L M := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [L, M, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hd2 : Disjoint H (L ∪ M) := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [H, L, M, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hcard : #H + #L + #M = Fintype.card α := by
    have := congrArg Finset.card hpart
    rw [Finset.union_assoc, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, card_univ] at this
    omega
  exact ⟨hpart, hd1, hd2, hcard⟩

private lemma sum_split_three {α : Type*} [Fintype α]
    (d w : α → ℕ) (s : ℕ) (hs1 : 1 ≤ s) (hwH : ∀ x, 2 * s ≤ d x → w x = 0) :
    let L := univ.filter fun x ↦ d x ≤ s
    let M := univ.filter fun x ↦ s < d x ∧ d x < 2 * s
    ∑ x : α, w x = ∑ x ∈ L, w x + ∑ x ∈ M, w x := by
  classical
  intro L M
  obtain ⟨hpart, hd1, hd2, _⟩ := partition_three_deg d s hs1
  have hz : ∑ x ∈ (univ.filter fun x ↦ 2 * s ≤ d x), w x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ hwH x (mem_filter.mp hx).2
  conv_lhs => rw [← hpart, Finset.union_assoc, Finset.sum_union hd2,
    Finset.sum_union hd1, hz, zero_add]

private lemma card_lt_of_left_high_lt {s t a b : ℕ} (ht : t < 2 * s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G)
    (hAH : #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) < s) :
    #G.edgeFinset < s * (a + b - 2 * s) := by
  classical
  have hs1 : 1 ≤ s := by omega
  obtain ⟨_, _, _, hcA⟩ := partition_three_deg (fun i : Fin a ↦ G.degree (.inl i)) s hs1
  obtain ⟨_, _, _, hcB⟩ := partition_three_deg (fun j : Fin b ↦ G.degree (.inr j)) s hs1
  rw [Fintype.card_fin] at hcA hcB
  have hsL := sum_split_three (fun i : Fin a ↦ G.degree (.inl i))
    (doubleStarWeightL (s := s) G) s hs1 fun i hi ↦ by simp [doubleStarWeightL, hi]
  have hsR := sum_split_three (fun j : Fin b ↦ G.degree (.inr j))
    (doubleStarWeightR (s := s) G) s hs1 fun j hj ↦ by simp [doubleStarWeightR, hj]
  have hw_tot := sum_doubleStarWeight_eq_two_mul ht h_le h_free
  set AL := univ.filter fun i : Fin a ↦ G.degree (.inl i) ≤ s
  set AM := univ.filter fun i : Fin a ↦ s < G.degree (.inl i) ∧ G.degree (.inl i) < 2 * s
  set BL := univ.filter fun j : Fin b ↦ G.degree (.inr j) ≤ s
  set BM := univ.filter fun j : Fin b ↦ s < G.degree (.inr j) ∧ G.degree (.inr j) < 2 * s
  have hAL_le := sum_weightL_AL_le (s := s) h_le
  have hAM_le := sum_weightL_AM_le ht h_le h_free
  have hBM_le := sum_weightR_BM_le ht h_le h_free
  have hBL_le : ∑ j ∈ BL, doubleStarWeightR (s := s) G j ≤ (2 * s - 1) * #BL := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
    have := doubleStarWeightR_le_low (s := s) h_le (mem_filter.mp hj).2
    have : #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) < s := hAH; omega
  change ∑ i ∈ AL, doubleStarWeightL (s := s) G i ≤ 2 * s * #AL at hAL_le
  change ∑ i ∈ AM, doubleStarWeightL (s := s) G i ≤ (2 * s - 1) * #AM at hAM_le
  change ∑ j ∈ BM, doubleStarWeightR (s := s) G j ≤ (2 * s - 1) * #BM at hBM_le
  dsimp only at hsL hsR
  have h2E : 2 * #G.edgeFinset ≤ 2 * s * #AL + (2 * s - 1) * (#AM + #BL + #BM) := by
    calc 2 * #G.edgeFinset
        = ∑ i, doubleStarWeightL (s := s) G i + ∑ j, doubleStarWeightR (s := s) G j := hw_tot.symm
      _ = (∑ i ∈ AL, doubleStarWeightL (s := s) G i + ∑ i ∈ AM, doubleStarWeightL (s := s) G i) +
            (∑ j ∈ BL, doubleStarWeightR (s := s) G j +
              ∑ j ∈ BM, doubleStarWeightR (s := s) G j) := by rw [hsL, hsR]
      _ ≤ 2 * s * #AL + (2 * s - 1) * #AM + ((2 * s - 1) * #BL + (2 * s - 1) * #BM) := by gcongr
      _ = 2 * s * #AL + (2 * s - 1) * (#AM + #BL + #BM) := by ring
  exact nat_case2_core hs1 ha hb (by omega) (by omega) h2E

private lemma doubleStar_case_high_ge {s t a b : ℕ} (hs1 : 1 ≤ s) (ht : t < 2 * s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G)
    (hAH : s ≤ #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)))
    (hBH : s ≤ #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j))) :
    #G.edgeFinset ≤ s * (a + b - 2 * s) ∧
      (#G.edgeFinset = s * (a + b - 2 * s) →
        #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) = s ∧
        #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)) = s ∧
        (univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) ∪
          (univ.filter fun i : Fin a ↦ G.degree (.inl i) ≤ s) = univ ∧
        (univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)) ∪
          (univ.filter fun j : Fin b ↦ G.degree (.inr j) ≤ s) = univ ∧
        (∀ i : Fin a, G.degree (.inl i) ≤ s → doubleStarWeightL (s := s) G i = 2 * s) ∧
        (∀ j : Fin b, G.degree (.inr j) ≤ s → doubleStarWeightR (s := s) G j = 2 * s)) := by
  classical
  obtain ⟨hpA, _, _, hcA⟩ := partition_three_deg (fun i : Fin a ↦ G.degree (.inl i)) s hs1
  obtain ⟨hpB, _, _, hcB⟩ := partition_three_deg (fun j : Fin b ↦ G.degree (.inr j)) s hs1
  rw [Fintype.card_fin] at hcA hcB
  have hsL := sum_split_three (fun i : Fin a ↦ G.degree (.inl i))
    (doubleStarWeightL (s := s) G) s hs1 fun i hi ↦ by simp [doubleStarWeightL, hi]
  have hsR := sum_split_three (fun j : Fin b ↦ G.degree (.inr j))
    (doubleStarWeightR (s := s) G) s hs1 fun j hj ↦ by simp [doubleStarWeightR, hj]
  have hw_tot := sum_doubleStarWeight_eq_two_mul ht h_le h_free
  set AH := univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)
  set AL := univ.filter fun i : Fin a ↦ G.degree (.inl i) ≤ s
  set AM := univ.filter fun i : Fin a ↦ s < G.degree (.inl i) ∧ G.degree (.inl i) < 2 * s
  set BH := univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)
  set BL := univ.filter fun j : Fin b ↦ G.degree (.inr j) ≤ s
  set BM := univ.filter fun j : Fin b ↦ s < G.degree (.inr j) ∧ G.degree (.inr j) < 2 * s
  have hAL_le := sum_weightL_AL_le (s := s) h_le
  have hAM_le := sum_weightL_AM_le ht h_le h_free
  have hBM_le := sum_weightR_BM_le ht h_le h_free
  have hBL_le : ∑ j ∈ BL, doubleStarWeightR (s := s) G j ≤ 2 * s * #BL := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
    have := doubleStarWeightR_le_low (s := s) h_le (mem_filter.mp hj).2; omega
  change ∑ i ∈ AL, doubleStarWeightL (s := s) G i ≤ 2 * s * #AL at hAL_le
  change ∑ i ∈ AM, doubleStarWeightL (s := s) G i ≤ (2 * s - 1) * #AM at hAM_le
  change ∑ j ∈ BM, doubleStarWeightR (s := s) G j ≤ (2 * s - 1) * #BM at hBM_le
  dsimp only at hsL hsR
  have hcore := nat_case1_core (E := #G.edgeFinset) hs1 hAH hBH hcA hcB
    hAL_le hAM_le hBL_le hBM_le (by linarith)
  refine ⟨hcore.1, fun hEeq ↦ ?_⟩
  obtain ⟨hAH_eq, hBH_eq, hAM0, hBM0, hwAL_eq, hwBL_eq⟩ := hcore.2 hEeq
  have hpA' : AH ∪ AL = univ := by simpa [Finset.card_eq_zero.mp hAM0] using hpA
  have hpB' : BH ∪ BL = univ := by simpa [Finset.card_eq_zero.mp hBM0] using hpB
  have hwL : ∀ i ∈ AL, doubleStarWeightL (s := s) G i = 2 * s := by
    rw [← show ∑ _ ∈ AL, (2 * s) = 2 * s * #AL by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]] at hwAL_eq
    exact (Finset.sum_eq_sum_iff_of_le fun i hi ↦ by
      have := doubleStarWeightL_le_low (s := s) h_le (mem_filter.mp hi).2; omega).mp hwAL_eq
  have hwR : ∀ j ∈ BL, doubleStarWeightR (s := s) G j = 2 * s := by
    rw [← show ∑ _ ∈ BL, (2 * s) = 2 * s * #BL by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]] at hwBL_eq
    exact (Finset.sum_eq_sum_iff_of_le fun j hj ↦ by
      have := doubleStarWeightR_le_low (s := s) h_le (mem_filter.mp hj).2; omega).mp hwBL_eq
  exact ⟨hAH_eq, hBH_eq, hpA', hpB', fun i hi ↦ hwL i (mem_filter.mpr ⟨mem_univ _, hi⟩),
    fun j hj ↦ hwR j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

private lemma card_le_of_doubleStar_free {s t a b : ℕ} (ht : t < 2 * s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G) :
    #G.edgeFinset ≤ s * (a + b - 2 * s) := by
  classical
  by_cases hA : #(univ.filter fun i : Fin a ↦ 2 * s ≤ G.degree (.inl i)) < s
  · exact Nat.le_of_lt (card_lt_of_left_high_lt ht ha hb h_le h_free hA)
  · by_cases hB : #(univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j)) < s
    · let G' := swapSides G
      have hBH_eq : #(univ.filter fun j : Fin b ↦ 2 * s ≤ G'.degree (.inl j)) < s := by
        simpa [G', degree_swapSides_inl] using hB
      have hlt := card_lt_of_left_high_lt ht hb ha (swapSides_le h_le)
        ((swapSides_free_iff G _).mpr h_free) hBH_eq
      rw [card_edgeFinset_swapSides, add_comm b a] at hlt
      exact Nat.le_of_lt hlt
    · push Not at hA hB
      exact (doubleStar_case_high_ge (by omega) ht h_le h_free hA hB).1

/-- **Theorem 9 (1), value**: For `s ≤ t < 2 * s` and
`4 * (s + 1) ^ 3 ≤ a, b`, `ex_b(a, b, D_{s,t}) = s * (a + b - 2 * s)`. -/
theorem bipartiteExtremalNumber_doubleStar_of_lt_two_mul {s t a b : ℕ}
    (hs : s ≤ t) (ht : t < 2 * s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b) :
    bipartiteExtremalNumber a b (doubleStar s t) = s * (a + b - 2 * s) := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free; rw [Fintype.card_fin, Fintype.card_fin]
    exact card_le_of_doubleStar_free ht ha hb h_le h_free
  · obtain ⟨F', he, hconn, hF'⟩ := doubleStar_iso_bipartite s t
    have hpow : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
    have hsa : s ≤ a := by nlinarith
    have hsb : s ≤ b := by nlinarith
    have hge := bipartiteExtremalNumber_ge_of_smallerPart he hconn hF'
      (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ t + 1)
      (by omega : s + 1 - 1 ≤ a) (by omega : s + 1 - 1 ≤ b)
    rwa [show s + 1 - 1 = s by omega,
      show a - s + (b - s) = a + b - 2 * s by omega] at hge

private noncomputable def equivFinPartition {n s : ℕ} (S : Finset (Fin n)) (hS : #S = s)
    (hsn : s ≤ n) : Fin n ≃ Fin n := by
  classical
  let Sc := univ \ S
  have hSc : #Sc = n - s := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    rw [card_univ, Fintype.card_fin, hS] at h; exact h
  let e1 : S ≃ Fin s := Finset.equivFinOfCardEq hS
  let e2 : Sc ≃ Fin (n - s) := Finset.equivFinOfCardEq hSc
  let toFun : Fin n → Fin n := fun x ↦
    if hx : x ∈ S then ⟨(e1 ⟨x, hx⟩).1, Nat.lt_of_lt_of_le (e1 ⟨x, hx⟩).isLt hsn⟩
    else ⟨s + (e2 ⟨x, Finset.mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1, by
      have := (e2 ⟨x, Finset.mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).isLt; omega⟩
  let invFun : Fin n → Fin n := fun k ↦
    if hk : k.1 < s then (e1.symm ⟨k.1, hk⟩).1
    else (e2.symm ⟨k.1 - s, by have := k.isLt; omega⟩).1
  refine ⟨toFun, invFun, fun x ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [toFun, invFun]; split_ifs with hx hlt1 hlt2
    · simp
    · exfalso; dsimp only at hlt1; have := (e1 ⟨x, hx⟩).isLt; omega
    · exfalso; dsimp only at hlt2; omega
    · have hx' : x ∈ Sc := Finset.mem_sdiff.mpr ⟨mem_univ _, hx⟩
      have hlt : s + (e2 ⟨x, hx'⟩).1 - s < n - s := by have := (e2 ⟨x, hx'⟩).isLt; omega
      have hfin : (⟨s + (e2 ⟨x, hx'⟩).1 - s, hlt⟩ : Fin (n - s)) = e2 ⟨x, hx'⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin, Equiv.symm_apply_apply]
  · dsimp only [toFun, invFun]; split_ifs with hk hmem1 hmem2
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (Equiv.apply_symm_apply e1 ⟨k.1, hk⟩))
    · exfalso; exact hmem1 (e1.symm ⟨k.1, hk⟩).2
    · exfalso; have hsc := (e2.symm ⟨k.1 - s, by have := k.isLt; omega⟩).2
      rw [Finset.mem_sdiff] at hsc; exact hsc.2 hmem2
    · have hsub : (e2 ⟨(e2.symm ⟨k.1 - s, by have := k.isLt; omega⟩).1,
          Finset.mem_sdiff.mpr ⟨mem_univ _, hmem2⟩⟩).1 = k.1 - s :=
        congrArg Fin.val (Equiv.apply_symm_apply e2 ⟨k.1 - s, by have := k.isLt; omega⟩)
      exact Fin.ext (by dsimp only; omega)

private lemma equivFinPartition_lt_iff {n s : ℕ} {S : Finset (Fin n)} {hS : #S = s}
    {hsn : s ≤ n} (x : Fin n) :
    (equivFinPartition S hS hsn x).1 < s ↔ x ∈ S := by
  dsimp only [equivFinPartition, Equiv.coe_fn_mk]; split_ifs with hx
  · exact iff_of_true (Finset.equivFinOfCardEq hS ⟨x, hx⟩).isLt hx
  · exact iff_of_false (by dsimp only; omega) hx

private lemma adj_of_weightL_eq {s a b : ℕ} (hs1 : 1 ≤ s)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {BH : Finset (Fin b)}
    (hBH_def : BH = univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j))
    (hBH_eq : #BH = s) {i : Fin a} (hdeg : G.degree (.inl i) ≤ s)
    (hwi : doubleStarWeightL (s := s) G i = 2 * s) :
    ∀ j : Fin b, G.Adj (.inl i) (.inr j) ↔ j ∈ BH := by
  classical
  dsimp only [doubleStarWeightL] at hwi
  have hnotH : ¬ (2 * s ≤ G.degree (.inl i)) := by omega
  simp only [hnotH, ↓reduceIte] at hwi
  let F_i := univ.filter fun j : Fin b ↦ 2 * s ≤ G.degree (.inr j) ∧ G.Adj (.inl i) (.inr j)
  have hF_le_deg : #F_i ≤ G.degree (.inl i) := by
    rw [← sum_ite_adj_inl_eq_degree h_le i, Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card fun y hy ↦ by
      simp only [F_i, mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2
  have hF_le_BH : #F_i ≤ #BH := by
    rw [hBH_def]; exact Finset.card_le_card fun y hy ↦ by
      simp only [F_i, mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1
  have hF_eq : #F_i = s := by change G.degree (.inl i) + #F_i = 2 * s at hwi; omega
  have hdeg_eq : G.degree (.inl i) = s := by change G.degree (.inl i) + #F_i = 2 * s at hwi; omega
  have hF_eq_BH : F_i = BH := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      rw [hBH_def]; simp only [F_i, mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1)
    (by omega)
  let N_i := univ.filter fun j : Fin b ↦ G.Adj (.inl i) (.inr j)
  have hN_card : #N_i = s := by
    rw [← sum_ite_adj_inl_eq_degree h_le i, Finset.sum_boole, Nat.cast_id] at hdeg_eq; exact hdeg_eq
  have hF_eq_N : F_i = N_i := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by simp only [F_i, N_i, mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2)
    (by omega)
  intro j; have hj_iff : j ∈ N_i ↔ j ∈ BH := by rw [← hF_eq_N, ← hF_eq_BH]
  simpa [N_i] using hj_iff

/-- **Theorem 9 (1), uniqueness**: For `s ≤ t < 2 * s` and
`4 * (s + 1) ^ 3 ≤ a, b`, any `(doubleStar s t)`-free spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)` with `s * (a + b - 2 * s)` edges is isomorphic to
`twoCompleteBipartiteGraph s a b`. -/
theorem extremal_doubleStar_of_lt_two_mul_iso {s t a b : ℕ}
    (hs : s ≤ t) (ht : t < 2 * s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : (doubleStar s t).Free G)
    (hedges : #G.edgeFinset = s * (a + b - 2 * s)) :
    Nonempty (G ≃g twoCompleteBipartiteGraph s a b) := by
  classical
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by
    have hlt := hs.trans_lt ht; rw [h0, mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  let AH : Finset (Fin a) := univ.filter fun i ↦ 2 * s ≤ G.degree (.inl i)
  let AL : Finset (Fin a) := univ.filter fun i ↦ G.degree (.inl i) ≤ s
  let BH : Finset (Fin b) := univ.filter fun j ↦ 2 * s ≤ G.degree (.inr j)
  let BL : Finset (Fin b) := univ.filter fun j ↦ G.degree (.inr j) ≤ s
  have hAH_ge : s ≤ #AH := by
    by_contra hlt; push Not at hlt
    have := card_lt_of_left_high_lt ht ha hb h_le h_free hlt; omega
  have hBH_ge : s ≤ #BH := by
    by_contra hlt; push Not at hlt
    let G' := swapSides G
    have hBH_eq : #(univ.filter fun j : Fin b ↦ 2 * s ≤ G'.degree (.inl j)) < s := by
      simpa [G', BH, degree_swapSides_inl] using hlt
    have h1 := card_lt_of_left_high_lt ht hb ha (swapSides_le h_le)
      ((swapSides_free_iff G _).mpr h_free) hBH_eq
    rw [card_edgeFinset_swapSides, add_comm b a] at h1; omega
  obtain ⟨hAH_eq, hBH_eq, hpartA, hpartB, hwL_eq, hwR_eq⟩ :=
    (doubleStar_case_high_ge hs1 ht h_le h_free hAH_ge hBH_ge).2 hedges
  have hAL_adj : ∀ i ∈ AL, ∀ j : Fin b, G.Adj (.inl i) (.inr j) ↔ j ∈ BH := fun i hi ↦
    adj_of_weightL_eq hs1 h_le rfl hBH_eq (mem_filter.mp hi).2 (hwL_eq i (mem_filter.mp hi).2)
  have hBL_adj : ∀ j ∈ BL, ∀ i : Fin a, G.Adj (.inl i) (.inr j) ↔ i ∈ AH := fun j hj i ↦ by
    let G' := swapSides G
    have hAH'_eq : #(univ.filter fun x : Fin a ↦ 2 * s ≤ G'.degree (.inr x)) = s := by
      rwa [show (univ.filter fun x : Fin a ↦ 2 * s ≤ G'.degree (.inr x)) = AH by
        ext x; simp [G', AH, degree_swapSides_inr]]
    have hres := adj_of_weightL_eq hs1 (swapSides_le h_le) rfl hAH'_eq
      (by rw [degree_swapSides_inl]; exact (mem_filter.mp hj).2)
      ((doubleStarWeightR_eq_swapSides (s := s) G j).symm.trans
        (hwR_eq j (mem_filter.mp hj).2)) i
    simpa [G', AH, swapSides_adj_inl_inr, adj_comm G, degree_swapSides_inr] using hres
  have hpow : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
  have hsa : s ≤ a := by nlinarith
  have hsb : s ≤ b := by nlinarith
  refine ⟨⟨Equiv.sumCongr (equivFinPartition AH hAH_eq hsa)
    (equivFinPartition BH hBH_eq hsb), fun {u v} ↦ ?_⟩⟩
  have hi_not : ∀ i ∈ AL, i ∉ AH := fun i hiL hiH ↦ by
    have := (mem_filter.mp hiH).2; have := (mem_filter.mp hiL).2; omega
  have hj_not : ∀ j ∈ BL, j ∉ BH := fun j hjL hjH ↦ by
    have := (mem_filter.mp hjH).2; have := (mem_filter.mp hjL).2; omega
  have hadj_iff : ∀ (i : Fin a) (j : Fin b),
      G.Adj (.inl i) (.inr j) ↔ (i ∈ AH ∧ j ∉ BH) ∨ (i ∉ AH ∧ j ∈ BH) := fun i j ↦ by
    have hi_part : i ∈ AH ∨ i ∈ AL := by rw [← Finset.mem_union, hpartA]; exact mem_univ i
    have hj_part : j ∈ BH ∨ j ∈ BL := by rw [← Finset.mem_union, hpartB]; exact mem_univ j
    rcases hi_part with hiH | hiL <;> rcases hj_part with hjH | hjL
    · have hno : ¬ G.Adj (.inl i) (.inr j) := fun hadj ↦ by
        have := not_adj_of_high_mid ht h_le h_free hadj (mem_filter.mp hiH).2
        have := (mem_filter.mp hjH).2; omega
      simp [hiH, hjH, hno]
    · rw [hBL_adj j hjL i]; simp [hiH, hj_not j hjL]
    · rw [hAL_adj i hiL j]; simp [hi_not i hiL, hjH]
    · rw [hAL_adj i hiL j]; simp [hi_not i hiL, hj_not j hjL]
  rcases u with i | j <;> rcases v with i' | j'
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, twoCompleteBipartiteGraph_adj_inl_inl, false_iff]
    exact fun h ↦ by have hcb := h_le h; simp at hcb
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      twoCompleteBipartiteGraph_adj_inl_inr]
    rw [hadj_iff i j', ← equivFinPartition_lt_iff (hS := hAH_eq) (hsn := hsa) i,
      ← equivFinPartition_lt_iff (hS := hBH_eq) (hsn := hsb) j']
    simp only [not_lt]; tauto
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
      twoCompleteBipartiteGraph_adj_inr_inl]
    rw [adj_comm G, hadj_iff i' j, ← equivFinPartition_lt_iff (hS := hAH_eq) (hsn := hsa) i',
      ← equivFinPartition_lt_iff (hS := hBH_eq) (hsn := hsb) j]
    simp only [not_lt]; tauto
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, twoCompleteBipartiteGraph_adj_inr_inr, false_iff]
    exact fun h ↦ by have hcb := h_le h; simp at hcb

end Theorem9Part1

/-! ### 3. Theorem 9 (2): Disproof at `s = 1` and Sharp Connected Repair (`2 ≤ s`) -/

section Theorem9Part2

/-- **Case-1 disproof of Theorem 9 (2)**: at `s = t = 1` and `a = b = 32`,
`D_{1,1} ≃g P_4`, so no connected spanning `D_{1,1}`-free subgraph of `K_{32, 32}` exists and
`ex_{b,c}(32, 32, D_{1,1}) = 0 ≠ 61`. -/
theorem not_bipartiteConnectedExtremalNumber_doubleStar_one_one_eq :
    bipartiteConnectedExtremalNumber 32 32 (doubleStar 1 1) ≠
      1 * (32 + 32 - 2 * 1) - 1 := by
  obtain ⟨e⟩ := doubleStar_one_one_iso_pathGraph_four
  rw [bipartiteConnectedExtremalNumber_congr rfl rfl e]
  have hzero : bipartiteConnectedExtremalNumber 32 32 (pathGraph 4) = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.not_lt.mp fun hpos ↦ ?_)
    rw [pos_bipartiteConnectedExtremalNumber_iff (by decide)] at hpos
    obtain ⟨G, h_le, h_conn, h_free⟩ := hpos
    have h_iso : ∀ w : Fin 4, 0 < (pathGraph 4).degree w := by decide
    have hexcl : IsExcludedConnectedBipartite (pathGraph 4) :=
      Or.inr (Or.inl ⟨SimpleGraph.Iso.refl⟩)
    exact h_free (isContained_of_isExcludedConnectedBipartite h_iso hexcl (by decide) h_le h_conn)
  rw [hzero]; decide

private def twoCompleteBipartiteConnAdj (s i j : ℕ) : Prop :=
  ((i < s ∧ s ≤ j) ∧ ¬ (i = 0 ∧ j = s)) ∨
  ((s ≤ i ∧ j < s) ∧ ¬ (i = s ∧ j = 0)) ∨ (i = s ∧ j = s)

private instance instDecidableTwoCompleteBipartiteConnAdj (s i j : ℕ) :
    Decidable (twoCompleteBipartiteConnAdj s i j) :=
  inferInstanceAs (Decidable (
    ((i < s ∧ s ≤ j) ∧ ¬ (i = 0 ∧ j = s)) ∨
    ((s ≤ i ∧ j < s) ∧ ¬ (i = s ∧ j = 0)) ∨ (i = s ∧ j = s)))

private def twoCompleteBipartiteGraphConn (s a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj
    | .inl i, .inr j => twoCompleteBipartiteConnAdj s i.1 j.1
    | .inr j, .inl i => twoCompleteBipartiteConnAdj s i.1 j.1
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

private lemma twoCompleteBipartiteGraphConn_adj_inl_inr (s a b : ℕ) (i : Fin a) (j : Fin b) :
    (twoCompleteBipartiteGraphConn s a b).Adj (.inl i) (.inr j) ↔
      twoCompleteBipartiteConnAdj s i.1 j.1 := Iff.rfl

private lemma twoCompleteBipartiteGraphConn_adj_inr_inl (s a b : ℕ) (j : Fin b) (i : Fin a) :
    (twoCompleteBipartiteGraphConn s a b).Adj (.inr j) (.inl i) ↔
      twoCompleteBipartiteConnAdj s i.1 j.1 := Iff.rfl

private instance instDecidableRelTwoCompleteBipartiteGraphConnAdj (s a b : ℕ) :
    DecidableRel (twoCompleteBipartiteGraphConn s a b).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (twoCompleteBipartiteConnAdj s i.1 j.1))
  | .inr j, .inl i => inferInstanceAs (Decidable (twoCompleteBipartiteConnAdj s i.1 j.1))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

private lemma twoCompleteBipartiteGraphConn_le (s a b : ℕ) :
    twoCompleteBipartiteGraphConn s a b ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  intro u v hadj
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [twoCompleteBipartiteGraphConn] at hadj ⊢

private lemma swapSides_twoCompleteBipartiteGraphConn (s a b : ℕ) :
    swapSides (twoCompleteBipartiteGraphConn s a b) = twoCompleteBipartiteGraphConn s b a := by
  have hle := swapSides_le (twoCompleteBipartiteGraphConn_le s a b)
  ext u v; rcases u with j | i <;> rcases v with j' | i'
  · exact iff_of_false (fun h ↦ by have := hle h; simp at this)
      (by simp [twoCompleteBipartiteGraphConn])
  · simp only [swapSides_adj_inl_inr, twoCompleteBipartiteGraphConn_adj_inr_inl,
      twoCompleteBipartiteGraphConn_adj_inl_inr, twoCompleteBipartiteConnAdj]; tauto
  · simp only [swapSides_adj_inr_inl, twoCompleteBipartiteGraphConn_adj_inl_inr,
      twoCompleteBipartiteGraphConn_adj_inr_inl, twoCompleteBipartiteConnAdj]; tauto
  · exact iff_of_false (fun h ↦ by have := hle h; simp at this)
      (by simp [twoCompleteBipartiteGraphConn])

private lemma twoCompleteBipartiteGraphConn_connected {s a b : ℕ}
    (hs2 : 2 ≤ s) (hsa : s + 2 ≤ a) (hsb : s + 2 ≤ b) :
    (twoCompleteBipartiteGraphConn s a b).Connected := by
  let is : Fin a := ⟨s, by omega⟩; let js : Fin b := ⟨s, by omega⟩
  let i1 : Fin a := ⟨1, by omega⟩; let j1 : Fin b := ⟨1, by omega⟩
  let is1 : Fin a := ⟨s + 1, by omega⟩; let js1 : Fin b := ⟨s + 1, by omega⟩
  have hhub : (twoCompleteBipartiteGraphConn s a b).Adj (.inl is) (.inr js) :=
    Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hi1_js : (twoCompleteBipartiteGraphConn s a b).Adj (.inl i1) (.inr js) :=
    Or.inl ⟨⟨by dsimp [i1]; omega, by dsimp [js]; omega⟩, by dsimp [i1]; omega⟩
  have his_j1 : (twoCompleteBipartiteGraphConn s a b).Adj (.inl is) (.inr j1) :=
    Or.inr (Or.inl ⟨⟨by dsimp [is]; omega, by dsimp [j1]; omega⟩, by dsimp [j1]; omega⟩)
  have hreach_inl : ∀ i : Fin a,
      (twoCompleteBipartiteGraphConn s a b).Reachable (.inl i) (.inl is) := fun i ↦ by
    by_cases his_lt : i.1 < s
    · have h1 : (twoCompleteBipartiteGraphConn s a b).Adj (.inl i) (.inr js1) :=
        Or.inl ⟨⟨his_lt, by dsimp [js1]; omega⟩, by dsimp [js1]; omega⟩
      have h2 : (twoCompleteBipartiteGraphConn s a b).Adj (.inl i1) (.inr js1) :=
        Or.inl ⟨⟨by dsimp [i1]; omega, by dsimp [js1]; omega⟩, by dsimp [i1]; omega⟩
      exact h1.reachable.trans (h2.symm.reachable.trans
        (hi1_js.reachable.trans hhub.symm.reachable))
    · by_cases hi_eq : i.1 = s
      · exact (Fin.ext hi_eq : i = is) ▸ Reachable.refl _
      · exact (show (twoCompleteBipartiteGraphConn s a b).Adj (.inl i) (.inr j1) from
          Or.inr (Or.inl ⟨⟨by omega, by dsimp [j1]; omega⟩, by omega⟩)).reachable.trans
          his_j1.symm.reachable
  have hreach_inr : ∀ j : Fin b,
      (twoCompleteBipartiteGraphConn s a b).Reachable (.inr j) (.inl is) := fun j ↦ by
    by_cases hjs_lt : j.1 < s
    · exact (show (twoCompleteBipartiteGraphConn s a b).Adj (.inr j) (.inl is1) from
        Or.inr (Or.inl ⟨⟨by dsimp [is1]; omega, hjs_lt⟩, by dsimp [is1]; omega⟩)).reachable.trans
        (hreach_inl is1)
    · by_cases hj_eq : j.1 = s
      · exact (Fin.ext hj_eq : j = js) ▸ hhub.symm.reachable
      · exact (show (twoCompleteBipartiteGraphConn s a b).Adj (.inr j) (.inl i1) from
          Or.inl ⟨⟨by dsimp [i1]; omega, by omega⟩, by dsimp [i1]; omega⟩).reachable.trans
          (hreach_inl i1)
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl is⟩
  refine Connected.mk fun u v ↦ ?_
  have hr : ∀ w, (twoCompleteBipartiteGraphConn s a b).Reachable w (.inl is)
    | .inl i => hreach_inl i | .inr j => hreach_inr j
  exact (hr u).trans (hr v).symm

private lemma degree_twoCompleteBipartiteGraphConn_inl_le {s a b : ℕ}
    (hs2 : 2 ≤ s) (hsb : s + 2 ≤ b) {i : Fin a} (hi : s ≤ i.1) :
    (twoCompleteBipartiteGraphConn s a b).degree (.inl i) ≤ s := by
  classical
  rw [← sum_ite_adj_inl_eq_degree (twoCompleteBipartiteGraphConn_le s a b) i,
    Finset.sum_boole, Nat.cast_id]
  let g : Fin s → Fin b := fun r ↦
    if i.1 = s ∧ r.1 = 0 then ⟨s, by omega⟩ else ⟨r.1, by have := r.isLt; omega⟩
  have hsub : (univ.filter fun j : Fin b ↦
      (twoCompleteBipartiteGraphConn s a b).Adj (.inl i) (.inr j)) ⊆ univ.image g := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, twoCompleteBipartiteGraphConn_adj_inl_inr] at hj
    rw [Finset.mem_image]
    by_cases hij : i.1 = s ∧ j.1 = s
    · refine ⟨⟨0, by omega⟩, mem_univ _, ?_⟩; ext; simp [g, hij.1, hij.2]
    · have hj_lt : j.1 < s := by
        rcases hj with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨_, _⟩ <;> omega
      have hj0 : i.1 = s → j.1 ≠ 0 := fun his h0 ↦ by
        rcases hj with ⟨⟨_, _⟩, _⟩ | ⟨_, hne⟩ | ⟨_, _⟩ <;> [omega; exact hne ⟨his, h0⟩; omega]
      refine ⟨⟨j.1, hj_lt⟩, mem_univ _, ?_⟩
      ext; dsimp only [g]; split_ifs with hcond
      · exact False.elim (hj0 hcond.1 hcond.2)
      · rfl
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

private lemma degree_twoCompleteBipartiteGraphConn_inr_le {s a b : ℕ}
    (hs2 : 2 ≤ s) (hsa : s + 2 ≤ a) {j : Fin b} (hj : s ≤ j.1) :
    (twoCompleteBipartiteGraphConn s a b).degree (.inr j) ≤ s := by
  classical
  rw [← degree_swapSides_inl (twoCompleteBipartiteGraphConn s a b) j]
  have hcong : (swapSides (twoCompleteBipartiteGraphConn s a b)).degree (.inl j) =
      (twoCompleteBipartiteGraphConn s b a).degree (.inl j) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext x; simp only [mem_neighborFinset, swapSides_twoCompleteBipartiteGraphConn]
  rw [hcong]; exact degree_twoCompleteBipartiteGraphConn_inl_le hs2 hsa hj

private lemma degree_le_map_of_copy {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    (f : F.Copy G) (w : W) : F.degree w ≤ G.degree (f w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : (F.neighborFinset w).map ⟨f, f.injective⟩ ⊆ G.neighborFinset (f w) := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [mem_neighborFinset] at hy ⊢; exact f.toHom.map_adj hy
  simpa using Finset.card_le_card hsub

private lemma free_twoCompleteBipartiteGraphConn {s t a b : ℕ}
    (hs2 : 2 ≤ s) (hs : s ≤ t) (hsa : s + 2 ≤ a) (hsb : s + 2 ≤ b) :
    (doubleStar s t).Free (twoCompleteBipartiteGraphConn s a b) := by
  rintro ⟨f⟩; let G := twoCompleteBipartiteGraphConn s a b
  have hdeg_le_of_adj : ∀ {u v : Fin a ⊕ Fin b}, G.Adj u v →
      G.degree u ≤ s ∨ G.degree v ≤ s := fun {u v} hadj ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim hadj
    · change twoCompleteBipartiteConnAdj s i.1 j'.1 at hadj; by_cases his : s ≤ i.1
      · exact Or.inl (degree_twoCompleteBipartiteGraphConn_inl_le hs2 hsb his)
      · have hjs : s ≤ j'.1 := by rcases hadj with ⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩ <;> omega
        exact Or.inr (degree_twoCompleteBipartiteGraphConn_inr_le hs2 hsa hjs)
    · change twoCompleteBipartiteConnAdj s i'.1 j.1 at hadj; by_cases hjs : s ≤ j.1
      · exact Or.inl (degree_twoCompleteBipartiteGraphConn_inr_le hs2 hsa hjs)
      · have his : s ≤ i'.1 := by rcases hadj with ⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩ | ⟨_, h⟩ <;> omega
        exact Or.inr (degree_twoCompleteBipartiteGraphConn_inl_le hs2 hsb his)
    · exact False.elim hadj
  have hdeg_l : s + 1 ≤ G.degree (f (.inl none)) := by
    have := degree_le_map_of_copy f (.inl none); rwa [degree_doubleStar_inl_none] at this
  have hdeg_r : s + 1 ≤ G.degree (f (.inr none)) := by
    have h1 := degree_le_map_of_copy f (.inr none)
    rw [degree_doubleStar_inr_none] at h1
    change t + 1 ≤ G.degree (f (.inr none)) at h1; omega
  have hadj : G.Adj (f (.inl none)) (f (.inr none)) :=
    f.toHom.map_adj (doubleStar_adj_inl_inr.mpr ⟨rfl, rfl⟩)
  rcases hdeg_le_of_adj hadj with h1 | h2 <;> omega

private lemma card_edgeFinset_twoCompleteBipartiteGraphConn {s a b : ℕ}
    (hs2 : 2 ≤ s) (hsa : s + 2 ≤ a) (hsb : s + 2 ≤ b) :
    #(twoCompleteBipartiteGraphConn s a b).edgeFinset = s * (a + b - 2 * s) - 1 := by
  let e1 : Sym2 (Fin a ⊕ Fin b) := s(.inl ⟨0, by omega⟩, .inr ⟨s, by omega⟩)
  let e2 : Sym2 (Fin a ⊕ Fin b) := s(.inl ⟨s, by omega⟩, .inr ⟨0, by omega⟩)
  let e3 : Sym2 (Fin a ⊕ Fin b) := s(.inl ⟨s, by omega⟩, .inr ⟨s, by omega⟩)
  have hedge_eq : (twoCompleteBipartiteGraphConn s a b).edgeFinset =
      insert e3 (((twoCompleteBipartiteGraph s a b).edgeFinset.erase e1).erase e2) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase,
        e1, e2, e3, ne_eq, Sym2.eq_iff]
      rcases u with i | j <;> rcases v with i' | j'
      · simp [twoCompleteBipartiteGraphConn]
      · simp only [twoCompleteBipartiteGraphConn_adj_inl_inr, twoCompleteBipartiteConnAdj,
          twoCompleteBipartiteGraph_adj_inl_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          and_false, or_false, Fin.ext_iff]
        omega
      · simp only [twoCompleteBipartiteGraphConn_adj_inr_inl, twoCompleteBipartiteConnAdj,
          twoCompleteBipartiteGraph_adj_inr_inl, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          and_false, false_or, Fin.ext_iff]
        omega
      · simp [twoCompleteBipartiteGraphConn]
  have he1 : e1 ∈ (twoCompleteBipartiteGraph s a b).edgeFinset := by
    simp [e1, mem_edgeSet, show (0 : ℕ) < s by omega]
  have he2 : e2 ∈ (twoCompleteBipartiteGraph s a b).edgeFinset.erase e1 := by
    refine Finset.mem_erase.mpr
      ⟨fun h ↦ ?_, by simp [e2, mem_edgeSet, show (0 : ℕ) < s by omega]⟩
    simp only [e1, e2, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_false, or_false, Fin.ext_iff] at h
    omega
  have he3 : e3 ∉ ((twoCompleteBipartiteGraph s a b).edgeFinset.erase e1).erase e2 := fun h ↦ by
    have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    simp [e3, mem_edgeSet] at hmem
  rw [hedge_eq, Finset.card_insert_of_notMem he3, Finset.card_erase_of_mem he2,
    Finset.card_erase_of_mem he1,
    card_edgeFinset_twoCompleteBipartiteGraph (by omega : s ≤ a) (by omega : s ≤ b)]
  have h1 : a - s + (b - s) = a + b - 2 * s := by omega
  have hsub : 4 ≤ a + b - 2 * s := by omega
  have h2 : 2 ≤ s * (a + b - 2 * s) := by nlinarith
  rw [h1]; omega

/-- **Theorem 9 (2), sharp repair**: For `2 ≤ s`, `s ≤ t < 2 * s`, and
`4 * (s + 1) ^ 3 ≤ a, b`, `ex_{b,c}(a, b, D_{s,t}) = s * (a + b - 2 * s) - 1`. -/
theorem bipartiteConnectedExtremalNumber_doubleStar_of_lt_two_mul {s t a b : ℕ}
    (hs2 : 2 ≤ s) (hs : s ≤ t) (ht : t < 2 * s)
    (ha : 4 * (s + 1) ^ 3 ≤ a) (hb : 4 * (s + 1) ^ 3 ≤ b) :
    bipartiteConnectedExtremalNumber a b (doubleStar s t) = s * (a + b - 2 * s) - 1 := by
  have hpow : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
  have hsa : s + 2 ≤ a := by nlinarith
  have hsb : s + 2 ≤ b := by nlinarith
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteConnectedExtremalNumber_le_iff]
    rw [Fintype.card_fin, Fintype.card_fin]
    intro G _ h_le h_conn h_free
    have hle := card_le_of_doubleStar_free ht ha hb h_le h_free
    by_contra hgt
    have heq : #G.edgeFinset = s * (a + b - 2 * s) := by omega
    obtain ⟨e⟩ := extremal_doubleStar_of_lt_two_mul_iso hs ht ha hb h_le h_free heq
    have hconn2 : (twoCompleteBipartiteGraph s a b).Connected := e.connected_iff.mp h_conn
    let side : Fin a ⊕ Fin b → Bool
      | .inl i => decide (i.1 < s)
      | .inr j => decide (s ≤ j.1)
    have hinv : ∀ {u v : Fin a ⊕ Fin b},
        (twoCompleteBipartiteGraph s a b).Walk u v → side u = side v := fun w ↦ by
      induction w with
      | nil => rfl
      | @cons u z v hadj _ ih =>
        have hstep : side u = side z := by
          rcases u with iu | ju <;> rcases z with iz | jz <;> simp at hadj <;>
            simp only [side, decide_eq_decide] <;> omega
        exact hstep.trans ih
    obtain ⟨w⟩ := hconn2.preconnected (.inl ⟨0, by omega⟩) (.inl ⟨s, by omega⟩)
    have hfalse := hinv w
    simp only [side, show (0 : ℕ) < s by omega, decide_true, lt_self_iff_false,
      decide_false] at hfalse
    exact absurd hfalse (by decide)
  · have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber
      (twoCompleteBipartiteGraphConn_le s a b)
      (twoCompleteBipartiteGraphConn_connected hs2 hsa hsb)
      (free_twoCompleteBipartiteGraphConn hs2 hs hsa hsb)
    rw [Fintype.card_fin, Fintype.card_fin,
      card_edgeFinset_twoCompleteBipartiteGraphConn hs2 hsa hsb] at hle
    exact hle

end Theorem9Part2

/-! ### 4. Shared Deletion-Induction Helper for Theorem 9 (3)–(5) -/

section DeletionInduction

private lemma two_mul_bipartiteExtremalNumber_le_of_minDegree {W : Type*} {F : SimpleGraph W}
    (t s₀ m₀ : ℕ) (hm₀ : m₀ ≤ s₀) (hs₀ : 2 * s₀ ≤ t)
    (hstep : ∀ {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj],
      m₀ < a → m₀ < b → G ≤ completeBipartiteGraph (Fin a) (Fin b) → F.Free G →
      (∀ v : Fin a ⊕ Fin b, t / 2 + 1 ≤ G.degree v) → 2 * #G.edgeFinset ≤ t * (a + b)) :
    ∀ a b : ℕ, 2 * bipartiteExtremalNumber a b F ≤ t * (a + b) := by
  classical
  have hind : ∀ N a b : ℕ, a + b ≤ N → 2 * bipartiteExtremalNumber a b F ≤ t * (a + b) := by
    intro N; induction N with
    | zero =>
      intro a b hab
      refine two_mul_bipartiteExtremalNumber_le_of_forall fun G _ h_le _ ↦ ?_
      have hle := card_edgeFinset_le_completeBipartiteGraph h_le
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      have h0 : a * b = 0 := by simp [show a = 0 by omega]
      omega
    | succ N ih =>
      intro a b hab
      refine two_mul_bipartiteExtremalNumber_le_of_forall fun G _ h_le h_free ↦ ?_
      by_cases ha : a ≤ s₀
      · have hle := card_edgeFinset_le_completeBipartiteGraph h_le
        rw [Fintype.card_fin, Fintype.card_fin] at hle
        calc 2 * #G.edgeFinset ≤ 2 * (a * b) := Nat.mul_le_mul_left 2 hle
          _ ≤ 2 * (s₀ * b) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right b ha)
          _ = 2 * s₀ * b := by ring
          _ ≤ t * b := Nat.mul_le_mul_right b hs₀
          _ ≤ t * (a + b) := Nat.mul_le_mul_left t (Nat.le_add_left b a)
      · by_cases hb : b ≤ s₀
        · have hle := card_edgeFinset_le_completeBipartiteGraph h_le
          rw [Fintype.card_fin, Fintype.card_fin] at hle
          calc 2 * #G.edgeFinset ≤ 2 * (a * b) := Nat.mul_le_mul_left 2 hle
            _ ≤ 2 * (a * s₀) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a hb)
            _ = a * (2 * s₀) := by ring
            _ ≤ a * t := Nat.mul_le_mul_left a hs₀
            _ = t * a := Nat.mul_comm a t
            _ ≤ t * (a + b) := Nat.mul_le_mul_left t (Nat.le_add_right a b)
        · have ha_gt : m₀ < a := Nat.lt_of_le_of_lt hm₀ (Nat.lt_of_not_le ha)
          have hb_gt : m₀ < b := Nat.lt_of_le_of_lt hm₀ (Nat.lt_of_not_le hb)
          by_cases hlow : ∃ v : Fin a ⊕ Fin b, 2 * G.degree v ≤ t
          · obtain ⟨v, hv⟩ := hlow; rcases v with i | j
            · obtain ⟨G', _, hG'_le, hG'_sub, hcard⟩ := delete_inl_bound h_le i (le_refl _)
              have ih' := ih (a - 1) b (by omega)
              have hG'le := card_edgeFinset_le_bipartiteExtremalNumber hG'_le
                (fun hc ↦ h_free (hc.trans hG'_sub))
              rw [Fintype.card_fin, Fintype.card_fin] at hG'le
              have ha1 : a - 1 + b + 1 = a + b := by omega
              nlinarith
            · obtain ⟨G', _, hG'_le, hG'_sub, hcard⟩ := delete_inr_bound h_le j (le_refl _)
              have ih' := ih a (b - 1) (by omega)
              have hG'le := card_edgeFinset_le_bipartiteExtremalNumber hG'_le
                (fun hc ↦ h_free (hc.trans hG'_sub))
              rw [Fintype.card_fin, Fintype.card_fin] at hG'le
              have hb1 : a + (b - 1) + 1 = a + b := by omega
              nlinarith
          · push Not at hlow
            exact hstep ha_gt hb_gt h_le h_free fun v ↦ by have := hlow v; omega
  exact fun a b ↦ hind (a + b) a b le_rfl

end DeletionInduction

/-! ### 5. Theorem 9 (3): Upper Bound and Sharpness for `2 * s ≤ t` -/

section Theorem9Part3

/-- **Theorem 9 (3), upper bound**: For `1 ≤ t` and `2 * s ≤ t`,
`2 * ex_b(a, b, D_{s,t}) ≤ t * (a + b)` (including `s = 0`). -/
theorem two_mul_bipartiteExtremalNumber_doubleStar_le {s t a b : ℕ}
    (ht : 1 ≤ t) (hst : 2 * s ≤ t) :
    2 * bipartiteExtremalNumber a b (doubleStar s t) ≤ t * (a + b) := by
  classical
  refine two_mul_bipartiteExtremalNumber_le_of_minDegree t s 0 (Nat.zero_le s) hst
    (fun {a b G _} _ _ h_le h_free hmin ↦ ?_) a b
  have hmin' : ∀ v : Fin a ⊕ Fin b, s + 1 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hmax : ∀ v : Fin a ⊕ Fin b, G.degree v ≤ t := by
    intro u; by_contra hgt
    have hu_pos : 0 < #(G.neighborFinset u) := by
      rw [card_neighborFinset_eq_degree]; exact Nat.lt_of_lt_of_le (by omega : 0 < t) (by omega)
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hu_pos
    rw [mem_neighborFinset] at hv_mem
    have hdu : t + #{v} ≤ #(G.neighborFinset u) := by
      rw [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
    have hdv : s + #{u} ≤ #(G.neighborFinset v) := by
      rw [Finset.card_singleton, card_neighborFinset_eq_degree]; exact hmin' v
    obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hdu
    obtain ⟨xs, hxs_inj, hxs_mem⟩ := exists_inj_mem_sdiff hdv
    exact h_free (doubleStar_isContained h_le hv_mem.symm hxs_inj
      (fun i ↦ (mem_neighborFinset _ _ _).mp (hxs_mem i).1)
      (fun i hi ↦ (hxs_mem i).2 (Finset.mem_singleton.mpr hi)) hys_inj
      (fun j ↦ (mem_neighborFinset _ _ _).mp (hys_mem j).1)
      (fun j hj ↦ (hys_mem j).2 (Finset.mem_singleton.mpr hj)))
  exact card_edgeFinset_le_of_forall_degree_le h_le hmax

/-- **Theorem 9 (3), equality**: For `1 ≤ t`, `2 * s ≤ t`, and `t ∣ n`,
`ex_b(n, D_{s,t}) = t * n`. -/
theorem bipartiteExtremalNumberSymm_doubleStar_eq_of_dvd {s t n : ℕ}
    (ht : 1 ≤ t) (hst : 2 * s ≤ t) (hdvd : t ∣ n) :
    bipartiteExtremalNumberSymm n (doubleStar s t) = t * n := by
  refine le_antisymm ?_ ?_
  · have hup := two_mul_bipartiteExtremalNumber_doubleStar_le (a := n) (b := n) ht hst
    have harith : t * (n + n) = 2 * (t * n) := by ring
    rw [bipartiteExtremalNumberSymm_def]; omega
  · obtain ⟨F', he, hconn, hF'⟩ := doubleStar_iso_bipartite s t
    have hge := bipartiteExtremalNumberSymm_ge_of_largerPart he hconn hF' (by omega : 2 ≤ t + 1) n
    have hmul : (n / (t + 1 - 1)) * (t + 1 - 1) ^ 2 = t * n := by
      rw [show t + 1 - 1 = t by omega]
      calc (n / t) * t ^ 2 = (n / t * t) * t := by ring
        _ = n * t := by rw [Nat.div_mul_cancel hdvd]
        _ = t * n := Nat.mul_comm n t
    rwa [hmul] at hge

end Theorem9Part3

/-! ### 6. Theorem 9 (4): Even-Leg Spider `S_{2l, (l+1)*1}` -/

section Theorem9Part4

/-- **Theorem 9 (4), upper bound**: For `2 ≤ l`,
`ex_b(a, b, S_{2l, (l+1)*1}) ≤ l * (a + b)`. -/
theorem bipartiteExtremalNumber_spiderEvenLeg_le {l a b : ℕ} (hl : 2 ≤ l) :
    bipartiteExtremalNumber a b (spiderEvenLeg l) ≤ l * (a + b) := by
  classical
  suffices h2 : 2 * bipartiteExtremalNumber a b (spiderEvenLeg l) ≤ 2 * l * (a + b) from
    Nat.le_of_mul_le_mul_left (h2.trans_eq (Nat.mul_assoc 2 l (a + b))) (by decide)
  refine two_mul_bipartiteExtremalNumber_le_of_minDegree (2 * l) l 1
    (Nat.le_trans (by decide) hl) le_rfl (fun {a b G _} _ _ h_le h_free hmin ↦ ?_) a b
  have hmin' : ∀ v : Fin a ⊕ Fin b, l + 1 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hmax : ∀ v : Fin a ⊕ Fin b, G.degree v ≤ 2 * l := by
    intro v₀; by_contra hgt
    obtain ⟨x, hx_inj, hx0, hx_adj⟩ := exists_path_of_minDegree h_le hmin' v₀
    have h_par : ∀ r : Fin (2 * l + 1), (x r).isLeft =
        if r.1 % 2 = 0 then v₀.isLeft else !v₀.isLeft := by
      rintro ⟨r, hr⟩; induction r with
      | zero => simp [hx0]
      | succ r ihr =>
        have hne := side_ne_of_le_completeBipartiteGraph h_le (hx_adj r (by omega))
        have hprev := ihr (by omega); dsimp only at hprev ⊢
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · simp only [h0, show (r + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte] at hprev ⊢
          cases hv : v₀.isLeft <;> cases h1'' : (x ⟨r, by omega⟩).isLeft <;>
            cases h2'' : (x ⟨r + 1, hr⟩).isLeft <;> simp_all
        · simp only [h1, show (r + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte] at hprev ⊢
          cases hv : v₀.isLeft <;> cases h1'' : (x ⟨r, by omega⟩).isLeft <;>
            cases h2'' : (x ⟨r + 1, hr⟩).isLeft <;> simp_all
    let oddIdx : Finset (Fin (2 * l + 1)) := univ.filter fun r ↦ r.1 % 2 = 1
    have hodd_le : #oddIdx ≤ l := by
      let half : Fin (2 * l + 1) → ℕ := fun r ↦ r.1 / 2
      have hinj_odd : Set.InjOn half oddIdx := by
        intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_coe, oddIdx, mem_filter, mem_univ, true_and] at hr1 hr2
        have h1 := Nat.div_add_mod r1.1 2; have h2 := Nat.div_add_mod r2.1 2
        dsimp only [half] at heq; ext; omega
      have hsub : oddIdx.image half ⊆ Finset.range l := by
        intro q hq; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        simp only [oddIdx, mem_filter, mem_univ, true_and] at hr
        have hr_lt := r.isLt; exact Finset.mem_range.mpr (by dsimp only [half]; omega)
      exact (Finset.card_image_of_injOn hinj_odd).symm.trans_le
        ((Finset.card_le_card hsub).trans_eq (Finset.card_range l))
    have hinter_le : #(G.neighborFinset v₀ ∩ univ.image x) ≤ l := by
      have hsub : G.neighborFinset v₀ ∩ univ.image x ⊆ oddIdx.image x := by
        intro y hy; obtain ⟨hyN, hyX⟩ := Finset.mem_inter.mp hy
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hyX; rw [mem_neighborFinset] at hyN
        have hne := side_ne_of_le_completeBipartiteGraph h_le hyN; rw [h_par r] at hne
        have hr1 : r.1 % 2 = 1 := by
          by_contra h0; have hev : r.1 % 2 = 0 := by omega
          simp [hev] at hne
        exact Finset.mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr1⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hodd_le)
    have hsdiff_ge : l + 1 ≤ #(G.neighborFinset v₀ \ univ.image x) := by
      have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset v₀) (univ.image x)
      rw [card_neighborFinset_eq_degree] at h2; omega
    obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_finset hsdiff_ge
    exact h_free (spiderEvenLeg_isContained h_le hx_inj hx_adj hys_inj
      (fun i ↦ by rw [hx0, ← mem_neighborFinset]; exact (Finset.mem_sdiff.mp (hys_mem i)).1)
      (fun i k heq ↦ (Finset.mem_sdiff.mp (hys_mem i)).2
        (Finset.mem_image.mpr ⟨k, mem_univ _, heq.symm⟩)))
  exact card_edgeFinset_le_of_forall_degree_le h_le hmax

/-- **Theorem 9 (4), equality**: For `2 ≤ l` and `2 * l ∣ n`,
`ex_b(n, S_{2l, (l+1)*1}) = 2 * l * n`. -/
theorem bipartiteExtremalNumberSymm_spiderEvenLeg_eq_of_dvd {l n : ℕ}
    (hl : 2 ≤ l) (hdvd : 2 * l ∣ n) :
    bipartiteExtremalNumberSymm n (spiderEvenLeg l) = 2 * l * n := by
  refine le_antisymm ?_ ?_
  · have hup := bipartiteExtremalNumber_spiderEvenLeg_le (a := n) (b := n) hl
    rw [bipartiteExtremalNumberSymm_def]
    calc bipartiteExtremalNumber n n (spiderEvenLeg l) ≤ l * (n + n) := hup
      _ = 2 * l * n := by ring
  · obtain ⟨F', he, hconn, hF'⟩ := spiderEvenLeg_iso_bipartite l
    have hge := bipartiteExtremalNumberSymm_ge_of_largerPart he hconn hF'
      (by omega : 2 ≤ 2 * l + 1) n
    have hmul : (n / (2 * l + 1 - 1)) * (2 * l + 1 - 1) ^ 2 = 2 * l * n := by
      rw [show 2 * l + 1 - 1 = 2 * l by omega]
      calc (n / (2 * l)) * (2 * l) ^ 2 = (n / (2 * l) * (2 * l)) * (2 * l) := by ring
        _ = n * (2 * l) := by rw [Nat.div_mul_cancel hdvd]
        _ = 2 * l * n := Nat.mul_comm n (2 * l)
    rwa [hmul] at hge

end Theorem9Part4

/-! ### 7. Theorem 9 (5): 3-Spine Caterpillar `P_{r, s, t}` -/

section Theorem9Part5

private lemma bipartiteExtremalNumber_caterpillarThree_le_of_le {r s t a b : ℕ}
    (hs : s < t) (hrt : r ≤ t) :
    bipartiteExtremalNumber a b (caterpillarThree r s t) ≤ t * (a + b) := by
  classical
  have ht1 : 1 ≤ t := by omega
  suffices h2 : 2 * bipartiteExtremalNumber a b (caterpillarThree r s t) ≤ 2 * t * (a + b) from
    Nat.le_of_mul_le_mul_left (h2.trans_eq (Nat.mul_assoc 2 t (a + b))) (by decide)
  refine two_mul_bipartiteExtremalNumber_le_of_minDegree (2 * t) t 1 ht1 le_rfl
    (fun {a b G _} _ _ h_le h_free hmin ↦ ?_) a b
  have hmin' : ∀ v : Fin a ⊕ Fin b, t + 1 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hmax : ∀ v : Fin a ⊕ Fin b, G.degree v ≤ 2 * t := by
    intro v; by_contra hgt
    have hv_pos : 0 < #(G.neighborFinset v) := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨u₁, hu1_mem⟩ := Finset.card_pos.mp hv_pos
    rw [mem_neighborFinset] at hu1_mem
    have hu1_sdiff : 1 ≤ #(G.neighborFinset u₁ \ {v}) := by
      have hsd := Finset.le_card_sdiff ({v} : Finset (Fin a ⊕ Fin b)) (G.neighborFinset u₁)
      rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hsd
      have := hmin' u₁; omega
    obtain ⟨v₁, hv1_mem⟩ := Finset.card_pos.mp hu1_sdiff
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hv1_mem
    obtain ⟨hu1v1, hv1_ne_v⟩ := hv1_mem
    have hdv1 : r + #{u₁} ≤ #(G.neighborFinset v₁) := by
      rw [Finset.card_singleton, card_neighborFinset_eq_degree]; have := hmin' v₁; omega
    obtain ⟨xs, hxs_inj, hxs_mem⟩ := exists_inj_mem_sdiff hdv1
    let T : Finset (Fin a ⊕ Fin b) := insert u₁ (univ.image xs)
    have hT_le : #T ≤ r + 1 := (Finset.card_insert_le u₁ (univ.image xs)).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
    have hdv : t + #T ≤ #(G.neighborFinset v) := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨zs, hzs_inj, hzs_mem⟩ := exists_inj_mem_sdiff hdv
    let U : Finset (Fin a ⊕ Fin b) := {v, v₁}
    have hU_le : #U ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hdu1 : s + #U ≤ #(G.neighborFinset u₁) := by
      rw [card_neighborFinset_eq_degree]; have := hmin' u₁; omega
    obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hdu1
    exact h_free (caterpillarThree_isContained h_le hu1v1.symm hu1_mem.symm hv1_ne_v
      hxs_inj (fun i ↦ (mem_neighborFinset _ _ _).mp (hxs_mem i).1)
      (fun i hi ↦ (hxs_mem i).2 (Finset.mem_singleton.mpr hi))
      hys_inj (fun j ↦ (mem_neighborFinset _ _ _).mp (hys_mem j).1)
      (fun j hj ↦ (hys_mem j).2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hj)))
      (fun j hj ↦ (hys_mem j).2 (hj ▸ Finset.mem_insert_self v {v₁}))
      hzs_inj (fun k ↦ (mem_neighborFinset _ _ _).mp (hzs_mem k).1)
      (fun k hk ↦ (hzs_mem k).2 (hk ▸ Finset.mem_insert_self u₁ (univ.image xs)))
      (fun i k heq ↦ (hzs_mem k).2
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem_univ _, heq⟩))))
  exact card_edgeFinset_le_of_forall_degree_le h_le hmax

/-- **Theorem 9 (5)**: If `s < max r t`, then
`ex_b(a, b, P_{r,s,t}) ≤ max r t * (a + b)`. -/
theorem bipartiteExtremalNumber_caterpillarThree_le {r s t a b : ℕ}
    (hs : s < max r t) :
    bipartiteExtremalNumber a b (caterpillarThree r s t) ≤ max r t * (a + b) := by
  by_cases hrt : r ≤ t
  · rw [max_eq_right hrt] at hs ⊢
    exact bipartiteExtremalNumber_caterpillarThree_le_of_le hs hrt
  · have htr : t ≤ r := by omega
    rw [max_eq_left htr] at hs ⊢
    rw [bipartiteExtremalNumber_congr rfl rfl (caterpillarThreeCommIso r s t)]
    exact bipartiteExtremalNumber_caterpillarThree_le_of_le hs htr

end Theorem9Part5

end Papers.arxiv_2502_09052
