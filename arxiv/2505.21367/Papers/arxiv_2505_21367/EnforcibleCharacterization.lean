module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21367.HighGirthBlowup
public import Papers.arxiv_2505_21367.TreeEmbedding

import Mathlib.Tactic

/-!
# Characterization of $\delta^+$-Enforcible Digraphs (Theorem 1.3, Conjecture 1.2, Corollary 1.4)

This module completes the proof of all main results and concluding remarks of `arXiv:2505.21367`:

1. **Theorem 1.3** (`\label{thm:main}`, `main.tex` L131–L133, L296–L298):
   `isDeltaPlusEnforcible_of_isGroundedTree` proves that every finite grounded tree is
   $\delta^+$-enforcible, with uniform out-degree bound
   `groundedTreeThreshold k = 10 ^ (13 * k ^ 3 * (8 * k) ^ k)` for all grounded trees of order at
   most `k`.
2. **Conjecture 1.2** (`\label{con:kamak}`, `main.tex` L125–L129):
   `isDeltaPlusEnforcible_of_isGroundedForest` and `conjectureKAMAKTree` resolve the KAMAK tree
   conjecture in the affirmative by embedding weakly connected components sequentially.
3. **Corollary 1.4** (`\label{cor:main}`, `main.tex` L135–L137):
   `isDeltaPlusEnforcible_iff_isGroundedForest` establishes that a finite digraph is
   $\delta^+$-enforcible if and only if it is a grounded forest.
4. **Section 4 Quantitative Bound** (`main.tex` L299–L301):
   `minEnforcingOutDegree` ($d_k$) and `exists_const_minEnforcingOutDegree_le` proving
   `minEnforcingOutDegree k ≤ 2 ^ ((C * k) ^ k)` for `C = 416` and all `k ≥ 1`.
5. **Concrete Grounded and Non-Grounded Witnesses**:
   `inStarThree` (3-vertex max-grounded in-star) and `nonGroundedTreeFive` (`main.tex` L123–L124,
   5-vertex oriented tree with two high-in-degree vertices at distinct heights, hence neither
   grounded nor $\delta^+$-enforcible).

## Main declarations

- `Papers.arxiv_2505_21367.groundedTreeThreshold`
- `Papers.arxiv_2505_21367.isDeltaPlusEnforcible_of_isGroundedTree`
- `Papers.arxiv_2505_21367.isDeltaPlusEnforcible_of_isGroundedForest`
- `Papers.arxiv_2505_21367.conjectureKAMAKTree`
- `Papers.arxiv_2505_21367.isDeltaPlusEnforcible_iff_isGroundedForest`
- `Papers.arxiv_2505_21367.minEnforcingOutDegree`
- `Papers.arxiv_2505_21367.exists_const_minEnforcingOutDegree_le`
- `Papers.arxiv_2505_21367.inStarThree`
- `Papers.arxiv_2505_21367.nonGroundedTreeFive`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Introduction: non-grounded 5-vertex tree example (L123–L124), Conjecture `\label{con:kamak}`
    (L125–L129), Theorem `\label{thm:main}` (L131–L133), Corollary `\label{cor:main}` (L135–L137).
  - Section `\label{sec:proof}`: proof of Theorem `\label{thm:main}` (L296–L298).
  - Section `Concluding remarks`: $d_k \le 2^{(Ck)^k}$ (L299–L301).

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2505_21367

section MainTheorems

/-- Explicit minimum out-degree threshold `10 ^ (13 * k ^ 3 * (8 * k) ^ k)` (`main.tex` L297)
enforcing copies of every grounded tree on at most `k` vertices. -/
def groundedTreeThreshold (k : ℕ) : ℕ :=
  10 ^ (13 * k ^ 3 * (8 * k) ^ k)

/-- Definitional unfolding of `groundedTreeThreshold`. -/
lemma groundedTreeThreshold_def (k : ℕ) :
    groundedTreeThreshold k = 10 ^ (13 * k ^ 3 * (8 * k) ^ k) := by rfl

/-- Positivity of `groundedTreeThreshold k`. -/
theorem groundedTreeThreshold_pos (k : ℕ) : 0 < groundedTreeThreshold k := by
  rw [groundedTreeThreshold_def]; positivity

/-- For `1 ≤ k`, `k < groundedTreeThreshold k`. -/
private lemma lt_groundedTreeThreshold {k : ℕ} (hk : 1 ≤ k) : k < groundedTreeThreshold k := by
  rw [groundedTreeThreshold_def]
  have hpow : 1 ≤ (8 * k) ^ k := Nat.one_le_pow k (8 * k) (by omega)
  have hk3 : k ≤ 13 * k ^ 3 := by
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
    calc k ≤ 13 * k * 1 := by omega
      _ ≤ 13 * k * k ^ 2 := Nat.mul_le_mul_left (13 * k) hk2
      _ = 13 * k ^ 3 := by ring
  have hmul : k ≤ 13 * k ^ 3 * (8 * k) ^ k := hk3.trans (Nat.le_mul_of_pos_right _ hpow)
  exact (Nat.lt_pow_self (by norm_num : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hmul)

/-- Proof core of Theorem 1.3 for max-grounded trees (`main.tex` L297): every finite loopless
digraph `D` with `groundedTreeThreshold k ≤ D.minOutDegree` contains a copy of every max-grounded
tree `T` on at most `k` vertices. -/
theorem containsCopy_of_isMaxGroundedTree_of_minOutDegree {U : Type*} [Fintype U]
    {T : Digraph U} (hT : IsMaxGroundedTree T) {k : ℕ} (hk : Fintype.card U ≤ k)
    {m : ℕ} {D : Digraph (Fin m)} (hloop : D.IsLoopless)
    (hmin : groundedTreeThreshold k ≤ D.minOutDegree) : T.ContainsCopy D := by
  classical
  let d := groundedTreeThreshold k
  have hd_pos : 1 ≤ d := groundedTreeThreshold_pos k
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hbot : D = ⊥ := by ext x; exact x.elim0
    rw [hbot, Digraph.minOutDegree_bot] at hmin
    omega
  let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hex_sub : ∀ u : Fin m,
      ∃ N : Finset (Fin m), N ⊆ (D.outNeighborSet u).toFinset ∧ N.card = d := by
    intro u
    apply Finset.exists_subset_card_eq
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def]
    exact hmin.trans (D.minOutDegree_le u)
  let N_out : Fin m → Finset (Fin m) := fun u ↦ (hex_sub u).choose
  let D_reg : Digraph (Fin m) := { Adj := fun u v ↦ v ∈ N_out u }
  have hD_reg_le : D_reg ≤ D := fun u v huv ↦
    Set.mem_toFinset.mp ((hex_sub u).choose_spec.1 huv)
  have hD_reg_loop : D_reg.IsLoopless := fun u huu ↦ hloop u (hD_reg_le huu)
  have hD_reg_deg : ∀ u : Fin m, D_reg.outDegree u = d := by
    intro u
    rw [Digraph.outDegree_def, ← Set.coe_toFinset (D_reg.outNeighborSet u), Set.ncard_coe_finset]
    have heq_fin : (D_reg.outNeighborSet u).toFinset = N_out u := by
      ext v; simp [D_reg]
    rw [heq_fin, (hex_sub u).choose_spec.2]
  have hBD : IsBroomDigraph D_reg Set.univ k d :=
    isBroomDigraph_univ_of_outDegree_eq hD_reg_loop hd_pos hD_reg_deg
  have hd_le : 10 ^ (13 * k ^ 3 * (8 * k) ^ Fintype.card U) ≤ d := by
    dsimp only [d]
    rw [groundedTreeThreshold_def]
    have hpow_le : (8 * k) ^ Fintype.card U ≤ (8 * k) ^ k := by
      have hne_U : Nonempty U := hT.1.2.1.nonempty
      have hk_pos : 1 ≤ 8 * k := by
        have := Fintype.card_pos_iff.mpr hne_U
        omega
      exact Nat.pow_le_pow_right hk_pos hk
    exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 10)
      (Nat.mul_le_mul_left (13 * k ^ 3) hpow_le)
  obtain ⟨f, -⟩ := exists_isProperCopy_of_isMaxGroundedTree hT hk hd_le hBD
  exact ⟨⟨⟨f, @fun a b hab ↦ hD_reg_le (f.map_adj hab)⟩, f.injective⟩⟩

/-- Uniform quantitative version of **Theorem 1.3** (`\label{thm:main}`, `main.tex` L296–L298):
for every grounded tree `T` on at most `k` vertices and every loopless digraph `D` on `Fin m` with
`groundedTreeThreshold k ≤ D.minOutDegree`, `D` contains a copy of `T`. -/
theorem containsCopy_of_isGroundedTree_of_minOutDegree {U : Type*} [Fintype U]
    {T : Digraph U} (hT : IsGroundedTree T) {k : ℕ} (hk : Fintype.card U ≤ k)
    {m : ℕ} {D : Digraph (Fin m)} (hloop : D.IsLoopless)
    (hmin : groundedTreeThreshold k ≤ D.minOutDegree) : T.ContainsCopy D := by
  generalize hcard : Fintype.card U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    classical
    by_cases hMax : IsMaxGroundedTree T
    · exact containsCopy_of_isMaxGroundedTree_of_minOutDegree hMax (hcard ▸ hk) hloop hmin
    · obtain ⟨hTr, h, hh, hconst⟩ := hT
      have hk_n : n ≤ k := hcard ▸ hk
      have hne_U : Nonempty U := hTr.2.1.nonempty
      have hn_pos : 1 ≤ n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr hne_U
      have hk_pos : 1 ≤ k := hn_pos.trans hk_n
      obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
      have hex_gt : ∃ x₀ ∈ highInDegSet T, h x₀ < h v := by
        by_contra hall
        push Not at hall
        apply hMax
        refine ⟨hTr, h, hh, fun x y hx ↦ ?_⟩
        have hxv : h x = h v := le_antisymm (hv_max x (Finset.mem_univ x)) (hall x hx)
        linarith [hv_max y (Finset.mem_univ y)]
      obtain ⟨x₀, hx₀_high, hx₀_lt⟩ := hex_gt
      have hv_not_high : v ∉ highInDegSet T := fun hv_high ↦ by
        have := hconst hv_high hx₀_high; omega
      have hv_sink : T.IsSink v := fun w hvw ↦ by
        have := hh hvw; have := hv_max w (Finset.mem_univ w); omega
      have hx₀_ne_v : x₀ ≠ v := fun heq ↦ by subst heq; omega
      obtain ⟨q_vx, _⟩ := hTr.2.1.exists_isPath v x₀
      have hdeg_v : T.toSimpleGraphInclusive.degree v = 1 := by
        cases q_vx with
        | nil => exact (hx₀_ne_v rfl).elim
        | @cons _ p _ hvp _ =>
          have hpv_dir : T.Adj p v := hvp.2.resolve_left (hv_sink p)
          rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
          refine ⟨p, hvp, fun w hw ↦ ?_⟩
          have hwv_dir : T.Adj w v := hw.2.resolve_left (hv_sink w)
          by_contra hne_wp
          exact hv_not_high (mem_highInDegSet_iff.mpr ⟨w, p, hne_wp, hwv_dir, hpv_dir⟩)
      obtain ⟨p, hvp_sg, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg_v
      have hp_ne_v : p ≠ v := hvp_sg.symm.ne
      let S : Set U := {v}ᶜ
      let T' : Digraph S := T.induce S
      have hConn_ind : (T.toSimpleGraphInclusive.induce S).Connected :=
        hTr.2.1.induce_compl_singleton_of_degree_eq_one hdeg_v
      have hAcyc_ind : (T.toSimpleGraphInclusive.induce S).IsAcyclic :=
        hTr.2.2.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
      let ψ : (T.induce S).toSimpleGraphInclusive ≃g T.toSimpleGraphInclusive.induce S :=
        { toEquiv := Equiv.refl S
          map_rel_iff' := by
            intro a b
            simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff] }
      have hT'_tree : T'.IsOrientedTree :=
        ⟨hTr.1.induce S, ψ.connected_iff.mpr hConn_ind, ψ.isAcyclic_iff.mpr hAcyc_ind⟩
      have hT'_grounded : IsGroundedTree T' := by
        refine ⟨hT'_tree, fun u ↦ h u.1, fun a b hab ↦ hh (Digraph.induce_adj.mp hab),
          fun a b ha hb ↦ hconst ?_ ?_⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp ha
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hb
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
      have hS_card : Fintype.card S = n - 1 := by
        have h1 := Fintype.card_subtype_compl (fun u : U ↦ u = v)
        have h2 : Fintype.card {u : U // u = v} = 1 := Fintype.card_unique
        have h3 : Fintype.card S = Fintype.card {u : U // ¬ u = v} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      obtain ⟨f'⟩ := ih (n - 1) (by omega) hT'_grounded (by omega) hS_card
      let p' : S := ⟨p, hp_ne_v⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have hbot : D = ⊥ := by ext x; exact x.elim0
        rw [hbot, Digraph.minOutDegree_bot] at hmin
        have := groundedTreeThreshold_pos k; omega
      let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      have hk_lt_thr := lt_groundedTreeThreshold hk_pos
      have hout_ge : n ≤ (D.outNeighborSet (f' p')).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def]
        exact (hk_n.trans (le_of_lt hk_lt_thr |>.trans hmin)).trans (D.minOutDegree_le (f' p'))
      have himg_lt : (Finset.univ.image f').card < n := by
        have hle := Finset.card_image_le (f := f') (s := Finset.univ)
        rw [Finset.card_univ, hS_card] at hle; omega
      have hsdiff_pos : 0 < ((D.outNeighborSet (f' p')).toFinset \ Finset.univ.image f').card := by
        have hs := Finset.le_card_sdiff (Finset.univ.image f') (D.outNeighborSet (f' p')).toFinset
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
      obtain ⟨hw_out, hw_not_img⟩ := Finset.mem_sdiff.mp hw
      have hw_adj : D.Adj (f' p') w := Set.mem_toFinset.mp hw_out
      let f_fun : U → Fin m := fun u ↦ if hu : u = v then w else f' ⟨u, hu⟩
      have hf_inj : Function.Injective f_fun := by
        intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · subst ha; simp only [f_fun, ↓reduceDIte, hb] at hab
          exact (hw_not_img (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
        · subst hb; simp only [f_fun, ↓reduceDIte, ha] at hab
          exact (hw_not_img (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, hab⟩)).elim
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (f'.injective hab)
      refine ⟨⟨⟨f_fun, @fun a b hab ↦ ?_⟩, hf_inj⟩⟩
      have ha : a ≠ v := fun heq ↦ hv_sink b (heq ▸ hab)
      by_cases hb : b = v
      · subst hb
        have hap : a = p := hp_uniq a ⟨ha.symm, .inr hab⟩
        subst hap; simpa [f_fun, hp_ne_v] using hw_adj
      · simp only [f_fun, ha, hb, ↓reduceDIte]
        exact f'.map_adj (Digraph.induce_adj.mpr hab)

/-- **Theorem 1.3** (`\label{thm:main}`, `main.tex` L131–L133, L296–L298): Every finite grounded
tree is $\delta^+$-enforcible. -/
theorem isDeltaPlusEnforcible_of_isGroundedTree {U : Type*} [Finite U] {T : Digraph U}
    (hT : IsGroundedTree T) : IsDeltaPlusEnforcible T := by
  let _ : Fintype U := Fintype.ofFinite U
  exact ⟨groundedTreeThreshold (Fintype.card U), groundedTreeThreshold_pos _,
    fun _ D hloop hmin ↦ containsCopy_of_isGroundedTree_of_minOutDegree hT le_rfl hloop hmin⟩

/-- **Conjecture 1.2 (KAMAK Tree Conjecture — Resolved)** (`\label{con:kamak}`, `main.tex`
L125–L129): Every finite grounded forest is $\delta^+$-enforcible. -/
theorem isDeltaPlusEnforcible_of_isGroundedForest {U : Type*} [Finite U] {F : Digraph U}
    (hF : IsGroundedForest F) : IsDeltaPlusEnforcible F := by
  generalize hcard : Nat.card U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    classical
    let _ : Fintype U := Fintype.ofFinite U
    have hcard_fin : Fintype.card U = n := by rwa [← Nat.card_eq_fintype_card]
    by_cases hne_U : Nonempty U
    · obtain ⟨u₀⟩ := hne_U
      let C₀ : Set U := {x : U | F.toWCC x = F.toWCC u₀}
      let Rest : Set U := C₀ᶜ
      -- `F.induce C₀` is a grounded tree!
      have hFor_ind : ∀ S : Set U, (F.induce S).IsOrientedForest := fun S ↦
        ⟨hF.1.1.induce S, hF.1.2.comap
          ({ toFun := Subtype.val
             map_rel' := fun ⟨hne, h⟩ ↦
               ⟨Subtype.coe_ne_coe.mpr hne,
                h.imp Digraph.induce_adj.mp Digraph.induce_adj.mp⟩ } :
            (F.induce S).toSimpleGraphInclusive →g F.toSimpleGraphInclusive)
          Subtype.val_injective⟩
      have hC₀_tree : IsGroundedTree (F.induce C₀) := by
        obtain ⟨_, h, hh, hconst⟩ := hF
        have hConn : ((F.induce C₀).toSimpleGraphInclusive).Connected := by
          have _ : Nonempty C₀ := ⟨⟨u₀, rfl⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          have hwcc_ab : F.toWCC a.1 = F.toWCC b.1 := a.2.trans b.2.symm
          obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc_ab
          have hind : ∀ {x y : U} (q : F.toSimpleGraphInclusive.Walk x y)
              (hx : x ∈ C₀) (hy : y ∈ C₀),
              (F.induce C₀).toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y q hx hy
            induction q with
            | nil => rfl
            | @cons x z y hxz r ihr =>
              have hz : z ∈ C₀ := by
                have hstep : F.toWCC x = F.toWCC z :=
                  SimpleGraph.ConnectedComponent.sound hxz.reachable
                exact hstep.symm.trans hx
              have hxz' : (F.induce C₀).toSimpleGraphInclusive.Adj ⟨x, hx⟩ ⟨z, hz⟩ :=
                ⟨Subtype.coe_ne_coe.mp hxz.1, by
                  rcases hxz.2 with h1 | h2
                  · exact .inl (Digraph.induce_adj.mpr h1)
                  · exact .inr (Digraph.induce_adj.mpr h2)⟩
              exact hxz'.reachable.trans (ihr hz hy)
          exact hind p a.2 b.2
        have hAcyc : ((F.induce C₀).toSimpleGraphInclusive).IsAcyclic :=
          (hFor_ind C₀).2
        refine ⟨⟨(hFor_ind C₀).1, hConn, hAcyc⟩, fun x ↦ h x.1,
          hh.induce C₀, fun a b ha hb ↦ hconst ?_ ?_⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp ha
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hb
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
      -- `F.induce Rest` is a smaller grounded forest!
      have hRest_forest : IsGroundedForest (F.induce Rest) := by
        obtain ⟨_, h, hh, hconst⟩ := hF
        refine ⟨hFor_ind Rest, fun x ↦ h x.1, hh.induce Rest, fun a b ha hb ↦ hconst ?_ ?_⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp ha
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hb
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
      have hRest_lt : Nat.card Rest < n := by
        rw [Nat.card_eq_fintype_card, ← hcard_fin]
        have hu₀_not : u₀ ∉ Rest := by simp [Rest, C₀]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ by obtain ⟨x, hx⟩ := hsurj u₀; exact hu₀_not (hx ▸ x.2)
      obtain ⟨d₁_raw, hd₁_raw⟩ :=
        isDeltaPlusEnforcible_iff_forall_fintype.mp
          (isDeltaPlusEnforcible_of_isGroundedTree hC₀_tree)
      let d₁ := max d₁_raw 1
      have hd₁_pos : 1 ≤ d₁ := le_max_right d₁_raw 1
      obtain ⟨d₂, hd₂_pos, hd₂⟩ := ih (Nat.card Rest) hRest_lt hRest_forest rfl
      let r_card := Fintype.card Rest
      refine ⟨max d₂ (d₁ + r_card), lt_of_lt_of_le hd₂_pos (le_max_left _ _),
        fun m D hloop hmin ↦ ?_⟩
      obtain ⟨f_rest⟩ := hd₂ m D hloop ((le_max_left d₂ (d₁ + r_card)).trans hmin)
      let Used : Set (Fin m) := Set.range f_rest
      have hUsed_card : Used.toFinset.card ≤ r_card := by
        have heq_img : Used.toFinset = Finset.univ.image f_rest := by
          ext v; simp [Used]
        rw [heq_img]
        exact (Finset.card_image_le (f := f_rest) (s := Finset.univ)).trans (by simp [r_card])
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have hbot : D = ⊥ := by ext x; exact x.elim0
        rw [hbot, Digraph.minOutDegree_bot] at hmin; omega
      let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      have hUnused_ne : Nonempty (↥(Usedᶜ : Set (Fin m))) := by
        have hd_zero : d₁ + r_card ≤ D.outDegree ⟨0, hm_pos⟩ :=
          ((le_max_right d₂ (d₁ + r_card)).trans hmin).trans (D.minOutDegree_le _)
        have hout_lt_m : D.outDegree ⟨0, hm_pos⟩ < m := by
          rw [Digraph.outDegree_def, ← Set.coe_toFinset (D.outNeighborSet ⟨0, hm_pos⟩),
            Set.ncard_coe_finset]
          have hnot_self : (⟨0, hm_pos⟩ : Fin m) ∉ (D.outNeighborSet ⟨0, hm_pos⟩).toFinset := by
            simp [show ¬ D.Adj ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ from hloop _]
          have hss : (D.outNeighborSet ⟨0, hm_pos⟩).toFinset ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr fun hall ↦ by
              rw [hall] at hnot_self; exact hnot_self (Finset.mem_univ _)
          simpa using Finset.card_lt_card hss
        have hlt_m : Used.toFinset.card < (Finset.univ : Finset (Fin m)).card := by
          simp only [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨y, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_m
        exact ⟨⟨y, fun hyU ↦ hy_not (Set.mem_toFinset.mpr hyU)⟩⟩
      let D' := D.induce Usedᶜ
      have hD'_loop : D'.IsLoopless := fun x hxx ↦ hloop x.1 (Digraph.induce_adj.mp hxx)
      have hD'_min : d₁ ≤ D'.minOutDegree := by
        rw [Digraph.le_minOutDegree_iff]
        intro x
        have hx_deg : d₁ + r_card ≤ D.outDegree x.1 :=
          ((le_max_right d₂ (d₁ + r_card)).trans hmin).trans (D.minOutDegree_le x.1)
        rw [Digraph.outDegree_def, ← Set.coe_toFinset (D.outNeighborSet x.1),
          Set.ncard_coe_finset] at hx_deg
        rw [Digraph.outDegree_def, ← Set.coe_toFinset (D'.outNeighborSet x),
          Set.ncard_coe_finset]
        have hsub : (D.outNeighborSet x.1).toFinset ⊆
            (D'.outNeighborSet x).toFinset.image Subtype.val ∪ Used.toFinset := by
          intro z hz
          have hxz : D.Adj x.1 z := Set.mem_toFinset.mp hz
          by_cases hzU : z ∈ Used
          · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr hzU)
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z, hzU⟩, ?_, rfl⟩)
            exact Set.mem_toFinset.mpr (Digraph.induce_adj.mpr hxz)
        have hcard_un := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard_un
        omega
      obtain ⟨f_c0⟩ :=
        hd₁_raw (↥(Usedᶜ : Set (Fin m))) D' hD'_loop ((le_max_left d₁_raw 1).trans hD'_min)
      let f_fun : U → Fin m := fun u ↦
        if hu : u ∈ C₀ then (f_c0 ⟨u, hu⟩).1 else f_rest ⟨u, hu⟩
      have hf_inj : Function.Injective f_fun := by
        intro a b hab
        by_cases ha : a ∈ C₀ <;> by_cases hb : b ∈ C₀
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (f_c0.injective (Subtype.ext hab))
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact ((f_c0 ⟨a, ha⟩).2 (hab ▸ Set.mem_range_self _)).elim
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact ((f_c0 ⟨b, hb⟩).2 (hab.symm ▸ Set.mem_range_self _)).elim
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (f_rest.injective hab)
      refine ⟨⟨⟨f_fun, @fun a b hab ↦ ?_⟩, hf_inj⟩⟩
      have hwcc_ab : F.toWCC a = F.toWCC b := Digraph.toWCC_eq_of_adj hab
      by_cases ha : a ∈ C₀
      · have hb : b ∈ C₀ := hwcc_ab.symm.trans ha
        simp only [f_fun, ha, hb, ↓reduceDIte]
        exact Digraph.induce_adj.mp (f_c0.map_adj (Digraph.induce_adj.mpr hab))
      · have hb : b ∉ C₀ := fun hbC ↦ ha (hwcc_ab.trans hbC)
        simp only [f_fun, ha, hb, ↓reduceDIte]
        exact f_rest.map_adj (Digraph.induce_adj.mpr hab)
    · have _ : IsEmpty U := not_nonempty_iff.mp hne_U
      exact ⟨1, Nat.zero_lt_one, fun _ _ _ _ ↦
        ⟨⟨⟨IsEmpty.elim ‹_›, @fun a ↦ IsEmpty.elim ‹_› a⟩, fun a ↦ IsEmpty.elim ‹_› a⟩⟩⟩

/-- Explicit resolution of `ConjectureKAMAKTree` (`\label{con:kamak}`, `main.tex` L125–L127). -/
theorem conjectureKAMAKTree : ConjectureKAMAKTree :=
  fun _ _ _ hF ↦ isDeltaPlusEnforcible_of_isGroundedForest hF

/-- **Corollary 1.4** (`\label{cor:main}`, `main.tex` L135–L137): A finite digraph is
$\delta^+$-enforcible if and only if it is a grounded forest. -/
theorem isDeltaPlusEnforcible_iff_isGroundedForest {U : Type*} [Finite U] {F : Digraph U} :
    IsDeltaPlusEnforcible F ↔ IsGroundedForest F :=
  ⟨isGroundedForest_of_isDeltaPlusEnforcible, isDeltaPlusEnforcible_of_isGroundedForest⟩

end MainTheorems

section ConcludingRemarksAndWitnesses

/-- The extremal function $d_k$ (`main.tex` L300): the minimum `d : ℕ` such that every finite
loopless digraph with minimum out-degree at least `d` contains a copy of every grounded tree on `k`
vertices. -/
noncomputable def minEnforcingOutDegree (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∀ (T : Digraph (Fin k)), IsGroundedTree T →
    ∀ (m : ℕ) (D : Digraph (Fin m)), D.IsLoopless → d ≤ D.minOutDegree → T.ContainsCopy D}

/-- Definitional unfolding of `minEnforcingOutDegree`. -/
lemma minEnforcingOutDegree_def (k : ℕ) :
    minEnforcingOutDegree k =
      sInf {d : ℕ | ∀ (T : Digraph (Fin k)), IsGroundedTree T →
        ∀ (m : ℕ) (D : Digraph (Fin m)), D.IsLoopless → d ≤ D.minOutDegree →
          T.ContainsCopy D} := by rfl

/-- For `1 ≤ k`, `minEnforcingOutDegree k` is positive, attains the infimum (`d_k` exists), and is
bounded above by `groundedTreeThreshold k`. -/
theorem minEnforcingOutDegree_spec {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ minEnforcingOutDegree k ∧
    minEnforcingOutDegree k ≤ groundedTreeThreshold k ∧
    ∀ (T : Digraph (Fin k)), IsGroundedTree T →
      ∀ (m : ℕ) (D : Digraph (Fin m)), D.IsLoopless →
        minEnforcingOutDegree k ≤ D.minOutDegree → T.ContainsCopy D := by
  let S_adm : Set ℕ := {d : ℕ | ∀ (T : Digraph (Fin k)), IsGroundedTree T →
    ∀ (m : ℕ) (D : Digraph (Fin m)), D.IsLoopless → d ≤ D.minOutDegree → T.ContainsCopy D}
  have hmem_thr : groundedTreeThreshold k ∈ S_adm := fun T hT m D hloop hmin ↦
    containsCopy_of_isGroundedTree_of_minOutDegree hT (by simp) hloop hmin
  have hspec := Nat.sInf_mem (⟨groundedTreeThreshold k, hmem_thr⟩ : S_adm.Nonempty)
  have hle_thr : minEnforcingOutDegree k ≤ groundedTreeThreshold k := Nat.sInf_le hmem_thr
  refine ⟨?_, hle_thr, hspec⟩
  by_contra hlt1
  have heq0 : minEnforcingOutDegree k = 0 := by omega
  -- Exhibit the directed path `pathDigraph` on `Fin k`, which is a grounded tree not embedding in
  -- `⊥ : Digraph (Fin 0)`!
  let P_k : Digraph (Fin k) := { Adj := fun i j ↦ j.1 = i.1 + 1 }
  have hPk_tree : IsGroundedTree P_k := by
    have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hOr : P_k.IsOriented := by intro a b h1 h2; dsimp [P_k] at h1 h2; omega
    have hIso : P_k.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph k :=
      { toEquiv := Equiv.refl (Fin k)
        map_rel_iff' := by
          intro a b
          simp only [Equiv.refl_apply, SimpleGraph.pathGraph_adj, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj, P_k, ne_eq]
          constructor
          · rintro (h1 | h2)
            · exact ⟨Fin.ne_of_val_ne (by omega), .inl h1.symm⟩
            · exact ⟨Fin.ne_of_val_ne (by omega), .inr h2.symm⟩
          · rintro ⟨_, h1 | h2⟩
            · exact .inl h1.symm
            · exact .inr h2.symm }
    have hTree : P_k.toSimpleGraphInclusive.IsTree :=
      hIso.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr (by omega))
    refine ⟨⟨hOr, hTree⟩, fun i ↦ (i.1 : ℤ),
      fun a b hab ↦ by dsimp only [P_k] at hab ⊢; omega,
      fun u v hu _ ↦ ?_⟩
    exfalso
    obtain ⟨a₁, a₂, hne, h1, h2⟩ := mem_highInDegSet_iff.mp hu
    dsimp [P_k] at h1 h2
    exact hne (Fin.ext (by omega))
  have hsInf_zero : sInf S_adm = 0 := heq0
  obtain ⟨f⟩ := hspec P_k hPk_tree 0 ⊥ (fun x ↦ x.elim0)
    (by rw [hsInf_zero]; exact Nat.zero_le _)
  exact (f ⟨0, hk⟩).elim0

/-- Explicit double-exponential upper bound (`main.tex` L300): for all `k ≥ 1`,
`minEnforcingOutDegree k ≤ 2 ^ ((416 * k) ^ k)`. -/
theorem minEnforcingOutDegree_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    minEnforcingOutDegree k ≤ 2 ^ ((416 * k) ^ k) := by
  have h52 : ∀ m : ℕ, 1 ≤ m → 52 * m ^ 3 ≤ 52 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      have hc : (m + 1) ^ 3 ≤ 8 * m ^ 3 := by
        have hle2 : m + 1 ≤ 2 * m := by omega
        calc (m + 1) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left hle2 3
          _ = 8 * m ^ 3 := by ring
      calc 52 * (m + 1) ^ 3
          ≤ 52 * (8 * m ^ 3) := Nat.mul_le_mul_left 52 hc
        _ = 8 * (52 * m ^ 3) := by ring
        _ ≤ 8 * 52 ^ m := Nat.mul_le_mul_left 8 ihm
        _ ≤ 52 * 52 ^ m := Nat.mul_le_mul_right (52 ^ m) (by norm_num)
        _ = 52 ^ (m + 1) := by ring
  calc minEnforcingOutDegree k
      ≤ groundedTreeThreshold k := (minEnforcingOutDegree_spec hk).2.1
    _ = 10 ^ (13 * k ^ 3 * (8 * k) ^ k) := groundedTreeThreshold_def k
    _ ≤ (2 ^ 4) ^ (13 * k ^ 3 * (8 * k) ^ k) :=
      Nat.pow_le_pow_left (by norm_num : 10 ≤ 2 ^ 4) _
    _ = 2 ^ ((52 * k ^ 3) * (8 * k) ^ k) := by
      rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ (52 ^ k * (8 * k) ^ k) :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.mul_le_mul_right _ (h52 k hk))
    _ = 2 ^ ((416 * k) ^ k) := by
      congr 1; rw [← mul_pow]; congr 1; ring

/-- Section 4 bound (`main.tex` L300): there exists `C ≥ 1` such that
`minEnforcingOutDegree k ≤ 2 ^ ((C * k) ^ k)` for all `k ≥ 1`. -/
theorem exists_const_minEnforcingOutDegree_le :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → minEnforcingOutDegree k ≤ 2 ^ ((C * k) ^ k) :=
  ⟨416, by norm_num, fun _ hk ↦ minEnforcingOutDegree_le_two_pow hk⟩

/-- Concrete 3-vertex in-star (`0 → 2`, `1 → 2`), a nontrivial max-grounded tree with
`highInDegSet = {2}`. -/
def inStarThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∨ u = 1) ∧ v = 2

/-- Definitional unfolding of `inStarThree`. -/
lemma inStarThree_def :
    inStarThree = ({ Adj := fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2 } : Digraph (Fin 3)) := by rfl

/-- `inStarThree` is a max-grounded tree with nonempty `highInDegSet`, hence
$\delta^+$-enforcible. -/
theorem isMaxGroundedTree_and_enforcible_inStarThree :
    IsMaxGroundedTree inStarThree ∧ (highInDegSet inStarThree).Nonempty ∧
    IsDeltaPlusEnforcible inStarThree := by
  have hOr : inStarThree.IsOriented := by
    intro a b h1 h2; dsimp [inStarThree] at h1 h2; omega
  have hConn : inStarThree.toSimpleGraphInclusive.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h2 : ∀ x : Fin 3, inStarThree.toSimpleGraphInclusive.Reachable x 2 := by
      intro x
      fin_cases x
      · exact SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨.inl rfl, rfl⟩⟩
      · exact SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨.inr rfl, rfl⟩⟩
      · rfl
    exact (h2 a).trans (h2 b).symm
  have hTree : inStarThree.toSimpleGraphInclusive.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hConn, ?_⟩
    have hedges : inStarThree.toSimpleGraphInclusive.edgeFinset = {s(0, 2), s(1, 2)} := by
      ext e
      refine Sym2.ind (fun a b ↦ ?_) e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (a ≠ b ∧ (inStarThree.Adj a b ∨ inStarThree.Adj b a)) ↔
        s(a, b) ∈ ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3)))
      simp only [inStarThree, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [hedges, Finset.card_insert_of_notMem
      (by simp only [Finset.mem_singleton, Sym2.eq_iff]; decide), Finset.card_singleton]
  have hMax : IsMaxGroundedTree inStarThree := by
    refine ⟨⟨hOr, hTree⟩, fun i ↦ if i = 2 then 0 else -1, ?_, ?_⟩
    · intro a b hab
      rcases hab with ⟨ha | ha, rfl⟩ <;> subst ha <;> decide
    · intro x y hx
      obtain ⟨u₁, u₂, _, ⟨_, hx2⟩, _⟩ := mem_highInDegSet_iff.mp hx
      subst hx2
      fin_cases y <;> decide
  have hHigh : (highInDegSet inStarThree).Nonempty :=
    ⟨2, mem_highInDegSet_iff.mpr ⟨0, 1, by decide, ⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩⟩⟩
  exact ⟨hMax, hHigh, isDeltaPlusEnforcible_of_isGroundedTree hMax.isGroundedTree⟩

/-- The 5-vertex oriented tree from `main.tex` L123–L124 (`0 → 2`, `1 → 2`, `2 → 3`, `4 → 3`),
whose two vertices `{2, 3}` of in-degree `2` lie at distinct heights `h(3) = h(2) + 1`. -/
def nonGroundedTreeFive : Digraph (Fin 5) where
  Adj u v := ((u = 0 ∨ u = 1) ∧ v = 2) ∨ ((u = 2 ∨ u = 4) ∧ v = 3)

/-- Definitional unfolding of `nonGroundedTreeFive`. -/
lemma nonGroundedTreeFive_def :
    nonGroundedTreeFive =
      ({ Adj := fun u v ↦ ((u = 0 ∨ u = 1) ∧ v = 2) ∨ ((u = 2 ∨ u = 4) ∧ v = 3) } :
        Digraph (Fin 5)) := by rfl

/-- `nonGroundedTreeFive` (`main.tex` L123–L124) is an oriented tree that is neither grounded nor
$\delta^+$-enforcible. -/
theorem isOrientedTree_and_not_enforcible_nonGroundedTreeFive :
    nonGroundedTreeFive.IsOrientedTree ∧
    ¬ IsGroundedForest nonGroundedTreeFive ∧
    ¬ IsDeltaPlusEnforcible nonGroundedTreeFive := by
  have hOr : nonGroundedTreeFive.IsOriented := by
    intro a b h1 h2; dsimp [nonGroundedTreeFive] at h1 h2; omega
  have hConn : nonGroundedTreeFive.toSimpleGraphInclusive.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h23 : nonGroundedTreeFive.toSimpleGraphInclusive.Reachable 2 3 :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl (.inr ⟨.inl rfl, rfl⟩)⟩
    have h_to2 : ∀ x : Fin 5, nonGroundedTreeFive.toSimpleGraphInclusive.Reachable x 2 := by
      intro x
      fin_cases x
      · exact SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨.inl rfl, rfl⟩)⟩
      · exact SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨.inr rfl, rfl⟩)⟩
      · rfl
      · exact h23.symm
      · have h43 : nonGroundedTreeFive.toSimpleGraphInclusive.Reachable 4 3 :=
          SimpleGraph.Adj.reachable ⟨by decide, .inl (.inr ⟨.inr rfl, rfl⟩)⟩
        exact h43.trans h23.symm
    exact (h_to2 a).trans (h_to2 b).symm
  have hTree : nonGroundedTreeFive.toSimpleGraphInclusive.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hConn, ?_⟩
    have hedges : nonGroundedTreeFive.toSimpleGraphInclusive.edgeFinset =
        {s(0, 2), s(1, 2), s(2, 3), s(4, 3)} := by
      ext e
      refine Sym2.ind (fun a b ↦ ?_) e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (a ≠ b ∧ (nonGroundedTreeFive.Adj a b ∨ nonGroundedTreeFive.Adj b a)) ↔
        s(a, b) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(4, 3)} : Finset (Sym2 (Fin 5)))
      simp only [nonGroundedTreeFive, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [hedges]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; decide)]
    rw [Finset.card_singleton]
  have hNotGrounded : ¬ IsGroundedForest nonGroundedTreeFive := by
    rintro ⟨_, h, hh, hconst⟩
    have h2_high : (2 : Fin 5) ∈ highInDegSet nonGroundedTreeFive :=
      mem_highInDegSet_iff.mpr ⟨0, 1, by decide, .inl ⟨.inl rfl, rfl⟩, .inl ⟨.inr rfl, rfl⟩⟩
    have h3_high : (3 : Fin 5) ∈ highInDegSet nonGroundedTreeFive :=
      mem_highInDegSet_iff.mpr ⟨2, 4, by decide, .inr ⟨.inl rfl, rfl⟩, .inr ⟨.inr rfl, rfl⟩⟩
    have hstep : h 3 = h 2 + 1 := hh (.inr ⟨.inl rfl, rfl⟩)
    have heq : h 2 = h 3 := hconst h2_high h3_high
    omega
  exact ⟨⟨hOr, hTree⟩, hNotGrounded,
    mt isDeltaPlusEnforcible_iff_isGroundedForest.mp hNotGrounded⟩

end ConcludingRemarksAndWitnesses

end Papers.arxiv_2505_21367
