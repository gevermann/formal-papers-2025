module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.LeafPlusClaims

/-!
# Leaf-Count Upper Bounds in Terms of $n + \ell$ and Piecewise Tree Corollary

Formalization of Claims `claim:path-support-vertex-n+l` and `claim:P_d-support-vertex-n+l`,
Theorem `thm:trees-upper-bound+leaves-gamma_d^1`, and Corollaries
`cor:trees-upper-bound+leaves-gamma_d^0` and `cor:piecewise-function` from Section 4 of Csilla
Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `mul_indepDistDomNum_le_card_add_leafSet`, `mul_indepDistDomNum_eq_card_add_leafSet_iff`:
  Theorem `thm:trees-upper-bound+leaves-gamma_d^1` — $(d + 2)\gamma_d^1(T) \le n + \ell$ for
  $n \ge d \ge 2$, with equality iff $T \cong P_d$ or $T \in \mathcal{T}_d$.
- `indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex`,
  `indepDistDomNum_le_add_leafSet_of_isPathSupportVertex_succ`: Claims
  `claim:path-support-vertex-n+l` and `claim:P_d-support-vertex-n+l`.
- `mul_distDomNum_le_card_add_leafSet`, `mul_distDomNum_eq_card_add_leafSet_iff`: Corollary
  `cor:trees-upper-bound+leaves-gamma_d^0` — $(d + 2)\gamma_d(T) \le n + \ell$ for
  $n \ge d \ge 2$, with equality iff $T \cong P_d$ or $T \in \mathcal{T}_d$.
- `piecewise_leaf_bounds` and `piecewise_leaf_bounds_sharp`: Corollary `cor:piecewise-function`
  combining the $n - \ell$, $n$, and $n + \ell$ bounds together with sharpness witnesses in
  $\mathbb{N}$ for all three branches.

## Formalization Notes

See `Papers/arxiv_2508_12804/Errata.lean` and `README.md#formalization-notes` regarding the
Case 1 intermediate leaf-bound typo (`ℓ - 2p - 1` vs `ℓ - 2p + 3`) in the proof of
`thm:trees-upper-bound+leaves-gamma_d^1` and strictness of real/rational equality in Branch 3 of
`cor:piecewise-function`.
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Main Theorem (`thm:trees-upper-bound+leaves-gamma_d^1`) & Corollaries -/

section TreesUpperBoundLeavesPlus

private lemma subdividedDoubleStar_indepDistDomNum_mul_lt_add_leafSet {t₁ t₂ d : ℕ}
    (hd : 2 ≤ d) (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂) :
    (d + 2) * (subdividedDoubleStar t₁ t₂ d).indepDistDomNum d <
      Fintype.card (Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)) +
        (subdividedDoubleStar t₁ t₂ d).leafSet.ncard := by
  classical
  let G := subdividedDoubleStar t₁ t₂ d
  have htree : G.IsTree := isTree_subdividedDoubleStar t₁ t₂ d
  have hlt_aux : ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
      (subdividedDoubleStar a b d).indepDistDomNum d ≤ a + 1 := by
    intro a b ha _
    let S : Finset (Option (Σ _ : Fin a, Fin d) ⊕ Option (Σ _ : Fin b, Fin d)) :=
      insert (.inr none) (Finset.univ.image fun i : Fin a ↦ .inl (some ⟨i, ⟨0, by omega⟩⟩))
    have hcard : S.card ≤ a + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)
    have hind : (subdividedDoubleStar a b d).IsIndepSet (S : Set _) := by
      rintro x hx y hy hne hadj
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Finset.mem_univ, true_and, S] at hx hy
      rcases hx with rfl | ⟨i₁, rfl⟩ <;> rcases hy with rfl | ⟨i₂, rfl⟩
      · exact hne rfl
      · exact (subdividedDoubleStar_adj_inr_inl.mp hadj).2 |> fun h ↦ by cases h
      · exact (subdividedDoubleStar_adj_inl_inr.mp hadj).1 |> fun h ↦ by cases h
      · simp only [subdividedDoubleStar_adj_inl_inl, subdividedStar_adj_some_some] at hadj
        rcases hadj with ⟨rfl, h0 | h0⟩ <;> omega
    have hdom : (subdividedDoubleStar a b d).IsDistDominatingSet d (S : Set _) := fun x ↦ by
      rcases x with (_ | ⟨i, j⟩) | (_ | ⟨i, j⟩)
      · exact ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          (edist_eq_one_iff_adj.mpr (subdividedDoubleStar_adj_inl_inr.mpr ⟨rfl, rfl⟩)).le.trans
            (Nat.cast_le.mpr (by omega))⟩
      · refine ⟨.inl (some ⟨i, ⟨0, by omega⟩⟩), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
        let f : pathGraph d →g subdividedDoubleStar a b d :=
          ⟨fun k ↦ .inl (some ⟨i, k⟩), fun {k₁ k₂} h ↦
            subdividedDoubleStar_adj_inl_inl.mpr ((subdividedStar_adj_some_some _ _ _ _).mpr
              ⟨rfl, pathGraph_adj.mp h⟩)⟩
        have h1 : (subdividedDoubleStar a b d).edist (.inl (some ⟨i, j⟩))
            (.inl (some ⟨i, ⟨0, by omega⟩⟩)) ≤ (pathGraph d).edist j ⟨0, by omega⟩ :=
          f.edist_le j ⟨0, by omega⟩
        have hconn := (isTree_pathGraph.mpr (by omega : d ≠ 0)).connected
        have h2 : (pathGraph d).dist j ⟨0, by omega⟩ ≤ d := by
          rw [pathGraph_dist]; have := j.isLt; omega
        rw [← (hconn j ⟨0, by omega⟩).coe_dist_eq_edist] at h1
        exact h1.trans (Nat.cast_le.mpr h2)
      · exact ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
      · refine ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        have hadj_walk : ∀ m (hm : m < d), ∃ w : (subdividedDoubleStar a b d).Walk
            (.inr (some ⟨i, ⟨m, hm⟩⟩)) (.inr none), w.length = m + 1 := by
          intro m hm
          induction m with
          | zero => exact ⟨Walk.cons (subdividedDoubleStar_adj_inr_inr.mpr
              ((subdividedStar_adj_some_none _ _ _).mpr rfl)) Walk.nil, rfl⟩
          | succ m' ih =>
              obtain ⟨w', hw'⟩ := ih (by omega)
              have hadj : (subdividedDoubleStar a b d).Adj (.inr (some ⟨i, ⟨m' + 1, hm⟩⟩))
                  (.inr (some ⟨i, ⟨m', by omega⟩⟩)) :=
                subdividedDoubleStar_adj_inr_inr.mpr ((subdividedStar_adj_some_some _ _ _ _).mpr
                  ⟨rfl, .inr rfl⟩)
              exact ⟨Walk.cons hadj w', by simp [hw']⟩
        obtain ⟨w, hw⟩ := hadj_walk j.val j.isLt
        have hle := (subdividedDoubleStar a b d).edist_le w
        rw [hw] at hle
        exact hle.trans (Nat.cast_le.mpr j.isLt)
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hcard
  have hleaf_ge : t₁ + t₂ ≤ G.leafSet.ncard := by
    let last_d : Fin d := ⟨d - 1, by omega⟩
    let tipFun : Fin t₁ ⊕ Fin t₂ → Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d)
      | .inl i => .inl (some ⟨i, last_d⟩)
      | .inr j => .inr (some ⟨j, last_d⟩)
    have htip_inj : Function.Injective tipFun := by
      rintro (i₁ | j₁) (i₂ | j₂) heq <;> simp only [tipFun] at heq
      · cases heq; rfl
      · cases heq
      · cases heq
      · cases heq; rfl
    have htip_leaf : ∀ x : Fin t₁ ⊕ Fin t₂, tipFun x ∈ G.leafFinset := fun x ↦ by
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one]
      rcases x with i | j
      · have hsub : G.neighborFinset (.inl (some ⟨i, last_d⟩)) =
            {.inl (some ⟨i, ⟨d - 2, by omega⟩⟩)} := by
          ext z
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hz
            rcases z with (_ | ⟨i', k'⟩) | _
            · rw [subdividedDoubleStar_adj_inl_inl, subdividedStar_adj_some_none] at hz
              dsimp [last_d] at hz; omega
            · rw [subdividedDoubleStar_adj_inl_inl, subdividedStar_adj_some_some] at hz
              rcases hz with ⟨rfl, h1 | h1⟩
              · dsimp [last_d] at h1; omega
              · exact congrArg (fun p ↦ Sum.inl (some p))
                  (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [last_d] at h1 ⊢; omega))))
            · exact False.elim (by cases (subdividedDoubleStar_adj_inl_inr.mp hz).1)
          · intro hz; subst hz
            exact subdividedDoubleStar_adj_inl_inl.mpr
              ((subdividedStar_adj_some_some _ _ _ _).mpr ⟨rfl, .inr (by dsimp [last_d]; omega)⟩)
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
      · have hsub : G.neighborFinset (.inr (some ⟨j, last_d⟩)) =
            {.inr (some ⟨j, ⟨d - 2, by omega⟩⟩)} := by
          ext z
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hz
            rcases z with _ | (_ | ⟨j', k'⟩)
            · exact False.elim (by cases (subdividedDoubleStar_adj_inr_inl.mp hz).1)
            · rw [subdividedDoubleStar_adj_inr_inr, subdividedStar_adj_some_none] at hz
              dsimp [last_d] at hz; omega
            · rw [subdividedDoubleStar_adj_inr_inr, subdividedStar_adj_some_some] at hz
              rcases hz with ⟨rfl, h1 | h1⟩
              · dsimp [last_d] at h1; omega
              · exact congrArg (fun p ↦ Sum.inr (some p))
                  (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [last_d] at h1 ⊢; omega))))
          · intro hz; subst hz
            exact subdividedDoubleStar_adj_inr_inr.mpr
              ((subdividedStar_adj_some_some _ _ _ _).mpr ⟨rfl, .inr (by dsimp [last_d]; omega)⟩)
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
    have himg_sub : (Finset.univ : Finset (Fin t₁ ⊕ Fin t₂)).image tipFun ⊆ G.leafFinset :=
      Finset.image_subset_iff.mpr fun x _ ↦ htip_leaf x
    rw [← G.card_leafFinset_eq_ncard_leafSet]
    calc t₁ + t₂ = Fintype.card (Fin t₁ ⊕ Fin t₂) := by simp
      _ = ((Finset.univ : Finset (Fin t₁ ⊕ Fin t₂)).image tipFun).card :=
          (Finset.card_image_of_injective _ htip_inj).symm
      _ ≤ G.leafFinset.card := Finset.card_le_card himg_sub
  rw [card_subdividedDoubleStar]
  by_cases h12 : t₁ ≤ t₂
  · have hle := hlt_aux t₁ t₂ ht₁ h12
    nlinarith
  · have h21 : t₂ ≤ t₁ := by omega
    have hle := hlt_aux t₂ t₁ ht₂ h21
    let iso : subdividedDoubleStar t₁ t₂ d ≃g subdividedDoubleStar t₂ t₁ d :=
      { toEquiv := Equiv.sumComm _ _
        map_rel_iff' := fun {x y} ↦ by
          rcases x with a | a <;> rcases y with b | b <;>
            simp [subdividedDoubleStar_adj_inl_inr, subdividedDoubleStar_adj_inr_inl, and_comm] }
    rw [iso.indepDistDomNum_eq d]
    nlinarith

private lemma trees_add_leafSet_aux.{u} :
    ∀ (n d : ℕ), 2 ≤ d → ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → d ≤ n →
      (d + 2) * T.indepDistDomNum d ≤ n + T.leafSet.ncard ∧
        ((d + 2) * T.indepDistDomNum d = n + T.leafSet.ncard →
          n = d ∨ IsPathCoronaTree T d) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih d hd V _ T hT hcard hn
  classical
  subst hcard
  have : Nonempty V := hT.connected.nonempty
  by_cases hdiam : T.diam ≤ 2 * d
  · have h1 := indepDistDomNum_eq_one_of_diam_le_two_mul hT (by omega) hdiam
    have h2l := two_le_ncard_leafSet_of_isTree hT (by omega)
    rw [h1, mul_one]
    exact ⟨by omega, fun heq ↦ Or.inl (by omega)⟩
  · have hs_ge : 2 * d + 1 ≤ T.diam := by omega
    have hn_ge : 2 * d + 2 ≤ Fintype.card V := by
      obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
      obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
      have hlen : p.bypass.length = T.diam := le_antisymm
        ((p.length_bypass_le_length).trans (hp.trans hxy).le) (hxy ▸ T.dist_le _)
      have hsup := p.bypass.length_support
      have hcard_le := p.bypass_isPath.support_nodup.length_le_card
      omega
    by_cases hpd1 : ∃ v : V, IsPathSupportVertex T (d + 1) v
    · obtain ⟨v, hpv⟩ := hpd1
      have hres := isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l hT hd hn_ge
        (fun hT' hdl hlt ↦ ih _ hlt d hd hT' rfl hdl) hpv
      exact ⟨hres.1, fun heq ↦ Or.inr (hres.2 heq)⟩
    · push Not at hpd1
      by_cases hdbl : ∃ z a b, 1 ≤ a ∧ a ≤ d - 1 ∧ 1 ≤ b ∧ b ≤ d ∧
          IsDoublePathSupportVertex T a b z
      · obtain ⟨z, a, b, ha1, had, hb1, hbd, hzd⟩ := hdbl
        have hlt : (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard := by
          by_cases hab : a ≤ b
          · exact indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex_of_ih hT hd
              ha1 had hb1 hbd hab hn_ge (fun hT' hdl hlt ↦ (ih _ hlt d hd hT' rfl hdl).1) hzd
          · obtain ⟨u₁, u₂, hne, hp₁, hp₂⟩ := (isDoublePathSupportVertex_iff _ _ _ _).mp hzd
            have hzd' : IsDoublePathSupportVertex T b a z :=
              (isDoublePathSupportVertex_iff _ _ _ _).mpr ⟨u₂, u₁, hne.symm, hp₂, hp₁⟩
            exact indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex_of_ih hT hd
              hb1 (by omega) ha1 (by omega) (by omega) hn_ge
              (fun hT' hdl hlt ↦ (ih _ hlt d hd hT' rfl hdl).1) hzd'
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
      · push Not at hdbl
        obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
        obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
        have hps : p.length = T.diam := hp.trans hxy
        have hstr := structural_tree_lemma hT hd rfl hs_ge p hp hps hpd1 hdbl
        have hlt : (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard := by
          by_cases hs2d1 : T.diam = 2 * d + 1
          · obtain ⟨t₁, t₂, ht₁, ht₂, ⟨e⟩⟩ := hstr.2.2.2.2 hs2d1
            rw [e.indepDistDomNum_eq d, Fintype.card_congr e.toEquiv,
              ← Set.ncard_image_of_injective T.leafSet e.injective, e.image_leafSet]
            exact subdividedDoubleStar_indepDistDomNum_mul_lt_add_leafSet hd ht₁ ht₂
          · have hs_ge2 : 2 * d + 2 ≤ T.diam := by omega
            by_cases hcase1 : ∀ v, T.Adj (p.getVert (d + 1)) v → v ≠ p.getVert (d + 2) →
                3 ≤ T.degree v
            · obtain ⟨hT', hS'_ge, hS'_upper, hdom_le, hleaf_le, hdeg_ge2⟩ :=
                case1_diam_reduction hT hd p hp hps hs_ge2 hpd1 hdbl hcase1
              let S' := T.bridgeReachSet (p.getVert (d + 2)) (p.getVert (d + 1))
              have : Fintype S' := Fintype.ofFinite S'
              have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
              rw [hcard_eq] at hS'_ge hS'_upper
              have h1_le : 1 ≤ T.degree (p.getVert (d + 1)) - 1 := by omega
              have hS'_lt : Fintype.card S' < Fintype.card V := by
                have hpos : 1 ≤ (2 * d + 1) * (T.degree (p.getVert (d + 1)) - 1) :=
                  Nat.mul_pos (by omega) h1_le
                omega
              have hih := (ih _ hS'_lt d hd hT' rfl (by omega)).1
              have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
              nlinarith [hd, h1_le, hmul, hih, hS'_upper, hleaf_le]
            · push Not at hcase1
              obtain ⟨v_ch, hv_adj, hv_ne, hv_deg⟩ := hcase1
              have hv_deg_le : T.degree v_ch ≤ 2 := by omega
              by_cases hleaf : ∃ z_leaf, T.Adj (p.getVert (d + 1)) z_leaf ∧ T.degree z_leaf = 1
              · obtain ⟨z_leaf, hz_adj, hz_deg⟩ := hleaf
                obtain ⟨hT', hcard_sum, hS'_ge, hdom_le, hleaf_le⟩ :=
                  case21_diam_reduction hT hd p hp hps hs_ge2 hpd1 hdbl hz_adj hz_deg
                let S' := T.bridgeReachSet (p.getVert (d + 1)) z_leaf
                have : Fintype S' := Fintype.ofFinite S'
                have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
                rw [hcard_eq] at hcard_sum hS'_ge
                have hih := (ih _ (by omega : Fintype.card S' < Fintype.card V) d hd hT' rfl
                  (by omega)).1
                have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
                omega
              · push Not at hleaf
                obtain ⟨S', i, hi2, hid, hT', hS'_ge, hcard_sum, hdom_le, hleaf_le⟩ :=
                  case22_diam_reduction hT hd p hp hps hs_ge2 hpd1 hdbl hv_adj hv_ne hv_deg_le
                    hleaf
                have : Fintype S' := Fintype.ofFinite S'
                have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
                rw [hcard_eq] at hS'_ge hcard_sum
                have hih := (ih _ (by omega : Fintype.card S' < Fintype.card V) d hd hT' rfl
                  (by omega)).1
                have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
                nlinarith
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

/-- **Theorem 4.3 (`thm:trees-upper-bound+leaves-gamma_d^1`, inequality)**: for $d \ge 2$ and any
finite tree $T$ of order $n \ge d$ with $\ell$ leaves, $(d + 2) \gamma_d^1(T) \le n + \ell$. -/
theorem mul_indepDistDomNum_le_card_add_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard :=
  (trees_add_leafSet_aux (Fintype.card V) d hd hT rfl hn).1

/-- Division form of `mul_indepDistDomNum_le_card_add_leafSet`:
$\gamma_d^1(T) \le (n + \ell) / (d + 2)$. -/
theorem indepDistDomNum_le_card_add_leafSet_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    T.indepDistDomNum d ≤ (Fintype.card V + T.leafSet.ncard) / (d + 2) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [mul_comm]
    exact mul_indepDistDomNum_le_card_add_leafSet hT hd hn

/-- **Theorem 4.3 (`thm:trees-upper-bound+leaves-gamma_d^1`, equality characterization)**: for
$d \ge 2$ and any finite tree $T$ of order $n \ge d$ with $\ell$ leaves,
$(d + 2) \gamma_d^1(T) = n + \ell$ if and only if $T \cong P_d$ or $T \in \mathcal{T}_d$. -/
theorem mul_indepDistDomNum_eq_card_add_leafSet_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    (d + 2) * T.indepDistDomNum d = Fintype.card V + T.leafSet.ncard ↔
      Nonempty (T ≃g pathGraph d) ∨ IsPathCoronaTree T d := by
  classical
  constructor
  · intro heq
    have hcase := (trees_add_leafSet_aux (Fintype.card V) d hd hT rfl hn).2 heq
    rcases hcase with hcard_d | hpc
    · left
      have : Nonempty V := hT.connected.nonempty
      have hdiam_le : T.diam ≤ 2 * d := by
        obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
        obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x y
        have hsup := q.bypass.length_support
        have hcard_le := q.bypass_isPath.support_nodup.length_le_card
        have hlen : q.bypass.length = T.diam := le_antisymm
          ((q.length_bypass_le_length).trans (hq.trans hxy).le) (hxy ▸ T.dist_le _)
        omega
      have h1 := indepDistDomNum_eq_one_of_diam_le_two_mul hT (by omega) hdiam_le
      have hl : T.leafSet.ncard = 2 := by rw [h1, mul_one, hcard_d] at heq; omega
      have hiso := nonempty_iso_pathGraph_of_ncard_leafSet_eq_two hT hl
      exact hcard_d ▸ hiso
    · exact Or.inr hpc
  · rintro (hne | hpc)
    · obtain ⟨e⟩ := hne
      have hcard : Fintype.card V = d := by simpa using Fintype.card_congr e.toEquiv
      have hleaf : T.leafSet.ncard = 2 := by
        rw [← Set.ncard_image_of_injective T.leafSet e.injective, e.image_leafSet,
          ncard_leafSet_pathGraph hd]
      have hdiam_le : T.diam ≤ 2 * d := by
        have : Nonempty V := hT.connected.nonempty
        obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
        obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x y
        have hsup := q.bypass.length_support
        have hcard_le := q.bypass_isPath.support_nodup.length_le_card
        have hlen : q.bypass.length = T.diam := le_antisymm
          ((q.length_bypass_le_length).trans (hq.trans hxy).le) (hxy ▸ T.dist_le _)
        omega
      rw [indepDistDomNum_eq_one_of_diam_le_two_mul hT (by omega) hdiam_le, mul_one, hcard, hleaf]
    · obtain ⟨h1, m, _, h2, _, h4⟩ := ncard_leafSet_of_isPathCoronaTree hpc
      nlinarith

/-- **Claim C (`claim:path-support-vertex-n+l`)**: for $d \ge 2$, $1 \le i \le j$ with
$i \le d - 1$ and $j \le d$, and any finite tree $T$ of order $n \ge 2d + 2$ having a
$(P_i, P_j)$-support vertex, $(d + 2) \gamma_d^1(T) < n + \ell$. -/
theorem indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d i j : ℕ} (hd : 2 ≤ d)
    (hi1 : 1 ≤ i) (hid : i ≤ d - 1) (hj1 : 1 ≤ j) (hjd : j ≤ d) (hij : i ≤ j)
    (hn : 2 * d + 2 ≤ Fintype.card V) {v : V} (hdbl : IsDoublePathSupportVertex T i j v) :
    (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard :=
  indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex_of_ih hT hd hi1 hid hj1 hjd hij hn
    (fun hT' hdl _ ↦ mul_indepDistDomNum_le_card_add_leafSet hT' hd hdl) hdbl

/-- **Claim D (`claim:P_d-support-vertex-n+l`)**: for $d \ge 2$ and any finite tree $T$ of order
$n \ge 2d + 2$ having a $P_{d+1}$-support vertex, $(d + 2) \gamma_d^1(T) \le n + \ell$, and
equality forces $T \in \mathcal{T}_d$. -/
theorem indepDistDomNum_le_add_leafSet_of_isPathSupportVertex_succ.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * d + 2 ≤ Fintype.card V) {v : V} (hp : IsPathSupportVertex T (d + 1) v) :
    (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard ∧
      ((d + 2) * T.indepDistDomNum d = Fintype.card V + T.leafSet.ncard →
        IsPathCoronaTree T d) :=
  isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l hT hd hn (fun hT' hdl _ ↦
    ⟨mul_indepDistDomNum_le_card_add_leafSet hT' hd hdl, fun heq ↦ by
      rcases (mul_indepDistDomNum_eq_card_add_leafSet_iff hT' hd hdl).mp heq with hne | hpc
      · obtain ⟨e⟩ := hne
        exact Or.inl (by simpa using Fintype.card_congr e.toEquiv)
      · exact Or.inr hpc⟩) hp

/-- **Corollary 4.4 (`cor:trees-upper-bound+leaves-gamma_d^0`, inequality)**: for $d \ge 2$ and
any finite tree $T$ of order $n \ge d$ with $\ell$ leaves, $(d + 2) \gamma_d(T) \le n + \ell$. -/
theorem mul_distDomNum_le_card_add_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    (d + 2) * T.distDomNum d ≤ Fintype.card V + T.leafSet.ncard :=
  (Nat.mul_le_mul_left (d + 2) (T.distDomNum_le_indepDistDomNum_of_pos (by omega))).trans
    (mul_indepDistDomNum_le_card_add_leafSet hT hd hn)

/-- Division form of `mul_distDomNum_le_card_add_leafSet`:
$\gamma_d(T) \le (n + \ell) / (d + 2)$. -/
theorem distDomNum_le_card_add_leafSet_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    T.distDomNum d ≤ (Fintype.card V + T.leafSet.ncard) / (d + 2) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [mul_comm]
    exact mul_distDomNum_le_card_add_leafSet hT hd hn

/-- **Corollary 4.4 (`cor:trees-upper-bound+leaves-gamma_d^0`, equality characterization)**: for
$d \ge 2$ and any finite tree $T$ of order $n \ge d$ with $\ell$ leaves,
$(d + 2) \gamma_d(T) = n + \ell$ if and only if $T \cong P_d$ or $T \in \mathcal{T}_d$. -/
theorem mul_distDomNum_eq_card_add_leafSet_iff.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ Fintype.card V) :
    (d + 2) * T.distDomNum d = Fintype.card V + T.leafSet.ncard ↔
      Nonempty (T ≃g pathGraph d) ∨ IsPathCoronaTree T d := by
  constructor
  · intro heq
    have hle := T.distDomNum_le_indepDistDomNum_of_pos (by omega : 0 < d)
    have hup := mul_indepDistDomNum_le_card_add_leafSet hT hd hn
    have hind_eq : (d + 2) * T.indepDistDomNum d = Fintype.card V + T.leafSet.ncard := by
      have hmul := Nat.mul_le_mul_left (d + 2) hle
      omega
    exact (mul_indepDistDomNum_eq_card_add_leafSet_iff hT hd hn).mp hind_eq
  · rintro (hne | hpc)
    · obtain ⟨e⟩ := hne
      have : Nonempty V := hT.connected.nonempty
      have hpos := T.one_le_distDomNum_of_nonempty d
      have hle_ind : T.distDomNum d ≤ T.indepDistDomNum d :=
        T.distDomNum_le_indepDistDomNum_of_pos (by omega)
      have hcard : Fintype.card V = d := by simpa using Fintype.card_congr e.toEquiv
      have hleaf : T.leafSet.ncard = 2 := by
        rw [← Set.ncard_image_of_injective T.leafSet e.injective, e.image_leafSet,
          ncard_leafSet_pathGraph hd]
      have hind_eq := (mul_indepDistDomNum_eq_card_add_leafSet_iff hT hd hn).mpr (Or.inl ⟨e⟩)
      have hmul1 : (d + 2) * T.indepDistDomNum d = (d + 2) * 1 := by nlinarith
      have hind1 : T.indepDistDomNum d = 1 := Nat.mul_left_cancel (by omega) hmul1
      rw [show T.distDomNum d = 1 by omega, mul_one, hcard, hleaf]
    · obtain ⟨h1, m, _, h2, h3, _⟩ := ncard_leafSet_of_isPathCoronaTree hpc
      nlinarith

/-- **Corollary 4.5 (`cor:piecewise-function`)**: for $d \ge 2$ and any finite tree $T$ of order
$n$ with $\ell$ leaves satisfying $n \ge d + \ell$, we have $\gamma_d(T) \le \gamma_d^1(T)$ and
the piecewise leaf-count upper bound:
- $\gamma_d^1(T) \le (n - \ell) / d$ if $n < (d + 1)\ell$,
- $\gamma_d^1(T) \le n / (d + 1)$ if $n = (d + 1)\ell$,
- $\gamma_d^1(T) \le (n + \ell) / (d + 2)$ if $n > (d + 1)\ell$. -/
theorem piecewise_leaf_bounds {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {d : ℕ} (hd : 2 ≤ d) (hn : d + T.leafSet.ncard ≤ Fintype.card V) :
    T.distDomNum d ≤ T.indepDistDomNum d ∧
      (Fintype.card V < (d + 1) * T.leafSet.ncard →
        T.indepDistDomNum d ≤ (Fintype.card V - T.leafSet.ncard) / d) ∧
      (Fintype.card V = (d + 1) * T.leafSet.ncard →
        T.indepDistDomNum d ≤ Fintype.card V / (d + 1)) ∧
      ((d + 1) * T.leafSet.ncard < Fintype.card V →
        T.indepDistDomNum d ≤ (Fintype.card V + T.leafSet.ncard) / (d + 2)) := by
  refine ⟨T.distDomNum_le_indepDistDomNum_of_pos (by omega), ?_, ?_, ?_⟩
  · intro _
    exact indepDistDomNum_le_card_sub_leafSet_div hT hd (by omega)
  · intro heq
    have hl_pos : 1 ≤ T.leafSet.ncard := by nlinarith
    exact indepDistDomNum_le_div_of_isTree (by omega) hT (by omega)
  · intro _
    exact indepDistDomNum_le_card_add_leafSet_div hT hd (by omega)

/-- Sharpness witnesses in $\mathbb{N}$ for all three branches of Corollary `cor:piecewise-function`
when $d \ge 2$:
1. $P_{d + 2}$ satisfies $n < (d + 1)\ell$ and $\gamma_d = \gamma_d^1 = (n - \ell) / d = 1$.
2. $P_2 \circ P_d$ satisfies $n = (d + 1)\ell$ and $\gamma_d = \gamma_d^1 = n / (d + 1) = 2$.
3. $P_{2d + 3}$ satisfies $(d + 1)\ell < n$ and $\gamma_d = \gamma_d^1 = (n + \ell) / (d + 2) = 2$.
(See `Papers/arxiv_2508_12804/Errata.lean` for strict inequality `< (n + ℓ) / (d + 2)` in exact
rational/real arithmetic on Branch 3.) -/
theorem piecewise_leaf_bounds_sharp {d : ℕ} (hd : 2 ≤ d) :
    (let T₁ := pathGraph (d + 2)
     T₁.IsTree ∧ d + T₁.leafSet.ncard ≤ Fintype.card (Fin (d + 2)) ∧
       Fintype.card (Fin (d + 2)) < (d + 1) * T₁.leafSet.ncard ∧
       T₁.distDomNum d = (Fintype.card (Fin (d + 2)) - T₁.leafSet.ncard) / d ∧
       T₁.indepDistDomNum d = (Fintype.card (Fin (d + 2)) - T₁.leafSet.ncard) / d) ∧
    (let T₂ := pathCorona (pathGraph 2) d
     T₂.IsTree ∧ d + T₂.leafSet.ncard ≤ Fintype.card (Fin 2 ⊕ (Fin 2 × Fin d)) ∧
       Fintype.card (Fin 2 ⊕ (Fin 2 × Fin d)) = (d + 1) * T₂.leafSet.ncard ∧
       T₂.distDomNum d = Fintype.card (Fin 2 ⊕ (Fin 2 × Fin d)) / (d + 1) ∧
       T₂.indepDistDomNum d = Fintype.card (Fin 2 ⊕ (Fin 2 × Fin d)) / (d + 1)) ∧
    (let T₃ := pathGraph (2 * d + 3)
     T₃.IsTree ∧ d + T₃.leafSet.ncard ≤ Fintype.card (Fin (2 * d + 3)) ∧
       (d + 1) * T₃.leafSet.ncard < Fintype.card (Fin (2 * d + 3)) ∧
       T₃.distDomNum d = (Fintype.card (Fin (2 * d + 3)) + T₃.leafSet.ncard) / (d + 2) ∧
       T₃.indepDistDomNum d = (Fintype.card (Fin (2 * d + 3)) + T₃.leafSet.ncard) / (d + 2)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have htree : (pathGraph (d + 2)).IsTree := isTree_pathGraph.mpr (by omega)
    have hl : (pathGraph (d + 2)).leafSet.ncard = 2 := ncard_leafSet_pathGraph (by omega)
    have hdiam : (pathGraph (d + 2)).diam ≤ 2 * d := by
      obtain ⟨x, y, hxy⟩ := (pathGraph (d + 2)).exists_dist_eq_diam
      obtain ⟨q, hq⟩ := htree.connected.exists_walk_length_eq_dist x y
      have hsup := q.bypass.length_support
      have hcard_le := q.bypass_isPath.support_nodup.length_le_card
      have hlen : q.bypass.length = (pathGraph (d + 2)).diam := le_antisymm
        ((q.length_bypass_le_length).trans (hq.trans hxy).le) (hxy ▸ (pathGraph (d + 2)).dist_le _)
      rw [Fintype.card_fin] at hcard_le
      omega
    have hind1 := indepDistDomNum_eq_one_of_diam_le_two_mul htree (by omega) hdiam
    have hpos1 := (pathGraph (d + 2)).one_le_distDomNum_of_nonempty d
    have hle1 := (pathGraph (d + 2)).distDomNum_le_indepDistDomNum_of_pos (by omega : 0 < d)
    have hdom1 : (pathGraph (d + 2)).distDomNum d = 1 := by omega
    rw [Fintype.card_fin, hl, Nat.add_sub_cancel, Nat.div_self (by omega)]
    exact ⟨htree, by omega, by nlinarith, hdom1, hind1⟩
  · dsimp only
    have hpc : IsPathCoronaTree (pathCorona (pathGraph 2) d) d := by
      rw [isPathCoronaTree_iff]
      exact ⟨by omega, 2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by decide), ⟨Iso.refl⟩⟩
    have htree := hpc.isTree
    obtain ⟨h1, m, _, hm_l, hm_d, hm_i⟩ := ncard_leafSet_of_isPathCoronaTree hpc
    have hm2 : m = 2 := by
      have hc := card_pathCorona (V := Fin 2) d
      rw [Fintype.card_fin] at hc
      nlinarith
    have hc : Fintype.card (Fin 2 ⊕ (Fin 2 × Fin d)) = 2 * (d + 1) := by
      rw [card_pathCorona, Fintype.card_fin, mul_comm]
    rw [hc, hm_l, hm2, mul_comm (d + 1) 2, Nat.mul_div_left 2 (by omega : 0 < d + 1)]
    exact ⟨htree, by omega, rfl, by omega, by omega⟩
  · dsimp only
    have htree : (pathGraph (2 * d + 3)).IsTree := isTree_pathGraph.mpr (by omega)
    have hl : (pathGraph (2 * d + 3)).leafSet.ncard = 2 := ncard_leafSet_pathGraph (by omega)
    have hind_le : (pathGraph (2 * d + 3)).indepDistDomNum d ≤ 2 := by
      let a₀ : Fin (2 * d + 3) := ⟨0, by omega⟩
      let a₁ : Fin (2 * d + 3) := ⟨2 * d + 1, by omega⟩
      let S : Finset (Fin (2 * d + 3)) := {a₀, a₁}
      have hind : (pathGraph (2 * d + 3)).IsIndepSet (S : Set _) := by
        rintro x hx y hy hne hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, S] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hne rfl
        · rw [pathGraph_adj] at hadj; dsimp [a₀, a₁] at hadj; omega
        · rw [pathGraph_adj] at hadj; dsimp [a₀, a₁] at hadj; omega
        · exact hne rfl
      have hdom : (pathGraph (2 * d + 3)).IsDistDominatingSet d (S : Set _) := fun z ↦ by
        by_cases hz : z.val ≤ d
        · refine ⟨a₀, by simp [S], ?_⟩
          rw [← (htree.connected z a₀).coe_dist_eq_edist, pathGraph_dist]
          dsimp [a₀]; exact Nat.cast_le.mpr (by omega)
        · refine ⟨a₁, by simp [S], ?_⟩
          rw [← (htree.connected z a₁).coe_dist_eq_edist, pathGraph_dist]
          dsimp [a₁]; have := z.isLt; exact Nat.cast_le.mpr (by omega)
      have hne01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
        (Finset.card_pair hne01)
    have hdom_ge : 2 ≤ (pathGraph (2 * d + 3)).distDomNum d := by
      by_contra hlt
      have hle1 : (pathGraph (2 * d + 3)).distDomNum d ≤ 1 := by omega
      obtain ⟨D, hD, hDcard⟩ :=
        (pathGraph (2 * d + 3)).exists_isDistDominatingSet_card_eq_distDomNum d
      have hDpos : 1 ≤ D.card := by
        obtain ⟨w, hw, _⟩ := hD ⟨0, by omega⟩
        exact Finset.card_pos.mpr ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
      obtain ⟨w₀, hw₀, hd0⟩ := hD ⟨0, by omega⟩
      obtain ⟨w₁, hw₁, hd1⟩ := hD ⟨2 * d + 2, by omega⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw₀ hw₁
      rw [hw₀] at hd0
      rw [hw₁] at hd1
      rw [← (htree.connected ⟨0, by omega⟩ c).coe_dist_eq_edist, pathGraph_dist] at hd0
      rw [← (htree.connected ⟨2 * d + 2, by omega⟩ c).coe_dist_eq_edist, pathGraph_dist] at hd1
      have h0 : ((0 : ℤ) - c.val).natAbs ≤ d := by simpa using Nat.cast_le.mp hd0
      have h1 : ((2 * d + 2 : ℤ) - c.val).natAbs ≤ d := by simpa using Nat.cast_le.mp hd1
      omega
    have hle_mid := (pathGraph (2 * d + 3)).distDomNum_le_indepDistDomNum_of_pos (by omega : 0 < d)
    have hdiv : (2 * d + 3 + 2) / (d + 2) = 2 := by
      have hsum_eq : 2 * d + 3 + 2 = (d + 2) * 2 + 1 := by ring
      rw [hsum_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [Fintype.card_fin, hl, hdiv]
    exact ⟨htree, by omega, by omega, by omega, by omega⟩

end TreesUpperBoundLeavesPlus

end Papers.arxiv_2508_12804
