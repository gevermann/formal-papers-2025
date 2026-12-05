module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.PendentStarForts

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Minimal Forts in Trees and Forests Without Double Pendants

Formalization of Theorem 3.12 and Lemma 3.13 of Bonnie C. Jacob, *Well-failed graphs*
(`arXiv:2501.19357v1`), proved under standard Lean axioms:

1. **Every vertex in a double-pendant-free tree or forest lies in a minimal fort
   (`thm:nodoublependantstree`)**: `IsTree.exists_isMinimalFort_mem_of_no_doublePendant` and
   `IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant`.
2. **Every pair of leaves in a double-pendant-free tree lies in a common minimal fort
   (`lem:anyleaftoleaf`)**: `IsTree.exists_isMinimalFort_pair_of_isLeaf`.

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, lines 439–454):
- Theorem 3.12 (`\label{thm:nodoublependantstree}`, lines 439–441):
  `IsTree.exists_isMinimalFort_mem_of_no_doublePendant` and
  `IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant`.
- Lemma 3.13 (`\label{lem:anyleaftoleaf}`, lines 445–454):
  `IsTree.exists_isMinimalFort_pair_of_isLeaf`.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

section NoDoublePendantTrees

variable {V : Type*}

private lemma isLeaf_induce_starComplement {T : SimpleGraph V}
    {v : V} {k : ℕ} {L : Fin k → List V}
    (hv_hd : IsHighDegree T v) (hL : ∀ i, IsPendentPath T v (L i)) (i₀ : Fin k)
    {z : V} (hzU : z ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ) (hzl : T.IsLeaf z) :
    (T.induce (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ).IsLeaf ⟨z, hzU⟩ := by
  obtain ⟨w, hzw, huniq⟩ := hzl
  have hwU : w ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ := fun hw_not ↦ by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hw_not
    obtain ⟨i, hi, hwi⟩ := hw_not
    have hzv : z = v := by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hwi
      cases m with
      | zero =>
        rcases (hL i).adj_zero_or hzw.symm with rfl | ⟨h1, rfl⟩
        · rfl
        · exact absurd (List.getElem_mem h1) fun h1U ↦
            hzU (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h1U⟩⟩)
      | succ m =>
        rcases (hL i).adj_succ_or (by omega) hm hzw.symm with rfl | ⟨hn, rfl⟩
        · exact absurd (List.getElem_mem (by omega)) fun hmU ↦
            hzU (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hmU⟩⟩)
        · exact absurd (List.getElem_mem hn) fun hnU ↦
            hzU (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hnU⟩⟩)
    exact hv_hd.not_isLeaf (hzv ▸ ⟨w, hzw, huniq⟩)
  exact ⟨⟨w, hwU⟩, hzw, fun q hzq ↦ Subtype.ext (huniq q.1 hzq)⟩

private lemma isLeaf_last_of_mem_isPendentGenStar {T : SimpleGraph V}
    {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hv_hd : IsHighDegree T v) (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    {x : V} (hxR : x ∈ R) (hxl : T.IsLeaf x) :
    ∃ i : Fin k, x ∈ L i ∧ x = (L i)[(L i).length - 1]'(by have := (hL i).1; omega) := by
  rw [hR] at hxR
  rcases hxR with rfl | hmem
  · exact absurd hxl hv_hd.not_isLeaf
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨i, hxi⟩ := hmem
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
    by_cases hmlast : m + 1 = (L i).length
    · exact ⟨i, hxi, by congr 1; omega⟩
    · exfalso
      cases m with
      | zero =>
        have hadj1 := (hL i).2.2.2.2.1 0 (by omega)
        have hne_v : v ≠ (L i)[1] := fun h ↦ (hL i).2.2.1 (h ▸ List.getElem_mem (by omega))
        exact hne_v (hxl.eq_of_adj (hL i).2.2.2.1.symm hadj1)
      | succ m =>
        have hadj1 := (hL i).2.2.2.2.1 (m + 1) (by omega)
        have hadj0 : T.Adj (L i)[m + 1] (L i)[m] := by
          simpa using ((hL i).2.2.2.2.1 m (by omega)).symm
        have hidx := (List.nodup_iff_injective_getElem.mp (hL i).2.1)
          (a₁ := ⟨m, by omega⟩) (a₂ := ⟨m + 2, by omega⟩) (hxl.eq_of_adj hadj0 hadj1)
        simp at hidx

private lemma exists_isMinimalFort_pair_of_mem_isPendentGenStar_of_not_mem
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hv_hd : IsHighDegree T v) (hLinj : Function.Injective L)
    (hL : ∀ i, IsPendentPath T v (L i)) (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    (hno_edge : ∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ T.Adj x y)
    (hndp : ∀ z, ¬ HasDoublePendant T z)
    (ih_U : ∀ (i₀ : Fin k) (a b : V)
      (haU : a ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ)
      (hbU : b ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ),
      a ≠ b → T.IsLeaf a → T.IsLeaf b →
      ∃ W' : Set ↑((⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ),
        IsMinimalFort (T.induce _) W' ∧ ⟨a, haU⟩ ∈ W' ∧ ⟨b, hbU⟩ ∈ W')
    {a b : V} (ha : T.IsLeaf a) (hb : T.IsLeaf b) (haR : a ∈ R) (hbR : b ∉ R) :
    ∃ W : Set V, IsMinimalFort T W ∧ a ∈ W ∧ b ∈ W := by
  classical
  obtain ⟨i₁, ha_L, ha_last⟩ := isLeaf_last_of_mem_isPendentGenStar hv_hd hL hR haR ha
  have hdisj_legs : ∀ {i j : Fin k}, i ≠ j → Disjoint {y | y ∈ L i} {y | y ∈ L j} :=
    fun hij ↦ (hL _).disjoint_of_ne hT (hL _) (fun h ↦ hij (hLinj h))
  have hab : a ≠ b := fun h ↦ hbR (h ▸ haR)
  by_cases hlen_i1 : ∀ i : Fin k, i ≠ i₁ → 2 ≤ (L i).length
  · let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₁), {y | y ∈ L i})ᶜ
    have haU : a ∈ U := fun h ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨i, hne, hvi⟩ := h
      exact Set.disjoint_left.mp (hdisj_legs hne) hvi ha_L
    have hbU : b ∈ U := fun h ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨i, _, hvi⟩ := h
      exact hbR (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hvi⟩))
    obtain ⟨W', hW', haW', hbW'⟩ := ih_U i₁ a b haU hbU hab ha hb
    refine ⟨_, isMinimalFort_lift_of_isPendentGenStar hT hLinj hL hR hno_edge i₁ hlen_i1 W' hW',
      Or.inl ⟨⟨a, haU⟩, haW', rfl⟩, Or.inl ⟨⟨b, hbU⟩, hbW', rfl⟩⟩
  · push Not at hlen_i1
    obtain ⟨i_min, hne_imin, hlt2⟩ := hlen_i1
    have hl_imin : (L i_min).length = 1 := by have := (hL i_min).1; omega
    have hlen_imin : ∀ i : Fin k, i ≠ i_min → 2 ≤ (L i).length := by
      intro i hi
      by_contra hlt2'
      have hli1 : (L i).length = 1 := by have := (hL i).1; omega
      have hidx_i : (L i).length - 1 = 0 := by omega
      have hidx_imin : (L i_min).length - 1 = 0 := by omega
      have hlfi := (hL i).isLeaf_last; simp only [hidx_i] at hlfi
      have hlfimin := (hL i_min).isLeaf_last; simp only [hidx_imin] at hlfimin
      have hne0 : (L i)[0]'(hL i).1 ≠ (L i_min)[0]'(hL i_min).1 := fun h ↦
        hi (hLinj ((hL i).eq_of_getElem_zero_eq (hL i_min) h))
      exact hndp v ⟨(L i)[0]'(hL i).1, (L i_min)[0]'(hL i_min).1, hne0,
        ⟨(hL i).2.2.2.1, hlfi⟩, ⟨(hL i_min).2.2.2.1, hlfimin⟩⟩
    let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i_min), {y | y ∈ L i})ᶜ
    let x₀ : V := (L i_min)[0]'(hL i_min).1
    have hx₀U : x₀ ∈ U := fun h ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨i, hne, hxi⟩ := h
      exact Set.disjoint_left.mp (hdisj_legs hne) hxi (List.getElem_mem (hL i_min).1)
    have hbU : b ∈ U := fun h ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨i, _, hvi⟩ := h
      exact hbR (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hvi⟩))
    have hx₀_leaf : T.IsLeaf x₀ := by
      have hidx : (L i_min).length - 1 = 0 := by omega
      have hlf := (hL i_min).isLeaf_last; simp only [hidx] at hlf; exact hlf
    have hx₀_ne_b : x₀ ≠ b := fun h ↦
      hbR (h ▸ hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i_min, List.getElem_mem (hL i_min).1⟩))
    obtain ⟨W', hW', hx₀W', hbW'⟩ := ih_U i_min x₀ b hx₀U hbU hx₀_ne_b hx₀_leaf hb
    have hvU : v ∈ U := fun hv ↦ by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
      obtain ⟨i, _, hvi⟩ := hv; exact (hL i).2.2.1 hvi
    let vU : U := ⟨v, hvU⟩
    let x₀U : U := ⟨x₀, hx₀U⟩
    by_cases hvU_mem : vU ∈ W'
    · refine ⟨_, isMinimalFort_lift_of_isPendentGenStar hT hLinj hL hR hno_edge
          i_min hlen_imin W' hW',
        Or.inr ?_, Or.inl ⟨⟨b, hbU⟩, hbW', rfl⟩⟩
      refine ⟨hvU_mem, Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hne_imin.symm, ha_L, ?_⟩⟩⟩
      rw [ha_last]
      exact (mem_adjustedGenStarWhiteSet_leg_iff hT (hL i₁) (by have := (hL i₁).1; omega)).mpr
        (Or.inr (by have := (hL i₁).1; omega))
    · refine ⟨_, isMinimalFort_swap_len1_leg hT hLinj hL hR hno_edge hne_imin.symm hl_imin W' hW'
        hvU_mem hx₀W',
        Or.inr (ha_last ▸ mem_leafEndingWhiteSet_last (hL i₁).1),
        Or.inl ⟨⟨b, hbU⟩, ⟨hbW', fun h ↦ hx₀_ne_b (congrArg Subtype.val h).symm⟩, rfl⟩⟩

/-- **Theorem 3.12 (`thm:nodoublependantstree`)**: If a finite tree `T` has no double pendants,
then every vertex of `T` belongs to some minimal fort of `T`. -/
theorem IsTree.exists_isMinimalFort_mem_of_no_doublePendant [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hndp : ∀ v, ¬ HasDoublePendant T v) (x : V) :
    ∃ W : Set V, IsMinimalFort T W ∧ x ∈ W := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    classical
    have : Fintype V := Fintype.ofFinite V
    have hcard_pos : 0 < Nat.card V := by
      rw [Nat.card_eq_fintype_card]; exact @Fintype.card_pos V _ ⟨x⟩
    by_cases hcard1 : Nat.card V = 1
    · have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨Set.univ, ⟨⟨⟨x, Set.mem_univ x⟩, fun y hy _ ↦ hy (Set.mem_univ y)⟩,
        fun U hU hUfort ↦ ?_⟩, Set.mem_univ x⟩
      obtain ⟨y, hyU⟩ := hUfort.nonempty
      exact hU.ne (Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z y ▸ hyU)
    · by_cases hnohd : ∀ v, ¬ IsHighDegree T v
      · obtain ⟨e⟩ := exists_iso_pathGraph_of_no_highDegree hT (by omega) hnohd
        have hne3 : Nat.card V ≠ 3 := fun h3 ↦ by
          have e3 : T ≃g pathGraph 3 := h3 ▸ e
          have hdp3 : HasDoublePendant (pathGraph 3) 1 :=
            ⟨0, 2, by decide,
              ⟨by decide, ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩,
              ⟨by decide, ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩⟩
          exact hndp (e3.symm 1)
            ((hasDoublePendant_iff_of_iso e3 (e3.symm 1)).mpr (by simpa using hdp3))
        obtain ⟨W₀, hW₀, hex⟩ := forall_mem_exists_isMinimalFort_pathGraph (by omega) hne3 (e x)
        exact ⟨e.symm '' W₀,
          (isMinimalFort_image_iff_of_iso e.symm W₀).mpr hW₀,
          ⟨e x, hex, e.symm_apply_apply x⟩⟩
      · push Not at hnohd; obtain ⟨c, hc_hd⟩ := hnohd
        by_cases htwo : ∃ u v, u ≠ v ∧ IsHighDegree T u ∧ IsHighDegree T v
        · obtain ⟨R, _, _,
              ⟨v, k, L, hk2, hv_hd, hLinj, hL, hR, hne_out, hconn_out, hno_edge, _⟩, _⟩ :=
            IsTree.exists_two_isPendentGenStar hT htwo
          obtain ⟨i₀, hlen_ge2⟩ := exists_shortest_leg_of_no_doublePendant hk2 hLinj hL hndp
          let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ
          obtain ⟨hTreeU, hcard_lt, hno_dp_U, _, _⟩ :=
            induce_isPendentGenStar_props hT hk2 hv_hd hLinj hL hR
              hne_out hconn_out hno_edge hndp i₀
          have hvU : v ∈ U := fun hv ↦ by
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
            obtain ⟨i, _, hvi⟩ := hv; exact (hL i).2.2.1 hvi
          by_cases hxU : x ∈ U
          · obtain ⟨W', hW', hxW'⟩ :=
              ih (Nat.card U) (hn ▸ hcard_lt) hTreeU hno_dp_U ⟨x, hxU⟩ rfl
            refine ⟨_, isMinimalFort_lift_of_isPendentGenStar hT hLinj hL hR hno_edge
                i₀ hlen_ge2 W' hW',
              Or.inl ⟨⟨x, hxU⟩, hxW', rfl⟩⟩
          · obtain ⟨W', hW', hvW'⟩ :=
              ih (Nat.card U) (hn ▸ hcard_lt) hTreeU hno_dp_U ⟨v, hvU⟩ rfl
            simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
            obtain ⟨i, hi, hxi⟩ := hxU
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
            by_cases hadj_mem : (m + 1) % 2 = 0 ∨ m + 1 = (L i).length
            · refine ⟨_, isMinimalFort_lift_of_isPendentGenStar hT hLinj hL hR hno_edge
                  i₀ hlen_ge2 W' hW',
                Or.inr ⟨hvW', Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi,
                  (mem_adjustedGenStarWhiteSet_leg_iff hT (hL i) hm).mpr hadj_mem⟩⟩⟩⟩
            · exact ⟨standardTwoLegWhiteSet (L i) (L i₀),
                isMinimalFort_standardTwoLegWhiteSet hT (hL i) (hL i₀) (fun h ↦ hi (hLinj h)),
                Or.inl ⟨m, hm, rfl, Or.inl (by omega)⟩⟩
        · push Not at htwo
          exact forall_mem_exists_isMinimalFort_of_isGeneralizedStar_of_no_doublePendant
            ⟨hT, c, hc_hd, fun z hz ↦ by_contra fun hzc ↦ htwo z c hzc hz hc_hd⟩ hndp x

/-- **Theorem 3.12 (`thm:nodoublependantstree`) on forests**: If a finite acyclic graph (forest)
`F` has no double pendants, then every vertex of `F` belongs to some minimal fort of `F`. -/
theorem IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hndp : ∀ v, ¬ HasDoublePendant F v) (x : V) :
    ∃ W : Set V, IsMinimalFort F W ∧ x ∈ W := by
  classical
  let c := F.connectedComponentMk x
  let U : Set V := c.supp
  have htreeU : (F.induce U).IsTree := by
    have : Nonempty U := ⟨⟨x, rfl⟩⟩
    refine ⟨⟨fun a b ↦ ?_⟩, fun {a} cyc hcyc ↦ hF
      (cyc.map (Embedding.induce (G := F) U).toHom)
      (hcyc.map (Embedding.induce (G := F) U).injective)⟩
    have hreach : F.Reachable a.1 b.1 :=
      ConnectedComponent.exact (a.2.trans b.2.symm)
    obtain ⟨p⟩ := hreach
    let p_path := p.toPath
    have hsuppU : ∀ z ∈ p_path.1.support, z ∈ U := fun z hz ↦ by
      have hz_reach : F.Reachable a.1 z := Walk.reachable (p_path.1.takeUntil z hz)
      exact (ConnectedComponent.sound hz_reach).symm.trans a.2
    have lift : ∀ {u w : V} (q : F.Walk u w), (∀ z ∈ q.support, z ∈ U) →
        ∃ (hu : u ∈ U) (hw : w ∈ U), Nonempty ((F.induce U).Walk ⟨u, hu⟩ ⟨w, hw⟩) := by
      intro u w q; induction q with
      | @nil y => intro h; exact ⟨h y (by simp), h y (by simp), ⟨.nil⟩⟩
      | @cons u' v' w' hadj q' ih =>
        intro h
        obtain ⟨hv, hw, ⟨qU⟩⟩ := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
        exact ⟨h u' (by simp), hw,
          ⟨.cons (show (F.induce U).Adj ⟨u', h u' (by simp)⟩ ⟨_, hv⟩ from hadj) qU⟩⟩
    obtain ⟨_, _, ⟨qU⟩⟩ := lift p_path.1 hsuppU
    exact ⟨qU⟩
  have hclosed : ∀ (u : U) (y : V), F.Adj u.1 y → y ∈ U := fun u y huy ↦
    (ConnectedComponent.sound (Adj.reachable huy)).symm.trans u.2
  have hleaf_iff : ∀ u : U, (F.induce U).IsLeaf u ↔ F.IsLeaf u.1 := by
    intro u
    refine ⟨fun ⟨w, huw, huniq⟩ ↦ ⟨w.1, huw, fun z huz ↦ ?_⟩,
      fun ⟨w, huw, huniq⟩ ↦ ⟨⟨w, hclosed u w huw⟩, huw, fun z huz ↦ Subtype.ext (huniq z.1 huz)⟩⟩
    exact congrArg Subtype.val (huniq ⟨z, hclosed u z huz⟩ huz)
  have hndpU : ∀ u : U, ¬ HasDoublePendant (F.induce U) u :=
    fun u ⟨a, b, hab, ⟨hua, hla⟩, ⟨hub, hlb⟩⟩ ↦
      hndp u.1 ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hab,
        ⟨hua, (hleaf_iff a).mp hla⟩, ⟨hub, (hleaf_iff b).mp hlb⟩⟩
  obtain ⟨W', hW', hxW'⟩ :=
    IsTree.exists_isMinimalFort_mem_of_no_doublePendant htreeU hndpU ⟨x, rfl⟩
  refine ⟨Subtype.val '' W', ⟨?_, fun M hM hMfort ↦ hM.not_subset ?_⟩, ⟨x, rfl⟩, hxW', rfl⟩
  · obtain ⟨z₀, hz₀⟩ := hW'.1.nonempty
    refine ⟨⟨z₀.1, ⟨z₀, hz₀, rfl⟩⟩, fun z hzW ⟨w, ⟨hzw, hwW⟩, huniq⟩ ↦ ?_⟩
    obtain ⟨w', hw'W', rfl⟩ := hwW
    have hzU : z ∈ U := hclosed w' z hzw.symm
    refine hW'.1.2 ⟨z, hzU⟩ (fun hm ↦ hzW ⟨⟨z, hzU⟩, hm, rfl⟩)
      ⟨w', ⟨hzw, hw'W'⟩, fun q' ⟨hzq', hq'W'⟩ ↦ ?_⟩
    exact Subtype.ext (huniq q'.1 ⟨hzq', ⟨q', hq'W', rfl⟩⟩)
  · have hM_sub_U : M ⊆ U := fun z hzM ↦ by
      rcases hM.subset hzM with ⟨u, _, rfl⟩; exact u.2
    let M' : Set U := {u : U | u.1 ∈ M}
    have hM'_fort : IsFort (F.induce U) M' := by
      obtain ⟨z₀, hz₀M⟩ := hMfort.nonempty
      refine ⟨⟨⟨z₀, hM_sub_U hz₀M⟩, hz₀M⟩, fun u huM' ⟨w', ⟨huw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
      refine hMfort.2 u.1 huM' ⟨w'.1, ⟨huw', hw'M'⟩, fun z ⟨huz, hzM⟩ ↦ ?_⟩
      exact congrArg Subtype.val (huniq' ⟨z, hM_sub_U hzM⟩ ⟨huz, hzM⟩)
    have hM'_eq : M' = W' :=
      hW'.eq_of_isFort_subset hM'_fort (fun u huM' ↦ by
        obtain ⟨w', hw'W', heq⟩ := hM.subset huM'; exact Subtype.ext heq ▸ hw'W')
    rintro z ⟨u, huW', rfl⟩
    have huM' : u ∈ M' := hM'_eq ▸ huW'
    exact huM'

/-- **Lemma 3.13 (`lem:anyleaftoleaf`)**: If a finite tree `T` has no double pendants, then for any
pair of leaves `v₁, v₂` of `T`, there exists a minimal fort of `T` containing both `v₁` and
`v₂`. -/
theorem IsTree.exists_isMinimalFort_pair_of_isLeaf [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hndp : ∀ v, ¬ HasDoublePendant T v) {v₁ v₂ : V}
    (hv₁ : T.IsLeaf v₁) (hv₂ : T.IsLeaf v₂) :
    ∃ W : Set V, IsMinimalFort T W ∧ v₁ ∈ W ∧ v₂ ∈ W := by
  by_cases hv12 : v₁ = v₂
  · subst hv12
    obtain ⟨W, hW, hvW⟩ := IsTree.exists_isMinimalFort_mem_of_no_doublePendant hT hndp v₁
    exact ⟨W, hW, hvW, hvW⟩
  · obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing V with
    | ind n ih =>
      classical
      have : Fintype V := Fintype.ofFinite V
      by_cases hnohd : ∀ v, ¬ IsHighDegree T v
      · have hnt : Nontrivial V := ⟨⟨v₁, v₂, hv12⟩⟩
        have hcard2 : 2 ≤ Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hnt
        obtain ⟨e⟩ := exists_iso_pathGraph_of_no_highDegree hT hcard2 hnohd
        have hleaf_end : ∀ v, T.IsLeaf v → (e v).val = 0 ∨ (e v).val = Nat.card V - 1 := by
          intro v hlv
          have hle : (pathGraph (Nat.card V)).IsLeaf (e v) := (e.isLeaf_iff v).mp hlv
          by_contra hnot; push Not at hnot
          have hlt := (e v).isLt
          let a : Fin (Nat.card V) := ⟨(e v).val - 1, by omega⟩
          let b : Fin (Nat.card V) := ⟨(e v).val + 1, by omega⟩
          have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
          exact hab (hle.eq_of_adj (pathGraph_adj.mpr (Or.inr (by dsimp [a]; omega)))
            (pathGraph_adj.mpr (Or.inl (by dsimp [b]))))
        refine ⟨e.symm '' pathStandardWhiteSet (Nat.card V),
          (isMinimalFort_image_iff_of_iso e.symm _).mpr
            (isMinimalFort_pathStandardWhiteSet (by omega)),
          ⟨e v₁, ?_, e.symm_apply_apply v₁⟩, ⟨e v₂, ?_, e.symm_apply_apply v₂⟩⟩
        · rw [mem_pathStandardWhiteSet_iff, mem_pathStandardBlueSet_iff]
          rcases hleaf_end v₁ hv₁ with h | h <;> omega
        · rw [mem_pathStandardWhiteSet_iff, mem_pathStandardBlueSet_iff]
          rcases hleaf_end v₂ hv₂ with h | h <;> omega
      · push Not at hnohd; obtain ⟨c, hc_hd⟩ := hnohd
        by_cases htwo : ∃ u v, u ≠ v ∧ IsHighDegree T u ∧ IsHighDegree T v
        · obtain ⟨R, _, _,
              ⟨v, k, L, hk2, hv_hd, hLinj, hL, hR, hne_out, hconn_out, hno_edge, _⟩, _⟩ :=
            IsTree.exists_two_isPendentGenStar hT htwo
          have ih_U : ∀ (i₀ : Fin k) (a b : V)
              (haU : a ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ)
              (hbU : b ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ),
              a ≠ b → T.IsLeaf a → T.IsLeaf b →
              ∃ W' : Set ↑((⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ),
                IsMinimalFort (T.induce _) W' ∧ ⟨a, haU⟩ ∈ W' ∧ ⟨b, hbU⟩ ∈ W' := by
            intro i₀ a b haU hbU hab ha hb
            obtain ⟨hTreeU, hcard_lt, hno_dp_U, _, _⟩ :=
              induce_isPendentGenStar_props hT hk2 hv_hd hLinj hL hR
                hne_out hconn_out hno_edge hndp i₀
            exact ih (Nat.card _) (hn ▸ hcard_lt) hTreeU hno_dp_U
              (isLeaf_induce_starComplement hv_hd hL i₀ haU ha)
              (isLeaf_induce_starComplement hv_hd hL i₀ hbU hb)
              (Subtype.coe_ne_coe.mp hab) rfl
          by_cases hv1R : v₁ ∈ R
          · by_cases hv2R : v₂ ∈ R
            · obtain ⟨i₁, _, hv1_last⟩ := isLeaf_last_of_mem_isPendentGenStar hv_hd hL hR hv1R hv₁
              obtain ⟨i₂, _, hv2_last⟩ := isLeaf_last_of_mem_isPendentGenStar hv_hd hL hR hv2R hv₂
              have hi12 : i₁ ≠ i₂ := fun heq ↦ hv12 (hv1_last.trans (by simp [heq, hv2_last]))
              refine ⟨standardTwoLegWhiteSet (L i₁) (L i₂),
                isMinimalFort_standardTwoLegWhiteSet hT (hL i₁) (hL i₂) (fun h ↦ hi12 (hLinj h)),
                Or.inl ⟨(L i₁).length - 1, by have := (hL i₁).1; omega, hv1_last.symm,
                  Or.inr (by have := (hL i₁).1; omega)⟩,
                Or.inr ⟨(L i₂).length - 1, by have := (hL i₂).1; omega, hv2_last.symm,
                  Or.inr (by have := (hL i₂).1; omega)⟩⟩
            · exact exists_isMinimalFort_pair_of_mem_isPendentGenStar_of_not_mem
                hT hv_hd hLinj hL hR hno_edge hndp ih_U hv₁ hv₂ hv1R hv2R
          · by_cases hv2R : v₂ ∈ R
            · obtain ⟨W, hW, hv2W, hv1W⟩ :=
                exists_isMinimalFort_pair_of_mem_isPendentGenStar_of_not_mem
                  hT hv_hd hLinj hL hR hno_edge hndp ih_U hv₂ hv₁ hv2R hv1R
              exact ⟨W, hW, hv1W, hv2W⟩
            · obtain ⟨i₀, hlen_ge2⟩ := exists_shortest_leg_of_no_doublePendant hk2 hLinj hL hndp
              let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ
              have hv1U : v₁ ∈ U := fun h ↦ by
                simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
                obtain ⟨i, _, hvi⟩ := h
                exact hv1R (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hvi⟩))
              have hv2U : v₂ ∈ U := fun h ↦ by
                simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
                obtain ⟨i, _, hvi⟩ := h
                exact hv2R (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hvi⟩))
              obtain ⟨W', hW', hv1W', hv2W'⟩ := ih_U i₀ v₁ v₂ hv1U hv2U hv12 hv₁ hv₂
              refine ⟨_, isMinimalFort_lift_of_isPendentGenStar hT hLinj hL hR hno_edge
                  i₀ hlen_ge2 W' hW',
                Or.inl ⟨⟨v₁, hv1U⟩, hv1W', rfl⟩, Or.inl ⟨⟨v₂, hv2U⟩, hv2W', rfl⟩⟩
        · push Not at htwo
          have huniq_c : ∀ z, IsHighDegree T z → z = c := fun z hz ↦
            by_contra fun hzc ↦ htwo z c hzc hz hc_hd
          let N : Set V := T.neighborSet c
          have hleg_ex : ∀ u : N,
              ∃ L, IsPendentPath T c L ∧ ∃ (hL : 0 < L.length), L[0] = u.1 := fun u ↦
            exists_isPendentPath_of_no_highDegree hT u.2 fun z ⟨p, hp, hu⟩ hhz ↦ by
              have hzc : z = c := huniq_c z hhz; subst hzc; cases p with
              | nil => simp at hu; exact T.ne_of_adj u.2 hu.symm
              | @cons _ _ _ hzb q => exact (Walk.cons_isPath_iff hzb q |>.mp hp).2 q.end_mem_support
          choose L hL hlen h0 using hleg_ex
          have hL_ne : ∀ {u w : N}, u ≠ w → L u ≠ L w := fun {u w} huw heq ↦ huw (Subtype.ext
            ((h0 u).symm.trans (by simp [heq, h0 w])))
          have hleaf_leg : ∀ z, T.IsLeaf z →
              ∃ u : N, z ∈ L u ∧ z = (L u)[(L u).length - 1]'(by have := hlen u; omega) := by
            intro z hzl
            have hzc : z ≠ c := fun h ↦ hc_hd.not_isLeaf (h ▸ hzl)
            obtain ⟨w, hcw, q, hq, hc_not⟩ := exists_first_step_of_ne hT hzc
            let u : N := ⟨w, hcw⟩
            obtain ⟨q', hq', hc_not'⟩ :
                ∃ q' : T.Walk ((L u)[0]'(hlen u)) z, q'.IsPath ∧ c ∉ q'.support := by
              rw [h0 u]; exact ⟨q, hq, hc_not⟩
            have hzu := mem_isPendentPath_of_walk (hL u) (hlen u) q' hq' hc_not' (by omega)
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hzu
            by_cases hmlast : m + 1 = (L u).length
            · exact ⟨u, hzu, by congr 1; omega⟩
            · exfalso
              cases m with
              | zero =>
                have hadj1 := (hL u).2.2.2.2.1 0 (by omega)
                have hne_c : c ≠ (L u)[1] := fun h ↦ (hL u).2.2.1 (h ▸ List.getElem_mem (by omega))
                exact hne_c (hzl.eq_of_adj (hL u).2.2.2.1.symm hadj1)
              | succ m =>
                have hadj1 := (hL u).2.2.2.2.1 (m + 1) (by omega)
                have hadj0 : T.Adj (L u)[m + 1] (L u)[m] := by
                  simpa using ((hL u).2.2.2.2.1 m (by omega)).symm
                have hidx := (List.nodup_iff_injective_getElem.mp (hL u).2.1)
                  (a₁ := ⟨m, by omega⟩) (a₂ := ⟨m + 2, by omega⟩) (hzl.eq_of_adj hadj0 hadj1)
                simp at hidx
          obtain ⟨u₁, _, hv1_last⟩ := hleaf_leg v₁ hv₁
          obtain ⟨u₂, _, hv2_last⟩ := hleaf_leg v₂ hv₂
          have hu12 : u₁ ≠ u₂ := fun heq ↦ hv12 (hv1_last.trans (by simp [heq, hv2_last]))
          refine ⟨standardTwoLegWhiteSet (L u₁) (L u₂),
            isMinimalFort_standardTwoLegWhiteSet hT (hL u₁) (hL u₂) (hL_ne hu12),
            Or.inl ⟨(L u₁).length - 1, by have := hlen u₁; omega, hv1_last.symm,
              Or.inr (by have := hlen u₁; omega)⟩,
            Or.inr ⟨(L u₂).length - 1, by have := hlen u₂; omega, hv2_last.symm,
              Or.inr (by have := hlen u₂; omega)⟩⟩

end NoDoublePendantTrees

end Papers.arxiv_2501_19357
