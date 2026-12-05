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

public import Papers.arxiv_2508_12804.MaChenLeafLowerBound

/-!
# Payan–Xuong Characterization for $2 \gamma_1(T) = |V(T)|$

Complete proof of the classical Payan–Xuong characterization for finite trees $T$ of order
$n \ge 2$: $2\gamma_1(T) = n$ if and only if $T \cong K_2$ or $T \in \mathcal{T}_1$. Used in
Section 4 (`cor:trees-upper-bound-leaves-gamma_d^0`) of Csilla Bujtás, Vesna Iršič Chenoweth,
Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `two_mul_distDomNum_one_eq_iff`: $2\gamma_1(T) = |V(T)|$ iff $T \cong K_2$ or
  $T \in \mathcal{T}_1$, for every finite tree $T$ with $2 \le |V(T)|$.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Extension Lemmas at $d = 1$ -/

section PayanXuongExtensions

private lemma mem_nbrFinset' {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

private lemma isBridge_of_mem_cut'' {V : Type*} {G : SimpleGraph V} {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → a = u ∧ b = v) :
    G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  suffices ∀ {x y : V}, (G.deleteEdges {s(u, v)}).Walk x y → (x ∈ S ↔ y ∈ S) from
    hv ((this w).mp hu)
  intro x y q
  induction q with
  | nil => exact Iff.rfl
  | @cons a b _ hstep _ ih =>
      obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hstep
      have hiff : a ∈ S ↔ b ∈ S := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp [ha, hb]
        · obtain ⟨rfl, rfl⟩ := hcross a ha b hb hab
          exact absurd rfl hne
        · obtain ⟨rfl, rfl⟩ := hcross b hb a ha hab.symm
          exact absurd Sym2.eq_swap hne
        · simp [ha, hb]
      exact hiff.trans ih

private lemma isPathCoronaTree_one_of_small {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ v₁ v₂ : V} (h01 : T.Adj v₀ v₁) (h12 : T.Adj v₁ v₂)
    (hB1 : T.bridgeReachSet v₁ v₂ = {v₀, v₁})
    (hcard : Fintype.card V = 4)
    (e' : T.induce (T.bridgeReachSet v₂ v₁) ≃g pathGraph 2) :
    IsPathCoronaTree T 1 := by
  classical
  let S' := T.bridgeReachSet v₂ v₁
  have : Fintype S' := Fintype.ofFinite S'
  let v₂S : S' := ⟨v₂, T.self_mem_bridgeReachSet v₂ v₁⟩
  let i₂ := e' v₂S
  let j₂ : Fin 2 := if i₂ = 0 then 1 else 0
  have hij : (pathGraph 2).Adj i₂ j₂ := by
    dsimp [j₂]; split_ifs with h
    · simp [h, pathGraph_adj]
    · have hi1 : i₂ = 1 := Fin.ext (by have := i₂.isLt; have := Fin.val_ne_of_ne h; omega)
      simp [hi1, pathGraph_adj]
  let v₃S : S' := e'.symm j₂
  let v₃ : V := v₃S.1
  have h23 : T.Adj v₂ v₃ := by
    change (T.induce S').Adj v₂S v₃S
    rw [← e'.map_rel_iff]
    simpa [v₃S] using hij
  have h01_ne : v₀ ≠ v₁ := h01.ne
  have h23_ne : v₂ ≠ v₃ := h23.ne
  have hB1_not_S' : ∀ {a b : V}, a ∈ ({v₀, v₁} : Set V) → b ∈ S' → a ≠ b :=
    fun {a b} ha hb heq ↦ by
      have haB : a ∈ T.bridgeReachSet v₁ v₂ := hB1 ▸ ha
      exact (mem_bridgeReachSet_compl_iff hT h12 a).mp (heq ▸ hb) haB
  let invFun : Fin 2 ⊕ (Fin 2 × Fin 1) → V
    | .inl 0 => v₁
    | .inl 1 => v₂
    | .inr (0, _) => v₀
    | .inr (1, _) => v₃
  have hinv_inj : Function.Injective invFun := by
    rintro (a | ⟨a, i⟩) (b | ⟨b, j⟩) heq
    · fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hB1_not_S' (Or.inr rfl) (T.self_mem_bridgeReachSet v₂ v₁) heq)
      · exact False.elim (hB1_not_S' (Or.inr rfl) (T.self_mem_bridgeReachSet v₂ v₁) heq.symm)
      · rfl
    · fin_cases a <;> fin_cases b
      · exact False.elim (h01_ne.symm heq)
      · exact False.elim (hB1_not_S' (Or.inr rfl) v₃S.2 heq)
      · exact False.elim (hB1_not_S' (Or.inl rfl) (T.self_mem_bridgeReachSet v₂ v₁) heq.symm)
      · exact False.elim (h23_ne heq)
    · fin_cases a <;> fin_cases b
      · exact False.elim (h01_ne heq)
      · exact False.elim (hB1_not_S' (Or.inl rfl) (T.self_mem_bridgeReachSet v₂ v₁) heq)
      · exact False.elim (hB1_not_S' (Or.inr rfl) v₃S.2 heq.symm)
      · exact False.elim (h23_ne.symm heq)
    · fin_cases a <;> fin_cases b
      · rw [Fin.eq_zero i, Fin.eq_zero j]
      · exact False.elim (hB1_not_S' (Or.inl rfl) v₃S.2 heq)
      · exact False.elim (hB1_not_S' (Or.inl rfl) v₃S.2 heq.symm)
      · rw [Fin.eq_zero i, Fin.eq_zero j]
  let eqv := Equiv.ofBijective invFun ((Fintype.bijective_iff_injective_and_card invFun).mpr
    ⟨hinv_inj, by rw [card_pathCorona, Fintype.card_fin, hcard]⟩)
  have hcut := (hT.isBridge_of_adj h12).isBridgeCut_bridgeReachSet h12
  have hcross : ∀ a ∈ ({v₀, v₁} : Set V), ∀ b ∈ S', T.Adj a b ↔ a = v₁ ∧ b = v₂ := fun a ha b hb ↦
    ⟨fun h ↦ hcut.2.2.2 h (hB1 ▸ ha) ((mem_bridgeReachSet_compl_iff hT h12 b).mp hb),
     fun ⟨ha1, hb2⟩ ↦ by rw [ha1, hb2]; exact h12⟩
  have hno02 : ¬ T.Adj v₀ v₂ := fun h ↦
    h01_ne (hcross v₀ (Or.inl rfl) v₂ (T.self_mem_bridgeReachSet v₂ v₁) |>.mp h).1
  have hno03 : ¬ T.Adj v₀ v₃ := fun h ↦
    h01_ne (hcross v₀ (Or.inl rfl) v₃ v₃S.2 |>.mp h).1
  have hno13 : ¬ T.Adj v₁ v₃ := fun h ↦
    h23_ne (hcross v₁ (Or.inr rfl) v₃ v₃S.2 |>.mp h).2.symm
  have hno20 : ¬ T.Adj v₂ v₀ := fun h ↦ hno02 h.symm
  have hno31 : ¬ T.Adj v₃ v₁ := fun h ↦ hno13 h.symm
  have hiso : T ≃g pathCorona (pathGraph 2) 1 :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {x y} ↦ by
        suffices h : ∀ p q : Fin 2 ⊕ (Fin 2 × Fin 1),
            (pathCorona (pathGraph 2) 1).Adj p q ↔ T.Adj (invFun p) (invFun q) by
          have hxy := h (eqv.symm x) (eqv.symm y)
          change (pathCorona (pathGraph 2) 1).Adj (eqv.symm x) (eqv.symm y) ↔ T.Adj x y
          have hx : invFun (eqv.symm x) = x := eqv.apply_symm_apply x
          have hy : invFun (eqv.symm y) = y := eqv.apply_symm_apply y
          rwa [hx, hy] at hxy
        intro p q
        rcases p with a | ⟨a, i⟩ <;> rcases q with b | ⟨b, j⟩
        · fin_cases a <;> fin_cases b <;>
            simp [invFun, pathGraph_adj, h12, h12.symm]
        · fin_cases a <;> fin_cases b <;>
            simp [invFun, Fin.eq_zero j, h01.symm, h23, hno13, hno20]
        · fin_cases a <;> fin_cases b <;>
            simp [invFun, Fin.eq_zero i, h01, h23.symm, hno31, hno02]
        · fin_cases a <;> fin_cases b
          · simp [invFun, pathGraph_adj]
          · simpa [invFun] using hno03
          · simpa [invFun] using fun h ↦ hno03 h.symm
          · simp [invFun, pathGraph_adj] }
  rw [isPathCoronaTree_iff]
  exact ⟨le_rfl, 2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by decide), ⟨hiso⟩⟩

private lemma isPathCoronaTree_one_of_inl {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ v₁ v₂ : V} (h01 : T.Adj v₀ v₁) (h12 : T.Adj v₁ v₂)
    (hB1 : T.bridgeReachSet v₁ v₂ = {v₀, v₁})
    {m : ℕ} (hm : 2 ≤ m) {H : SimpleGraph (Fin m)} (hHtree : H.IsTree)
    (e' : T.induce (T.bridgeReachSet v₂ v₁) ≃g pathCorona H 1)
    (hcard_S' : Nat.card (T.bridgeReachSet v₂ v₁) + 2 = Fintype.card V)
    {w : Fin m} (h_ev : e' ⟨v₂, T.self_mem_bridgeReachSet v₂ v₁⟩ = .inl w) :
    IsPathCoronaTree T 1 := by
  classical
  let S' := T.bridgeReachSet v₂ v₁
  have : Fintype S' := Fintype.ofFinite S'
  let H' : SimpleGraph (Option (Fin m)) :=
    { Adj := fun x y ↦ match x, y with
        | none, none => False
        | none, some b => b = w
        | some a, none => a = w
        | some a, some b => H.Adj a b
      symm.symm := fun x y h ↦ by
        rcases x with _ | a <;> rcases y with _ | b <;> simp_all [adj_comm]
      loopless.irrefl := fun x h ↦ by rcases x with _ | a <;> simp_all }
  have hH'_tree : H'.IsTree := by
    have hreach : ∀ x : Option (Fin m), H'.Reachable x (some w) := by
      rintro (_ | a)
      · exact Adj.reachable rfl
      · exact (hHtree.connected a w).map ⟨some, fun h ↦ h⟩
    refine ⟨(connected_iff _).mpr ⟨fun x y ↦ (hreach x).trans (hreach y).symm, ⟨none⟩⟩, ?_⟩
    rw [isAcyclic_iff_forall_adj_isBridge]
    rintro (_ | a) (_ | b) hadj
    · exact False.elim hadj
    · have hbw : b = w := hadj
      exact isBridge_of_mem_cut'' {none} rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with _ | a' <;> rcases y with _ | b'
        · exact absurd rfl hy
        · change b' = w at hxy; exact ⟨rfl, congrArg some (hxy.trans hbw.symm)⟩
        · cases hx
        · cases hx
    · have haw : a = w := hadj
      rw [Sym2.eq_swap]
      exact isBridge_of_mem_cut'' {none} rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with _ | a' <;> rcases y with _ | b'
        · exact absurd rfl hy
        · change b' = w at hxy; exact ⟨rfl, congrArg some (hxy.trans haw.symm)⟩
        · cases hx
        · cases hx
    · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hHtree.isAcyclic hadj
      rw [isBridge_iff]; rintro ⟨q⟩; apply (isBridge_iff.mp hbr)
      suffices ∀ {x y : Option (Fin m)} (r : (H'.deleteEdges {s(some a, some b)}).Walk x y),
          (H.deleteEdges {s(a, b)}).Reachable (Option.elim x w id) (Option.elim y w id) from this q
      intro x y r
      induction r with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
          obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
          rcases p₁ with _ | a₁ <;> rcases p₂ with _ | a₂
          · exact False.elim hadj'
          · obtain rfl : a₂ = w := hadj'; exact ih
          · obtain rfl : a₁ = w := hadj'; exact ih
          · have hne'' : s(a₁, a₂) ∉ ({s(a, b)} : Set (Sym2 (Fin m))) := fun heq ↦ hne' <| by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            have hstep' : (H.deleteEdges {s(a, b)}).Adj a₁ a₂ :=
              deleteEdges_adj.mpr ⟨(hadj' : H.Adj a₁ a₂), hne''⟩
            exact (Adj.reachable hstep').trans ih
  let φ : Option (Fin m) ≃ Fin (m + 1) :=
    (Fintype.equivFin (Option (Fin m))).trans (finCongr (by simp))
  let H_fin : SimpleGraph (Fin (m + 1)) := H'.comap φ.symm
  have hφ : H' ≃g H_fin := { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [H_fin] }
  let invFun : Option (Fin m) ⊕ (Option (Fin m) × Fin 1) → V
    | .inl none => v₁
    | .inl (some a) => (e'.symm (.inl a)).1
    | .inr (none, _) => v₀
    | .inr (some a, _) => (e'.symm (.inr (a, 0))).1
  have hinv_inj : Function.Injective invFun := by
    have hside : ∀ (x : S') (y : T.bridgeReachSet v₁ v₂), x.1 ≠ y.1 := fun x y heq ↦
      (mem_bridgeReachSet_compl_iff hT h12 x.1).mp x.2 (by rw [heq]; exact y.2)
    have hv₀_B : v₀ ∈ T.bridgeReachSet v₁ v₂ := hB1 ▸ Or.inl rfl
    have hv₁_B : v₁ ∈ T.bridgeReachSet v₁ v₂ := T.self_mem_bridgeReachSet v₁ v₂
    rintro ((_ | a) | ⟨(_ | a), i⟩) ((_ | b) | ⟨(_ | b), j⟩) heq
    · rfl
    · exact False.elim (hside (e'.symm (.inl b)) ⟨v₁, hv₁_B⟩ heq.symm)
    · exact False.elim (h01.ne.symm heq)
    · exact False.elim (hside (e'.symm (.inr (b, 0))) ⟨v₁, hv₁_B⟩ heq.symm)
    · exact False.elim (hside (e'.symm (.inl a)) ⟨v₁, hv₁_B⟩ heq)
    · cases e'.symm.injective (Subtype.ext heq); rfl
    · exact False.elim (hside (e'.symm (.inl a)) ⟨v₀, hv₀_B⟩ heq)
    · cases e'.symm.injective (Subtype.ext heq)
    · exact False.elim (h01.ne heq)
    · exact False.elim (hside (e'.symm (.inl b)) ⟨v₀, hv₀_B⟩ heq.symm)
    · rw [Fin.eq_zero i, Fin.eq_zero j]
    · exact False.elim (hside (e'.symm (.inr (b, 0))) ⟨v₀, hv₀_B⟩ heq.symm)
    · exact False.elim (hside (e'.symm (.inr (a, 0))) ⟨v₁, hv₁_B⟩ heq)
    · cases e'.symm.injective (Subtype.ext heq)
    · exact False.elim (hside (e'.symm (.inr (a, 0))) ⟨v₀, hv₀_B⟩ heq)
    · have ha : a = b := congrArg Prod.fst (Sum.inr.inj (e'.symm.injective (Subtype.ext heq)))
      rw [ha, Fin.eq_zero i, Fin.eq_zero j]
  let eqv := Equiv.ofBijective invFun ((Fintype.bijective_iff_injective_and_card invFun).mpr
    ⟨hinv_inj, by
      have hc_S' : Fintype.card S' = 2 * m := by
        have h := Fintype.card_congr e'.toEquiv
        rw [card_pathCorona, Fintype.card_fin] at h; linarith
      have hc_eq : Nat.card (T.bridgeReachSet v₂ v₁) = Fintype.card S' :=
        Nat.card_eq_fintype_card
      rw [hc_eq, hc_S'] at hcard_S'
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      omega⟩)
  let iso_H : T ≃g pathCorona H' 1 :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {x y} ↦ by
        suffices h : ∀ p q : Option (Fin m) ⊕ (Option (Fin m) × Fin 1),
            (pathCorona H' 1).Adj p q ↔ T.Adj (invFun p) (invFun q) by
          have hxy := h (eqv.symm x) (eqv.symm y)
          change (pathCorona H' 1).Adj (eqv.symm x) (eqv.symm y) ↔ T.Adj x y
          have hx : invFun (eqv.symm x) = x := eqv.apply_symm_apply x
          have hy : invFun (eqv.symm y) = y := eqv.apply_symm_apply y
          rwa [hx, hy] at hxy
        intro p q
        have hcut := (hT.isBridge_of_adj h12).isBridgeCut_bridgeReachSet h12
        have hcross : ∀ (a : S') (b : T.bridgeReachSet v₁ v₂),
            T.Adj a.1 b.1 ↔ a.1 = v₂ ∧ b.1 = v₁ := fun a b ↦
          ⟨fun h ↦ hcut.2.2.2 h.symm b.2 ((mem_bridgeReachSet_compl_iff hT h12 a.1).mp a.2)
             |> fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
           fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; exact h12.symm⟩
        have hv₀_B : v₀ ∈ T.bridgeReachSet v₁ v₂ := hB1 ▸ Or.inl rfl
        have hv₁_B : v₁ ∈ T.bridgeReachSet v₁ v₂ := T.self_mem_bridgeReachSet v₁ v₂
        have hv_eq : e'.symm (.inl w) = ⟨v₂, T.self_mem_bridgeReachSet v₂ v₁⟩ := by
          apply e'.injective; rw [e'.apply_symm_apply, h_ev]
        have hne_v2 : ∀ a, (e'.symm (.inr (a, (0 : Fin 1)))).1 ≠ v₂ := fun a h ↦ by
          have h1 : e'.symm (.inr (a, 0)) = e'.symm (.inl w) := by
            rw [hv_eq]; exact Subtype.ext h
          cases e'.symm.injective h1
        rcases p with (_ | a) | ⟨(_ | a), i⟩ <;> rcases q with (_ | b) | ⟨(_ | b), j⟩
        · simp [invFun]
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inl, T.adj_comm, hcross (e'.symm (.inl b)) ⟨v₁, hv₁_B⟩]
          refine ⟨fun hbw ↦ ⟨by rw [hbw]; exact congrArg Subtype.val hv_eq, rfl⟩,
            fun ⟨hbv, _⟩ ↦ ?_⟩
          have h1 : e'.symm (.inl b) = e'.symm (.inl w) := by rw [hv_eq]; exact Subtype.ext hbv
          cases e'.symm.injective h1; rfl
        · simp [invFun, Fin.eq_zero j, h01.symm]
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inr, T.adj_comm, hcross (e'.symm (.inr (b, 0))) ⟨v₁, hv₁_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v2 b)⟩
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inl, hcross (e'.symm (.inl a)) ⟨v₁, hv₁_B⟩]
          refine ⟨fun haw ↦ ⟨by rw [haw]; exact congrArg Subtype.val hv_eq, rfl⟩,
            fun ⟨hav, _⟩ ↦ ?_⟩
          have h1 : e'.symm (.inl a) = e'.symm (.inl w) := by rw [hv_eq]; exact Subtype.ext hav
          cases e'.symm.injective h1; rfl
        · change (pathCorona H' 1).Adj (.inl (some a)) (.inl (some b)) ↔
            (T.induce S').Adj (e'.symm (.inl a)) (e'.symm (.inl b))
          rw [e'.symm.map_rel_iff]; simp [H']
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inr, hcross (e'.symm (.inl a)) ⟨v₀, hv₀_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hv⟩ ↦ absurd hv h01.ne⟩
        · change (pathCorona H' 1).Adj (.inl (some a)) (.inr (some b, j)) ↔
            (T.induce S').Adj (e'.symm (.inl a)) (e'.symm (.inr (b, 0)))
          rw [e'.symm.map_rel_iff, Fin.eq_zero j]; simp
        · simp [invFun, Fin.eq_zero i, h01]
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inl, T.adj_comm, hcross (e'.symm (.inl b)) ⟨v₀, hv₀_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hv⟩ ↦ absurd hv h01.ne⟩
        · simp [invFun, Fin.eq_zero i, Fin.eq_zero j]
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inr, T.adj_comm, hcross (e'.symm (.inr (b, 0))) ⟨v₀, hv₀_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hv⟩ ↦ absurd hv h01.ne⟩
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inl, hcross (e'.symm (.inr (a, 0))) ⟨v₁, hv₁_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v2 a)⟩
        · change (pathCorona H' 1).Adj (.inr (some a, i)) (.inl (some b)) ↔
            (T.induce S').Adj (e'.symm (.inr (a, 0))) (e'.symm (.inl b))
          rw [e'.symm.map_rel_iff, Fin.eq_zero i]; simp
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inr, hcross (e'.symm (.inr (a, 0))) ⟨v₀, hv₀_B⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hv⟩ ↦ absurd hv h01.ne⟩
        · change (pathCorona H' 1).Adj (.inr (some a, i)) (.inr (some b, j)) ↔
            (T.induce S').Adj (e'.symm (.inr (a, 0))) (e'.symm (.inr (b, 0)))
          rw [e'.symm.map_rel_iff, Fin.eq_zero i, Fin.eq_zero j]; simp }
  rw [isPathCoronaTree_iff]
  exact ⟨le_rfl, m + 1, H_fin, by omega, hφ.isTree_iff.mp hH'_tree,
    ⟨iso_H.trans (pathCoronaCongr hφ 1)⟩⟩

end PayanXuongExtensions

/-! ### 2. Main Payan–Xuong Characterization -/

section MainPayanXuong

private lemma two_mul_distDomNum_one_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 * T.distDomNum 1 ≤ Fintype.card V :=
  (Nat.mul_le_mul_left 2 (T.distDomNum_le_indepDistDomNum_of_pos (by decide))).trans
    (indepDistDomNum_le_of_connected_isBipartite (by decide) hT.connected hT.isBipartite hn)

private lemma two_mul_distDomNum_one_eq_iff_of_card.{u} :
    ∀ (n : ℕ), 2 ≤ n → ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      (2 * T.distDomNum 1 = n ↔ Nonempty (T ≃g pathGraph 2) ∨ IsPathCoronaTree T 1) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn V _ T hT hcard
  classical
  constructor
  · intro hext
    have : Nonempty V := hT.connected.nonempty
    rcases Nat.eq_or_lt_of_le hn with rfl | hn3
    · left
      let φ₂ : V ≃ Fin 2 := (Fintype.equivFin V).trans (finCongr hcard)
      have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by
        have := z.isLt
        by_cases hz0 : z.val = 0
        · exact Or.inl (Fin.ext hz0)
        · exact Or.inr (Fin.ext (by omega))
      have hne01 : φ₂.symm 0 ≠ φ₂.symm 1 := fun h ↦
        absurd (φ₂.symm.injective h) (by decide)
      have hadj01 : T.Adj (φ₂.symm 0) (φ₂.symm 1) := by
        obtain ⟨w⟩ := hT.connected (φ₂.symm 0) (φ₂.symm 1)
        suffices ∀ {a b : V} (q : T.Walk a b),
            a = φ₂.symm 0 → b = φ₂.symm 1 → T.Adj (φ₂.symm 0) (φ₂.symm 1) from this w rfl rfl
        intro a b q ha hb
        cases q with
        | nil => exact absurd (ha.symm.trans hb) hne01
        | @cons _ c _ hac _ =>
            rcases hfin2 (φ₂ c) with hc0 | hc1
            · have hc' : c = φ₂.symm 0 := (φ₂.eq_symm_apply).mpr hc0
              exact absurd (ha.trans hc'.symm) hac.ne
            · have hc' : c = φ₂.symm 1 := (φ₂.eq_symm_apply).mpr hc1
              rw [← ha, ← hc']; exact hac
      exact ⟨{ toEquiv := φ₂
               map_rel_iff' := fun {a b} ↦ by
                 rcases hfin2 (φ₂ a) with ha | ha <;> rcases hfin2 (φ₂ b) with hb | hb
                 · have ha' : a = φ₂.symm 0 := (φ₂.eq_symm_apply).mpr ha
                   have hb' : b = φ₂.symm 0 := (φ₂.eq_symm_apply).mpr hb
                   rw [ha, hb, ha', hb']
                   exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd h T.irrefl⟩
                 · have ha' : a = φ₂.symm 0 := (φ₂.eq_symm_apply).mpr ha
                   have hb' : b = φ₂.symm 1 := (φ₂.eq_symm_apply).mpr hb
                   rw [ha, hb, ha', hb']
                   exact ⟨fun _ ↦ hadj01, fun _ ↦ by simp [pathGraph_adj]⟩
                 · have ha' : a = φ₂.symm 1 := (φ₂.eq_symm_apply).mpr ha
                   have hb' : b = φ₂.symm 0 := (φ₂.eq_symm_apply).mpr hb
                   rw [ha, hb, ha', hb']
                   exact ⟨fun _ ↦ hadj01.symm, fun _ ↦ by simp [pathGraph_adj]⟩
                 · have ha' : a = φ₂.symm 1 := (φ₂.eq_symm_apply).mpr ha
                   have hb' : b = φ₂.symm 1 := (φ₂.eq_symm_apply).mpr hb
                   rw [ha, hb, ha', hb']
                   exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd h T.irrefl⟩ }⟩
    · right
      have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
      have hdiam_ge3 : 3 ≤ T.diam := by
        by_contra hlt
        have hle2 : T.diam ≤ 2 := by omega
        have h1 : T.indepDistDomNum 1 = 1 := by
          by_cases h1d : T.diam ≤ 1
          · obtain ⟨c⟩ := ‹Nonempty V›
            let S : Finset V := {c}
            have hdom : T.IsDistDominatingSet 1 (S : Set V) := fun z ↦
              ⟨c, by simp [S], by
                rw [← (hT.connected z c).coe_dist_eq_edist]
                exact Nat.cast_le.mpr ((T.dist_le_diam hne_top).trans h1d)⟩
            have hind : T.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ hne (by simp_all [S])
            have hle := (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
              (Finset.card_singleton c)
            have hge := (T.one_le_distDomNum_of_nonempty 1).trans
              (T.distDomNum_le_indepDistDomNum_of_pos (by decide))
            omega
          · have h2d : T.diam = 2 := by omega
            obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
            obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
            have hplen : p.length = 2 := hp.trans (hxy.trans h2d)
            let c := p.getVert 1
            have hxc : T.Adj x c := p.getVert_zero ▸ p.adj_getVert_succ (by omega)
            have hcy : T.Adj c y := by
              have hp2 : p.getVert 2 = y := hplen ▸ p.getVert_length
              simpa [c, hp2] using p.adj_getVert_succ (by omega : 1 < p.length)
            have hxy_ne : x ≠ y := fun h ↦ by subst h; simp at hxy; omega
            let S : Finset V := {c}
            have hdom : T.IsDistDominatingSet 1 (S : Set V) := fun z ↦ by
              by_cases hzc : z = c
              · subst hzc; exact ⟨c, by simp [S], by simp⟩
              · have hz_mem := (Set.ext_iff.mp (hT.biUnion_bridgeReachSet_neighborSet c) z).mpr hzc
                simp only [Set.mem_iUnion, mem_neighborSet] at hz_mem
                obtain ⟨u, hcu, hzu⟩ := hz_mem
                have hchoose : ∃ w : V, T.Adj c w ∧ w ≠ u ∧ w ∈ T.bridgeReachSet w c := by
                  by_cases hux : u = x
                  · exact ⟨y, hcy, fun h ↦ hxy_ne (hux.symm.trans h.symm),
                      T.self_mem_bridgeReachSet y c⟩
                  · exact ⟨x, hxc.symm, fun h ↦ hux h.symm, T.self_mem_bridgeReachSet x c⟩
                obtain ⟨w, hcw, hwu, hww⟩ := hchoose
                have hdist_eq := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor
                  hcu hcw hwu.symm hzu hww
                have hle_z := (T.dist_le_diam hne_top (u := z) (v := w)).trans hle2
                have hzu0 : T.dist z u = 0 := by omega
                have hzu_eq : z = u := hT.connected.dist_eq_zero_iff.mp hzu0
                subst hzu_eq
                exact ⟨c, by simp [S], (edist_eq_one_iff_adj.mpr hcu.symm).le⟩
            have hind : T.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ hne (by simp_all [S])
            have hle := (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
              (Finset.card_singleton c)
            have hge := (T.one_le_distDomNum_of_nonempty 1).trans
              (T.distDomNum_le_indepDistDomNum_of_pos (by decide))
            omega
        have hdom1 : T.distDomNum 1 ≤ 1 :=
          (T.distDomNum_le_indepDistDomNum_of_pos (by decide)).trans_eq h1
        omega
      obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
      obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
      have hps : p.length = T.diam := hp.trans hxy
      let v₀ := p.getVert 0
      let v₁ := p.getVert 1
      let v₂ := p.getVert 2
      have hv₀ : v₀ = x := p.getVert_zero
      have h01 : T.Adj v₀ v₁ := p.adj_getVert_succ (by omega)
      have h12 : T.Adj v₁ v₂ := p.adj_getVert_succ (by omega)
      have hy_B2 : y ∈ T.bridgeReachSet v₂ v₁ := by
        by_contra hno
        have hy_B1 := (mem_bridgeReachSet_compl_iff hT h12.symm y).mpr hno
        have hbr := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12)
          hy_B1 (T.self_mem_bridgeReachSet v₂ v₁)
        obtain ⟨_, hd1⟩ := walk_getVert_dist_split hT.connected p hp (k := 1) (by omega)
        obtain ⟨_, hd2⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
        change T.dist v₁ y = p.length - 1 at hd1
        change T.dist v₂ y = p.length - 2 at hd2
        rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := y) (v := v₁),
          SimpleGraph.dist_comm (u := y) (v := v₂)] at hbr
        omega
      have hv₁_dist : ∀ z ∈ T.bridgeReachSet v₁ v₂, T.dist z v₁ ≤ 1 := fun z hz ↦ by
        have hbr := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12) hz hy_B2
        obtain ⟨_, hd2⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
        change T.dist v₂ y = p.length - 2 at hd2
        have hle_diam := T.dist_le_diam hne_top (u := z) (v := y)
        omega
      have hv₀_B1 : v₀ ∈ T.bridgeReachSet v₁ v₂ := by
        by_contra hno
        have h02 := (hT.isBridge_of_adj h12).isBridgeCut_bridgeReachSet h12 |>.2.2.2 h01.symm
          (T.self_mem_bridgeReachSet v₁ v₂) hno
        have hv02 : v₀ = v₂ := h02.2
        obtain ⟨hd2, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
        change T.dist x v₂ = 2 at hd2
        rw [← hv₀, hv02, SimpleGraph.dist_self] at hd2
        omega
      have hv₀_ne1 : v₀ ≠ v₁ := h01.ne
      have hv₁_deg : T.degree v₁ = 2 := by
        by_contra hne_deg
        have hv₀_nbr : v₀ ∈ T.neighborFinset v₁ := mem_nbrFinset'.mpr h01.symm
        have hv₂_nbr : v₂ ∈ T.neighborFinset v₁ := mem_nbrFinset'.mpr h12
        have h02_ne : v₀ ≠ v₂ := fun h ↦ by
          obtain ⟨hd2, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
          change T.dist x v₂ = 2 at hd2
          rw [← hv₀, h, SimpleGraph.dist_self] at hd2; omega
        have hdeg2 : 2 ≤ T.degree v₁ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr ⟨_, hv₀_nbr, _, hv₂_nbr, h02_ne⟩
        have hdeg3 : 3 ≤ T.degree v₁ := by omega
        let S' := T.bridgeReachSet v₂ v₁
        have : Fintype S' := Fintype.ofFinite S'
        let T' := T.induce S'
        have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v₂ v₁
        have hsum := card_bridgeReachSet_compl_eq hT h12
        have hcard_S1 : 3 ≤ Nat.card (T.bridgeReachSet v₁ v₂) := by
          let B1 : Finset V := insert v₁ ((T.neighborFinset v₁).erase v₂)
          have hB1_sub : (B1 : Set V) ⊆ T.bridgeReachSet v₁ v₂ := fun z hz ↦ by
            rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, mem_nbrFinset'] at hz
            rcases hz with rfl | ⟨hz2, h1z⟩
            · exact T.self_mem_bridgeReachSet v₁ v₂
            · by_contra hno
              exact hz2 ((hT.isBridge_of_adj h12).isBridgeCut_bridgeReachSet h12 |>.2.2.2 h1z
                (T.self_mem_bridgeReachSet v₁ v₂) hno).2
          have hv₁_not_nbr : v₁ ∉ (T.neighborFinset v₁).erase v₂ := fun h ↦
            T.loopless.irrefl v₁ (mem_nbrFinset'.mp (Finset.mem_erase.mp h).2)
          have hB1_card : B1.card = T.degree v₁ := by
            rw [Finset.card_insert_of_notMem hv₁_not_nbr, Finset.card_erase_of_mem hv₂_nbr,
              SimpleGraph.card_neighborFinset_eq_degree]
            omega
          have hle := Set.ncard_le_ncard hB1_sub (Set.toFinite _)
          rw [Set.ncard_coe_finset, hB1_card] at hle
          rw [Nat.card_coe_set_eq]
          omega
        have hv3_S' : p.getVert 3 ∈ S' := by
          by_contra hno
          have hmem := (mem_bridgeReachSet_compl_iff hT h12.symm _).mpr hno
          have h1 := hv₁_dist _ hmem
          obtain ⟨hd3, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 3) (by omega)
          change T.dist x (p.getVert 3) = 3 at hd3
          have htri := hT.connected.dist_triangle (u := x) (v := v₁) (w := p.getVert 3)
          obtain ⟨hd1, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 1) (by omega)
          change T.dist x v₁ = 1 at hd1
          rw [SimpleGraph.dist_comm (u := v₁)] at htri
          omega
        have hv23_ne : v₂ ≠ p.getVert 3 := (p.adj_getVert_succ (by omega : 2 < p.length)).ne
        have hS'_2 : 2 ≤ Fintype.card S' := by
          have := Fintype.card_le_of_injective
            (fun b : Bool ↦ if b then (⟨v₂, T.self_mem_bridgeReachSet v₂ v₁⟩ : S')
              else ⟨p.getVert 3, hv3_S'⟩)
            (fun a b h ↦ by
              cases a <;> cases b <;> dsimp only at h
              · rfl
              · exact absurd (congrArg Subtype.val h) hv23_ne.symm
              · exact absurd (congrArg Subtype.val h) hv23_ne
              · rfl)
          simpa using this
        have hcard_S' : Fintype.card S' + 3 ≤ n := by
          have hc : Nat.card (T.bridgeReachSet v₂ v₁) = Fintype.card S' :=
            Nat.card_eq_fintype_card
          rw [hc, ← Nat.card_coe_set_eq, hcard] at hsum
          omega
        obtain ⟨D', hD', hD'_card⟩ := T'.exists_isDistDominatingSet_card_eq_distDomNum 1
        let D : Finset V := insert v₁ (D'.image Subtype.val)
        have hD_dom : T.IsDistDominatingSet 1 (D : Set V) := fun z ↦ by
          by_cases hzS : z ∈ S'
          · obtain ⟨w, hwD, hdw⟩ := hD' ⟨z, hzS⟩
            refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ hwD)), ?_⟩
            rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
          · have hzB1 := not_not.mp ((mem_bridgeReachSet_compl_iff hT h12 z).not.mp hzS)
            refine ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected z v₁).coe_dist_eq_edist]
            exact Nat.cast_le.mpr (hv₁_dist z hzB1)
        have hT_le : T.distDomNum 1 ≤ T'.distDomNum 1 + 1 := by
          calc T.distDomNum 1 ≤ D.card := distDomNum_le_of_isDistDominatingSet hD_dom
            _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
            _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ = T'.distDomNum 1 + 1 := by rw [hD'_card]
        have hT'_le := two_mul_distDomNum_one_le hT' hS'_2
        omega
      have hB1_eq : T.bridgeReachSet v₁ v₂ = {v₀, v₁} := by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ by
          rcases hz with rfl | rfl
          · exact hv₀_B1
          · exact T.self_mem_bridgeReachSet v₁ v₂⟩
        by_contra hno
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hno
        have h1z : T.Adj v₁ z := (dist_eq_one_iff_adj (G := T)).mp (by
          have h1 := hv₁_dist z hz
          have h0 : 0 < T.dist z v₁ := Nat.pos_of_ne_zero fun h ↦
            hno.2 (hT.connected.dist_eq_zero_iff.mp h)
          rw [SimpleGraph.dist_comm] at h0 h1
          omega)
        have hsub : ({v₀, v₂, z} : Finset V) ⊆ T.neighborFinset v₁ := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact mem_nbrFinset'.mpr h01.symm
          · exact mem_nbrFinset'.mpr h12
          · exact mem_nbrFinset'.mpr h1z
        have h02_ne : v₀ ≠ v₂ := fun h ↦ by
          obtain ⟨hd2, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
          change T.dist x v₂ = 2 at hd2; rw [← hv₀, h, SimpleGraph.dist_self] at hd2; omega
        have h2z_ne : v₂ ≠ z := fun h ↦
          not_mem_bridgeReachSet_right hT h12 (h ▸ hz)
        have hcard3 : 3 ≤ (T.neighborFinset v₁).card := by
          have hnot_v0 : v₀ ∉ ({v₂, z} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h0 | h0)
            · exact h02_ne h0
            · exact hno.1 h0.symm
          have hc : ({v₀, v₂, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem hnot_v0, Finset.card_pair h2z_ne]
          exact hc ▸ Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hv₁_deg] at hcard3
        omega
      let S' := T.bridgeReachSet v₂ v₁
      have : Fintype S' := Fintype.ofFinite S'
      let T' := T.induce S'
      have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v₂ v₁
      have hnc_B1 : (T.bridgeReachSet v₁ v₂).ncard = 2 := by
        rw [hB1_eq, Set.ncard_pair hv₀_ne1]
      have hsum := card_bridgeReachSet_compl_eq hT h12
      have hcard_S' : Fintype.card S' + 2 = n := by
        have hc : Nat.card (T.bridgeReachSet v₂ v₁) = Fintype.card S' :=
          Nat.card_eq_fintype_card
        rw [hc, hnc_B1, hcard] at hsum
        omega
      have hS'_2 : 2 ≤ Fintype.card S' := by omega
      obtain ⟨D', hD', hD'_card⟩ := T'.exists_isDistDominatingSet_card_eq_distDomNum 1
      let D : Finset V := insert v₁ (D'.image Subtype.val)
      have hD_dom : T.IsDistDominatingSet 1 (D : Set V) := fun z ↦ by
        by_cases hzS : z ∈ S'
        · obtain ⟨w, hwD, hdw⟩ := hD' ⟨z, hzS⟩
          refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hwD)), ?_⟩
          rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
        · have hzB1 := not_not.mp ((mem_bridgeReachSet_compl_iff hT h12 z).not.mp hzS)
          refine ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
          rw [← (hT.connected z v₁).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (hv₁_dist z hzB1)
      have hT_le : T.distDomNum 1 ≤ T'.distDomNum 1 + 1 := by
        calc T.distDomNum 1 ≤ D.card := distDomNum_le_of_isDistDominatingSet hD_dom
          _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = T'.distDomNum 1 + 1 := by rw [hD'_card]
      have hT'_le := two_mul_distDomNum_one_le hT' hS'_2
      have hext' : 2 * T'.distDomNum 1 = Fintype.card S' := by omega
      have hih := (ih (Fintype.card S') (by omega) hS'_2 hT' rfl).mp hext'
      rcases hih with h2 | hT'_1
      · obtain ⟨e'⟩ := h2
        have hcard2 : Fintype.card S' = 2 := by simpa using Fintype.card_congr e'.toEquiv
        exact isPathCoronaTree_one_of_small hT h01 h12 hB1_eq (by omega) e'
      · rw [isPathCoronaTree_iff] at hT'_1
        obtain ⟨_, m, H, hm, hHtree, ⟨e'⟩⟩ := hT'_1
        cases hev2 : e' ⟨v₂, T.self_mem_bridgeReachSet v₂ v₁⟩ with
        | inl w =>
            have hc_nat : Nat.card (T.bridgeReachSet v₂ v₁) = Fintype.card S' :=
              Nat.card_eq_fintype_card
            exact isPathCoronaTree_one_of_inl hT h01 h12 hB1_eq hm hHtree e'
              (by rw [hc_nat]; omega) hev2
        | inr wj =>
            rcases wj with ⟨w, j⟩
            have hj0 : j = 0 := Fin.eq_zero j
            subst hj0
            let w₀ : Fin m := if w = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hw₀_ne : w ≠ w₀ := by
              dsimp [w₀]; split_ifs with hw0
              · intro h; have := congrArg Fin.val h; rw [hw0] at this; simp at this
              · exact hw0
            obtain ⟨q_H⟩ := hHtree.connected w w₀
            obtain ⟨z₀, hwz₀⟩ : ∃ z₀ : Fin m, H.Adj w z₀ := by
              have hwalk : ∀ a b : Fin m, a ≠ b → H.Walk a b → ∃ c, H.Adj a c := by
                intro a b hne q; cases q with
                | nil => exact absurd rfl hne
                | cons hadj _ => exact ⟨_, hadj⟩
              exact hwalk w w₀ hw₀_ne q_H
            have hwz₀_ne : w ≠ z₀ := hwz₀.ne
            let rest : Finset (Fin m) := (Finset.univ.erase w).erase z₀
            let D_small : Finset V := insert v₁ (insert (e'.symm (.inl z₀)).1
              (rest.image fun z ↦ (e'.symm (.inr (z, 0))).1))
            have hdom_small : T.IsDistDominatingSet 1 (D_small : Set V) := fun y ↦ by
              by_cases hy : y ∈ S'
              · cases h_ey : e' ⟨y, hy⟩ with
                | inl z =>
                    by_cases hzw : z = w
                    · subst hzw
                      refine ⟨(e'.symm (.inl z₀)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                        (Finset.mem_insert_self _ _)), ?_⟩
                      have hadj_yx : T.Adj y (e'.symm (.inl z₀)).1 := by
                        have h1 : (pathCorona H 1).Adj (e' ⟨y, hy⟩) (e' (e'.symm (.inl z₀))) := by
                          rw [h_ey, e'.apply_symm_apply]; exact pathCorona_adj_inl_inl.mpr hwz₀
                        exact (e'.map_rel_iff).mp h1
                      exact (edist_eq_one_iff_adj.mpr hadj_yx).le
                    · by_cases hzz0 : z = z₀
                      · subst hzz0
                        refine ⟨(e'.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                          (Finset.mem_insert_self _ _)), ?_⟩
                        have h1 : (e'.symm (.inl z)).1 = y :=
                          congrArg Subtype.val (e'.symm_apply_eq.mpr h_ey.symm)
                        rw [h1]; simp
                      · have hz_rest : z ∈ rest :=
                          Finset.mem_erase.mpr ⟨hzz0, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩⟩
                        refine ⟨(e'.symm (.inr (z, 0))).1, Finset.mem_coe.mpr
                          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                        have hadj_yz : T.Adj y (e'.symm (.inr (z, 0))).1 := by
                          have h1 : (pathCorona H 1).Adj (e' ⟨y, hy⟩)
                              (e' (e'.symm (.inr (z, 0)))) := by
                            rw [h_ey, e'.apply_symm_apply]
                            exact pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩
                          exact (e'.map_rel_iff).mp h1
                        exact (edist_eq_one_iff_adj.mpr hadj_yz).le
                | inr zk =>
                    rcases zk with ⟨z, k⟩
                    have hk0 : k = 0 := Fin.eq_zero k
                    subst hk0
                    by_cases hzw : z = w
                    · subst hzw
                      have hy_eq : y = v₂ := congrArg Subtype.val
                        (e'.injective (h_ey.trans hev2.symm))
                      subst hy_eq
                      exact ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
                        (edist_eq_one_iff_adj.mpr h12.symm).le⟩
                    · by_cases hzz0 : z = z₀
                      · subst hzz0
                        refine ⟨(e'.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                          (Finset.mem_insert_self _ _)), ?_⟩
                        have hadj_yz : T.Adj y (e'.symm (.inl z)).1 := by
                          have h1 : (pathCorona H 1).Adj (e' ⟨y, hy⟩) (e' (e'.symm (.inl z))) := by
                            rw [h_ey, e'.apply_symm_apply]
                            exact pathCorona_adj_inr_inl.mpr ⟨rfl, rfl⟩
                          exact (e'.map_rel_iff).mp h1
                        exact (edist_eq_one_iff_adj.mpr hadj_yz).le
                      · have hz_rest : z ∈ rest :=
                          Finset.mem_erase.mpr ⟨hzz0, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩⟩
                        refine ⟨(e'.symm (.inr (z, 0))).1, Finset.mem_coe.mpr
                          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                            (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                        have h1 : (e'.symm (.inr (z, 0))).1 = y :=
                          congrArg Subtype.val (e'.symm_apply_eq.mpr h_ey.symm)
                        rw [h1]; simp
              · have hyB1 : y = v₀ ∨ y = v₁ := by
                  simpa [hB1_eq] using
                    not_not.mp ((mem_bridgeReachSet_compl_iff hT h12 y).not.mp hy)
                refine ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                rcases hyB1 with rfl | rfl
                · exact (edist_eq_one_iff_adj.mpr h01).le
                · simp
            have hD_small_card : D_small.card ≤ m := by
              have hr_card : rest.card = m - 2 := by
                rw [Finset.card_erase_of_mem
                    (Finset.mem_erase.mpr ⟨hwz₀_ne.symm, Finset.mem_univ z₀⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
                omega
              calc D_small.card ≤ (insert (e'.symm (.inl z₀)).1
                    (rest.image fun z ↦ (e'.symm (.inr (z, 0))).1)).card + 1 :=
                      Finset.card_insert_le _ _
                _ ≤ ((rest.image fun z ↦ (e'.symm (.inr (z, 0))).1).card + 1) + 1 :=
                      Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ rest.card + 2 :=
                      Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
                _ = m := by omega
            have hcard_S'_m : Fintype.card S' = 2 * m := by
              have h := Fintype.card_congr e'.toEquiv
              rw [card_pathCorona, Fintype.card_fin] at h; linarith
            have hle_D : T.distDomNum 1 ≤ m :=
              (distDomNum_le_of_isDistDominatingSet hdom_small).trans hD_small_card
            omega
  · rintro (h2_iso | hT1)
    · obtain ⟨e⟩ := h2_iso
      have h1 := e.distDomNum_eq 1
      have h2 := (pathGraph 2).one_le_distDomNum_of_nonempty 1
      have h3 := (pathGraph 2).distDomNum_le_indepDistDomNum_of_pos (by decide : 0 < 1)
      have h4 : (pathGraph 2).indepDistDomNum 1 = 1 := indepDistDomNum_pathGraph_two
      have hcard2 : Fintype.card V = 2 := by simpa using Fintype.card_congr e.toEquiv
      omega
    · have hval := (pathCoronaTree_domNum_eq hT1).1
      omega

/-- Payan–Xuong characterization: for a finite tree $T$ of order $n \ge 2$,
$2\gamma_1(T) = n$ if and only if $T \cong K_2$ or $T \in \mathcal{T}_1$. -/
theorem two_mul_distDomNum_one_eq_iff.{u} {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 * T.distDomNum 1 = Fintype.card V ↔
      Nonempty (T ≃g pathGraph 2) ∨ IsPathCoronaTree T 1 :=
  two_mul_distDomNum_one_eq_iff_of_card (Fintype.card V) hn hT rfl

end MainPayanXuong

end Papers.arxiv_2508_12804
