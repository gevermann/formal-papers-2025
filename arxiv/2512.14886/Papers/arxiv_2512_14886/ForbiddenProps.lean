module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Structural Properties of Forbidden Templates, Non-Chordality, and Simplicial Deletion

Proves the two structural remarks in Section 5 of Huang and Ye (arXiv:2512.14886):
- Every member of `ℱ` fails `IsPositiveBicliquePair` on all pairs of distinct vertices, so no
  realization has a signed simplicial edge (`IsChordalSignedBigraph.isCalFFree`).
- Deleting a signed simplicial edge from an `ℱ`-free signed bigraph preserves `ℱ`-freeness
  (`IsCalFFree.deleteEdges_singleton_of_isSignedSimplicialEdge`).
- Provides `containsTemplate_C2k_of_nat_adj` and equivalences identifying `W1..W4` with small
  `tadpoleTemplate` instances.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

section PositiveBicliquePair

/-- A pair `(a, b)` of template vertices satisfies `IsPositiveBicliquePair T a b` if every
neighbor of `b` distinct from `a` is adjacent in `T` to every neighbor of `a` distinct from `b`,
with no such cross-edge required to be negative. -/
def IsPositiveBicliquePair {W : Type*} (T : Template W) (a b : W) : Prop :=
  ∀ ⦃x⦄, T.toSimpleGraph.Adj b x → x ≠ a →
  ∀ ⦃y⦄, T.toSimpleGraph.Adj a y → y ≠ b →
    T.toSimpleGraph.Adj x y ∧ ¬ T.reqNeg.Adj x y

theorem isPositiveBicliquePair_iff {W : Type*} {T : Template W} {a b : W} :
    IsPositiveBicliquePair T a b ↔
      ∀ ⦃x⦄, T.toSimpleGraph.Adj b x → x ≠ a →
      ∀ ⦃y⦄, T.toSimpleGraph.Adj a y → y ≠ b →
        T.toSimpleGraph.Adj x y ∧ ¬ T.reqNeg.Adj x y := Iff.rfl

theorem IsPositiveBicliquePair.symm {W : Type*} {T : Template W} {a b : W}
    (h : IsPositiveBicliquePair T a b) : IsPositiveBicliquePair T b a :=
  fun _ hy hyb _ hx hxa ↦
    let ⟨hxy, hn⟩ := h hx hxa hy hyb
    ⟨hxy.symm, fun hn' ↦ hn hn'.symm⟩

theorem isPositiveBicliquePair_of_realizes_isSignedSimplicialAdj {W : Type*}
    {S : SignedSimpleGraph W} {T : Template W} (hST : S.Realizes T) {a b : W}
    (hsim : S.IsSignedSimplicialAdj a b) : IsPositiveBicliquePair T a b := by
  intro x hbx hxa y hay hyb
  have hx : x ∈ S.neighborSet b \ {a} :=
    ⟨by rw [S.mem_neighborSet, S.adj_def, hST.1]; exact hbx, hxa⟩
  have hy : y ∈ S.neighborSet a \ {b} :=
    ⟨by rw [S.mem_neighborSet, S.adj_def, hST.1]; exact hay, hyb⟩
  have hpos : S.PosAdj x y := hsim.2 hx hy
  refine ⟨by rw [← hST.1]; exact hpos.adj, fun hneg ↦ ?_⟩
  have hnegS : S.NegAdj x y := hST.2.2 hneg
  exact hnegS.not_posAdj hpos

theorem not_containsTemplate_of_isChordalSignedBigraph {V W : Type*} {G : SignedSimpleGraph V}
    {T : Template W} (hG : G.IsChordalSignedBigraph) (hnt : T.toSimpleGraph.edgeSet.Nonempty)
    (hno : ∀ a b : W, T.toSimpleGraph.Adj a b → ¬ IsPositiveBicliquePair T a b) :
    ¬ G.ContainsTemplate T := by
  rintro ⟨S, hST, ⟨e⟩⟩
  have hS : S.IsChordalSignedBigraph := e.isChordalSignedBigraph hG
  have hntS : S.IsNontrivial := by rw [isNontrivial_def, hST.1]; exact hnt
  obtain ⟨edge, hedge⟩ := hS.exists_isSignedSimplicialEdge hntS
  induction edge using Sym2.ind with | _ a b =>
    have hadj : S.IsSignedSimplicialAdj a b := isSignedSimplicialEdge_mk.mp hedge
    exact hno a b (hST.1 ▸ hadj.adj)
      (isPositiveBicliquePair_of_realizes_isSignedSimplicialAdj hST hadj)

theorem matchesTemplate_deleteEdges_or_isPositiveBicliquePair {V W : Type*}
    {G : SignedSimpleGraph V} {T : Template W} {u v : V} (hsim : G.IsSignedSimplicialAdj u v)
    {φ : W → V} (hm : (G.deleteEdges {s(u, v)}).MatchesTemplate T φ) :
    G.MatchesTemplate T φ ∨
      ∃ a b : W, a ≠ b ∧ φ a = u ∧ φ b = v ∧ IsPositiveBicliquePair T a b := by
  by_cases hsuv : ∃ a b : W, a ≠ b ∧ φ a = u ∧ φ b = v
  · right
    rcases hsuv with ⟨a, b, hab, rfl, rfl⟩
    refine ⟨a, b, hab, rfl, rfl, fun x hbx hxa y hay hyb ↦ ?_⟩
    have hx_del : (G.deleteEdges {s(φ a, φ b)}).Adj (φ b) (φ x) := (hm.2.1 b x).mp hbx
    have hy_del : (G.deleteEdges {s(φ a, φ b)}).Adj (φ a) (φ y) := (hm.2.1 a y).mp hay
    have hxG : φ x ∈ G.neighborSet (φ b) \ {φ a} :=
      ⟨((G.deleteEdges_adj _ _ _).mp hx_del).1, fun h ↦ hxa (hm.1 h)⟩
    have hyG : φ y ∈ G.neighborSet (φ a) \ {φ b} :=
      ⟨((G.deleteEdges_adj _ _ _).mp hy_del).1, fun h ↦ hyb (hm.1 h)⟩
    have hposG : G.PosAdj (φ x) (φ y) := hsim.2 hxG hyG
    have hsne : s(φ x, φ y) ≠ s(φ a, φ b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hx1, _⟩ | ⟨hx1, _⟩
      · exact hxa (hm.1 hx1)
      · exact hbx.ne' (hm.1 hx1)
    have hpos_del : (G.deleteEdges {s(φ a, φ b)}).PosAdj (φ x) (φ y) :=
      (G.deleteEdges_posAdj _ _ _).mpr ⟨hposG, hsne⟩
    refine ⟨(hm.2.1 x y).mpr hpos_del.adj, fun hneg ↦ ?_⟩
    exact (hm.2.2.2 x y hneg).not_posAdj hpos_del
  · left
    refine ⟨hm.1, fun a b ↦ ⟨fun h ↦ ((G.deleteEdges_adj _ _ _).mp ((hm.2.1 a b).mp h)).1,
      fun h ↦ (hm.2.1 a b).mpr ((G.deleteEdges_adj _ _ _).mpr ⟨h, fun heq ↦ hsuv ?_⟩)⟩,
      fun a b h ↦ ((G.deleteEdges_posAdj _ _ _).mp (hm.2.2.1 a b h)).1,
      fun a b h ↦ ((G.deleteEdges_negAdj _ _ _).mp (hm.2.2.2 a b h)).1⟩
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, b, fun hab ↦ h.ne (hab ▸ rfl), ha, hb⟩
    · exact ⟨b, a, fun hba ↦ h.ne (hba ▸ rfl), hb, ha⟩

theorem not_containsTemplate_deleteEdges_of_forall_not_pair {V W : Type*}
    {G : SignedSimpleGraph V} {T : Template W} {u v : V} (hsim : G.IsSignedSimplicialAdj u v)
    (hfree : ¬ G.ContainsTemplate T)
    (hno : ∀ a b : W, a ≠ b → ¬ IsPositiveBicliquePair T a b) :
    ¬ (G.deleteEdges {s(u, v)}).ContainsTemplate T := by
  rintro ⟨S, hST, ⟨e⟩⟩
  rcases matchesTemplate_deleteEdges_or_isPositiveBicliquePair hsim (hST.matchesTemplate e) with
    hm | ⟨a, b, hab, _, _, hp⟩
  · exact hfree ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩
  · exact hno a b hab hp

theorem not_isPositiveBicliquePair_of_bipartition {W : Type*} {T : Template W}
    (part : W → Fin 2) (hpart : ∀ ⦃u v⦄, T.toSimpleGraph.Adj u v → part u ≠ part v)
    {a b : W} (hab : part a = part b)
    (ha : ∃ y, T.toSimpleGraph.Adj a y) (hb : ∃ x, T.toSimpleGraph.Adj b x) :
    ¬ IsPositiveBicliquePair T a b := by
  intro hp
  have hna : ¬ T.toSimpleGraph.Adj a b := fun h ↦ hpart h hab
  obtain ⟨y, hay⟩ := ha
  obtain ⟨x, hbx⟩ := hb
  have hyb : y ≠ b := fun heq ↦ hna (heq ▸ hay)
  have hxa : x ≠ a := fun heq ↦ hna (heq ▸ hbx.symm)
  have hxy := (hp hbx hxa hay hyb).1
  have hx_ne := Fin.val_ne_of_ne (hpart hbx)
  have hy_ne := Fin.val_ne_of_ne (hpart hay)
  have hxy_ne := Fin.val_ne_of_ne (hpart hxy)
  have heq := congrArg Fin.val hab
  have := (part x).isLt; have := (part y).isLt
  have := (part a).isLt; have := (part b).isLt
  omega

end PositiveBicliquePair

section FiniteTemplateNoBiclique

private def isPosBicliqueBool {n : ℕ} (edges negEdges : List (Fin n × Fin n))
    (a b : Fin n) : Bool :=
  (List.finRange n).all fun x ↦
    !pairSym edges b x || x == a ||
      (List.finRange n).all fun y ↦
        !pairSym edges a y || y == b ||
          (pairSym edges x y && !pairSym negEdges x y)

private lemma not_isPositiveBicliquePair_of_bool {n : ℕ} {T : Template (Fin n)}
    (edges negEdges : List (Fin n × Fin n))
    (hadj : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hneg : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (hcheck : (List.finRange n).all (fun a ↦ (List.finRange n).all fun b ↦
      a == b || !isPosBicliqueBool edges negEdges a b) = true) :
    ∀ a b : Fin n, a ≠ b → ¬ IsPositiveBicliquePair T a b := by
  intro a b hab hp
  have h1 := List.all_eq_true.mp hcheck a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  have hfalse : isPosBicliqueBool edges negEdges a b = false := h2.resolve_left hab
  have htrue : isPosBicliqueBool edges negEdges a b = true := by
    simp only [isPosBicliqueBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, beq_iff_eq]
    intro x _
    by_cases hbx : pairSym edges b x = true
    · by_cases hxa : x = a
      · exact .inl (.inr hxa)
      · refine .inr fun y _ ↦ ?_
        by_cases hay : pairSym edges a y = true
        · by_cases hyb : y = b
          · exact .inl (.inr hyb)
          · have hxy := hp ((hadj b x).mpr hbx) hxa ((hadj a y).mpr hay) hyb
            refine .inr ⟨(hadj x y).mp hxy.1, ?_⟩
            cases hn : pairSym negEdges x y
            · rfl
            · exact absurd ((hneg x y).mpr hn) hxy.2
        · exact .inl (.inl (Bool.eq_false_iff.mpr hay))
    · exact .inl (.inl (Bool.eq_false_iff.mpr hbx))
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

theorem F1_not_isPositiveBicliquePair :
    ∀ a b : Fin 4, a ≠ b → ¬ IsPositiveBicliquePair F1 a b :=
  not_isPositiveBicliquePair_of_bool edgesF1 edgesF1 F1_adj_iff F1_reqNeg_adj
    (by rw [edgesF1_def]; decide)

theorem F2_not_isPositiveBicliquePair :
    ∀ a b : Fin 5, a ≠ b → ¬ IsPositiveBicliquePair F2 a b :=
  not_isPositiveBicliquePair_of_bool edgesF2 negF2 F2_adj_iff F2_reqNeg_adj
    (by rw [edgesF2_def, negF2_def]; decide)

theorem F3_not_isPositiveBicliquePair :
    ∀ a b : Fin 6, a ≠ b → ¬ IsPositiveBicliquePair F3 a b :=
  not_isPositiveBicliquePair_of_bool edgesF3 negF3 F3_adj_iff F3_reqNeg_adj
    (by rw [edgesF3_def, negF3_def]; decide)

theorem F4_not_isPositiveBicliquePair :
    ∀ a b : Fin 6, a ≠ b → ¬ IsPositiveBicliquePair F4 a b :=
  not_isPositiveBicliquePair_of_bool edgesF4 negF4 F4_adj_iff F4_reqNeg_adj
    (by rw [edgesF4_def, negF4_def]; decide)

theorem F5_not_isPositiveBicliquePair :
    ∀ a b : Fin 6, a ≠ b → ¬ IsPositiveBicliquePair F5 a b :=
  not_isPositiveBicliquePair_of_bool edgesF5 negF5 F5_adj_iff F5_reqNeg_adj
    (by rw [edgesF5_def, negF5_def]; decide)

theorem F6_not_isPositiveBicliquePair :
    ∀ a b : Fin 8, a ≠ b → ¬ IsPositiveBicliquePair F6 a b :=
  not_isPositiveBicliquePair_of_bool edgesF6 negF6 F6_adj_iff F6_reqNeg_adj
    (by rw [edgesF6_def, negF6_def]; decide)

theorem D_not_isPositiveBicliquePair :
    ∀ a b : Fin 6, a ≠ b → ¬ IsPositiveBicliquePair D a b :=
  not_isPositiveBicliquePair_of_bool edgesD negD D_adj_iff D_reqNeg_adj
    (by rw [edgesD_def, negD_def]; decide)

end FiniteTemplateNoBiclique

section CycleAndTadpoleNoBiclique

theorem cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      b.val = a.val + 1 ∨ a.val = b.val + 1 ∨
        (a.val = 0 ∧ b.val = n - 1) ∨ (b.val = 0 ∧ a.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']; have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro (h | h)
    · rcases le_or_gt b a with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; omega
    · rcases le_or_gt a b with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; omega
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · right; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega

private lemma cycleGraph_neighbors {n : ℕ} (hn : 5 ≤ n) (v : Fin n) :
    ∃ prev next : Fin n,
      (SimpleGraph.cycleGraph n).Adj v prev ∧
      (SimpleGraph.cycleGraph n).Adj v next ∧
      prev ≠ next ∧
      ∀ u, (SimpleGraph.cycleGraph n).Adj v u → u = prev ∨ u = next := by
  have hv := v.isLt
  refine ⟨if hv0 : 0 < v.val then ⟨v.val - 1, by omega⟩ else ⟨n - 1, by omega⟩,
    if hv1 : v.val + 1 < n then ⟨v.val + 1, hv1⟩ else ⟨0, by omega⟩, ?_, ?_, ?_, fun u hu ↦ ?_⟩
  · rw [cycleGraph_adj_iff_nat (by omega)]
    split_ifs with h0
    · right; left; simp; omega
    · right; right; left; exact ⟨by omega, rfl⟩
  · rw [cycleGraph_adj_iff_nat (by omega)]
    split_ifs with h1
    · left; simp
    · right; right; right; exact ⟨rfl, by omega⟩
  · split_ifs with h0 h1 <;> intro heq <;> have hval := congrArg Fin.val heq <;>
      dsimp only at hval <;> omega
  · rw [cycleGraph_adj_iff_nat (by omega)] at hu
    rcases hu with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; split_ifs with hv1 <;> exact Fin.ext (by dsimp; omega)
    · left; split_ifs with hv0 <;> exact Fin.ext (by dsimp; omega)
    · left; split_ifs with hv0 <;> exact Fin.ext (by dsimp; omega)
    · right; split_ifs with hv1 <;> exact Fin.ext (by dsimp; omega)

theorem C2k_not_isPositiveBicliquePair {k : ℕ} (hk : 3 ≤ k) :
    ∀ a b : Fin (2 * k), a ≠ b → ¬ IsPositiveBicliquePair (C2k k) a b := by
  intro a b hab hp
  obtain ⟨ap, an, hap, han, hapn, _⟩ := cycleGraph_neighbors (by omega : 5 ≤ 2 * k) a
  obtain ⟨bp, bn, hbp, hbn, hbpn, _⟩ := cycleGraph_neighbors (by omega : 5 ≤ 2 * k) b
  by_cases hadj : (SimpleGraph.cycleGraph (2 * k)).Adj a b
  · obtain ⟨y, hay, hyb⟩ : ∃ y, (SimpleGraph.cycleGraph (2 * k)).Adj a y ∧ y ≠ b :=
      if hy1 : ap = b then ⟨an, han, fun h ↦ hapn (hy1.trans h.symm)⟩ else ⟨ap, hap, hy1⟩
    obtain ⟨x, hbx, hxa⟩ : ∃ x, (SimpleGraph.cycleGraph (2 * k)).Adj b x ∧ x ≠ a :=
      if hx1 : bp = a then ⟨bn, hbn, fun h ↦ hbpn (hx1.trans h.symm)⟩ else ⟨bp, hbp, hx1⟩
    have hxy := (hp hbx hxa hay hyb).1
    have hc1 := (cycleGraph_adj_iff_nat (by omega) a b).mp hadj
    have hc2 := (cycleGraph_adj_iff_nat (by omega) a y).mp hay
    have hc3 := (cycleGraph_adj_iff_nat (by omega) b x).mp hbx
    have hc4 := (cycleGraph_adj_iff_nat (by omega) x y).mp hxy
    have := a.isLt; have := b.isLt; have := x.isLt; have := y.isLt
    have hx_val : x.val ≠ a.val := Fin.val_ne_of_ne hxa
    have hy_val : y.val ≠ b.val := Fin.val_ne_of_ne hyb
    have hab_val : a.val ≠ b.val := Fin.val_ne_of_ne hab
    have hxb_val : x.val ≠ b.val := Fin.val_ne_of_ne hbx.ne'
    have hya_val : y.val ≠ a.val := Fin.val_ne_of_ne hay.ne'
    rcases hc1 with h1 | h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hc2 with h2 | h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      rcases hc3 with h3 | h3 | ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;>
      rcases hc4 with h4 | h4 | ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩ <;> omega
  · have hxy1 := (hp hbp (fun h ↦ hadj (h ▸ hbp.symm)) han (fun h ↦ hadj (h ▸ han))).1
    have hxy2 := (hp hbp (fun h ↦ hadj (h ▸ hbp.symm)) hap (fun h ↦ hadj (h ▸ hap))).1
    obtain ⟨cp, cn, _, _, _, hc_nb⟩ := cycleGraph_neighbors (by omega : 5 ≤ 2 * k) bp
    rcases hc_nb b hbp.symm with rfl | rfl <;>
      rcases hc_nb an hxy1 with rfl | rfl <;>
      rcases hc_nb ap hxy2 with rfl | rfl
    · exact hapn rfl
    · exact hadj han
    · exact hadj hap
    · exact hapn rfl
    · exact hapn rfl
    · exact hadj hap
    · exact hadj han
    · exact hapn rfl

theorem tadpole_adj_w_y (s : TadpoleShape) :
    (tadpoleTemplate s).toSimpleGraph.Adj (tadpoleW s) (tadpoleY s) :=
  .inl ⟨rfl, .inl rfl⟩

theorem tadpole_adj_w_z (s : TadpoleShape) :
    (tadpoleTemplate s).toSimpleGraph.Adj (tadpoleW s) (tadpoleZ s) :=
  .inl ⟨rfl, .inr rfl⟩

theorem tadpole_adj_neck_y (s : TadpoleShape) :
    (tadpoleTemplate s).toSimpleGraph.Adj (tadpoleNeck s) (tadpoleY s) :=
  .inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))

theorem tadpole_adj_neck_z (s : TadpoleShape) :
    (tadpoleTemplate s).toSimpleGraph.Adj (tadpoleNeck s) (tadpoleZ s) :=
  .inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))

theorem tadpole_neg_neck_y (s : TadpoleShape) :
    (tadpoleTemplate s).reqNeg.Adj (tadpoleNeck s) (tadpoleY s) :=
  .inl ⟨rfl, .inl rfl⟩

theorem tadpole_neg_neck_z (s : TadpoleShape) :
    (tadpoleTemplate s).reqNeg.Adj (tadpoleNeck s) (tadpoleZ s) :=
  .inl ⟨rfl, .inr rfl⟩

theorem tadpole_adj_tail (s : TadpoleShape) {i j : Fin s.len}
    (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (tadpoleTemplate s).toSimpleGraph.Adj (.inr i) (.inr j) :=
  .inr (.inr (.inl ⟨i, j, rfl, rfl, hij⟩))

theorem tadpole_end_exists_adj (s : TadpoleShape) :
    ∃ u : TadpoleVert s, (tadpoleTemplate s).toSimpleGraph.Adj (tadpoleEnd s) u := by
  by_cases h1 : s.len = 1
  · refine ⟨tadpoleY s, ?_⟩
    have hend : tadpoleEnd s = tadpoleNeck s := by
      rw [tadpoleEnd_def, tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by omega))
    rw [hend]; exact tadpole_adj_neck_y s
  · have h2 : 2 ≤ s.len := by have := s.len_pos; omega
    rw [tadpoleEnd_def]
    exact ⟨.inr ⟨1, h2⟩, tadpole_adj_tail s (Or.inl rfl)⟩

theorem tadpole_exists_adj_ne_end (s : TadpoleShape) (v : TadpoleVert s) :
    ∃ u : TadpoleVert s, (tadpoleTemplate s).toSimpleGraph.Adj v u ∧ u ≠ tadpoleEnd s := by
  rcases v with a | ⟨i, hi⟩
  · fin_cases a
    · exact ⟨tadpoleY s, tadpole_adj_w_y s, tadpoleY_ne_end s⟩
    · exact ⟨tadpoleW s, (tadpole_adj_w_y s).symm, tadpoleW_ne_end s⟩
    · exact ⟨tadpoleW s, (tadpole_adj_w_z s).symm, tadpoleW_ne_end s⟩
  · by_cases hi0 : i = 0
    · obtain ⟨u, hu⟩ := tadpole_end_exists_adj s
      have heq : (Sum.inr ⟨i, hi⟩ : TadpoleVert s) = tadpoleEnd s := by
        rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext hi0)
      exact ⟨u, heq ▸ hu, fun he ↦ (tadpoleTemplate s).toSimpleGraph.ne_of_adj hu (he.symm ▸ rfl)⟩
    · by_cases hik : i + 1 = s.len
      · refine ⟨tadpoleY s, ?_, tadpoleY_ne_end s⟩
        have hneck : (Sum.inr ⟨i, hi⟩ : TadpoleVert s) = tadpoleNeck s := by
          rw [tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        rw [hneck]; exact tadpole_adj_neck_y s
      · refine ⟨.inr ⟨i + 1, by omega⟩, tadpole_adj_tail s (Or.inl rfl), ?_⟩
        rw [tadpoleEnd_def]; simp [Fin.ext_iff]

theorem tadpole_exists_adj (s : TadpoleShape) (v : TadpoleVert s) :
    ∃ u : TadpoleVert s, (tadpoleTemplate s).toSimpleGraph.Adj v u :=
  let ⟨u, hu, _⟩ := tadpole_exists_adj_ne_end s v; ⟨u, hu⟩

private lemma tadpole_not_adj_inr_y_not_neg (s : TadpoleShape) (j : Fin s.len) :
    ¬ ((tadpoleTemplate s).toSimpleGraph.Adj (.inr j) (tadpoleY s) ∧
       ¬ (tadpoleTemplate s).reqNeg.Adj (.inr j) (tadpoleY s)) := by
  rintro ⟨hadj, hneg⟩
  rw [tadpoleY_def, tadpoleTemplate_adj, tadpoleAdjPred_inr_inl] at hadj
  exact hneg (by rw [tadpoleY_def, tadpoleTemplate_reqNeg]; exact hadj)

private lemma tadpole_not_adj_inr_z_not_neg (s : TadpoleShape) (j : Fin s.len) :
    ¬ ((tadpoleTemplate s).toSimpleGraph.Adj (.inr j) (tadpoleZ s) ∧
       ¬ (tadpoleTemplate s).reqNeg.Adj (.inr j) (tadpoleZ s)) := by
  rintro ⟨hadj, hneg⟩
  rw [tadpoleZ_def, tadpoleTemplate_adj, tadpoleAdjPred_inr_inl] at hadj
  exact hneg (by rw [tadpoleZ_def, tadpoleTemplate_reqNeg]; exact hadj)

private lemma tadpole_not_adj_inr_w_not_neg (s : TadpoleShape) (j : Fin s.len) :
    ¬ ((tadpoleTemplate s).toSimpleGraph.Adj (.inr j) (tadpoleW s) ∧
       ¬ (tadpoleTemplate s).reqNeg.Adj (.inr j) (tadpoleW s)) := by
  rintro ⟨hadj, hneg⟩
  rw [tadpoleW_def, tadpoleTemplate_adj, tadpoleAdjPred_inr_inl] at hadj
  exact hneg (by rw [tadpoleW_def, tadpoleTemplate_reqNeg]; exact hadj)

private lemma tadpole_adj_inr_inr_iff (s : TadpoleShape) (i j : Fin s.len) :
    (tadpoleTemplate s).toSimpleGraph.Adj (.inr i) (.inr j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  (tadpoleTemplate_adj s _ _).trans (tadpoleAdjPred_inr_inr s i j)

private lemma tadpole_not_isPositiveBicliquePair_w (s : TadpoleShape) {b : TadpoleVert s}
    (hbw : tadpoleW s ≠ b) (hb_end : b ≠ tadpoleEnd s)
    (hp : IsPositiveBicliquePair (tadpoleTemplate s) (tadpoleW s) b) : False := by
  have hpne : tadpolePart s (tadpoleW s) ≠ tadpolePart s b := fun heq ↦
    not_isPositiveBicliquePair_of_bipartition (tadpolePart s)
      (fun _ _ h ↦ tadpolePart_valid s h) heq (tadpole_exists_adj s _) (tadpole_exists_adj s _) hp
  rcases b with c | ⟨i, hi⟩
  · fin_cases c
    · exact hbw rfl
    · exact (hp (tadpole_adj_neck_y s).symm (tadpoleNeck_ne_w s)
        (tadpole_adj_w_z s) (tadpoleZ_ne_y s)).2 (tadpole_neg_neck_z s)
    · exact (hp (tadpole_adj_neck_z s).symm (tadpoleNeck_ne_w s)
        (tadpole_adj_w_y s) (tadpoleY_ne_z s)).2 (tadpole_neg_neck_y s)
  · have hi0 : i ≠ 0 := fun h0 ↦
      hb_end (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
    by_cases hik : i = s.len - 1
    · apply hpne; rw [tadpolePart_w, tadpolePart_inr]; simp [hik]
    · have hi1 : i + 1 < s.len := by omega
      have hxb : (tadpoleTemplate s).toSimpleGraph.Adj (.inr ⟨i, hi⟩) (.inr ⟨i + 1, hi1⟩) :=
        tadpole_adj_tail s (Or.inl rfl)
      exact tadpole_not_adj_inr_y_not_neg s ⟨i + 1, hi1⟩
        (hp hxb (inr_ne_tadpoleW s _) (tadpole_adj_w_y s) (tadpoleY_ne_inr s _))

private lemma tadpole_not_isPositiveBicliquePair_yz (s : TadpoleShape) {a b : TadpoleVert s}
    (ha : a = tadpoleY s ∨ a = tadpoleZ s) (hab : a ≠ b) (hb_end : b ≠ tadpoleEnd s)
    (hp : IsPositiveBicliquePair (tadpoleTemplate s) a b) : False := by
  have hpne : tadpolePart s a ≠ tadpolePart s b := fun heq ↦
    not_isPositiveBicliquePair_of_bipartition (tadpolePart s)
      (fun _ _ h ↦ tadpolePart_valid s h) heq (tadpole_exists_adj s _) (tadpole_exists_adj s _) hp
  have ha_w : (tadpoleTemplate s).toSimpleGraph.Adj a (tadpoleW s) := by
    rcases ha with rfl | rfl
    exacts [(tadpole_adj_w_y s).symm, (tadpole_adj_w_z s).symm]
  have ha_neck : (tadpoleTemplate s).toSimpleGraph.Adj a (tadpoleNeck s) := by
    rcases ha with rfl | rfl
    exacts [(tadpole_adj_neck_y s).symm, (tadpole_adj_neck_z s).symm]
  have ha_ne_w : tadpoleW s ≠ a := by
    rcases ha with rfl | rfl
    exacts [tadpoleW_ne_y s, tadpoleW_ne_z s]
  have ha_ne_inr : ∀ k : Fin s.len, .inr k ≠ a := by
    intro k; rcases ha with rfl | rfl
    exacts [inr_ne_tadpoleY s k, inr_ne_tadpoleZ s k]
  rcases b with c | ⟨i, hi⟩
  · fin_cases c
    · apply tadpole_not_isPositiveBicliquePair_w s (Ne.symm hab)
      · rcases ha with rfl | rfl
        exacts [tadpoleY_ne_end s, tadpoleZ_ne_end s]
      · exact hp.symm
    · apply hpne; dsimp only; rcases ha with rfl | rfl <;> simp
    · apply hpne; dsimp only; rcases ha with rfl | rfl <;> simp
  · have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
      hb_end (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
    by_cases hik : i + 1 = s.len
    · have h2 : 2 ≤ s.len := by omega
      have hxb : (tadpoleTemplate s).toSimpleGraph.Adj
          (.inr ⟨i, hi⟩) (.inr ⟨s.len - 2, by omega⟩) :=
        tadpole_adj_tail s (Or.inr (by dsimp; omega))
      exact tadpole_not_adj_inr_w_not_neg s ⟨s.len - 2, by omega⟩
        (hp hxb (ha_ne_inr _) ha_w (tadpoleW_ne_inr s _))
    · have hxb : (tadpoleTemplate s).toSimpleGraph.Adj (.inr ⟨i, hi⟩) (.inr ⟨i - 1, by omega⟩) :=
        tadpole_adj_tail s (Or.inr (by dsimp; omega))
      have hne_neck : tadpoleNeck s ≠ .inr ⟨i, hi⟩ := by
        rw [tadpoleNeck_def]; intro h
        have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega
      have hxy := (hp hxb (ha_ne_inr _) ha_neck hne_neck).1
      rw [tadpoleNeck_def, tadpole_adj_inr_inr_iff] at hxy
      dsimp at hxy; omega

theorem tadpole_not_isPositiveBicliquePair_of_ne_end (s : TadpoleShape) {a b : TadpoleVert s}
    (ha_end : a ≠ tadpoleEnd s) (hb_end : b ≠ tadpoleEnd s) (hab : a ≠ b) :
    ¬ IsPositiveBicliquePair (tadpoleTemplate s) a b := by
  intro hp
  wlog hless : match a, b with
    | .inl _, .inl _ => True
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr i, .inr j => i.val < j.val generalizing a b
  · rcases a with c | i <;> rcases b with d | j
    · exact absurd trivial hless
    · exact absurd trivial hless
    · exact this hb_end ha_end hab.symm hp.symm trivial
    · have hji : j.val < i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hless)
        (Fin.val_ne_of_ne (fun heq ↦ hab (congrArg Sum.inr heq.symm)))
      exact this hb_end ha_end hab.symm hp.symm hji
  rcases a with c | ⟨i, hi⟩
  · fin_cases c
    · exact tadpole_not_isPositiveBicliquePair_w s hab hb_end hp
    · exact tadpole_not_isPositiveBicliquePair_yz s (Or.inl rfl) hab hb_end hp
    · exact tadpole_not_isPositiveBicliquePair_yz s (Or.inr rfl) hab hb_end hp
  · rcases b with d | ⟨j, hj⟩
    · exact False.elim hless
    · have hij : i < j := hless
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
        ha_end (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
      have hy0 : (tadpoleTemplate s).toSimpleGraph.Adj (.inr ⟨i, hi⟩) (.inr ⟨i - 1, by omega⟩) :=
        tadpole_adj_tail s (Or.inr (by dsimp; omega))
      have hyb : (Sum.inr ⟨i - 1, by omega⟩ : TadpoleVert s) ≠ .inr ⟨j, hj⟩ := by
        simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
      by_cases hjk : j + 1 = s.len
      · have hneck : (Sum.inr ⟨j, hj⟩ : TadpoleVert s) = tadpoleNeck s := by
          rw [tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        have hxb : (tadpoleTemplate s).toSimpleGraph.Adj (.inr ⟨j, hj⟩) (tadpoleY s) :=
          hneck ▸ tadpole_adj_neck_y s
        have hxy := hp hxb (tadpoleY_ne_inr s _) hy0 hyb
        exact tadpole_not_adj_inr_y_not_neg s ⟨i - 1, by omega⟩
          ⟨hxy.1.symm, fun hn ↦ hxy.2 hn.symm⟩
      · have hxb : (tadpoleTemplate s).toSimpleGraph.Adj (.inr ⟨j, hj⟩) (.inr ⟨j + 1, by omega⟩) :=
          tadpole_adj_tail s (Or.inl rfl)
        have hxa : (Sum.inr ⟨j + 1, by omega⟩ : TadpoleVert s) ≠ .inr ⟨i, hi⟩ := by
          simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
        have hxy := (hp hxb hxa hy0 hyb).1
        rw [tadpole_adj_inr_inr_iff] at hxy
        dsimp at hxy; omega

theorem sumTemplate_not_isPositiveBicliquePair (s₁ s₂ : TadpoleShape) :
    ∀ a b : SumVert s₁ s₂, a ≠ b → ¬ IsPositiveBicliquePair (sumTemplate s₁ s₂) a b := by
  intro a b hab hp
  have adj_inl {u v : TadpoleVert s₁} :
      (sumTemplate s₁ s₂).toSimpleGraph.Adj (.inl u) (.inl v) ↔
        (tadpoleTemplate s₁).toSimpleGraph.Adj u v := by
    constructor
    · rintro (⟨a, b, ha, hb, hp⟩ | ⟨c, d, hc, hd, hp⟩)
      · obtain rfl := Sum.inl.inj ha; obtain rfl := Sum.inl.inj hb; exact hp
      · simp only [inl_eq_sumInr_iff] at hc hd
        rcases hc with ⟨rfl, _⟩; rcases hd with ⟨rfl, _⟩
        exact False.elim ((tadpoleTemplate s₂).toSimpleGraph.loopless.irrefl _ hp)
    · intro h; exact .inl ⟨u, v, rfl, rfl, h⟩
  have adj_inr {u v : TadpoleVert s₂} :
      (sumTemplate s₁ s₂).toSimpleGraph.Adj (sumInr s₁ s₂ u) (sumInr s₁ s₂ v) ↔
        (tadpoleTemplate s₂).toSimpleGraph.Adj u v := by
    constructor
    · rintro (⟨a, b, ha, hb, hp⟩ | ⟨c, d, hc, hd, hp⟩)
      · simp only [sumInr_eq_inl_iff] at ha hb
        rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩
        exact False.elim ((tadpoleTemplate s₁).toSimpleGraph.loopless.irrefl _ hp)
      · obtain rfl := sumInr_injective s₁ s₂ hc
        obtain rfl := sumInr_injective s₁ s₂ hd
        exact hp
    · intro h; exact .inr ⟨u, v, rfl, rfl, h⟩
  have reqNeg_inl {u v : TadpoleVert s₁} :
      (sumTemplate s₁ s₂).reqNeg.Adj (.inl u) (.inl v) ↔
        (tadpoleTemplate s₁).reqNeg.Adj u v := by
    constructor
    · rintro (⟨a, b, ha, hb, hp⟩ | ⟨c, d, hc, hd, hp⟩)
      · obtain rfl := Sum.inl.inj ha; obtain rfl := Sum.inl.inj hb; exact hp
      · simp only [inl_eq_sumInr_iff] at hc hd
        rcases hc with ⟨rfl, _⟩; rcases hd with ⟨rfl, _⟩
        exact False.elim ((tadpoleTemplate s₂).reqNeg.loopless.irrefl _ hp)
    · intro h; exact .inl ⟨u, v, rfl, rfl, h⟩
  have reqNeg_inr {u v : TadpoleVert s₂} :
      (sumTemplate s₁ s₂).reqNeg.Adj (sumInr s₁ s₂ u) (sumInr s₁ s₂ v) ↔
        (tadpoleTemplate s₂).reqNeg.Adj u v := by
    constructor
    · rintro (⟨a, b, ha, hb, hp⟩ | ⟨c, d, hc, hd, hp⟩)
      · simp only [sumInr_eq_inl_iff] at ha hb
        rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩
        exact False.elim ((tadpoleTemplate s₁).reqNeg.loopless.irrefl _ hp)
      · obtain rfl := sumInr_injective s₁ s₂ hc
        obtain rfl := sumInr_injective s₁ s₂ hd
        exact hp
    · intro h; exact .inr ⟨u, v, rfl, rfl, h⟩
  have not_adj_split {u : TadpoleVert s₁} {v : TadpoleVert s₂}
      (hu : u ≠ tadpoleEnd s₁) (hv : v ≠ tadpoleEnd s₂) :
      ¬ (sumTemplate s₁ s₂).toSimpleGraph.Adj (.inl u) (sumInr s₁ s₂ v) := by
    rintro (⟨a, b, _, hb, _⟩ | ⟨c, d, hc, _, _⟩)
    · simp only [sumInr_eq_inl_iff] at hb; exact hv hb.1
    · simp only [inl_eq_sumInr_iff] at hc; exact hu hc.2
  have inr_surj_or : ∀ z : SumVert s₁ s₂,
      (∃ u, z = .inl u ∧ u ≠ tadpoleEnd s₁) ∨
      z = .inl (tadpoleEnd s₁) ∨
      (∃ v, z = sumInr s₁ s₂ v ∧ v ≠ tadpoleEnd s₂) := by
    intro z
    rcases z with u | (c | ⟨j, hj⟩)
    · by_cases hu : u = tadpoleEnd s₁
      · right; left; exact congrArg Sum.inl hu
      · left; exact ⟨u, rfl, hu⟩
    · right; right; exact ⟨.inl c, rfl, by rw [tadpoleEnd_def]; simp⟩
    · right; right
      refine ⟨.inr ⟨j + 1, by omega⟩, ?_, ?_⟩
      · rw [sumInr_inr_def]; simp
      · rw [tadpoleEnd_def]; simp [Fin.ext_iff]
  have mix_contra {u : TadpoleVert s₁} {v : TadpoleVert s₂} (hv : v ≠ tadpoleEnd s₂)
      (hp' : IsPositiveBicliquePair (sumTemplate s₁ s₂) (.inl u) (sumInr s₁ s₂ v)) : False := by
    obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ u
    obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ v
    have hyb : (.inl y₁ : SumVert s₁ s₂) ≠ sumInr s₁ s₂ v := by simp [hv]
    have hxa : sumInr s₁ s₂ x₂ ≠ .inl u := by simp [hx₂e]
    exact not_adj_split hy₁e hx₂e (hp' (adj_inr.mpr hx₂) hxa (adj_inl.mpr hy₁) hyb).1.symm
  rcases inr_surj_or a with ⟨u, rfl, hue⟩ | rfl | ⟨v, rfl, hve⟩
  · rcases inr_surj_or b with ⟨u', rfl, hu'e⟩ | rfl | ⟨v', rfl, hv'e⟩
    · refine tadpole_not_isPositiveBicliquePair_of_ne_end s₁ hue hu'e
        (fun h ↦ hab (congrArg Sum.inl h)) fun x hbx hxa y hay hyb ↦ ?_
      have h' := hp (adj_inl.mpr hbx) (fun h ↦ hxa (Sum.inl.inj h))
        (adj_inl.mpr hay) (fun h ↦ hyb (Sum.inl.inj h))
      exact ⟨adj_inl.mp h'.1, fun hn ↦ h'.2 (reqNeg_inl.mpr hn)⟩
    · obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ u
      obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ (tadpoleEnd s₂)
      have hxb : (sumTemplate s₁ s₂).toSimpleGraph.Adj
          (.inl (tadpoleEnd s₁)) (sumInr s₁ s₂ x₂) := by
        rw [← sumInr_end s₁ s₂]; exact adj_inr.mpr hx₂
      exact not_adj_split hy₁e hx₂e
        (hp hxb (by simp [hx₂e]) (adj_inl.mpr hy₁) (by simp [hy₁e])).1.symm
    · exact mix_contra hv'e hp
  · rcases inr_surj_or b with ⟨u', rfl, hu'e⟩ | rfl | ⟨v', rfl, hv'e⟩
    · obtain ⟨x₁, hx₁, hx₁e⟩ := tadpole_exists_adj_ne_end s₁ u'
      obtain ⟨y₂, hy₂, hy₂e⟩ := tadpole_exists_adj_ne_end s₂ (tadpoleEnd s₂)
      have hay : (sumTemplate s₁ s₂).toSimpleGraph.Adj
          (.inl (tadpoleEnd s₁)) (sumInr s₁ s₂ y₂) := by
        rw [← sumInr_end s₁ s₂]; exact adj_inr.mpr hy₂
      exact not_adj_split hx₁e hy₂e
        (hp (adj_inl.mpr hx₁) (by simp [hx₁e]) hay (by simp [hy₂e])).1
    · exact hab rfl
    · obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ (tadpoleEnd s₁)
      obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ v'
      exact not_adj_split hy₁e hx₂e
        (hp (adj_inr.mpr hx₂) (by simp [hx₂e]) (adj_inl.mpr hy₁) (by simp [hv'e])).1.symm
  · rcases inr_surj_or b with ⟨u', rfl, _⟩ | rfl | ⟨v', rfl, hv'e⟩
    · exact mix_contra hve hp.symm
    · obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ (tadpoleEnd s₁)
      obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ v
      exact not_adj_split hy₁e hx₂e
        (hp (adj_inl.mpr hy₁) (by simp [hve]) (adj_inr.mpr hx₂) (by simp [hx₂e])).1
    · refine tadpole_not_isPositiveBicliquePair_of_ne_end s₂ hve hv'e
        (fun h ↦ hab (congrArg (sumInr s₁ s₂) h)) fun x hbx hxa y hay hyb ↦ ?_
      have h' := hp (adj_inr.mpr hbx) (fun h ↦ hxa (sumInr_injective s₁ s₂ h))
        (adj_inr.mpr hay) (fun h ↦ hyb (sumInr_injective s₁ s₂ h))
      exact ⟨adj_inr.mp h'.1, fun hn ↦ h'.2 (reqNeg_inr.mpr hn)⟩

private lemma tadpolePart_y_ne_w (s : TadpoleShape) :
    tadpolePart s (tadpoleY s) ≠ tadpolePart s (tadpoleW s) := by
  intro heq
  rw [tadpolePart_y, tadpolePart_w] at heq
  rcases fin_two_eq_zero_or_one ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ with h | h <;>
    rw [h] at heq <;> revert heq <;> decide

theorem joinTemplate_not_isPositiveBicliquePair (s₁ s₂ : TadpoleShape) (xxAdj : Bool) :
    ∀ a b : JoinVert s₁ s₂, a ≠ b → ¬ IsPositiveBicliquePair (joinTemplate s₁ s₂ xxAdj) a b := by
  intro a b hab hp
  have not_cross {u : TadpoleVert s₁} {v : TadpoleVert s₂}
      (hu : u ≠ tadpoleEnd s₁) (hv : v ≠ tadpoleEnd s₂) :
      ¬ (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj (.inl u) (.inr v) := by
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    exacts [hu h1, hv h2]
  have pick_join2 : ∃ u₂ : TadpoleVert s₂, u₂ ≠ tadpoleEnd s₂ ∧
      joinPart s₁ s₂ xxAdj (.inr u₂) = 1 := by
    have hpy := tadpolePart_y_ne_w s₂
    have hjp : joinPart s₁ s₂ xxAdj (.inr (tadpoleY s₂)) ≠
        joinPart s₁ s₂ xxAdj (.inr (tadpoleW s₂)) := by
      cases xxAdj
      · exact hpy
      · intro heq; apply hpy; rw [joinPart_inr, joinPart_inr] at heq; simp only [↓reduceIte] at heq
        have h1 := (tadpolePart s₂ (tadpoleY s₂)).isLt
        have h2 := (tadpolePart s₂ (tadpoleW s₂)).isLt
        have hval := congrArg Fin.val heq
        rw [Fin.coe_sub_iff_le.mpr (by omega), Fin.coe_sub_iff_le.mpr (by omega)] at hval
        exact Fin.ext (by omega)
    rcases fin_two_eq_zero_or_one (joinPart s₁ s₂ xxAdj (.inr (tadpoleY s₂))) with hy0 | hy1
    · refine ⟨tadpoleW s₂, tadpoleW_ne_end s₂, ?_⟩
      rcases fin_two_eq_zero_or_one (joinPart s₁ s₂ xxAdj (.inr (tadpoleW s₂))) with hw0 | hw1
      · exact absurd (hy0.trans hw0.symm) hjp
      · exact hw1
    · exact ⟨tadpoleY s₂, tadpoleY_ne_end s₂, hy1⟩
  have pick_join1 : ∃ u₁ : TadpoleVert s₁, u₁ ≠ tadpoleEnd s₁ ∧
      joinPart s₁ s₂ xxAdj (.inl u₁) ≠ joinPart s₁ s₂ xxAdj (.inr (tadpoleEnd s₂)) := by
    have hpy := tadpolePart_y_ne_w s₁
    by_cases hy : joinPart s₁ s₂ xxAdj (.inl (tadpoleY s₁)) =
        joinPart s₁ s₂ xxAdj (.inr (tadpoleEnd s₂))
    · exact ⟨tadpoleW s₁, tadpoleW_ne_end s₁, fun hw ↦ hpy (hy.trans hw.symm)⟩
    · exact ⟨tadpoleY s₁, tadpoleY_ne_end s₁, hy⟩
  rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
  · by_cases hae : a₁ = tadpoleEnd s₁
    · subst hae
      have hbe : b₁ ≠ tadpoleEnd s₁ := fun h ↦ hab (congrArg Sum.inl h.symm)
      obtain ⟨u₂, hu₂e, hu₂⟩ := pick_join2
      obtain ⟨x₁, hx₁, hx₁e⟩ := tadpole_exists_adj_ne_end s₁ b₁
      have hay : (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj (.inl (tadpoleEnd s₁)) (.inr u₂) :=
        .inl ⟨rfl, hu₂⟩
      exact not_cross hx₁e hu₂e (hp ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hx₁)
        (fun h ↦ hx₁e (Sum.inl.inj h)) hay (by simp)).1
    · by_cases hbe : b₁ = tadpoleEnd s₁
      · subst hbe
        obtain ⟨u₂, hu₂e, hu₂⟩ := pick_join2
        obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ a₁
        have hbx : (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj (.inl (tadpoleEnd s₁)) (.inr u₂) :=
          .inl ⟨rfl, hu₂⟩
        exact not_cross hy₁e hu₂e (hp hbx (by simp)
          ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hy₁)
          (fun h ↦ hy₁e (Sum.inl.inj h))).1.symm
      · refine tadpole_not_isPositiveBicliquePair_of_ne_end s₁ hae hbe
          (fun h ↦ hab (congrArg Sum.inl h)) fun x hbx hxa y hay hyb ↦ ?_
        exact hp ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hbx) (fun h ↦ hxa (Sum.inl.inj h))
          ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hay) (fun h ↦ hyb (Sum.inl.inj h))
  · obtain ⟨y₁, hy₁, hy₁e⟩ := tadpole_exists_adj_ne_end s₁ a₁
    obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ b₂
    exact not_cross hy₁e hx₂e (hp ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hx₂) (by simp)
      ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hy₁) (by simp)).1.symm
  · obtain ⟨x₁, hx₁, hx₁e⟩ := tadpole_exists_adj_ne_end s₁ b₁
    obtain ⟨y₂, hy₂, hy₂e⟩ := tadpole_exists_adj_ne_end s₂ a₂
    exact not_cross hx₁e hy₂e (hp ((joinTemplate_adj _ _ _ (.inl _) (.inl _)).mpr hx₁) (by simp)
      ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hy₂) (by simp)).1
  · by_cases hae : a₂ = tadpoleEnd s₂
    · subst hae
      have hbe : b₂ ≠ tadpoleEnd s₂ := fun h ↦ hab (congrArg Sum.inr h.symm)
      obtain ⟨u₁, hu₁e, hu₁⟩ := pick_join1
      obtain ⟨x₂, hx₂, hx₂e⟩ := tadpole_exists_adj_ne_end s₂ b₂
      have hay : (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj (.inr (tadpoleEnd s₂)) (.inl u₁) :=
        .inr ⟨rfl, hu₁⟩
      exact not_cross hu₁e hx₂e (hp ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hx₂)
        (fun h ↦ hx₂e (Sum.inr.inj h)) hay (by simp)).1.symm
    · by_cases hbe : b₂ = tadpoleEnd s₂
      · subst hbe
        obtain ⟨u₁, hu₁e, hu₁⟩ := pick_join1
        obtain ⟨y₂, hy₂, hy₂e⟩ := tadpole_exists_adj_ne_end s₂ a₂
        have hbx : (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj (.inr (tadpoleEnd s₂)) (.inl u₁) :=
          .inr ⟨rfl, hu₁⟩
        exact not_cross hu₁e hy₂e (hp hbx (by simp)
          ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hy₂) (fun h ↦ hy₂e (Sum.inr.inj h))).1
      · refine tadpole_not_isPositiveBicliquePair_of_ne_end s₂ hae hbe
          (fun h ↦ hab (congrArg Sum.inr h)) fun x hbx hxa y hay hyb ↦ ?_
        exact hp ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hbx) (fun h ↦ hxa (Sum.inr.inj h))
          ((joinTemplate_adj _ _ _ (.inr _) (.inr _)).mpr hay) (fun h ↦ hyb (Sum.inr.inj h))

end CycleAndTadpoleNoBiclique

section NecessityAndDeletion

theorem not_containsTemplate_C2k_of_isChordalSignedBigraph {V : Type*} {G : SignedSimpleGraph V}
    (hG : G.IsChordalSignedBigraph) {k : ℕ} (hk : 3 ≤ k) : ¬ G.ContainsTemplate (C2k k) := by
  intro hc
  obtain ⟨f, _, _⟩ := containsTemplate_iff.mp hc
  exact (hG.isEmpty_cycleGraph_even k hk).false f

/-- Remark 1 of Section 5 (Huang–Ye): every chordal signed bigraph is `ℱ`-free. -/
theorem IsChordalSignedBigraph.isCalFFree {V : Type*} {G : SignedSimpleGraph V}
    (hG : G.IsChordalSignedBigraph) : IsCalFFree G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 2), (F1_adj_iff 0 2).mpr (by rw [edgesF1_def]; decide)⟩
      fun a b h ↦ F1_not_isPositiveBicliquePair a b h.ne
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 2), (F2_adj_iff 0 2).mpr (by rw [edgesF2_def]; decide)⟩
      fun a b h ↦ F2_not_isPositiveBicliquePair a b h.ne
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 2), (F3_adj_iff 0 2).mpr (by rw [edgesF3_def]; decide)⟩
      fun a b h ↦ F3_not_isPositiveBicliquePair a b h.ne
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 3), (F4_adj_iff 0 3).mpr (by rw [edgesF4_def]; decide)⟩
      fun a b h ↦ F4_not_isPositiveBicliquePair a b h.ne
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 3), (F5_adj_iff 0 3).mpr (by rw [edgesF5_def]; decide)⟩
      fun a b h ↦ F5_not_isPositiveBicliquePair a b h.ne
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 4), (F6_adj_iff 0 4).mpr (by rw [edgesF6_def]; decide)⟩
      fun a b h ↦ F6_not_isPositiveBicliquePair a b h.ne
  · exact fun _ hk ↦ not_containsTemplate_C2k_of_isChordalSignedBigraph hG hk
  · exact not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(0, 3), (D_adj_iff 0 3).mpr (by rw [edgesD_def]; decide)⟩
      fun a b h ↦ D_not_isPositiveBicliquePair a b h.ne
  · exact fun s₁ s₂ ↦ not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(.inl (tadpoleW s₁), .inl (tadpoleY s₁)), .inl ⟨_, _, rfl, rfl, tadpole_adj_w_y s₁⟩⟩
      fun a b h ↦ sumTemplate_not_isPositiveBicliquePair s₁ s₂ a b h.ne
  · exact fun s₁ s₂ xxAdj ↦ not_containsTemplate_of_isChordalSignedBigraph hG
      ⟨s(.inl (tadpoleW s₁), .inl (tadpoleY s₁)), tadpole_adj_w_y s₁⟩
      fun a b h ↦ joinTemplate_not_isPositiveBicliquePair s₁ s₂ xxAdj a b h.ne

/-- Remark 2 of Section 5 (Huang–Ye): deleting a signed simplicial edge from an `ℱ`-free signed
bigraph yields an `ℱ`-free signed bigraph. -/
theorem IsCalFFree.deleteEdges_singleton_of_isSignedSimplicialEdge {V : Type*}
    {G : SignedSimpleGraph V} (hG : IsCalFFree G) {e : Sym2 V} (he : G.IsSignedSimplicialEdge e) :
    IsCalFFree (G.deleteEdges {e}) := by
  induction e using Sym2.ind with | _ u v =>
    have hsim : G.IsSignedSimplicialAdj u v := isSignedSimplicialEdge_mk.mp he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.1
        F1_not_isPositiveBicliquePair
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.1
        F2_not_isPositiveBicliquePair
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.2.1
        F3_not_isPositiveBicliquePair
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.2.2.1
        F4_not_isPositiveBicliquePair
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.2.2.2.1
        F5_not_isPositiveBicliquePair
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.2.2.2.2.1
        F6_not_isPositiveBicliquePair
    · exact fun k hk ↦ not_containsTemplate_deleteEdges_of_forall_not_pair hsim
        (hG.2.2.2.2.2.2.1 k hk) (C2k_not_isPositiveBicliquePair hk)
    · exact not_containsTemplate_deleteEdges_of_forall_not_pair hsim hG.2.2.2.2.2.2.2.1
        D_not_isPositiveBicliquePair
    · exact fun s₁ s₂ ↦ not_containsTemplate_deleteEdges_of_forall_not_pair hsim
        (hG.2.2.2.2.2.2.2.2.1 s₁ s₂) (sumTemplate_not_isPositiveBicliquePair s₁ s₂)
    · exact fun s₁ s₂ xxAdj ↦ not_containsTemplate_deleteEdges_of_forall_not_pair hsim
        (hG.2.2.2.2.2.2.2.2.2 s₁ s₂ xxAdj) (joinTemplate_not_isPositiveBicliquePair s₁ s₂ xxAdj)

end NecessityAndDeletion

section TadpoleAndCycleConstructors

theorem containsTemplate_C2k_of_nat_adj {V : Type*} {G : SignedSimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ i : Fin (2 * k), G.Adj (f i) (f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩))
    (hchord : ∀ i j : Fin (2 * k), i.val < j.val → j.val ≠ i.val + 1 →
      ¬ (i.val = 0 ∧ j.val + 1 = 2 * k) → ¬ G.Adj (f i) (f j)) :
    G.ContainsTemplate (C2k k) := by
  refine containsTemplate_iff.mpr ⟨⟨⟨f, hinj⟩, fun {u v} ↦ ?_⟩,
    fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩
  rw [C2k_toSimpleGraph, cycleGraph_adj_iff_nat (by omega)]
  have hu := u.isLt; have hv := v.isLt
  constructor
  · intro hadj
    by_contra hc
    rcases lt_trichotomy u.val v.val with huv | huv | hvu
    · exact hchord u v huv (fun h ↦ hc (.inl h))
        (fun ⟨h0, h1⟩ ↦ hc (.inr (.inr (.inl ⟨h0, by omega⟩)))) hadj
    · exact G.toSimpleGraph.ne_of_adj hadj (congrArg f (Fin.ext huv))
    · exact hchord v u hvu (fun h ↦ hc (.inr (.inl h)))
        (fun ⟨h0, h1⟩ ↦ hc (.inr (.inr (.inr ⟨h0, by omega⟩)))) hadj.symm
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hmod : (u.val + 1) % (2 * k) = v.val := by rw [Nat.mod_eq_of_lt (by omega)]; exact h.symm
      change G.Adj (f u) (f v)
      simpa [Fin.ext_iff, hmod] using hstep u
    · have hmod : (v.val + 1) % (2 * k) = u.val := by rw [Nat.mod_eq_of_lt (by omega)]; exact h.symm
      change G.Adj (f u) (f v)
      simpa [Fin.ext_iff, hmod] using (hstep v).symm
    · have hmod : (v.val + 1) % (2 * k) = u.val := by
        rw [show v.val + 1 = 2 * k by omega, Nat.mod_self, h1]
      change G.Adj (f u) (f v)
      simpa [Fin.ext_iff, hmod] using (hstep v).symm
    · have hmod : (u.val + 1) % (2 * k) = v.val := by
        rw [show u.val + 1 = 2 * k by omega, Nat.mod_self, h1]
      change G.Adj (f u) (f v)
      simpa [Fin.ext_iff, hmod] using hstep u

theorem containsTemplateAt_of_equiv {V W₁ W₂ : Type*} {G : SignedSimpleGraph V}
    {T₁ : Template W₁} {T₂ : Template W₂} {S : Set V} {S₁ : Set W₁} {S₂ : Set W₂}
    (e : W₂ ≃ W₁)
    (hadj : ∀ u v : W₂, T₂.toSimpleGraph.Adj u v ↔ T₁.toSimpleGraph.Adj (e u) (e v))
    (hpos : ∀ u v : W₂, T₂.reqPos.Adj u v → T₁.reqPos.Adj (e u) (e v))
    (hneg : ∀ u v : W₂, T₂.reqNeg.Adj u v → T₁.reqNeg.Adj (e u) (e v))
    (hS : ∀ w : W₂, e w ∈ S₁ ↔ w ∈ S₂)
    (h : ContainsTemplateAt G T₁ S S₁) : ContainsTemplateAt G T₂ S S₂ := by
  obtain ⟨φ, ⟨hinj, hadj₁, hpos₁, hneg₁⟩, hφS⟩ := h
  refine ⟨φ ∘ e, ⟨hinj.comp e.injective, fun u v ↦ (hadj u v).trans (hadj₁ _ _),
    fun u v hu ↦ hpos₁ _ _ (hpos u v hu), fun u v hu ↦ hneg₁ _ _ (hneg u v hu)⟩, ?_⟩
  intro w; exact (hφS (e w)).trans (hS w)

/-- Type-1 `1`-tail tadpole shape (`W₁`). -/
@[expose] def sW1 : TadpoleShape := ⟨false, 1, by omega, by simp⟩
/-- Type-1 `2`-tail tadpole shape (`W₂`). -/
@[expose] def sW2 : TadpoleShape := ⟨false, 2, by omega, by simp⟩
/-- Type-2 `2`-tail tadpole shape (`W₃`). -/
@[expose] def sW3 : TadpoleShape := ⟨true, 2, by omega, by simp⟩
/-- Type-2 `3`-tail tadpole shape (`W₄`). -/
@[expose] def sW4 : TadpoleShape := ⟨true, 3, by omega, by simp⟩

@[simp] theorem sW1_isW1 : sW1.isW1 = true := rfl
@[simp] theorem sW2_isW1 : sW2.isW1 = false := rfl
@[simp] theorem sW3_isW1 : sW3.isW1 = false := rfl
@[simp] theorem sW4_isW1 : sW4.isW1 = false := rfl

/-- Vertex equivalence identifying `TadpoleVert sW1` with `Fin 4` (`W₁`). -/
@[expose] def equivW1 : TadpoleVert sW1 ≃ Fin 4 where
  toFun | .inl 0 => 0 | .inl 1 => 2 | .inl 2 => 3 | .inr _ => 1
  invFun | 0 => .inl 0 | 1 => .inr ⟨0, sW1.len_pos⟩ | 2 => .inl 1 | 3 => .inl 2
  left_inv x := by
    rcases x with a | ⟨i, hi⟩
    · fin_cases a <;> rfl
    · have hlen : sW1.len = 1 := rfl
      have : i = 0 := by omega
      subst this; rfl
  right_inv x := by fin_cases x <;> rfl

/-- Vertex equivalence identifying a length-`2` tadpole vertex type with `Fin 5` (`W₂`/`W₃`). -/
@[expose] def equivW23 (k2 : Bool) (h : k2 = true → 2 ≤ 2) :
    TadpoleVert ⟨k2, 2, by omega, h⟩ ≃ Fin 5 where
  toFun | .inl 0 => 0 | .inl 1 => 3 | .inl 2 => 4 | .inr 0 => 2 | .inr 1 => 1
  invFun | 0 => .inl 0 | 1 => .inr 1 | 2 => .inr 0 | 3 => .inl 1 | 4 => .inl 2
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Vertex equivalence identifying `TadpoleVert sW4` with `Fin 6` (`W₄`). -/
@[expose] def equivW4 : TadpoleVert sW4 ≃ Fin 6 where
  toFun
    | .inl 0 => 0 | .inl 1 => 3 | .inl 2 => 4
    | .inr i => if i.val = 0 then 5 else if i.val = 1 then 2 else 1
  invFun
    | 0 => .inl 0 | 1 => .inr ⟨2, by decide⟩ | 2 => .inr ⟨1, by decide⟩
    | 3 => .inl 1 | 4 => .inl 2 | 5 => .inr ⟨0, by decide⟩
  left_inv x := by
    rcases x with a | ⟨i, hi⟩
    · fin_cases a <;> rfl
    · have hlen : sW4.len = 3 := rfl
      rw [hlen] at hi
      interval_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def tadpoleNegBool (isType2 : Bool) (len : ℕ) :
    Fin 3 ⊕ Fin len → Fin 3 ⊕ Fin len → Bool
  | .inl a, .inr j =>
    (j.val == len - 1 && (a == 1 || a == 2)) ||
      (isType2 && a == 0 && j.val + 2 == len)
  | .inr i, .inl b =>
    (i.val == len - 1 && (b == 1 || b == 2)) ||
      (isType2 && b == 0 && i.val + 2 == len)
  | _, _ => false

private def tadpoleAdjBool (isType2 : Bool) (len : ℕ) :
    Fin 3 ⊕ Fin len → Fin 3 ⊕ Fin len → Bool
  | .inl a, .inl b => (a == 0 && (b == 1 || b == 2)) || (b == 0 && (a == 1 || a == 2))
  | .inr i, .inr j => (i.val + 1 == j.val) || (j.val + 1 == i.val)
  | u, v => tadpoleNegBool isType2 len u v

private lemma tadpoleNegPred_iff_bool (s : TadpoleShape) (u v : TadpoleVert s) :
    tadpoleNegPred s u v ↔ tadpoleNegBool s.isType2 s.len u v = true := by
  rcases u with a | i <;> rcases v with b | j
  · simp [tadpoleNegBool]
  · rw [tadpoleNegPred_inl_inr]
    simp only [tadpoleNegBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
  · rw [tadpoleNegPred_inr_inl]
    simp only [tadpoleNegBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
  · simp [tadpoleNegBool]

private lemma tadpoleAdjPred_iff_bool (s : TadpoleShape) (u v : TadpoleVert s) :
    tadpoleAdjPred s u v ↔ tadpoleAdjBool s.isType2 s.len u v = true := by
  rcases u with a | i <;> rcases v with b | j
  · rw [tadpoleAdjPred_inl_inl]
    simp only [tadpoleAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  · exact (tadpoleAdjPred_inl_inr s a j).trans (tadpoleNegPred_iff_bool s (.inl a) (.inr j))
  · exact (tadpoleAdjPred_inr_inl s i b).trans (tadpoleNegPred_iff_bool s (.inr i) (.inl b))
  · rw [tadpoleAdjPred_inr_inr]
    simp only [tadpoleAdjBool, Bool.or_eq_true, beq_iff_eq]

private lemma containsTemplateAt_tadpole_of_bool {V : Type*} {G : SignedSimpleGraph V} {n : ℕ}
    {T : Template (Fin n)} {s : TadpoleShape} {S : Set V} {S₀ : Set (Fin n)}
    (edges negEdges : List (Fin n × Fin n))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (e : TadpoleVert s ≃ Fin n)
    (hS₀ : ∀ u : Fin n, u ∈ S₀ ↔ (u == e (tadpoleEnd s)) = true)
    (hchkAdj : (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      tadpoleAdjBool s.isType2 s.len (e.symm u) (e.symm v) == pairSym edges u v) = true)
    (hchkNeg : (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      !tadpoleNegBool s.isType2 s.len (e.symm u) (e.symm v) || pairSym negEdges u v) = true)
    (h : ContainsTemplateAt G T S S₀) :
    ContainsTemplateAt G (tadpoleTemplate s) S {tadpoleEnd s} := by
  refine containsTemplateAt_of_equiv e ?_ (fun _ _ hp ↦ False.elim hp) ?_ ?_ h
  · intro u v
    have hu := List.all_eq_true.mp hchkAdj (e u) (List.mem_finRange (e u))
    have hv := List.all_eq_true.mp hu (e v) (List.mem_finRange (e v))
    simp only [beq_iff_eq, e.symm_apply_apply] at hv
    rw [tadpoleTemplate_adj, tadpoleAdjPred_iff_bool, hadjT, hv]
  · intro u v hn
    have hu := List.all_eq_true.mp hchkNeg (e u) (List.mem_finRange (e u))
    have hv := List.all_eq_true.mp hu (e v) (List.mem_finRange (e v))
    simp only [Bool.or_eq_true, Bool.not_eq_true', e.symm_apply_apply] at hv
    rw [tadpoleTemplate_reqNeg, tadpoleNegPred_iff_bool] at hn
    exact (hnegT _ _).mpr (hv.resolve_left (by simp [hn]))
  · intro w
    rw [hS₀ (e w), beq_iff_eq, e.injective.eq_iff, Set.mem_singleton_iff]

theorem containsTemplateAt_W1_to_tadpole {V : Type*} {G : SignedSimpleGraph V} {S : Set V}
    (h : ContainsTemplateAt G W1 S {1}) :
    ContainsTemplateAt G (tadpoleTemplate sW1) S {tadpoleEnd sW1} :=
  containsTemplateAt_tadpole_of_bool edgesW1 negW1 W1_adj_iff W1_reqNeg_adj equivW1
    (fun _ ↦ by simp only [Set.mem_singleton_iff, beq_iff_eq]; exact Iff.rfl)
    (by rw [edgesW1_def]; decide)
    (by rw [negW1_def]; decide) h

theorem containsTemplateAt_W2_to_tadpole {V : Type*} {G : SignedSimpleGraph V} {S : Set V}
    (h : ContainsTemplateAt G W2 S {2}) :
    ContainsTemplateAt G (tadpoleTemplate sW2) S {tadpoleEnd sW2} :=
  containsTemplateAt_tadpole_of_bool edgesW2 negW2 W2_adj_iff W2_reqNeg_adj
    (equivW23 false (by simp))
    (fun _ ↦ by simp only [Set.mem_singleton_iff, beq_iff_eq]; exact Iff.rfl)
    (by rw [edgesW2_def]; decide)
    (by rw [negW2_def]; decide) h

theorem containsTemplateAt_W3_to_tadpole {V : Type*} {G : SignedSimpleGraph V} {S : Set V}
    (h : ContainsTemplateAt G W3 S {2}) :
    ContainsTemplateAt G (tadpoleTemplate sW3) S {tadpoleEnd sW3} :=
  containsTemplateAt_tadpole_of_bool edgesW3 negW3 W3_adj_iff W3_reqNeg_adj
    (equivW23 true (fun _ ↦ le_rfl))
    (fun _ ↦ by simp only [Set.mem_singleton_iff, beq_iff_eq]; exact Iff.rfl)
    (by rw [edgesW3_def]; decide)
    (by rw [negW3_def]; decide) h

theorem containsTemplateAt_W4_to_tadpole {V : Type*} {G : SignedSimpleGraph V} {S : Set V}
    (h : ContainsTemplateAt G W4 S {5}) :
    ContainsTemplateAt G (tadpoleTemplate sW4) S {tadpoleEnd sW4} :=
  containsTemplateAt_tadpole_of_bool edgesW4 negW4 W4_adj_iff W4_reqNeg_adj equivW4
    (fun _ ↦ by simp only [Set.mem_singleton_iff, beq_iff_eq]; exact Iff.rfl)
    (by rw [edgesW4_def]; decide)
    (by rw [negW4_def]; decide) h

end TadpoleAndCycleConstructors

end Papers.arxiv_2512_14886
