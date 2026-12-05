module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04920.AttachedFamilies

/-!
# Extremal $3$-Sudoku Classification for `C_4`-Containing Bipartite Graphs

Formalization under standard Lean axioms of Case III Subcase III of Theorem 3.3 of
Manju S Nair, Aparna Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs*
(`arXiv:2505.04920v1`, `k-sudoku_number.tex`, lines 305--314):
any finite connected bipartite graph containing a $4$-cycle and satisfying
$\mathrm{sn}(G, 3) = n(G) - 2$ is isomorphic either to `cycleGraph 4` or to
`attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)`.

## Main declarations

- `eq_cycleGraph_four_or_attachGraph_of_fourCycle`: proves that any finite connected bipartite
  graph containing a $4$-cycle `u - v - w - x - u` with `G.kSudokuNumber 3 = Fintype.card V - 2`
  is isomorphic either to `cycleGraph 4` or to
  `attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)` for some `i : Fin 4`.

## Source correspondence

Corresponds to Theorem 3.3, Case III Subcase III (`k-sudoku_number.tex`, `arXiv:2505.04920v1`,
lines 305--314, including the induced-subgraph configurations of Figure `f:subgraphs`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section FourCycleCase

private lemma bicoloring_fourCycle {V : Type*} {G : SimpleGraph V} (b : G.Coloring (Fin 2))
    {u v w x : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) :
    b u = b w ∧ b v = b x ∧ b u ≠ b v ∧ b w ≠ b v ∧ b u ≠ b x ∧ b w ≠ b x := by
  have h1 := Fin.val_ne_of_ne (b.valid huv)
  have h2 := Fin.val_ne_of_ne (b.valid hvw)
  have h3 := Fin.val_ne_of_ne (b.valid hwx)
  have hu := (b u).isLt; have hv := (b v).isLt
  have hw := (b w).isLt; have hx := (b x).isLt
  have huw : b u = b w := Fin.ext (by omega)
  have hvx : b v = b x := Fin.ext (by omega)
  exact ⟨huw, hvx, b.valid huv, huw ▸ b.valid huv, hvx ▸ b.valid huv,
    huw ▸ hvx ▸ b.valid huv⟩

private lemma four_le_card_of_four_ne {V : Type*} [Fintype V] {u v w x : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x) :
    4 ≤ Fintype.card V := by
  have hsub : ({u, v, w, x} : Set V) ⊆ Set.univ := Set.subset_univ _
  have h4 : ({u, v, w, x} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [huv_ne, huw_ne, hux_ne]),
      Set.ncard_insert_of_notMem (by simp [hvw_ne, hvx_ne]), Set.ncard_pair hwx_ne]
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, h4] at hnc

private lemma iso_cycleGraph_four_of_card_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v w x : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hcard : Fintype.card V = 4) : Nonempty (G ≃g cycleGraph 4) := by
  obtain ⟨b⟩ := hbip
  obtain ⟨huw_b, hvx_b, _⟩ := bicoloring_fourCycle b huv hvw hwx
  have hnot_uw : ¬ G.Adj u w := fun h ↦ b.valid h huw_b
  have hnot_vx : ¬ G.Adj v x := fun h ↦ b.valid h hvx_b
  let f : Fin 4 → V
    | 0 => u
    | 1 => v
    | 2 => w
    | 3 => x
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | rfl | exact absurd hij huv_ne | exact absurd hij huw_ne |
      exact absurd hij hux_ne | exact absurd hij huv_ne.symm | exact absurd hij hvw_ne |
      exact absurd hij hvx_ne | exact absurd hij huw_ne.symm | exact absurd hij hvw_ne.symm |
      exact absurd hij hwx_ne | exact absurd hij hux_ne.symm | exact absurd hij hvx_ne.symm |
      exact absurd hij hwx_ne.symm
  let eEquiv : Fin 4 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
  let e : cycleGraph 4 ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact iff_of_false G.irrefl (by decide)
        · exact iff_of_true huv (by decide)
        · exact iff_of_false hnot_uw (by decide)
        · exact iff_of_true hxu.symm (by decide)
        · exact iff_of_true huv.symm (by decide)
        · exact iff_of_false G.irrefl (by decide)
        · exact iff_of_true hvw (by decide)
        · exact iff_of_false hnot_vx (by decide)
        · exact iff_of_false (fun h ↦ hnot_uw h.symm) (by decide)
        · exact iff_of_true hvw.symm (by decide)
        · exact iff_of_false G.irrefl (by decide)
        · exact iff_of_true hwx (by decide)
        · exact iff_of_true hxu (by decide)
        · exact iff_of_false (fun h ↦ hnot_vx h.symm) (by decide)
        · exact iff_of_true hwx.symm (by decide)
        · exact iff_of_false G.irrefl (by decide) }
  exact ⟨e.symm⟩

private lemma iso_attach_cycleGraph_four_zero_of_card_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {u v w x y : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) (hyx : y ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (huy : G.Adj u y) (hnot_vy : ¬ G.Adj v y) (hnot_wy : ¬ G.Adj w y) (hnot_xy : ¬ G.Adj x y)
    (hcard : Fintype.card V = 5) :
    Nonempty (G ≃g attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)) := by
  obtain ⟨b⟩ := hbip
  obtain ⟨huw_b, hvx_b, _⟩ := bicoloring_fourCycle b huv hvw hwx
  have hnot_uw : ¬ G.Adj u w := fun h ↦ b.valid h huw_b
  have hnot_vx : ¬ G.Adj v x := fun h ↦ b.valid h hvx_b
  let H := attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)
  let f : Fin 4 ⊕ Unit → V
    | .inl 0 => u
    | .inl 1 => v
    | .inl 2 => w
    | .inl 3 => x
    | .inr () => y
  have hinj : Function.Injective f := by
    rintro (i | ⟨⟩) (j | ⟨⟩) hij
    · fin_cases i <;> fin_cases j <;> dsimp [f] at hij
      all_goals first | rfl | exact absurd hij huv_ne | exact absurd hij huw_ne |
        exact absurd hij hux_ne | exact absurd hij huv_ne.symm | exact absurd hij hvw_ne |
        exact absurd hij hvx_ne | exact absurd hij huw_ne.symm | exact absurd hij hvw_ne.symm |
        exact absurd hij hwx_ne | exact absurd hij hux_ne.symm | exact absurd hij hvx_ne.symm |
        exact absurd hij hwx_ne.symm
    · fin_cases i <;> dsimp [f] at hij
      · exact absurd hij hyu.symm
      · exact absurd hij hyv.symm
      · exact absurd hij hyw.symm
      · exact absurd hij hyx.symm
    · fin_cases j <;> dsimp [f] at hij
      · exact absurd hij hyu
      · exact absurd hij hyv
      · exact absurd hij hyw
      · exact absurd hij hyx
    · rfl
  let eEquiv : Fin 4 ⊕ Unit ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
  let e : H ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun p q ↦ by
        rcases p with i | ⟨⟩ <;> rcases q with j | ⟨⟩
        · simp only [eEquiv, Equiv.ofBijective_apply, H, attachGraph_adj_inl_inl]
          fin_cases i <;> fin_cases j
          · exact iff_of_false G.irrefl (by decide)
          · exact iff_of_true huv (by decide)
          · exact iff_of_false hnot_uw (by decide)
          · exact iff_of_true hxu.symm (by decide)
          · exact iff_of_true huv.symm (by decide)
          · exact iff_of_false G.irrefl (by decide)
          · exact iff_of_true hvw (by decide)
          · exact iff_of_false hnot_vx (by decide)
          · exact iff_of_false (fun h ↦ hnot_uw h.symm) (by decide)
          · exact iff_of_true hvw.symm (by decide)
          · exact iff_of_false G.irrefl (by decide)
          · exact iff_of_true hwx (by decide)
          · exact iff_of_true hxu (by decide)
          · exact iff_of_false (fun h ↦ hnot_vx h.symm) (by decide)
          · exact iff_of_true hwx.symm (by decide)
          · exact iff_of_false G.irrefl (by decide)
        · simp only [eEquiv, Equiv.ofBijective_apply, H, attachGraph_adj_inl_inr,
            Set.mem_univ, and_true]
          fin_cases i
          · exact iff_of_true huy rfl
          · exact iff_of_false hnot_vy (by decide)
          · exact iff_of_false hnot_wy (by decide)
          · exact iff_of_false hnot_xy (by decide)
        · simp only [eEquiv, Equiv.ofBijective_apply, H, attachGraph_adj_inr_inl,
            Set.mem_univ, and_true]
          fin_cases j
          · exact iff_of_true huy.symm rfl
          · exact iff_of_false (fun h ↦ hnot_vy h.symm) (by decide)
          · exact iff_of_false (fun h ↦ hnot_wy h.symm) (by decide)
          · exact iff_of_false (fun h ↦ hnot_xy h.symm) (by decide)
        · simp only [eEquiv, Equiv.ofBijective_apply, H, attachGraph_adj_inr_inr, bot_adj]
          exact iff_of_false G.irrefl (by decide) }
  exact ⟨e.symm⟩

private lemma not_sn_of_fourCycle_with_two_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x y : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) (hyx : y ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hyu_adj : G.Adj y u) (hyw_adj : G.Adj y w)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨huw_b, hvx_b, hub_vb, _⟩ := bicoloring_fourCycle b huv hvw hwx
  let c : G.Coloring (Fin 3) :=
    Coloring.mk (fun z ↦ if b z = b v then 2 else if z = w then 1 else 0) fun {p q} hpq ↦ by
      have hpq_b : b p ≠ b q := b.valid hpq
      have h1 := Fin.val_ne_of_ne hpq_b
      have hp := (b p).isLt; have hq := (b q).isLt; have hv := (b v).isLt
      by_cases hpb : b p = b v
      · have hqb : b q ≠ b v := fun h ↦ hpq_b (hpb.trans h.symm)
        simp only [hpb, hqb, ↓reduceIte]; split_ifs <;> decide
      · have hqb : b q = b v := Fin.ext (by
          have h2 := Fin.val_ne_of_ne hpb; omega)
        simp only [hpb, hqb, ↓reduceIte]; split_ifs <;> decide
  have hcu : c u = 0 := by
    change (if b u = b v then (2 : Fin 3) else if u = w then 1 else 0) = 0
    simp only [hub_vb, huw_ne, ↓reduceIte]
  have hcw : c w = 1 := by
    change (if b w = b v then (2 : Fin 3) else if w = w then 1 else 0) = 1
    simp only [huw_b ▸ hub_vb, ↓reduceIte]
  have hcol : c u ≠ c w := by rw [hcu, hcw]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c hvx_ne hyv.symm hyx.symm
    huv.symm hvw hux_ne hyu.symm hwx_ne hyw.symm hcol
    hxu hwx.symm hyu.symm hyw.symm hcol
    hyu_adj hyw_adj hcol
  have hcard := four_le_card_of_four_ne huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
  omega

private lemma not_sn_of_fourCycle_ext_chain {V : Type*} [Fintype V] {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x y z : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hhyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) (hyx : y ≠ x)
    (_hzu : z ≠ u) (_hzv : z ≠ v) (_hzw : z ≠ w) (hzx : z ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨huw_b, hvx_b, hub_vb, _⟩ := bicoloring_fourCycle b huv hvw hwx
  have hbx_ub : b x ≠ b u := hvx_b ▸ hub_vb.symm
  have hbz_ub : b z ≠ b u := by
    have h1 := Fin.val_ne_of_ne (b.valid hxy)
    have h2 := Fin.val_ne_of_ne (b.valid hyz)
    have hbx := (b x).isLt; have hby := (b y).isLt
    have hbz := (b z).isLt; have hbu := (b u).isLt
    have hbzx : b z = b x := Fin.ext (by omega)
    exact hbzx ▸ hbx_ub
  let c : G.Coloring (Fin 3) :=
    Coloring.mk (fun q ↦ if b q = b u then 2 else if q = x then 0 else 1) fun {p q} hpq ↦ by
      have hpq_b : b p ≠ b q := b.valid hpq
      have h1 := Fin.val_ne_of_ne hpq_b
      have hp := (b p).isLt; have hq := (b q).isLt; have hu := (b u).isLt
      by_cases hpb : b p = b u
      · have hqb : b q ≠ b u := fun h ↦ hpq_b (hpb.trans h.symm)
        simp only [hpb, hqb, ↓reduceIte]; split_ifs <;> decide
      · have hqb : b q = b u := Fin.ext (by
          have h2 := Fin.val_ne_of_ne hpb; omega)
        simp only [hpb, hqb, ↓reduceIte]; split_ifs <;> decide
  have hcx : c x = 0 := by
    change (if b x = b u then (2 : Fin 3) else if x = x then 0 else 1) = 0
    simp only [hbx_ub, ↓reduceIte]
  have hcv : c v = 1 := by
    change (if b v = b u then (2 : Fin 3) else if v = x then 0 else 1) = 1
    simp only [hub_vb.symm, hvx_ne, ↓reduceIte]
  have hcz : c z = 1 := by
    change (if b z = b u then (2 : Fin 3) else if z = x then 0 else 1) = 1
    simp only [hbz_ub, hzx, ↓reduceIte]
  have hcol_xv : c x ≠ c v := by rw [hcx, hcv]; decide
  have hcol_xz : c x ≠ c z := by rw [hcx, hcz]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c huw_ne hhyu.symm hyw.symm
    hxu.symm huv hwx_ne.symm hyx.symm hvw_ne hyv.symm hcol_xv
    hwx hvw.symm hyx.symm hyv.symm hcol_xv
    hxy.symm hyz hcol_xz
  have hcard := four_le_card_of_four_ne huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
  omega

private def mkFourCycleColoring {V : Type*} {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x : V} (colFn : V → Fin 3)
    (huw_b : b u = b w) (hvx_b : b v = b x)
    {cu cv cw cx : Fin 3}
    (hcu : colFn u = cu) (hcv : colFn v = cv) (hcw : colFn w = cw) (hcx : colFn x = cx)
    (hcyc : cu ≠ cv ∧ cv ≠ cw ∧ cw ≠ cx ∧ cx ≠ cu)
    (honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
      ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q)
    (hquad : ∀ p q : V, p ≠ u → p ≠ v → p ≠ w → p ≠ x →
      (q = u ∨ q = v ∨ q = w ∨ q = x) → G.Adj p q → (∀ z : V, G.Adj p z → z = q) →
      colFn p ≠ colFn q) :
    G.Coloring (Fin 3) :=
  Coloring.mk colFn fun {p q} hpq ↦ by
    have huv_col : colFn u ≠ colFn v := hcu.symm ▸ hcv.symm ▸ hcyc.1
    have hvw_col : colFn v ≠ colFn w := hcv.symm ▸ hcw.symm ▸ hcyc.2.1
    have hwx_col : colFn w ≠ colFn x := hcw.symm ▸ hcx.symm ▸ hcyc.2.2.1
    have hxu_col : colFn x ≠ colFn u := hcx.symm ▸ hcu.symm ▸ hcyc.2.2.2
    by_cases hpQ : p = u ∨ p = v ∨ p = w ∨ p = x
    · by_cases hqQ : q = u ∨ q = v ∨ q = w ∨ q = x
      · have hpq_b := b.valid hpq
        rcases hpQ with rfl | rfl | rfl | rfl <;> rcases hqQ with rfl | rfl | rfl | rfl
        all_goals first | exact absurd hpq G.irrefl |
          exact absurd hvx_b hpq_b | exact absurd hvx_b.symm hpq_b |
          exact absurd huw_b hpq_b | exact absurd huw_b.symm hpq_b |
          exact huv_col | exact huv_col.symm | exact hvw_col | exact hvw_col.symm |
          exact hwx_col | exact hwx_col.symm | exact hxu_col | exact hxu_col.symm
      · push Not at hqQ
        obtain ⟨q₀, hq₀Q, _, huniq⟩ := honly q hqQ.1 hqQ.2.1 hqQ.2.2.1 hqQ.2.2.2
        obtain rfl := huniq p hpq.symm
        exact (hquad q p hqQ.1 hqQ.2.1 hqQ.2.2.1 hqQ.2.2.2 hq₀Q hpq.symm huniq).symm
    · push Not at hpQ
      obtain ⟨q₀, hq₀Q, _, huniq⟩ := honly p hpQ.1 hpQ.2.1 hpQ.2.2.1 hpQ.2.2.2
      obtain rfl := huniq q hpq
      exact hquad p q hpQ.1 hpQ.2.1 hpQ.2.2.1 hpQ.2.2.2 hq₀Q hpq huniq

@[simp]
private lemma mkFourCycleColoring_apply {V : Type*} {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x : V} (colFn : V → Fin 3)
    (huw_b : b u = b w) (hvx_b : b v = b x)
    {cu cv cw cx : Fin 3}
    (hcu : colFn u = cu) (hcv : colFn v = cv) (hcw : colFn w = cw) (hcx : colFn x = cx)
    (hcyc : cu ≠ cv ∧ cv ≠ cw ∧ cw ≠ cx ∧ cx ≠ cu)
    (honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
      ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q)
    (hquad : ∀ p q : V, p ≠ u → p ≠ v → p ≠ w → p ≠ x →
      (q = u ∨ q = v ∨ q = w ∨ q = x) → G.Adj p q → (∀ z : V, G.Adj p z → z = q) →
      colFn p ≠ colFn q)
    (z : V) :
    mkFourCycleColoring b colFn huw_b hvx_b hcu hcv hcw hcx hcyc honly hquad z = colFn z := rfl

private lemma not_sn_of_fourCycle_two_pendants_same {V : Type*} [Fintype V] {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x y₁ y₂ : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hy₁u : y₁ ≠ u) (hy₁v : y₁ ≠ v) (hy₁w : y₁ ≠ w) (hy₁x : y₁ ≠ x)
    (hy₂u : y₂ ≠ u) (hy₂v : y₂ ≠ v) (hy₂w : y₂ ≠ w) (hy₂x : y₂ ≠ x) (hy₁₂ : y₁ ≠ y₂)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hxy₁ : G.Adj x y₁) (hxy₂ : G.Adj x y₂)
    (honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
      ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨huw_b, hvx_b, hub_vb, _⟩ := bicoloring_fourCycle b huv hvw hwx
  let colFn : V → Fin 3 := fun z ↦
    if z = y₁ then 0 else if z = y₂ then 1 else if b z = b x then (if z = x then 2 else 0) else 1
  have hcu0 : colFn u = 1 := by simp [colFn, hy₁u.symm, hy₂u.symm, hvx_b ▸ hub_vb]
  have hcv0 : colFn v = 0 := by simp [colFn, hy₁v.symm, hy₂v.symm, hvx_b.symm, hvx_ne]
  have hcw0 : colFn w = 1 := by simp [colFn, hy₁w.symm, hy₂w.symm, huw_b ▸ hvx_b ▸ hub_vb]
  have hcx0 : colFn x = 2 := by simp [colFn, hy₁x.symm, hy₂x.symm]
  let c : G.Coloring (Fin 3) :=
    mkFourCycleColoring b colFn huw_b hvx_b hcu0 hcv0 hcw0 hcx0 (by decide) honly
      fun p q _ _ _ hpx hq₀Q hpq huniq ↦ by
        by_cases hpy₁ : p = y₁
        · subst hpy₁
          obtain rfl := huniq x hxy₁.symm
          simp [colFn, hy₁x.symm, hy₂x.symm]
        · by_cases hpy₂ : p = y₂
          · subst hpy₂
            obtain rfl := huniq x hxy₂.symm
            simp [colFn, hy₂x.symm, hy₁x.symm, hy₁₂.symm]
          · have hq_ne : q ≠ y₁ ∧ q ≠ y₂ := by
              rcases hq₀Q with hq₀ | hq₀ | hq₀ | hq₀ <;> rw [hq₀]
              · exact ⟨hy₁u.symm, hy₂u.symm⟩
              · exact ⟨hy₁v.symm, hy₂v.symm⟩
              · exact ⟨hy₁w.symm, hy₂w.symm⟩
              · exact ⟨hy₁x.symm, hy₂x.symm⟩
            have hpq_b := b.valid hpq
            have h1 := Fin.val_ne_of_ne hpq_b
            have hp := (b p).isLt; have hq := (b q).isLt; have hx := (b x).isLt
            simp only [colFn, hpy₁, hpy₂, hpx, hq_ne.1, hq_ne.2, ↓reduceIte]
            rcases hq₀Q with hq₀ | hq₀ | hq₀ | hq₀
            · rw [hq₀] at hpq_b ⊢
              have hpb : b p = b x := Fin.ext (by
                have h2 := Fin.val_ne_of_ne (hvx_b ▸ hub_vb); omega)
              simp [hpb, hvx_b ▸ hub_vb]
            · rw [hq₀] at hpq_b ⊢
              have hpb : b p ≠ b x := fun h ↦ hpq_b (h.trans hvx_b.symm)
              simp [hpb, hvx_b, hvx_ne]
            · rw [hq₀] at hpq_b ⊢
              have hpb : b p = b x := Fin.ext (by
                have h2 := Fin.val_ne_of_ne (huw_b ▸ hvx_b ▸ hub_vb); omega)
              simp [hpb, huw_b ▸ hvx_b ▸ hub_vb]
            · rw [hq₀] at hpq_b ⊢
              simp [hpq_b]
  have hcy₁ : c y₁ = 0 := by simp [c, colFn]
  have hcy₂ : c y₂ = 1 := by simp [c, colFn, hy₁₂.symm]
  have hcx : c x = 2 := by simp [c, hcx0]
  have hcv : c v = 0 := by simp [c, hcv0]
  have hcol_y : c y₁ ≠ c y₂ := by rw [hcy₁, hcy₂]; decide
  have hcol_xv : c x ≠ c v := by rw [hcx, hcv]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c
    hux_ne.symm hwx_ne.symm huw_ne
    hxy₁ hxy₂ hy₁u hy₁w hy₂u hy₂w hcol_y
    hxu.symm huv hwx_ne.symm hvw_ne hcol_xv
    hwx hvw.symm hcol_xv
  have hcard := four_le_card_of_four_ne huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
  omega

private lemma not_sn_of_fourCycle_two_pendants_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x y₁ y₂ : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hy₁u : y₁ ≠ u) (hy₁v : y₁ ≠ v) (hy₁w : y₁ ≠ w)
    (hy₂u : y₂ ≠ u) (hy₂v : y₂ ≠ v) (hy₂w : y₂ ≠ w) (hy₂x : y₂ ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hxy₁ : G.Adj x y₁) (huy₂ : G.Adj u y₂)
    (honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
      ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨huw_b, hvx_b, hub_vb, _⟩ := bicoloring_fourCycle b huv hvw hwx
  let colFn : V → Fin 3 := fun z ↦
    if b z = b u then (if z = w then 0 else 1)
    else if z = v ∨ z = x then 2 else if G.Adj z w then 1 else 0
  have hcu0 : colFn u = 1 := by simp [colFn, huw_ne]
  have hcv0 : colFn v = 2 := by simp [colFn, hub_vb.symm]
  have hcw0 : colFn w = 0 := by simp [colFn, huw_b]
  have hcx0 : colFn x = 2 := by simp [colFn, hvx_b ▸ hub_vb.symm]
  let c : G.Coloring (Fin 3) :=
    mkFourCycleColoring b colFn huw_b hvx_b hcu0 hcv0 hcw0 hcx0 (by decide) honly
      fun p q _ hpv hpw hpx hq₀Q hpq huniq ↦ by
        have hpq_b := b.valid hpq
        have h1 := Fin.val_ne_of_ne hpq_b
        have hp := (b p).isLt; have hq := (b q).isLt; have hu := (b u).isLt
        simp only [colFn, hpv, hpx, hpw, or_self, ↓reduceIte]
        rcases hq₀Q with hq₀ | hq₀ | hq₀ | hq₀
        · rw [hq₀] at hpq hpq_b ⊢
          have hnot_pw : ¬ G.Adj p w := fun hpw' ↦ huw_ne.symm (hq₀.symm ▸ huniq w hpw')
          simp [hpq_b, hnot_pw, huw_ne]
        · rw [hq₀] at hpq_b ⊢
          have hpb : b p = b u := Fin.ext (by
            have h2 := Fin.val_ne_of_ne hub_vb; omega)
          simp [hpb, hub_vb.symm]
        · rw [hq₀] at hpq hpq_b ⊢
          simp [huw_b.symm, hpq]
        · rw [hq₀] at hpq_b ⊢
          have hpb : b p = b u := Fin.ext (by
            have h2 := Fin.val_ne_of_ne (hvx_b ▸ hub_vb); omega)
          simp [hpb, hvx_b ▸ hub_vb.symm]
  have hcy₁ : c y₁ = 1 := by
    have hby₁ : b y₁ = b u := by
      have h1 := Fin.val_ne_of_ne (b.valid hxy₁)
      have h2 := Fin.val_ne_of_ne (b.valid hxu)
      have hy := (b y₁).isLt; have hx := (b x).isLt; have hu := (b u).isLt
      exact Fin.ext (by omega)
    simp [c, colFn, hby₁, hy₁w]
  have hcy₂ : c y₂ = 0 := by
    obtain ⟨q₀, hq₀Q, _, huniq⟩ := honly y₂ hy₂u hy₂v hy₂w hy₂x
    obtain rfl := huniq u huy₂.symm
    have hnot_y₂w : ¬ G.Adj y₂ w := fun h ↦ huw_ne.symm (huniq w h)
    have hby₂ : b y₂ ≠ b u := (b.valid huy₂).symm
    simp [c, colFn, hby₂, hy₂v, hy₂x, hnot_y₂w]
  have hcw : c w = 0 := by simp [c, hcw0]
  have hcx : c x = 2 := by simp [c, hcx0]
  have hcu : c u = 1 := by simp [c, hcu0]
  have hcol_wy₁ : c w ≠ c y₁ := by rw [hcw, hcy₁]; decide
  have hcol_xy₂ : c x ≠ c y₂ := by rw [hcx, hcy₂]; decide
  have hcol_uw : c u ≠ c w := by rw [hcu, hcw]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c
    hux_ne.symm hvx_ne.symm huv_ne
    hwx.symm hxy₁ huw_ne.symm hvw_ne.symm hy₁u hy₁v hcol_wy₁
    hxu.symm huy₂ hvx_ne.symm hy₂v hcol_xy₂
    huv.symm hvw hcol_uw
  have hcard := four_le_card_of_four_ne huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
  omega

private lemma not_sn_of_fourCycle_two_pendants_opp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (b : G.Coloring (Fin 2)) {u v w x y₁ y₂ : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (hy₁v : y₁ ≠ v) (hy₁w : y₁ ≠ w) (hy₁x : y₁ ≠ x)
    (hy₂u : y₂ ≠ u) (hy₂v : y₂ ≠ v) (hy₂w : y₂ ≠ w) (hy₂x : y₂ ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (huy₁ : G.Adj u y₁) (hwy₂ : G.Adj w y₂)
    (honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
      ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  obtain ⟨huw_b, hvx_b, hub_vb, _⟩ := bicoloring_fourCycle b huv hvw hwx
  let colFn : V → Fin 3 := fun z ↦
    if b z = b u then (if z = u then 2 else 1)
    else if z = v ∨ z = x then 0 else if G.Adj z u then 1 else 2
  have hcu0 : colFn u = 2 := by simp [colFn]
  have hcv0 : colFn v = 0 := by simp [colFn, hub_vb.symm]
  have hcw0 : colFn w = 1 := by simp [colFn, huw_b, huw_ne.symm]
  have hcx0 : colFn x = 0 := by simp [colFn, hvx_b ▸ hub_vb.symm]
  let c : G.Coloring (Fin 3) :=
    mkFourCycleColoring b colFn huw_b hvx_b hcu0 hcv0 hcw0 hcx0 (by decide) honly
      fun p q hpu hpv _ hpx hq₀Q hpq huniq ↦ by
        have hpq_b := b.valid hpq
        have h1 := Fin.val_ne_of_ne hpq_b
        have hp := (b p).isLt; have hq := (b q).isLt; have hu := (b u).isLt
        simp only [colFn, hpv, hpx, hpu, or_self, ↓reduceIte]
        rcases hq₀Q with hq₀ | hq₀ | hq₀ | hq₀
        · rw [hq₀] at hpq hpq_b ⊢
          simp [hpq_b, hpq]
        · rw [hq₀] at hpq_b ⊢
          have hpb : b p = b u := Fin.ext (by
            have h2 := Fin.val_ne_of_ne hub_vb; omega)
          simp [hpb, hub_vb.symm]
        · rw [hq₀] at hpq hpq_b ⊢
          have hnot_pu : ¬ G.Adj p u := fun hpu' ↦ huw_ne (hq₀.symm ▸ huniq u hpu')
          simp [huw_b ▸ hpq_b, huw_b.symm, huw_ne.symm, hnot_pu]
        · rw [hq₀] at hpq_b ⊢
          have hpb : b p = b u := Fin.ext (by
            have h2 := Fin.val_ne_of_ne (hvx_b ▸ hub_vb); omega)
          simp [hpb, hvx_b ▸ hub_vb.symm]
  have hcy₁ : c y₁ = 1 := by
    have hby₁ : b y₁ ≠ b u := (b.valid huy₁).symm
    simp [c, colFn, hby₁, hy₁v, hy₁x, huy₁.symm]
  have hcy₂ : c y₂ = 2 := by
    obtain ⟨q₀, hq₀Q, _, huniq⟩ := honly y₂ hy₂u hy₂v hy₂w hy₂x
    obtain rfl := huniq w hwy₂.symm
    have hnot_y₂u : ¬ G.Adj y₂ u := fun h ↦ huw_ne (huniq u h)
    have hby₂ : b y₂ ≠ b u := huw_b ▸ (b.valid hwy₂).symm
    change colFn y₂ = 2
    simp [colFn, hby₂, hy₂v, hy₂x, hnot_y₂u]
  have hcx : c x = 0 := by change colFn x = 0; simp [colFn, hvx_b ▸ hub_vb.symm]
  have hcu : c u = 2 := by change colFn u = 2; simp [colFn]
  have hcw : c w = 1 := by change colFn w = 1; simp [colFn, huw_b, huw_ne.symm]
  have hcol_xy₁ : c x ≠ c y₁ := by rw [hcx, hcy₁]; decide
  have hcol_xy₂ : c x ≠ c y₂ := by rw [hcx, hcy₂]; decide
  have hcol_uw : c u ≠ c w := by rw [hcu, hcw]; decide
  have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c huw_ne huv_ne hvw_ne.symm
    hxu.symm huy₁ hwx_ne.symm hvx_ne.symm hy₁w hy₁v hcol_xy₁
    hwx hwy₂ hvx_ne.symm hy₂v hcol_xy₂
    huv.symm hvw hcol_uw
  have hcard := four_le_card_of_four_ne huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
  omega

private lemma not_sn_of_fourCycle_card_six_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (b : G.Coloring (Fin 2)) {u v w x : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (huniq_Q : ∀ y : V, y ∉ ({u, v, w, x} : Set V) →
      ∀ q₁ ∈ ({u, v, w, x} : Set V), ∀ q₂ ∈ ({u, v, w, x} : Set V),
        G.Adj y q₁ → G.Adj y q₂ → q₁ = q₂)
    (hcard6 : 6 ≤ Fintype.card V)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) : False := by
  classical
  let Q : Set V := {u, v, w, x}
  by_cases hex_chain : ∃ y ∉ Q, ∃ q ∈ Q, G.Adj q y ∧ ∃ z ∉ Q, G.Adj y z
  · obtain ⟨y, hyQ, q, hqQ, hqy, z, hzQ, hyz⟩ := hex_chain
    have hy_ne : y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ y ≠ x := by simpa [Q, not_or] using hyQ
    have hz_ne : z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x := by simpa [Q, not_or] using hzQ
    rcases hqQ with rfl | rfl | rfl | rfl
    · exact not_sn_of_fourCycle_ext_chain b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 hy_ne.1 hz_ne.2.1 hz_ne.2.2.1 hz_ne.2.2.2
        hz_ne.1 hvw hwx hxu huv hqy hyz hsn
    · exact not_sn_of_fourCycle_ext_chain b hwx_ne huw_ne.symm hvw_ne.symm hux_ne.symm
        hvx_ne.symm huv_ne hy_ne.2.2.1 hy_ne.2.2.2 hy_ne.1 hy_ne.2.1 hz_ne.2.2.1 hz_ne.2.2.2
        hz_ne.1 hz_ne.2.1 hwx hxu huv hvw hqy hyz hsn
    · exact not_sn_of_fourCycle_ext_chain b hux_ne.symm hvx_ne.symm hwx_ne.symm huv_ne huw_ne
        hvw_ne hy_ne.2.2.2 hy_ne.1 hy_ne.2.1 hy_ne.2.2.1 hz_ne.2.2.2 hz_ne.1 hz_ne.2.1
        hz_ne.2.2.1 hxu huv hvw hwx hqy hyz hsn
    · exact not_sn_of_fourCycle_ext_chain b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy_ne.1 hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 hz_ne.1 hz_ne.2.1 hz_ne.2.2.1 hz_ne.2.2.2
        huv hvw hwx hxu hqy hyz hsn
  · push Not at hex_chain
    let K : Set V := Q ∪ {y : V | y ∉ Q ∧ ∃ q ∈ Q, G.Adj y q}
    have hK_closed : ∀ a ∈ K, ∀ c : V, G.Adj a c → c ∈ K := by
      intro a haK c hac
      by_cases hcQ : c ∈ Q
      · exact Or.inl hcQ
      · rcases haK with haQ | ⟨haQ, q, hqQ, haq⟩
        · exact Or.inr ⟨hcQ, a, haQ, hac.symm⟩
        · exact False.elim (hex_chain a haQ q hqQ haq.symm c hcQ hac)
    have hall_K : ∀ z : V, z ∈ K := fun z ↦ by
      obtain ⟨p⟩ := hconn.preconnected u z
      have huK : u ∈ K := Or.inl (by simp [Q])
      have hwalk : ∀ {a c : V}, G.Walk a c → a ∈ K → c ∈ K := by
        intro a c p
        induction p with
        | nil => exact id
        | @cons a b d hab _ ih => exact fun haK ↦ ih (hK_closed a haK b hab)
      exact hwalk p huK
    have honly : ∀ y : V, y ≠ u → y ≠ v → y ≠ w → y ≠ x →
        ∃ q : V, (q = u ∨ q = v ∨ q = w ∨ q = x) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q := by
      intro y hyu hyv hyw hyx
      have hyQ : y ∉ Q := by simp [Q, hyu, hyv, hyw, hyx]
      rcases hall_K y with hy_in | ⟨_, q, hqQ, hyq⟩
      · exact False.elim (hyQ hy_in)
      · refine ⟨q, by simpa [Q] using hqQ, hyq, fun z hyz ↦ ?_⟩
        by_cases hzQ : z ∈ Q
        · exact huniq_Q y hyQ z hzQ q hqQ hyz hyq
        · exact False.elim (hex_chain y hyQ q hqQ hyq.symm z hzQ hyz)
    have honly_v : ∀ y : V, y ≠ v → y ≠ w → y ≠ x → y ≠ u →
        ∃ q : V, (q = v ∨ q = w ∨ q = x ∨ q = u) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q := by
      intro y hyv hyw hyx hyu
      obtain ⟨q, hqQ, hyq, huniq⟩ := honly y hyu hyv hyw hyx
      refine ⟨q, ?_, hyq, huniq⟩
      rcases hqQ with rfl | rfl | rfl | rfl <;> simp
    have honly_w : ∀ y : V, y ≠ w → y ≠ x → y ≠ u → y ≠ v →
        ∃ q : V, (q = w ∨ q = x ∨ q = u ∨ q = v) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q := by
      intro y hyw hyx hyu hyv
      obtain ⟨q, hqQ, hyq, huniq⟩ := honly y hyu hyv hyw hyx
      refine ⟨q, ?_, hyq, huniq⟩
      rcases hqQ with rfl | rfl | rfl | rfl <;> simp
    have honly_x : ∀ y : V, y ≠ x → y ≠ u → y ≠ v → y ≠ w →
        ∃ q : V, (q = x ∨ q = u ∨ q = v ∨ q = w) ∧ G.Adj y q ∧ ∀ z : V, G.Adj y z → z = q := by
      intro y hyx hyu hyv hyw
      obtain ⟨q, hqQ, hyq, huniq⟩ := honly y hyu hyv hyw hyx
      refine ⟨q, ?_, hyq, huniq⟩
      rcases hqQ with rfl | rfl | rfl | rfl <;> simp
    have hQ_ncard : Q.ncard = 4 := by
      dsimp [Q]
      rw [Set.ncard_insert_of_notMem (by simp [huv_ne, huw_ne, hux_ne]),
        Set.ncard_insert_of_notMem (by simp [hvw_ne, hvx_ne]), Set.ncard_pair hwx_ne]
    have hQc_ge : 2 ≤ Qᶜ.ncard := by
      have htot := Set.ncard_add_ncard_compl Q
      rw [Nat.card_eq_fintype_card, hQ_ncard] at htot
      omega
    obtain ⟨y₁, hy₁Q, y₂, hy₂Q, hy₁₂⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < Qᶜ.ncard)
    rw [Set.mem_compl_iff] at hy₁Q hy₂Q
    have hy₁_ne : y₁ ≠ u ∧ y₁ ≠ v ∧ y₁ ≠ w ∧ y₁ ≠ x := by simpa [Q, not_or] using hy₁Q
    have hy₂_ne : y₂ ≠ u ∧ y₂ ≠ v ∧ y₂ ≠ w ∧ y₂ ≠ x := by simpa [Q, not_or] using hy₂Q
    obtain ⟨q₁, hq₁Q, hy₁q₁, _⟩ := honly y₁ hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1 hy₁_ne.2.2.2
    obtain ⟨q₂, hq₂Q, hy₂q₂, _⟩ := honly y₂ hy₂_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1 hy₂_ne.2.2.2
    rcases hq₁Q with rfl | rfl | rfl | rfl <;> rcases hq₂Q with rfl | rfl | rfl | rfl
    · exact not_sn_of_fourCycle_two_pendants_same b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy₁_ne.2.1 hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₁_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₂_ne.1 hy₁₂ hvw hwx hxu huv hy₁q₁.symm hy₂q₂.symm honly_v hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy₁_ne.2.1 hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₂_ne.1 hvw hwx hxu huv hy₁q₁.symm hy₂q₂.symm honly_v hsn
    · exact not_sn_of_fourCycle_two_pendants_opp b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy₁_ne.2.1 hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₂_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 huv hvw hwx hxu hy₁q₁.symm hy₂q₂.symm honly hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy₂_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1 hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1
        hy₁_ne.2.2.2 huv hvw hwx hxu hy₂q₂.symm hy₁q₁.symm honly hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy₂_ne.2.1 hy₂_ne.2.2.1 hy₂_ne.2.2.2 hy₁_ne.2.1 hy₁_ne.2.2.1
        hy₁_ne.2.2.2 hy₁_ne.1 hvw hwx hxu huv hy₂q₂.symm hy₁q₁.symm honly_v hsn
    · exact not_sn_of_fourCycle_two_pendants_same b hwx_ne huw_ne.symm hvw_ne.symm hux_ne.symm
        hvx_ne.symm huv_ne hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₁_ne.1 hy₁_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₂_ne.1 hy₂_ne.2.1 hy₁₂ hwx hxu huv hvw hy₁q₁.symm hy₂q₂.symm honly_w hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hwx_ne huw_ne.symm hvw_ne.symm hux_ne.symm
        hvx_ne.symm huv_ne hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₁_ne.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₂_ne.1 hy₂_ne.2.1 hwx hxu huv hvw hy₁q₁.symm hy₂q₂.symm honly_w hsn
    · exact not_sn_of_fourCycle_two_pendants_opp b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₁_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₂_ne.1 hvw hwx hxu huv hy₁q₁.symm hy₂q₂.symm honly_v hsn
    · exact not_sn_of_fourCycle_two_pendants_opp b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy₂_ne.2.1 hy₂_ne.2.2.1 hy₂_ne.2.2.2 hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1
        hy₁_ne.2.2.2 huv hvw hwx hxu hy₂q₂.symm hy₁q₁.symm honly hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hwx_ne huw_ne.symm hvw_ne.symm hux_ne.symm
        hvx_ne.symm huv_ne hy₂_ne.2.2.1 hy₂_ne.2.2.2 hy₂_ne.1 hy₁_ne.2.2.1
        hy₁_ne.2.2.2 hy₁_ne.1 hy₁_ne.2.1 hwx hxu huv hvw hy₂q₂.symm hy₁q₁.symm honly_w hsn
    · exact not_sn_of_fourCycle_two_pendants_same b hux_ne.symm hvx_ne.symm hwx_ne.symm huv_ne
        huw_ne hvw_ne hy₁_ne.2.2.2 hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1 hy₂_ne.2.2.2 hy₂_ne.1
        hy₂_ne.2.1 hy₂_ne.2.2.1 hy₁₂ hxu huv hvw hwx hy₁q₁.symm hy₂q₂.symm honly_x hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hux_ne.symm hvx_ne.symm hwx_ne.symm huv_ne
        huw_ne hvw_ne hy₁_ne.2.2.2 hy₁_ne.1 hy₁_ne.2.1 hy₂_ne.2.2.2 hy₂_ne.1
        hy₂_ne.2.1 hy₂_ne.2.2.1 hxu huv hvw hwx hy₁q₁.symm hy₂q₂.symm honly_x hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1 hy₂_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 huv hvw hwx hxu hy₁q₁.symm hy₂q₂.symm honly hsn
    · exact not_sn_of_fourCycle_two_pendants_opp b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
        hux_ne.symm hy₂_ne.2.2.1 hy₂_ne.2.2.2 hy₂_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1
        hy₁_ne.2.2.2 hy₁_ne.1 hvw hwx hxu huv hy₂q₂.symm hy₁q₁.symm honly_v hsn
    · exact not_sn_of_fourCycle_two_pendants_adj b hux_ne.symm hvx_ne.symm hwx_ne.symm huv_ne
        huw_ne hvw_ne hy₂_ne.2.2.2 hy₂_ne.1 hy₂_ne.2.1 hy₁_ne.2.2.2 hy₁_ne.1
        hy₁_ne.2.1 hy₁_ne.2.2.1 hxu huv hvw hwx hy₂q₂.symm hy₁q₁.symm honly_x hsn
    · exact not_sn_of_fourCycle_two_pendants_same b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
        hy₁_ne.1 hy₁_ne.2.1 hy₁_ne.2.2.1 hy₁_ne.2.2.2 hy₂_ne.1 hy₂_ne.2.1 hy₂_ne.2.2.1
        hy₂_ne.2.2.2 hy₁₂ huv hvw hwx hxu hy₁q₁.symm hy₂q₂.symm honly hsn

/-- Any finite connected bipartite graph containing a $4$-cycle `u - v - w - x - u` and satisfying
`G.kSudokuNumber 3 = Fintype.card V - 2` is isomorphic either to `cycleGraph 4` or to
`attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)` for some `i : Fin 4`. -/
theorem eq_cycleGraph_four_or_attachGraph_of_fourCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) {u v w x : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hux_ne : u ≠ x)
    (hvw_ne : v ≠ w) (hvx_ne : v ≠ x) (hwx_ne : w ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) :
    Nonempty (G ≃g cycleGraph 4) ∨
      ∃ i : Fin 4,
        Nonempty (G ≃g attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)) := by
  classical
  obtain ⟨b⟩ := hbip
  obtain ⟨huw_b, hvx_b, hub_vb, hwb_vb, hub_xb, hwb_xb⟩ := bicoloring_fourCycle b huv hvw hwx
  let Q : Set V := {u, v, w, x}
  have hQ_ncard : Q.ncard = 4 := by
    dsimp [Q]
    rw [Set.ncard_insert_of_notMem (by simp [huv_ne, huw_ne, hux_ne]),
      Set.ncard_insert_of_notMem (by simp [hvw_ne, hvx_ne]), Set.ncard_pair hwx_ne]
  have hcard_ge : 4 ≤ Fintype.card V := by
    have hle := Set.ncard_le_ncard (Set.subset_univ Q) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, hQ_ncard] at hle
  rcases eq_or_lt_of_le hcard_ge with hcard4 | hcard5_le
  · exact Or.inl (iso_cycleGraph_four_of_card_four ⟨b⟩ huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
      huv hvw hwx hxu hcard4.symm)
  · by_cases htwo_Q : ∃ y ∉ Q, ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂ ∧ G.Adj y q₁ ∧ G.Adj y q₂
    · exfalso
      obtain ⟨y, hyQ, q₁, hq₁Q, q₂, hq₂Q, hq_ne, h₁, h₂⟩ := htwo_Q
      have hy_ne : y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ y ≠ x := by
        simpa [Q, not_or] using hyQ
      by_cases hby : b y = b v
      · have hq_uw : ∀ q ∈ Q, G.Adj y q → q = u ∨ q = w := fun q hqQ hyq ↦ by
          rcases hqQ with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (b.valid hyq hby)
          · exact Or.inr rfl
          · exact False.elim (b.valid hyq (hby.trans hvx_b))
        have h₁' := hq_uw q₁ hq₁Q h₁
        have h₂' := hq_uw q₂ hq₂Q h₂
        have hyu : G.Adj y u := by rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
          first | assumption | exact False.elim (hq_ne rfl)
        have hyw : G.Adj y w := by rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
          first | assumption | exact False.elim (hq_ne rfl)
        exact not_sn_of_fourCycle_with_two_adj b huv_ne huw_ne hux_ne hvw_ne hvx_ne hwx_ne
          hy_ne.1 hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 huv hvw hwx hxu hyu hyw hsn
      · have hby_u : b y = b u := by
          have h1 := Fin.val_ne_of_ne hby
          have hy := (b y).isLt; have hv := (b v).isLt; have hu := (b u).isLt
          have h2 := Fin.val_ne_of_ne hub_vb
          exact Fin.ext (by omega)
        have hq_vx : ∀ q ∈ Q, G.Adj y q → q = v ∨ q = x := fun q hqQ hyq ↦ by
          rcases hqQ with rfl | rfl | rfl | rfl
          · exact False.elim (b.valid hyq hby_u)
          · exact Or.inl rfl
          · exact False.elim (b.valid hyq (hby_u.trans huw_b))
          · exact Or.inr rfl
        have h₁' := hq_vx q₁ hq₁Q h₁
        have h₂' := hq_vx q₂ hq₂Q h₂
        have hyv : G.Adj y v := by rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
          first | assumption | exact False.elim (hq_ne rfl)
        have hyx : G.Adj y x := by rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
          first | assumption | exact False.elim (hq_ne rfl)
        exact not_sn_of_fourCycle_with_two_adj b hvw_ne hvx_ne huv_ne.symm hwx_ne huw_ne.symm
          hux_ne.symm hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 hy_ne.1 hvw hwx hxu huv hyv hyx hsn
    · push Not at htwo_Q
      have huniq_Q : ∀ y ∉ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, G.Adj y q₁ → G.Adj y q₂ → q₁ = q₂ := by
        intro y hyQ q₁ hq₁Q q₂ hq₂Q h₁ h₂
        by_contra hne
        exact htwo_Q y hyQ q₁ hq₁Q q₂ hq₂Q hne h₁ h₂
      rcases eq_or_lt_of_le (by omega : 5 ≤ Fintype.card V) with hcard5 | hcard6_le
      · right
        have hQc_pos : 0 < Qᶜ.ncard := by
          rw [Set.ncard_compl, Nat.card_eq_fintype_card, hQ_ncard]; omega
        obtain ⟨y, hyQ⟩ := (Set.ncard_pos (Set.toFinite Qᶜ)).mp hQc_pos
        rw [Set.mem_compl_iff] at hyQ
        have hy_ne : y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ y ≠ x := by simpa [Q, not_or] using hyQ
        have hQ_univ_compl : ∀ z : V, z ≠ y → z ∈ Q := fun z hzy ↦ by
          by_contra hzQ
          have hsub : insert z (insert y Q) ⊆ Set.univ := Set.subset_univ _
          have hy_not_Q : y ∉ Q := hyQ
          have hz_not_yQ : z ∉ insert y Q := by simp [hzy, hzQ]
          have h5 : (insert z (insert y Q) : Set V).ncard = 6 := by
            rw [Set.ncard_insert_of_notMem hz_not_yQ (Set.toFinite _),
              Set.ncard_insert_of_notMem hy_not_Q (Set.toFinite _), hQ_ncard]
          have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, h5] at hnc
          omega
        obtain ⟨p⟩ := hconn.preconnected y u
        have hex_q : ∃ q ∈ Q, G.Adj y q := by
          cases p with
          | nil => exact False.elim (hy_ne.1 rfl)
          | @cons _ z _ hyz _ =>
            exact ⟨z, hQ_univ_compl z (G.ne_of_adj hyz).symm, hyz⟩
        obtain ⟨q₀, hq₀Q, hyq₀⟩ := hex_q
        rcases hq₀Q with hq₀ | hq₀ | hq₀ | hq₀
        · rw [hq₀] at hyq₀
          refine ⟨0, iso_attach_cycleGraph_four_zero_of_card_five ⟨b⟩ huv_ne huw_ne hux_ne
            hvw_ne hvx_ne hwx_ne hy_ne.1 hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 huv hvw hwx hxu
            hyq₀.symm
            (fun h ↦ huv_ne.symm (huniq_Q y hyQ v (by simp [Q]) u (by simp [Q]) h.symm hyq₀))
            (fun h ↦ huw_ne.symm (huniq_Q y hyQ w (by simp [Q]) u (by simp [Q]) h.symm hyq₀))
            (fun h ↦ hux_ne.symm (huniq_Q y hyQ x (by simp [Q]) u (by simp [Q]) h.symm hyq₀))
            hcard5.symm⟩
        · rw [hq₀] at hyq₀
          obtain ⟨e₀⟩ := iso_attach_cycleGraph_four_zero_of_card_five ⟨b⟩ hvw_ne hvx_ne
            huv_ne.symm hwx_ne huw_ne.symm hux_ne.symm hy_ne.2.1 hy_ne.2.2.1 hy_ne.2.2.2 hy_ne.1
            hvw hwx hxu huv hyq₀.symm
            (fun h ↦ hvw_ne.symm (huniq_Q y hyQ w (by simp [Q]) v (by simp [Q]) h.symm hyq₀))
            (fun h ↦ hvx_ne.symm (huniq_Q y hyQ x (by simp [Q]) v (by simp [Q]) h.symm hyq₀))
            (fun h ↦ huv_ne (huniq_Q y hyQ u (by simp [Q]) v (by simp [Q]) h.symm hyq₀))
            hcard5.symm
          exact ⟨1, ⟨e₀.trans (attachGraph_cycleGraph_four_iso 1).symm⟩⟩
        · rw [hq₀] at hyq₀
          obtain ⟨e₀⟩ := iso_attach_cycleGraph_four_zero_of_card_five ⟨b⟩ hwx_ne huw_ne.symm
            hvw_ne.symm hux_ne.symm hvx_ne.symm huv_ne hy_ne.2.2.1 hy_ne.2.2.2 hy_ne.1 hy_ne.2.1
            hwx hxu huv hvw hyq₀.symm
            (fun h ↦ hwx_ne.symm (huniq_Q y hyQ x (by simp [Q]) w (by simp [Q]) h.symm hyq₀))
            (fun h ↦ huw_ne (huniq_Q y hyQ u (by simp [Q]) w (by simp [Q]) h.symm hyq₀))
            (fun h ↦ hvw_ne (huniq_Q y hyQ v (by simp [Q]) w (by simp [Q]) h.symm hyq₀))
            hcard5.symm
          exact ⟨2, ⟨e₀.trans (attachGraph_cycleGraph_four_iso 2).symm⟩⟩
        · rw [hq₀] at hyq₀
          obtain ⟨e₀⟩ := iso_attach_cycleGraph_four_zero_of_card_five ⟨b⟩ hux_ne.symm hvx_ne.symm
            hwx_ne.symm huv_ne huw_ne hvw_ne hy_ne.2.2.2 hy_ne.1 hy_ne.2.1 hy_ne.2.2.1
            hxu huv hvw hwx hyq₀.symm
            (fun h ↦ hux_ne (huniq_Q y hyQ u (by simp [Q]) x (by simp [Q]) h.symm hyq₀))
            (fun h ↦ hvx_ne (huniq_Q y hyQ v (by simp [Q]) x (by simp [Q]) h.symm hyq₀))
            (fun h ↦ hwx_ne (huniq_Q y hyQ w (by simp [Q]) x (by simp [Q]) h.symm hyq₀))
            hcard5.symm
          exact ⟨3, ⟨e₀.trans (attachGraph_cycleGraph_four_iso 3).symm⟩⟩
      · exact False.elim (not_sn_of_fourCycle_card_six_le hconn b huv_ne huw_ne hux_ne hvw_ne
          hvx_ne hwx_ne huv hvw hwx hxu huniq_Q hcard6_le hsn)

end FourCycleCase

end Papers.arxiv_2505_04920
