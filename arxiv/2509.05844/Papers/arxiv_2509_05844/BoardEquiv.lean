module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Marrow, "The $3\times 3$ Solution
   to the Game of Tak", arXiv:2509.05844 (v1), https://arxiv.org/abs/2509.05844. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05844.Bridge
public import Papers.arxiv_2509_05844.Combinatorics

/-!
# Exact Equivalence Between `Board3` and General `Board 3` Rules

This module closes the semantic loop between the fast executable $3 \times 3$ representation
`Board3` / `Move3` and the general $n \times n$ Tak rules on `Board 3 = Coord 3 → Stack` and
`Move 3` from `Defs.lean`:

* `Board3.hasRoad_iff_hasRoad`, `Board3.isFull_iff_isBoardFull`, `Board3.flatCount_eq`, and
  `Board3.isWin_iff_isWin`: exact equivalence of road, full-board, flat-count, and win predicates.
* `Board3.isLegalMove3_eq_isLegalMove`, `Board3.exists_move3_of_isLegalMove`, and
  `Board3.toBoard_applyMove3`: exact equivalence of legal moves and move execution on capstone-free
  $3 \times 3$ boards.
* `Board3.stoneCount` & `Board3.stoneCount_applyMove3_le`: each move adds at most $1$ stone of the
  moving player and $0$ of the opponent, so within $6$ Black–White rounds from any 3-stone Turn-2
  board neither player can ever reach the 10-stone supply limit (`availStones 3 = 10`).
* `ForcesWhiteWinGeneral` & `white_forced_win_general`: **Theorem 3** stated directly in terms of
  the general `Board 3`, `Move 3`, `isLegalMove`, `applyMove`, and `IsWin` definitions of
  `Defs.lean`.
-/

public section

namespace Papers.arxiv_2509_05844

/-! ## Helper Lookup Table and Square-Level Equivalences -/

private def sq3Table (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool) : Sq3 → Bool
  | .a1 => a1 | .a2 => a2 | .a3 => a3
  | .b1 => b1 | .b2 => b2 | .b3 => b3
  | .c1 => c1 | .c2 => c2 | .c3 => c3

private theorem sq3Table_apply (f : Sq3 → Bool) (q : Sq3) :
    sq3Table (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3) q = f q := by
  cases q <;> rfl

private theorem board3_controls_eq (b : Board3) (p : Player) (q : Sq3) :
    b.controls p q = controlsSquare b.toBoard p q.toCoord := by
  rw [Board3.controls_def, controlsSquare_def, Board3.toBoard_toCoord]
  cases b.get q with
  | nil => rfl
  | cons pc _ =>
    rcases pc with ⟨o, k⟩
    cases o <;> cases p <;> rfl

private theorem board3_isRoadSq_eq (b : Board3) (p : Player) (q : Sq3) :
    b.isRoadSq p q = isRoadSquare b.toBoard p q.toCoord := by
  rw [Board3.isRoadSq_def, isRoadSquare_def, Board3.toBoard_toCoord]
  cases b.get q with
  | nil => rfl
  | cons pc _ =>
    rcases pc with ⟨o, k⟩
    cases o <;> cases k <;> cases p <;> rfl

private theorem board3_isFlatSq_eq (b : Board3) (p : Player) (q : Sq3) :
    b.isFlatSq p q = isFlatControlled b.toBoard p q.toCoord := by
  rw [Board3.isFlatSq_def, isFlatControlled_def, Board3.toBoard_toCoord]
  cases b.get q with
  | nil => rfl
  | cons pc _ =>
    rcases pc with ⟨o, k⟩
    cases o <;> cases k <;> cases p <;> rfl

/-! ## Equivalence of Full-Board, Flat-Stone Count, Road, and Win Predicates -/

/-- Exact equivalence of `Board3.isFull` and `IsBoardFull b.toBoard`. -/
theorem Board3.isFull_iff_isBoardFull (b : Board3) :
    b.isFull = true ↔ IsBoardFull b.toBoard := by
  constructor
  · intro h q
    rw [Board3.toBoard_apply]
    rw [Board3.isFull_def] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩, hc1⟩, hc2⟩, hc3⟩
    cases Sq3.ofCoord q <;> assumption
  · intro h
    rw [Board3.isFull_def]
    have hne : ∀ q : Sq3, b.get q ≠ [] := fun q => by
      have := h q.toCoord
      rwa [Board3.toBoard_toCoord] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hne .a1, hne .a2⟩, hne .a3⟩, hne .b1⟩, hne .b2⟩, hne .b3⟩,
      hne .c1⟩, hne .c2⟩, hne .c3⟩

/-- Exact equality of flat-stone counts `b.flatCount p = flatCount b.toBoard p`. -/
theorem Board3.flatCount_eq (b : Board3) (p : Player) :
    b.flatCount p = Papers.arxiv_2509_05844.flatCount b.toBoard p := by
  rw [Papers.arxiv_2509_05844.flatCount_def]
  have hcard :
      (Finset.univ.filter (fun q : Coord 3 => isFlatControlled b.toBoard p q = true)).card =
      (Finset.univ.filter (fun q : Sq3 => b.isFlatSq p q = true)).card := by
    refine Finset.card_bij (fun q _ => Sq3.ofCoord q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [board3_isFlatSq_eq, Sq3.toCoord_ofCoord]
      exact hq
    · intro q₁ _ q₂ _ heq
      have := congrArg Sq3.toCoord heq
      simpa [Sq3.toCoord_ofCoord] using this
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨q.toCoord, ?_, Sq3.ofCoord_toCoord q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← board3_isFlatSq_eq]
      exact hq
  rw [hcard]
  have hcnt : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
      (if a1 then 1 else 0) + (if a2 then 1 else 0) + (if a3 then 1 else 0) +
      (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
      (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) =
      (Finset.univ.filter (fun q : Sq3 => sq3Table a1 a2 a3 b1 b2 b3 c1 c2 c3 q = true)).card := by
    decide
  let f : Sq3 → Bool := b.isFlatSq p
  rw [Board3.flatCount_def]
  simpa only [sq3Table_apply] using
    hcnt (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)

private theorem ns_chain_implies_formula (f : Sq3 → Bool)
    (hfail :
      ((f .a1 && f .a2 && f .a3) || (f .b1 && f .b2 && f .b3) || (f .c1 && f .c2 && f .c3) ||
       (f .a2 && f .b2 && ((f .a1 && f .b3) || (f .b1 && f .a3))) ||
       (f .b2 && f .c2 && ((f .b1 && f .c3) || (f .c1 && f .b3))) ||
       (f .a2 && f .b2 && f .c2 && ((f .a1 && f .c3) || (f .c1 && f .a3)))) = false) :
    ∃ side : Sq3 → Bool,
      (∀ q : Sq3, f q = true → q.toCoord.2.1 = 0 → side q = true) ∧
      (∀ q : Sq3, f q = true → q.toCoord.2.1 = 2 → side q = false) ∧
      (∀ q₁ q₂ : Sq3, f q₁ = true → f q₂ = true → isOrthAdj3 q₁ q₂ = true →
        side q₁ = side q₂) := by
  let sdFn (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool) : Sq3 → Bool
    | .a1 | .b1 | .c1 => true
    | .a2 => a2 && (a1 || (b2 && b1) || (b2 && c2 && c1))
    | .b2 => b2 && (b1 || (a2 && a1) || (c2 && c1))
    | .c2 => c2 && (c1 || (b2 && b1) || (b2 && a2 && a1))
    | .a3 | .b3 | .c3 => false
  let side : Sq3 → Bool :=
    sdFn (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)
  refine ⟨side, ?_, ?_, ?_⟩
  · intro q _ h0
    rw [Sq3.toCoord_row_eq_zero_iff] at h0
    rcases h0 with rfl | rfl | rfl <;> rfl
  · intro q _ h2
    rw [Sq3.toCoord_row_eq_two_iff] at h2
    rcases h2 with rfl | rfl | rfl <;> rfl
  · intro q₁ q₂ h1 h2 hadj
    have hdec : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool) (x y : Sq3),
        ((a1 && a2 && a3) || (b1 && b2 && b3) || (c1 && c2 && c3) ||
         (a2 && b2 && ((a1 && b3) || (b1 && a3))) ||
         (b2 && c2 && ((b1 && c3) || (c1 && b3))) ||
         (a2 && b2 && c2 && ((a1 && c3) || (c1 && a3)))) = false →
        sq3Table a1 a2 a3 b1 b2 b3 c1 c2 c3 x = true →
        sq3Table a1 a2 a3 b1 b2 b3 c1 c2 c3 y = true →
        isOrthAdj3 x y = true →
        sdFn a1 a2 a3 b1 b2 b3 c1 c2 c3 x = sdFn a1 a2 a3 b1 b2 b3 c1 c2 c3 y := by
      decide
    exact hdec (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)
      q₁ q₂ hfail (by rw [sq3Table_apply]; exact h1) (by rw [sq3Table_apply]; exact h2) hadj

private def nsCanonicalPaths : List (List Sq3) :=
  [[.a1, .a2, .a3], [.b1, .b2, .b3], [.c1, .c2, .c3],
   [.a1, .a2, .b2, .b3], [.b1, .b2, .a2, .a3],
   [.b1, .b2, .c2, .c3], [.c1, .c2, .b2, .b3],
   [.a1, .a2, .b2, .c2, .c3], [.c1, .c2, .b2, .a2, .a3]]

private theorem nsCanonicalPaths_valid :
    ∀ path ∈ nsCanonicalPaths,
      (path.map Sq3.toCoord).Nodup ∧
      (path.map Sq3.toCoord).IsChain IsOrthAdj ∧
      (∃ q₀ ∈ path.map Sq3.toCoord, q₀.2.1 = 0) ∧
      (∃ q₁ ∈ path.map Sq3.toCoord, q₁.2.1 + 1 = 3) := by
  decide

/-- Exact equivalence of `Board3.hasNorthSouthRoad` and `HasNorthSouthRoad b.toBoard p`. -/
theorem Board3.hasNorthSouthRoad_iff (b : Board3) (p : Player) :
    b.hasNorthSouthRoad p = true ↔ HasNorthSouthRoad b.toBoard p := by
  let f : Sq3 → Bool := b.isRoadSq p
  constructor
  · intro h
    have hex : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
        ((a1 && a2 && a3) || (b1 && b2 && b3) || (c1 && c2 && c3) ||
         (a2 && b2 && ((a1 && b3) || (b1 && a3))) ||
         (b2 && c2 && ((b1 && c3) || (c1 && b3))) ||
         (a2 && b2 && c2 && ((a1 && c3) || (c1 && a3)))) = true →
        ∃ path ∈ nsCanonicalPaths,
          path.all (sq3Table a1 a2 a3 b1 b2 b3 c1 c2 c3) = true := by
      decide
    rw [Board3.hasNorthSouthRoad_def] at h
    rcases hex (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3) h with
      ⟨path, hmem, hall⟩
    have hval := nsCanonicalPaths_valid path hmem
    refine ⟨path.map Sq3.toCoord, hval.1, ⟨?_, hval.2.1⟩, hval.2.2.1, hval.2.2.2⟩
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    rw [← board3_isRoadSq_eq]
    have hx' := List.all_eq_true.mp hall x hx
    rwa [sq3Table_apply] at hx'
  · rintro ⟨path, _, ⟨hroad, hchain⟩, ⟨q₀, hq₀, hrow0⟩, ⟨q₁, hq₁, hrow2⟩⟩
    cases hres : b.hasNorthSouthRoad p with
    | true => rfl
    | false =>
      exfalso
      rw [Board3.hasNorthSouthRoad_def] at hres
      rcases ns_chain_implies_formula f hres with ⟨side, hsouth, hnorth, hadj⟩
      have hconst : ∀ L : List (Coord 3),
          (∀ q ∈ L, isRoadSquare b.toBoard p q = true) →
          L.IsChain IsOrthAdj →
          ∀ x ∈ L, ∀ y ∈ L, side (Sq3.ofCoord x) = side (Sq3.ofCoord y) := by
        intro L
        induction L with
        | nil => intro _ _ x hx; simp at hx
        | cons a as ih =>
          intro hr hc x hx y hy
          cases as with
          | nil =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
            subst hx; subst hy; rfl
          | cons b' bs =>
            have hab : IsOrthAdj a b' := (List.isChain_cons_cons.mp hc).1
            have hc' : (b' :: bs).IsChain IsOrthAdj := (List.isChain_cons_cons.mp hc).2
            have hr' : ∀ q ∈ b' :: bs, isRoadSquare b.toBoard p q = true :=
              fun q hq => hr q (List.mem_cons_of_mem a hq)
            have ha_f : f (Sq3.ofCoord a) = true := by
              change b.isRoadSq p (Sq3.ofCoord a) = true
              rw [board3_isRoadSq_eq, Sq3.toCoord_ofCoord]
              exact hr a List.mem_cons_self
            have hb_f : f (Sq3.ofCoord b') = true := by
              change b.isRoadSq p (Sq3.ofCoord b') = true
              rw [board3_isRoadSq_eq, Sq3.toCoord_ofCoord]
              exact hr' b' List.mem_cons_self
            have hab_eq : side (Sq3.ofCoord a) = side (Sq3.ofCoord b') := by
              apply hadj _ _ ha_f hb_f
              rw [isOrthAdj3_def, decide_eq_true_eq, Sq3.toCoord_ofCoord, Sq3.toCoord_ofCoord]
              exact hab
            have h_all_eq_b : ∀ z ∈ a :: b' :: bs,
                side (Sq3.ofCoord z) = side (Sq3.ofCoord b') := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hab_eq
              · exact ih hr' hc' z hz' b' List.mem_cons_self
            exact (h_all_eq_b x hx).trans (h_all_eq_b y hy).symm
      have hq0_f : f (Sq3.ofCoord q₀) = true := by
        change b.isRoadSq p (Sq3.ofCoord q₀) = true
        rw [board3_isRoadSq_eq, Sq3.toCoord_ofCoord]
        exact hroad q₀ hq₀
      have hq1_f : f (Sq3.ofCoord q₁) = true := by
        change b.isRoadSq p (Sq3.ofCoord q₁) = true
        rw [board3_isRoadSq_eq, Sq3.toCoord_ofCoord]
        exact hroad q₁ hq₁
      have hs0 : side (Sq3.ofCoord q₀) = true :=
        hsouth _ hq0_f (by simpa [Sq3.toCoord_ofCoord] using hrow0)
      have hs1 : side (Sq3.ofCoord q₁) = false :=
        hnorth _ hq1_f (by simpa [Sq3.toCoord_ofCoord] using (show q₁.2.1 = 2 by omega))
      have heq : side (Sq3.ofCoord q₀) = side (Sq3.ofCoord q₁) :=
        hconst path hroad hchain q₀ hq₀ q₁ hq₁
      rw [hs0, hs1] at heq
      contradiction

/-- Exact equivalence of `Board3.hasEastWestRoad` and `HasEastWestRoad b.toBoard p`. -/
theorem Board3.hasEastWestRoad_iff (b : Board3) (p : Player) :
    b.hasEastWestRoad p = true ↔ HasEastWestRoad b.toBoard p := by
  let s : BoardSym := ⟨true, false, false⟩
  have hEW_NS : b.hasEastWestRoad p = (s.applyBoard b).hasNorthSouthRoad p := by
    rw [Board3.hasEastWestRoad_def, Board3.hasNorthSouthRoad_def]
    simp only [BoardSym.isRoadSq_applyBoard]
    have h : ∀ (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool),
        let g := sq3Table a1 a2 a3 b1 b2 b3 c1 c2 c3
        ((a1 && b1 && c1) || (a2 && b2 && c2) || (a3 && b3 && c3) ||
         (b1 && b2 && ((a1 && c2) || (a2 && c1))) ||
         (b2 && b3 && ((a2 && c3) || (a3 && c2))) ||
         (b1 && b2 && b3 && ((a1 && c3) || (a3 && c1)))) =
        ((g (s.inv.applySq .a1) && g (s.inv.applySq .a2) && g (s.inv.applySq .a3)) ||
         (g (s.inv.applySq .b1) && g (s.inv.applySq .b2) && g (s.inv.applySq .b3)) ||
         (g (s.inv.applySq .c1) && g (s.inv.applySq .c2) && g (s.inv.applySq .c3)) ||
         (g (s.inv.applySq .a2) && g (s.inv.applySq .b2) &&
           ((g (s.inv.applySq .a1) && g (s.inv.applySq .b3)) ||
            (g (s.inv.applySq .b1) && g (s.inv.applySq .a3)))) ||
         (g (s.inv.applySq .b2) && g (s.inv.applySq .c2) &&
           ((g (s.inv.applySq .b1) && g (s.inv.applySq .c3)) ||
            (g (s.inv.applySq .c1) && g (s.inv.applySq .b3)))) ||
         (g (s.inv.applySq .a2) && g (s.inv.applySq .b2) && g (s.inv.applySq .c2) &&
           ((g (s.inv.applySq .a1) && g (s.inv.applySq .c3)) ||
            (g (s.inv.applySq .c1) && g (s.inv.applySq .a3))))) := by
      decide
    let f : Sq3 → Bool := b.isRoadSq p
    simpa only [sq3Table_apply] using
      h (f .a1) (f .a2) (f .a3) (f .b1) (f .b2) (f .b3) (f .c1) (f .c2) (f .c3)
  rw [hEW_NS, Board3.hasNorthSouthRoad_iff]
  have hswap_road : ∀ q : Coord 3,
      isRoadSquare (s.applyBoard b).toBoard p q = isRoadSquare b.toBoard p q.swap := by
    intro q
    have hq : (Sq3.ofCoord q).toCoord = q := Sq3.toCoord_ofCoord q
    rw [← hq, ← board3_isRoadSq_eq, BoardSym.isRoadSq_applyBoard, board3_isRoadSq_eq]
    congr 1
    revert q
    decide
  have hswap_adj : ∀ q₁ q₂ : Coord 3, IsOrthAdj q₁.swap q₂.swap ↔ IsOrthAdj q₁ q₂ := by
    intro q₁ q₂
    rw [IsOrthAdj_def, IsOrthAdj_def]
    simp only [Prod.fst_swap, Prod.snd_swap]
    exact or_comm
  constructor
  · rintro ⟨path, hnd, ⟨hr, hc⟩, ⟨q₀, hq₀, h0⟩, ⟨q₁, hq₁, h2⟩⟩
    refine ⟨path.map Prod.swap, hnd.map Prod.swap_injective, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
      rw [← hswap_road]; exact hr x hx
    · exact List.isChain_map_of_isChain _ (fun _ _ h => (hswap_adj _ _).mpr h) hc
    · exact ⟨q₀.swap, List.mem_map_of_mem hq₀, h0⟩
    · exact ⟨q₁.swap, List.mem_map_of_mem hq₁, h2⟩
  · rintro ⟨path, hnd, ⟨hr, hc⟩, ⟨q₀, hq₀, h0⟩, ⟨q₁, hq₁, h2⟩⟩
    refine ⟨path.map Prod.swap, hnd.map Prod.swap_injective, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
      rw [hswap_road, Prod.swap_swap]; exact hr x hx
    · exact List.isChain_map_of_isChain _ (fun _ _ h => (hswap_adj _ _).mpr h) hc
    · exact ⟨q₀.swap, List.mem_map_of_mem hq₀, h0⟩
    · exact ⟨q₁.swap, List.mem_map_of_mem hq₁, h2⟩

/-- Exact equivalence of `Board3.hasRoad` and `HasRoad b.toBoard p`. -/
theorem Board3.hasRoad_iff_hasRoad (b : Board3) (p : Player) :
    b.hasRoad p = true ↔ HasRoad b.toBoard p := by
  rw [Board3.hasRoad_def, HasRoad_def, Bool.or_eq_true,
    Board3.hasNorthSouthRoad_iff, Board3.hasEastWestRoad_iff]

/-- Exact equivalence of `Board3.isWin` and `IsWin b.toBoard p`. -/
theorem Board3.isWin_iff_isWin (b : Board3) (p : Player) :
    b.isWin p = true ↔ IsWin b.toBoard p := by
  rw [Board3.isWin_def, IsWin_def, HasFlatWin_def]
  cases hrp : b.hasRoad p with
  | true =>
    simp only [↓reduceIte, true_iff]
    exact Or.inl ((Board3.hasRoad_iff_hasRoad b p).mp hrp)
  | false =>
    have hnrp : ¬ HasRoad b.toBoard p := fun h => by
      have := (Board3.hasRoad_iff_hasRoad b p).mpr h
      rw [hrp] at this; contradiction
    simp only [Bool.false_eq_true, ↓reduceIte, hnrp, false_or]
    cases hfull : b.isFull with
    | false =>
      have hnfull : ¬ IsBoardFull b.toBoard := fun h => by
        have := (Board3.isFull_iff_isBoardFull b).mpr h
        rw [hfull] at this; contradiction
      simp [hnfull]
    | true =>
      have hfull' : IsBoardFull b.toBoard := (Board3.isFull_iff_isBoardFull b).mp hfull
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfull', true_and]
      cases hrw : b.hasRoad .white with
      | true =>
        have hrw' : HasRoad b.toBoard .white := (Board3.hasRoad_iff_hasRoad b .white).mp hrw
        simp [hrw']
      | false =>
        have hnrw : ¬ HasRoad b.toBoard .white := fun h => by
          have := (Board3.hasRoad_iff_hasRoad b .white).mpr h
          rw [hrw] at this; contradiction
        cases hrb : b.hasRoad .black with
        | true =>
          have hrb' : HasRoad b.toBoard .black := (Board3.hasRoad_iff_hasRoad b .black).mp hrb
          simp [hrb']
        | false =>
          have hnrb : ¬ HasRoad b.toBoard .black := fun h => by
            have := (Board3.hasRoad_iff_hasRoad b .black).mpr h
            rw [hrb] at this; contradiction
          simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnrw, hnrb, not_false_eq_true,
            true_and, Nat.blt_eq, Board3.flatCount_eq]

/-! ## Equivalence of Moves (`Move3` ↔ `Move 3`) on Capstone-Free Boards -/

/-- A $3 \times 3$ board is capstone-free if no tower contains a capstone (always true in
$3 \times 3$ Tak, where Table 1 grants $0$ capstones to each player). -/
def Board3.CapstoneFree (b : Board3) : Prop :=
  ∀ (q : Sq3) (pc : Piece), pc ∈ b.get q → pc.kind ≠ .capstone

private theorem stepCoord_one_eq_stepSq1 (q : Sq3) (d : Direction) :
    stepCoord q.toCoord d 1 = (stepSq1 q d).map Sq3.toCoord := by
  revert q d; decide

private theorem stepCoord_two_eq_stepSq1 (q : Sq3) (d : Direction) :
    stepCoord q.toCoord d 2 = ((stepSq1 q d).bind (fun q₁ => stepSq1 q₁ d)).map Sq3.toCoord := by
  revert q d; decide

private theorem stepSq1_ne_self (q q₁ : Sq3) (d : Direction) (h : stepSq1 q d = some q₁) :
    q₁ ≠ q := by
  revert q q₁ d h; decide

private theorem stepSq1_two_ne (q q₁ q₂ : Sq3) (d : Direction)
    (h1 : stepSq1 q d = some q₁) (h2 : stepSq1 q₁ d = some q₂) :
    q₁ ≠ q ∧ q₂ ≠ q ∧ q₂ ≠ q₁ := by
  revert q q₁ q₂ d h1 h2; decide

private theorem canDropOnto_of_capstoneFree {carried dest : Stack} {c : ℕ} {isLast : Bool}
    (hcf : ∀ pc ∈ carried, pc.kind ≠ .capstone) :
    canDropOnto carried c dest isLast =
      match dest with
      | [] => true
      | ⟨_, .flat⟩ :: _ => true
      | _ => false := by
  rw [canDropOnto_def]
  cases dest with
  | nil => rfl
  | cons pc _ =>
    rcases pc with ⟨o, k⟩
    cases k with
    | flat => rfl
    | capstone => rfl
    | standing =>
      cases carried with
      | nil => simp
      | cons pc' rest =>
        cases rest with
        | cons _ _ => simp
        | nil =>
          rcases pc' with ⟨o', k'⟩
          have hk' : k' ≠ .capstone := hcf ⟨o', k'⟩ List.mem_cons_self
          cases k' with
          | capstone => exact absurd rfl hk'
          | flat => simp
          | standing => simp

private theorem dropOntoStack_of_capstoneFree {carried dest : Stack} {c : ℕ}
    (hcf : ∀ pc ∈ carried, pc.kind ≠ .capstone) :
    dropOntoStack carried c dest = carried.drop (carried.length - c) ++ dest := by
  rw [dropOntoStack_def]
  generalize hd : carried.drop (carried.length - c) = dropped
  have hcf_d : ∀ pc ∈ dropped, pc.kind ≠ .capstone := by
    intro pc hpc
    rw [← hd] at hpc
    exact hcf pc (List.mem_of_mem_drop hpc)
  cases dropped with
  | nil => simp
  | cons pc rest =>
    cases rest with
    | cons _ _ => simp
    | nil =>
      rcases pc with ⟨o, k⟩
      have hk : k ≠ .capstone := hcf_d ⟨o, k⟩ List.mem_cons_self
      cases k with
      | capstone => exact absurd rfl hk
      | flat => simp
      | standing => simp

private theorem board3_set_toBoard (b : Board3) (q : Sq3) (s : Stack) :
    (b.set q s).toBoard = Function.update b.toBoard q.toCoord s := by
  funext x
  rw [Board3.toBoard_apply]
  by_cases hx : x = q.toCoord
  · subst hx
    rw [Sq3.ofCoord_toCoord, Board3.get_set_self, Function.update_self]
  · have hne : q ≠ Sq3.ofCoord x := by
      intro h; apply hx; rw [h, Sq3.toCoord_ofCoord]
    rw [Board3.get_set_ne _ hne, Function.update_of_ne hx, Board3.toBoard_apply]

/-- Exact equivalence between `isLegalMove3 b p m` and general `isLegalMove b.toBoard p m.toMove`
on any capstone-free $3 \times 3$ board `b`. -/
theorem Board3.isLegalMove3_eq_isLegalMove (b : Board3) (hcf : b.CapstoneFree)
    (p : Player) (m : Move3) :
    isLegalMove3 b p m = isLegalMove b.toBoard p m.toMove := by
  cases m with
  | place q st =>
    cases st <;>
      simp [isLegalMove3_place, isLegalMove_place]
  | slide q d dp =>
    rw [isLegalMove3_slide, Move3.toMove_slide, isLegalMove_slide, ← board3_controls_eq,
      Board3.toBoard_toCoord]
    cases hctrl : b.controls p q with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hcf_take : ∀ k, ∀ pc ∈ (b.get q).take k, pc.kind ≠ .capstone :=
        fun k pc hpc => hcf q pc (List.mem_of_mem_take hpc)
      have htot_eq : dp.toList.sum = dp.total := DropPattern3.sum_toList dp
      have hne_list : dp.toList.isEmpty = false := by cases dp <;> rfl
      have htot_range : 1 ≤ dp.total ∧ dp.total ≤ 3 := by cases dp <;> decide
      cases hblt : Nat.blt (b.get q).length dp.total with
      | true =>
        have hlt : (b.get q).length < dp.total := Nat.blt_eq.mp hblt
        have hnot : ¬ (1 ≤ dp.total ∧ dp.total ≤ min 3 (b.get q).length) := by omega
        simp only [↓reduceIte, hne_list, Bool.not_false, Bool.true_and, htot_eq,
          decide_eq_false hnot, Bool.false_and]
      | false =>
        have hge : dp.total ≤ (b.get q).length := by
          have hne := Bool.eq_false_iff.mp hblt
          by_contra hlt; exact hne (Nat.blt_eq.mpr (by omega))
        have hok : 1 ≤ dp.total ∧ dp.total ≤ min 3 (b.get q).length := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hne_list, Bool.not_false, Bool.true_and,
          htot_eq, decide_eq_true hok]
        cases dp with
        | d1 | d2 | d3 =>
          simp only [DropPattern3.toList_d1, DropPattern3.toList_d2, DropPattern3.toList_d3]
          rw [canSlideSteps_singleton, stepCoord_one_eq_stepSq1]
          cases h1 : stepSq1 q d with
          | none => rfl
          | some q₁ =>
            simp only [Option.map_some, List.length_take, Nat.min_eq_left hge,
              canDropOnto_of_capstoneFree (hcf_take _), Board3.toBoard_toCoord,
              Board3.isStackable_def]
            cases b.get q₁ with
            | nil => simp
            | cons pc _ => rcases pc with ⟨_, k⟩; cases k <;> simp
        | d11 | d21 | d12 =>
          simp only [DropPattern3.toList_d11, DropPattern3.toList_d21, DropPattern3.toList_d12]
          rw [canSlideSteps_cons_cons, stepCoord_one_eq_stepSq1]
          cases h1 : stepSq1 q d with
          | none => rfl
          | some q₁ =>
            simp only [Option.map_some, List.length_take, Nat.min_eq_left hge,
              canDropOnto_of_capstoneFree (hcf_take _), Board3.toBoard_toCoord,
              Board3.isStackable_def]
            rw [canSlideSteps_singleton, stepCoord_two_eq_stepSq1, h1]
            simp only [Option.bind_some]
            cases h2 : stepSq1 q₁ d with
            | none => simp
            | some q₂ =>
              have hcf2 : ∀ k₁ k₂, ∀ pc ∈ ((b.get q).take k₁).take k₂, pc.kind ≠ .capstone :=
                fun k₁ k₂ pc hpc => hcf_take k₁ pc (List.mem_of_mem_take hpc)
              simp only [Option.map_some, List.length_take, Nat.min_eq_left hge,
                canDropOnto_of_capstoneFree (hcf2 _ _), Board3.toBoard_toCoord]
              cases b.get q₁ with
              | nil =>
                cases b.get q₂ with
                | nil => simp
                | cons pc₂ _ => rcases pc₂ with ⟨_, k₂⟩; cases k₂ <;> simp
              | cons pc₁ _ =>
                rcases pc₁ with ⟨_, k₁⟩
                cases b.get q₂ with
                | nil => cases k₁ <;> simp
                | cons pc₂ _ => rcases pc₂ with ⟨_, k₂⟩; cases k₁ <;> cases k₂ <;> simp
        | d111 =>
          dsimp only
          have htot3 : DropPattern3.d111.total = 3 := rfl
          have hlist3 : DropPattern3.d111.toList = [1, 1, 1] := rfl
          rw [htot3, hlist3]
          symm
          have h := isLegalMove_slide_length_lt (b := b.toBoard) (p := p) (q := q.toCoord)
            (d := d) (drops := [1, 1, 1])
          cases hres : canSlideSteps b.toBoard q.toCoord d ((b.get q).take 3) [1, 1, 1] 1 with
          | false => rfl
          | true =>
            exfalso
            have hge3 : 3 ≤ (b.get q).length := by rwa [htot3] at hge
            have hleg : isLegalMove b.toBoard p (.slide q.toCoord d [1, 1, 1]) = true := by
              rw [isLegalMove_slide, ← board3_controls_eq, hctrl, Board3.toBoard_toCoord]
              have hsum : ([1, 1, 1] : List ℕ).sum = 3 := rfl
              simp [hsum, hge3, hres]
            have hlt := h hleg
            simp at hlt

/-- Completeness of `Move3` relative to general `Move 3`: every legal move `M : Move 3` on a
capstone-free $3 \times 3$ board `b.toBoard` is `m.toMove` for some legal `m : Move3`. -/
theorem Board3.exists_move3_of_isLegalMove (b : Board3) (hcf : b.CapstoneFree)
    (p : Player) (M : Move 3) (hM : isLegalMove b.toBoard p M = true) :
    ∃ m : Move3, m.toMove = M ∧ isLegalMove3 b p m = true := by
  cases M with
  | place q k =>
    rw [isLegalMove_place] at hM
    cases k with
    | flat =>
      refine ⟨.place (Sq3.ofCoord q) false, by simp, ?_⟩
      rw [b.isLegalMove3_eq_isLegalMove hcf, Move3.toMove_place_false, Sq3.toCoord_ofCoord,
        isLegalMove_place]
      exact hM
    | standing =>
      refine ⟨.place (Sq3.ofCoord q) true, by simp, ?_⟩
      rw [b.isLegalMove3_eq_isLegalMove hcf, Move3.toMove_place_true, Sq3.toCoord_ofCoord,
        isLegalMove_place]
      exact hM
    | capstone =>
      simp at hM
  | slide q d drops =>
    have hlt := isLegalMove_slide_length_lt hM
    have hM_orig := hM
    rw [isLegalMove_slide] at hM
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq] at hM
    obtain ⟨⟨⟨_, hne⟩, hsum_lo, hsum_hi⟩, hsteps⟩ := hM
    have hsum_le3 : drops.sum ≤ 3 := le_trans hsum_hi (Nat.min_le_left _ _)
    have hex_dp : ∃ dp : DropPattern3, dp.toList = drops := by
      cases drops with
      | nil => exact absurd rfl hne
      | cons c₁ cs =>
        cases cs with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_lo hsum_le3
          have : c₁ = 1 ∨ c₁ = 2 ∨ c₁ = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact ⟨.d1, rfl⟩
          · exact ⟨.d2, rfl⟩
          · exact ⟨.d3, rfl⟩
        | cons c₂ cs' =>
          cases cs' with
          | cons _ _ =>
            simp only [List.length_cons] at hlt
            omega
          | nil =>
            rw [canSlideSteps_cons_cons] at hsteps
            cases hst1 : stepCoord q d 1 with
            | none => rw [hst1] at hsteps; contradiction
            | some _ =>
              rw [hst1] at hsteps
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsteps
              have hc1 : 0 < c₁ := hsteps.1.1.1
              have hsteps2 := hsteps.2
              rw [canSlideSteps_singleton] at hsteps2
              cases hst2 : stepCoord q d 2 with
              | none => rw [hst2] at hsteps2; contradiction
              | some _ =>
                rw [hst2] at hsteps2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsteps2
                have hc2 : 0 < c₂ := hsteps2.1.1
                simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_le3
                have : (c₁ = 1 ∧ c₂ = 1) ∨ (c₁ = 2 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₂ = 2) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨.d11, rfl⟩
                · exact ⟨.d21, rfl⟩
                · exact ⟨.d12, rfl⟩
    rcases hex_dp with ⟨dp, hdp⟩
    refine ⟨.slide (Sq3.ofCoord q) d dp, by simp [hdp], ?_⟩
    rw [b.isLegalMove3_eq_isLegalMove hcf, Move3.toMove_slide, Sq3.toCoord_ofCoord, hdp]
    exact hM_orig

private theorem board3_set_get_eq_update (b : Board3) (q : Sq3) (s : Stack) (x : Sq3) :
    (b.set q s).get x = Function.update b.toBoard q.toCoord s x.toCoord := by
  rw [← Board3.toBoard_toCoord, board3_set_toBoard]

/-- Exact commutation of `applyMove3` and general `applyMove` via `Board3.toBoard` on any
capstone-free $3 \times 3$ board for any legal move `m : Move3`. -/
theorem Board3.toBoard_applyMove3 (b : Board3) (hcf : b.CapstoneFree) (p : Player) (m : Move3)
    (hleg : isLegalMove3 b p m = true) :
    (applyMove3 b p m).toBoard = applyMove b.toBoard p m.toMove := by
  cases m with
  | place q st =>
    cases st
    · rw [applyMove3_place_false, Move3.toMove_place_false, applyMove_place, board3_set_toBoard]
    · rw [applyMove3_place_true, Move3.toMove_place_true, applyMove_place, board3_set_toBoard]
  | slide q d dp =>
    rw [isLegalMove3_slide] at hleg
    cases hctrl : b.controls p q with
    | false => rw [hctrl] at hleg; simp at hleg
    | true =>
      rw [hctrl] at hleg
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleg
      cases hblt : Nat.blt (b.get q).length dp.total with
      | true => rw [hblt] at hleg; simp at hleg
      | false =>
        rw [hblt] at hleg
        simp only [Bool.false_eq_true, ↓reduceIte] at hleg
        have hge : dp.total ≤ (b.get q).length := by
          have hne := Bool.eq_false_iff.mp hblt
          by_contra hlt; exact hne (Nat.blt_eq.mpr (by omega))
        have hcf_take : ∀ k, ∀ pc ∈ (b.get q).take k, pc.kind ≠ .capstone :=
          fun k pc hpc => hcf q pc (List.mem_of_mem_take hpc)
        rw [applyMove3_slide, Move3.toMove_slide, applyMove_slide, Board3.toBoard_toCoord,
          DropPattern3.sum_toList]
        cases dp with
        | d1 | d2 | d3 =>
          dsimp only at hleg ⊢
          cases h1 : stepSq1 q d with
          | none => simp [h1] at hleg
          | some q₁ =>
            dsimp only
            simp only [DropPattern3.toList_d1, DropPattern3.toList_d2, DropPattern3.toList_d3]
            rw [applySlideSteps_cons, stepCoord_one_eq_stepSq1, h1]
            simp only [Option.map_some, applySlideSteps_nil,
              dropOntoStack_of_capstoneFree (hcf_take _), List.length_take,
              Nat.min_eq_left hge, board3_set_toBoard, board3_set_get_eq_update]
            simp
        | d11 | d21 =>
          dsimp only at hleg ⊢
          cases h1 : stepSq1 q d with
          | none => simp [h1] at hleg
          | some q₁ =>
            rw [h1] at hleg; dsimp only at hleg ⊢
            cases h2 : stepSq1 q₁ d with
            | none => simp [h2] at hleg
            | some q₂ =>
              dsimp only
              have hcf2 : ∀ k₁ k₂, ∀ pc ∈ ((b.get q).take k₁).take k₂, pc.kind ≠ .capstone :=
                fun k₁ k₂ pc hpc => hcf_take k₁ pc (List.mem_of_mem_take hpc)
              simp only [DropPattern3.toList_d11, DropPattern3.toList_d21]
              rw [applySlideSteps_cons, stepCoord_one_eq_stepSq1, h1]
              simp only [Option.map_some, applySlideSteps_cons, applySlideSteps_nil,
                dropOntoStack_of_capstoneFree (hcf_take _),
                dropOntoStack_of_capstoneFree (hcf2 _ _), List.length_take, Nat.min_eq_left hge,
                board3_set_toBoard, board3_set_get_eq_update]
              simp only [Nat.reduceAdd, stepCoord_two_eq_stepSq1, h1, Option.bind_some, h2,
                Option.map_some]
              simp
        | d12 =>
          dsimp only at hleg ⊢
          cases h1 : stepSq1 q d with
          | none => simp [h1] at hleg
          | some q₁ =>
            rw [h1] at hleg; dsimp only at hleg ⊢
            cases h2 : stepSq1 q₁ d with
            | none => simp [h2] at hleg
            | some q₂ =>
              dsimp only
              have hcf2 : ∀ k₁ k₂, ∀ pc ∈ ((b.get q).take k₁).take k₂, pc.kind ≠ .capstone :=
                fun k₁ k₂ pc hpc => hcf_take k₁ pc (List.mem_of_mem_take hpc)
              simp only [DropPattern3.toList_d12]
              rw [applySlideSteps_cons, stepCoord_one_eq_stepSq1, h1]
              simp only [Option.map_some, applySlideSteps_cons, applySlideSteps_nil,
                dropOntoStack_of_capstoneFree (hcf_take _),
                dropOntoStack_of_capstoneFree (hcf2 _ _), List.length_take, Nat.min_eq_left hge,
                board3_set_toBoard, board3_set_get_eq_update]
              simp only [Nat.reduceAdd, stepCoord_two_eq_stepSq1, h1, Option.bind_some, h2,
                Option.map_some]
              simp
        | d111 => simp at hleg

/-- Any `applyMove3` preserves `Board3.CapstoneFree`. -/
theorem Board3.capstoneFree_applyMove3 (b : Board3) (hcf : b.CapstoneFree) (p : Player)
    (m : Move3) : (applyMove3 b p m).CapstoneFree := by
  have hset : ∀ (b' : Board3) (q : Sq3) (s : Stack),
      b'.CapstoneFree → (∀ pc ∈ s, pc.kind ≠ .capstone) → (b'.set q s).CapstoneFree := by
    intro b' q s hb hs x pc hpc
    by_cases hxq : x = q
    · subst hxq; rw [Board3.get_set_self] at hpc; exact hs pc hpc
    · rw [Board3.get_set_ne _ (Ne.symm hxq)] at hpc; exact hb x pc hpc
  cases m with
  | place q st =>
    cases st
    · rw [applyMove3_place_false]
      exact hset b q _ hcf (fun pc hpc => by rw [List.mem_singleton] at hpc; subst hpc; simp)
    · rw [applyMove3_place_true]
      exact hset b q _ hcf (fun pc hpc => by rw [List.mem_singleton] at hpc; subst hpc; simp)
  | slide q d dp =>
    rw [applyMove3_slide]
    have hb0 : (b.set q ((b.get q).drop dp.total)).CapstoneFree :=
      hset b q _ hcf (fun pc hpc => hcf q pc (List.mem_of_mem_drop hpc))
    have hcar : ∀ pc ∈ (b.get q).take dp.total, pc.kind ≠ .capstone :=
      fun pc hpc => hcf q pc (List.mem_of_mem_take hpc)
    cases dp with
    | d1 | d2 | d3 =>
      dsimp only
      cases stepSq1 q d with
      | none => exact hcf
      | some q₁ =>
        dsimp only
        exact hset _ q₁ _ hb0 (fun pc hpc => by
          rcases List.mem_append.mp hpc with h | h
          · exact hcar pc h
          · exact hb0 q₁ pc h)
    | d11 | d21 =>
      dsimp only
      cases stepSq1 q d with
      | none => exact hcf
      | some q₁ =>
        dsimp only
        cases stepSq1 q₁ d with
        | none => exact hcf
        | some q₂ =>
          dsimp only
          have hb1 : ((b.set q ((b.get q).drop _)).set q₁
              (((b.get q).take _).drop 1 ++ (b.set q ((b.get q).drop _)).get q₁)).CapstoneFree :=
            hset _ q₁ _ hb0 (fun pc hpc => by
              rcases List.mem_append.mp hpc with h | h
              · exact hcar pc (List.mem_of_mem_drop h)
              · exact hb0 q₁ pc h)
          exact hset _ q₂ _ hb1 (fun pc hpc => by
            rcases List.mem_append.mp hpc with h | h
            · exact hcar pc (List.mem_of_mem_take h)
            · exact hb1 q₂ pc h)
    | d12 =>
      dsimp only
      cases stepSq1 q d with
      | none => exact hcf
      | some q₁ =>
        dsimp only
        cases stepSq1 q₁ d with
        | none => exact hcf
        | some q₂ =>
          dsimp only
          have hb1 : ((b.set q ((b.get q).drop _)).set q₁
              (((b.get q).take _).drop 2 ++ (b.set q ((b.get q).drop _)).get q₁)).CapstoneFree :=
            hset _ q₁ _ hb0 (fun pc hpc => by
              rcases List.mem_append.mp hpc with h | h
              · exact hcar pc (List.mem_of_mem_drop h)
              · exact hb0 q₁ pc h)
          exact hset _ q₂ _ hb1 (fun pc hpc => by
            rcases List.mem_append.mp hpc with h | h
            · exact hcar pc (List.mem_of_mem_take h)
            · exact hb1 q₂ pc h)
    | d111 => exact hcf

/-! ## Stone-Supply Non-Exhaustion on $3 \times 3$ Within 6 Rounds -/

/-- Total number of stones owned by player `p` on board `b : Board3` (across all 9 stacks). -/
def Board3.stoneCount (b : Board3) (p : Player) : ℕ :=
  (allSq3.map (fun q => ((b.get q).filter (fun pc => pc.owner == p)).length)).sum

private theorem stoneCount_set_eq (b : Board3) (q : Sq3) (s : Stack) (p : Player) :
    (b.set q s).stoneCount p + ((b.get q).filter (fun pc => pc.owner == p)).length =
    b.stoneCount p + (s.filter (fun pc => pc.owner == p)).length := by
  simp only [Board3.stoneCount, allSq3_def, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  cases q <;>
    simp only [Board3.get_set_self, Board3.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true] <;>
    omega

/-- Applying any legal $3 \times 3$ move `m` by player `mover` adds at most $1$ stone of `mover`
and $0$ stones of `mover.opponent` to the board (slides conserve total stone counts). -/
theorem Board3.stoneCount_applyMove3_le (b : Board3) (mover p : Player) (m : Move3)
    (hleg : isLegalMove3 b mover m = true) :
    (applyMove3 b mover m).stoneCount p ≤ b.stoneCount p + (if mover = p then 1 else 0) := by
  cases m with
  | place q st =>
    rw [isLegalMove3_place, List.isEmpty_iff] at hleg
    have hset : (b.set q [⟨mover, if st then .standing else .flat⟩]).stoneCount p =
        b.stoneCount p + (if mover = p then 1 else 0) := by
      have h := stoneCount_set_eq b q [⟨mover, if st then .standing else .flat⟩] p
      rw [hleg] at h
      cases mover <;> cases p <;> simp at h ⊢ <;> omega
    cases st
    · rw [applyMove3_place_false]; simpa using Nat.le_of_eq hset
    · rw [applyMove3_place_true]; simpa using Nat.le_of_eq hset
  | slide q d dp =>
    have hconserve : (applyMove3 b mover (.slide q d dp)).stoneCount p = b.stoneCount p := by
      rw [isLegalMove3_slide] at hleg
      cases hc : b.controls mover q with
      | false => rw [hc] at hleg; simp at hleg
      | true =>
        rw [hc] at hleg
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleg
        cases hblt : Nat.blt (b.get q).length dp.total with
        | true => rw [hblt] at hleg; simp at hleg
        | false =>
          rw [hblt] at hleg
          simp only [Bool.false_eq_true, ↓reduceIte] at hleg
          rw [applyMove3_slide]
          let st := b.get q
          let k := dp.total
          let b₀ := b.set q (st.drop k)
          have hsplit : ((st.take k).filter (fun pc => pc.owner == p)).length +
              ((st.drop k).filter (fun pc => pc.owner == p)).length =
              (st.filter (fun pc => pc.owner == p)).length := by
            have h := congrArg (fun L => (L.filter (fun pc => pc.owner == p)).length)
              (List.take_append_drop k st)
            rw [List.filter_append, List.length_append] at h
            exact h
          have hb0 : b₀.stoneCount p + (st.filter (fun pc => pc.owner == p)).length =
              b.stoneCount p + ((st.drop k).filter (fun pc => pc.owner == p)).length :=
            stoneCount_set_eq b q (st.drop k) p
          cases dp with
          | d1 | d2 | d3 =>
            dsimp only at hleg ⊢
            cases h1 : stepSq1 q d with
            | none => simp [h1] at hleg
            | some q₁ =>
              dsimp only
              have hq1 := stoneCount_set_eq b₀ q₁ (st.take k ++ b₀.get q₁) p
              rw [List.filter_append, List.length_append] at hq1
              dsimp only [b₀, st, k] at hsplit hb0 hq1
              omega
          | d11 | d21 =>
            dsimp only at hleg ⊢
            cases h1 : stepSq1 q d with
            | none => simp [h1] at hleg
            | some q₁ =>
              rw [h1] at hleg
              dsimp only at hleg ⊢
              cases h2 : stepSq1 q₁ d with
              | none => simp [h2] at hleg
              | some q₂ =>
                dsimp only
                let b₁ := b₀.set q₁ ((st.take k).drop 1 ++ b₀.get q₁)
                have hq1 := stoneCount_set_eq b₀ q₁ ((st.take k).drop 1 ++ b₀.get q₁) p
                have hq2 := stoneCount_set_eq b₁ q₂ ((st.take k).take 1 ++ b₁.get q₂) p
                have hsp2 : (((st.take k).take 1).filter (fun pc => pc.owner == p)).length +
                    (((st.take k).drop 1).filter (fun pc => pc.owner == p)).length =
                    ((st.take k).filter (fun pc => pc.owner == p)).length := by
                  have h := congrArg (fun L => (L.filter (fun pc => pc.owner == p)).length)
                    (List.take_append_drop 1 (st.take k))
                  rw [List.filter_append, List.length_append] at h
                  exact h
                rw [List.filter_append, List.length_append] at hq1 hq2
                dsimp only [b₁, b₀, st, k] at hsplit hb0 hq1 hq2 hsp2
                omega
          | d12 =>
            dsimp only at hleg ⊢
            cases h1 : stepSq1 q d with
            | none => simp [h1] at hleg
            | some q₁ =>
              rw [h1] at hleg
              dsimp only at hleg ⊢
              cases h2 : stepSq1 q₁ d with
              | none => simp [h2] at hleg
              | some q₂ =>
                dsimp only
                let b₁ := b₀.set q₁ ((st.take k).drop 2 ++ b₀.get q₁)
                have hq1 := stoneCount_set_eq b₀ q₁ ((st.take k).drop 2 ++ b₀.get q₁) p
                have hq2 := stoneCount_set_eq b₁ q₂ ((st.take k).take 2 ++ b₁.get q₂) p
                have hsp2 : (((st.take k).take 2).filter (fun pc => pc.owner == p)).length +
                    (((st.take k).drop 2).filter (fun pc => pc.owner == p)).length =
                    ((st.take k).filter (fun pc => pc.owner == p)).length := by
                  have h := congrArg (fun L => (L.filter (fun pc => pc.owner == p)).length)
                    (List.take_append_drop 2 (st.take k))
                  rw [List.filter_append, List.length_append] at h
                  exact h
                rw [List.filter_append, List.length_append] at hq1 hq2
                dsimp only [b₁, b₀, st, k] at hsplit hb0 hq1 hq2 hsp2
                omega
          | d111 => simp at hleg
    omega

/-- From any valid Turn-2 board (1 Black flat stone and 2 White flat stones), White has $2$ stones
and Black has $1$ stone on the board, so within $6$ Black–White rounds neither player can ever
reach the $10$-stone supply limit (`availStones 3 = 10`: $2 + 6 = 8 < 10$ and $1 + 6 = 7 < 10$). -/
theorem turn2_stoneCount_within_supply (qB qW qW2 : Sq3)
    (h1 : qB ≠ qW) (h2 : qB ≠ qW2) (h3 : qW ≠ qW2) :
    let b := applyMove3 (mkInitialBoard3 qB [qW]) .white (.place qW2 false)
    b.stoneCount .white + 6 < availStones 3 ∧
    b.stoneCount .black + 6 < availStones 3 := by
  revert qB qW qW2 h1 h2 h3
  decide

/-! ## General `Board 3` Forced-Win Theorem (Theorem 3 on `Defs.lean` Rules) -/

/-- Recursive forced-win predicate for White within `k` Black–White rounds stated directly on the
general $n \times n$ Tak rules (`Board 3`, `Move 3`, `isLegalMove`, `applyMove`, `IsWin`,
`IsBoardFull`) of `Defs.lean`. Every continuation node requires that the board is neither a Black
win nor full (`¬ IsBoardFull`, ruling out both play past a full-board draw and vacuous
quantification over Black moves). -/
def ForcesWhiteWinGeneral : ℕ → Board 3 → Prop
  | 0, b => IsWin b .white
  | k + 1, b =>
    IsWin b .white ∨
    (¬ IsWin b .black ∧ ¬ IsBoardFull b ∧
      ∀ mb : Move 3, isLegalMove b .black mb = true →
        let b₁ := applyMove b .black mb
        ¬ IsWin b₁ .black ∧
        (IsWin b₁ .white ∨
          (¬ IsBoardFull b₁ ∧
            ∃ mw : Move 3,
              isLegalMove b₁ .white mw = true ∧
              ForcesWhiteWinGeneral k (applyMove b₁ .white mw))))

/-- Soundness bridge from `ForcesWhiteWin3` (fast `Board3` carrier) to `ForcesWhiteWinGeneral`
(general `Board 3` / `Move 3` rules from `Defs.lean`) on any capstone-free $3 \times 3$ board. -/
theorem ForcesWhiteWin3.toGeneral :
    ∀ {k : ℕ} {b : Board3},
      b.CapstoneFree → ForcesWhiteWin3 k b → ForcesWhiteWinGeneral k b.toBoard
  | 0, b, _, h => (Board3.isWin_iff_isWin b .white).mp h
  | k + 1, b, hcf, h => by
    rcases h with hw | ⟨hnb, hnf, hall⟩
    · exact Or.inl ((Board3.isWin_iff_isWin b .white).mp hw)
    · refine Or.inr ⟨?_, ?_, fun mb hmb => ?_⟩
      · intro hbw
        have := (Board3.isWin_iff_isWin b .black).mpr hbw
        rw [hnb] at this; contradiction
      · intro hbf
        have := (Board3.isFull_iff_isBoardFull b).mpr hbf
        rw [hnf] at this; contradiction
      · rcases b.exists_move3_of_isLegalMove hcf .black mb hmb with ⟨mb3, rfl, hleg_b⟩
        have hmem_b : mb3 ∈ legalMoves3 b .black := (mem_legalMoves3_iff b .black mb3).mpr hleg_b
        have hbe : (applyMove3 b .black mb3).toBoard = applyMove b.toBoard .black mb3.toMove :=
          b.toBoard_applyMove3 hcf .black mb3 hleg_b
        have hcf₁ : (applyMove3 b .black mb3).CapstoneFree :=
          b.capstoneFree_applyMove3 hcf .black mb3
        rcases hall mb3 hmem_b with ⟨hnb₁, hw₁ | ⟨hnf₁, mw3, hmw3, hwin⟩⟩
        · refine ⟨?_, Or.inl ?_⟩
          · rw [← hbe]; intro hbw
            have := (Board3.isWin_iff_isWin _ .black).mpr hbw
            rw [hnb₁] at this; contradiction
          · rw [← hbe]; exact (Board3.isWin_iff_isWin _ .white).mp hw₁
        · refine ⟨?_, Or.inr ⟨?_, mw3.toMove, ?_, ?_⟩⟩
          · rw [← hbe]; intro hbw
            have := (Board3.isWin_iff_isWin _ .black).mpr hbw
            rw [hnb₁] at this; contradiction
          · rw [← hbe]; intro hbf₁
            have := (Board3.isFull_iff_isBoardFull _).mpr hbf₁
            rw [hnf₁] at this; contradiction
          · rw [← hbe, ← (applyMove3 b .black mb3).isLegalMove3_eq_isLegalMove hcf₁]; exact hmw3
          · rw [← hbe, ← (applyMove3 b .black mb3).toBoard_applyMove3 hcf₁ .white mw3 hmw3]
            exact hwin.toGeneral ((applyMove3 b .black mb3).capstoneFree_applyMove3 hcf₁ .white mw3)

/-- **Theorem 3 (General `Board 3` Rules)** (Marrow `arXiv:2509.05844v1`, Section 4, p. 3,
lines 261–263):
For every pair of distinct starting squares `(qB, qW)` on the $3 \times 3$ board (`Coord 3`),
starting from the initial two-stone board `b₀ : Board 3` with Black's flat stone at `qB` and White's
flat stone at `qW`, White has a legal Turn-2 flat-stone placement `qW2 : Coord 3` after which White
forces a win within $6$ Black–White rounds under the general `Defs.lean` Tak rules
(`isLegalMove`, `applyMove`, `IsWin`), without ever approaching the $10$-stone supply limit. -/
theorem white_forced_win_general (qB qW : Coord 3) (hne : qB ≠ qW) :
    let b₀ : Board 3 :=
      Function.update (Function.update (emptyBoard 3) qB [bfPiece]) qW [wfPiece]
    ∃ qW2 : Coord 3,
      isLegalMove b₀ .white (.place qW2 .flat) = true ∧
      ForcesWhiteWinGeneral 6 (applyMove b₀ .white (.place qW2 .flat)) := by
  intro b₀
  have hne3 : Sq3.ofCoord qB ≠ Sq3.ofCoord qW := fun h => by
    apply hne
    have := congrArg Sq3.toCoord h
    simpa [Sq3.toCoord_ofCoord] using this
  have hb0_eq : (mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW]).toBoard = b₀ := by
    have hfold : mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW] =
        (({} : Board3).set (Sq3.ofCoord qB) [bfPiece]).set (Sq3.ofCoord qW) [wfPiece] := rfl
    rw [hfold, board3_set_toBoard, board3_set_toBoard, Sq3.toCoord_ofCoord, Sq3.toCoord_ofCoord]
    have hempty : ({} : Board3).toBoard = emptyBoard 3 := by
      funext x; rw [Board3.toBoard_apply, emptyBoard_apply]; cases Sq3.ofCoord x <;> rfl
    rw [hempty]
  have hcf0 : (mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW]).CapstoneFree := by
    intro q pc hpc
    have hset : mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW] =
        (({} : Board3).set (Sq3.ofCoord qB) [bfPiece]).set (Sq3.ofCoord qW) [wfPiece] := rfl
    rw [hset] at hpc
    by_cases h1 : q = Sq3.ofCoord qW
    · subst h1; rw [Board3.get_set_self, List.mem_singleton] at hpc; subst hpc; decide
    · rw [Board3.get_set_ne _ (Ne.symm h1)] at hpc
      by_cases h2 : q = Sq3.ofCoord qB
      · subst h2; rw [Board3.get_set_self, List.mem_singleton] at hpc; subst hpc; decide
      · rw [Board3.get_set_ne _ (Ne.symm h2), Board3.get_empty] at hpc
        simp at hpc
  rcases white_forced_win_direct (Sq3.ofCoord qB) (Sq3.ofCoord qW) hne3 with ⟨qW2, hleg3, hwin3⟩
  refine ⟨qW2.toCoord, ?_, ?_⟩
  · rw [← hb0_eq]
    have h := (mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW]).isLegalMove3_eq_isLegalMove
      hcf0 .white (.place qW2 false)
    rw [Move3.toMove_place_false] at h
    rw [← h]; exact hleg3
  · rw [← hb0_eq]
    have hcf1 := (mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW]).capstoneFree_applyMove3
      hcf0 .white (.place qW2 false)
    have heq1 := (mkInitialBoard3 (Sq3.ofCoord qB) [Sq3.ofCoord qW]).toBoard_applyMove3
      hcf0 .white (.place qW2 false) hleg3
    rw [Move3.toMove_place_false] at heq1
    rw [← heq1]
    exact hwin3.toGeneral hcf1

end Papers.arxiv_2509_05844
