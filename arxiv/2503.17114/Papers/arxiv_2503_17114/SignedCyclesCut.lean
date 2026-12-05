module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2503_17114.SignedCycles3Conn
public import Papers.arxiv_2503_17114.SignedCyclesLift
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Cut Decomposition and Virtual-Edge Reduction Helpers for `findZeroMod4Cycle`

This module defines `ReduceState`, `orderedPairs`, and `handleDeg2Cut`, and proves the counting,
connectivity, degree-2 cut (`handleDeg2Cut_spec`), 2-cut side-path (`exists_side_path_of_2cut`),
and virtual-edge / subdivision step invariants (`reduceStep_case4a_step`,
`reduceStep_case4b_step`) used by `SignedCyclesReduce.lean`.
-/

public section

namespace Papers.arxiv_2503_17114

/-! ### 1. Reduction State and Cut Helpers -/

/-- State `(curG, liftStack, found)` of the forward reduction loop. -/
abbrev ReduceState := WGraph × List LiftEntry × Option (List ℕ)

/-- Unordered distinct vertex pairs `(x, y)` with `x < y` from `vs`. -/
@[expose]
def orderedPairs (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.flatMap fun x => (vs.filter fun y => x < y).map (x, ·)

/-- Membership characterization for `orderedPairs`. -/
theorem mem_orderedPairs_iff {vs : List ℕ} {x y : ℕ} :
    (x, y) ∈ orderedPairs vs ↔ x ∈ vs ∧ y ∈ vs ∧ x < y := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlt⟩, rfl, rfl⟩; exact ⟨ha, hb, hlt⟩
  · rintro ⟨hx, hy, hlt⟩; exact ⟨x, hx, y, ⟨hy, hlt⟩, rfl, rfl⟩

/-- Subcase 4b helper when one side of a same-color 2-cut `{x, y}` has a single vertex `a`. -/
@[expose]
def handleDeg2Cut (color : List Bool) (x y : ℕ) (Vbig : List ℕ) (Ebig : List WEdge)
    (pSmall pBig : List ℕ) (Efull : List WEdge) :
    WGraph × Option LiftEntry × Option (List ℕ) :=
  if 3 * Vbig.length < 2 * Ebig.length + 4 then
    ((Vbig, color, Ebig), none, none)
  else
    let inner := Vbig.filter fun v => v != x && v != y
    match inner.find? fun z =>
        !(bfsReachable (Vbig.filter fun v => v != z) Ebig [x]).contains y with
    | some z =>
      let Vz := Vbig.filter fun v => v != z
      let R := bfsReachable Vz Ebig [x]
      let Q := Vz.filter fun v => !R.contains v
      let Hx := z :: R
      let Hy := z :: Q
      let Ex := inducedEdges Ebig Hx
      let Ey := inducedEdges Ebig Hy
      if 3 * Hx.length < 2 * Ex.length + 4 then
        ((Hx, color, Ex), none, none)
      else
        ((Hy, color, Ey), none, none)
    | none =>
      let qs := mengerTwoPaths Vbig Ebig pBig
      let found := pickZeroMod4 Efull
        [cycleOfPaths pSmall qs.1, cycleOfPaths pSmall qs.2, cycleOfPaths qs.1 qs.2]
      ((Vbig, color, Ebig), none, found)

/-- Dense branch of `handleDeg2Cut`. -/
theorem handleDeg2Cut_of_dense {color : List Bool} {x y : ℕ} {Vbig : List ℕ} {Ebig : List WEdge}
    {pSmall pBig : List ℕ} {Efull : List WEdge}
    (h : 3 * Vbig.length < 2 * Ebig.length + 4) :
    handleDeg2Cut color x y Vbig Ebig pSmall pBig Efull = ((Vbig, color, Ebig), none, none) := by
  simp [handleDeg2Cut, h]

/-- Non-dense branch of `handleDeg2Cut` with an internal cut vertex `z`. -/
theorem handleDeg2Cut_of_cut {color : List Bool} {x y z : ℕ} {Vbig : List ℕ} {Ebig : List WEdge}
    {pSmall pBig : List ℕ} {Efull : List WEdge}
    (hd : ¬ 3 * Vbig.length < 2 * Ebig.length + 4)
    (hz : (Vbig.filter fun v => v != x && v != y).find? (fun w =>
      !(bfsReachable (Vbig.filter fun v => v != w) Ebig [x]).contains y) = some z) :
    handleDeg2Cut color x y Vbig Ebig pSmall pBig Efull =
      let Vz := Vbig.filter fun v => v != z
      let R := bfsReachable Vz Ebig [x]
      let Q := Vz.filter fun v => !R.contains v
      let Hx := z :: R
      let Hy := z :: Q
      let Ex := inducedEdges Ebig Hx
      let Ey := inducedEdges Ebig Hy
      if 3 * Hx.length < 2 * Ex.length + 4 then ((Hx, color, Ex), none, none)
      else ((Hy, color, Ey), none, none) := by
  unfold handleDeg2Cut
  simp only [hd, ↓reduceIte, hz]

/-- Non-dense branch of `handleDeg2Cut` with no internal cut vertex (invokes Menger's theorem). -/
theorem handleDeg2Cut_of_no_cut {color : List Bool} {x y : ℕ} {Vbig : List ℕ} {Ebig : List WEdge}
    {pSmall pBig : List ℕ} {Efull : List WEdge}
    (hd : ¬ 3 * Vbig.length < 2 * Ebig.length + 4)
    (hz : (Vbig.filter fun v => v != x && v != y).find? (fun w =>
      !(bfsReachable (Vbig.filter fun v => v != w) Ebig [x]).contains y) = none) :
    handleDeg2Cut color x y Vbig Ebig pSmall pBig Efull =
      let qs := mengerTwoPaths Vbig Ebig pBig
      let found := pickZeroMod4 Efull
        [cycleOfPaths pSmall qs.1, cycleOfPaths pSmall qs.2, cycleOfPaths qs.1 qs.2]
      ((Vbig, color, Ebig), none, found) := by
  unfold handleDeg2Cut
  simp only [hd, ↓reduceIte, hz]

/-! ### 2. Counting, Partition, and Path Helpers -/

theorem pathAdjPairs_getElem_mem (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length) :
    (l[i], l[i + 1]) ∈ pathAdjPairs l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a r ihr =>
    cases r with
    | nil => simp at hi
    | cons b s =>
      cases i with
      | zero => simp
      | succ i => exact List.mem_cons_of_mem _ (ihr i (by simpa using hi))

theorem mem_of_mem_pathAdjPairs (l : List ℕ) (ab : ℕ × ℕ) (h : ab ∈ pathAdjPairs l) :
    ab.1 ∈ l ∧ ab.2 ∈ l := by
  induction l with
  | nil => simp at h
  | cons a r ih =>
    cases r with
    | nil => simp at h
    | cons b s =>
      simp only [pathAdjPairs_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem length_filter_compl {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem length_filter_mem_eq {α : Type*} [DecidableEq α] {l sub : List α}
    (hl : l.Nodup) (hsub_nd : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ l) :
    (l.filter fun x => sub.contains x).length = sub.length := by
  have h1 : (l.filter fun x => sub.contains x).Nodup := hl.filter _
  have hle1 : (l.filter fun x => sub.contains x).length ≤ sub.length :=
    List.Nodup.length_le_of_subset h1 fun x hx =>
      List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have hle2 : sub.length ≤ (l.filter fun x => sub.contains x).length :=
    List.Nodup.length_le_of_subset hsub_nd fun x hx =>
      List.mem_filter.mpr ⟨hsub x hx, List.contains_iff_mem.mpr hx⟩
  omega

theorem length_compl_of_sub {l sub : List ℕ}
    (hl : l.Nodup) (hsub_nd : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ l) :
    sub.length + (l.filter fun x => !sub.contains x).length = l.length := by
  have h1 := length_filter_compl l (fun x => sub.contains x)
  have h2 := length_filter_mem_eq hl hsub_nd hsub
  omega

theorem inducedEdges_partition {E : List WEdge} {V1 V2 : List ℕ}
    (hcov : ∀ e ∈ E, (e.1 ∈ V1 ∧ e.2.1 ∈ V1) ∨ (e.1 ∈ V2 ∧ e.2.1 ∈ V2))
    (hdisj : ∀ e ∈ E, ¬((e.1 ∈ V1 ∧ e.2.1 ∈ V1) ∧ (e.1 ∈ V2 ∧ e.2.1 ∈ V2))) :
    (inducedEdges E V1).length + (inducedEdges E V2).length = E.length := by
  induction E with
  | nil => simp
  | cons e es ih =>
    have hc := hcov e List.mem_cons_self
    have hd := hdisj e List.mem_cons_self
    have hih := ih (fun e' he' => hcov e' (List.mem_cons_of_mem e he'))
      (fun e' he' => hdisj e' (List.mem_cons_of_mem e he'))
    simp only [inducedEdges_cons]
    by_cases h1 : e.1 ∈ V1 ∧ e.2.1 ∈ V1
    · have h2 : ¬(e.1 ∈ V2 ∧ e.2.1 ∈ V2) := fun h2 => hd ⟨h1, h2⟩
      have hb1 : (V1.contains e.1 && V1.contains e.2.1) = true := by simp [h1.1, h1.2]
      have hb2 : (V2.contains e.1 && V2.contains e.2.1) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h; exact h2 h
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have h2 : e.1 ∈ V2 ∧ e.2.1 ∈ V2 := hc.resolve_left h1
      have hb1 : (V1.contains e.1 && V1.contains e.2.1) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h; exact h1 h
      have hb2 : (V2.contains e.1 && V2.contains e.2.1) = true := by simp [h2.1, h2.2]
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

theorem isZeroMod4Cycle_of_sub {G G' : WGraph} {c : List ℕ}
    (hG : ValidWGraph G) (hG' : ValidWGraph G')
    (hV : ∀ v ∈ G'.1, v ∈ G.1) (hE : ∀ e ∈ G'.2.2, e ∈ G.2.2)
    (hc : IsZeroMod4Cycle G' c) : IsZeroMod4Cycle G c := by
  have hEdge : ∀ a b, hasEdge G'.2.2 a b = true →
      hasEdge G.2.2 a b = true ∧ edgeWeightOf G.2.2 a b = edgeWeightOf G'.2.2 a b := by
    intro a b hab
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hab
    have heG : e ∈ G.2.2 := hE e he
    refine ⟨hasEdge_iff.mpr ⟨e, heG, hm⟩, ?_⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [edgeWeightOf_of_mem hG heG, edgeWeightOf_of_mem hG' he]
    · rw [edgeWeightOf_comm G.2.2, edgeWeightOf_comm G'.2.2,
        edgeWeightOf_of_mem hG heG, edgeWeightOf_of_mem hG' he]
  refine ⟨⟨hc.1.1, hc.1.2.1, fun v hv => hV v (hc.1.2.2.1 v hv),
    fun uv huv => (hEdge uv.1 uv.2 (hc.1.2.2.2 uv huv)).1⟩, hc.2.1, ?_⟩
  rw [← hc.2.2]
  congr 1
  rw [cycleWeight_eq_foldl]
  have hf : ∀ l : List (ℕ × ℕ),
      (∀ uv ∈ l, edgeWeightOf G.2.2 uv.1 uv.2 = edgeWeightOf G'.2.2 uv.1 uv.2) →
      l.foldl (fun acc uv => acc + edgeWeightOf G.2.2 uv.1 uv.2) 0 =
        l.foldl (fun acc uv => acc + edgeWeightOf G'.2.2 uv.1 uv.2) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl a List.mem_cons_self,
        ih (fun uv huv => hl uv (List.mem_cons_of_mem a huv))]
  exact hf _ fun uv huv => (hEdge uv.1 uv.2 (hc.1.2.2.2 uv huv)).2

theorem reachable_no_cross_edge {V : List ℕ} (hnd : V.Nodup) {E : List WEdge}
    {src : List ℕ} {u v : ℕ}
    (hu : u ∈ bfsReachable V E src) (hv : v ∈ V) (hv_not : v ∉ bfsReachable V E src)
    (huv : hasEdge E u v = true) : False := by
  have hspec := bfsReachable_spec hnd E src
  obtain ⟨a, ha, p, hp⟩ := (hspec.2.2 u).mp hu
  have hv_not_p : v ∉ p := fun hvp => by
    obtain ⟨hp1, _, _⟩ := takeUpTo_spec hp hvp
    exact hv_not ((hspec.2.2 v).mpr ⟨a, ha, _, hp1⟩)
  have hstep : IsSimplePath V E [u, v] u v := by
    have hne : u ≠ v := fun h => hv_not (h ▸ hu)
    refine ⟨by simp [hne], rfl, rfl, fun w hw => ?_, fun ab hab => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hspec.2.1 _ hu
      · exact hv
    · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at hab
      subst hab; exact huv
  have hp' := hp.append hstep fun w hwp hw2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
    rcases hw2 with rfl | rfl
    · rfl
    · exact absurd hwp hv_not_p
  exact hv_not ((hspec.2.2 v).mpr ⟨a, ha, _, hp'⟩)

theorem isSimplePath_subset_edges {V1 V2 : List ℕ} {E1 E2 : List WEdge} {p : List ℕ}
    {a b : ℕ} (hp : IsSimplePath V1 E1 p a b) (hV : ∀ v ∈ V1, v ∈ V2)
    (hE : ∀ e ∈ E1, e ∈ E2) : IsSimplePath V2 E2 p a b :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => hV v (hp.2.2.2.1 v hv), fun uv huv => by
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp (hp.2.2.2.2 uv huv)
    exact hasEdge_iff.mpr ⟨e, hE e he, hm⟩⟩

private theorem reachable_of_two_paths {V : List ℕ} (hnd : V.Nodup) {E : List WEdge}
    {x s y : ℕ} {p1 p2 : List ℕ}
    (hp1 : IsSimplePath V E p1 s x) (hp2 : IsSimplePath V E p2 s y) :
    ∃ q, IsSimplePath V E q x y := by
  have hr_x := bfsReachable_spec hnd E [x]
  have hs_rx : s ∈ bfsReachable V E [x] :=
    (hr_x.2.2 _).mpr ⟨x, by simp, p1.reverse, hp1.reverse⟩
  have hp2_in : ∀ k (hk : k < p2.length), p2[k] ∈ bfsReachable V E [x] := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : p2[0] = s := by
        cases p2 with
        | nil => simp at hk
        | cons a r => have := hp2.2.1; simp at this; simpa using this
      rwa [h0]
    | succ k ih =>
      intro hk
      by_contra hnot
      have hadj : hasEdge E p2[k] p2[k + 1] = true :=
        hp2.2.2.2.2 _ (pathAdjPairs_getElem_mem p2 k hk)
      exact reachable_no_cross_edge hnd (ih (by omega))
        (hp2.2.2.2.1 _ (List.getElem_mem hk)) hnot hadj
  have hp2_ne : p2 ≠ [] := fun h => by have := hp2.2.1; simp [h] at this
  have hy_rx : y ∈ bfsReachable V E [x] := by
    have hl := hp2_in (p2.length - 1) (by have := List.length_pos_of_ne_nil hp2_ne; omega)
    have h1 := List.getLast?_eq_some_getLast hp2_ne
    rw [hp2.2.2.1, Option.some.injEq] at h1
    rw [← List.getLast_eq_getElem hp2_ne, ← h1] at hl
    exact hl
  obtain ⟨a, ha, q, hq⟩ := (hr_x.2.2 y).mp hy_rx
  simp only [List.mem_singleton] at ha; subst ha
  exact ⟨q, hq⟩

/-! ### 3. Connectivity and 2-Cut Lemmas -/

/-- Connectedness of `G - {u}` from the failure of Case 3 (no cut vertex). -/
theorem conn_of_no_cut {G : WGraph} (hG : ValidWGraph G)
    (hconn : ∀ v ∈ G.1, ∃ p, IsSimplePath G.1 G.2.2 p (G.1.headD 0) v)
    (hno_cut : ∀ x ∈ G.1,
      let Vx := G.1.filter fun w => w != x
      (bfsReachable Vx G.2.2 [Vx.headD 0]).length ≥ Vx.length)
    (u x y : ℕ) (hx : x ∈ G.1) (hy : y ∈ G.1) (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q x y := by
  by_cases hu : u ∈ G.1
  · set Vu := G.1.filter fun w => w != u
    have hVu_nd : Vu.Nodup := hG.1.filter _
    have hx_Vu : x ∈ Vu := List.mem_filter.mpr ⟨hx, by simp [hxu]⟩
    have hy_Vu : y ∈ Vu := List.mem_filter.mpr ⟨hy, by simp [hyu]⟩
    have hreach := bfsReachable_spec hVu_nd G.2.2 [Vu.headD 0]
    have hge : (bfsReachable Vu G.2.2 [Vu.headD 0]).length ≥ Vu.length := hno_cut u hu
    have hcompl := length_compl_of_sub hVu_nd hreach.1 hreach.2.1
    have hzero :
        (Vu.filter fun v => !(bfsReachable Vu G.2.2 [Vu.headD 0]).contains v).length = 0 := by
      omega
    have hall : ∀ v ∈ Vu, v ∈ bfsReachable Vu G.2.2 [Vu.headD 0] := fun v hv => by
      by_contra hnot
      have hmem : v ∈ Vu.filter fun w => !(bfsReachable Vu G.2.2 [Vu.headD 0]).contains w :=
        List.mem_filter.mpr ⟨hv, by
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hc; exact hnot (List.contains_iff_mem.mp hc)⟩
      rw [List.eq_nil_of_length_eq_zero hzero] at hmem; cases hmem
    obtain ⟨s1, hs1, p1, hp1⟩ := (hreach.2.2 x).mp (hall x hx_Vu)
    obtain ⟨s2, hs2, p2, hp2⟩ := (hreach.2.2 y).mp (hall y hy_Vu)
    simp only [List.mem_singleton] at hs1 hs2; subst hs1; subst hs2
    exact reachable_of_two_paths hVu_nd hp1 hp2
  · have hfilt : G.1.filter (fun w => w != u) = G.1 :=
      List.filter_eq_self.mpr fun w hw => by
        have hne : w ≠ u := fun h => hu (h ▸ hw)
        simp [hne]
    rw [hfilt]
    obtain ⟨p1, hp1⟩ := hconn x hx
    obtain ⟨p2, hp2⟩ := hconn y hy
    exact reachable_of_two_paths hG.1 hp1 hp2

/-- Connectedness of `G - {u, v}` from the failure of Case 4 (no 2-vertex cut). -/
theorem conn_of_no_2cut {G : WGraph} (hG : ValidWGraph G)
    (h2conn : ∀ u x y, x ∈ G.1 → y ∈ G.1 → x ≠ u → y ≠ u →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q x y)
    (hno_2cut : ∀ xy ∈ orderedPairs G.1,
      let Vxy := G.1.filter fun w => w != xy.1 && w != xy.2
      (bfsReachable Vxy G.2.2 [Vxy.headD 0]).length ≥ Vxy.length)
    (u v x y : ℕ) (hx : x ∈ G.1) (hy : y ∈ G.1)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∃ q, IsSimplePath (G.1.filter fun w => w != u && w != v) G.2.2 q x y := by
  by_cases huv_in : u ∈ G.1 ∧ v ∈ G.1 ∧ u ≠ v
  · obtain ⟨hu, hv, huv⟩ := huv_in
    set Vuv := G.1.filter fun w => w != u && w != v
    have hVuv_nd : Vuv.Nodup := hG.1.filter _
    have hx_Vuv : x ∈ Vuv := List.mem_filter.mpr ⟨hx, by simp [hxu, hxv]⟩
    have hy_Vuv : y ∈ Vuv := List.mem_filter.mpr ⟨hy, by simp [hyu, hyv]⟩
    have hge : (bfsReachable Vuv G.2.2 [Vuv.headD 0]).length ≥ Vuv.length := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hmem : (u, v) ∈ orderedPairs G.1 := by
          unfold orderedPairs
          exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr
            ⟨v, List.mem_filter.mpr ⟨hv, by simp [hlt]⟩, rfl⟩⟩
        exact hno_2cut (u, v) hmem
      · have hmem : (v, u) ∈ orderedPairs G.1 := by
          unfold orderedPairs
          exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr
            ⟨u, List.mem_filter.mpr ⟨hu, by simp [hgt]⟩, rfl⟩⟩
        have hfilt_eq : G.1.filter (fun w => w != v && w != u) = Vuv := by
          congr 1; funext w; exact Bool.and_comm _ _
        simpa only [hfilt_eq] using hno_2cut (v, u) hmem
    have hreach := bfsReachable_spec hVuv_nd G.2.2 [Vuv.headD 0]
    have hcompl := length_compl_of_sub hVuv_nd hreach.1 hreach.2.1
    have hzero :
        (Vuv.filter fun w => !(bfsReachable Vuv G.2.2 [Vuv.headD 0]).contains w).length = 0 := by
      omega
    have hall : ∀ w ∈ Vuv, w ∈ bfsReachable Vuv G.2.2 [Vuv.headD 0] := fun w hw => by
      by_contra hnot
      have hmem : w ∈ Vuv.filter fun z => !(bfsReachable Vuv G.2.2 [Vuv.headD 0]).contains z :=
        List.mem_filter.mpr ⟨hw, by
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hc; exact hnot (List.contains_iff_mem.mp hc)⟩
      rw [List.eq_nil_of_length_eq_zero hzero] at hmem; cases hmem
    obtain ⟨s1, hs1, p1, hp1⟩ := (hreach.2.2 x).mp (hall x hx_Vuv)
    obtain ⟨s2, hs2, p2, hp2⟩ := (hreach.2.2 y).mp (hall y hy_Vuv)
    simp only [List.mem_singleton] at hs1 hs2; subst hs1; subst hs2
    exact reachable_of_two_paths hVuv_nd hp1 hp2
  · by_cases hu : u ∈ G.1
    · by_cases hv : v ∈ G.1
      · have heq : u = v := by by_contra hne; exact huv_in ⟨hu, hv, hne⟩
        subst heq
        have hfilt : G.1.filter (fun w => w != u && w != u) = G.1.filter (fun w => w != u) := by
          congr 1; funext w; exact Bool.and_self _
        rw [hfilt]; exact h2conn u x y hx hy hxu hyu
      · have hfilt : G.1.filter (fun w => w != u && w != v) = G.1.filter (fun w => w != u) := by
          refine List.filter_congr fun w hw => ?_
          have hne : w ≠ v := fun h => hv (h ▸ hw)
          simp [hne]
        rw [hfilt]; exact h2conn u x y hx hy hxu hyu
    · have hfilt : G.1.filter (fun w => w != u && w != v) = G.1.filter (fun w => w != v) := by
        refine List.filter_congr fun w hw => ?_
        have hne : w ≠ u := fun h => hu (h ▸ hw)
        simp [hne]
      rw [hfilt]; exact h2conn v x y hx hy hxv hyv

/-- Correctness of `handleDeg2Cut` under the Subcase 4b degree-2 vertex preconditions. -/
theorem handleDeg2Cut_spec {G : WGraph} (hG : ValidDense G) {x y a : ℕ}
    (hx : x ∈ G.1) (_hy : y ∈ G.1) (hxy : x < y)
    (hcol_eq : G.2.1.getD x false = G.2.1.getD y false)
    {Vbig : List ℕ} {Ebig : List WEdge} {pSmall pBig : List ℕ}
    (hVb_nd : Vbig.Nodup) (hVb_sub : ∀ v ∈ Vbig, v ∈ G.1)
    (hx_Vb : x ∈ Vbig) (hy_Vb : y ∈ Vbig) (_ha_not_Vb : a ∉ Vbig)
    (hVb_len : Vbig.length + 1 = G.1.length)
    (hEb_eq : Ebig = inducedEdges G.2.2 Vbig)
    (hEb_len : Ebig.length + 2 = G.2.2.length)
    (hpSmall : IsSimplePath G.1 G.2.2 pSmall x y)
    (hpSmall_int : ∀ v ∈ pSmall, v ∈ Vbig → v = x ∨ v = y)
    (hpSmall_len : 3 ≤ pSmall.length)
    (hpBig : IsSimplePath Vbig Ebig pBig x y) :
    let res := handleDeg2Cut G.2.1 x y Vbig Ebig pSmall pBig G.2.2
    (∃ c, res.2.2 = some c ∧ IsZeroMod4Cycle G c ∧ c.length ≤ G.1.length) ∨
    (res.2.2 = none ∧ res.2.1 = none ∧ ValidDense res.1 ∧
      res.1.1.length < G.1.length ∧ res.1.2.1.length ≤ G.2.1.length ∧
      res.1.2.2.length ≤ G.2.2.length ∧
      ∀ c, IsZeroMod4Cycle res.1 c → IsZeroMod4Cycle G c) := by
  have h5 := five_le_verts_of_validDense hG
  have hVb_ge2 : 2 ≤ Vbig.length := by omega
  have hVb_lt : Vbig.length < G.1.length := by omega
  have hGb_valid : ValidWGraph (Vbig, G.2.1, Ebig) := by
    rw [hEb_eq]; exact validWGraph_induced hG.1 hVb_nd hVb_sub
  have hEb_sub : ∀ e ∈ Ebig, e ∈ G.2.2 := fun e he => by
    rw [hEb_eq] at he; exact (List.mem_filter.mp he).1
  have hno_xy : hasEdge Ebig x y = false := by
    rw [Bool.eq_false_iff]; intro h
    exact color_ne_of_hasEdge hGb_valid h hcol_eq
  unfold handleDeg2Cut
  by_cases hdense : 3 * Vbig.length < 2 * Ebig.length + 4
  · simp only [hdense, ↓reduceIte]
    right
    refine ⟨trivial, trivial, ⟨hGb_valid, hVb_ge2, hdense⟩, hVb_lt, le_rfl, by omega, fun c hc =>
      isZeroMod4Cycle_of_sub hG.1 hGb_valid hVb_sub hEb_sub hc⟩
  · simp only [hdense, ↓reduceIte]
    have hEq_dens : 3 * Vbig.length = 2 * Ebig.length + 4 := by
      have := hG.2.2; omega
    set inner := Vbig.filter fun v => v != x && v != y
    cases hf : inner.find? (fun z =>
        !(bfsReachable (Vbig.filter fun v => v != z) Ebig [x]).contains y) with
    | some z =>
      have hz_mem := List.mem_of_find?_eq_some hf
      have hz_Vb : z ∈ Vbig := (List.mem_filter.mp hz_mem).1
      have hz_ne : z ≠ x ∧ z ≠ y := by
        have := (List.mem_filter.mp hz_mem).2
        simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this
      have hy_not_R : y ∉ bfsReachable (Vbig.filter fun v => v != z) Ebig [x] := by
        have := List.find?_some (p := fun z =>
          !(bfsReachable (Vbig.filter fun v => v != z) Ebig [x]).contains y) hf
        simpa using this
      set Vz := Vbig.filter fun v => v != z
      set R := bfsReachable Vz Ebig [x]
      set Q := Vz.filter fun v => !R.contains v
      set Hx := z :: R
      set Hy := z :: Q
      set Ex := inducedEdges Ebig Hx
      set Ey := inducedEdges Ebig Hy
      have hVz_nd : Vz.Nodup := hVb_nd.filter _
      have hVz_len : Vz.length + 1 = Vbig.length := by
        have h1 : Vz.length + (Vbig.filter fun v => !(v != z)).length = Vbig.length :=
          length_filter_compl Vbig (fun v => v != z)
        have h2 : (Vbig.filter fun v => !(v != z)).length = 1 := by
          have hfeq : Vbig.filter (fun v => !(v != z)) = [z] := by
            have hnd' : (Vbig.filter fun v => !(v != z)).Nodup := hVb_nd.filter _
            have hmem : ∀ w, w ∈ Vbig.filter (fun v => !(v != z)) ↔ w = z := fun w => by
              simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
                bne_eq_false_iff_eq, and_iff_right_iff_imp]
              exact fun h => h ▸ hz_Vb
            cases hfl : Vbig.filter (fun v => !(v != z)) with
            | nil => have := (hmem z).mpr rfl; rw [hfl] at this; cases this
            | cons u r =>
              have hu : u = z := (hmem u).mp (by rw [hfl]; simp)
              subst u
              cases r with
              | nil => rfl
              | cons b s =>
                have hb : b = z := (hmem b).mp (by rw [hfl]; simp)
                subst b; rw [hfl] at hnd'
                exact absurd List.mem_cons_self (List.nodup_cons.mp hnd').1
          rw [hfeq]; rfl
        omega
      have hR_spec := bfsReachable_spec hVz_nd Ebig [x]
      have hx_Vz : x ∈ Vz := List.mem_filter.mpr ⟨hx_Vb, by simp [hz_ne.1.symm]⟩
      have hy_Vz : y ∈ Vz := List.mem_filter.mpr ⟨hy_Vb, by simp [hz_ne.2.symm]⟩
      have hx_R : x ∈ R := (hR_spec.2.2 x).mpr ⟨x, by simp, [x], ⟨by simp, rfl, rfl,
        fun v hv => by simp only [List.mem_singleton] at hv; exact hv ▸ hx_Vz,
        fun _ h => by simp at h⟩⟩
      have hy_Q : y ∈ Q := List.mem_filter.mpr ⟨hy_Vz, by simp [hy_not_R]⟩
      have hRQ_len : R.length + Q.length = Vz.length :=
        length_compl_of_sub hVz_nd hR_spec.1 hR_spec.2.1
      have hR_pos : 1 ≤ R.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hx_R)
      have hQ_pos : 1 ≤ Q.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hy_Q)
      have hHx_len : 2 ≤ Hx.length := by simp only [Hx, List.length_cons]; omega
      have hHy_len : 2 ≤ Hy.length := by simp only [Hy, List.length_cons]; omega
      have hHx_nd : Hx.Nodup := List.nodup_cons.mpr ⟨fun hz => by
        have := (List.mem_filter.mp (hR_spec.2.1 z hz)).2; simp at this, hR_spec.1⟩
      have hHy_nd : Hy.Nodup := List.nodup_cons.mpr ⟨fun hz => by
        have := (List.mem_filter.mp (List.mem_filter.mp hz).1).2; simp at this, hVz_nd.filter _⟩
      have hHx_sub : ∀ v ∈ Hx, v ∈ G.1 := fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hVb_sub _ hz_Vb
        · exact hVb_sub v (List.mem_filter.mp (hR_spec.2.1 v hv)).1
      have hHy_sub : ∀ v ∈ Hy, v ∈ G.1 := fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hVb_sub _ hz_Vb
        · exact hVb_sub v (List.mem_filter.mp (List.mem_filter.mp hv).1).1
      have hExy_part : Ex.length + Ey.length = Ebig.length := by
        refine inducedEdges_partition ?_ ?_
        · intro e he
          have heG := hGb_valid.2.2.2 e he
          have h1 := heG.2.1; have h2 := heG.2.2.1
          by_cases h1z : e.1 = z
          · by_cases h2R : e.2.1 ∈ R
            · left; exact ⟨by simp [Hx, h1z], List.mem_cons_of_mem z h2R⟩
            · have h2z : e.2.1 ≠ z := by have := heG.1; omega
              right; exact ⟨by simp [Hy, h1z], List.mem_cons_of_mem z
                (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h2, by simp [h2z]⟩,
                  by simp [h2R]⟩)⟩
          · by_cases h2z : e.2.1 = z
            · by_cases h1R : e.1 ∈ R
              · left; exact ⟨List.mem_cons_of_mem z h1R, by simp [Hx, h2z]⟩
              · right; exact ⟨List.mem_cons_of_mem z
                  (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h1, by simp [h1z]⟩, by simp [h1R]⟩),
                  by simp [Hy, h2z]⟩
            · have h1Vz : e.1 ∈ Vz := List.mem_filter.mpr ⟨h1, by simp [h1z]⟩
              have h2Vz : e.2.1 ∈ Vz := List.mem_filter.mpr ⟨h2, by simp [h2z]⟩
              by_cases h1R : e.1 ∈ R
              · by_cases h2R : e.2.1 ∈ R
                · left; exact ⟨List.mem_cons_of_mem z h1R, List.mem_cons_of_mem z h2R⟩
                · exfalso
                  exact reachable_no_cross_edge hVz_nd h1R h2Vz h2R
                    (hasEdge_iff.mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
              · by_cases h2R : e.2.1 ∈ R
                · exfalso
                  exact reachable_no_cross_edge hVz_nd h2R h1Vz h1R
                    (hasEdge_iff.mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)
                · right
                  exact ⟨List.mem_cons_of_mem z (List.mem_filter.mpr ⟨h1Vz, by simp [h1R]⟩),
                    List.mem_cons_of_mem z (List.mem_filter.mpr ⟨h2Vz, by simp [h2R]⟩)⟩
        · intro e he ⟨⟨h1x, h2x⟩, ⟨h1y, h2y⟩⟩
          have hlt := (hGb_valid.2.2.2 e he).1
          have hRQ_disj : ∀ w, w ∈ Hx → w ∈ Hy → w = z := fun w hwx hwy => by
            rcases List.mem_cons.mp hwx with rfl | hwx
            · rfl
            · rcases List.mem_cons.mp hwy with rfl | hwy
              · rfl
              · have := (List.mem_filter.mp hwy).2; simp [hwx] at this
          have h1z := hRQ_disj e.1 h1x h1y
          have h2z := hRQ_disj e.2.1 h2x h2y
          omega
      have hHx_eq : Hx.length = R.length + 1 := List.length_cons
      have hHy_eq : Hy.length = Q.length + 1 := List.length_cons
      have hEx_le : Ex.length ≤ Ebig.length := List.length_filter_le _ _
      have hEy_le : Ey.length ≤ Ebig.length := List.length_filter_le _ _
      have hHx_lt : Hx.length < G.1.length := by omega
      have hHy_lt : Hy.length < G.1.length := by omega
      have hEx_le' : Ex.length ≤ G.2.2.length := by omega
      have hEy_le' : Ey.length ≤ G.2.2.length := by omega
      have hsum_dens : 3 * Hx.length < 2 * Ex.length + 4 ∨ 3 * Hy.length < 2 * Ey.length + 4 := by
        omega
      right
      dsimp only
      split_ifs with hdx
      · have hGx_valid : ValidWGraph (Hx, G.2.1, Ex) :=
          validWGraph_induced hGb_valid hHx_nd fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hz_Vb
            · exact (List.mem_filter.mp (hR_spec.2.1 v hv)).1
        refine ⟨rfl, rfl, ⟨hGx_valid, hHx_len, hdx⟩, hHx_lt,
          le_rfl, hEx_le', fun c hc => isZeroMod4Cycle_of_sub hG.1 hGx_valid hHx_sub
            (fun e he => hEb_sub e (List.mem_filter.mp he).1) hc⟩
      · have hdy : 3 * Hy.length < 2 * Ey.length + 4 := hsum_dens.resolve_left hdx
        have hGy_valid : ValidWGraph (Hy, G.2.1, Ey) :=
          validWGraph_induced hGb_valid hHy_nd fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hz_Vb
            · exact (List.mem_filter.mp (List.mem_filter.mp hv).1).1
        refine ⟨rfl, rfl, ⟨hGy_valid, hHy_len, hdy⟩, hHy_lt,
          le_rfl, hEy_le', fun c hc => isZeroMod4Cycle_of_sub hG.1 hGy_valid hHy_sub
            (fun e he => hEb_sub e (List.mem_filter.mp he).1) hc⟩
    | none =>
      have hno_cut : ∀ z ∈ Vbig, z ≠ x → z ≠ y →
          ∃ q, IsSimplePath (Vbig.filter fun v => v != z) Ebig q x y := by
        intro z hz hzx hzy
        have hz_in : z ∈ inner := List.mem_filter.mpr ⟨hz, by simp [hzx, hzy]⟩
        have hnot := List.find?_eq_none.mp hf z hz_in
        have hy_reach : y ∈ bfsReachable (Vbig.filter fun v => v != z) Ebig [x] := by
          by_contra hny; simp [hny] at hnot
        obtain ⟨s, hs, q, hq⟩ :=
          (bfsReachable_spec (hVb_nd.filter _) Ebig [x]).2.2 y |>.mp hy_reach
        simp only [List.mem_singleton] at hs; subst hs
        exact ⟨q, hq⟩
      have hq_len : ∀ q, IsSimplePath Vbig Ebig q x y → 3 ≤ q.length := fun q hq => by
        cases h : q with
        | nil => have := hq.2.1; rw [h] at this; simp at this
        | cons u t =>
          cases t with
          | nil =>
            have hh := hq.2.1; have hl := hq.2.2.1; rw [h] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            omega
          | cons v s =>
            cases s with
            | nil =>
              have hh := hq.2.1; have hl := hq.2.2.1; rw [h] at hh hl
              simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                Option.some.injEq] at hh hl
              subst u; subst v
              have hadj := hq.2.2.2.2 (x, y) (by rw [h]; simp)
              rw [hno_xy] at hadj; cases hadj
            | cons _ _ => simp
      obtain ⟨hq1, hq2, hq12⟩ := mengerTwoPaths_spec hVb_nd hpBig (hq_len pBig hpBig) hno_cut
      set q1 := (mengerTwoPaths Vbig Ebig pBig).1
      set q2 := (mengerTwoPaths Vbig Ebig pBig).2
      have hq1_G : IsSimplePath G.1 G.2.2 q1 x y := isSimplePath_subset_edges hq1 hVb_sub hEb_sub
      have hq2_G : IsSimplePath G.1 G.2.2 q2 x y := isSimplePath_subset_edges hq2 hVb_sub hEb_sub
      obtain ⟨hc1, hw1⟩ := isSimpleCycle_of_two_paths hpSmall hq1_G hxy.ne (Or.inl hpSmall_len)
        (fun v hv1 hv2 => hpSmall_int v hv1 (hq1.2.2.2.1 v hv2))
      obtain ⟨hc2, hw2⟩ := isSimpleCycle_of_two_paths hpSmall hq2_G hxy.ne (Or.inl hpSmall_len)
        (fun v hv1 hv2 => hpSmall_int v hv1 (hq2.2.2.2.1 v hv2))
      obtain ⟨hc3, hw3⟩ :=
        isSimpleCycle_of_two_paths hq1_G hq2_G hxy.ne (Or.inl (hq_len q1 hq1)) hq12
      have hev_p : pathWeight G.2.2 pSmall % 2 = 0 := by
        have := pathWeight_parity hG.1 hpSmall
        simp only [hcol_eq, beq_self_eq_true] at this
        have hlen_odd : pSmall.length % 2 = 1 := of_decide_eq_true this.2.symm
        omega
      have hev_q1 : pathWeight G.2.2 q1 % 2 = 0 := by
        have := pathWeight_parity hG.1 hq1_G
        simp only [hcol_eq, beq_self_eq_true] at this
        have hlen_odd : q1.length % 2 = 1 := of_decide_eq_true this.2.symm
        omega
      have hev_q2 : pathWeight G.2.2 q2 % 2 = 0 := by
        have := pathWeight_parity hG.1 hq2_G
        simp only [hcol_eq, beq_self_eq_true] at this
        have hlen_odd : q2.length % 2 = 1 := of_decide_eq_true this.2.symm
        omega
      have hex_zero : ∃ c ∈ [cycleOfPaths pSmall q1, cycleOfPaths pSmall q2, cycleOfPaths q1 q2],
          cycleWeight G.2.2 c % 4 = 0 := by
        by_cases h1 : cycleWeight G.2.2 (cycleOfPaths pSmall q1) % 4 = 0
        · exact ⟨_, by simp, h1⟩
        by_cases h2 : cycleWeight G.2.2 (cycleOfPaths pSmall q2) % 4 = 0
        · exact ⟨_, by simp, h2⟩
        by_cases h3 : cycleWeight G.2.2 (cycleOfPaths q1 q2) % 4 = 0
        · exact ⟨_, by simp, h3⟩
        change cycleWeight G.2.2 (cycleOfPaths pSmall q1) = _ at hw1
        change cycleWeight G.2.2 (cycleOfPaths pSmall q2) = _ at hw2
        change cycleWeight G.2.2 (cycleOfPaths q1 q2) = _ at hw3
        omega
      left
      rw [pickZeroMod4_eq_find]
      have hall_sc : ∀ c ∈ [cycleOfPaths pSmall q1, cycleOfPaths pSmall q2, cycleOfPaths q1 q2],
          IsSimpleCycle G c := fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      cases hpf : [cycleOfPaths pSmall q1, cycleOfPaths pSmall q2, cycleOfPaths q1 q2].find?
          (fun c => pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) with
      | none =>
        obtain ⟨c0, hc0_mem, hc0_w⟩ := hex_zero
        have hne : c0 ≠ [] := by intro h; have := (hall_sc c0 hc0_mem).1; simp [h] at this
        have hnone := List.find?_eq_none.mp hpf c0 hc0_mem
        rw [← cycleWeight_eq_pathWeight G.2.2 hne, hc0_w] at hnone
        simp at hnone
      | some c =>
        have hc_mem := List.mem_of_find?_eq_some hpf
        have hc_sc := hall_sc c hc_mem
        have hne : c ≠ [] := by intro h; have := hc_sc.1; simp [h] at this
        have hc_ok := List.find?_some
          (p := fun c => pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) hpf
        rw [← cycleWeight_eq_pathWeight G.2.2 hne] at hc_ok
        exact ⟨c, rfl, ⟨hc_sc, (cycleWeight_even hG.1 hc_sc).1, beq_iff_eq.mp hc_ok⟩,
          List.Nodup.length_le_of_subset hc_sc.2.1 hc_sc.2.2.1⟩

/-! ### 4. Extracted Case 4 Side-Path and Virtual-Edge Step Lemmas -/

/-- In a 2-connected graph split across a 2-cut `{x, y}`, each closed component `S ⊆ V \ {x, y}`
admits a BFS `x`-to-`y` simple path of length `≥ 3` whose internal vertices all lie in `S`. -/
theorem exists_side_path_of_2cut {G : WGraph} {x y : ℕ}
    (hx_G : x ∈ G.1) (hy_G : y ∈ G.1) (hxy_lt : x < y)
    (h2conn : ∀ u a b, a ∈ G.1 → b ∈ G.1 → a ≠ u → b ≠ u →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q a b)
    {S VS : List ℕ} {ES : List WEdge}
    (hSne : S ≠ [])
    (hS_Vxy : ∀ v ∈ S, v ∈ G.1.filter fun w => w != x && w != y)
    (hS_closed : ∀ u ∈ S, ∀ v ∈ G.1.filter (fun w => w != x && w != y),
      hasEdge G.2.2 u v = true → v ∈ S)
    (hVS : VS = x :: y :: S) (hVS_nd : VS.Nodup)
    (hES : ES = inducedEdges (G.2.2.filter fun e => !edgeMatches x y e) VS) :
    ∃ p, bfsPath VS ES [x] [y] = some p ∧ IsSimplePath VS ES p x y ∧
      3 ≤ p.length ∧ ∀ v ∈ p.tail.dropLast, v ∈ S := by
  set Vxy := G.1.filter fun w => w != x && w != y
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil S hSne
  have hu0_Vxy := hS_Vxy u0 hu0
  have hu0_G := (List.mem_filter.mp hu0_Vxy).1
  have hu0_ne : u0 ≠ x ∧ u0 ≠ y := by
    have := (List.mem_filter.mp hu0_Vxy).2
    simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this
  obtain ⟨qx, hqx⟩ := h2conn y u0 x hu0_G hx_G hu0_ne.2 hxy_lt.ne
  obtain ⟨qy, hqy⟩ := h2conn x u0 y hu0_G hy_G hu0_ne.1 hxy_lt.ne'
  have hqx_S : ∀ k (hk : k < qx.length), qx[k] = x ∨ qx[k] ∈ S := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : qx[0] = u0 := by
        cases qx with
        | nil => simp at hk
        | cons a r => have := hqx.2.1; simp at this; simpa using this
      exact Or.inr (h0 ▸ hu0)
    | succ k ih =>
      intro hk
      by_cases hkx : qx[k + 1] = x
      · exact Or.inl hkx
      · rcases ih (by omega) with hprev_x | hprev_S
        · exfalso
          have hqx_ne : qx ≠ [] := fun h => by have := hqx.2.1; simp [h] at this
          have hlast : qx[qx.length - 1]'(by
              have := List.length_pos_of_ne_nil hqx_ne; omega) = x := by
            have h1 := List.getLast?_eq_some_getLast hqx_ne
            rw [hqx.2.2.1, Option.some.injEq] at h1
            rw [← List.getLast_eq_getElem hqx_ne, h1]
          have heq : k = qx.length - 1 :=
            congrArg Fin.val (List.nodup_iff_injective_getElem.mp hqx.1
              (a₁ := ⟨k, by omega⟩)
              (a₂ := ⟨qx.length - 1, by have := List.length_pos_of_ne_nil hqx_ne; omega⟩)
              (hprev_x.trans hlast.symm))
          omega
        · right
          have hmem_f := List.mem_filter.mp (hqx.2.2.2.1 _ (List.getElem_mem hk))
          have hne_y : qx[k + 1] ≠ y := by simpa using hmem_f.2
          have hVxy_k1 : qx[k + 1] ∈ Vxy := List.mem_filter.mpr ⟨hmem_f.1, by simp [hkx, hne_y]⟩
          have hadj : hasEdge G.2.2 qx[k] qx[k + 1] = true :=
            hqx.2.2.2.2 _ (pathAdjPairs_getElem_mem qx k hk)
          exact hS_closed _ hprev_S _ hVxy_k1 hadj
  have hqy_S : ∀ k (hk : k < qy.length), qy[k] = y ∨ qy[k] ∈ S := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : qy[0] = u0 := by
        cases qy with
        | nil => simp at hk
        | cons a r => have := hqy.2.1; simp at this; simpa using this
      exact Or.inr (h0 ▸ hu0)
    | succ k ih =>
      intro hk
      by_cases hky : qy[k + 1] = y
      · exact Or.inl hky
      · rcases ih (by omega) with hprev_y | hprev_S
        · exfalso
          have hqy_ne : qy ≠ [] := fun h => by have := hqy.2.1; simp [h] at this
          have hlast : qy[qy.length - 1]'(by
              have := List.length_pos_of_ne_nil hqy_ne; omega) = y := by
            have h1 := List.getLast?_eq_some_getLast hqy_ne
            rw [hqy.2.2.1, Option.some.injEq] at h1
            rw [← List.getLast_eq_getElem hqy_ne, h1]
          have heq : k = qy.length - 1 :=
            congrArg Fin.val (List.nodup_iff_injective_getElem.mp hqy.1
              (a₁ := ⟨k, by omega⟩)
              (a₂ := ⟨qy.length - 1, by have := List.length_pos_of_ne_nil hqy_ne; omega⟩)
              (hprev_y.trans hlast.symm))
          omega
        · right
          have hmem_f := List.mem_filter.mp (hqy.2.2.2.1 _ (List.getElem_mem hk))
          have hne_x : qy[k + 1] ≠ x := by simpa using hmem_f.2
          have hVxy_k1 : qy[k + 1] ∈ Vxy := List.mem_filter.mpr ⟨hmem_f.1, by simp [hne_x, hky]⟩
          have hadj : hasEdge G.2.2 qy[k] qy[k + 1] = true :=
            hqy.2.2.2.2 _ (pathAdjPairs_getElem_mem qy k hk)
          exact hS_closed _ hprev_S _ hVxy_k1 hadj
  have hqx_in : IsSimplePath VS ES qx u0 x := by
    refine ⟨hqx.1, hqx.2.1, hqx.2.2.1, fun v hv => ?_, fun uv huv => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hVS]; rcases hqx_S k hk with h | h <;> simp [h]
    · obtain ⟨e, he, hm⟩ := hasEdge_iff.mp (hqx.2.2.2.2 uv huv)
      obtain ⟨h1, h2⟩ := mem_of_mem_pathAdjPairs qx uv huv
      have h1y : uv.1 ≠ y := by have := (List.mem_filter.mp (hqx.2.2.2.1 _ h1)).2; simpa using this
      have h2y : uv.2 ≠ y := by have := (List.mem_filter.mp (hqx.2.2.2.1 _ h2)).2; simpa using this
      have h1VS : uv.1 ∈ VS := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h1
        rw [hVS, ← hkeq]; rcases hqx_S k hk with h | h <;> simp [h]
      have h2VS : uv.2 ∈ VS := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h2
        rw [hVS, ← hkeq]; rcases hqx_S k hk with h | h <;> simp [h]
      have hne_xy : !edgeMatches x y e = true := by
        cases hmem : edgeMatches x y e with
        | false => rfl
        | true =>
          exfalso
          simp only [edgeMatches_eq_true_iff] at hmem
          rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hmem with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
          · exact h2y (hb.symm.trans hy')
          · exact h1y (ha.symm.trans hx')
          · exact h1y (hb.symm.trans hy')
          · exact h2y (ha.symm.trans hx')
      refine hasEdge_iff.mpr ⟨e, ?_, hm⟩
      rw [hES]
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he, hne_xy⟩, ?_⟩
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, h1VS, h2VS]
  have hqy_in : IsSimplePath VS ES qy u0 y := by
    refine ⟨hqy.1, hqy.2.1, hqy.2.2.1, fun v hv => ?_, fun uv huv => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hVS]; rcases hqy_S k hk with h | h <;> simp [h]
    · obtain ⟨e, he, hm⟩ := hasEdge_iff.mp (hqy.2.2.2.2 uv huv)
      obtain ⟨h1, h2⟩ := mem_of_mem_pathAdjPairs qy uv huv
      have h1x : uv.1 ≠ x := by have := (List.mem_filter.mp (hqy.2.2.2.1 _ h1)).2; simpa using this
      have h2x : uv.2 ≠ x := by have := (List.mem_filter.mp (hqy.2.2.2.1 _ h2)).2; simpa using this
      have h1VS : uv.1 ∈ VS := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h1
        rw [hVS, ← hkeq]; rcases hqy_S k hk with h | h <;> simp [h]
      have h2VS : uv.2 ∈ VS := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h2
        rw [hVS, ← hkeq]; rcases hqy_S k hk with h | h <;> simp [h]
      have hne_xy : !edgeMatches x y e = true := by
        cases hmem : edgeMatches x y e with
        | false => rfl
        | true =>
          exfalso
          simp only [edgeMatches_eq_true_iff] at hmem
          rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hmem with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
          · exact h1x (ha.symm.trans hx')
          · exact h2x (hb.symm.trans hy')
          · exact h2x (ha.symm.trans hx')
          · exact h1x (hb.symm.trans hy')
      refine hasEdge_iff.mpr ⟨e, ?_, hm⟩
      rw [hES]
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he, hne_xy⟩, ?_⟩
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, h1VS, h2VS]
  obtain ⟨q0, hq0⟩ := reachable_of_two_paths hVS_nd hqx_in hqy_in
  obtain ⟨p, hp_eq⟩ := bfsPath_isSome_of_path hVS_nd (sources := [x]) (targets := [y])
    (List.mem_singleton_self x) (List.mem_singleton_self y) hq0
  obtain ⟨s1, hs1, t1, ht1, hp_sp, hp_ns, hp_nt⟩ := bfsPath_spec hVS_nd hp_eq
  simp only [List.mem_singleton] at hs1 ht1; subst s1; subst t1
  have hp_len3 : 3 ≤ p.length := by
    cases h : p with
    | nil => have := hp_sp.2.1; rw [h] at this; simp at this
    | cons u1 r1 =>
      cases r1 with
      | nil =>
        have hh := hp_sp.2.1; have hl := hp_sp.2.2.1; rw [h] at hh hl
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
        omega
      | cons u2 s2 =>
        cases s2 with
        | nil =>
          have hh := hp_sp.2.1; have hl := hp_sp.2.2.1; rw [h] at hh hl
          simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.some.injEq] at hh hl
          subst u1; subst u2
          have hadj := hp_sp.2.2.2.2 (x, y) (by rw [h]; simp)
          obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hadj
          rw [hES] at he
          have hne := (List.mem_filter.mp (List.mem_filter.mp he).1).2
          have : edgeMatches x y e = true := by rw [edgeMatches_eq_true_iff]; simp [hm]
          simp [this] at hne
        | cons _ _ => simp
  refine ⟨p, hp_eq, hp_sp, hp_len3, fun v hv => ?_⟩
  have hv_p : v ∈ p := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  have hv_VS := hp_sp.2.2.2.1 v hv_p
  have hv_nx : v ≠ x := fun h => hp_ns v (List.mem_of_mem_dropLast hv) (by simp [h])
  have hv_ny : v ≠ y := by
    have hp_ne : p ≠ [] := fun h => by simp [h] at hp_len3
    have hv_dl : v ∈ p.dropLast := by
      cases hp' : p with
      | nil => exact absurd hp' hp_ne
      | cons a1 r1 =>
        rw [hp'] at hv
        have hr1_ne : r1 ≠ [] := by intro h; rw [h] at hv; simp at hv
        rw [List.dropLast_cons_of_ne_nil hr1_ne]; exact List.mem_cons_of_mem a1 hv
    exact fun h => hp_nt v hv_dl (by simp [h])
  rw [hVS] at hv_VS
  simp only [List.mem_cons] at hv_VS
  rcases hv_VS with rfl | rfl | hvS
  · exact absurd rfl hv_nx
  · exact absurd rfl hv_ny
  · exact hvS

/-- Subcase 4a step invariant: replacing the opposite-color side path `pOther` by a single virtual
edge `(x, y, pos)` preserves `ValidDense`, strictly shrinks `|V|`, and lifts `0 (mod 4)` cycles. -/
theorem reduceStep_case4a_step {G : WGraph} (hG : ValidDense G) {x y : ℕ}
    (hx_G : x ∈ G.1) (hy_G : y ∈ G.1) (hxy_lt : x < y)
    (hcol : G.2.1.getD x false ≠ G.2.1.getD y false)
    {Vi : List ℕ} {Ei : List WEdge} {pOther : List ℕ}
    (hVi_nd : Vi.Nodup) (hVi_sub : ∀ v ∈ Vi, v ∈ G.1) (hx_Vi : x ∈ Vi) (hy_Vi : y ∈ Vi)
    (hVi_lt : Vi.length < G.1.length)
    (hEi_eq : Ei = inducedEdges (G.2.2.filter fun e => !edgeMatches x y e) Vi)
    (hVi_dens : 3 * Vi.length < 2 * (Ei.length + 1) + 4)
    (hpO : IsSimplePath G.1 G.2.2 pOther x y) (hpO_len : 3 ≤ pOther.length)
    (hpO_int : ∀ w ∈ pOther.tail.dropLast, w ∉ Vi)
    (hpO_odd : pathWeight G.2.2 pOther % 2 = 1) :
    let pos := pathWeight G.2.2 pOther % 4 == 1
    let G' : WGraph := (Vi, G.2.1, mkWEdge x y pos :: Ei)
    ValidDense G' ∧ G'.1.length < G.1.length ∧
      G'.2.1.length ≤ G.2.1.length + 1 ∧ G'.2.2.length ≤ G.2.2.length + 2 ∧
      x ≤ G.2.1.length + 1 ∧ y ≤ G.2.1.length + 1 ∧
      pOther.length ≤ G.1.length ∧ (∀ w ∈ pOther, w ≤ G.2.1.length + 1) ∧
      ∀ c, IsZeroMod4Cycle G' c → IsZeroMod4Cycle G (liftStep c (x, none, y, pOther)) := by
  intro pos G'
  have hmk_eq : mkWEdge x y = fun p => (x, y, p) := by
    funext p; simp [mkWEdge_eq_ite, hxy_lt]
  have hno_xy_Ei : ∀ e ∈ Ei, (e.1, e.2.1) ≠ (x, y) := fun e he hp => by
    rw [hEi_eq] at he
    have hne := (List.mem_filter.mp (List.mem_filter.mp he).1).2
    have : edgeMatches x y e = true := by
      rw [edgeMatches_eq_true_iff]; simp [(Prod.mk.inj hp).1, (Prod.mk.inj hp).2]
    simp [this] at hne
  have hG'_valid : ValidWGraph G' := by
    have hEi_sub : ∀ e ∈ Ei, e ∈ G.2.2 := fun e he => by
      rw [hEi_eq] at he; exact (List.mem_filter.mp (List.mem_filter.mp he).1).1
    have hEi_nd : (Ei.map fun e => (e.1, e.2.1)).Nodup := by
      rw [hEi_eq]; exact hG.1.2.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
    refine ⟨hVi_nd, fun v hv => hG.1.2.1 v (hVi_sub v hv), ?_, ?_⟩
    · dsimp only [G']; rw [hmk_eq]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hEi_nd⟩
      obtain ⟨e, he, hp⟩ := List.mem_map.mp hm
      exact hno_xy_Ei e he hp
    · intro e he
      dsimp only [G'] at he; rw [hmk_eq] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hxy_lt, hx_Vi, hy_Vi, hcol⟩
      · have heG := hG.1.2.2.2 e (hEi_sub e he)
        rw [hEi_eq] at he
        have hbm := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hbm
        exact ⟨heG.1, hbm.1, hbm.2, heG.2.2.2⟩
  have hVi_ge2 : 2 ≤ Vi.length := by
    have := List.Nodup.length_le_of_subset (show [x, y].Nodup by simp [hxy_lt.ne])
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> assumption
    simpa using this
  have hG'_dens : ValidDense G' := ⟨hG'_valid, hVi_ge2, by simpa [G'] using hVi_dens⟩
  have hE_le : G'.2.2.length ≤ G.2.2.length + 2 := by
    have h1 : Ei.length ≤ G.2.2.length := by
      rw [hEi_eq]; exact (List.length_filter_le _ _).trans (List.length_filter_le _ _)
    simp only [G', List.length_cons]; omega
  have hwt_xy : edgeWeightOf G'.2.2 x y = boolWeight pos := by
    have hmem : (x, y, pos) ∈ G'.2.2 := by dsimp only [G']; rw [hmk_eq]; exact List.mem_cons_self
    exact edgeWeightOf_of_mem hG'_valid hmem
  have hpath_wt : pathWeight G.2.2 pOther % 4 = edgeWeightOf G'.2.2 x y % 4 := by
    rw [hwt_xy]; dsimp only [pos]
    by_cases h1 : pathWeight G.2.2 pOther % 4 = 1
    · simp [h1]
    · have h3 : pathWeight G.2.2 pOther % 4 = 3 := by omega
      simp [h3]
  have hedges_other : ∀ a b, ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      hasEdge G'.2.2 a b = true →
        hasEdge G.2.2 a b = true ∧ edgeWeightOf G.2.2 a b = edgeWeightOf G'.2.2 a b := by
    intro a b hne hab
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hab
    have heEi : e ∈ Ei := by
      dsimp only [G'] at he; rw [hmk_eq] at he
      rcases List.mem_cons.mp he with rfl | he
      · exfalso; exact hne (by
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩)
      · exact he
    have heG : e ∈ G.2.2 := by
      rw [hEi_eq] at heEi; exact (List.mem_filter.mp (List.mem_filter.mp heEi).1).1
    refine ⟨hasEdge_iff.mpr ⟨e, heG, hm⟩, ?_⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [edgeWeightOf_of_mem hG.1 heG, edgeWeightOf_of_mem hG'_valid he]
    · rw [edgeWeightOf_comm G.2.2, edgeWeightOf_comm G'.2.2,
        edgeWeightOf_of_mem hG.1 heG, edgeWeightOf_of_mem hG'_valid he]
  refine ⟨hG'_dens, hVi_lt, Nat.le_succ _, hE_le,
    (hG.1.2.1 x hx_G).le.trans (Nat.le_succ _),
    (hG.1.2.1 y hy_G).le.trans (Nat.le_succ _),
    List.Nodup.length_le_of_subset hpO.1 hpO.2.2.2.1,
    fun w hw => (hG.1.2.1 w (hpO.2.2.2.1 w hw)).le.trans (Nat.le_succ _),
    fun c hc => ?_⟩
  obtain ⟨hlsc, hlw⟩ := liftStep_edge_spec hG.1 hG'_valid hVi_sub hedges_other
    hpO hpO_len hpO_int hpath_wt hc.1
  exact ⟨hlsc, (cycleWeight_even hG.1 hlsc).1, by rw [hlw, hc.2.2]⟩

/-- Subcase 4b-i step invariant: replacing the same-color side path `pOther` by a virtual
2-edge subdivision through fresh vertex `z = color.length` preserves `ValidDense`, strictly shrinks
`|V|`, and lifts `0 (mod 4)` cycles. -/
theorem reduceStep_case4b_step {G : WGraph} (hG : ValidDense G) {x y : ℕ}
    (hx_G : x ∈ G.1) (hy_G : y ∈ G.1) (hxy_lt : x < y)
    (hcol : G.2.1.getD x false = G.2.1.getD y false)
    {Vi : List ℕ} {Ei : List WEdge} {pOther : List ℕ}
    (hVi_nd : Vi.Nodup) (hVi_sub : ∀ v ∈ Vi, v ∈ G.1) (hx_Vi : x ∈ Vi) (hy_Vi : y ∈ Vi)
    (hVi_lt : Vi.length + 1 < G.1.length)
    (hEi_eq : Ei = inducedEdges (G.2.2.filter fun e => !edgeMatches x y e) Vi)
    (hVi_dens : 3 * (Vi.length + 1) < 2 * (Ei.length + 2) + 4)
    (hpO : IsSimplePath G.1 G.2.2 pOther x y) (hpO_len : 3 ≤ pOther.length)
    (hpO_int : ∀ w ∈ pOther.tail.dropLast, w ∉ Vi)
    (hpO_ev : pathWeight G.2.2 pOther % 2 = 0) :
    let z := G.2.1.length
    let color' := G.2.1 ++ [!G.2.1.getD x false]
    let pos := !(pathWeight G.2.2 pOther % 4 == 0)
    let G' : WGraph := (z :: Vi, color', mkWEdge x z true :: mkWEdge y z pos :: Ei)
    ValidDense G' ∧ G'.1.length < G.1.length ∧
      G'.2.1.length ≤ G.2.1.length + 1 ∧ G'.2.2.length ≤ G.2.2.length + 2 ∧
      x ≤ G.2.1.length + 1 ∧ y ≤ G.2.1.length + 1 ∧ z ≤ G.2.1.length + 1 ∧
      pOther.length ≤ G.1.length ∧ (∀ w ∈ pOther, w ≤ G.2.1.length + 1) ∧
      ∀ c, IsZeroMod4Cycle G' c → IsZeroMod4Cycle G (liftStep c (x, some z, y, pOther)) := by
  intro z color' pos G'
  have hz_not_G : z ∉ G.1 := fun h => by have := hG.1.2.1 z h; omega
  have hcol'_old : ∀ w < z, color'.getD w false = G.2.1.getD w false := fun w hw => by
    rw [List.getD_eq_getElem _ _ (by simp [color']; omega), List.getD_eq_getElem _ _ hw]
    exact List.getElem_append_left hw
  have hcol'_z : color'.getD z false = !G.2.1.getD x false := by
    rw [List.getD_eq_getElem _ _ (by simp [color', z])]
    simp [color', z]
  have hxz_lt : x < z := hG.1.2.1 x hx_G
  have hyz_lt : y < z := hG.1.2.1 y hy_G
  have hEi_sub : ∀ e ∈ Ei, e ∈ G.2.2 := fun e he => by
    rw [hEi_eq] at he; exact (List.mem_filter.mp (List.mem_filter.mp he).1).1
  have hmk1 : mkWEdge x z true = (x, z, true) := by simp [mkWEdge_eq_ite, hxz_lt]
  have hmk2 : mkWEdge y z pos = (y, z, pos) := by simp [mkWEdge_eq_ite, hyz_lt]
  have hG'_valid : ValidWGraph G' := by
    have hEi_nd : (Ei.map fun e => (e.1, e.2.1)).Nodup := by
      rw [hEi_eq]; exact hG.1.2.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
    have hz_not_Ei : ∀ e ∈ Ei, e.2.1 < z := fun e he =>
      hG.1.2.1 e.2.1 (hG.1.2.2.2 e (hEi_sub e he)).2.2.1
    refine ⟨List.nodup_cons.mpr ⟨fun h => hz_not_G (hVi_sub z h), hVi_nd⟩,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [G', color', z]
        · have := hG.1.2.1 v (hVi_sub v hv)
          simp only [G', color', List.length_append, List.length_singleton]; omega,
      ?_, ?_⟩
    · dsimp only [G']; rw [hmk1, hmk2]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hEi_nd⟩⟩
      · rcases List.mem_cons.mp hm with hm | hm
        · exact hxy_lt.ne (Prod.mk.inj hm).1
        · obtain ⟨e, he, hp⟩ := List.mem_map.mp hm
          have hlt := hz_not_Ei e he
          have h2 : e.2.1 = z := (Prod.mk.inj hp).2
          omega
      · obtain ⟨e, he, hp⟩ := List.mem_map.mp hm
        have hlt := hz_not_Ei e he
        have h2 : e.2.1 = z := (Prod.mk.inj hp).2
        omega
    · intro e he
      dsimp only [G'] at he; rw [hmk1, hmk2] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨hxz_lt, List.mem_cons_of_mem z hx_Vi, List.mem_cons_self, ?_⟩
        rw [hcol'_old x hxz_lt, hcol'_z]; cases G.2.1.getD x false <;> decide
      · rcases List.mem_cons.mp he with rfl | he
        · refine ⟨hyz_lt, List.mem_cons_of_mem z hy_Vi, List.mem_cons_self, ?_⟩
          rw [hcol'_old y hyz_lt, hcol'_z, ← hcol]; cases G.2.1.getD x false <;> decide
        · have heG := hG.1.2.2.2 e (hEi_sub e he)
          rw [hEi_eq] at he
          have hbm := (List.mem_filter.mp he).2
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hbm
          refine ⟨heG.1, List.mem_cons_of_mem z hbm.1, List.mem_cons_of_mem z hbm.2, ?_⟩
          rw [hcol'_old e.1 (hG.1.2.1 _ heG.2.1), hcol'_old e.2.1 (hG.1.2.1 _ heG.2.2.1)]
          exact heG.2.2.2
  have hVi_ge2 : 2 ≤ Vi.length := by
    have := List.Nodup.length_le_of_subset (show [x, y].Nodup by simp [hxy_lt.ne])
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> assumption
    simpa using this
  have hG'_dens : ValidDense G' :=
    ⟨hG'_valid, by simp only [G', List.length_cons]; omega, by simpa [G'] using hVi_dens⟩
  have hE_le : G'.2.2.length ≤ G.2.2.length + 2 := by
    have h1 : Ei.length ≤ G.2.2.length := by
      rw [hEi_eq]; exact (List.length_filter_le _ _).trans (List.length_filter_le _ _)
    simp only [G', List.length_cons]; omega
  have hz_nbrs : ∀ w, hasEdge G'.2.2 z w = true → w = x ∨ w = y := by
    intro w hw
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hw
    dsimp only [G'] at he; rw [hmk1, hmk2] at he
    rcases List.mem_cons.mp he with rfl | he
    · rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
      · dsimp only at h1; omega
      · dsimp only at h1; exact Or.inl h1.symm
    · rcases List.mem_cons.mp he with rfl | he
      · rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
        · dsimp only at h1; omega
        · dsimp only at h1; exact Or.inr h1.symm
      · have heG := hG.1.2.2.2 e (hEi_sub e he)
        have h1 := hG.1.2.1 _ heG.2.1; have h2 := hG.1.2.1 _ heG.2.2.1
        rcases hm with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
  have hedges_other : ∀ a b, a ≠ z → b ≠ z → hasEdge G'.2.2 a b = true →
      hasEdge G.2.2 a b = true ∧ edgeWeightOf G.2.2 a b = edgeWeightOf G'.2.2 a b := by
    intro a b haz hbz hab
    obtain ⟨e, he, hm⟩ := hasEdge_iff.mp hab
    have heEi : e ∈ Ei := by
      dsimp only [G'] at he; rw [hmk1, hmk2] at he
      rcases List.mem_cons.mp he with rfl | he
      · exfalso; rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩
        · dsimp only at h2; exact hbz h2.symm
        · dsimp only at h2; exact haz h2.symm
      · rcases List.mem_cons.mp he with rfl | he
        · exfalso; rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩
          · dsimp only at h2; exact hbz h2.symm
          · dsimp only at h2; exact haz h2.symm
        · exact he
    have heG := hEi_sub e heEi
    refine ⟨hasEdge_iff.mpr ⟨e, heG, hm⟩, ?_⟩
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [edgeWeightOf_of_mem hG.1 heG, edgeWeightOf_of_mem hG'_valid he]
    · rw [edgeWeightOf_comm G.2.2, edgeWeightOf_comm G'.2.2,
        edgeWeightOf_of_mem hG.1 heG, edgeWeightOf_of_mem hG'_valid he]
  have hwt_xz : edgeWeightOf G'.2.2 x z = 1 := by
    have hm : (x, z, true) ∈ G'.2.2 := by dsimp only [G']; rw [hmk1]; exact List.mem_cons_self
    simpa using edgeWeightOf_of_mem hG'_valid hm
  have hwt_zy : edgeWeightOf G'.2.2 z y = boolWeight pos := by
    rw [edgeWeightOf_comm]
    have hm : (y, z, pos) ∈ G'.2.2 := by
      dsimp only [G']; rw [hmk2]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact edgeWeightOf_of_mem hG'_valid hm
  have hpath_wt : pathWeight G.2.2 pOther % 4 =
      (edgeWeightOf G'.2.2 x z + edgeWeightOf G'.2.2 z y) % 4 := by
    rw [hwt_xz, hwt_zy]; dsimp only [pos]
    by_cases h0 : pathWeight G.2.2 pOther % 4 = 0
    · simp [h0]
    · have h2 : pathWeight G.2.2 pOther % 4 = 2 := by omega
      simp [h2]
  have hpO_int' : ∀ w ∈ pOther.tail.dropLast, w ∉ G'.1 := fun w hw hwG' => by
    rcases List.mem_cons.mp hwG' with rfl | hwVi
    · exact hz_not_G (hpO.2.2.2.1 z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)))
    · exact hpO_int w hw hwVi
  refine ⟨hG'_dens, by simp only [G', List.length_cons]; omega,
    by simp [G', color'], hE_le,
    (hG.1.2.1 x hx_G).le.trans (Nat.le_succ _),
    (hG.1.2.1 y hy_G).le.trans (Nat.le_succ _), Nat.le_succ _,
    List.Nodup.length_le_of_subset hpO.1 hpO.2.2.2.1,
    fun w hw => (hG.1.2.1 w (hpO.2.2.2.1 w hw)).le.trans (Nat.le_succ _),
    fun c hc => ?_⟩
  obtain ⟨hlsc, hlw⟩ := liftStep_subdiv_spec hG.1 hG'_valid hxy_lt.ne hxz_lt.ne'
    hyz_lt.ne' (fun w hw hwz => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd rfl hwz
      · exact hVi_sub w hw)
    hz_nbrs hedges_other hpO hpO_len hpO_int' hpath_wt hc.1
  exact ⟨hlsc, (cycleWeight_even hG.1 hlsc).1, by rw [hlw, hc.2.2]⟩

end Papers.arxiv_2503_17114
