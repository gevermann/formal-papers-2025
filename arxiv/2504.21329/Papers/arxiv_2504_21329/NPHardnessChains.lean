module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.NPHardnessForward
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone Chains, Column Paths, and 1D Order Helpers for `rgcn_implies_ola` (Section 4.2)

Provides `ReebMonotoneChain`, its globally continuous clamped `x`-coordinate curve `xFun`, the
1D IVT crossing lemma `ReebMonotoneChain.exists_cross_of_swap`, explicit vertical column chains
`exists_colChain` in `rgcnMainReebGraph`, and 1D bundle-monotonicity / rank-bijection lemmas.

## Main definitions

* `ReebMonotoneChain`, `ReebMonotoneChain.xFun`, `rankEquiv`.

## Main results

* `ReebMonotoneChain.exists_cross_of_swap`: 1D IVT crossing criterion for vertex-disjoint chains.
* `exists_colChain`: vertical monotone chain along every column `(u, c)` of `rgcnMainReebGraph`.
* `strictMono_or_strictAnti_of_no_between`, `rankEquiv_lt_iff`: 1D order helpers.
-/

open Cslib.Complexity Set

namespace Papers.arxiv_2504_21329

public section

/-! ### Continuous Monotone Chains and 1D IVT Crossing Criterion -/

/-- A strictly upward-monotone chain of `m` edges (`m + 1` vertices) in a Reeb graph `R`. -/
structure ReebMonotoneChain {V : Type*} (R : ReebGraph V) (m : ℕ) where
  /-- Sequence of `m + 1` vertices along the chain. -/
  vert : Fin (m + 1) → V
  /-- Each consecutive pair is adjacent in `R`. -/
  adj : ∀ i : Fin m, R.graph.Adj (vert i.castSucc) (vert i.succ)
  /-- Vertex heights strictly increase along the chain. -/
  height_lt : ∀ i : Fin m, R.height (vert i.castSucc) < R.height (vert i.succ)

namespace ReebMonotoneChain

variable {V : Type*} {R : ReebGraph V}

/-- Globally continuous clamped `x`-coordinate curve for a single directed upward edge. -/
private noncomputable def edgeXExt (D : ReebDrawing R) {u v : V}
    (hadj : R.graph.Adj u v) (y : ℝ) : ℝ :=
  D.xEdge hadj (max (R.height u) (min (R.height v) y))

private theorem edgeXExt_continuous (D : ReebDrawing R) {u v : V}
    (hadj : R.graph.Adj u v) (hlt : R.height u < R.height v) :
    Continuous (edgeXExt D hadj) := by
  refine (D.xEdge_continuousOn hadj).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun y ↦ ?_
  rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, min_eq_left hlt.le, max_eq_right hlt.le]
  exact ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩

private theorem edgeXExt_of_le (D : ReebDrawing R) {u v : V}
    (hadj : R.graph.Adj u v) (hlt : R.height u < R.height v) {y : ℝ} (hy : y ≤ R.height u) :
    edgeXExt D hadj y = D.xPos u := by
  unfold edgeXExt
  rw [min_eq_right (le_trans hy hlt.le), max_eq_left hy, D.xEdge_left hadj]

private theorem edgeXExt_of_ge (D : ReebDrawing R) {u v : V}
    (hadj : R.graph.Adj u v) (hlt : R.height u < R.height v) {y : ℝ} (hy : R.height v ≤ y) :
    edgeXExt D hadj y = D.xPos v := by
  unfold edgeXExt
  rw [min_eq_left hy, max_eq_right hlt.le, D.xEdge_right hadj]

private theorem edgeXExt_of_mem (D : ReebDrawing R) {u v : V}
    (hadj : R.graph.Adj u v) {y : ℝ} (h1 : R.height u ≤ y) (h2 : y ≤ R.height v) :
    edgeXExt D hadj y = D.xEdge hadj y := by
  unfold edgeXExt
  rw [min_eq_right h2, max_eq_right h1]

/-- Initial prefix of length `m` of a chain of length `m + 1`. -/
def init {m : ℕ} (c : ReebMonotoneChain R (m + 1)) : ReebMonotoneChain R m where
  vert i := c.vert i.castSucc
  adj i := c.adj i.castSucc
  height_lt i := c.height_lt i.castSucc

/-- Strict monotonicity of vertex heights along a monotone chain. -/
theorem height_strictMono {m : ℕ} (c : ReebMonotoneChain R m) :
    StrictMono (fun i : Fin (m + 1) ↦ R.height (c.vert i)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ c.height_lt i

/-- Globally continuous clamped `x`-coordinate curve of a monotone chain in drawing `D`. -/
noncomputable def xFun (D : ReebDrawing R) : ∀ {m : ℕ}, ReebMonotoneChain R m → ℝ → ℝ
  | 0, c, _ => D.xPos (c.vert 0)
  | m + 1, c, y =>
      if y ≤ R.height (c.vert (Fin.last m).castSucc) then
        c.init.xFun D y
      else
        edgeXExt D (c.adj (Fin.last m)) y

theorem xFun_of_le_first (D : ReebDrawing R) : ∀ {m : ℕ} (c : ReebMonotoneChain R m) {y : ℝ},
    y ≤ R.height (c.vert 0) → c.xFun D y = D.xPos (c.vert 0)
  | 0, _, _, _ => rfl
  | m + 1, c, y, hy => by
      have h0 : R.height (c.vert 0) ≤ R.height (c.vert (Fin.last m).castSucc) :=
        c.height_strictMono.monotone (Fin.zero_le _)
      have hle : y ≤ R.height (c.vert (Fin.last m).castSucc) := le_trans hy h0
      simp only [xFun, hle, ↓reduceIte]
      exact xFun_of_le_first D c.init hy

theorem xFun_of_ge_last (D : ReebDrawing R) : ∀ {m : ℕ} (c : ReebMonotoneChain R m) {y : ℝ},
    R.height (c.vert (Fin.last m)) ≤ y → c.xFun D y = D.xPos (c.vert (Fin.last m))
  | 0, _, _, _ => rfl
  | m + 1, c, y, hy => by
      have hlt := c.height_lt (Fin.last m)
      have hgt : R.height (c.vert (Fin.last m).castSucc) < y := lt_of_lt_of_le hlt hy
      simp only [xFun, not_le.mpr hgt, ↓reduceIte]
      exact edgeXExt_of_ge D (c.adj (Fin.last m)) hlt hy

theorem xFun_continuous (D : ReebDrawing R) : ∀ {m : ℕ} (c : ReebMonotoneChain R m),
    Continuous (c.xFun D)
  | 0, _ => continuous_const
  | m + 1, c => by
      change Continuous (fun y ↦
        if y ≤ R.height (c.vert (Fin.last m).castSucc) then c.init.xFun D y
        else edgeXExt D (c.adj (Fin.last m)) y)
      refine Continuous.if_le (xFun_continuous D c.init)
        (edgeXExt_continuous D (c.adj (Fin.last m)) (c.height_lt (Fin.last m)))
        continuous_id continuous_const fun y hy ↦ ?_
      subst hy
      have h1 : c.init.xFun D (R.height (c.vert (Fin.last m).castSucc)) =
          D.xPos (c.vert (Fin.last m).castSucc) := xFun_of_ge_last D c.init le_rfl
      rw [h1, edgeXExt_of_le D (c.adj (Fin.last m)) (c.height_lt (Fin.last m)) le_rfl]

theorem xFun_at_vert (D : ReebDrawing R) : ∀ {m : ℕ} (c : ReebMonotoneChain R m) (j : Fin (m + 1)),
    c.xFun D (R.height (c.vert j)) = D.xPos (c.vert j)
  | 0, c, j => by fin_cases j; rfl
  | m + 1, c, j => by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact xFun_of_ge_last D c le_rfl
      · have hle : R.height (c.vert j'.castSucc) ≤ R.height (c.vert (Fin.last m).castSucc) :=
          c.height_strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j'))
        simp only [xFun, hle, ↓reduceIte]
        exact xFun_at_vert D c.init j'

/-- Every point `y` strictly between the endpoints of a chain is either a chain vertex height or
strictly inside one of its edges where `xFun` agrees with `D.xEdge`. -/
theorem xFun_mem_edge_or_vert (D : ReebDrawing R) : ∀ {m : ℕ} (c : ReebMonotoneChain R m) {y : ℝ},
    R.height (c.vert 0) < y → y < R.height (c.vert (Fin.last m)) →
    (∃ j : Fin (m + 1), y = R.height (c.vert j)) ∨
    (∃ i : Fin m, R.height (c.vert i.castSucc) < y ∧ y < R.height (c.vert i.succ) ∧
      c.xFun D y = D.xEdge (c.adj i) y)
  | 0, _, _, h1, h2 => absurd (lt_trans h1 h2) (lt_irrefl _)
  | m + 1, c, y, h1, h2 => by
      rcases lt_trichotomy y (R.height (c.vert (Fin.last m).castSucc)) with hlt | heq | hgt
      · rcases xFun_mem_edge_or_vert D c.init h1 hlt with ⟨j, rfl⟩ | ⟨i, hi1, hi2, hxi⟩
        · exact Or.inl ⟨j.castSucc, rfl⟩
        · refine Or.inr ⟨i.castSucc, hi1, hi2, ?_⟩
          simp only [xFun, hlt.le, ↓reduceIte]
          exact hxi
      · exact Or.inl ⟨(Fin.last m).castSucc, heq⟩
      · refine Or.inr ⟨Fin.last m, hgt, h2, ?_⟩
        simp only [xFun, not_le.mpr hgt, ↓reduceIte]
        exact edgeXExt_of_mem D (c.adj (Fin.last m)) hgt.le h2.le

/-- Any vertex `v` not on chain `c` with height strictly inside `(h (c 0), h (c last))` satisfies
`c.xFun D (R.height v) ≠ D.xPos v` whenever `R.height` is injective. -/
theorem xFun_ne_xPos_of_not_vert (D : ReebDrawing R) (hinj : Function.Injective R.height)
    {m : ℕ} (c : ReebMonotoneChain R m) {v : V} (hnot : ∀ j, c.vert j ≠ v)
    (h1 : R.height (c.vert 0) < R.height v) (h2 : R.height v < R.height (c.vert (Fin.last m))) :
    c.xFun D (R.height v) ≠ D.xPos v := by
  rcases c.xFun_mem_edge_or_vert D h1 h2 with ⟨j, hj⟩ | ⟨i, hi1, hi2, hxi⟩
  · exact absurd (hinj hj.symm) (hnot j)
  · rw [hxi]
    have hlt := c.height_lt i
    have hlo : R.lo (c.vert i.castSucc) (c.vert i.succ) < R.height v := by
      rw [ReebGraph.lo_eq_min, min_eq_left hlt.le]; exact hi1
    have hhi : R.height v < R.hi (c.vert i.castSucc) (c.vert i.succ) := by
      rw [ReebGraph.hi_eq_max, max_eq_right hlt.le]; exact hi2
    exact D.xEdge_ne_vertex (c.adj i) v hlo hhi

/-- **Master 1D IVT crossing lemma for vertex-disjoint monotone chains**: if `c₁` and `c₂` are
vertex-disjoint monotone chains in a height-injective Reeb graph and swap strict `x`-order between
`y₁ < y₂` inside their common height span, then an edge of `c₁` and an edge of `c₂` cross at some
`y* ∈ Ioo y₁ y₂`. -/
theorem exists_cross_of_swap (D : ReebDrawing R) (hinj : Function.Injective R.height)
    {m₁ m₂ : ℕ} (c₁ : ReebMonotoneChain R m₁) (c₂ : ReebMonotoneChain R m₂)
    (hdisj : ∀ i j, c₁.vert i ≠ c₂.vert j)
    {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hlo₁ : R.height (c₁.vert 0) ≤ y₁) (hhi₁ : y₂ ≤ R.height (c₁.vert (Fin.last m₁)))
    (hlo₂ : R.height (c₂.vert 0) ≤ y₁) (hhi₂ : y₂ ≤ R.height (c₂.vert (Fin.last m₂)))
    (hswap : (c₁.xFun D y₁ < c₂.xFun D y₁ ∧ c₂.xFun D y₂ < c₁.xFun D y₂) ∨
             (c₂.xFun D y₁ < c₁.xFun D y₁ ∧ c₁.xFun D y₂ < c₂.xFun D y₂)) :
    ∃ (i : Fin m₁) (j : Fin m₂) (y : ℝ), y ∈ Ioo y₁ y₂ ∧
      D.EdgeCrossesAt s(s(c₁.vert i.castSucc, c₁.vert i.succ),
        s(c₂.vert j.castSucc, c₂.vert j.succ)) y := by
  have hcont : ContinuousOn (fun y ↦ c₁.xFun D y - c₂.xFun D y) (Icc y₁ y₂) :=
    ((c₁.xFun_continuous D).sub (c₂.xFun_continuous D)).continuousOn
  have hzero : ∃ y ∈ Ioo y₁ y₂, c₁.xFun D y = c₂.xFun D y := by
    rcases hswap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, hym, hy0⟩ := intermediate_value_Icc hy.le hcont
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      have hy1 : y₁ < y := lt_of_le_of_ne hym.1 (by rintro rfl; linarith)
      have hy2 : y < y₂ := lt_of_le_of_ne hym.2 (by rintro rfl; linarith)
      exact ⟨y, ⟨hy1, hy2⟩, sub_eq_zero.mp hy0⟩
    · obtain ⟨y, hym, hy0⟩ := intermediate_value_Icc' hy.le hcont
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      have hy1 : y₁ < y := lt_of_le_of_ne hym.1 (by rintro rfl; linarith)
      have hy2 : y < y₂ := lt_of_le_of_ne hym.2 (by rintro rfl; linarith)
      exact ⟨y, ⟨hy1, hy2⟩, sub_eq_zero.mp hy0⟩
  obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := hzero
  have h1a : R.height (c₁.vert 0) < y := lt_of_le_of_lt hlo₁ hy1
  have h1b : y < R.height (c₁.vert (Fin.last m₁)) := lt_of_lt_of_le hy2 hhi₁
  have h2a : R.height (c₂.vert 0) < y := lt_of_le_of_lt hlo₂ hy1
  have h2b : y < R.height (c₂.vert (Fin.last m₂)) := lt_of_lt_of_le hy2 hhi₂
  rcases c₁.xFun_mem_edge_or_vert D h1a h1b with ⟨j₁, hj₁⟩ | ⟨i₁, hi1a, hi1b, hx₁⟩
  · subst hj₁
    rw [c₁.xFun_at_vert D j₁] at hxy
    exact absurd hxy.symm (c₂.xFun_ne_xPos_of_not_vert D hinj (fun j₂ h ↦ hdisj j₁ j₂ h.symm)
      h2a h2b)
  · rcases c₂.xFun_mem_edge_or_vert D h2a h2b with ⟨j₂, hj₂⟩ | ⟨i₂, hi2a, hi2b, hx₂⟩
    · subst hj₂
      rw [c₂.xFun_at_vert D j₂] at hxy
      exact absurd hxy (c₁.xFun_ne_xPos_of_not_vert D hinj (fun j₁ h ↦ hdisj j₁ j₂ h) h1a h1b)
    · refine ⟨i₁, i₂, y, ⟨hy1, hy2⟩, (D.edgeCrossesAt_mk_iff (c₁.adj i₁) (c₂.adj i₂) y).mpr ?_⟩
      have hne_e : s(c₁.vert i₁.castSucc, c₁.vert i₁.succ) ≠
          s(c₂.vert i₂.castSucc, c₂.vert i₂.succ) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hdisj i₁.castSucc i₂.castSucc h
        · exact hdisj i₁.castSucc i₂.succ h
      refine ⟨hne_e, ?_, ?_, ?_, ?_, by rw [← hx₁, ← hx₂, hxy]⟩
      · rw [ReebGraph.lo_eq_min, min_eq_left (c₁.height_lt i₁).le]; exact hi1a
      · rw [ReebGraph.hi_eq_max, max_eq_right (c₁.height_lt i₁).le]; exact hi1b
      · rw [ReebGraph.lo_eq_min, min_eq_left (c₂.height_lt i₂).le]; exact hi2a
      · rw [ReebGraph.hi_eq_max, max_eq_right (c₂.height_lt i₂).le]; exact hi2b

end ReebMonotoneChain

/-! ### Explicit Column Chains in `rgcnMainReebGraph` -/

/-- Helper: raw list of vertex IDs along column `(u, c)` inside a wall band (`isTop = false` for
bottom wall, `isTop = true` for top wall) for layers `0 .. m - 1`. -/
private def rgcnWallColList (n : ℕ) (isTop : Bool) (u c : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
      let f := if isTop then idTopWall n else idBotWall n
      let layer :=
        if c = 0 then [f r 1 u 0]
        else if c + 1 < rgcnC n then [f r 0 u c, f r 1 u c]
        else [f r 0 u c]
      rgcnWallColList n isTop u c r ++ layer

/-- Raw list of vertex IDs along column `(u, c)` from `idBotLeaf n u c` to `idTopLeaf n u c`. -/
private def rgcnColVertList (G : Cslib.Complexity.Graph) (u c : ℕ) : List ℕ :=
  let n := G.distinctVertices.length
  let W := rgcnW n
  let R := rgcnR n
  let mid :=
    if W ≤ c ∧ c < W + n ∧ graphAdjIdx G u (c - W) = true then [idPort n u (c - W)] else []
  [idBotLeaf n u c] ++ rgcnWallColList n false u c R ++ mid ++
    rgcnWallColList n true u c R ++ [idTopLeaf n u c]

/-- Self-contained consecutive-step relation along a list. -/
private def IsStepChain {α : Type*} (r : α → α → Prop) (l : List α) : Prop :=
  ∀ i (h : i + 1 < l.length), r l[i] l[i + 1]

private theorem isStepChain_singleton {α : Type*} (r : α → α → Prop) (a : α) :
    IsStepChain r [a] := fun _ h ↦ by simp at h

private theorem isStepChain_pair {α : Type*} {r : α → α → Prop} {a b : α} (h : r a b) :
    IsStepChain r [a, b] := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0; exact h

private theorem isStepChain_append_of_ends {α : Type*} {r : α → α → Prop}
    {l₁ l₂ : List α} {a b : α} (h₁ : IsStepChain r l₁) (h₂ : IsStepChain r l₂)
    (hl₁ : ∃ p, l₁ = p ++ [a]) (hl₂ : ∃ t, l₂ = b :: t) (hab : r a b) :
    IsStepChain r (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ i hlt
  · by_cases heq : i + 1 = l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      rcases hl₁ with ⟨p, hp⟩; rcases hl₂ with ⟨t, ht⟩
      have ha : l₁[i]'(by omega) = a := by
        have hlen : l₁.length = p.length + 1 := by rw [hp, List.length_append]; simp
        have hi_p : i = p.length := by omega
        subst hp; simp [hi_p]
      have hb : l₂[i + 1 - l₁.length]'(by omega) = b := by
        have h0 : i + 1 - l₁.length = 0 := by omega
        subst ht; simp [h0]
      rw [ha, hb]; exact hab
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      have hstep := h₂ (i - l₁.length) (by omega)
      simpa [hidx] using hstep

private theorem rgcnWallColList_props (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (isTop : Bool) {u c : ℕ}
    (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length) :
    ∀ m ≤ rgcnR G.distinctVertices.length, 1 ≤ m →
      let n := G.distinctVertices.length
      let l := rgcnWallColList n isTop u c m
      let botId : ℕ → ℕ := fun r ↦ if isTop then idTopWallBot n r u c else idBotWallBot n r u c
      let topId : ℕ → ℕ := fun r ↦ if isTop then idTopWallTop n r u c else idBotWallTop n r u c
      (∃ t, l = botId 0 :: t) ∧
      (∃ h, l = h ++ [topId (m - 1)]) ∧
      IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G) l ∧
      (∀ w ∈ l, w ∈ rgcnVertices G ∧ rgcnColIdx n w = (u, c)) ∧
      (∀ r < m, ∀ s < 2, ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC n)) →
        (if isTop then idTopWall n r s u c else idBotWall n r s u c) ∈ l) := by
  have ⟨_, _, hC4, _⟩ := rgcn_params_pos hn
  intro m hm hpos
  induction m with
  | zero => omega
  | succ r ih =>
    let f := if isTop then idTopWall G.distinctVertices.length else
      idBotWall G.distinctVertices.length
    let botId : ℕ → ℕ := fun r' ↦ if isTop then idTopWallBot G.distinctVertices.length r' u c
      else idBotWallBot G.distinctVertices.length r' u c
    let topId : ℕ → ℕ := fun r' ↦ if isTop then idTopWallTop G.distinctVertices.length r' u c
      else idBotWallTop G.distinctVertices.length r' u c
    let layer :=
      if c = 0 then [f r 1 u 0]
      else if c + 1 < rgcnC G.distinctVertices.length then [f r 0 u c, f r 1 u c]
      else [f r 0 u c]
    have hlayer_head : ∃ t, layer = botId r :: t := by
      dsimp only [layer, botId, f]
      cases isTop <;>
        simp only [Bool.false_eq_true, ↓reduceIte, idBotWallBot_eq, idTopWallBot_eq] <;>
        split_ifs <;> exact ⟨_, rfl⟩
    have hlayer_last : ∃ h, layer = h ++ [topId r] := by
      dsimp only [layer, topId, f]
      cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte, idBotWallTop_eq, idTopWallTop_eq]
      · by_cases hc0 : c = 0
        · subst hc0; simp only [↓reduceIte, show 0 + 1 < rgcnC G.distinctVertices.length by omega]
          exact ⟨[], rfl⟩
        · by_cases hc1 : c + 1 < rgcnC G.distinctVertices.length
          · simp only [hc0, hc1, ↓reduceIte]; exact ⟨[idBotWall G.distinctVertices.length r 0 u c],
              rfl⟩
          · simp only [hc0, hc1, ↓reduceIte]; exact ⟨[], rfl⟩
      · by_cases hc0 : c = 0
        · subst hc0; simp only [↓reduceIte, show 0 + 1 < rgcnC G.distinctVertices.length by omega]
          exact ⟨[], rfl⟩
        · by_cases hc1 : c + 1 < rgcnC G.distinctVertices.length
          · simp only [hc0, hc1, ↓reduceIte]; exact ⟨[idTopWall G.distinctVertices.length r 0 u c],
              rfl⟩
          · simp only [hc0, hc1, ↓reduceIte]; exact ⟨[], rfl⟩
    have hlayer_chain : IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G) layer := by
      dsimp only [layer]
      split_ifs with hc0 hc1
      · exact isStepChain_singleton _ _
      · refine isStepChain_pair ?_
        dsimp only [f]
        rw [rgcnEdges_mem_iff]
        cases isTop
        · right; left
          exact ⟨r, by omega, u, hu, c, hc, Or.inl ⟨by omega, hc1, rfl, rfl⟩⟩
        · right; right; right; right; right; left
          exact ⟨r, by omega, u, hu, c, hc, Or.inl ⟨by omega, hc1, rfl, rfl⟩⟩
      · exact isStepChain_singleton _ _
    have hlayer_mem : ∀ w ∈ layer, w ∈ rgcnVertices G ∧
        rgcnColIdx G.distinctVertices.length w = (u, c) := by
      intro w hw
      dsimp only [layer, f] at hw
      cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · split_ifs at hw with hc0 hc1
        · subst hc0; simp only [List.mem_singleton] at hw; subst hw
          exact ⟨idBotWall_mem_rgcnVertices G (by omega) (by omega) hu hc
            (Or.inr ⟨rfl, by omega⟩), rgcnColIdx_idBotWall (by omega) (by omega) hu hc⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨idBotWall_mem_rgcnVertices G (by omega) (by omega) hu hc
              (Or.inl ⟨rfl, by omega⟩), rgcnColIdx_idBotWall (by omega) (by omega) hu hc⟩
          · exact ⟨idBotWall_mem_rgcnVertices G (by omega) (by omega) hu hc
              (Or.inr ⟨rfl, hc1⟩), rgcnColIdx_idBotWall (by omega) (by omega) hu hc⟩
        · simp only [List.mem_singleton] at hw; subst hw
          exact ⟨idBotWall_mem_rgcnVertices G (by omega) (by omega) hu hc
            (Or.inl ⟨rfl, by omega⟩), rgcnColIdx_idBotWall (by omega) (by omega) hu hc⟩
      · split_ifs at hw with hc0 hc1
        · subst hc0; simp only [List.mem_singleton] at hw; subst hw
          exact ⟨idTopWall_mem_rgcnVertices G (by omega) (by omega) hu hc
            (Or.inr ⟨rfl, by omega⟩), rgcnColIdx_idTopWall (by omega) (by omega) hu hc⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨idTopWall_mem_rgcnVertices G (by omega) (by omega) hu hc
              (Or.inl ⟨rfl, by omega⟩), rgcnColIdx_idTopWall (by omega) (by omega) hu hc⟩
          · exact ⟨idTopWall_mem_rgcnVertices G (by omega) (by omega) hu hc
              (Or.inr ⟨rfl, hc1⟩), rgcnColIdx_idTopWall (by omega) (by omega) hu hc⟩
        · simp only [List.mem_singleton] at hw; subst hw
          exact ⟨idTopWall_mem_rgcnVertices G (by omega) (by omega) hu hc
            (Or.inl ⟨rfl, by omega⟩), rgcnColIdx_idTopWall (by omega) (by omega) hu hc⟩
    have hlayer_has : ∀ s < 2,
        ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) →
        (if isTop then idTopWall G.distinctVertices.length r s u c
          else idBotWall G.distinctVertices.length r s u c) ∈ layer := by
      intro s hs hact
      cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte, layer, f]
      · rcases hact with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
        · split_ifs with h0 h1 <;> [omega; simp; simp]
        · by_cases h0 : c = 0
          · subst h0; simp
          · simp [h0, hc1]
      · rcases hact with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
        · split_ifs with h0 h1 <;> [omega; simp; simp]
        · by_cases h0 : c = 0
          · subst h0; simp
          · simp [h0, hc1]
    cases r with
    | zero =>
      change (∃ t, [] ++ layer = botId 0 :: t) ∧ (∃ h, [] ++ layer = h ++ [topId 0]) ∧
        IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G) ([] ++ layer) ∧
        (∀ w ∈ [] ++ layer, w ∈ rgcnVertices G ∧
          rgcnColIdx G.distinctVertices.length w = (u, c)) ∧
        (∀ r' < 1, ∀ s < 2,
          ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) →
          (if isTop then idTopWall G.distinctVertices.length r' s u c
            else idBotWall G.distinctVertices.length r' s u c) ∈ [] ++ layer)
      simp only [List.nil_append]
      refine ⟨hlayer_head, hlayer_last, hlayer_chain, hlayer_mem, fun r' hr' s hs hact ↦ ?_⟩
      have hr0 : r' = 0 := by omega
      subst hr0; exact hlayer_has s hs hact
    | succ r0 =>
      obtain ⟨⟨t0, ht0⟩, ⟨h0, hh0⟩, hch0, hmem0, hhas0⟩ := ih (by omega) (by omega)
      have hstep_edge : (topId r0, botId (r0 + 1)) ∈ rgcnEdges G := by
        rw [rgcnEdges_mem_iff]
        dsimp only [topId, botId]
        cases isTop
        · right; right; left; exact ⟨r0, by omega, u, hu, c, hc, rfl, rfl⟩
        · right; right; right; right; right; right; left
          exact ⟨r0, by omega, u, hu, c, hc, rfl, rfl⟩
      have hch_app : IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G)
          (rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ layer) :=
        isStepChain_append_of_ends hch0 hlayer_chain ⟨h0, hh0⟩ hlayer_head hstep_edge
      refine ⟨?_, ?_, hch_app, ?_, ?_⟩
      · exact ⟨t0 ++ layer, by
          change rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ layer = _
          rw [ht0]; rfl⟩
      · rcases hlayer_last with ⟨hl, hhl⟩
        exact ⟨rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ hl, by
          change rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ layer = _
          rw [hhl, List.append_assoc]; rfl⟩
      · intro w hw
        change w ∈ rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ layer at hw
        rw [List.mem_append] at hw
        rcases hw with hw | hw
        · exact hmem0 w hw
        · exact hlayer_mem w hw
      · intro r' hr' s hs hact
        change (if isTop then idTopWall G.distinctVertices.length r' s u c
          else idBotWall G.distinctVertices.length r' s u c) ∈
          rgcnWallColList G.distinctVertices.length isTop u c (r0 + 1) ++ layer
        rw [List.mem_append]
        rcases eq_or_lt_of_le (show r' ≤ r0 + 1 by omega) with rfl | hlt
        · exact Or.inr (hlayer_has s hs hact)
        · exact Or.inl (hhas0 r' hlt s hs hact)

/-- Existence and full properties of the vertical monotone chain along column `(u, c)` in
`rgcnMainReebGraph G k`. -/
theorem exists_colChain (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (k : ℕ)
    {u c : ℕ} (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length) :
    ∃ (m : ℕ) (ch : ReebMonotoneChain (rgcnMainReebGraph G k) m),
      (ch.vert 0).val = idBotLeaf G.distinctVertices.length u c ∧
      (ch.vert (Fin.last m)).val = idTopLeaf G.distinctVertices.length u c ∧
      (∀ j : Fin (m + 1), rgcnColIdx G.distinctVertices.length (ch.vert j).val = (u, c)) ∧
      (∀ r < rgcnR G.distinctVertices.length, ∀ s < 2,
        ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) →
        ∃ j : Fin (m + 1), (ch.vert j).val = idBotWall G.distinctVertices.length r s u c) ∧
      (rgcnW G.distinctVertices.length ≤ c →
        c < rgcnW G.distinctVertices.length + G.distinctVertices.length →
        graphAdjIdx G u (c - rgcnW G.distinctVertices.length) = true →
        ∃ j : Fin (m + 1),
          (ch.vert j).val =
            idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length))
      := by
  have ⟨hW1, hWnC, hC4, hR1⟩ := rgcn_params_pos hn
  let n := G.distinctVertices.length
  let W := rgcnW n
  let C := rgcnC n
  let R := rgcnR n
  let l := rgcnColVertList G u c
  obtain ⟨hbh, hbl, hbch, hbmem, hbhas⟩ := rgcnWallColList_props G hn false hu hc R le_rfl hR1
  obtain ⟨hth, htl, htch, htmem, _⟩ := rgcnWallColList_props G hn true hu hc R le_rfl hR1
  simp only [Bool.false_eq_true, ↓reduceIte] at hbh hbl hbch hbmem hbhas hth htl htch htmem
  have hbot_edge : (idBotLeaf n u c, idBotWallBot n 0 u c) ∈ rgcnEdges G := by
    rw [rgcnEdges_mem_iff]; left; exact ⟨u, hu, c, hc, rfl, rfl⟩
  have htop_edge : (idTopWallTop n (R - 1) u c, idTopLeaf n u c) ∈ rgcnEdges G := by
    rw [rgcnEdges_mem_iff]; right; right; right; right; right; right; right
    exact ⟨u, hu, c, hc, rfl, rfl⟩
  let mid := if W ≤ c ∧ c < W + n ∧ graphAdjIdx G u (c - W) = true then
    [idPort n u (c - W)] else []
  have hbw_top_ch : IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G)
      (rgcnWallColList n false u c R ++ mid ++ rgcnWallColList n true u c R) := by
    by_cases hcond : W ≤ c ∧ c < W + n ∧ graphAdjIdx G u (c - W) = true
    · have hmid : mid = [idPort n u (c - W)] := by simp [mid, hcond]
      rw [hmid]
      have he1 : (idBotWallTop n (R - 1) u c, idPort n u (c - W)) ∈ rgcnEdges G := by
        rw [rgcnEdges_mem_iff]; right; right; right; left
        exact ⟨u, hu, c, hc, Or.inl ⟨hcond.1, hcond.2.1, hcond.2.2, Or.inl ⟨rfl, rfl⟩⟩⟩
      have he2 : (idPort n u (c - W), idTopWallBot n 0 u c) ∈ rgcnEdges G := by
        rw [rgcnEdges_mem_iff]; right; right; right; left
        exact ⟨u, hu, c, hc, Or.inl ⟨hcond.1, hcond.2.1, hcond.2.2, Or.inr ⟨rfl, rfl⟩⟩⟩
      have h1 := isStepChain_append_of_ends hbch (isStepChain_singleton _ _) hbl ⟨[], rfl⟩ he1
      exact isStepChain_append_of_ends h1 htch ⟨rgcnWallColList n false u c R, rfl⟩ hth he2
    · have hmid : mid = [] := by simp [mid, hcond]
      rw [hmid, List.append_nil]
      have he : (idBotWallTop n (R - 1) u c, idTopWallBot n 0 u c) ∈ rgcnEdges G := by
        rw [rgcnEdges_mem_iff]; right; right; right; left
        exact ⟨u, hu, c, hc, Or.inr ⟨hcond, rfl, rfl⟩⟩
      exact isStepChain_append_of_ends hbch htch hbl hth he
  have h1_ch : IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G)
      ([idBotLeaf n u c] ++ (rgcnWallColList n false u c R ++ mid ++
        rgcnWallColList n true u c R)) := by
    rcases hbh with ⟨tb, htb⟩
    refine isStepChain_append_of_ends (isStepChain_singleton _ _) hbw_top_ch ⟨[], rfl⟩
      ⟨tb ++ mid ++ rgcnWallColList n true u c R, ?_⟩ hbot_edge
    rw [htb]; simp only [List.cons_append, List.append_assoc]; rfl
  have hl_eq : l = ([idBotLeaf n u c] ++ (rgcnWallColList n false u c R ++ mid ++
      rgcnWallColList n true u c R)) ++ [idTopLeaf n u c] := by
    dsimp only [l, rgcnColVertList, mid, n, W, R]; simp only [List.append_assoc]
  have hl_ch : IsStepChain (fun a b ↦ (a, b) ∈ rgcnEdges G) l := by
    rw [hl_eq]
    rcases htl with ⟨ht', hht'⟩
    refine isStepChain_append_of_ends h1_ch (isStepChain_singleton _ _)
      ⟨[idBotLeaf n u c] ++ (rgcnWallColList n false u c R ++ mid ++ ht'), ?_⟩ ⟨[], rfl⟩ htop_edge
    rw [hht']; simp only [List.append_assoc]; rfl
  have hl_mem : ∀ w ∈ l, w ∈ rgcnVertices G ∧ rgcnColIdx n w = (u, c) := by
    intro w hw
    simp only [l, rgcnColVertList, List.mem_append, List.mem_singleton] at hw
    rcases hw with (((rfl | hw) | hw) | hw) | rfl
    · exact ⟨idBotLeaf_mem_rgcnVertices G hu hc, rgcnColIdx_idBotLeaf hu hc⟩
    · exact hbmem w hw
    · split_ifs at hw with hcond
      · simp only [List.mem_singleton] at hw; subst hw
        have hne : u ≠ c - rgcnW G.distinctVertices.length := by
          exact graphAdjIdx_ne_of_eq_true hcond.2.2
        refine ⟨idPort_mem_rgcnVertices G hu (by omega) hcond.2.2, ?_⟩
        rw [rgcnColIdx_idPort hu (by omega) hne]; exact Prod.ext rfl (by omega)
      · simp at hw
    · exact htmem w hw
    · exact ⟨idTopLeaf_mem_rgcnVertices G hu hc, rgcnColIdx_idTopLeaf hc⟩
  have hl_len : 1 ≤ l.length := by rw [hl_eq]; simp
  set m := l.length - 1
  have hm1 : m + 1 = l.length := by omega
  let vert : Fin (m + 1) → {w // w ∈ (rgcnMainInstance G k).graph.vertices} :=
    fun j ↦ ⟨l[j.val]'(by omega), (hl_mem _ (List.getElem_mem (by omega))).1⟩
  have hstep : ∀ i : Fin m, (l[i.val]'(by omega), l[i.val + 1]'(by omega)) ∈ rgcnEdges G :=
    fun i ↦ hl_ch i.val (by omega)
  let ch : ReebMonotoneChain (rgcnMainReebGraph G k) m :=
    { vert := vert
      adj := fun i ↦ by
        have he := hstep i
        have hlt := (rgcnEdges_lt_and_mem hn he).1
        change (rgcnMainInstance G k).graph.induced.Adj (vert i.castSucc) (vert i.succ)
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨by dsimp [vert]; omega, Or.inl he⟩
      height_lt := fun i ↦ by
        have he := hstep i
        have hlt := (rgcnEdges_lt_and_mem hn he).1
        change (rgcnMainInstance G k).toHeight (vert i.castSucc) <
          (rgcnMainInstance G k).toHeight (vert i.succ)
        rw [rgcnMain_toHeight, rgcnMain_toHeight]
        exact_mod_cast hlt }
  refine ⟨m, ch, ?_, ?_, ?_, ?_, ?_⟩
  · change l[0]'(by omega) = idBotLeaf n u c
    simp only [hl_eq, List.cons_append, List.nil_append, List.getElem_cons_zero]
  · change l[m]'(by omega) = idTopLeaf n u c
    have hlast : l[m]'(by omega) = l.getLast (by intro h; rw [h] at hl_len; simp at hl_len) := by
      rw [List.getLast_eq_getElem]
    rw [hlast]
    simp only [hl_eq, List.getLast_append_singleton]
  · intro j; exact (hl_mem _ (List.getElem_mem (by omega))).2
  · intro r hr s hs hact
    have hmem_l : idBotWall n r s u c ∈ l := by
      rw [hl_eq]; simp only [List.mem_append]
      left; right; left; left; exact hbhas r hr s hs hact
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_l
    exact ⟨⟨idx, by omega⟩, hget⟩
  · intro hWc hcWn hadj
    have hmem_l : idPort n u (c - W) ∈ l := by
      rw [hl_eq]; simp only [List.mem_append]
      left; right; left; right
      dsimp only [mid, W, n]
      simp only [hWc, hcWn, hadj, and_self, ↓reduceIte, List.mem_singleton]
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_l
    exact ⟨⟨idx, by omega⟩, hget⟩

/-! ### Pure 1D Order Combinatorics for Rung-Blocked Bundles -/

/-- If `f : Fin C → ℝ` is injective and no third point of `f` lies strictly between `f c` and
`f (c + 1)`, then `f` is either `StrictMono` or `StrictAnti`. -/
theorem strictMono_or_strictAnti_of_no_between {C : ℕ} (hC : 2 ≤ C) (f : Fin C → ℝ)
    (hinj : Function.Injective f)
    (hno : ∀ c : ℕ, ∀ hc : c + 1 < C, ∀ d : Fin C, d.val ≠ c → d.val ≠ c + 1 →
      ¬ (min (f ⟨c, by omega⟩) (f ⟨c + 1, hc⟩) < f d ∧
         f d < max (f ⟨c, by omega⟩) (f ⟨c + 1, hc⟩))) :
    StrictMono f ∨ StrictAnti f := by
  have hne01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01
  · left
    suffices hstep : ∀ c : ℕ, ∀ hc : c + 1 < C, f ⟨c, by omega⟩ < f ⟨c + 1, hc⟩ by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      have hgo : ∀ d (b : Fin C), b.val = a.val + 1 + d → f a < f b := by
        intro d
        induction d with
        | zero =>
          intro b hb
          have : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
          rw [this]; exact hstep a.val (by omega)
        | succ d ih =>
          intro b hb
          have h1 : f a < f ⟨a.val + 1 + d, by omega⟩ := ih ⟨a.val + 1 + d, by omega⟩ rfl
          have : b = ⟨a.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
          rw [this]; exact lt_trans h1 (hstep (a.val + 1 + d) (by omega))
      exact hgo d b (by omega)
    intro c hc
    induction c with
    | zero => exact hlt01
    | succ c ih =>
      have hprev := ih (by omega)
      have hne : f ⟨c + 1, by omega⟩ ≠ f ⟨c + 2, hc⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso
        have hne02 : f ⟨c, by omega⟩ ≠ f ⟨c + 2, hc⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        rcases lt_or_gt_of_ne hne02 with h02 | h20
        · exact hno c (by omega) ⟨c + 2, hc⟩ (by dsimp; omega) (by dsimp; omega)
            ⟨by rw [min_eq_left hprev.le]; exact h02, by rw [max_eq_right hprev.le]; exact hgt⟩
        · exact hno (c + 1) hc ⟨c, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            ⟨by rw [min_eq_right hgt.le]; exact h20, by rw [max_eq_left hgt.le]; exact hprev⟩
  · right
    suffices hstep : ∀ c : ℕ, ∀ hc : c + 1 < C, f ⟨c + 1, hc⟩ < f ⟨c, by omega⟩ by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      have hgo : ∀ d (b : Fin C), b.val = a.val + 1 + d → f b < f a := by
        intro d
        induction d with
        | zero =>
          intro b hb
          have : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
          rw [this]; exact hstep a.val (by omega)
        | succ d ih =>
          intro b hb
          have h1 : f ⟨a.val + 1 + d, by omega⟩ < f a := ih ⟨a.val + 1 + d, by omega⟩ rfl
          have : b = ⟨a.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
          rw [this]; exact lt_trans (hstep (a.val + 1 + d) (by omega)) h1
      exact hgo d b (by omega)
    intro c hc
    induction c with
    | zero => exact hgt01
    | succ c ih =>
      have hprev := ih (by omega)
      have hne : f ⟨c + 1, by omega⟩ ≠ f ⟨c + 2, hc⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exfalso
        have hne02 : f ⟨c, by omega⟩ ≠ f ⟨c + 2, hc⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        rcases lt_or_gt_of_ne hne02 with h02 | h20
        · exact hno (c + 1) hc ⟨c, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            ⟨by rw [min_eq_left hlt.le]; exact hprev, by rw [max_eq_right hlt.le]; exact h02⟩
        · exact hno c (by omega) ⟨c + 2, hc⟩ (by dsimp; omega) (by dsimp; omega)
            ⟨by rw [min_eq_right hprev.le]; exact hlt, by rw [max_eq_left hprev.le]; exact h20⟩
      · exact hgt

/-- Rank bijection `Fin n ≃ Fin n` induced by an injective function `x : Fin n → ℝ`:
`(rankEquiv x hinj u).val < (rankEquiv x hinj v).val ↔ x u < x v`. -/
noncomputable def rankEquiv {n : ℕ} (x : Fin n → ℝ) (hinj : Function.Injective x) :
    Fin n ≃ Fin n := by
  classical
  let r : Fin n → Fin n := fun u ↦
    ⟨(Finset.univ.filter fun w : Fin n ↦ x w < x u).card, by
      have hss : (Finset.univ.filter fun w : Fin n ↦ x w < x u) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨u, Finset.mem_univ u, by simp⟩
      simpa using Finset.card_lt_card hss⟩
  have hmono : ∀ u v : Fin n, x u < x v → (r u).val < (r v).val := by
    intro u v huv
    dsimp only [r]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [huv], by simp⟩
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact lt_trans hw huv
  have hr_inj : Function.Injective r := by
    intro u v heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (hinj h)) with hlt | hgt
    · exact absurd (congrArg Fin.val heq) (hmono u v hlt).ne
    · exact absurd (congrArg Fin.val heq) (hmono v u hgt).ne'
  exact Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr_inj)

theorem rankEquiv_lt_iff {n : ℕ} (x : Fin n → ℝ) (hinj : Function.Injective x)
    (u v : Fin n) : (rankEquiv x hinj u).val < (rankEquiv x hinj v).val ↔ x u < x v := by
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : u = v := hinj heq.symm
      subst this; omega
    · have hback : (rankEquiv x hinj v).val < (rankEquiv x hinj u).val := by
        classical
        change (Finset.univ.filter fun w : Fin n ↦ x w < x v).card <
          (Finset.univ.filter fun w : Fin n ↦ x w < x u).card
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, by simp [hgt], by simp⟩
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact lt_trans hw hgt
      omega
  · intro hlt
    classical
    change (Finset.univ.filter fun w : Fin n ↦ x w < x u).card <
      (Finset.univ.filter fun w : Fin n ↦ x w < x v).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [hlt], by simp⟩
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact lt_trans hw hlt

end

end Papers.arxiv_2504_21329
