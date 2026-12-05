module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.PersArenaRAM
public import Papers.arxiv_2502_17600.RangeTreeFlat

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Orthogonal Range Reporting: Layout, Stack Invariants, and Code (`arXiv:2502.17600`, Section 4)

This module provides the static memory layout (`FlatRRAt`, `BoxAt`, `RRLayoutAt`,
`exists_rrLayout`), semantic 3-kind stack frames (`RRFrame`, `RRFrameAt`, `RRStackAt`), coordinate
bounds (`AllCoordsLt`, `FrameCoordsLt`), and Real-RAM query programs (`rrSetPartialCode`,
`rrStepKind0Code`, `rrStepKind1Code`, `rrStepKind2Code`, `rangeReportCode`) for the orthogonal
range-reporting engine proved in `RangeReportingSteps` and `RangeReporting`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Static Real-RAM layout `FlatRRAt`, `RRLayoutAt`, and `exists_rrLayout` -/

/-- Canonical indexed point list `[(pts[0], 0), …, (pts[n-1], n-1)]`. -/
@[expose] def indexedPts {d : ℕ} (pts : List (Point d)) : List (Point d × ℕ) :=
  (List.finRange pts.length).map fun i ↦ (pts[i.val]'i.isLt, i.val)

theorem indexedPts_length {d : ℕ} (pts : List (Point d)) :
    (indexedPts pts).length = pts.length := by
  simp [indexedPts]

theorem mem_indexedPts {d : ℕ} {pts : List (Point d)} {x : Point d × ℕ} :
    x ∈ indexedPts pts ↔ ∃ h : x.2 < pts.length, pts[x.2]'h = x.1 := by
  rcases x with ⟨p, idx⟩
  simp only [indexedPts, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hp, rfl⟩; exact ⟨i.isLt, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨idx, h⟩, hp, rfl⟩

theorem indexedPts_map_snd_nodup {d : ℕ} (pts : List (Point d)) :
    ((indexedPts pts).map Prod.snd).Nodup := by
  rw [indexedPts, List.map_map]
  exact (List.nodup_finRange pts.length).map (fun _ _ h ↦ Fin.ext h)

/-- Encoding of a single `FlatRRNode` into 8 Real-RAM words (`o ∈ 0..7`) with `auxBase` resolved.
-/
@[expose] def encodeRRNode (auxBase : ℕ) (nd : FlatRRNode) (o : ℕ) : realRAM.Value :=
  if o = 0 then .inl nd.coord
  else if o = 1 then .inr nd.mn
  else if o = 2 then .inr nd.mx
  else if o = 3 then .inl nd.deg
  else if o = 4 then .inl (auxBase + nd.chOff)
  else if o = 5 then .inl (if nd.isLast then 1 else 0)
  else if o = 6 then .inl (if nd.isLast then auxBase + nd.aux1 else nd.aux1)
  else .inl nd.aux2

/-- Memory predicate stating that `fl : FlatRR` is stored faithfully at `(nodesBase, auxBase)`. -/
@[expose] def FlatRRAt (mem : ℕ → realRAM.Value) (nodesBase auxBase : ℕ) (fl : FlatRR) : Prop :=
  (∀ p (hp : p < fl.nodes.length),
    let nd := fl.nodes[p]'hp
    mem (nodesBase + 8 * p) = .inl nd.coord ∧
    mem (nodesBase + 8 * p + 1) = .inr nd.mn ∧
    mem (nodesBase + 8 * p + 2) = .inr nd.mx ∧
    mem (nodesBase + 8 * p + 3) = .inl nd.deg ∧
    mem (nodesBase + 8 * p + 4) = .inl (auxBase + nd.chOff) ∧
    mem (nodesBase + 8 * p + 5) = .inl (if nd.isLast then 1 else 0) ∧
    mem (nodesBase + 8 * p + 6) = .inl (if nd.isLast then auxBase + nd.aux1 else nd.aux1) ∧
    mem (nodesBase + 8 * p + 7) = .inl nd.aux2) ∧
  (∀ i (hi : i < fl.aux.length), mem (auxBase + i) = .inl (fl.aux[i]'hi))

/-- Memory predicate stating that query box `B : Box d` is stored at `[boxBase, boxBase + 2 * d)`.
-/
@[expose] def BoxAt {d : ℕ} (mem : ℕ → realRAM.Value) (boxBase : ℕ) (B : Box d) : Prop :=
  ∀ c : Fin d,
    mem (boxBase + 2 * c.val) = .inr (B c).1 ∧
    mem (boxBase + 2 * c.val + 1) = .inr (B c).2

/-- Composable static Real-RAM layout predicate for orthogonal range reporting on `pts` with
parameter `ε > 0`, occupying addresses within `[rrBase, rrEnd)`. -/
@[expose] def RRLayoutAt {d : ℕ} (mem : ℕ → realRAM.Value) (rrBase rrEnd : ℕ)
    (pts : List (Point d)) (ε : ℝ) : Prop :=
  rrBase + 3 ≤ rrEnd ∧
  ((pts = [] ∧ mem rrBase = .inl 0) ∨
   (pts ≠ [] ∧
    ∃ (rootIdx nodesBase auxBase : ℕ) (fl : FlatRR) (rootT : RTree d),
      mem rrBase = .inl 1 ∧
      mem (rrBase + 1) = .inl rootIdx ∧
      mem (rrBase + 2) = .inl nodesBase ∧
      nodesBase + 8 * fl.nodes.length ≤ rrEnd ∧
      auxBase + fl.aux.length ≤ rrEnd ∧
      FlatRRAt mem nodesBase auxBase fl ∧
      FlatMatches fl rootIdx rootT ∧
      RTreeWF (rrBranch pts.length (rrHeight d ε)) (rrHeight d ε) d (rrHeight d ε) rootT ∧
      rootT.pts.Perm (indexedPts pts)))

/-- **Composable placement theorem**: any point list `pts : List (Point d)` admits a static
Real-RAM range-reporting structure at arbitrary `rrBase` using at most
`10 * (rrHeight d ε + 2) ^ d * pts.length + 3` words and preserving memory outside
`[rrBase, rrBase + rrSize)`. -/
theorem exists_rrLayout {d : ℕ} (hd : 0 < d) (pts : List (Point d)) (ε : ℝ)
    (rrBase : ℕ) (mem₀ : ℕ → realRAM.Value) :
    ∃ (mem : ℕ → realRAM.Value) (rrSize : ℕ),
      rrSize ≤ 10 * (rrHeight d ε + 2) ^ d * pts.length + 3 ∧
      (∀ addr, addr < rrBase ∨ rrBase + rrSize ≤ addr → mem addr = mem₀ addr) ∧
      RRLayoutAt mem rrBase (rrBase + rrSize) pts ε := by
  by_cases hnil : pts = []
  · let mem : ℕ → realRAM.Value := fun addr ↦ if addr = rrBase then .inl 0 else mem₀ addr
    refine ⟨mem, 3, by simp [hnil], fun addr hout ↦ ?_, by omega, Or.inl ⟨hnil, by simp [mem]⟩⟩
    dsimp only [mem]; rw [ite_eq_right (by omega)]
  · set h := rrHeight d ε
    set b := rrBranch pts.length h
    have hh : 1 ≤ h := rrHeight_pos d ε
    have hb : 0 < b := lt_of_lt_of_le (by norm_num) (rrBranch_ge_two pts.length h)
    set ips := indexedPts pts
    have hips_ne : ips ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [indexedPts_length] at this
      exact hnil (List.eq_nil_of_length_eq_zero this)
    have hips_len : ips.length ≤ b ^ h := by
      rw [indexedPts_length]; exact le_rrBranch_pow hh
    set rootT := buildRTree b h hb d hd le_rfl ips
    have hbuilt := buildRTree_wf hb d hd le_rfl ips hips_ne hips_len
    set ser := serializeRTree ⟨[], []⟩ rootT
    set fl := ser.1
    set rootIdx := ser.2
    have hser := serializeRTree_spec rootT ⟨[], []⟩
    have hnl : fl.nodes.length = rootT.nodeCount := by simpa [fl, ser] using hser.2.2.1
    have hal : fl.aux.length = rootT.auxWords := by simpa [fl, ser] using hser.2.2.2.1
    have hwords_le : 8 * fl.nodes.length + fl.aux.length ≤ 10 * (h + 2) ^ d * pts.length := by
      have hw := rootT.totalWords_le hbuilt.2
      rw [hbuilt.1.length_eq, indexedPts_length] at hw
      have hpow : (h + 2) ^ d = (h + 2) * (h + 2) ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd1, pow_succ, mul_comm]
      have hsub : 8 * fl.nodes.length + fl.aux.length = rootT.totalWords := by
        rw [RTree.totalWords_eq, hnl, hal]
      rw [hsub]
      have hge : 1 ≤ (h + 2) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    let nodesBase := rrBase + 3
    let auxBase := nodesBase + 8 * fl.nodes.length
    let rrSize := 3 + 8 * fl.nodes.length + fl.aux.length
    let mem : ℕ → realRAM.Value := fun addr ↦
      if addr = rrBase then .inl 1
      else if addr = rrBase + 1 then .inl rootIdx
      else if addr = rrBase + 2 then .inl nodesBase
      else if hnd : nodesBase ≤ addr ∧ addr < nodesBase + 8 * fl.nodes.length then
        let p := (addr - nodesBase) / 8
        let o := (addr - nodesBase) % 8
        encodeRRNode auxBase (fl.nodes[p]'(by omega)) o
      else if hax : auxBase ≤ addr ∧ addr < auxBase + fl.aux.length then
        .inl (fl.aux[addr - auxBase]'(by omega))
      else mem₀ addr
    refine ⟨mem, rrSize, by dsimp only [rrSize]; omega, fun addr hout ↦ ?_, by omega,
      Or.inr ⟨hnil, rootIdx, nodesBase, auxBase, fl, rootT, ?_, ?_, ?_, by omega, by omega,
        ⟨?_, ?_⟩, hser.2.2.2.2, hbuilt.2, hbuilt.1⟩⟩
    · dsimp only [mem]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
    · dsimp only [mem]; rw [ite_eq_left rfl]
    · dsimp only [mem]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    · dsimp only [mem]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · intro p hp
      have hcell : ∀ o < 8,
          mem (nodesBase + 8 * p + o) = encodeRRNode auxBase (fl.nodes[p]'hp) o := fun o ho ↦ by
        dsimp only [mem]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_left ⟨by omega, by omega⟩]
        have hsub : nodesBase + 8 * p + o - nodesBase = o + 8 * p := by omega
        have hdiv : (o + 8 * p) / 8 = p := by omega
        have hmod : (o + 8 * p) % 8 = o := by omega
        simp only [hsub, hdiv, hmod]
      refine ⟨by simpa [encodeRRNode] using hcell 0 (by omega),
        by simpa [encodeRRNode] using hcell 1 (by omega),
        by simpa [encodeRRNode] using hcell 2 (by omega),
        by simpa [encodeRRNode] using hcell 3 (by omega),
        by simpa [encodeRRNode] using hcell 4 (by omega),
        by simpa [encodeRRNode] using hcell 5 (by omega),
        by simpa [encodeRRNode] using hcell 6 (by omega),
        by simpa [encodeRRNode] using hcell 7 (by omega)⟩
    · intro i hi
      dsimp only [mem]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      simp

/-! ### Part 2: Semantic stack frames, coordinate bounds, and memory preservation -/

/-- Semantic stack frame for the 3-kind iterative range-reporting machine. -/
inductive RRFrame (d : ℕ) where
  | visit (t : RTree d) (idx : ℕ)
  | reportIds (ids : List ℕ) (curAddr : ℕ)
  | pushChildren (chs : List (RTree d)) (curAddr : ℕ)

/-- Exact list of point IDs yet to be emitted by a single frame. -/
@[expose] noncomputable def RRFrame.report {d : ℕ} (B : Box d) : RRFrame d → List ℕ
  | .visit t _ => t.report B
  | .reportIds ids _ => ids
  | .pushChildren chs _ => chs.flatMap (RTree.report B)

@[simp] theorem RRFrame.report_visit {d : ℕ} (B : Box d) (t : RTree d) (idx : ℕ) :
    (RRFrame.visit t idx).report B = t.report B := rfl

@[simp] theorem RRFrame.report_reportIds {d : ℕ} (B : Box d) (ids : List ℕ) (curAddr : ℕ) :
    (RRFrame.reportIds (d := d) ids curAddr).report B = ids := rfl

@[simp] theorem RRFrame.report_pushChildren {d : ℕ} (B : Box d) (chs : List (RTree d))
    (curAddr : ℕ) :
    (RRFrame.pushChildren chs curAddr).report B = chs.flatMap (RTree.report B) := rfl

/-- Exact number of remaining outer `while`-loop iterations for a single frame. -/
@[expose] noncomputable def RRFrame.work {d : ℕ} (B : Box d) : RRFrame d → ℕ
  | .visit t _ => t.iterCount B
  | .reportIds ids _ => 1 + ids.length
  | .pushChildren chs _ => 1 + chs.length + (chs.map (RTree.iterCount B)).sum

@[simp] theorem RRFrame.work_visit {d : ℕ} (B : Box d) (t : RTree d) (idx : ℕ) :
    (RRFrame.visit t idx).work B = t.iterCount B := rfl

@[simp] theorem RRFrame.work_reportIds {d : ℕ} (B : Box d) (ids : List ℕ) (curAddr : ℕ) :
    (RRFrame.reportIds (d := d) ids curAddr).work B = 1 + ids.length := rfl

@[simp] theorem RRFrame.work_pushChildren {d : ℕ} (B : Box d) (chs : List (RTree d))
    (curAddr : ℕ) :
    (RRFrame.pushChildren chs curAddr).work B =
      1 + chs.length + (chs.map (RTree.iterCount B)).sum := rfl

/-- Total remaining report of a top-first stack of frames. -/
@[expose] noncomputable def rrStackReport {d : ℕ} (B : Box d) (st : List (RRFrame d)) : List ℕ :=
  st.flatMap (RRFrame.report B)

@[simp] theorem rrStackReport_nil {d : ℕ} (B : Box d) :
    rrStackReport B [] = [] := rfl

@[simp] theorem rrStackReport_cons {d : ℕ} (B : Box d) (f : RRFrame d) (st : List (RRFrame d)) :
    rrStackReport B (f :: st) = f.report B ++ rrStackReport B st := rfl

@[simp] theorem rrStackReport_append {d : ℕ} (B : Box d) (st₁ st₂ : List (RRFrame d)) :
    rrStackReport B (st₁ ++ st₂) = rrStackReport B st₁ ++ rrStackReport B st₂ :=
  List.flatMap_append ..

/-- Total remaining loop iterations of a top-first stack of frames. -/
@[expose] noncomputable def rrStackWork {d : ℕ} (B : Box d) (st : List (RRFrame d)) : ℕ :=
  (st.map (RRFrame.work B)).sum

@[simp] theorem rrStackWork_nil {d : ℕ} (B : Box d) :
    rrStackWork B [] = 0 := rfl

@[simp] theorem rrStackWork_cons {d : ℕ} (B : Box d) (f : RRFrame d) (st : List (RRFrame d)) :
    rrStackWork B (f :: st) = f.work B + rrStackWork B st := rfl

@[simp] theorem rrStackWork_append {d : ℕ} (B : Box d) (st₁ st₂ : List (RRFrame d)) :
    rrStackWork B (st₁ ++ st₂) = rrStackWork B st₁ + rrStackWork B st₂ := by
  simp [rrStackWork]

/-- Semantic correspondence between a 3-word RAM stack slot at `addr` and a frame `f`. -/
@[expose] def RRFrameAt {d : ℕ} (mem : ℕ → realRAM.Value) (auxEnd : ℕ) (fl : FlatRR)
    (addr : ℕ) : RRFrame d → Prop
  | .visit t idx =>
    mem addr = .inl 0 ∧ mem (addr + 1) = .inl idx ∧ mem (addr + 2) = .inl 0 ∧
    FlatMatches fl idx t
  | .reportIds ids curAddr =>
    mem addr = .inl 1 ∧ mem (addr + 1) = .inl curAddr ∧ mem (addr + 2) = .inl ids.length ∧
    curAddr + ids.length ≤ auxEnd ∧
    ∀ i (hi : i < ids.length), mem (curAddr + i) = .inl (ids[i]'hi)
  | .pushChildren chs curAddr =>
    mem addr = .inl 2 ∧ mem (addr + 1) = .inl curAddr ∧ mem (addr + 2) = .inl chs.length ∧
    curAddr + chs.length ≤ auxEnd ∧
    ∀ i (hi : i < chs.length),
      ∃ idx, mem (curAddr + i) = .inl idx ∧ FlatMatches fl idx (chs[i]'hi)

/-- Correspondence between a top-first stack `st` and RAM memory `[stackBase, stackBase + 3*|st|)`.
-/
@[expose] def RRStackAt {d : ℕ} (mem : ℕ → realRAM.Value) (stackBase auxEnd : ℕ) (fl : FlatRR) :
    List (RRFrame d) → Prop
  | [] => True
  | top :: rest =>
    RRFrameAt mem auxEnd fl (stackBase + 3 * rest.length) top ∧
    RRStackAt mem stackBase auxEnd fl rest

theorem RRFrameAt.agree {d : ℕ} {mem mem' : ℕ → realRAM.Value} {auxEnd addr : ℕ}
    {fl : FlatRR} {f : RRFrame d}
    (h1 : ∀ a < auxEnd, mem' a = mem a)
    (h2 : ∀ o < 3, mem' (addr + o) = mem (addr + o))
    (hf : RRFrameAt mem auxEnd fl addr f) : RRFrameAt mem' auxEnd fl addr f := by
  have h0 : mem' addr = mem addr := by simpa using h2 0 (by omega)
  have h1' : mem' (addr + 1) = mem (addr + 1) := h2 1 (by omega)
  have h2' : mem' (addr + 2) = mem (addr + 2) := h2 2 (by omega)
  cases f with
  | visit t idx =>
    rcases hf with ⟨a0, a1, a2, hm⟩
    exact ⟨h0.trans a0, h1'.trans a1, h2'.trans a2, hm⟩
  | reportIds ids curAddr =>
    rcases hf with ⟨a0, a1, a2, hle, hids⟩
    exact ⟨h0.trans a0, h1'.trans a1, h2'.trans a2, hle,
      fun i hi ↦ (h1 _ (by omega)).trans (hids i hi)⟩
  | pushChildren chs curAddr =>
    rcases hf with ⟨a0, a1, a2, hle, hchs⟩
    refine ⟨h0.trans a0, h1'.trans a1, h2'.trans a2, hle, fun i hi ↦ ?_⟩
    rcases hchs i hi with ⟨idx, hmem, hm⟩
    exact ⟨idx, (h1 _ (by omega)).trans hmem, hm⟩

theorem RRStackAt.agree {d : ℕ} {mem mem' : ℕ → realRAM.Value} {stackBase auxEnd : ℕ}
    {fl : FlatRR} : ∀ {st : List (RRFrame d)},
    (∀ a < auxEnd, mem' a = mem a) →
    (∀ a, stackBase ≤ a → a < stackBase + 3 * st.length → mem' a = mem a) →
    RRStackAt mem stackBase auxEnd fl st → RRStackAt mem' stackBase auxEnd fl st
  | [], _, _, _ => trivial
  | top :: rest, h1, h2, ⟨htop, hrest⟩ => by
    refine ⟨htop.agree h1 (fun o ho ↦ h2 _ (by omega) (by simp only [List.length_cons]; omega)),
      hrest.agree h1 (fun a ha1 ha2 ↦ h2 a ha1 (by simp only [List.length_cons]; omega))⟩

theorem FlatRRAt.agree {mem mem' : ℕ → realRAM.Value} {nodesBase auxBase rrEnd : ℕ}
    {fl : FlatRR} (hn : nodesBase + 8 * fl.nodes.length ≤ rrEnd)
    (ha : auxBase + fl.aux.length ≤ rrEnd)
    (heq : ∀ a < rrEnd, mem' a = mem a)
    (hfl : FlatRRAt mem nodesBase auxBase fl) : FlatRRAt mem' nodesBase auxBase fl := by
  refine ⟨fun p hp ↦ ?_, fun i hi ↦ (heq _ (by omega)).trans (hfl.2 i hi)⟩
  rcases hfl.1 p hp with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  exact ⟨(heq _ (by omega)).trans c0, (heq _ (by omega)).trans c1,
    (heq _ (by omega)).trans c2, (heq _ (by omega)).trans c3,
    (heq _ (by omega)).trans c4, (heq _ (by omega)).trans c5,
    (heq _ (by omega)).trans c6, (heq _ (by omega)).trans c7⟩

theorem BoxAt.agree {d : ℕ} {mem mem' : ℕ → realRAM.Value} {boxBase lim : ℕ}
    {B : Box d} (hb : boxBase + 2 * d ≤ lim) (heq : ∀ a < lim, mem' a = mem a)
    (hB : BoxAt mem boxBase B) : BoxAt mem' boxBase B := fun c ↦
  ⟨(heq _ (by have := c.isLt; omega)).trans (hB c).1,
   (heq _ (by have := c.isLt; omega)).trans (hB c).2⟩

/-- Recursive predicate: every `RTree` node inside `t` has `coord < d`. -/
@[expose] def AllCoordsLt {d : ℕ} : RTree d → Prop
  | .node c _ _ _ ch assoc? =>
    c < d ∧ (∀ u ∈ ch, AllCoordsLt u) ∧ (∀ ta, assoc? = some ta → AllCoordsLt ta)
termination_by t => sizeOf t
decreasing_by
  · have := List.sizeOf_lt_of_mem ‹_›; simp only [RTree.node.sizeOf_spec]; omega
  · subst ‹_›; simp only [RTree.node.sizeOf_spec, Option.some.sizeOf_spec]; omega

theorem AllCoordsLt_node {d : ℕ} (c : ℕ) (mn mx : ℝ) (pts : List (Point d × ℕ))
    (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    AllCoordsLt (.node c mn mx pts ch assoc?) ↔
      c < d ∧ (∀ u ∈ ch, AllCoordsLt u) ∧ (∀ ta, assoc? = some ta → AllCoordsLt ta) := by
  rw [AllCoordsLt.eq_def]

theorem RTreeWF_allCoordsLt {d b h : ℕ} :
    ∀ {rem ht : ℕ} {t : RTree d}, RTreeWF b h rem ht t → AllCoordsLt t := by
  intro rem
  induction rem with
  | zero => intro _ _ hwf; rw [RTreeWF_zero] at hwf; exact False.elim hwf
  | succ rem' ihRem =>
    intro ht
    induction ht with
    | zero =>
      intro t hwf
      cases t with
      | node c mn mx pts ch assoc? =>
        rw [RTreeWF_succ_node] at hwf
        rcases hwf with ⟨hle, rfl, _, _, _, _, _, hassoc, rfl⟩
        rw [AllCoordsLt_node]
        refine ⟨by omega, fun _ h ↦ by simp at h, fun ta hta ↦ ?_⟩
        cases rem' with
        | zero => rw [hassoc] at hta; cases hta
        | succ rem'' =>
          rcases hassoc with ⟨ta', hta', _, hwf_ta⟩
          rw [hta'] at hta; cases Option.some.inj hta
          exact ihRem hwf_ta
    | succ ht' ihHt =>
      intro t hwf
      cases t with
      | node c mn mx pts ch assoc? =>
        rw [RTreeWF_succ_node] at hwf
        rcases hwf with ⟨hle, rfl, _, _, _, _, _, hassoc, _, _, hch_wf, _⟩
        rw [AllCoordsLt_node]
        refine ⟨by omega, fun u hu ↦ ihHt (hch_wf u hu), fun ta hta ↦ ?_⟩
        cases rem' with
        | zero => rw [hassoc] at hta; cases hta
        | succ rem'' =>
          rcases hassoc with ⟨ta', hta', _, hwf_ta⟩
          rw [hta'] at hta; cases Option.some.inj hta
          exact ihRem hwf_ta

/-- Coordinate bound lifted to semantic stack frames. -/
@[expose] def FrameCoordsLt {d : ℕ} : RRFrame d → Prop
  | .visit t _ => AllCoordsLt t
  | .reportIds _ _ => True
  | .pushChildren chs _ => ∀ u ∈ chs, AllCoordsLt u

theorem nodup_not_mem_erase_idx {α : Type*} {L : List α} (hND : L.Nodup)
    (i : Fin L.length) {a : α} (ha : L[i.val] = a) :
    a ∉ L.eraseIdx i.val := by
  intro hm
  rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hget⟩
  rw [List.getElem_eraseIdx] at hget
  have hinj := List.nodup_iff_injective_getElem.mp hND
  split_ifs at hget with hji
  · have h := congrArg Fin.val (hinj (a₁ := ⟨j, by
      rw [List.length_eraseIdx_of_lt i.isLt] at hj; omega⟩) (a₂ := i) (hget.trans ha.symm))
    dsimp only at h; omega
  · have h := congrArg Fin.val (hinj (a₁ := ⟨j + 1, by
      rw [List.length_eraseIdx_of_lt i.isLt] at hj; omega⟩) (a₂ := i) (hget.trans ha.symm))
    dsimp only at h; omega

theorem nodup_of_map_getElem {α : Type*} {L : List α} (hND : L.Nodup) {n : ℕ}
    (hlen : L.length = n) (idxs : List (Fin n)) (hidx : idxs.Nodup) :
    (idxs.map fun i ↦ L[i.val]'(by omega)).Nodup := by
  have hinj := List.nodup_iff_injective_getElem.mp hND
  exact hidx.map fun i j h ↦ by
    have heq : (⟨i.val, by omega⟩ : Fin L.length) = ⟨j.val, by omega⟩ := hinj h
    exact Fin.ext (Fin.mk.inj heq)

theorem vec19_inj_of_nodup {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : α}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18].Nodup) :
    Function.Injective
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18] : Fin 19 → α) := by
  intro i j hij
  have hinj := List.nodup_iff_injective_getElem.mp h
  have hget : ∀ k : Fin 19,
      ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18])[k.val]'(by simp) =
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18] : Fin 19 → α) k := by
    intro k; fin_cases k <;> rfl
  have h1 := hinj (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
    (by dsimp only; rw [hget i, hget j]; exact hij)
  exact Fin.ext (congrArg Fin.val h1)

/-! ### Part 3: Modular Real-RAM step subroutines for the 3-kind stack machine -/

/-- Overwrite top frame at `rTop` with `(2, chAddr, deg)` loaded from node at `rAddr`. -/
@[expose] def rrSetPartialCode {r : ℕ} (rTop rAddr rArg1 rArg2 rTmp rC : Fin r) : RCode r :=
  .seq (rConstNat rC 3)
  (.seq (rNatAdd rTmp rAddr rC)
  (.seq (rLoad rArg2 rTmp)
  (.seq (rConstNat rC 4)
  (.seq (rNatAdd rTmp rAddr rC)
  (.seq (rLoad rArg1 rTmp)
  (.seq (rConstNat rC 2)
  (.seq (rStore rTop rC)
  (.seq (rConstNat rC 1)
  (.seq (rNatAdd rTmp rTop rC)
  (.seq (rStore rTmp rArg1)
  (.seq (rConstNat rC 2)
  (.seq (rNatAdd rTmp rTop rC)
        (rStore rTmp rArg2)))))))))))))

theorem exec_rrSetPartialCode {r : ℕ} {rTop rAddr rArg1 rArg2 rTmp rC : Fin r}
    (hDistinct : ([rTop, rAddr, rArg1, rArg2, rTmp, rC] : List (Fin r)).Nodup)
    {x : RData r} {topAddr nodeAddr chAddr deg : ℕ}
    (hTop : x.regs rTop = .inl topAddr) (hAddr : x.regs rAddr = .inl nodeAddr)
    (hDeg : x.mem (nodeAddr + 3) = .inl deg) (hCh : x.mem (nodeAddr + 4) = .inl chAddr) :
    ∃ y : RData r,
      RExecWithin r (rrSetPartialCode rTop rAddr rArg1 rArg2 rTmp rC) x y 14 ∧
      (∀ reg, reg ∉ ([rArg1, rArg2, rTmp, rC] : List (Fin r)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < topAddr ∨ topAddr + 3 ≤ a → y.mem a = x.mem a) ∧
      y.mem topAddr = .inl 2 ∧
      y.mem (topAddr + 1) = .inl chAddr ∧
      y.mem (topAddr + 2) = .inl deg := by
  have hND := List.nodup_iff_injective_getElem.mp hDistinct
  have hne : ∀ (i j : Fin 6), i ≠ j →
      ([rTop, rAddr, rArg1, rArg2, rTmp, rC])[i.val]'(by simp) ≠
      ([rTop, rAddr, rArg1, rArg2, rTmp, rC])[j.val]'(by simp) := fun i j hij h ↦
    hij (Fin.ext (congrArg Fin.val (hND (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩) h)))
  have hTopArg1 : rTop ≠ rArg1 := hne 0 2 (by decide)
  have hTopArg2 : rTop ≠ rArg2 := hne 0 3 (by decide)
  have hTopTmp : rTop ≠ rTmp := hne 0 4 (by decide)
  have hTopC : rTop ≠ rC := hne 0 5 (by decide)
  have hAddrArg2 : rAddr ≠ rArg2 := hne 1 3 (by decide)
  have hAddrTmp : rAddr ≠ rTmp := hne 1 4 (by decide)
  have hAddrC : rAddr ≠ rC := hne 1 5 (by decide)
  have hArg1Tmp : rArg1 ≠ rTmp := hne 2 4 (by decide)
  have hArg1C : rArg1 ≠ rC := hne 2 5 (by decide)
  have hArg2Arg1 : rArg2 ≠ rArg1 := hne 3 2 (by decide)
  have hArg2Tmp : rArg2 ≠ rTmp := hne 3 4 (by decide)
  have hArg2C : rArg2 ≠ rC := hne 3 5 (by decide)
  let s1 := x.set rC (.inl 3)
  let s2 := s1.set rTmp (.inl (nodeAddr + 3))
  let s3 := s2.set rArg2 (.inl deg)
  let s4 := s3.set rC (.inl 4)
  let s5 := s4.set rTmp (.inl (nodeAddr + 4))
  let s6 := s5.set rArg1 (.inl chAddr)
  let s7 := s6.set rC (.inl 2)
  let s8 := s7.write topAddr (.inl 2)
  let s9 := s8.set rC (.inl 1)
  let s10 := s9.set rTmp (.inl (topAddr + 1))
  let s11 := s10.write (topAddr + 1) (.inl chAddr)
  let s12 := s11.set rC (.inl 2)
  let s13 := s12.set rTmp (.inl (topAddr + 2))
  let s14 := s13.write (topAddr + 2) (.inl deg)
  have e1 := exec_rConstNat rC 3 x
  have hs1Addr : s1.regs rAddr = .inl nodeAddr := by
    dsimp [s1]; rw [rdata_set_regs_of_ne _ hAddrC, hAddr]
  have e2 : RExecWithin r (rNatAdd rTmp rAddr rC) s1 s2 1 :=
    exec_rNatAdd hs1Addr (rdata_set_regs_self _ _ _)
  have e3 : RExecWithin r (rLoad rArg2 rTmp) s2 s3 1 := by
    simpa [s3, s2, s1, hDeg] using
      exec_rLoad (d := rArg2) (a := rTmp) (x := s2) (rdata_set_regs_self _ _ _)
  have e4 := exec_rConstNat rC 4 s3
  have hs4Addr : s4.regs rAddr = .inl nodeAddr := by
    dsimp [s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hAddrC, rdata_set_regs_of_ne _ hAddrArg2,
      rdata_set_regs_of_ne _ hAddrTmp, rdata_set_regs_of_ne _ hAddrC, hAddr]
  have e5 : RExecWithin r (rNatAdd rTmp rAddr rC) s4 s5 1 :=
    exec_rNatAdd hs4Addr (rdata_set_regs_self _ _ _)
  have e6 : RExecWithin r (rLoad rArg1 rTmp) s5 s6 1 := by
    simpa [s6, s5, s4, s3, s2, s1, hCh] using
      exec_rLoad (d := rArg1) (a := rTmp) (x := s5) (rdata_set_regs_self _ _ _)
  have e7 := exec_rConstNat rC 2 s6
  have hs7Top : s7.regs rTop = .inl topAddr := by
    dsimp [s7, s6, s5, s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hTopC, rdata_set_regs_of_ne _ hTopArg1,
      rdata_set_regs_of_ne _ hTopTmp, rdata_set_regs_of_ne _ hTopC,
      rdata_set_regs_of_ne _ hTopArg2, rdata_set_regs_of_ne _ hTopTmp,
      rdata_set_regs_of_ne _ hTopC, hTop]
  have e8 : RExecWithin r (rStore rTop rC) s7 s8 1 := by
    simpa [s8, s7] using exec_rStore (a := rTop) (s := rC) (x := s7) hs7Top
  have e9 := exec_rConstNat rC 1 s8
  have hs9Top : s9.regs rTop = .inl topAddr := by
    dsimp [s9, s8]; rw [rdata_set_regs_of_ne _ hTopC, rdata_write_regs, hs7Top]
  have e10 : RExecWithin r (rNatAdd rTmp rTop rC) s9 s10 1 :=
    exec_rNatAdd hs9Top (rdata_set_regs_self _ _ _)
  have hs10Arg1 : s10.regs rArg1 = .inl chAddr := by
    dsimp [s10, s9, s8, s7]
    rw [rdata_set_regs_of_ne _ hArg1Tmp, rdata_set_regs_of_ne _ hArg1C, rdata_write_regs,
      rdata_set_regs_of_ne _ hArg1C, rdata_set_regs_self]
  have e11 : RExecWithin r (rStore rTmp rArg1) s10 s11 1 := by
    simpa [s11, hs10Arg1] using
      exec_rStore (a := rTmp) (s := rArg1) (x := s10) (rdata_set_regs_self _ _ _)
  have e12 := exec_rConstNat rC 2 s11
  have hs12Top : s12.regs rTop = .inl topAddr := by
    dsimp [s12, s11, s10, s9, s8]
    rw [rdata_set_regs_of_ne _ hTopC, rdata_write_regs, rdata_set_regs_of_ne _ hTopTmp,
      rdata_set_regs_of_ne _ hTopC, rdata_write_regs, hs7Top]
  have e13 : RExecWithin r (rNatAdd rTmp rTop rC) s12 s13 1 :=
    exec_rNatAdd hs12Top (rdata_set_regs_self _ _ _)
  have hs13Arg2 : s13.regs rArg2 = .inl deg := by
    dsimp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]
    rw [rdata_set_regs_of_ne _ hArg2Tmp, rdata_set_regs_of_ne _ hArg2C, rdata_write_regs,
      rdata_set_regs_of_ne _ hArg2Tmp, rdata_set_regs_of_ne _ hArg2C, rdata_write_regs,
      rdata_set_regs_of_ne _ hArg2C, rdata_set_regs_of_ne _ hArg2Arg1,
      rdata_set_regs_of_ne _ hArg2Tmp, rdata_set_regs_of_ne _ hArg2C, rdata_set_regs_self]
  have e14 : RExecWithin r (rStore rTmp rArg2) s13 s14 1 := by
    simpa [s14, hs13Arg2] using
      exec_rStore (a := rTmp) (s := rArg2) (x := s13) (rdata_set_regs_self _ _ _)
  refine ⟨s14,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq (e11.seq (e12.seq (e13.seq e14))))))))))))).mono (by omega),
    fun reg hreg ↦ ?_, fun a ha ↦ ?_, ?_, ?_, ?_⟩
  · dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat first | rw [rdata_write_regs] | rw [rdata_set_regs_of_not_mem (by simp) hreg]
  · dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
  · dsimp [s14, s13, s12, s11, s10, s9, s8]
    rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
      rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_write_mem_self]
  · dsimp [s14, s13, s12, s11]
    rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_write_mem_self]
  · exact rdata_write_mem_self _ _ _

/-- Kind-0 step: visit node `idx` (in `rArg1`) at top stack slot `rTop`. -/
@[expose] def rrStepKind0Code {r : ℕ}
    (rBoxBase rNodesBase rSp rTop rKind rArg1 rArg2 rAddr rTmp rC rMn rMx rLo rHi : Fin r) :
    RCode r :=
  .seq (rConstNat rC 8)
  (.seq (rNatMul rTmp rC rArg1)
  (.seq (rNatAdd rAddr rNodesBase rTmp)
  (.seq (rLoad rKind rAddr)
  (.seq (rConstNat rC 1)
  (.seq (rNatAdd rTmp rAddr rC)
  (.seq (rLoad rMn rTmp)
  (.seq (rConstNat rC 2)
  (.seq (rNatAdd rTmp rAddr rC)
  (.seq (rLoad rMx rTmp)
  (.seq (rNatMul rTmp rC rKind)
  (.seq (rNatAdd rTmp rBoxBase rTmp)
  (.seq (rLoad rLo rTmp)
  (.seq (rConstNat rC 1)
  (.seq (rNatAdd rTmp rTmp rC)
  (.seq (rLoad rHi rTmp)
  (.branch (tRealLt rMx rLo)
    (rNatSub rSp rSp rC)
    (.branch (tRealLt rHi rMn)
      (rNatSub rSp rSp rC)
      (.branch (tRealLe rLo rMn)
        (.branch (tRealLe rMx rHi)
          (.seq (rConstNat rC 5)
          (.seq (rNatAdd rTmp rAddr rC)
          (.seq (rLoad rKind rTmp)
          (.seq (rConstNat rC 6)
          (.seq (rNatAdd rTmp rAddr rC)
          (.seq (rLoad rArg1 rTmp)
          (.seq (rConstNat rC 1)
          (.branch (tNatEq rKind rC)
            (.seq (rConstNat rC 7)
            (.seq (rNatAdd rTmp rAddr rC)
            (.seq (rLoad rArg2 rTmp)
            (.seq (rConstNat rC 1)
            (.seq (rStore rTop rC)
            (.seq (rNatAdd rTmp rTop rC)
            (.seq (rStore rTmp rArg1)
            (.seq (rConstNat rC 2)
            (.seq (rNatAdd rTmp rTop rC)
                  (rStore rTmp rArg2))))))))))
            (.seq (rNatAdd rTmp rTop rC)
                  (rStore rTmp rArg1))))))))))
          (rrSetPartialCode rTop rAddr rArg1 rArg2 rTmp rC))
        (rrSetPartialCode rTop rAddr rArg1 rArg2 rTmp rC)))))))))))))))))))

/-- Kind-1 step: emit one point ID from slice `(rArg1, rArg2)` or pop when `rArg2 = 0`. -/
@[expose] def rrStepKind1Code {r : ℕ}
    (rOutBase rOutLen rZero rSp rTop rArg1 rArg2 rAddr rTmp rC : Fin r) : RCode r :=
  .branch (tNatEq rArg2 rZero)
    (.seq (rConstNat rC 1) (rNatSub rSp rSp rC))
    (.seq (rLoad rTmp rArg1)
    (.seq (rNatAdd rAddr rOutBase rOutLen)
    (.seq (rStore rAddr rTmp)
    (.seq (rConstNat rC 1)
    (.seq (rNatAdd rOutLen rOutLen rC)
    (.seq (rNatAdd rArg1 rArg1 rC)
    (.seq (rNatSub rArg2 rArg2 rC)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rArg1)
    (.seq (rConstNat rC 2)
    (.seq (rNatAdd rAddr rTop rC)
          (rStore rAddr rArg2))))))))))))

/-- Kind-2 step: push next child from `(rArg1, rArg2)` as kind-0 frame or pop when `rArg2 = 0`. -/
@[expose] def rrStepKind2Code {r : ℕ}
    (rZero rSp rTop rKind rArg1 rArg2 rAddr rC : Fin r) : RCode r :=
  .branch (tNatEq rArg2 rZero)
    (.seq (rConstNat rC 1) (rNatSub rSp rSp rC))
    (.seq (rLoad rKind rArg1)
    (.seq (rConstNat rC 1)
    (.seq (rNatAdd rArg1 rArg1 rC)
    (.seq (rNatSub rArg2 rArg2 rC)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rArg1)
    (.seq (rConstNat rC 2)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rArg2)
    (.seq (rConstNat rC 3)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rZero)
    (.seq (rConstNat rC 4)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rKind)
    (.seq (rConstNat rC 5)
    (.seq (rNatAdd rAddr rTop rC)
    (.seq (rStore rAddr rZero)
    (.seq (rConstNat rC 1)
          (rNatAdd rSp rSp rC))))))))))))))))))))

/-- Single-loop iterative orthogonal range-reporting query program (`19` distinct registers).
Inputs (preserved): `rRRBase`, `rBoxBase`, `rOutBase`, `rStackBase`.
Output: `rOutLen = inl outLen` (and matching point IDs written to `[outBase, outBase + outLen)`).
-/
@[expose] def rangeReportCode {r : ℕ}
    (rRRBase rBoxBase rOutBase rStackBase rOutLen rZero rNodesBase rSp rTop rKind rArg1 rArg2
      rAddr rTmp rC rMn rMx rLo rHi : Fin r) : RCode r :=
  .seq (rConstNat rOutLen 0)
  (.seq (rConstNat rZero 0)
  (.seq (rLoad rKind rRRBase)
  (.seq (rConstNat rC 1)
  (.branch (tNatEq rKind rC)
    (.seq (rNatAdd rTmp rRRBase rC)
    (.seq (rLoad rArg1 rTmp)
    (.seq (rConstNat rC 2)
    (.seq (rNatAdd rTmp rRRBase rC)
    (.seq (rLoad rNodesBase rTmp)
    (.seq (rStore rStackBase rZero)
    (.seq (rConstNat rC 1)
    (.seq (rNatAdd rTmp rStackBase rC)
    (.seq (rStore rTmp rArg1)
    (.seq (rConstNat rC 2)
    (.seq (rNatAdd rTmp rStackBase rC)
    (.seq (rStore rTmp rZero)
    (.seq (rConstNat rSp 1)
    (.loop (tNatLt rZero rSp)
      (.seq (rConstNat rC 1)
      (.seq (rNatSub rTmp rSp rC)
      (.seq (rConstNat rC 3)
      (.seq (rNatMul rTmp rC rTmp)
      (.seq (rNatAdd rTop rStackBase rTmp)
      (.seq (rLoad rKind rTop)
      (.seq (rConstNat rC 1)
      (.seq (rNatAdd rAddr rTop rC)
      (.seq (rLoad rArg1 rAddr)
      (.seq (rConstNat rC 2)
      (.seq (rNatAdd rAddr rTop rC)
      (.seq (rLoad rArg2 rAddr)
      (.branch (tNatEq rKind rZero)
        (rrStepKind0Code rBoxBase rNodesBase rSp rTop rKind rArg1 rArg2 rAddr rTmp rC rMn rMx rLo
          rHi)
        (.seq (rConstNat rC 1)
        (.branch (tNatEq rKind rC)
          (rrStepKind1Code rOutBase rOutLen rZero rSp rTop rArg1 rArg2 rAddr rTmp rC)
          (rrStepKind2Code rZero rSp rTop rKind rArg1 rArg2 rAddr rC))))))))))))))))))))))))))))))
    .skip))))

end Papers.arxiv_2502_17600
