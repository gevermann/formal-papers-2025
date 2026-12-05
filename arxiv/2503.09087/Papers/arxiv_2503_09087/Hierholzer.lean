module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09087.Lift

import Mathlib.Tactic.Abel

/-!
# Generalized Hierholzer's Algorithm and Circuit Detection (`A:DCC`, `T:DCC`)

Formalizes Section 3.1 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology Classes of Graphs*,
Ye Luo): partial-orientation helper lemmas, Algorithm `A:DCC` (`hierholzerInner`,
`hierholzerRotate`, `hierholzerLoop`, `hierholzerDetect`), Claims 1–3 establishing Theorem `T:DCC`
(`nonempty_circuitSetOfClassLen_iff_isConnected`), and Example `E:K4-detect` / Figure `F:K4`.

## Source correspondence

- `DCC-arxiv.tex`, Section 3.1 (`L244--386`), Theorem `T:DCC` (`L258--260`), Algorithm `A:DCC`
  (`L266--299`), proof claims (`L301--308`), and Example `E:K4-detect` / Figure `F:K4`.
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

universe u v

/-! ### Helper Lemmas on Partial Orientations and Admissible Walks -/

section HelperLemmas

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- If `deg^+_α(v) > 0`, then `\mfrako(\alpha)` has an outgoing dart at `v`. -/
theorem outDarts_alphaOrient_nonempty_of_alphaOutDeg_pos {c : Chain1 G}
    {v : G.toSerreGraph.V} (h : 0 < alphaOutDeg G c v) :
    ((alphaOrient G c).outDarts v).Nonempty := by
  classical
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : alphaOutDeg G c v = 0 := by
    rw [alphaOutDeg_def, Finsupp.sum]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h1 h2
    · have hd : e.1 ∈ (alphaOrient G c).outDarts v :=
        (PartialOrient.mem_outDarts_iff _ _ _).mpr
          ⟨(mem_alphaOrient_darts_iff G c e.1).mpr (by rw [dartDeg_pos]; exact h1.1), h1.2⟩
      rw [hemp] at hd; exact absurd hd (Set.notMem_empty _)
    · have hd : G.toSerreGraph.rev e.1 ∈ (alphaOrient G c).outDarts v :=
        (PartialOrient.mem_outDarts_iff _ _ _).mpr
          ⟨(mem_alphaOrient_darts_iff G c _).mpr (by rw [dartDeg_rev, dartDeg_pos]; omega),
           by rw [TauCeti.SerreGraph.src_rev]; exact h2.2⟩
      rw [hemp] at hd; exact absurd hd (Set.notMem_empty _)
    · rfl
  omega

/-- Positive net degree `deg_α(v) > 0` implies positive directed out-degree `deg^+_α(v) > 0`. -/
theorem alphaOutDeg_pos_of_vertexDeg_pos {c : Chain1 G} {v : G.toSerreGraph.V}
    (h : 0 < vertexDeg G c v) : 0 < alphaOutDeg G c v := by
  rw [vertexDeg_eq_alphaOutDeg_sub_alphaInDeg] at h; have := alphaInDeg_nonneg G c v; omega

/-- Positive net degree `deg_α(v) > 0` implies `Out_{\mfrako(\alpha)}(v)` is nonempty. -/
theorem outDarts_alphaOrient_nonempty_of_vertexDeg_pos {c : Chain1 G}
    {v : G.toSerreGraph.V} (h : 0 < vertexDeg G c v) :
    ((alphaOrient G c).outDarts v).Nonempty :=
  outDarts_alphaOrient_nonempty_of_alphaOutDeg_pos G (alphaOutDeg_pos_of_vertexDeg_pos G h)

/-- An `\mfrako(\alpha)`-dart cannot share `\mfrako(\alpha)` with its Serre reverse. -/
theorem alphaOrient_darts_disjoint_rev (c : Chain1 G) {d : G.toSerreGraph.E}
    (hd : d ∈ (alphaOrient G c).darts) : G.toSerreGraph.rev d ∉ (alphaOrient G c).darts := by
  rw [mem_alphaOrient_darts_iff] at hd ⊢; rw [dartDeg_rev]; omega

private theorem isChain_ne_rev_of_subset (O : Set G.toSerreGraph.E)
    (hdisj : ∀ d ∈ O, G.toSerreGraph.rev d ∉ O) :
    ∀ ds : List G.toSerreGraph.E, (∀ d ∈ ds, d ∈ O) →
      ds.IsChain (fun d₁ d₂ ↦ d₂ ≠ G.toSerreGraph.rev d₁)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h => List.isChain_cons_cons.mpr
      ⟨fun heq ↦ hdisj a (h a List.mem_cons_self)
          (heq ▸ h b (List.mem_cons_of_mem a List.mem_cons_self)),
       isChain_ne_rev_of_subset O hdisj (b :: t) fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

/-- Every `\mfrako(\alpha)`-admissible Serre walk has no backtracks. -/
theorem isReduced_of_isAdmissible_alphaOrient (c : Chain1 G) {a b : G.toSerreGraph.V}
    {p : G.toSerreGraph.Path a b} (hp : IsAdmissible G (alphaOrient G c).darts p) :
    TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph p := by
  rw [TauCeti.SerreGraph.Path.isReduced_iff_isChain]
  exact isChain_ne_rev_of_subset G (alphaOrient G c).darts
    (fun _ hd ↦ alphaOrient_darts_disjoint_rev G c hd) _ ((isAdmissible_def G _ _).mp hp)

/-- Doubling a closed `\mfrako(\alpha)`-admissible walk yields a cyclically reduced walk. -/
theorem isReduced_comp_of_isAdmissible_alphaOrient (c : Chain1 G) {a : G.toSerreGraph.V}
    {p : G.toSerreGraph.Path a a} (hp : IsAdmissible G (alphaOrient G c).darts p) :
    TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph (p.comp p) := by
  refine isReduced_of_isAdmissible_alphaOrient G c ((isAdmissible_def G _ _).mpr fun d hd ↦ ?_)
  rw [TauCeti.SerreGraph.Path.darts_comp, List.mem_append] at hd
  exact hd.elim ((isAdmissible_def G _ _).mp hp d) ((isAdmissible_def G _ _).mp hp d)

/-- Construct a `Circuit G` from a nonempty closed `\mfrako(\alpha)`-admissible Serre walk. -/
@[expose] noncomputable def circuitOfAdmissibleAlphaOrient (c : Chain1 G)
    {a : G.toSerreGraph.V} (p : G.toSerreGraph.Path a a) (hlen : 0 < p.length)
    (hp : IsAdmissible G (alphaOrient G c).darts p) : Circuit G where
  base := a; path := p; nonempty := hlen
  cyclicallyReduced := isReduced_comp_of_isAdmissible_alphaOrient G c hp

@[simp] theorem circuitOfAdmissibleAlphaOrient_base (c : Chain1 G) {a : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a a) (h : 0 < p.length)
    (hp : IsAdmissible G (alphaOrient G c).darts p) :
    (circuitOfAdmissibleAlphaOrient G c p h hp).base = a := rfl
@[simp] theorem circuitOfAdmissibleAlphaOrient_path (c : Chain1 G) {a : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a a) (h : 0 < p.length)
    (hp : IsAdmissible G (alphaOrient G c).darts p) :
    (circuitOfAdmissibleAlphaOrient G c p h hp).path = p := rfl
@[simp] theorem circuitOfAdmissibleAlphaOrient_length (c : Chain1 G) {a : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a a) (h : 0 < p.length)
    (hp : IsAdmissible G (alphaOrient G c).darts p) :
    (circuitOfAdmissibleAlphaOrient G c p h hp).length = p.length := by
  rw [Circuit.length_eq_path_length]; rfl
@[simp] theorem edgeNorm_zero : edgeNorm G (0 : Chain1 G) = 0 := by
  rw [edgeNorm_def, Finsupp.sum_zero_index]

private theorem edgeNorm_sub_single_add_one {β : Chain1 G} {x : canonOrient G} {s : ℤ}
    (hs : (s = 1 ∧ 0 < β x) ∨ (s = -1 ∧ β x < 0)) :
    edgeNorm G (β - Finsupp.single x s) + 1 = edgeNorm G β := by
  classical
  have hx_ne : β x ≠ 0 := by rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hsupp : (β - Finsupp.single x s).support ⊆ β.support := fun y hy ↦ by
    rw [Finsupp.mem_support_iff] at hy ⊢
    by_cases hyx : y = x
    · exact hyx ▸ hx_ne
    · rwa [Finsupp.sub_apply, Finsupp.single_eq_of_ne hyx, sub_zero] at hy
  rw [edgeNorm_def, edgeNorm_def, Finsupp.sum, Finsupp.sum,
    Finset.sum_subset hsupp (fun y _ hy ↦ by rw [Finsupp.notMem_support_iff.mp hy]; rfl),
    ← Finset.add_sum_erase β.support _ (Finsupp.mem_support_iff.mpr hx_ne),
    ← Finset.add_sum_erase β.support _ (Finsupp.mem_support_iff.mpr hx_ne),
    Finset.sum_congr rfl fun y hy ↦ by
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy), sub_zero],
    Finsupp.sub_apply, Finsupp.single_eq_same]
  rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

private theorem edgeNorm_sub_dartChain_lt {β : Chain1 G} {e : G.toSerreGraph.E}
    (hpos : 0 < dartDeg G β e) :
    edgeNorm G (β - dartChain G e) + 1 = edgeNorm G β ∧
      edgeNorm G (β - dartChain G e) < edgeNorm G β := by
  have heq : edgeNorm G (β - dartChain G e) + 1 = edgeNorm G β := by
    obtain ⟨ed, b⟩ := e; let x : canonOrient G := ⟨(ed, true), rfl⟩
    cases b
    · have hxβ : β x < 0 := by
        rw [show (ed, false) = G.toSerreGraph.rev x.1 by simp [x], dartDeg_rev, dartDeg_pos]
          at hpos; omega
      rw [show dartChain G (ed, false) = Finsupp.single x (-1) by
        rw [dartChain_neg, ← Finsupp.single_neg]]
      exact edgeNorm_sub_single_add_one G (Or.inr ⟨rfl, hxβ⟩)
    · have hxβ : 0 < β x := by
        change 0 < dartDeg G β x.1 at hpos; rwa [dartDeg_pos] at hpos
      rw [dartChain_pos]; exact edgeNorm_sub_single_add_one G (Or.inl ⟨rfl, hxβ⟩)
  exact ⟨heq, by omega⟩

private theorem dartDeg_pos_of_bound {c β : Chain1 G}
    (hb : ∀ d, 0 ≤ dartDeg G c d → 0 ≤ dartDeg G β d ∧ dartDeg G β d ≤ dartDeg G c d)
    {e : G.toSerreGraph.E} (hpos : 0 < dartDeg G β e) : 0 < dartDeg G c e := by
  by_contra hc; have := (hb (G.toSerreGraph.rev e) (by rw [dartDeg_rev]; omega)).1
  rw [dartDeg_rev] at this; omega

private theorem dartDeg_sub_dartChain_bound {c β : Chain1 G}
    (hb : ∀ d, 0 ≤ dartDeg G c d → 0 ≤ dartDeg G β d ∧ dartDeg G β d ≤ dartDeg G c d)
    {e : G.toSerreGraph.E} (hpos : 0 < dartDeg G β e) :
    ∀ d, 0 ≤ dartDeg G c d →
      0 ≤ dartDeg G (β - dartChain G e) d ∧ dartDeg G (β - dartChain G e) d ≤ dartDeg G c d := by
  have hce := dartDeg_pos_of_bound G hb hpos; intro d hd
  by_cases hd1 : d = e
  · subst hd1; rw [dartDeg_sub, dartDeg_dartChain_self]; have := hb d hd; omega
  · by_cases hd2 : d = G.toSerreGraph.rev e
    · subst hd2; rw [dartDeg_rev] at hd; omega
    · rw [dartDeg_sub, dartDeg_dartChain_of_ne G hd1 hd2, sub_zero]; exact hb d hd

private theorem dartDeg_sum_pos_of_mem {O : Set G.toSerreGraph.E}
    (hdisj : ∀ d ∈ O, G.toSerreGraph.rev d ∉ O) {d₀ : G.toSerreGraph.E} (hd₀ : d₀ ∈ O) :
    ∀ ds : List G.toSerreGraph.E, (∀ x ∈ ds, x ∈ O) →
      (d₀ ∈ ds → 0 < dartDeg G (ds.map (dartChain G)).sum d₀) ∧
      0 ≤ dartDeg G (ds.map (dartChain G)).sum d₀
  | [], _ => ⟨fun h ↦ by simp at h, by simp⟩
  | x :: xs, hds => by
    obtain ⟨ih1, ih2⟩ := dartDeg_sum_pos_of_mem hdisj hd₀ xs fun y hy ↦
      hds y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.sum_cons, dartDeg_add]
    have hx_ne_rev : x ≠ G.toSerreGraph.rev d₀ := fun h ↦
      hdisj d₀ hd₀ (h ▸ hds x List.mem_cons_self)
    by_cases hxd : x = d₀
    · subst hxd; simp only [dartDeg_dartChain_self]; exact ⟨fun _ ↦ by omega, by omega⟩
    · rw [dartDeg_dartChain_of_ne G (Ne.symm hxd) (fun h ↦ hx_ne_rev
        (by simpa [TauCeti.SerreGraph.rev_rev] using congrArg G.toSerreGraph.rev h.symm)),
        zero_add]
      exact ⟨fun hm ↦ ih1 ((List.mem_cons.mp hm).resolve_left (Ne.symm hxd)), ih2⟩

private theorem pathAb_ne_zero_of_isAdmissible {c : Chain1 G} {a b : G.toSerreGraph.V}
    {p : G.toSerreGraph.Path a b} (hlen : 0 < p.length)
    (hadm : IsAdmissible G (alphaOrient G c).darts p) : pathAb G p ≠ 0 := by
  have hne : TauCeti.SerreGraph.Path.darts G.toSerreGraph p ≠ [] := fun hnil ↦ by
    have hl := TauCeti.SerreGraph.Path.length_darts G.toSerreGraph p
    rw [hnil, List.length_nil] at hl; omega
  let d0 := (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).head hne
  rw [isAdmissible_def] at hadm
  have hpos : 0 < dartDeg G (pathAb G p) d0 := by
    rw [pathAb_eq_sum_darts]
    exact (dartDeg_sum_pos_of_mem G (fun _ ↦ alphaOrient_darts_disjoint_rev G c)
      (hadm d0 (List.head_mem hne)) _ hadm).1 (List.head_mem hne)
  intro h0; rw [h0, dartDeg_zero] at hpos; omega

private theorem path_length_cast {Γ : TauCeti.SerreGraph} {a b a' b' : Γ.V}
    (ha : a = a') (hb : b = b') (p : Γ.Path a b) : (p.cast ha hb).length = p.length := by
  subst ha; subst hb; rfl

end HelperLemmas

/-! ### Generalized Hierholzer's Algorithm (`A:DCC`) and Theorem `T:DCC` -/

section HierholzerAlgorithm

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Loop invariant for generalized Hierholzer's algorithm (`A:DCC`, `L301--308`). -/
def HierholzerInv (c : Chain1 G) (base cur : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G) : Prop :=
  pathAb G p + rem = c ∧
  (∀ d : G.toSerreGraph.E, 0 ≤ dartDeg G c d →
    0 ≤ dartDeg G rem d ∧ dartDeg G rem d ≤ dartDeg G c d) ∧
  IsAdmissible G (alphaOrient G c).darts p ∧ p.length + edgeNorm G rem = edgeNorm G c

theorem hierholzerInv_def (c : Chain1 G) (base cur : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G) :
    HierholzerInv G c base cur p rem ↔
      pathAb G p + rem = c ∧
      (∀ d : G.toSerreGraph.E, 0 ≤ dartDeg G c d →
        0 ≤ dartDeg G rem d ∧ dartDeg G rem d ≤ dartDeg G c d) ∧
      IsAdmissible G (alphaOrient G c).darts p ∧
      p.length + edgeNorm G rem = edgeNorm G c := Iff.rfl

private theorem hierholzerInv_nil (c : Chain1 G) (v : G.toSerreGraph.V) :
    HierholzerInv G c v v (Quiver.Path.nil : G.toSerreGraph.Path v v) c := by
  refine ⟨by simp, fun _ hd ↦ ⟨hd, le_rfl⟩, ?_, by simp⟩
  rw [isAdmissible_def, TauCeti.SerreGraph.Path.darts_nil]; intro d hd; simp at hd

private theorem hierholzerInv_cons {c : Chain1 G} {base cur : G.toSerreGraph.V}
    {p : G.toSerreGraph.Path base cur} {rem : Chain1 G}
    (hinv : HierholzerInv G c base cur p rem) {e : G.toSerreGraph.E}
    (hmem : e ∈ (alphaOrient G rem).outDarts cur) :
    HierholzerInv G c base (G.toSerreGraph.tgt e)
      (p.cons ⟨e, ((PartialOrient.mem_outDarts_iff _ _ _).mp hmem).2, rfl⟩)
      (rem - dartChain G e) := by
  rcases hinv with ⟨hsum, hbd, hadm, hlen⟩
  have hpos : 0 < dartDeg G rem e :=
    (mem_alphaOrient_darts_iff G rem e).mp ((PartialOrient.mem_outDarts_iff _ _ _).mp hmem).1
  have hec : e ∈ (alphaOrient G c).darts :=
    (mem_alphaOrient_darts_iff G c e).mpr (dartDeg_pos_of_bound G hbd hpos)
  refine ⟨by rw [pathAb_cons, add_assoc, add_sub_cancel, hsum],
    dartDeg_sub_dartChain_bound G hbd hpos, ?_,
    by have := (edgeNorm_sub_dartChain_lt G hpos).1; rw [Quiver.Path.length_cons]; omega⟩
  rw [isAdmissible_def] at hadm ⊢; intro d hd
  rw [TauCeti.SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
  exact hd.elim (hadm d) (fun h ↦ h ▸ hec)

/-- Inner extension loop of `A:DCC` (`L282--288`): extends a walk along outgoing darts of
`\mfrako(\beta)` until `Out_{\mfrako(\beta)}(v) = \emptyset`. -/
noncomputable def hierholzerInner (base : G.toSerreGraph.V)
    {cur : G.toSerreGraph.V} (p : G.toSerreGraph.Path base cur) (rem : Chain1 G) :
    Σ v : G.toSerreGraph.V, G.toSerreGraph.Path base v × Chain1 G :=
  @dite _ (((alphaOrient G rem).outDarts cur).Nonempty) (Classical.propDecidable _)
    (fun h ↦
      let e : G.toSerreGraph.E := Classical.choose h
      have hsrc : G.toSerreGraph.src e = cur :=
        ((PartialOrient.mem_outDarts_iff _ _ _).mp (Classical.choose_spec h)).2
      hierholzerInner base (p.cons ⟨e, hsrc, rfl⟩) (rem - dartChain G e))
    (fun _ ↦ ⟨cur, p, rem⟩)
termination_by edgeNorm G rem
decreasing_by
  exact (edgeNorm_sub_dartChain_lt G ((mem_alphaOrient_darts_iff G rem _).mp
    ((PartialOrient.mem_outDarts_iff _ _ _).mp (Classical.choose_spec h)).1)).2

private theorem hierholzerInner_spec {c : Chain1 G} (base : G.toSerreGraph.V)
    {cur : G.toSerreGraph.V} (p : G.toSerreGraph.Path base cur) (rem : Chain1 G)
    (hinv : HierholzerInv G c base cur p rem) :
    let res := hierholzerInner G base p rem
    HierholzerInv G c base res.1 res.2.1 res.2.2 ∧
      (alphaOrient G res.2.2).outDarts res.1 = ∅ ∧ p.length ≤ res.2.1.length ∧
      (((alphaOrient G rem).outDarts cur).Nonempty → p.length < res.2.1.length) := by
  fun_induction hierholzerInner G base p rem with
  | case1 cur p rem h _ _ ih =>
    obtain ⟨h1, h2, h3, _⟩ := ih (hierholzerInv_cons G hinv (Classical.choose_spec h))
    exact ⟨h1, h2, Nat.le_of_succ_le h3, fun _ ↦ h3⟩
  | case2 cur p rem hno =>
    exact ⟨hinv, Set.not_nonempty_iff_eq_empty.mp hno, le_rfl, fun hne ↦ absurd hne hno⟩

/-- **Claim 1** (`A:DCC`, `L289`, `L303`): when `hierholzerInner` terminates under
`c ∈ H_1(G, ℤ)`, the resulting walk is closed at `base`. -/
theorem hierholzerInner_end_eq_base {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (base : G.toSerreGraph.V) {cur : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G)
    (hinv : HierholzerInv G c base cur p rem) :
    (hierholzerInner G base p rem).1 = base := by
  obtain ⟨hinv', hemp, _, _⟩ := hierholzerInner_spec G base p rem hinv
  generalize hierholzerInner G base p rem = res at hinv' hemp ⊢
  by_contra hne
  have hbal := vertexDeg_pathAb_end G (Ne.symm hne) res.2.1
  have hc0 := (mem_H1_iff G c).mp hcH1 res.1
  have hadd : vertexDeg G (pathAb G res.2.1) res.1 + vertexDeg G res.2.2 res.1 = 0 := by
    rw [← vertexDeg_add, hinv'.1, hc0]
  have hne_out := outDarts_alphaOrient_nonempty_of_vertexDeg_pos G
    (by omega : 0 < vertexDeg G res.2.2 res.1)
  rw [hemp] at hne_out; exact Set.not_nonempty_empty hne_out

/-- Construct the closed circuit and updated remainder after running `hierholzerInner`
(**Claim 1**, `A:DCC`, `L289`). -/
noncomputable def hierholzerInnerCircuit {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (base : G.toSerreGraph.V) {cur : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G)
    (hinv : HierholzerInv G c base cur p rem)
    (hpos : 0 < p.length ∨ ((alphaOrient G rem).outDarts cur).Nonempty) :
    Circuit G × Chain1 G :=
  let res := hierholzerInner G base p rem
  have hend : res.1 = base := hierholzerInner_end_eq_base G hcH1 base p rem hinv
  have hspec := hierholzerInner_spec G base p rem hinv
  have hlen : 0 < res.2.1.length := hpos.elim (fun hp ↦ lt_of_lt_of_le hp hspec.2.2.1)
    (fun hout ↦ lt_of_le_of_lt (Nat.zero_le _) (hspec.2.2.2 hout))
  let p' : G.toSerreGraph.Path base base := res.2.1.cast rfl hend
  have hadm' : IsAdmissible G (alphaOrient G c).darts p' :=
    (isAdmissible_def G _ _).mpr fun d hd ↦
      (isAdmissible_def G _ _).mp hspec.1.2.2.1 d
        (by rwa [TauCeti.SerreGraph.Path.darts_cast] at hd)
  ⟨circuitOfAdmissibleAlphaOrient G c p' (by rw [path_length_cast]; exact hlen) hadm', res.2.2⟩

theorem hierholzerInnerCircuit_inv {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (base : G.toSerreGraph.V) {cur : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G)
    (hinv : HierholzerInv G c base cur p rem)
    (hpos : 0 < p.length ∨ ((alphaOrient G rem).outDarts cur).Nonempty) :
    let out := hierholzerInnerCircuit G hcH1 base p rem hinv hpos
    HierholzerInv G c out.1.base out.1.base out.1.path out.2 := by
  dsimp only [hierholzerInnerCircuit, circuitOfAdmissibleAlphaOrient]
  rcases (hierholzerInner_spec G base p rem hinv).1 with ⟨h1, h2, h3, h4⟩
  refine ⟨by rw [pathAb_cast]; exact h1, h2, (isAdmissible_def G _ _).mpr fun d hd ↦ ?_,
    by rw [path_length_cast]; exact h4⟩
  rw [TauCeti.SerreGraph.Path.darts_cast] at hd; exact (isAdmissible_def G _ _).mp h3 d hd

theorem hierholzerInnerCircuit_lt {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (base : G.toSerreGraph.V) {cur : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path base cur) (rem : Chain1 G)
    (hinv : HierholzerInv G c base cur p rem)
    (hout : ((alphaOrient G rem).outDarts cur).Nonempty) :
    edgeNorm G (hierholzerInnerCircuit G hcH1 base p rem hinv (Or.inr hout)).2 <
      edgeNorm G rem := by
  have hspec := hierholzerInner_spec G base p rem hinv
  have h1 := hinv.2.2.2; have h2 := hspec.1.2.2.2; have h3 := hspec.2.2.2 hout
  dsimp only [hierholzerInnerCircuit]; omega

/-- Cyclic-translation search loop of `A:DCC` (`L290--294`): rotates `C` up to `C.length` steps
to locate a base vertex with a nonempty outgoing dart set in `\mfrako(\beta)`. -/
noncomputable def hierholzerRotate (rem : Chain1 G) (C : Circuit G) (k : ℕ) : Circuit G :=
  @dite _ (k < C.length ∧ ¬ ((alphaOrient G rem).outDarts C.base).Nonempty)
    (Classical.propDecidable _)
    (fun _ ↦ hierholzerRotate rem (C.translate 1) (k + 1)) (fun _ ↦ C)
termination_by C.length - k
decreasing_by rw [Circuit.length_translate]; omega

private theorem hierholzerRotate_inv {c : Chain1 G} (rem : Chain1 G) (C : Circuit G) (k : ℕ)
    (hinv : HierholzerInv G c C.base C.base C.path rem) :
    HierholzerInv G c (hierholzerRotate G rem C k).base
      (hierholzerRotate G rem C k).base (hierholzerRotate G rem C k).path rem := by
  fun_induction hierholzerRotate G rem C k with
  | case1 C k _ ih =>
    apply ih; rcases hinv with ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [← Circuit.ab_def, Circuit.ab_translate, Circuit.ab_def]; exact h1, h2,
      (isAdmissible_def G _ _).mpr fun d hd ↦ ?_,
      by rw [← Circuit.length_eq_path_length, Circuit.length_translate,
        Circuit.length_eq_path_length]; exact h4⟩
    rw [← Circuit.darts_def, Circuit.darts_translate, List.mem_rotate, Circuit.darts_def] at hd
    exact (isAdmissible_def G _ _).mp h3 d hd
  | case2 => exact hinv

private theorem hierholzerRotate_nonempty_of_exists (rem : Chain1 G) (C : Circuit G) (k : ℕ)
    (hex : ∃ j : ℕ, j < C.length - k ∧
      ((alphaOrient G rem).outDarts (C.translate (j : ℤ)).base).Nonempty) :
    ((alphaOrient G rem).outDarts (hierholzerRotate G rem C k).base).Nonempty := by
  fun_induction hierholzerRotate G rem C k with
  | case1 C k h ih =>
    obtain ⟨j, hjlt, hjout⟩ := hex
    cases j with
    | zero => simp only [Nat.cast_zero, Circuit.translate_zero] at hjout; exact absurd hjout h.2
    | succ j' =>
      refine ih ⟨j', by rw [Circuit.length_translate]; omega, ?_⟩
      rwa [Circuit.translate_add, show (1 : ℤ) + (j' : ℤ) = ((j' + 1 : ℕ) : ℤ) by omega]
  | case2 C k hno => obtain ⟨j, hjlt, _⟩ := hex; by_contra hemp; exact hno ⟨by omega, hemp⟩

private theorem suppEdges_eq_union_of_inv {c : Chain1 G} {C : Circuit G} {rem : Chain1 G}
    (hinv : HierholzerInv G c C.base C.base C.path rem) :
    suppEdges G c = suppEdges G C.ab ∪ suppEdges G rem := by
  rcases hinv with ⟨hsum, hbd, _, _⟩
  rw [← Circuit.ab_def] at hsum; ext e; rw [mem_union, mem_suppEdges_iff]
  constructor
  · rintro ⟨d, rfl, hpos⟩; rw [mem_suppEdges_iff, mem_suppEdges_iff]
    have : dartDeg G C.ab d + dartDeg G rem d = dartDeg G c d := by rw [← dartDeg_add, hsum]
    rcases lt_or_eq_of_le (hbd d hpos.le).2 with hlt | heq
    · exact Or.inl ⟨d, rfl, by omega⟩
    · exact Or.inr ⟨d, rfl, by omega⟩
  · rintro (he | he) <;> rw [mem_suppEdges_iff] at he <;> obtain ⟨d, rfl, hpos⟩ := he
    · rcases lt_trichotomy (dartDeg G c d) 0 with hlt | heq | hgt
      · exact ⟨G.toSerreGraph.rev d, by simp, by rw [dartDeg_rev]; omega⟩
      · have hcrev : dartDeg G c (G.toSerreGraph.rev d) = 0 := by rw [dartDeg_rev, heq, neg_zero]
        have hrem_rev := hbd (G.toSerreGraph.rev d) hcrev.ge; rw [dartDeg_rev, hcrev] at hrem_rev
        have : dartDeg G C.ab d + dartDeg G rem d = dartDeg G c d := by rw [← dartDeg_add, hsum]
        omega
      · exact ⟨d, rfl, hgt⟩
    · exact ⟨d, rfl, dartDeg_pos_of_bound G hbd hpos⟩

private theorem exists_mem_inter_suppGraph_of_isConnected {c : Chain1 G}
    (hconn : IsConnected G c) {C : Circuit G} {rem : Chain1 G}
    (hrem : rem ≠ 0) (hinv : HierholzerInv G c C.base C.base C.path rem) :
    ∃ u : α, u ∈ V(suppGraph G C.ab) ∧ u ∈ V(suppGraph G rem) := by
  have hCab_ne : C.ab ≠ 0 := by
    rw [Circuit.ab_def]; exact pathAb_ne_zero_of_isAdmissible G C.nonempty hinv.2.2.1
  obtain ⟨x, hx⟩ := (vertexSet_suppGraph_nonempty_iff G C.ab).mpr hCab_ne
  obtain ⟨y, hy⟩ := (vertexSet_suppGraph_nonempty_iff G rem).mpr hrem
  have hx_c : x ∈ V(suppGraph G c) := by
    rw [vertexSet_suppGraph] at hx ⊢; obtain ⟨e, he, hinc⟩ := hx
    exact ⟨e, (suppEdges_eq_union_of_inv G hinv).symm ▸ Or.inl he, hinc⟩
  have hy_c : y ∈ V(suppGraph G c) := by
    rw [vertexSet_suppGraph] at hy ⊢; obtain ⟨e, he, hinc⟩ := hy
    exact ⟨e, (suppEdges_eq_union_of_inv G hinv).symm ▸ Or.inr he, hinc⟩
  refine ((isConnected_def G c).mp hconn |>.reachable hx_c hy_c).elim fun w ↦ ?_
  clear hx_c hy_c
  induction w with
  | nil => exact ⟨_, hx, hy⟩
  | @cons a b z e hlink _ ih =>
    have he_supp : e ∈ suppEdges G c := by rw [← edgeSet_suppGraph G c]; exact hlink.edge_mem
    have hGlink := (suppGraph_le G c).isLink_mono hlink
    rcases (mem_union _ _ _).mp ((suppEdges_eq_union_of_inv G hinv) ▸ he_supp) with he1 | he2
    · exact ih (by rw [vertexSet_suppGraph]; exact ⟨e, he1, hGlink.inc_right⟩) hy
    · exact ⟨a, hx, by rw [vertexSet_suppGraph]; exact ⟨e, he2, hGlink.inc_left⟩⟩

private theorem exists_dart_src_eq_of_mem_suppGraph (C : Circuit G) {u : α}
    (hu : u ∈ V(suppGraph G C.ab)) :
    ∃ d ∈ C.darts, (G.toSerreGraph.src d).1 = u := by
  rw [vertexSet_suppGraph] at hu; obtain ⟨e, he_supp, w, hw⟩ := hu
  obtain ⟨d₀, hd₀e, hpos⟩ := (mem_suppEdges_iff G C.ab e).mp he_supp
  have hex_dart : ∃ d ∈ C.darts, d.1.1 = e := by
    by_contra hnone; push Not at hnone
    have hall : ∀ ds : List G.toSerreGraph.E, (∀ d ∈ ds, d.1.1 ≠ e) →
        dartDeg G (ds.map (dartChain G)).sum d₀ = 0 := fun ds ↦ by
      induction ds with
      | nil => intro _; simp
      | cons d ds ih =>
        intro h
        have hd1 : d₀ ≠ d := fun heq ↦ h d List.mem_cons_self
          (hd₀e ▸ congrArg (fun x : G.toSerreGraph.E ↦ x.1.1) heq.symm)
        have hd2 : d₀ ≠ G.toSerreGraph.rev d := fun heq ↦ h d List.mem_cons_self
          (hd₀e ▸ by simpa using congrArg (fun x : G.toSerreGraph.E ↦ x.1.1) heq.symm)
        rw [List.map_cons, List.sum_cons, dartDeg_add, dartDeg_dartChain_of_ne G hd1 hd2,
          ih fun x hx ↦ h x (List.mem_cons_of_mem d hx), zero_add]
    have h0 := hall C.darts hnone
    rw [Circuit.darts_def, ← pathAb_eq_sum_darts, ← Circuit.ab_def] at h0; omega
  obtain ⟨d, hd_mem, rfl⟩ := hex_dart
  rcases G.eq_or_eq_of_isLink_of_isLink hw
      ((G.toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)) with rfl | rfl
  · exact ⟨d, hd_mem, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd_mem
    by_cases hsucc : i + 1 < C.darts.length
    · exact ⟨C.darts[i + 1], List.getElem_mem hsucc,
        by rw [← (List.isChain_iff_getElem.mp C.isChain_darts) i hsucc]⟩
    · have hlast : C.darts[i] = C.darts.getLast C.darts_ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact ⟨C.darts.head C.darts_ne_nil, List.head_mem C.darts_ne_nil,
        by rw [C.head_src_eq_base, ← C.getLast_tgt_eq_base, ← hlast]⟩

private theorem translate_base_eq_getElem (C : Circuit G) {k : ℕ} (hk : k < C.length) :
    (C.translate k).base =
      G.toSerreGraph.src (C.darts[k]'(C.length_darts ▸ hk)) := by
  have hmod : (((k : ℤ) % (C.length : ℤ)).toNat) = k := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk), Int.toNat_natCast]
  have h0 : 0 < (C.translate k).darts.length := by
    rw [(C.translate k).length_darts, Circuit.length_translate]
    exact C.length_eq_path_length ▸ C.nonempty
  rw [← (C.translate k).head_src_eq_base, ← List.getElem_zero h0]
  simp only [Circuit.darts_translate, hmod, List.getElem_rotate, Nat.zero_add,
    Nat.mod_eq_of_lt (C.length_darts ▸ hk)]

/-- **Claim 2** (`A:DCC`, `L295`, `L305`): when `c ∈ H_1(G, ℤ)` is connected and `rem ≠ 0`,
rotating `C` locates a vertex with nonempty `Out_{\mfrako(rem)}`. -/
theorem hierholzerRotate_outDarts_nonempty {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (hconn : IsConnected G c) (C : Circuit G) (rem : Chain1 G)
    (hinv : HierholzerInv G c C.base C.base C.path rem) (hrem : rem ≠ 0) :
    ((alphaOrient G rem).outDarts (hierholzerRotate G rem C 0).base).Nonempty := by
  obtain ⟨u, huC, _⟩ := exists_mem_inter_suppGraph_of_isConnected G hconn hrem hinv
  obtain ⟨d, hd_mem, hdu⟩ := exists_dart_src_eq_of_mem_suppGraph G C huC
  obtain ⟨k, hk_dart, hdk⟩ := List.mem_iff_getElem.mp hd_mem
  have hk : k < C.length := by rw [← C.length_darts]; exact hk_dart
  have hbase : (C.translate k).base.1 = u := by
    rw [translate_base_eq_getElem G C hk, hdk, hdu]
  have hremH1 : rem ∈ H1 G := (mem_H1_iff G rem).mpr fun v ↦ by
    have h1 := (mem_H1_iff G c).mp hcH1 v; have h2 := (mem_H1_iff G C.ab).mp C.ab_mem_H1 v
    have hsum := hinv.1; rw [← Circuit.ab_def] at hsum; rw [← hsum, vertexDeg_add] at h1; omega
  exact hierholzerRotate_nonempty_of_exists G rem C 0
    ⟨k, by omega, outDarts_alphaOrient_nonempty_of_mem_H1 G hremH1 (by rwa [hbase])⟩

/-- Outer loop of `A:DCC` (`L281--295`): alternates `hierholzerRotate` and `hierholzerInner`
until the residual chain vanishes. -/
noncomputable def hierholzerLoop {c : Chain1 G} (hcH1 : c ∈ H1 G) (hconn : IsConnected G c)
    (C : Circuit G) (rem : Chain1 G)
    (hinv : HierholzerInv G c C.base C.base C.path rem) : Circuit G :=
  @dite _ (rem = 0) (Classical.propDecidable _)
    (fun _ ↦ C)
    (fun hrem ↦
      let C' := hierholzerRotate G rem C 0
      have hinv' := hierholzerRotate_inv G rem C 0 hinv
      have hout := hierholzerRotate_outDarts_nonempty G hcH1 hconn C rem hinv hrem
      let next := hierholzerInnerCircuit G hcH1 C'.base C'.path rem hinv' (Or.inr hout)
      hierholzerLoop hcH1 hconn next.1 next.2
        (hierholzerInnerCircuit_inv G hcH1 C'.base C'.path rem hinv' (Or.inr hout)))
termination_by edgeNorm G rem
decreasing_by
  exact hierholzerInnerCircuit_lt G hcH1 _ _ rem (hierholzerRotate_inv G rem C 0 hinv)
    (hierholzerRotate_outDarts_nonempty G hcH1 hconn C rem hinv hrem)

/-- **Claim 3** (`A:DCC`, `L296`, `L307`): `hierholzerLoop` exits with remainder `0`. -/
theorem hierholzerLoop_inv {c : Chain1 G} (hcH1 : c ∈ H1 G) (hconn : IsConnected G c)
    (C : Circuit G) (rem : Chain1 G)
    (hinv : HierholzerInv G c C.base C.base C.path rem) :
    HierholzerInv G c (hierholzerLoop G hcH1 hconn C rem hinv).base
      (hierholzerLoop G hcH1 hconn C rem hinv).base
      (hierholzerLoop G hcH1 hconn C rem hinv).path 0 := by
  fun_induction hierholzerLoop G hcH1 hconn C rem hinv <;> assumption

/-- Generalized Hierholzer's algorithm (`A:DCC`, `L266--299`): given nonzero `c ∈ H_1(G, ℤ)`
with connected support, constructs a direction-consistent circuit in `C_G(c, \Vert c \Vert)`. -/
noncomputable def hierholzerDetect {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    (hconn : IsConnected G c) : Circuit G :=
  let hv0 := (vertexSet_suppGraph_nonempty_iff G c).mpr hc
  let v : G.toSerreGraph.V :=
    ⟨Classical.choose hv0, (suppGraph_le G c).vertexSet_mono (Classical.choose_spec hv0)⟩
  have hout := outDarts_alphaOrient_nonempty_of_mem_H1 G hcH1 (v := v) (Classical.choose_spec hv0)
  have hinv0 := hierholzerInv_nil G c v
  let init := hierholzerInnerCircuit G hcH1 v Quiver.Path.nil c hinv0 (Or.inr hout)
  hierholzerLoop G hcH1 hconn init.1 init.2
    (hierholzerInnerCircuit_inv G hcH1 v Quiver.Path.nil c hinv0 (Or.inr hout))

/-- `hierholzerDetect` returns a circuit in `C_G(c, \Vert c \Vert)` (**Claim 3**, `L296`). -/
theorem hierholzerDetect_mem {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    (hconn : IsConnected G c) :
    hierholzerDetect G hc hcH1 hconn ∈ circuitSetOfClassLen G c (edgeNorm G c) := by
  have h : HierholzerInv G c (hierholzerDetect G hc hcH1 hconn).base
      (hierholzerDetect G hc hcH1 hconn).base (hierholzerDetect G hc hcH1 hconn).path 0 :=
    hierholzerLoop_inv G hcH1 hconn _ _ _
  rw [mem_circuitSetOfClassLen_iff]
  refine ⟨?_, by have hs := h.1; rw [add_zero, ← Circuit.ab_def] at hs; exact hs⟩
  have hl := h.2.2.2; rw [edgeNorm_zero, add_zero, ← Circuit.length_eq_path_length] at hl
  exact hl

/-- The circuit constructed by `hierholzerDetect` is direction-consistent (`A:DCC`, `L271`). -/
theorem hierholzerDetect_isDirectionConsistent {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    (hconn : IsConnected G c) :
    IsDirectionConsistent G (hierholzerDetect G hc hcH1 hconn).path :=
  isDirectionConsistent_of_mem_circuitSetOfClassLen G (hierholzerDetect_mem G hc hcH1 hconn)

/-- **Theorem `T:DCC`** (`L258--260`): for a nonzero circulation `α ∈ H_1(G, ℤ)`,
`C_G(α, \Vert α \Vert)` is nonempty if and only if `α` is connected. -/
theorem nonempty_circuitSetOfClassLen_iff_isConnected {c : Chain1 G} (hc : c ≠ 0)
    (hcH1 : c ∈ H1 G) :
    (circuitSetOfClassLen G c (edgeNorm G c)).Nonempty ↔ IsConnected G c :=
  ⟨isConnected_of_nonempty_circuitSetOfClassLen G hc,
   fun hconn ↦ ⟨hierholzerDetect G hc hcH1 hconn, hierholzerDetect_mem G hc hcH1 hconn⟩⟩

end HierholzerAlgorithm

/-! ### Concrete `K_4` Example (`E:K4-detect`, `F:K4`, `L311--386`) -/

section K4Example

/-- Complete graph `K_4` on `Fin 4` (`v_1..v_4` as `0..3`, `E:K4-detect`, `F:K4`). -/
def k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) where
  vertexSet := Set.univ
  IsLink e x y := x ≠ y ∧ e = s(x, y)
  edgeSet := {e : Sym2 (Fin 4) | ¬ e.IsDiag}
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.2.symm.trans h2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
      refine ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨u, v, huv, heq⟩ hxy ↦ ?_⟩
      rw [hxy, Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem k4Graph_vertexSet : V(k4Graph) = Set.univ := by rw [k4Graph]
@[simp] theorem k4Graph_isLink (e : Sym2 (Fin 4)) (x y : Fin 4) :
    k4Graph.IsLink e x y ↔ x ≠ y ∧ e = s(x, y) := by rw [k4Graph]
@[simp] theorem k4Graph_edgeSet : E(k4Graph) = {e : Sym2 (Fin 4) | ¬ e.IsDiag} := by rw [k4Graph]

/-- Canonical vertex coercion `Fin 4 → V(k4Graph)`. -/
@[expose] def k4Vert (i : Fin 4) : k4Graph.toSerreGraph.V :=
  ⟨i, by rw [k4Graph_vertexSet]; exact Set.mem_univ i⟩

private noncomputable def k4Arrow (i j : Fin 4) (hij : i ≠ j) :
    Quiver.Hom (V := k4Graph.toSerreGraph.V) (k4Vert i) (k4Vert j) :=
  k4Graph.toSerreGraphArrow
    ⟨s(i, j), by rw [k4Graph_edgeSet, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]; exact hij⟩
    (k4Vert i) (k4Vert j) ((k4Graph_isLink _ _ _).mpr ⟨hij, rfl⟩)

/-- Dart `e_{12}` (`v_1 → v_2`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart12 : k4Graph.toSerreGraph.E := (k4Arrow 0 1 (by decide)).1
/-- Dart `e_{14}` (`v_1 → v_4`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart14 : k4Graph.toSerreGraph.E := (k4Arrow 0 3 (by decide)).1
/-- Dart `e_{24}` (`v_2 → v_4`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart24 : k4Graph.toSerreGraph.E := (k4Arrow 1 3 (by decide)).1
/-- Dart `e_{31}` (`v_3 → v_1`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart31 : k4Graph.toSerreGraph.E := (k4Arrow 2 0 (by decide)).1
/-- Dart `e_{32}` (`v_3 → v_2`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart32 : k4Graph.toSerreGraph.E := (k4Arrow 2 1 (by decide)).1
/-- Dart `e_{43}` (`v_4 → v_3`) in `k4Graph` (`F:K4`(a)). -/
noncomputable def k4Dart43 : k4Graph.toSerreGraph.E := (k4Arrow 3 2 (by decide)).1

private theorem k4Arrow_edge (i j : Fin 4) (hij : i ≠ j) :
    (k4Arrow i j hij).1.1.1 = s(i, j) := by rw [k4Arrow, Graph.toSerreGraphArrow_edge]
private theorem k4Arrow_src (i j : Fin 4) (hij : i ≠ j) :
    k4Graph.toSerreGraph.src (k4Arrow i j hij).1 = k4Vert i := (k4Arrow i j hij).2.1
private theorem k4Arrow_tgt (i j : Fin 4) (hij : i ≠ j) :
    k4Graph.toSerreGraph.tgt (k4Arrow i j hij).1 = k4Vert j := (k4Arrow i j hij).2.2
private theorem k4Link {i j k : Fin 4} (h₁ : i ≠ j) (h₂ : j ≠ k) :
    k4Graph.toSerreGraph.tgt (k4Arrow i j h₁).1 =
      k4Graph.toSerreGraph.src (k4Arrow j k h₂).1 :=
  (k4Arrow_tgt i j h₁).trans (k4Arrow_src j k h₂).symm

/-- Circulation `\alpha = e_{12} + e_{14} + 2 e_{24} + 2 e_{31} + e_{32} + 3 e_{43}` on `K_4`
(`E:K4-detect`, `L385`). -/
noncomputable def k4Alpha : Chain1 k4Graph :=
  dartChain k4Graph k4Dart12 + dartChain k4Graph k4Dart14 +
    (2 : ℤ) • dartChain k4Graph k4Dart24 + (2 : ℤ) • dartChain k4Graph k4Dart31 +
    dartChain k4Graph k4Dart32 + (3 : ℤ) • dartChain k4Graph k4Dart43

private theorem k4_vertexDeg_dart (i j : Fin 4) (hij : i ≠ j) (v : k4Graph.toSerreGraph.V) :
    vertexDeg k4Graph (dartChain k4Graph (k4Arrow i j hij).1) v =
      (if i = v.1 then (1 : ℤ) else 0) - (if j = v.1 then 1 else 0) := by
  have hs0 := k4Arrow_src i j hij; have ht0 := k4Arrow_tgt i j hij
  have hne : k4Graph.toSerreGraph.src (k4Arrow i j hij).1 ≠
      k4Graph.toSerreGraph.tgt (k4Arrow i j hij).1 := by
    rw [hs0, ht0]; exact fun h ↦ hij (congrArg Subtype.val h)
  by_cases hiv : i = v.1
  · have hjv : j ≠ v.1 := fun h ↦ hij (hiv.trans h.symm)
    rw [show vertexDeg k4Graph (dartChain k4Graph _) v = 1 by
      rw [← hs0.trans (Subtype.ext hiv)]; exact vertexDeg_dartChain_src_of_ne k4Graph hne]
    simp [hiv, hjv]
  · by_cases hjv : j = v.1
    · rw [show vertexDeg k4Graph (dartChain k4Graph _) v = -1 by
        rw [← ht0.trans (Subtype.ext hjv)]; exact vertexDeg_dartChain_tgt_of_ne k4Graph hne]
      simp [hiv, hjv]
    · rw [vertexDeg_dartChain_of_ne k4Graph
        (fun h ↦ hiv (congrArg Subtype.val (hs0.symm.trans h)))
        (fun h ↦ hjv (congrArg Subtype.val (ht0.symm.trans h)))]; simp [hiv, hjv]

/-- `k4Alpha ∈ H_1(K_4, ℤ)` (`E:K4-detect`, `L385`). -/
theorem k4Alpha_mem_H1 : k4Alpha ∈ H1 k4Graph := by
  rw [mem_H1_iff]; intro v; rw [k4Alpha]
  simp only [vertexDeg_add, vertexDeg_smul, k4Dart12, k4Dart14, k4Dart24, k4Dart31,
    k4Dart32, k4Dart43, k4_vertexDeg_dart]
  generalize v.1 = i; fin_cases i <;> decide

private theorem k4_dartDeg_ite {i₁ j₁ i₂ j₂ : Fin 4} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    dartDeg k4Graph (dartChain k4Graph (k4Arrow i₁ j₁ h₁).1) (k4Arrow i₂ j₂ h₂).1 =
      if (i₁, j₁) = (j₂, i₂) then -1 else if s(i₁, j₁) = s(i₂, j₂) then 1 else 0 := by
  by_cases hs : s(i₁, j₁) = s(i₂, j₂)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [show (i₁, j₁) ≠ (j₁, i₁) from fun h ↦ h₁ (congrArg Prod.fst h)]
    · have hrev : (k4Arrow i₁ j₁ h₁).1 = k4Graph.toSerreGraph.rev (k4Arrow j₁ i₁ h₂).1 := by
        have hs₁ := k4Arrow_src i₁ j₁ h₁; have hs₂ := k4Arrow_src j₁ i₁ h₂
        have heq : (k4Arrow i₁ j₁ h₁).1.1 = (k4Arrow j₁ i₁ h₂).1.1 := Subtype.ext
          ((k4Arrow_edge i₁ j₁ h₁).trans ((k4Arrow_edge j₁ i₁ h₂).trans Sym2.eq_swap).symm)
        generalize (k4Arrow i₁ j₁ h₁).1 = d₁ at hs₁ heq ⊢
        generalize (k4Arrow j₁ i₁ h₂).1 = d₂ at hs₂ heq ⊢
        obtain ⟨e₁, b₁⟩ := d₁; obtain ⟨e₂, b₂⟩ := d₂; dsimp only at heq; subst heq
        cases b₁ <;> cases b₂ <;>
          first | rfl | exact absurd (congrArg Subtype.val (hs₁.symm.trans hs₂)) h₁
      rw [hrev, dartChain_rev, dartDeg_neg, dartDeg_dartChain_self]; simp only [↓reduceIte]
  · have hno : (i₁, j₁) ≠ (j₂, i₂) := fun h ↦ by cases h; exact hs Sym2.eq_swap
    simp only [hno, hs, ↓reduceIte]
    refine dartDeg_dartChain_of_ne k4Graph
      (fun h ↦ hs (by simpa [k4Arrow_edge, eq_comm] using congrArg (fun d ↦ d.1.1) h))
      (fun h ↦ hs (by simpa [k4Arrow_edge, eq_comm] using congrArg (fun d ↦ d.1.1) h))

theorem k4Alpha_dartDeg_12 : dartDeg k4Graph k4Alpha k4Dart12 = 1 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide
theorem k4Alpha_dartDeg_14 : dartDeg k4Graph k4Alpha k4Dart14 = 1 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide
theorem k4Alpha_dartDeg_24 : dartDeg k4Graph k4Alpha k4Dart24 = 2 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide
theorem k4Alpha_dartDeg_31 : dartDeg k4Graph k4Alpha k4Dart31 = 2 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide
theorem k4Alpha_dartDeg_32 : dartDeg k4Graph k4Alpha k4Dart32 = 1 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide
theorem k4Alpha_dartDeg_43 : dartDeg k4Graph k4Alpha k4Dart43 = 3 := by
  rw [k4Alpha]; simp only [dartDeg_add, dartDeg_smul, k4Dart12, k4Dart14, k4Dart24,
    k4Dart31, k4Dart32, k4Dart43, k4_dartDeg_ite]; decide

/-- `k4Alpha` is nonzero (`E:K4-detect`, `L385`). -/
theorem k4Alpha_ne_zero : k4Alpha ≠ 0 := fun h ↦ by
  have h1 := k4Alpha_dartDeg_12; rw [h, dartDeg_zero] at h1; omega

private theorem k4_mem_suppEdges {x y : Fin 4} (hxy : x ≠ y) :
    s(x, y) ∈ suppEdges k4Graph k4Alpha := by
  have hk (d : k4Graph.toSerreGraph.E) (hd : 0 < dartDeg k4Graph k4Alpha d)
      {i j : Fin 4} (he₁ : d.1.1 = s(i, j)) (he₂ : s(i, j) = s(x, y)) :
      s(x, y) ∈ suppEdges k4Graph k4Alpha :=
    (mem_suppEdges_iff _ _ _).mpr ⟨d, he₁.trans he₂, hd⟩
  fin_cases x <;> fin_cases y <;> first
    | exact absurd rfl hxy
    | exact hk k4Dart12 (by rw [k4Alpha_dartDeg_12]; omega) (k4Arrow_edge 0 1 _) (by decide)
    | exact hk k4Dart14 (by rw [k4Alpha_dartDeg_14]; omega) (k4Arrow_edge 0 3 _) (by decide)
    | exact hk k4Dart24 (by rw [k4Alpha_dartDeg_24]; omega) (k4Arrow_edge 1 3 _) (by decide)
    | exact hk k4Dart31 (by rw [k4Alpha_dartDeg_31]; omega) (k4Arrow_edge 2 0 _) (by decide)
    | exact hk k4Dart32 (by rw [k4Alpha_dartDeg_32]; omega) (k4Arrow_edge 2 1 _) (by decide)
    | exact hk k4Dart43 (by rw [k4Alpha_dartDeg_43]; omega) (k4Arrow_edge 3 2 _) (by decide)

/-- `k4Alpha` is universal on `k4Graph`: every edge of `K_4` is supported. -/
theorem k4Alpha_isUniversal : IsUniversal k4Graph k4Alpha := by
  rw [isUniversal_def]; apply Graph.ext
  · ext v
    have hne : v ≠ v + 1 := by revert v; decide
    simp only [vertexSet_suppGraph, k4Graph_vertexSet, mem_univ, iff_true, Set.mem_ofPred_eq]
    exact ⟨s(v, v + 1), k4_mem_suppEdges hne, ⟨v + 1, by simp [hne]⟩⟩
  · intro e x y
    refine ⟨fun h ↦ (suppGraph_le k4Graph k4Alpha).isLink_mono h, fun h ↦ ?_⟩
    rw [k4Graph_isLink] at h
    have hed := h.2 ▸ k4_mem_suppEdges h.1; rw [← edgeSet_suppGraph] at hed
    exact ((suppGraph_le k4Graph k4Alpha).isLink_iff hed).mpr ((k4Graph_isLink _ _ _).mpr h)

/-- `k4Alpha` is a connected circulation and a nowhere-zero flow on `k4Graph` (`E:K4-detect`). -/
theorem k4Alpha_isFlow : IsFlow k4Graph k4Alpha :=
  (isFlow_iff k4Graph k4Alpha).mpr ⟨k4Alpha_isUniversal, k4Alpha_mem_H1⟩

theorem k4Alpha_isConnected : IsConnected k4Graph k4Alpha := by
  rw [isConnected_def, (isUniversal_def k4Graph k4Alpha).mp k4Alpha_isUniversal,
    Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact Graph.Reachable.refl (Set.mem_univ x)
  · exact ((k4Graph_isLink s(x, y) x y).mpr ⟨hxy, rfl⟩).reachable

private theorem k4Dart_mem_alphaOrient {d : k4Graph.toSerreGraph.E}
    (hd : d ∈ [k4Dart12, k4Dart14, k4Dart24, k4Dart31, k4Dart32, k4Dart43]) :
    d ∈ (alphaOrient k4Graph k4Alpha).darts := by
  rw [mem_alphaOrient_darts_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [k4Alpha_dartDeg_12, k4Alpha_dartDeg_14, k4Alpha_dartDeg_24,
      k4Alpha_dartDeg_31, k4Alpha_dartDeg_32, k4Alpha_dartDeg_43]

private noncomputable def k4CircuitOfDarts (ds : List k4Graph.toSerreGraph.E) (hne : ds ≠ [])
    (hsub : ∀ d ∈ ds, d ∈ [k4Dart12, k4Dart14, k4Dart24, k4Dart31, k4Dart32, k4Dart43])
    (hchain : ds.IsChain (fun d₁ d₂ ↦ k4Graph.toSerreGraph.tgt d₁ = k4Graph.toSerreGraph.src d₂))
    (hclose : k4Graph.toSerreGraph.tgt (ds.getLast hne) =
      k4Graph.toSerreGraph.src (ds.head hne)) : Circuit k4Graph :=
  have hmem := fun d hd ↦ k4Dart_mem_alphaOrient (hsub d hd)
  Circuit.ofDarts k4Graph ds hne hchain hclose
    (isChain_ne_rev_of_subset k4Graph _ (fun _ hd ↦ alphaOrient_darts_disjoint_rev k4Graph _ hd)
      ds hmem) (fun heq ↦ alphaOrient_darts_disjoint_rev k4Graph k4Alpha
        (hmem _ (List.getLast_mem hne)) (heq ▸ hmem _ (List.head_mem hne)))

/-- Initial circuit `P_1 = e_{14} e_{43} e_{31} e_{12} e_{24} e_{43} e_{31}` of length `7`
in Example `E:K4-detect` (`L385`). -/
noncomputable def k4P1 : Circuit k4Graph :=
  k4CircuitOfDarts [k4Dart14, k4Dart43, k4Dart31, k4Dart12, k4Dart24, k4Dart43, k4Dart31]
    (by simp) (by simp)
    (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _⟩)
    (k4Link _ _)

theorem k4P1_darts :
    k4P1.darts = [k4Dart14, k4Dart43, k4Dart31, k4Dart12, k4Dart24, k4Dart43, k4Dart31] := by
  dsimp only [k4P1, k4CircuitOfDarts]; exact Circuit.darts_ofDarts _ _ _ _ _ _ _
theorem k4P1_length : k4P1.length = 7 := by rw [← k4P1.length_darts, k4P1_darts]; rfl
theorem k4P1_base : k4P1.base = k4Vert 0 := by
  rw [← k4P1.head_src_eq_base, show k4P1.darts.head k4P1.darts_ne_nil = k4Dart14 by
    simp [k4P1_darts]]; exact k4Arrow_src 0 3 _

/-- Translated circuit `P_2 = t_1(P_1)` starting at `v_4` (`E:K4-detect`, `L385`). -/
noncomputable def k4P2 : Circuit k4Graph := k4P1.translate 1

theorem k4P2_darts :
    k4P2.darts = [k4Dart43, k4Dart31, k4Dart12, k4Dart24, k4Dart43, k4Dart31, k4Dart14] := by
  rw [k4P2, Circuit.darts_translate, k4P1_length,
    show ((1 : ℤ) % ((7 : ℕ) : ℤ)).toNat = 1 by decide, k4P1_darts]; rfl
theorem k4P2_base : k4P2.base = k4Vert 3 := by
  rw [← k4P2.head_src_eq_base, show k4P2.darts.head k4P2.darts_ne_nil = k4Dart43 by
    simp [k4P2_darts]]; exact k4Arrow_src 3 2 _

/-- Remainder `1`-chain `\beta = \alpha - P_1^{ab} = e_{24} + e_{32} + e_{43}` (`E:K4-detect`). -/
noncomputable def k4Rem : Chain1 k4Graph :=
  dartChain k4Graph k4Dart24 + dartChain k4Graph k4Dart32 + dartChain k4Graph k4Dart43

theorem k4P1_ab_add_k4Rem : k4P1.ab + k4Rem = k4Alpha := by
  rw [Circuit.ab_def, pathAb_eq_sum_darts, ← Circuit.darts_def, k4P1_darts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k4Rem, k4Alpha]
  abel

private theorem dartDeg_dartChain_le_zero_of_ne {d d₀ : k4Graph.toSerreGraph.E} (hne : d ≠ d₀) :
    dartDeg k4Graph (dartChain k4Graph d₀) d ≤ 0 := by
  by_cases hr : d = k4Graph.toSerreGraph.rev d₀
  · rw [hr, dartDeg_rev, dartDeg_dartChain_self]; omega
  · rw [dartDeg_dartChain_of_ne k4Graph hne hr]

theorem k4Rem_outDarts_v1_empty : (alphaOrient k4Graph k4Rem).outDarts k4P1.base = ∅ := by
  ext d; simp only [PartialOrient.mem_outDarts_iff, mem_alphaOrient_darts_iff, k4P1_base,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hpos hsrc; rw [k4Rem, dartDeg_add, dartDeg_add] at hpos
  have hmem : d = k4Dart24 ∨ d = k4Dart32 ∨ d = k4Dart43 := by
    by_contra hnot; push Not at hnot
    have := dartDeg_dartChain_le_zero_of_ne hnot.1
    have := dartDeg_dartChain_le_zero_of_ne hnot.2.1
    have := dartDeg_dartChain_le_zero_of_ne hnot.2.2; omega
  rcases hmem with rfl | rfl | rfl <;>
    [rw [k4Dart24, k4Arrow_src] at hsrc; rw [k4Dart32, k4Arrow_src] at hsrc;
      rw [k4Dart43, k4Arrow_src] at hsrc] <;> exact absurd (congrArg Subtype.val hsrc) (by decide)

theorem k4Dart43_mem_k4Rem_outDarts :
    k4Dart43 ∈ (alphaOrient k4Graph k4Rem).outDarts k4P2.base := by
  rw [PartialOrient.mem_outDarts_iff, mem_alphaOrient_darts_iff, k4P2_base]
  refine ⟨?_, by rw [k4Dart43, k4Arrow_src]⟩
  rw [k4Rem, dartDeg_add, dartDeg_add, k4Dart43, k4Dart24, k4Dart32,
    k4_dartDeg_ite, k4_dartDeg_ite, k4_dartDeg_ite]; decide

theorem hierholzerRotate_k4P1 : hierholzerRotate k4Graph k4Rem k4P1 0 = k4P2 := by
  have h0 : 0 < k4P1.length ∧ ¬ ((alphaOrient k4Graph k4Rem).outDarts k4P1.base).Nonempty := by
    rw [k4P1_length, k4Rem_outDarts_v1_empty]; exact ⟨by omega, Set.not_nonempty_empty⟩
  have h1 : ¬ (1 < k4P2.length ∧ ¬ ((alphaOrient k4Graph k4Rem).outDarts k4P2.base).Nonempty) :=
    fun h ↦ h.2 ⟨k4Dart43, k4Dart43_mem_k4Rem_outDarts⟩
  rw [hierholzerRotate, dite_eq_left_of_eq_true (eq_true h0), ← k4P2,
    hierholzerRotate, dite_eq_right_of_eq_false (eq_false h1)]

/-- Completed direction-consistent circuit
`C = e_{43} e_{31} e_{12} e_{24} e_{43} e_{31} e_{14} e_{43} e_{32} e_{24}` of length `10`
in Example `E:K4-detect` (`L385`). -/
noncomputable def k4C : Circuit k4Graph :=
  k4CircuitOfDarts [k4Dart43, k4Dart31, k4Dart12, k4Dart24, k4Dart43, k4Dart31, k4Dart14,
      k4Dart43, k4Dart32, k4Dart24] (by simp) (by simp)
    (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _,
          k4Link _ _, k4Link _ _, k4Link _ _, k4Link _ _⟩) (k4Link _ _)

theorem k4C_darts : k4C.darts = [k4Dart43, k4Dart31, k4Dart12, k4Dart24, k4Dart43, k4Dart31,
    k4Dart14, k4Dart43, k4Dart32, k4Dart24] := by
  dsimp only [k4C, k4CircuitOfDarts]; exact Circuit.darts_ofDarts _ _ _ _ _ _ _
theorem k4C_length : k4C.length = 10 := by rw [← k4C.length_darts, k4C_darts]; rfl
theorem k4C_ab : k4C.ab = k4Alpha := by
  rw [Circuit.ab_def, pathAb_eq_sum_darts, ← Circuit.darts_def, k4C_darts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k4Alpha]; abel

/-- Unweighted `L^1` norm `\Vert \alpha \Vert = 10` (`E:K4-detect`, `L385`). -/
theorem k4Alpha_edgeNorm : edgeNorm k4Graph k4Alpha = 10 := by
  have hm : IsMetric k4Graph (fun _ ↦ (1 : ℝ)) := (isMetric_def _ _).mpr fun _ _ ↦ zero_lt_one
  have heq := (l1Norm_pathAb_eq_pathLength_iff k4Graph (fun _ ↦ (1 : ℝ)) hm k4C.path).mpr
    fun d hd ↦ by
      rw [← Circuit.ab_def, k4C_ab, ← mem_alphaOrient_darts_iff]; apply k4Dart_mem_alphaOrient
      rw [← Circuit.darts_def, k4C_darts] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; tauto
  rw [l1Norm_one_eq_edgeNorm, pathLength_one, ← Circuit.ab_def, k4C_ab,
    ← Circuit.length_eq_path_length, k4C_length] at heq; exact_mod_cast heq

/-- Verification of Example `E:K4-detect` (`L385`): `k4C ∈ C_{K_4}(\alpha, 10)` and `k4C` is
direction-consistent. -/
theorem k4C_mem_circuitSetOfClassLen : k4C ∈ circuitSetOfClassLen k4Graph k4Alpha 10 := by
  rw [mem_circuitSetOfClassLen_iff]; exact ⟨k4C_length, k4C_ab⟩

theorem k4C_isDirectionConsistent : IsDirectionConsistent k4Graph k4C.path :=
  isDirectionConsistent_of_mem_circuitSetOfClassLen k4Graph
    (k4Alpha_edgeNorm ▸ k4C_mem_circuitSetOfClassLen)

end K4Example

end Papers.arxiv_2503_09087
