module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.ColoringGadget
public import Papers.arxiv_2509_06003.ComplexityDefs
public import PaperLib.Computability.Complexity.KColoring

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Completeness of $k$-NBC via $k$-Proper Coloring

Formalizes the polynomial-time `SimpleGraph.FinGraph` reduction and $\mathrm{NP}$-completeness of
$k$-NBC for $k \ge 3$ (`hardness_results_updated.tex:44-75`) of Almeida, Gupta, Pawar, and Singh,
*Neighborhood Balanced $k$-Coloring of Graphs* (`arXiv:2509.06003v2`), building on the Section 5
gadget construction in `Papers.arxiv_2509_06003.ColoringGadget`, under standard Lean axioms:

- **Polynomial-time `FinGraph` reduction**: `pcIsEdgePair`, `pcEdgeIdx`, `pcEdgeCount`,
  `pcTotalVerts`, `kColorableToKNBCDirAdj`, `kColorableToKNBC`, `kColorableToKNBCIso`,
  `kColorableToKNBC_mem_iff`.
- **Complexity & witnesses**: `computableInPolyTime_kColorableToKNBC`,
  `polyTimeManyOneReducible_kColorable_kNBC`, `kNBCLanguage_isNPHard_of_kColorable`,
  `kNBCLanguage_isNPComplete_of_kColorable`, `kColorableToKNBC_yes_witness`, and
  `kColorableToKNBC_no_witness`.
-/

public section

namespace Papers.arxiv_2509_06003

open Computability SimpleGraph

/-! ### Section 3: Polynomial-Time `FinGraph` Reduction and $\mathrm{NP}$-Completeness -/

section FinGraphReduction

/-- Indicator testing whether flat adjacency entry `q` encodes an ordered edge `q / n < q % n`
of `I : SimpleGraph.FinGraph`. -/
noncomputable def pcIsEdgePair (I : SimpleGraph.FinGraph) (q : ℕ) : Bool :=
  decide (q / I.1 < q % I.1) && (SimpleGraph.encodeFinGraph I).getD q false

lemma pcIsEdgePair_def (I : SimpleGraph.FinGraph) (q : ℕ) :
    pcIsEdgePair I q =
      (decide (q / I.1 < q % I.1) && (SimpleGraph.encodeFinGraph I).getD q false) := by rfl

/-- Zero-based index of the ordered edge at flat coordinate `q` among all ordered edges of
`I`. -/
noncomputable def pcEdgeIdx (I : SimpleGraph.FinGraph) (q : ℕ) : ℕ :=
  ((List.range q).filter (pcIsEdgePair I)).length

lemma pcEdgeIdx_def (I : SimpleGraph.FinGraph) (q : ℕ) :
    pcEdgeIdx I q = ((List.range q).filter (pcIsEdgePair I)).length := by rfl

/-- Total number of ordered edges `{u, v}` (`u < v`) in `I`. -/
noncomputable def pcEdgeCount (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range (I.1 * I.1)).filter (pcIsEdgePair I)).length

lemma pcEdgeCount_def (I : SimpleGraph.FinGraph) :
    pcEdgeCount I = ((List.range (I.1 * I.1)).filter (pcIsEdgePair I)).length := by rfl

/-- Total vertex count of `kColorableToKNBC k I`: `|V(I)| + |E(I)| * (2 * k - 2)`. -/
noncomputable def pcTotalVerts (k : ℕ) (I : SimpleGraph.FinGraph) : ℕ :=
  I.1 + pcEdgeCount I * (2 * k - 2)

lemma pcTotalVerts_def (k : ℕ) (I : SimpleGraph.FinGraph) :
    pcTotalVerts k I = I.1 + pcEdgeCount I * (2 * k - 2) := by rfl

/-- Directed adjacency indicator for `kColorableToKNBC k I` on vertex indices `x, y : ℕ`. -/
noncomputable def kColorableToKNBCDirAdj (k : ℕ) (I : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  let n := I.1
  let gSz := 2 * k - 2
  let N := pcTotalVerts k I
  let orig := decide (x < n) && decide (y < n) &&
    (SimpleGraph.encodeFinGraph I).getD (x * n + y) false
  let cross := decide (x < n) && decide (n ≤ y) && decide (y < N) &&
    (List.range (n * n)).any fun q ↦
      pcIsEdgePair I q && decide (pcEdgeIdx I q = (y - n) / gSz) &&
        let slot := (y - n) % gSz
        ((decide (q / n = x) && decide (slot ≤ k - 2)) ||
          (decide (q % n = x) && (decide (slot < k - 2) || decide (slot = k - 1))))
  let sx := (x - n) % gSz
  let sy := (y - n) % gSz
  let gadget := decide (n ≤ x) && decide (x < N) && decide (n ≤ y) && decide (y < N) &&
    decide ((x - n) / gSz = (y - n) / gSz) &&
    ((decide (sx < k - 2) && decide (sy < k - 2) && !decide (sx = sy)) ||
      (decide (k - 2 ≤ sx) && decide (k - 2 ≤ sy) && !decide (sx = sy)) ||
      (decide (sx < k - 2) && decide (sy = sx + k)))
  orig || cross || gadget

lemma kColorableToKNBCDirAdj_def (k : ℕ) (I : SimpleGraph.FinGraph) (x y : ℕ) :
    kColorableToKNBCDirAdj k I x y =
      (let n := I.1
       let gSz := 2 * k - 2
       let N := pcTotalVerts k I
       let orig := decide (x < n) && decide (y < n) &&
         (SimpleGraph.encodeFinGraph I).getD (x * n + y) false
       let cross := decide (x < n) && decide (n ≤ y) && decide (y < N) &&
         (List.range (n * n)).any fun q ↦
           pcIsEdgePair I q && decide (pcEdgeIdx I q = (y - n) / gSz) &&
             let slot := (y - n) % gSz
             ((decide (q / n = x) && decide (slot ≤ k - 2)) ||
               (decide (q % n = x) && (decide (slot < k - 2) || decide (slot = k - 1))))
       let sx := (x - n) % gSz
       let sy := (y - n) % gSz
       let gadget := decide (n ≤ x) && decide (x < N) && decide (n ≤ y) && decide (y < N) &&
         decide ((x - n) / gSz = (y - n) / gSz) &&
         ((decide (sx < k - 2) && decide (sy < k - 2) && !decide (sx = sy)) ||
           (decide (k - 2 ≤ sx) && decide (k - 2 ≤ sy) && !decide (sx = sy)) ||
           (decide (sx < k - 2) && decide (sy = sx + k)))
       orig || cross || gadget) := by rfl

/-- Polynomial-time reduction from `kColorableLanguage k` to `kNBCLanguage k` on
`SimpleGraph.FinGraph` (`\label{the:knbcHardness}`, `hardness_results_updated.tex:44-50, 64-75`).
-/
noncomputable def kColorableToKNBC (k : ℕ) (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨pcTotalVerts k I,
    { Adj := fun u v ↦
        u ≠ v ∧
          (kColorableToKNBCDirAdj k I u.1 v.1 || kColorableToKNBCDirAdj k I v.1 u.1) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩

lemma kColorableToKNBC_def (k : ℕ) (I : SimpleGraph.FinGraph) :
    (kColorableToKNBC k I).1 = pcTotalVerts k I ∧
      ∀ u v : Fin (kColorableToKNBC k I).1, (kColorableToKNBC k I).2.Adj u v ↔
        u ≠ v ∧
          (kColorableToKNBCDirAdj k I u.1 v.1 || kColorableToKNBCDirAdj k I v.1 u.1) = true := by
  exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =] lemma kColorableToKNBC_fst (k : ℕ) (I : SimpleGraph.FinGraph) :
    (kColorableToKNBC k I).1 = pcTotalVerts k I := by rfl

lemma kColorableToKNBC_adj_iff (k : ℕ) (I : SimpleGraph.FinGraph)
    (u v : Fin (kColorableToKNBC k I).1) :
    (kColorableToKNBC k I).2.Adj u v ↔
      u.1 ≠ v.1 ∧
        (kColorableToKNBCDirAdj k I u.1 v.1 || kColorableToKNBCDirAdj k I v.1 u.1) = true := by
  change (u ≠ v ∧
      (kColorableToKNBCDirAdj k I u.1 v.1 || kColorableToKNBCDirAdj k I v.1 u.1) = true) ↔ _
  simp [Fin.ext_iff]

private lemma kColorableToKNBC_adj_toFin (k : ℕ) (I : SimpleGraph.FinGraph)
    (u v : Fin (pcTotalVerts k I)) :
    (kColorableToKNBC k I).2.Adj u v ↔
      u.1 ≠ v.1 ∧
        (kColorableToKNBCDirAdj k I u.1 v.1 || kColorableToKNBCDirAdj k I v.1 u.1) = true :=
  kColorableToKNBC_adj_iff k I u v

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma encodeFinGraph_getElem_div (G : SimpleGraph.FinGraph) {q : ℕ}
    (hq : q < G.1 * G.1) :
    (SimpleGraph.encodeFinGraph G)[q]'(by rw [SimpleGraph.length_encodeFinGraph]; exact hq) =
      let _ := Classical.decRel G.2.Adj
      decide (G.2.Adj ⟨q / G.1, Nat.div_lt_of_lt_mul hq⟩
        ⟨q % G.1, Nat.mod_lt q (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq)⟩) := by
  have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq
  let i : Fin G.1 := ⟨q / G.1, Nat.div_lt_of_lt_mul hq⟩
  let j : Fin G.1 := ⟨q % G.1, Nat.mod_lt q hpos⟩
  have hmul : i.1 * G.1 + j.1 = q := by dsimp [i, j]; rw [mul_comm]; exact Nat.div_add_mod q G.1
  have hgetD := encodeFinGraph_getD_entry G i j
  rw [hmul, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph]; exact hq),
    Option.getD_some] at hgetD
  exact hgetD

private lemma encodeFinGraph_getD_eq (I : SimpleGraph.FinGraph) {q : ℕ} (hq : q < I.1 * I.1) :
    (SimpleGraph.encodeFinGraph I).getD q false = true ↔
      I.2.Adj ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩
        ⟨q % I.1, Nat.mod_lt q (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq)⟩ := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph]; exact hq),
    Option.getD_some, encodeFinGraph_getElem_div I hq]
  simp

private lemma pcIsEdgePair_lt {I : SimpleGraph.FinGraph} {q : ℕ}
    (hq : pcIsEdgePair I q = true) : q < I.1 * I.1 := by
  by_contra hge
  have hlen : (SimpleGraph.encodeFinGraph I).length ≤ q := by
    rw [SimpleGraph.length_encodeFinGraph]; omega
  have hget : (SimpleGraph.encodeFinGraph I).getD q false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl
  rw [pcIsEdgePair_def, hget, Bool.and_false] at hq
  exact Bool.false_ne_true hq

private lemma pcIsEdgePair_iff {I : SimpleGraph.FinGraph} {q : ℕ} :
    pcIsEdgePair I q = true ↔
      ∃ hq : q < I.1 * I.1,
        have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq
        let u : Fin I.1 := ⟨q / I.1, Nat.div_lt_of_lt_mul hq⟩
        let v : Fin I.1 := ⟨q % I.1, Nat.mod_lt q hpos⟩
        u < v ∧ I.2.Adj u v := by
  constructor
  · intro hq; have hlt := pcIsEdgePair_lt hq
    rw [pcIsEdgePair_def, Bool.and_eq_true, decide_eq_true_eq, encodeFinGraph_getD_eq I hlt] at hq
    exact ⟨hlt, hq.1, hq.2⟩
  · rintro ⟨hlt, huv, hadj⟩
    rw [pcIsEdgePair_def, Bool.and_eq_true, decide_eq_true_eq, encodeFinGraph_getD_eq I hlt]
    exact ⟨huv, hadj⟩

private lemma filterRange_getElem_of_pos (p : ℕ → Bool) :
    ∀ (N q : ℕ), q < N → p q = true →
      ∃ h : ((List.range q).filter p).length < ((List.range N).filter p).length,
        ((List.range N).filter p)[((List.range q).filter p).length]'h = q
  | 0, _, hq, _ => by omega
  | N + 1, q, hq, hpq => by
    by_cases hqN : q < N
    · obtain ⟨hlt, hget⟩ := filterRange_getElem_of_pos p N q hqN hpq
      by_cases hpN : p N = true
      · have hf : (List.range (N + 1)).filter p = (List.range N).filter p ++ [N] := by
          simp [List.range_succ, List.filter_append, hpN]
        refine ⟨by rw [hf, List.length_append]; omega, ?_⟩
        simp only [hf, List.getElem_append_left hlt, hget]
      · have hf : (List.range (N + 1)).filter p = (List.range N).filter p := by
          simp [List.range_succ, List.filter_append, Bool.eq_false_iff.mpr hpN]
        refine ⟨by rw [hf]; exact hlt, by simp only [hf, hget]⟩
    · obtain rfl : q = N := by omega
      have hf : (List.range (q + 1)).filter p = (List.range q).filter p ++ [q] := by
        simp [List.range_succ, List.filter_append, hpq]
      refine ⟨by rw [hf, List.length_append]; simp, ?_⟩
      simp only [hf, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]

private lemma filterRange_getElem_spec (p : ℕ → Bool) :
    ∀ (N m : ℕ) (hm : m < ((List.range N).filter p).length),
      let q := ((List.range N).filter p)[m]'hm
      q < N ∧ p q = true ∧ ((List.range q).filter p).length = m
  | 0, m, hm => by simp at hm
  | N + 1, m, hm => by
    by_cases hpN : p N = true
    · have hf : (List.range (N + 1)).filter p = (List.range N).filter p ++ [N] := by
        simp [List.range_succ, List.filter_append, hpN]
      have hm' : m < ((List.range N).filter p).length + 1 := by
        simpa [hf, List.length_append] using hm
      by_cases hmN : m < ((List.range N).filter p).length
      · obtain ⟨h1, h2, h3⟩ := filterRange_getElem_spec p N m hmN
        rw [show ((List.range (N + 1)).filter p)[m]'hm =
            ((List.range N).filter p)[m]'hmN by simp [hf, List.getElem_append_left hmN]]
        exact ⟨by omega, h2, h3⟩
      · obtain rfl : m = ((List.range N).filter p).length := by omega
        rw [show ((List.range (N + 1)).filter p)[((List.range N).filter p).length]'hm = N by
            simp [hf, List.getElem_append_right (le_refl _)]]
        exact ⟨Nat.lt_succ_self N, hpN, rfl⟩
    · have hf : (List.range (N + 1)).filter p = (List.range N).filter p := by
        simp [List.range_succ, List.filter_append, Bool.eq_false_iff.mpr hpN]
      have hmN : m < ((List.range N).filter p).length := by rwa [← hf]
      obtain ⟨h1, h2, h3⟩ := filterRange_getElem_spec p N m hmN
      rw [show ((List.range (N + 1)).filter p)[m]'hm =
          ((List.range N).filter p)[m]'hmN by simp [hf]]
      exact ⟨by omega, h2, h3⟩

private lemma filterRange_idx_inj (p : ℕ → Bool) {N q₁ q₂ : ℕ}
    (h1 : q₁ < N) (h2 : q₂ < N) (hp1 : p q₁ = true) (hp2 : p q₂ = true)
    (heq : ((List.range q₁).filter p).length = ((List.range q₂).filter p).length) : q₁ = q₂ := by
  obtain ⟨hl1, hg1⟩ := filterRange_getElem_of_pos p N q₁ h1 hp1
  obtain ⟨_, hg2⟩ := filterRange_getElem_of_pos p N q₂ h2 hp2
  have haux : ∀ i (hi : i < ((List.range N).filter p).length),
      i = ((List.range q₂).filter p).length → ((List.range N).filter p)[i]'hi = q₂ := by
    rintro _ _ rfl; exact hg2
  exact hg1.symm.trans (haux _ hl1 heq)

private def gadgetOffset (k : ℕ) : PCGadgetInternal k → ℕ
  | .inl i => i.1
  | .inr j => (k - 2) + j.1

private lemma gadgetOffset_lt {k : ℕ} (hk : 3 ≤ k) (w : PCGadgetInternal k) :
    gadgetOffset k w < 2 * k - 2 := by
  rcases w with i | j <;> simp only [gadgetOffset] <;> omega

private noncomputable def pcVertToFin (k : ℕ) (hk : 3 ≤ k) (I : SimpleGraph.FinGraph) :
    PCToKNBCVert I.2 k → Fin (pcTotalVerts k I)
  | .inl u => ⟨u.1, by simp [pcTotalVerts_def]; omega⟩
  | .inr (e, w) =>
      let q := e.p.1.1 * I.1 + e.p.2.1
      ⟨I.1 + pcEdgeIdx I q * (2 * k - 2) + gadgetOffset k w, by
        have hq : q < I.1 * I.1 := by
          calc
            q = e.p.1.1 * I.1 + e.p.2.1 := rfl
            _ < e.p.1.1 * I.1 + I.1 := Nat.add_lt_add_left e.p.2.2 _
            _ = (e.p.1.1 + 1) * I.1 := by ring
            _ ≤ I.1 * I.1 := Nat.mul_le_mul_right _ e.p.1.2
        have hp : pcIsEdgePair I q = true := by
          have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) e.p.1.2
          rw [pcIsEdgePair_iff]
          refine ⟨hq, ?_⟩
          have hdiv : q / I.1 = e.p.1.1 := by
            dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.p.2.2, add_zero]
          have hmod : q % I.1 = e.p.2.1 := by
            dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.p.2.2]
          simpa [Fin.ext_iff, hdiv, hmod] using And.intro e.lt e.adj
        have hidx : pcEdgeIdx I q < pcEdgeCount I :=
          (filterRange_getElem_of_pos (pcIsEdgePair I) (I.1 * I.1) q hq hp).1
        have hw := gadgetOffset_lt hk w
        rw [pcTotalVerts_def]
        have hmul : pcEdgeIdx I q * (2 * k - 2) + (2 * k - 2) ≤ pcEdgeCount I * (2 * k - 2) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hidx
        omega⟩

private noncomputable def finToPCVert (k : ℕ) (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (x : Fin (pcTotalVerts k I)) : PCToKNBCVert I.2 k :=
  if hx : x.1 < I.1 then .inl ⟨x.1, hx⟩
  else
    let off := x.1 - I.1
    let gSz := 2 * k - 2
    let idx := off / gSz
    let slot := off % gSz
    have hoff : off < pcEdgeCount I * gSz := by
      have hx2 : x.1 < pcTotalVerts k I := x.2
      have hN := pcTotalVerts_def k I
      dsimp only [off, gSz]
      omega
    have hidx : idx < pcEdgeCount I := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff)
    let q := ((List.range (I.1 * I.1)).filter (pcIsEdgePair I))[idx]'hidx
    have hq_spec := filterRange_getElem_spec (pcIsEdgePair I) (I.1 * I.1) idx hidx
    have hq_lt : q < I.1 * I.1 := hq_spec.1
    have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq_lt
    have hpair := (pcIsEdgePair_iff.mp hq_spec.2.1).2
    let e : PCEdge I.2 :=
      ⟨(⟨q / I.1, Nat.div_lt_of_lt_mul hq_lt⟩, ⟨q % I.1, Nat.mod_lt q hpos⟩),
        hpair.1, hpair.2⟩
    have hslot : slot < gSz := Nat.mod_lt off (by omega)
    if hs : slot < k - 2 then .inr (e, .inl ⟨slot, hs⟩)
    else .inr (e, .inr ⟨slot - (k - 2), by dsimp only [gSz] at hslot; omega⟩)

private lemma pcVertToFin_inl_props {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (u : Fin I.1) :
    (pcVertToFin k hk I (.inl u)).1 = u.1 ∧ (pcVertToFin k hk I (.inl u)).1 < I.1 :=
  ⟨rfl, u.2⟩

private lemma pcVertToFin_inr_props {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (e : PCEdge I.2) (w : PCGadgetInternal k) :
    let v := (pcVertToFin k hk I (.inr (e, w))).1
    let q := e.p.1.1 * I.1 + e.p.2.1
    I.1 ≤ v ∧ v < pcTotalVerts k I ∧ (v - I.1) / (2 * k - 2) = pcEdgeIdx I q ∧
      (v - I.1) % (2 * k - 2) = gadgetOffset k w ∧ q < I.1 * I.1 ∧ pcIsEdgePair I q = true := by
  have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) e.p.1.2
  let q := e.p.1.1 * I.1 + e.p.2.1
  have hq : q < I.1 * I.1 := by
    calc
      q = e.p.1.1 * I.1 + e.p.2.1 := rfl
      _ < e.p.1.1 * I.1 + I.1 := Nat.add_lt_add_left e.p.2.2 _
      _ = (e.p.1.1 + 1) * I.1 := by ring
      _ ≤ I.1 * I.1 := Nat.mul_le_mul_right _ e.p.1.2
  have hdiv_q : q / I.1 = e.p.1.1 := by
    dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.p.2.2, add_zero]
  have hmod_q : q % I.1 = e.p.2.1 := by
    dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.p.2.2]
  have hp : pcIsEdgePair I q = true := by
    rw [pcIsEdgePair_iff]; refine ⟨hq, ?_⟩
    simpa [Fin.ext_iff, hdiv_q, hmod_q] using And.intro e.lt e.adj
  have hgSz : 0 < 2 * k - 2 := by omega
  have hw := gadgetOffset_lt hk w
  refine ⟨by dsimp [pcVertToFin]; omega, (pcVertToFin k hk I (.inr (e, w))).2, ?_, ?_, hq, hp⟩
  · dsimp only [pcVertToFin]
    rw [show I.1 + pcEdgeIdx I q * (2 * k - 2) + gadgetOffset k w - I.1 =
        pcEdgeIdx I q * (2 * k - 2) + gadgetOffset k w by omega,
      mul_comm (pcEdgeIdx I q), Nat.mul_add_div hgSz, Nat.div_eq_of_lt hw, add_zero]
  · dsimp only [pcVertToFin]
    rw [show I.1 + pcEdgeIdx I q * (2 * k - 2) + gadgetOffset k w - I.1 =
        pcEdgeIdx I q * (2 * k - 2) + gadgetOffset k w by omega,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw]

private noncomputable def kColorableToKNBCEquiv (k : ℕ) (hk : 3 ≤ k)
    (I : SimpleGraph.FinGraph) : PCToKNBCVert I.2 k ≃ Fin (pcTotalVerts k I) where
  toFun := pcVertToFin k hk I
  invFun := finToPCVert k hk I
  left_inv v := by
    rcases v with u | ⟨e, w⟩
    · simp [pcVertToFin, finToPCVert, u.2]
    · obtain ⟨hle, _, hdiv, hmod, hq, hp⟩ := pcVertToFin_inr_props hk I e w
      have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) e.p.1.2
      let q := e.p.1.1 * I.1 + e.p.2.1
      have hget := (filterRange_getElem_of_pos (pcIsEdgePair I) (I.1 * I.1) q hq hp).2
      have hdiv_q : q / I.1 = e.p.1.1 := by
        dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.p.2.2, add_zero]
      have hmod_q : q % I.1 = e.p.2.1 := by
        dsimp [q]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.p.2.2]
      dsimp only [finToPCVert]
      simp only [show ¬ ((pcVertToFin k hk I (.inr (e, w))).1 < I.1) by omega, ↓reduceDIte]
      have hq_eq : ∀ hidx, ((List.range (I.1 * I.1)).filter (pcIsEdgePair I))[
          ((pcVertToFin k hk I (.inr (e, w))).1 - I.1) / (2 * k - 2)]'hidx = q := fun _ ↦ by
        simp only [hdiv]; exact hget
      have he_eq : ∀ hidx h1 h2 h3 h4,
          (⟨(⟨(((List.range (I.1 * I.1)).filter (pcIsEdgePair I))[
              ((pcVertToFin k hk I (.inr (e, w))).1 - I.1) / (2 * k - 2)]'hidx) / I.1, h1⟩,
            ⟨(((List.range (I.1 * I.1)).filter (pcIsEdgePair I))[
              ((pcVertToFin k hk I (.inr (e, w))).1 - I.1) / (2 * k - 2)]'hidx) % I.1, h2⟩),
            h3, h4⟩ : PCEdge I.2) = e := fun hidx _ _ _ _ ↦ by
        apply PCEdge.ext; ext <;> simp [hq_eq hidx, hdiv_q, hmod_q]
      rcases w with i | j
      · have hs : ((pcVertToFin k hk I (.inr (e, .inl i))).1 - I.1) % (2 * k - 2) < k - 2 := by
          rw [hmod]; exact i.2
        simp only [hs, ↓reduceDIte]; congr 1
        exact Prod.ext (he_eq _ _ _ _ _) (congrArg Sum.inl (Fin.ext (by simp [hmod, gadgetOffset])))
      · have hs : ¬ (((pcVertToFin k hk I (.inr (e, .inr j))).1 - I.1) %
            (2 * k - 2) < k - 2) := by
          rw [hmod]; simp [gadgetOffset]
        simp only [hs, ↓reduceDIte]; congr 1
        exact Prod.ext (he_eq _ _ _ _ _)
          (congrArg Sum.inr (Fin.ext (by simp [hmod, gadgetOffset])))
  right_inv x := by
    by_cases hx : x.1 < I.1
    · simp [finToPCVert, pcVertToFin, hx]
    · simp only [finToPCVert, hx, ↓reduceDIte]
      let off := x.1 - I.1; let gSz := 2 * k - 2; let idx := off / gSz; let slot := off % gSz
      have hx2 : x.1 < pcTotalVerts k I := x.2
      have hN := pcTotalVerts_def k I
      have hoff : off < pcEdgeCount I * gSz := by dsimp only [off, gSz]; omega
      have hidx : idx < pcEdgeCount I := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff)
      let q := ((List.range (I.1 * I.1)).filter (pcIsEdgePair I))[idx]'hidx
      have hq_spec := filterRange_getElem_spec (pcIsEdgePair I) (I.1 * I.1) idx hidx
      have hmul_q : q / I.1 * I.1 + q % I.1 = q := by rw [mul_comm]; exact Nat.div_add_mod q I.1
      have hidx_eq : pcEdgeIdx I (q / I.1 * I.1 + q % I.1) = idx := by
        rw [hmul_q]; exact hq_spec.2.2
      have hmul_x : idx * gSz + slot = off := by
        dsimp [idx, slot]; rw [mul_comm]; exact Nat.div_add_mod off gSz
      dsimp only [gSz, idx, slot, off] at hmul_x hidx_eq ⊢
      split_ifs with hs <;> simp only [pcVertToFin, gadgetOffset] <;> apply Fin.ext <;>
        dsimp only <;> rw [hidx_eq] <;> omega

private lemma dirAdj_inr_inr_or {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (e₁ e₂ : PCEdge I.2) (w₁ w₂ : PCGadgetInternal k) :
    (kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inr (e₁, w₁))).1
        (pcVertToFin k hk I (.inr (e₂, w₂))).1 ||
      kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inr (e₂, w₂))).1
        (pcVertToFin k hk I (.inr (e₁, w₁))).1) = true ↔
      e₁ = e₂ ∧ (pcGadgetGraph k).Adj (.inr w₁) (.inr w₂) := by
  have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) e₁.p.1.2
  have hdir : ∀ (a₁ a₂ : PCEdge I.2) (u₁ u₂ : PCGadgetInternal k),
      kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inr (a₁, u₁))).1
        (pcVertToFin k hk I (.inr (a₂, u₂))).1 = true ↔
        a₁ = a₂ ∧ ((gadgetOffset k u₁ < k - 2 ∧ gadgetOffset k u₂ < k - 2 ∧ u₁ ≠ u₂) ∨
          (k - 2 ≤ gadgetOffset k u₁ ∧ k - 2 ≤ gadgetOffset k u₂ ∧ u₁ ≠ u₂) ∨
          (gadgetOffset k u₁ < k - 2 ∧ gadgetOffset k u₂ = gadgetOffset k u₁ + k)) := by
    intro a₁ a₂ u₁ u₂
    obtain ⟨ha11, ha12, ha1d, ha1m, hqa1, hpa1⟩ := pcVertToFin_inr_props hk I a₁ u₁
    obtain ⟨ha21, ha22, ha2d, ha2m, hqa2, hpa2⟩ := pcVertToFin_inr_props hk I a₂ u₂
    rw [kColorableToKNBCDirAdj_def]; dsimp only; rw [ha1d, ha2d, ha1m, ha2m]
    simp only [ha11, ha12, ha21, ha22, decide_true, Bool.true_and,
      show ¬ ((pcVertToFin k hk I (.inr (a₁, u₁))).1 < I.1) by omega,
      decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    have ha_iff : pcEdgeIdx I (a₁.p.1.1 * I.1 + a₁.p.2.1) =
        pcEdgeIdx I (a₂.p.1.1 * I.1 + a₂.p.2.1) ↔ a₁ = a₂ := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
      have hq := filterRange_idx_inj (pcIsEdgePair I) hqa1 hqa2 hpa1 hpa2 heq
      apply PCEdge.ext; ext
      · have h1d : (a₁.p.1.1 * I.1 + a₁.p.2.1) / I.1 = a₁.p.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a₁.p.2.2, add_zero]
        have h2d : (a₂.p.1.1 * I.1 + a₂.p.2.1) / I.1 = a₂.p.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a₂.p.2.2, add_zero]
        exact h1d.symm.trans (hq ▸ h2d)
      · have h1m : (a₁.p.1.1 * I.1 + a₁.p.2.1) % I.1 = a₁.p.2.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a₁.p.2.2]
        have h2m : (a₂.p.1.1 * I.1 + a₂.p.2.1) % I.1 = a₂.p.2.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a₂.p.2.2]
        exact h1m.symm.trans (hq ▸ h2m)
    rw [ha_iff]
    rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
    · have := i₁.2; have := i₂.2; simp [gadgetOffset, Fin.ext_iff]; omega
    · have := i₁.2; have := j₂.2; simp [gadgetOffset]; omega
    · have := j₁.2; have := i₂.2; simp [gadgetOffset]; omega
    · have := j₁.2; have := j₂.2; simp [gadgetOffset, Fin.ext_iff]
  rw [Bool.or_eq_true, hdir e₁ e₂ w₁ w₂, hdir e₂ e₁ w₂ w₁,
    eq_comm (a := e₂) (b := e₁), ← and_or_left]
  refine and_congr_right fun _ ↦ ?_
  rcases w₁ with i₁ | j₁ <;> rcases w₂ with i₂ | j₂
  · have := i₁.2; have := i₂.2; simp [gadgetOffset, Fin.ext_iff]; omega
  · have := i₁.2; have := j₂.2; simp [gadgetOffset]; omega
  · have := j₁.2; have := i₂.2; simp [gadgetOffset]; omega
  · have := j₁.2; have := j₂.2; simp [gadgetOffset, Fin.ext_iff]; omega

private lemma dirAdj_inl_inl {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inl u)).1
      (pcVertToFin k hk I (.inl v)).1 = true ↔ I.2.Adj u v := by
  rw [kColorableToKNBCDirAdj_def]; dsimp only
  rw [(pcVertToFin_inl_props hk I u).1, (pcVertToFin_inl_props hk I v).1]
  simp only [u.2, v.2, decide_true, Bool.true_and, show ¬ (I.1 ≤ v.1) by omega,
    show ¬ (I.1 ≤ u.1) by omega, decide_false, Bool.false_and, Bool.or_false]
  rw [encodeFinGraph_getD_entry I u v]
  simp

private lemma dirAdj_inl_inr {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (u : Fin I.1) (e : PCEdge I.2) (w : PCGadgetInternal k) :
    kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inl u)).1
      (pcVertToFin k hk I (.inr (e, w))).1 = true ↔
      (pcToKNBCGraph I.2 k).Adj (.inl u) (.inr (e, w)) := by
  obtain ⟨hv1, hv2, hvdiv, hvmod, hq_lt, hq_p⟩ := pcVertToFin_inr_props hk I e w
  have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  let q₀ := e.p.1.1 * I.1 + e.p.2.1
  have hq₀_div : q₀ / I.1 = e.p.1.1 := by
    dsimp [q₀]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.p.2.2, add_zero]
  have hq₀_mod : q₀ % I.1 = e.p.2.1 := by
    dsimp [q₀]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.p.2.2]
  rw [kColorableToKNBCDirAdj_def]; dsimp only
  rw [(pcVertToFin_inl_props hk I u).1, hvdiv, hvmod]
  simp only [u.2, hv1, hv2, decide_true, Bool.true_and, show ¬ (u.1 ≥ I.1) by omega,
    show ¬ ((pcVertToFin k hk I (.inr (e, w))).1 < I.1) by omega, decide_false,
    Bool.false_and, Bool.false_or, Bool.or_false, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨q, hq, ⟨⟨hpq, hidx⟩, hslot⟩⟩
    have hqq := filterRange_idx_inj (pcIsEdgePair I) hq hq_lt hpq hq_p hidx
    rw [hqq, hq₀_div, hq₀_mod] at hslot
    rcases w with i | j <;> simp only [gadgetOffset] at hslot
    · rw [pcToKNBCGraph_adj_inl_inr_inl]
      rcases hslot with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        [exact Or.inl (Fin.ext h1.symm); exact Or.inr (Fin.ext h2.symm)]
    · rw [pcToKNBCGraph_adj_inl_inr_inr]
      rcases hslot with ⟨h1, _⟩ | ⟨h2, hlt | heq1⟩
      · exact Or.inl ⟨by omega, Fin.ext h1.symm⟩
      · omega
      · exact Or.inr ⟨by omega, Fin.ext h2.symm⟩
  · intro hadj; refine ⟨q₀, hq_lt, ⟨hq_p, rfl⟩, ?_⟩; rw [hq₀_div, hq₀_mod]
    rcases w with i | j <;> simp only [gadgetOffset]
    · rcases (pcToKNBCGraph_adj_inl_inr_inl I.2 k u e i).mp hadj with rfl | rfl <;>
        [exact Or.inl ⟨rfl, by omega⟩; exact Or.inr ⟨rfl, Or.inl i.2⟩]
    · rcases (pcToKNBCGraph_adj_inl_inr_inr I.2 k u e j).mp hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact Or.inl ⟨rfl, by omega⟩; exact Or.inr ⟨rfl, Or.inr (by omega)⟩]

private lemma dirAdj_inr_inl {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph)
    (e : PCEdge I.2) (w : PCGadgetInternal k) (u : Fin I.1) :
    kColorableToKNBCDirAdj k I (pcVertToFin k hk I (.inr (e, w))).1
      (pcVertToFin k hk I (.inl u)).1 = false := by
  have hv1 := (pcVertToFin_inr_props hk I e w).1
  rw [kColorableToKNBCDirAdj_def]; dsimp only; rw [(pcVertToFin_inl_props hk I u).1]
  simp [show ¬ ((pcVertToFin k hk I (.inr (e, w))).1 < I.1) by omega,
    show ¬ (I.1 ≤ u.1) by omega]

/-- Graph isomorphism between `pcToKNBCGraph I.2 k` and `(kColorableToKNBC k I).2` for
`k ≥ 3`. -/
noncomputable def kColorableToKNBCIso (k : ℕ) (hk : 3 ≤ k) (I : SimpleGraph.FinGraph) :
    pcToKNBCGraph I.2 k ≃g (kColorableToKNBC k I).2 where
  toEquiv := kColorableToKNBCEquiv k hk I
  map_rel_iff' := by
    intro a b
    change (kColorableToKNBC k I).2.Adj (pcVertToFin k hk I a) (pcVertToFin k hk I b) ↔
      (pcToKNBCGraph I.2 k).Adj a b
    rw [iff_comm, kColorableToKNBC_adj_toFin]
    rcases a with u | ⟨e₁, w₁⟩ <;> rcases b with v | ⟨e₂, w₂⟩
    · rw [Bool.or_eq_true, dirAdj_inl_inl hk I u v, dirAdj_inl_inl hk I v u,
        pcToKNBCGraph_adj_inl_inl]
      exact ⟨fun huv ↦ ⟨fun h ↦ I.2.loopless.irrefl u (Fin.ext (show u.1 = v.1 from h) ▸ huv),
          Or.inl huv⟩,
        fun ⟨_, h⟩ ↦ h.elim id I.2.adj_symm⟩
    · have hne : (pcVertToFin k hk I (.inl u)).1 ≠ (pcVertToFin k hk I (.inr (e₂, w₂))).1 := by
        have h1 := (pcVertToFin_inl_props hk I u).2
        have h2 := (pcVertToFin_inr_props hk I e₂ w₂).1; omega
      rw [Bool.or_eq_true, dirAdj_inl_inr hk I u e₂ w₂, dirAdj_inr_inl hk I e₂ w₂ u]
      simp [hne]
    · have hne : (pcVertToFin k hk I (.inr (e₁, w₁))).1 ≠ (pcVertToFin k hk I (.inl v)).1 := by
        have h1 := (pcVertToFin_inr_props hk I e₁ w₁).1
        have h2 := (pcVertToFin_inl_props hk I v).2; omega
      rw [Bool.or_eq_true, dirAdj_inr_inl hk I e₁ w₁ v, dirAdj_inl_inr hk I v e₁ w₁]
      simp [hne, (pcToKNBCGraph I.2 k).adj_comm]
    · rw [dirAdj_inr_inr_or hk I e₁ e₂ w₁ w₂, pcToKNBCGraph_adj_inr_inr]
      exact ⟨fun ⟨rfl, hadj⟩ ↦ ⟨fun heq ↦ by
          have h1 := (pcVertToFin_inr_props hk I e₁ w₁).2.2.2.1
          have h2 := (pcVertToFin_inr_props hk I e₁ w₂).2.2.2.1
          have hmod : gadgetOffset k w₁ = gadgetOffset k w₂ := by rw [← h1, ← h2, heq]
          apply (pcGadgetGraph k).ne_of_adj hadj; apply congrArg Sum.inr
          rcases w₁ with i₁ | j₁ <;> rcases w₂ with i₂ | j₂ <;> simp only [gadgetOffset] at hmod
          · exact congrArg Sum.inl (Fin.ext hmod)
          · exact False.elim (by have := i₁.2; omega)
          · exact False.elim (by have := i₂.2; omega)
          · exact congrArg Sum.inr (Fin.ext (by omega)), rfl, hadj⟩,
        fun ⟨_, h⟩ ↦ h⟩

/-- Exact reduction equivalence (`\label{the:knbcHardness}`, `hardness_results_updated.tex:75`):
for every $k \ge 3$ and `I : SimpleGraph.FinGraph`, `kColorableToKNBC k I ∈ kNBCLanguage k` if
and only if `I ∈ kColorableLanguage k`. -/
theorem kColorableToKNBC_mem_iff (k : ℕ) (hk : 3 ≤ k) (I : SimpleGraph.FinGraph) :
    kColorableToKNBC k I ∈ kNBCLanguage k ↔ I ∈ kColorableLanguage k := by
  rw [mem_kNBCLanguage_iff, mem_kColorableLanguage_iff,
    ← admitsKNBC_iso_iff (kColorableToKNBCIso k hk I) k, admitsKNBC_pcToKNBCGraph_iff I.2 hk]

end FinGraphReduction

section PolyTimeReduction

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma poly_finGraphVerts {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).1) :=
  (hI.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary)).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma poly_finGraphEnc {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph (fI x)) :=
  hI.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

private lemma poly_pcIsEdgePair {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fq : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hq : ComputableInPolyTime ea unaryUnit fq) :
    ComputableInPolyTime ea encodeBool (fun x ↦ pcIsEdgePair (fI x) (fq x)) :=
  ((plt (pdiv hq (poly_finGraphVerts hI)) (pmod hq (poly_finGraphVerts hI))).and
    (pgetD (poly_finGraphEnc hI) hq)).of_eq fun x ↦ (pcIsEdgePair_def (fI x) (fq x)).symm

private lemma poly_pcEdgeIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fq : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hq : ComputableInPolyTime ea unaryUnit fq) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pcEdgeIdx (fI x) (fq x)) :=
  (hq.count_lt (poly_pcIsEdgePair (pfst.comp hI) psnd)).of_eq fun x ↦
    (pcEdgeIdx_def (fI x) (fq x)).symm

private lemma poly_pcEdgeCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pcEdgeCount (fI x)) :=
  ((pmul (poly_finGraphVerts hI) (poly_finGraphVerts hI)).count_lt
    (poly_pcIsEdgePair (pfst.comp hI) psnd)).of_eq fun x ↦ (pcEdgeCount_def (fI x)).symm

private lemma poly_pcTotalVerts {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {fI : α → SimpleGraph.FinGraph}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pcTotalVerts k (fI x)) :=
  (padd (poly_finGraphVerts hI)
    (pmul (poly_pcEdgeCount hI) (pconst (2 * k - 2)))).of_eq fun x ↦
      (pcTotalVerts_def k (fI x)).symm

private lemma poly_dirAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {fI : α → SimpleGraph.FinGraph} {fx fy : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hx : ComputableInPolyTime ea unaryUnit fx)
    (hy : ComputableInPolyTime ea unaryUnit fy) :
    ComputableInPolyTime ea encodeBool (fun a ↦ kColorableToKNBCDirAdj k (fI a) (fx a) (fy a)) := by
  let hn := poly_finGraphVerts hI
  let hG := poly_finGraphEnc hI
  let hN := poly_pcTotalVerts k hI
  let horig := ((plt hx hn).and (plt hy hn)).and (pgetD hG (padd (pmul hx hn) hy))
  let hI' : ComputableInPolyTime (encodeProdList ea unaryUnit) SimpleGraph.encodeFinGraph
      (fI ∘ Prod.fst) := pfst.comp hI
  let hn' : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      ((fun x ↦ (fI x).1) ∘ Prod.fst) := pfst.comp hn
  let hx' : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fx ∘ Prod.fst) := pfst.comp hx
  let hy' : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fy ∘ Prod.fst) := pfst.comp hy
  let hq' : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p : α × ℕ ↦ p.2) :=
    psnd
  let hidx := pdiv (psub hy' hn') (pconst (2 * k - 2))
  let hslot := pmod (psub hy' hn') (pconst (2 * k - 2))
  let hpair := (poly_pcIsEdgePair hI' hq').and (peq (poly_pcEdgeIdx hI' hq') hidx)
  let hleft := (peq (pdiv hq' hn') hx').and (ple hslot (pconst (k - 2)))
  let hright := (peq (pmod hq' hn') hx').and
    ((plt hslot (pconst (k - 2))).or (peq hslot (pconst (k - 1))))
  let hcross := (((plt hx hn).and (ple hn hy)).and (plt hy hN)).and
    ((pmul hn hn).exists_lt (hpair.and (hleft.or hright)))
  let hsx := pmod (psub hx hn) (pconst (2 * k - 2))
  let hsy := pmod (psub hy hn) (pconst (2 * k - 2))
  let hbounds := (((ple hn hx).and (plt hx hN)).and (ple hn hy)).and (plt hy hN)
  let hsame := peq (pdiv (psub hx hn) (pconst (2 * k - 2)))
    (pdiv (psub hy hn) (pconst (2 * k - 2)))
  let hAA := ((plt hsx (pconst (k - 2))).and (plt hsy (pconst (k - 2)))).and (peq hsx hsy).not
  let hBB := ((ple (pconst (k - 2)) hsx).and (ple (pconst (k - 2)) hsy)).and (peq hsx hsy).not
  let hAB := (plt hsx (pconst (k - 2))).and (peq hsy (padd hsx (pconst k)))
  let hgadget := (hbounds.and hsame).and ((hAA.or hBB).or hAB)
  exact ((horig.or hcross).or hgadget).of_eq fun a ↦
    (kColorableToKNBCDirAdj_def k (fI a) (fx a) (fy a)).symm

/-- For every `k : ℕ`, `kColorableToKNBC k` is computable in deterministic polynomial time from
`SimpleGraph.encodeFinGraph` to `SimpleGraph.encodeFinGraph`
(`\label{the:knbcHardness}`, `hardness_results_updated.tex:72`). -/
theorem computableInPolyTime_kColorableToKNBC (k : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableToKNBC k) := by
  let hN0 := poly_pcTotalVerts k (computableInPolyTime_id SimpleGraph.encodeFinGraph)
  let hBound := pmul hN0 hN0
  let hI : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      SimpleGraph.encodeFinGraph Prod.fst := pfst
  let hq : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      unaryUnit Prod.snd := psnd
  let hN := hI.comp hN0
  let hu := pdiv hq hN
  let hv := pmod hq hN
  let hEntry := (peq hu hv).not.and ((poly_dirAdj k hI hu hv).or (poly_dirAdj k hI hv hu))
  refine (hBound.build_bool_list hEntry).of_encode_eq fun I ↦ ?_
  refine List.ext_getElem ?_ fun q hq1 _ ↦ ?_
  · dsimp only [id_eq]
    rw [SimpleGraph.length_encodeFinGraph, kColorableToKNBC_fst, List.length_map, List.length_range]
  · rw [SimpleGraph.length_encodeFinGraph] at hq1
    rw [encodeFinGraph_getElem_div (kColorableToKNBC k I) hq1, List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, kColorableToKNBC_adj_iff, kColorableToKNBC_fst,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rfl

/-- Polynomial-time many-one reduction from `kColorableLanguage k` to `kNBCLanguage k` for
every integer `k ≥ 3` (`\label{the:knbcHardness}`, `hardness_results_updated.tex:64-75`). -/
theorem polyTimeManyOneReducible_kColorable_kNBC (k : ℕ) (hk : 3 ≤ k) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableLanguage k) (kNBCLanguage k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨kColorableToKNBC k, computableInPolyTime_kColorableToKNBC k,
      fun I ↦ (kColorableToKNBC_mem_iff k hk I).symm⟩

/-- $\mathrm{NP}$-hardness of `kNBCLanguage k` for every `k ≥ 3` via `kColorableLanguage k`
(`\label{the:knbcHardness}`, `hardness_results_updated.tex:64-66`). -/
theorem kNBCLanguage_isNPHard_of_kColorable (k : ℕ) (hk : 3 ≤ k) :
    IsNPHard SimpleGraph.encodeFinGraph (kNBCLanguage k) :=
  isNPHard_iff.mpr fun L' hL' ↦
    ((isNPHard_iff.mp (kColorableLanguage_isNPHard hk)) L' hL').trans
      (polyTimeManyOneReducible_kColorable_kNBC k hk)

/-- Theorem (`\label{the:knbcHardness}`, `hardness_results_updated.tex:64-66`): for every integer
`k ≥ 3`, `kNBCLanguage k` is $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem kNBCLanguage_isNPComplete_of_kColorable (k : ℕ) (hk : 3 ≤ k) :
    IsNPComplete SimpleGraph.encodeFinGraph (kNBCLanguage k) :=
  (kColorableLanguage_isNPComplete hk).of_manyOneReducible (kNBCLanguage_inNP k (by omega))
    (polyTimeManyOneReducible_kColorable_kNBC k hk)

/-- Non-vacuity yes-instance witness under `kColorableToKNBC k` for every `k ≥ 3`:
`kColorableToKNBC k (completeFinGraph k) ∈ kNBCLanguage k`. -/
theorem kColorableToKNBC_yes_witness (k : ℕ) (hk : 3 ≤ k) :
    kColorableToKNBC k (completeFinGraph k) ∈ kNBCLanguage k :=
  (kColorableToKNBC_mem_iff k hk (completeFinGraph k)).mpr
    (completeFinGraph_mem_kColorableLanguage k)

/-- Non-vacuity no-instance witness under `kColorableToKNBC k` for every `k ≥ 3`:
`kColorableToKNBC k (completeFinGraph (k + 1)) ∉ kNBCLanguage k`. -/
theorem kColorableToKNBC_no_witness (k : ℕ) (hk : 3 ≤ k) :
    kColorableToKNBC k (completeFinGraph (k + 1)) ∉ kNBCLanguage k :=
  fun h ↦ completeFinGraph_succ_not_mem_kColorableLanguage k
    ((kColorableToKNBC_mem_iff k hk (completeFinGraph (k + 1))).mp h)

end PolyTimeReduction

end Papers.arxiv_2509_06003
