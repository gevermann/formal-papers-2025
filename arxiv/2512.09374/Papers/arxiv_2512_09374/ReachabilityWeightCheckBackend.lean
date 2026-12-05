module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ReachabilityDoubleCount
public import Papers.arxiv_2512_09374.StreamingReaders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Explicit Weighted Layered Digraph `WeightCheck` and `WeightEval` (`lemma:wcheck`)

This module instantiates the generic unambiguous double-counting engine `layeredDCQM`
(`ReachabilityDoubleCount.lean`) on explicitly encoded weighted layered digraph instances
(`WeightedLayeredInst`, `encWeightedLayeredInst`) to prove **`Lemma \ref{lemma:wcheck}`**
(`reach.tex:30-38`) and its block-system specialization (`reach.tex:39`):

1. **Injective encoding (`WeightedLayeredInst`, `encWeightedLayeredInst`)**: 10 single-framed
   header naturals `(width, depth, span, evalMode, startL, startV, targetL, targetV, targetW,
   wBits)` followed by flat `depth * width * width` edge bits and `(depth + 1) * width` fixed-width
   `wBits`-bit vertex weights.
2. **Logspace backend (`wlBackend`)**: streaming 10-field header reader `WLInitState`, 1-step
   direct edge reader `WLEdgeState`, and `WordReadState` weight reader from `StreamingReaders.lean`.
3. **Main theorems**:
   - `lemma_wcheck_blocks`: single fixed unambiguous `MultiTapeCTM` deciding `WeightCheck` on
     block systems `B^{blockExp}` (mode `0`), `WeightReach` (mode `1`), `WeightEvalEq` (mode `2`),
     and `WeightEvalBit` (mode `3`, computing `w(G, s, t)` bit-by-bit) in simultaneous time
     `poly(log W, |V|)` and space `O(log W + log |V|)`.
   - `lemma_wcheck`: specialization to full layered digraphs (`blockExp = Nat.log2 depth + 1`)
     giving unambiguous `WeightCheck` and `WeightEval` machines matching `reach.tex:30-38`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### 1. Weighted Layered Digraph Instances & Injective Binary Encoding -/

section WeightedInst

/-- Explicit weighted layered digraph instance together with block-system exponent `blockExp`,
query mode (`0` = `WeightCheck`, `1` = `WeightReach`, `2` = `WeightEvalEq`, `3` = `WeightEvalBit`),
query endpoints `(startL, startV, targetL, targetV)`, and target weight/bit parameter `targetW`. -/
@[ext]
structure WeightedLayeredInst where
  /-- Number of vertices per layer. -/
  width : ℕ
  /-- Number of edge layers. -/
  depth : ℕ
  hwidth : 0 < width
  /-- Boolean adjacency table between consecutive layers. -/
  edge : Fin depth → Fin width → Fin width → Bool
  /-- Fixed bit-width of each vertex weight. -/
  wBits : ℕ
  /-- Fixed-width vertex weight table. -/
  weight : Fin (depth + 1) → Fin width → Fin (2 ^ wBits)
  /-- Log-base-2 block-span exponent. -/
  blockExp : ℕ
  /-- Query mode (`0` = weight check, `1` = weight eval, `2` = reach). -/
  evalMode : ℕ
  /-- Start layer for evaluation queries. -/
  startL : ℕ
  /-- Start vertex index for evaluation queries. -/
  startV : ℕ
  /-- Target layer for evaluation queries. -/
  targetL : ℕ
  /-- Target vertex index for evaluation queries. -/
  targetV : ℕ
  /-- Target weight threshold for distance-evaluation queries. -/
  targetW : ℕ

namespace WeightedLayeredInst

/-- Rectangular layered digraph view of `I`. -/
@[simps -isSimp, expose] def toGraph (I : WeightedLayeredInst) : RectLayeredDigraph where
  width := I.width
  depth := I.depth
  hwidth := I.hwidth
  edge l u v :=
    if hl : l < I.depth then
      if hu : u < I.width then
        if hv : v < I.width then I.edge ⟨l, hl⟩ ⟨u, hu⟩ ⟨v, hv⟩ else false
      else false
    else false

/-- Uncurried natural-number vertex weight function of `I`. -/
@[expose] def weightFn (I : WeightedLayeredInst) (l u : ℕ) : ℕ :=
  if hl : l < I.depth + 1 then
    if hu : u < I.width then (I.weight ⟨l, hl⟩ ⟨u, hu⟩).val else 0
  else 0

theorem weightFn_eq (I : WeightedLayeredInst) (l u : ℕ) :
    I.weightFn l u =
      if hl : l < I.depth + 1 then
        if hu : u < I.width then (I.weight ⟨l, hl⟩ ⟨u, hu⟩).val else 0
      else 0 := rfl

/-- Curried vertex weight function on `I.toGraph`'s vertex type. -/
@[expose] def weightV (I : WeightedLayeredInst)
    (v : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width) : ℕ :=
  I.weightFn v.1.val v.2.val

theorem weightV_eq (I : WeightedLayeredInst)
    (v : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width) :
    I.weightV v = I.weightFn v.1.val v.2.val := rfl

theorem weightFn_lt (I : WeightedLayeredInst) (l u : ℕ) : I.weightFn l u < 2 ^ I.wBits := by
  unfold weightFn
  split_ifs with hl hu
  · exact (I.weight ⟨l, hl⟩ ⟨u, hu⟩).isLt
  · positivity
  · positivity

/-- Header bitstring: 10 `frame (encNat f)` fields. -/
@[expose] def headerBits (I : WeightedLayeredInst) : List Bool :=
  frame (encNat I.width) ++ frame (encNat I.depth) ++ frame (encNat (2 ^ I.blockExp)) ++
  frame (encNat I.evalMode) ++ frame (encNat I.startL) ++ frame (encNat I.startV) ++
  frame (encNat I.targetL) ++ frame (encNat I.targetV) ++ frame (encNat I.targetW) ++
  frame (encNat I.wBits)

theorem headerBits_eq (I : WeightedLayeredInst) :
    I.headerBits =
      frame (encNat I.width) ++ frame (encNat I.depth) ++ frame (encNat (2 ^ I.blockExp)) ++
      frame (encNat I.evalMode) ++ frame (encNat I.startL) ++ frame (encNat I.startV) ++
      frame (encNat I.targetL) ++ frame (encNat I.targetV) ++ frame (encNat I.targetW) ++
      frame (encNat I.wBits) := rfl

/-- Flat edge-table bitstring of length `depth * width * width`. -/
@[expose] def edgeBits (I : WeightedLayeredInst) : List Bool :=
  (List.range I.depth).flatMap fun l =>
    (List.range I.width).flatMap fun u =>
      (List.range I.width).map fun v => I.toGraph.edge l u v

/-- Flat fixed-width weight-table bitstring of length `(depth + 1) * width * wBits`. -/
@[expose] def weightBits (I : WeightedLayeredInst) : List Bool :=
  (List.range (I.depth + 1)).flatMap fun l =>
    (List.range I.width).flatMap fun u =>
      encodeHashWord I.wBits (I.weightFn l u)

/-- Full raw binary encoding of `I`. -/
@[expose] def encodeBits (I : WeightedLayeredInst) : List Bool :=
  I.headerBits ++ I.edgeBits ++ I.weightBits

theorem encodeBits_eq (I : WeightedLayeredInst) :
    I.encodeBits = I.headerBits ++ I.edgeBits ++ I.weightBits := rfl

theorem length_edgeBits (I : WeightedLayeredInst) :
    I.edgeBits.length = I.depth * I.width * I.width := by
  have h1 : ∀ l : ℕ, ((List.range I.width).flatMap fun u =>
      (List.range I.width).map fun v => I.toGraph.edge l u v).length = I.width * I.width := by
    intro l
    rw [List.length_flatMap]
    have hm : ((List.range I.width).map fun u =>
        ((List.range I.width).map fun v => I.toGraph.edge l u v).length) =
        List.replicate I.width I.width := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hm, List.sum_replicate, smul_eq_mul]
  unfold edgeBits
  rw [List.length_flatMap]
  have hm : ((List.range I.depth).map fun l =>
      ((List.range I.width).flatMap fun u =>
        (List.range I.width).map fun v => I.toGraph.edge l u v).length) =
      List.replicate I.depth (I.width * I.width) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [h1]
  rw [hm, List.sum_replicate, smul_eq_mul, ← Nat.mul_assoc]

theorem length_weightBits (I : WeightedLayeredInst) :
    I.weightBits.length = (I.depth + 1) * I.width * I.wBits := by
  have h1 : ∀ l : ℕ, ((List.range I.width).flatMap fun u =>
      encodeHashWord I.wBits (I.weightFn l u)).length = I.width * I.wBits := by
    intro l
    rw [List.length_flatMap]
    have hm : ((List.range I.width).map fun u =>
        (encodeHashWord I.wBits (I.weightFn l u)).length) = List.replicate I.width I.wBits := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [length_encodeHashWord]
    rw [hm, List.sum_replicate, smul_eq_mul]
  unfold weightBits
  rw [List.length_flatMap]
  have hm : ((List.range (I.depth + 1)).map fun l =>
      ((List.range I.width).flatMap fun u =>
        encodeHashWord I.wBits (I.weightFn l u)).length) =
      List.replicate (I.depth + 1) (I.width * I.wBits) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [h1]
  rw [hm, List.sum_replicate, smul_eq_mul, ← Nat.mul_assoc]

private theorem flatMap_const_getElem? {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ x ∈ xs, (f x).length = c) (i j : ℕ) (hi : i < xs.length) (hj : j < c) :
    (xs.flatMap f)[i * c + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have ha : (f a).length = c := hc a (by simp)
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      exact List.getElem?_append_left (by omega)
    | succ i =>
      have hge : (f a).length ≤ (i + 1) * c + j := by
        rw [ha]; have : (i + 1) * c = i * c + c := by ring
        omega
      rw [List.getElem?_append_right hge, ha]
      have hsub : (i + 1) * c + j - c = i * c + j := by
        have : (i + 1) * c = i * c + c := by ring
        omega
      rw [hsub]
      exact ih (fun x hx => hc x (by simp [hx])) i (by simpa using hi)

private theorem flatMap_const_drop {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ x ∈ xs, (f x).length = c) (i : ℕ) (hi : i < xs.length) :
    ∃ rest, (xs.flatMap f).drop (i * c) = f xs[i] ++ rest := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have ha : (f a).length = c := hc a (by simp)
    cases i with
    | zero =>
      exact ⟨rest.flatMap f, by simp⟩
    | succ i =>
      have hsub : (i + 1) * c = c + i * c := by ring
      rw [hsub, ← List.drop_drop, List.drop_append_of_le_length ha.symm.le,
        List.drop_of_length_le ha.le, List.nil_append]
      exact ih (fun x hx => hc x (by simp [hx])) i (by simpa using hi)

theorem edgeBits_getElem? (I : WeightedLayeredInst) {l u v : ℕ}
    (hl : l < I.depth) (hu : u < I.width) (hv : v < I.width) :
    I.edgeBits[(l * I.width + u) * I.width + v]? = some (I.toGraph.edge l u v) := by
  have hlen1 : ∀ l' ∈ List.range I.depth,
      ((List.range I.width).flatMap fun u' =>
        (List.range I.width).map fun v' => I.toGraph.edge l' u' v').length =
      I.width * I.width := by
    intro l' _
    rw [List.length_flatMap]
    have hm : ((List.range I.width).map fun u' =>
        ((List.range I.width).map fun v' => I.toGraph.edge l' u' v').length) =
        List.replicate I.width I.width :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hlen2 : ∀ u' ∈ List.range I.width,
      ((List.range I.width).map fun v' => I.toGraph.edge l u' v').length = I.width := by
    intro u' _; simp
  have hidx : (l * I.width + u) * I.width + v = l * (I.width * I.width) + (u * I.width + v) := by
    ring
  have hlt2 : u * I.width + v < I.width * I.width := by
    have : (u + 1) * I.width = u * I.width + I.width := by ring
    have : (u + 1) * I.width ≤ I.width * I.width := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold edgeBits
  rw [hidx, flatMap_const_getElem? (List.range I.depth) _ (I.width * I.width) hlen1 l
    (u * I.width + v) (by simpa using hl) hlt2]
  simp only [List.getElem_range]
  rw [flatMap_const_getElem? (List.range I.width) _ I.width hlen2 u v (by simpa using hu) hv]
  simp [List.getElem?_map, List.getElem?_range hv]

theorem weightBits_drop (I : WeightedLayeredInst) {l u : ℕ}
    (hl : l ≤ I.depth) (hu : u < I.width) :
    ∃ rest, I.weightBits.drop ((l * I.width + u) * I.wBits) =
      encodeHashWord I.wBits (I.weightFn l u) ++ rest := by
  have hlen1 : ∀ l' ∈ List.range (I.depth + 1),
      ((List.range I.width).flatMap fun u' =>
        encodeHashWord I.wBits (I.weightFn l' u')).length = I.width * I.wBits := by
    intro l' _
    rw [List.length_flatMap]
    have hm : ((List.range I.width).map fun u' =>
        (encodeHashWord I.wBits (I.weightFn l' u')).length) = List.replicate I.width I.wBits :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp [length_encodeHashWord]
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hlen2 : ∀ u' ∈ List.range I.width,
      (encodeHashWord I.wBits (I.weightFn l u')).length = I.wBits := by
    intro u' _; exact length_encodeHashWord _ _
  have hidx : (l * I.width + u) * I.wBits = l * (I.width * I.wBits) + u * I.wBits := by ring
  obtain ⟨rest1, hrest1⟩ := flatMap_const_drop (List.range (I.depth + 1)) _ (I.width * I.wBits)
    hlen1 l (by simp; omega)
  simp only [List.getElem_range] at hrest1
  obtain ⟨rest2, hrest2⟩ := flatMap_const_drop (List.range I.width) _ I.wBits hlen2 u
    (by simpa using hu)
  simp only [List.getElem_range] at hrest2
  refine ⟨rest2 ++ rest1, ?_⟩
  unfold weightBits
  rw [hidx, ← List.drop_drop, hrest1]
  have hle : u * I.wBits ≤ ((List.range I.width).flatMap fun u' =>
      encodeHashWord I.wBits (I.weightFn l u')).length := by
    rw [hlen1 l (by simp; omega)]
    exact Nat.mul_le_mul_right _ hu.le
  rw [List.drop_append_of_le_length hle, hrest2, List.append_assoc]

theorem encodeBits_getElem?_edge (I : WeightedLayeredInst) {l u v : ℕ}
    (hl : l < I.depth) (hu : u < I.width) (hv : v < I.width) :
    I.encodeBits[I.headerBits.length + (l * I.width + u) * I.width + v]? =
      some (I.toGraph.edge l u v) := by
  unfold encodeBits
  have hlt : (l * I.width + u) * I.width + v < I.edgeBits.length := by
    rw [length_edgeBits]
    have h1 : (l * I.width + u) * I.width + v < (l * I.width + u + 1) * I.width := by
      have : (l * I.width + u + 1) * I.width = (l * I.width + u) * I.width + I.width := by ring
      omega
    have h2 : l * I.width + u + 1 ≤ I.depth * I.width := by
      have : (l + 1) * I.width = l * I.width + I.width := by ring
      have : (l + 1) * I.width ≤ I.depth * I.width := Nat.mul_le_mul_right _ (by omega)
      omega
    exact h1.trans_le (Nat.mul_le_mul_right _ h2)
  rw [List.append_assoc, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hlt]
  exact I.edgeBits_getElem? hl hu hv

theorem encodeBits_drop_weight (I : WeightedLayeredInst) {l u : ℕ}
    (hl : l ≤ I.depth) (hu : u < I.width) :
    ∃ rest, I.encodeBits.drop (I.headerBits.length + I.depth * I.width * I.width +
        (l * I.width + u) * I.wBits) =
      encodeHashWord I.wBits (I.weightFn l u) ++ rest := by
  obtain ⟨rest, hrest⟩ := I.weightBits_drop hl hu
  refine ⟨rest, ?_⟩
  unfold encodeBits
  rw [← List.drop_drop, ← I.length_edgeBits, ← List.length_append,
    List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append]
  exact hrest

private theorem frame_append_injective {u₁ u₂ v₁ v₂ : List Bool}
    (h : frame u₁ ++ v₁ = frame u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simpa [frame] using h
    | cons b bs => simp [frame] at h
  | cons a as ih =>
    cases u₂ with
    | nil => simp [frame] at h
    | cons b bs =>
      simp only [frame, List.flatMap_cons, List.cons_append] at h
      obtain ⟨rfl, hrest⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

theorem encodeBits_injective : Function.Injective encodeBits := by
  intro I₁ I₂ h
  unfold encodeBits headerBits at h
  simp only [List.append_assoc] at h
  obtain ⟨h0, h⟩ := frame_append_injective h
  obtain ⟨h1, h⟩ := frame_append_injective h
  obtain ⟨h2, h⟩ := frame_append_injective h
  obtain ⟨h3, h⟩ := frame_append_injective h
  obtain ⟨h4, h⟩ := frame_append_injective h
  obtain ⟨h5, h⟩ := frame_append_injective h
  obtain ⟨h6, h⟩ := frame_append_injective h
  obtain ⟨h7, h⟩ := frame_append_injective h
  obtain ⟨h8, h⟩ := frame_append_injective h
  obtain ⟨h9, hbody⟩ := frame_append_injective h
  have hw := encNat.injective h0
  have hd := encNat.injective h1
  have hsp := Nat.pow_right_injective (by omega : 2 ≤ 2) (encNat.injective h2)
  have hm := encNat.injective h3
  have hsL := encNat.injective h4
  have hsV := encNat.injective h5
  have htL := encNat.injective h6
  have htV := encNat.injective h7
  have htW := encNat.injective h8
  have hwb := encNat.injective h9
  have hEl : I₁.edgeBits.length = I₂.edgeBits.length := by
    simp [length_edgeBits, hw, hd]
  obtain ⟨hEb, hWb⟩ := List.append_inj hbody hEl
  rcases I₁ with ⟨w₁, d₁, hw₁, e₁, wb₁, wt₁, b₁, m₁, sL₁, sV₁, tL₁, tV₁, tW₁⟩
  rcases I₂ with ⟨w₂, d₂, hw₂, e₂, wb₂, wt₂, b₂, m₂, sL₂, sV₂, tL₂, tV₂, tW₂⟩
  simp only at hw hd hsp hm hsL hsV htL htV htW hwb hEb hWb
  subst hw; subst hd; subst hsp; subst hm; subst hsL; subst hsV
  subst htL; subst htV; subst htW; subst hwb
  let J₁ : WeightedLayeredInst := ⟨w₁, d₁, hw₁, e₁, wb₁, wt₁, b₁, m₁, sL₁, sV₁, tL₁, tV₁, tW₁⟩
  let J₂ : WeightedLayeredInst := ⟨w₁, d₁, hw₂, e₂, wb₁, wt₂, b₁, m₁, sL₁, sV₁, tL₁, tV₁, tW₁⟩
  have hedge : ∀ l u v, e₁ l u v = e₂ l u v := by
    intro l u v
    have h1 := edgeBits_getElem? J₁ l.isLt u.isLt v.isLt
    have h2 := edgeBits_getElem? J₂ l.isLt u.isLt v.isLt
    rw [hEb] at h1
    have h3 := Option.some.inj (h1.symm.trans h2)
    simpa [J₁, J₂, toGraph, l.isLt, u.isLt, v.isLt] using h3
  have hweight : ∀ l u, wt₁ l u = wt₂ l u := by
    intro l u
    obtain ⟨r1, hr1⟩ := weightBits_drop J₁ (Nat.lt_succ_iff.mp l.isLt) u.isLt
    obtain ⟨r2, hr2⟩ := weightBits_drop J₂ (Nat.lt_succ_iff.mp l.isLt) u.isLt
    rw [hWb] at hr1
    have heq := hr1.symm.trans hr2
    have hpref : encodeHashWord wb₁ (weightFn J₁ l.val u.val) =
        encodeHashWord wb₁ (weightFn J₂ l.val u.val) :=
      (List.append_inj heq (by simp [length_encodeHashWord]; rfl)).1
    have hval := congrArg decodeHashWord hpref
    have h1lt : J₁.weightFn l.val u.val < 2 ^ wb₁ := weightFn_lt J₁ l.val u.val
    have h2lt : J₂.weightFn l.val u.val < 2 ^ wb₁ := weightFn_lt J₂ l.val u.val
    rw [decodeHashWord_encodeHashWord h1lt, decodeHashWord_encodeHashWord h2lt] at hval
    apply Fin.ext
    simpa [J₁, J₂, weightFn, l.isLt, u.isLt] using hval
  congr 1
  · funext l u v; exact hedge l u v
  · funext l u; exact hweight l u

end WeightedLayeredInst

/-- Canonical injective binary encoding of `WeightedLayeredInst`. -/
@[expose] def encWeightedLayeredInst : WeightedLayeredInst ↪ List Bool :=
  ⟨WeightedLayeredInst.encodeBits, WeightedLayeredInst.encodeBits_injective⟩

end WeightedInst

/-! ### 2. Logspace Streaming Backend for `WeightedLayeredInst` (`wlBackend`) -/

section WLBackend

/-- Environment `(hlen, width, depth, wBits)` carried by `wlBackend`. -/
abbrev WLEnv := ℕ × ℕ × ℕ × ℕ

/-- Canonical binary encoding of `WLEnv`. -/
@[expose] def encWLEnv : WLEnv ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

theorem encWLEnv_apply (e : WLEnv) :
    encWLEnv e = encPair encNat (encPair encNat (encPair encNat encNat)) e := rfl

/-- Decoded 10 header fields `(width, depth, span, evalMode, startL)` and
`(startV, targetL, targetV, targetW, wBits)`. -/
abbrev WLFields := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- State `((pos, fieldIdx, subStage, val, pow2), (done, ok), fields)` of the streaming 10-field
header reader. -/
abbrev WLInitState := (ℕ × ℕ × ℕ × ℕ × ℕ) × (Bool × Bool) × WLFields

/-- Canonical binary encoding of `WLFields`. -/
@[expose] def encWLFields : WLFields ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

theorem encWLFields_apply (f : WLFields) :
    encWLFields f =
      encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) f := rfl

/-- Canonical binary encoding of `WLInitState`. -/
@[expose] def encWLInitState : WLInitState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair (encPair encBool encBool) encWLFields)

theorem encWLInitState_apply (s : WLInitState) :
    encWLInitState s =
      encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair (encPair encBool encBool) encWLFields) s := rfl

/-- Update field `fi ∈ {0..9}` of `WLFields` to `val`. -/
@[expose] def wlSetField (fi val : ℕ) (f : WLFields) : WLFields :=
  let ((w, d, sp, m, sL), (sV, tL, tV, tW, wb)) := f
  if fi = 0 then ((val, d, sp, m, sL), (sV, tL, tV, tW, wb))
  else if fi = 1 then ((w, val, sp, m, sL), (sV, tL, tV, tW, wb))
  else if fi = 2 then ((w, d, val, m, sL), (sV, tL, tV, tW, wb))
  else if fi = 3 then ((w, d, sp, val, sL), (sV, tL, tV, tW, wb))
  else if fi = 4 then ((w, d, sp, m, val), (sV, tL, tV, tW, wb))
  else if fi = 5 then ((w, d, sp, m, sL), (val, tL, tV, tW, wb))
  else if fi = 6 then ((w, d, sp, m, sL), (sV, val, tV, tW, wb))
  else if fi = 7 then ((w, d, sp, m, sL), (sV, tL, val, tW, wb))
  else if fi = 8 then ((w, d, sp, m, sL), (sV, tL, tV, val, wb))
  else ((w, d, sp, m, sL), (sV, tL, tV, tW, val))

/-- Initial state of `WLInitState`. -/
@[expose] def wlInitStart : WLInitState :=
  ((0, 0, 0, 0, 1), (false, false), ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0)))

theorem wlInitStart_eq :
    wlInitStart = ((0, 0, 0, 0, 1), (false, false), ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0))) := rfl

/-- Termination predicate of `WLInitState`. -/
@[expose] def wlInitDone (s : WLInitState) : Bool := s.2.1.1

/-- Validity flag of `WLInitState`. -/
@[expose] def wlInitOk (s : WLInitState) : Bool := s.2.1.2

/-- Decoded `DCParams WLEnv` produced by `WLInitState`. -/
@[expose] def wlInitParams (s : WLInitState) : DCParams WLEnv :=
  let ((w, d, sp, m, sL), (sV, tL, tV, tW, wb)) := s.2.2
  ((w, d, sp, m, sL, sV, tL, tV, tW), (s.1.1, w, d, wb))

/-- Action of `WLInitState`. -/
@[expose] def wlInitAct (s : WLInitState) : StackAct :=
  if s.2.1.1 then .nop else .readInput s.1.1

/-- Deterministic transition of `WLInitState`. -/
@[expose] def wlInitNext (p : WLInitState × Option Bool) : WLInitState :=
  let ((pos, fi, ss, val, pw), (done, _ok), f) := p.1
  if done then p.1
  else
    match p.2 with
    | none => ((pos, fi, ss, 0, 1), (true, false), f)
    | some bit =>
      if ss = 0 then
        if bit then ((pos + 1, fi, 1, val, pw), (false, false), f)
        else
          let f' := wlSetField fi val f
          if fi = 9 then ((pos + 1, 9, 0, 0, 1), (true, true), f')
          else ((pos + 1, fi + 1, 0, 0, 1), (false, false), f')
      else
        let val' := if bit then val + pw else val
        ((pos + 1, fi, 0, val', pw + pw), (false, false), f)

/-- State `(pos, done, ans)` of the 1-step direct edge reader. -/
abbrev WLEdgeState := ℕ × Bool × Bool

/-- Canonical binary encoding of `WLEdgeState`. -/
@[expose] def encWLEdgeState : WLEdgeState ↪ List Bool :=
  encPair encNat (encPair encBool encBool)

theorem encWLEdgeState_apply (s : WLEdgeState) :
    encWLEdgeState s = encPair encNat (encPair encBool encBool) s := rfl

/-- Explicit `LayeredDCBackend` for `WeightedLayeredInst`. -/
@[simps -isSimp, expose] def wlBackend :
    LayeredDCBackend WLEnv WLInitState WLEdgeState WordReadState where
  initState := wlInitStart
  initDone := wlInitDone
  actInit := wlInitAct
  nextInit := wlInitNext
  initOk := wlInitOk
  initParams := wlInitParams
  defaultEnv := (0, 0, 0, 0)
  defaultEdge := (0, true, false)
  startEdge := fun ((hlen, width, _, _), l, u, v) =>
    (hlen + (l * width + u) * width + v, false, false)
  edgeDone := fun s => s.2.1
  actEdge := fun s => if s.2.1 then .nop else .readInput s.1
  nextEdge := fun (s, rep) => if s.2.1 then s else (s.1, true, rep == some true)
  edgeAns := fun s => s.2.2
  defaultWeight := wordReadDefault
  startWeight := fun ((hlen, width, depth, wBits), l, u) =>
    wordReadStart (hlen + depth * width * width + (l * width + u) * wBits) wBits
  weightDone := wordReadDone
  actWeight := wordReadAct
  nextWeight := wordReadNext
  weightAns := wordReadAns

private theorem wlSetField_ptls :
    PolyTimeLinSpace (fun p : (ℕ × ℕ) × WLFields => wlSetField p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encWLFields) encWLFields := by
  let encIn := encPair (encPair encNat encNat) encWLFields
  have hFi := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst (encA := encPair encNat encNat)
    (encB := encWLFields))
  have hVal := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.fst (encA := encPair encNat encNat)
    (encB := encWLFields))
  have hF : PolyTimeLinSpace (fun p : (ℕ × ℕ) × WLFields => p.2) encIn encWLFields :=
    PolyTimeLinSpace.snd
  have hF1 := PolyTimeLinSpace.fst.comp hF
  have hF2 := PolyTimeLinSpace.snd.comp hF
  have hw := PolyTimeLinSpace.fst.comp hF1
  have hd := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF1
  have hsp := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hF1
  have hm := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have hsL := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have hsV := PolyTimeLinSpace.fst.comp hF2
  have htL := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF2
  have htV := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hF2
  have htW := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF2
  have hwb := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF2
  let mk (a b c d e f g h i j : (ℕ × ℕ) × WLFields → ℕ)
      (ha : PolyTimeLinSpace a encIn encNat) (hb : PolyTimeLinSpace b encIn encNat)
      (hc : PolyTimeLinSpace c encIn encNat) (hd' : PolyTimeLinSpace d encIn encNat)
      (he : PolyTimeLinSpace e encIn encNat) (hf : PolyTimeLinSpace f encIn encNat)
      (hg : PolyTimeLinSpace g encIn encNat) (hh : PolyTimeLinSpace h encIn encNat)
      (hi : PolyTimeLinSpace i encIn encNat) (hj : PolyTimeLinSpace j encIn encNat) :
      PolyTimeLinSpace (fun p => ((a p, b p, c p, d p, e p), (f p, g p, h p, i p, j p)))
        encIn encWLFields :=
    (ha.prod (hb.prod (hc.prod (hd'.prod he)))).prod (hf.prod (hg.prod (hh.prod (hi.prod hj))))
  exact (PolyTimeLinSpace.iteDecide (hFi.eq (.const 0))
      (mk _ _ _ _ _ _ _ _ _ _ hVal hd hsp hm hsL hsV htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 1))
      (mk _ _ _ _ _ _ _ _ _ _ hw hVal hsp hm hsL hsV htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 2))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hVal hm hsL hsV htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 3))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hVal hsL hsV htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 4))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hVal hsV htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 5))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hsL hVal htL htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 6))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hsL hsV hVal htV htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 7))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hsL hsV htL hVal htW hwb)
    (PolyTimeLinSpace.iteDecide (hFi.eq (.const 8))
      (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hsL hsV htL htV hVal hwb)
    (mk _ _ _ _ _ _ _ _ _ _ hw hd hsp hm hsL hsV htL htV htW hVal)))))))))).of_fun_eq fun p => by
      rcases p with ⟨⟨fi, val⟩, ⟨⟨w, d, sp, m, sL⟩, ⟨sV, tL, tV, tW, wb⟩⟩⟩
      rfl

private theorem wlInitNext_ptls :
    PolyTimeLinSpace wlInitNext (encPair encWLInitState (encOption encBool)) encWLInitState := by
  let encIn := encPair encWLInitState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : WLInitState × Option Bool => p.1) encIn encWLInitState :=
    PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : WLInitState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hA := PolyTimeLinSpace.fst.comp hS
  have hPos := PolyTimeLinSpace.fst.comp hA
  have hFi := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA
  have hSs := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA
  have hVal := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA
  have hPw := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA
  have hDone :=
    (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)).comp hS
  have hF := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hS
  have hIsNone := hRep.eq (.const none)
  have hBit := hRep.eq (.const (some true))
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : WLInitState × Option Bool => v) encIn encNat :=
    .const v
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : WLInitState × Option Bool => v) encIn encBool :=
    .const v
  have hFail := (hPos.prod (hFi.prod (hSs.prod ((cN 0).prod (cN 1))))).prod
    (((cB true).prod (cB false)).prod hF)
  have hF' := wlSetField_ptls.comp ((hFi.prod hVal).prod hF)
  have hSs0T := (hPos.natSucc.prod (hFi.prod ((cN 1).prod (hVal.prod hPw)))).prod
    (((cB false).prod (cB false)).prod hF)
  have hSs0F9 := (hPos.natSucc.prod ((cN 9).prod ((cN 0).prod ((cN 0).prod (cN 1))))).prod
    (((cB true).prod (cB true)).prod hF')
  have hSs0FN := (hPos.natSucc.prod (hFi.natSucc.prod ((cN 0).prod ((cN 0).prod (cN 1))))).prod
    (((cB false).prod (cB false)).prod hF')
  have hSs0 := hBit.ite hSs0T (PolyTimeLinSpace.iteDecide (hFi.eq (cN 9)) hSs0F9 hSs0FN)
  have hVal' := hBit.ite (hVal.natAdd hPw) hVal
  have hSs1 := (hPos.natSucc.prod (hFi.prod ((cN 0).prod (hVal'.prod (hPw.natAdd hPw))))).prod
    (((cB false).prod (cB false)).prod hF)
  exact (hDone.ite hS (hIsNone.ite hFail
    (PolyTimeLinSpace.iteDecide (hSs.eq (cN 0)) hSs0 hSs1))).of_fun_eq fun p => by
    rcases p with ⟨⟨⟨pos, fi, ss, val, pw⟩, ⟨done, ok⟩, f⟩, rep⟩
    cases done
    · cases rep with
      | none => rfl
      | some bit =>
        cases bit <;> dsimp only [wlInitNext] <;> by_cases hss : ss = 0
        · by_cases h9 : fi = 9 <;> simp [hss, h9]
        · simp [hss]
        · simp [hss]
        · simp [hss]
    · rfl

private theorem wlInitParams_ptls :
    PolyTimeLinSpace wlInitParams encWLInitState (encDCParams encWLEnv) := by
  let encA5 := encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))
  let encB2 := encPair (encPair encBool encBool) encWLFields
  have hPos := PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.fst (encA := encA5) (encB := encB2))
  have hF := PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd (encA := encA5) (encB := encB2))
  have hF1 := PolyTimeLinSpace.fst.comp hF
  have hF2 := PolyTimeLinSpace.snd.comp hF
  have hw := PolyTimeLinSpace.fst.comp hF1
  have hd := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF1
  have hsp :=
    (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hF1
  have hm := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have hsL := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have hsV := PolyTimeLinSpace.fst.comp hF2
  have htL := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF2
  have htV :=
    (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hF2
  have htW := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF2
  have hwb := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF2
  exact ((hw.prod (hd.prod (hsp.prod (hm.prod (hsL.prod
      (hsV.prod (htL.prod (htV.prod htW)))))))).prod
    (hPos.prod (hw.prod (hd.prod hwb)))).of_fun_eq fun _ => rfl

private theorem wlStartEdge_ptls :
    PolyTimeLinSpace wlBackend.startEdge (encPair encWLEnv (encPair encNat (encPair encNat encNat)))
      encWLEdgeState := by
  let encIn := encPair encWLEnv (encPair encNat (encPair encNat encNat))
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : WLEnv × ℕ × ℕ × ℕ => v) encIn encBool := .const v
  have hE : PolyTimeLinSpace (fun p : WLEnv × ℕ × ℕ × ℕ => p.1) encIn encWLEnv :=
    PolyTimeLinSpace.fst
  have hH := PolyTimeLinSpace.fst.comp hE
  have hW := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hL := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd (encA := encWLEnv)
    (encB := encPair encNat (encPair encNat encNat)))
  have hU := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.snd (encA := encWLEnv) (encB := encPair encNat (encPair encNat encNat)))
  have hV := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.snd (encA := encWLEnv) (encB := encPair encNat (encPair encNat encNat)))
  have hOff := (hH.natAdd (((hL.natMul hW).natAdd hU).natMul hW)).natAdd hV
  exact (hOff.prod ((cB false).prod (cB false))).of_fun_eq fun p => by
    rcases p with ⟨⟨_, _, _, _⟩, _, _, _⟩; rfl

private theorem wlNextEdge_ptls :
    PolyTimeLinSpace wlBackend.nextEdge (encPair encWLEdgeState (encOption encBool))
      encWLEdgeState := by
  let encIn := encPair encWLEdgeState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : WLEdgeState × Option Bool => p.1) encIn encWLEdgeState :=
    PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : WLEdgeState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hP := PolyTimeLinSpace.fst.comp hS
  have hD := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  exact (hD.ite hS (hP.prod ((PolyTimeLinSpace.const true).prod
    (hRep.eq (.const (some true)))))).of_fun_eq fun p => by
    rcases p with ⟨⟨pos, done, ans⟩, rep⟩
    cases done <;> cases rep <;> simp [wlBackend]

private theorem wlStartWeight_ptls :
    PolyTimeLinSpace wlBackend.startWeight (encPair encWLEnv (encPair encNat encNat))
      encWordReadState := by
  let encIn := encPair encWLEnv (encPair encNat encNat)
  have hE : PolyTimeLinSpace (fun p : WLEnv × ℕ × ℕ => p.1) encIn encWLEnv :=
    PolyTimeLinSpace.fst
  have hH := PolyTimeLinSpace.fst.comp hE
  have hW := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hD := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE
  have hWB := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE
  have hL := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd (encA := encWLEnv)
    (encB := encPair encNat encNat))
  have hU := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd (encA := encWLEnv)
    (encB := encPair encNat encNat))
  have hOff :=
    (hH.natAdd ((hD.natMul hW).natMul hW)).natAdd (((hL.natMul hW).natAdd hU).natMul hWB)
  exact (wordReadStart_ptls.comp (hOff.prod hWB)).of_fun_eq fun p => by
    rcases p with ⟨⟨_, _, _, _⟩, _, _⟩; rfl

theorem wlBackend_ptls :
    LayeredDCBackendPTLS encWLEnv encWLInitState encWLEdgeState encWordReadState wlBackend where
  initDone := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)
  actInit := by
    have hD : PolyTimeLinSpace (fun s : WLInitState => s.2.1.1) encWLInitState encBool :=
      PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)
    have hP : PolyTimeLinSpace (fun s : WLInitState => s.1.1) encWLInitState encNat :=
      PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
    exact (hD.ite (.const StackAct.nop) (PolyTimeLinSpace.stackAct_readInput hP)).of_fun_eq
      fun _ => rfl
  nextInit := wlInitNext_ptls
  initOk := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)
  initParams := wlInitParams_ptls
  startEdge := wlStartEdge_ptls
  edgeDone := PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  actEdge :=
    ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).ite (.const StackAct.nop)
      (PolyTimeLinSpace.stackAct_readInput PolyTimeLinSpace.fst)).of_fun_eq fun _ => rfl
  nextEdge := wlNextEdge_ptls
  edgeAns := PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  startWeight := wlStartWeight_ptls
  weightDone := wordReadDone_ptls
  actWeight := wordReadAct_ptls
  nextWeight := wordReadNext_ptls
  weightAns := wordReadAns_ptls

private theorem length_encWLInitState_le {pos fi ss val pw w d sp m sL sV tL tV tW wb B : ℕ}
    {done ok : Bool}
    (h1 : pos ≤ B) (h2 : fi ≤ B) (h3 : ss ≤ B) (h4 : val ≤ B) (h5 : pw ≤ B)
    (h6 : w ≤ B) (h7 : d ≤ B) (h8 : sp ≤ B) (h9 : m ≤ B) (h10 : sL ≤ B)
    (h11 : sV ≤ B) (h12 : tL ≤ B) (h13 : tV ≤ B) (h14 : tW ≤ B) (h15 : wb ≤ B) :
    (encWLInitState ((pos, fi, ss, val, pw), (done, ok),
      ((w, d, sp, m, sL), (sV, tL, tV, tW, wb)))).length ≤
      48 * (Nat.log2 B + 1) + 48 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL pos h1; have a2 := hL fi h2; have a3 := hL ss h3; have a4 := hL val h4
  have a5 := hL pw h5; have a6 := hL w h6; have a7 := hL d h7; have a8 := hL sp h8
  have a9 := hL m h9; have a10 := hL sL h10; have a11 := hL sV h11; have a12 := hL tL h12
  have a13 := hL tV h13; have a14 := hL tW h14; have a15 := hL wb h15
  simp only [encWLInitState, encWLFields, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem wlInit_run_frame (input : List Bool) (subSmax PosMax fi : ℕ) (f : WLFields)
    (w rest : List Bool) (pos0 remSteps : ℕ) (sEnd : WLInitState)
    (hdrop : input.drop pos0 = frame w ++ rest)
    (hPos : pos0 + (frame w).length ≤ PosMax)
    (hSz : ∀ pos' ss' val' pw',
      pos0 ≤ pos' → pos' ≤ pos0 + (frame w).length → ss' ≤ 1 →
      val' < 2 ^ w.length → pw' ≤ 2 ^ w.length →
      (encWLInitState ((pos', fi, ss', val', pw'), (false, false), f)).length ≤ subSmax)
    (hCont : DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      remSteps
      (if fi = 9 then ((pos0 + (frame w).length, 9, 0, 0, 1), (true, true),
          wlSetField fi (decodeHashWord w) f)
       else ((pos0 + (frame w).length, fi + 1, 0, 0, 1), (false, false),
          wlSetField fi (decodeHashWord w) f)) sEnd) :
    DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      ((frame w).length + remSteps) ((pos0, fi, 0, 0, 1), (false, false), f) sEnd := by
  have hgen : ∀ (w' : List Bool) (pos bi val : ℕ),
      input.drop pos = frame w' ++ rest →
      pos0 ≤ pos → pos + (frame w').length = pos0 + (frame w).length →
      bi + w'.length = w.length → val < 2 ^ bi →
      (∀ (val' : ℕ), val' = val + 2 ^ bi * decodeHashWord w' →
        DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax remSteps
          (if fi = 9 then ((pos + (frame w').length, 9, 0, 0, 1), (true, true),
              wlSetField fi val' f)
           else ((pos + (frame w').length, fi + 1, 0, 0, 1), (false, false),
              wlSetField fi val' f)) sEnd) →
      DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
        ((frame w').length + remSteps) ((pos, fi, 0, val, 2 ^ bi), (false, false), f) sEnd := by
    intro w'
    induction w' with
    | nil =>
      intro pos bi val hdp hge hpeq hbi hval hC
      have hget : input[pos]? = some false := by
        have h1 : input[pos]? = (input.drop pos)[0]? := by simp [List.getElem?_drop]
        rw [h1, hdp]; rfl
      have hpeq' : pos + 1 = pos0 + (frame w).length := by simpa [frame] using hpeq
      have hsz0 := hSz pos 0 val (2 ^ bi) hge (by omega) (Nat.zero_le _)
        (hval.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.pow_le_pow_right two_pos (by omega))
      simp only [frame, List.flatMap_nil, List.nil_append, List.length_singleton,
        Nat.add_comm 1 remSteps]
      refine DetSubRun.of_readInput (pos := pos) hsz0 rfl rfl (by omega) ?_
      rw [hget]
      have hC' := hC val (by simp [decodeHashWord_eq])
      simp only [frame, List.flatMap_nil, List.nil_append, List.length_singleton] at hC'
      simpa [wlInitNext] using hC'
    | cons b bs ih =>
      intro pos bi val hdp hge hpeq hbi hval hC
      have hlen : (frame (b :: bs)).length = (frame bs).length + 2 := by simp [frame]
      have hget0 : input[pos]? = some true := by
        have h1 : input[pos]? = (input.drop pos)[0]? := by simp [List.getElem?_drop]
        rw [h1, hdp]; simp [frame]
      have hget1 : input[pos + 1]? = some b := by
        have h1 : input[pos + 1]? = (input.drop pos)[1]? := by simp [List.getElem?_drop]
        rw [h1, hdp]; simp [frame]
      have hdp2 : input.drop (pos + 2) = frame bs ++ rest := by
        have h1 : input.drop (pos + 2) = (input.drop pos).drop 2 := by simp [List.drop_drop]
        rw [h1, hdp]; simp [frame]
      have hsz0 := hSz pos 0 val (2 ^ bi) hge (by omega) (Nat.zero_le _)
        (hval.trans_le (Nat.pow_le_pow_right two_pos (by simp at hbi; omega)))
        (Nat.pow_le_pow_right two_pos (by simp at hbi; omega))
      have hsz1 := hSz (pos + 1) 1 val (2 ^ bi) (by omega) (by omega) le_rfl
        (hval.trans_le (Nat.pow_le_pow_right two_pos (by simp at hbi; omega)))
        (Nat.pow_le_pow_right two_pos (by simp at hbi; omega))
      rw [hlen, show (frame bs).length + 2 + remSteps = ((frame bs).length + remSteps + 1) + 1 by
        omega]
      refine DetSubRun.of_readInput (pos := pos) hsz0 rfl rfl (by omega) ?_
      rw [hget0]
      simp only [wlInitNext, Bool.false_eq_true, ↓reduceIte]
      refine DetSubRun.of_readInput (pos := pos + 1) hsz1 rfl rfl (by omega) ?_
      rw [hget1]
      let val' := if b then val + 2 ^ bi else val
      have hval' : val' < 2 ^ (bi + 1) := by
        dsimp only [val']; rw [pow_succ']; cases b <;> simp <;> omega
      have hpow2 : 2 ^ bi + 2 ^ bi = 2 ^ (bi + 1) := by rw [pow_succ']; omega
      have hrec := ih (pos + 2) (bi + 1) val' hdp2 (by omega) (by omega) (by simp at hbi; omega)
        hval' fun v' hv' => by
          have hvEq : v' = val + 2 ^ bi * decodeHashWord (b :: bs) := by
            rw [hv', decodeHashWord_cons, pow_succ']
            dsimp only [val']; cases b <;> simp <;> ring
          have hposEq : pos + 2 + (frame bs).length = pos + (frame (b :: bs)).length := by omega
          rw [hposEq]
          exact hC v' hvEq
      simpa [wlInitNext, hpow2, val', Nat.add_assoc] using hrec
  simpa only [pow_zero, one_mul, zero_add] using
    hgen w pos0 0 0 hdrop le_rfl rfl (by omega) (by decide) fun v' hv' => by
      simp only [zero_add, pow_zero, one_mul] at hv'; rw [hv']; exact hCont

private theorem two_pow_encNat_le {n B : ℕ} (h : 2 * n + 2 ≤ B) : 2 ^ (encNat n).length ≤ B := by
  by_cases h0 : n = 0
  · subst h0; simp [encNat_apply]; omega
  · have hle := length_encNat_le_log2_succ n
    have hp := Nat.pow_le_pow_right two_pos hle
    have hlg : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
    rw [pow_succ'] at hp; omega

private theorem wlInit_step_nat (input : List Bool) (subSmax PosMax B fi val stepLen : ℕ)
    (f f' : WLFields) (rest : List Bool) (pos0 remSteps : ℕ) (sEnd : WLInitState)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax)
    (hfi : fi < 9) (hB9 : 9 ≤ B)
    (hStep : stepLen = (frame (encNat val)).length)
    (hdrop : input.drop pos0 = frame (encNat val) ++ rest)
    (hPos : pos0 + stepLen ≤ PosMax)
    (hposB : pos0 + stepLen ≤ B)
    (hvalB : 2 * val + 2 ≤ B)
    (hfB : f.1.1 ≤ B ∧ f.1.2.1 ≤ B ∧ f.1.2.2.1 ≤ B ∧ f.1.2.2.2.1 ≤ B ∧ f.1.2.2.2.2 ≤ B ∧
      f.2.1 ≤ B ∧ f.2.2.1 ≤ B ∧ f.2.2.2.1 ≤ B ∧ f.2.2.2.2.1 ≤ B ∧ f.2.2.2.2.2 ≤ B)
    (hf' : wlSetField fi val f = f')
    (hCont : DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      remSteps ((pos0 + stepLen, fi + 1, 0, 0, 1), (false, false), f') sEnd) :
    DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      (stepLen + remSteps) ((pos0, fi, 0, 0, 1), (false, false), f) sEnd := by
  subst hStep
  have hpow := two_pow_encNat_le hvalB
  refine wlInit_run_frame input subSmax PosMax fi f (encNat val) rest pos0 remSteps sEnd
    hdrop hPos (fun pos' ss' val' pw' _ hp hss hv hpw => ?_) ?_
  · exact (length_encWLInitState_le (hp.trans hposB) (hfi.le.trans hB9) (hss.trans (by omega))
      (hv.le.trans hpow) (hpw.trans hpow) hfB.1 hfB.2.1 hfB.2.2.1 hfB.2.2.2.1 hfB.2.2.2.2.1
      hfB.2.2.2.2.2.1 hfB.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.2.1
      hfB.2.2.2.2.2.2.2.2.2).trans hB
  · have hne : fi ≠ 9 := by omega
    simp only [hne, ↓reduceIte, decodeHashWord_encNat, hf']
    exact hCont

private theorem wlInit_step_last (input : List Bool) (subSmax PosMax B val stepLen : ℕ)
    (f f' : WLFields) (rest : List Bool) (pos0 : ℕ)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax) (hB9 : 9 ≤ B)
    (hStep : stepLen = (frame (encNat val)).length)
    (hdrop : input.drop pos0 = frame (encNat val) ++ rest)
    (hPos : pos0 + stepLen ≤ PosMax)
    (hposB : pos0 + stepLen ≤ B)
    (hvalB : 2 * val + 2 ≤ B)
    (hfB : f.1.1 ≤ B ∧ f.1.2.1 ≤ B ∧ f.1.2.2.1 ≤ B ∧ f.1.2.2.2.1 ≤ B ∧ f.1.2.2.2.2 ≤ B ∧
      f.2.1 ≤ B ∧ f.2.2.1 ≤ B ∧ f.2.2.2.1 ≤ B ∧ f.2.2.2.2.1 ≤ B ∧ f.2.2.2.2.2 ≤ B)
    (hf' : wlSetField 9 val f = f') :
    DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      stepLen ((pos0, 9, 0, 0, 1), (false, false), f)
      ((pos0 + stepLen, 9, 0, 0, 1), (true, true), f') := by
  subst hStep; subst hf'
  have hpow := two_pow_encNat_le hvalB
  have hvalLe : val ≤ B := by omega
  have hEnd : (encWLInitState
      ((pos0 + (frame (encNat val)).length, 9, 0, 0, 1), (true, true),
        wlSetField 9 val f)).length ≤ subSmax := by
    rcases f with ⟨⟨a0, a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9⟩⟩
    exact (length_encWLInitState_le hposB hB9 (Nat.zero_le _) (Nat.zero_le _) (by omega)
      hfB.1 hfB.2.1 hfB.2.2.1 hfB.2.2.2.1 hfB.2.2.2.2.1
      hfB.2.2.2.2.2.1 hfB.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.2.1
      hvalLe).trans hB
  simpa only [add_zero] using
    wlInit_run_frame input subSmax PosMax 9 f (encNat val) rest pos0 0
      ((pos0 + (frame (encNat val)).length, 9, 0, 0, 1), (true, true), wlSetField 9 val f)
      hdrop hPos (fun pos' ss' val' pw' _ hp hss hv hpw =>
        (length_encWLInitState_le (hp.trans hposB) hB9 (hss.trans (by omega))
          (hv.le.trans hpow) (hpw.trans hpow) hfB.1 hfB.2.1 hfB.2.2.1 hfB.2.2.2.1 hfB.2.2.2.2.1
          hfB.2.2.2.2.2.1 hfB.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.1 hfB.2.2.2.2.2.2.2.2.1
          hfB.2.2.2.2.2.2.2.2.2).trans hB)
      (by simp only [↓reduceIte, decodeHashWord_encNat]; exact DetSubRun.of_done rfl hEnd)

private theorem drop_advance {input a b : List Bool} {p len : ℕ}
    (hlen : len = a.length) (h : input.drop p = a ++ b) : input.drop (p + len) = b := by
  subst hlen
  rw [← List.drop_drop, h, List.drop_append_of_le_length le_rfl,
    List.drop_of_length_le le_rfl, List.nil_append]

private theorem wlInit_run_hi5 (input payload : List Bool) (subSmax PosMax B pos5 : ℕ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 L5 L6 L7 L8 L9 : ℕ)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax) (hB9 : 9 ≤ B)
    (hL5 : L5 = (frame (encNat f5)).length) (hL6 : L6 = (frame (encNat f6)).length)
    (hL7 : L7 = (frame (encNat f7)).length) (hL8 : L8 = (frame (encNat f8)).length)
    (hL9 : L9 = (frame (encNat f9)).length)
    (hdrop : input.drop pos5 =
      frame (encNat f5) ++ (frame (encNat f6) ++ (frame (encNat f7) ++
        (frame (encNat f8) ++ (frame (encNat f9) ++ payload)))))
    (hEnd : pos5 + (L5 + (L6 + (L7 + (L8 + L9)))) ≤ PosMax)
    (hEndB : pos5 + (L5 + (L6 + (L7 + (L8 + L9)))) ≤ B)
    (h0 : f0 ≤ B) (h1 : f1 ≤ B) (h2 : f2 ≤ B) (h3 : f3 ≤ B) (h4 : f4 ≤ B)
    (h5 : 2 * f5 + 2 ≤ B) (h6 : 2 * f6 + 2 ≤ B) (h7 : 2 * f7 + 2 ≤ B)
    (h8 : 2 * f8 + 2 ≤ B) (h9 : 2 * f9 + 2 ≤ B) :
    DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax
      (L5 + (L6 + (L7 + (L8 + L9))))
      ((pos5, 5, 0, 0, 1), (false, false), ((f0, f1, f2, f3, f4), (0, 0, 0, 0, 0)))
      ((pos5 + (L5 + (L6 + (L7 + (L8 + L9)))), 9, 0, 0, 1), (true, true),
        ((f0, f1, f2, f3, f4), (f5, f6, f7, f8, f9))) := by
  have hd6 := drop_advance hL5 hdrop
  have hd7 := drop_advance hL6 hd6
  have hd8 := drop_advance hL7 hd7
  have hd9 := drop_advance hL8 hd8
  have h5' : f5 ≤ B := by omega
  have h6' : f6 ≤ B := by omega
  have h7' : f7 ≤ B := by omega
  have h8' : f8 ≤ B := by omega
  have h0B : 0 ≤ B := Nat.zero_le B
  have h9r := wlInit_step_last input subSmax PosMax B f9 L9
    ((f0, f1, f2, f3, f4), (f5, f6, f7, f8, 0)) ((f0, f1, f2, f3, f4), (f5, f6, f7, f8, f9))
    payload _ hB hB9 hL9 hd9 (by omega) (by omega) h9
    ⟨h0, h1, h2, h3, h4, h5', h6', h7', h8', h0B⟩ rfl
  have h8r := wlInit_step_nat input subSmax PosMax B 8 f8 L8
    ((f0, f1, f2, f3, f4), (f5, f6, f7, 0, 0)) ((f0, f1, f2, f3, f4), (f5, f6, f7, f8, 0)) _ _ _ _
    hB (by decide) hB9 hL8 hd8 (by omega) (by omega) h8
    ⟨h0, h1, h2, h3, h4, h5', h6', h7', h0B, h0B⟩ rfl h9r
  have h7r := wlInit_step_nat input subSmax PosMax B 7 f7 L7
    ((f0, f1, f2, f3, f4), (f5, f6, 0, 0, 0)) ((f0, f1, f2, f3, f4), (f5, f6, f7, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL7 hd7 (by omega) (by omega) h7
    ⟨h0, h1, h2, h3, h4, h5', h6', h0B, h0B, h0B⟩ rfl h8r
  have h6r := wlInit_step_nat input subSmax PosMax B 6 f6 L6
    ((f0, f1, f2, f3, f4), (f5, 0, 0, 0, 0)) ((f0, f1, f2, f3, f4), (f5, f6, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL6 hd6 (by omega) (by omega) h6
    ⟨h0, h1, h2, h3, h4, h5', h0B, h0B, h0B, h0B⟩ rfl h7r
  have h5r := wlInit_step_nat input subSmax PosMax B 5 f5 L5
    ((f0, f1, f2, f3, f4), (0, 0, 0, 0, 0)) ((f0, f1, f2, f3, f4), (f5, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL5 hdrop (by omega) (by omega) h5
    ⟨h0, h1, h2, h3, h4, h0B, h0B, h0B, h0B, h0B⟩ rfl h6r
  have hpos : ((((pos5 + L5) + L6) + L7) + L8) + L9 = pos5 + (L5 + (L6 + (L7 + (L8 + L9)))) := by
    omega
  rw [hpos] at h5r
  exact h5r

/-- Generic 10-field framed header parser execution for `WLInitState`. -/
theorem wlInit_run_10 (input payload : List Bool) (subSmax PosMax B hlen0 : ℕ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : ℕ)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax) (hB9 : 9 ≤ B)
    (hIn : input = frame (encNat f0) ++ frame (encNat f1) ++ frame (encNat f2) ++
      frame (encNat f3) ++ frame (encNat f4) ++ frame (encNat f5) ++ frame (encNat f6) ++
      frame (encNat f7) ++ frame (encNat f8) ++ frame (encNat f9) ++ payload)
    (hlenEq : hlen0 = (frame (encNat f0)).length + (frame (encNat f1)).length +
      (frame (encNat f2)).length + (frame (encNat f3)).length + (frame (encNat f4)).length +
      (frame (encNat f5)).length + (frame (encNat f6)).length + (frame (encNat f7)).length +
      (frame (encNat f8)).length + (frame (encNat f9)).length)
    (hlen : hlen0 ≤ PosMax) (hlenB : hlen0 ≤ B)
    (h0 : 2 * f0 + 2 ≤ B) (h1 : 2 * f1 + 2 ≤ B) (h2 : 2 * f2 + 2 ≤ B) (h3 : 2 * f3 + 2 ≤ B)
    (h4 : 2 * f4 + 2 ≤ B) (h5 : 2 * f5 + 2 ≤ B) (h6 : 2 * f6 + 2 ≤ B) (h7 : 2 * f7 + 2 ≤ B)
    (h8 : 2 * f8 + 2 ≤ B) (h9 : 2 * f9 + 2 ≤ B) :
    DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext input subSmax PosMax hlen0
      wlInitStart
      ((hlen0, 9, 0, 0, 1), (true, true), ((f0, f1, f2, f3, f4), (f5, f6, f7, f8, f9))) := by
  have hd0 : input.drop 0 =
      frame (encNat f0) ++ (frame (encNat f1) ++ (frame (encNat f2) ++ (frame (encNat f3) ++
        (frame (encNat f4) ++ (frame (encNat f5) ++ (frame (encNat f6) ++ (frame (encNat f7) ++
          (frame (encNat f8) ++ (frame (encNat f9) ++ payload))))))))) := by
    simp only [List.drop_zero, hIn, List.append_assoc]
  generalize hL0 : (frame (encNat f0)).length = L0 at hlenEq
  generalize hL1 : (frame (encNat f1)).length = L1 at hlenEq
  generalize hL2 : (frame (encNat f2)).length = L2 at hlenEq
  generalize hL3 : (frame (encNat f3)).length = L3 at hlenEq
  generalize hL4 : (frame (encNat f4)).length = L4 at hlenEq
  generalize hL5 : (frame (encNat f5)).length = L5 at hlenEq
  generalize hL6 : (frame (encNat f6)).length = L6 at hlenEq
  generalize hL7 : (frame (encNat f7)).length = L7 at hlenEq
  generalize hL8 : (frame (encNat f8)).length = L8 at hlenEq
  generalize hL9 : (frame (encNat f9)).length = L9 at hlenEq
  have hd1 := drop_advance hL0.symm hd0
  have hd2 := drop_advance hL1.symm hd1
  have hd3 := drop_advance hL2.symm hd2
  have hd4 := drop_advance hL3.symm hd3
  have hd5 := drop_advance hL4.symm hd4
  have h0' : f0 ≤ B := by omega
  have h1' : f1 ≤ B := by omega
  have h2' : f2 ≤ B := by omega
  have h3' : f3 ≤ B := by omega
  have h4' : f4 ≤ B := by omega
  have h0B : 0 ≤ B := Nat.zero_le B
  have hhi := wlInit_run_hi5 input payload subSmax PosMax B _ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    L5 L6 L7 L8 L9 hB hB9 hL5.symm hL6.symm hL7.symm hL8.symm hL9.symm
    hd5 (by omega) (by omega) h0' h1' h2' h3' h4' h5 h6 h7 h8 h9
  have h4r := wlInit_step_nat input subSmax PosMax B 4 f4 L4
    ((f0, f1, f2, f3, 0), (0, 0, 0, 0, 0)) ((f0, f1, f2, f3, f4), (0, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL4.symm hd4 (by omega) (by omega) h4
    ⟨h0', h1', h2', h3', h0B, h0B, h0B, h0B, h0B, h0B⟩ rfl hhi
  have h3r := wlInit_step_nat input subSmax PosMax B 3 f3 L3
    ((f0, f1, f2, 0, 0), (0, 0, 0, 0, 0)) ((f0, f1, f2, f3, 0), (0, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL3.symm hd3 (by omega) (by omega) h3
    ⟨h0', h1', h2', h0B, h0B, h0B, h0B, h0B, h0B, h0B⟩ rfl h4r
  have h2r := wlInit_step_nat input subSmax PosMax B 2 f2 L2
    ((f0, f1, 0, 0, 0), (0, 0, 0, 0, 0)) ((f0, f1, f2, 0, 0), (0, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL2.symm hd2 (by omega) (by omega) h2
    ⟨h0', h1', h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B⟩ rfl h3r
  have h1r := wlInit_step_nat input subSmax PosMax B 1 f1 L1
    ((f0, 0, 0, 0, 0), (0, 0, 0, 0, 0)) ((f0, f1, 0, 0, 0), (0, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL1.symm hd1 (by omega) (by omega) h1
    ⟨h0', h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B⟩ rfl h2r
  have h0r := wlInit_step_nat input subSmax PosMax B 0 f0 L0
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0)) ((f0, 0, 0, 0, 0), (0, 0, 0, 0, 0)) _ _ _ _
    hB (by decide) hB9 hL0.symm hd0 (by omega) (by omega) h0
    ⟨h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B, h0B⟩ rfl h1r
  have hsteps : L0 + (L1 + (L2 + (L3 + (L4 + (L5 + (L6 + (L7 + (L8 + L9)))))))) = hlen0 := by
    omega
  have hpos : ((((0 + L0) + L1) + L2) + L3) + L4 + (L5 + (L6 + (L7 + (L8 + L9)))) = hlen0 := by
    omega
  rw [hsteps, hpos] at h0r
  exact h0r

/-- Exact execution of `WLInitState` on `I.encodeBits`. -/
theorem wlInit_run_valid (I : WeightedLayeredInst) (subSmax PosMax B : ℕ)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax)
    (hPos : I.headerBits.length ≤ PosMax)
    (hB_hlen : I.headerBits.length ≤ B) (hB_9 : 9 ≤ B)
    (hB_pow : 2 * (I.width + I.depth + 2 ^ I.blockExp + I.evalMode + I.startL + I.startV +
      I.targetL + I.targetV + I.targetW + I.wBits + 1) ≤ B) :
    ∃ s1, DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext I.encodeBits subSmax PosMax
        I.headerBits.length wlInitStart s1 ∧
      wlInitOk s1 = true ∧
      wlInitParams s1 =
        ((I.width, I.depth, 2 ^ I.blockExp, I.evalMode, I.startL, I.startV, I.targetL,
          I.targetV, I.targetW), (I.headerBits.length, I.width, I.depth, I.wBits)) := by
  have hLenEq : I.headerBits.length =
      (frame (encNat I.width)).length + (frame (encNat I.depth)).length +
      (frame (encNat (2 ^ I.blockExp))).length + (frame (encNat I.evalMode)).length +
      (frame (encNat I.startL)).length + (frame (encNat I.startV)).length +
      (frame (encNat I.targetL)).length + (frame (encNat I.targetV)).length +
      (frame (encNat I.targetW)).length + (frame (encNat I.wBits)).length := by
    simp only [WeightedLayeredInst.headerBits, List.length_append]
  have hInEq : I.encodeBits =
      frame (encNat I.width) ++ frame (encNat I.depth) ++ frame (encNat (2 ^ I.blockExp)) ++
      frame (encNat I.evalMode) ++ frame (encNat I.startL) ++ frame (encNat I.startV) ++
      frame (encNat I.targetL) ++ frame (encNat I.targetV) ++ frame (encNat I.targetW) ++
      frame (encNat I.wBits) ++ (I.edgeBits ++ I.weightBits) := by
    simp only [WeightedLayeredInst.encodeBits, WeightedLayeredInst.headerBits, List.append_assoc]
  have hsp0 : 1 ≤ 2 ^ I.blockExp := Nat.one_le_two_pow
  generalize hH : I.headerBits.length = hlen0 at hPos hB_hlen hLenEq ⊢
  have hrun := wlInit_run_10 I.encodeBits (I.edgeBits ++ I.weightBits) subSmax PosMax B hlen0
    I.width I.depth (2 ^ I.blockExp) I.evalMode I.startL I.startV I.targetL I.targetV I.targetW
    I.wBits hB hB_9 hInEq hLenEq hPos hB_hlen (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨_, hrun, rfl, rfl⟩

end WLBackend


end Papers.arxiv_2512_09374
