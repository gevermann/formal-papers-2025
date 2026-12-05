module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.AlgorithmDefs
import Mathlib.Tactic.Abel

/-!
# Sum-of-Max Chain Partition: `Update-s-maximal` (Algorithm 3)

This module defines and verifies `updateMaximalFuel` and `updateMaximal` (**Algorithm 3**,
`main.tex:908-923` and Section 4) of Ruixi Luo, Taikun Zhu, and Kai Jin, *Sum-of-Max Chain
Partition of a Tree* (`arXiv:2503.11526`).

## Main definitions

* `updateMaximalFuel`, `updateMaximal`: Algorithm 3 (`Update-s-maximal(v)`).
* `childAnc`, `candMaxSet`, `lostMaxSet`, `UpdateMaximalInv`, `UpdateMaximalFrame`: loop
  invariant and frame predicate for `updateMaximalFuel`.

## Main results

* `updateMaximal_spec`: exact heap, representative, and disjoint-set transformation (including
  completeness at termination via Lemma 6 and the Transitivity Remark), frame preservation,
  `O(log n)` per-lost heap bound, and `O(α(n))` Tarjan amortized disjoint-set bound.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

/-! ### Algorithm 3 (`Update-s-maximal(v)`) and Verification -/

private theorem ite_congr_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : (@ite _ p dp a b) = (@ite _ q dq a b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, show ¬q from fun hq ↦ hp (h.mpr hq)]

private theorem option_or_ite_eq {α : Type*} {p q r : Prop}
    {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} {a b c : α}
    (hp : p → a = c) (hq : ¬p → q → b = c) (hiff : p ∨ q ↔ r) :
    (@ite _ p dp (some a) none).or (@ite _ q dq (some b) none) =
      @ite _ r dr (some c) none := by
  by_cases h1 : p
  · have h3 : r := hiff.mp (Or.inl h1)
    simp [h1, h3, hp h1]
  · by_cases h2 : q
    · have h3 : r := hiff.mp (Or.inr h2)
      simp [h1, h2, h3, hq h1 h2]
    · have h3 : ¬r := fun hr ↦ (hiff.mpr hr).elim h1 h2
      simp [h1, h2, h3]

private theorem ite_ite_of_not_snd {α : Type*} {p q r : Prop}
    {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} {a b : Option α}
    (hq : ¬q) (hpr : p ↔ r) :
    (@ite _ p dp a (@ite _ q dq b none)) = @ite _ r dr a none := by
  by_cases hp : p
  · simp [hp, hpr.mp hp]
  · simp [hp, hq, show ¬r from fun hr ↦ hp (hpr.mpr hr)]

private theorem ite_ite_of_not_fst {α : Type*} {p q r : Prop}
    {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} {a b : Option α}
    (hp : ¬p) (hqr : q ↔ r) :
    (@ite _ p dp a (@ite _ q dq b none)) = @ite _ r dr b none := by
  by_cases hq : q
  · simp [hp, hq, hqr.mp hq]
  · simp [hp, hq, show ¬r from fun hr ↦ hq (hqr.mpr hr)]

section Algorithm3

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R]

/-- Fuel-bounded execution of **Algorithm 3 (`Update-s-maximal(v)`)** (`main.tex:908-923` and
Section 4 `r`-maximal generalization). -/
def updateMaximalFuel (s : Fin n → C) (rk : Fin n → R) (v : Fin n) :
    ℕ → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)
  | 0, st => mkAlgRes st { umHeap := 1 }
  | fuel + 1, st =>
      let rMinS := BinomialHeap.findMin st.heapS v
      match rMinS.ret with
      | none => mkAlgRes st { umHeap := rMinS.time }
      | some x =>
          let rKeyS := BinomialHeap.keyValue st.heapS x
          if rKeyS.ret ≤ rk v then
            match st.repBH x with
            | none => mkAlgRes st { umHeap := rMinS.time + rKeyS.time + 1 }
            | some z =>
                let rKc := BinomialHeap.keyValue st.heapBH z
                let rKh := BinomialHeap.keyValue st.heapH z
                let g := rKc.ret - rKh.ret + s v - s x
                let rAddH := BinomialHeap.addAll st.heapH x g
                let rMeldH := BinomialHeap.meld rAddH.ret v x
                let rDelBH := BinomialHeap.deleteVertex st.heapBH v z
                let rMeldS := BinomialHeap.meld st.heapS v x
                let rDelS := BinomialHeap.deleteVertex rMeldS.ret v x
                let rUnion := st.ds.unionInto x v v
                let st' : AlgState n W C R :=
                  { st with
                    heapH := rMeldH.ret
                    heapBH := rDelBH.ret
                    heapS := rDelS.ret
                    ds := rUnion.ret
                    repBH := fun u ↦ if u = x then none else st.repBH u }
                let stepBd : TimeBreakdown :=
                  { umHeap := rMinS.time + rKeyS.time + rKc.time + rKh.time + rAddH.time +
                      rMeldH.time + rDelBH.time + rMeldS.time + rDelS.time + 1
                    umDs := rUnion.time }
                let recRes := updateMaximalFuel s rk v fuel st'
                mkAlgRes recRes.ret.1 (stepBd + recRes.ret.2)
          else
            mkAlgRes st { umHeap := rMinS.time + rKeyS.time + 1 }

/-- **Algorithm 3 (`Update-s-maximal(v)`)** (`main.tex:908-923`), invoked with fuel `n`. -/
def updateMaximal (s : Fin n → C) (rk : Fin n → R) (v : Fin n) (st : AlgState n W C R) :
    TimeM ℕ (AlgState n W C R × TimeBreakdown) :=
  updateMaximalFuel s rk v n st

/-- Unique child `c ∈ Child(v)` whose subtree `T_c` contains `u` (defaulting to `v` if none). -/
noncomputable def childAnc {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v u : Fin n) : Fin n := by
  classical
  exact if h : ∃ c ∈ childrenOf hT r v, u ∈ subtreeFinset hT r c then Classical.choose h else v

theorem childAnc_eq {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v c u : Fin n}
    (hc : hT.IsChild r v c) (hu : u ∈ subtreeFinset hT r c) :
    childAnc hT r v u = c := by
  classical
  have hex : ∃ c' ∈ childrenOf hT r v, u ∈ subtreeFinset hT r c' :=
    ⟨c, mem_childrenOf.mpr hc, hu⟩
  simp only [childAnc, hex, ↓reduceDIte]
  obtain ⟨hc', hu'⟩ := Classical.choose_spec hex
  exact isChild_unique_of_mem_subtree (mem_childrenOf.mp hc') hc hu' hu

theorem childAnc_spec {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v u : Fin n}
    (hu : u ∈ subtreeFinset hT r v) (huv : u ≠ v) :
    hT.IsChild r v (childAnc hT r v u) ∧ u ∈ subtreeFinset hT r (childAnc hT r v u) := by
  obtain ⟨c, hc, huc⟩ := (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hu |>.resolve_left huv
  rw [childAnc_eq (mem_childrenOf.mp hc) huc]
  exact ⟨mem_childrenOf.mp hc, huc⟩

/-- Set `U₀(v) = ⋃_{c ∈ Child(v)} (win*_c ∩ win_v)` of vertices that were rank-maximal in their
child subtree and survived `Over-weight`. -/
noncomputable def candMaxSet {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n) : Finset (Fin n) := by
  classical
  exact (childrenOf hT r v).biUnion (fun c ↦ winStar hT r w w₀ rk c ∩ window hT r w w₀ v)

/-- Set `L(v) = U₀(v) \ win*_v` of vertices losing rank-maximality at `v` while staying in
`win_v`. -/
noncomputable def lostMaxSet {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n) : Finset (Fin n) := by
  classical
  exact candMaxSet hT r w w₀ rk v \ winStar hT r w w₀ rk v

omit [AddCommGroup R] in
theorem mem_candMaxSet {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v x : Fin n}
    {w : Fin n → W} {w₀ : W} {rk : Fin n → R} :
    x ∈ candMaxSet hT r w w₀ rk v ↔
      ∃ c ∈ childrenOf hT r v, x ∈ winStar hT r w w₀ rk c ∧ x ∈ window hT r w w₀ v := by
  classical
  simp [candMaxSet]

omit [AddCommGroup R] in
theorem mem_candMaxSet_iff_childAnc {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v x : Fin n}
    {w : Fin n → W} {w₀ : W} {rk : Fin n → R} :
    x ∈ candMaxSet hT r w w₀ rk v ↔
      x ∈ window hT r w w₀ v ∧ x ≠ v ∧ x ∈ winStar hT r w w₀ rk (childAnc hT r v x) := by
  rw [mem_candMaxSet]
  constructor
  · rintro ⟨c, hc, hx_c, hx_v⟩
    have hx_Tc : x ∈ subtreeFinset hT r c :=
      mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx_c).1).1
    have hxv : x ≠ v := fun h ↦ notMem_subtreeFinset_child (mem_childrenOf.mp hc) (h ▸ hx_Tc)
    rw [childAnc_eq (mem_childrenOf.mp hc) hx_Tc]
    exact ⟨hx_v, hxv, hx_c⟩
  · rintro ⟨hx_v, hxv, hx_c⟩
    have hx_Tv : x ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (mem_window.mp hx_v).1
    obtain ⟨hc, _⟩ := childAnc_spec hx_Tv hxv
    exact ⟨childAnc hT r v x, mem_childrenOf.mpr hc, hx_c, hx_v⟩

omit [AddCommGroup R] in
theorem candMaxSet_sdiff_lostMaxSet [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R) :
    candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v =
      (winStar hT r w w₀ rk v).erase v := by
  classical
  ext x
  simp only [lostMaxSet, Finset.mem_sdiff, Finset.mem_erase, not_and, not_not]
  constructor
  · rintro ⟨hx_cand, h⟩
    have hx_v : x ∈ winStar hT r w w₀ rk v := h hx_cand
    have hxv : x ≠ v := (mem_candMaxSet_iff_childAnc.mp hx_cand).2.1
    exact ⟨hxv, hx_v⟩
  · rintro ⟨hxv, hx_v⟩
    have hx_Tv : x ∈ subtreeFinset hT r v :=
      mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx_v).1).1
    obtain ⟨hc, hx_Tc⟩ := childAnc_spec hx_Tv hxv
    have hx_c : x ∈ winStar hT r w w₀ rk (childAnc hT r v x) :=
      mem_winStar_child_of_mem_winStar hT hw0 w₀ rk hc (mem_subtreeFinset.mp hx_Tc) hx_v
    exact ⟨mem_candMaxSet_iff_childAnc.mpr ⟨(mem_winStar.mp hx_v).1, hxv, hx_c⟩, fun _ ↦ hx_v⟩

omit [AddCommGroup R] in
theorem card_lostMaxSet {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) :
    (lostMaxSet hT r w w₀ rk v).card =
      ∑ c ∈ childrenOf hT r v,
        ((winStar hT r w w₀ rk c ∩ window hT r w w₀ v) \ winStar hT r w w₀ rk v).card := by
  classical
  have heq : lostMaxSet hT r w w₀ rk v =
      (childrenOf hT r v).biUnion
        (fun c ↦ (winStar hT r w w₀ rk c ∩ window hT r w w₀ v) \ winStar hT r w w₀ rk v) := by
    ext x
    simp only [lostMaxSet, candMaxSet, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨⟨c, hc, hx1, hx2⟩, hx3⟩
      exact ⟨c, hc, ⟨hx1, hx2⟩, hx3⟩
    · rintro ⟨c, hc, ⟨hx1, hx2⟩, hx3⟩
      exact ⟨⟨c, hc, hx1, hx2⟩, hx3⟩
  rw [heq, Finset.card_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have h1 : x ∈ subtreeFinset hT r c₁ :=
    mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx₁).1).1).1).1
  have h2 : x ∈ subtreeFinset hT r c₂ :=
    mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx₂).1).1).1).1
  exact Finset.disjoint_left.mp
    (disjoint_subtreeFinset_of_isChild_ne (mem_childrenOf.mp hc₁) (mem_childrenOf.mp hc₂) hne) h1 h2

/-- Loop invariant for `updateMaximalFuel`, parameterized by the upward-closed processed subset
`P ⊆ lostMaxSet v` (with `Active = candMaxSet v \ P`). -/
structure UpdateMaximalInv {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    (v : Fin n) (P : Finset (Fin n))
    (st : AlgState n W C R) (sp : StateSpec n W C R) : Prop where
  /-- Concrete data structures match `sp`. -/
  matches_st : st.Matches sp
  /-- Every processed vertex belongs to `lostMaxSet v`. -/
  sub_lost : P ⊆ lostMaxSet hT r w w₀ rk v
  /-- `P` is upward-closed under `next_c` inside each child subtree `T_c`. -/
  upward_closed : ∀ x ∈ P, x ≠ childAnc hT r v x →
    nextRankMax hT r rk (childAnc hT r v x) x ∈ P
  /-- `S` invariant on `T_v`: each active vertex `u ∈ U₀ \ P` lies in `S_v` iff it is a child of
  `v` or its `next_c(u)` is already in `P`, and otherwise in `S_{next_c(u)}`. -/
  mS_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mS h u =
      @ite _ (u ∈ candMaxSet hT r w w₀ rk v \ P ∧
          ((h = v ∧ (u ∈ childrenOf hT r v ∨ nextRankMax hT r rk (childAnc hT r v u) u ∈ P)) ∨
           (h ∈ candMaxSet hT r w w₀ rk v \ P ∧ u ∉ childrenOf hT r v ∧
            nextRankMax hT r rk (childAnc hT r v u) u = h)))
        (Classical.propDecidable _)
        (some (rk u)) none
  /-- `H` invariant on `T_v`: `H_v` holds `v` plus all buckets whose child-owner is in `P` (with
  key `cost(v, u)`), and each active `h ∈ U₀ \ P` holds its bucket `InBucket c h u ∩ win_v` (with
  key `cost(h, u)`). -/
  mH_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mH h u =
      @ite _ (h = v ∧ (u = v ∨
          (u ∈ window hT r w w₀ v ∧ u ≠ v ∧
            bucketOwner hT r rk (childAnc hT r v u) u ∈ P)))
        (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk v u))
        (@ite _ (h ∈ candMaxSet hT r w w₀ rk v \ P ∧ u ∈ window hT r w w₀ v ∧ u ≠ v ∧
            bucketOwner hT r rk (childAnc hT r v u) u = h)
          (Classical.propDecidable _)
          (some (dpCost hT r w w₀ hw s rk h u)) none)
  /-- Each active `x ∈ U₀ \ P` has a bucket-minimizing representative `repBH x = some z`. -/
  repBH_active : ∀ x ∈ candMaxSet hT r w w₀ rk v \ P,
    ∃ z, st.repBH x = some z ∧ z ∈ window hT r w w₀ v ∧
      InBucket hT r w w₀ rk (childAnc hT r v x) x z ∧
      ∀ i ∈ window hT r w w₀ v, InBucket hT r w w₀ rk (childAnc hT r v x) x i →
        dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i
  /-- Vertices of `T_v` outside `U₀ \ P` have `repBH x = none`. -/
  repBH_inactive : ∀ x ∈ subtreeFinset hT r v, x ∉ candMaxSet hT r w w₀ rk v \ P →
    st.repBH x = none
  /-- `\overline{H}^{(v)}` holds `{repBH x | x ∈ U₀ \ P}` with shifted key
  `sum(v, u) + s (bucketOwner c u)`. -/
  mBH_eq : ∀ h u, (h ∈ subtreeFinset hT r v ∨ u ∈ subtreeFinset hT r v) →
    sp.mBH h u =
      @ite _ (h = v ∧ ∃ x ∈ candMaxSet hT r w w₀ rk v \ P, st.repBH x = some u)
        (Classical.propDecidable _)
        (some (chainsum hT r w w₀ hw s rk v u + s (bucketOwner hT r rk (childAnc hT r v u) u)))
        none
  /-- `v` is its own disjoint-set representative. -/
  ownerDS_v : sp.ownerDS v = v
  /-- Every `u ∈ T_v` has its representative inside `T_v`. -/
  ownerDS_mem : ∀ u ∈ subtreeFinset hT r v, sp.ownerDS u ∈ subtreeFinset hT r v
  /-- No vertex outside `T_v` has its representative inside `T_v`. -/
  ownerDS_outside : ∀ u ∉ subtreeFinset hT r v, sp.ownerDS u ∉ subtreeFinset hT r v
  /-- Every `u ∈ win_v \ {v}` has `ownerDS u = v` if its child-owner is in `P`, else its
  child-owner. -/
  ownerDS_win : ∀ u ∈ window hT r w w₀ v, u ≠ v →
    sp.ownerDS u =
      if bucketOwner hT r rk (childAnc hT r v u) u ∈ P then v
      else bucketOwner hT r rk (childAnc hT r v u) u

/-- Frame preserved across `updateMaximalFuel`: `W`, `dp`, and everything outside `T_v`. -/
structure UpdateMaximalFrame {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n)
    (st st' : AlgState n W C R) (sp sp' : StateSpec n W C R) : Prop where
  /-- `W` and `dp` are completely unchanged. -/
  w_dp_eq : sp'.mW = sp.mW ∧ st'.dp = st.dp
  /-- `S`, `H`, `\overline{H}` are unchanged when both indices lie outside `T_v`. -/
  heaps_outside : ∀ h u, h ∉ subtreeFinset hT r v → u ∉ subtreeFinset hT r v →
    sp'.mS h u = sp.mS h u ∧ sp'.mH h u = sp.mH h u ∧ sp'.mBH h u = sp.mBH h u
  /-- `ownerDS` and `repBH` are unchanged outside `T_v`. -/
  outside_eq : ∀ u ∉ subtreeFinset hT r v,
    sp'.ownerDS u = sp.ownerDS u ∧ st'.repBH u = st.repBH u

omit [AddCommGroup W] [LinearOrder W] [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R] in
private theorem updateMaximalFrame_refl {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r v : Fin n)
    (st : AlgState n W C R) (sp : StateSpec n W C R) :
    UpdateMaximalFrame hT r v st st sp sp :=
  ⟨⟨rfl, rfl⟩, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

omit [AddCommGroup W] [LinearOrder W] [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R] in
private theorem updateMaximalFrame_trans {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r v : Fin n}
    {st₀ st₁ st₂ : AlgState n W C R} {sp₀ sp₁ sp₂ : StateSpec n W C R}
    (h₁ : UpdateMaximalFrame hT r v st₀ st₁ sp₀ sp₁)
    (h₂ : UpdateMaximalFrame hT r v st₁ st₂ sp₁ sp₂) :
    UpdateMaximalFrame hT r v st₀ st₂ sp₀ sp₂ :=
  ⟨⟨h₂.w_dp_eq.1.trans h₁.w_dp_eq.1, h₂.w_dp_eq.2.trans h₁.w_dp_eq.2⟩,
   fun h u hh hu ↦
    ⟨(h₂.heaps_outside h u hh hu).1.trans (h₁.heaps_outside h u hh hu).1,
     (h₂.heaps_outside h u hh hu).2.1.trans (h₁.heaps_outside h u hh hu).2.1,
     (h₂.heaps_outside h u hh hu).2.2.trans (h₁.heaps_outside h u hh hu).2.2⟩,
   fun u hu ↦
    ⟨(h₂.outside_eq u hu).1.trans (h₁.outside_eq u hu).1,
     (h₂.outside_eq u hu).2.trans (h₁.outside_eq u hu).2⟩⟩

/-- Completeness helper for `updateMaximalFuel`: if every vertex in `S_v` has rank `> rk v` (or
`S_v` is empty), then `P = lostMaxSet v` (uses Lemma 6(i) and the Transitivity Remark). -/
private theorem eq_lostMaxSet_of_no_small_in_Sv [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {P : Finset (Fin n)} {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hinv : UpdateMaximalInv hT r w w₀ hw s rk v P st sp)
    (hno : ∀ x, sp.mS v x = some (rk x) → rk v < rk x) :
    P = lostMaxSet hT r w w₀ rk v := by
  classical
  refine Finset.Subset.antisymm hinv.sub_lost ?_
  have haux : ∀ k (x : Fin n), x ∈ lostMaxSet hT r w w₀ rk v →
      (chainVertices hT r (childAnc hT r v x) x).card ≤ k → x ∈ P := by
    intro k
    induction k with
    | zero =>
      intro x hx hlen
      obtain ⟨hx_cand, _⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hx_v, hxv, hx_c⟩ := mem_candMaxSet_iff_childAnc.mp hx_cand
      have hpos : 0 < (chainVertices hT r (childAnc hT r v x) x).card :=
        Finset.card_pos.mpr
          (chainVertices_nonempty (mem_window.mp (mem_winStar.mp hx_c).1).1)
      omega
    | succ k ih =>
      intro x hx hlen
      by_cases hxP : x ∈ P
      · exact hxP
      · exfalso
        obtain ⟨hx_cand, hx_not_v⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hx_v, hxv, hx_c⟩ := mem_candMaxSet_iff_childAnc.mp hx_cand
        have hx_Tv : x ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (mem_window.mp hx_v).1
        obtain ⟨hc, hx_Tc⟩ := childAnc_spec hx_Tv hxv
        set c := childAnc hT r v x
        have hle_vx : rk x ≤ rk v :=
          rk_le_of_mem_winStar_inter_window_sdiff hT w w₀ rk hc hx_c hx_v hx_not_v
        have hin_Sv : sp.mS v x = some (rk x) := by
          rw [hinv.mS_eq v x (Or.inl (mem_subtreeFinset.mpr (hT.isAncestor_refl r v)))]
          have hcond : x ∈ candMaxSet hT r w w₀ rk v \ P ∧
              (x ∈ childrenOf hT r v ∨ nextRankMax hT r rk c x ∈ P) := by
            refine ⟨Finset.mem_sdiff.mpr ⟨hx_cand, hxP⟩, ?_⟩
            by_cases hxc : x = c
            · exact Or.inl (hxc ▸ mem_childrenOf.mpr hc)
            · refine Or.inr ?_
              obtain ⟨hy_c, hy_v, hy_not_v⟩ :=
                nextRankMax_lost_maximal_of_lost_maximal hT hw0 w₀ rk hc hx_c hx_v hx_not_v hxc
              set y := nextRankMax hT r rk c x
              have hy_Tc : y ∈ subtreeFinset hT r c :=
                mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hy_c).1).1
              have hy_child : childAnc hT r v y = c := childAnc_eq hc hy_Tc
              have hy_lost : y ∈ lostMaxSet hT r w w₀ rk v :=
                Finset.mem_sdiff.mpr ⟨mem_candMaxSet.mpr ⟨c, mem_childrenOf.mpr hc, hy_c, hy_v⟩,
                  hy_not_v⟩
              have hprop := nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hx_Tc) hxc
              obtain ⟨hyx_ne, hcy, hyx⟩ := mem_properChainVertices.mp hprop
              have hssub : chainVertices hT r c y ⊂ chainVertices hT r c x := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
                · obtain ⟨hcq, hqy⟩ := mem_chainVertices.mp hq
                  exact mem_chainVertices.mpr ⟨hcq, hT.isAncestor_trans hqy hyx⟩
                · have hx_in_y : x ∈ chainVertices hT r c y :=
                    heq ▸ right_mem_chainVertices (mem_subtreeFinset.mp hx_Tc)
                  exact hyx_ne (hT.isAncestor_antisymm hyx (mem_chainVertices.mp hx_in_y).2)
              have hlt : (chainVertices hT r c y).card < (chainVertices hT r c x).card :=
                Finset.card_lt_card hssub
              exact ih y hy_lost (by rw [hy_child]; omega)
          split_ifs with h1
          · rfl
          · exact (h1 ⟨hcond.1, Or.inl ⟨rfl, hcond.2⟩⟩).elim
        exact not_lt_of_ge hle_vx (hno x hin_Sv)
  intro x hx
  exact haux (chainVertices hT r (childAnc hT r v x) x).card x hx (le_refl _)

private theorem updateMaximalFuel_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R) :
    ∀ (fuel : ℕ) (P : Finset (Fin n)) (st : AlgState n W C R) (sp : StateSpec n W C R),
      UpdateMaximalInv hT r w w₀ hw s rk v P st sp →
      (lostMaxSet hT r w w₀ rk v \ P).card ≤ fuel →
      let res := updateMaximalFuel s rk v fuel st
      ∃ sp' : StateSpec n W C R,
        UpdateMaximalInv hT r w w₀ hw s rk v (lostMaxSet hT r w w₀ rk v) res.ret.1 sp' ∧
        UpdateMaximalFrame hT r v st res.ret.1 sp sp' ∧
        res.ret.2.umHeap ≤
          56 * (lostMaxSet hT r w w₀ rk v \ P).card * (Nat.log 2 n + 1) + 4 * (Nat.log 2 n + 1) ∧
        res.ret.2.umDs ≤ 4 * (lostMaxSet hT r w w₀ rk v \ P).card * (Nat.log 2 n + 1) ∧
        res.ret.2.owHeap = 0 ∧ res.ret.2.owDs = 0 ∧ res.ret.2.main = 0 ∧
        res.ret.2.umDs + res.ret.1.ds.potential sp'.pDS ≤
          st.ds.potential sp.pDS +
            (lostMaxSet hT r w w₀ rk v \ P).card * (5 * Nat.inverseAckermann n + 3) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro P st sp hinv hcard
    have hempty : lostMaxSet hT r w w₀ rk v \ P = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hPeq : P = lostMaxSet hT r w w₀ rk v := by
      refine Finset.Subset.antisymm hinv.sub_lost fun u hu ↦ ?_
      by_contra hnot
      exact Finset.notMem_empty u (hempty ▸ Finset.mem_sdiff.mpr ⟨hu, hnot⟩)
    simp only [updateMaximalFuel, mkAlgRes_ret]
    refine ⟨sp, hPeq ▸ hinv, updateMaximalFrame_refl hT r v st sp, ?_, ?_, trivial, trivial,
      trivial, ?_⟩
    · omega
    · omega
    · omega
  | succ fuel ih =>
    intro P st sp hinv hcard
    have hv_Tv : v ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (hT.isAncestor_refl r v)
    obtain ⟨hmin_t, hmin_none, hmin_some⟩ := BinomialHeap.findMin_spec hinv.matches_st.validS v
    unfold updateMaximalFuel
    dsimp only
    cases hfm : (BinomialHeap.findMin st.heapS v).ret with
    | none =>
      have hPeq : P = lostMaxSet hT r w w₀ rk v :=
        eq_lostMaxSet_of_no_small_in_Sv hT hw0 w₀ hw s rk hinv fun x hx ↦ by
          rw [hmin_none.mp hfm x] at hx; cases hx
      simp only [mkAlgRes_ret]
      refine ⟨sp, hPeq ▸ hinv, updateMaximalFrame_refl hT r v st sp, ?_, ?_, trivial, trivial,
        trivial, ?_⟩
      · omega
      · omega
      · omega
    | some x =>
      obtain ⟨kx, hmx, hmin_le⟩ := hmin_some x hfm
      have hmx_eq := hinv.mS_eq v x (Or.inl hv_Tv)
      rw [hmx] at hmx_eq
      set Active := candMaxSet hT r w w₀ rk v \ P
      have hx_in_Sv : x ∈ Active ∧
          (x ∈ childrenOf hT r v ∨ nextRankMax hT r rk (childAnc hT r v x) x ∈ P) := by
        by_contra hnot
        have hv_not_act : v ∉ Active := fun hvA ↦
          (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hvA).1).2.1 rfl
        have hfalse : ¬(x ∈ Active ∧
            ((v = v ∧ (x ∈ childrenOf hT r v ∨ nextRankMax hT r rk (childAnc hT r v x) x ∈ P)) ∨
             (v ∈ Active ∧ x ∉ childrenOf hT r v ∧
              nextRankMax hT r rk (childAnc hT r v x) x = v))) := by
          rintro ⟨hxA, ⟨_, h2⟩ | ⟨hvA, _, _⟩⟩
          · exact hnot ⟨hxA, h2⟩
          · exact hv_not_act hvA
        split_ifs at hmx_eq
      have hkx_eq : kx = rk x := by
        split_ifs at hmx_eq with h1
        exact Option.some.inj hmx_eq
      subst hkx_eq
      obtain ⟨hkeyS_ret, hkeyS_t⟩ := BinomialHeap.keyValue_spec hinv.matches_st.validS hmx
      by_cases hle : (BinomialHeap.keyValue st.heapS x).ret ≤ rk v
      · simp only [hle, ↓reduceIte]
        rw [hkeyS_ret] at hle
        obtain ⟨hx_cand, hx_notP⟩ := Finset.mem_sdiff.mp hx_in_Sv.1
        obtain ⟨hx_v, hxv, hx_c⟩ := mem_candMaxSet_iff_childAnc.mp hx_cand
        have hx_Tv : x ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (mem_window.mp hx_v).1
        obtain ⟨hc, hx_Tc⟩ := childAnc_spec hx_Tv hxv
        set c := childAnc hT r v x
        have hx_not_star_v : x ∉ winStar hT r w w₀ rk v := by
          intro hst
          have hv_prop : v ∈ properChainVertices hT r v x :=
            mem_properChainVertices.mpr ⟨hxv.symm, hT.isAncestor_refl r v, (mem_window.mp hx_v).1⟩
          exact not_lt_of_ge hle ((mem_winStar.mp hst).2.lt_of_mem_properChain hv_prop)
        have hx_lost : x ∈ lostMaxSet hT r w w₀ rk v :=
          Finset.mem_sdiff.mpr ⟨hx_cand, hx_not_star_v⟩
        obtain ⟨z, hz_rep, hz_v, hz_B, hz_min⟩ := hinv.repBH_active x hx_in_Sv.1
        rw [hz_rep]
        dsimp only
        have hz_Tc : z ∈ subtreeFinset hT r c :=
          mem_subtreeFinset.mpr
            (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1
        have hz_child : childAnc hT r v z = c := childAnc_eq hc hz_Tc
        have hz_bo : bucketOwner hT r rk c z = x :=
          ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.2
        have hzv : z ≠ v := fun h ↦ notMem_subtreeFinset_child hc (h ▸ hz_Tc)
        have hmBH_z : sp.mBH v z = some (chainsum hT r w w₀ hw s rk v z + s x) := by
          rw [hinv.mBH_eq v z (Or.inl hv_Tv)]
          split_ifs with h1
          · rw [hz_child, hz_bo]
          · exact (h1 ⟨rfl, x, hx_in_Sv.1, hz_rep⟩).elim
        have hmH_z : sp.mH x z = some (dpCost hT r w w₀ hw s rk x z) := by
          rw [hinv.mH_eq x z (Or.inl hx_Tv)]
          split_ifs with h1 h2
          · exact (hxv h1.1).elim
          · rfl
          · exact (h2 ⟨hx_in_Sv.1, hz_v, hzv, hz_child ▸ hz_bo⟩).elim
        obtain ⟨hKc_ret, hKc_t⟩ := BinomialHeap.keyValue_spec hinv.matches_st.validBH hmBH_z
        obtain ⟨hKh_ret, hKh_t⟩ := BinomialHeap.keyValue_spec hinv.matches_st.validH hmH_z
        set g := (BinomialHeap.keyValue st.heapBH z).ret -
          (BinomialHeap.keyValue st.heapH z).ret + s v - s x
        have hg_eq : g = (dpCost hT r w w₀ hw s rk c z +
            (chainsum hT r w w₀ hw s rk v v - dpVal hT r w w₀ hw s rk c)) -
            dpCost hT r w w₀ hw s rk x z + s v - s x := by
          dsimp only [g]
          rw [hKc_ret, hKh_ret]
          have hcz_cost : dpCost hT r w w₀ hw s rk c z = chainsum hT r w w₀ hw s rk c z + s x := by
            rcases (inBucket_iff.mp hz_B).2 with rfl | ⟨hz_m, hnext_z⟩
            · exact dpCost_of_mem_winStar hw s rk hx_c
            · rw [dpCost_of_mem_winMinus hw s rk hz_m, hnext_z]
          have hshift := chainsum_child_shift hT w w₀ hw s rk hc (mem_subtreeFinset.mp hz_Tc)
          rw [hcz_cost, hshift]
          abel
        obtain ⟨haddH_val, haddH_t⟩ := BinomialHeap.addAll_spec hinv.matches_st.validH x g
        obtain ⟨hmeldH_val, hmeldH_t⟩ := BinomialHeap.meld_spec haddH_val hxv.symm
        obtain ⟨hdelBH_val, hdelBH_t⟩ :=
          BinomialHeap.deleteVertex_spec hinv.matches_st.validBH hmBH_z
        obtain ⟨hmeldS_val, hmeldS_t⟩ := BinomialHeap.meld_spec hinv.matches_st.validS hxv.symm
        have hmS_x_after : (fun h' u' ↦ if h' = v then (sp.mS v u').or (sp.mS x u')
            else if h' = x then none else sp.mS h' u') v x = some (rk x) := by
          simp [hmx]
        obtain ⟨hdelS_val, hdelS_t⟩ := BinomialHeap.deleteVertex_spec hmeldS_val hmS_x_after
        obtain ⟨hunion_val, hunion_wc, hunion_tar⟩ :=
          st.ds.unionInto_spec hinv.matches_st.validDS x v v
        have hown_x : sp.ownerDS x = x := by
          rw [hinv.ownerDS_win x hx_v hxv, bucketOwner_eq_self (mem_winStar.mp hx_c).2]
          simp [hx_notP]
        have hfaith' := ownerFaithful_merge (x := x) hinv.matches_st.faithful hinv.ownerDS_v
        set P' := insert x P
        set st' : AlgState n W C R :=
          { st with
            heapH := (BinomialHeap.meld (BinomialHeap.addAll st.heapH x g).ret v x).ret
            heapBH := (BinomialHeap.deleteVertex st.heapBH v z).ret
            heapS := (BinomialHeap.deleteVertex (BinomialHeap.meld st.heapS v x).ret v x).ret
            ds := (st.ds.unionInto x v v).ret
            repBH := fun u ↦ if u = x then none else st.repBH u }
        set sp' : StateSpec n W C R :=
          { mW := sp.mW
            mS := fun h' u' ↦ if h' = v ∧ u' = x then none
              else if h' = v then (sp.mS v u').or (sp.mS x u')
              else if h' = x then none else sp.mS h' u'
            mH := fun h' u' ↦ if h' = v then (sp.mH v u').or ((sp.mH x u').map (· + g))
              else if h' = x then none else sp.mH h' u'
            mBH := fun h' u' ↦ if h' = v ∧ u' = z then none else sp.mBH h' u'
            pDS := sp.pDS.merge x v
            ownerDS := fun u ↦
              if sp.pDS.rel u x = true ∨ sp.pDS.rel u v = true then v else sp.ownerDS u }
        have hrep_inj : ∀ x₁ ∈ Active, ∀ x₂ ∈ Active, ∀ u,
            st.repBH x₁ = some u → st.repBH x₂ = some u → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ u hr₁ hr₂
          obtain ⟨z₁, hz₁, _, hz₁_B, _⟩ := hinv.repBH_active x₁ hx₁
          obtain ⟨z₂, hz₂, _, hz₂_B, _⟩ := hinv.repBH_active x₂ hx₂
          have h1 : z₁ = u := Option.some.inj (hz₁.symm.trans hr₁)
          have h2 : z₂ = u := Option.some.inj (hz₂.symm.trans hr₂)
          rw [h1] at hz₁_B
          rw [h2] at hz₂_B
          have hu_Tc1 : u ∈ subtreeFinset hT r (childAnc hT r v x₁) :=
            mem_subtreeFinset.mpr
              (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₁_B).2.1).1
          have hu_Tc2 : u ∈ subtreeFinset hT r (childAnc hT r v x₂) :=
            mem_subtreeFinset.mpr
              (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₂_B).2.1).1
          have hc1 := (childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp
            (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hx₁).1).1).1)
            (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hx₁).1).2.1).1
          have hc2 := (childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp
            (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hx₂).1).1).1)
            (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hx₂).1).2.1).1
          have hceq : childAnc hT r v x₁ = childAnc hT r v x₂ :=
            isChild_unique_of_mem_subtree hc1 hc2 hu_Tc1 hu_Tc2
          rw [hceq] at hz₁_B
          exact ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₁_B).2.2.symm.trans
            ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₂_B).2.2
        have hmeldH_val' : IsValidForest st'.heapH sp'.mH := by
          have hfun : (fun h' u' ↦
              if h' = v then
                (if v = x then (sp.mH x u').map (· + g) else sp.mH v u').or
                  (if x = x then (sp.mH x u').map (· + g) else sp.mH x u')
              else if h' = x then none
              else if h' = x then (sp.mH x u').map (· + g) else sp.mH h' u') = sp'.mH := by
            funext h' u'
            dsimp only [sp']
            by_cases h1 : h' = v
            · simp [h1, hxv.symm]
            · by_cases h2 : h' = x <;> simp [h1, h2, hxv]
          rw [← hfun]
          exact hmeldH_val
        have hinv' : UpdateMaximalInv hT r w w₀ hw s rk v P' st' sp' := by
          refine ⟨⟨hinv.matches_st.validW, hdelS_val, hmeldH_val', hdelBH_val,
              hunion_val, hfaith'⟩,
            Finset.insert_subset hx_lost hinv.sub_lost,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro y hy hync
            rcases Finset.mem_insert.mp hy with rfl | hyP
            · rcases hx_in_Sv.2 with hxc | hnextP
              · exfalso
                have hc_eq : childAnc hT r v y = y :=
                  childAnc_eq (mem_childrenOf.mp hxc)
                    (mem_subtreeFinset.mpr (hT.isAncestor_refl r y))
                exact hync hc_eq.symm
              · exact Finset.mem_insert_of_mem hnextP
            · exact Finset.mem_insert_of_mem (hinv.upward_closed y hyP hync)
          · -- mS_eq
            intro h' u' hmem
            have hAct' : ∀ y, y ∈ candMaxSet hT r w w₀ rk v \ P' ↔ y ∈ Active ∧ y ≠ x := by
              intro y; simp [P', Active, Finset.mem_sdiff, Finset.mem_insert]; tauto
            have hS_v := hinv.mS_eq v u' (Or.inl hv_Tv)
            have hS_x := hinv.mS_eq x u' (Or.inl hx_Tv)
            have hS_h := hinv.mS_eq h' u' hmem
            dsimp only [sp']
            by_cases hh'v : h' = v
            · subst h'
              by_cases hu'x : u' = x
              · subst u'
                simp [hAct']
              · simp only [hu'x, and_false, ↓reduceIte, hS_v, hS_x]
                have hv_notA : v ∉ Active := fun hvA ↦
                  (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hvA).1).2.1 rfl
                have hv_notA' : v ∉ candMaxSet hT r w w₀ rk v \ P' := fun h ↦
                  hv_notA ((hAct' v).mp h).1
                refine option_or_ite_eq (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_
                constructor
                · rintro (⟨hu'A, ⟨_, hc' | hp'⟩ | ⟨hvA, _, _⟩⟩ | ⟨hu'A, ⟨hxv', _⟩ | ⟨_, _, hnx⟩⟩)
                  · exact ⟨(hAct' u').mpr ⟨hu'A, hu'x⟩, Or.inl ⟨trivial, Or.inl hc'⟩⟩
                  · exact ⟨(hAct' u').mpr ⟨hu'A, hu'x⟩,
                      Or.inl ⟨trivial, Or.inr (Finset.mem_insert_of_mem hp')⟩⟩
                  · exact (hv_notA hvA).elim
                  · exact (hxv hxv').elim
                  · exact ⟨(hAct' u').mpr ⟨hu'A, hu'x⟩,
                      Or.inl ⟨trivial, Or.inr (hnx ▸ Finset.mem_insert_self x P)⟩⟩
                · rintro ⟨hu'A', ⟨_, hc' | hp'⟩ | ⟨hvA', _, _⟩⟩
                  · exact Or.inl ⟨((hAct' u').mp hu'A').1, Or.inl ⟨trivial, Or.inl hc'⟩⟩
                  · rcases Finset.mem_insert.mp hp' with hnx | hp
                    · by_cases huc : u' ∈ childrenOf hT r v
                      · exact Or.inl ⟨((hAct' u').mp hu'A').1, Or.inl ⟨trivial, Or.inl huc⟩⟩
                      · exact Or.inr ⟨((hAct' u').mp hu'A').1, Or.inr ⟨hx_in_Sv.1, huc, hnx⟩⟩
                    · exact Or.inl ⟨((hAct' u').mp hu'A').1, Or.inl ⟨trivial, Or.inr hp⟩⟩
                  · exact (hv_notA' hvA').elim
            · simp only [hh'v, false_and, ↓reduceIte]
              by_cases hh'x : h' = x
              · subst h'
                simp only [↓reduceIte]
                refine (ite_eq_right_iff.mpr fun h ↦ ?_).symm
                rcases h with ⟨_, h2 | ⟨h2, _, _⟩⟩
                · exact False.elim h2
                · exact (((hAct' x).mp h2).2 rfl).elim
              · simp only [hh'x, ↓reduceIte, hS_h]
                refine ite_congr_iff ?_
                simp only [hh'v, false_and, false_or, hAct']
                constructor
                · rintro ⟨hu'A, hh'A, hnc, hnext⟩
                  refine ⟨⟨hu'A, fun hux ↦ ?_⟩, ⟨hh'A, hh'x⟩, hnc, hnext⟩
                  subst hux
                  rcases hx_in_Sv.2 with hxc | hnextP
                  · exact hnc hxc
                  · rw [hnext] at hnextP
                    exact (Finset.mem_sdiff.mp hh'A).2 hnextP
                · rintro ⟨⟨hu'A, _⟩, ⟨hh'A, _⟩, hnc, hnext⟩
                  exact ⟨hu'A, hh'A, hnc, hnext⟩
          · -- mH_eq
            intro h' u' hmem
            have hAct' : ∀ y, y ∈ candMaxSet hT r w w₀ rk v \ P' ↔ y ∈ Active ∧ y ≠ x := by
              intro y; simp [P', Active, Finset.mem_sdiff, Finset.mem_insert]; tauto
            have hH_v := hinv.mH_eq v u' (Or.inl hv_Tv)
            have hH_x := hinv.mH_eq x u' (Or.inl hx_Tv)
            have hH_h := hinv.mH_eq h' u' hmem
            dsimp only [sp']
            by_cases hh'v : h' = v
            · subst h'
              have hv_notA : v ∉ Active := fun hvA ↦
                (mem_candMaxSet_iff_childAnc.mp (Finset.mem_sdiff.mp hvA).1).2.1 rfl
              have hv_notA' : v ∉ candMaxSet hT r w w₀ rk v \ P' := fun h ↦
                hv_notA ((hAct' v).mp h).1
              have hH_v_s : sp.mH v u' =
                  @ite _ (u' = v ∨ (u' ∈ window hT r w w₀ v ∧ u' ≠ v ∧
                    bucketOwner hT r rk (childAnc hT r v u') u' ∈ P))
                    (Classical.propDecidable _)
                    (some (dpCost hT r w w₀ hw s rk v u')) none := by
                rw [hH_v]
                exact ite_ite_of_not_snd (fun h ↦ hv_notA h.1) ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
              have hH_x_s : (sp.mH x u').map (· + g) =
                  @ite _ (u' ∈ window hT r w w₀ v ∧ u' ≠ v ∧
                    bucketOwner hT r rk (childAnc hT r v u') u' = x)
                    (Classical.propDecidable _)
                    (some (dpCost hT r w w₀ hw s rk x u' + g)) none := by
                rw [hH_x, ite_ite_of_not_fst (dr := Classical.propDecidable _) (fun h ↦ hxv h.1)
                  ⟨fun h ↦ h.2, fun h ↦ ⟨hx_in_Sv.1, h⟩⟩]
                by_cases h : u' ∈ window hT r w w₀ v ∧ u' ≠ v ∧
                    bucketOwner hT r rk (childAnc hT r v u') u' = x <;> simp [h]
              simp only [↓reduceIte]
              rw [hH_v_s, hH_x_s,
                ite_ite_of_not_snd (dr := Classical.propDecidable _)
                  (fun h ↦ hv_notA' h.1) ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩]
              refine option_or_ite_eq (fun _ ↦ rfl) (fun _ h2 ↦ ?_) ?_
              · have hu'_Tc : u' ∈ subtreeFinset hT r c := by
                  obtain ⟨hc', hu'_Tc'⟩ := childAnc_spec
                    (mem_subtreeFinset.mpr (mem_window.mp h2.1).1) h2.2.1
                  have hx_Tc' : x ∈ subtreeFinset hT r (childAnc hT r v u') := by
                    rw [← h2.2.2]
                    exact mem_subtreeFinset.mpr
                      (bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hu'_Tc')).1
                  have heqc : childAnc hT r v u' = c :=
                    isChild_unique_of_mem_subtree hc' hc hx_Tc' hx_Tc
                  rwa [heqc] at hu'_Tc'
                have hu'_child : childAnc hT r v u' = c := childAnc_eq hc hu'_Tc
                have hu'_win_c : u' ∈ window hT r w w₀ c :=
                  mem_window_of_mem_window_ancestor hT hw0 w₀ hc.isAncestor
                    (mem_subtreeFinset.mp hu'_Tc) h2.1
                have hu'_B : InBucket hT r w w₀ rk c x u' :=
                  (inBucket_iff_bucketOwner hT w w₀ rk).mpr
                    ⟨hx_c, hu'_win_c, hu'_child ▸ h2.2.2⟩
                rw [hg_eq]
                exact dpCost_updateMaximal_shift hT hw0 w₀ hw s rk hc hx_c hx_v hx_not_star_v
                  hz_B hz_v hu'_B h2.1
              · constructor
                · rintro ((rfl | ⟨hw', hne', hP⟩) | ⟨hw', hne', hbx⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hw', hne', Finset.mem_insert_of_mem hP⟩
                  · exact Or.inr ⟨hw', hne', hbx ▸ Finset.mem_insert_self x P⟩
                · rintro (rfl | ⟨hw', hne', hP'⟩)
                  · exact Or.inl (Or.inl rfl)
                  · rcases Finset.mem_insert.mp hP' with hbx | hP
                    · exact Or.inr ⟨hw', hne', hbx⟩
                    · exact Or.inl (Or.inr ⟨hw', hne', hP⟩)
            · simp only [hh'v, false_and, ↓reduceIte]
              by_cases hh'x : h' = x
              · subst h'
                simp only [↓reduceIte]
                have hx_notA' : x ∉ candMaxSet hT r w w₀ rk v \ P' := fun h ↦
                  ((hAct' x).mp h).2 rfl
                simp [hx_notA']
              · simp only [hh'x, ↓reduceIte, hH_h]
                refine (ite_ite_of_not_fst (dr := Classical.propDecidable _)
                  (fun h ↦ hh'v h.1) Iff.rfl).trans ?_
                refine ite_congr_iff ?_
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hAct' h').mpr ⟨h1, hh'x⟩, h2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨((hAct' h').mp h1).1, h2⟩⟩
          · -- repBH_active
            intro y hy
            have hy_old : y ∈ Active := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hy).1,
                fun hP ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hP)⟩
            have hyx : y ≠ x := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ Finset.mem_insert_self x P)
            obtain ⟨z', hz'_r, hz'_v, hz'_B, hz'_m⟩ := hinv.repBH_active y hy_old
            exact ⟨z', by dsimp only [st']; simp [hyx, hz'_r], hz'_v, hz'_B, hz'_m⟩
          · -- repBH_inactive
            intro y hy hy_notA'
            dsimp only [st']
            by_cases hyx : y = x
            · simp [hyx]
            · simp only [hyx, ↓reduceIte]
              refine hinv.repBH_inactive y hy fun hyA ↦ hy_notA' ?_
              obtain ⟨hyc, hyP⟩ := Finset.mem_sdiff.mp hyA
              exact Finset.mem_sdiff.mpr ⟨hyc, fun hP' ↦
                (Finset.mem_insert.mp hP').elim hyx hyP⟩
          · -- mBH_eq
            intro h' u' hmem
            dsimp only [sp', st']
            by_cases hcond : h' = v ∧ u' = z
            · rcases hcond with ⟨hh'v, hu'z⟩
              subst h'; subst u'
              simp only [and_self, ↓reduceIte]
              split_ifs with h1
              · exfalso
                obtain ⟨_, y, hy, hry⟩ := h1
                have hyx : y ≠ x := fun h ↦
                  (Finset.mem_sdiff.mp hy).2 (h ▸ Finset.mem_insert_self x P)
                have hyA : y ∈ Active := Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_sdiff.mp hy).1,
                    fun hP ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hP)⟩
                simp only [hyx, ↓reduceIte] at hry
                exact hyx (hrep_inj y hyA x hx_in_Sv.1 z hry hz_rep)
              · rfl
            · simp only [hcond, ↓reduceIte]
              rw [hinv.mBH_eq h' u' hmem]
              refine ite_congr_iff ?_
              constructor
              · rintro ⟨hh'v, y, hy, hry⟩
                have hyx : y ≠ x := by
                  rintro rfl
                  exact hcond ⟨hh'v, (Option.some.inj (hz_rep.symm.trans hry)).symm⟩
                have hy' : y ∈ candMaxSet hT r w w₀ rk v \ P' := Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_sdiff.mp hy).1,
                    fun hP' ↦ (Finset.mem_insert.mp hP').elim hyx (Finset.mem_sdiff.mp hy).2⟩
                exact ⟨hh'v, y, hy', by simp [hyx, hry]⟩
              · rintro ⟨hh'v, y, hy, hry⟩
                have hyx : y ≠ x := fun h ↦
                  (Finset.mem_sdiff.mp hy).2 (h ▸ Finset.mem_insert_self x P)
                have hyA : y ∈ Active := Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_sdiff.mp hy).1,
                    fun hP ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hP)⟩
                simp only [hyx, ↓reduceIte] at hry
                exact ⟨hh'v, y, hyA, hry⟩
          · -- ownerDS_v
            dsimp only [sp']
            simp
          · -- ownerDS_mem
            intro u hu
            dsimp only [sp']
            split_ifs
            · exact hv_Tv
            · exact hinv.ownerDS_mem u hu
          · -- ownerDS_outside
            intro u hu
            dsimp only [sp']
            have hnot_x : sp.pDS.rel u x ≠ true := fun hrel ↦
              hinv.ownerDS_outside u hu
                ((((hinv.matches_st.faithful.rel_iff u x).mp hrel).trans hown_x) ▸ hx_Tv)
            have hnot_v : sp.pDS.rel u v ≠ true := fun hrel ↦
              hinv.ownerDS_outside u hu
                ((((hinv.matches_st.faithful.rel_iff u v).mp hrel).trans hinv.ownerDS_v) ▸ hv_Tv)
            simp only [hnot_x, hnot_v, or_self]
            exact hinv.ownerDS_outside u hu
          · -- ownerDS_win
            intro u hu huv
            dsimp only [sp']
            have hrel_x : sp.pDS.rel u x = true ↔ sp.ownerDS u = x := by
              rw [hinv.matches_st.faithful.rel_iff, hown_x]
            have hrel_v : sp.pDS.rel u v = true ↔ sp.ownerDS u = v := by
              rw [hinv.matches_st.faithful.rel_iff, hinv.ownerDS_v]
            set bo := bucketOwner hT r rk (childAnc hT r v u) u
            have hown_u : sp.ownerDS u = if bo ∈ P then v else bo := hinv.ownerDS_win u hu huv
            by_cases hboP : bo ∈ P
            · have hboP' : bo ∈ P' := Finset.mem_insert_of_mem hboP
              have hv_eq : sp.pDS.rel u v = true := hrel_v.mpr (by simp [hown_u, hboP])
              simp [hv_eq, hboP']
            · by_cases hbox : bo = x
              · have hboP' : bo ∈ P' := hbox ▸ Finset.mem_insert_self x P
                have hx_eq : sp.pDS.rel u x = true := by
                  rw [hrel_x, hown_u]
                  simp only [hboP, ↓reduceIte]
                  exact hbox
                simp [hx_eq, hboP']
              · have hboP' : bo ∉ P' := fun h ↦ (Finset.mem_insert.mp h).elim hbox hboP
                have hbov : bo ≠ v := by
                  obtain ⟨hc', hu'⟩ := childAnc_spec
                    (mem_subtreeFinset.mpr (mem_window.mp hu).1) huv
                  have hbo_Tc : bo ∈ subtreeFinset hT r (childAnc hT r v u) :=
                    mem_subtreeFinset.mpr
                      (bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hu')).1
                  exact fun h ↦ notMem_subtreeFinset_child hc' (h ▸ hbo_Tc)
                have hnx : sp.pDS.rel u x ≠ true := fun h ↦
                  hbox (by simpa [hown_u, hboP] using hrel_x.mp h)
                have hnv : sp.pDS.rel u v ≠ true := fun h ↦
                  hbov (by simpa [hown_u, hboP] using hrel_v.mp h)
                simp [hnx, hnv, hown_u, hboP, hboP']
        have hfr_step : UpdateMaximalFrame hT r v st st' sp sp' := by
          refine ⟨⟨rfl, rfl⟩, fun h' u' hh' hu' ↦ ⟨?_, ?_, ?_⟩, fun u' hu' ↦ ⟨?_, ?_⟩⟩
          · have hhv : h' ≠ v := fun h ↦ hh' (h ▸ hv_Tv)
            have hhx : h' ≠ x := fun h ↦ hh' (h ▸ hx_Tv)
            dsimp only [sp']; simp [hhv, hhx]
          · have hhv : h' ≠ v := fun h ↦ hh' (h ▸ hv_Tv)
            have hhx : h' ≠ x := fun h ↦ hh' (h ▸ hx_Tv)
            dsimp only [sp']; simp [hhv, hhx]
          · have hhv : h' ≠ v := fun h ↦ hh' (h ▸ hv_Tv)
            dsimp only [sp']; simp [hhv]
          · dsimp only [sp']
            have hnot_x : sp.pDS.rel u' x ≠ true := fun hrel ↦
              hinv.ownerDS_outside u' hu'
                ((((hinv.matches_st.faithful.rel_iff u' x).mp hrel).trans hown_x) ▸ hx_Tv)
            have hnot_v : sp.pDS.rel u' v ≠ true := fun hrel ↦
              hinv.ownerDS_outside u' hu'
                ((((hinv.matches_st.faithful.rel_iff u' v).mp hrel).trans hinv.ownerDS_v) ▸ hv_Tv)
            simp [hnot_x, hnot_v]
          · have hux : u' ≠ x := fun h ↦ hu' (h ▸ hx_Tv)
            simp [st', hux]
        have hsdiff_eq : lostMaxSet hT r w w₀ rk v \ P' =
            (lostMaxSet hT r w w₀ rk v \ P).erase x := by
          ext u; simp only [P', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        have hx_sdiff : x ∈ lostMaxSet hT r w w₀ rk v \ P :=
          Finset.mem_sdiff.mpr ⟨hx_lost, hx_notP⟩
        have hcard_step : (lostMaxSet hT r w w₀ rk v \ P').card + 1 =
            (lostMaxSet hT r w w₀ rk v \ P).card := by
          rw [hsdiff_eq, Finset.card_erase_add_one hx_sdiff]
        have hcard' : (lostMaxSet hT r w w₀ rk v \ P').card ≤ fuel := by omega
        obtain ⟨sp'', hinv'', hfr'', humH', humD', howH', howD', hmain', htar'⟩ :=
          ih P' st' sp' hinv' hcard'
        simp only [mkAlgRes_ret]
        refine ⟨sp'', hinv'', updateMaximalFrame_trans hfr_step hfr'',
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [TimeBreakdown.umHeap_add]
          set L := Nat.log 2 n + 1
          have hL : 1 ≤ L := by omega
          have hstep_h : (BinomialHeap.findMin st.heapS v).time +
              (BinomialHeap.keyValue st.heapS x).time +
              (BinomialHeap.keyValue st.heapBH z).time +
              (BinomialHeap.keyValue st.heapH z).time +
              (BinomialHeap.addAll st.heapH x g).time +
              (BinomialHeap.meld (BinomialHeap.addAll st.heapH x g).ret v x).time +
              (BinomialHeap.deleteVertex st.heapBH v z).time +
              (BinomialHeap.meld st.heapS v x).time +
              (BinomialHeap.deleteVertex (BinomialHeap.meld st.heapS v x).ret v x).time + 1 ≤
              56 * L := by
            have : (BinomialHeap.keyValue st.heapS x).time ≤ L + 1 := by omega
            have : (BinomialHeap.keyValue st.heapBH z).time ≤ L + 1 := by omega
            have : (BinomialHeap.keyValue st.heapH z).time ≤ L + 1 := by omega
            have : (BinomialHeap.addAll st.heapH x g).time ≤ L + 1 := by omega
            omega
          have hmul : 56 * (lostMaxSet hT r w w₀ rk v \ P').card * L + 56 * L =
              56 * (lostMaxSet hT r w w₀ rk v \ P).card * L := by
            rw [← hcard_step]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
        · simp only [TimeBreakdown.umDs_add]
          set L := Nat.log 2 n + 1
          have hL : 1 ≤ L := by omega
          have hstep_d : (st.ds.unionInto x v v).time ≤ 4 * L := by omega
          have hmul : 4 * (lostMaxSet hT r w w₀ rk v \ P').card * L + 4 * L =
              4 * (lostMaxSet hT r w w₀ rk v \ P).card * L := by
            rw [← hcard_step]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
        · simp [howH']
        · simp [howD']
        · simp [hmain']
        · simp only [TimeBreakdown.umDs_add]
          have hp'_eq : sp'.pDS = sp.pDS.merge x v := rfl
          have hds'_eq : st'.ds = (st.ds.unionInto x v v).ret := rfl
          rw [hp'_eq, hds'_eq] at htar'
          have hmul : (lostMaxSet hT r w w₀ rk v \ P').card * (5 * Nat.inverseAckermann n + 3) +
              (5 * Nat.inverseAckermann n + 3) =
              (lostMaxSet hT r w w₀ rk v \ P).card * (5 * Nat.inverseAckermann n + 3) := by
            rw [← hcard_step, Nat.add_mul, Nat.one_mul]
          omega
      · simp only [hle, ↓reduceIte, mkAlgRes_ret]
        rw [hkeyS_ret] at hle
        have hPeq : P = lostMaxSet hT r w w₀ rk v :=
          eq_lostMaxSet_of_no_small_in_Sv hT hw0 w₀ hw s rk hinv fun y hy ↦
            lt_of_lt_of_le (lt_of_not_ge hle) (hmin_le y _ hy)
        refine ⟨sp, hPeq ▸ hinv, updateMaximalFrame_refl hT r v st sp, ?_, ?_, trivial, trivial,
          trivial, ?_⟩
        · omega
        · omega
        · omega

/-- **Specification of Algorithm 3 (`Update-s-maximal(v)`)** (`main.tex:767-822`, `908-923`). -/
theorem updateMaximal_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hinv : UpdateMaximalInv hT r w w₀ hw s rk v ∅ st sp) :
    let res := updateMaximal s rk v st
    ∃ sp' : StateSpec n W C R,
      UpdateMaximalInv hT r w w₀ hw s rk v (lostMaxSet hT r w w₀ rk v) res.ret.1 sp' ∧
      UpdateMaximalFrame hT r v st res.ret.1 sp sp' ∧
      res.ret.2.umHeap ≤
        56 * (lostMaxSet hT r w w₀ rk v).card * (Nat.log 2 n + 1) + 4 * (Nat.log 2 n + 1) ∧
      res.ret.2.umDs ≤ 4 * (lostMaxSet hT r w w₀ rk v).card * (Nat.log 2 n + 1) ∧
      res.ret.2.owHeap = 0 ∧ res.ret.2.owDs = 0 ∧ res.ret.2.main = 0 ∧
      res.ret.2.umDs + res.ret.1.ds.potential sp'.pDS ≤
        st.ds.potential sp.pDS +
          (lostMaxSet hT r w w₀ rk v).card * (5 * Nat.inverseAckermann n + 3) := by
  unfold updateMaximal
  simpa using updateMaximalFuel_spec hT hw0 w₀ hw s rk n ∅ st sp hinv
    (by simpa using Finset.card_le_univ (lostMaxSet hT r w w₀ rk v))

end Algorithm3

end Papers.arxiv_2503_11526
