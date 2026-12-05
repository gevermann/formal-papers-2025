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
# Sum-of-Max Chain Partition: `Over-weight` (Algorithm 2)

This module defines and verifies **Algorithm 2 (`Over-weight(c)`)** of Ruixi Luo, Taikun Zhu, and
Kai Jin, *Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`, Appendix B.1 & Appendix D):

* `overWeightFuel`, `overWeight` (**Algorithm 2**, `main.tex:889-906`): deletes all vertices
  `x ∈ win_c \ win_v` from `S`, `H`, `\overline{H}^{(c)}` (replacing deleted bucket representatives
  via Lemma 1), and `W^{(c)}`.

## Main definitions

* `overWeightFuel`, `overWeight`: Algorithm 2 (`Over-weight(c)`).
* `OverWeightInv`: loop invariant for `overWeightFuel`.

## Main results

* `overWeight_spec`: exact heap/representative preservation, frame preservation, `O(log n)`
  per-exit heap bound, and `O(α(n))` Tarjan amortized disjoint-set bound for `overWeight`.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

section Algorithm2

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R]

/-- Fuel-bounded execution of **Algorithm 2 (`Over-weight(c)`)** (`main.tex:889-906`). -/
def overWeightFuel (w₀ : W) (repr : RootedTreeRepr n) (c : Fin n) :
    ℕ → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)
  | 0, st => mkAlgRes st { owHeap := 1 }
  | fuel + 1, st =>
      let rMax := st.heapW.findMax c
      match rMax.ret with
      | none => mkAlgRes st { owHeap := rMax.time }
      | some x =>
          let rKeyW := st.heapW.keyValue x
          if w₀ < rKeyW.ret then
            let sStep : AlgState n W C R × ℕ × ℕ :=
              if st.heapS.mem x then
                let rPx := st.ds.findRep (repr.parent x)
                let rDelS := BinomialHeap.deleteVertex st.heapS rPx.ret.1 x
                ({ st with heapS := rDelS.ret, ds := rPx.ret.2 }, rDelS.time + 1, rPx.time)
              else (st, 1, 0)
            let st₁ := sStep.1
            let tS_heap := sStep.2.1
            let tS_ds := sStep.2.2
            let rHx := st₁.ds.findRep x
            let hx := rHx.ret.1
            let st₂ : AlgState n W C R := { st₁ with ds := rHx.ret.2 }
            let hbhStep : AlgState n W C R × ℕ :=
              if st₂.repBH hx = some x then
                let rKc := BinomialHeap.keyValue st₂.heapBH x
                let rKh := BinomialHeap.keyValue st₂.heapH x
                let g := rKc.ret - rKh.ret
                let rDelH := BinomialHeap.deleteVertex st₂.heapH hx x
                let rDelBH := BinomialHeap.deleteVertex st₂.heapBH c x
                let rMinH := BinomialHeap.findMin rDelH.ret hx
                match rMinH.ret with
                | none =>
                    ({ st₂ with
                        heapH := rDelH.ret, heapBH := rDelBH.ret,
                        repBH := fun u ↦ if u = hx then none else st₂.repBH u },
                      rKc.time + rKh.time + rDelH.time + rDelBH.time + rMinH.time + 1)
                | some k =>
                    let rKk := BinomialHeap.keyValue rDelH.ret k
                    let rInsBH := BinomialHeap.insert rDelBH.ret c k (rKk.ret + g)
                    ({ st₂ with
                        heapH := rDelH.ret, heapBH := rInsBH.ret,
                        repBH := fun u ↦ if u = hx then some k else st₂.repBH u },
                      rKc.time + rKh.time + rDelH.time + rDelBH.time + rMinH.time +
                        rKk.time + rInsBH.time + 1)
              else
                let rDelH := BinomialHeap.deleteVertex st₂.heapH hx x
                ({ st₂ with heapH := rDelH.ret }, rDelH.time + 1)
            let st₃ := hbhStep.1
            let tHBH := hbhStep.2
            let rDelW := st₃.heapW.deleteVertex c x
            let st₄ := { st₃ with heapW := rDelW.ret }
            let stepBd : TimeBreakdown :=
              { owHeap := rMax.time + rKeyW.time + tS_heap + tHBH + rDelW.time + 1
                owDs := tS_ds + rHx.time }
            let recRes := overWeightFuel w₀ repr c fuel st₄
            mkAlgRes recRes.ret.1 (stepBd + recRes.ret.2)
          else
            mkAlgRes st { owHeap := rMax.time + rKeyW.time + 1 }

/-- **Algorithm 2 (`Over-weight(c)`)** (`main.tex:889-906`), invoked with fuel `n`. -/
def overWeight (w₀ : W) (repr : RootedTreeRepr n) (c : Fin n) (st : AlgState n W C R) :
    TimeM ℕ (AlgState n W C R × TimeBreakdown) :=
  overWeightFuel w₀ repr c n st

/-- Loop invariant for `overWeightFuel`, parameterized by the remaining active subset
`R_c ⊆ win_c` containing `win_c ∩ win_v`. -/
structure OverWeightInv {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    (v c : Fin n) (R_c : Finset (Fin n))
    (st : AlgState n W C R) (sp : StateSpec n W C R) : Prop where
  /-- Concrete data structures match `sp`. -/
  matches_st : st.Matches sp
  /-- `R_c` lies between `win_c ∩ win_v` and `win_c`. -/
  sub_win_c : R_c ⊆ window hT r w w₀ c
  /-- Every surviving vertex of `win_c ∩ win_v` remains in `R_c`. -/
  inter_sub : window hT r w w₀ c ∩ window hT r w w₀ v ⊆ R_c
  /-- `W^{(c)}` stores `R_c` with shifted weights `chainWeight v u`. -/
  mW_eq : ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    sp.mW h u =
      @ite _ (h = c ∧ u ∈ R_c) (Classical.propDecidable _)
        (some (chainWeight hT r w v u)) none
  /-- For `u ∈ T_c`, `u` is in `S_{v}` (if `u = c`) or `S_{next_c(u)}` iff `u ∈ R_c ∩ win*_c`. -/
  mS_in : ∀ h u, u ∈ subtreeFinset hT r c →
    sp.mS h u =
      @ite _ (u ∈ R_c ∧ u ∈ winStar hT r w w₀ rk c ∧
          h = if u = c then v else nextRankMax hT r rk c u) (Classical.propDecidable _)
        (some (rk u)) none
  /-- No `S_h` with `h ∈ T_c` contains a vertex outside `T_c`. -/
  mS_cross : ∀ h u, h ∈ subtreeFinset hT r c → u ∉ subtreeFinset hT r c → sp.mS h u = none
  /-- `H_h` on `T_c` stores `u ∈ R_c` with `InBucket c h u` and key `cost(h, u)`. -/
  mH_eq : ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    sp.mH h u =
      @ite _ (u ∈ R_c ∧ InBucket hT r w w₀ rk c h u) (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk h u)) none
  /-- Non-empty buckets in `R_c` have a minimizing representative `repBH x = some z`. -/
  repBH_some : ∀ x ∈ winStar hT r w w₀ rk c,
    (∃ u ∈ R_c, InBucket hT r w w₀ rk c x u) →
      ∃ z, st.repBH x = some z ∧ z ∈ R_c ∧ InBucket hT r w w₀ rk c x z ∧
        ∀ i ∈ R_c, InBucket hT r w w₀ rk c x i →
          dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i
  /-- Empty buckets in `R_c` have `repBH x = none`. -/
  repBH_none_empty : ∀ x ∈ winStar hT r w w₀ rk c,
    (∀ u ∈ R_c, ¬InBucket hT r w w₀ rk c x u) → st.repBH x = none
  /-- Non-maximal vertices of `T_c` have `repBH x = none`. -/
  repBH_none_nonmax : ∀ x ∈ subtreeFinset hT r c, x ∉ winStar hT r w w₀ rk c →
    st.repBH x = none
  /-- `\overline{H}^{(c)}` stores `{repBH x | x ∈ win*_c}` with key `cost(c, u)`. -/
  mBH_eq : ∀ h u, (h ∈ subtreeFinset hT r c ∨ u ∈ subtreeFinset hT r c) →
    sp.mBH h u =
      @ite _ (h = c ∧ ∃ x ∈ winStar hT r w w₀ rk c, st.repBH x = some u) (Classical.propDecidable _)
        (some (dpCost hT r w w₀ hw s rk c u)) none
  /-- `v` is currently its own disjoint-set representative. -/
  ownerDS_v : sp.ownerDS v = v
  /-- Every `u ∈ win_c` has `ownerDS u = bucketOwner c u`. -/
  ownerDS_win : ∀ u ∈ window hT r w w₀ c, sp.ownerDS u = bucketOwner hT r rk c u
  /-- Every `u ∈ T_c` has its representative inside `T_c`. -/
  ownerDS_mem : ∀ u ∈ subtreeFinset hT r c, sp.ownerDS u ∈ subtreeFinset hT r c

/-- Frame preserved across `overWeightFuel`: all entries outside `T_c` (except `S_v`'s entry for
`c ∈ T_c`), `pDS`, `ownerDS`, `dp`, and `repBH` outside `T_c` remain unchanged. -/
structure OverWeightFrame {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r c : Fin n)
    (st st' : AlgState n W C R) (sp sp' : StateSpec n W C R) : Prop where
  /-- `W`, `H`, and `\overline{H}` are unchanged when both indices lie outside `T_c`. -/
  heaps_eq : ∀ h u, h ∉ subtreeFinset hT r c → u ∉ subtreeFinset hT r c →
    sp'.mW h u = sp.mW h u ∧ sp'.mH h u = sp.mH h u ∧ sp'.mBH h u = sp.mBH h u
  /-- `S` is unchanged for every vertex `u ∉ T_c`. -/
  mS_outside : ∀ h u, u ∉ subtreeFinset hT r c → sp'.mS h u = sp.mS h u
  /-- `pDS`, `ownerDS`, and `dp` are completely unchanged. -/
  ds_dp_eq : sp'.pDS = sp.pDS ∧ sp'.ownerDS = sp.ownerDS ∧ st'.dp = st.dp
  /-- `repBH` is unchanged outside `T_c`. -/
  repBH_outside : ∀ u ∉ subtreeFinset hT r c, st'.repBH u = st.repBH u

omit [AddCommGroup W] [LinearOrder W] [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R] in
private theorem overWeightFrame_refl {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r c : Fin n)
    (st : AlgState n W C R) (sp : StateSpec n W C R) :
    OverWeightFrame hT r c st st sp sp :=
  ⟨fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ rfl, ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl⟩

omit [AddCommGroup W] [LinearOrder W] [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R] in
private theorem overWeightFrame_trans {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r c : Fin n}
    {st₀ st₁ st₂ : AlgState n W C R} {sp₀ sp₁ sp₂ : StateSpec n W C R}
    (h₁ : OverWeightFrame hT r c st₀ st₁ sp₀ sp₁)
    (h₂ : OverWeightFrame hT r c st₁ st₂ sp₁ sp₂) :
    OverWeightFrame hT r c st₀ st₂ sp₀ sp₂ :=
  ⟨fun h u hh hu ↦
    ⟨(h₂.heaps_eq h u hh hu).1.trans (h₁.heaps_eq h u hh hu).1,
     (h₂.heaps_eq h u hh hu).2.1.trans (h₁.heaps_eq h u hh hu).2.1,
     (h₂.heaps_eq h u hh hu).2.2.trans (h₁.heaps_eq h u hh hu).2.2⟩,
   fun h u hu ↦ (h₂.mS_outside h u hu).trans (h₁.mS_outside h u hu),
   ⟨h₂.ds_dp_eq.1.trans h₁.ds_dp_eq.1,
    h₂.ds_dp_eq.2.1.trans h₁.ds_dp_eq.2.1,
    h₂.ds_dp_eq.2.2.trans h₁.ds_dp_eq.2.2⟩,
   fun u hu ↦ (h₂.repBH_outside u hu).trans (h₁.repBH_outside u hu)⟩

private theorem overWeightFuel_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v c : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (hc : hT.IsChild r v c) :
    ∀ (fuel : ℕ) (R_c : Finset (Fin n)) (st : AlgState n W C R) (sp : StateSpec n W C R),
      OverWeightInv hT r w w₀ hw s rk v c R_c st sp →
      (R_c \ window hT r w w₀ v).card ≤ fuel →
      let res := overWeightFuel w₀ repr c fuel st
      ∃ sp' : StateSpec n W C R,
        OverWeightInv hT r w w₀ hw s rk v c (window hT r w w₀ c ∩ window hT r w w₀ v)
          res.ret.1 sp' ∧
        OverWeightFrame hT r c st res.ret.1 sp sp' ∧
        res.ret.2.owHeap ≤
          80 * (R_c \ window hT r w w₀ v).card * (Nat.log 2 n + 1) + 4 * (Nat.log 2 n + 1) ∧
        res.ret.2.owDs ≤ 8 * (R_c \ window hT r w w₀ v).card * (Nat.log 2 n + 1) ∧
        res.ret.2.umHeap = 0 ∧ res.ret.2.umDs = 0 ∧ res.ret.2.main = 0 ∧
        res.ret.2.owDs + res.ret.1.ds.potential sp'.pDS ≤
          st.ds.potential sp.pDS +
            (R_c \ window hT r w w₀ v).card * (10 * Nat.inverseAckermann n + 6) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro R_c st sp hinv hcard
    have hempty : R_c \ window hT r w w₀ v = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hReq : R_c = window hT r w w₀ c ∩ window hT r w w₀ v := by
      refine Finset.Subset.antisymm (fun u hu ↦ Finset.mem_inter.mpr ⟨hinv.sub_win_c hu, ?_⟩)
        hinv.inter_sub
      by_contra hnot
      exact Finset.notMem_empty u (hempty ▸ Finset.mem_sdiff.mpr ⟨hu, hnot⟩)
    simp only [overWeightFuel, mkAlgRes_ret]
    refine ⟨sp, hReq ▸ hinv, overWeightFrame_refl hT r c st sp, ?_, ?_, trivial, trivial,
      trivial, ?_⟩
    · omega
    · omega
    · omega
  | succ fuel ih =>
    intro R_c st sp hinv hcard
    have hcmem : c ∈ subtreeFinset hT r c := mem_subtreeFinset.mpr (hT.isAncestor_refl r c)
    obtain ⟨hmax_t, hmax_none, hmax_some⟩ := st.heapW.findMax_spec hinv.matches_st.validW c
    unfold overWeightFuel
    dsimp only
    cases hfm : (st.heapW.findMax c).ret with
    | none =>
      have hall_none := hmax_none.mp hfm
      have hR_empty : R_c = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        have := hall_none u
        rw [hinv.mW_eq c u (Or.inl hcmem)] at this
        simp [hu] at this
      have hReq : R_c = window hT r w w₀ c ∩ window hT r w w₀ v :=
        Finset.Subset.antisymm (hR_empty ▸ Finset.empty_subset _) hinv.inter_sub
      simp only [mkAlgRes_ret]
      refine ⟨sp, hReq ▸ hinv, overWeightFrame_refl hT r c st sp, ?_, ?_, trivial, trivial,
        trivial, ?_⟩
      · omega
      · omega
      · omega
    | some x =>
      obtain ⟨kx, hmx, hmax_ge⟩ := hmax_some x hfm
      have hmx_eq := hinv.mW_eq c x (Or.inl hcmem)
      rw [hmx] at hmx_eq
      have hx_R : x ∈ R_c := by
        by_contra hnot
        simp [hnot] at hmx_eq
      have hkx_eq : kx = chainWeight hT r w v x := by
        simpa [hx_R] using hmx_eq
      subst hkx_eq
      have hx_winc : x ∈ window hT r w w₀ c := hinv.sub_win_c hx_R
      have hx_Tc : x ∈ subtreeFinset hT r c := mem_subtreeFinset.mpr (mem_window.mp hx_winc).1
      have hvx : hT.IsAncestor r v x := hT.isAncestor_trans hc.isAncestor (mem_window.mp hx_winc).1
      obtain ⟨hkey_ret, hkey_t⟩ := st.heapW.keyValue_spec hinv.matches_st.validW hmx
      by_cases hgt : w₀ < (st.heapW.keyValue x).ret
      · simp only [hgt, ↓reduceIte]
        rw [hkey_ret] at hgt
        have hx_not_winv : x ∉ window hT r w w₀ v := fun h ↦
          not_lt_of_ge (mem_window.mp h).2 hgt
        have hx_sdiff : x ∈ R_c \ window hT r w w₀ v := Finset.mem_sdiff.mpr ⟨hx_R, hx_not_winv⟩
        -- Step (i-a): Optional S deletion
        have hmemS_iff : st.heapS.mem x = true ↔ x ∈ winStar hT r w w₀ rk c := by
          rw [isValidForest_mem_iff hinv.matches_st.validS x]
          constructor
          · rintro ⟨h', k', hk'⟩
            rw [hinv.mS_in h' x hx_Tc] at hk'
            by_contra hnot
            simp [hnot] at hk'
          · intro hx_st
            refine ⟨if x = c then v else nextRankMax hT r rk c x, rk x, ?_⟩
            rw [hinv.mS_in _ x hx_Tc]
            simp [hx_R, hx_st]
        set p_S : Fin n := if x = c then v else nextRankMax hT r rk c x
        set sStep :=
          if st.heapS.mem x then
            let rPx := st.ds.findRep (repr.parent x)
            let rDelS := BinomialHeap.deleteVertex st.heapS rPx.ret.1 x
            ({ st with heapS := rDelS.ret, ds := rPx.ret.2 }, rDelS.time + 1, rPx.time)
          else (st, 1, 0)
        set mS₁ : Fin n → Fin n → Option R :=
          fun h' u' ↦ if h' = p_S ∧ u' = x then none else sp.mS h' u'
        have hsStep_spec :
            IsValidForest sStep.1.heapS mS₁ ∧
            sStep.1.ds.Valid sp.pDS sp.ownerDS ∧
            sStep.1.heapW = st.heapW ∧ sStep.1.heapH = st.heapH ∧
            sStep.1.heapBH = st.heapBH ∧ sStep.1.dp = st.dp ∧ sStep.1.repBH = st.repBH ∧
            sStep.2.1 ≤ 8 * (Nat.log 2 n + 1) + 8 ∧
            sStep.2.2 ≤ 2 * Nat.log 2 n + 4 ∧
            sStep.2.2 + sStep.1.ds.potential sp.pDS ≤
              st.ds.potential sp.pDS + (5 * Nat.inverseAckermann n + 3) := by
          by_cases hsm : st.heapS.mem x = true
          · have hx_st : x ∈ winStar hT r w w₀ rk c := hmemS_iff.mp hsm
            have hxr : x ≠ r := by
              rintro rfl
              have hvx_eq : x = v := hT.isAncestor_antisymm (hT.isAncestor_root x v) hvx
              have hcx_eq : x = c :=
                hT.isAncestor_antisymm (hT.isAncestor_root x c) (mem_window.mp hx_winc).1
              exact hc.ne (hvx_eq.symm.trans hcx_eq)
            have hpar_eq : repr.parent x = hT.treeParent r x := hrepr.parent_eq x hxr
            have hown_par : sp.ownerDS (repr.parent x) = p_S := by
              rw [hpar_eq]
              dsimp only [p_S]
              by_cases hxc : x = c
              · subst hxc
                simp only [↓reduceIte, hT.isAncestor_treeParent_of_isChild hc]
                exact hinv.ownerDS_v
              · simp only [hxc, ↓reduceIte]
                have hcx : hT.IsAncestor r c x := (mem_window.mp hx_winc).1
                have hcp : hT.IsAncestor r c (hT.treeParent r x) :=
                  ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hcx).resolve_left
                    (Ne.symm hxc)
                have hpar_win : hT.treeParent r x ∈ window hT r w w₀ c :=
                  mem_window_of_isAncestor_mem_window hT hw0 w₀ hcp (hT.treeParent_isAncestor hxr)
                    hx_winc
                rw [hinv.ownerDS_win _ hpar_win]
                exact bucketOwner_treeParent_eq_nextRankMax hT rk hcx hxc
            obtain ⟨hpx_ret, hpx_val, hpx_wc, hpx_tar⟩ :=
              st.ds.findRep_spec hinv.matches_st.validDS (repr.parent x)
            have hpx_eq : (st.ds.findRep (repr.parent x)).ret.1 = p_S := hpx_ret.trans hown_par
            have hmS_x : sp.mS p_S x = some (rk x) := by
              rw [hinv.mS_in p_S x hx_Tc]; simp [hx_R, hx_st, p_S]
            obtain ⟨hdelS_val, hdelS_t⟩ :=
              BinomialHeap.deleteVertex_spec hinv.matches_st.validS (hpx_eq.symm ▸ hmS_x)
            have hmS₁_eq : (fun h' u' ↦ if h' = (st.ds.findRep (repr.parent x)).ret.1 ∧ u' = x
                then none else sp.mS h' u') = mS₁ := by
              funext h' u'; simp [mS₁, hpx_eq]
            rw [hmS₁_eq] at hdelS_val
            dsimp only [sStep]
            simp only [hsm, ↓reduceIte, true_and]
            exact ⟨hdelS_val, hpx_val, by omega, hpx_wc, hpx_tar⟩
          · have hsm_f : st.heapS.mem x = false := Bool.eq_false_iff.mpr hsm
            have hx_nst : x ∉ winStar hT r w w₀ rk c := fun h ↦ hsm (hmemS_iff.mpr h)
            have hmS₁_eq : mS₁ = sp.mS := by
              funext h' u'
              dsimp only [mS₁]
              split_ifs with hcond
              · obtain ⟨rfl, rfl⟩ := hcond
                rw [hinv.mS_in _ _ hx_Tc]
                simp [hx_nst]
              · rfl
            dsimp only [sStep]
            simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, true_and]
            rw [hmS₁_eq]
            exact ⟨hinv.matches_st.validS, hinv.matches_st.validDS, by omega, by omega, by omega⟩
        obtain ⟨hS₁_val, hDS₁_val, hW₁_eq, hH₁_eq, hBH₁_eq, hdp₁_eq, hrep₁_eq,
          htS_h, htS_d, htarS⟩ := hsStep_spec
        -- Step (i-b): Locate hx = findRep x = bucketOwner c x
        obtain ⟨hhx_ret, hDS₂_val, hhx_wc, hhx_tar⟩ := sStep.1.ds.findRep_spec hDS₁_val x
        set hx := (sStep.1.ds.findRep x).ret.1
        have hhx_eq : hx = bucketOwner hT r rk c x := hhx_ret.trans (hinv.ownerDS_win x hx_winc)
        have hhx_st : hx ∈ winStar hT r w w₀ rk c :=
          hhx_eq ▸ bucketOwner_mem_winStar hT hw0 w₀ rk hx_winc
        have hhx_Tc : hx ∈ subtreeFinset hT r c :=
          mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hhx_st).1).1
        have hx_inB : InBucket hT r w w₀ rk c hx x :=
          (inBucket_iff_bucketOwner hT w w₀ rk).mpr ⟨hhx_st, hx_winc, hhx_eq.symm⟩
        have hmH_x : sp.mH hx x = some (dpCost hT r w w₀ hw s rk hx x) := by
          rw [hinv.mH_eq hx x (Or.inr hx_Tc)]; simp [hx_R, hx_inB]
        -- Step (ii): Delete x from H_{hx} and optionally replace x in bH^{(c)}
        set st₂ : AlgState n W C R := { sStep.1 with ds := (sStep.1.ds.findRep x).ret.2 }
        have hst₂_H : st₂.heapH = st.heapH := hH₁_eq
        have hst₂_BH : st₂.heapBH = st.heapBH := hBH₁_eq
        have hst₂_W : st₂.heapW = st.heapW := hW₁_eq
        have hst₂_rep : st₂.repBH = st.repBH := hrep₁_eq
        have hst₂_dp : st₂.dp = st.dp := hdp₁_eq
        have hst₂_S : st₂.heapS = sStep.1.heapS := rfl
        set hbhStep :=
          if st₂.repBH hx = some x then
            let rKc := BinomialHeap.keyValue st₂.heapBH x
            let rKh := BinomialHeap.keyValue st₂.heapH x
            let g := rKc.ret - rKh.ret
            let rDelH := BinomialHeap.deleteVertex st₂.heapH hx x
            let rDelBH := BinomialHeap.deleteVertex st₂.heapBH c x
            let rMinH := BinomialHeap.findMin rDelH.ret hx
            match rMinH.ret with
            | none =>
                ({ st₂ with
                    heapH := rDelH.ret, heapBH := rDelBH.ret,
                    repBH := fun u ↦ if u = hx then none else st₂.repBH u },
                  rKc.time + rKh.time + rDelH.time + rDelBH.time + rMinH.time + 1)
            | some k =>
                let rKk := BinomialHeap.keyValue rDelH.ret k
                let rInsBH := BinomialHeap.insert rDelBH.ret c k (rKk.ret + g)
                ({ st₂ with
                    heapH := rDelH.ret, heapBH := rInsBH.ret,
                    repBH := fun u ↦ if u = hx then some k else st₂.repBH u },
                  rKc.time + rKh.time + rDelH.time + rDelBH.time + rMinH.time +
                    rKk.time + rInsBH.time + 1)
          else
            let rDelH := BinomialHeap.deleteVertex st₂.heapH hx x
            ({ st₂ with heapH := rDelH.ret }, rDelH.time + 1)
        set R_c' := R_c.erase x
        set mH' : Fin n → Fin n → Option C :=
          fun h' u' ↦ if h' = hx ∧ u' = x then none else sp.mH h' u'
        -- Helper: buckets of distinct x₁, x₂ ∈ win*_c are disjoint
        have hrep_inj : ∀ x₁ ∈ winStar hT r w w₀ rk c, ∀ x₂ ∈ winStar hT r w w₀ rk c,
            ∀ u, st.repBH x₁ = some u → st.repBH x₂ = some u → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ u hr₁ hr₂
          have hne₁ : ∃ u' ∈ R_c, InBucket hT r w w₀ rk c x₁ u' := by
            by_contra hall
            push Not at hall
            rw [hinv.repBH_none_empty x₁ hx₁ hall] at hr₁
            cases hr₁
          have hne₂ : ∃ u' ∈ R_c, InBucket hT r w w₀ rk c x₂ u' := by
            by_contra hall
            push Not at hall
            rw [hinv.repBH_none_empty x₂ hx₂ hall] at hr₂
            cases hr₂
          obtain ⟨z₁, hz₁, _, hz₁_b, _⟩ := hinv.repBH_some x₁ hx₁ hne₁
          obtain ⟨z₂, hz₂, _, hz₂_b, _⟩ := hinv.repBH_some x₂ hx₂ hne₂
          have heq₁ : z₁ = u := Option.some.inj (hz₁.symm.trans hr₁)
          have heq₂ : z₂ = u := Option.some.inj (hz₂.symm.trans hr₂)
          subst heq₁
          rw [heq₂] at hz₂_b
          have hbo₁ := ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₁_b).2.2
          have hbo₂ := ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₂_b).2.2
          exact hbo₁.symm.trans hbo₂
        have hbhStep_spec :
            ∃ mBH' : Fin n → Fin n → Option C,
              IsValidForest hbhStep.1.heapH mH' ∧
              IsValidForest hbhStep.1.heapBH mBH' ∧
              hbhStep.1.heapW = st.heapW ∧ hbhStep.1.heapS = sStep.1.heapS ∧
              hbhStep.1.ds = st₂.ds ∧ hbhStep.1.dp = st.dp ∧
              (∀ h' u', h' ∉ subtreeFinset hT r c → u' ∉ subtreeFinset hT r c →
                mBH' h' u' = sp.mBH h' u') ∧
              (∀ u' ∉ subtreeFinset hT r c, hbhStep.1.repBH u' = st.repBH u') ∧
              (∀ y ∈ winStar hT r w w₀ rk c,
                (∃ u ∈ R_c', InBucket hT r w w₀ rk c y u) →
                  ∃ z, hbhStep.1.repBH y = some z ∧ z ∈ R_c' ∧ InBucket hT r w w₀ rk c y z ∧
                    ∀ i ∈ R_c', InBucket hT r w w₀ rk c y i →
                      dpCost hT r w w₀ hw s rk y z ≤ dpCost hT r w w₀ hw s rk y i) ∧
              (∀ y ∈ winStar hT r w w₀ rk c,
                (∀ u ∈ R_c', ¬InBucket hT r w w₀ rk c y u) → hbhStep.1.repBH y = none) ∧
              (∀ y ∈ subtreeFinset hT r c, y ∉ winStar hT r w w₀ rk c →
                hbhStep.1.repBH y = none) ∧
              (∀ h' u', (h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c) →
                mBH' h' u' =
                  @ite _ (h' = c ∧ ∃ y ∈ winStar hT r w w₀ rk c, hbhStep.1.repBH y = some u')
                    (Classical.propDecidable _)
                    (some (dpCost hT r w w₀ hw s rk c u')) none) ∧
              hbhStep.2 ≤ 22 * (Nat.log 2 n + 1) + 22 := by
          have hmH_del_eq : ∀ h' u', (h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c) →
              mH' h' u' =
                @ite _ (u' ∈ R_c' ∧ InBucket hT r w w₀ rk c h' u') (Classical.propDecidable _)
                  (some (dpCost hT r w w₀ hw s rk h' u')) none := by
            intro h' u' hmem
            dsimp only [mH', R_c']
            by_cases hu'x : u' = x
            · subst hu'x
              by_cases hh'x : h' = hx
              · subst hh'x; simp
              · simp only [hh'x, false_and, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false]
                rw [hinv.mH_eq h' u' hmem]
                have hnotB : ¬InBucket hT r w w₀ rk c h' u' := fun hB ↦
                  hh'x (((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.2.symm.trans hhx_eq.symm)
                simp [hnotB]
            · simp only [hu'x, and_false, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true,
                true_and]
              convert hinv.mH_eq h' u' hmem
          by_cases hrepx : st₂.repBH hx = some x
          · have hrepx₀ : st.repBH hx = some x := hst₂_rep ▸ hrepx
            have hmBH_x : sp.mBH c x = some (dpCost hT r w w₀ hw s rk c x) := by
              rw [hinv.mBH_eq c x (Or.inl hcmem)]
              split_ifs with h1
              · rfl
              · exact (h1 ⟨rfl, hx, hhx_st, hrepx₀⟩).elim
            obtain ⟨hKc_ret, hKc_t⟩ :=
              BinomialHeap.keyValue_spec (hst₂_BH ▸ hinv.matches_st.validBH) hmBH_x
            obtain ⟨hKh_ret, hKh_t⟩ :=
              BinomialHeap.keyValue_spec (hst₂_H ▸ hinv.matches_st.validH) hmH_x
            obtain ⟨hdelH_val, hdelH_t⟩ :=
              BinomialHeap.deleteVertex_spec (hst₂_H ▸ hinv.matches_st.validH) hmH_x
            obtain ⟨hdelBH_val, hdelBH_t⟩ :=
              BinomialHeap.deleteVertex_spec (hst₂_BH ▸ hinv.matches_st.validBH) hmBH_x
            set rDelH := BinomialHeap.deleteVertex st₂.heapH hx x
            set rDelBH := BinomialHeap.deleteVertex st₂.heapBH c x
            obtain ⟨hmin_t, hmin_none, hmin_some⟩ := BinomialHeap.findMin_spec hdelH_val hx
            dsimp only [hbhStep]
            simp only [hrepx, ↓reduceIte]
            cases hfmH : (BinomialHeap.findMin rDelH.ret hx).ret with
            | none =>
              have hall_hx : ∀ u ∈ R_c', ¬InBucket hT r w w₀ rk c hx u := by
                intro u hu hB
                have hnone : mH' hx u = none := hmin_none.mp hfmH u
                rw [hmH_del_eq hx u (Or.inl hhx_Tc)] at hnone
                simp [hu, hB] at hnone
              refine ⟨fun h' u' ↦ if h' = c ∧ u' = x then none else sp.mBH h' u',
                hdelH_val, hdelBH_val, hst₂_W, hst₂_S, rfl, hst₂_dp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro h' u' hh' hu'
                have hne : h' ≠ c := fun h ↦ hh' (h ▸ hcmem)
                simp [hne]
              · intro u' hu'
                have hne : u' ≠ hx := fun h ↦ hu' (h ▸ hhx_Tc)
                simp [hne, hst₂_rep]
              · intro y hy ⟨u, hu, huB⟩
                have hyx : y ≠ hx := fun h ↦ hall_hx u hu (h ▸ huB)
                have hy_ne_old : ∃ u' ∈ R_c, InBucket hT r w w₀ rk c y u' :=
                  ⟨u, Finset.mem_of_mem_erase hu, huB⟩
                obtain ⟨z, hz_rep, hz_R, hz_B, hz_min⟩ := hinv.repBH_some y hy hy_ne_old
                have hzx : z ≠ x := by
                  rintro rfl
                  exact hyx (hrep_inj y hy hx hhx_st z hz_rep hrepx₀)
                refine ⟨z, by simp [hyx, hst₂_rep, hz_rep], Finset.mem_erase.mpr ⟨hzx, hz_R⟩,
                  hz_B, fun i hi hiB ↦ hz_min i (Finset.mem_of_mem_erase hi) hiB⟩
              · intro y hy hall_y
                by_cases hyx : y = hx
                · subst hyx; simp
                · simp only [hyx, ↓reduceIte, hst₂_rep]
                  refine hinv.repBH_none_empty y hy fun u hu huB ↦ ?_
                  by_cases hux : u = x
                  · subst hux
                    have := ((inBucket_iff_bucketOwner hT w w₀ rk).mp huB).2.2
                    exact hyx (this.symm.trans hhx_eq.symm)
                  · exact hall_y u (Finset.mem_erase.mpr ⟨hux, hu⟩) huB
              · intro y hy hy_nst
                have hyx : y ≠ hx := fun h ↦ hy_nst (h ▸ hhx_st)
                simp [hyx, hst₂_rep, hinv.repBH_none_nonmax y hy hy_nst]
              · intro h' u' hmem
                by_cases hcond : h' = c ∧ u' = x
                · rcases hcond with ⟨hh'c, hu'x⟩
                  subst hh'c; subst hu'x
                  simp only [and_self, ↓reduceIte]
                  split_ifs with h1
                  · exfalso
                    obtain ⟨_, y, hy, hry⟩ := h1
                    by_cases hyx : y = hx
                    · simp [hyx] at hry
                    · simp only [hyx, ↓reduceIte, hst₂_rep] at hry
                      exact hyx (hrep_inj y hy hx hhx_st u' hry hrepx₀)
                  · rfl
                · simp only [hcond, ↓reduceIte]
                  rw [hinv.mBH_eq h' u' hmem]
                  have hiff : (h' = c ∧ ∃ y ∈ winStar hT r w w₀ rk c, st.repBH y = some u') ↔
                      (h' = c ∧ ∃ y ∈ winStar hT r w w₀ rk c,
                        (if y = hx then none else st₂.repBH y) = some u') := by
                    constructor
                    · rintro ⟨rfl, y, hy, hry⟩
                      have hyx : y ≠ hx := by
                        rintro rfl
                        have heq : x = u' := Option.some.inj (hrepx₀.symm.trans hry)
                        exact hcond ⟨rfl, heq.symm⟩
                      exact ⟨rfl, y, hy, by simp [hyx, hst₂_rep, hry]⟩
                    · rintro ⟨rfl, y, hy, hry⟩
                      by_cases hyx : y = hx
                      · simp [hyx] at hry
                      · simp only [hyx, ↓reduceIte, hst₂_rep] at hry
                        exact ⟨rfl, y, hy, hry⟩
                  simp only [hiff]
              · dsimp only [rDelH, rDelBH] at hmin_t hdelH_t hdelBH_t ⊢
                omega
            | some k =>
              obtain ⟨kk, hmk, hk_min⟩ := hmin_some k hfmH
              have hmk' : mH' hx k = some kk := hmk
              have hmk_eq := hmH_del_eq hx k (Or.inl hhx_Tc)
              rw [hmk'] at hmk_eq
              have hk_cond : k ∈ R_c' ∧ InBucket hT r w w₀ rk c hx k := by
                by_contra hnot
                simp [hnot] at hmk_eq
              have hkk_eq : kk = dpCost hT r w w₀ hw s rk hx k := by
                simpa [hk_cond] using hmk_eq
              subst hkk_eq
              obtain ⟨hKk_ret, hKk_t⟩ := BinomialHeap.keyValue_spec hdelH_val hmk
              have hk_fresh : ∀ h', (if h' = c ∧ k = x then none else sp.mBH h' k) = none := by
                intro h'
                have hkx_ne : k ≠ x := (Finset.mem_erase.mp hk_cond.1).1
                simp only [hkx_ne, and_false, ↓reduceIte]
                have hk_Tc : k ∈ subtreeFinset hT r c :=
                  mem_subtreeFinset.mpr
                    (mem_window.mp (hinv.sub_win_c (Finset.mem_of_mem_erase hk_cond.1))).1
                rw [hinv.mBH_eq h' k (Or.inr hk_Tc)]
                split_ifs with h1
                · exfalso
                  obtain ⟨_, y, hy, hry⟩ := h1
                  have hne_y : ∃ u ∈ R_c, InBucket hT r w w₀ rk c y u := by
                    by_contra hall
                    push Not at hall
                    rw [hinv.repBH_none_empty y hy hall] at hry
                    cases hry
                  obtain ⟨z, hz_r, _, hz_B, _⟩ := hinv.repBH_some y hy hne_y
                  have hzk : z = k := Option.some.inj (hz_r.symm.trans hry)
                  subst hzk
                  have hy_eq : y = hx :=
                    ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.2.symm.trans
                      ((inBucket_iff_bucketOwner hT w w₀ rk).mp hk_cond.2).2.2
                  subst hy_eq
                  exact hkx_ne (Option.some.inj (hry.symm.trans hrepx₀))
                · rfl
              set g := (BinomialHeap.keyValue st₂.heapBH x).ret -
                (BinomialHeap.keyValue st₂.heapH x).ret
              have hg_eq : g = dpCost hT r w w₀ hw s rk c x - dpCost hT r w w₀ hw s rk hx x := by
                dsimp only [g]; rw [hKc_ret, hKh_ret]
              have hk_new_key : (BinomialHeap.keyValue rDelH.ret k).ret + g =
                  dpCost hT r w w₀ hw s rk c k := by
                rw [hKk_ret, hg_eq]
                have hsub_x := dpCost_sub_eq_of_inBucket hT hw0 w₀ hw s rk hx_inB
                have hsub_k := dpCost_sub_eq_of_inBucket hT hw0 w₀ hw s rk hk_cond.2
                have hdiff : dpCost hT r w w₀ hw s rk c k - dpCost hT r w w₀ hw s rk hx k =
                    dpCost hT r w w₀ hw s rk c x - dpCost hT r w w₀ hw s rk hx x :=
                  hsub_k.trans hsub_x.symm
                rw [← hdiff]
                abel
              obtain ⟨hinsBH_val, hinsBH_t⟩ :=
                BinomialHeap.insert_spec hdelBH_val c k
                  ((BinomialHeap.keyValue rDelH.ret k).ret + g) hk_fresh
              refine ⟨fun h' u' ↦ if h' = c ∧ u' = k then
                  some ((BinomialHeap.keyValue rDelH.ret k).ret + g)
                else if h' = c ∧ u' = x then none else sp.mBH h' u',
                hdelH_val, hinsBH_val, hst₂_W, hst₂_S, rfl, hst₂_dp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro h' u' hh' hu'
                have hne : h' ≠ c := fun h ↦ hh' (h ▸ hcmem)
                simp [hne]
              · intro u' hu'
                have hne : u' ≠ hx := fun h ↦ hu' (h ▸ hhx_Tc)
                simp [hne, hst₂_rep]
              · intro y hy ⟨u, hu, huB⟩
                by_cases hyx : y = hx
                · subst hyx
                  refine ⟨k, by simp, hk_cond.1, hk_cond.2, fun i hi hiB ↦ ?_⟩
                  have hmi : mH' hx i = some (dpCost hT r w w₀ hw s rk hx i) := by
                    rw [hmH_del_eq hx i (Or.inl hhx_Tc)]; simp [hi, hiB]
                  exact hk_min i _ hmi
                · have hy_ne_old : ∃ u' ∈ R_c, InBucket hT r w w₀ rk c y u' :=
                    ⟨u, Finset.mem_of_mem_erase hu, huB⟩
                  obtain ⟨z, hz_rep, hz_R, hz_B, hz_min⟩ := hinv.repBH_some y hy hy_ne_old
                  have hzx : z ≠ x := by
                    rintro rfl
                    exact hyx (hrep_inj y hy hx hhx_st z hz_rep hrepx₀)
                  refine ⟨z, by simp [hyx, hst₂_rep, hz_rep], Finset.mem_erase.mpr ⟨hzx, hz_R⟩,
                    hz_B, fun i hi hiB ↦ hz_min i (Finset.mem_of_mem_erase hi) hiB⟩
              · intro y hy hall_y
                have hyx : y ≠ hx := fun h ↦ hall_y k hk_cond.1 (h ▸ hk_cond.2)
                simp only [hyx, ↓reduceIte, hst₂_rep]
                refine hinv.repBH_none_empty y hy fun u hu huB ↦ ?_
                by_cases hux : u = x
                · subst hux
                  exact hyx (((inBucket_iff_bucketOwner hT w w₀ rk).mp huB).2.2.symm.trans
                    hhx_eq.symm)
                · exact hall_y u (Finset.mem_erase.mpr ⟨hux, hu⟩) huB
              · intro y hy hy_nst
                have hyx : y ≠ hx := fun h ↦ hy_nst (h ▸ hhx_st)
                simp [hyx, hst₂_rep, hinv.repBH_none_nonmax y hy hy_nst]
              · intro h' u' hmem
                by_cases hck : h' = c ∧ u' = k
                · rcases hck with ⟨hh'c, hu'k⟩
                  subst hh'c; subst hu'k
                  simp only [and_self, ↓reduceIte, hk_new_key]
                  split_ifs with h1
                  · rfl
                  · exact (h1 ⟨trivial, hx, hhx_st, by simp⟩).elim
                · simp only [hck, ↓reduceIte]
                  by_cases hcx : h' = c ∧ u' = x
                  · rcases hcx with ⟨hh'c, hu'x⟩
                    subst hh'c; subst hu'x
                    simp only [and_self, ↓reduceIte]
                    have hkx_ne : k ≠ u' := (Finset.mem_erase.mp hk_cond.1).1
                    split_ifs with h1
                    · exfalso
                      obtain ⟨_, y, hy, hry⟩ := h1
                      by_cases hyx : y = hx
                      · simp only [hyx, ↓reduceIte, Option.some.injEq] at hry
                        exact hkx_ne hry
                      · simp only [hyx, ↓reduceIte, hst₂_rep] at hry
                        exact hyx (hrep_inj y hy hx hhx_st u' hry hrepx₀)
                    · rfl
                  · simp only [hcx, ↓reduceIte]
                    rw [hinv.mBH_eq h' u' hmem]
                    have hiff : (h' = c ∧ ∃ y ∈ winStar hT r w w₀ rk c, st.repBH y = some u') ↔
                        (h' = c ∧ ∃ y ∈ winStar hT r w w₀ rk c,
                          (if y = hx then some k else st₂.repBH y) = some u') := by
                      constructor
                      · rintro ⟨rfl, y, hy, hry⟩
                        have hyx : y ≠ hx := by
                          rintro rfl
                          exact hcx ⟨rfl, (Option.some.inj (hrepx₀.symm.trans hry)).symm⟩
                        exact ⟨rfl, y, hy, by simp [hyx, hst₂_rep, hry]⟩
                      · rintro ⟨rfl, y, hy, hry⟩
                        by_cases hyx : y = hx
                        · simp only [hyx, ↓reduceIte, Option.some.injEq] at hry
                          exact (hck ⟨rfl, hry.symm⟩).elim
                        · simp only [hyx, ↓reduceIte, hst₂_rep] at hry
                          exact ⟨rfl, y, hy, hry⟩
                    simp only [hiff]
              · dsimp only [rDelH, rDelBH, g] at hmin_t hKk_t hinsBH_t hdelH_t hdelBH_t ⊢
                omega
          · obtain ⟨hdelH_val, hdelH_t⟩ :=
              BinomialHeap.deleteVertex_spec (hst₂_H ▸ hinv.matches_st.validH) hmH_x
            dsimp only [hbhStep]
            simp only [hrepx, ↓reduceIte, true_and]
            have hrepx₀ : st.repBH hx ≠ some x := fun h ↦ hrepx (hst₂_rep.symm ▸ h)
            refine ⟨sp.mBH, hdelH_val, hst₂_BH ▸ hinv.matches_st.validBH,
              hst₂_W, hst₂_S, hst₂_dp, fun _ _ _ _ ↦ rfl, fun u' _ ↦ congrFun hst₂_rep u',
              ?_, ?_, ?_, ?_, by omega⟩
            · intro y hy ⟨u, hu, huB⟩
              obtain ⟨z, hz_rep, hz_R, hz_B, hz_min⟩ :=
                hinv.repBH_some y hy ⟨u, Finset.mem_of_mem_erase hu, huB⟩
              have hzx : z ≠ x := by
                rintro rfl
                have hyx : y = hx :=
                  ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.2.symm.trans hhx_eq.symm
                exact hrepx₀ (hyx ▸ hz_rep)
              exact ⟨z, hst₂_rep ▸ hz_rep, Finset.mem_erase.mpr ⟨hzx, hz_R⟩, hz_B,
                fun i hi hiB ↦ hz_min i (Finset.mem_of_mem_erase hi) hiB⟩
            · intro y hy hall_y
              have hyx : y ≠ hx := by
                rintro rfl
                obtain ⟨z, hz_rep, hz_R, hz_B, _⟩ := hinv.repBH_some hx hy ⟨x, hx_R, hx_inB⟩
                have hzx : z ≠ x := fun h ↦ hrepx₀ (h ▸ hz_rep)
                exact hall_y z (Finset.mem_erase.mpr ⟨hzx, hz_R⟩) hz_B
              rw [hst₂_rep]
              refine hinv.repBH_none_empty y hy fun u hu huB ↦ ?_
              by_cases hux : u = x
              · subst hux
                exact hyx (((inBucket_iff_bucketOwner hT w w₀ rk).mp huB).2.2.symm.trans
                  hhx_eq.symm)
              · exact hall_y u (Finset.mem_erase.mpr ⟨hux, hu⟩) huB
            · intro y hy hy_nst
              rw [hst₂_rep]
              exact hinv.repBH_none_nonmax y hy hy_nst
            · intro h' u' hmem
              rw [hst₂_rep]
              convert hinv.mBH_eq h' u' hmem
        obtain ⟨mBH', hH'_val, hBH'_val, hW₃_eq, hS₃_eq, hds₃_eq, hdp₃_eq,
          hmBH_out, hrep_out, hrep_some', hrep_none_e', hrep_none_nm', hmBH'_eq, htHBH⟩ :=
          hbhStep_spec
        -- Step (iii): Delete x from W^{(c)}
        obtain ⟨hdelW_val, hdelW_t⟩ :=
          hbhStep.1.heapW.deleteVertex_spec (hW₃_eq ▸ hinv.matches_st.validW) hmx
        set st₄ : AlgState n W C R :=
          { hbhStep.1 with heapW := (hbhStep.1.heapW.deleteVertex c x).ret }
        set sp₄ : StateSpec n W C R :=
          { mW := fun h' u' ↦ if h' = c ∧ u' = x then none else sp.mW h' u'
            mS := mS₁
            mH := mH'
            mBH := mBH'
            pDS := sp.pDS
            ownerDS := sp.ownerDS }
        have hinv₄ : OverWeightInv hT r w w₀ hw s rk v c R_c' st₄ sp₄ := by
          refine ⟨⟨hdelW_val, hS₃_eq ▸ hS₁_val, hH'_val, hBH'_val,
              hds₃_eq ▸ hDS₂_val, hinv.matches_st.faithful⟩,
            (Finset.erase_subset x R_c).trans hinv.sub_win_c,
            fun u hu ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ hx_not_winv (h ▸ (Finset.mem_inter.mp hu).2), hinv.inter_sub hu⟩,
            ?_, ?_, ?_, ?_, hrep_some', hrep_none_e', hrep_none_nm', hmBH'_eq,
            hinv.ownerDS_v, hinv.ownerDS_win, hinv.ownerDS_mem⟩
          · intro h' u' hmem
            dsimp only [sp₄, R_c']
            by_cases hcond : h' = c ∧ u' = x
            · obtain ⟨rfl, rfl⟩ := hcond; simp
            · simp only [hcond, ↓reduceIte]
              rw [hinv.mW_eq h' u' hmem]
              by_cases hu'x : u' = x
              · subst hu'x
                have hnc : h' ≠ c := fun h ↦ hcond ⟨h, rfl⟩
                simp [hnc]
              · simp [Finset.mem_erase, hu'x]
          · intro h' u' hu'_Tc
            dsimp only [sp₄, mS₁, R_c']
            by_cases hu'x : u' = x
            · subst hu'x
              by_cases hh'p : h' = p_S
              · subst hh'p; simp
              · simp only [hh'p, false_and, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false]
                rw [hinv.mS_in h' u' hu'_Tc]
                simp [p_S, hh'p]
            · simp only [hu'x, and_false, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true,
                true_and]
              convert hinv.mS_in h' u' hu'_Tc
          · intro h' u' hh' hu'
            have hne : u' ≠ x := fun h ↦ hu' (h ▸ hx_Tc)
            dsimp only [sp₄, mS₁]
            simp only [hne, and_false, ↓reduceIte]
            exact hinv.mS_cross h' u' hh' hu'
          · intro h' u' hmem
            dsimp only [sp₄, mH', R_c']
            by_cases hu'x : u' = x
            · subst hu'x
              by_cases hh'x : h' = hx
              · subst hh'x; simp
              · simp only [hh'x, false_and, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false]
                rw [hinv.mH_eq h' u' hmem]
                have hnotB : ¬InBucket hT r w w₀ rk c h' u' := fun hB ↦
                  hh'x (((inBucket_iff_bucketOwner hT w w₀ rk).mp hB).2.2.symm.trans hhx_eq.symm)
                simp [hnotB]
            · simp only [hu'x, and_false, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true,
                true_and]
              convert hinv.mH_eq h' u' hmem
        have hfr₄ : OverWeightFrame hT r c st st₄ sp sp₄ := by
          refine ⟨fun h' u' hh' hu' ↦ ⟨?_, ?_, hmBH_out h' u' hh' hu'⟩,
            fun h' u' hu' ↦ ?_, ⟨rfl, rfl, hdp₃_eq⟩, hrep_out⟩
          · have hne : h' ≠ c := fun h ↦ hh' (h ▸ hcmem)
            dsimp only [sp₄]; simp [hne]
          · have hne : u' ≠ x := fun h ↦ hu' (h ▸ hx_Tc)
            dsimp only [sp₄, mH']; simp [hne]
          · have hne : u' ≠ x := fun h ↦ hu' (h ▸ hx_Tc)
            dsimp only [sp₄, mS₁]; simp [hne]
        have hsdiff_eq : R_c' \ window hT r w w₀ v = (R_c \ window hT r w w₀ v).erase x := by
          ext u; simp only [R_c', Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hcard_step : (R_c' \ window hT r w w₀ v).card + 1 =
            (R_c \ window hT r w w₀ v).card := by
          rw [hsdiff_eq, Finset.card_erase_add_one hx_sdiff]
        have hcard' : (R_c' \ window hT r w w₀ v).card ≤ fuel := by omega
        obtain ⟨sp', hinv', hfr', howH', howD', humH', humD', hmain', htar'⟩ :=
          ih R_c' st₄ sp₄ hinv₄ hcard'
        simp only [mkAlgRes_ret]
        refine ⟨sp', hinv', overWeightFrame_trans hfr₄ hfr', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [TimeBreakdown.owHeap_add]
          set L := Nat.log 2 n + 1
          have hL : 1 ≤ L := by omega
          have hstep_h : (st.heapW.findMax c).time + (st.heapW.keyValue x).time + sStep.2.1 +
              hbhStep.2 + (hbhStep.1.heapW.deleteVertex c x).time + 1 ≤ 80 * L := by
            have : (st.heapW.keyValue x).time ≤ L + 1 := by omega
            omega
          have hmul : 80 * (R_c' \ window hT r w w₀ v).card * L + 80 * L =
              80 * (R_c \ window hT r w w₀ v).card * L := by
            rw [← hcard_step]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
        · simp only [TimeBreakdown.owDs_add]
          set L := Nat.log 2 n + 1
          have hL : 1 ≤ L := by omega
          have hstep_d : sStep.2.2 + (sStep.1.ds.findRep x).time ≤ 8 * L := by omega
          have hmul : 8 * (R_c' \ window hT r w w₀ v).card * L + 8 * L =
              8 * (R_c \ window hT r w w₀ v).card * L := by
            rw [← hcard_step]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
        · simp [humH']
        · simp [humD']
        · simp [hmain']
        · simp only [TimeBreakdown.owDs_add]
          have hp_eq : sp₄.pDS = sp.pDS := rfl
          have hds_eq₄ : st₄.ds = (sStep.1.ds.findRep x).ret.2 := hds₃_eq
          rw [hp_eq, hds_eq₄] at htar'
          have hmul : (R_c' \ window hT r w w₀ v).card * (10 * Nat.inverseAckermann n + 6) +
              (10 * Nat.inverseAckermann n + 6) =
              (R_c \ window hT r w w₀ v).card * (10 * Nat.inverseAckermann n + 6) := by
            rw [← hcard_step, Nat.add_mul, Nat.one_mul]
          omega
      · simp only [hgt, ↓reduceIte, mkAlgRes_ret]
        rw [hkey_ret] at hgt
        have hx_le : chainWeight hT r w v x ≤ w₀ := le_of_not_gt hgt
        have hReq : R_c = window hT r w w₀ c ∩ window hT r w w₀ v := by
          refine Finset.Subset.antisymm (fun u hu ↦ Finset.mem_inter.mpr ⟨hinv.sub_win_c hu, ?_⟩)
            hinv.inter_sub
          have hu_Tc : u ∈ subtreeFinset hT r c :=
            mem_subtreeFinset.mpr (mem_window.mp (hinv.sub_win_c hu)).1
          have hmu : sp.mW c u = some (chainWeight hT r w v u) := by
            rw [hinv.mW_eq c u (Or.inl hcmem)]; simp [hu]
          have hle := hmax_ge u _ hmu
          exact mem_window.mpr ⟨hT.isAncestor_trans hc.isAncestor (mem_subtreeFinset.mp hu_Tc),
            le_trans hle hx_le⟩
        refine ⟨sp, hReq ▸ hinv, overWeightFrame_refl hT r c st sp, ?_, ?_, trivial, trivial,
          trivial, ?_⟩
        · omega
        · omega
        · omega

/-- **Specification of Algorithm 2 (`Over-weight(c)`)** (`main.tex:732-765`, `889-906`). -/
theorem overWeight_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v c : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (hc : hT.IsChild r v c)
    {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hinv : OverWeightInv hT r w w₀ hw s rk v c (window hT r w w₀ c) st sp) :
    let res := overWeight w₀ repr c st
    ∃ sp' : StateSpec n W C R,
      OverWeightInv hT r w w₀ hw s rk v c (window hT r w w₀ c ∩ window hT r w w₀ v)
        res.ret.1 sp' ∧
      OverWeightFrame hT r c st res.ret.1 sp sp' ∧
      res.ret.2.owHeap ≤
        80 * (window hT r w w₀ c \ window hT r w w₀ v).card * (Nat.log 2 n + 1) +
          4 * (Nat.log 2 n + 1) ∧
      res.ret.2.owDs ≤ 8 * (window hT r w w₀ c \ window hT r w w₀ v).card * (Nat.log 2 n + 1) ∧
      res.ret.2.umHeap = 0 ∧ res.ret.2.umDs = 0 ∧ res.ret.2.main = 0 ∧
      res.ret.2.owDs + res.ret.1.ds.potential sp'.pDS ≤
        st.ds.potential sp.pDS +
          (window hT r w w₀ c \ window hT r w w₀ v).card * (10 * Nat.inverseAckermann n + 6) := by
  unfold overWeight
  exact overWeightFuel_spec hT hw0 w₀ hw s rk hrepr hc n (window hT r w w₀ c) st sp hinv
    (by simpa using Finset.card_le_univ (window hT r w w₀ c \ window hT r w w₀ v))

end Algorithm2


end Papers.arxiv_2503_11526
