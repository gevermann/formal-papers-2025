module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.FptProg
public import Papers.arxiv_2505_05213.WordRAM.FptStage2Spec
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM FPT Algorithm Correctness and Complexity (`arXiv:2505.05213`, Theorem 2)

This module proves Theorem 2 (`main.tex:626-674`) of Bentert, Drange, and Haugen,
*"Overlapping Biclustering"* (`arXiv:2505.05213`):

* `fptProg_spec_and_cost`: on every CSR-encoded bipartite graph instance `I`, `fptProg` returns
  `1` iff `IsYesInstance mode I.G I.k` within `O(I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1)`
  memory operations.
* `thm_fpt_wordRAM`: compiles `fptProg` to a uniform `Program .exact r` deciding BEVS and BEOVS
  in `O(k^(11k) + n + m)` instructions at every fitting word width `w ≥ logWidth 3 I.size`.
* `uniformDecidableInTime_bevs`, `uniformDecidableInTime_beovs`,
  `uniformDecidableInTimeLogWord_bevs`, `uniformDecidableInTimeLogWord_beovs`:
  `Cslib.WordRAM.UniformDecidableInTime` and `UniformDecidableInTimeLogWord` certificates.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Trivial-Budget and Empty-Graph Combinatorial Helpers -/

private theorem isYesInstance_of_edgeCount_le {n₁ n₂ : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] (hbip : IsBipartitePartition G) (mode : SplitMode) {k : ℕ}
    (hle : edgeCount G ≤ k) : IsYesInstance mode G k := by
  classical
  let A : BicliqueAssign (Fin n₁) (Fin n₂) (Fin n₁ ⊕ Fin n₂) :=
    { leftSets := fun u => {.inl u}
      rightSets := fun v => {.inr v}
      left_nonempty := fun u => Finset.singleton_nonempty _
      right_nonempty := fun v => Finset.singleton_nonempty _ }
  have hmode : A.RespectsMode mode := fun _ _ => Finset.card_singleton _
  have hsL : splitCostLeft A = 0 := by rw [splitCostLeft_eq_sum]; simp [A]
  have hsR : splitCostRight A = 0 := by rw [splitCostRight_eq_sum]; simp [A]
  have he : edgeCost G A = edgeCount G := by
    rw [edgeCost_eq_sum, edgeCount_eq_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
      rintro ⟨x, hx⟩
      simp only [A, Finset.mem_inter, Finset.mem_singleton] at hx
      exact Sum.inl_ne_inr (hx.1.symm.trans hx.2)
    have hne : needsEdgeEdit G A u v ↔ G.Adj (.inl u) (.inr v) := by
      rw [needsEdgeEdit_iff]; simp [hdisj]
    by_cases h : G.Adj (.inl u) (.inr v)
    · rw [ite_eq_left (hne.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hne.mp h), ite_eq_right h]
  have hcost : assignCost G A ≤ k := by rw [assignCost_eq_add]; omega
  exact (isYesInstance_iff_exists_assign hbip k).mpr
    ⟨Fin n₁ ⊕ Fin n₂, inferInstance, inferInstance, A, hmode, hcost⟩

private theorem isYesInstance_of_isEmpty {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) (mode : SplitMode)
    (hemp : IsEmpty (V₁ ⊕ V₂)) (k : ℕ) : IsYesInstance mode G k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  have h1 : IsEmpty V₁ := ⟨fun u => hemp.false (.inl u)⟩
  have h2 : IsEmpty V₂ := ⟨fun v => hemp.false (.inr v)⟩
  let A : BicliqueAssign V₁ V₂ (Fin 1) :=
    { leftSets := fun u => (h1.false u).elim
      rightSets := fun v => (h2.false v).elim
      left_nonempty := fun u => (h1.false u).elim
      right_nonempty := fun v => (h2.false v).elim }
  have hcost : assignCost G A = 0 := by
    rw [assignCost_eq_add, splitCostLeft_eq_sum, splitCostRight_eq_sum, edgeCost_eq_sum]
    simp [Finset.univ_eq_empty]
  exact (isYesInstance_iff_exists_assign hbip k).mpr
    ⟨Fin 1, inferInstance, inferInstance, A, fun _ v => (h2.false v).elim, by omega⟩

/-! ### Stage-2 Quotient Bridge to `FPTCombinatorics` -/

private theorem stage2_quotient_bridge {n₁ n₂ k numCls remCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    (hbip : IsBipartitePartition G) {sRed sQAdj : Memory.State}
    (hred : ReduceInv G k (min k (n₁ + n₂)) numCls remCls sRed)
    (hside_mem : ∀ r : Fin remCls,
      let c := (keptClsList (numCls :=
        numCls) G sRed)[r.1]'(by rw [length_keptClsList hred]; exact r.2)
      sQAdj.mem (cisSideBase (cisTop (n₁ + n₂) (twoM G)) + r.1) =
        if (repOfClass hred.part c.2).1 < n₁ then 1 else 0)
    (hwt_mem : ∀ r : Fin remCls,
      let c := (keptClsList (numCls :=
        numCls) G sRed)[r.1]'(by rw [length_keptClsList hred]; exact r.2)
      sQAdj.mem (cisWeightBase (cisTop (n₁ + n₂) (twoM G)) remCls + r.1) =
        min (sRed.mem (endBase (n₁ + n₂) (twoM G) + c.1) -
          sRed.mem (startBase (n₁ + n₂) (twoM G) + c.1)) (k + 1))
    (hadj_mem : ∀ i p : Fin remCls,
      let ci := (keptClsList (numCls :=
        numCls) G sRed)[i.1]'(by rw [length_keptClsList hred]; exact i.2)
      let cp := (keptClsList (numCls :=
        numCls) G sRed)[p.1]'(by rw [length_keptClsList hred]; exact p.2)
      sQAdj.mem (qAdjBase (cisTop (n₁ + n₂) (twoM G)) remCls k + (i.1 * remCls + p.1)) =
        if G.Adj (toSum (repOfClass hred.part ci.2)) (toSum (repOfClass hred.part cp.2)) then
          1
        else 0) :
    ∃ Q : FPTQuotient remCls,
      QuotientTableLoaded Q (cisTop (n₁ + n₂) (twoM G)) k sQAdj ∧
      (∀ mode, IsYesInstance mode G k ↔ HasFPTWitness mode k Q) := by
  classical
  let n := n₁ + n₂
  let tm := twoM G
  let L := keptClsList (numCls := numCls) G sRed
  have hlenL : L.length = remCls := length_keptClsList hred
  have hndL : L.Nodup := (List.nodup_finRange numCls).filter _
  let cOf (i : Fin remCls) : Fin numCls := L[i.1]'(by rw [hlenL]; exact i.2)
  let repOf (i : Fin remCls) : Fin n := repOfClass hred.part (cOf i).2
  have hcOf_keep : ∀ i : Fin remCls, sRed.mem (keepClsBase n tm + (cOf i).1) = 1 := fun i =>
    (mem_keptClsList_iff (numCls := numCls) (cOf i)).mp (List.getElem_mem _)
  have hmin_eq : ∀ c < numCls,
      min (sRed.mem (endBase n tm + c) - sRed.mem (startBase n tm + c)) (min k n + 1) =
      min (sRed.mem (endBase n tm + c) - sRed.mem (startBase n tm + c)) (k + 1) := fun c hc => by
    have := hred.part.interval_bounds c hc
    dsimp only [n, tm] at *
    simp only [min_def]; split_ifs <;> omega
  have hkept_slice : ∀ (c : ℕ) (hc : c < numCls) (hkeep : sRed.mem (keepClsBase n tm + c) = 1),
      let st := sRed.mem (startBase n tm + c)
      let en := sRed.mem (endBase n tm + c)
      ∀ pos, st ≤ pos → pos < st + min (en - st) (k + 1) →
        sRed.mem (keepVtxBase n tm + sRed.mem (permBase n tm + pos)) = 1 := by
    intro c hc hkeep st en pos hlo hhi
    have hbd := hred.part.interval_bounds c hc
    have hpos_n : pos < n := by
      dsimp only [st, en, n, tm] at hlo hhi ⊢
      simp only [min_def] at hhi; split_ifs at hhi <;> omega
    have hv_lt := hred.part.perm_lt pos hpos_n
    have hcl := hred.part.cls_of_interval c hc pos (by dsimp only [st, n, tm] at hlo; exact hlo)
      (by
        dsimp only [st, en, n, tm] at hlo hhi
        simp only [min_def] at hhi; split_ifs at hhi <;> omega)
    have hpos := hred.part.pos_perm pos hpos_n
    rw [hred.keepVtx_iff _ hv_lt, hcl, hpos, hmin_eq c hc]
    exact ⟨hkeep, hhi⟩
  -- Lift any kept vertex `v : Fin n` to `keptLeft G sRed ⊕ keptRight G sRed`
  let liftV (v : Fin n) (hkv : sRed.mem (keepVtxBase n tm + v.1) = 1) :
      keptLeft G sRed ⊕ keptRight G sRed :=
    if hL : v.1 < n₁ then .inl ⟨⟨v.1, hL⟩, hkv⟩
    else .inr ⟨⟨v.1 - n₁, by omega⟩, by
      change sRed.mem (keepVtxBase n tm + (n₁ + (v.1 - n₁))) = 1
      rwa [Nat.add_sub_of_le (by omega)]⟩
  have hlift_emb : ∀ v hkv, Sum.map Subtype.val Subtype.val (liftV v hkv) = toSum v :=
    fun v hkv => by
    dsimp only [liftV]
    by_cases hL : v.1 < n₁
    · rw [dite_eq_left hL, toSum_of_lt v hL]; rfl
    · rw [dite_eq_right hL, toSum_of_ge v (by omega)]; rfl
  have hrep_kv : ∀ i : Fin remCls, sRed.mem (keepVtxBase n tm + (repOf i).1) = 1 := fun i => by
    have hbd := hred.part.interval_bounds (cOf i).1 (cOf i).2
    exact hkept_slice (cOf i).1 (cOf i).2 (hcOf_keep i) _ le_rfl (by
      dsimp only [n, tm] at *
      simp only [min_def]; split_ifs <;> omega)
  -- Key neighborhood equality in `reducedGraph G sRed` vs `G`
  have hnb_red : ∀ x y : keptLeft G sRed ⊕ keptRight G sRed,
      (reducedGraph G sRed).neighborSet x = (reducedGraph G sRed).neighborSet y ↔
      G.neighborSet (Sum.map Subtype.val Subtype.val x) =
        G.neighborSet (Sum.map Subtype.val Subtype.val y) := by
    intro x y
    constructor
    · intro hN
      ext w
      simp only [SimpleGraph.mem_neighborSet]
      have hsub : ∀ z : keptLeft G sRed ⊕ keptRight G sRed,
          G.Adj (Sum.map Subtype.val Subtype.val z) w →
          ∃ w' : keptLeft G sRed ⊕ keptRight G sRed,
            G.neighborSet (Sum.map Subtype.val Subtype.val w') = G.neighborSet w ∧
            (reducedGraph G sRed).Adj z w' := by
        intro z hzw
        have hkz : survivesRule1 G (toCIS G (Sum.map Subtype.val Subtype.val z)) := by
          cases z with
          | inl u =>
            have hkv := (hred.keepVtx_iff u.1.1 (by omega)).mp u.2
            have hto : toSum (⟨u.1.1, by omega⟩ : Fin n) = .inl u.1 := toSum_mk_inl u.1
            simpa [hto] using (hred.keepCls_iff ⟨u.1.1, by omega⟩).mp hkv.1
          | inr v =>
            have hkv := (hred.keepVtx_iff (n₁ + v.1.1) (by omega)).mp v.2
            have hto : toSum (⟨n₁ + v.1.1, by omega⟩ : Fin n) = .inr v.1 := toSum_mk_inr v.1
            simpa [hto] using (hred.keepCls_iff ⟨n₁ + v.1.1, by omega⟩).mp hkv.1
        have hkw : survivesRule1 G (toCIS G w) := survivesRule1_of_adj hkz hzw
        set jw := ofSum w
        set cw := sRed.mem (clsBase n tm + jw.1)
        have hcw_lt : cw < numCls := (hred.part.pos_mem_interval jw.1 jw.2).1
        have hcw_keep : sRed.mem (keepClsBase n tm + cw) = 1 :=
          (hred.keepCls_iff jw).mpr (by simpa [jw] using hkw)
        have hbd := hred.part.interval_bounds cw hcw_lt
        let rw_v := repOfClass hred.part hcw_lt
        have hrw_kv : sRed.mem (keepVtxBase n tm + rw_v.1) = 1 :=
          hkept_slice cw hcw_lt hcw_keep _ le_rfl (by
            dsimp only [n, tm] at *
            simp only [min_def]; split_ifs <;> omega)
        have hcls_eq : sRed.mem (clsBase n tm + rw_v.1) = sRed.mem (clsBase n tm + jw.1) :=
          cls_repOfClass hred.part hcw_lt
        have hN_rw : G.neighborSet (toSum rw_v) = G.neighborSet w := by
          have := (toCIS_eq_iff G _ _).mp ((partInv_cls_eq_iff_toCIS hred.part rw_v jw).mp hcls_eq)
          simpa [jw] using this
        refine ⟨liftV rw_v hrw_kv, by rw [hlift_emb]; exact hN_rw, ?_⟩
        change G.Adj (Sum.map Subtype.val Subtype.val z)
          (Sum.map Subtype.val Subtype.val (liftV rw_v hrw_kv))
        rw [hlift_emb]
        have hmem : Sum.map Subtype.val Subtype.val z ∈ G.neighborSet w := hzw.symm
        rw [← hN_rw] at hmem
        exact hmem.symm
      constructor
      · intro hxw
        obtain ⟨w', hNw', hxw'⟩ := hsub x hxw
        have hyw' : (reducedGraph G sRed).Adj y w' := by
          have := Set.ext_iff.mp hN w'; exact this.mp hxw'
        have hmem : Sum.map Subtype.val Subtype.val y ∈
            G.neighborSet (Sum.map Subtype.val Subtype.val w') := hyw'.symm
        rw [hNw'] at hmem; exact hmem.symm
      · intro hyw
        obtain ⟨w', hNw', hyw'⟩ := hsub y hyw
        have hxw' : (reducedGraph G sRed).Adj x w' := by
          have := Set.ext_iff.mp hN w'; exact this.mpr hyw'
        have hmem : Sum.map Subtype.val Subtype.val x ∈
            G.neighborSet (Sum.map Subtype.val Subtype.val w') := hxw'.symm
        rw [hNw'] at hmem; exact hmem.symm
    · intro hN
      ext w
      have := Set.ext_iff.mp hN (Sum.map Subtype.val Subtype.val w)
      exact this
  -- Equivalence `e : Fin remCls ≃ CIS (reducedGraph G sRed)`
  let eFun (i : Fin remCls) : CIS (reducedGraph G sRed) :=
    toCIS (reducedGraph G sRed) (liftV (repOf i) (hrep_kv i))
  have heFun_inj : Function.Injective eFun := fun i j hij => by
    have hN := (hnb_red _ _).mp ((toCIS_eq_iff (reducedGraph G sRed) _ _).mp hij)
    rw [hlift_emb, hlift_emb] at hN
    have hcls := (partInv_cls_eq_iff_toCIS hred.part (repOf i) (repOf j)).mpr
      ((toCIS_eq_iff G _ _).mpr hN)
    rw [cls_repOfClass hred.part (cOf i).2, cls_repOfClass hred.part (cOf j).2] at hcls
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp (Fin.ext hcls))
  have heFun_surj : Function.Surjective eFun := fun c => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    set jx := ofSum (Sum.map Subtype.val Subtype.val x)
    set cx := sRed.mem (clsBase n tm + jx.1)
    have hcx_lt : cx < numCls := (hred.part.pos_mem_interval jx.1 jx.2).1
    have hcx_keep : sRed.mem (keepClsBase n tm + cx) = 1 := by
      cases x with
      | inl u =>
        have h1 := ((hred.keepVtx_iff u.1.1 (by omega)).mp u.2).1
        dsimp only [cx, jx, n, tm]; rw [Sum.map_inl, ofSum_inl_val]; exact h1
      | inr v =>
        have h1 := ((hred.keepVtx_iff (n₁ + v.1.1) (by omega)).mp v.2).1
        dsimp only [cx, jx, n, tm]; rw [Sum.map_inr, ofSum_inr_val]; exact h1
    have hmemL : (⟨cx, hcx_lt⟩ : Fin numCls) ∈ L :=
      (mem_keptClsList_iff (numCls := numCls) ⟨cx, hcx_lt⟩).mpr hcx_keep
    obtain ⟨i, hi_len, hget_i⟩ := List.getElem_of_mem hmemL
    refine ⟨⟨i, by rwa [hlenL] at hi_len⟩, ?_⟩
    apply (toCIS_eq_iff (reducedGraph G sRed) _ _).mpr
    rw [hnb_red, hlift_emb]
    have hcls : sRed.mem (clsBase n tm + (repOf ⟨i, by rwa [hlenL] at hi_len⟩).1) =
        sRed.mem (clsBase n tm + jx.1) := by
      rw [cls_repOfClass hred.part (cOf ⟨i, by rwa [hlenL] at hi_len⟩).2]
      exact congrArg Fin.val hget_i
    have hcis := (partInv_cls_eq_iff_toCIS hred.part _ jx).mp hcls
    have hN := (toCIS_eq_iff G _ _).mp hcis
    simpa [jx] using hN
  let e : Fin remCls ≃ CIS (reducedGraph G sRed) := Equiv.ofBijective eFun ⟨heFun_inj, heFun_surj⟩
  -- Construct `Q : FPTQuotient remCls`
  let Q : FPTQuotient remCls :=
    { side := fun i => decide ((repOf i).1 < n₁)
      weight := fun i =>
        min (sRed.mem (endBase n tm + (cOf i).1) - sRed.mem (startBase n tm + (cOf i).1)) (k + 1)
      weight_pos := fun i => by
        have := hred.part.interval_bounds (cOf i).1 (cOf i).2
        dsimp only [n, tm] at *
        simp only [min_def]; split_ifs <;> omega
      qAdj := fun i p => decide (G.Adj (toSum (repOf i)) (toSum (repOf p)))
      qAdj_bip := fun i p hadj => by
        have ha : G.Adj (toSum (repOf i)) (toSum (repOf p)) := of_decide_eq_true hadj
        have hne := (isBipartitePartition_iff_isLeft_ne.mp hbip) _ _ ha
        have hside_eq : ∀ v : Fin n, (toSum v).isLeft = decide (v.1 < n₁) := fun v =>
          Bool.eq_iff_iff.mpr ((toSum_isLeft_iff v).trans decide_eq_true_iff.symm)
        rwa [hside_eq, hside_eq] at hne
      qAdj_symm := fun i p => by
        simp only [decide_eq_decide]; exact G.adj_comm _ _ }
  -- Verify `QuotientTableLoaded`
  have hQ_loaded : QuotientTableLoaded Q (cisTop n tm) k sQAdj := by
    refine ⟨fun i => ?_, fun i => ⟨hwt_mem i, Nat.min_le_right _ _⟩, fun i p => ?_⟩
    · have h1 := hside_mem i; simpa [Q, cOf, repOf] using h1
    · have h1 := hadj_mem i p; simpa [Q, cOf, repOf] using h1
  -- Verify `isYesInstance_iff_hasFPTWitness` hypotheses
  obtain ⟨hequiv, _, hrr1_red, _, _, _⟩ := reduceInv_equiv_and_bounds hbip hred
  have hbip_red : IsBipartitePartition (reducedGraph G sRed) :=
    induceBipartite_isBipartitePartition hbip _ _
  have hside_Q : ∀ i : Fin remCls, ∀ w ∈ (e i).carrier, w.isLeft = Q.side i := by
    intro i w hw
    have hN : G.neighborSet (Sum.map Subtype.val Subtype.val w) =
        G.neighborSet (toSum (repOf i)) := by
      have h1 := (hnb_red w (liftV (repOf i) (hrep_kv i))).mp
        ((toCIS_eq_iff (reducedGraph G sRed) _ _).mp hw)
      rwa [hlift_emb] at h1
    have hsurv : survivesRule1 G (toCIS G (toSum (repOf i))) := by
      have h1 := (hred.keepCls_iff (repOf i)).mp
        (by rw [cls_repOfClass hred.part (cOf i).2]; exact hcOf_keep i)
      exact h1
    have hne : (G.neighborSet (toSum (repOf i))).Nonempty := by
      by_contra hempty
      apply hsurv.1
      intro d hd
      obtain ⟨z, rfl⟩ := Quotient.exists_rep d
      exact hempty ⟨z, hd⟩
    obtain ⟨z, hz⟩ := hne
    have hzw : G.Adj (Sum.map Subtype.val Subtype.val w) z := by rw [← hN] at hz; exact hz
    have h1 := (isBipartitePartition_iff_isLeft_ne.mp hbip) _ _ hzw
    have h2 := (isBipartitePartition_iff_isLeft_ne.mp hbip) _ _ hz
    have hwl : w.isLeft = (Sum.map Subtype.val Subtype.val w).isLeft := by cases w <;> rfl
    have hrl : (toSum (repOf i)).isLeft = Q.side i :=
      Bool.eq_iff_iff.mpr ((toSum_isLeft_iff _).trans decide_eq_true_iff.symm)
    rw [hwl, ← hrl]
    have hbool : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    exact hbool _ _ _ h1 h2
  have hweight_Q : ∀ i : Fin remCls, Q.weight i = Nat.card (e i).carrier := by
    intro i
    set c := cOf i
    set st := sRed.mem (startBase n tm + c.1)
    set en := sRed.mem (endBase n tm + c.1)
    have hbd := hred.part.interval_bounds c.1 c.2
    have hQw : Q.weight i = min (en - st) (k + 1) := rfl
    let toF : (e i).carrier → Fin (Q.weight i) := fun z =>
      ⟨sRed.mem (posBase n tm + (ofSum (Sum.map Subtype.val Subtype.val z.1)).1) - st, by
        set j := ofSum (Sum.map Subtype.val Subtype.val z.1)
        have hN := (hnb_red z.1 (liftV (repOf i) (hrep_kv i))).mp
          ((toCIS_eq_iff (reducedGraph G sRed) _ _).mp z.2)
        rw [hlift_emb] at hN
        have hcl : sRed.mem (clsBase n tm + j.1) = c.1 := by
          have h1 := (partInv_cls_eq_iff_toCIS hred.part j (repOf i)).mpr
            ((toCIS_eq_iff G _ _).mpr (by simpa [j] using hN))
          exact h1.trans (cls_repOfClass hred.part c.2)
        have hkv : sRed.mem (keepVtxBase n tm + j.1) = 1 := by
          dsimp only [j]; cases hzx : z.1 with | inl u => exact u.2 | inr v => exact v.2
        have hlt := ((hred.keepVtx_iff j.1 j.2).mp hkv).2
        have hge := (hred.part.pos_mem_interval j.1 j.2).2.1
        rw [hcl, hmin_eq c.1 c.2] at hlt
        rw [hcl] at hge
        rw [hQw]
        dsimp only [st, en, n, tm] at hlt hge ⊢
        simp only [min_def] at hlt ⊢; split_ifs at hlt ⊢ <;> omega⟩
    let ofF : Fin (Q.weight i) → (e i).carrier := fun t =>
      let pos := st + t.1
      have hpos_n : pos < n := by
        have ht : t.1 < min (en - st) (k + 1) := t.2
        dsimp only [pos, st, en, n, tm] at ht hbd ⊢
        simp only [min_def] at ht; split_ifs at ht <;> omega
      let v : Fin n := ⟨sRed.mem (permBase n tm + pos), hred.part.perm_lt pos hpos_n⟩
      have hkv : sRed.mem (keepVtxBase n tm + v.1) = 1 :=
        hkept_slice c.1 c.2 (hcOf_keep i) pos (by omega)
          (by
            have ht : t.1 < min (en - st) (k + 1) := t.2
            dsimp only [pos, st, en, n, tm] at ht ⊢
            simp only [min_def] at ht ⊢; split_ifs at ht ⊢ <;> omega)
      ⟨liftV v hkv, by
        change toCIS (reducedGraph G sRed) (liftV v hkv) = e i
        apply (toCIS_eq_iff (reducedGraph G sRed) _ _).mpr
        rw [hnb_red, hlift_emb, hlift_emb]
        have hcl : sRed.mem (clsBase n tm + v.1) = sRed.mem (clsBase n tm + (repOf i).1) := by
          rw [cls_repOfClass hred.part c.2]
          exact hred.part.cls_of_interval c.1 c.2 pos
            (by dsimp only [pos, st, n, tm]; omega)
            (by
              have ht : t.1 < min (en - st) (k + 1) := t.2
              dsimp only [pos, st, en, n, tm] at ht hbd ⊢
              simp only [min_def] at ht; split_ifs at ht <;> omega)
        exact (toCIS_eq_iff G _ _).mp ((partInv_cls_eq_iff_toCIS hred.part v (repOf i)).mp hcl)⟩
    have hleft : Function.LeftInverse ofF toF := fun z => by
      set j := ofSum (Sum.map Subtype.val Subtype.val z.1)
      have hN := (hnb_red z.1 (liftV (repOf i) (hrep_kv i))).mp
        ((toCIS_eq_iff (reducedGraph G sRed) _ _).mp z.2)
      rw [hlift_emb] at hN
      have hcl : sRed.mem (clsBase n tm + j.1) = c.1 :=
        ((partInv_cls_eq_iff_toCIS hred.part j (repOf i)).mpr
          ((toCIS_eq_iff G _ _).mpr (by simpa [j] using hN))).trans (cls_repOfClass hred.part c.2)
      have hge := (hred.part.pos_mem_interval j.1 j.2).2.1
      rw [hcl] at hge
      apply Subtype.ext
      have hsum_eq : Sum.map Subtype.val Subtype.val (ofF (toF z)).1 =
          Sum.map Subtype.val Subtype.val z.1 := by
        dsimp only [ofF, toF]
        rw [hlift_emb]
        have hpos_eq : st + (sRed.mem (posBase n tm + j.1) - st) =
            sRed.mem (posBase n tm + j.1) := by dsimp only [st, n, tm] at hge ⊢; omega
        have hfin : ∀ hlt,
            (⟨sRed.mem (permBase n tm + (st + (sRed.mem (posBase n tm + j.1) - st))), hlt⟩ :
              Fin n) = j := fun _ => by
          apply Fin.ext; dsimp only; rw [hpos_eq]; exact hred.part.perm_pos j.1 j.2
        rw [hfin _]; exact toSum_ofSum _
      cases ha : (ofF (toF z)).1 <;> cases hb : z.1 <;> rw [ha, hb] at hsum_eq
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hsum_eq))
      · exact absurd hsum_eq (by simp)
      · exact absurd hsum_eq (by simp)
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hsum_eq))
    have hright : Function.RightInverse ofF toF := fun t => by
      apply Fin.ext
      dsimp only [toF, ofF]
      rw [hlift_emb, ofSum_toSum]
      have hpos_n : st + t.1 < n := by
        have ht : t.1 < min (en - st) (k + 1) := t.2
        dsimp only [st, en, n, tm] at ht hbd ⊢
        simp only [min_def] at ht; split_ifs at ht <;> omega
      rw [hred.part.pos_perm (st + t.1) hpos_n]; omega
    have hcard := Fintype.card_congr (⟨toF, ofF, hleft, hright⟩ : (e i).carrier ≃ Fin (Q.weight i))
    rw [Nat.card_eq_fintype_card, hcard, Fintype.card_fin]
  have hadj_Q : ∀ i p : Fin remCls, Q.qAdj i p = true ↔
    (cisQuotient (reducedGraph G sRed)).Adj (e i) (e p) := by
    intro i p
    change decide (G.Adj (toSum (repOf i)) (toSum (repOf p))) = true ↔
      (reducedGraph G sRed).Adj (liftV (repOf i) (hrep_kv i)) (liftV (repOf p) (hrep_kv p))
    rw [decide_eq_true_eq]
    change G.Adj (toSum (repOf i)) (toSum (repOf p)) ↔
      G.Adj (Sum.map Subtype.val Subtype.val (liftV (repOf i) (hrep_kv i)))
        (Sum.map Subtype.val Subtype.val (liftV (repOf p) (hrep_kv p)))
    rw [hlift_emb, hlift_emb]
  refine ⟨Q, hQ_loaded, fun mode => ?_⟩
  exact (hequiv mode).symm.trans
    (isYesInstance_iff_hasFPTWitness hbip_red hrr1_red e Q hside_Q hweight_Q hadj_Q k)

/-! ### Full `fptProg` Specification and Complexity Bound -/

private theorem fptStage2Scratch_le_cube {q k : ℕ} (hq : q ≤ 6 * k) :
    fptStage2Scratch q k ≤ 74 * (k + 1) ^ 3 ∧ q * q ≤ 36 * (k + 1) ^ 3 := by
  rw [fptStage2Scratch_offset]
  have hq2 : q * q ≤ 36 * k * k := by nlinarith
  have hcub : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
  constructor <;> nlinarith

/-- End-to-end functional correctness and `O(k^(11k) + n + m)` memory-cost bound for `fptProg`. -/
theorem fptProg_spec_and_cost (mode : SplitMode) :
    ∃ C : ℕ, 0 < C ∧ ∀ I : BipartiteInstance,
      let oneSided := if mode = .oneSided then 1 else 0
      let s₀ := Memory.State.init I.encode
      let res := (Memory.spec 0).clientResult s₀ (fptProg oneSided ())
      memoryCost (fptProg oneSided ()) s₀ ≤ C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) ∧
      res ≤ 1 ∧
      (res = 1 ↔ IsYesInstance mode I.G I.k) := by
  obtain ⟨C_arith, hC_pos, h_arith⟩ := fpt_arith_bound
  refine ⟨600 * C_arith + 200, by omega, fun I => ?_⟩
  let _ := I.decAdj
  let oneSided := if mode = .oneSided then 1 else 0
  let s₀ := Memory.State.init I.encode
  have htm_eq : twoM I.G = 2 * I.numEdges := twoM_eq_two_mul_edgeCount I.hbip
  have hcsr0 : CSRLoaded I.G I.k s₀ := csrLoaded_init I.G I.k
  have hpow_pos : 1 ≤ I.k ^ (11 * I.k) := by
    cases hk : I.k with
    | zero => simp
    | succ m => exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  by_cases htriv : twoM I.G / 2 ≤ I.k
  · have hedg_le : I.numEdges ≤ I.k := by omega
    have hyes : IsYesInstance mode I.G I.k :=
      isYesInstance_of_edgeCount_le I.hbip mode hedg_le
    obtain ⟨hr_t, hc_t⟩ :=
      fptProg_eval_triv (oneSided := oneSided) hcsr0.1 hcsr0.2.1 hcsr0.2.2.1 hcsr0.2.2.2.1 htriv
    refine ⟨by rw [hc_t]; nlinarith, by rw [hr_t], by rw [hr_t]; exact iff_of_true rfl hyes⟩
  · have hktm : 2 * I.k < twoM I.G := by omega
    let kCap := min I.k (I.n₁ + I.n₂)
    have hcore_unfold :=
      fptProg_eval_core (oneSided := oneSided) hcsr0.1 hcsr0.2.1 hcsr0.2.2.1 hcsr0.2.2.2.1 htriv
    set n := I.n₁ + I.n₂
    set tm := twoM I.G
    set sAl1 := (Memory.spec 0).clientState s₀ (Memory.alloc (fptStage1Scratch n))
    have hsAl1_pre : ∀ a < initFrontier n tm, sAl1.mem a = s₀.mem a := fun a ha => by
      have hfr : s₀.frontier = initFrontier n tm := by
        dsimp only [s₀, n, tm]; rw [I.init_frontier_eq, I.numVerts_eq]
      exact Memory.mem_step_of_lt_frontier s₀ (.alloc _) (hfr.symm ▸ ha) (by simp)
    have hsAl1_csr : CSRLoaded I.G I.k sAl1 := csrLoaded_of_agree hcsr0 hsAl1_pre
    obtain ⟨hc_red, hred0, hred_pos, _⟩ := reduceProg_spec_and_cost I.G (kCap := kCap) hsAl1_csr
    set redRes := (Memory.spec 0).clientResult sAl1 (reduceProg ((n, tm), kCap))
    set sRed := (Memory.spec 0).clientState sAl1 (reduceProg ((n, tm), kCap))
    obtain ⟨hcore_r, hcore_c⟩ := fptCore_eval_stage1 (n₁ := I.n₁) (n₂ := I.n₂) (k := I.k)
      (tm := tm) (kCap := kCap) (oneSided := oneSided) (s := s₀)
    have hsAl1_eq : (Memory.spec 0).clientState s₀ (Memory.alloc (fptStage1Scratch (I.n₁ + I.n₂))) =
        sAl1 := rfl
    have hredRes_eq : (Memory.spec 0).clientResult sAl1 (reduceProg ((I.n₁ + I.n₂, tm), kCap)) =
        redRes := rfl
    have hsRed_eq : (Memory.spec 0).clientState sAl1 (reduceProg ((I.n₁ + I.n₂, tm), kCap)) =
        sRed := rfl
    rw [hsAl1_eq, hredRes_eq, hsRed_eq] at hcore_r hcore_c
    dsimp only
    rw [hcore_unfold.1, hcore_unfold.2, hcore_r, hcore_c]
    by_cases hrem0 : redRes.2 = 0
    · rw [ite_eq_left hrem0, memoryCost_pure, clientResult_pure]
      have hyes : IsYesInstance mode I.G I.k := by
        by_cases hn0 : n = 0
        · have hemp : IsEmpty (Fin I.n₁ ⊕ Fin I.n₂) :=
            ⟨fun x => by cases x with | inl u => have := u.2; omega | inr v => have := v.2; omega⟩
          exact isYesInstance_of_isEmpty I.hbip mode hemp I.k
        · have hri : ReduceInv I.G I.k kCap redRes.1 redRes.2 sRed := hred_pos (by omega)
          obtain ⟨hequiv, hcard, _, _, _, _⟩ := reduceInv_equiv_and_bounds I.hbip hri
          have hemp : IsEmpty (keptLeft I.G sRed ⊕ keptRight I.G sRed) := by
            by_contra hne
            rw [not_isEmpty_iff] at hne
            obtain ⟨x⟩ := hne
            have hpos : 0 < Nat.card (CIS (reducedGraph I.G sRed)) := by
              classical
              let _ : Fintype (CIS (reducedGraph I.G sRed)) := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨toCIS _ x⟩
            omega
          exact (hequiv mode).mp
            (isYesInstance_of_isEmpty
              (induceBipartite_isBipartitePartition I.hbip _ _) mode hemp I.k)
      refine ⟨?_, le_rfl, iff_of_true rfl hyes⟩
      rw [fptStage1Scratch_offset, I.numVerts_eq]
      nlinarith
    · rw [ite_eq_right hrem0]
      have hn_pos : 0 < n := by
        by_contra hn0
        have h0 := (hred0 (by omega)).1
        rw [h0] at hrem0; exact hrem0 rfl
      have hri : ReduceInv I.G I.k kCap redRes.1 redRes.2 sRed := hred_pos hn_pos
      obtain ⟨hequiv, _, _, _, _, h6k_yes⟩ := reduceInv_equiv_and_bounds I.hbip hri
      by_cases hgt : 6 * kCap < redRes.2
      · rw [ite_eq_left hgt, memoryCost_pure, clientResult_pure]
        have hno : ¬IsYesInstance mode I.G I.k := by
          intro hyes
          have hle1 : redRes.2 ≤ 6 * I.k := h6k_yes mode hyes
          have hrem_le_num : redRes.2 ≤ redRes.1 := by
            rw [hri.remCls_eq]
            exact le_trans (Finset.card_filter_le _ _) (by simp)
          have hle2 : redRes.2 ≤ n := le_trans hrem_le_num hri.part.numCls_le
          dsimp only [kCap] at hgt
          simp only [min_def] at hgt; split_ifs at hgt <;> omega
        refine ⟨?_, Nat.zero_le _, iff_of_false (by decide) hno⟩
        rw [fptStage1Scratch_offset, I.numVerts_eq]
        nlinarith
      · rw [ite_eq_right hgt]
        have hk1 : 1 ≤ I.k := by
          by_contra hk0
          have : I.k = 0 := by omega
          have : kCap = 0 := by dsimp [kCap]; omega
          omega
        have hrem_le : redRes.2 ≤ 6 * I.k := by
          have : kCap ≤ I.k := Nat.min_le_left _ _
          omega
        have hok : redRes.1 ≤ n ∧ redRes.2 ≤ 6 * I.k ∧ 1 ≤ I.k ∧ 2 * I.k < tm :=
          ⟨hri.part.numCls_le, hrem_le, hk1, hktm⟩
        rw [ite_eq_left hok]
        set fb := cisTop n tm
        set sAl2 := (Memory.spec 0).clientState sRed (Memory.alloc (fptStage2Scratch redRes.2 I.k))
        have hsAl2_pre : ∀ a < fb, sAl2.mem a = sRed.mem a := fun a ha => by
          have hfr1 : sAl1.frontier = fb := by
            change s₀.frontier + fptStage1Scratch n = cisTop n tm
            dsimp only [s₀, n, tm]
            rw [I.init_frontier_eq, I.numVerts_eq, fptStage1Scratch_offset, cisTop_offset]
          have hfr2 : sRed.frontier = fb :=
            (clientState_frontier_reduceProg _ sAl1).trans hfr1
          exact Memory.mem_step_of_lt_frontier sRed (.alloc _) (hfr2.symm ▸ ha) (by simp)
        have hri_al2 : ReduceInv I.G I.k kCap redRes.1 redRes.2 sAl2 := by
          have hpa : PartInv I.G I.k n redRes.1 sAl2 :=
            partInv_of_agree hri.part fun a ha => hsAl2_pre a (by
              dsimp only [fb, n, tm]; rw [touchedBase_offset] at ha; rw [cisTop_offset]; omega)
          refine ⟨hpa, fun c hc => ?_, fun v => ?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
          · rw [hsAl2_pre _ (by
              have := hri.part.numCls_le; dsimp only [fb, n, tm]
              rw [keepClsBase_offset, cisTop_offset]; omega)]
            exact hri.keepCls_val c hc
          · have hcv : sAl2.mem (clsBase (I.n₁ + I.n₂) (twoM I.G) + v.1) =
                sRed.mem (clsBase (I.n₁ + I.n₂) (twoM I.G) + v.1) :=
              hsAl2_pre _ (by
                have := v.2; dsimp only [fb, n, tm]; rw [clsBase_offset, cisTop_offset]; omega)
            rw [hcv, hsAl2_pre _ (by
              have := hri.part.numCls_le; have := (hri.part.pos_mem_interval v.1 v.2).1
              dsimp only [fb, n, tm]; rw [keepClsBase_offset, cisTop_offset]; omega)]
            exact hri.keepCls_iff v
          · rw [hri.remCls_eq]; congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hsAl2_pre _ (by
              have := hri.part.numCls_le; have := c.2
              dsimp only [fb, n, tm]; rw [keepClsBase_offset, cisTop_offset]; omega)]
          · rw [hsAl2_pre _ (by
              dsimp only [fb, n, tm]; rw [keepVtxBase_offset, cisTop_offset]; omega)]
            exact hri.keepVtx_val v hv
          · have hcv : sAl2.mem (clsBase (I.n₁ + I.n₂) (twoM I.G) + v) =
                sRed.mem (clsBase (I.n₁ + I.n₂) (twoM I.G) + v) :=
              hsAl2_pre _ (by dsimp only [fb, n, tm]; rw [clsBase_offset, cisTop_offset]; omega)
            rw [hcv,
              hsAl2_pre _ (by
                dsimp only [fb, n, tm]; rw [keepVtxBase_offset, cisTop_offset]; omega),
              hsAl2_pre _ (by
                have := hri.part.numCls_le; have := (hri.part.pos_mem_interval v hv).1
                dsimp only [fb, n, tm]; rw [keepClsBase_offset, cisTop_offset]; omega),
              hsAl2_pre _ (by dsimp only [fb, n, tm]; rw [posBase_offset, cisTop_offset]; omega),
              hsAl2_pre _ (by
                have := hri.part.numCls_le; have := (hri.part.pos_mem_interval v hv).1
                dsimp only [fb, n, tm]; rw [startBase_offset, cisTop_offset]; omega),
              hsAl2_pre _ (by
                have := hri.part.numCls_le; have := (hri.part.pos_mem_interval v hv).1
                dsimp only [fb, n, tm]; rw [endBase_offset, cisTop_offset]; omega)]
            exact hri.keepVtx_iff v hv
        obtain ⟨hc_tab, hfr_tab, htab_eq⟩ := buildCisTable_loop_spec hri_al2
        set sTab := (Memory.spec 0).clientState sAl2
          (iterate buildCisTableStep (((I.n₁, I.n₂), (tm, I.k)), redRes.2) redRes.1 (0, 0))
        set sFill := (Memory.spec 0).clientState sTab
          (fillRange ((qAdjBase fb redRes.2 I.k, 0), redRes.2 * redRes.2))
        have hsFill := fillRange_spec (qAdjBase fb redRes.2 I.k) 0 (redRes.2 * redRes.2) sTab
        have hc_fill :=
          memoryCost_fillRange_le ((qAdjBase fb redRes.2 I.k, 0), redRes.2 * redRes.2) sTab
        have hfill_pre : ∀ a < newIdBase n tm, sFill.mem a = sAl2.mem a := fun a ha =>
          (hsFill.2 a (Or.inl (by
            dsimp only [fb]; rw [newIdBase_offset] at ha
            rw [qAdjBase_offset, cisTop_offset]; omega))).trans
            (hfr_tab a (Or.inl ha))
        have hfill_new : ∀ r : Fin redRes.2,
            let c := (keptClsList (numCls :=
              redRes.1) I.G sAl2)[r.1]'(by rw [length_keptClsList hri_al2]; exact r.2)
            sFill.mem (newIdBase n tm + c.1) = r.1 := fun r => by
          dsimp only
          rw [hsFill.2 _ (Or.inl (by
            have := hri_al2.part.numCls_le
            have := ((keptClsList (numCls :=
              redRes.1) I.G sAl2)[r.1]'(by rw [length_keptClsList hri_al2]; exact r.2)).2
            dsimp only [fb]; rw [newIdBase_offset, qAdjBase_offset, cisTop_offset]; omega))]
          exact (htab_eq r).1
        have hfill_zero : ∀ a, qAdjBase fb redRes.2 I.k ≤ a →
            a < qAdjBase fb redRes.2 I.k + redRes.2 * redRes.2 → sFill.mem a = 0 :=
              fun a ha1 ha2 => by
          have := hsFill.1 (a - qAdjBase fb redRes.2 I.k) (by omega)
          rwa [Nat.add_sub_of_le ha1] at this
        obtain ⟨hc_qadj, hlo_qadj, hqadj_eq⟩ :=
          buildQAdj_loop_spec hri_al2 hfill_pre hfill_new hfill_zero
        set sQAdj := (Memory.spec 0).clientState sFill
          (iterate buildQAdjClassStep ((n, tm), (redRes.2, I.k)) redRes.1 0)
        have hside_qadj : ∀ r : Fin redRes.2,
            let c := (keptClsList (numCls :=
              redRes.1) I.G sAl2)[r.1]'(by rw [length_keptClsList hri_al2]; exact r.2)
            sQAdj.mem (cisSideBase fb + r.1) =
              if (repOfClass hri_al2.part c.2).1 < I.n₁ then 1 else 0 := fun r => by
          dsimp only
          rw [hlo_qadj _ (by
              have := r.2; dsimp only [fb, n, tm]; rw [cisSideBase_offset, qAdjBase_offset]; omega),
            hsFill.2 _ (Or.inl (by have := r.2; rw [cisSideBase_offset, qAdjBase_offset]; omega))]
          exact (htab_eq r).2.1
        have hwt_qadj : ∀ r : Fin redRes.2,
            let c := (keptClsList (numCls :=
              redRes.1) I.G sAl2)[r.1]'(by rw [length_keptClsList hri_al2]; exact r.2)
            sQAdj.mem (cisWeightBase fb redRes.2 + r.1) =
              min (sAl2.mem (endBase n tm + c.1) - sAl2.mem (startBase n tm + c.1)) (I.k + 1) :=
                fun r => by
          dsimp only
          rw [hlo_qadj _ (by
              have := r.2; dsimp only [fb, n, tm]
              rw [cisWeightBase_offset, qAdjBase_offset]; omega),
            hsFill.2 _ (Or.inl (by
              have := r.2; rw [cisWeightBase_offset, qAdjBase_offset]; omega))]
          exact (htab_eq r).2.2
        obtain ⟨Q, hQ_loaded, hQ_iff⟩ :=
          stage2_quotient_bridge I.hbip hri_al2 hside_qadj hwt_qadj hqadj_eq
        obtain ⟨hc_search, hres_le, hres_iff⟩ :=
          outerSearchProg_spec_and_cost mode hk1 (by omega) hrem_le hQ_loaded
        have hsAl2_def : (Memory.spec 0).clientState sRed
            (Memory.alloc (fptStage2Scratch redRes.2 I.k)) = sAl2 := rfl
        have hsTab_def : (Memory.spec 0).clientState sAl2
            (iterate buildCisTableStep (((I.n₁, I.n₂), (tm, I.k)), redRes.2) redRes.1 (0, 0)) =
            sTab := rfl
        have hsFill_def : (Memory.spec 0).clientState sTab
            (fillRange ((qAdjBase fb redRes.2 I.k, 0), redRes.2 * redRes.2)) = sFill := rfl
        have hsQAdj_def : (Memory.spec 0).clientState sFill
            (iterate buildQAdjClassStep ((n, tm), (redRes.2, I.k)) redRes.1 0) = sQAdj := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [memoryCost_bind', memoryCost_alloc, hsAl2_def, memoryCost_bind', hsTab_def,
            memoryCost_bind', hsFill_def, memoryCost_bind', hsQAdj_def]
          have ha_k := h_arith I.k
          have hB1 : 1 ≤ (2 * I.k + 1) ^ (6 * I.k) := Nat.one_le_pow _ _ (by omega)
          have hB2 : 1 ≤ (2 * I.k ^ 2 + 1) ^ (2 * I.k) := Nat.one_le_pow _ _ (by omega)
          have hcub_le : (I.k + 1) ^ 3 ≤ C_arith * I.k ^ (11 * I.k) := by
            calc (I.k + 1) ^ 3
                = 1 * 1 * (I.k + 1) ^ 3 := by ring
              _ ≤ (2 * I.k + 1) ^ (6 * I.k) * (2 * I.k ^ 2 + 1) ^ (2 * I.k) * (I.k + 1) ^ 3 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hB1 hB2)
              _ ≤ C_arith * I.k ^ (11 * I.k) := ha_k
          have hsearch_le : memoryCost (outerSearchProg (((fb, redRes.2), I.k), oneSided)) sQAdj ≤
              450 * (C_arith * I.k ^ (11 * I.k)) :=
            le_trans hc_search (by
              have := Nat.mul_le_mul_left 450 ha_k
              simpa [Nat.mul_assoc] using this)
          obtain ⟨hsc2_le, hq2_le⟩ := fptStage2Scratch_le_cube hrem_le
          have hfill_le : memoryCost
              (fillRange ((qAdjBase fb redRes.2 I.k, 0), redRes.2 * redRes.2)) sTab ≤
              36 * (I.k + 1) ^ 3 := le_trans hc_fill hq2_le
          have hnum_le : redRes.1 ≤ n := hri.part.numCls_le
          have htot_k : 450 * (C_arith * I.k ^ (11 * I.k)) +
              (74 * (I.k + 1) ^ 3 + 36 * (I.k + 1) ^ 3) ≤
              600 * (C_arith * I.k ^ (11 * I.k)) := by omega
          have htot_C : 600 * (C_arith * I.k ^ (11 * I.k)) +
              200 * (I.numVerts + I.numEdges + 1) ≤
              (600 * C_arith + 200) * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) := by
            have h1 : 600 * (C_arith * I.k ^ (11 * I.k)) ≤
                (600 * C_arith) * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
            have h2 : 200 * (I.numVerts + I.numEdges + 1) ≤
                200 * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]; omega
          rw [fptStage1Scratch_offset, I.numVerts_eq] at *
          dsimp only [n, tm] at *
          omega
        · rw [clientResult_bind, hsAl2_def, clientResult_bind, hsTab_def,
            clientResult_bind, hsFill_def, clientResult_bind, hsQAdj_def]
          exact hres_le
        · rw [clientResult_bind, hsAl2_def, clientResult_bind, hsTab_def,
            clientResult_bind, hsFill_def, clientResult_bind, hsQAdj_def]
          exact hres_iff.trans (hQ_iff mode).symm

/-! ### Theorem 2 (`main.tex:626-674`) on the Word-RAM -/

/-- Yes-instance set on `BipartiteInstance` for split mode `mode`. -/
@[expose] def BipartiteInstance.Yes (mode : SplitMode) : Set BipartiteInstance :=
  {I | IsYesInstance mode I.G I.k}

/-- **Theorem 2 (`main.tex:626-628`)**: for each problem variant `mode ∈ {.twoSided, .oneSided}`
(BEVS / BEOVS), there is a single uniform Word-RAM program over `Basis.exact` deciding
`IsYesInstance mode I.G I.k` in `O(k^(11k) + n + m)` instructions at every fitting word width
`w ≥ logWidth 3 I.size`. -/
theorem thm_fpt_wordRAM (mode : SplitMode) :
    ∃ (r C : ℕ) (prog : Program .exact r), 0 < C ∧
      prog.DecidesInTime (fun _ => BipartiteInstance.encode)
        (BipartiteInstance.Yes mode)
        (fun I _ => C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1))
        (fun I w => logWidth 3 I.size ≤ w) ∧
      InputAdmissible (fun _ => BipartiteInstance.encode)
        (fun I w => logWidth 3 I.size ≤ w) := by
  let oneSided := if mode = .oneSided then 1 else 0
  have ho : oneSided ≤ 1 := by dsimp only [oneSided]; split_ifs <;> omega
  obtain ⟨r, C₀, pc, prog, frontier, _, hprog⟩ :=
    (fptProg_realizes oneSided ho).exists_standard_init_program_state_from_words 0
  obtain ⟨C₁, hC₁, hspec⟩ := fptProg_spec_and_cost mode
  refine ⟨r, (C₀ + 1) * (C₁ + 2), prog, by positivity, ?_,
    inputAdmissible_of_widthIndependent BipartiteInstance.encode _⟩
  intro I w hw hin
  let _ := I.decAdj
  have htm_eq : twoM I.G = 2 * I.numEdges := twoM_eq_two_mul_edgeCount I.hbip
  have hfit_ws : Fits w (fptWorkspace (I.n₁ + I.n₂) (twoM I.G)) := by
    have hlt := fptWorkspace_lt_cube (I.n₁ + I.n₂) (twoM I.G)
    have hsize : 5 + (I.n₁ + I.n₂) + twoM I.G = I.size := by
      rw [I.size_eq, I.numVerts_eq]; omega
    rw [hsize] at hlt
    exact (fits_of_lt_pow hlt).mono hw
  have hlen_fit : Fits w (I.encode.length + 1) := by
    rw [I.length_encode]
    exact hfit_ws.of_le (by
      rw [I.size_eq, I.numVerts_eq, fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]
      omega)
  have hk_fit : Fits w I.k := hin.2 I.k I.k_mem_encode
  have hcsr0 := csrLoaded_init I.G I.k
  have hsafe : (Memory.State.init I.encode).frontier =
        initFrontier ((Memory.State.init I.encode).mem 1 + (Memory.State.init I.encode).mem 2)
          ((Memory.State.init I.encode).mem 4) ∧
      Fits w (fptWorkspace
        ((Memory.State.init I.encode).mem 1 + (Memory.State.init I.encode).mem 2)
        ((Memory.State.init I.encode).mem 4)) := by
    have h1 : (Memory.State.init I.encode).mem 1 = I.n₁ := by rw [I.encode_eq]; exact hcsr0.1
    have h2 : (Memory.State.init I.encode).mem 2 = I.n₂ := by rw [I.encode_eq]; exact hcsr0.2.1
    have h4 : (Memory.State.init I.encode).mem 4 = twoM I.G := by
      rw [I.encode_eq]; exact hcsr0.2.2.2.1
    rw [h1, h2, h4]
    exact ⟨by rw [I.init_frontier_eq, I.numVerts_eq], hfit_ws⟩
  have hv := validHistory_fptProg (G := I.G) (oneSided := oneSided) hfit_ws hk_fit
  obtain ⟨y, steps, hruns, hhalt, _, _, hbound⟩ :=
    hprog w () I.encode (fun j => Fin.elim0 j) (Nat.zero_le _) hlen_fit hin hsafe hv
  rw [clientResult_width w (fptProg oneSided ())] at hhalt
  obtain ⟨hmc, hres_le, hres_iff⟩ := hspec I
  set ans := (Memory.spec 0).clientResult (Memory.State.init I.encode) (fptProg oneSided ())
  have hword_eq : WordEncoding.encode (α := ℕ) ans 0 = ans := rfl
  rw [hword_eq] at hhalt
  have hexec : Executes w prog (.init I.encode) ans (steps + 1) :=
    ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩
  have hsteps : steps + 1 ≤
      (C₀ + 1) * (C₁ + 2) * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) := by
    change memoryCost (fptProg oneSided ()) (Memory.State.init I.encode) ≤ _ at hmc
    have hterm_pos : 1 ≤ I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1 := by omega
    calc steps + 1
        ≤ C₀ * (memoryCost (fptProg oneSided ()) (Memory.State.init I.encode) + 0 + 1) + 1 :=
          hbound
      _ ≤ C₀ * (C₁ * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ (C₀ + 1) * (C₁ + 2) * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1) := by nlinarith
  exact ⟨ans, steps + 1, hexec, hsteps, hres_le, hres_iff⟩

/-- Uniform Word-RAM FPT decision certificate for **BEVS** (`main.tex:626-628`). -/
theorem uniformDecidableInTime_bevs :
    ∃ C : ℕ, 0 < C ∧
      UniformDecidableInTime .exact (BipartiteInstance.Yes .twoSided)
        (fun _ => BipartiteInstance.encode)
        (fun I _ => C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1))
        (fun I w => logWidth 3 I.size ≤ w) := by
  obtain ⟨r, C, prog, hC, hdec, hadm⟩ := thm_fpt_wordRAM .twoSided
  exact ⟨C, hC, r, prog, hdec, hadm⟩

/-- Uniform Word-RAM FPT decision certificate for **BEOVS** (`main.tex:626-628`). -/
theorem uniformDecidableInTime_beovs :
    ∃ C : ℕ, 0 < C ∧
      UniformDecidableInTime .exact (BipartiteInstance.Yes .oneSided)
        (fun _ => BipartiteInstance.encode)
        (fun I _ => C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1))
        (fun I w => logWidth 3 I.size ≤ w) := by
  obtain ⟨r, C, prog, hC, hdec, hadm⟩ := thm_fpt_wordRAM .oneSided
  exact ⟨C, hC, r, prog, hdec, hadm⟩

/-- Transdichotomous log-word uniform FPT certificate (`UniformDecidableInTimeLogWord`) for
**BEVS** (`main.tex:626-628`). -/
theorem uniformDecidableInTimeLogWord_bevs :
    ∃ C : ℕ, 0 < C ∧
      UniformDecidableInTimeLogWord .exact (BipartiteInstance.Yes .twoSided)
        (fun _ => BipartiteInstance.encode)
        BipartiteInstance.size
        (fun I _ => C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1)) := by
  obtain ⟨C, hC, hud⟩ := uniformDecidableInTime_bevs
  exact ⟨C, hC, 3, by decide, hud⟩

/-- Transdichotomous log-word uniform FPT certificate (`UniformDecidableInTimeLogWord`) for
**BEOVS** (`main.tex:626-628`). -/
theorem uniformDecidableInTimeLogWord_beovs :
    ∃ C : ℕ, 0 < C ∧
      UniformDecidableInTimeLogWord .exact (BipartiteInstance.Yes .oneSided)
        (fun _ => BipartiteInstance.encode)
        BipartiteInstance.size
        (fun I _ => C * (I.k ^ (11 * I.k) + I.numVerts + I.numEdges + 1)) := by
  obtain ⟨C, hC, hud⟩ := uniformDecidableInTime_beovs
  exact ⟨C, hC, 3, by decide, hud⟩

end Papers.arxiv_2505_05213
