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

public import Papers.arxiv_2505_05213.WordRAM.ReduceSpec
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Bridge from `ReduceInv` to `Kernel.lean` (`arXiv:2505.05213`)

This module connects the Word-RAM postcondition `ReduceInv` produced by `reduceProg` to the
combinatorial safeness and size-bound theorems in `Kernel.lean`:

* `keptLeft`, `keptRight`, `reducedGraph`: induced bipartite graph on vertices with `keepVtx = 1`.
* `isYesInstance_of_sumEquiv`: bipartite graph isomorphism preserves `IsYesInstance mode`.
* `reduceInv_equiv_and_bounds`: proves that `reducedGraph G s` is equivalent to `(G, k)` for both
  BEVS and BEOVS, has `remCls` CISs each surviving Reduction rule 1 and of size `≤ k + 1`, has
  `≤ remCls * (k + 1)` vertices, and satisfies `remCls ≤ 6 * k` on every yes-instance.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Left vertices surviving Reduction rules 1 & 2 according to `keepVtx` in `s`. -/
@[expose] def keptLeft {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : Set (Fin n₁) :=
  {u : Fin n₁ | s.mem (keepVtxBase (n₁ + n₂) (twoM G) + u.1) = 1}

/-- Right vertices surviving Reduction rules 1 & 2 according to `keepVtx` in `s`. -/
@[expose] def keptRight {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : Set (Fin n₂) :=
  {v : Fin n₂ | s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + v.1)) = 1}

/-- Membership characterization for `keptLeft G s`. -/
theorem mem_keptLeft_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) (u : Fin n₁) :
    u ∈ keptLeft G s ↔ s.mem (keepVtxBase (n₁ + n₂) (twoM G) + u.1) = 1 := Iff.rfl

/-- Membership characterization for `keptRight G s`. -/
theorem mem_keptRight_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) (v : Fin n₂) :
    v ∈ keptRight G s ↔ s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + v.1)) = 1 := Iff.rfl

/-- Induced reduced bipartite graph selected by `keepVtx` after `reduceProg`. -/
@[expose] def reducedGraph {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (s : Memory.State) : SimpleGraph (keptLeft G s ⊕ keptRight G s) :=
  induceBipartite G (keptLeft G s) (keptRight G s)

private theorem isYesInstance_of_sumEquiv_mp {A₁ A₂ B₁ B₂ : Type*} [Finite A₁] [Finite A₂]
    [Finite B₁] [Finite B₂] {mode : SplitMode}
    {GA : SimpleGraph (A₁ ⊕ A₂)} {GB : SimpleGraph (B₁ ⊕ B₂)}
    (hbA : IsBipartitePartition GA) (hbB : IsBipartitePartition GB)
    (f₁ : A₁ ≃ B₁) (f₂ : A₂ ≃ B₂)
    (hf : ∀ u v, GA.Adj (.inl u) (.inr v) ↔ GB.Adj (.inl (f₁ u)) (.inr (f₂ v)))
    {k : ℕ} (hyes : IsYesInstance mode GA k) : IsYesInstance mode GB k := by
  classical
  let _ : Fintype A₁ := Fintype.ofFinite A₁
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  let _ : Fintype B₁ := Fintype.ofFinite B₁
  let _ : Fintype B₂ := Fintype.ofFinite B₂
  obtain ⟨ι, hfin, _, A, hmode, hcost⟩ := exists_assign_of_yes hbA hyes
  let B : BicliqueAssign B₁ B₂ ι :=
    { leftSets := fun u => A.leftSets (f₁.symm u)
      rightSets := fun v => A.rightSets (f₂.symm v)
      left_nonempty := fun u => A.left_nonempty (f₁.symm u)
      right_nonempty := fun v => A.right_nonempty (f₂.symm v) }
  have hmodeB : B.RespectsMode mode := fun hm v => hmode hm (f₂.symm v)
  have hcostB : assignCost GB B = assignCost GA A := by
    have hsL : splitCostLeft B = splitCostLeft A :=
      Equiv.sum_comp f₁.symm fun u => (A.leftSets u).card - 1
    have hsR : splitCostRight B = splitCostRight A :=
      Equiv.sum_comp f₂.symm fun v => (A.rightSets v).card - 1
    have he : edgeCost GB B = edgeCost GA A := by
      rw [edgeCost_eq_sum, edgeCost_eq_sum]
      rw [← Equiv.sum_comp f₁.symm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp f₂.symm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hne : needsEdgeEdit GB B u v ↔ needsEdgeEdit GA A (f₁.symm u) (f₂.symm v) := by
        simp only [needsEdgeEdit_iff, B]
        have ha := hf (f₁.symm u) (f₂.symm v)
        simp only [Equiv.apply_symm_apply] at ha
        rw [ha]
      by_cases h : needsEdgeEdit GB B u v
      · rw [ite_eq_left h, ite_eq_left (hne.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hne.mpr h)]
    rw [assignCost_eq_add, assignCost_eq_add, hsL, hsR, he]
  exact (isYesInstance_iff_exists_assign hbB k).mpr
    ⟨ι, hfin, inferInstance, B, hmodeB, hcostB ▸ hcost⟩

/-- Bipartite graph isomorphism preserves `IsYesInstance mode`. -/
theorem isYesInstance_of_sumEquiv {V₁ V₂ W₁ W₂ : Type*} [Finite V₁] [Finite V₂]
    [Finite W₁] [Finite W₂] {mode : SplitMode}
    {G : SimpleGraph (V₁ ⊕ V₂)} {H : SimpleGraph (W₁ ⊕ W₂)}
    (hbipG : IsBipartitePartition G) (hbipH : IsBipartitePartition H)
    (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)
    (hadj : ∀ u v, G.Adj (.inl u) (.inr v) ↔ H.Adj (.inl (e₁ u)) (.inr (e₂ v))) (k : ℕ) :
    IsYesInstance mode G k ↔ IsYesInstance mode H k :=
  ⟨isYesInstance_of_sumEquiv_mp hbipG hbipH e₁ e₂ hadj,
    isYesInstance_of_sumEquiv_mp hbipH hbipG e₁.symm e₂.symm (fun u v => by
      have := hadj (e₁.symm u) (e₂.symm v)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm)⟩

/-- **Combinatorial Bridge for `ReduceInv`**: when `kCap = min k (n₁ + n₂)`, `reducedGraph G s` is
equivalent to `(G, k)` for both BEVS and BEOVS, has exactly `remCls` CISs each surviving Reduction
rule 1 and of size `≤ k + 1`, has `≤ remCls * (k + 1)` vertices, and if `(G, k)` is a yes-instance
then `remCls ≤ 6 * k`. -/
theorem reduceInv_equiv_and_bounds {n₁ n₂ k numCls remCls : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    (hbip : IsBipartitePartition G) {s : Memory.State}
    (hred : ReduceInv G k (min k (n₁ + n₂)) numCls remCls s) :
    (∀ mode, IsYesInstance mode (reducedGraph G s) k ↔ IsYesInstance mode G k) ∧
    Nat.card (CIS (reducedGraph G s)) = remCls ∧
    (∀ c : CIS (reducedGraph G s), survivesRule1 (reducedGraph G s) c) ∧
    (∀ c : CIS (reducedGraph G s), Nat.card c.carrier ≤ k + 1) ∧
    Nat.card (keptLeft G s ⊕ keptRight G s) ≤ remCls * (k + 1) ∧
    (∀ mode, IsYesInstance mode G k → remCls ≤ 6 * k) := by
  classical
  have hsubL : keptLeft G s ⊆ rule1Left G := fun u hu => by
    have hkv := (hred.keepVtx_iff u.1 (by omega)).mp hu
    have hto : toSum (⟨u.1, by omega⟩ : Fin (n₁ + n₂)) = .inl u := toSum_mk_inl u
    have hs := (hred.keepCls_iff ⟨u.1, by omega⟩).mp hkv.1
    rwa [hto] at hs
  have hsubR : keptRight G s ⊆ rule1Right G := fun v hv => by
    have hkv := (hred.keepVtx_iff (n₁ + v.1) (by omega)).mp hv
    have hto : toSum (⟨n₁ + v.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v := toSum_mk_inr v
    have hs := (hred.keepCls_iff ⟨n₁ + v.1, by omega⟩).mp hkv.1
    rwa [hto] at hs
  let S₁' : Set (rule1Left G) := {u | u.1 ∈ keptLeft G s}
  let S₂' : Set (rule1Right G) := {v | v.1 ∈ keptRight G s}
  let H := induceBipartite (rule1Graph G) S₁' S₂'
  let e₁ : keptLeft G s ≃ S₁' :=
    ⟨fun u => ⟨⟨u.1, hsubL u.2⟩, u.2⟩, fun u => ⟨u.1.1, u.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ : keptRight G s ≃ S₂' :=
    ⟨fun v => ⟨⟨v.1, hsubR v.2⟩, v.2⟩, fun v => ⟨v.1.1, v.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hmin_eq : ∀ c < numCls,
      min (s.mem (endBase (n₁ + n₂) (twoM G) + c) - s.mem (startBase (n₁ + n₂) (twoM G) + c))
        (min k (n₁ + n₂) + 1) =
      min (s.mem (endBase (n₁ + n₂) (twoM G) + c) - s.mem (startBase (n₁ + n₂) (twoM G) + c))
        (k + 1) := fun c hc => by
    have := hred.part.interval_bounds c hc; omega
  have hkept_class : ∀ (c : ℕ) (hc : c < numCls)
      (hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1),
      let st := s.mem (startBase (n₁ + n₂) (twoM G) + c)
      let en := s.mem (endBase (n₁ + n₂) (twoM G) + c)
      ∀ i, st ≤ i → i < st + min (en - st) (k + 1) →
        s.mem (keepVtxBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = 1 := by
    intro c hc hkeep st en i hlo hhi
    have hbd := hred.part.interval_bounds c hc
    have hi_n : i < n₁ + n₂ := by omega
    have hv_lt := hred.part.perm_lt i hi_n
    have hcl := hred.part.cls_of_interval c hc i hlo (by omega)
    have hpos := hred.part.pos_perm i hi_n
    rw [hred.keepVtx_iff _ hv_lt, hcl, hpos, hmin_eq c hc]
    exact ⟨hkeep, hhi⟩
  have hside_L : ∀ (u : rule1Left G) (j : Fin (n₁ + n₂)),
      s.mem (clsBase (n₁ + n₂) (twoM G) + j.1) =
        s.mem (clsBase (n₁ + n₂) (twoM G) + u.1.1) → j.1 < n₁ := by
    intro u j hcl
    have hcis : toCIS G (toSum j) = toCIS G (.inl u.1) := by
      have h1 := (partInv_cls_eq_iff_toCIS hred.part j ⟨u.1.1, by omega⟩).mp hcl
      rwa [toSum_mk_inl u.1] at h1
    have hni : ∃ c', (cisQuotient G).Adj (toCIS G (.inl u.1)) c' := by
      by_contra hno; push Not at hno; exact u.2.1 hno
    rcases (toCIS G (.inl u.1)).side_const_of_nonisolated hbip hni with hL | hR
    · exact (toSum_isLeft_iff j).mp (hL (toSum j) hcis)
    · have := hR (.inl u.1) rfl; simp at this
  have hside_R : ∀ (v : rule1Right G) (j : Fin (n₁ + n₂)),
      s.mem (clsBase (n₁ + n₂) (twoM G) + j.1) =
        s.mem (clsBase (n₁ + n₂) (twoM G) + (n₁ + v.1.1)) → n₁ ≤ j.1 := by
    intro v j hcl
    have hcis : toCIS G (toSum j) = toCIS G (.inr v.1) := by
      have h1 := (partInv_cls_eq_iff_toCIS hred.part j ⟨n₁ + v.1.1, by omega⟩).mp hcl
      rwa [toSum_mk_inr v.1] at h1
    have hni : ∃ c', (cisQuotient G).Adj (toCIS G (.inr v.1)) c' := by
      by_contra hno; push Not at hno; exact v.2.1 hno
    rcases (toCIS G (.inr v.1)).side_const_of_nonisolated hbip hni with hL | hR
    · have := hL (.inr v.1) rfl; simp at this
    · have hjR := hR (toSum j) hcis
      by_contra hlt
      have hlt' : j.1 < n₁ := by omega
      rw [toSum_of_lt j hlt'] at hjR; simp at hjR
  have hL_trunc : ∀ u : rule1Left G, u ∈ S₁' ∨
      k + 1 ≤ Nat.card {u' : S₁' //
        (rule1Graph G).neighborSet (.inl u'.1) = (rule1Graph G).neighborSet (.inl u)} := by
    intro u
    by_cases hu : u ∈ S₁'
    · exact Or.inl hu
    · refine Or.inr ?_
      set c := s.mem (clsBase (n₁ + n₂) (twoM G) + u.1.1)
      have hc : c < numCls := (hred.part.pos_mem_interval u.1.1 (by omega)).1
      have hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := by
        have hto : toSum (⟨u.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inl u.1 := toSum_mk_inl u.1
        exact (hred.keepCls_iff ⟨u.1.1, by omega⟩).mpr (by rw [hto]; exact u.2)
      set st := s.mem (startBase (n₁ + n₂) (twoM G) + c)
      set en := s.mem (endBase (n₁ + n₂) (twoM G) + c)
      have hbd := hred.part.interval_bounds c hc
      have hu_pos := hred.part.pos_mem_interval u.1.1 (by omega)
      have hbig : k + 1 ≤ en - st := by
        by_contra hlt
        have hkv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + u.1.1) = 1 := by
          rw [hred.keepVtx_iff u.1.1 (by omega), hmin_eq c hc]
          refine ⟨hkeep, ?_⟩
          dsimp only [c, st, en] at hbd hlt ⊢
          omega
        exact hu hkv
      let g : Fin (k + 1) → {u' : S₁' //
          (rule1Graph G).neighborSet (.inl u'.1) = (rule1Graph G).neighborSet (.inl u)} := fun j =>
        let idx := st + j.1
        have hidx_n : idx < n₁ + n₂ := by omega
        let w := s.mem (permBase (n₁ + n₂) (twoM G) + idx)
        have hw_n : w < n₁ + n₂ := hred.part.perm_lt idx hidx_n
        have hw_cls : s.mem (clsBase (n₁ + n₂) (twoM G) + w) = c :=
          hred.part.cls_of_interval c hc idx (by omega) (by omega)
        have hw_L : w < n₁ := hside_L u ⟨w, hw_n⟩ hw_cls
        have hw_kv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + w) = 1 :=
          hkept_class c hc hkeep idx (by omega) (by omega)
        have hnb : (rule1Graph G).neighborSet (.inl ⟨⟨w, hw_L⟩, hsubL hw_kv⟩) =
            (rule1Graph G).neighborSet (.inl u) := by
          rw [rule1Graph_neighborSet_eq_iff hbip]
          simp only [Sum.map_inl]
          have hcis := (partInv_cls_eq_iff_toCIS hred.part ⟨w, hw_n⟩ ⟨u.1.1, by omega⟩).mp hw_cls
          rw [toCIS_eq_iff, toSum_of_lt _ hw_L, toSum_mk_inl u.1] at hcis
          exact hcis
        ⟨⟨⟨⟨w, hw_L⟩, hsubL hw_kv⟩, hw_kv⟩, hnb⟩
      have hinj : Function.Injective g := fun a b hab => by
        have hval : s.mem (permBase (n₁ + n₂) (twoM G) + (st + a.1)) =
            s.mem (permBase (n₁ + n₂) (twoM G) + (st + b.1)) :=
          congrArg (fun z => z.1.1.1.1) hab
        have hpos := congrArg (fun z => s.mem (posBase (n₁ + n₂) (twoM G) + z)) hval
        rw [hred.part.pos_perm (st + a.1) (by omega), hred.part.pos_perm (st + b.1) (by omega)]
          at hpos
        exact Fin.ext (by omega)
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective g hinj
  have hR_trunc : ∀ v : rule1Right G, v ∈ S₂' ∨
      k + 1 ≤ Nat.card {v' : S₂' //
        (rule1Graph G).neighborSet (.inr v'.1) = (rule1Graph G).neighborSet (.inr v)} := by
    intro v
    by_cases hv : v ∈ S₂'
    · exact Or.inl hv
    · refine Or.inr ?_
      set c := s.mem (clsBase (n₁ + n₂) (twoM G) + (n₁ + v.1.1))
      have hc : c < numCls := (hred.part.pos_mem_interval (n₁ + v.1.1) (by omega)).1
      have hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := by
        have hto : toSum (⟨n₁ + v.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v.1 := toSum_mk_inr v.1
        exact (hred.keepCls_iff ⟨n₁ + v.1.1, by omega⟩).mpr (by rw [hto]; exact v.2)
      set st := s.mem (startBase (n₁ + n₂) (twoM G) + c)
      set en := s.mem (endBase (n₁ + n₂) (twoM G) + c)
      have hbd := hred.part.interval_bounds c hc
      have hv_pos := hred.part.pos_mem_interval (n₁ + v.1.1) (by omega)
      have hbig : k + 1 ≤ en - st := by
        by_contra hlt
        have hkv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + v.1.1)) = 1 := by
          rw [hred.keepVtx_iff (n₁ + v.1.1) (by omega), hmin_eq c hc]
          refine ⟨hkeep, ?_⟩
          dsimp only [c, st, en] at hbd hlt ⊢
          omega
        exact hv hkv
      let g : Fin (k + 1) → {v' : S₂' //
          (rule1Graph G).neighborSet (.inr v'.1) = (rule1Graph G).neighborSet (.inr v)} := fun j =>
        let idx := st + j.1
        have hidx_n : idx < n₁ + n₂ := by omega
        let w := s.mem (permBase (n₁ + n₂) (twoM G) + idx)
        have hw_n : w < n₁ + n₂ := hred.part.perm_lt idx hidx_n
        have hw_cls : s.mem (clsBase (n₁ + n₂) (twoM G) + w) = c :=
          hred.part.cls_of_interval c hc idx (by omega) (by omega)
        have hw_R : n₁ ≤ w := hside_R v ⟨w, hw_n⟩ hw_cls
        have hw_kv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + (w - n₁))) = 1 := by
          rw [Nat.add_sub_of_le hw_R]
          exact hkept_class c hc hkeep idx (by omega) (by omega)
        have hnb : (rule1Graph G).neighborSet (.inr ⟨⟨w - n₁, by omega⟩, hsubR hw_kv⟩) =
            (rule1Graph G).neighborSet (.inr v) := by
          rw [rule1Graph_neighborSet_eq_iff hbip]
          simp only [Sum.map_inr]
          have hcis := (partInv_cls_eq_iff_toCIS hred.part ⟨w, hw_n⟩ ⟨n₁ + v.1.1, by omega⟩).mp
            hw_cls
          rw [toCIS_eq_iff] at hcis
          have hto1 : toSum (⟨w, hw_n⟩ : Fin (n₁ + n₂)) = .inr ⟨w - n₁, by omega⟩ :=
            toSum_of_ge ⟨w, hw_n⟩ hw_R
          have hto2 : toSum (⟨n₁ + v.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v.1 := toSum_mk_inr v.1
          rwa [hto1, hto2] at hcis
        ⟨⟨⟨⟨w - n₁, by omega⟩, hsubR hw_kv⟩, hw_kv⟩, hnb⟩
      have hinj : Function.Injective g := fun a b hab => by
        have hw_sub : s.mem (permBase (n₁ + n₂) (twoM G) + (st + a.1)) - n₁ =
            s.mem (permBase (n₁ + n₂) (twoM G) + (st + b.1)) - n₁ :=
          congrArg (fun z => z.1.1.1.1) hab
        have ha_R : n₁ ≤ s.mem (permBase (n₁ + n₂) (twoM G) + (st + a.1)) :=
          hside_R v ⟨_, hred.part.perm_lt (st + a.1) (by omega)⟩
            (hred.part.cls_of_interval c hc (st + a.1) (by omega) (by omega))
        have hb_R : n₁ ≤ s.mem (permBase (n₁ + n₂) (twoM G) + (st + b.1)) :=
          hside_R v ⟨_, hred.part.perm_lt (st + b.1) (by omega)⟩
            (hred.part.cls_of_interval c hc (st + b.1) (by omega) (by omega))
        have hval : s.mem (permBase (n₁ + n₂) (twoM G) + (st + a.1)) =
            s.mem (permBase (n₁ + n₂) (twoM G) + (st + b.1)) := by omega
        have hpos := congrArg (fun z => s.mem (posBase (n₁ + n₂) (twoM G) + z)) hval
        rw [hred.part.pos_perm (st + a.1) (by omega), hred.part.pos_perm (st + b.1) (by omega)]
          at hpos
        exact Fin.ext (by omega)
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective g hinj
  have hequiv : ∀ mode, IsYesInstance mode (reducedGraph G s) k ↔ IsYesInstance mode G k := by
    intro mode
    have h1 : IsYesInstance mode (reducedGraph G s) k ↔ IsYesInstance mode H k :=
      isYesInstance_of_sumEquiv
        (induceBipartite_isBipartitePartition hbip _ _)
        (induceBipartite_isBipartitePartition (induceBipartite_isBipartitePartition hbip _ _) _ _)
        e₁ e₂ (fun _ _ => Iff.rfl) k
    have h2 : IsYesInstance mode H k ↔ IsYesInstance mode (rule1Graph G) k :=
      rule2_truncate_safe (induceBipartite_isBipartitePartition hbip _ _) S₁' S₂' k
        hL_trunc hR_trunc
    exact h1.trans (h2.trans (rule1_safe hbip k))
  have hrep_in_S₁ : ∀ u : rule1Left G, ∃ u' ∈ S₁',
      (rule1Graph G).neighborSet (.inl u') = (rule1Graph G).neighborSet (.inl u) := fun u => by
    set c := s.mem (clsBase (n₁ + n₂) (twoM G) + u.1.1)
    have hc : c < numCls := (hred.part.pos_mem_interval u.1.1 (by omega)).1
    have hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := by
      have hto : toSum (⟨u.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inl u.1 := toSum_mk_inl u.1
      exact (hred.keepCls_iff ⟨u.1.1, by omega⟩).mpr (by rw [hto]; exact u.2)
    have hbd := hred.part.interval_bounds c hc
    let rep := repOfClass hred.part hc
    have hrep_L : rep.1 < n₁ := hside_L u rep (cls_repOfClass hred.part hc)
    have hrep_kv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + rep.1) = 1 :=
      hkept_class c hc hkeep _ le_rfl (by omega)
    refine ⟨⟨⟨rep.1, hrep_L⟩, hsubL hrep_kv⟩, hrep_kv, ?_⟩
    rw [rule1Graph_neighborSet_eq_iff hbip]; simp only [Sum.map_inl]
    have hcis := (partInv_cls_eq_iff_toCIS hred.part rep ⟨u.1.1, by omega⟩).mp
      (cls_repOfClass hred.part hc)
    rw [toCIS_eq_iff, toSum_of_lt rep hrep_L, toSum_mk_inl u.1] at hcis
    exact hcis
  have hrep_in_S₂ : ∀ v : rule1Right G, ∃ v' ∈ S₂',
      (rule1Graph G).neighborSet (.inr v') = (rule1Graph G).neighborSet (.inr v) := fun v => by
    set c := s.mem (clsBase (n₁ + n₂) (twoM G) + (n₁ + v.1.1))
    have hc : c < numCls := (hred.part.pos_mem_interval (n₁ + v.1.1) (by omega)).1
    have hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := by
      have hto : toSum (⟨n₁ + v.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v.1 := toSum_mk_inr v.1
      exact (hred.keepCls_iff ⟨n₁ + v.1.1, by omega⟩).mpr (by rw [hto]; exact v.2)
    have hbd := hred.part.interval_bounds c hc
    let rep := repOfClass hred.part hc
    have hrep_R : n₁ ≤ rep.1 := hside_R v rep (cls_repOfClass hred.part hc)
    have hrep_kv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + (rep.1 - n₁))) = 1 := by
      rw [Nat.add_sub_of_le hrep_R]; exact hkept_class c hc hkeep _ le_rfl (by omega)
    refine ⟨⟨⟨rep.1 - n₁, by omega⟩, hsubR hrep_kv⟩, hrep_kv, ?_⟩
    rw [rule1Graph_neighborSet_eq_iff hbip]; simp only [Sum.map_inr]
    have hcis := (partInv_cls_eq_iff_toCIS hred.part rep ⟨n₁ + v.1.1, by omega⟩).mp
      (cls_repOfClass hred.part hc)
    rw [toCIS_eq_iff] at hcis
    have hto1 : toSum rep = .inr ⟨rep.1 - n₁, by omega⟩ := toSum_of_ge rep hrep_R
    have hto2 : toSum (⟨n₁ + v.1.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v.1 := toSum_mk_inr v.1
    rwa [hto1, hto2] at hcis
  have hnb_red : ∀ x y : keptLeft G s ⊕ keptRight G s,
      (reducedGraph G s).neighborSet x = (reducedGraph G s).neighborSet y ↔
        G.neighborSet (Sum.map Subtype.val Subtype.val x) =
          G.neighborSet (Sum.map Subtype.val Subtype.val y) := by
    intro x y
    let f : keptLeft G s ⊕ keptRight G s ≃ S₁' ⊕ S₂' := Equiv.sumCongr e₁ e₂
    have h1 : (reducedGraph G s).neighborSet x = (reducedGraph G s).neighborSet y ↔
        H.neighborSet (f x) = H.neighborSet (f y) := by
      constructor <;> intro h <;> ext z <;> simp only [SimpleGraph.mem_neighborSet]
      · have hz := Set.ext_iff.mp h (f.symm z)
        simp only [SimpleGraph.mem_neighborSet] at hz
        have hax : (reducedGraph G s).Adj x (f.symm z) ↔ H.Adj (f x) z := by
          cases x <;> cases z <;> rfl
        have hay : (reducedGraph G s).Adj y (f.symm z) ↔ H.Adj (f y) z := by
          cases y <;> cases z <;> rfl
        exact hax.symm.trans (hz.trans hay)
      · have hz := Set.ext_iff.mp h (f z)
        simp only [SimpleGraph.mem_neighborSet] at hz
        have hax : (reducedGraph G s).Adj x z ↔ H.Adj (f x) (f z) := by
          cases x <;> cases z <;> rfl
        have hay : (reducedGraph G s).Adj y z ↔ H.Adj (f y) (f z) := by
          cases y <;> cases z <;> rfl
        exact hax.trans (hz.trans hay.symm)
    rw [h1, truncate_neighborSet_eq_iff S₁' S₂' hrep_in_S₁ hrep_in_S₂,
      rule1Graph_neighborSet_eq_iff hbip]
    have hmap : ∀ z : keptLeft G s ⊕ keptRight G s,
        Sum.map Subtype.val Subtype.val (Sum.map Subtype.val Subtype.val (f z)) =
          Sum.map Subtype.val Subtype.val z := fun z => by cases z <;> rfl
    rw [hmap, hmap]
  let keptClsSet := Finset.univ.filter fun c : Fin numCls =>
    s.mem (keepClsBase (n₁ + n₂) (twoM G) + c.1) = 1
  have hcls_of_red : ∀ z : keptLeft G s ⊕ keptRight G s,
      let j := ofSum (Sum.map Subtype.val Subtype.val z)
      let c := s.mem (clsBase (n₁ + n₂) (twoM G) + j.1)
      ∃ hc : c < numCls, s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := fun z => by
    have hlt := (hred.part.pos_mem_interval (ofSum (Sum.map Subtype.val Subtype.val z)).1
      (ofSum _).2).1
    refine ⟨hlt, ?_⟩
    cases z with
    | inl u =>
      have hkv := (hred.keepVtx_iff u.1.1 (by omega)).mp u.2
      simpa only [Sum.map_inl, ofSum_inl_val] using hkv.1
    | inr v =>
      have hkv := (hred.keepVtx_iff (n₁ + v.1.1) (by omega)).mp v.2
      simpa only [Sum.map_inr, ofSum_inr_val] using hkv.1
  let toIdx : CIS (reducedGraph G s) → ↥keptClsSet :=
    Quotient.lift
      (fun z =>
        let j := ofSum (Sum.map Subtype.val Subtype.val z)
        ⟨⟨s.mem (clsBase (n₁ + n₂) (twoM G) + j.1), (hcls_of_red z).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcls_of_red z).2⟩⟩)
      (fun x y hxy => by
        have hN := (hnb_red x y).mp hxy
        have hcis : toCIS G (toSum (ofSum (Sum.map Subtype.val Subtype.val x))) =
            toCIS G (toSum (ofSum (Sum.map Subtype.val Subtype.val y))) := by
          rw [toSum_ofSum, toSum_ofSum, toCIS_eq_iff]; exact hN
        have hce := (partInv_cls_eq_iff_toCIS hred.part _ _).mpr hcis
        exact Subtype.ext (Fin.ext hce))
  have htoIdx_bij : Function.Bijective toIdx := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      have hce : s.mem (clsBase (n₁ + n₂) (twoM G) +
            (ofSum (Sum.map Subtype.val Subtype.val x)).1) =
          s.mem (clsBase (n₁ + n₂) (twoM G) +
            (ofSum (Sum.map Subtype.val Subtype.val y)).1) :=
        congrArg (fun z => z.1.1) hab
      have hcis := (partInv_cls_eq_iff_toCIS hred.part _ _).mp hce
      rw [toSum_ofSum, toSum_ofSum, toCIS_eq_iff] at hcis
      exact (toCIS_eq_iff (reducedGraph G s) x y).mpr ((hnb_red x y).mpr hcis)
    · rintro ⟨⟨c, hc⟩, hmem⟩
      have hkeep : s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1 := (Finset.mem_filter.mp hmem).2
      have hbd := hred.part.interval_bounds c hc
      let rep := repOfClass hred.part hc
      have hrep_kv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + rep.1) = 1 :=
        hkept_class c hc hkeep _ le_rfl (by omega)
      by_cases hL : rep.1 < n₁
      · refine ⟨toCIS (reducedGraph G s) (.inl ⟨⟨rep.1, hL⟩, hrep_kv⟩), ?_⟩
        apply Subtype.ext; apply Fin.ext
        change s.mem (clsBase (n₁ + n₂) (twoM G) + rep.1) = c
        exact cls_repOfClass hred.part hc
      · have hrep_kv' : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + (n₁ + (rep.1 - n₁))) = 1 := by
          rwa [Nat.add_sub_of_le (by omega)]
        refine ⟨toCIS (reducedGraph G s) (.inr ⟨⟨rep.1 - n₁, by omega⟩, hrep_kv'⟩), ?_⟩
        apply Subtype.ext; apply Fin.ext
        change s.mem (clsBase (n₁ + n₂) (twoM G) + (n₁ + (rep.1 - n₁))) = c
        rw [Nat.add_sub_of_le (by omega)]
        exact cls_repOfClass hred.part hc
  have hcard_cis : Nat.card (CIS (reducedGraph G s)) = remCls := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective htoIdx_bij, Fintype.card_coe,
      hred.remCls_eq]
  have hrr1_red : ∀ c : CIS (reducedGraph G s), survivesRule1 (reducedGraph G s) c := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx_r1 : survivesRule1 G (toCIS G (Sum.map Subtype.val Subtype.val x)) := by
      cases x with
      | inl u => exact hsubL u.2
      | inr v => exact hsubR v.2
    have hlift : ∀ z : Fin n₁ ⊕ Fin n₂, survivesRule1 G (toCIS G z) →
        ∃ y : keptLeft G s ⊕ keptRight G s,
          G.neighborSet (Sum.map Subtype.val Subtype.val y) = G.neighborSet z := fun z hz => by
      cases z with
      | inl u =>
        obtain ⟨u', hu', hNu⟩ := hrep_in_S₁ ⟨u, hz⟩
        rw [rule1Graph_neighborSet_eq_iff hbip] at hNu
        exact ⟨.inl ⟨u'.1, hu'⟩, hNu⟩
      | inr v =>
        obtain ⟨v', hv', hNv⟩ := hrep_in_S₂ ⟨v, hz⟩
        rw [rule1Graph_neighborSet_eq_iff hbip] at hNv
        exact ⟨.inr ⟨v'.1, hv'⟩, hNv⟩
    refine ⟨?_, ?_⟩
    · intro hiso
      apply hx_r1.1
      intro c' hc'
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c'
      have hz := survivesRule1_of_adj hx_r1 hc'
      obtain ⟨y, hNy⟩ := hlift z hz
      have hadj : (reducedGraph G s).Adj x y := by
        have h' := Set.ext_iff.mp hNy (Sum.map Subtype.val Subtype.val x)
        simp only [SimpleGraph.mem_neighborSet] at h'
        exact (h'.mpr hc'.symm).symm
      exact hiso (toCIS (reducedGraph G s) y) hadj
    · rintro ⟨c', hcc', hu1, hu2⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
      apply hx_r1.2
      refine ⟨toCIS G (Sum.map Subtype.val Subtype.val y), hcc', ?_, ?_⟩
      · intro d hd
        obtain ⟨z, rfl⟩ := Quotient.exists_rep d
        have hz := survivesRule1_of_adj hx_r1 hd
        obtain ⟨w, hNw⟩ := hlift z hz
        have hadj : (reducedGraph G s).Adj x w := by
          have h' := Set.ext_iff.mp hNw (Sum.map Subtype.val Subtype.val x)
          simp only [SimpleGraph.mem_neighborSet] at h'
          exact (h'.mpr hd.symm).symm
        have hwy : toCIS (reducedGraph G s) w = toCIS (reducedGraph G s) y :=
          hu1 (toCIS (reducedGraph G s) w) hadj
        rw [toCIS_eq_iff, hnb_red] at hwy
        exact (toCIS_eq_iff G _ _).mpr (hNw.symm.trans hwy)
      · intro d hd
        obtain ⟨z, rfl⟩ := Quotient.exists_rep d
        have hy_r1 : survivesRule1 G (toCIS G (Sum.map Subtype.val Subtype.val y)) :=
          survivesRule1_of_adj hx_r1 (hcc' : (cisQuotient G).Adj
            (toCIS G (Sum.map Subtype.val Subtype.val x))
            (toCIS G (Sum.map Subtype.val Subtype.val y)))
        have hz := survivesRule1_of_adj hy_r1 hd
        obtain ⟨w, hNw⟩ := hlift z hz
        have hadj : (reducedGraph G s).Adj y w := by
          have h' := Set.ext_iff.mp hNw (Sum.map Subtype.val Subtype.val y)
          simp only [SimpleGraph.mem_neighborSet] at h'
          exact (h'.mpr hd.symm).symm
        have hwx : toCIS (reducedGraph G s) w = toCIS (reducedGraph G s) x :=
          hu2 (toCIS (reducedGraph G s) w) hadj
        rw [toCIS_eq_iff, hnb_red] at hwx
        exact (toCIS_eq_iff G _ _).mpr (hNw.symm.trans hwx)
  have hrr2_red : ∀ c : CIS (reducedGraph G s), Nat.card c.carrier ≤ k + 1 := by
    intro c
    set idx := (toIdx c).1
    have hbd := hred.part.interval_bounds idx.1 idx.2
    let st := s.mem (startBase (n₁ + n₂) (twoM G) + idx.1)
    let posMap : c.carrier → Fin (k + 1) := fun z =>
      ⟨s.mem (posBase (n₁ + n₂) (twoM G) +
          (ofSum (Sum.map Subtype.val Subtype.val z.1)).1) - st, by
        set j := ofSum (Sum.map Subtype.val Subtype.val z.1)
        have hcl : s.mem (clsBase (n₁ + n₂) (twoM G) + j.1) = idx.1 :=
          congrArg (fun a => a.1.1) (congrArg toIdx z.2)
        have hkv : s.mem (keepVtxBase (n₁ + n₂) (twoM G) + j.1) = 1 := by
          dsimp only [j]
          cases hzx : z.1 with
          | inl u => exact u.2
          | inr v => exact v.2
        have hlt := ((hred.keepVtx_iff j.1 j.2).mp hkv).2
        have hge := (hred.part.pos_mem_interval j.1 j.2).2.1
        rw [hcl] at hlt hge
        rw [hmin_eq idx.1 idx.2] at hlt
        omega⟩
    have hinj : Function.Injective posMap := fun a b hab => by
      set ja := ofSum (Sum.map Subtype.val Subtype.val a.1)
      set jb := ofSum (Sum.map Subtype.val Subtype.val b.1)
      have ha_cl : s.mem (clsBase (n₁ + n₂) (twoM G) + ja.1) = idx.1 :=
        congrArg (fun q => q.1.1) (congrArg toIdx a.2)
      have hb_cl : s.mem (clsBase (n₁ + n₂) (twoM G) + jb.1) = idx.1 :=
        congrArg (fun q => q.1.1) (congrArg toIdx b.2)
      have ha_ge := (hred.part.pos_mem_interval ja.1 ja.2).2.1
      have hb_ge := (hred.part.pos_mem_interval jb.1 jb.2).2.1
      rw [ha_cl] at ha_ge; rw [hb_cl] at hb_ge
      have hsub : s.mem (posBase (n₁ + n₂) (twoM G) + ja.1) - st =
          s.mem (posBase (n₁ + n₂) (twoM G) + jb.1) - st := congrArg Fin.val hab
      have hpeq : s.mem (posBase (n₁ + n₂) (twoM G) + ja.1) =
          s.mem (posBase (n₁ + n₂) (twoM G) + jb.1) := by omega
      have hjeq := congrArg (fun z => s.mem (permBase (n₁ + n₂) (twoM G) + z)) hpeq
      rw [hred.part.perm_pos ja.1 ja.2, hred.part.perm_pos jb.1 jb.2] at hjeq
      have hsum_eq : Sum.map Subtype.val Subtype.val a.1 =
          Sum.map Subtype.val Subtype.val b.1 := by
        have hfin : ja = jb := Fin.ext hjeq
        have := congrArg toSum hfin
        simpa [ja, jb] using this
      apply Subtype.ext
      cases ha : a.1 <;> cases hb : b.1 <;> rw [ha, hb] at hsum_eq
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hsum_eq))
      · exact absurd hsum_eq (by simp)
      · exact absurd hsum_eq (by simp)
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hsum_eq))
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective posMap hinj
  have hverts : Nat.card (keptLeft G s ⊕ keptRight G s) ≤ remCls * (k + 1) := by
    rw [Nat.card_eq_fintype_card]
    have hpart : Fintype.card (keptLeft G s ⊕ keptRight G s) =
        ∑ c : CIS (reducedGraph G s),
          (Finset.univ.filter fun w : keptLeft G s ⊕ keptRight G s =>
            toCIS (reducedGraph G s) w = c).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun w _ => Finset.mem_univ _
    rw [hpart]
    calc (∑ c : CIS (reducedGraph G s),
            (Finset.univ.filter fun w => toCIS (reducedGraph G s) w = c).card)
        ≤ ∑ _ : CIS (reducedGraph G s), (k + 1) := Finset.sum_le_sum fun c _ => by
          have hc := hrr2_red c
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
          convert hc using 2
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
      _ = Fintype.card (CIS (reducedGraph G s)) * (k + 1) := by simp
      _ = remCls * (k + 1) := by rw [← Nat.card_eq_fintype_card, hcard_cis]
  have hcis_yes : ∀ mode, IsYesInstance mode G k → remCls ≤ 6 * k := fun mode hyes => by
    have hyes' := (hequiv mode).mpr hyes
    have h6k : Nat.card (CIS (reducedGraph G s)) ≤ 6 * k :=
      card_cis_le_six_mul (induceBipartite_isBipartitePartition hbip _ _) hrr1_red hyes'
    rwa [hcard_cis] at h6k
  exact ⟨hequiv, hcard_cis, hrr1_red, hrr2_red, hverts, hcis_yes⟩

end Papers.arxiv_2505_05213
