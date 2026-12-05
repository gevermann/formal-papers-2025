/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2512_09832.ComputableEmbeddability

/-!
# The Existential-Type Dichotomy for `Free(G)` (Theorem 3.9)

This module proves **Theorem 3.9** (`theorem:graphsembeddable`) of
Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger: for any finite graph `G`, the following three
conditions are equivalent (`graphsembeddable_tfae`):
1. `Free(G)` satisfies the computable embeddability condition (`ClassHasCEC (FreeClass G)`),
2. `Free(G)` is `Σ`-small (`IsSigmaSmall (FreeClass G)`),
3. `Free(G) ⊆ Free(P₄)` (`FreeClass G ⊆ FreeClass (pathGraph 4)`).
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph Set List
open TauCeti TauCeti.RelationalConfiguration

namespace Papers.arxiv_2512_09832

/-- Testing whether `finGraphOfMask n mask` contains an induced `P₄` is primitive recursive. -/
@[expose] def hasPath4Mask (n mask : ℕ) : Bool :=
  if n = 0 then false
  else
    existsLt (fun (p : ℕ × ℕ) w =>
      let v0 := baseDigit p.1 w 0
      let v1 := baseDigit p.1 w 1
      let v2 := baseDigit p.1 w 2
      let v3 := baseDigit p.1 w 3
      decide (v0 ≠ v1) && decide (v0 ≠ v2) && decide (v0 ≠ v3) &&
      decide (v1 ≠ v2) && decide (v1 ≠ v3) && decide (v2 ≠ v3) &&
      adjMask p.1 p.2 v0 v1 && adjMask p.1 p.2 v1 v2 && adjMask p.1 p.2 v2 v3 &&
      !adjMask p.1 p.2 v0 v2 && !adjMask p.1 p.2 v0 v3 && !adjMask p.1 p.2 v1 v3)
      (n, mask) (n ^ 4)

theorem hasPath4Mask_eq_false_iff (n mask : ℕ) :
    hasPath4Mask n mask = false ↔ IsEmpty (pathGraph 4 ↪g finGraphOfMask n mask) := by
  by_cases hn : n = 0
  · subst hn
    simp only [hasPath4Mask, ↓reduceIte, true_iff]
    exact ⟨fun e => Fin.elim0 (e 0)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [← Bool.not_eq_true, ← not_nonempty_iff]
    refine not_congr ?_
    simp only [hasPath4Mask, hn, ↓reduceIte, existsLt_eq_true_iff, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨w, _, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩,
        ha01⟩, ha12⟩, ha23⟩, hna02⟩, hna03⟩, hna13⟩⟩
      have hdlt : ∀ i : Fin 4, baseDigit n w i.val < n := fun i => baseDigit_lt hpos w i.val
      have hsym : ∀ a b : ℕ, adjMask n mask a b = adjMask n mask b a := fun a b => by
        simp only [adjMask_eq, min_comm, max_comm, ne_comm]
      have hirr : ∀ a : ℕ, adjMask n mask a a ≠ true := fun a => by simp [adjMask_eq]
      have hadj_iff : ∀ u v : Fin n,
          (finGraphOfMask n mask).Adj u v ↔ adjMask n mask u.val v.val = true :=
        fun u v => (adjMask_eq_true_iff u v).symm
      generalize baseDigit n w = d at *
      generalize adjMask n mask = adj at *
      let vs : Fin 4 → Fin n := fun i => ⟨d i.val, hdlt i⟩
      refine ⟨{ toFun := vs
                inj' := fun i j hij => by
                  have hv : d i.val = d j.val := congrArg Fin.val hij
                  fin_cases i <;> fin_cases j <;> dsimp at hv
                  all_goals first
                    | rfl
                    | exact absurd hv h01 | exact absurd hv.symm h01
                    | exact absurd hv h02 | exact absurd hv.symm h02
                    | exact absurd hv h03 | exact absurd hv.symm h03
                    | exact absurd hv h12 | exact absurd hv.symm h12
                    | exact absurd hv h13 | exact absurd hv.symm h13
                    | exact absurd hv h23 | exact absurd hv.symm h23
                map_rel_iff' := fun {i j} => by
                  change (finGraphOfMask n mask).Adj (vs i) (vs j) ↔ (pathGraph 4).Adj i j
                  rw [hadj_iff (vs i) (vs j)]
                  fin_cases i <;> fin_cases j
                  all_goals first
                    | exact iff_of_true (by dsimp [vs]; exact ha01) (by decide)
                    | exact iff_of_true (by dsimp [vs]; rw [hsym]; exact ha01) (by decide)
                    | exact iff_of_true (by dsimp [vs]; exact ha12) (by decide)
                    | exact iff_of_true (by dsimp [vs]; rw [hsym]; exact ha12) (by decide)
                    | exact iff_of_true (by dsimp [vs]; exact ha23) (by decide)
                    | exact iff_of_true (by dsimp [vs]; rw [hsym]; exact ha23) (by decide)
                    | exact iff_of_false (by dsimp [vs]; exact hirr _) (by decide)
                    | exact iff_of_false (by dsimp [vs]; exact hna02) (by decide)
                    | exact iff_of_false (by dsimp [vs]; rw [hsym]; exact hna02) (by decide)
                    | exact iff_of_false (by dsimp [vs]; exact hna03) (by decide)
                    | exact iff_of_false (by dsimp [vs]; rw [hsym]; exact hna03) (by decide)
                    | exact iff_of_false (by dsimp [vs]; exact hna13) (by decide)
                    | exact iff_of_false (by dsimp [vs]; rw [hsym]; exact hna13) (by decide) }⟩
    · rintro ⟨e⟩
      obtain ⟨w, hw, hdig⟩ := exists_baseDigits hpos (fun i : Fin 4 => e i)
      refine ⟨w, hw, ?_⟩
      have hne : ∀ i j : Fin 4, i ≠ j → baseDigit n w i.val ≠ baseDigit n w j.val :=
        fun i j hij => by rw [hdig i, hdig j]; exact fun h => hij (e.injective (Fin.ext h))
      have hadj : ∀ i j : Fin 4, (pathGraph 4).Adj i j →
          adjMask n mask (baseDigit n w i.val) (baseDigit n w j.val) = true := fun i j h => by
        rw [hdig i, hdig j, adjMask_eq_true_iff (e i) (e j)]
        exact e.map_rel_iff.mpr h
      have hnadj : ∀ i j : Fin 4, ¬ (pathGraph 4).Adj i j →
          adjMask n mask (baseDigit n w i.val) (baseDigit n w j.val) ≠ true := fun i j h ha => by
        rw [hdig i, hdig j, adjMask_eq_true_iff (e i) (e j)] at ha
        exact h (e.map_rel_iff.mp ha)
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
        hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩, hne 2 3 (by decide)⟩,
        hadj 0 1 (by simp [pathGraph_adj])⟩, hadj 1 2 (by simp [pathGraph_adj])⟩,
        hadj 2 3 (by simp [pathGraph_adj])⟩, hnadj 0 2 (by simp [pathGraph_adj])⟩,
        hnadj 0 3 (by simp [pathGraph_adj])⟩, hnadj 1 3 (by simp [pathGraph_adj])⟩

theorem primrec_hasPath4Mask : Primrec₂ hasPath4Mask := by
  have hzero : PrimrecPred (fun p : ℕ × ℕ => p.1 = 0) :=
    PrimrecRel.comp Primrec.eq Primrec.fst (.const 0)
  have hd : ∀ i : ℕ, Primrec (fun q : (ℕ × ℕ) × ℕ => baseDigit q.1.1 q.2 i) := fun i =>
    primrec_baseDigit.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd) (.const i))
  have hne : ∀ i j : ℕ,
      Primrec (fun q : (ℕ × ℕ) × ℕ =>
        decide (baseDigit q.1.1 q.2 i ≠ baseDigit q.1.1 q.2 j)) :=
    fun i j => primrec_decide_ne_val (hd i) (hd j)
  have ha : ∀ i j : ℕ,
      Primrec (fun q : (ℕ × ℕ) × ℕ =>
        adjMask q.1.1 q.1.2 (baseDigit q.1.1 q.2 i) (baseDigit q.1.1 q.2 j)) :=
    fun i j => primrec_adjMask.comp (Primrec.pair Primrec.fst (Primrec.pair (hd i) (hd j)))
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (w : ℕ) =>
      let v0 := baseDigit p.1 w 0
      let v1 := baseDigit p.1 w 1
      let v2 := baseDigit p.1 w 2
      let v3 := baseDigit p.1 w 3
      decide (v0 ≠ v1) && decide (v0 ≠ v2) && decide (v0 ≠ v3) &&
      decide (v1 ≠ v2) && decide (v1 ≠ v3) && decide (v2 ≠ v3) &&
      adjMask p.1 p.2 v0 v1 && adjMask p.1 p.2 v1 v2 && adjMask p.1 p.2 v2 v3 &&
      !adjMask p.1 p.2 v0 v2 && !adjMask p.1 p.2 v0 v3 && !adjMask p.1 p.2 v1 v3) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.and.comp
                  (Primrec.and.comp
                    (Primrec.and.comp
                      (Primrec.and.comp
                        (Primrec.and.comp (hne 0 1) (hne 0 2))
                        (hne 0 3))
                      (hne 1 2))
                    (hne 1 3))
                  (hne 2 3))
                (ha 0 1))
              (ha 1 2))
            (ha 2 3))
          (Primrec.not.comp (ha 0 2)))
        (Primrec.not.comp (ha 0 3)))
      (Primrec.not.comp (ha 1 3))
  exact Primrec.ite hzero (.const false)
    ((primrec_existsLt hinner).comp Primrec.id (primrec_pow.comp Primrec.fst (.const 4)))

/-- A finite graph embeds into some countable cograph iff it is itself `P₄`-free. -/
theorem isFinSubstructOf_freeClass_pathGraph_four_iff (n mask : ℕ) :
    IsFinSubstructOf (FreeClass (pathGraph 4)) ⟨n, (finGraphOfMask n mask).structure⟩ ↔
      IsEmpty (pathGraph 4 ↪g finGraphOfMask n mask) := by
  constructor
  · rintro ⟨c, hc, ⟨ι⟩⟩
    obtain ⟨hcSG, hG⟩ := mem_freeClass_pathGraph_four_iff.mp hc
    have hcStr := toStructure_eq_toSimpleGraph_structure c hcSG
    let ι' : finGraphOfMask n mask ↪g c.toSimpleGraph hcSG :=
      graphEmbEquiv (hcStr ▸ ι)
    exact ⟨fun e => hG.false (ι'.comp e)⟩
  · intro hne
    refine ⟨(padFinGraph (finGraphOfMask n mask)).toRelationalConfiguration, ?_, ?_⟩
    · rw [toRelationalConfiguration_mem_freeClass_iff, mem_freeGraphClass_iff]
      refine ⟨fun e => hne.false ?_⟩
      have hlt : ∀ i : Fin 4, e i < n := by
        intro i
        have hnbr : ∃ j : Fin 4, (pathGraph 4).Adj i j := by
          fin_cases i
          · exact ⟨1, by simp [pathGraph_adj]⟩
          · exact ⟨0, by simp [pathGraph_adj]⟩
          · exact ⟨1, by simp [pathGraph_adj]⟩
          · exact ⟨2, by simp [pathGraph_adj]⟩
        obtain ⟨j, hj⟩ := hnbr
        exact (e.map_rel_iff.mpr hj).1
      exact
        { toFun := fun i => ⟨e i, hlt i⟩
          inj' := fun i j h => e.injective (congrArg Fin.val h)
          map_rel_iff' := fun {i j} => by
            have h := e.map_rel_iff (a := i) (b := j)
            change (∃ (hu : e i < n) (hv : e j < n),
              (finGraphOfMask n mask).Adj ⟨e i, hu⟩ ⟨e j, hv⟩) ↔ (pathGraph 4).Adj i j at h
            exact ⟨fun h1 => h.mp ⟨hlt i, hlt j, h1⟩,
              fun h1 => by obtain ⟨_, _, h2⟩ := h.mpr h1; exact h2⟩ }
    · let _ : Language.graph.Structure (Fin n) := (finGraphOfMask n mask).structure
      let _ : Language.graph.Structure ℕ :=
        (padFinGraph (finGraphOfMask n mask)).toRelationalConfiguration.toStructure
      refine ⟨{ toFun := fun i => i.val
                inj' := fun _ _ h => Fin.ext h
                map_fun' := fun fn => fn.elim
                map_rel' := fun R t => by
                  cases R
                  rw [toStructure_toRelationalConfiguration]
                  change (padFinGraph (finGraphOfMask n mask)).Adj (t 0).val (t 1).val ↔
                    (finGraphOfMask n mask).Adj (t 0) (t 1)
                  simp [padFinGraph_adj, (t 0).isLt, (t 1).isLt] }⟩

/-- The finite substructures of `Free(P₄)` form a computable (even primitive recursive) class. -/
theorem isComputableFinClass_freeClass_pathGraph_four :
    IsComputableFinClass (FreeClass (pathGraph 4)) := by
  rw [isComputableFinClass_iff, ComputablePred.computable_iff]
  refine ⟨fun p => !hasPath4Mask p.1 p.2, (Primrec.not.comp primrec_hasPath4Mask).to_comp, ?_⟩
  funext ⟨n, mask⟩
  apply propext
  simp [isFinSubstructOf_freeClass_pathGraph_four_iff, hasPath4Mask_eq_false_iff]

/-- **Theorem 3.6** (`theorem:p4freecec`): The class `Free(P₄)` of countable cographs satisfies the
computable embeddability condition. -/
theorem classHasCEC_free_pathGraph_four : ClassHasCEC (FreeClass (pathGraph 4)) :=
  classHasCEC_of_wqo_computable
    (fun _ hc => (mem_freeClass_pathGraph_four_iff.mp hc).1)
    (fun A _ => wellQuasiOrdered_finExt_free_pathGraph_four A)
    isComputableFinClass_freeClass_pathGraph_four

/-- **Proposition 3.3** (`proposition:p3freecec`, c.e.c. part): `Free(P₃)` satisfies the computable
embeddability condition. -/
theorem classHasCEC_free_pathGraph_three : ClassHasCEC (FreeClass (pathGraph 3)) := by
  have hsub : FreeClass (pathGraph 3) ⊆ FreeClass (pathGraph 4) := by
    rw [← forbiddenGH_iff]
    refine ⟨⟨⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩, ?_⟩⟩
    intro i j
    simp [pathGraph_adj]
    rfl
  exact classHasCEC_mono hsub classHasCEC_free_pathGraph_four

/-- **Proposition 3.3** (`proposition:p3freecec`, `Σ`-smallness part): `Free(P₃)` is `Σ`-small. -/
theorem isSigmaSmall_free_pathGraph_three : IsSigmaSmall (FreeClass (pathGraph 3)) :=
  isSigmaSmall_of_classHasCEC classHasCEC_free_pathGraph_three

/-- Induced subgraph embeddings between cycles of length `≥ 3` force equal lengths (because every
vertex in a cycle has degree `2`, so the image of `C_r` in `C_L` is a nonempty clopen subset of a
connected graph). -/
theorem cycleGraph_emb_eq {r L : ℕ} (hr : 3 ≤ r) (hL : 3 ≤ L) (e : cycleGraph r ↪g cycleGraph L) :
    r = L := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  have hstep : ∀ x y : Fin (L' + 2),
      (cycleGraph (L' + 2)).Adj x y → (∃ i, e i = x) → ∃ j, e j = y := by
    rintro x y hxy ⟨i, rfl⟩
    have h1 : (cycleGraph (r' + 2)).Adj i (i + 1) := by
      rw [cycleGraph_adj]
      right
      simp
    have h2 : (cycleGraph (r' + 2)).Adj i (i - 1) := by
      rw [cycleGraph_adj]
      left
      simp
    have hdist : (i + 1 : Fin (r' + 2)) ≠ i - 1 := by
      intro h
      have h2eq : (1 + 1 : Fin (r' + 2)) = 0 := by
        calc (1 + 1 : Fin (r' + 2)) = (i + 1) - (i - 1) := by abel
        _ = 0 := sub_eq_zero.mpr h
      have hval := congrArg Fin.val h2eq
      change (1 % (r' + 2) + 1 % (r' + 2)) % (r' + 2) = 0 at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 < r' + 2),
        Nat.mod_eq_of_lt (by omega : 1 + 1 < r' + 2)] at hval
      omega
    have he1 : (cycleGraph (L' + 2)).Adj (e i) (e (i + 1)) := e.map_rel_iff.mpr h1
    have he2 : (cycleGraph (L' + 2)).Adj (e i) (e (i - 1)) := e.map_rel_iff.mpr h2
    have hed : e (i + 1) ≠ e (i - 1) := fun h => hdist (e.injective h)
    have hnbr : ∀ z : Fin (L' + 2),
        (cycleGraph (L' + 2)).Adj (e i) z → z = e i + 1 ∨ z = e i - 1 := by
      intro z hz
      rw [cycleGraph_adj] at hz
      rcases hz with h | h
      · right
        calc z = e i - (e i - z) := by abel
        _ = e i - 1 := by rw [h]
      · left
        calc z = e i + (z - e i) := by abel
        _ = e i + 1 := by rw [h]
    rcases hnbr (e (i + 1)) he1 with h1p | h1m <;>
    rcases hnbr (e (i - 1)) he2 with h2p | h2m <;>
    rcases hnbr y hxy with hyp | hym
    · exact absurd (h1p.trans h2p.symm) hed
    · exact absurd (h1p.trans h2p.symm) hed
    · exact ⟨i + 1, h1p.trans hyp.symm⟩
    · exact ⟨i - 1, h2m.trans hym.symm⟩
    · exact ⟨i - 1, h2p.trans hyp.symm⟩
    · exact ⟨i + 1, h1m.trans hym.symm⟩
    · exact absurd (h1m.trans h2m.symm) hed
    · exact absurd (h1m.trans h2m.symm) hed
  have hsurj : Function.Surjective e := by
    have hreach : ∀ k : ℕ, ∃ j : Fin (r' + 2), e j = e 0 + Fin.ofNat (L' + 2) k := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        have hstep1 : Fin.ofNat (L' + 2) (k + 1) = Fin.ofNat (L' + 2) k + 1 := by
          ext; simp [Fin.val_add]
        have hadj : (cycleGraph (L' + 2)).Adj (e 0 + Fin.ofNat (L' + 2) k)
            (e 0 + Fin.ofNat (L' + 2) (k + 1)) := by
          rw [hstep1, cycleGraph_adj]
          right
          abel
        exact hstep _ _ hadj ih
    intro y
    obtain ⟨j, hj⟩ := hreach (y - e 0).val
    refine ⟨j, ?_⟩
    rw [hj]
    have hof : Fin.ofNat (L' + 2) (y - e 0).val = y - e 0 := by
      ext; simp
    rw [hof]
    abel
  have hcard := Fintype.card_of_bijective ⟨e.injective, hsurj⟩
  simpa using hcard

/-- Disjoint union of induced cycles `C_{N + k}` for all `k : ℕ` with `z k = true`
(where `N ≥ 3`). -/
@[expose] def cycleFamily (N : ℕ) (z : ℕ → Bool) : SimpleGraph ℕ where
  Adj u v :=
    u.unpair.1 = v.unpair.1 ∧ z u.unpair.1 = true ∧
    ∃ (hu : u.unpair.2 < N + u.unpair.1) (hv : v.unpair.2 < N + u.unpair.1),
      (cycleGraph (N + u.unpair.1)).Adj ⟨u.unpair.2, hu⟩ ⟨v.unpair.2, hv⟩
  symm := ⟨by
    rintro u v ⟨h1, hz, hu, hv, hadj⟩
    refine ⟨h1.symm, h1 ▸ hz, h1 ▸ hv, h1 ▸ hu, ?_⟩
    have hcast : ∀ {a b : ℕ} (hab : a = b) (x y : Fin a),
        (cycleGraph a).Adj x y →
        (cycleGraph b).Adj ⟨x.val, hab ▸ x.isLt⟩ ⟨y.val, hab ▸ y.isLt⟩ := by
      intro a b hab x y h; subst hab; exact h
    exact hcast (congrArg (N + ·) h1) _ _ hadj.symm⟩
  loopless := ⟨fun u ⟨_, _, _, _, hadj⟩ => (cycleGraph _).loopless.irrefl _ hadj⟩

/-- Every induced cycle `C_r` (`r ≥ 3`) inside `cycleFamily N z` must have length `r = N + k` for
some `k` with `z k = true`. -/
theorem cycleGraph_emb_cycleFamily_iff {N r : ℕ} (hN : 3 ≤ N) (hr : 3 ≤ r) (z : ℕ → Bool) :
    Nonempty (cycleGraph r ↪g cycleFamily N z) ↔ ∃ k : ℕ, r = N + k ∧ z k = true := by
  constructor
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    rintro ⟨e⟩
    have h01 : (cycleFamily N z).Adj (e 0) (e 1) := by
      apply e.map_rel_iff.mpr
      rw [cycleGraph_adj]
      right
      simp
    set k : ℕ := (e 0).unpair.1 with hk
    have hzk : z k = true := h01.2.1
    have hcomp : ∀ t : ℕ,
        (e (Fin.ofNat (r' + 2) t)).unpair.1 = k ∧
        (e (Fin.ofNat (r' + 2) t)).unpair.2 < N + k := by
      intro t
      induction t with
      | zero => exact ⟨rfl, h01.2.2.choose⟩
      | succ t ih =>
        have hstep1 : Fin.ofNat (r' + 2) (t + 1) = Fin.ofNat (r' + 2) t + 1 := by
          ext; simp [Fin.val_add]
        have hadj : (cycleFamily N z).Adj (e (Fin.ofNat (r' + 2) t))
            (e (Fin.ofNat (r' + 2) (t + 1))) := by
          apply e.map_rel_iff.mpr
          rw [hstep1, cycleGraph_adj]
          right
          abel
        refine ⟨hadj.1.symm.trans ih.1, ?_⟩
        obtain ⟨_, hv, _⟩ := hadj.2.2
        rwa [ih.1] at hv
    have hall : ∀ i : Fin (r' + 2), (e i).unpair.1 = k ∧ (e i).unpair.2 < N + k := fun i => by
      have hof : Fin.ofNat (r' + 2) i.val = i := by
        ext; simp
      simpa [hof] using hcomp i.val
    let e' : cycleGraph (r' + 2) ↪g cycleGraph (N + k) :=
      { toFun := fun i => ⟨(e i).unpair.2, (hall i).2⟩
        inj' := fun i j hij => by
          apply e.injective
          have hpair : (e i).unpair = (e j).unpair :=
            Prod.ext ((hall i).1.trans (hall j).1.symm) (congrArg Fin.val hij)
          have h := congrArg (Function.uncurry Nat.pair) hpair
          simpa [Function.uncurry, Nat.pair_unpair] using h
        map_rel_iff' := fun {i j} => by
          rw [← e.map_rel_iff]
          constructor
          · intro hadj
            refine ⟨(hall i).1.trans (hall j).1.symm, (hall i).1 ▸ hzk,
              (hall i).1 ▸ (hall i).2, (hall i).1 ▸ (hall j).2, ?_⟩
            have hcast : ∀ {a b : ℕ} (hab : a = b) (x y : Fin a),
                (cycleGraph a).Adj x y →
                (cycleGraph b).Adj ⟨x.val, hab ▸ x.isLt⟩ ⟨y.val, hab ▸ y.isLt⟩ := by
              intro a b hab x y h; subst hab; exact h
            exact hcast (congrArg (N + ·) (hall i).1.symm) _ _ hadj
          · rintro ⟨_, _, hu, hv, hadj⟩
            have hcast : ∀ {a b : ℕ} (hab : a = b) (x y : Fin a),
                (cycleGraph a).Adj x y →
                (cycleGraph b).Adj ⟨x.val, hab ▸ x.isLt⟩ ⟨y.val, hab ▸ y.isLt⟩ := by
              intro a b hab x y h; subst hab; exact h
            exact hcast (congrArg (N + ·) (hall i).1) _ _ hadj }
    exact ⟨k, cycleGraph_emb_eq hr (by omega) e', hzk⟩
  · rintro ⟨k, rfl, hzk⟩
    refine ⟨{ toFun := fun i => Nat.pair k i.val
              inj' := fun i j hij => by
                have h := congrArg Nat.unpair hij
                simp only [Nat.unpair_pair, Prod.mk.injEq] at h
                exact Fin.ext h.2
              map_rel_iff' := fun {i j} => by
                change (cycleFamily N z).Adj (Nat.pair k i.val) (Nat.pair k j.val) ↔ _
                have hp1 : (Nat.pair k i.val).unpair.1 = k := by simp [Nat.unpair_pair]
                have hp2 : (Nat.pair k i.val).unpair.2 = i.val := by simp [Nat.unpair_pair]
                have hq2 : (Nat.pair k j.val).unpair.2 = j.val := by simp [Nat.unpair_pair]
                have hcast : ∀ {a b : ℕ} (hab : a = b) (x y : Fin a),
                    (cycleGraph b).Adj ⟨x.val, hab ▸ x.isLt⟩ ⟨y.val, hab ▸ y.isLt⟩ ↔
                    (cycleGraph a).Adj x y := by
                  intro a b hab x y; subst hab; rfl
                constructor
                · rintro ⟨_, _, hu, hv, hadj⟩
                  have hu' : (Nat.pair k i.val).unpair.2 < N + k := by rwa [hp1] at hu
                  have hv' : (Nat.pair k j.val).unpair.2 < N + k := by rwa [hp1] at hv
                  have h' := (hcast (congrArg (N + ·) hp1.symm)
                    ⟨(Nat.pair k i.val).unpair.2, hu'⟩
                    ⟨(Nat.pair k j.val).unpair.2, hv'⟩).mp hadj
                  have hi : (⟨(Nat.pair k i.val).unpair.2, hu'⟩ : Fin (N + k)) = i :=
                    Fin.ext hp2
                  have hj : (⟨(Nat.pair k j.val).unpair.2, hv'⟩ : Fin (N + k)) = j :=
                    Fin.ext hq2
                  rwa [hi, hj] at h'
                · intro hadj
                  refine ⟨by simp [Nat.unpair_pair], by simp [Nat.unpair_pair, hzk],
                    by simp [Nat.unpair_pair, i.isLt], by simp [Nat.unpair_pair, j.isLt], ?_⟩
                  have h' := (hcast (congrArg (N + ·) hp1.symm) i j).mpr hadj
                  convert h' using 1 <;> exact Fin.ext (by simp [Nat.unpair_pair]) }⟩

/-- Finitary existential sentence asserting the existence of an induced copy of `H` (for any finite
graph `H` on `Fin n`). -/
noncomputable def inducedCopySentence {n : ℕ} (H : SimpleGraph (Fin n)) :
    Language.graph.Formula (Fin 0) :=
  exsFormula (finStructDiagram ⟨n, H.structure⟩ Fin.elim0)

theorem inducedCopySentence_isExistential {n : ℕ} (H : SimpleGraph (Fin n)) :
    (inducedCopySentence H).IsExistential :=
  exsFormula_isExistential (finStructDiagram_isQF ⟨n, H.structure⟩ Fin.elim0).isExistential

theorem inducedCopySentence_realize_iff {n : ℕ} (H : SimpleGraph (Fin n)) (K : SimpleGraph ℕ) :
    @Formula.Realize Language.graph ℕ K.structure (Fin 0) (inducedCopySentence H) Fin.elim0 ↔
      Nonempty (H ↪g K) := by
  let _ : Language.graph.Structure ℕ := K.structure
  unfold inducedCopySentence
  rw [exsFormula_realize]
  constructor
  · rintro ⟨xs, hxs⟩
    obtain ⟨f, _, _⟩ :=
      (finStructDiagram_realize_iff ⟨n, H.structure⟩ Fin.elim0 Fin.elim0 xs).mp hxs
    exact ⟨graphEmbEquiv f⟩
  · rintro ⟨e⟩
    refine ⟨fun i => e i, ?_⟩
    rw [finStructDiagram_realize_iff]
    exact ⟨graphEmbEquiv.symm e, fun _ => rfl, fun j => j.elim0⟩

/-- If a finite graph `G` contains an induced cycle `C_r` (`r ≥ 3`), then `Free(G)` is not
`Σ`-small. -/
private theorem not_isSigmaSmall_of_cycle_emb {V : Type*} {G : SimpleGraph V}
    {r : ℕ} (hr : 3 ≤ r) (eC : cycleGraph r ↪g G) :
    ¬ IsSigmaSmall (FreeClass G) := by
  intro hsmall
  let N : ℕ := r + 1
  have hN : 3 ≤ N := by omega
  have hmem : ∀ z : ℕ → Bool, (cycleFamily N z).toRelationalConfiguration ∈ FreeClass G := by
    intro z
    rw [toRelationalConfiguration_mem_freeClass_iff, mem_freeGraphClass_iff]
    refine ⟨fun eG => ?_⟩
    obtain ⟨k, hk, _⟩ := (cycleGraph_emb_cycleFamily_iff hN hr z).mp ⟨eG.comp eC⟩
    omega
  have hcount : Countable {S : Set (Language.graph.Formula (Fin 0)) //
      ∃ c ∈ FreeClass G, ∃ a : Fin 0 → ℕ,
        @existentialType Language.graph ℕ c.toStructure 0 a = S} :=
    Set.countable_coe_iff.mpr (hsmall 0)
  let F : (ℕ → Bool) → {S : Set (Language.graph.Formula (Fin 0)) //
      ∃ c ∈ FreeClass G, ∃ a : Fin 0 → ℕ,
        @existentialType Language.graph ℕ c.toStructure 0 a = S} :=
    fun z => ⟨@existentialType Language.graph ℕ
        (cycleFamily N z).toRelationalConfiguration.toStructure 0 Fin.elim0,
      ⟨(cycleFamily N z).toRelationalConfiguration, hmem z, Fin.elim0, rfl⟩⟩
  have hFinj : Function.Injective F := by
    intro z₁ z₂ hEq
    funext k
    let φ := inducedCopySentence (cycleGraph (N + k))
    have hmem_iff : φ ∈ (F z₁).val ↔ φ ∈ (F z₂).val := by rw [hEq]
    have h1 : φ ∈ (F z₁).val ↔ z₁ k = true := by
      change (φ.IsExistential ∧ @Formula.Realize Language.graph ℕ
          (cycleFamily N z₁).toRelationalConfiguration.toStructure (Fin 0) φ Fin.elim0) ↔ _
      rw [toStructure_toRelationalConfiguration, inducedCopySentence_realize_iff,
        cycleGraph_emb_cycleFamily_iff hN (by omega) z₁]
      constructor
      · rintro ⟨_, k', hk', hz'⟩
        have : k = k' := by omega
        rwa [this]
      · intro hzk
        exact ⟨inducedCopySentence_isExistential _, k, rfl, hzk⟩
    have h2 : φ ∈ (F z₂).val ↔ z₂ k = true := by
      change (φ.IsExistential ∧ @Formula.Realize Language.graph ℕ
          (cycleFamily N z₂).toRelationalConfiguration.toStructure (Fin 0) φ Fin.elim0) ↔ _
      rw [toStructure_toRelationalConfiguration, inducedCopySentence_realize_iff,
        cycleGraph_emb_cycleFamily_iff hN (by omega) z₂]
      constructor
      · rintro ⟨_, k', hk', hz'⟩
        have : k = k' := by omega
        rwa [this]
      · intro hzk
        exact ⟨inducedCopySentence_isExistential _, k, rfl, hzk⟩
    rw [h1, h2] at hmem_iff
    cases hz₁ : z₁ k <;> cases hz₂ : z₂ k <;> simp_all
  have : Countable (ℕ → Bool) := Function.Injective.countable hFinj
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun m => !(e m m))
  have hdiag := congrFun hn n
  cases h : e n n <;> simp [h] at hdiag

/-- **Theorem 3.9** (`theorem:graphsembeddable`): For any finite graph `G`, the following three
conditions are equivalent:
1. `Free(G)` satisfies the computable embeddability condition (`ClassHasCEC (FreeClass G)`),
2. `Free(G)` is `Σ`-small (`IsSigmaSmall (FreeClass G)`),
3. `Free(G) ⊆ Free(P₄)` (`FreeClass G ⊆ FreeClass (pathGraph 4)`). -/
theorem graphsembeddable_tfae {V : Type*} [Finite V] (G : SimpleGraph V) :
    List.TFAE
      [ClassHasCEC (FreeClass G),
       IsSigmaSmall (FreeClass G),
       FreeClass G ⊆ FreeClass (pathGraph 4)] := by
  tfae_have 1 → 2 := isSigmaSmall_of_classHasCEC
  tfae_have 3 → 1 := fun hsub => classHasCEC_mono hsub classHasCEC_free_pathGraph_four
  tfae_have 2 → 3 := by
    intro hsmall
    by_contra hnsub
    have hempty : IsEmpty (G ↪g pathGraph 4) := by
      rw [← not_nonempty_iff]
      intro hne
      exact hnsub ((forbiddenGH_iff G (pathGraph 4)).mp hne)
    have hcyc : (∃ k ≥ 3, Nonempty (cycleGraph k ↪g G)) ∨
        (∃ k ≥ 3, Nonempty (cycleGraph k ↪g Gᶜ)) := by
      by_contra hno
      push Not at hno
      have hne := (induced_pathGraph_four_iff_no_cycle G).mpr ⟨hno.1, hno.2⟩
      exact hempty.false (Classical.choice hne)
    rcases hcyc with ⟨r, hr, ⟨eC⟩⟩ | ⟨r, hr, ⟨eC⟩⟩
    · exact not_isSigmaSmall_of_cycle_emb hr eC hsmall
    · let N : ℕ := r + 1
      have hN : 3 ≤ N := by omega
      have hmem : ∀ z : ℕ → Bool, ((cycleFamily N z)ᶜ).toRelationalConfiguration ∈ FreeClass G := by
        intro z
        rw [toRelationalConfiguration_mem_freeClass_iff, ← compl_compl G,
          compl_mem_freeGraphClass_iff, mem_freeGraphClass_iff]
        refine ⟨fun eGc => ?_⟩
        obtain ⟨k', hk', _⟩ := (cycleGraph_emb_cycleFamily_iff hN hr z).mp ⟨eGc.comp eC⟩
        omega
      have hcount : Countable {S : Set (Language.graph.Formula (Fin 0)) //
          ∃ c ∈ FreeClass G, ∃ a : Fin 0 → ℕ,
            @existentialType Language.graph ℕ c.toStructure 0 a = S} :=
        Set.countable_coe_iff.mpr (hsmall 0)
      let F : (ℕ → Bool) → {S : Set (Language.graph.Formula (Fin 0)) //
          ∃ c ∈ FreeClass G, ∃ a : Fin 0 → ℕ,
            @existentialType Language.graph ℕ c.toStructure 0 a = S} :=
        fun z => ⟨@existentialType Language.graph ℕ
            ((cycleFamily N z)ᶜ).toRelationalConfiguration.toStructure 0 Fin.elim0,
          ⟨((cycleFamily N z)ᶜ).toRelationalConfiguration, hmem z, Fin.elim0, rfl⟩⟩
      have hFinj : Function.Injective F := by
        intro z₁ z₂ hEq
        funext j
        let φ := inducedCopySentence (cycleGraph (N + j))ᶜ
        have hmem_iff : φ ∈ (F z₁).val ↔ φ ∈ (F z₂).val := by rw [hEq]
        have hcomplEmb : ∀ z : ℕ → Bool,
            Nonempty ((cycleGraph (N + j))ᶜ ↪g (cycleFamily N z)ᶜ) ↔
            Nonempty (cycleGraph (N + j) ↪g cycleFamily N z) := fun z =>
          ⟨fun ⟨e⟩ => ⟨{ toFun := e
                         inj' := e.injective
                         map_rel_iff' := fun {u v} => by
                           have h := e.map_rel_iff (a := u) (b := v)
                           simp only [SimpleGraph.compl_adj, ne_eq, e.injective.eq_iff] at h
                           by_cases huv : u = v
                           · subst huv; simp
                           · simp [huv] at h; tauto }⟩,
           fun ⟨e⟩ => ⟨{ toFun := e
                         inj' := e.injective
                         map_rel_iff' := fun {u v} => by
                           have h := e.map_rel_iff (a := u) (b := v)
                           change (e u ≠ e v ∧ ¬ (cycleFamily N z).Adj (e u) (e v)) ↔
                             (u ≠ v ∧ ¬ (cycleGraph (N + j)).Adj u v)
                           simp only [ne_eq, e.injective.eq_iff, h] }⟩⟩
        have h1 : φ ∈ (F z₁).val ↔ z₁ j = true := by
          change (φ.IsExistential ∧ @Formula.Realize Language.graph ℕ
              ((cycleFamily N z₁)ᶜ).toRelationalConfiguration.toStructure (Fin 0) φ Fin.elim0) ↔ _
          rw [toStructure_toRelationalConfiguration, inducedCopySentence_realize_iff,
            hcomplEmb z₁, cycleGraph_emb_cycleFamily_iff hN (by omega) z₁]
          constructor
          · rintro ⟨_, k', hk', hz'⟩
            have : j = k' := by omega
            rwa [this]
          · intro hzk
            exact ⟨inducedCopySentence_isExistential _, j, rfl, hzk⟩
        have h2 : φ ∈ (F z₂).val ↔ z₂ j = true := by
          change (φ.IsExistential ∧ @Formula.Realize Language.graph ℕ
              ((cycleFamily N z₂)ᶜ).toRelationalConfiguration.toStructure (Fin 0) φ Fin.elim0) ↔ _
          rw [toStructure_toRelationalConfiguration, inducedCopySentence_realize_iff,
            hcomplEmb z₂, cycleGraph_emb_cycleFamily_iff hN (by omega) z₂]
          constructor
          · rintro ⟨_, k', hk', hz'⟩
            have : j = k' := by omega
            rwa [this]
          · intro hzk
            exact ⟨inducedCopySentence_isExistential _, j, rfl, hzk⟩
        rw [h1, h2] at hmem_iff
        cases hz₁ : z₁ j <;> cases hz₂ : z₂ j <;> simp_all
      have : Countable (ℕ → Bool) := Function.Injective.countable hFinj
      obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
      obtain ⟨n, hn⟩ := he (fun m => !(e m m))
      have hdiag := congrFun hn n
      cases h : e n n <;> simp [h] at hdiag
  tfae_finish

end Papers.arxiv_2512_09832
