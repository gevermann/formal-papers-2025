module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21304.Dekker

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic

/-!
# The Arbitration-Free Consistency (AFC) Theorem

This module proves the main results of Attiya, Enea, and Román-Calvo, *Arbitration-Free
Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`, Sections 6 and 8):

- `isValidExec_cc_of_rb_eq_so`: Step 2 of Lemma 8.2 (`corollary:afc-theorem:validity-exec-trace`)
  — any receive-free (`rb = so`) execution valid under a consistency model including `RVC` is valid
  under `CC`.
- `exists_available_of_arbitrationFree` and `exists_available_of_basicArbitrationFree`: the
  `(1) ⇒ (2)` direction of Theorem 8.1 (`th:characterization-cons-available`) and Theorem 6.3.
- `no_available_impl_with_ar`: Lemma 8.2 (`lemma:cons-available:3-1` /
  `lemma:cons-available:no-implementation-with-ar`, `main.tex:1186-1220`), proved via all six steps
  of the Dekker-style two-replica program argument.
- `afc_theorem`: Theorem 8.1 (`th:characterization-cons-available`, `main.tex:1170-1179`) — a
  consistency model `C` is arbitration-free w.r.t. `O` iff there exists an available
  `(C, O)`-implementation.
- `arbitrationFree_invariant_across_normalForms`: normal-form invariance of arbitration-freeness
  (`main.tex:1155`).
- `cc_strongest_available`: Corollary 8.3 (`corollary:cc-strongest`, `main.tex:1225-1229`) — `CC`
  is the strongest consistency model admitting an available implementation w.r.t. `O`.

## Main results

- `isValidExec_cc_of_rb_eq_so`: Step 2 (`corollary:afc-theorem:validity-exec-trace`).
- `exists_available_of_arbitrationFree`: `(1) ⇒ (2)` of Theorem 8.1.
- `no_available_impl_with_ar`: Lemma 8.2 (`lemma:cons-available:3-1`).
- `afc_theorem`: Theorem 8.1 (`th:characterization-cons-available`).
- `arbitrationFree_invariant_across_normalForms`: `main.tex:1155`.
- `cc_strongest_available`: Corollary 8.3 (`corollary:cc-strongest`).
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

section MainTheorems

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- **Step 2 of Lemma 8.2 (`corollary:afc-theorem:validity-exec-trace`)**:
If `C` includes `RVC`, `ξ` is valid w.r.t. `(C, O)`, and `ξ.rb = ξ.so` (as holds for any execution
induced by a receive-free trace), then `ξ` is valid w.r.t. `(CC, O)`. -/
theorem isValidExec_cc_of_rb_eq_so {C : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (hValid : OpSpec.IsValidExec C O ξ) (hrb : ξ.rb = ξ.so) :
    OpSpec.IsValidExec ConsistencyModel.CC O ξ := by
  have htg_so : ∀ {a b}, Relation.TransGen ξ.so a b → ξ.so a b := by
    intro a b h
    induction h with
    | single h' => exact h'
    | tail _ h' ih => exact ξ.so_trans _ _ _ ih h'
  apply hValid.of_weaker_local
  · intro e _ x w hw
    rw [ConsistencyModel.mem_ctxtSet_CC_iff] at hw
    exact ConsistencyModel.so_mem_ctxtSet_of_includesRVC hRVC (htg_so (hrb ▸ hw.2.2)) hw.2.1
  · intro e _ x w hw
    rw [ConsistencyModel.mem_ctxtSet_CC_iff]
    exact ⟨ξ.wr_subset x e hw, ξ.wr_writes x e w hw,
      Relation.TransGen.single (ξ.wr_sub_rb x w e hw)⟩

/-- Helper: weakening implementation validity via `O.WrCovered C₁` and `C₁ ≼ C₂`. -/
private theorem isValidImpl_of_weaker_wrCovered {C₁ C₂ : ConsistencyModel}
    {O : OpSpec Id Rep Op Obj Val} {I : StorageImpl Id Rep Op Obj Val}
    (hWr : O.WrCovered C₁)
    (hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    (hValid : IsValidImpl C₂ O I) : IsValidImpl C₁ O I := by
  rw [isValidImpl_iff] at hValid ⊢
  intro P t ht
  obtain ⟨ξ, hind, hξ⟩ := hValid P t ht
  have hξ' := OpSpec.isValidExec_iff.mp hξ
  exact ⟨ξ, hind, hξ.of_weaker_local (fun _ _ x ↦ hWeaker.subset ξ x _)
    (fun e he x ↦ (OpSpec.wrCovered_iff.mp hWr) ξ hξ'.1 hξ'.2.2 e he x)⟩

/-- **Direction `(1) ⇒ (2)` of Theorem 8.1 (`th:characterization-cons-available`)**:
If `C` is arbitration-free w.r.t. `O`, then `ccImpl O` is an available `(C, O)`-implementation. -/
theorem exists_available_of_arbitrationFree {C : ConsistencyModel}
    {O : OpSpec Id Rep Op Obj Val}
    (hWrInv : ∀ C', O.ModelEquiv C' C → O.WrCovered C')
    (hAF : O.IsArbitrationFree C) :
    ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I := by
  obtain ⟨C', hNF, hAllAF⟩ := OpSpec.isArbitrationFree_iff.mp hAF
  have hEq := (OpSpec.isNormalFormOf_iff.mp hNF).2
  have hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C' ConsistencyModel.CC :=
    ConsistencyModel.weakerThan_cc_of_all_arFree hAllAF
  have hWr : O.WrCovered C' := hWrInv C' hEq
  have hValidCC : IsValidImpl ConsistencyModel.CC O (ccImpl O) := ccImpl_isValid_cc O
  have hValidC' : IsValidImpl C' O (ccImpl O) :=
    isValidImpl_of_weaker_wrCovered hWr hWeaker hValidCC
  have hValidC : IsValidImpl C O (ccImpl O) := hValidC'.of_modelEquiv hEq
  exact ⟨ccImpl O, isAvailableImpl_iff.mpr ⟨hValidC, ccImpl_isAvailable O⟩⟩

/-- **Direction `(1) ⇒ (2)` of Theorem 6.3 (`th:characterization-cons-available-lww`)**:
If `C` is basic arbitration-free w.r.t. `O`, then `ccImpl O` is an available
`(C, O)`-implementation. -/
theorem exists_available_of_basicArbitrationFree {C : ConsistencyModel}
    {O : OpSpec Id Rep Op Obj Val}
    (hWrInv : ∀ C', O.ModelEquiv C' C → O.WrCovered C')
    (hAF : O.IsBasicArbitrationFree C) :
    ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I := by
  obtain ⟨C', hNF, hAllAF⟩ := OpSpec.isBasicArbitrationFree_iff.mp hAF
  have hEq := (OpSpec.isBasicNormalFormOf_iff.mp hNF).2
  have hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C' ConsistencyModel.CC :=
    ConsistencyModel.weakerThan_cc_of_all_arFree hAllAF
  have hWr : O.WrCovered C' := hWrInv C' hEq
  have hValidCC : IsValidImpl ConsistencyModel.CC O (ccImpl O) := ccImpl_isValid_cc O
  have hValidC' : IsValidImpl C' O (ccImpl O) :=
    isValidImpl_of_weaker_wrCovered hWr hWeaker hValidCC
  have hValidC : IsValidImpl C O (ccImpl O) := hValidC'.of_modelEquiv hEq
  exact ⟨ccImpl O, isAvailableImpl_iff.mpr ⟨hValidC, ccImpl_isAvailable O⟩⟩

/-- Steps 3–6 of Lemma 8.2 factored for one winning side of the `ar` trichotomy between
`e_{d-1}^{x_A}` (on replica `rA`) and `e_{d-1}^{x_B}` (on replica `rB`). -/
private theorem dekker_winning_side_contradiction
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O)
    {C : ConsistencyModel} {v : VisibilityFormula}
    (hv : v ∈ C) (hsimp : v.IsSimple) (hNonVac : ¬ O.IsVacuous C v) (har : ¬ v.IsArbitrationFree)
    (hCSC : ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C)
    (hLayerPos : 1 ≤ O.layerBound)
    {ξStar : AbstractExecution Id Rep Op Obj Val} {xStar : Obj}
    {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val}
    (hfAt : v.holdsAt ξStar xStar f)
    (hExact : ∀ k : Fin (v.rels.length + 1), (f k).writes xStar ↔ k ∈ v.xConflict)
    (hWrReads : ∀ e ∈ ξStar.events, ∀ y w, w ∈ ξStar.wr y e →
      ∃ id r op wv, e = Event.invoke id r op wv ∧ O.readsOp op y)
    {opStar : Fin (v.rels.length + 1) → Op}
    {idStar : Fin (v.rels.length + 1) → Id}
    {rStar : Fin (v.rels.length + 1) → Rep}
    {wStar : Fin (v.rels.length + 1) → Obj → Option Val}
    (hfEq : ∀ k, f k = Event.invoke (idStar k) (rStar k) (opStar k) (wStar k))
    (hLastRead : O.readsOp (opStar (Fin.last v.rels.length)) xStar)
    {Sstar : Finset Obj}
    (hxStarS : xStar ∈ Sstar)
    (hFootS : ∀ k, sym.footprint (opStar k) ⊆ Sstar)
    {σA σB : Equiv.Perm Obj}
    (hDisjAB : Disjoint (Sstar.map σA.toEmbedding) (Sstar.map σB.toEmbedding))
    {rA rB : Rep} (hrAB : rA ≠ rB)
    {idsA idsB : ℕ → Id} {schedA schedB : List Op}
    {posA : Fin (v.rels.length + 1) → Fin schedA.length}
    {posB : Fin (v.rels.length + 1) → Fin schedB.length}
    (hMonoA : StrictMono posA) (hMonoB : StrictMono posB)
    (hSchedA : ∀ k : Fin (v.rels.length + 1),
      schedA[posA k] = if k.val < v.lastArIdx hsimp har
        then sym.actOp σA (opStar k) else sym.actOp σB (opStar k))
    (hSchedB : ∀ k : Fin (v.rels.length + 1),
      schedB[posB k] = if k.val < v.lastArIdx hsimp har
        then sym.actOp σB (opStar k) else sym.actOp σA (opStar k))
    {ξ : AbstractExecution Id Rep Op Obj Val}
    (hValidC : OpSpec.IsValidExec C O ξ)
    (hValidCC : OpSpec.IsValidExec ConsistencyModel.CC O ξ)
    (hrb : ξ.rb = ξ.so)
    (hMemA : ∀ e, e ∈ localRun O rA idsA schedA ↔ e ∈ ξ.events ∧ e.rep? = some rA)
    (hMemB : ∀ e, e ∈ localRun O rB idsB schedB ↔ e ∈ ξ.events ∧ e.rep? = some rB)
    (hSoA : ∀ (i j : Fin (localRun O rA idsA schedA).length),
      i.val < j.val ↔ ξ.so (localRun O rA idsA schedA)[i] (localRun O rA idsA schedA)[j])
    (hSoB : ∀ (i j : Fin (localRun O rB idsB schedB).length),
      i.val < j.val ↔ ξ.so (localRun O rB idsB schedB)[i] (localRun O rB idsB schedB)[j])
    (hWriteA : ∀ (k : Fin (v.rels.length + 1)) (y : Obj),
      ((localRun O rA idsA schedA)[(posA k).val]'(by
          rw [localRun_length]; exact (posA k).isLt)).writes
        (if k.val < v.lastArIdx hsimp har then σA y else σB y) ↔ (f k).writes y)
    (hWriteB : ∀ (k : Fin (v.rels.length + 1)) (y : Obj),
      ((localRun O rB idsB schedB)[(posB k).val]'(by
          rw [localRun_length]; exact (posB k).isLt)).writes
        (if k.val < v.lastArIdx hsimp har then σB y else σA y) ↔ (f k).writes y)
    (hCorrNoWriteB : ∀ (j : Fin schedB.length), (∀ k, posB k ≠ j) →
      ¬ ((localRun O rB idsB schedB)[j.val]'(by rw [localRun_length]; exact j.isLt)).writes
        (σA xStar))
    (hGapA : ∀ (k : Fin (v.rels.length + 1)) (hk : k.val + 1 < v.rels.length + 1)
      (j : Fin schedA.length), (posA k).val < j.val → j.val < (posA ⟨k.val + 1, hk⟩).val →
      ∀ z ∈ sym.footprint (schedA[posA k]),
        ¬ ((localRun O rA idsA schedA)[j.val]'(by rw [localRun_length]; exact j.isLt)).writes z)
    (hGapB : ∀ (k : Fin (v.rels.length + 1)) (hk : k.val + 1 < v.rels.length + 1)
      (j : Fin schedB.length), (posB k).val < j.val → j.val < (posB ⟨k.val + 1, hk⟩).val →
      ∀ z ∈ sym.footprint (schedB[posB k]),
        ¬ ((localRun O rB idsB schedB)[j.val]'(by rw [localRun_length]; exact j.isLt)).writes z)
    (hArWin : ξ.ar
      ((localRun O rA idsA schedA)[(posA ⟨v.lastArIdx hsimp har - 1, by
        have := VisibilityFormula.lastArIdx_le hsimp har; omega⟩).val]'(by
          rw [localRun_length]; exact (posA _).isLt))
      ((localRun O rB idsB schedB)[(posB ⟨v.lastArIdx hsimp har - 1, by
        have := VisibilityFormula.lastArIdx_le hsimp har; omega⟩).val]'(by
          rw [localRun_length]; exact (posB _).isLt))) :
    False := by
  classical
  let n := v.rels.length
  let d := v.lastArIdx hsimp har
  have hd1 : 1 ≤ d := VisibilityFormula.lastArIdx_pos hsimp har
  have hdn : d ≤ n := VisibilityFormula.lastArIdx_le hsimp har
  let evsA := localRun O rA idsA schedA
  let evsB := localRun O rB idsB schedB
  let xA : Obj := σA xStar
  let g : Fin (n + 1) → Event Id Rep Op Obj Val := fun k ↦
    if k.val < d then
      evsA[(posA k).val]'(by rw [localRun_length]; exact (posA k).isLt)
    else
      evsB[(posB k).val]'(by rw [localRun_length]; exact (posB k).isLt)
  have hg_writes : ∀ (k : Fin (n + 1)) (y : Obj), (g k).writes (σA y) ↔ (f k).writes y := by
    intro k y
    dsimp only [g]
    by_cases hkd : k.val < v.lastArIdx hsimp har
    · have hkd' : k.val < d := hkd
      simp only [hkd', ↓reduceIte]
      have h1 := hWriteA k y
      simp only [hkd, ↓reduceIte] at h1
      exact h1
    · have hkd' : ¬ k.val < d := hkd
      simp only [hkd', ↓reduceIte]
      have h1 := hWriteB k y
      simp only [hkd, ↓reduceIte] at h1
      exact h1
  have hg_mem : ∀ k : Fin (n + 1), g k ∈ ξ.events := by
    intro k
    dsimp only [g]
    by_cases hkd : k.val < d
    · simp only [hkd, ↓reduceIte]
      exact ((hMemA _).mp (List.getElem_mem _)).1
    · simp only [hkd, ↓reduceIte]
      exact ((hMemB _).mp (List.getElem_mem _)).1
  have hg0_eq : g 0 = evsA[(posA 0).val]'(by rw [localRun_length]; exact (posA 0).isLt) := by
    have h0d : (0 : Fin (n + 1)).val < d := by dsimp; omega
    simp only [g, h0d, ↓reduceIte]
  have hgn_eq : g (Fin.last n) =
      evsB[(posB (Fin.last n)).val]'(by rw [localRun_length]; exact (posB _).isLt) := by
    have hnd : ¬ (Fin.last n).val < d := by simp only [Fin.val_last]; omega
    simp only [g, hnd, ↓reduceIte]
  have hg0_rep : (g 0).rep? = some rA := by
    rw [hg0_eq]; exact localRun_rep_eq O rA idsA schedA (List.getElem_mem _)
  have hgn_rep : (g (Fin.last n)).rep? = some rB := by
    rw [hgn_eq]; exact localRun_rep_eq O rB idsB schedB (List.getElem_mem _)
  have hg0_neInit : g 0 ≠ Event.init := by
    intro h; rw [h, Event.rep?_init] at hg0_rep; cases hg0_rep
  have hgn_invoke : ∃ wN, g (Fin.last n) =
      Event.invoke (idsB (posB (Fin.last n)).val) rB (sym.actOp σA (opStar (Fin.last n))) wN := by
    rw [hgn_eq]
    have hget := localRun_getElem O rB idsB schedB (posB (Fin.last n)).val (posB (Fin.last n)).isLt
    have hnd : ¬ (Fin.last n).val < v.lastArIdx hsimp har := by simp only [Fin.val_last]; omega
    have hsch := hSchedB (Fin.last n)
    simp only [hnd, ↓reduceIte, Fin.getElem_fin] at hsch
    refine ⟨localWval O (evsB.take (posB (Fin.last n)).val) (sym.actOp σA (opStar (Fin.last n))),
      ?_⟩
    dsimp only [evsB]
    rw [hget, hsch]
  obtain ⟨wN, hgn_inv⟩ := hgn_invoke
  have hgn_reads : O.readsOp (sym.actOp σA (opStar (Fin.last n))) xA :=
    (sym.readsOp_actOp σA (opStar (Fin.last n)) xStar).mpr hLastRead
  -- **Step 3**: `v.holdsAt ξ xA g`, hence `g 0 ∈ ctxtSet C ξ xA (g (Fin.last n))`.
  have hg_holdsAt : v.holdsAt ξ xA g := by
    rw [VisibilityFormula.holdsAt_iff]
    have hfAt' := VisibilityFormula.holdsAt_iff.mp hfAt
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hbr_eq := VisibilityFormula.rels_eq_baseRelAt hsimp i
      rw [hbr_eq, RelExpr.eval_base]
      have hfi := hfAt'.1 i
      rw [hbr_eq, RelExpr.eval_base] at hfi
      by_cases hi1 : i.val + 1 < d
      · have hid : i.val < d := by omega
        have hg_i : g i.castSucc =
            evsA[(posA i.castSucc).val]'(by rw [localRun_length]; exact (posA _).isLt) := by
          simp only [g, Fin.val_castSucc, hid, ↓reduceIte]
        have hg_si : g i.succ =
            evsA[(posA i.succ).val]'(by rw [localRun_length]; exact (posA _).isLt) := by
          simp only [g, Fin.val_succ, hi1, ↓reduceIte]
        have hpos_lt : (posA i.castSucc).val < (posA i.succ).val :=
          hMonoA (show i.castSucc < i.succ by simp [Fin.lt_def])
        have hso_step : ξ.so (g i.castSucc) (g i.succ) := by
          rw [hg_i, hg_si]
          exact (hSoA ⟨(posA i.castSucc).val, by rw [localRun_length]; exact (posA _).isLt⟩
            ⟨(posA i.succ).val, by rw [localRun_length]; exact (posA _).isLt⟩).mp hpos_lt
        cases hb : v.baseRelAt hsimp i with
        | so => rw [BaseRel.eval_so]; exact hso_step
        | rb => rw [BaseRel.eval_rb]; exact ξ.so_sub_rb _ _ hso_step
        | ar => rw [BaseRel.eval_ar]; exact ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ hso_step)
        | wr =>
          rw [hb, BaseRel.eval_wr, History.wrRel_iff] at hfi
          obtain ⟨z, hz⟩ := hfi
          have hz_write : (f i.castSucc).writes z := ξStar.wr_writes z _ _ hz
          have hz_read : O.readsOp (opStar i.succ) z := by
            obtain ⟨id', r', op', w', hEq, hread'⟩ :=
              hWrReads (f i.succ) (VisibilityFormula.holdsAt_mem_events hfAt i.succ) z _ hz
            rw [hfEq i.succ] at hEq
            injection hEq with _ _ hopEq _
            exact hopEq ▸ hread'
          have hgz_write : (g i.castSucc).writes (σA z) := (hg_writes i.castSucc z).mpr hz_write
          have hsch_i : schedA[posA i.castSucc] = sym.actOp σA (opStar i.castSucc) := by
            have h1 := hSchedA i.castSucc
            have hlt : i.castSucc.val < v.lastArIdx hsimp har := by simpa using hid
            simpa only [hlt, ↓reduceIte] using h1
          have hsch_si : schedA[posA i.succ] = sym.actOp σA (opStar i.succ) := by
            have h1 := hSchedA i.succ
            have hlt : i.succ.val < v.lastArIdx hsimp har := by simpa using hi1
            simpa only [hlt, ↓reduceIte] using h1
          have hz_foot : σA z ∈ sym.footprint (schedA[posA i.castSucc]) := by
            by_contra hnotF
            have hW_none := sym.localRun_not_writes_of_not_mem_footprint rA idsA schedA
              (posA i.castSucc).isLt (by simpa only [Fin.getElem_fin] using hnotF)
            exact hW_none (hg_i ▸ hgz_write)
          have hsi_ev := localRun_getElem O rA idsA schedA (posA i.succ).val (posA i.succ).isLt
          have hsch_si' : schedA[(posA i.succ).val]'(posA i.succ).isLt =
              sym.actOp σA (opStar i.succ) := by
            simpa only [Fin.getElem_fin] using hsch_si
          have hsi_eq : evsA[(posA i.succ).val]'(by rw [localRun_length]; exact (posA _).isLt) =
              Event.invoke (idsA (posA i.succ).val) rA (sym.actOp σA (opStar i.succ))
                (localWval O (evsA.take (posA i.succ).val) (sym.actOp σA (opStar i.succ))) := by
            dsimp only [evsA]
            rw [hsi_ev, hsch_si']
          have hwr_step : evsA[(posA i.castSucc).val]'(by
                rw [localRun_length]; exact (posA _).isLt) ∈
              ξ.wr (σA z) (evsA[(posA i.succ).val]'(by
                rw [localRun_length]; exact (posA _).isLt)) :=
            local_wr_of_last_write hValidCC hrb hLayerPos rA evsA hMemA hSoA
              (a := ⟨(posA i.castSucc).val, by rw [localRun_length]; exact (posA _).isLt⟩)
              (b := ⟨(posA i.succ).val, by rw [localRun_length]; exact (posA _).isLt⟩)
              hpos_lt hsi_eq ((sym.readsOp_actOp σA _ z).mpr hz_read) (hg_i ▸ hgz_write)
              (fun j h1 h2 ↦ hGapA i.castSucc (by simp [Fin.val_castSucc])
                ⟨j.val, by simpa [evsA, localRun_length] using j.isLt⟩ h1 h2 (σA z) hz_foot)
          rw [BaseRel.eval_wr, History.wrRel_iff, hg_i, hg_si]
          exact ⟨σA z, hwr_step⟩
      · by_cases hi2 : i.val + 1 = d
        · have hrel_ar : v.baseRelAt hsimp i = BaseRel.ar := by
            have h1 := VisibilityFormula.rels_eq_baseRelAt hsimp i
            have h2 := VisibilityFormula.lastArIdx_rel hsimp har
            have hval : i.val = v.lastArIdx hsimp har - 1 := by omega
            have h3 : v.rels[i] = RelExpr.base BaseRel.ar := by
              change v.rels[i.val]'i.isLt = _
              simpa only [hval] using h2
            rw [h3] at h1
            exact RelExpr.base.inj h1.symm
          rw [hrel_ar, BaseRel.eval_ar]
          have hg_i : g i.castSucc = evsA[(posA ⟨d - 1, by omega⟩).val]'(by
              rw [localRun_length]; exact (posA _).isLt) := by
            have hid : i.castSucc.val < d := by simp; omega
            have hcEq : i.castSucc = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hcEq]
            have hid' : (⟨d - 1, by omega⟩ : Fin (n + 1)).val < d := by dsimp; omega
            simp only [g, hid', ↓reduceIte]
          have hg_si : g i.succ = evsB[(posB ⟨d, by omega⟩).val]'(by
              rw [localRun_length]; exact (posB _).isLt) := by
            have hsEq : i.succ = ⟨d, by omega⟩ := Fin.ext (by simp; omega)
            rw [hsEq]
            have hnd' : ¬ (⟨d, by omega⟩ : Fin (n + 1)).val < d := by dsimp; omega
            simp only [g, hnd', ↓reduceIte]
          have hpos_B : (posB ⟨d - 1, by omega⟩).val < (posB ⟨d, by omega⟩).val :=
            hMonoB (by simp [Fin.lt_def]; omega)
          have hso_B : ξ.so
              (evsB[(posB ⟨d - 1, by omega⟩).val]'(by rw [localRun_length]; exact (posB _).isLt))
              (evsB[(posB ⟨d, by omega⟩).val]'(by rw [localRun_length]; exact (posB _).isLt)) :=
            (hSoB ⟨(posB ⟨d - 1, by omega⟩).val, by rw [localRun_length]; exact (posB _).isLt⟩
              ⟨(posB ⟨d, by omega⟩).val, by rw [localRun_length]; exact (posB _).isLt⟩).mp hpos_B
          rw [hg_i, hg_si]
          exact ξ.ar_trans _ _ _ hArWin (ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ hso_B))
        · have hid : ¬ i.val < d := by omega
          have hsid : ¬ i.succ.val < d := by simp; omega
          have hg_i : g i.castSucc =
              evsB[(posB i.castSucc).val]'(by rw [localRun_length]; exact (posB _).isLt) := by
            simp only [g, Fin.val_castSucc, hid, ↓reduceIte]
          have hg_si : g i.succ =
              evsB[(posB i.succ).val]'(by rw [localRun_length]; exact (posB _).isLt) := by
            simp only [g, hsid, ↓reduceIte]
          have hpos_lt : (posB i.castSucc).val < (posB i.succ).val :=
            hMonoB (show i.castSucc < i.succ by simp [Fin.lt_def])
          have hso_step : ξ.so (g i.castSucc) (g i.succ) := by
            rw [hg_i, hg_si]
            exact (hSoB ⟨(posB i.castSucc).val, by rw [localRun_length]; exact (posB _).isLt⟩
              ⟨(posB i.succ).val, by rw [localRun_length]; exact (posB _).isLt⟩).mp hpos_lt
          cases hb : v.baseRelAt hsimp i with
          | so => rw [BaseRel.eval_so]; exact hso_step
          | rb => rw [BaseRel.eval_rb]; exact ξ.so_sub_rb _ _ hso_step
          | ar => rw [BaseRel.eval_ar]; exact ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ hso_step)
          | wr =>
            rw [hb, BaseRel.eval_wr, History.wrRel_iff] at hfi
            obtain ⟨z, hz⟩ := hfi
            have hz_write : (f i.castSucc).writes z := ξStar.wr_writes z _ _ hz
            have hz_read : O.readsOp (opStar i.succ) z := by
              obtain ⟨id', r', op', w', hEq, hread'⟩ :=
                hWrReads (f i.succ) (VisibilityFormula.holdsAt_mem_events hfAt i.succ) z _ hz
              rw [hfEq i.succ] at hEq
              injection hEq with _ _ hopEq _
              exact hopEq ▸ hread'
            have hgz_write : (g i.castSucc).writes (σA z) := (hg_writes i.castSucc z).mpr hz_write
            have hsch_i : schedB[posB i.castSucc] = sym.actOp σA (opStar i.castSucc) := by
              have h1 := hSchedB i.castSucc
              have hge : ¬ i.castSucc.val < v.lastArIdx hsimp har := by simpa using hid
              simpa only [hge, ↓reduceIte] using h1
            have hsch_si : schedB[posB i.succ] = sym.actOp σA (opStar i.succ) := by
              have h1 := hSchedB i.succ
              have hge : ¬ i.succ.val < v.lastArIdx hsimp har := hsid
              simpa only [hge, ↓reduceIte] using h1
            have hz_foot : σA z ∈ sym.footprint (schedB[posB i.castSucc]) := by
              by_contra hnotF
              have hW_none := sym.localRun_not_writes_of_not_mem_footprint rB idsB schedB
                (posB i.castSucc).isLt (by simpa only [Fin.getElem_fin] using hnotF)
              exact hW_none (hg_i ▸ hgz_write)
            have hsi_ev := localRun_getElem O rB idsB schedB (posB i.succ).val (posB i.succ).isLt
            have hsch_si' : schedB[(posB i.succ).val]'(posB i.succ).isLt =
                sym.actOp σA (opStar i.succ) := by
              simpa only [Fin.getElem_fin] using hsch_si
            have hsi_eq : evsB[(posB i.succ).val]'(by rw [localRun_length]; exact (posB _).isLt) =
                Event.invoke (idsB (posB i.succ).val) rB (sym.actOp σA (opStar i.succ))
                  (localWval O (evsB.take (posB i.succ).val) (sym.actOp σA (opStar i.succ))) := by
              dsimp only [evsB]
              rw [hsi_ev, hsch_si']
            have hwr_step : evsB[(posB i.castSucc).val]'(by
                  rw [localRun_length]; exact (posB _).isLt) ∈
                ξ.wr (σA z) (evsB[(posB i.succ).val]'(by
                  rw [localRun_length]; exact (posB _).isLt)) :=
              local_wr_of_last_write hValidCC hrb hLayerPos rB evsB hMemB hSoB
                (a := ⟨(posB i.castSucc).val, by rw [localRun_length]; exact (posB _).isLt⟩)
                (b := ⟨(posB i.succ).val, by rw [localRun_length]; exact (posB _).isLt⟩)
                hpos_lt hsi_eq ((sym.readsOp_actOp σA _ z).mpr hz_read) (hg_i ▸ hgz_write)
                (fun j h1 h2 ↦ hGapB i.castSucc (by simp [Fin.val_castSucc])
                  ⟨j.val, by simpa [evsB, localRun_length] using j.isLt⟩ h1 h2 (σA z) hz_foot)
            rw [BaseRel.eval_wr, History.wrRel_iff, hg_i, hg_si]
            exact ⟨σA z, hwr_step⟩
    · intro k hk
      exact (hg_writes k xStar).mpr (hfAt'.2.1 k hk)
    · intro E hE
      obtain ⟨yE, hyE⟩ := hfAt'.2.2 E hE
      exact ⟨σA yE, fun k hk ↦ (hg_writes k yE).mpr (hyE k hk)⟩
  have hg0_ctxt : g 0 ∈ ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n)) :=
    ConsistencyModel.mem_ctxtSet_iff.mpr
      ⟨hg_mem 0, Or.inr ⟨v, hv, VisibilityFormula.holds_iff.mpr ⟨g, rfl, rfl, hg_holdsAt⟩⟩⟩
  have hgn_wr_eq : ξ.wr xA (g (Fin.last n)) =
      topLayers (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n)))
        (OpSpec.execRel ξ O.layerOrder) O.layerBound := by
    have h1 := (OpSpec.isValidExec_iff.mp hValidC).2.1 (g (Fin.last n)) (hg_mem (Fin.last n)) xA
    rw [hgn_inv, OpSpec.rspec_invoke_of_reads O hgn_reads, OpSpec.layerOrder_rel_ctxt,
      ConsistencyModel.ctxt_events, ← hgn_inv] at h1
    exact h1
  have hg0_not_wr : g 0 ∉ ξ.wr xA (g (Fin.last n)) := by
    intro hwr0
    have hso0 : ξ.so (g 0) (g (Fin.last n)) := hrb ▸ ξ.wr_sub_rb xA _ _ hwr0
    have hrep := ξ.so_same_rep (g 0) (g (Fin.last n)) hso0 hg0_neInit
    rw [hg0_rep, hgn_rep] at hrep
    exact hrAB (Option.some.inj hrep)
  have htg_so : ∀ {a b}, Relation.TransGen ξ.so a b → ξ.so a b := by
    intro a b h
    induction h with
    | single h' => exact h'
    | tail _ h' ih => exact ξ.so_trans _ _ _ ih h'
  -- **Step 4**: `O.layerOrder = LayerOrder.ar` (`proposition:general-normal-form:stratified-ar`).
  have hLayerAr : O.layerOrder = LayerOrder.ar := by
    cases hlo : O.layerOrder with
    | ar => rfl
    | rbTrans =>
      exfalso
      let U : Set (Event Id Rep Op Obj Val) :=
        { u ∈ ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n)) |
          u = g 0 ∨ Relation.TransGen ξ.rb (g 0) u }
      have hFinC : (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n))).Finite := by
        rw [← ConsistencyModel.ctxt_events C]
        exact (ConsistencyModel.ctxt C ξ xA (g (Fin.last n))).events_finite
      have hFinU : U.Finite := hFinC.subset (fun _ h ↦ h.1)
      have hNeU : U.Nonempty := ⟨g 0, hg0_ctxt, Or.inl rfl⟩
      have hRbIrrefl : ∀ a, ¬ Relation.TransGen ξ.rb a a := fun a h ↦
        ξ.ar_irrefl a (ξ.rb_transGen_sub_ar h)
      have hRbTrans : ∀ a b c, Relation.TransGen ξ.rb a b → Relation.TransGen ξ.rb b c →
          Relation.TransGen ξ.rb a c := fun _ _ _ ↦ Relation.TransGen.trans
      obtain ⟨m, hmU, hmMaxU⟩ :=
        exists_maximal_of_finite hFinU (fun a _ ↦ hRbIrrefl a)
          (fun a _ b _ c _ ↦ hRbTrans a b c) hNeU
      have hmMaxC : ∀ y ∈ ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n)),
          ¬ Relation.TransGen ξ.rb m y := by
        intro y hyC hmy
        have hyU : y ∈ U := by
          refine ⟨hyC, Or.inr ?_⟩
          rcases hmU.2 with rfl | hgm
          · exact hmy
          · exact Relation.TransGen.trans hgm hmy
        exact hmMaxU y hyU hmy
      have hlay_m : layer (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n)))
          (Relation.TransGen ξ.rb) m = 1 :=
        layer_eq_one_of_maximal hFinC (fun a _ ↦ hRbIrrefl a)
          (fun a _ b _ c _ ↦ hRbTrans a b c) hmU.1 hmMaxC
      have hm_wr : m ∈ ξ.wr xA (g (Fin.last n)) := by
        rw [hgn_wr_eq, hlo, OpSpec.execRel_rbTrans, mem_topLayers_iff, hlay_m]
        exact ⟨hmU.1, hLayerPos⟩
      have hso_mn : ξ.so m (g (Fin.last n)) := hrb ▸ ξ.wr_sub_rb xA _ _ hm_wr
      have hm_repA : m.rep? = some rA := by
        rcases hmU.2 with rfl | hgm
        · exact hg0_rep
        · have hso_gm : ξ.so (g 0) m := htg_so (hrb ▸ hgm)
          exact (ξ.so_same_rep (g 0) m hso_gm hg0_neInit).symm.trans hg0_rep
      have hm_neInit : m ≠ Event.init := by
        intro h; rw [h, Event.rep?_init] at hm_repA; cases hm_repA
      have hm_repB : m.rep? = some rB :=
        (ξ.so_same_rep m (g (Fin.last n)) hso_mn hm_neInit).trans hgn_rep
      rw [hm_repA] at hm_repB
      exact hrAB (Option.some.inj hm_repB)
  -- **Step 5**: `O.layerBound ≤ numArFreeSuffixes v`
  -- (`proposition:general-normal-form:k-suffixes`).
  have hBound : O.layerBound ≤ (v.numArFreeSuffixes hsimp har : ℕ∞) := by
    have hFinC : (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n))).Finite := by
      rw [← ConsistencyModel.ctxt_events C]
      exact (ConsistencyModel.ctxt C ξ xA (g (Fin.last n))).events_finite
    have hwr_top : ξ.wr xA (g (Fin.last n)) =
        topLayers (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n))) ξ.ar O.layerBound := by
      rw [hgn_wr_eq, hLayerAr, OpSpec.execRel_ar]
    let Simg : Finset (Event Id Rep Op Obj Val) := (v.arFreeSuffixIndices hsimp har).image g
    have hwr_sub : ξ.wr xA (g (Fin.last n)) ⊆ (Simg : Set (Event Id Rep Op Obj Val)) := by
      intro w hw
      have hwE : w ∈ ξ.events := ξ.wr_subset xA _ hw
      have hwW : w.writes xA := ξ.wr_writes xA _ w hw
      have hwNeInit : w ≠ Event.init := by
        intro hEq
        subst hEq
        have hinit_top : Event.init ∈
            topLayers (ConsistencyModel.ctxtSet C ξ xA (g (Fin.last n))) ξ.ar O.layerBound :=
          hwr_top ▸ hw
        have hg0_top := topLayers_upward_closed hFinC
          (fun a _ ↦ ξ.ar_irrefl a) (fun a _ b _ c _ ↦ ξ.ar_trans a b c)
          hinit_top hg0_ctxt (ξ.init_ar (hg_mem 0) hg0_neInit)
        exact hg0_not_wr (hwr_top.symm ▸ hg0_top)
      have hso_wn : ξ.so w (g (Fin.last n)) := hrb ▸ ξ.wr_sub_rb xA _ _ hw
      have hwRepB : w.rep? = some rB :=
        (ξ.so_same_rep w (g (Fin.last n)) hso_wn hwNeInit).trans hgn_rep
      have hwInB : w ∈ evsB := (hMemB w).mpr ⟨hwE, hwRepB⟩
      obtain ⟨j, hjB, rfl⟩ := List.getElem_of_mem hwInB
      have hjSch : j < schedB.length := by simpa [evsB, localRun_length] using hjB
      have hj_lt_last : j < (posB (Fin.last n)).val := by
        rw [hgn_eq] at hso_wn
        exact (hSoB ⟨j, hjB⟩ ⟨(posB (Fin.last n)).val,
          by rw [localRun_length]; exact (posB _).isLt⟩).mpr hso_wn
      have hex_k : ∃ k : Fin (n + 1), posB k = ⟨j, hjSch⟩ := by
        by_contra hno
        push Not at hno
        exact hCorrNoWriteB ⟨j, hjSch⟩ hno hwW
      obtain ⟨k, hkEq⟩ := hex_k
      have hk_lt_n : k.val < n := by
        by_contra hge
        have hkn : k = Fin.last n := Fin.ext (by simp; omega)
        subst hkn
        have hval : (posB (Fin.last n)).val = j := by simpa using congrArg Fin.val hkEq
        omega
      have hk_ge_d : d ≤ k.val := by
        by_contra hlt
        have hlt' : k.val < v.lastArIdx hsimp har := Nat.lt_of_not_ge hlt
        have hsch_k : schedB[posB k] = sym.actOp σB (opStar k) := by
          have h1 := hSchedB k
          simpa only [hlt', ↓reduceIte] using h1
        have hsch_j : schedB[j]'hjSch = sym.actOp σB (opStar k) := by
          have h1 : (⟨j, hjSch⟩ : Fin schedB.length) = posB k := hkEq.symm
          simpa only [Fin.getElem_fin, ← h1] using hsch_k
        have hxA_not_foot : xA ∉ sym.footprint (schedB[j]'hjSch) := by
          rw [hsch_j, sym.footprint_actOp]
          intro hmem
          have h1 : xA ∈ Sstar.map σA.toEmbedding :=
            Finset.mem_map.mpr ⟨xStar, hxStarS, rfl⟩
          have h2 : xA ∈ Sstar.map σB.toEmbedding :=
            Finset.map_subset_map.mpr (hFootS k) hmem
          exact Finset.disjoint_left.mp hDisjAB h1 h2
        exact sym.localRun_not_writes_of_not_mem_footprint rB idsB schedB hjSch hxA_not_foot hwW
      have hgk_eq : evsB[j]'hjB = g k := by
        have hnd : ¬ k.val < d := by omega
        have hjVal : (posB k).val = j := congrArg Fin.val hkEq
        simp only [g, hnd, ↓reduceIte, hjVal]
      have hk_xC : k ∈ v.xConflict := by
        rw [hgk_eq, hg_writes k xStar, hExact k] at hwW
        exact hwW
      have hk_suf : k ∈ v.arFreeSuffixIndices hsimp har :=
        VisibilityFormula.mem_arFreeSuffixIndices_iff.mpr ⟨hk_xC, hk_ge_d, hk_lt_n⟩
      rw [hgk_eq, Finset.mem_coe, Finset.mem_image]
      exact ⟨k, hk_suf, rfl⟩
    have hle_ncard : O.layerBound ≤ ((Simg : Set (Event Id Rep Op Obj Val)).ncard : ℕ∞) :=
      layerBound_le_ncard_of_not_mem hFinC Simg.finite_toSet
        (fun a _ ↦ ξ.ar_irrefl a)
        (fun a _ b _ c _ ↦ ξ.ar_trans a b c)
        (fun a ha b hb ↦ ξ.ar_total a (ConsistencyModel.mem_ctxtSet_iff.mp ha).1
          b (ConsistencyModel.mem_ctxtSet_iff.mp hb).1)
        hg0_ctxt (hwr_top ▸ hg0_not_wr) (hwr_top ▸ hwr_sub)
    have hncard_le : (Simg : Set (Event Id Rep Op Obj Val)).ncard ≤
        v.numArFreeSuffixes hsimp har := by
      calc
        (Simg : Set (Event Id Rep Op Obj Val)).ncard = Simg.card := Set.ncard_coe_finset Simg
        _ ≤ (v.arFreeSuffixIndices hsimp har).card := Finset.card_image_le
        _ = v.numArFreeSuffixes hsimp har :=
          (VisibilityFormula.numArFreeSuffixes_eq_card v hsimp har).symm
    exact le_trans hle_ncard (by exact_mod_cast hncard_le)
  -- **Step 6**: `isVacuous_of_layerBound_le_suffixes` yields `O.IsVacuous C v`, contradiction.
  have hVac : O.IsVacuous C v :=
    OpSpec.isVacuous_of_layerBound_le_suffixes hsimp har
      (fun ξ' x' f' hf' j hj ↦ hCSC.mem ξ' x' hv hsimp har hf' hj) hLayerAr hBound
  exact hNonVac hVac

/-- Core engine for Lemma 8.2, parameterized by the Step 2 receive-free `CC`-validity property so
it applies directly both to `C` with `IncludesRVC C` and to any normal form `C'` equivalent to a
model `C₀` with `IncludesRVC C₀`. -/
private theorem no_available_impl_with_ar_core [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym)
    {C : ConsistencyModel}
    (hCC_step2 : ∀ ξ : AbstractExecution Id Rep Op Obj Val,
      OpSpec.IsValidExec C O ξ → ξ.rb = ξ.so → OpSpec.IsValidExec ConsistencyModel.CC O ξ)
    (hCSC : ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C)
    {v : VisibilityFormula}
    (hv : v ∈ C) (hsimp : v.IsSimple) (hcm : O.IsConflictMaximal C v)
    (hNonVac : ¬ O.IsVacuous C v) (har : ¬ v.IsArbitrationFree) :
    ¬ ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I := by
  classical
  rintro ⟨I, hAvImpl⟩
  obtain ⟨hValidI, hAvI⟩ := isAvailableImpl_iff.mp hAvImpl
  obtain ⟨hLayerPos, ξStar, xStar, f, hValidDisj, hfAt, hNoInit, hExact,
    ⟨idL, rL, opL, wL, hLastEq, hLastRead0⟩⟩ := O.conflictMaximal_exact_witness hv hcm
  have hMemStar : ∀ e ∈ ξStar.events, O.MemEvent e := by
    rcases hValidDisj with h | h <;> exact (OpSpec.isValidExec_iff.mp h).1
  have hWvalStar : ∀ e ∈ ξStar.events, ∀ y,
      e.wvalOf O.initVal y = O.expectedWval e y (O.readPairs ξStar y e) := by
    rcases hValidDisj with h | h <;> exact (OpSpec.isValidExec_iff.mp h).2.2
  have hWrReads : ∀ e ∈ ξStar.events, ∀ y w, w ∈ ξStar.wr y e →
      ∃ id r op wv, e = Event.invoke id r op wv ∧ O.readsOp op y := by
    intro e he y w hw
    have hrsp : ∀ (M : ConsistencyModel),
        ξStar.wr y e = O.rspec e y (ConsistencyModel.ctxt M ξStar y e) →
        ∃ id r op wv, e = Event.invoke id r op wv ∧ O.readsOp op y := by
      intro M hEq
      rw [hEq] at hw
      cases e with
      | init => rw [OpSpec.rspec_init] at hw; exact hw.elim
      | invoke id r op wv =>
        by_cases hread : O.readsOp op y
        · exact ⟨id, r, op, wv, rfl, hread⟩
        · rw [OpSpec.rspec_invoke_of_not_reads O hread] at hw; exact hw.elim
    rcases hValidDisj with h | h
    · exact hrsp C ((OpSpec.isValidExec_iff.mp h).2.1 e he y)
    · exact hrsp _ ((OpSpec.isValidExec_iff.mp h).2.1 e he y)
  have hex_inv : ∀ k : Fin (v.rels.length + 1),
      ∃ (id : Id) (r : Rep) (op : Op) (w : Obj → Option Val),
        f k = Event.invoke id r op w ∧ op ∈ O.allowedOps := by
    intro k
    have hmem : f k ∈ ξStar.events := VisibilityFormula.holdsAt_mem_events hfAt k
    have hme := hMemStar (f k) hmem
    cases hfk : f k with
    | init => exact (hNoInit k hfk).elim
    | invoke id r op w =>
      rw [hfk, OpSpec.memEvent_invoke] at hme
      exact ⟨id, r, op, w, rfl, hme⟩
  let idStar : Fin (v.rels.length + 1) → Id := fun k ↦ (hex_inv k).choose
  let rStar : Fin (v.rels.length + 1) → Rep := fun k ↦ (hex_inv k).choose_spec.choose
  let opStar : Fin (v.rels.length + 1) → Op := fun k ↦ (hex_inv k).choose_spec.choose_spec.choose
  let wStar : Fin (v.rels.length + 1) → Obj → Option Val :=
    fun k ↦ (hex_inv k).choose_spec.choose_spec.choose_spec.choose
  have hfEq : ∀ k, f k = Event.invoke (idStar k) (rStar k) (opStar k) (wStar k) :=
    fun k ↦ (hex_inv k).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hAllowStar : ∀ k, opStar k ∈ O.allowedOps :=
    fun k ↦ (hex_inv k).choose_spec.choose_spec.choose_spec.choose_spec.2
  have hLastRead : O.readsOp (opStar (Fin.last v.rels.length)) xStar := by
    have hEq := (hfEq (Fin.last v.rels.length)).symm.trans hLastEq
    injection hEq with _ _ hopEq _
    exact hopEq.symm ▸ hLastRead0
  have hf_writes_iff : ∀ (k : Fin (v.rels.length + 1)) (y : Obj),
      (f k).writes y ↔
        (O.wspec (opStar k) y (O.extract (opStar k) y (O.readPairs ξStar y (f k)))).isSome := by
    intro k y
    have hmem := VisibilityFormula.holdsAt_mem_events hfAt k
    have hw := hWvalStar (f k) hmem y
    rw [hfEq k, Event.wvalOf_invoke, OpSpec.expectedWval_invoke, ← hfEq k] at hw
    rw [hfEq k, Event.writes_invoke, hw, ← hfEq k]
  let d := v.lastArIdx hsimp har
  let Sstar : Finset Obj :=
    insert xStar (Finset.univ.biUnion fun k : Fin (v.rels.length + 1) ↦ sym.footprint (opStar k))
  have hxStarS : xStar ∈ Sstar := Finset.mem_insert_self _ _
  have hFootS : ∀ k, sym.footprint (opStar k) ⊆ Sstar := fun k x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)
  obtain ⟨σ, hDisjS⟩ := exists_disjoint_perm Sstar
  have hDisj01 :
      Disjoint (Sstar.map (1 : Equiv.Perm Obj).toEmbedding) (Sstar.map σ.toEmbedding) := by
    have hmap1 : Sstar.map (1 : Equiv.Perm Obj).toEmbedding = Sstar := by
      ext x
      simp [Equiv.Perm.one_def]
    rw [hmap1]
    exact hDisjS
  obtain ⟨r₀, r₁, hr01⟩ := exists_pair_ne Rep
  let emb := Infinite.natEmbedding Id
  let ids₀ : ℕ → Id := fun k ↦ emb (2 * k)
  let ids₁ : ℕ → Id := fun k ↦ emb (2 * k + 1)
  have hInj₀ : Function.Injective ids₀ := fun a b h ↦ by
    have := emb.injective h; omega
  have hInj₁ : Function.Injective ids₁ := fun a b h ↦ by
    have := emb.injective h; omega
  have hDisjIds : ∀ i j, ids₀ i ≠ ids₁ j := fun i j h ↦ by
    have := emb.injective h; omega
  let ops₀ : Fin (v.rels.length + 1) → Op := fun k ↦
    if k.val < d then sym.actOp 1 (opStar k) else sym.actOp σ (opStar k)
  let ops₁ : Fin (v.rels.length + 1) → Op := fun k ↦
    if k.val < d then sym.actOp σ (opStar k) else sym.actOp 1 (opStar k)
  have hAllowOps₀ : ∀ k, ops₀ k ∈ O.allowedOps := by
    intro k; dsimp only [ops₀]; split_ifs
    · exact sym.actOp_allowed 1 (hAllowStar k)
    · exact sym.actOp_allowed σ (hAllowStar k)
  have hAllowOps₁ : ∀ k, ops₁ k ∈ O.allowedOps := by
    intro k; dsimp only [ops₁]; split_ifs
    · exact sym.actOp_allowed σ (hAllowStar k)
    · exact sym.actOp_allowed 1 (hAllowStar k)
  let P₀ : Fin (v.rels.length + 1) → Obj → Set (Event Id Rep Op Obj Val × Val) := fun k y ↦
    if k.val < d then O.readPairs ξStar y (f k) else O.readPairs ξStar (σ.symm y) (f k)
  let P₁ : Fin (v.rels.length + 1) → Obj → Set (Event Id Rep Op Obj Val × Val) := fun k y ↦
    if k.val < d then O.readPairs ξStar (σ.symm y) (f k) else O.readPairs ξStar y (f k)
  let F : Finset Obj := {xStar, σ xStar}
  let Z₀ : Fin (v.rels.length + 1) → Finset Obj := fun k ↦ sym.footprint (ops₀ k)
  let Z₁ : Fin (v.rels.length + 1) → Finset Obj := fun k ↦ sym.footprint (ops₁ k)
  obtain ⟨sched₀, pos₀, hAllowS₀, hMono₀, hSched₀, hRun₀⟩ :=
    hCorr.correct (v.rels.length + 1) ops₀ hAllowOps₀ P₀ F Z₀
  obtain ⟨sched₁, pos₁, hAllowS₁, hMono₁, hSched₁, hRun₁⟩ :=
    hCorr.correct (v.rels.length + 1) ops₁ hAllowOps₁ P₁ F Z₁
  let P := twoReplicaProgram O r₀ r₁ hr01 ids₀ ids₁ hInj₀ hInj₁ hDisjIds
    sched₀ sched₁ hAllowS₀ hAllowS₁
  -- **Step 1**: obtain a finite receive-free trace reaching a terminal state of `P`.
  obtain ⟨t, s, q, hmtr, hterm, hnr⟩ := exists_terminal_no_recv_trace hAvI P
  -- **Step 2**: obtain an induced execution `ξ` valid under `(C, O)` and hence `(CC, O)`.
  obtain ⟨ξ, hind, hValidξ⟩ := (isValidImpl_iff.mp hValidI) P t ⟨(s, q), hmtr⟩
  have hrb : ξ.rb = ξ.so := hind.rb_eq_so_of_no_recv hnr
  have hValidCC : OpSpec.IsValidExec ConsistencyModel.CC O ξ := hCC_step2 ξ hValidξ hrb
  obtain ⟨hMem₀, hMem₁, _, hSo₀, hSo₁⟩ :=
    twoReplicaProgram_terminal_exec hr01 hInj₀ hInj₁ hDisjIds hAllowS₀ hAllowS₁ hmtr hterm hnr
      hind hValidCC
  obtain ⟨hW₀, hF₀, hG₀⟩ := hRun₀ r₀ ids₀ hInj₀
  obtain ⟨hW₁, hF₁, hG₁⟩ := hRun₁ r₁ ids₁ hInj₁
  have hWrite₀ : ∀ (k : Fin (v.rels.length + 1)) (y : Obj),
      ((localRun O r₀ ids₀ sched₀)[(pos₀ k).val]'(by
          rw [localRun_length]; exact (pos₀ k).isLt)).writes
        (if k.val < d then (1 : Equiv.Perm Obj) y else σ y) ↔ (f k).writes y := by
    intro k y
    rw [hW₀ k _]
    by_cases hkd : k.val < d
    · simp only [hkd, ↓reduceIte, ops₀, P₀]
      exact (sym.wspec_isSome_actOp 1 (opStar k) y _).trans (hf_writes_iff k y).symm
    · simp only [hkd, ↓reduceIte, ops₀, P₀, Equiv.symm_apply_apply]
      exact (sym.wspec_isSome_actOp σ (opStar k) y _).trans (hf_writes_iff k y).symm
  have hWrite₁ : ∀ (k : Fin (v.rels.length + 1)) (y : Obj),
      ((localRun O r₁ ids₁ sched₁)[(pos₁ k).val]'(by
          rw [localRun_length]; exact (pos₁ k).isLt)).writes
        (if k.val < d then σ y else (1 : Equiv.Perm Obj) y) ↔ (f k).writes y := by
    intro k y
    rw [hW₁ k _]
    by_cases hkd : k.val < d
    · simp only [hkd, ↓reduceIte, ops₁, P₁, Equiv.symm_apply_apply]
      exact (sym.wspec_isSome_actOp σ (opStar k) y _).trans (hf_writes_iff k y).symm
    · simp only [hkd, ↓reduceIte, ops₁, P₁]
      exact (sym.wspec_isSome_actOp 1 (opStar k) y _).trans (hf_writes_iff k y).symm
  let idx_dm1 : Fin (v.rels.length + 1) :=
    ⟨d - 1, by have := VisibilityFormula.lastArIdx_le hsimp har; omega⟩
  let eA := (localRun O r₀ ids₀ sched₀)[(pos₀ idx_dm1).val]'(by
    rw [localRun_length]; exact (pos₀ _).isLt)
  let eB := (localRun O r₁ ids₁ sched₁)[(pos₁ idx_dm1).val]'(by
    rw [localRun_length]; exact (pos₁ _).isLt)
  have heA_mem : eA ∈ ξ.events := ((hMem₀ eA).mp (List.getElem_mem _)).1
  have heB_mem : eB ∈ ξ.events := ((hMem₁ eB).mp (List.getElem_mem _)).1
  have heAB_ne : eA ≠ eB := by
    intro hEq
    have h1 : eA.rep? = some r₀ := ((hMem₀ eA).mp (List.getElem_mem _)).2
    have h2 : eB.rep? = some r₁ := ((hMem₁ eB).mp (List.getElem_mem _)).2
    rw [hEq, h2] at h1
    exact hr01 (Option.some.inj h1).symm
  rcases ξ.ar_total eA heA_mem eB heB_mem heAB_ne with hAr01 | hAr10
  · exact dekker_winning_side_contradiction sym hv hsimp hNonVac har hCSC hLayerPos
      hfAt hExact hWrReads hfEq hLastRead hxStarS hFootS hDisj01 hr01 hMono₀ hMono₁
      hSched₀ hSched₁ hValidξ hValidCC hrb hMem₀ hMem₁ hSo₀ hSo₁ hWrite₀ hWrite₁
      (fun j hj ↦ hF₁ j hj xStar (Finset.mem_insert_self _ _))
      (fun k hk j h1 h2 z hz ↦ hG₀ k hk j h1 h2 z (by simpa only [hSched₀ k, Z₀] using hz))
      (fun k hk j h1 h2 z hz ↦ hG₁ k hk j h1 h2 z (by simpa only [hSched₁ k, Z₁] using hz))
      hAr01
  · exact dekker_winning_side_contradiction sym hv hsimp hNonVac har hCSC hLayerPos
      hfAt hExact hWrReads hfEq hLastRead hxStarS hFootS hDisj01.symm hr01.symm hMono₁ hMono₀
      hSched₁ hSched₀ hValidξ hValidCC hrb hMem₁ hMem₀ hSo₁ hSo₀ hWrite₁ hWrite₀
      (fun j hj ↦ hF₀ j hj (σ xStar) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (fun k hk j h1 h2 z hz ↦ hG₁ k hk j h1 h2 z (by simpa only [hSched₁ k, Z₁] using hz))
      (fun k hk j h1 h2 z hz ↦ hG₀ k hk j h1 h2 z (by simpa only [hSched₀ k, Z₀] using hz))
      hAr10

/-- **Lemma 8.2 (`lemma:cons-available:3-1` / `lemma:cons-available:no-implementation-with-ar`,
`main.tex:1186-1220`)**:
If `C` includes `RVC`, is semantically causal-suffix closed, and contains a simple,
conflict-maximal, non-vacuous visibility formula `v` that uses `ar`, then there is no available
`(C, O)`-implementation. -/
theorem no_available_impl_with_ar [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym)
    {C : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (hCSC : ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C)
    {v : VisibilityFormula}
    (hv : v ∈ C) (hsimp : v.IsSimple) (hcm : O.IsConflictMaximal C v)
    (hNonVac : ¬ O.IsVacuous C v) (har : ¬ v.IsArbitrationFree) :
    ¬ ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I :=
  no_available_impl_with_ar_core sym hCorr
    (fun _ hV hrb ↦ isValidExec_cc_of_rb_eq_so hRVC hV hrb)
    hCSC hv hsimp hcm hNonVac har

/-- **Lemma 8.2 (syntactic causal-suffix closure variant)**: convenience corollary accepting
`ConsistencyModel.CausalSuffixClosed C`. -/
theorem no_available_impl_with_ar_of_causalSuffixClosed
    [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym)
    {C : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (hCSC : ConsistencyModel.CausalSuffixClosed C)
    {v : VisibilityFormula}
    (hv : v ∈ C) (hsimp : v.IsSimple) (hcm : O.IsConflictMaximal C v)
    (hNonVac : ¬ O.IsVacuous C v) (har : ¬ v.IsArbitrationFree) :
    ¬ ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I :=
  no_available_impl_with_ar sym hCorr hRVC hCSC.toSem hv hsimp hcm hNonVac har

/-- **Theorem 8.1 — Arbitration-Free Consistency (AFC) (`th:characterization-cons-available`,
`main.tex:1170-1179`)**:
For any generalized storage specification `(C, O)` satisfying the Section 7.2 assumptions
(object symmetry, execution correctors, `RVC ≼ C`, `WrCovered` invariance across `O`-equivalent
models, and semantic causal-suffix closure on normal forms), `C` is arbitration-free w.r.t. `O`
if and only if there exists an available `(C, O)`-implementation. -/
theorem afc_theorem [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym)
    {C : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (hWrInv : ∀ C', O.ModelEquiv C' C → O.WrCovered C')
    (hCSC_nf : ∀ C', O.IsNormalFormOf C' C →
      ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C') :
    O.IsArbitrationFree C ↔ ∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I := by
  constructor
  · exact exists_available_of_arbitrationFree hWrInv
  · rintro ⟨I, hAvImpl⟩
    obtain ⟨C', hNF, _⟩ := O.exists_normalForm hWrInv
    rw [OpSpec.isArbitrationFree_iff]
    refine ⟨C', hNF, ?_⟩
    intro v hv
    by_contra hNotAF
    obtain ⟨hNF', hEq⟩ := OpSpec.isNormalFormOf_iff.mp hNF
    obtain ⟨hsimp, hcm, hNonVac⟩ := (OpSpec.isNormalForm_iff.mp hNF') v hv
    have hAvC' : IsAvailableImpl C' O I := by
      obtain ⟨hValidI, hAvI⟩ := isAvailableImpl_iff.mp hAvImpl
      exact isAvailableImpl_iff.mpr ⟨hValidI.of_modelEquiv (OpSpec.modelEquiv_symm hEq), hAvI⟩
    exact no_available_impl_with_ar_core sym hCorr
      (fun ξ hVC' hrb ↦ isValidExec_cc_of_rb_eq_so hRVC ((hEq.iff ξ).mp hVC') hrb)
      (hCSC_nf C' hNF) hv hsimp hcm hNonVac hNotAF ⟨I, hAvC'⟩

/-- **Normal-form invariance of arbitration-freeness (`main.tex:1155`,
`app:finite-normal-consistency`)**:
If some normal form `C₁` of `C` w.r.t. `O` consists of arbitration-free visibility formulas, then
every causal-suffix-closed normal form `C₂` of `C` consists of arbitration-free formulas. -/
theorem arbitrationFree_invariant_across_normalForms [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym)
    {C C₁ C₂ : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (hWrInv : ∀ C', O.ModelEquiv C' C → O.WrCovered C')
    (hNF₁ : O.IsNormalFormOf C₁ C) (hAF₁ : ∀ v ∈ C₁, v.IsArbitrationFree)
    (hNF₂ : O.IsNormalFormOf C₂ C)
    (hCSC₂ : ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C₂) :
    ∀ v ∈ C₂, v.IsArbitrationFree := by
  obtain ⟨I, hAvImpl⟩ := exists_available_of_arbitrationFree hWrInv
    (OpSpec.isArbitrationFree_iff.mpr ⟨C₁, hNF₁, hAF₁⟩)
  obtain ⟨hValidI, hAvI⟩ := isAvailableImpl_iff.mp hAvImpl
  obtain ⟨hNF₂', hEq₂⟩ := OpSpec.isNormalFormOf_iff.mp hNF₂
  have hAvC₂ : IsAvailableImpl C₂ O I :=
    isAvailableImpl_iff.mpr ⟨hValidI.of_modelEquiv (OpSpec.modelEquiv_symm hEq₂), hAvI⟩
  intro v hv
  by_contra hNotAF
  obtain ⟨hsimp, hcm, hNonVac⟩ := (OpSpec.isNormalForm_iff.mp hNF₂') v hv
  exact no_available_impl_with_ar_core sym hCorr
    (fun ξ hVC₂ hrb ↦ isValidExec_cc_of_rb_eq_so hRVC ((hEq₂.iff ξ).mp hVC₂) hrb)
    hCSC₂ hv hsimp hcm hNonVac hNotAF ⟨I, hAvC₂⟩

/-- **Corollary 8.3 (`corollary:cc-strongest`, `main.tex:1225-1229`)**:
`CC` admits an available implementation w.r.t. `O`, and is the strongest consistency model doing
so: any consistency model `C` (under the AFC assumptions) admitting an available
`(C, O)`-implementation has a normal form `C' ≼ CC`, and in particular every `(CC, O)`-valid
abstract execution is `(C, O)`-valid. -/
theorem cc_strongest_available [Infinite Id] [Nontrivial Rep] [Infinite Obj]
    {O : OpSpec Id Rep Op Obj Val} (sym : ObjSymmetry O) (hCorr : HasExecutionCorrectors O sym) :
    (∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl ConsistencyModel.CC O I) ∧
    (∀ C : ConsistencyModel,
      ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C →
      (∀ C', O.ModelEquiv C' C → O.WrCovered C') →
      (∀ C', O.IsNormalFormOf C' C →
        ConsistencyModel.SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C') →
      (∃ I : StorageImpl Id Rep Op Obj Val, IsAvailableImpl C O I) →
      (∃ C', O.IsNormalFormOf C' C ∧
        ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C' ConsistencyModel.CC) ∧
      (∀ ξ : AbstractExecution Id Rep Op Obj Val,
        OpSpec.IsValidExec ConsistencyModel.CC O ξ → OpSpec.IsValidExec C O ξ)) := by
  refine ⟨⟨ccImpl O, ccImpl_isAvailableImpl_cc O⟩, ?_⟩
  intro C hRVC hWrInv hCSC_nf hAv
  have hAF : O.IsArbitrationFree C :=
    (afc_theorem sym hCorr hRVC hWrInv hCSC_nf).mpr hAv
  obtain ⟨C', hNF, hAllAF⟩ := OpSpec.isArbitrationFree_iff.mp hAF
  have hEq := (OpSpec.isNormalFormOf_iff.mp hNF).2
  have hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C' ConsistencyModel.CC :=
    ConsistencyModel.weakerThan_cc_of_all_arFree hAllAF
  refine ⟨⟨C', hNF, hWeaker⟩, ?_⟩
  intro ξ hCC
  have hCC' := OpSpec.isValidExec_iff.mp hCC
  have hWrC' : O.WrCovered C' := hWrInv C' hEq
  have hValidC' : OpSpec.IsValidExec C' O ξ :=
    hCC.of_weaker_local (fun _ _ x ↦ hWeaker.subset ξ x _)
      (fun e he x ↦ (OpSpec.wrCovered_iff.mp hWrC') ξ hCC'.1 hCC'.2.2 e he x)
  exact (hEq.iff ξ).mp hValidC'

end MainTheorems

end Papers.arxiv_2510_21304
