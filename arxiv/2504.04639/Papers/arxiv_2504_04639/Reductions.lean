module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SPMCBack
public import Papers.arxiv_2504_04639.MinionEncodings
public import Mathlib.Computability.Reduce
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient

/-!
# Main Reductions for Hardness, Undecidability, and Non-Computability

This module formalizes Section 5.4 (`le:patterns`) and Section 7 (`sec:reductions`) of Larrauri
(`arXiv:2504.04639`, `main.tex:861-935, 1181-1292`):

- `Pattern`: polynomial-time computable `Σ`-patterns over a minion `M`, and **Lemma `le:patterns`**
  (`polyRed_sPCSP_sPMC_of_pattern`).
- **Theorem `th:reduction_hardness`** (`polyRed_sPCSP_freeStruct_of_pattern`, `main.tex:1181-1206`)
  together with `TFNP`- and `TFNP₁`-hardness transfer corollaries for families of rounding problems.
- Explicit primitive-recursive finite construction `freeExpCompleteFinStruct` of
  `B(T) ≅ F_{T^{I/D}}(K_r^h)` (`primrec_freeExpCompleteFinStruct`, `freeExpCompleteFinStruct_iso`).
- **Theorem `th:reduction_undecidability`** (`undecidable_minionHom_of_interpretation`,
  `main.tex:1210-1231`) for fixed-signature `(K_r^h, B)` templates and arbitrary-signature
  `EncodedTemplate`s.
- **Theorem `th:reduction_undecidability_disjoint_union`**
  (`reduction_undecidability_disjointUnion`, `main.tex:1235-1258`) for disjoint unions
  `M = ⨆_k M_k` and `Hom`/`HomEg`/`HomIo`.
- **Theorem `th:reduction_non_computability`** (`exists_noncomputable_minionHom_of_interpretation`,
  `main.tex:1266-1292`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Section 5.4: Patterns and Lemma `le:patterns` (`main.tex:861-935`) -/

/-- A polynomial-time computable `Σ`-pattern `(I, D, Ψ, h)` over a minion `M` (`main.tex:861-883`):
a `D`-stable `Σ`-interpretation `I` with finite description `D` and a polynomial-time map sending
each finite structure `J` to a `PatternInstance I D h J` that is satisfiable in `M` whenever
`J → S_I`. -/
structure Pattern (sig : RelSig) (M : Minion) (I : Interpretation sig M)
    (D : Description M) (h : ℕ+) where
  /-- `I` is `D`-stable. -/
  stable : I.IsDescStable D
  /-- The pattern instance `Ψ_J` for each finite `Σ`-structure `J`. -/
  inst : ∀ J : FinRelStruct sig, PatternInstance I D h J
  /-- The map `J ↦ Ψ_J` is computable in polynomial time. -/
  cond_poly : ComputableInPolyTime (fun J : FinRelStruct sig => (inst J).cond)
    (encFinRelStruct sig) (encMinorCondition h)
  /-- The vertex-variable index map `(J, v) ↦ varV J v` is computable in polynomial time. -/
  varV_poly : ComputableInPolyTime
    (fun p : FinRelStruct sig × ℕ =>
      if hlt : p.2 < p.1.size then ((inst p.1).varV ⟨p.2, hlt⟩).val else 0)
    (encPair (encFinRelStruct sig) encUnary) encUnary
  /-- Every finite structure `J` with `J → S_I` yields a condition `Ψ_J` satisfiable in `M`. -/
  sat_of_hasHom : ∀ J : FinRelStruct sig,
    HasHom J.toRelStruct (globalStruct I) → (inst J).cond.Satisfiable M

private def lookupAssocNat (tbl : List (List Bool × ℕ)) (key : List Bool) : ℕ :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if key = k then v else lookupAssocNat rest key

private theorem lookupAssocNat_mem {tbl : List (List Bool × ℕ)}
    (hnodup : ∀ p₁ ∈ tbl, ∀ p₂ ∈ tbl, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    {k : List Bool} {v : ℕ} (hkv : (k, v) ∈ tbl) :
    lookupAssocNat tbl k = v := by
  induction tbl with
  | nil => cases hkv
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [lookupAssocNat]
    by_cases heq : k = k₀
    · subst heq
      simp only [↓reduceIte]
      exact hnodup (k, v₀) List.mem_cons_self (k, v) hkv rfl
    · simp only [heq, ↓reduceIte]
      have htl : (k, v) ∈ tl := by
        rcases List.mem_cons.mp hkv with h | h
        · exact (heq (congrArg Prod.fst h)).elim
        · exact h
      exact ih (fun p₁ h₁ p₂ h₂ =>
        hnodup p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)) htl

private theorem polyTime_lookupAssocNat (tbl : List (List Bool × ℕ)) :
    ComputableInPolyTime (lookupAssocNat tbl) encBits encNat := by
  induction tbl with
  | nil => exact ComputableInPolyTime.const 0
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    have heq : ComputableInPolyTime (fun key : List Bool => decide (key = k₀)) encBits encBool := by
      fun_prop
    exact (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const v₀) ih).of_enc_eq fun key =>
      congrArg encNat <| by
        by_cases h : key = k₀ <;> simp [lookupAssocNat, h]

/-- **Lemma `le:patterns`** (`main.tex:886-935`):
Let `(I, D, Ψ, h)` be a `Σ`-pattern over a minion `M`, and let `T` be a finite `Σ`-structure with
`S_I → T`. Then for any bounded-arity encoding `encExp` of `T^{I/D}`, there is a polynomial-time
many-one search reduction from `sPCSP(S_I, T)` to `sPMC_h(M, T^{I/D})`. -/
theorem polyRed_sPCSP_sPMC_of_pattern {sig : RelSig} {M : Minion} {I : Interpretation sig M}
    {D : Description M} (hD : D.IsFinite) {h : ℕ+} (P : Pattern sig M I D h) (T : FinRelStruct sig)
    (hdom_le : I.dom.ar ≤ h)
    (encExp : ∀ {n : ℕ+}, n ≤ h → (expMinion (I.quot D) T.toRelStruct).Elem n ↪ List Bool) :
    PolyPromiseSearchRed (encFinRelStruct sig) (encMinorCondition h)
      (sPCSP (globalStruct I) T)
      (sPMC (h := h) M (expMinion (I.quot D) T.toRelStruct) encExp) := by
  classical
  let N := expMinion (I.quot D) T.toRelStruct
  have hNfin : N.IsLocallyFinite :=
    expMinion_isLocallyFinite (I.quot D) T.toRelStruct (quotMinion_isLocallyFinite hD)
      (inferInstanceAs (Finite (Fin T.size)))
  let _ : Fintype (N.Elem I.dom.ar) := @Fintype.ofFinite _ (hNfin I.dom.ar)
  -- Fixed finite lookup table mapping `encExp e ↦ (canonProj e hmem).val` for `e ∈ N(ar(U^I))`.
  let projVal (e : N.Elem I.dom.ar) : ℕ :=
    if hmem : e.base ∈ (I.quot D).dom.pred then (canonProj e hmem : Fin T.size).val else 0
  let tbl : List (List Bool × ℕ) :=
    Finset.univ.toList.map fun e : N.Elem I.dom.ar => (encExp hdom_le e, projVal e)
  have htbl_lookup : ∀ (e : N.Elem I.dom.ar) (hmem : e.base ∈ (I.quot D).dom.pred),
      lookupAssocNat tbl (encExp hdom_le e) = (canonProj e hmem : Fin T.size).val := by
    intro e hmem
    have h1 := lookupAssocNat_mem (tbl := tbl) (by
      intro p₁ hp₁ p₂ hp₂ hfst
      simp only [tbl, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨e₁, rfl⟩ := hp₁
      obtain ⟨e₂, rfl⟩ := hp₂
      have he : e₁ = e₂ := (encExp hdom_le).injective hfst
      rw [he])
      (k := encExp hdom_le e) (v := projVal e)
      (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩)
    rw [h1]
    simp only [projVal, hmem, ↓reduceDIte]
  let g (x : FinRelStruct sig × List Bool) : List Bool :=
    let ws := frames x.2
    encList encNat ((List.range x.1.size).map fun v =>
      let varIdx := if hlt : v < x.1.size then ((P.inst x.1).varV ⟨v, hlt⟩).val else 0
      lookupAssocNat tbl (ws.getD varIdx []))
  have hg : ComputableInPolyTime g (encPair (encFinRelStruct sig) encBits) encBits := by
    let α := FinRelStruct sig × List Bool
    let encα : α ↪ List Bool := encPair (encFinRelStruct sig) encBits
    have hraw : ComputableInPolyTime (fun x : α => finRelStructToRaw x.1)
        encα (encPair encUnary (encList (encList (encList encNat)))) :=
      (ComputableInPolyTime.of_eq fun J => (encFinRelStruct_apply sig J).symm).comp
        (ComputableInPolyTime.fst _ _)
    have hsize : ComputableInPolyTime (fun x : α => x.1.size) encα encUnary :=
      hraw.fst'.of_enc_eq fun x => congrArg encUnary (finRelStructToRaw_fst x.1).symm
    have hrange : ComputableInPolyTime (fun x : α => List.range x.1.size)
        encα (encList encUnary) :=
      ComputableInPolyTime.range.comp hsize
    have hstep : ComputableInPolyTime
        (fun q : α × ℕ =>
          let varIdx := if hlt : q.2 < q.1.1.size then ((P.inst q.1.1).varV ⟨q.2, hlt⟩).val else 0
          lookupAssocNat tbl ((frames q.1.2).getD varIdx []))
        (encPair encα encUnary) encNat := by
      have hJ : ComputableInPolyTime (fun q : α × ℕ => q.1.1)
          (encPair encα encUnary) (encFinRelStruct sig) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun q : α × ℕ => q.2)
          (encPair encα encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hws : ComputableInPolyTime (fun q : α × ℕ => frames q.1.2)
          (encPair encα encUnary) (encList encBits) :=
        computableInPolyTime_frames.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hvarIdx : ComputableInPolyTime
          (fun q : α × ℕ =>
            if hlt : q.2 < q.1.1.size then ((P.inst q.1.1).varV ⟨q.2, hlt⟩).val else 0)
          (encPair encα encUnary) encUnary :=
        P.varV_poly.comp (hJ.prod hv)
      have hword : ComputableInPolyTime
          (fun q : α × ℕ =>
            (frames q.1.2).getD
              (if hlt : q.2 < q.1.1.size then ((P.inst q.1.1).varV ⟨q.2, hlt⟩).val else 0) [])
          (encPair encα encUnary) encBits :=
        (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hws.prod hvarIdx)
      exact (polyTime_lookupAssocNat tbl).comp hword
    exact (ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hrange).encoding_comp
  refine ⟨fun J => (P.inst J).cond, g, P.cond_poly, hg, P.sat_of_hasHom, fun J w _ hw => ?_⟩
  obtain ⟨F, rfl⟩ := hw
  let H := relHom_of_pattern_assignment (P.inst J) F
  refine ⟨H, ?_⟩
  change encList encNat _ = encRelHom T H
  rw [encRelHom_eq_encList]
  congr 1
  refine List.ext_getElem (by simp) fun v hv1 hv2 => ?_
  have hv : v < J.size := by simpa using hv1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk,
    hv, ↓reduceDIte]
  let vf : Fin J.size := ⟨v, hv⟩
  let idxV := (P.inst J).varV vf
  have hget : (frames (encMinorAssign encExp F)).getD idxV.val [] =
      encExp ((P.inst J).cond.varAr idxV).2 (F.val idxV) := by
    rw [frames_encMinorAssign, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [idxV.isLt])]
    simp only [Option.getD_some, List.getElem_map]
    have hfin : (List.finRange (P.inst J).cond.numVars)[idxV.val]'(by simp [idxV.isLt]) = idxV := by
      simp
    exact congrArg (fun x => encExp ((P.inst J).cond.varAr x).2 (F.val x)) hfin
  rw [hget]
  -- Transport `encExp` across `varV_ar vf : ((P.inst J).cond.varAr idxV).1 = I.dom.ar`.
  have henc_cast : ∀ {n₁ n₂ : ℕ+} (hn : n₁ = n₂) (h1 : n₁ ≤ h) (h2 : n₂ ≤ h) (e : N.Elem n₁),
      encExp h1 e = encExp h2 (cast (congrArg N.Elem hn) e) := by
    rintro n₁ _ rfl _ _ _; rfl
  rw [henc_cast ((P.inst J).varV_ar vf) ((P.inst J).cond.varAr idxV).2 hdom_le (F.val idxV)]
  have hmem : (cast (congrArg N.Elem ((P.inst J).varV_ar vf)) (F.val idxV)).base ∈
      (I.quot D).dom.pred := by
    have h1 := (P.inst J).refV (F.mapHom (expMinionFst (I.quot D) T.toRelStruct)) vf
    have h2 : ∀ {n₁ n₂ : ℕ+} (hn : n₁ = n₂) (e : N.Elem n₁),
        (cast (congrArg N.Elem hn) e).base = cast (congrArg (quotMinion D).Elem hn) e.base := by
      rintro _ _ rfl _; rfl
    rw [h2 ((P.inst J).varV_ar vf)]
    rw [MinorAssignment.mapHom_val] at h1
    exact h1
  change lookupAssocNat tbl (encExp hdom_le _) = (H vf : Fin T.size).val
  rw [relHom_of_pattern_assignment_apply (P.inst J) F vf hmem]
  exact htbl_lookup _ hmem

/-! ### Theorem `th:reduction_hardness` (`main.tex:1181-1206`) -/

/-- **Theorem `th:reduction_hardness`** (`main.tex:1181-1206`):
Let `G` be a `Σ`-structure, `M` a minion, `(I, D, Ψ, h)` a `Σ`-pattern over `M`, and `r ≤ h` such
that:
1. `S_I` is finitely equivalent to `G`, and
2. `r ≥ ar(Q)` for every `Q ∈ D` and `r ≥ ar(U^I)`.

Then for every finite `Σ`-structure `T` with `G → T`, there is a finite structure
`B : FinRelStruct (completeSig r h)` such that `M → Pol(K_r^h, B)` and `sPCSP(G, T)` has a
polynomial-time many-one reduction to `sPCSP(F_M(K_r^h), B)`. -/
theorem polyRed_sPCSP_freeStruct_of_pattern {sig : RelSig} {G : RelStruct sig} {M : Minion}
    {I : Interpretation sig M} {D : Description M} (hD : D.IsFinite) {r h : ℕ+}
    (P : Pattern sig M I D h) (hrh : r ≤ h)
    (hfe : FinitelyEquivalent (globalStruct I) G)
    (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r)
    (T : FinRelStruct sig) (hGT : HasHom G T.toRelStruct) :
    ∃ B : FinRelStruct (completeSig r h),
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct) ∧
      PolyPromiseSearchRed (encFinRelStruct sig) (encFinRelStruct (completeSig r h))
        (sPCSP G T) (sPCSP (freeStruct M (completeStruct r h)) B) := by
  classical
  have hIT : HasHom (globalStruct I) T.toRelStruct :=
    (finitelyEquivalent_hom_iff hfe T).mpr hGT
  let N := expMinion (I.quot D) T.toRelStruct
  have hNfin : N.IsLocallyFinite :=
    expMinion_isLocallyFinite (I.quot D) T.toRelStruct (quotMinion_isLocallyFinite hD)
      (inferInstanceAs (Finite (Fin T.size)))
  have hNrank : HasRankAtMost N r := expMinion_hasRankAtMost hDr hUr
  let B : FinRelStruct (completeSig r h) := freeCompleteFinStruct N hNfin r h
  -- `M → N` via `lem:hom_to_power_minion`, hence `M → N^(h) ≅ Pol(K_r^h, B)`.
  have hMN : HasMinionHom M N := hasMinionHom_expMinion_of_hasHom P.stable hIT
  have hMNcl : HasMinionHom M (minionClosure N h) :=
    (hasPartialMinionHom_iff_hasMinionHom_closure M N h).mp
      ⟨hMN.some.toPartial h⟩
  let eIso := minionClosure_iso_pol_finTemplate hNfin hNrank hrh
  have hMPol : HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct) :=
    ⟨eIso.toHom.comp hMNcl.some⟩
  -- Partial homomorphism `F : Pol(K_r^h, B) ⇀^h N`.
  let F : PartialMinionHom (polMinion (completeStruct r h).toRelStruct B.toRelStruct) N h :=
    (minionClosure_partialIso N h).symm.toPartialHom.comp (eIso.symm.toHom.toPartial h)
  -- Arbitrary injective bitstring encoding for the finite sets `N.Elem n` (`n ≤ h`).
  let encExp : ∀ {n : ℕ+}, n ≤ h → N.Elem n ↪ List Bool := fun {n} _ =>
    let _ : Fintype (N.Elem n) := @Fintype.ofFinite _ (hNfin n)
    ⟨fun e => encNat (Fintype.equivFin (N.Elem n) e).val, fun e₁ e₂ heq =>
      (Fintype.equivFin (N.Elem n)).injective (Fin.ext (encNat.injective heq))⟩
  have hdom_le : I.dom.ar ≤ h := hUr.trans hrh
  have hred1 : PolyPromiseSearchRed (encFinRelStruct sig) (encMinorCondition h)
      (sPCSP (globalStruct I) T) (sPMC (h := h) M N encExp) :=
    polyRed_sPCSP_sPMC_of_pattern hD P T hdom_le encExp
  have hred2 : LogSpacePromiseSearchRed (encMinorCondition h) (encMinorCondition h)
      (sPMC (h := h) M N encExp) (sPMCPol (h := h) M (completeStruct r h) B) :=
    logspace_sPMC_of_partialHom (polMinion_isLocallyFinite _ _) encExp
      (fun _ => encPolElem (completeStruct r h) B) F
  have hred3 : LogSpacePromiseSearchRed (encMinorCondition h) (encFinRelStruct (completeSig r h))
      (sPMCPol (h := h) M (completeStruct r h) B)
      (sPCSP (freeStruct M (completeStruct r h)) B) :=
    logspace_sPMC_to_sPCSP M h (completeStruct r h) B
  have hspcsp_eq : sPCSP G T = sPCSP (globalStruct I) T := by
    ext J w
    · exact (hfe J).symm
    · rfl
  refine ⟨B, hMPol, ?_⟩
  rw [hspcsp_eq]
  exact hred1.trans (hred2.trans hred3).toPoly

/-! ### Primitive-Recursive Construction of `B(T) ≅ F_{T^{I/D}}(K_r^h)` -/

section ComputableFreeExp

private def allTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, s => (List.range s).flatMap fun x => (allTuples d s).map (x :: ·)

private theorem mem_allTuples_iff (d s : ℕ) (l : List ℕ) :
    l ∈ allTuples d s ↔ l.length = d ∧ ∀ x ∈ l, x < s := by
  induction d generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hx => by simp [h] at hx⟩, fun h => h.1⟩
  | succ d ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hlt⟩ := (ih tl).mp htl
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hlt y hy'
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons x tl =>
        refine ⟨x, hlt x List.mem_cons_self, tl, ?_, rfl⟩
        exact (ih tl).mpr ⟨by simpa using hlen, fun y hy => hlt y (List.mem_cons_of_mem x hy)⟩

private theorem nodup_allTuples (d s : ℕ) : (allTuples d s).Nodup := by
  induction d with
  | zero => simp [allTuples]
  | succ d ih =>
    simp only [allTuples]
    refine List.nodup_flatMap.mpr ⟨fun x _ => ih.map (List.cons_injective), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun x _ y _ hxy =>
      List.disjoint_iff_ne.mpr fun l₁ hl₁ l₂ hl₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₁
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₂
        intro h
        exact hxy (List.cons.inj h).1

private theorem primrec_allTuples (d : ℕ) : Primrec (allTuples d) := by
  induction d with
  | zero => exact Primrec.const [[]]
  | succ d ih =>
    have hinner : Primrec₂ (fun (s : ℕ) (x : ℕ) => (allTuples d s).map (x :: ·)) :=
      Primrec.list_map (ih.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec.list_flatMap Primrec.list_range hinner

private theorem primrec_list_idxOf {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) (a : α) => l.idxOf a) := by
  classical
  have h := Primrec.list_findIdx (α := List α × α) (β := α)
    (f := Prod.fst) (p := fun p b => decide (b = p.2))
    Primrec.fst ((Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide)
  exact h.of_eq fun ⟨l, a⟩ => by
    simp only [List.idxOf, List.findIdx]
    congr 1; funext b; exact Bool.eq_iff_iff.mpr (by simp)

private theorem primrec_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (a : α) (l : List α) => a ∈ l) := by
  classical
  exact (Primrec.nat_lt.comp (primrec_list_idxOf.comp Primrec.snd Primrec.fst)
    (Primrec.list_length.comp Primrec.snd)).of_eq fun ⟨a, l⟩ =>
    List.idxOf_lt_length_iff

private theorem primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h := Primrec.list_foldr hf (Primrec.const ([] : List β))
    (Primrec.ite
      (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]

private def localDomCast {sig : RelSig} {M : Minion} (I : Interpretation sig M) {n : ℕ+}
    {q₁ q₂ : M.Elem n} (hq : q₁ = q₂) (x : (localStruct I q₁).Dom) : (localStruct I q₂).Dom :=
  ⟨x.val, hq ▸ x.2⟩

/-- Explicit primitive-recursive enumeration data for `T^{I/D}(n)` at fixed arity `n`,
parameterized by a variable finite structure `T : FinRelStruct sig`. -/
private structure ExpArityData {sig : RelSig} {M : Minion} (D : Description M)
    (I : Interpretation sig M) (n : ℕ+) where
  numQ : ℕ
  eQ : (quotMinion D).Elem n ≃ Fin numQ
  domSize : Fin numQ → ℕ
  eDom : ∀ qIdx : Fin numQ, (localStruct (I.quot D) (eQ.symm qIdx)).Dom ≃ Fin (domSize qIdx)
  constraints : Fin numQ → List (Fin (FinEnum.card sig.Sym) × List ℕ)
  constraints_mem_iff : ∀ (qIdx : Fin numQ) (c : Fin (FinEnum.card sig.Sym) × List ℕ),
      c ∈ constraints qIdx ↔
        let R := (FinEnum.equiv (α := sig.Sym)).symm c.1
        ∃ t : Fin (sig.ar R) → (localStruct (I.quot D) (eQ.symm qIdx)).Dom,
          t ∈ (localStruct (I.quot D) (eQ.symm qIdx)).Rel R ∧
          c.2 = (List.finRange (sig.ar R)).map fun j => (eDom qIdx (t j)).val

private noncomputable def mkExpArityData {sig : RelSig} {M : Minion} {D : Description M}
    (hD : D.IsFinite) (I : Interpretation sig M) (n : ℕ+) : ExpArityData D I n := by
  classical
  let _ : Fintype ((quotMinion D).Elem n) :=
    @Fintype.ofFinite _ (quotMinion_isLocallyFinite hD n)
  let eQ := Fintype.equivFin ((quotMinion D).Elem n)
  let fDom (qIdx : Fin (Fintype.card ((quotMinion D).Elem n))) :
      Fintype (localStruct (I.quot D) (eQ.symm qIdx)).Dom :=
    @Fintype.ofFinite _ Subtype.finite
  let domSize (qIdx : Fin (Fintype.card ((quotMinion D).Elem n))) : ℕ :=
    @Fintype.card _ (fDom qIdx)
  let eDom (qIdx : Fin (Fintype.card ((quotMinion D).Elem n))) :
      (localStruct (I.quot D) (eQ.symm qIdx)).Dom ≃ Fin (domSize qIdx) :=
    @Fintype.equivFin _ (fDom qIdx)
  let constraints (qIdx : Fin (Fintype.card ((quotMinion D).Elem n))) :
      List (Fin (FinEnum.card sig.Sym) × List ℕ) :=
    let _ := fDom qIdx
    (List.finRange (FinEnum.card sig.Sym)).flatMap fun rIdx =>
      let R := (FinEnum.equiv (α := sig.Sym)).symm rIdx
      (Finset.univ.filter (fun t : Fin (sig.ar R) → (localStruct (I.quot D) (eQ.symm qIdx)).Dom =>
        t ∈ (localStruct (I.quot D) (eQ.symm qIdx)).Rel R)).toList.map fun t =>
          (rIdx, (List.finRange (sig.ar R)).map fun j => (eDom qIdx (t j)).val)
  refine ⟨Fintype.card ((quotMinion D).Elem n), eQ, domSize, eDom, constraints, ?_⟩
  intro qIdx c
  rcases c with ⟨rIdx, tup⟩
  simp only [constraints, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq]
  constructor
  · rintro ⟨rIdx', t, ht, hrEq, htupEq⟩
    subst hrEq
    exact ⟨t, ht, htupEq.symm⟩
  · rintro ⟨t, ht, htupEq⟩
    exact ⟨rIdx, t, ht, rfl, htupEq.symm⟩

private def ExpArityData.validSections {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) (qIdx : Fin E.numQ)
    (T : FinRelStruct sig) : List (List ℕ) :=
  (allTuples (E.domSize qIdx) T.size).filter fun vals =>
    (E.constraints qIdx).all fun c =>
      decide ((c.2.map fun u => vals.getD u 0) ∈ (finRelStructToRaw T).2.getD c.1.val [])

private def ExpArityData.elemsList {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n)
    (T : FinRelStruct sig) : List (ℕ × List ℕ) :=
  (List.finRange E.numQ).flatMap fun qIdx =>
    (E.validSections qIdx T).map fun vals => (qIdx.val, vals)

private theorem ExpArityData.primrec_elemsList {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) :
    Primrec (E.elemsList) := by
  have hraw : Primrec (finRelStructToRaw (sig := sig)) := primrec_finRelStructToRaw sig
  have hsize : Primrec (fun T : FinRelStruct sig => T.size) :=
    (Primrec.fst.comp hraw).of_eq fun T => finRelStructToRaw_fst T
  have htbls : Primrec (fun T : FinRelStruct sig => (finRelStructToRaw T).2) :=
    Primrec.snd.comp hraw
  have hsec : ∀ qIdx : Fin E.numQ, Primrec (E.validSections qIdx) := by
    intro qIdx
    have hall : Primrec (fun T : FinRelStruct sig => allTuples (E.domSize qIdx) T.size) :=
      (primrec_allTuples (E.domSize qIdx)).comp hsize
    have hpred : Primrec₂ (fun (T : FinRelStruct sig) (vals : List ℕ) =>
        (E.constraints qIdx).all fun c =>
          decide ((c.2.map fun u => vals.getD u 0) ∈ (finRelStructToRaw T).2.getD c.1.val [])) := by
      have hconstList : Primrec (fun _ : FinRelStruct sig × List ℕ =>
          (E.constraints qIdx).map fun c => (c.1.val, c.2)) := Primrec.const _
      have hcheckOne : Primrec₂ (fun (p : FinRelStruct sig × List ℕ) (c : ℕ × List ℕ) =>
          decide ((c.2.map fun u => p.2.getD u 0) ∈ (finRelStructToRaw p.1).2.getD c.1 [])) := by
        have hmapped : Primrec (fun q : (FinRelStruct sig × List ℕ) × (ℕ × List ℕ) =>
            q.2.2.map fun u => q.1.2.getD u 0) :=
          Primrec.list_map (Primrec.snd.comp Primrec.snd)
            ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              Primrec.snd)
        have hrel : Primrec (fun q : (FinRelStruct sig × List ℕ) × (ℕ × List ℕ) =>
            (finRelStructToRaw q.1.1).2.getD q.2.1 []) :=
          (Primrec.list_getD []).comp (htbls.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd)
        exact (primrec_list_mem.comp hmapped hrel).decide
      have h1 := Primrec.list_all hconstList hcheckOne
      exact h1.of_eq fun ⟨T, vals⟩ => by
        simp [List.all_map, Function.comp_def]
    exact primrec_list_filter hall hpred
  have hrec : ∀ l : List (Fin E.numQ),
      Primrec (fun T : FinRelStruct sig => l.flatMap fun qIdx =>
        (E.validSections qIdx T).map fun vals => (qIdx.val, vals)) := by
    intro l
    induction l with
    | nil => exact Primrec.const []
    | cons qIdx tl ih =>
      have hhd : Primrec (fun T : FinRelStruct sig =>
          (E.validSections qIdx T).map fun vals => (qIdx.val, vals)) :=
        Primrec.list_map (hsec qIdx)
          (Primrec.pair (Primrec.const qIdx.val) Primrec.snd)
      exact Primrec.list_append.comp hhd ih
  exact hrec (List.finRange E.numQ)

private theorem ExpArityData.mem_validSections_iff {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) (qIdx : Fin E.numQ)
    (T : FinRelStruct sig) (vals : List ℕ) :
    vals ∈ E.validSections qIdx T ↔
      ∃ χ : RelHom (localStruct (I.quot D) (E.eQ.symm qIdx)) T.toRelStruct,
        vals = (List.finRange (E.domSize qIdx)).map fun u => (χ ((E.eDom qIdx).symm u)).val := by
  simp only [ExpArityData.validSections, List.mem_filter, mem_allTuples_iff, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hlt⟩, hconstr⟩
    have hlt' : ∀ u : Fin (E.domSize qIdx), vals[u.val]'(by omega) < T.size :=
      fun u => hlt _ (List.getElem_mem (by omega))
    let f : (localStruct (I.quot D) (E.eQ.symm qIdx)).Dom → Fin T.size :=
      fun x => ⟨vals[(E.eDom qIdx x).val]'(by omega), hlt' (E.eDom qIdx x)⟩
    have hf : ∀ (R : sig.Sym)
        (t : Fin (sig.ar R) → (localStruct (I.quot D) (E.eQ.symm qIdx)).Dom),
        t ∈ (localStruct (I.quot D) (E.eQ.symm qIdx)).Rel R → (f ∘ t) ∈ T.rels R := by
      intro R t ht
      let rIdx := FinEnum.equiv (α := sig.Sym) R
      have hR : (FinEnum.equiv (α := sig.Sym)).symm rIdx = R := Equiv.symm_apply_apply _ R
      have hc : (rIdx, (List.finRange (sig.ar R)).map fun j => (E.eDom qIdx (t j)).val) ∈
          E.constraints qIdx := by
        rw [E.constraints_mem_iff]
        dsimp only
        revert ht
        generalize (FinEnum.equiv (α := sig.Sym)).symm rIdx = R' at hR ⊢
        subst hR
        intro ht
        exact ⟨t, ht, rfl⟩
      have hmem := hconstr _ hc
      have hrIdx_len : rIdx.val < (finRelStructToRaw T).2.length := by
        rw [finRelStructToRaw_snd]; simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrIdx_len] at hmem
      simp only [Option.getD_some, finRelStructToRaw_snd, List.getElem_map] at hmem
      have hfg : (List.finRange (FinEnum.card sig.Sym))[rIdx.val]'(by simp) = rIdx := by
        simp [List.getElem_finRange]
      generalize_proofs hpf at hmem
      have hfg' : (List.finRange (FinEnum.card sig.Sym))[rIdx.val]'hpf = rIdx := hfg
      rw [hfg', hR] at hmem
      obtain ⟨tT, htT, heq⟩ := List.mem_map.mp hmem
      have ht_eq : f ∘ t = tT := by
        funext j
        apply Fin.ext
        have hj := (List.ext_getElem_iff.mp heq).2 j.val (by simp [j.isLt]) (by simp [j.isLt])
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
          List.getD_eq_getElem?_getD] at hj
        have hget : vals[(E.eDom qIdx (t j)).val]? =
            some (vals[(E.eDom qIdx (t j)).val]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        rw [hget] at hj
        exact hj.symm
      rw [ht_eq]
      exact htT
    refine ⟨⟨f, hf⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun u hu1 hu2 => ?_
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    change vals[u]'hu1 = (f ((E.eDom qIdx).symm ⟨u, by omega⟩)).val
    simp [f]
  · rintro ⟨χ, rfl⟩
    refine ⟨⟨by simp, fun y hy => ?_⟩, fun c hc => ?_⟩
    · simp only [List.mem_map, List.mem_finRange, true_and] at hy
      obtain ⟨u, rfl⟩ := hy
      exact (χ ((E.eDom qIdx).symm u)).isLt
    · rcases c with ⟨rIdx, tup⟩
      obtain ⟨t, ht, htup⟩ := (E.constraints_mem_iff qIdx (rIdx, tup)).mp hc
      dsimp only at t ht htup
      subst htup
      let R := (FinEnum.equiv (α := sig.Sym)).symm rIdx
      have hrIdx_len : rIdx.val < (finRelStructToRaw T).2.length := by
        rw [finRelStructToRaw_snd]; simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrIdx_len]
      simp only [Option.getD_some, finRelStructToRaw_snd, List.getElem_map]
      have hfg : (List.finRange (FinEnum.card sig.Sym))[rIdx.val]'(by simp) = rIdx := by
        simp [List.getElem_finRange]
      generalize_proofs hpf
      have hfg' : (List.finRange (FinEnum.card sig.Sym))[rIdx.val]'hpf = rIdx := hfg
      rw [hfg']
      refine List.mem_map.mpr ⟨χ.toFun ∘ t, χ.map_rel R t ht, ?_⟩
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj : j < (sig.ar R : ℕ) := by simpa using hj1
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getD_eq_getElem?_getD]
      have hget : ((List.finRange (E.domSize qIdx)).map fun u =>
          (χ ((E.eDom qIdx).symm u)).val)[(E.eDom qIdx (t ⟨j, hj⟩)).val]? =
          some (χ (t ⟨j, hj⟩)).val := by
        rw [List.getElem?_eq_getElem (by simp [(E.eDom qIdx _).isLt])]
        simp [(E.eDom qIdx).symm_apply_apply]
      rw [hget]
      rfl

private def ExpArityData.encodeElem {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) {T : FinRelStruct sig}
    (e : (expMinion (I.quot D) T.toRelStruct).Elem n) : ℕ × List ℕ :=
  let qIdx := E.eQ e.base
  have hq : E.eQ.symm qIdx = e.base := E.eQ.symm_apply_apply e.base
  (qIdx.val,
   (List.finRange (E.domSize qIdx)).map fun u =>
     (e.sec (localDomCast (I.quot D) hq ((E.eDom qIdx).symm u)) : Fin T.size).val)

private theorem ExpArityData.encodeElem_mem {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) {T : FinRelStruct sig}
    (e : (expMinion (I.quot D) T.toRelStruct).Elem n) :
    E.encodeElem e ∈ E.elemsList T := by
  simp only [ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  let qIdx := E.eQ e.base
  have hq : E.eQ.symm qIdx = e.base := E.eQ.symm_apply_apply e.base
  refine ⟨qIdx, (E.encodeElem e).2, ?_, rfl⟩
  rw [E.mem_validSections_iff]
  let χ : RelHom (localStruct (I.quot D) (E.eQ.symm qIdx)) T.toRelStruct :=
    { toFun := fun x => e.sec (localDomCast (I.quot D) hq x)
      map_rel := fun R t ht => by
        obtain ⟨σ, hσ, htσ⟩ := ht
        exact e.sec.map_rel R (localDomCast (I.quot D) hq ∘ t)
          ⟨σ, hq ▸ hσ, fun i => htσ i⟩ }
  exact ⟨χ, rfl⟩

private theorem ExpArityData.encodeElem_injective {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) {T : FinRelStruct sig} :
    Function.Injective (E.encodeElem (T := T)) := by
  intro e₁ e₂ heq
  have hq_val : (E.eQ e₁.base).val = (E.eQ e₂.base).val := congrArg Prod.fst heq
  have hq : e₁.base = e₂.base := E.eQ.injective (Fin.ext hq_val)
  rcases e₁ with ⟨b₁, s₁⟩
  rcases e₂ with ⟨b₂, s₂⟩
  dsimp only at hq
  subst hq
  congr 1
  apply RelHom.ext
  funext x
  apply Fin.ext
  have h2 := congrArg Prod.snd heq
  dsimp only [ExpArityData.encodeElem] at h2
  let qIdx := E.eQ b₁
  have hq' : E.eQ.symm qIdx = b₁ := E.eQ.symm_apply_apply b₁
  let u : Fin (E.domSize qIdx) := E.eDom qIdx (localDomCast (I.quot D) hq'.symm x)
  have hu := (List.ext_getElem_iff.mp h2).2 u.val (by simp [qIdx]) (by simp [qIdx])
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hu
  have hx : localDomCast (I.quot D) hq' ((E.eDom qIdx).symm ⟨u.val, u.isLt⟩) = x := by
    apply Subtype.ext
    change ((E.eDom qIdx).symm u).val = x.val
    simp only [u, (E.eDom qIdx).symm_apply_apply]
    rfl
  change (s₁ _ : Fin T.size).val = (s₂ _ : Fin T.size).val at hu
  rw [hx] at hu
  exact hu

private theorem ExpArityData.encodeElem_surjective {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) {T : FinRelStruct sig}
    {pair : ℕ × List ℕ} (hmem : pair ∈ E.elemsList T) :
    ∃ e : (expMinion (I.quot D) T.toRelStruct).Elem n, E.encodeElem e = pair := by
  simp only [ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map] at hmem
  obtain ⟨qIdx, vals, hvals, rfl⟩ := hmem
  obtain ⟨χ, rfl⟩ := (E.mem_validSections_iff qIdx T vals).mp hvals
  refine ⟨⟨E.eQ.symm qIdx, χ⟩, ?_⟩
  dsimp only [ExpArityData.encodeElem]
  have hq : E.eQ (E.eQ.symm qIdx) = qIdx := E.eQ.apply_symm_apply qIdx
  refine Prod.ext (congrArg Fin.val hq) ?_
  refine List.ext_getElem (by simp [hq]) fun u hu1 hu2 => ?_
  have hu1' : u < E.domSize (E.eQ (E.eQ.symm qIdx)) := by simpa using hu1
  have hu2' : u < E.domSize qIdx := by simpa using hu2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  congr 1
  change χ _ = χ _
  congr 1
  apply Subtype.ext
  change ((E.eDom (E.eQ (E.eQ.symm qIdx))).symm ⟨u, hu1'⟩).val = ((E.eDom qIdx).symm ⟨u, hu2'⟩).val
  revert hu1'
  generalize E.eQ (E.eQ.symm qIdx) = q' at hq ⊢
  subst hq
  intro _
  rfl

private theorem ExpArityData.nodup_elemsList {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {n : ℕ+} (E : ExpArityData D I n) (T : FinRelStruct sig) :
    (E.elemsList T).Nodup := by
  simp only [ExpArityData.elemsList]
  refine List.nodup_flatMap.mpr ⟨fun qIdx _ =>
    ((nodup_allTuples _ _).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  exact (List.nodup_finRange E.numQ).pairwise_of_forall_ne fun i _ j _ hij =>
    List.disjoint_iff_ne.mpr fun a ha b hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      intro h
      exact hij (Fin.ext (Prod.mk.inj h).1)

private noncomputable def expMinorBase {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {r h : ℕ+} (Er : ExpArityData D I r) (Eh : ExpArityData D I h)
    (pIdx : Fin Eh.numQ) (idx : Fin ((completeSig r h).ar (completeSym r h))) : Fin Er.numQ :=
  Er.eQ ((quotMinion D).minor (Eh.eQ.symm pIdx) ((finFunEquivPow r h).symm idx))

private noncomputable def expMinorPull {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {r h : ℕ+} (Er : ExpArityData D I r) (Eh : ExpArityData D I h)
    (pIdx : Fin Eh.numQ) (idx : Fin ((completeSig r h).ar (completeSym r h))) : List ℕ :=
  let qIdx := expMinorBase Er Eh pIdx idx
  let π := (finFunEquivPow r h).symm idx
  have hq : Er.eQ.symm qIdx = (quotMinion D).minor (Eh.eQ.symm pIdx) π :=
    Er.eQ.symm_apply_apply _
  (List.finRange (Er.domSize qIdx)).map fun u =>
    let σ := localDomCast (I.quot D) hq ((Er.eDom qIdx).symm u)
    (Eh.eDom pIdx ⟨σ.val ∘ π, by
      have h2 := σ.2
      rw [← (quotMinion D).minor_comp] at h2
      exact h2⟩).val

private theorem expMinorTarget_eq {sig : RelSig} {M : Minion} {D : Description M}
    {I : Interpretation sig M} {r h : ℕ+} (Er : ExpArityData D I r) (Eh : ExpArityData D I h)
    {T : FinRelStruct sig} (e : (expMinion (I.quot D) T.toRelStruct).Elem h)
    {pair : ℕ × List ℕ} (he : Eh.encodeElem e = pair) (hidx : pair.1 < Eh.numQ)
    (idx : Fin ((completeSig r h).ar (completeSym r h))) :
    let pIdx : Fin Eh.numQ := ⟨pair.1, hidx⟩
    let qIdx := expMinorBase Er Eh pIdx idx
    (qIdx.val, (expMinorPull Er Eh pIdx idx).map fun k => pair.2.getD k 0) =
      Er.encodeElem ((expMinion (I.quot D) T.toRelStruct).minor e
        ((finFunEquivPow r h).symm idx)) := by
  intro pIdx qIdx
  let π := (finFunEquivPow r h).symm idx
  let e' := (expMinion (I.quot D) T.toRelStruct).minor e π
  have hp_eq : Eh.eQ e.base = pIdx := Fin.ext (congrArg Prod.fst he)
  have hbase_eq : e.base = Eh.eQ.symm pIdx := Eh.eQ.eq_symm_apply.mpr hp_eq
  have hq_eq : Er.eQ e'.base = qIdx := by
    change Er.eQ ((quotMinion D).minor e.base π) =
      Er.eQ ((quotMinion D).minor (Eh.eQ.symm pIdx) π)
    rw [hbase_eq]
  refine Prod.ext (congrArg Fin.val hq_eq).symm ?_
  dsimp only [ExpArityData.encodeElem, expMinorPull]
  have hdom_eq : Er.domSize (expMinorBase Er Eh pIdx idx) =
      Er.domSize (Er.eQ ((expMinion (I.quot D) T.toRelStruct).minor e
        ((finFunEquivPow r h).symm idx)).base) :=
    congrArg Er.domSize hq_eq.symm
  refine List.ext_getElem (by simp [hdom_eq]) fun u hu1 hu2 => ?_
  have hu_q : u < Er.domSize qIdx := by simpa [qIdx] using hu1
  have hu_e : u < Er.domSize (Er.eQ e'.base) := by simpa [e', π] using hu2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hpair2 : pair.2 = (Eh.encodeElem e).2 := (congrArg Prod.snd he).symm
  have hget_lhs : ∀ k, pair.2.getD k 0 = (Eh.encodeElem e).2.getD k 0 :=
    fun k => congrArg (fun l => l.getD k 0) hpair2
  rw [hget_lhs]
  dsimp only [ExpArityData.encodeElem]
  let uf : Fin (Er.domSize qIdx) := ⟨u, hu_q⟩
  let σ_base := (Er.eDom qIdx).symm uf
  let hq_symm : Er.eQ.symm qIdx = (quotMinion D).minor (Eh.eQ.symm pIdx) π :=
    Er.eQ.symm_apply_apply _
  let σ : (localStruct (I.quot D) ((quotMinion D).minor (Eh.eQ.symm pIdx) π)).Dom :=
    localDomCast (I.quot D) hq_symm σ_base
  let σ' : (localStruct (I.quot D) (Eh.eQ.symm pIdx)).Dom :=
    ⟨σ.val ∘ π, by have h2 := σ.2; rw [← (quotMinion D).minor_comp] at h2; exact h2⟩
  have hget : ((List.finRange (Eh.domSize (Eh.eQ e.base))).map fun w =>
      (e.sec (localDomCast (I.quot D) (Eh.eQ.symm_apply_apply e.base)
        ((Eh.eDom (Eh.eQ e.base)).symm w)) : Fin T.size).val).getD (Eh.eDom pIdx σ').val 0 =
      (e.sec (localDomCast (I.quot D) hbase_eq.symm σ') : Fin T.size).val := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hp_eq, (Eh.eDom pIdx σ').isLt])]
    simp only [Option.getD_some, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    congr 1; congr 1
    apply Subtype.ext
    change ((Eh.eDom (Eh.eQ e.base)).symm ⟨(Eh.eDom pIdx σ').val, _⟩).val = σ'.val
    have hdom_symm : ∀ (p0 : Fin Eh.numQ) (_ : p0 = pIdx)
        (hlt : (Eh.eDom pIdx σ').val < Eh.domSize p0),
        ((Eh.eDom p0).symm ⟨(Eh.eDom pIdx σ').val, hlt⟩).val = σ'.val := by
      rintro p0 rfl hlt
      have hη : (⟨(Eh.eDom pIdx σ').val, hlt⟩ : Fin (Eh.domSize pIdx)) = Eh.eDom pIdx σ' :=
        Fin.ext rfl
      rw [hη, (Eh.eDom pIdx).symm_apply_apply]
    exact hdom_symm (Eh.eQ e.base) hp_eq _
  change ((List.finRange (Eh.domSize (Eh.eQ e.base))).map _).getD (Eh.eDom pIdx σ').val 0 = _
  rw [hget]
  congr 1
  change (e.sec _ : Fin T.size) = (e.sec _ : Fin T.size)
  congr 1
  apply Subtype.ext
  change σ_base.val ∘ π = ((Er.eDom (Er.eQ e'.base)).symm ⟨u, hu_e⟩).val ∘ π
  congr 1
  revert hq_eq hu_e
  generalize Er.eQ e'.base = q0
  rintro rfl _
  rfl

/-- Explicit primitive-recursive finite structure `B(T) : FinRelStruct (completeSig r h)`
isomorphic to `freeStruct (expMinion (I.quot D) T.toRelStruct) (completeStruct r h)`
(`main.tex:1224-1231, 1255-1258`). -/
noncomputable def freeExpCompleteFinStruct {sig : RelSig} {M : Minion} {D : Description M}
    (hD : D.IsFinite) (I : Interpretation sig M) (r h : ℕ+) (T : FinRelStruct sig) :
    FinRelStruct (completeSig r h) :=
  let Er := mkExpArityData hD I r
  let Eh := mkExpArityData hD I h
  let elemsR := Er.elemsList T
  let elemsH := Eh.elemsList T
  { size := elemsR.length
    rels := fun _ =>
      elemsH.pmap (fun (pair : ℕ × List ℕ) (hpair : pair ∈ elemsH) =>
        fun idx : Fin ((completeSig r h).ar (completeSym r h)) =>
          have hidx : pair.1 < Eh.numQ := by
            simp only [elemsH, ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange,
              true_and, List.mem_map] at hpair
            obtain ⟨pIdx, _, _, heq⟩ := hpair
            rw [← heq]; exact pIdx.isLt
          let pIdx : Fin Eh.numQ := ⟨pair.1, hidx⟩
          let qIdx := expMinorBase Er Eh pIdx idx
          let target : ℕ × List ℕ :=
            (qIdx.val, (expMinorPull Er Eh pIdx idx).map fun k => pair.2.getD k 0)
          have htarget_mem : target ∈ elemsR := by
            obtain ⟨e, he⟩ := Eh.encodeElem_surjective hpair
            rw [show target = _ from expMinorTarget_eq Er Eh e he hidx idx]
            exact Er.encodeElem_mem _
          ⟨elemsR.idxOf target, List.idxOf_lt_length_iff.mpr htarget_mem⟩) (fun _ h => h) }

/-- The construction `T ↦ freeExpCompleteFinStruct hD I r h T` is primitive recursive. -/
theorem primrec_freeExpCompleteFinStruct {sig : RelSig} {M : Minion} {D : Description M}
    (hD : D.IsFinite) (I : Interpretation sig M) (r h : ℕ+) :
    Primrec (freeExpCompleteFinStruct hD I r h) := by
  let Er := mkExpArityData hD I r
  let Eh := mkExpArityData hD I h
  let table : List (List (ℕ × List ℕ)) :=
    (List.finRange Eh.numQ).map fun pIdx =>
      (List.finRange ((completeSig r h).ar (completeSym r h))).map fun idx =>
        ((expMinorBase Er Eh pIdx idx).val, expMinorPull Er Eh pIdx idx)
  apply primrec_finRelStruct_of_raw
  have hEr : Primrec Er.elemsList := Er.primrec_elemsList
  have hEh : Primrec Eh.elemsList := Eh.primrec_elemsList
  have hsize : Primrec (fun T : FinRelStruct sig => (Er.elemsList T).length) :=
    Primrec.list_length.comp hEr
  have hstepTuple : Primrec₂ (fun (T : FinRelStruct sig) (pair : ℕ × List ℕ) =>
      (table.getD pair.1 []).map fun entry =>
        (Er.elemsList T).idxOf (entry.1, entry.2.map fun k => pair.2.getD k 0)) := by
    have hrow : Primrec (fun q : FinRelStruct sig × (ℕ × List ℕ) => table.getD q.2.1 []) :=
      (Primrec.list_getD []).comp (Primrec.const table) (Primrec.fst.comp Primrec.snd)
    have hentry : Primrec₂ (fun (q : FinRelStruct sig × (ℕ × List ℕ)) (entry : ℕ × List ℕ) =>
        (Er.elemsList q.1).idxOf (entry.1, entry.2.map fun k => q.2.2.getD k 0)) := by
      have hpull : Primrec (fun s : (FinRelStruct sig × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
          s.2.2.map fun k => s.1.2.2.getD k 0) :=
        Primrec.list_map (Primrec.snd.comp Primrec.snd)
          ((Primrec.list_getD 0).comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
      have htarget : Primrec (fun s : (FinRelStruct sig × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
          (s.2.1, s.2.2.map fun k => s.1.2.2.getD k 0)) :=
        Primrec.pair (Primrec.fst.comp Primrec.snd) hpull
      exact (primrec_list_idxOf.comp (hEr.comp (Primrec.fst.comp Primrec.fst)) htarget).to₂
    exact Primrec.list_map hrow hentry
  have hrel0 : Primrec (fun T : FinRelStruct sig =>
      (Eh.elemsList T).map fun pair =>
        (table.getD pair.1 []).map fun entry =>
          (Er.elemsList T).idxOf (entry.1, entry.2.map fun k => pair.2.getD k 0)) :=
    Primrec.list_map hEh hstepTuple
  have hfull : Primrec (fun T : FinRelStruct sig =>
      ((Er.elemsList T).length,
       [(Eh.elemsList T).map fun pair =>
          (table.getD pair.1 []).map fun entry =>
            (Er.elemsList T).idxOf (entry.1, entry.2.map fun k => pair.2.getD k 0)])) :=
    Primrec.pair hsize (Primrec.list_cons.comp hrel0 (Primrec.const []))
  refine hfull.of_eq fun T => ?_
  refine Prod.ext (finRelStructToRaw_fst (freeExpCompleteFinStruct hD I r h T)).symm ?_
  rw [finRelStructToRaw_snd]
  have hfin1 : List.finRange (FinEnum.card (completeSig r h).Sym) =
      [FinEnum.equiv (α := (completeSig r h).Sym) (completeSym r h)] := by
    have hcard : FinEnum.card (completeSig r h).Sym = 1 := rfl
    refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 => ?_
    apply Fin.ext
    simp only [List.getElem_finRange, List.getElem_singleton]
    have h1 : (FinEnum.equiv (α := (completeSig r h).Sym) (completeSym r h)).val < 1 :=
      (FinEnum.equiv (α := (completeSig r h).Sym) (completeSym r h)).isLt
    simp only [List.length_singleton] at hi2
    omega
  rw [hfin1, List.map_singleton, Equiv.symm_apply_apply]
  dsimp only [freeExpCompleteFinStruct]
  rw [List.map_pmap]
  have hcongr : ∀ (l : List (ℕ × List ℕ)) (hl : ∀ x ∈ l, x ∈ Eh.elemsList T),
      l.pmap (fun pair hpair =>
        (List.finRange ((completeSig r h).ar (completeSym r h))).map fun idx =>
          (Er.elemsList T).idxOf
            ((expMinorBase Er Eh ⟨pair.1, by
                simp only [ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_map] at hpair
                obtain ⟨pIdx, _, _, heq⟩ := hpair; rw [← heq]; exact pIdx.isLt⟩ idx).val,
              (expMinorPull Er Eh ⟨pair.1, by
                simp only [ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_map] at hpair
                obtain ⟨pIdx, _, _, heq⟩ := hpair; rw [← heq]; exact pIdx.isLt⟩ idx).map
                fun k => pair.2.getD k 0)) hl =
      l.map (fun pair =>
        (table.getD pair.1 []).map fun entry =>
          (Er.elemsList T).idxOf (entry.1, entry.2.map fun k => pair.2.getD k 0)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons pair tl ih =>
      simp only [List.pmap, List.map_cons]
      refine congrArg₂ List.cons ?_ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hpair := hl pair List.mem_cons_self
      have hlt : pair.1 < Eh.numQ := by
        simp only [ExpArityData.elemsList, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_map] at hpair
        obtain ⟨pIdx, _, _, heq⟩ := hpair; rw [← heq]; exact pIdx.isLt
      have hget : table.getD pair.1 [] =
          (List.finRange ((completeSig r h).ar (completeSym r h))).map fun idx =>
            ((expMinorBase Er Eh ⟨pair.1, hlt⟩ idx).val, expMinorPull Er Eh ⟨pair.1, hlt⟩ idx) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [table, hlt])]
        simp [table]
      rw [hget, List.map_map]
      rfl
  congr 1
  exact (hcongr (Eh.elemsList T) fun _ h => h).symm

private theorem minor_cast_pnat_red {M : Minion} {n₁ n₂ m : ℕ+} (heq : n₁ = n₂)
    (g : M.Elem n₁) (π : Fin n₂ → Fin m) :
    M.minor (cast (congrArg M.Elem heq) g) π =
      M.minor g (fun k : Fin n₁ =>
        π ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg PNat.val heq)⟩) := by
  subst heq; rfl

private theorem cast_minor_pnat_red {M : Minion} {k m₁ m₂ : ℕ+} (heq : m₁ = m₂)
    (g : M.Elem k) (π : Fin k → Fin m₁) :
    cast (congrArg M.Elem heq) (M.minor g π) =
      M.minor g (fun i : Fin k => ⟨(π i).val, Nat.lt_of_lt_of_eq (π i).isLt
        (congrArg PNat.val heq)⟩) := by
  subst heq; rfl

/-- `freeExpCompleteFinStruct hD I r h T` is isomorphic to
`freeStruct (expMinion (I.quot D) T.toRelStruct) (completeStruct r h)`. -/
noncomputable def freeExpCompleteFinStruct_iso {sig : RelSig} {M : Minion} {D : Description M}
    (hD : D.IsFinite) (I : Interpretation sig M) (r h : ℕ+) (T : FinRelStruct sig) :
    RelIso (freeExpCompleteFinStruct hD I r h T).toRelStruct
      (freeStruct (expMinion (I.quot D) T.toRelStruct) (completeStruct r h)) := by
  let N := expMinion (I.quot D) T.toRelStruct
  let Er := mkExpArityData hD I r
  let Eh := mkExpArityData hD I h
  let elemsR := Er.elemsList T
  let elemsH := Eh.elemsList T
  let toN : N.Elem r ≃ Fin elemsR.length :=
    { toFun := fun e => ⟨elemsR.idxOf (Er.encodeElem e),
        List.idxOf_lt_length_iff.mpr (Er.encodeElem_mem e)⟩
      invFun := fun i => (Er.encodeElem_surjective (List.getElem_mem i.isLt)).choose
      left_inv := fun e => by
        apply Er.encodeElem_injective
        have hspec := (Er.encodeElem_surjective
          (List.getElem_mem (List.idxOf_lt_length_iff.mpr (Er.encodeElem_mem e)))).choose_spec
        rw [hspec, List.getElem_idxOf]
      right_inv := fun i => by
        apply Fin.ext
        change elemsR.idxOf (Er.encodeElem
          (Er.encodeElem_surjective (List.getElem_mem i.isLt)).choose) = i.val
        rw [(Er.encodeElem_surjective (List.getElem_mem i.isLt)).choose_spec]
        exact (Er.nodup_elemsList T).idxOf_getElem i.val i.isLt }
  let A := completeStruct r h
  let R0 : (completeSig r h).Sym := completeSym r h
  have hA : 0 < A.size := r.pos
  have hR : 0 < (A.rels R0).length := by rw [completeStruct_rel_length]; exact h.pos
  have hAsz : pnatOfPos A.size hA = r := PNat.eq rfl
  have hRlen : pnatOfPos (A.rels R0).length hR = h := PNat.eq (completeStruct_rel_length r h)
  have hAsz_val : (pnatOfPos A.size hA : ℕ) = (r : ℕ) := rfl
  have hRlen_val : (pnatOfPos (A.rels R0).length hR : ℕ) = (h : ℕ) :=
    completeStruct_rel_length r h
  let eDom : (freeStruct N A).Dom ≃ N.Elem r :=
    (freeStructDomEquiv N hA).trans (Equiv.cast (congrArg N.Elem hAsz))
  refine
    { toEquiv := toN.symm.trans eDom.symm
      map_rel_iff := fun R t => ?_ }
  have hReq : R = R0 := by cases R; rfl
  subst hReq
  change (eDom.symm ∘ toN.symm ∘ t) ∈ (freeStruct N A).Rel R0 ↔
    t ∈ (freeExpCompleteFinStruct hD I r h T).rels R0
  have hlhs : (eDom.symm ∘ toN.symm ∘ t) ∈ (freeStruct N A).Rel R0 ↔
      ∃ g : N.Elem h, ∀ idx : Fin ((completeSig r h).ar R0),
        toN.symm (t idx) = N.minor g ((finFunEquivPow r h).symm idx) := by
    rw [freeStruct_mem_rel_iff N hA R0]
    constructor
    · rintro ⟨_, g, hg⟩
      let g' : N.Elem h := cast (congrArg N.Elem hRlen) g
      refine ⟨g', fun idx => ?_⟩
      have hi := hg idx
      have he : toN.symm (t idx) =
          cast (congrArg N.Elem hAsz)
            (freeStructDomEquiv N hA ((eDom.symm ∘ toN.symm ∘ t) idx)) := by
        change toN.symm (t idx) = eDom (eDom.symm (toN.symm (t idx)))
        rw [eDom.apply_symm_apply]
      have h1 : cast (congrArg N.Elem hAsz)
          (freeStructDomEquiv N hA ((eDom.symm ∘ toN.symm ∘ t) idx)) =
          N.minor g (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) :=
        (congrArg (cast (congrArg N.Elem hAsz)) hi).trans (cast_minor_pnat_red hAsz g _)
      have h2 : N.minor g' ((finFunEquivPow r h).symm idx) =
          N.minor g (fun k => ((finFunEquivPow r h).symm idx)
            ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hRlen_val⟩) :=
        minor_cast_pnat_red hRlen g _
      refine (he.trans h1).trans ((congrArg (N.minor g) ?_).trans h2.symm)
      funext k
      apply Fin.ext
      have hlt : k.val < h := Nat.lt_of_lt_of_eq k.isLt hRlen_val
      exact congrArg Fin.val (completeStruct_rel_getElem r h ⟨k.val, hlt⟩ idx)
    · rintro ⟨g, hg⟩
      let g' : N.Elem (pnatOfPos (A.rels R0).length hR) := cast (congrArg N.Elem hRlen.symm) g
      refine ⟨hR, g', fun idx => ?_⟩
      apply (Equiv.cast (congrArg N.Elem hAsz)).injective
      change eDom (eDom.symm (toN.symm (t idx))) =
        cast (congrArg N.Elem hAsz) (N.minor g' fun k => (A.rels R0)[k.val] idx)
      rw [eDom.apply_symm_apply, hg idx]
      have h2 : cast (congrArg N.Elem hAsz) (N.minor g' fun k => (A.rels R0)[k.val] idx) =
          N.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) :=
        cast_minor_pnat_red hAsz g' _
      have h3 : N.minor g' (fun k => ⟨(((A.rels R0)[k.val]'k.isLt) idx).val,
          Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'k.isLt) idx).isLt hAsz_val⟩) =
          N.minor g (fun k => ⟨(((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
            idx).val,
            Nat.lt_of_lt_of_eq (((A.rels R0)[k.val]'(Nat.lt_of_lt_of_eq k.isLt hRlen_val.symm))
              idx).isLt hAsz_val⟩) :=
        minor_cast_pnat_red hRlen.symm g _
      refine (congrArg (N.minor g) ?_).trans (h2.trans h3).symm
      funext k
      apply Fin.ext
      exact (congrArg Fin.val (completeStruct_rel_getElem r h k idx)).symm
  have hrhs : t ∈ (freeExpCompleteFinStruct hD I r h T).rels R0 ↔
      ∃ g : N.Elem h, ∀ idx : Fin ((completeSig r h).ar R0),
        toN.symm (t idx) = N.minor g ((finFunEquivPow r h).symm idx) := by
    let t' : Fin ((completeSig r h).ar (completeSym r h)) → Fin elemsR.length := t
    change t' ∈ elemsH.pmap _ _ ↔
      ∃ g : N.Elem h, ∀ idx : Fin ((completeSig r h).ar (completeSym r h)),
        toN.symm (t' idx) = N.minor g ((finFunEquivPow r h).symm idx)
    rw [List.mem_pmap]
    constructor
    · rintro ⟨pair, hpair, ht'⟩
      obtain ⟨g, hg⟩ := Eh.encodeElem_surjective hpair
      refine ⟨g, fun idx => ?_⟩
      apply toN.injective
      rw [toN.apply_symm_apply, ← ht']
      apply Fin.ext
      exact congrArg elemsR.idxOf (expMinorTarget_eq Er Eh g hg _ idx)
    · rintro ⟨g, hg⟩
      refine ⟨Eh.encodeElem g, Eh.encodeElem_mem g, ?_⟩
      funext idx
      apply toN.symm.injective
      rw [hg idx]
      apply toN.injective
      rw [toN.apply_symm_apply]
      apply Fin.ext
      exact congrArg elemsR.idxOf (expMinorTarget_eq Er Eh g rfl _ idx)
  exact hlhs.trans hrhs.symm

/-! ### Theorems `th:reduction_undecidability` and `th:reduction_undecidability_disjoint_union` -/

private noncomputable def expMinionClosureIso {sig : RelSig} {M : Minion}
    {D : Description M} (hD : D.IsFinite) {I : Interpretation sig M} {r h : ℕ+}
    (hrh : r ≤ h) (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r)
    (T : FinRelStruct sig) :
    MinionIso (minionClosure (expMinion (I.quot D) T.toRelStruct) h)
      (polMinion (completeStruct r h).toRelStruct
        (freeExpCompleteFinStruct hD I r h T).toRelStruct) :=
  let e1 := minionClosure_iso_pol_completeStruct
    (expMinion_hasRankAtMost (D := D) (I := I) (T := T.toRelStruct) hDr hUr) hrh
  let e2 := polMinion_iso_of_relIso (A := (completeStruct r h).toRelStruct)
    (freeExpCompleteFinStruct_iso hD I r h T).symm
  { toEquiv := e1.toEquiv.trans e2.toEquiv
    map_minor := fun f π => by
      change e2.toEquiv (e1.toEquiv
        ((minionClosure (expMinion (I.quot D) T.toRelStruct) h).minor f π)) = _
      rw [e1.map_minor, e2.map_minor]; rfl }

/-- Exact equivalence for `B(T) = freeExpCompleteFinStruct hD I r h T`:
when `I` is internal at arity `h` w.r.t. `D` and rank-bounded by `r ≤ h`,
`S_I → T` iff `M → Pol(K_r^h, B(T))`. -/
theorem hasMinionHom_freeExpCompleteFinStruct_iff {sig : RelSig} {M : Minion}
    {D : Description M} (hD : D.IsFinite) {I : Interpretation sig M} {r h : ℕ+}
    (hI : I.IsInternal D h) (hrh : r ≤ h)
    (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r)
    (T : FinRelStruct sig) :
    HasHom (globalStruct I) T.toRelStruct ↔
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct
        (freeExpCompleteFinStruct hD I r h T).toRelStruct) := by
  let N := expMinion (I.quot D) T.toRelStruct
  let eIso := expMinionClosureIso hD hrh hDr hUr T
  constructor
  · intro hIT
    have hMN : HasMinionHom M N := hasMinionHom_expMinion_of_hasHom hI.isDescStable hIT
    have hcl : HasMinionHom M (minionClosure N h) :=
      (hasPartialMinionHom_iff_hasMinionHom_closure M N h).mp ⟨hMN.some.toPartial h⟩
    exact ⟨eIso.toHom.comp hcl.some⟩
  · rintro ⟨H⟩
    have hcl : HasMinionHom M (minionClosure N h) := ⟨eIso.symm.toHom.comp H⟩
    obtain ⟨F⟩ := (hasPartialMinionHom_iff_hasMinionHom_closure M N h).mpr hcl
    exact ⟨relHom_of_partialHom_expMinion hI F⟩

/-- **Theorem `th:reduction_undecidability`** (`main.tex:1210-1231`):
If `Hom(G, ·)` is undecidable, `I` is internal at arity `h` w.r.t. finite `D`, `S_I` is finitely
equivalent to `G`, and `r ≤ h` bounds the arities of `D` and `U^I`, then deciding
`M → Pol(K_r^h, B)` over finite structures `B : FinRelStruct (completeSig r h)` is undecidable. -/
theorem undecidable_minionHom_of_interpretation {sig : RelSig} {G : RelStruct sig} {M : Minion}
    {D : Description M} (hD : D.IsFinite) {I : Interpretation sig M} {r h : ℕ+}
    (hUndec : ¬ ComputablePred (fun T : FinRelStruct sig => T ∈ HomSet G))
    (hI : I.IsInternal D h) (hfe : FinitelyEquivalent (globalStruct I) G) (hrh : r ≤ h)
    (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r) :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig r h) =>
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct)) := by
  intro hDec
  apply hUndec
  refine ComputablePred.computable_of_manyOneReducible
    ⟨freeExpCompleteFinStruct hD I r h, (primrec_freeExpCompleteFinStruct hD I r h).to_comp,
      fun T => ?_⟩ hDec
  exact (finitelyEquivalent_hom_iff hfe T).symm.trans
    (hasMinionHom_freeExpCompleteFinStruct_iff hD hI hrh hDr hUr T)

/-- Valid-template corollary of **Theorem `th:reduction_undecidability`**: when `M(1)` is nonempty,
deciding `K_r^h → B ∧ M → Pol(K_r^h, B)` over `B : FinRelStruct (completeSig r h)` (and hence
deciding `M → Pol(A, B)` over valid arbitrary-signature `EncodedTemplate`s) is undecidable. -/
theorem undecidable_validTemplate_minionHom_of_interpretation {sig : RelSig} {G : RelStruct sig}
    {M : Minion} (hM1 : Nonempty (M.Elem 1))
    {D : Description M} (hD : D.IsFinite) {I : Interpretation sig M} {r h : ℕ+}
    (hUndec : ¬ ComputablePred (fun T : FinRelStruct sig => T ∈ HomSet G))
    (hI : I.IsInternal D h) (hfe : FinitelyEquivalent (globalStruct I) G) (hrh : r ≤ h)
    (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r) :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig r h) =>
      HasHom (completeStruct r h).toRelStruct B.toRelStruct ∧
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct)) := by
  intro hDec
  apply undecidable_minionHom_of_interpretation hD hUndec hI hfe hrh hDr hUr
  refine hDec.of_eq fun B => ?_
  constructor
  · exact And.right
  · intro hMP
    refine ⟨?_, hMP⟩
    obtain ⟨f⟩ := hM1
    obtain ⟨H⟩ := hMP
    let p := H.toFun f
    exact ⟨⟨fun a => p.toFun (fun _ => a),
      fun R t ht => p.map_rel R (fun i _ => t i) (fun _ => ht)⟩⟩

/-- **Theorem `th:reduction_undecidability_disjoint_union`** (`main.tex:1235-1258`):
For a disjoint union `M = ⨆_k M_k`, finite `D`, interpretation `I` internal at arity `h` w.r.t.
`D`, `S_{I_k}` finitely equivalent to `G k` for every `k`, and rank bound `r ≤ h`:
the primitive-recursive map `B = freeExpCompleteFinStruct hD I r h` satisfies
`G k → T ↔ M_k → Pol(K_r^h, B(T))` for every `T` and every `k`.
In particular, `Hom(G, ·)`, `Hom_eg(G, ·)`, and `Hom_io(G, ·)` are many-one computable reducible
to the corresponding minion-homomorphism sets over finite templates `(K_r^h, B)`. -/
theorem reduction_undecidability_disjointUnion {sig : RelSig} {ι : Type*}
    {G : ι → RelStruct sig} {F : ι → Minion}
    {D : Description (Minion.disjointUnion F)} (hD : D.IsFinite)
    {I : Interpretation sig (Minion.disjointUnion F)} {r h : ℕ+}
    (hI : I.IsInternal D h) (hrh : r ≤ h)
    (hfe : ∀ k : ι, FinitelyEquivalent (globalStruct (I.restrictSummand k)) (G k))
    (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r) :
    Primrec (freeExpCompleteFinStruct hD I r h) ∧
    ∀ (T : FinRelStruct sig) (k : ι),
      HasHom (G k) T.toRelStruct ↔
        HasMinionHom (F k) (polMinion (completeStruct r h).toRelStruct
          (freeExpCompleteFinStruct hD I r h T).toRelStruct) := by
  refine ⟨primrec_freeExpCompleteFinStruct hD I r h, fun T k => ?_⟩
  let N := expMinion (I.quot D) T.toRelStruct
  let eIso := expMinionClosureIso hD hrh hDr hUr T
  rw [← finitelyEquivalent_hom_iff (hfe k) T]
  constructor
  · intro hHk
    have hMN := hasMinionHom_expMinion_disjointUnion hI.isDescStable hHk
    have hcl : HasMinionHom (F k) (minionClosure N h) :=
      (hasPartialMinionHom_iff_hasMinionHom_closure (F k) N h).mp ⟨hMN.some.toPartial h⟩
    exact ⟨eIso.toHom.comp hcl.some⟩
  · rintro ⟨H⟩
    have hcl : HasMinionHom (F k) (minionClosure N h) := ⟨eIso.symm.toHom.comp H⟩
    obtain ⟨Hp⟩ := (hasPartialMinionHom_iff_hasMinionHom_closure (F k) N h).mpr hcl
    exact ⟨relHom_of_partialHom_expMinion_disjointUnion hI Hp⟩

/-! ### Theorem `th:reduction_non_computability` (`main.tex:1266-1292`) -/

private theorem primrec_of_finite_support {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → β) (d : β) (S : List α)
    (hS : ∀ a, a ∉ S → f a = d) : Primrec f := by
  classical
  have hrec : ∀ l : List α,
      Primrec (fun a : α => if a ∈ l then f a else d) := by
    intro l
    induction l with
    | nil => exact (Primrec.const d).of_eq fun _ => by simp
    | cons x tl ih =>
      have heq : PrimrecPred (fun a : α => a = x) := Primrec.eq.comp Primrec.id (Primrec.const x)
      exact (Primrec.ite heq (Primrec.const (f x)) ih).of_eq fun a => by
        by_cases h : a = x
        · subst h; simp
        · simp [h]
  exact (hrec S).of_eq fun a => by
    by_cases h : a ∈ S
    · simp [h]
    · simp [h, hS a h]

/-- **Theorem `th:reduction_non_computability`** (`main.tex:1266-1292`):
Let `G` be a `Σ`-structure on a `Primcodable` domain, `M` a minion with `Primcodable M.Total`,
`D` a finite description, `I` a `Σ`-interpretation over `M`, and `r ≤ h` such that:
1. There is a finite `Σ`-structure `T` with `G → T` for which no homomorphism `G → T` is
   computable,
2. `I` is internal at arity `h` w.r.t. `D`,
3. `S_I` is finitely equivalent to `G`,
4. There is a computable homomorphism `F : G → S_I`, and
5. `r ≥ ar(Q)` for every `Q ∈ D` and `r ≥ ar(U^I)`.

Then there exists a finite structure `B : FinRelStruct (completeSig r h)` such that
`M → Pol(K_r^h, B)`, yet no minion homomorphism `H : M → Pol(K_r^h, B)` is computable. -/
theorem exists_noncomputable_minionHom_of_interpretation {sig : RelSig} {M : Minion}
    {D : Description M} (hD : D.IsFinite) {G : RelStruct sig} [Primcodable G.Dom]
    [Primcodable M.Total] {I : Interpretation sig M} {r h : ℕ+}
    {T : FinRelStruct sig}
    (hGT : HasHom G T.toRelStruct)
    (hNoComp : ¬ ∃ H : RelHom G T.toRelStruct,
      @Computable G.Dom (Fin T.size) _ _ H.toFun)
    (hI : I.IsInternal D h)
    (hfe : FinitelyEquivalent (globalStruct I) G)
    (hCompF : ∃ F : RelHom G (globalStruct I),
      Computable (fun x : G.Dom => (⟨I.dom.ar, (F x).val⟩ : M.Total)))
    (hrh : r ≤ h) (hDr : ∀ k : D.Idx, (D.prop k).ar ≤ r) (hUr : I.dom.ar ≤ r) :
    ∃ B : FinRelStruct (completeSig r h),
      HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct) ∧
      ¬ ∃ H : MinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct),
        Computable (fun p : M.Total => (⟨p.1, H.toFun p.2⟩ :
          (polMinion (completeStruct r h).toRelStruct B.toRelStruct).Total)) := by
  classical
  let B := freeExpCompleteFinStruct hD I r h T
  have hIT : HasHom (globalStruct I) T.toRelStruct :=
    (finitelyEquivalent_hom_iff hfe T).mpr hGT
  have hMP : HasMinionHom M (polMinion (completeStruct r h).toRelStruct B.toRelStruct) :=
    (hasMinionHom_freeExpCompleteFinStruct_iff hD hI hrh hDr hUr T).mp hIT
  refine ⟨B, hMP, ?_⟩
  rintro ⟨H, hHcomp⟩
  obtain ⟨F, hFcomp⟩ := hCompF
  let N := expMinion (I.quot D) T.toRelStruct
  let eIso := expMinionClosureIso hD hrh hDr hUr T
  let H' : PartialMinionHom
      (polMinion (completeStruct r h).toRelStruct B.toRelStruct) N h :=
    (minionClosure_partialIso N h).symm.toPartialHom.comp (eIso.symm.toHom.toPartial h)
  let Hcomp : PartialMinionHom M N h := H'.comp (H.toPartial h)
  let Hglob : RelHom (globalStruct I) T.toRelStruct :=
    relHom_of_partialHom_expMinion hI Hcomp
  let Htot : RelHom G T.toRelStruct := Hglob.comp F
  let htotFun : G.Dom → Fin T.size := fun x => Htot.toFun x
  have hTpos : 0 < T.size := by
    by_contra h0
    rcases isEmpty_or_nonempty G.Dom with hGe | hGne
    · have hcomp_empty : Computable htotFun := by
        change Partrec (fun x : G.Dom => (htotFun x : Part (Fin T.size)))
        unfold Partrec
        exact Nat.Partrec.none.of_eq fun n => by
          cases hdec : Encodable.decode (α := G.Dom) n with
          | none => simp
          | some x => exact (hGe.false x).elim
      exact hNoComp ⟨Htot, hcomp_empty⟩
    · obtain ⟨x0⟩ := hGne
      have := (htotFun x0).isLt; omega
  let d0 : Fin T.size := ⟨0, hTpos⟩
  let Pol := polMinion (completeStruct r h).toRelStruct B.toRelStruct
  let extract (p : Pol.Total) : Fin T.size :=
    if hn : p.1 = I.dom.ar then
      let elem : N.Elem I.dom.ar := H'.toFun hI.1.1 (cast (congrArg Pol.Elem hn) p.2)
      if hmem : elem.base ∈ (I.quot D).dom.pred then canonProj elem hmem else d0
    else d0
  have hPolFin : Finite (Pol.Elem I.dom.ar) := polMinion_isLocallyFinite _ _ I.dom.ar
  let _ : Fintype (Pol.Elem I.dom.ar) := @Fintype.ofFinite _ hPolFin
  let supp : List Pol.Total :=
    Finset.univ.toList.map fun e : Pol.Elem I.dom.ar => (⟨I.dom.ar, e⟩ : Pol.Total)
  have hextract_prim : Primrec extract := by
    refine primrec_of_finite_support extract d0 supp fun p hp => ?_
    dsimp only [extract]
    by_cases hn : p.1 = I.dom.ar
    · exfalso
      apply hp
      simp only [supp, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      rcases p with ⟨n, e⟩
      dsimp only at hn
      subst hn
      exact ⟨e, rfl⟩
    · simp only [hn, ↓reduceDIte]
  have hHtot_comp : Computable htotFun := by
    refine (hextract_prim.to_comp.comp (hHcomp.comp hFcomp)).of_eq fun x => ?_
    dsimp only [extract, Function.comp_apply, htotFun]
    simp only [↓reduceDIte, cast_eq]
    have hmem : (H'.toFun hI.1.1 (H.toFun (F x).val)).base ∈ (I.quot D).dom.pred :=
      hI.1.2.2 ((expMinionFst (I.quot D) T.toRelStruct).toPartial h |>.comp Hcomp) (F x).val
        hI.1.1 (F x).2
    simp only [hmem, ↓reduceDIte]
    exact (relHom_of_partialHom_expMinion_apply hI Hcomp (F x) hmem).symm
  exact hNoComp ⟨Htot, hHtot_comp⟩

end ComputableFreeExp

end Papers.arxiv_2504_04639
