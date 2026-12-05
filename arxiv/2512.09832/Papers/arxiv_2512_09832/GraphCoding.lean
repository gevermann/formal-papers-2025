module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.GraphCodingOps

/-!
# Rigid Graph Coding: `AllGraphs` is on Top for CBF, BBF, and Borel Reducibility

This module completes the rigid graph coding construction from `GraphCodingBase`,
`GraphCodingGeometry`, and `GraphCodingOps`:

- Unique gadget extraction (`uniqueGadget`) and its Turing operator `isTuringOpOn_uniqueGadget`.
- **`allGraphs_onTopCBF`**: the class `AllGraphs` of all countable simple graphs is on top for
  effective bi-interpretability (`OnTopCBF`).
- **`allGraphs_onTopBBF`** and **`allGraphs_onTopBorel`**: immediate corollaries for infinitary
  bi-interpretability (`OnTopBBF`) and Borel reducibility (`OnTopBorel`).
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section GraphCodingMain

/-! ### 1. Unique gadget extraction and Turing operator -/

/-- Unique gadget witness for slot `σ` inside a graph `d` isomorphic to `codeGraphConfig O'`. -/
noncomputable def uniqueGadget (d : RelationalConfiguration Language.graph ℕ) (σ : CodeSlot) :
    List ℕ :=
  let _ := Classical.dec
  let xs := (slotTup σ).map (Nat.nth (isCodeDom d))
  if h : ∃ ws, IsGadgetWitness d xs (slotK σ) ws then Classical.choose h else []

/-- For `d = π • codeGraphConfig O'`, domain enumeration induces a permutation `τ : Equiv.Perm ℕ`
satisfying `π (2 * v) = Nat.nth (isCodeDom d) (τ v)`. -/
theorem exists_domPerm_of_smul (O' : ℕ → ℕ) (π : Equiv.Perm ℕ) :
    ∃ τ : Equiv.Perm ℕ, ∀ v, π (2 * v) = Nat.nth (isCodeDom (π • codeGraphConfig O')) (τ v) := by
  classical
  let d := π • codeGraphConfig O'
  have hinf : {u | isCodeDom d u}.Infinite := by
    simpa [d, ofAtomicDiag_atomicDiag] using
      infinite_isCodeDom_of_mem_codeIsoDiagSet ⟨O', π, rfl⟩
  let toF : ℕ → ℕ := fun v => Nat.count (isCodeDom d) (π (2 * v))
  let invF : ℕ → ℕ := fun w => (π⁻¹ (Nat.nth (isCodeDom d) w)) / 2
  have hdom_pi : ∀ v, isCodeDom d (π (2 * v)) := fun v =>
    (isCodeDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl (2 * v)).mp
      ((isCodeDom_codeGraphConfig_iff O' (2 * v)).mpr (by omega))
  have heven_inv : ∀ w, (π⁻¹ (Nat.nth (isCodeDom d) w)) % 2 = 0 := fun w => by
    have hm : isCodeDom d (Nat.nth (isCodeDom d) w) := Nat.nth_mem_of_infinite hinf w
    have hm' : isCodeDom (codeGraphConfig O') (π⁻¹ (Nat.nth (isCodeDom d) w)) := by
      have := (isCodeDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl
        (π⁻¹ (Nat.nth (isCodeDom d) w))).mpr
      exact this (by simpa [d] using hm)
    exact (isCodeDom_codeGraphConfig_iff O' _).mp hm'
  refine ⟨⟨toF, invF, fun v => ?_, fun w => ?_⟩, fun v => (Nat.nth_count (hdom_pi v)).symm⟩
  · dsimp only [toF, invF]
    rw [Nat.nth_count (hdom_pi v), Equiv.Perm.inv_def, Equiv.symm_apply_apply]; omega
  · dsimp only [toF, invF]
    have hev := heven_inv w
    have h2 : 2 * ((π⁻¹ (Nat.nth (isCodeDom d) w)) / 2) = π⁻¹ (Nat.nth (isCodeDom d) w) := by omega
    rw [h2, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact Nat.count_nth_of_infinite hinf w

theorem uniqueGadget_eq_of_domPerm (O' : ℕ → ℕ) (π τ : Equiv.Perm ℕ)
    (hτ : ∀ v, π (2 * v) = Nat.nth (isCodeDom (π • codeGraphConfig O')) (τ v)) (σ : CodeSlot) :
    uniqueGadget (π • codeGraphConfig O') σ = (canonGadgetList (mapSlot τ⁻¹ σ)).map π := by
  let d := π • codeGraphConfig O'
  have hnth : ∀ v, Nat.nth (isCodeDom d) v = π (2 * τ⁻¹ v) := fun v => by
    have := hτ (τ⁻¹ v); simpa using this.symm
  let σ₀ := mapSlot τ⁻¹ σ
  have hxs : (slotTup σ).map (Nat.nth (isCodeDom d)) =
      ((slotTup σ₀).map (fun v => 2 * v)).map π := by
    rw [List.map_map, slotTup_mapSlot, List.map_map]
    congr 1; funext v; exact hnth v
  have hk : slotK σ = slotK σ₀ := (slotK_mapSlot τ⁻¹ σ).symm
  have hex : ∃ ws, IsGadgetWitness d ((slotTup σ).map (Nat.nth (isCodeDom d))) (slotK σ) ws := by
    refine ⟨(canonGadgetList σ₀).map π, ?_⟩
    rw [hxs, hk]
    exact (isGadgetWitness_of_perm_smul (c := codeGraphConfig O') (f := π) rfl _ _ _).mp
      (isGadgetWitness_canon O' σ₀)
  have huniq : ∀ ws, IsGadgetWitness d ((slotTup σ).map (Nat.nth (isCodeDom d))) (slotK σ) ws →
      ws = (canonGadgetList σ₀).map π := by
    intro ws hws
    have hws' : IsGadgetWitness (codeGraphConfig O')
        ((slotTup σ₀).map (fun v => 2 * v)) (slotK σ₀) (ws.map (⇑π⁻¹)) := by
      have h1 := (isGadgetWitness_of_perm_smul (c := codeGraphConfig O') (f := π) rfl
        ((slotTup σ₀).map (fun v => 2 * v)) (slotK σ₀) (ws.map (⇑π⁻¹))).mpr
      have hmap : (ws.map (⇑π⁻¹)).map π = ws := by simp [List.map_map]
      rw [hmap, ← hxs] at h1
      exact h1 (hk ▸ hws)
    have heq := isGadgetWitness_unique_codeGraphConfig O' σ₀ (ws.map (⇑π⁻¹)) hws'
    have hmap := congrArg (List.map π) heq
    simpa [List.map_map] using hmap
  dsimp only [uniqueGadget]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact huniq _ (Classical.choose_spec hex)

theorem uniqueGadget_spec_of_smul (O' : ℕ → ℕ) (π : Equiv.Perm ℕ) (σ : CodeSlot) :
    IsGadgetWitness (π • codeGraphConfig O')
      ((slotTup σ).map (Nat.nth (isCodeDom (π • codeGraphConfig O'))))
      (slotK σ) (uniqueGadget (π • codeGraphConfig O') σ) ∧
    ∀ ws, IsGadgetWitness (π • codeGraphConfig O')
      ((slotTup σ).map (Nat.nth (isCodeDom (π • codeGraphConfig O'))))
      (slotK σ) ws → ws = uniqueGadget (π • codeGraphConfig O') σ := by
  obtain ⟨τ, hτ⟩ := exists_domPerm_of_smul O' π
  let d := π • codeGraphConfig O'
  have hnth : ∀ v, Nat.nth (isCodeDom d) v = π (2 * τ⁻¹ v) := fun v => by
    have := hτ (τ⁻¹ v); simpa using this.symm
  let σ₀ := mapSlot τ⁻¹ σ
  have hxs : (slotTup σ).map (Nat.nth (isCodeDom d)) =
      ((slotTup σ₀).map (fun v => 2 * v)).map π := by
    rw [List.map_map, slotTup_mapSlot, List.map_map]
    congr 1; funext v; exact hnth v
  have hk : slotK σ = slotK σ₀ := (slotK_mapSlot τ⁻¹ σ).symm
  rw [uniqueGadget_eq_of_domPerm O' π τ hτ σ]
  refine ⟨by
    rw [hxs, hk]
    exact (isGadgetWitness_of_perm_smul (c := codeGraphConfig O') (f := π) rfl _ _ _).mp
      (isGadgetWitness_canon O' σ₀),
    fun ws hws => ?_⟩
  have hws' : IsGadgetWitness (codeGraphConfig O')
      ((slotTup σ₀).map (fun v => 2 * v)) (slotK σ₀) (ws.map (⇑π⁻¹)) := by
    have h1 := (isGadgetWitness_of_perm_smul (c := codeGraphConfig O') (f := π) rfl
      ((slotTup σ₀).map (fun v => 2 * v)) (slotK σ₀) (ws.map (⇑π⁻¹))).mpr
    have hmap : (ws.map (⇑π⁻¹)).map π = ws := by simp [List.map_map]
    rw [hmap, ← hxs] at h1
    exact h1 (hk ▸ hws)
  have heq := isGadgetWitness_unique_codeGraphConfig O' σ₀ (ws.map (⇑π⁻¹)) hws'
  have hmap := congrArg (List.map π) heq
  simpa [List.map_map] using hmap

theorem uniqueGadget_codeGraphConfig (O' : ℕ → ℕ) (σ : CodeSlot) :
    uniqueGadget (codeGraphConfig O') σ = canonGadgetList σ := by
  have h1 := uniqueGadget_eq_of_domPerm O' 1 1 (fun v => by
    rw [one_smul, nth_isCodeDom_codeGraphConfig]; rfl) σ
  simpa using h1

/-- Verifier for `(xs, ws)` encoding `xs = (slotTupN s).map (domNth d)` and
`IsGadgetWitness d xs (slotKN s) ws`, reading from `pref` of `join2 (atomicDiag d) (domNth d)`. -/
private def gadWitCheck (s code : ℕ) (pref : List ℕ) : Bool :=
  let xs := Denumerable.ofNat (List ℕ) code.unpair.1
  let ws := Denumerable.ofNat (List ℕ) code.unpair.2
  let m := slotMN s
  let k := slotKN s
  let sz := slotSizeN s
  decide (xs.length = m) &&
  allBelow m (fun i => decide (xs.getD i 0 = pref.getD (2 * (slotTupN s).getD i 0 + 1) 0)) &&
  decide (ws.length = sz) &&
  listNodupBool ws &&
  allBelow m (fun i => decide (pref.getD (2 * atomAdjCode (xs.getD i 0) (ws.getD i 0)) 0 ≠ 0)) &&
  allBelow sz (fun i => allBelow sz fun j =>
    !localAdjBool m k false i j ||
      decide (pref.getD (2 * atomAdjCode (ws.getD i 0) (ws.getD j 0)) 0 ≠ 0))

private def gadWitBound (s code : ℕ) : ℕ :=
  let xs := Denumerable.ofNat (List ℕ) code.unpair.1
  let ws := Denumerable.ofNat (List ℕ) code.unpair.2
  max (2 * listMax (slotTupN s) + 2) (2 * pairAdjBound (xs ++ ws) + 2)

private theorem primrec_gadWitBound : Primrec (fun p : ℕ × ℕ => gadWitBound p.1 p.2) := by
  let ps : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  let pc : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  let pxs := (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pc)
  let pws := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pc)
  have h1 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (primrec_listMax.comp (primrec_slotTupN.comp ps))) (.const 2)
  have h2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (primrec_pairAdjBound.comp (Primrec.list_append.comp pxs pws))) (.const 2)
  exact Primrec.nat_max.comp h1 h2

private theorem primrec_gadWitCheck :
    Primrec (fun p : ℕ × ℕ × List ℕ => gadWitCheck p.1 p.2.1 p.2.2) := by
  let ps : Primrec (fun p : ℕ × ℕ × List ℕ => p.1) := Primrec.fst
  let pc : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  let pp : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  let pxs := (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pc)
  let pws := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pc)
  let pm := primrec_slotMN.comp ps
  let pk := primrec_slotKN.comp ps
  let psz := primrec_slotSizeN.comp ps
  let ptup := primrec_slotTupN.comp ps
  have h1 := primrec_decide_eq (Primrec.list_length.comp pxs) pm
  have h2 : Primrec (fun p : ℕ × ℕ × List ℕ =>
      allBelow (slotMN p.1) fun i =>
        decide ((Denumerable.ofNat (List ℕ) p.2.1.unpair.1).getD i 0 =
          p.2.2.getD (2 * (slotTupN p.1).getD i 0 + 1) 0)) :=
    primrec_allBelow pm
      (primrec_decide_eq
        (primrec_getD.comp (Primrec.pair (pxs.comp Primrec.fst) Primrec.snd))
        (primrec_getD.comp (Primrec.pair (pp.comp Primrec.fst)
          (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
            (primrec_getD.comp (Primrec.pair (ptup.comp Primrec.fst) Primrec.snd)))))))
  have h3 := primrec_decide_eq (Primrec.list_length.comp pws) psz
  have h4 := primrec_listNodupBool.comp pws
  have h5 : Primrec (fun p : ℕ × ℕ × List ℕ =>
      allBelow (slotMN p.1) fun i =>
        decide (p.2.2.getD (2 * atomAdjCode
          ((Denumerable.ofNat (List ℕ) p.2.1.unpair.1).getD i 0)
          ((Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD i 0)) 0 ≠ 0)) :=
    primrec_allBelow pm
      (primrec_decide_ne
        (primrec_getD.comp (Primrec.pair (pp.comp Primrec.fst)
          (Primrec.nat_mul.comp (.const 2) (primrec_atomAdjCode.comp (Primrec.pair
            (primrec_getD.comp (Primrec.pair (pxs.comp Primrec.fst) Primrec.snd))
            (primrec_getD.comp (Primrec.pair (pws.comp Primrec.fst) Primrec.snd)))))))
        (.const 0))
  have h6inner : Primrec (fun q : ((ℕ × ℕ × List ℕ) × ℕ) × ℕ =>
      !localAdjBool (slotMN q.1.1.1) (slotKN q.1.1.1) false q.1.2 q.2 ||
        decide (q.1.1.2.2.getD (2 * atomAdjCode
          ((Denumerable.ofNat (List ℕ) q.1.1.2.1.unpair.2).getD q.1.2 0)
          ((Denumerable.ofNat (List ℕ) q.1.1.2.1.unpair.2).getD q.2 0)) 0 ≠ 0)) :=
    Primrec.or.comp
      (Primrec.not.comp (primrec_localAdjBool.comp (Primrec.pair
        (Primrec.pair (pm.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (pk.comp (Primrec.fst.comp Primrec.fst)) (.const false)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
      (primrec_decide_ne
        (primrec_getD.comp (Primrec.pair (pp.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_mul.comp (.const 2) (primrec_atomAdjCode.comp (Primrec.pair
            (primrec_getD.comp (Primrec.pair (pws.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst)))
            (primrec_getD.comp (Primrec.pair (pws.comp (Primrec.fst.comp Primrec.fst))
              Primrec.snd)))))))
        (.const 0))
  have h6 := primrec_allBelow psz (primrec_allBelow (psz.comp Primrec.fst) h6inner)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5) h6

/-- Computing the encoded unique gadget list for slot `slotDecode s` from `atomicDiag d` is a
Turing operator on `codeIsoDiagSet`. -/
theorem isTuringOpOn_uniqueGadget :
    IsTuringOpOn codeIsoDiagSet (fun O s =>
      Encodable.encode (uniqueGadget (ofAtomicDiag (L := Language.graph) O) (slotDecode s))) := by
  let S2 := (fun O => join2 O (fun v =>
      Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v)) '' codeIsoDiagSet
  have hjoin := (IsTuringOpOn.id codeIsoDiagSet).join2 isTuringOpOn_domNth
  have hiff : ∀ (O : ℕ → ℕ), O ∈ codeIsoDiagSet → ∀ (s code : ℕ),
      gadWitCheck s code
        ((List.range (gadWitBound s code)).map
          (join2 O (Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O))))) = true ↔
        (Denumerable.ofNat (List ℕ) code.unpair.1 =
            (slotTup (slotDecode s)).map
              (Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O))) ∧
         IsGadgetWitness (ofAtomicDiag (L := Language.graph) O)
            (Denumerable.ofNat (List ℕ) code.unpair.1) (slotK (slotDecode s))
            (Denumerable.ofNat (List ℕ) code.unpair.2)) := by
    intro O hO s code
    set d := ofAtomicDiag (L := Language.graph) O
    set xs := Denumerable.ofNat (List ℕ) code.unpair.1
    set ws := Denumerable.ofNat (List ℕ) code.unpair.2
    have hsg := isSimpleGraph_of_mem_codeIsoDiagSet hO
    have hOeq : O = atomicDiag d := by
      rcases hO with ⟨O', π, rfl⟩; simp [d, ofAtomicDiag_atomicDiag]
    set B := gadWitBound s code
    set O2 := join2 O (Nat.nth (isCodeDom d))
    set pref := (List.range B).map O2
    have hB_def : B = max (2 * listMax (slotTupN s) + 2) (2 * pairAdjBound (xs ++ ws) + 2) := rfl
    have hodd : ∀ (i : ℕ) (hi : i < (slotTupN s).length),
        pref.getD (2 * (slotTupN s).getD i 0 + 1) 0 =
          Nat.nth (isCodeDom d) ((slotTupN s)[i]'hi) := by
      intro i hi
      have hle := getElem_le_listMax (slotTupN s) i hi
      have hget : (slotTupN s).getD i 0 = (slotTupN s)[i]'hi := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hlt : 2 * (slotTupN s).getD i 0 + 1 < B := by rw [hB_def, hget]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          dsimp only [pref]; rw [List.length_map, List.length_range]; exact hlt),
        Option.getD_some, List.getElem_map, List.getElem_range, hget]
      exact join2_odd _ _ _
    have heven : ∀ a b, a < (xs ++ ws).length → b < (xs ++ ws).length →
        decide (pref.getD (2 * atomAdjCode ((xs ++ ws).getD a 0) ((xs ++ ws).getD b 0)) 0 ≠ 0) =
          d.eval (adjAtom ((xs ++ ws).getD a 0) ((xs ++ ws).getD b 0)) := by
      intro a b ha hb
      have hlt : 2 * atomAdjCode ((xs ++ ws).getD a 0) ((xs ++ ws).getD b 0) < B := by
        have := atomAdjCode_lt_pairAdjBound (xs ++ ws) a b ha hb
        rw [hB_def]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          dsimp only [pref]; rw [List.length_map, List.length_range]; exact hlt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      have heq : d.eval (atom Language.adj ![(xs ++ ws).getD a 0, (xs ++ ws).getD b 0]) =
          d.eval (adjAtom ((xs ++ ws).getD a 0) ((xs ++ ws).getD b 0)) :=
        eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg _ _
      simp only [O2, join2_even, hOeq, atomAdjCode_eq, atomicDiag_atomCodeOf, heq]
      cases d.eval (adjAtom _ _) <;> rfl
    change (decide (xs.length = slotMN s) &&
      allBelow (slotMN s) (fun i =>
        decide (xs.getD i 0 = pref.getD (2 * (slotTupN s).getD i 0 + 1) 0)) &&
      decide (ws.length = slotSizeN s) &&
      listNodupBool ws &&
      allBelow (slotMN s) (fun i =>
        decide (pref.getD (2 * atomAdjCode (xs.getD i 0) (ws.getD i 0)) 0 ≠ 0)) &&
      allBelow (slotSizeN s) (fun i => allBelow (slotSizeN s) fun j =>
        !localAdjBool (slotMN s) (slotKN s) false i j ||
          decide (pref.getD (2 * atomAdjCode (ws.getD i 0) (ws.getD j 0)) 0 ≠ 0))) = true ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      listNodupBool_eq_true_iff, allBelow_eq_true_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨hxl, hxval⟩, hwsl⟩, hnd⟩, hbr⟩, hloc⟩
      have hx_eq : xs = (slotTup (slotDecode s)).map (Nat.nth (isCodeDom d)) := by
        apply List.ext_getElem (by rw [hxl, List.length_map, slotMN_eq_length, slotTupN_eq])
        intro i hi1 hi2
        have him : i < slotMN s := by omega
        have h1 := hxval i him
        rw [hodd i (by simpa [slotMN_eq_length] using him)] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at h1
        simpa [List.getElem_map, slotTupN_eq] using h1
      refine ⟨hx_eq, ?_⟩
      have hlen_eq : ws.length = 2 * xs.length + 2 * slotK (slotDecode s) + 7 := by
        rw [hwsl, slotSizeN_formula, hxl, slotKN_eq]
      refine ⟨hlen_eq, hnd, fun i hi => ?_, fun i j hi hj hadj => ?_⟩
      · have hbi := hbr i (by omega)
        have he := heven i (xs.length + i)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        have hxa : (xs ++ ws).getD i 0 = xs.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        have hwb : (xs ++ ws).getD (xs.length + i) 0 = ws.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
        rw [hxa, hwb] at he
        have hget : xs.getD i 0 = xs[i]'hi ∧ ws.getD i 0 = ws[i]'(by omega) :=
          ⟨by simp [List.getD_eq_getElem?_getD, hi],
           by simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]⟩
        rw [hget.1, hget.2] at he hbi
        exact he.symm.trans (decide_eq_true hbi)
      · have hsz : slotSizeN s = 2 * xs.length + 2 * slotK (slotDecode s) + 7 := by
          rw [slotSizeN_formula, hxl, slotKN_eq]
        rcases hloc i (by omega) j (by omega) with hf | ht
        · have : localAdjBool (slotMN s) (slotKN s) false i j = true :=
            (localAdjBool_eq_true_iff _ _ _ _ _).mpr (by rwa [← hxl, slotKN_eq])
          rw [this] at hf; exact Bool.noConfusion hf
        · have he := heven (xs.length + i) (xs.length + j)
            (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
          have hwa : (xs ++ ws).getD (xs.length + i) 0 = ws.getD i 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
          have hwb : (xs ++ ws).getD (xs.length + j) 0 = ws.getD j 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
          rw [hwa, hwb] at he
          have hget : ws.getD i 0 = ws[i]'(by omega) ∧ ws.getD j 0 = ws[j]'(by omega) :=
            ⟨by simp [List.getD_eq_getElem?_getD, show i < ws.length by omega],
             by simp [List.getD_eq_getElem?_getD, show j < ws.length by omega]⟩
          rw [hget.1, hget.2] at he ht
          exact he.symm.trans (decide_eq_true ht)
    · rintro ⟨hx_eq, hlen, hnd, hbr, hloc⟩
      have hxl : xs.length = slotMN s := by simp [hx_eq, slotMN_eq_length, slotTupN_eq]
      have hwsl : ws.length = slotSizeN s := by rw [hlen, hxl, slotSizeN_formula, slotKN_eq]
      refine ⟨⟨⟨⟨⟨hxl, fun i hi => ?_⟩, hwsl⟩, hnd⟩, fun i hi => ?_⟩, fun i hi j hj => ?_⟩
      · rw [hodd i (by simpa [slotMN_eq_length] using hi)]
        have hi' : i < xs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        simp [hx_eq, slotTupN_eq]
      · have hi' : i < xs.length := by omega
        have he := heven i (xs.length + i)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        have hxa : (xs ++ ws).getD i 0 = xs.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
        have hwb : (xs ++ ws).getD (xs.length + i) 0 = ws.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
        rw [hxa, hwb] at he
        have hget : xs.getD i 0 = xs[i]'hi' ∧ ws.getD i 0 = ws[i]'(by omega) :=
          ⟨by simp [List.getD_eq_getElem?_getD, hi'],
           by simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]⟩
        have hbr' := hbr i hi'
        rw [← hget.1, ← hget.2] at hbr'
        exact decide_eq_true_eq.mp (he.trans hbr')
      · cases hb : localAdjBool (slotMN s) (slotKN s) false i j
        · exact .inl rfl
        · right
          have hadj : localAdj xs.length (slotK (slotDecode s)) false i j := by
            have h1 := (localAdjBool_eq_true_iff _ _ _ _ _).mp hb
            rwa [← hxl, slotKN_eq] at h1
          have hiw : i < ws.length := by omega
          have hjw : j < ws.length := by omega
          have he := heven (xs.length + i) (xs.length + j)
            (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
          have hwa : (xs ++ ws).getD (xs.length + i) 0 = ws.getD i 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
          have hwb : (xs ++ ws).getD (xs.length + j) 0 = ws.getD j 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
          rw [hwa, hwb] at he
          have hget : ws.getD i 0 = ws[i]'hiw ∧ ws.getD j 0 = ws[j]'hjw :=
            ⟨by simp [List.getD_eq_getElem?_getD, hiw],
             by simp [List.getD_eq_getElem?_getD, hjw]⟩
          have hloc' := hloc i j (by omega) (by omega) hadj
          rw [← hget.1, ← hget.2] at hloc'
          exact decide_eq_true_eq.mp (he.trans hloc')
  have htot : ∀ O₂ ∈ S2, ∀ s,
      ∃ code, gadWitCheck s code ((List.range (gadWitBound s code)).map O₂) = true := by
    rintro _ ⟨O, hO, rfl⟩ s
    let d := ofAtomicDiag (L := Language.graph) O
    let xs := (slotTup (slotDecode s)).map (Nat.nth (isCodeDom d))
    let ws := uniqueGadget d (slotDecode s)
    refine ⟨Nat.pair (Encodable.encode xs) (Encodable.encode ws), ?_⟩
    rw [hiff O hO s]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    rcases hO with ⟨O', π, rfl⟩
    refine ⟨rfl, ?_⟩
    simpa [d, ofAtomicDiag_atomicDiag, xs, ws] using
      (uniqueGadget_spec_of_smul O' π (slotDecode s)).1
  have hfind := IsTuringOpOn.of_prefix_rfind primrec_gadWitBound.to_comp
    primrec_gadWitCheck.to_comp htot
  have hpost : Computable (fun code : ℕ => code.unpair.2) := primrec_unpairR.to_comp
  refine ((hfind.comp hjoin (fun O hO => ⟨O, hO, rfl⟩)).postcomp_computable hpost).congr
    fun O hO s => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hex
  · suffices ∀ c, gadWitCheck s c ((List.range (gadWitBound s c)).map
        (join2 O (fun v => Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v))) = true →
        c.unpair.2 = Encodable.encode (uniqueGadget (ofAtomicDiag (L := Language.graph) O)
          (slotDecode s)) by
      apply this
      exact @Nat.find_spec
        (fun m => gadWitCheck s m ((List.range (gadWitBound s m)).map
          (join2 O (fun v => Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v))) =
            true)
        (fun _ => Classical.dec _) hex
    intro c hc
    have hspec := (hiff O hO s c).mp hc
    rcases hO with ⟨O', π, rfl⟩
    have heq := (uniqueGadget_spec_of_smul O' π (slotDecode s)).2 _ (by
      simpa [ofAtomicDiag_atomicDiag, hspec.1] using hspec.2)
    rw [ofAtomicDiag_atomicDiag, ← heq, Denumerable.encode_ofNat]
  · exact absurd (htot _ ⟨O, hO, rfl⟩ s) hex

/-! ### 2. Main theorems: `AllGraphs` is on top for CBF, BBF, and Borel reducibility -/

/-- Slot code representing atomic-diagram index `k`: maps `(r, [])` to `.inl (r, 0)` and
`(r, v :: rest)` to `.inr (r, v, rest)`. -/
private def slotCodeOfAtomCode (k : ℕ) : ℕ :=
  let r := k.unpair.1
  match Denumerable.ofNat (List ℕ) k.unpair.2 with
  | [] => 2 * Nat.pair r 0
  | v :: rest => 2 * Nat.pair r (Nat.pair v (Encodable.encode rest)) + 1

private theorem slotQuery_slotDecode_slotCodeOfAtomCode (k : ℕ) :
    slotQuery (slotDecode (slotCodeOfAtomCode k)) = k := by
  dsimp only [slotCodeOfAtomCode]
  cases hl : Denumerable.ofNat (List ℕ) k.unpair.2 with
  | nil =>
    have h1 : Encodable.encode ([] : List ℕ) = k.unpair.2 := by rw [← hl, Denumerable.encode_ofNat]
    simp [slotDecode_eq, slotQuery_inl, h1]
  | cons v rest =>
    have h1 : Encodable.encode (v :: rest) = k.unpair.2 := by rw [← hl, Denumerable.encode_ofNat]
    have hmod : (2 * Nat.pair k.unpair.1 (Nat.pair v (Encodable.encode rest)) + 1) % 2 = 1 := by
      omega
    have hdiv : (2 * Nat.pair k.unpair.1 (Nat.pair v (Encodable.encode rest)) + 1) / 2 =
        Nat.pair k.unpair.1 (Nat.pair v (Encodable.encode rest)) := by omega
    simp [slotDecode_eq, slotQuery_inr, hmod, hdiv, h1]

private theorem primrec_slotCodeOfAtomCode : Primrec slotCodeOfAtomCode := by
  let pr := primrec_unpairL
  let pl := (Primrec.ofNat (List ℕ)).comp primrec_unpairR
  have hnil : PrimrecPred (fun k : ℕ => (Denumerable.ofNat (List ℕ) k.unpair.2).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp pl) (.const 0)
  have hpair : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    Primrec.encode.of_eq fun _ => rfl
  have hthen := Primrec.nat_mul.comp (.const 2) (hpair.comp (Primrec.pair pr (.const 0)))
  have hv := primrec_getD.comp (Primrec.pair pl (.const 0))
  have htail : Primrec (fun l : List ℕ => l.tail) :=
    (Primrec.list_casesOn Primrec.id (.const [])
      (Primrec.snd.comp Primrec.snd : Primrec fun p : List ℕ × ℕ × List ℕ => p.2.2).to₂).of_eq
      fun l => by cases l <;> rfl
  have helse := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    (hpair.comp (Primrec.pair pr
      (hpair.comp (Primrec.pair hv (Primrec.encode.comp (htail.comp pl)))))))
  refine (Primrec.ite hnil hthen helse).of_eq fun k => ?_
  dsimp only [slotCodeOfAtomCode]
  cases Denumerable.ofNat (List ℕ) k.unpair.2 with
  | nil => simp
  | cons v rest => simp

/-- Recovered atomic-diagram bit at `k` from a graph `d` isomorphic to some `codeGraphConfig`. -/
private noncomputable def recoverDiag (d : RelationalConfiguration Language.graph ℕ) (k : ℕ) : ℕ :=
  let s := slotCodeOfAtomCode k
  let σ := slotDecode s
  let ws := uniqueGadget d σ
  if d.eval (adjAtom (ws.getD (2 * slotM σ + 2 * slotK σ + 2) 0)
      (ws.getD (2 * slotM σ + 2 * slotK σ + 6) 0)) then 1 else 0

/-- Canonical map `F (G d) → d` placing domain vertex `2 * v` at `Nat.nth (isCodeDom d) v` and
gadget vertex `gad σ idx` at `(uniqueGadget d σ)[idx]`. -/
private noncomputable def lambdaDFun (d : RelationalConfiguration Language.graph ℕ) (u : ℕ) : ℕ :=
  if u % 2 = 0 then Nat.nth (isCodeDom d) (u / 2)
  else
    let s := gadFindSlot (u / 2)
    (uniqueGadget d (slotDecode s)).getD (u / 2 - cumSize s) 0

private theorem recoverDiag_smul_eq {L : Language.{0, 0}} [Encodable (Σ n, L.Relations n)]
    (c : RelationalConfiguration L ℕ) (π ρ : Equiv.Perm ℕ)
    (hρ : ∀ v, π (2 * v) = Nat.nth (isCodeDom (π • codeGraphConfig (atomicDiag c))) (ρ v)) :
    recoverDiag (π • codeGraphConfig (atomicDiag c)) = atomicDiag (ρ • c) := by
  let d := π • codeGraphConfig (atomicDiag c)
  funext k
  dsimp only [recoverDiag]
  set σ := slotDecode (slotCodeOfAtomCode k)
  let σ₀ := mapSlot ρ⁻¹ σ
  have hu : uniqueGadget d σ = (canonGadgetList σ₀).map π :=
    uniqueGadget_eq_of_domPerm (atomicDiag c) π ρ hρ σ
  rw [hu, ← slotM_mapSlot ρ⁻¹ σ, ← slotK_mapSlot ρ⁻¹ σ]
  have hlen : (canonGadgetList σ₀).length = slotSize σ₀ := List.length_ofFn
  have hi2 : 2 * slotM σ₀ + 2 * slotK σ₀ + 2 < (canonGadgetList σ₀).length := by
    rw [hlen, slotSize_eq]; omega
  have hi6 : 2 * slotM σ₀ + 2 * slotK σ₀ + 6 < (canonGadgetList σ₀).length := by
    rw [hlen, slotSize_eq]; omega
  have h1 : ((canonGadgetList σ₀).map π).getD (2 * slotM σ₀ + 2 * slotK σ₀ + 2) 0 =
      π ((canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 2]'hi2) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hi2),
      Option.getD_some, List.getElem_map]
  have h2 : ((canonGadgetList σ₀).map π).getD (2 * slotM σ₀ + 2 * slotK σ₀ + 6) 0 =
      π ((canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 6]'hi6) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hi6),
      Option.getD_some, List.getElem_map]
  rw [h1, h2, eval_perm_smul_adjAtom]
  simp only [Equiv.symm_apply_apply]
  have hbit := codeGraph_bit_iff_canon (atomicDiag c) σ₀
  have hq : atomicDiag c (slotQuery σ₀) = atomicDiag (ρ • c) k := by
    have h1 := atomicDiag_slotQuery_mapSlot (c := ρ • c) (d := c) (f := ρ⁻¹)
      (inv_smul_smul ρ c) σ
    rw [slotQuery_slotDecode_slotCodeOfAtomCode k] at h1
    exact h1
  rw [hq] at hbit
  rcases atomicDiag_eq_zero_or_one (ρ • c) k with hk0 | hk1
  · have hf : (codeGraphConfig (atomicDiag c)).eval
        (adjAtom (canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 2]
          (canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 6]) = false :=
      Bool.eq_false_iff.mpr fun h => by have := hbit.mp h; omega
    simp [hf, hk0]
  · have ht : (codeGraphConfig (atomicDiag c)).eval
        (adjAtom (canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 2]
          (canonGadgetList σ₀)[2 * slotM σ₀ + 2 * slotK σ₀ + 6]) = true :=
      hbit.mpr (by omega)
    simp [ht, hk1]

private theorem lambdaDFun_eq_mul (O' : ℕ → ℕ) (π ρ : Equiv.Perm ℕ)
    (hρ : ∀ v, π (2 * v) = Nat.nth (isCodeDom (π • codeGraphConfig O')) (ρ v)) :
    lambdaDFun (π • codeGraphConfig O') = ⇑(π * mapCodePerm ρ⁻¹) := by
  let d := π • codeGraphConfig O'
  funext u
  dsimp only [lambdaDFun]
  by_cases hu : u % 2 = 0
  · simp only [hu, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply, mapCodePerm_apply]
    have hcu : codeVertexEquiv.symm u = .dom (u / 2) := by
      have : u = 2 * (u / 2) := by omega
      conv_lhs => rw [this]; rw [codeVertexEquiv_symm_even]
    rw [hcu, mapCodeVertex_dom, codeVertexEquiv_dom]
    have := hρ (ρ⁻¹ (u / 2))
    simpa using this.symm
  · simp only [hu, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply, mapCodePerm_apply]
    set s := gadFindSlot (u / 2) with hs_def
    have hspec := gadFindSlot_spec (u / 2)
    rw [← hs_def, cumSize_succ] at hspec
    have hcu : codeVertexEquiv.symm u =
        .gad (slotDecode s) ⟨u / 2 - cumSize s, by omega⟩ := by
      change (if u % 2 = 0 then _ else _) = _; simp [hu, s]
    rw [hcu, mapCodeVertex_gad]
    rw [uniqueGadget_eq_of_domPerm O' π ρ hρ (slotDecode s)]
    have hlt : u / 2 - cumSize s < slotSize (slotDecode s) := by omega
    simp [canonGadgetList_eq, List.getD_eq_getElem?_getD, hlt]

/-- **Theorem (`allGraphs_onTopCBF`)**: The class `AllGraphs` of all countable simple graphs is on
top for effective bi-interpretability (`OnTopCBF`). -/
theorem allGraphs_onTopCBF : OnTopCBF AllGraphs := by
  classical
  intro L _ _ C hinv _
  -- Forward functor `F : C → AllGraphs`
  let F : ComputableFunctor C AllGraphs :=
    { obj := fun c => codeGraphConfig (atomicDiag c)
      map := fun _ _ f => mapCodePerm f
      obj_mem := fun c _ => codeGraphConfig_mem_allGraphs (atomicDiag c)
      map_iso := fun _ _ _ _ _ hf => mapCodePerm_smul_codeGraphConfig hf
      map_id := fun _ _ => mapCodePerm_one
      map_comp := fun _ _ _ _ _ _ f g _ _ => mapCodePerm_mul g f
      obj_computable := ⟨fun O => atomicDiag (codeGraphConfig O),
        isTuringOp_atomicDiag_codeGraphConfig.toOn, fun _ _ => rfl⟩
      map_computable := by
        obtain ⟨Φs, hΦs, hΦseq⟩ := isTuringOp_mapCodePerm
        exact ⟨Φs, hΦs.toOn, fun c _ d _ f _ => hΦseq (atomicDiag c) (atomicDiag d) f⟩ }
  have hcl_sub : atomicDiag '' (isoClosure (F.obj '' C)) ⊆ codeIsoDiagSet := by
    rintro _ ⟨d, ⟨_, ⟨c, _, rfl⟩, hcd⟩, rfl⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    exact ⟨atomicDiag c, π, by rw [hπ]⟩
  -- Domain-induced permutation from `h : d₁ ≅ d₂`
  let domPermFun (d₁ d₂ : RelationalConfiguration Language.graph ℕ) (h : Equiv.Perm ℕ) :
      ℕ → ℕ :=
    fun v => Nat.count (isCodeDom d₂) (h (Nat.nth (isCodeDom d₁) v))
  have hdomPerm_bij : ∀ d₁ ∈ isoClosure (F.obj '' C), ∀ d₂ ∈ isoClosure (F.obj '' C),
      ∀ h : Equiv.Perm ℕ, h • d₁ = d₂ →
      Function.LeftInverse (domPermFun d₂ d₁ h⁻¹) (domPermFun d₁ d₂ h) ∧
      Function.RightInverse (domPermFun d₂ d₁ h⁻¹) (domPermFun d₁ d₂ h) := by
    intro d₁ hd₁ d₂ hd₂ h hh
    have hinf₁ : {u | isCodeDom d₁ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
    have hinf₂ : {u | isCodeDom d₂ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d₂, hd₂, rfl⟩)
    have hinv_h : h⁻¹ • d₂ = d₁ := inv_smul_eq_iff.mpr hh.symm
    constructor
    · intro v
      dsimp only [domPermFun]
      have hm : isCodeDom d₂ (h (Nat.nth (isCodeDom d₁) v)) :=
        (isCodeDom_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ v)
      rw [Nat.nth_count hm, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact Nat.count_nth_of_infinite hinf₁ v
    · intro v
      dsimp only [domPermFun]
      have hm : isCodeDom d₁ (h⁻¹ (Nat.nth (isCodeDom d₂) v)) :=
        (isCodeDom_of_perm_smul hinv_h _).mp (Nat.nth_mem_of_infinite hinf₂ v)
      rw [Nat.nth_count hm, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact Nat.count_nth_of_infinite hinf₂ v
  let domPerm (d₁ d₂ : RelationalConfiguration Language.graph ℕ) (h : Equiv.Perm ℕ) :
      Equiv.Perm ℕ :=
    if hp : d₁ ∈ isoClosure (F.obj '' C) ∧ d₂ ∈ isoClosure (F.obj '' C) ∧ h • d₁ = d₂ then
      ⟨domPermFun d₁ d₂ h, domPermFun d₂ d₁ h⁻¹,
        (hdomPerm_bij d₁ hp.1 d₂ hp.2.1 h hp.2.2).1,
        (hdomPerm_bij d₁ hp.1 d₂ hp.2.1 h hp.2.2).2⟩
    else 1
  -- Inverse object map `Gobj`
  let Gobj (d : RelationalConfiguration Language.graph ℕ) : RelationalConfiguration L ℕ :=
    ofAtomicDiag (recoverDiag d)
  have hGobj_smul : ∀ (c : RelationalConfiguration L ℕ) (π ρ : Equiv.Perm ℕ),
      (∀ v, π (2 * v) = Nat.nth (isCodeDom (π • F.obj c)) (ρ v)) →
      Gobj (π • F.obj c) = ρ • c ∧
      atomicDiag (Gobj (π • F.obj c)) = recoverDiag (π • F.obj c) := by
    intro c π ρ hρ
    have hrec := recoverDiag_smul_eq c π ρ hρ
    have hg : Gobj (π • F.obj c) = ρ • c := by
      dsimp only [Gobj, F]; rw [hrec, ofAtomicDiag_atomicDiag]
    exact ⟨hg, by rw [hg, hrec]⟩
  have hGobj_F : ∀ c : RelationalConfiguration L ℕ, Gobj (F.obj c) = c := fun c => by
    have h := (hGobj_smul c 1 1 (fun v => by
      rw [one_smul]; exact (nth_isCodeDom_codeGraphConfig (atomicDiag c) v).symm)).1
    simpa using h
  have hGobj_mem : ∀ d ∈ isoClosure (F.obj '' C), Gobj d ∈ C := by
    rintro d ⟨_, ⟨c, hc, rfl⟩, hcd⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    obtain ⟨ρ, hρ⟩ := exists_domPerm_of_smul (atomicDiag c) π
    rw [← hπ, (hGobj_smul c π ρ hρ).1]
    exact (isomorphismInvariant_iff.mp hinv) (isoSetoid_iff_exists_perm_smul_eq.mpr ⟨ρ, rfl⟩) hc
  have hG_map_iso : ∀ d₁ ∈ isoClosure (F.obj '' C), ∀ d₂ ∈ isoClosure (F.obj '' C),
      ∀ h : Equiv.Perm ℕ, h • d₁ = d₂ → domPerm d₁ d₂ h • Gobj d₁ = Gobj d₂ := by
    intro d₁ hd₁ d₂ hd₂ h hh
    have hd₁' := hd₁
    obtain ⟨_, ⟨c₁, hc₁, rfl⟩, hcd₁⟩ := hd₁'
    obtain ⟨π₁, hπ₁⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd₁
    obtain ⟨ρ₁, hρ₁⟩ := exists_domPerm_of_smul (atomicDiag c₁) π₁
    have hπ₂ : (h * π₁) • F.obj c₁ = d₂ := by rw [mul_smul, hπ₁, hh]
    have hinf₁ : {u | isCodeDom d₁ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
    have hρ₂ : ∀ v, (h * π₁) (2 * v) =
        Nat.nth (isCodeDom ((h * π₁) • F.obj c₁)) ((domPerm d₁ d₂ h * ρ₁) v) := by
      intro v
      rw [hπ₂]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, domPerm, hd₁, hd₂, hh, and_self,
        ↓reduceDIte, Equiv.coe_fn_mk, domPermFun]
      have h1 : π₁ (2 * v) = Nat.nth (isCodeDom d₁) (ρ₁ v) := by rw [← hπ₁]; exact hρ₁ v
      rw [h1]
      have hm : isCodeDom d₂ (h (Nat.nth (isCodeDom d₁) (ρ₁ v))) :=
        (isCodeDom_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ (ρ₁ v))
      exact (Nat.nth_count hm).symm
    have hg1 : Gobj d₁ = ρ₁ • c₁ := by rw [← hπ₁]; exact (hGobj_smul c₁ π₁ ρ₁ hρ₁).1
    have hg2 : Gobj d₂ = (domPerm d₁ d₂ h * ρ₁) • c₁ := by
      conv_lhs => rw [← hπ₂]
      exact (hGobj_smul c₁ (h * π₁) (domPerm d₁ d₂ h * ρ₁) hρ₂).1
    rw [hg1, hg2, mul_smul]
  -- Inverse computable functor `G`
  let G : ComputableFunctor (isoClosure (F.obj '' C)) C :=
    { obj := Gobj
      map := domPerm
      obj_mem := hGobj_mem
      map_iso := hG_map_iso
      map_id := fun d hd => by
        have hinf : {u | isCodeDom d u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d, hd, rfl⟩)
        ext v
        simp only [domPerm, hd, one_smul, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun,
          Equiv.Perm.coe_one, id_eq]
        exact Nat.count_nth_of_infinite hinf v
      map_comp := fun d₁ hd₁ d₂ hd₂ d₃ hd₃ h₁ h₂ hh₁ hh₂ => by
        have hinf₁ : {u | isCodeDom d₁ u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
        have h12 : (h₂ * h₁) • d₁ = d₃ := by rw [mul_smul, hh₁, hh₂]
        ext v
        simp only [domPerm, hd₁, hd₂, hd₃, hh₁, hh₂, h12, and_self, ↓reduceDIte,
          Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, domPermFun]
        have hm : isCodeDom d₂ (h₁ (Nat.nth (isCodeDom d₁) v)) :=
          (isCodeDom_of_perm_smul hh₁ _).mp (Nat.nth_mem_of_infinite hinf₁ v)
        rw [Nat.nth_count hm]
      obj_computable := by
        let S := atomicDiag '' (isoClosure (F.obj '' C))
        have hgad := isTuringOpOn_uniqueGadget.mono hcl_sub
        let queryOp : (ℕ → ℕ) → ℕ → ℕ := fun O k =>
          let s := slotCodeOfAtomCode k
          let ws := Denumerable.ofNat (List ℕ)
            (Encodable.encode (uniqueGadget (ofAtomicDiag (L := Language.graph) O) (slotDecode s)))
          atomAdjCode (ws.getD (2 * slotMN s + 2 * slotKN s + 2) 0)
            (ws.getD (2 * slotMN s + 2 * slotKN s + 6) 0)
        have hqOp : IsTuringOpOn S queryOp := by
          have h1 : IsTuringOpOn S (fun O k =>
              Encodable.encode (uniqueGadget (ofAtomicDiag (L := Language.graph) O)
                (slotDecode (slotCodeOfAtomCode k)))) :=
            hgad.precomp_computable primrec_slotCodeOfAtomCode.to_comp
          have h2 : IsTuringOpOn S (fun _ k => slotCodeOfAtomCode k) :=
            (IsTuringOp.const_of_computable primrec_slotCodeOfAtomCode.to_comp).toOn
          have hpost : Computable (fun p : ℕ =>
              let s := p.unpair.1
              let ws := Denumerable.ofNat (List ℕ) p.unpair.2
              atomAdjCode (ws.getD (2 * slotMN s + 2 * slotKN s + 2) 0)
                (ws.getD (2 * slotMN s + 2 * slotKN s + 6) 0)) := by
            let ps := primrec_unpairL
            let pws := (Primrec.ofNat (List ℕ)).comp primrec_unpairR
            let base := Primrec.nat_add.comp
              (Primrec.nat_mul.comp (.const 2) (primrec_slotMN.comp ps))
              (Primrec.nat_mul.comp (.const 2) (primrec_slotKN.comp ps))
            exact (primrec_atomAdjCode.comp (Primrec.pair
              (primrec_getD.comp (Primrec.pair pws (Primrec.nat_add.comp base (.const 2))))
              (primrec_getD.comp
                (Primrec.pair pws (Primrec.nat_add.comp base (.const 6)))))).to_comp
          exact ((h2.pair h1).postcomp_computable hpost).congr fun O _ k => by
            simp [queryOp]
        have hbitOp : IsTuringOpOn S (fun O k => if O (queryOp O k) = 0 then 0 else 1) :=
          ((IsTuringOpOn.id S).eval_comp hqOp).postcomp_computable
            (Primrec.ite (Primrec.eq.comp Primrec.id (.const 0)) (.const 0) (.const 1)).to_comp
        refine ⟨fun O k => if O (queryOp O k) = 0 then 0 else 1, hbitOp,
          fun d hd => funext fun k => ?_⟩
        have hsg := isSimpleGraph_of_mem_codeIsoDiagSet (hcl_sub ⟨d, hd, rfl⟩)
        rw [ofAtomicDiag_atomicDiag] at hsg
        rcases hd with ⟨_, ⟨c, _, rfl⟩, hcd⟩
        obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
        obtain ⟨ρ, hρ⟩ := exists_domPerm_of_smul (atomicDiag c) π
        have hrec_eq : atomicDiag (Gobj d) = recoverDiag d := by
          rw [← hπ]; exact (hGobj_smul c π ρ hρ).2
        rw [hrec_eq]
        dsimp only [queryOp, recoverDiag]
        simp only [ofAtomicDiag_atomicDiag, Denumerable.ofNat_encode, slotMN_eq, slotKN_eq,
          atomAdjCode_eq, atomicDiag_atomCodeOf, eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg]
        cases d.eval (adjAtom _ _) <;> rfl
      map_computable := by
        let Siso := isoOracleSet (isoClosure (F.obj '' C))
        have hnth1 : IsTuringOpOn Siso (fun O v =>
            Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) (fun n => O (2 * n)))) v) :=
          (isTuringOpOn_domNth.mono hcl_sub).comp IsTuringOp.proj1_join3.toOn (by
            rintro _ ⟨d₁, hd₁, _, _, _, _, rfl⟩
            exact ⟨d₁, hd₁, funext fun n => (join3_proj1 _ _ _ n).symm⟩)
        have hcnt2 : IsTuringOpOn Siso (fun O u =>
            Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph)
              (fun n => O (2 * (2 * n + 1) + 1)))) u) :=
          (isTuringOpOn_domCount.mono hcl_sub).comp IsTuringOp.proj3_join3.toOn (by
            rintro _ ⟨_, _, d₂, hd₂, _, _, rfl⟩
            exact ⟨d₂, hd₂, funext fun n => (join3_proj3 _ _ _ n).symm⟩)
        refine ⟨_, hcnt2.eval_comp (IsTuringOp.proj2_join3.toOn.eval_comp hnth1),
          fun d₁ hd₁ d₂ hd₂ h hh => funext fun v => ?_⟩
        have he1 : (fun n => join3 (atomicDiag d₁) (⇑h) (atomicDiag d₂) (2 * n)) = atomicDiag d₁ :=
          funext fun n => join3_proj1 _ _ _ n
        have he3 : (fun n => join3 (atomicDiag d₁) (⇑h) (atomicDiag d₂) (2 * (2 * n + 1) + 1)) =
            atomicDiag d₂ := funext fun n => join3_proj3 _ _ _ n
        rw [he1, he3]
        simp only [join3_proj2, ofAtomicDiag_atomicDiag, domPerm, hd₁, hd₂, hh,
          and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun] }
  -- Effective natural isomorphism `ΛC : G ∘ F ≅ Id_C` (identity permutation!)
  have hGF_map : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ f : Equiv.Perm ℕ, f • c₁ = c₂ →
      G.map (F.obj c₁) (F.obj c₂) (F.map c₁ c₂ f) = f := by
    intro c₁ hc₁ c₂ hc₂ f hf
    have hFc₁ : F.obj c₁ ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨c₁, hc₁, rfl⟩
    have hFc₂ : F.obj c₂ ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨c₂, hc₂, rfl⟩
    have hmf : F.map c₁ c₂ f • F.obj c₁ = F.obj c₂ := F.map_iso c₁ hc₁ c₂ hc₂ f hf
    ext v
    simp only [G, domPerm, hFc₁, hFc₂, hmf, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun, F]
    rw [nth_isCodeDom_codeGraphConfig]
    have hm2 : mapCodePerm f (2 * v) = 2 * f v := by
      rw [mapCodePerm_apply, codeVertexEquiv_symm_even, mapCodeVertex_dom, codeVertexEquiv_dom]
    rw [hm2]
    have hEq : isCodeDom (codeGraphConfig (atomicDiag c₂)) = fun u => u % 2 = 0 :=
      funext fun u => propext (isCodeDom_codeGraphConfig_iff (atomicDiag c₂) u)
    rw [hEq]
    have hcnt : ∀ n, Nat.count (fun u => u % 2 = 0) (2 * n) = n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
        simp [ih]
    convert hcnt (f v)
  let ΛC : EffectiveIso (G.comp F.toIsoClosure) (ComputableFunctor.id C) :=
    { iso := fun _ => 1
      iso_mem := fun c _ => by
        change (1 : Equiv.Perm ℕ) • Gobj (F.obj c) = c
        rw [one_smul, hGobj_F c]
      naturality := fun c₁ hc₁ c₂ hc₂ f hf => by
        change (1 : Equiv.Perm ℕ) * G.map (F.obj c₁) (F.obj c₂) (F.map c₁ c₂ f) = f * 1
        rw [one_mul, mul_one, hGF_map c₁ hc₁ c₂ hc₂ f hf]
      iso_computable := ⟨fun _ n => n, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  -- Effective natural isomorphism `ΛD : F ∘ G ≅ Id` via `lambdaDFun`
  have hlamD_bij : ∀ d ∈ isoClosure (F.obj '' C), Function.Bijective (lambdaDFun d) := by
    rintro d ⟨_, ⟨c, _, rfl⟩, hcd⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    obtain ⟨ρ, hρ⟩ := exists_domPerm_of_smul (atomicDiag c) π
    rw [← hπ, lambdaDFun_eq_mul (atomicDiag c) π ρ hρ]
    exact (π * mapCodePerm ρ⁻¹).bijective
  let lamDperm (d : RelationalConfiguration Language.graph ℕ) : Equiv.Perm ℕ :=
    if h : d ∈ isoClosure (F.obj '' C) then Equiv.ofBijective (lambdaDFun d) (hlamD_bij d h)
    else 1
  have hlamD_eq : ∀ d ∈ isoClosure (F.obj '' C), (lamDperm d : ℕ → ℕ) = lambdaDFun d :=
    fun d hd => by simp [lamDperm, hd]
  have hlamD_smul_eq : ∀ (c : RelationalConfiguration L ℕ) (π ρ : Equiv.Perm ℕ),
      π • F.obj c ∈ isoClosure (F.obj '' C) →
      (∀ v, π (2 * v) = Nat.nth (isCodeDom (π • F.obj c)) (ρ v)) →
      lamDperm (π • F.obj c) = π * mapCodePerm ρ⁻¹ := by
    intro c π ρ hmem hρ
    ext u
    rw [hlamD_eq _ hmem]
    exact congrFun (lambdaDFun_eq_mul (atomicDiag c) π ρ hρ) u
  let ΛD : EffectiveIso (F.toIsoClosure.comp G)
      (ComputableFunctor.id (isoClosure (F.obj '' C))) :=
    { iso := lamDperm
      iso_mem := fun d hd => by
        rcases hd with ⟨_, ⟨c, hc, rfl⟩, hcd⟩
        obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
        obtain ⟨ρ, hρ⟩ := exists_domPerm_of_smul (atomicDiag c) π
        have hmem : π • F.obj c ∈ isoClosure (F.obj '' C) := by
          rw [hπ]; exact ⟨_, ⟨c, hc, rfl⟩, hcd⟩
        change lamDperm d • F.obj (Gobj d) = d
        rw [← hπ, hlamD_smul_eq c π ρ hmem hρ, (hGobj_smul c π ρ hρ).1, mul_smul]
        have hstep : mapCodePerm ρ⁻¹ • F.obj (ρ • c) = F.obj c :=
          mapCodePerm_smul_codeGraphConfig (inv_smul_smul ρ c)
        rw [hstep]
      naturality := fun d₁ hd₁ d₂ hd₂ h hh => by
        have hd₁' := hd₁
        obtain ⟨_, ⟨c₁, hc₁, rfl⟩, hcd₁⟩ := hd₁'
        obtain ⟨π₁, hπ₁⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd₁
        obtain ⟨ρ₁, hρ₁⟩ := exists_domPerm_of_smul (atomicDiag c₁) π₁
        have hπ₂ : (h * π₁) • F.obj c₁ = d₂ := by rw [mul_smul, hπ₁, hh]
        have hinf₁ : {u | isCodeDom d₁ u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
        have hρ₂ : ∀ v, (h * π₁) (2 * v) =
            Nat.nth (isCodeDom ((h * π₁) • F.obj c₁)) ((domPerm d₁ d₂ h * ρ₁) v) := by
          intro v
          rw [hπ₂]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, domPerm, hd₁, hd₂, hh, and_self,
            ↓reduceDIte, Equiv.coe_fn_mk, domPermFun]
          have h1 : π₁ (2 * v) = Nat.nth (isCodeDom d₁) (ρ₁ v) := by rw [← hπ₁]; exact hρ₁ v
          rw [h1]
          have hm : isCodeDom d₂ (h (Nat.nth (isCodeDom d₁) (ρ₁ v))) :=
            (isCodeDom_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ (ρ₁ v))
          exact (Nat.nth_count hm).symm
        change lamDperm d₂ * mapCodePerm (domPerm d₁ d₂ h) = h * lamDperm d₁
        have h1 := hlamD_smul_eq c₁ π₁ ρ₁ (by rw [hπ₁]; exact hd₁) hρ₁
        have h2 := hlamD_smul_eq c₁ (h * π₁) (domPerm d₁ d₂ h * ρ₁) (by rw [hπ₂]; exact hd₂) hρ₂
        rw [hπ₁] at h1; rw [hπ₂] at h2
        rw [h1, h2]
        rw [mul_assoc, ← mapCodePerm_mul, mul_inv_rev, mul_assoc (ρ₁⁻¹), inv_mul_cancel, mul_one,
          mul_assoc]
      iso_computable := by
        let S := atomicDiag '' (isoClosure (F.obj '' C))
        have hnth := isTuringOpOn_domNth.mono hcl_sub
        have hgad := isTuringOpOn_uniqueGadget.mono hcl_sub
        have hodd_gad : IsTuringOpOn S (fun O u =>
            Encodable.encode (uniqueGadget (ofAtomicDiag (L := Language.graph) O)
              (slotDecode (gadFindSlot (u / 2))))) :=
          hgad.precomp_computable
            (primrec_gadFindSlot.comp (Primrec.nat_div.comp Primrec.id (.const 2))).to_comp
        have heven_nth : IsTuringOpOn S (fun O u =>
            Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) (u / 2)) :=
          hnth.precomp_computable (Primrec.nat_div.comp Primrec.id (.const 2)).to_comp
        have hid : IsTuringOpOn S (fun _ u => u) :=
          (IsTuringOp.const_of_computable Computable.id).toOn
        have hpost : Computable (fun p : ℕ =>
            let u := p.unpair.1
            let q := p.unpair.2
            if u % 2 = 0 then q.unpair.1
            else (Denumerable.ofNat (List ℕ) q.unpair.2).getD
              (u / 2 - cumSize (gadFindSlot (u / 2))) 0) := by
          let pu := primrec_unpairL
          let pq := primrec_unpairR
          let pu2 := Primrec.nat_div.comp pu (.const 2)
          have hu0 : PrimrecPred (fun p : ℕ => p.unpair.1 % 2 = 0) :=
            Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 2)) (.const 0)
          have ht := primrec_unpairL.comp pq
          have he := primrec_getD.comp (Primrec.pair
            ((Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pq))
            (Primrec.nat_sub.comp pu2 (primrec_cumSize.comp (primrec_gadFindSlot.comp pu2))))
          exact (Primrec.ite hu0 ht he).to_comp
        refine ⟨_, ((hid.pair (heven_nth.pair hodd_gad)).postcomp_computable hpost),
          fun d hd => funext fun u => ?_⟩
        rw [hlamD_eq d hd]
        simp only [Nat.unpair_pair, ofAtomicDiag_atomicDiag, Denumerable.ofNat_encode, lambdaDFun] }
  -- Both triangle identities are immediate since `ΛC.iso = 1` and `ΛD.iso (F.obj c) = 1`!
  refine ⟨F, G, ΛC, ΛD, fun c hc => ?_, fun d hd => ?_⟩
  · have hFc : F.obj c ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨c, hc, rfl⟩
    change mapCodePerm 1 = lamDperm (F.obj c)
    have h1 := hlamD_smul_eq c 1 1 (by simpa using hFc) (fun v => by
      rw [one_smul]; exact (nth_isCodeDom_codeGraphConfig (atomicDiag c) v).symm)
    rw [one_smul, inv_one, one_mul] at h1
    exact h1.symm
  · have hFd : F.obj (Gobj d) ∈ isoClosure (F.obj '' C) :=
      subset_isoClosure _ ⟨G.obj d, G.obj_mem d hd, rfl⟩
    have hlam : lamDperm d • F.obj (Gobj d) = d := ΛD.iso_mem d hd
    change domPerm (F.obj (Gobj d)) d (lamDperm d) = 1
    ext v
    simp only [domPerm, hFd, hd, hlam, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun,
      Equiv.Perm.coe_one, id_eq]
    have hinf : {u | isCodeDom d u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isCodeDom_of_mem_codeIsoDiagSet (hcl_sub ⟨d, hd, rfl⟩)
    rw [nth_isCodeDom_codeGraphConfig, hlamD_eq d hd]
    have hev : lambdaDFun d (2 * v) = Nat.nth (isCodeDom d) v := by
      simp [lambdaDFun]
    rw [hev]
    exact Nat.count_nth_of_infinite hinf v

/-- **Corollary**: `AllGraphs` is on top for infinitary bi-interpretability (`OnTopBBF`). -/
theorem allGraphs_onTopBBF : OnTopBBF AllGraphs :=
  allGraphs_onTopCBF.toOnTopBBF

/-- **Corollary**: `AllGraphs` is on top for Borel reducibility (`OnTopBorel`). -/
theorem allGraphs_onTopBorel : OnTopBorel AllGraphs :=
  allGraphs_onTopBBF.toOnTopBorel

end GraphCodingMain

end Papers.arxiv_2512_09832
