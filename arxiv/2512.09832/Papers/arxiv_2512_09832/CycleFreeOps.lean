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

public import Papers.arxiv_2512_09832.CycleFreePaths

/-!
# Cycle-Free Graph Reduction: Turing Operators

This module constructs all Turing operators required for the effective bi-interpretability
(CBF-reduction) `AllGraphs → FreeClass G` whenever `G` contains an induced cycle `C_k` (`k ≥ 3`):
- Forward operators: `isTuringOp_atomicDiag_cfGraphConfig` and `isTuringOp_mapCFPerm`.
- Inverse operators on `cfIsoDiagSet n hn`:
  - `isTuringOpOn_isDesig`, `isTuringOpOn_cfDomCount`, `isTuringOpOn_cfDomNth`;
  - `isTuringOpOn_uniqueDomMark`: unique domain marker `R_n` on `domNth d v`;
  - `isTuringOpOn_uniquePairBundle`: simultaneous recovery of the edge bit and full `(5n+6)`-vertex
    pair gadget list between `domNth d (pairU p)` and `domNth d (pairV p)`.
-/

public section

namespace Papers.arxiv_2512_09832

open FirstOrder FirstOrder.Language SimpleGraph TauCeti TauCeti.RelationalConfiguration
open scoped Pointwise

section CycleFreeOperators

/-! ### 1. Forward Turing operators: `cfGraphConfig` and `mapCFPerm` -/

private theorem primrec_decide_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a < g a)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hf hg) (.const true) (.const false)).of_eq
    fun a => by by_cases h : f a < g a <;> simp [h]

private theorem primrec_decide_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a ≤ g a)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_le hf hg) (.const true) (.const false)).of_eq
    fun a => by by_cases h : f a ≤ g a <;> simp [h]

private theorem primrec_rmAttach (m : ℕ) : Primrec (rmAttach m) :=
  Primrec.or.comp (primrec_decide_eq Primrec.id (.const 0))
    (primrec_decide_eq Primrec.id (.const (m - 2)))

private theorem primrec_rmLocalAdjDir (m : ℕ) :
    Primrec (fun p : ℕ × ℕ => rmLocalAdjDir m p.1 p.2) :=
  Primrec.or.comp
    (Primrec.and.comp
      (primrec_decide_lt (Primrec.succ.comp Primrec.fst) (.const (m - 1)))
      (primrec_decide_eq Primrec.snd (Primrec.succ.comp Primrec.fst)))
    (Primrec.and.comp
      (primrec_decide_eq Primrec.fst (.const 0))
      (primrec_decide_eq Primrec.snd (.const (m - 1))))

private theorem primrec_rmLocalAdj (m : ℕ) :
    Primrec (fun p : ℕ × ℕ => rmLocalAdj m p.1 p.2) :=
  Primrec.or.comp (primrec_rmLocalAdjDir m)
    ((primrec_rmLocalAdjDir m).comp (Primrec.pair Primrec.snd Primrec.fst))

private theorem primrec_flipLocalNat (n : ℕ) : Primrec (flipLocalNat n) := by
  refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (.const n))
    (Primrec.nat_sub.comp (.const (n - 1)) Primrec.id) ?_
  refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (.const (2 * n + 1)))
    (Primrec.nat_add.comp Primrec.id (.const (n + 1))) ?_
  refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (.const (3 * n + 2)))
    (Primrec.nat_sub.comp Primrec.id (.const (n + 1))) ?_
  refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (.const (4 * n + 4)))
    (Primrec.nat_add.comp Primrec.id (.const (n + 2))) ?_
  exact Primrec.nat_sub.comp Primrec.id (.const (n + 2))

private theorem primrec_pairLocalAdjDir (n : ℕ) :
    Primrec (fun q : Bool × ℕ × ℕ => pairLocalAdjDir n q.1 q.2.1 q.2.2) := by
  let pa : Primrec (fun q : Bool × ℕ × ℕ => q.1) := Primrec.fst
  let pi : Primrec (fun q : Bool × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  let pj : Primrec (fun q : Bool × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have mkAtt : ∀ (a b off m : ℕ),
      Primrec (fun q : Bool × ℕ × ℕ =>
        decide (q.2.1 = if q.1 then a else b) && decide (off ≤ q.2.2) &&
          decide (q.2.2 < off + m) && rmAttach m (q.2.2 - off)) := fun a b off m =>
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_decide_eq pi (Primrec.ite (Primrec.eq.comp pa (.const true))
            (.const a) (.const b)))
          (primrec_decide_le (.const off) pj))
        (primrec_decide_lt pj (.const (off + m))))
      ((primrec_rmAttach m).comp (Primrec.nat_sub.comp pj (.const off)))
  have mkInt : ∀ (off m : ℕ),
      Primrec (fun q : Bool × ℕ × ℕ =>
        decide (off ≤ q.2.1) && decide (q.2.1 < off + m) && decide (off ≤ q.2.2) &&
          decide (q.2.2 < off + m) && rmLocalAdjDir m (q.2.1 - off) (q.2.2 - off)) := fun off m =>
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (primrec_decide_le (.const off) pi)
            (primrec_decide_lt pi (.const (off + m))))
          (primrec_decide_le (.const off) pj))
        (primrec_decide_lt pj (.const (off + m))))
      ((primrec_rmLocalAdjDir m).comp (Primrec.pair
        (Primrec.nat_sub.comp pi (.const off)) (Primrec.nat_sub.comp pj (.const off))))
  have hp0 := Primrec.and.comp
    (primrec_decide_lt (Primrec.succ.comp pi) (.const n))
    (primrec_decide_eq pj (Primrec.succ.comp pi))
  have h1 := mkAtt 0 1 n (n + 1)
  have h2 := mkInt n (n + 1)
  have h3 := mkAtt (n - 1) (n - 2) (2 * n + 1) (n + 1)
  have h4 := mkInt (2 * n + 1) (n + 1)
  have h5 := mkAtt 1 0 (3 * n + 2) (n + 2)
  have h6 := mkInt (3 * n + 2) (n + 2)
  have h7 := mkAtt (n - 2) (n - 1) (4 * n + 4) (n + 2)
  have h8 := mkInt (4 * n + 4) (n + 2)
  exact (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp hp0 h1) h2) h3) h4)
    h5) h6) h7) h8).of_eq fun ⟨a, i, j⟩ => by
      rw [pairLocalAdjDir_eq]
      have ha1 : n + (n + 1) = 2 * n + 1 := by omega
      have ha2 : 2 * n + 1 + (n + 1) = 3 * n + 2 := by omega
      have ha3 : 3 * n + 2 + (n + 2) = 4 * n + 4 := by omega
      have ha4 : 4 * n + 4 + (n + 2) = 5 * n + 6 := by omega
      rw [ha1, ha2, ha3, ha4]

private theorem primrec_pairLocalAdj (n : ℕ) :
    Primrec (fun q : Bool × ℕ × ℕ => pairLocalAdj n q.1 q.2.1 q.2.2) :=
  Primrec.or.comp (primrec_pairLocalAdjDir n)
    ((primrec_pairLocalAdjDir n).comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))

/-- Boolean evaluator of `cfGraphConfig n hn c` adjacency on `(u, v)` from a prefix `pref` of
`atomicDiag c`. -/
@[expose] def cfAdjNatBool (n u v : ℕ) (pref : List ℕ) : Bool :=
  let qu := u / 3
  let qv := v / 3
  if u % 3 = 0 then
    if v % 3 = 1 then decide (qu = qv / n) && rmAttach n (qv % n)
    else if v % 3 = 2 then
      let p := qv / cfPairSize n; let j := qv % cfPairSize n
      (decide (qu = pairU p) && decide (j = 0)) ||
      (decide (qu = pairV p) && decide (j = n - 1))
    else false
  else if u % 3 = 1 then
    if v % 3 = 0 then decide (qv = qu / n) && rmAttach n (qu % n)
    else if v % 3 = 1 then decide (qu / n = qv / n) && rmLocalAdj n (qu % n) (qv % n)
    else false
  else
    if v % 3 = 0 then
      let p := qu / cfPairSize n; let j := qu % cfPairSize n
      (decide (qv = pairU p) && decide (j = 0)) ||
      (decide (qv = pairV p) && decide (j = n - 1))
    else if v % 3 = 2 then
      let p := qu / cfPairSize n; let i := qu % cfPairSize n
      let q := qv / cfPairSize n; let j := qv % cfPairSize n
      let a := pairU p; let b := pairV p
      let adj := decide (a ≠ b) &&
        (decide (pref.getD (atomAdjCode a b) 0 ≠ 0) ||
         decide (pref.getD (atomAdjCode b a) 0 ≠ 0))
      decide (p = q) && pairLocalAdj n adj i j
    else false

private theorem primrec_cfAdjNatBool (n : ℕ) :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => cfAdjNatBool n p.1.1 p.1.2 p.2) := by
  let pu : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let pv : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let pp : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
  let qu := Primrec.nat_div.comp pu (.const 3)
  let qv := Primrec.nat_div.comp pv (.const 3)
  let ru := Primrec.nat_mod.comp pu (.const 3)
  let rv := Primrec.nat_mod.comp pv (.const 3)
  let pu_p := Primrec.nat_div.comp qu (.const (cfPairSize n))
  let pu_j := Primrec.nat_mod.comp qu (.const (cfPairSize n))
  let pv_p := Primrec.nat_div.comp qv (.const (cfPairSize n))
  let pv_j := Primrec.nat_mod.comp qv (.const (cfPairSize n))
  have h01 := Primrec.and.comp
    (primrec_decide_eq qu (Primrec.nat_div.comp qv (.const n)))
    ((primrec_rmAttach n).comp (Primrec.nat_mod.comp qv (.const n)))
  have h02 := Primrec.or.comp
    (Primrec.and.comp (primrec_decide_eq qu (primrec_pairU.comp pv_p))
      (primrec_decide_eq pv_j (.const 0)))
    (Primrec.and.comp (primrec_decide_eq qu (primrec_pairV.comp pv_p))
      (primrec_decide_eq pv_j (.const (n - 1))))
  have h10 := Primrec.and.comp
    (primrec_decide_eq qv (Primrec.nat_div.comp qu (.const n)))
    ((primrec_rmAttach n).comp (Primrec.nat_mod.comp qu (.const n)))
  have h11 := Primrec.and.comp
    (primrec_decide_eq (Primrec.nat_div.comp qu (.const n)) (Primrec.nat_div.comp qv (.const n)))
    ((primrec_rmLocalAdj n).comp (Primrec.pair
      (Primrec.nat_mod.comp qu (.const n)) (Primrec.nat_mod.comp qv (.const n))))
  have h20 := Primrec.or.comp
    (Primrec.and.comp (primrec_decide_eq qv (primrec_pairU.comp pu_p))
      (primrec_decide_eq pu_j (.const 0)))
    (Primrec.and.comp (primrec_decide_eq qv (primrec_pairV.comp pu_p))
      (primrec_decide_eq pu_j (.const (n - 1))))
  let pa := primrec_pairU.comp pu_p
  let pb := primrec_pairV.comp pu_p
  have hadj := Primrec.and.comp (primrec_decide_ne pa pb)
    (Primrec.or.comp
      (primrec_decide_ne (primrec_getD.comp (Primrec.pair pp
        (primrec_atomAdjCode.comp (Primrec.pair pa pb)))) (.const 0))
      (primrec_decide_ne (primrec_getD.comp (Primrec.pair pp
        (primrec_atomAdjCode.comp (Primrec.pair pb pa)))) (.const 0)))
  have h22 := Primrec.and.comp (primrec_decide_eq pu_p pv_p)
    ((primrec_pairLocalAdj n).comp (Primrec.pair hadj (Primrec.pair pu_j pv_j)))
  refine Primrec.ite (Primrec.eq.comp ru (.const 0))
    (Primrec.ite (Primrec.eq.comp rv (.const 1)) h01
      (Primrec.ite (Primrec.eq.comp rv (.const 2)) h02 (.const false))) ?_
  refine Primrec.ite (Primrec.eq.comp ru (.const 1))
    (Primrec.ite (Primrec.eq.comp rv (.const 0)) h10
      (Primrec.ite (Primrec.eq.comp rv (.const 1)) h11 (.const false))) ?_
  exact Primrec.ite (Primrec.eq.comp rv (.const 0)) h20
    (Primrec.ite (Primrec.eq.comp rv (.const 2)) h22 (.const false))

private theorem cfAdjNatBool_eq_eval (n : ℕ) (hn : 4 ≤ n)
    {c : RelationalConfiguration Language.graph ℕ} (hc : IsSimpleGraph c) (u v M : ℕ)
    (hM : max (atomAdjCode (pairU ((u / 3) / cfPairSize n)) (pairV ((u / 3) / cfPairSize n)))
              (atomAdjCode (pairV ((u / 3) / cfPairSize n)) (pairU ((u / 3) / cfPairSize n))) < M) :
    cfAdjNatBool n u v ((List.range M).map (atomicDiag c)) =
      (cfGraphConfig n hn c).eval (adjAtom u v) := by
  rw [eval_adjAtom_cfGraphConfig, cfVertexEquiv_symm_eq, cfVertexEquiv_symm_eq]
  dsimp only [cfAdjNatBool]
  have hget : ∀ a b, atomAdjCode a b < M →
      decide ((((List.range M).map (atomicDiag c)).getD (atomAdjCode a b) 0) ≠ 0) =
        c.eval (adjAtom a b) := fun a b hab => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hab), List.getElem_range]
    simp only [Option.map_some, Option.getD_some, atomAdjCode_eq, atomicDiag_atomCodeOf,
      eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc]
    cases c.eval (adjAtom a b) <;> rfl
  by_cases hu0 : u % 3 = 0 <;> by_cases hv0 : v % 3 = 0
  · simp [hu0, hv0, cfVertexAdj_dom_dom]
  · by_cases hv1 : v % 3 = 1
    · simp [hu0, hv1, cfVertexAdj_dom_domMark]
    · have hv2 : v % 3 = 2 := by omega
      simp [hu0, hv2, cfVertexAdj_dom_pairGad]
  · by_cases hu1 : u % 3 = 1
    · simp [hu1, hv0, cfVertexAdj_domMark_dom]
    · simp [hu0, hu1, hv0, cfVertexAdj_pairGad_dom]
  · by_cases hu1 : u % 3 = 1 <;> by_cases hv1 : v % 3 = 1
    · simp [hu1, hv1, cfVertexAdj_domMark_domMark]
    · simp [hu1, hv0, hv1, cfVertexAdj_domMark_pairGad]
    · simp [hu0, hu1, hv1, cfVertexAdj_pairGad_domMark]
    · have hv2 : v % 3 = 2 := by omega
      simp only [hu0, hu1, hv2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, cfVertexAdj_pairGad_pairGad, symEdge_eq]
      rw [hget _ _ (lt_of_le_of_lt (le_max_left _ _) hM),
        hget _ _ (lt_of_le_of_lt (le_max_right _ _) hM)]

/-- `O ↦ atomicDiag (cfGraphConfig n hn (ofAtomicDiag O))` is a Turing operator on
`atomicDiag '' AllGraphs`. -/
theorem isTuringOpOn_atomicDiag_cfGraphConfig (n : ℕ) (hn : 4 ≤ n) :
    IsTuringOpOn (atomicDiag '' AllGraphs) (fun O =>
      atomicDiag (cfGraphConfig n hn (ofAtomicDiag (L := Language.graph) O))) := by
  let B : ℕ → ℕ := fun k =>
    let l := Denumerable.ofNat (List ℕ) k.unpair.2
    let p := (l.getD 0 0 / 3) / cfPairSize n
    max (atomAdjCode (pairU p) (pairV p)) (atomAdjCode (pairV p) (pairU p)) + 1
  let g : ℕ × List ℕ → ℕ := fun p =>
    if p.1.unpair.1 = graphAdjRelCode then
      let l := Denumerable.ofNat (List ℕ) p.1.unpair.2
      if l.length = 2 then
        if cfAdjNatBool n (l.getD 0 0) (l.getD 1 0) p.2 then 1 else 0
      else 0
    else 0
  have hB : Computable B := by
    let pl := (Primrec.ofNat (List ℕ)).comp primrec_unpairR
    let pp := Primrec.nat_div.comp
      (Primrec.nat_div.comp (primrec_getD.comp (Primrec.pair pl (.const 0))) (.const 3))
      (.const (cfPairSize n))
    let pa := primrec_pairU.comp pp
    let pb := primrec_pairV.comp pp
    exact (Primrec.succ.comp (Primrec.nat_max.comp
      (primrec_atomAdjCode.comp (Primrec.pair pa pb))
      (primrec_atomAdjCode.comp (Primrec.pair pb pa)))).to_comp
  have hg : Computable g := by
    let pfst : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
    let hl := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pfst)
    let hu := primrec_getD.comp (Primrec.pair hl (.const 0))
    let hv := primrec_getD.comp (Primrec.pair hl (.const 1))
    have hr0 : PrimrecPred (fun p : ℕ × List ℕ => p.1.unpair.1 = graphAdjRelCode) :=
      Primrec.eq.comp (primrec_unpairL.comp pfst) (.const graphAdjRelCode)
    have hlen2 : PrimrecPred (fun p : ℕ × List ℕ =>
        (Denumerable.ofNat (List ℕ) p.1.unpair.2).length = 2) :=
      Primrec.eq.comp (Primrec.list_length.comp hl) (.const 2)
    have hadj : PrimrecPred (fun p : ℕ × List ℕ =>
        cfAdjNatBool n ((Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 0 0)
          ((Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 1 0) p.2 = true) :=
      Primrec.eq.comp
        ((primrec_cfAdjNatBool n).comp (Primrec.pair (Primrec.pair hu hv) Primrec.snd))
        (.const true)
    exact (Primrec.ite hr0
      (Primrec.ite hlen2 (Primrec.ite hadj (.const 1) (.const 0)) (.const 0))
      (.const 0)).to_comp
  refine (IsTuringOp.of_prefix hB hg).toOn.congr fun O hO k => ?_
  obtain ⟨c, hc, rfl⟩ := hO
  rw [ofAtomicDiag_atomicDiag, atomicDiag_graph_eq]
  dsimp only [g]
  by_cases h0 : k.unpair.1 = graphAdjRelCode
  · simp only [h0, ↓reduceIte]
    cases hl : Denumerable.ofNat (List ℕ) k.unpair.2 with
    | nil => simp
    | cons u rest =>
      cases rest with
      | nil => simp
      | cons v rest' =>
        cases rest' with
        | nil =>
          have hB' : max (atomAdjCode (pairU ((u / 3) / cfPairSize n))
              (pairV ((u / 3) / cfPairSize n)))
              (atomAdjCode (pairV ((u / 3) / cfPairSize n))
              (pairU ((u / 3) / cfPairSize n))) < B k := by
            dsimp only [B]; rw [hl]; simp
          have heq := cfAdjNatBool_eq_eval n hn hc u v (B k) hB'
          dsimp only
          rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph (cfGraphConfig_mem_allGraphs n hn c)]
          simp only [List.length_cons, List.length_nil, ↓reduceIte, List.getD_cons_zero,
            List.getD_cons_succ, heq]
        | cons _ _ => simp
  · simp [h0]

/-- `join3 _ f _ ↦ mapCFPerm n hn f` is a total Turing operator. -/
theorem isTuringOp_mapCFPerm (n : ℕ) (hn : 4 ≤ n) :
    ∃ Ψ : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOp Ψ ∧
      ∀ (c₁ c₂ : RelationalConfiguration Language.graph ℕ) (f : Equiv.Perm ℕ),
        Ψ (join3 (atomicDiag c₁) (⇑f) (atomicDiag c₂)) = ⇑(mapCFPerm n hn f) := by
  let B : ℕ → ℕ := fun u =>
    let q := u / 3
    let m := max q (pairV (q / cfPairSize n))
    2 * (2 * m) + 2
  let g : ℕ × List ℕ → ℕ := fun p =>
    let u := p.1; let pref := p.2; let q := u / 3
    if u % 3 = 0 then 3 * pref.getD (2 * (2 * q) + 1) 0
    else if u % 3 = 1 then 3 * (pref.getD (2 * (2 * (q / n)) + 1) 0 * n + q % n) + 1
    else
      let idx := q / cfPairSize n; let j := q % cfPairSize n
      let u' := pref.getD (2 * (2 * pairU idx) + 1) 0
      let v' := pref.getD (2 * (2 * pairV idx) + 1) 0
      3 * (pairIdx u' v' * cfPairSize n + (if u' < v' then j else flipLocalNat n j)) + 2
  have hB : Computable B := by
    let pq := Primrec.nat_div.comp Primrec.id (.const 3)
    let pm := Primrec.nat_max.comp pq
      (primrec_pairV.comp (Primrec.nat_div.comp pq (.const (cfPairSize n))))
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_mul.comp (.const 2) pm)) (.const 2)).to_comp
  have hg : Computable g := by
    let pu : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
    let pp : Primrec (fun p : ℕ × List ℕ => p.2) := Primrec.snd
    let pq := Primrec.nat_div.comp pu (.const 3)
    let lookup := fun {f : ℕ × List ℕ → ℕ} (h : Primrec f) =>
      primrec_getD.comp (Primrec.pair pp (Primrec.succ.comp
        (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp (.const 2) h))))
    have h0 := Primrec.nat_mul.comp (.const 3) (lookup pq)
    have h1 := Primrec.succ.comp (Primrec.nat_mul.comp (.const 3)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (lookup (Primrec.nat_div.comp pq (.const n))) (.const n))
        (Primrec.nat_mod.comp pq (.const n))))
    let pidx := Primrec.nat_div.comp pq (.const (cfPairSize n))
    let pj := Primrec.nat_mod.comp pq (.const (cfPairSize n))
    let pu' := lookup (primrec_pairU.comp pidx)
    let pv' := lookup (primrec_pairV.comp pidx)
    have h2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 3)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_pairIdx.comp (Primrec.pair pu' pv')) (.const (cfPairSize n)))
        (Primrec.ite (PrimrecRel.comp Primrec.nat_lt pu' pv') pj
          ((primrec_flipLocalNat n).comp pj)))) (.const 2)
    exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 3)) (.const 0)) h0
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 3)) (.const 1)) h1 h2)).to_comp
  refine ⟨fun O u => g (u, (List.range (B u)).map O), IsTuringOp.of_prefix hB hg,
    fun c₁ c₂ f => funext fun u => ?_⟩
  have hget : ∀ w, 2 * (2 * w) + 1 < B u →
      (((List.range (B u)).map (join3 (atomicDiag c₁) (⇑f) (atomicDiag c₂))).getD
        (2 * (2 * w) + 1) 0) = f w := fun w hw => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hw), List.getElem_range]
    simp only [Option.map_some, Option.getD_some, join3_proj2]
  dsimp only [g]
  rw [mapCFPerm_apply, cfVertexEquiv_symm_eq]
  by_cases h0 : u % 3 = 0
  · simp only [h0, ↓reduceIte, mapCFVertex_dom, cfVertexEquiv_dom]
    rw [hget (u / 3) (by dsimp only [B]; omega)]
  · by_cases h1 : u % 3 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte, mapCFVertex_domMark, cfVertexEquiv_domMark]
      have hdiv_le : (u / 3) / n ≤ u / 3 := Nat.div_le_self _ _
      rw [hget ((u / 3) / n) (by dsimp only [B]; omega)]
    · simp only [h0, h1, ↓reduceIte, mapCFVertex_pairGad, cfVertexEquiv_pairGad]
      have hlt_uv := pairU_lt_pairV ((u / 3) / cfPairSize n)
      rw [hget (pairU ((u / 3) / cfPairSize n)) (by dsimp only [B]; omega),
        hget (pairV ((u / 3) / cfPairSize n)) (by dsimp only [B]; omega)]
      split_ifs <;> rfl

/-! ### 2. `cfIsoDiagSet` and primitive-recursive witness checkers -/

/-- Atomic diagrams of graphs isomorphic to `cfGraphConfig n hn c` for some `c ∈ AllGraphs`. -/
@[expose] noncomputable def cfIsoDiagSet (n : ℕ) (hn : 4 ≤ n) : Set (ℕ → ℕ) :=
  atomicDiag '' (isoClosure ((cfGraphConfig n hn) '' AllGraphs))

theorem mem_cfIsoDiagSet_iff (n : ℕ) (hn : 4 ≤ n) (O : ℕ → ℕ) :
    O ∈ cfIsoDiagSet n hn ↔
      ∃ c ∈ AllGraphs, ∃ π : Equiv.Perm ℕ, O = atomicDiag (π • cfGraphConfig n hn c) := by
  constructor
  · rintro ⟨d, ⟨_, ⟨c, hc, rfl⟩, hcd⟩, rfl⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    exact ⟨c, hc, π, by rw [hπ]⟩
  · rintro ⟨c, hc, π, rfl⟩
    exact ⟨π • cfGraphConfig n hn c, ⟨_, ⟨c, hc, rfl⟩,
      isoSetoid_iff_exists_perm_smul_eq.mpr ⟨π, rfl⟩⟩, rfl⟩

theorem isSimpleGraph_of_mem_cfIsoDiagSet {n : ℕ} {hn : 4 ≤ n} {O : ℕ → ℕ}
    (hO : O ∈ cfIsoDiagSet n hn) : IsSimpleGraph (ofAtomicDiag (L := Language.graph) O) := by
  obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
  rw [ofAtomicDiag_atomicDiag]
  exact (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)

theorem infinite_isDesig_of_mem_cfIsoDiagSet {n : ℕ} {hn : 4 ≤ n} {O : ℕ → ℕ}
    (hO : O ∈ cfIsoDiagSet n hn) :
    {u | isDesig (ofAtomicDiag (L := Language.graph) O) u}.Infinite := by
  obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
  rw [ofAtomicDiag_atomicDiag]
  have heq : {u | isDesig (π • cfGraphConfig n hn c) u} =
      π '' {u | isDesig (cfGraphConfig n hn c) u} := by
    ext u; constructor
    · intro hu; refine ⟨π⁻¹ u, ?_, by simp⟩
      exact (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ u)).mpr
        (by simpa using hu)
    · rintro ⟨v, hv, rfl⟩
      exact (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl v).mp hv
  rw [heq]
  exact (infinite_isDesig_cfGraphConfig n hn c).image π.injective.injOn

theorem atomAdjCode_lt_pairAdjBound_of_mem {l : List ℕ} {x y : ℕ}
    (hx : x ∈ l) (hy : y ∈ l) : atomAdjCode x y < pairAdjBound l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have h := atomAdjCode_lt_pairAdjBound l i j hi hj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] using h

private theorem adjBit_of_prefix {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) {M : ℕ} {x y : ℕ} (hlt : atomAdjCode x y < M) :
    ((List.range M).map (atomicDiag d)).getD (atomAdjCode x y) 0 ≠ 0 ↔
      d.eval (adjAtom x y) = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, atomAdjCode_eq, atomicDiag_atomCodeOf,
    eval_atom_adj_eq_adjAtom_of_isSimpleGraph hd]
  cases d.eval (adjAtom x y) <;> simp

/-- Boolean membership test `u ∈ l` on `List ℕ`. -/
@[expose] def listMemBool (u : ℕ) (l : List ℕ) : Bool :=
  !allBelow l.length fun i => decide (l.getD i 0 ≠ u)

theorem listMemBool_eq_true_iff (u : ℕ) (l : List ℕ) : listMemBool u l = true ↔ u ∈ l := by
  simp only [listMemBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, allBelow_eq_true_iff,
    decide_eq_true_eq, not_forall, Classical.not_not]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

private theorem primrec_listMemBool : Primrec (fun p : ℕ × List ℕ => listMemBool p.1 p.2) :=
  Primrec.not.comp (primrec_allBelow (Primrec.list_length.comp Primrec.snd)
    (primrec_decide_ne
      (primrec_getD.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.fst.comp Primrec.fst)))

/-- Boolean prefix checker for `isDesig` witness `(x, ys)`. -/
@[expose] def desigCheck (x : ℕ) (ys : List ℕ) (pref : List ℕ) : Bool :=
  decide (ys.length = 5) && listNodupBool ys &&
    allBelow 5 fun i => decide (pref.getD (atomAdjCode x (ys.getD i 0)) 0 ≠ 0)

/-- Boolean prefix checker for `IsPathWitness` `(n, a, b, ps)`. -/
@[expose] def pathCheck (n a b : ℕ) (ps : List ℕ) (pref : List ℕ) : Bool :=
  decide (ps.length = n) && listNodupBool (a :: b :: ps) &&
    decide (pref.getD (atomAdjCode a (ps.getD 0 0)) 0 ≠ 0) &&
    (allBelow (n - 1) fun i =>
      decide (pref.getD (atomAdjCode (ps.getD i 0) (ps.getD (i + 1) 0)) 0 ≠ 0)) &&
    decide (pref.getD (atomAdjCode (ps.getD (n - 1) 0) b) 0 ≠ 0)

/-- Boolean prefix checker for `IsMarkerWitness` `(m, a, ws, u₁, u₂)`. -/
@[expose] def markerCheck (m a : ℕ) (ws : List ℕ) (u₁ u₂ : ℕ) (pref : List ℕ) : Bool :=
  decide (ws.length = m) && listNodupBool (a :: ws) &&
    decide (pref.getD (atomAdjCode a (ws.getD 0 0)) 0 ≠ 0) &&
    decide (pref.getD (atomAdjCode a (ws.getD (m - 2) 0)) 0 ≠ 0) &&
    (allBelow (m - 2) fun i =>
      decide (pref.getD (atomAdjCode (ws.getD i 0) (ws.getD (i + 1) 0)) 0 ≠ 0)) &&
    decide (pref.getD (atomAdjCode (ws.getD 0 0) (ws.getD (m - 1) 0)) 0 ≠ 0) &&
    decide (u₁ ≠ u₂) && !listMemBool u₁ (a :: ws) && !listMemBool u₂ (a :: ws) &&
    decide (pref.getD (atomAdjCode a u₁) 0 ≠ 0) &&
    decide (pref.getD (atomAdjCode a u₂) 0 ≠ 0)

private theorem primrec_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  Primrec.and.comp hf hg

private theorem primrec_desigCheck :
    Primrec (fun p : (ℕ × List ℕ) × List ℕ => desigCheck p.1.1 p.1.2 p.2) := by
  let px : Primrec (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let pys : Primrec (fun p : (ℕ × List ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let pp : Primrec (fun p : (ℕ × List ℕ) × List ℕ => p.2) := Primrec.snd
  exact primrec_and
    (primrec_and (primrec_decide_eq (Primrec.list_length.comp pys) (.const 5))
      (primrec_listNodupBool.comp pys))
    (primrec_allBelow (.const 5)
      (primrec_decide_ne
        (primrec_getD.comp (Primrec.pair (pp.comp Primrec.fst)
          (primrec_atomAdjCode.comp (Primrec.pair (px.comp Primrec.fst)
            (primrec_getD.comp (Primrec.pair (pys.comp Primrec.fst) Primrec.snd))))))
        (.const 0)))

private theorem primrec_adjBit {α : Type*} [Primcodable α] {fp : α → List ℕ} {fx fy : α → ℕ}
    (hp : Primrec fp) (hx : Primrec fx) (hy : Primrec fy) :
    Primrec (fun a => decide ((fp a).getD (atomAdjCode (fx a) (fy a)) 0 ≠ 0)) :=
  primrec_decide_ne (primrec_getD.comp (Primrec.pair hp
    (primrec_atomAdjCode.comp (Primrec.pair hx hy)))) (.const 0)

theorem primrec_pathCheck (n : ℕ) :
    Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => pathCheck n p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let pa : Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let pb : Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let pps : Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  let pp : Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => p.2) := Primrec.snd
  have h1 := primrec_decide_eq (Primrec.list_length.comp pps) (.const n)
  have h2 := primrec_listNodupBool.comp
    (Primrec.list_cons.comp pa (Primrec.list_cons.comp pb pps))
  have h3 := primrec_adjBit pp pa (primrec_getD.comp (Primrec.pair pps (.const 0)))
  have h4 := primrec_allBelow (.const (n - 1))
    (primrec_adjBit (pp.comp Primrec.fst)
      (primrec_getD.comp (Primrec.pair (pps.comp Primrec.fst) Primrec.snd))
      (primrec_getD.comp (Primrec.pair (pps.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
  have h5 := primrec_adjBit pp (primrec_getD.comp (Primrec.pair pps (.const (n - 1)))) pb
  exact primrec_and (primrec_and (primrec_and (primrec_and h1 h2) h3) h4) h5

theorem primrec_markerCheck :
    Primrec (fun p : (((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
      markerCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let T := (((ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ
  have pm : Primrec (fun p : T => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have pa : Primrec (fun p : T => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have pws : Primrec (fun p : T => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pu1 : Primrec (fun p : T => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pu2 : Primrec (fun p : T => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have pp : Primrec (fun p : T => p.2) := Primrec.snd
  have paws : Primrec (fun p : T => p.1.1.1.2 :: p.1.1.2) := Primrec.list_cons.comp pa pws
  have h1 : Primrec (fun p : T => decide (p.1.1.2.length = p.1.1.1.1)) :=
    primrec_decide_eq (Primrec.list_length.comp pws) pm
  have h2 : Primrec (fun p : T => listNodupBool (p.1.1.1.2 :: p.1.1.2)) :=
    primrec_listNodupBool.comp paws
  have h3 : Primrec (fun p : T =>
      decide (p.2.getD (atomAdjCode p.1.1.1.2 (p.1.1.2.getD 0 0)) 0 ≠ 0)) :=
    primrec_adjBit pp pa (primrec_getD.comp (Primrec.pair pws (.const 0)))
  have h4 : Primrec (fun p : T =>
      decide (p.2.getD (atomAdjCode p.1.1.1.2 (p.1.1.2.getD (p.1.1.1.1 - 2) 0)) 0 ≠ 0)) :=
    primrec_adjBit pp pa (primrec_getD.comp (Primrec.pair pws (Primrec.nat_sub.comp pm (.const 2))))
  have h5 : Primrec (fun p : T => allBelow (p.1.1.1.1 - 2) fun i =>
      decide (p.2.getD (atomAdjCode (p.1.1.2.getD i 0) (p.1.1.2.getD (i + 1) 0)) 0 ≠ 0)) :=
    primrec_allBelow (Primrec.nat_sub.comp pm (.const 2))
      (primrec_adjBit (pp.comp Primrec.fst)
        (primrec_getD.comp (Primrec.pair (pws.comp Primrec.fst) Primrec.snd))
        (primrec_getD.comp (Primrec.pair (pws.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
  have h6 : Primrec (fun p : T =>
      decide (p.2.getD (atomAdjCode (p.1.1.2.getD 0 0) (p.1.1.2.getD (p.1.1.1.1 - 1) 0)) 0 ≠ 0)) :=
    primrec_adjBit pp (primrec_getD.comp (Primrec.pair pws (.const 0)))
      (primrec_getD.comp (Primrec.pair pws (Primrec.nat_sub.comp pm (.const 1))))
  have h7 : Primrec (fun p : T => decide (p.1.2.1 ≠ p.1.2.2)) := primrec_decide_ne pu1 pu2
  have h8 : Primrec (fun p : T => !listMemBool p.1.2.1 (p.1.1.1.2 :: p.1.1.2)) :=
    Primrec.not.comp (primrec_listMemBool.comp (Primrec.pair pu1 paws))
  have h9 : Primrec (fun p : T => !listMemBool p.1.2.2 (p.1.1.1.2 :: p.1.1.2)) :=
    Primrec.not.comp (primrec_listMemBool.comp (Primrec.pair pu2 paws))
  have h10 : Primrec (fun p : T => decide (p.2.getD (atomAdjCode p.1.1.1.2 p.1.2.1) 0 ≠ 0)) :=
    primrec_adjBit pp pa pu1
  have h11 : Primrec (fun p : T => decide (p.2.getD (atomAdjCode p.1.1.1.2 p.1.2.2) 0 ≠ 0)) :=
    primrec_adjBit pp pa pu2
  exact primrec_and (primrec_and (primrec_and (primrec_and (primrec_and (primrec_and
    (primrec_and (primrec_and (primrec_and (primrec_and h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

private theorem desigCheck_eq_true_iff {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) {x : ℕ} {ys : List ℕ} {M : ℕ}
    (hM : pairAdjBound (x :: ys) ≤ M) :
    desigCheck x ys ((List.range M).map (atomicDiag d)) = true ↔
      ys.length = 5 ∧ ys.Nodup ∧ ∀ y ∈ ys, d.eval (adjAtom x y) = true := by
  simp only [desigCheck, Bool.and_eq_true, decide_eq_true_eq, listNodupBool_eq_true_iff,
    allBelow_eq_true_iff]
  constructor
  · rintro ⟨⟨hlen, hnd⟩, hadj⟩
    refine ⟨hlen, hnd, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have h1 := hadj i (by omega)
    have hlt : atomAdjCode x (ys.getD i 0) < M := by
      have hmem : ys.getD i 0 ∈ x :: ys := List.mem_cons_of_mem _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _)
      exact (atomAdjCode_lt_pairAdjBound_of_mem List.mem_cons_self hmem).trans_le hM
    rw [adjBit_of_prefix hd hlt] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h1
  · rintro ⟨hlen, hnd, hadj⟩
    refine ⟨⟨hlen, hnd⟩, fun i hi => ?_⟩
    have hi' : i < ys.length := by omega
    have hlt : atomAdjCode x (ys.getD i 0) < M := by
      have hmem : ys.getD i 0 ∈ x :: ys := List.mem_cons_of_mem _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _)
      exact (atomAdjCode_lt_pairAdjBound_of_mem List.mem_cons_self hmem).trans_le hM
    rw [adjBit_of_prefix hd hlt]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      hadj _ (List.getElem_mem hi')

theorem pathCheck_eq_true_iff {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) {n a b : ℕ} (hn : 4 ≤ n) {ps : List ℕ} {M : ℕ}
    (hM : pairAdjBound (a :: b :: ps) ≤ M) :
    pathCheck n a b ps ((List.range M).map (atomicDiag d)) = true ↔
      IsPathWitness d n a b ps := by
  have hget : ∀ (hlen : ps.length = n) (i : ℕ) (hi : i < n),
      ps.getD i 0 = ps[i]'(by omega) := fun hlen i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ps.length)]
  have hmem_a : a ∈ a :: b :: ps := List.mem_cons_self
  have hmem_b : b ∈ a :: b :: ps := List.mem_cons_of_mem _ List.mem_cons_self
  have hmem_p : ∀ (hlen : ps.length = n) (i : ℕ) (hi : i < n),
      ps[i]'(by omega) ∈ a :: b :: ps := fun hlen i hi =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  simp only [pathCheck, isPathWitness_iff, Bool.and_eq_true, decide_eq_true_eq,
    listNodupBool_eq_true_iff, allBelow_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨hlen, hnd⟩, h0⟩, hst⟩, hlast⟩
    refine ⟨hlen, hnd, fun _ => ?_, fun i hi _ _ => ?_, fun _ => ?_⟩
    · rw [hget hlen 0 (by omega)] at h0
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hmem_a
        (hmem_p hlen 0 (by omega))).trans_le hM)] at h0
    · have h1 := hst i (by omega)
      rw [hget hlen i (by omega), hget hlen (i + 1) (by omega)] at h1
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        (hmem_p hlen i (by omega)) (hmem_p hlen (i + 1) (by omega))).trans_le hM)] at h1
    · rw [hget hlen (n - 1) (by omega)] at hlast
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        (hmem_p hlen (n - 1) (by omega)) hmem_b).trans_le hM)] at hlast
  · rintro ⟨hlen, hnd, h0, hst, hlast⟩
    refine ⟨⟨⟨⟨hlen, hnd⟩, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · rw [hget hlen 0 (by omega), adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hmem_a
        (hmem_p hlen 0 (by omega))).trans_le hM)]
      exact h0 (by omega)
    · rw [hget hlen i (by omega), hget hlen (i + 1) (by omega),
        adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
          (hmem_p hlen i (by omega)) (hmem_p hlen (i + 1) (by omega))).trans_le hM)]
      exact hst i (by omega) (by omega) (by omega)
    · rw [hget hlen (n - 1) (by omega), adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        (hmem_p hlen (n - 1) (by omega)) hmem_b).trans_le hM)]
      exact hlast (by omega)

private theorem not_listMemBool_eq_true_iff (u : ℕ) (l : List ℕ) :
    (!listMemBool u l) = true ↔ u ∉ l := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listMemBool_eq_true_iff]

theorem markerCheck_eq_true_iff {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) {m a : ℕ} (hm : 4 ≤ m) {ws : List ℕ} {u₁ u₂ M : ℕ}
    (hM : pairAdjBound (a :: u₁ :: u₂ :: ws) ≤ M) :
    markerCheck m a ws u₁ u₂ ((List.range M).map (atomicDiag d)) = true ↔
      ws.length = m ∧ (a :: ws).Nodup ∧
      (∀ (h0 : 0 < ws.length), d.eval (adjAtom a ws[0]) = true) ∧
      (∀ (hm2 : m - 2 < ws.length), d.eval (adjAtom a ws[m - 2]) = true) ∧
      (∀ i (_hi : i + 1 < m - 1) (h1 : i < ws.length) (h2 : i + 1 < ws.length),
        d.eval (adjAtom ws[i] ws[i + 1]) = true) ∧
      (∀ (h0 : 0 < ws.length) (hm1 : m - 1 < ws.length),
        d.eval (adjAtom ws[0] ws[m - 1]) = true) ∧
      u₁ ≠ u₂ ∧ u₁ ∉ a :: ws ∧ u₂ ∉ a :: ws ∧
      d.eval (adjAtom a u₁) = true ∧ d.eval (adjAtom a u₂) = true := by
  have hget : ∀ (hlen : ws.length = m) (i : ℕ) (hi : i < m),
      ws.getD i 0 = ws[i]'(by omega) := fun hlen i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ws.length)]
  let L := a :: u₁ :: u₂ :: ws
  have hma : a ∈ L := List.mem_cons_self
  have hmu1 : u₁ ∈ L := List.mem_cons_of_mem _ List.mem_cons_self
  have hmu2 : u₂ ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hmw : ∀ (hlen : ws.length = m) (i : ℕ) (hi : i < m), ws[i]'(by omega) ∈ L :=
    fun hlen i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.getElem_mem _)))
  simp only [markerCheck, Bool.and_eq_true, decide_eq_true_eq, listNodupBool_eq_true_iff,
    allBelow_eq_true_iff, not_listMemBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hnd⟩, ha0⟩, ham2⟩, hst⟩, hlf⟩, hne⟩, hu1⟩, hu2⟩, ha1⟩, ha2⟩
    refine ⟨hlen, hnd, fun _ => ?_, fun _ => ?_, fun i hi _ _ => ?_, fun _ _ => ?_,
      hne, hu1, hu2, ?_, ?_⟩
    · rw [hget hlen 0 (by omega)] at ha0
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma
        (hmw hlen 0 (by omega))).trans_le hM)] at ha0
    · rw [hget hlen (m - 2) (by omega)] at ham2
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma
        (hmw hlen (m - 2) (by omega))).trans_le hM)] at ham2
    · have h1 := hst i (by omega)
      rw [hget hlen i (by omega), hget hlen (i + 1) (by omega)] at h1
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        (hmw hlen i (by omega)) (hmw hlen (i + 1) (by omega))).trans_le hM)] at h1
    · rw [hget hlen 0 (by omega), hget hlen (m - 1) (by omega)] at hlf
      rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        (hmw hlen 0 (by omega)) (hmw hlen (m - 1) (by omega))).trans_le hM)] at hlf
    · rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma hmu1).trans_le hM)] at ha1
    · rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma hmu2).trans_le hM)] at ha2
  · rintro ⟨hlen, hnd, ha0, ham2, hst, hlf, hne, hu1, hu2, ha1, ha2⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hnd⟩, ?_⟩, ?_⟩, fun i hi => ?_⟩, ?_⟩, hne⟩, hu1⟩, hu2⟩, ?_⟩, ?_⟩
    · rw [hget hlen 0 (by omega), adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma
        (hmw hlen 0 (by omega))).trans_le hM)]
      exact ha0 (by omega)
    · rw [hget hlen (m - 2) (by omega), adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
        hma (hmw hlen (m - 2) (by omega))).trans_le hM)]
      exact ham2 (by omega)
    · rw [hget hlen i (by omega), hget hlen (i + 1) (by omega),
        adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
          (hmw hlen i (by omega)) (hmw hlen (i + 1) (by omega))).trans_le hM)]
      exact hst i (by omega) (by omega) (by omega)
    · rw [hget hlen 0 (by omega), hget hlen (m - 1) (by omega),
        adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem
          (hmw hlen 0 (by omega)) (hmw hlen (m - 1) (by omega))).trans_le hM)]
      exact hlf (by omega) (by omega)
    · rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma hmu1).trans_le hM)]
    · rwa [adjBit_of_prefix hd ((atomAdjCode_lt_pairAdjBound_of_mem hma hmu2).trans_le hM)]

/-! ### 3. Turing operators for `isDesig`, `cfDomCount`, `cfDomNth` -/

private theorem primrec_markerCheck_comp {α : Type*} [Primcodable α]
    {fm fa : α → ℕ} {fws : α → List ℕ} {fu1 fu2 : α → ℕ} {fpref : α → List ℕ}
    (hm : Primrec fm) (ha : Primrec fa) (hws : Primrec fws)
    (hu1 : Primrec fu1) (hu2 : Primrec fu2) (hpref : Primrec fpref) :
    Primrec (fun x => markerCheck (fm x) (fa x) (fws x) (fu1 x) (fu2 x) (fpref x)) :=
  primrec_markerCheck.comp (Primrec.pair
    (Primrec.pair (Primrec.pair (Primrec.pair hm ha) hws) (Primrec.pair hu1 hu2)) hpref)

private def desigSearchBound (n x code : ℕ) : ℕ :=
  let tag := code % 4; let p := code / 4
  if tag = 0 then pairAdjBound (x :: Denumerable.ofNat (List ℕ) p)
  else if tag = 1 then
    let a := p.unpair.1; let r1 := p.unpair.2
    let b := r1.unpair.1; let r2 := r1.unpair.2
    let ya := Denumerable.ofNat (List ℕ) r2.unpair.1; let r3 := r2.unpair.2
    let yb := Denumerable.ofNat (List ℕ) r3.unpair.1
    let ps := Denumerable.ofNat (List ℕ) r3.unpair.2
    max (pairAdjBound (a :: ya)) (max (pairAdjBound (b :: yb)) (pairAdjBound (a :: b :: ps)))
  else if tag = 2 then
    let a := p.unpair.1; let r1 := p.unpair.2
    let ya := Denumerable.ofNat (List ℕ) r1.unpair.1; let r2 := r1.unpair.2
    let ws := Denumerable.ofNat (List ℕ) r2.unpair.1; let r3 := r2.unpair.2
    let u₁ := r3.unpair.1; let u₂ := r3.unpair.2
    max (pairAdjBound (a :: ya)) (pairAdjBound (a :: u₁ :: u₂ :: ws))
  else
    let pL := p.unpair.1; let pR := p.unpair.2
    let a := pL.unpair.1.unpair.1; let b := pL.unpair.1.unpair.2
    let ya := Denumerable.ofNat (List ℕ) pL.unpair.2.unpair.1
    let yb := Denumerable.ofNat (List ℕ) pL.unpair.2.unpair.2
    let ps := Denumerable.ofNat (List ℕ) pR.unpair.1.unpair.1
    let y := pR.unpair.1.unpair.2
    let ws := Denumerable.ofNat (List ℕ) pR.unpair.2.unpair.1
    let u₁ := pR.unpair.2.unpair.2.unpair.1.unpair.1
    let u₂ := pR.unpair.2.unpair.2.unpair.1.unpair.2
    let _ := n
    max (pairAdjBound (a :: ya)) (max (pairAdjBound (b :: yb))
      (max (pairAdjBound (a :: b :: ps)) (pairAdjBound (y :: u₁ :: u₂ :: ws))))

private def desigSearchTag1 (n x p : ℕ) (pref : List ℕ) : Bool :=
  let a := p.unpair.1; let r1 := p.unpair.2
  let b := r1.unpair.1; let r2 := r1.unpair.2
  let ya := Denumerable.ofNat (List ℕ) r2.unpair.1; let r3 := r2.unpair.2
  let yb := Denumerable.ofNat (List ℕ) r3.unpair.1
  let ps := Denumerable.ofNat (List ℕ) r3.unpair.2
  decide (a ≠ b) && desigCheck a ya pref && desigCheck b yb pref &&
    pathCheck n a b ps pref && listMemBool x ps

private def desigSearchTag2 (n x p : ℕ) (pref : List ℕ) : Bool :=
  let a := p.unpair.1; let r1 := p.unpair.2
  let ya := Denumerable.ofNat (List ℕ) r1.unpair.1; let r2 := r1.unpair.2
  let ws := Denumerable.ofNat (List ℕ) r2.unpair.1; let r3 := r2.unpair.2
  let u₁ := r3.unpair.1; let u₂ := r3.unpair.2
  desigCheck a ya pref && markerCheck n a ws u₁ u₂ pref && listMemBool x ws

private def desigSearchTag3A (n pL pR1 : ℕ) (pref : List ℕ) : Bool :=
  let a := pL.unpair.1.unpair.1; let b := pL.unpair.1.unpair.2
  let ya := Denumerable.ofNat (List ℕ) pL.unpair.2.unpair.1
  let yb := Denumerable.ofNat (List ℕ) pL.unpair.2.unpair.2
  let ps := Denumerable.ofNat (List ℕ) pR1.unpair.1; let y := pR1.unpair.2
  decide (a ≠ b) && desigCheck a ya pref && desigCheck b yb pref &&
    pathCheck n a b ps pref && listMemBool y ps

private def desigSearchTag3B (n x y pR2 : ℕ) (pref : List ℕ) : Bool :=
  let ws := Denumerable.ofNat (List ℕ) pR2.unpair.1
  let u₁ := pR2.unpair.2.unpair.1.unpair.1; let u₂ := pR2.unpair.2.unpair.1.unpair.2
  let isN2 := pR2.unpair.2.unpair.2
  markerCheck (if isN2 % 2 = 0 then n + 1 else n + 2) y ws u₁ u₂ pref &&
    listMemBool x ws

private def desigSearchTag3 (n x p : ℕ) (pref : List ℕ) : Bool :=
  let pL := p.unpair.1; let pR := p.unpair.2
  desigSearchTag3A n pL pR.unpair.1 pref &&
    desigSearchTag3B n x pR.unpair.1.unpair.2 pR.unpair.2 pref

private def desigSearchCheck (n x code : ℕ) (pref : List ℕ) : Bool :=
  let tag := code % 4; let p := code / 4
  if tag = 0 then desigCheck x (Denumerable.ofNat (List ℕ) p) pref
  else if tag = 1 then desigSearchTag1 n x p pref
  else if tag = 2 then desigSearchTag2 n x p pref
  else desigSearchTag3 n x p pref

private theorem primrec_desigSearchBound (n : ℕ) :
    Primrec (fun q : ℕ × ℕ => desigSearchBound n q.1 q.2) := by
  let px : Primrec (fun q : ℕ × ℕ => q.1) := Primrec.fst
  let pc : Primrec (fun q : ℕ × ℕ => q.2) := Primrec.snd
  let ptag := Primrec.nat_mod.comp pc (.const 4)
  let pp := Primrec.nat_div.comp pc (.const 4)
  let plOf := fun {f : ℕ × ℕ → ℕ} (h : Primrec f) => (Primrec.ofNat (List ℕ)).comp h
  let pa := primrec_unpairL.comp pp; let pr1 := primrec_unpairR.comp pp
  let pb := primrec_unpairL.comp pr1; let pr2 := primrec_unpairR.comp pr1
  let pya1 := plOf (primrec_unpairL.comp pr2); let pr3 := primrec_unpairR.comp pr2
  let pyb1 := plOf (primrec_unpairL.comp pr3); let pps1 := plOf (primrec_unpairR.comp pr3)
  let pya2 := plOf (primrec_unpairL.comp pr1); let pr2' := primrec_unpairR.comp pr1
  let pws2 := plOf (primrec_unpairL.comp pr2'); let pr3' := primrec_unpairR.comp pr2'
  let pu12 := primrec_unpairL.comp pr3'; let pu22 := primrec_unpairR.comp pr3'
  let pL := primrec_unpairL.comp pp; let pR := primrec_unpairR.comp pp
  let pa3 := primrec_unpairL.comp (primrec_unpairL.comp pL)
  let pb3 := primrec_unpairR.comp (primrec_unpairL.comp pL)
  let pya3 := plOf (primrec_unpairL.comp (primrec_unpairR.comp pL))
  let pyb3 := plOf (primrec_unpairR.comp (primrec_unpairR.comp pL))
  let pps3 := plOf (primrec_unpairL.comp (primrec_unpairL.comp pR))
  let py3 := primrec_unpairR.comp (primrec_unpairL.comp pR)
  let pws3 := plOf (primrec_unpairL.comp (primrec_unpairR.comp pR))
  let pu12_3 := primrec_unpairL.comp (primrec_unpairR.comp (primrec_unpairR.comp pR))
  let pu13 := primrec_unpairL.comp pu12_3; let pu23 := primrec_unpairR.comp pu12_3
  have h0 := primrec_pairAdjBound.comp (Primrec.list_cons.comp px (plOf pp))
  have h1 := Primrec.nat_max.comp (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa pya1))
    (Primrec.nat_max.comp (primrec_pairAdjBound.comp (Primrec.list_cons.comp pb pyb1))
      (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa (Primrec.list_cons.comp pb pps1))))
  have h2 := Primrec.nat_max.comp (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa pya2))
    (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa
      (Primrec.list_cons.comp pu12 (Primrec.list_cons.comp pu22 pws2))))
  have h3 := Primrec.nat_max.comp (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa3 pya3))
    (Primrec.nat_max.comp (primrec_pairAdjBound.comp (Primrec.list_cons.comp pb3 pyb3))
      (Primrec.nat_max.comp
        (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa3 (Primrec.list_cons.comp pb3 pps3)))
        (primrec_pairAdjBound.comp (Primrec.list_cons.comp py3
          (Primrec.list_cons.comp pu13 (Primrec.list_cons.comp pu23 pws3))))))
  exact Primrec.ite (Primrec.eq.comp ptag (.const 0)) h0
    (Primrec.ite (Primrec.eq.comp ptag (.const 1)) h1
      (Primrec.ite (Primrec.eq.comp ptag (.const 2)) h2 h3))

private theorem primrec_desigSearchTag1 (n : ℕ) :
    Primrec (fun q : ℕ × ℕ × List ℕ => desigSearchTag1 n q.1 q.2.1 q.2.2) := by
  let T := ℕ × ℕ × List ℕ
  have px : Primrec (fun q : T => q.1) := Primrec.fst
  have pp : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have ppref : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have pa : Primrec (fun q : T => q.2.1.unpair.1) := primrec_unpairL.comp pp
  have pr1 : Primrec (fun q : T => q.2.1.unpair.2) := primrec_unpairR.comp pp
  have pb : Primrec (fun q : T => q.2.1.unpair.2.unpair.1) := primrec_unpairL.comp pr1
  have pr2 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2) := primrec_unpairR.comp pr1
  have pya : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr2)
  have pr3 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2.unpair.2) := primrec_unpairR.comp pr2
  have pyb : Primrec (fun q : T =>
      Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.2.unpair.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr3)
  have pps : Primrec (fun q : T =>
      Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.2.unpair.2.unpair.2) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pr3)
  exact primrec_and (primrec_and (primrec_and (primrec_and
    (primrec_decide_ne pa pb)
    (primrec_desigCheck.comp (Primrec.pair (Primrec.pair pa pya) ppref)))
    (primrec_desigCheck.comp (Primrec.pair (Primrec.pair pb pyb) ppref)))
    ((primrec_pathCheck n).comp (Primrec.pair (Primrec.pair (Primrec.pair pa pb) pps) ppref)))
    (primrec_listMemBool.comp (Primrec.pair px pps))

private theorem primrec_desigSearchTag2 (n : ℕ) :
    Primrec (fun q : ℕ × ℕ × List ℕ => desigSearchTag2 n q.1 q.2.1 q.2.2) := by
  let T := ℕ × ℕ × List ℕ
  have px : Primrec (fun q : T => q.1) := Primrec.fst
  have pp : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have ppref : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have pa : Primrec (fun q : T => q.2.1.unpair.1) := primrec_unpairL.comp pp
  have pr1 : Primrec (fun q : T => q.2.1.unpair.2) := primrec_unpairR.comp pp
  have pya : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr1)
  have pr2 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2) := primrec_unpairR.comp pr1
  have pws : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr2)
  have pr3 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2.unpair.2) := primrec_unpairR.comp pr2
  have pu1 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2.unpair.2.unpair.1) :=
    primrec_unpairL.comp pr3
  have pu2 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2.unpair.2.unpair.2) :=
    primrec_unpairR.comp pr3
  have h1 := primrec_desigCheck.comp (Primrec.pair (Primrec.pair pa pya) ppref)
  have h2 := primrec_markerCheck_comp (.const n) pa pws pu1 pu2 ppref
  have h3 := primrec_listMemBool.comp (Primrec.pair px pws)
  exact (primrec_and (primrec_and h1 h2) h3).of_eq fun _ => rfl

private theorem primrec_desigSearchTag3A (n : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × List ℕ => desigSearchTag3A n q.1.1 q.1.2 q.2) := by
  let T := (ℕ × ℕ) × List ℕ
  have pL : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
  have pR1 : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
  have ppref : Primrec (fun q : T => q.2) := Primrec.snd
  have pa : Primrec (fun q : T => q.1.1.unpair.1.unpair.1) :=
    primrec_unpairL.comp (primrec_unpairL.comp pL)
  have pb : Primrec (fun q : T => q.1.1.unpair.1.unpair.2) :=
    primrec_unpairR.comp (primrec_unpairL.comp pL)
  have pya : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.1.1.unpair.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp (primrec_unpairR.comp pL))
  have pyb : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.1.1.unpair.2.unpair.2) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp (primrec_unpairR.comp pL))
  have pps : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.1.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pR1)
  have py : Primrec (fun q : T => q.1.2.unpair.2) := primrec_unpairR.comp pR1
  exact primrec_and (primrec_and (primrec_and (primrec_and
    (primrec_decide_ne pa pb)
    (primrec_desigCheck.comp (Primrec.pair (Primrec.pair pa pya) ppref)))
    (primrec_desigCheck.comp (Primrec.pair (Primrec.pair pb pyb) ppref)))
    ((primrec_pathCheck n).comp (Primrec.pair (Primrec.pair (Primrec.pair pa pb) pps) ppref)))
    (primrec_listMemBool.comp (Primrec.pair py pps))

private theorem primrec_desigSearchTag3B (n : ℕ) :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => desigSearchTag3B n q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let T := ((ℕ × ℕ) × ℕ) × List ℕ
  have px : Primrec (fun q : T => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have py : Primrec (fun q : T => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pR2 : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
  have ppref : Primrec (fun q : T => q.2) := Primrec.snd
  have pws : Primrec (fun q : T => Denumerable.ofNat (List ℕ) q.1.2.unpair.1) :=
    (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pR2)
  have pr := primrec_unpairR.comp pR2
  have pu1 : Primrec (fun q : T => q.1.2.unpair.2.unpair.1.unpair.1) :=
    primrec_unpairL.comp (primrec_unpairL.comp pr)
  have pu2 : Primrec (fun q : T => q.1.2.unpair.2.unpair.1.unpair.2) :=
    primrec_unpairR.comp (primrec_unpairL.comp pr)
  have pisN2 : Primrec (fun q : T => q.1.2.unpair.2.unpair.2) := primrec_unpairR.comp pr
  have pm : Primrec (fun q : T =>
      if q.1.2.unpair.2.unpair.2 % 2 = 0 then n + 1 else n + 2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp pisN2 (.const 2)) (.const 0))
      (.const (n + 1)) (.const (n + 2))
  exact primrec_and (primrec_markerCheck_comp pm py pws pu1 pu2 ppref)
    (primrec_listMemBool.comp (Primrec.pair px pws))

private theorem primrec_desigSearchTag3 (n : ℕ) :
    Primrec (fun q : ℕ × ℕ × List ℕ => desigSearchTag3 n q.1 q.2.1 q.2.2) := by
  let T := ℕ × ℕ × List ℕ
  have px : Primrec (fun q : T => q.1) := Primrec.fst
  have pp : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have ppref : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have pL : Primrec (fun q : T => q.2.1.unpair.1) := primrec_unpairL.comp pp
  have pR : Primrec (fun q : T => q.2.1.unpair.2) := primrec_unpairR.comp pp
  have pR1 : Primrec (fun q : T => q.2.1.unpair.2.unpair.1) := primrec_unpairL.comp pR
  have pR2 : Primrec (fun q : T => q.2.1.unpair.2.unpair.2) := primrec_unpairR.comp pR
  have py : Primrec (fun q : T => q.2.1.unpair.2.unpair.1.unpair.2) := primrec_unpairR.comp pR1
  have hA := (primrec_desigSearchTag3A n).comp (Primrec.pair (Primrec.pair pL pR1) ppref)
  have hB := (primrec_desigSearchTag3B n).comp
    (Primrec.pair (Primrec.pair (Primrec.pair px py) pR2) ppref)
  exact (primrec_and hA hB).of_eq fun q => by
    rw [desigSearchTag3]

private theorem primrec_desigSearchCheck (n : ℕ) :
    Primrec (fun q : ℕ × ℕ × List ℕ => desigSearchCheck n q.1 q.2.1 q.2.2) := by
  let T := ℕ × ℕ × List ℕ
  have px : Primrec (fun q : T => q.1) := Primrec.fst
  have pc : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have ppref : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have ptag : Primrec (fun q : T => q.2.1 % 4) := Primrec.nat_mod.comp pc (.const 4)
  have pp : Primrec (fun q : T => q.2.1 / 4) := Primrec.nat_div.comp pc (.const 4)
  have parg : Primrec (fun q : T => (q.1, q.2.1 / 4, q.2.2)) :=
    Primrec.pair px (Primrec.pair pp ppref)
  have h0 := primrec_desigCheck.comp
    (Primrec.pair (Primrec.pair px ((Primrec.ofNat (List ℕ)).comp pp)) ppref)
  have h1 := (primrec_desigSearchTag1 n).comp parg
  have h2 := (primrec_desigSearchTag2 n).comp parg
  have h3 := (primrec_desigSearchTag3 n).comp parg
  exact Primrec.ite (Primrec.eq.comp ptag (.const 0)) h0
    (Primrec.ite (Primrec.eq.comp ptag (.const 1)) h1
      (Primrec.ite (Primrec.eq.comp ptag (.const 2)) h2 h3))

/-- Characteristic function of `isDesig` is a Turing operator on `cfIsoDiagSet n hn`. -/
theorem isTuringOpOn_isDesig (n : ℕ) (hn : 4 ≤ n) :
    IsTuringOpOn (cfIsoDiagSet n hn) (fun O x =>
      let _ := Classical.dec
      if isDesig (ofAtomicDiag (L := Language.graph) O) x then 1 else 0) := by
  have hsound : ∀ O ∈ cfIsoDiagSet n hn, ∀ x code,
      desigSearchCheck n x code ((List.range (desigSearchBound n x code)).map O) = true →
      (code % 4 = 0 → isDesig (ofAtomicDiag (L := Language.graph) O) x) ∧
      (code % 4 ≠ 0 → isNonDesig (ofAtomicDiag (L := Language.graph) O) n x) := by
    intro O hO x code hchk
    have hd : IsSimpleGraph (ofAtomicDiag (L := Language.graph) O) :=
      isSimpleGraph_of_mem_cfIsoDiagSet hO
    have hO_eq : O = atomicDiag (ofAtomicDiag (L := Language.graph) O) := by
      obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
      rw [ofAtomicDiag_atomicDiag]
    rw [hO_eq] at hchk
    let d := ofAtomicDiag (L := Language.graph) O
    dsimp only [desigSearchCheck, desigSearchTag1, desigSearchTag2, desigSearchTag3,
      desigSearchTag3A, desigSearchTag3B, desigSearchBound] at hchk
    by_cases h0 : code % 4 = 0
    · simp only [h0, ↓reduceIte] at hchk
      refine ⟨fun _ => ?_, fun h => absurd h0 h⟩
      exact ⟨Denumerable.ofNat (List ℕ) (code / 4),
        (desigCheck_eq_true_iff hd le_rfl).mp hchk⟩
    · refine ⟨fun h => absurd h h0, fun _ => ?_⟩
      by_cases h1 : code % 4 = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          listMemBool_eq_true_iff] at hchk
        obtain ⟨⟨⟨⟨hne, hda⟩, hdb⟩, hp⟩, hx⟩ := hchk
        exact .inl ⟨_, _, _, hne,
          ⟨_, (desigCheck_eq_true_iff hd (le_max_left _ _)).mp hda⟩,
          ⟨_, (desigCheck_eq_true_iff hd ((le_max_left _ _).trans (le_max_right _ _))).mp hdb⟩,
          (pathCheck_eq_true_iff hd hn ((le_max_right _ _).trans (le_max_right _ _))).mp hp, hx⟩
      · by_cases h2 : code % 4 = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
            Bool.and_eq_true, listMemBool_eq_true_iff] at hchk
          obtain ⟨⟨hda, hm⟩, hx⟩ := hchk
          have hm' := (markerCheck_eq_true_iff hd hn (le_max_right _ _)).mp hm
          exact .inr (.inl ⟨_, _, ⟨_, (desigCheck_eq_true_iff hd (le_max_left _ _)).mp hda⟩,
            ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2.1,
              _, _, hm'.2.2.2.2.2.2⟩, hx⟩)
        · simp only [h0, h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            listMemBool_eq_true_iff] at hchk
          obtain ⟨⟨⟨⟨⟨hne, hda⟩, hdb⟩, hp⟩, hy⟩, ⟨hm, hx⟩⟩ := hchk
          refine .inr (.inr ⟨_, _, _, _, _, hne,
            ⟨_, (desigCheck_eq_true_iff hd (le_max_left _ _)).mp hda⟩,
            ⟨_, (desigCheck_eq_true_iff hd ((le_max_left _ _).trans (le_max_right _ _))).mp hdb⟩,
            (pathCheck_eq_true_iff hd hn ((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).mp hp, hy, ?_, hx⟩)
          split_ifs at hm with hev
          · have hm' := (markerCheck_eq_true_iff hd (by omega)
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).mp hm
            exact .inl ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2.1,
              _, _, hm'.2.2.2.2.2.2⟩
          · have hm' := (markerCheck_eq_true_iff hd (by omega)
              ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).mp hm
            exact .inr ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2.1,
              _, _, hm'.2.2.2.2.2.2⟩
  have htot : ∀ O ∈ cfIsoDiagSet n hn, ∀ x,
      ∃ code, desigSearchCheck n x code
        ((List.range (desigSearchBound n x code)).map O) = true := by
    intro O hO x
    obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
    let d := π • cfGraphConfig n hn c
    have hd : IsSimpleGraph d := (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)
    by_cases hdes : isDesig d x
    · obtain ⟨ys, hys⟩ := hdes
      refine ⟨4 * Encodable.encode ys, ?_⟩
      dsimp only [desigSearchCheck, desigSearchBound]
      have hm0 : (4 * Encodable.encode ys) % 4 = 0 := by omega
      have hdiv : (4 * Encodable.encode ys) / 4 = Encodable.encode ys := by omega
      simp only [hm0, hdiv, ↓reduceIte, Denumerable.ofNat_encode]
      exact (desigCheck_eq_true_iff hd le_rfl).mpr hys
    · have hnd : isNonDesig d n x := by
        have h1 : ¬ isDesig (cfGraphConfig n hn c) (π⁻¹ x) := fun h =>
          hdes (by simpa [d] using (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl
            (π⁻¹ x)).mp h)
        have h2 := (isNonDesig_cfGraphConfig_iff n hn c (π⁻¹ x)).mpr h1
        simpa [d] using (isNonDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n
          (π⁻¹ x)).mp h2
      rcases hnd with ⟨a, b, ps, hne, ⟨ya, hya⟩, ⟨yb, hyb⟩, hp, hx⟩ |
        ⟨a, ws, ⟨ya, hya⟩, ⟨hl, hndw, h1, h2, h3, h4, u₁, u₂, hu⟩, hx⟩ |
        ⟨a, b, ps, y, ws, hne, ⟨ya, hya⟩, ⟨yb, hyb⟩, hp, hy, hw, hx⟩
      · let payload := Nat.pair a (Nat.pair b (Nat.pair (Encodable.encode ya)
          (Nat.pair (Encodable.encode yb) (Encodable.encode ps))))
        refine ⟨4 * payload + 1, ?_⟩
        dsimp only [desigSearchCheck, desigSearchTag1, desigSearchBound]
        have hm : (4 * payload + 1) % 4 = 1 := by omega
        have hd4 : (4 * payload + 1) / 4 = payload := by omega
        simp only [hm, hd4, Nat.one_ne_zero, ↓reduceIte, payload, Nat.unpair_pair,
          Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_eq, listMemBool_eq_true_iff]
        exact ⟨⟨⟨⟨hne, (desigCheck_eq_true_iff hd (le_max_left _ _)).mpr hya⟩,
          (desigCheck_eq_true_iff hd ((le_max_left _ _).trans (le_max_right _ _))).mpr hyb⟩,
          (pathCheck_eq_true_iff hd hn ((le_max_right _ _).trans (le_max_right _ _))).mpr hp⟩, hx⟩
      · let payload := Nat.pair a (Nat.pair (Encodable.encode ya)
          (Nat.pair (Encodable.encode ws) (Nat.pair u₁ u₂)))
        refine ⟨4 * payload + 2, ?_⟩
        dsimp only [desigSearchCheck, desigSearchTag2, desigSearchBound]
        have hm : (4 * payload + 2) % 4 = 2 := by omega
        have hd4 : (4 * payload + 2) / 4 = payload := by omega
        simp only [hm, hd4, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
          payload, Nat.unpair_pair, Denumerable.ofNat_encode, Bool.and_eq_true,
          listMemBool_eq_true_iff]
        exact ⟨⟨(desigCheck_eq_true_iff hd (le_max_left _ _)).mpr hya,
          (markerCheck_eq_true_iff hd hn (le_max_right _ _)).mpr ⟨hl, hndw, h1, h2, h3, h4, hu⟩⟩,
          hx⟩
      · rcases hw with ⟨hl, hndw, h1, h2, h3, h4, u₁, u₂, hu⟩ |
          ⟨hl, hndw, h1, h2, h3, h4, u₁, u₂, hu⟩
        · let pL := Nat.pair (Nat.pair a b) (Nat.pair (Encodable.encode ya) (Encodable.encode yb))
          let pR := Nat.pair (Nat.pair (Encodable.encode ps) y)
            (Nat.pair (Encodable.encode ws) (Nat.pair (Nat.pair u₁ u₂) 0))
          let payload := Nat.pair pL pR
          refine ⟨4 * payload + 3, ?_⟩
          dsimp only [desigSearchCheck, desigSearchTag3, desigSearchTag3A, desigSearchTag3B,
            desigSearchBound]
          have hm : (4 * payload + 3) % 4 = 3 := by omega
          have hd4 : (4 * payload + 3) / 4 = payload := by omega
          simp only [hm, hd4, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, payload, pL, pR, Nat.unpair_pair,
            Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_eq, listMemBool_eq_true_iff,
            Nat.zero_mod]
          exact ⟨⟨⟨⟨⟨hne, (desigCheck_eq_true_iff hd (le_max_left _ _)).mpr hya⟩,
            (desigCheck_eq_true_iff hd ((le_max_left _ _).trans (le_max_right _ _))).mpr hyb⟩,
            (pathCheck_eq_true_iff hd hn ((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).mpr hp⟩, hy⟩,
            ⟨(markerCheck_eq_true_iff hd (by omega) ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).mpr ⟨hl, hndw, h1, h2, h3, h4, hu⟩,
            hx⟩⟩
        · let pL := Nat.pair (Nat.pair a b) (Nat.pair (Encodable.encode ya) (Encodable.encode yb))
          let pR := Nat.pair (Nat.pair (Encodable.encode ps) y)
            (Nat.pair (Encodable.encode ws) (Nat.pair (Nat.pair u₁ u₂) 1))
          let payload := Nat.pair pL pR
          refine ⟨4 * payload + 3, ?_⟩
          dsimp only [desigSearchCheck, desigSearchTag3, desigSearchTag3A, desigSearchTag3B,
            desigSearchBound]
          have hm : (4 * payload + 3) % 4 = 3 := by omega
          have hd4 : (4 * payload + 3) / 4 = payload := by omega
          simp only [hm, hd4, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, payload, pL, pR, Nat.unpair_pair,
            Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_eq, listMemBool_eq_true_iff,
            Nat.one_mod, Nat.one_ne_zero]
          exact ⟨⟨⟨⟨⟨hne, (desigCheck_eq_true_iff hd (le_max_left _ _)).mpr hya⟩,
            (desigCheck_eq_true_iff hd ((le_max_left _ _).trans (le_max_right _ _))).mpr hyb⟩,
            (pathCheck_eq_true_iff hd hn ((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).mpr hp⟩, hy⟩,
            ⟨(markerCheck_eq_true_iff hd (by omega) ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))).mpr ⟨hl, hndw, h1, h2, h3, h4, hu⟩,
            hx⟩⟩
  have hfind := IsTuringOpOn.of_prefix_rfind (primrec_desigSearchBound n).to_comp
    (primrec_desigSearchCheck n).to_comp htot
  have hpost : Computable (fun code : ℕ => if code % 4 = 0 then 1 else 0) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 4)) (.const 0))
      (.const 1) (.const 0)).to_comp
  refine (hfind.postcomp_computable hpost).congr fun O hO x => ?_
  have hex := htot O hO x
  dsimp only
  simp only [hex, ↓reduceDIte]
  have hspec := hsound O hO x _ (@Nat.find_spec _ (fun a => Classical.dec _) hex)
  obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
  split_ifs with hm0 hdes hdes
  · rfl
  · exact absurd (hspec.1 hm0) hdes
  · have hnd := hspec.2 hm0
    rw [ofAtomicDiag_atomicDiag] at hnd hdes
    have h1 := (isNonDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n (π⁻¹ x)).mpr
      (by simpa using hnd)
    have h2 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ x)).mpr
      (by simpa using hdes)
    exact absurd h2 ((isNonDesig_cfGraphConfig_iff n hn c (π⁻¹ x)).mp h1)
  · rfl

/-- Counting designated vertices below `u` is a Turing operator on `cfIsoDiagSet n hn`. -/
theorem isTuringOpOn_cfDomCount (n : ℕ) (hn : 4 ≤ n) :
    let _ := Classical.dec
    IsTuringOpOn (cfIsoDiagSet n hn) (fun O u =>
      Nat.count (isDesig (ofAtomicDiag (L := Language.graph) O)) u) := by
  let _ := Classical.dec
  let sumPrefix : List ℕ → ℕ := fun l => l.foldl (· + ·) 0
  have hsum_prim : Primrec sumPrefix := by
    have h := Primrec.list_foldl Primrec.id (.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact h.of_eq fun _ => rfl
  have hcnt : IsTuringOp (fun f u => ((List.range u).map f).foldl (· + ·) 0) :=
    IsTuringOp.of_prefix Computable.id (hsum_prim.comp Primrec.snd).to_comp
  refine (hcnt.toOn.comp (isTuringOpOn_isDesig n hn) (Set.mapsTo_image _ _)).congr
    fun O _ u => ?_
  dsimp only [Function.comp_apply]
  induction u with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, Nat.count_succ]

/-- Enumerating the `v`-th designated vertex is a Turing operator on `cfIsoDiagSet n hn`. -/
theorem isTuringOpOn_cfDomNth (n : ℕ) (hn : 4 ≤ n) :
    IsTuringOpOn (cfIsoDiagSet n hn) (fun O v =>
      Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v) := by
  have hjoin := (isTuringOpOn_isDesig n hn).join2 (isTuringOpOn_cfDomCount n hn)
  let Φ : (ℕ → ℕ) → ℕ → ℕ := fun O p =>
    let v := p.unpair.1; let u := p.unpair.2
    if O (2 * u) ≠ 0 ∧ O (2 * u + 1) = v then 0 else 1
  have hΦ : IsTuringOp Φ := by
    let B : ℕ → ℕ := fun p => 2 * p.unpair.2 + 2
    let g : ℕ × List ℕ → ℕ := fun q =>
      let v := q.1.unpair.1; let u := q.1.unpair.2
      if q.2.getD (2 * u) 0 ≠ 0 ∧ q.2.getD (2 * u + 1) 0 = v then 0 else 1
    have hB : Computable B :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_unpairR) (.const 2)).to_comp
    have hg : Computable g := by
      let pfst : Primrec (fun q : ℕ × List ℕ => q.1) := Primrec.fst
      let pv := primrec_unpairL.comp pfst
      let pu := primrec_unpairR.comp pfst
      let pp : Primrec (fun q : ℕ × List ℕ => q.2) := Primrec.snd
      have h1 : PrimrecPred (fun q : ℕ × List ℕ => q.2.getD (2 * q.1.unpair.2) 0 ≠ 0) :=
        PrimrecPred.not (Primrec.eq.comp
          (primrec_getD.comp (Primrec.pair pp (Primrec.nat_mul.comp (.const 2) pu))) (.const 0))
      have h2 : PrimrecPred (fun q : ℕ × List ℕ =>
          q.2.getD (2 * q.1.unpair.2 + 1) 0 = q.1.unpair.1) :=
        Primrec.eq.comp (primrec_getD.comp (Primrec.pair pp
          (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) pu)))) pv
      exact (Primrec.ite (PrimrecPred.and h1 h2) (.const 0) (.const 1)).to_comp
    refine (IsTuringOp.of_prefix hB hg).congr fun O p => ?_
    have hlt0 : 2 * p.unpair.2 < (List.range (B p)).length := by
      rw [List.length_range]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
    have hlt1 : 2 * p.unpair.2 + 1 < (List.range (B p)).length := by
      rw [List.length_range]; exact Nat.lt_succ_self _
    dsimp only [g, Φ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1,
      List.getElem_range, Option.map_some, Option.getD_some]
  classical
  let S2 := (fun O => join2
    (fun x => if isDesig (ofAtomicDiag (L := Language.graph) O) x then 1 else 0)
    (fun u => Nat.count (isDesig (ofAtomicDiag (L := Language.graph) O)) u)) '' cfIsoDiagSet n hn
  have htot : ∀ Q ∈ S2, ∀ v, ∃ u, Φ Q (Nat.pair v u) = 0 := by
    rintro _ ⟨O, hO, rfl⟩ v
    have hinf := infinite_isDesig_of_mem_cfIsoDiagSet hO
    refine ⟨Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v, ?_⟩
    dsimp only [Φ]
    simp only [Nat.unpair_pair, join2_even, join2_odd,
      Nat.nth_mem_of_infinite hinf v, ↓reduceIte, Nat.count_nth_of_infinite hinf v,
      ne_eq, one_ne_zero, not_false_eq_true, and_self]
  refine ((hΦ.toOn.rfind htot).comp hjoin (Set.mapsTo_image _ _)).congr fun O hO v => ?_
  have hQ : join2 (fun x => if isDesig (ofAtomicDiag (L := Language.graph) O) x then 1 else 0)
      (fun u => Nat.count (isDesig (ofAtomicDiag (L := Language.graph) O)) u) ∈ S2 :=
    ⟨O, hO, rfl⟩
  have hex := htot _ hQ v
  dsimp only [Function.comp_apply]
  simp only [hex, ↓reduceDIte]
  rw [@Nat.find_eq_iff _ _ (fun _ => Classical.dec _)]
  have hinf := infinite_isDesig_of_mem_cfIsoDiagSet hO
  refine ⟨?_, fun m hm => ?_⟩
  · dsimp only [Φ]
    simp only [Nat.unpair_pair, join2_even, join2_odd,
      Nat.nth_mem_of_infinite hinf v, ↓reduceIte, Nat.count_nth_of_infinite hinf v,
      ne_eq, one_ne_zero, not_false_eq_true, and_self]
  · dsimp only [Φ]
    simp only [Nat.unpair_pair, join2_even, join2_odd]
    by_cases h1 : isDesig (ofAtomicDiag (L := Language.graph) O) m
    · simp only [h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_and]
      have hne : Nat.count (isDesig (ofAtomicDiag (L := Language.graph) O)) m ≠ v := by
        intro heq
        have hmeq : m = Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v :=
          (Nat.nth_count h1).symm.trans (congrArg _ heq)
        omega
      simp [hne]
    · simp [h1]

end CycleFreeOperators

end Papers.arxiv_2512_09832
