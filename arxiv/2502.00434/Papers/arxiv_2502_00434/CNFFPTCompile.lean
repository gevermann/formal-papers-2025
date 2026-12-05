module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.GateSeq
public import Papers.arxiv_2502_00434.ModelCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CNF FPT Compilation to d-SDNNF (Bova–Capelli–Mengel–Slivovsky)

Formalization of `\label{theorem:cnf_fpt_compile}` from Section 3 of Alexis de Colnet, Stefan
Szeider, and Tianwei Zhang, *"Compilation and Fast Model Counting beyond CNF"*
(`arXiv:2502.00434`), proving that every finite CNF formula `F` over a nonempty variable set `V`
with incidence treewidth at most `k` compiles into an equivalent d-SDNNF circuit `D` over a full
vtree `τ` with `D.numGates ≤ 2 ^ (3 * k + 7) * (Fintype.card V + Fintype.card I)`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 2. CNF FPT Compilation (`\label{theorem:cnf_fpt_compile}`) -/

section CNFFPTCompile

variable {V I J : Type*}

/-- Combine a bag assignment `α : bagVars X t → Bool` with a global assignment `γ : V → Bool`,
using `α` on `bagVars X t` and `γ` outside. -/
private noncomputable def combineAssign [Fintype V] (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (γ : V → Bool) (v : V) : Bool := by
  classical
  exact if h : v ∈ bagVars X t then α ⟨v, h⟩ else γ v

/-- Clause `C` has a literal on a variable in `U` satisfied by `γ`. -/
private def clauseSatOn (C : BoolClause V) (U : Finset V) (γ : V → Bool) : Prop :=
  ∃ ℓ ∈ C, ℓ.var ∈ U ∧ ℓ.eval γ = true

private instance instDecidableClauseSatOn [DecidableEq V] (C : BoolClause V) (U : Finset V)
    (γ : V → Bool) : Decidable (clauseSatOn C U γ) :=
  inferInstanceAs (Decidable (∃ ℓ ∈ C, ℓ.var ∈ U ∧ ℓ.eval γ = true))

/-- Semantic DP function at nice-TD node `t` for CNF formula `F`, bag assignment `α`, and
active-clause satisfaction subset `S ⊆ bagCons X t`. -/
private def cnfNodeProp [Fintype V] [Fintype I] (F : CNFFormula V I)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (S : {S : Finset I // S ⊆ bagCons X t}) (γ : V → Bool) : Prop :=
  (∀ c ∈ forgottenCons hT r X t, (F.clauses c).evalClause (combineAssign X t α γ) = true) ∧
  (∀ c ∈ bagCons X t, c ∈ S.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t) γ)

private lemma cnfNodeProp_empty_vars [Fintype V] [Fintype I] [DecidableEq V] (F : CNFFormula V I)
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t : J} (hempty : forgottenVars hTD.isTree r X t = ∅)
    (α : bagVars X t → Bool) (S : {S : Finset I // S ⊆ bagCons X t}) (γ : V → Bool) :
    cnfNodeProp F hTD.isTree r X t α S γ ↔
      (S.1 = ∅ ∧ ∀ c ∈ forgottenCons hTD.isTree r X t,
        (F.clauses c).evalClause (fun v ↦ if h : v ∈ bagVars X t then α ⟨v, h⟩ else false) =
          true) := by
  have hsub : ∀ c ∈ forgottenCons hTD.isTree r X t, (F.clauses c).clauseVars ⊆ bagVars X t := by
    intro c hc v hv
    have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F.toConstraintSystem
      (F.incidenceGraph_eq_toConstraintSystem ▸ hTD) hc hv
    rw [← bagVars_union_forgottenVars hTD.isTree r X t, hempty, Finset.union_empty] at hsc
    exact hsc
  constructor
  · rintro ⟨hfc, hbc⟩
    refine ⟨?_, fun c hc ↦ ?_⟩
    · ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hcS
      obtain ⟨ℓ, _, hℓU, _⟩ := (hbc c (S.2 hcS)).mp hcS
      simp [hempty] at hℓU
    · rw [BoolClause.evalClause_congr (F.clauses c) fun v hv ↦ ?_]
      · exact hfc c hc
      · simp [combineAssign, hsub c hc hv]
  · rintro ⟨hS0, hfc⟩
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rw [BoolClause.evalClause_congr (F.clauses c) fun v hv ↦ ?_]
      · exact hfc c hc
      · simp [combineAssign, hsub c hc hv]
    · simp [hS0, clauseSatOn, hempty]

private lemma card_subtype_subset_finset {α : Type*} (B : Finset α)
    [Fintype {S : Finset α // S ⊆ B}] :
    Fintype.card {S : Finset α // S ⊆ B} = 2 ^ B.card := by
  classical
  have e : {S : Finset α // S ⊆ B} ≃ {S : Finset α // S ∈ B.powerset} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset]

private lemma ncard_sector_lt_of_isChild {T : SimpleGraph J} [Finite J] (hT : T.IsTree)
    {r t t' : J} (hc : hT.IsChild r t t') :
    (hT.sector r t').ncard < (hT.sector r t).ncard :=
  Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ hs ↦ hT.isAncestor_trans hc.isAncestor hs,
       fun heq ↦ hT.notMem_sector_of_isChild hc (heq ▸ hT.self_mem_sector r t)⟩)
    (Set.toFinite _)

private lemma nice_introduce_not_mem_subtree
    {G : SimpleGraph (V ⊕ I)} {T : SimpleGraph J} {X : J → Set (V ⊕ I)}
    (hTD : SimpleGraph.IsTreeDecomposition G T X)
    {r t t' : J} (hc : hTD.isTree.IsChild r t t') {u : V ⊕ I}
    (hnot : u ∉ X t') (hX : X t = insert u (X t')) {s : J} (hs : s ∈ hTD.isTree.sector r t') :
    u ∉ X s := by
  intro hus
  have hpath := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber u)
  have hut : u ∈ X t := hX ▸ Set.mem_insert u (X t')
  have hmem : t' ∈ (hTD.isTree.uniquePath s t).support :=
    mem_uniquePath_of_mem_sector_notMem_sector hTD.isTree hs
      (hTD.isTree.notMem_sector_of_isChild hc)
  exact hnot (hpath hus hut (hTD.isTree.uniquePath_isPath s t) hmem)

private lemma cnf_forget_var_sem [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (F : CNFFormula V I) {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    {t t' : J} {v : V} (hnot : Sum.inl v ∉ X t) (hX' : X t' = insert (.inl v) (X t))
    (hfv_eq : forgottenVars hT r X t = insert v (forgottenVars hT r X t'))
    (hfc_eq : forgottenCons hT r X t = forgottenCons hT r X t')
    (hbv_eq : bagVars X t' = insert v (bagVars X t))
    (hbc_eq : bagCons X t' = bagCons X t)
    (α : bagVars X t → Bool) (S : {S : Finset I // S ⊆ bagCons X t}) (γ : V → Bool) :
    let extA : Bool → (bagVars X t' → Bool) := fun b w ↦
      if h : w.1 = v then b
      else α ⟨w.1, (Finset.mem_insert.mp (hbv_eq ▸ w.2)).resolve_left h⟩
    let updS : Bool → {S : Finset I // S ⊆ bagCons X t} → {S : Finset I // S ⊆ bagCons X t} :=
      fun b S' ↦
        ⟨S'.1 ∪ (bagCons X t).filter fun c ↦
            ∃ ℓ ∈ F.clauses c, ℓ.var = v ∧ (if ℓ.pos then b else !b) = true,
          Finset.union_subset S'.2 (Finset.filter_subset _ _)⟩
    ((!(γ v) = true ∧ ∃ S' : {S : Finset I // S ⊆ bagCons X t},
        updS false S' = S ∧ cnfNodeProp F hT r X t' (extA false) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩ γ) ∨
     (γ v = true ∧ ∃ S' : {S : Finset I // S ⊆ bagCons X t},
        updS true S' = S ∧ cnfNodeProp F hT r X t' (extA true) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩ γ)) ↔
      cnfNodeProp F hT r X t α S γ := by
  classical
  intro extA updS
  have hcomb : ∀ b, γ v = b → combineAssign X t α γ = combineAssign X t' (extA b) γ := by
    intro b hb; funext w
    by_cases hw : w = v
    · subst hw; simp [combineAssign, hnot, mem_bagVars_iff, hX', extA, hb]
    · by_cases hwb : w ∈ bagVars X t
      · have hwb' : w ∈ bagVars X t' := hbv_eq ▸ Finset.mem_insert_of_mem hwb
        simp [combineAssign, hwb, hwb', extA, hw]
      · have hwb' : w ∉ bagVars X t' := by
          rw [hbv_eq, Finset.mem_insert]; push Not; exact ⟨hw, hwb⟩
        simp [combineAssign, hwb, hwb']
  have hmem_iff : ∀ b, γ v = b → ∀ (S' : {S : Finset I // S ⊆ bagCons X t}) (c : I),
      c ∈ bagCons X t →
      (c ∈ S'.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t') γ) →
      (c ∈ (updS b S').1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t) γ) := by
    intro b hb S' c hc hS'c
    simp only [updS, Finset.mem_union, Finset.mem_filter, hc, true_and, hS'c, hfv_eq, clauseSatOn,
      Finset.mem_insert]
    constructor
    · rintro (⟨ℓ, hℓ, hℓv, he⟩ | ⟨ℓ, hℓ, rfl, he⟩)
      · exact ⟨ℓ, hℓ, .inr hℓv, he⟩
      · refine ⟨ℓ, hℓ, .inl rfl, ?_⟩
        rw [BoolLit.eval_def, hb]; exact he
    · rintro ⟨ℓ, hℓ, rfl | hℓv, he⟩
      · refine .inr ⟨ℓ, hℓ, rfl, ?_⟩
        rw [BoolLit.eval_def, hb] at he; exact he
      · exact .inl ⟨ℓ, hℓ, hℓv, he⟩
  have hupd_iff : ∀ b, γ v = b → ∀ (S' : {S : Finset I // S ⊆ bagCons X t}),
      (∀ c ∈ bagCons X t, c ∈ S'.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t') γ) →
      (updS b S' = S ↔
        ∀ c ∈ bagCons X t, c ∈ S.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t) γ) := by
    intro b hb S' hS'
    constructor
    · rintro rfl c hc; exact hmem_iff b hb S' c hc (hS' c hc)
    · intro hS
      apply Subtype.ext; ext c
      by_cases hc : c ∈ bagCons X t
      · exact (hmem_iff b hb S' c hc (hS' c hc)).trans (hS c hc).symm
      · exact iff_of_false (fun hm ↦ hc ((updS b S').2 hm)) (fun hm ↦ hc (S.2 hm))
  have hbranch : ∀ b, γ v = b →
      ((∃ S' : {S : Finset I // S ⊆ bagCons X t},
          updS b S' = S ∧ cnfNodeProp F hT r X t' (extA b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩ γ) ↔
        cnfNodeProp F hT r X t α S γ) := by
    intro b hb
    constructor
    · rintro ⟨S', hupd, hfc', hbc'⟩
      have hS' : ∀ c ∈ bagCons X t,
          c ∈ S'.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t') γ :=
        fun c hc ↦ hbc' c (hbc_eq ▸ hc)
      exact ⟨fun c hc ↦ (hcomb b hb) ▸ hfc' c (hfc_eq ▸ hc), (hupd_iff b hb S' hS').mp hupd⟩
    · rintro ⟨hfc, hbc⟩
      let S' : {S : Finset I // S ⊆ bagCons X t} :=
        ⟨(bagCons X t).filter fun c ↦ clauseSatOn (F.clauses c) (forgottenVars hT r X t') γ,
          Finset.filter_subset _ _⟩
      have hS' : ∀ c ∈ bagCons X t,
          c ∈ S'.1 ↔ clauseSatOn (F.clauses c) (forgottenVars hT r X t') γ :=
        fun c hc ↦ by simp [S', hc]
      exact ⟨S', (hupd_iff b hb S' hS').mpr hbc,
        fun c hc ↦ (hcomb b hb).symm ▸ hfc c (hfc_eq.symm ▸ hc),
        fun c hc ↦ hS' c (hbc_eq.symm ▸ hc)⟩
  cases hγ : γ v
  · simp [hbranch false hγ]
  · simp [hbranch true hγ]

private lemma cnf_nice_compile_forget_var_ind [Fintype V] [Fintype I] [DecidableEq V]
    (F : CNFFormula V I) {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    {t t' : J} {k : ℕ} {v : V}
    (hnot : Sum.inl v ∉ X t) (hX' : X t' = insert (.inl v) (X t))
    (hfv_eq : forgottenVars hT r X t = insert v (forgottenVars hT r X t'))
    (hfc_eq : forgottenCons hT r X t = forgottenCons hT r X t')
    (hbv_eq : bagVars X t' = insert v (bagVars X t))
    (hbc_eq : bagCons X t' = bagCons X t)
    (hv_not : v ∉ forgottenVars hT r X t')
    (hcard_bag : (bagVars X t).card + (bagCons X t).card ≤ k + 1)
    {τ' : Vtree V} {M' : GateSeq V τ'}
    {out' : (bagVars X t' → Bool) → {S : Finset I // S ⊆ bagCons X t'} → Fin M'.circ.numGates}
    (hτ'val : τ'.IsValid) (hτ'vars : τ'.varSet = (forgottenVars hT r X t' : Set V))
    (hsz' : M'.circ.numGates + 8 * 8 ^ (k + 1) ≤
      2 * (8 * 8 ^ (k + 1)) * (forgottenVars hT r X t').card +
      2 ^ (k + 1) * (forgottenCons hT r X t').card)
    (hlam' : ∀ α S, (M'.lam (out' α S)).1 = [])
    (hev' : ∀ α S γ, M'.eval γ (out' α S) = true ↔ cnfNodeProp F hT r X t' α S γ) :
    let M0 := 8 * 8 ^ (k + 1)
    ∃ (τ : Vtree V) (M : GateSeq V τ)
      (out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Fin M.circ.numGates),
      τ.IsValid ∧
      τ.varSet = (forgottenVars hT r X t : Set V) ∧
      M.circ.numGates + M0 ≤
        2 * M0 * (forgottenVars hT r X t).card +
        2 ^ (k + 1) * (forgottenCons hT r X t).card ∧
      (∀ α S, (M.lam (out α S)).1 = []) ∧
      (∀ α S γ, M.eval γ (out α S) = true ↔ cnfNodeProp F hT r X t α S γ) := by
  classical
  intro M0
  let extA : (bagVars X t → Bool) → Bool → (bagVars X t' → Bool) := fun α b w ↦
    if h : w.1 = v then b
    else α ⟨w.1, (Finset.mem_insert.mp (hbv_eq ▸ w.2)).resolve_left h⟩
  let updS : Bool → {S : Finset I // S ⊆ bagCons X t} → {S : Finset I // S ⊆ bagCons X t} :=
    fun b S ↦
      ⟨S.1 ∪ (bagCons X t).filter fun c ↦
          ∃ ℓ ∈ F.clauses c, ℓ.var = v ∧ (if ℓ.pos then b else !b) = true,
        Finset.union_subset S.2 (Finset.filter_subset _ _)⟩
  let τ : Vtree V := .node (.leaf v) τ'
  have hτval : τ.IsValid := by
    rw [Vtree.isValid_iff, Vtree.vars_node, Vtree.vars_leaf, List.singleton_append,
      List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, hτ'val⟩
    have hv_set : v ∈ τ'.varSet := Vtree.mem_varSet_iff.mpr hmem
    rw [hτ'vars] at hv_set
    exact hv_not hv_set
  have hτvars : τ.varSet = (forgottenVars hT r X t : Set V) := by
    ext w
    rw [Vtree.mem_varSet_iff, Vtree.vars_node, Vtree.vars_leaf, List.mem_append,
      List.mem_singleton, ← Vtree.mem_varSet_iff, hτ'vars, hfv_eq, Finset.coe_insert,
      Set.mem_insert_iff]
  let M₁ := M'.shiftStep (τ₁ := .leaf v) (τ₂ := τ') true
  let pRoot : {p : List Bool // p ∈ τ.ValidPos} := ⟨[], τ.nil_mem_validPos⟩
  let pL : {p : List Bool // p ∈ τ.ValidPos} :=
    ⟨[false], by rw [Vtree.mem_validPos_iff]; simp [τ]⟩
  let pR : {p : List Bool // p ∈ τ.ValidPos} :=
    ⟨[true], by rw [Vtree.mem_validPos_iff]; simp [τ]⟩
  let M₂ := M₁.addGate (.lit v false) pL
    (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h)
  let M₃ := M₂.addGate (.lit v true) pL
    (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h)
  let gLitF : Fin M₃.circ.numGates := ⟨M₁.circ.numGates, by
    simp [M₃, M₂, GateSeq.addGate_numGates]⟩
  let gLitT : Fin M₃.circ.numGates := ⟨M₂.circ.numGates, Nat.lt_succ_self _⟩
  have hM3_sz : M₃.circ.numGates = M'.circ.numGates + 3 := by
    simp [M₃, M₂, M₁, GateSeq.shiftStep_numGates, GateSeq.addGate_numGates]
  have hlift3 : ∀ g : Fin M'.circ.numGates, (M'.lam g).1 = [] →
      ∃ g' : Fin M₃.circ.numGates, M₃.lam g' = pR ∧ ∀ γ, M₃.eval γ g' = M'.eval γ g := by
    intro g hglam
    refine ⟨⟨g.1, by have := g.2; omega⟩, ?_, fun γ ↦ ?_⟩
    · have h1 := M₂.addGate_lam_old (.lit v true) pL
        (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h)
        ⟨g.1, by
          have := g.2; simp [M₂, M₁, GateSeq.shiftStep_numGates,
            GateSeq.addGate_numGates]; omega⟩
      have h2 := M₁.addGate_lam_old (.lit v false) pL
        (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h)
        ⟨g.1, Nat.lt_succ_of_lt g.2⟩
      refine h1.trans (h2.trans ?_)
      exact Subtype.ext (by rw [GateSeq.shiftStep_lam]; simp [pR, hglam])
    · have h1 := M₂.addGate_eval_old (.lit v true) pL
        (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h) γ
        ⟨g.1, by
          have := g.2; simp [M₂, M₁, GateSeq.shiftStep_numGates,
            GateSeq.addGate_numGates]; omega⟩
      have h2 := M₁.addGate_eval_old (.lit v false) pL
        (by simp [pL, Vtree.posVars_def]) (fun _ _ h ↦ by cases h) γ
        ⟨g.1, Nat.lt_succ_of_lt g.2⟩
      exact h1.trans (h2.trans (GateSeq.shiftStep_eval true M' γ g))
  have hlam_gF : M₃.lam gLitF = pL := by
    exact (M₂.addGate_lam_old _ _ _ _ _).trans (M₁.addGate_lam_last ..)
  have hlam_gT : M₃.lam gLitT = pL := M₂.addGate_lam_last ..
  have hev_gF : ∀ γ, M₃.eval γ gLitF = !(γ v) := fun γ ↦
    (M₂.addGate_eval_old _ _ _ _ γ _).trans (by
      simpa using M₁.addGate_eval_last_lit v false pL _ _ γ)
  have hev_gT : ∀ γ, M₃.eval γ gLitT = γ v := fun γ ↦ by
    simpa using M₂.addGate_eval_last_lit v true pL _ _ γ
  let Idx := (bagVars X t → Bool) × {S : Finset I // S ⊆ bagCons X t}
  let xs : List Idx := (Finset.univ : Finset Idx).toList
  let P : Idx → (V → Bool) → Bool := fun x γ ↦
    decide (cnfNodeProp F hT r X t x.1 x.2 γ)
  let B : ℕ := 2 * (2 ^ (bagCons X t).card + 1) + 3
  have hstep : ∀ x ∈ xs, ∀ (N : GateSeq V τ),
      (∀ g : Fin M₃.circ.numGates,
        ∃ g' : Fin N.circ.numGates, N.lam g' = M₃.lam g ∧ ∀ γ, N.eval γ g' = M₃.eval γ g) →
      ∃ (N' : GateSeq V τ) (g : Fin N'.circ.numGates),
        N'.circ.numGates ≤ N.circ.numGates + B ∧
        (N'.lam g).1 = [] ∧
        (∀ h : Fin N.circ.numGates,
          ∃ h' : Fin N'.circ.numGates, N'.lam h' = N.lam h ∧
            ∀ γ, N'.eval γ h' = N.eval γ h) ∧
        (∀ γ, N'.eval γ g = P x γ) := by
    intro x _ N hN
    obtain ⟨α, S⟩ := x
    let liftFromM' : ∀ g : Fin M'.circ.numGates, (M'.lam g).1 = [] →
        Fin N.circ.numGates := fun g hg ↦
      Classical.choose (hN (Classical.choose (hlift3 g hg)))
    have hliftM'_spec : ∀ g hg, N.lam (liftFromM' g hg) = pR ∧
        ∀ γ, N.eval γ (liftFromM' g hg) = M'.eval γ g := fun g hg ↦ by
      have h1 := Classical.choose_spec (hlift3 g hg)
      have h2 := Classical.choose_spec (hN (Classical.choose (hlift3 g hg)))
      exact ⟨h2.1.trans h1.1, fun γ ↦ (h2.2 γ).trans (h1.2 γ)⟩
    let gF := Classical.choose (hN gLitF)
    have hgF := Classical.choose_spec (hN gLitF)
    let gT := Classical.choose (hN gLitT)
    have hgT := Classical.choose_spec (hN gLitT)
    let buildBranch : ∀ (b : Bool) (N₀ : GateSeq V τ),
        (∀ h : Fin N.circ.numGates, ∃ h' : Fin N₀.circ.numGates,
          N₀.lam h' = N.lam h ∧ ∀ γ, N₀.eval γ h' = N.eval γ h) →
        ∃ (N₁ : GateSeq V τ) (gB : Fin N₁.circ.numGates),
          N₁.circ.numGates ≤ N₀.circ.numGates + (2 ^ (bagCons X t).card + 1) ∧
          N₁.lam gB = pR ∧
          (∀ h : Fin N₀.circ.numGates, ∃ h' : Fin N₁.circ.numGates,
            N₁.lam h' = N₀.lam h ∧ ∀ γ, N₁.eval γ h' = N₀.eval γ h) ∧
          (∀ γ, N₁.eval γ gB = true ↔
            ∃ S' : {S : Finset I // S ⊆ bagCons X t},
              updS b S' = S ∧
                cnfNodeProp F hT r X t' (extA α b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩ γ) := by
      intro b N₀ hN₀
      let pre : List {S : Finset I // S ⊆ bagCons X t} :=
        ((Finset.univ : Finset {S : Finset I // S ⊆ bagCons X t}).filter
          fun S' ↦ updS b S' = S).toList
      let gs : List (Fin N₀.circ.numGates) := pre.map fun S' ↦
        Classical.choose (hN₀ (liftFromM' (out' (extA α b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩)
          (hlam' _ _)))
      have hgs_len : gs.length ≤ 2 ^ (bagCons X t).card := by
        simp only [gs, List.length_map, pre, Finset.length_toList]
        calc
          ((Finset.univ : Finset {S : Finset I // S ⊆ bagCons X t}).filter
              fun S' ↦ updS b S' = S).card
            ≤ (Finset.univ : Finset {S : Finset I // S ⊆ bagCons X t}).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ (bagCons X t).card := by
              rw [Finset.card_univ, card_subtype_subset_finset]
      have hgs_lam : ∀ g ∈ gs, N₀.lam g = pR := by
        intro g hg
        obtain ⟨S', _, rfl⟩ := List.mem_map.mp hg
        have hs := Classical.choose_spec
          (hN₀ (liftFromM' (out' (extA α b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩) (hlam' _ _)))
        exact hs.1.trans (hliftM'_spec _ (hlam' _ _)).1
      have hgs_disj : gs.Pairwise fun a₁ a₂ ↦ ∀ γ, ¬ (N₀.eval γ a₁ = true ∧
        N₀.eval γ a₂ = true) := by
        have hnd : pre.Nodup := Finset.nodup_toList _
        rw [List.pairwise_map]
        refine hnd.imp_of_mem fun {S₁ S₂} _ _ hne γ ⟨e1, e2⟩ ↦ ?_
        have h1 := (Classical.choose_spec
          (hN₀ (liftFromM' (out' (extA α b) ⟨S₁.1, hbc_eq.symm ▸ S₁.2⟩) (hlam' _ _)))).2 γ
        have h2 := (Classical.choose_spec
          (hN₀ (liftFromM' (out' (extA α b) ⟨S₂.1, hbc_eq.symm ▸ S₂.2⟩) (hlam' _ _)))).2 γ
        rw [h1, (hliftM'_spec _ (hlam' _ _)).2, hev'] at e1
        rw [h2, (hliftM'_spec _ (hlam' _ _)).2, hev'] at e2
        apply hne; apply Subtype.ext; ext c
        by_cases hc : c ∈ bagCons X t
        · exact (e1.2 c (hbc_eq ▸ hc)).trans (e2.2 c (hbc_eq ▸ hc)).symm
        · exact iff_of_false (fun h ↦ hc (S₁.2 h)) (fun h ↦ hc (S₂.2 h))
      obtain ⟨N₁, gB, hszB, hlamB, hliftB, hevB⟩ :=
        N₀.addOrList pR gs hgs_lam hgs_disj
      refine ⟨N₁, gB, by omega, hlamB, hliftB, fun γ ↦ ?_⟩
      rw [hevB]
      constructor
      · rintro ⟨g, hg, he⟩
        obtain ⟨S', hS'm, rfl⟩ := List.mem_map.mp hg
        have hs := (Classical.choose_spec
          (hN₀ (liftFromM' (out' (extA α b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩) (hlam' _ _)))).2 γ
        rw [hs, (hliftM'_spec _ (hlam' _ _)).2, hev'] at he
        exact ⟨S', (Finset.mem_filter.mp (Finset.mem_toList.mp hS'm)).2, he⟩
      · rintro ⟨S', hupd, hprop⟩
        refine ⟨_, List.mem_map.mpr ⟨S', Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupd⟩), rfl⟩, ?_⟩
        have hs := (Classical.choose_spec
          (hN₀ (liftFromM' (out' (extA α b) ⟨S'.1, hbc_eq.symm ▸ S'.2⟩) (hlam' _ _)))).2 γ
        rw [hs, (hliftM'_spec _ (hlam' _ _)).2, hev']
        exact hprop
    obtain ⟨N₁, gBF, hsz1, hlam1, hlift1, hev1⟩ :=
      buildBranch false N (fun h ↦ ⟨h, rfl, fun _ ↦ rfl⟩)
    obtain ⟨gF₁, hgF₁_lam, hgF₁_ev⟩ := hlift1 gF
    let N₂ := N₁.addGate (.and gF₁ gBF) pRoot
      ⟨by simp [τ, pRoot, Vtree.isInternalPos_iff],
       .inl ⟨by rw [hgF₁_lam, hgF.1, hlam_gF]; simp [pRoot, pL],
             by rw [hlam1]; simp [pRoot, pR]⟩⟩
      (fun _ _ h ↦ by cases h)
    let gAndF : Fin N₂.circ.numGates := ⟨N₁.circ.numGates, Nat.lt_succ_self _⟩
    have hlift12 : ∀ h : Fin N.circ.numGates, ∃ h' : Fin N₂.circ.numGates,
        N₂.lam h' = N.lam h ∧ ∀ γ, N₂.eval γ h' = N.eval γ h := fun h ↦ by
      obtain ⟨h₁, hl₁, he₁⟩ := hlift1 h
      exact ⟨⟨h₁.1, Nat.lt_succ_of_lt h₁.2⟩,
        (N₁.addGate_lam_old _ _ _ _ _).trans hl₁,
        fun γ ↦ (N₁.addGate_eval_old _ _ _ _ γ _).trans (he₁ γ)⟩
    obtain ⟨N₃, gBT, hsz3, hlam3, hlift3', hev3⟩ := buildBranch true N₂ hlift12
    obtain ⟨gT₃, hgT₃_lam, hgT₃_ev⟩ := hlift3' (Classical.choose (hlift12 gT))
    obtain ⟨gAndF₃, hgAndF₃_lam, hgAndF₃_ev⟩ := hlift3' gAndF
    let N₄ := N₃.addGate (.and gT₃ gBT) pRoot
      ⟨by simp [τ, pRoot, Vtree.isInternalPos_iff],
       .inl ⟨by
          have hs := Classical.choose_spec (hlift12 gT)
          rw [hgT₃_lam, hs.1, hgT.1, hlam_gT]; simp [pRoot, pL],
             by rw [hlam3]; simp [pRoot, pR]⟩⟩
      (fun _ _ h ↦ by cases h)
    let gAndT : Fin N₄.circ.numGates := ⟨N₃.circ.numGates, Nat.lt_succ_self _⟩
    let gAndF₄ : Fin N₄.circ.numGates := ⟨gAndF₃.1, Nat.lt_succ_of_lt gAndF₃.2⟩
    have hdet_top : ∀ a b, NNFGate.or (V := V) gAndF₄ gAndT = .or a b →
        ∀ γ, ¬ (N₄.eval γ a = true ∧ N₄.eval γ b = true) := by
      intro a b hab γ ⟨ea, eb⟩; cases hab
      rw [N₃.addGate_eval_old, hgAndF₃_ev,
        N₁.addGate_eval_last_and, hgF₁_ev, hgF.2, hev_gF] at ea
      rw [N₃.addGate_eval_last_and, hgT₃_ev,
        (Classical.choose_spec (hlift12 gT)).2, hgT.2, hev_gT] at eb
      cases hγ : γ v <;> simp [hγ] at ea eb
    let N₅ := N₄.addGate (.or gAndF₄ gAndT) pRoot
      ⟨((N₃.addGate_lam_old _ _ _ _ _).trans
          (hgAndF₃_lam.trans (N₁.addGate_lam_last ..))).symm,
       (N₃.addGate_lam_last ..).symm⟩ hdet_top
    refine ⟨N₅, ⟨N₄.circ.numGates, Nat.lt_succ_self _⟩, ?_, ?_, ?_, ?_⟩
    · simp only [N₅, N₄, N₂, GateSeq.addGate_numGates, B] at hsz3 ⊢; omega
    · rw [N₄.addGate_lam_last]
    · intro h
      obtain ⟨h₁, hl₁, he₁⟩ := hlift12 h
      obtain ⟨h₃, hl₃, he₃⟩ := hlift3' h₁
      exact ⟨⟨h₃.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt h₃.2)⟩,
        (N₄.addGate_lam_old _ _ _ _ _).trans
          ((N₃.addGate_lam_old _ _ _ _ _).trans (hl₃.trans hl₁)),
        fun γ ↦ (N₄.addGate_eval_old _ _ _ _ γ _).trans
          ((N₃.addGate_eval_old _ _ _ _ γ _).trans ((he₃ γ).trans (he₁ γ)))⟩
    · intro γ
      refine Bool.eq_iff_iff.mpr ?_
      rw [N₄.addGate_eval_last_or, Bool.or_eq_true,
        N₃.addGate_eval_old, hgAndF₃_ev, N₁.addGate_eval_last_and,
        hgF₁_ev, hgF.2, hev_gF,
        N₃.addGate_eval_last_and, hgT₃_ev, (Classical.choose_spec (hlift12 gT)).2,
        hgT.2, hev_gT, Bool.and_eq_true, Bool.and_eq_true, hev1, hev3]
      simp only [P, decide_eq_true_eq]
      exact cnf_forget_var_sem F hT r X hnot hX' hfv_eq hfc_eq hbv_eq hbc_eq α S γ
  obtain ⟨M_out, out_l, hsz_out, _, hlam_out, hev_out⟩ :=
    GateSeq.buildTable B M₃ xs P hstep
  have hxs_len : xs.length ≤ 2 ^ (k + 1) := by
    simp only [xs, Idx, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hsubcard : Fintype.card {S : Finset I // S ⊆ bagCons X t} = 2 ^ (bagCons X t).card :=
      card_subtype_subset_finset (bagCons X t)
    rw [hsubcard, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hcard_bag
  have hB_le : B ≤ 2 * 2 ^ (k + 1) + 5 := by
    have : (bagCons X t).card ≤ k + 1 := (Nat.le_add_left _ _).trans hcard_bag
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this
    dsimp [B]; omega
  have hadd_le : xs.length * B + 3 ≤ M0 := by
    have hpow : 2 ^ (k + 1) * (2 * 2 ^ (k + 1) + 5) + 3 ≤ 8 * 8 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) * 2 ^ (k + 1) ≤ 8 ^ (k + 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
      have h3 : 2 ^ (k + 1) ≤ 8 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      have h4 : 8 ≤ 8 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.succ_pos k)
      nlinarith
    have := Nat.mul_le_mul hxs_len hB_le
    dsimp [M0]; omega
  have hcard_fv : (forgottenVars hT r X t).card = (forgottenVars hT r X t').card + 1 := by
    rw [hfv_eq, Finset.card_insert_of_notMem hv_not]
  refine ⟨τ, M_out, fun α S ↦ out_l (α, S) (Finset.mem_toList.mpr (Finset.mem_univ _)),
    hτval, hτvars, ?_,
    fun α S ↦ hlam_out (α, S) _,
    fun α S γ ↦ by rw [hev_out (α, S) _ γ]; simp [P]⟩
  rw [hcard_fv, hfc_eq]
  have : M_out.circ.numGates ≤ M'.circ.numGates + M0 := by omega
  calc
    M_out.circ.numGates + M0 ≤ (M'.circ.numGates + M0) + M0 := by omega
    _ ≤ 2 * M0 * (forgottenVars hT r X t').card +
          2 ^ (k + 1) * (forgottenCons hT r X t').card + M0 := Nat.add_le_add_right hsz' M0
    _ ≤ 2 * M0 * ((forgottenVars hT r X t').card + 1) +
          2 ^ (k + 1) * (forgottenCons hT r X t').card := by ring_nf; omega

private lemma cnf_nice_compile_ind [Fintype V] [Fintype I]
    (F : CNFFormula V I) {T : SimpleGraph J} [Finite J] {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    {k : ℕ} (hWidth : F.incidenceGraph.IsTreeDecompositionOfWidthLe T X k) :
    let hT := hNice.isTree
    let M0 := 8 * 8 ^ (k + 1)
    ∀ (t : J), (forgottenVars hT r X t).Nonempty →
      ∃ (τ : Vtree V) (M : GateSeq V τ)
        (out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Fin M.circ.numGates),
        τ.IsValid ∧
        τ.varSet = (forgottenVars hT r X t : Set V) ∧
        M.circ.numGates + M0 ≤
          2 * M0 * (forgottenVars hT r X t).card +
          2 ^ (k + 1) * (forgottenCons hT r X t).card ∧
        (∀ α S, (M.lam (out α S)).1 = []) ∧
        (∀ α S γ, M.eval γ (out α S) = true ↔ cnfNodeProp F hT r X t α S γ) := by
  classical
  intro hT M0 t
  have hTD : F.incidenceGraph.IsTreeDecomposition T X := hNice.isTreeDecomposition
  have hTD_cs : F.toConstraintSystem.incidenceGraph.IsTreeDecomposition T X :=
    F.incidenceGraph_eq_toConstraintSystem ▸ hTD
  have hcard_bag : ∀ s : J, (bagVars X s).card + (bagCons X s).card ≤ k + 1 := fun s ↦
    (card_bagVars_add_bagCons_le X s (hWidth.2 s).1).trans (hWidth.2 s).2
  induction hn : (hT.sector r t).ncard using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    intro hne
    rcases hNice.node_cases t with hleaf | ⟨t', hc_uniq, u, hnot, hX⟩ |
        ⟨t', hc_uniq, u, hnot, hX'⟩ | ⟨t₁, t₂, hne12, hc12, hX₁, hX₂⟩
    · -- Leaf node: `forgottenVars t = ∅`, contradiction with `hne`.
      exfalso
      rcases hne with ⟨v, hv⟩
      obtain ⟨⟨s, hs, hvs⟩, hvt⟩ := mem_forgottenVars_iff.mp hv
      have hst : s = t := by
        have := (hT.sector_eq_insert_biUnion_children r t).subset hs
        simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
        rcases this with rfl | ⟨c, hch, _⟩
        · rfl
        · exact (hleaf.2.1 c hch).elim
      exact hvt (hst ▸ hvs)
    · -- Introduce node `X t = insert u (X t')`.
      have hc : hT.IsChild r t t' := (hc_uniq t').mpr rfl
      have hsec_lt : (hT.sector r t').ncard < m :=
        hn ▸ ncard_sector_lt_of_isChild hT hc
      have hnot_sec : ∀ s ∈ hT.sector r t', u ∉ X s :=
        fun s hs ↦ nice_introduce_not_mem_subtree hTD hc hnot hX hs
      have hfv_eq : forgottenVars hT r X t = forgottenVars hT r X t' := by
        ext v
        simp only [mem_forgottenVars_iff]
        constructor
        · rintro ⟨⟨s, hs, hvs⟩, hvt⟩
          have hst : s ≠ t := fun heq ↦ hvt (heq ▸ hvs)
          have hs' : s ∈ hT.sector r t' := by
            have := (hT.sector_eq_insert_biUnion_children r t).subset hs
            simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
            rcases this with rfl | ⟨c, hch, hsc⟩
            · exact (hst rfl).elim
            · have : c = t' := (hc_uniq c).mp hch; exact this ▸ hsc
          have hvt' : Sum.inl v ∉ X t' := fun h ↦ hvt (hX ▸ Set.mem_insert_of_mem _ h)
          exact ⟨⟨s, hs', hvs⟩, hvt'⟩
        · rintro ⟨⟨s, hs', hvs⟩, hvt'⟩
          have hs : s ∈ hT.sector r t := hT.isAncestor_trans hc.isAncestor hs'
          have hvt : Sum.inl v ∉ X t := by
            rw [hX, Set.mem_insert_iff]; rintro (rfl | h)
            · exact hnot_sec s hs' hvs
            · exact hvt' h
          exact ⟨⟨s, hs, hvs⟩, hvt⟩
      have hfc_eq : forgottenCons hT r X t = forgottenCons hT r X t' := by
        ext c
        simp only [mem_forgottenCons_iff]
        constructor
        · rintro ⟨⟨s, hs, hcs⟩, hct⟩
          have hst : s ≠ t := fun heq ↦ hct (heq ▸ hcs)
          have hs' : s ∈ hT.sector r t' := by
            have := (hT.sector_eq_insert_biUnion_children r t).subset hs
            simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
            rcases this with rfl | ⟨c', hch, hsc⟩
            · exact (hst rfl).elim
            · have : c' = t' := (hc_uniq c').mp hch; exact this ▸ hsc
          have hct' : Sum.inr c ∉ X t' := fun h ↦ hct (hX ▸ Set.mem_insert_of_mem _ h)
          exact ⟨⟨s, hs', hcs⟩, hct'⟩
        · rintro ⟨⟨s, hs', hcs⟩, hct'⟩
          have hs : s ∈ hT.sector r t := hT.isAncestor_trans hc.isAncestor hs'
          have hct : Sum.inr c ∉ X t := by
            rw [hX, Set.mem_insert_iff]; rintro (rfl | h)
            · exact hnot_sec s hs' hcs
            · exact hct' h
          exact ⟨⟨s, hs, hcs⟩, hct⟩
      obtain ⟨τ, M, out', hτval, hτvars, hsz, hlam, hev⟩ :=
        ih _ hsec_lt t' rfl (hfv_eq ▸ hne)
      cases u with
      | inl v =>
        let res : (bagVars X t → Bool) → (bagVars X t' → Bool) := fun α w ↦
          α ⟨w.1, mem_bagVars_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp w.2))⟩
        have hbc_eq : bagCons X t = bagCons X t' := by
          ext c; simp [mem_bagCons_iff, hX]
        let out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Fin M.circ.numGates :=
          fun α S ↦ out' (res α) ⟨S.1, hbc_eq ▸ S.2⟩
        refine ⟨τ, M, out, hτval, hfv_eq.symm ▸ hτvars, hfv_eq.symm ▸ hfc_eq.symm ▸ hsz,
          fun α S ↦ hlam _ _, fun α S γ ↦ ?_⟩
        rw [hev (res α) ⟨S.1, hbc_eq ▸ S.2⟩ γ]
        simp only [cnfNodeProp, hfv_eq, hfc_eq, hbc_eq]
        refine and_congr (forall₂_congr fun c hc ↦ ?_) Iff.rfl
        rw [BoolClause.evalClause_congr (F.clauses c) fun w hw ↦ ?_]
        have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F.toConstraintSystem hTD_cs hc hw
        have hw_ne : w ≠ v := by
          intro hweq; subst hweq
          obtain ⟨s, hs', hws⟩ := mem_subtreeVars_iff.mp hsc
          exact hnot_sec s hs' hws
        by_cases hwb : w ∈ bagVars X t'
        · have hwb' : w ∈ bagVars X t :=
            mem_bagVars_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp hwb))
          simp [combineAssign, hwb, hwb', res]
        · have hwb' : w ∉ bagVars X t := by
            rw [mem_bagVars_iff, hX, Set.mem_insert_iff]
            rintro (he | h)
            · exact hw_ne (Sum.inl.inj he)
            · exact hwb (mem_bagVars_iff.mpr h)
          simp [combineAssign, hwb, hwb']
      | inr c₀ =>
        have hbv_eq : bagVars X t = bagVars X t' := by
          ext v; simp [mem_bagVars_iff, hX]
        have hbc_eq : bagCons X t = insert c₀ (bagCons X t') := by
          ext c; simp [mem_bagCons_iff, hX]
        have hc0_disj : ∀ γ, ¬ clauseSatOn (F.clauses c₀) (forgottenVars hT r X t') γ := by
          rintro γ ⟨ℓ, hℓ, hℓv, _⟩
          have hadj : F.incidenceGraph.Adj (.inl ℓ.var) (.inr c₀) :=
            (F.incidenceGraph_adj_inl_inr ℓ.var c₀).mpr ⟨ℓ, hℓ, rfl⟩
          obtain ⟨s, hs_v, hs_c⟩ := hTD.exists_bag_of_adj hadj
          obtain ⟨hs_sec, _⟩ := mem_sector_ne_of_mem_belowBagSet hTD
            (mem_forgottenVars_iff_belowBagSet.mp hℓv) hs_v
          exact hnot_sec s hs_sec hs_c
        let out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Fin M.circ.numGates :=
          fun α S ↦
            if hc0 : c₀ ∈ S.1 then M.circ.output
            else out' (fun w ↦ α ⟨w.1, hbv_eq.symm ▸ w.2⟩) ⟨S.1, fun x hx ↦ by
              have hx' := hbc_eq ▸ S.2 hx
              exact (Finset.mem_insert.mp hx').resolve_left (fun heq ↦ hc0 (heq ▸ hx))⟩
        refine ⟨τ, M, out, hτval, hfv_eq.symm ▸ hτvars, hfv_eq.symm ▸ hfc_eq.symm ▸ hsz, ?_, ?_⟩
        · intro α S
          by_cases hc0 : c₀ ∈ S.1
          · simp [out, hc0, M.hlam0]
          · simp [out, hc0, hlam]
        · intro α S γ
          by_cases hc0 : c₀ ∈ S.1
          · simp only [out, hc0, ↓reduceDIte, M.eval_output, Bool.false_eq_true, false_iff]
            intro hprop
            exact hc0_disj γ (hfv_eq ▸ (hprop.2 c₀ (hbc_eq ▸ Finset.mem_insert_self ..)).mp hc0)
          · simp only [out, hc0, ↓reduceDIte]
            rw [hev]
            simp only [cnfNodeProp, hfv_eq, hfc_eq]
            have hα_eq : combineAssign X t α γ =
                combineAssign X t' (fun w ↦ α ⟨w.1, hbv_eq.symm ▸ w.2⟩) γ := by
              funext w
              by_cases hw : w ∈ bagVars X t'
              · simp [combineAssign, hw, hbv_eq.symm ▸ hw]
              · simp [combineAssign, hw, hbv_eq.symm ▸ hw]
            rw [hα_eq]
            refine and_congr Iff.rfl ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
            · rw [hbc_eq, Finset.mem_insert] at hc
              rcases hc with rfl | hc'
              · exact ⟨fun hmem ↦ (hc0 hmem).elim, fun hsat ↦ (hc0_disj γ hsat).elim⟩
              · exact h c hc'
            · exact h c (hbc_eq ▸ Finset.mem_insert_of_mem hc)
    · -- Forget node `X t' = insert u (X t)`.
      have hc : hT.IsChild r t t' := (hc_uniq t').mpr rfl
      have hsec_lt : (hT.sector r t').ncard < m :=
        hn ▸ ncard_sector_lt_of_isChild hT hc
      have hnot_above : ∀ s ∉ hT.sector r t', u ∉ X s := by
        intro s hs hus
        by_cases hst : s = t
        · exact hnot (hst ▸ hus)
        · have hs_t : s ∉ hT.sector r t := by
            intro hmem
            have := (hT.sector_eq_insert_biUnion_children r t).subset hmem
            simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
            rcases this with rfl | ⟨c, hch, hsc⟩
            · exact hst rfl
            · exact hs (((hc_uniq c).mp hch) ▸ hsc)
          have hu_t' : u ∈ X t' := hX' ▸ Set.mem_insert u (X t)
          have hpath := hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.preconnected_fiber u)
          have hmem_t : t ∈ (hTD.isTree.uniquePath t' s).support :=
            mem_uniquePath_of_mem_sector_notMem_sector hTD.isTree
              (hTD.isTree.isAncestor_trans hc.isAncestor (hTD.isTree.self_mem_sector r t')) hs_t
          exact hnot (hpath hu_t' hus (hTD.isTree.uniquePath_isPath t' s) hmem_t)
      cases u with
      | inl v =>
        have hfv_eq : forgottenVars hT r X t = insert v (forgottenVars hT r X t') := by
          ext w
          simp only [mem_forgottenVars_iff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨s, hs, hws⟩, hwt⟩
            by_cases hwv : w = v
            · exact .inl hwv
            · refine .inr ⟨⟨s, ?_, hws⟩, ?_⟩
              · have := (hT.sector_eq_insert_biUnion_children r t).subset hs
                simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
                rcases this with rfl | ⟨c, hch, hsc⟩
                · exact (hwt hws).elim
                · have : c = t' := (hc_uniq c).mp hch; exact this ▸ hsc
              · rw [hX', Set.mem_insert_iff]; rintro (he | h)
                · exact hwv (Sum.inl.inj he)
                · exact hwt h
          · rintro (rfl | ⟨⟨s, hs', hws⟩, hwt'⟩)
            · exact ⟨⟨t', hT.isAncestor_trans hc.isAncestor (hT.self_mem_sector r t'),
                hX' ▸ Set.mem_insert _ _⟩, hnot⟩
            · exact ⟨⟨s, hT.isAncestor_trans hc.isAncestor hs', hws⟩,
                fun h ↦ hwt' (hX' ▸ Set.mem_insert_of_mem _ h)⟩
        have hfc_eq : forgottenCons hT r X t = forgottenCons hT r X t' := by
          ext c
          simp only [mem_forgottenCons_iff]
          constructor
          · rintro ⟨⟨s, hs, hcs⟩, hct⟩
            have hs' : s ∈ hT.sector r t' := by
              have := (hT.sector_eq_insert_biUnion_children r t).subset hs
              simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
              rcases this with rfl | ⟨c', hch, hsc⟩
              · exact (hct hcs).elim
              · have : c' = t' := (hc_uniq c').mp hch; exact this ▸ hsc
            exact ⟨⟨s, hs', hcs⟩, fun h ↦ hct (by
              rw [hX', Set.mem_insert_iff] at h; exact h.resolve_left fun he ↦ by cases he)⟩
          · rintro ⟨⟨s, hs', hcs⟩, hct'⟩
            exact ⟨⟨s, hT.isAncestor_trans hc.isAncestor hs', hcs⟩,
              fun h ↦ hct' (hX' ▸ Set.mem_insert_of_mem _ h)⟩
        have hbv_eq : bagVars X t' = insert v (bagVars X t) := by
          ext w; simp [mem_bagVars_iff, hX']
        have hbc_eq : bagCons X t' = bagCons X t := by
          ext c; simp [mem_bagCons_iff, hX']
        have hv_not : v ∉ forgottenVars hT r X t' := by
          intro hv'; exact (mem_forgottenVars_iff.mp hv').2 (hX' ▸ Set.mem_insert _ _)
        by_cases hfv' : (forgottenVars hT r X t').Nonempty
        · obtain ⟨τ', M', out', hτ'val, hτ'vars, hsz', hlam', hev'⟩ :=
            ih _ hsec_lt t' rfl hfv'
          exact cnf_nice_compile_forget_var_ind F hT r X hnot hX' hfv_eq hfc_eq hbv_eq hbc_eq
            hv_not (hcard_bag t) hτ'val hτ'vars hsz' hlam' hev'
        · -- Base case: `forgottenVars t' = ∅`, so `forgottenVars t = {v}` and `τ = .leaf v`!
          have hfv'_empty : forgottenVars hT r X t' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfv'
          let τ : Vtree V := .leaf v
          let pRoot : {p : List Bool // p ∈ τ.ValidPos} := ⟨[], τ.nil_mem_validPos⟩
          let M₀ := GateSeq.base τ
          let M₁ := M₀.addGate (.lit v false) pRoot (by simp [τ, pRoot, Vtree.posVars_def])
            (fun _ _ h ↦ by cases h)
          let M₂ := M₁.addGate (.lit v true) pRoot (by simp [τ, pRoot, Vtree.posVars_def])
            (fun _ _ h ↦ by cases h)
          let gF₂ : Fin M₂.circ.numGates := ⟨M₀.circ.numGates, by
            simp [M₂, M₁, GateSeq.addGate_numGates]⟩
          let gT₂ : Fin M₂.circ.numGates := ⟨M₁.circ.numGates, Nat.lt_succ_self _⟩
          have hdet_lv : ∀ a b, NNFGate.or (V := V) gF₂ gT₂ = .or a b →
              ∀ γ, ¬ (M₂.eval γ a = true ∧ M₂.eval γ b = true) := by
            intro a b hab γ ⟨ea, eb⟩; cases hab
            have ea' := M₁.addGate_eval_old (.lit v true) pRoot
              (by simp [τ, pRoot, Vtree.posVars_def]) (fun _ _ h ↦ by cases h) γ
              ⟨M₀.circ.numGates, Nat.lt_succ_self _⟩
            rw [ea', M₀.addGate_eval_last_lit] at ea
            rw [M₁.addGate_eval_last_lit] at eb
            cases hγ : γ v <;> simp [hγ] at ea eb
          let M₃ := M₂.addGate (.or gF₂ gT₂) pRoot
            ⟨((M₁.addGate_lam_old _ _ _ _ ⟨M₀.circ.numGates, Nat.lt_succ_self _⟩).trans
                (M₀.addGate_lam_last ..)).symm,
             (M₁.addGate_lam_last ..).symm⟩ hdet_lv
          have hM3_sz : M₃.circ.numGates = 4 := by
            simp [M₃, M₂, M₁, M₀, GateSeq.addGate_numGates, GateSeq.base_numGates]
          let g0 : Fin M₃.circ.numGates := ⟨M₀.circ.output.1, by
            have := M₀.circ.output.2
            simp [M₃, M₂, M₁, GateSeq.addGate_numGates]; omega⟩
          let gF : Fin M₃.circ.numGates := ⟨M₀.circ.numGates, by
            simp [M₃, M₂, M₁, GateSeq.addGate_numGates]; omega⟩
          let gT : Fin M₃.circ.numGates := ⟨M₁.circ.numGates, by
            simp [M₃, M₂, GateSeq.addGate_numGates]⟩
          let gOr : Fin M₃.circ.numGates := ⟨M₂.circ.numGates, Nat.lt_succ_self _⟩
          have hlam_g0 : (M₃.lam g0).1 = [] := by
            have h0 : M₃.lam g0 = M₀.lam M₀.circ.output :=
              (M₂.addGate_lam_old _ _ _ _ ⟨M₀.circ.output.1, by
                have := M₀.circ.output.2; simp [M₂, M₁, GateSeq.addGate_numGates]; omega⟩).trans
                ((M₁.addGate_lam_old _ _ _ _ ⟨M₀.circ.output.1, by
                  have := M₀.circ.output.2; simp [M₁, GateSeq.addGate_numGates]⟩).trans
                  (M₀.addGate_lam_old _ _ _ _ M₀.circ.output))
            exact (congrArg Subtype.val h0).trans M₀.hlam0
          have hlam_gF : (M₃.lam gF).1 = [] :=
            congrArg Subtype.val ((M₂.addGate_lam_old _ _ _ _ gF₂).trans
              ((M₁.addGate_lam_old _ _ _ _ ⟨M₀.circ.numGates, Nat.lt_succ_self _⟩).trans
                (M₀.addGate_lam_last ..)))
          have hlam_gT : (M₃.lam gT).1 = [] :=
            congrArg Subtype.val ((M₂.addGate_lam_old _ _ _ _ gT₂).trans (M₁.addGate_lam_last ..))
          have hlam_gOr : (M₃.lam gOr).1 = [] := congrArg Subtype.val (M₂.addGate_lam_last ..)
          have hev_g0 : ∀ γ, M₃.eval γ g0 = false := fun γ ↦
            (M₂.addGate_eval_old _ _ _ _ γ ⟨M₀.circ.output.1, by
              have := M₀.circ.output.2; simp [M₂, M₁, GateSeq.addGate_numGates]; omega⟩).trans
              ((M₁.addGate_eval_old _ _ _ _ γ ⟨M₀.circ.output.1, by
                have := M₀.circ.output.2; simp [M₁, GateSeq.addGate_numGates]⟩).trans
                ((M₀.addGate_eval_old _ _ _ _ γ M₀.circ.output).trans (M₀.eval_output γ)))
          have hev_gF : ∀ γ, M₃.eval γ gF = !(γ v) := fun γ ↦
            (M₂.addGate_eval_old _ _ _ _ γ gF₂).trans
              ((M₁.addGate_eval_old _ _ _ _ γ ⟨M₀.circ.numGates, Nat.lt_succ_self _⟩).trans
                (M₀.addGate_eval_last_lit ..))
          have hev_gT : ∀ γ, M₃.eval γ gT = γ v := fun γ ↦
            (M₂.addGate_eval_old _ _ _ _ γ gT₂).trans (M₁.addGate_eval_last_lit ..)
          have hev_gOr : ∀ γ, M₃.eval γ gOr = true := fun γ ↦ by
            have h1 := M₁.addGate_eval_old (.lit v true) pRoot
              (by simp [τ, pRoot, Vtree.posVars_def]) (fun _ _ h ↦ by cases h) γ
              ⟨M₀.circ.numGates, Nat.lt_succ_self _⟩
            rw [M₂.addGate_eval_last_or, h1, M₀.addGate_eval_last_lit, M₁.addGate_eval_last_lit]
            cases γ v <;> rfl
          let cond : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Bool → Bool :=
            fun α S b ↦ decide (cnfNodeProp F hT r X t α S (fun _ ↦ b))
          let out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} →
            Fin M₃.circ.numGates := fun α S ↦
              match cond α S false, cond α S true with
              | false, false => g0
              | true, false => gF
              | false, true => gT
              | true, true => gOr
          have hfv_card : (forgottenVars hT r X t).card = 1 := by
            rw [hfv_eq, hfv'_empty]; simp
          refine ⟨τ, M₃, out, by rw [Vtree.isValid_iff]; simp [τ], ?_, ?_, ?_, ?_⟩
          · rw [hfv_eq, hfv'_empty]; simp [τ, Vtree.varSet_def]
          · rw [hM3_sz, hfv_card]
            have : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
            dsimp [M0]; omega
          · intro α S
            dsimp [out]
            cases cond α S false <;> cases cond α S true
            exacts [hlam_g0, hlam_gT, hlam_gF, hlam_gOr]
          · intro α S γ
            have hdep : cnfNodeProp F hT r X t α S γ ↔
                cnfNodeProp F hT r X t α S (fun _ ↦ γ v) := by
              have hfv_sing : forgottenVars hT r X t = {v} := by
                rw [hfv_eq, hfv'_empty]; rfl
              simp only [cnfNodeProp, hfv_sing]
              refine and_congr (forall₂_congr fun c hc ↦ ?_) (forall₂_congr fun c _ ↦ ?_)
              · rw [BoolClause.evalClause_congr (F.clauses c) fun w hw ↦ ?_]
                have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F.toConstraintSystem
                  hTD_cs hc hw
                rw [← bagVars_union_forgottenVars hT r X t, hfv_sing] at hsc
                by_cases hwb : w ∈ bagVars X t
                · simp [combineAssign, hwb]
                · have hwv : w = v := Finset.mem_singleton.mp
                    ((Finset.mem_union.mp hsc).resolve_left hwb)
                  subst hwv; simp [combineAssign, hwb]
              · simp only [clauseSatOn, Finset.mem_singleton, BoolLit.eval_def]
                exact iff_congr Iff.rfl (exists_congr fun ℓ ↦ and_congr_right fun _ ↦
                  and_congr_right fun h ↦ by rw [h])
            rw [hdep]
            dsimp only [out]
            cases h0 : cond α S false <;> cases h1 : cond α S true <;> cases hγ : γ v <;>
              (simp only [cond, decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1;
               simp [hev_g0, hev_gF, hev_gT, hev_gOr, hγ, h0, h1])
      | inr c₀ =>
        have hfv_eq : forgottenVars hT r X t = forgottenVars hT r X t' := by
          ext w
          simp only [mem_forgottenVars_iff]
          constructor
          · rintro ⟨⟨s, hs, hws⟩, hwt⟩
            have hs' : s ∈ hT.sector r t' := by
              have := (hT.sector_eq_insert_biUnion_children r t).subset hs
              simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
              rcases this with rfl | ⟨c', hch, hsc⟩
              · exact (hwt hws).elim
              · have : c' = t' := (hc_uniq c').mp hch; exact this ▸ hsc
            exact ⟨⟨s, hs', hws⟩, fun h ↦ hwt (by
              rw [hX', Set.mem_insert_iff] at h; exact h.resolve_left fun he ↦ by cases he)⟩
          · rintro ⟨⟨s, hs', hws⟩, hwt'⟩
            exact ⟨⟨s, hT.isAncestor_trans hc.isAncestor hs', hws⟩,
              fun h ↦ hwt' (hX' ▸ Set.mem_insert_of_mem _ h)⟩
        have hfc_eq : forgottenCons hT r X t = insert c₀ (forgottenCons hT r X t') := by
          ext c
          simp only [mem_forgottenCons_iff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨s, hs, hcs⟩, hct⟩
            by_cases hcc : c = c₀
            · exact .inl hcc
            · refine .inr ⟨⟨s, ?_, hcs⟩, ?_⟩
              · have := (hT.sector_eq_insert_biUnion_children r t).subset hs
                simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at this
                rcases this with rfl | ⟨c', hch, hsc⟩
                · exact (hct hcs).elim
                · have : c' = t' := (hc_uniq c').mp hch; exact this ▸ hsc
              · rw [hX', Set.mem_insert_iff]; rintro (he | h)
                · exact hcc (Sum.inr.inj he)
                · exact hct h
          · rintro (rfl | ⟨⟨s, hs', hcs⟩, hct'⟩)
            · exact ⟨⟨t', hT.isAncestor_trans hc.isAncestor (hT.self_mem_sector r t'),
                hX' ▸ Set.mem_insert _ _⟩, hnot⟩
            · exact ⟨⟨s, hT.isAncestor_trans hc.isAncestor hs', hcs⟩,
                fun h ↦ hct' (hX' ▸ Set.mem_insert_of_mem _ h)⟩
        have hbv_eq : bagVars X t' = bagVars X t := by
          ext w; simp [mem_bagVars_iff, hX']
        have hbc_eq : bagCons X t' = insert c₀ (bagCons X t) := by
          ext c; simp [mem_bagCons_iff, hX']
        have hc0_not : c₀ ∉ forgottenCons hT r X t' := by
          intro hc0'; exact (mem_forgottenCons_iff.mp hc0').2 (hX' ▸ Set.mem_insert _ _)
        have hc0_not_bag : c₀ ∉ bagCons X t := by
          rw [mem_bagCons_iff]; exact hnot
        obtain ⟨τ, M', out', hτval, hτvars, hsz', hlam', hev'⟩ :=
          ih _ hsec_lt t' rfl (hfv_eq ▸ hne)
        let Idx := (bagVars X t → Bool) × {S : Finset I // S ⊆ bagCons X t}
        let xs : List Idx := (Finset.univ : Finset Idx).toList
        let cSatBag : (bagVars X t → Bool) → Bool := fun α ↦
          decide (clauseSatOn (F.clauses c₀) (bagVars X t)
            (fun v ↦ if h : v ∈ bagVars X t then α ⟨v, h⟩ else false))
        let P : Idx → (V → Bool) → Bool := fun x γ ↦
          decide (cnfNodeProp F hT r X t x.1 x.2 γ)
        have hstep : ∀ x ∈ xs, ∀ (N : GateSeq V τ),
            (∀ g : Fin M'.circ.numGates,
              ∃ g' : Fin N.circ.numGates, N.lam g' = M'.lam g ∧ ∀ γ, N.eval γ g' = M'.eval γ g) →
            ∃ (N' : GateSeq V τ) (g : Fin N'.circ.numGates),
              N'.circ.numGates ≤ N.circ.numGates + 1 ∧
              (N'.lam g).1 = [] ∧
              (∀ h : Fin N.circ.numGates,
                ∃ h' : Fin N'.circ.numGates, N'.lam h' = N.lam h ∧
                  ∀ γ, N'.eval γ h' = N.eval γ h) ∧
              (∀ γ, N'.eval γ g = P x γ) := by
          intro x _ N hN
          obtain ⟨α, S⟩ := x
          let α' : bagVars X t' → Bool := fun w ↦ α ⟨w.1, hbv_eq ▸ w.2⟩
          let S0 : {S : Finset I // S ⊆ bagCons X t'} :=
            ⟨S.1, fun c hc ↦ hbc_eq ▸ Finset.mem_insert_of_mem (S.2 hc)⟩
          let S1 : {S : Finset I // S ⊆ bagCons X t'} :=
            ⟨insert c₀ S.1, fun c hc ↦ hbc_eq ▸ Finset.insert_subset_insert c₀ S.2 hc⟩
          have hα_eq : ∀ γ, combineAssign X t α γ = combineAssign X t' α' γ := fun γ ↦ by
            funext w
            by_cases hw : w ∈ bagVars X t
            · simp [combineAssign, hw, hbv_eq.symm ▸ hw, α']
            · simp [combineAssign, hw, hbv_eq.symm ▸ hw]
          have hc0_split : ∀ γ,
              (F.clauses c₀).evalClause (combineAssign X t α γ) = true ↔
                (cSatBag α = true ∨ clauseSatOn (F.clauses c₀) (forgottenVars hT r X t) γ) := by
            intro γ
            rw [BoolClause.evalClause_eq_true_iff]
            have hcSatBag_iff : cSatBag α = true ↔
                clauseSatOn (F.clauses c₀) (bagVars X t)
                  (fun v ↦ if h : v ∈ bagVars X t then α ⟨v, h⟩ else false) :=
              decide_eq_true_iff
            rw [hcSatBag_iff]
            simp only [clauseSatOn]
            constructor
            · rintro ⟨ℓ, hℓ, he⟩
              have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F.toConstraintSystem hTD_cs
                (hfc_eq ▸ Finset.mem_insert_self c₀ _) (BoolClause.mem_clauseVars_iff.mpr ⟨ℓ, hℓ,
                  rfl⟩)
              rw [← bagVars_union_forgottenVars hT r X t, Finset.mem_union] at hsc
              rcases hsc with hbv | hfv
              · refine .inl ⟨ℓ, hℓ, hbv, ?_⟩
                simp only [BoolLit.eval_def, combineAssign, hbv, ↓reduceDIte] at he ⊢; exact he
              · refine .inr ⟨ℓ, hℓ, hfv, ?_⟩
                have hnb : ℓ.var ∉ bagVars X t :=
                  Finset.disjoint_right.mp (disjoint_bagVars_forgottenVars hT r X t) hfv
                simp only [BoolLit.eval_def, combineAssign, hnb, ↓reduceDIte] at he; exact he
            · rintro (⟨ℓ, hℓ, hbv, he⟩ | ⟨ℓ, hℓ, hfv, he⟩)
              · refine ⟨ℓ, hℓ, ?_⟩
                simp only [BoolLit.eval_def, combineAssign, hbv, ↓reduceDIte] at he ⊢; exact he
              · refine ⟨ℓ, hℓ, ?_⟩
                have hnb : ℓ.var ∉ bagVars X t :=
                  Finset.disjoint_right.mp (disjoint_bagVars_forgottenVars hT r X t) hfv
                simp only [BoolLit.eval_def, combineAssign, hnb, ↓reduceDIte]; exact he
          have hprop_iff : ∀ γ,
              cnfNodeProp F hT r X t α S γ ↔
                ((cSatBag α = true ∧ cnfNodeProp F hT r X t' α' S0 γ) ∨
                 cnfNodeProp F hT r X t' α' S1 γ) := by
            intro γ
            simp only [cnfNodeProp, hfc_eq, Finset.mem_insert, forall_eq_or_imp]
            rw [hc0_split]
            simp only [hα_eq, hfv_eq, hbc_eq, S0, S1, Finset.mem_insert, forall_eq_or_imp]
            have hdisj_c0 : c₀ ∉ S.1 := fun h ↦ hc0_not_bag (S.2 h)
            constructor
            · rintro ⟨⟨hc0_bag | hc0_fv, hfc'⟩, hbc⟩
              · by_cases hs : clauseSatOn (F.clauses c₀) (forgottenVars hT r X t') γ
                · exact .inr ⟨hfc', ⟨by simp [hs], fun c hc' ↦ by
                    simp only [hbc c hc', show c ≠
                      c₀ from fun he ↦ hc0_not_bag (he ▸ hc'), false_or]⟩⟩
                · exact .inl ⟨hc0_bag, hfc',
                    ⟨⟨fun h ↦ (hdisj_c0 h).elim, fun h ↦ (hs h).elim⟩, hbc⟩⟩
              · exact .inr ⟨hfc', ⟨by simp [hc0_fv], fun c hc' ↦ by
                  simp only [hbc c hc',
                    show c ≠ c₀ from fun he ↦ hc0_not_bag (he ▸ hc'), false_or]⟩⟩
            · rintro (⟨hc0_bag, hfc', ⟨_, hbc'⟩⟩ | ⟨hfc', ⟨hc0_mem, hbc'⟩⟩)
              · exact ⟨⟨.inl hc0_bag, hfc'⟩, hbc'⟩
              · refine ⟨⟨.inr (hc0_mem.mp (Or.inl trivial)), hfc'⟩, fun c hc ↦ ?_⟩
                have hne : c ≠ c₀ := fun he ↦ hc0_not_bag (he ▸ hc)
                simpa [hne] using hbc' c hc
          obtain ⟨g0, hg0_lam, hg0_ev⟩ := hN (out' α' S0)
          obtain ⟨g1, hg1_lam, hg1_ev⟩ := hN (out' α' S1)
          by_cases hsb : cSatBag α = true
          · have hdet_or : ∀ a b, NNFGate.or (V := V) g0 g1 = .or a b →
                ∀ γ, ¬ (N.eval γ a = true ∧ N.eval γ b = true) := by
              intro a b hab γ ⟨ea, eb⟩; cases hab
              rw [hg0_ev, hev'] at ea; rw [hg1_ev, hev'] at eb
              have h2 :=
                (eb.2 c₀ (hbc_eq ▸ Finset.mem_insert_self ..)).mp (Finset.mem_insert_self ..)
              exact hc0_not_bag (S.2 ((ea.2 c₀ (hbc_eq ▸ Finset.mem_insert_self ..)).mpr h2))
            let N' := N.addGate (.or g0 g1) ⟨[], τ.nil_mem_validPos⟩
              ⟨Subtype.ext ((congrArg Subtype.val hg0_lam).trans (hlam' α' S0)).symm,
               Subtype.ext ((congrArg Subtype.val hg1_lam).trans (hlam' α' S1)).symm⟩ hdet_or
            refine ⟨N', ⟨N.circ.numGates, Nat.lt_succ_self _⟩, by simp [N',
              GateSeq.addGate_numGates],
              by simp [N', GateSeq.addGate_lam_last],
              fun h ↦ ⟨⟨h.1, Nat.lt_succ_of_lt h.2⟩, N.addGate_lam_old ..,
                fun γ ↦ N.addGate_eval_old ..⟩,
              fun γ ↦ Bool.eq_iff_iff.mpr ?_⟩
            rw [N.addGate_eval_last_or, Bool.or_eq_true, hg0_ev, hg1_ev, hev', hev']
            simp [P, hprop_iff, hsb]
          · refine ⟨N, g1, by omega, (congrArg Subtype.val hg1_lam).trans (hlam' α' S1),
              fun h ↦ ⟨h, rfl, fun _ ↦ rfl⟩,
              fun γ ↦ Bool.eq_iff_iff.mpr ?_⟩
            rw [hg1_ev, hev']
            simp [P, hprop_iff, hsb]
        obtain ⟨M_out, out_l, hsz_out, _, hlam_out, hev_out⟩ :=
          GateSeq.buildTable 1 M' xs P hstep
        have hxs_len : xs.length ≤ 2 ^ (k + 1) := by
          simp only [xs, Idx, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          have hsubcard : Fintype.card {S : Finset I // S ⊆ bagCons X t} =
              2 ^ (bagCons X t).card :=
            card_subtype_subset_finset (bagCons X t)
          rw [hsubcard, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (hcard_bag t)
        have hcard_fc : (forgottenCons hT r X t).card = (forgottenCons hT r X t').card + 1 := by
          rw [hfc_eq, Finset.card_insert_of_notMem hc0_not]
        refine ⟨τ, M_out, fun α S ↦ out_l (α, S) (Finset.mem_toList.mpr (Finset.mem_univ _)),
          hτval, hfv_eq.symm ▸ hτvars, ?_,
          fun α S ↦ hlam_out (α, S) _,
          fun α S γ ↦ by rw [hev_out (α, S) _ γ]; simp [P]⟩
        rw [hfv_eq, hcard_fc]
        calc
          M_out.circ.numGates + M0 ≤ M'.circ.numGates + 2 ^ (k + 1) + M0 := by
            have : xs.length * 1 ≤ 2 ^ (k + 1) := by simpa using hxs_len
            omega
          _ ≤ 2 * M0 * (forgottenVars hT r X t').card +
                2 ^ (k + 1) * (forgottenCons hT r X t').card + 2 ^ (k + 1) := by omega
          _ = 2 * M0 * (forgottenVars hT r X t').card +
                2 ^ (k + 1) * ((forgottenCons hT r X t').card + 1) := by ring
    · -- Join node `X t = X t₁ = X t₂`.
      have hsec1_lt : (hT.sector r t₁).ncard < m :=
        hn ▸ ncard_sector_lt_of_isChild hT (hc12 t₁ |>.mpr (.inl rfl))
      have hsec2_lt : (hT.sector r t₂).ncard < m :=
        hn ▸ ncard_sector_lt_of_isChild hT (hc12 t₂ |>.mpr (.inr rfl))
      have hc1 : hT.IsChild r t t₁ := (hc12 t₁).mpr (.inl rfl)
      have hc2 : hT.IsChild r t t₂ := (hc12 t₂).mpr (.inr rfl)
      have hbv1 : bagVars X t₁ = bagVars X t := by ext v; simp [mem_bagVars_iff, hX₁]
      have hbv2 : bagVars X t₂ = bagVars X t := by ext v; simp [mem_bagVars_iff, hX₂]
      have hbc1 : bagCons X t₁ = bagCons X t := by ext c; simp [mem_bagCons_iff, hX₁]
      have hbc2 : bagCons X t₂ = bagCons X t := by ext c; simp [mem_bagCons_iff, hX₂]
      have hfv_disj : Disjoint (forgottenVars hT r X t₁) (forgottenVars hT r X t₂) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact Set.disjoint_left.mp (IsJoinNode.disjoint_belowBagSet hTD hc1 hc2 hne12)
          (mem_forgottenVars_iff_belowBagSet.mp hv1) (mem_forgottenVars_iff_belowBagSet.mp hv2)
      have hfc_disj : Disjoint (forgottenCons hT r X t₁) (forgottenCons hT r X t₂) := by
        rw [Finset.disjoint_left]
        intro c hc1' hc2'
        exact Set.disjoint_left.mp (IsJoinNode.disjoint_belowBagSet hTD hc1 hc2 hne12)
          (mem_forgottenCons_iff_belowBagSet.mp hc1') (mem_forgottenCons_iff_belowBagSet.mp hc2')
      have hfv_union : forgottenVars hT r X t =
        forgottenVars hT r X t₁ ∪ forgottenVars hT r X t₂ := by
        ext v
        simp only [Finset.mem_union, mem_forgottenVars_iff_belowBagSet,
          IsJoinNode.belowBagSet_eq_union hTD hc12 hX₁ hX₂, Set.mem_union]
      have hfc_union : forgottenCons hT r X t =
        forgottenCons hT r X t₁ ∪ forgottenCons hT r X t₂ := by
        ext c
        simp only [Finset.mem_union, mem_forgottenCons_iff_belowBagSet,
          IsJoinNode.belowBagSet_eq_union hTD hc12 hX₁ hX₂, Set.mem_union]
      have hjoin_sem : ∀ α S γ,
          cnfNodeProp F hT r X t α S γ ↔
            ∃ (S₁ S₂ : {S : Finset I // S ⊆ bagCons X t}),
              S₁.1 ∪ S₂.1 = S.1 ∧
              cnfNodeProp F hT r X t₁ (fun w ↦ α ⟨w.1, hbv1 ▸ w.2⟩) ⟨S₁.1, hbc1.symm ▸ S₁.2⟩ γ ∧
              cnfNodeProp F hT r X t₂ (fun w ↦ α ⟨w.1, hbv2 ▸ w.2⟩) ⟨S₂.1, hbc2.symm ▸ S₂.2⟩ γ := by
        intro α S γ
        have hα1 : combineAssign X t₁ (fun w ↦ α ⟨w.1, hbv1 ▸ w.2⟩) γ = combineAssign X t α γ := by
          funext w; by_cases hw : w ∈ bagVars X t <;> simp [combineAssign, hw, hbv1.symm ▸ hw]
        have hα2 : combineAssign X t₂ (fun w ↦ α ⟨w.1, hbv2 ▸ w.2⟩) γ = combineAssign X t α γ := by
          funext w; by_cases hw : w ∈ bagVars X t <;> simp [combineAssign, hw, hbv2.symm ▸ hw]
        simp only [cnfNodeProp, hα1, hα2, hbc1, hbc2, hfc_union, Finset.mem_union, hfv_union]
        constructor
        · rintro ⟨hfc, hbc⟩
          let S₁ : {S : Finset I // S ⊆ bagCons X t} :=
            ⟨(bagCons X t).filter fun c ↦ clauseSatOn (F.clauses c) (forgottenVars hT r X t₁) γ,
              Finset.filter_subset _ _⟩
          let S₂ : {S : Finset I // S ⊆ bagCons X t} :=
            ⟨(bagCons X t).filter fun c ↦ clauseSatOn (F.clauses c) (forgottenVars hT r X t₂) γ,
              Finset.filter_subset _ _⟩
          refine ⟨S₁, S₂, ?_, ⟨fun c hc ↦ hfc c (.inl hc), fun c hc ↦ by simp [S₁, hc]⟩,
            ⟨fun c hc ↦ hfc c (.inr hc), fun c hc ↦ by simp [S₂, hc]⟩⟩
          ext c
          by_cases hc : c ∈ bagCons X t
          · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            simp only [hc, true_and, hbc c hc, clauseSatOn, Finset.mem_union]
            exact ⟨fun h ↦ h.elim (fun ⟨ℓ, hℓ, h1, he⟩ ↦ ⟨ℓ, hℓ, .inl h1, he⟩)
              (fun ⟨ℓ, hℓ, h2, he⟩ ↦ ⟨ℓ, hℓ, .inr h2, he⟩),
              fun ⟨ℓ, hℓ, h12, he⟩ ↦ h12.elim (fun h1 ↦ .inl ⟨ℓ, hℓ, h1, he⟩)
                (fun h2 ↦ .inr ⟨ℓ, hℓ, h2, he⟩)⟩
          · exact iff_of_false
              (fun hm ↦ hc (Finset.union_subset S₁.2 S₂.2 hm)) (fun hm ↦ hc (S.2 hm))
        · rintro ⟨S₁, S₂, hun, ⟨hfc1, hbc1'⟩, ⟨hfc2, hbc2'⟩⟩
          refine ⟨fun c hc ↦ hc.elim (hfc1 c) (hfc2 c), fun c hc ↦ ?_⟩
          rw [← hun, Finset.mem_union, hbc1' c hc, hbc2' c hc]
          simp only [clauseSatOn, Finset.mem_union]
          exact ⟨fun h ↦ h.elim (fun ⟨ℓ, hℓ, h1, he⟩ ↦ ⟨ℓ, hℓ, .inl h1, he⟩)
            (fun ⟨ℓ, hℓ, h2, he⟩ ↦ ⟨ℓ, hℓ, .inr h2, he⟩),
            fun ⟨ℓ, hℓ, h12, he⟩ ↦ h12.elim (fun h1 ↦ .inl ⟨ℓ, hℓ, h1, he⟩)
              (fun h2 ↦ .inr ⟨ℓ, hℓ, h2, he⟩)⟩
      by_cases hfv1 : (forgottenVars hT r X t₁).Nonempty
      · by_cases hfv2 : (forgottenVars hT r X t₂).Nonempty
        · -- Genuine binary join!
          obtain ⟨τ₁, M₁, out₁, hτ1val, hτ1vars, hsz1, hlam1, hev1⟩ :=
            ih _ hsec1_lt t₁ rfl hfv1
          obtain ⟨τ₂, M₂, out₂, hτ2val, hτ2vars, hsz2, hlam2, hev2⟩ :=
            ih _ hsec2_lt t₂ rfl hfv2
          let τ : Vtree V := .node τ₁ τ₂
          have hτval : τ.IsValid := by
            rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append]
            refine ⟨hτ1val, hτ2val, ?_⟩
            rintro v hv1 _ hv2 rfl
            have h1 : v ∈ forgottenVars hT r X t₁ :=
              Finset.mem_coe.mp (hτ1vars ▸ Vtree.mem_varSet_iff.mpr hv1)
            have h2 : v ∈ forgottenVars hT r X t₂ :=
              Finset.mem_coe.mp (hτ2vars ▸ Vtree.mem_varSet_iff.mpr hv2)
            exact Finset.disjoint_left.mp hfv_disj h1 h2
          have hτvars : τ.varSet = (forgottenVars hT r X t : Set V) := by
            ext v
            rw [Vtree.mem_varSet_iff, Vtree.vars_node, List.mem_append,
              ← Vtree.mem_varSet_iff, ← Vtree.mem_varSet_iff, hτ1vars, hτ2vars, hfv_union,
              Finset.coe_union, Set.mem_union]
          let pRoot : {p : List Bool // p ∈ τ.ValidPos} := ⟨[], τ.nil_mem_validPos⟩
          let pL : {p : List Bool // p ∈ τ.ValidPos} :=
            ⟨[false], by rw [Vtree.mem_validPos_iff]; simp [τ]⟩
          let pR : {p : List Bool // p ∈ τ.ValidPos} :=
            ⟨[true], by rw [Vtree.mem_validPos_iff]; simp [τ]⟩
          obtain ⟨M₀, hM0_sz, hlift1, hlift2⟩ :=
            GateSeq.concat (M₁.shiftStep (τ₁ := τ₁) (τ₂ := τ₂) false)
              (M₂.shiftStep (τ₁ := τ₁) (τ₂ := τ₂) true)
          let Idx := (bagVars X t → Bool) × {S : Finset I // S ⊆ bagCons X t}
          let xs : List Idx := (Finset.univ : Finset Idx).toList
          let P : Idx → (V → Bool) → Bool := fun x γ ↦
            decide (cnfNodeProp F hT r X t x.1 x.2 γ)
          let B : ℕ := 2 * 4 ^ (bagCons X t).card + 1
          have hstep : ∀ x ∈ xs, ∀ (N : GateSeq V τ),
              (∀ g : Fin M₀.circ.numGates,
                ∃ g' : Fin N.circ.numGates, N.lam g' = M₀.lam g ∧ ∀ γ, N.eval γ g' = M₀.eval γ g) →
              ∃ (N' : GateSeq V τ) (g : Fin N'.circ.numGates),
                N'.circ.numGates ≤ N.circ.numGates + B ∧
                (N'.lam g).1 = [] ∧
                (∀ h : Fin N.circ.numGates,
                  ∃ h' : Fin N'.circ.numGates, N'.lam h' = N.lam h ∧
                    ∀ γ, N'.eval γ h' = N.eval γ h) ∧
                (∀ γ, N'.eval γ g = P x γ) := by
            intro x _ N hN
            obtain ⟨α, S⟩ := x
            let α₁ : bagVars X t₁ → Bool := fun w ↦ α ⟨w.1, hbv1 ▸ w.2⟩
            let α₂ : bagVars X t₂ → Bool := fun w ↦ α ⟨w.1, hbv2 ▸ w.2⟩
            let pairs : List ({S : Finset I // S ⊆ bagCons X t} × {S : Finset I // S ⊆ bagCons X t})
              :=
              ((Finset.univ : Finset _).filter fun p : {S : Finset I // S ⊆ bagCons X t} × _ ↦
                p.1.1 ∪ p.2.1 = S.1).toList
            have hpairs_len : pairs.length ≤ 4 ^ (bagCons X t).card := by
              simp only [pairs, Finset.length_toList]
              calc
                ((Finset.univ : Finset ({S : Finset I // S ⊆ bagCons X t} × _)).filter _).card
                  ≤ (Finset.univ : Finset ({S : Finset I // S ⊆ bagCons X t} × _)).card :=
                    Finset.card_filter_le _ _
                _ = 4 ^ (bagCons X t).card := by
                    rw [Finset.card_univ, Fintype.card_prod, card_subtype_subset_finset]
                    simp [← Nat.mul_pow]
            let emb1 : Fin M₁.circ.numGates → Fin N.circ.numGates := fun g ↦
              Classical.choose (hN (Classical.choose (hlift1 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)))
            have hemb1 : ∀ g, (N.lam (emb1 g)).1 = false :: (M₁.lam g).1 ∧
                ∀ γ, N.eval γ (emb1 g) = M₁.eval γ g := fun g ↦ by
              have h1 := Classical.choose_spec (hlift1 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)
              have h2 := Classical.choose_spec
                (hN (Classical.choose (hlift1 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)))
              exact ⟨by rw [h2.1, h1.1, GateSeq.shiftStep_lam],
                fun γ ↦ (h2.2 γ).trans ((h1.2 γ).trans (GateSeq.shiftStep_eval false M₁ γ g))⟩
            let emb2 : Fin M₂.circ.numGates → Fin N.circ.numGates := fun g ↦
              Classical.choose (hN (Classical.choose (hlift2 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)))
            have hemb2 : ∀ g, (N.lam (emb2 g)).1 = true :: (M₂.lam g).1 ∧
                ∀ γ, N.eval γ (emb2 g) = M₂.eval γ g := fun g ↦ by
              have h1 := Classical.choose_spec (hlift2 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)
              have h2 := Classical.choose_spec
                (hN (Classical.choose (hlift2 ⟨g.1, Nat.lt_succ_of_lt g.2⟩)))
              exact ⟨by rw [h2.1, h1.1, GateSeq.shiftStep_lam],
                fun γ ↦ (h2.2 γ).trans ((h1.2 γ).trans (GateSeq.shiftStep_eval true M₂ γ g))⟩
            -- Build one `and` gate per pair `(S₁, S₂)` in `pairs` via `buildTable`.
            let Ppair : ({S : Finset I // S ⊆ bagCons X t} × {S : Finset I // S ⊆ bagCons X t}) →
                (V → Bool) → Bool := fun p γ ↦
              M₁.eval γ (out₁ α₁ ⟨p.1.1, hbc1.symm ▸ p.1.2⟩) &&
              M₂.eval γ (out₂ α₂ ⟨p.2.1, hbc2.symm ▸ p.2.2⟩)
            have hstep_pair : ∀ p ∈ pairs, ∀ (K : GateSeq V τ),
                (∀ g : Fin N.circ.numGates, ∃ g' : Fin K.circ.numGates,
                  K.lam g' = N.lam g ∧ ∀ γ, K.eval γ g' = N.eval γ g) →
                ∃ (K' : GateSeq V τ) (g : Fin K'.circ.numGates),
                  K'.circ.numGates ≤ K.circ.numGates + 1 ∧
                  (K'.lam g).1 = [] ∧
                  (∀ h : Fin K.circ.numGates, ∃ h' : Fin K'.circ.numGates,
                    K'.lam h' = K.lam h ∧ ∀ γ, K'.eval γ h' = K.eval γ h) ∧
                  (∀ γ, K'.eval γ g = Ppair p γ) := by
              intro p _ K hK
              let g1 := Classical.choose (hK (emb1 (out₁ α₁ ⟨p.1.1, hbc1.symm ▸ p.1.2⟩)))
              have hg1 := Classical.choose_spec (hK (emb1 (out₁ α₁ ⟨p.1.1, hbc1.symm ▸ p.1.2⟩)))
              let g2 := Classical.choose (hK (emb2 (out₂ α₂ ⟨p.2.1, hbc2.symm ▸ p.2.2⟩)))
              have hg2 := Classical.choose_spec (hK (emb2 (out₂ α₂ ⟨p.2.1, hbc2.symm ▸ p.2.2⟩)))
              let K' := K.addGate (.and g1 g2) pRoot
                ⟨by simp [τ, pRoot, Vtree.isInternalPos_iff],
                 .inl ⟨by
                    have hl : (K.lam g1).1 = false :: (M₁.lam _).1 :=
                      (congrArg Subtype.val hg1.1).trans (hemb1 _).1
                    rw [hl, hlam1]; simp [pRoot],
                       by
                    have hl : (K.lam g2).1 = true :: (M₂.lam _).1 :=
                      (congrArg Subtype.val hg2.1).trans (hemb2 _).1
                    rw [hl, hlam2]; simp [pRoot]⟩⟩
                (fun _ _ h ↦ by cases h)
              refine ⟨K', ⟨K.circ.numGates, Nat.lt_succ_self _⟩, by simp [K',
                GateSeq.addGate_numGates],
                by simp [K', GateSeq.addGate_lam_last, pRoot],
                fun h ↦ ⟨⟨h.1, Nat.lt_succ_of_lt h.2⟩, K.addGate_lam_old ..,
                  fun γ ↦ K.addGate_eval_old ..⟩,
                fun γ ↦ ?_⟩
              rw [K.addGate_eval_last_and, hg1.2, (hemb1 _).2, hg2.2, (hemb2 _).2]
            obtain ⟨N₁, outP, hszP, hliftP, hlamP, hevP⟩ :=
              GateSeq.buildTable 1 N pairs Ppair hstep_pair
            let gs : List (Fin N₁.circ.numGates) := pairs.attach.map fun p ↦ outP p.1 p.2
            have hgs_lam : ∀ g ∈ gs, N₁.lam g = pRoot := by
              intro g hg
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
              exact Subtype.ext (hlamP p.1 p.2)
            have hgs_disj : gs.Pairwise fun a₁ a₂ ↦ ∀ γ, ¬ (N₁.eval γ a₁ = true ∧
              N₁.eval γ a₂ = true) := by
              have hnd : pairs.attach.Nodup := List.nodup_attach.mpr (Finset.nodup_toList _)
              rw [List.pairwise_map]
              refine hnd.imp_of_mem fun {p₁ p₂} _ _ hne γ ⟨e1, e2⟩ ↦ ?_
              rw [hevP p₁.1 p₁.2, Bool.and_eq_true, hev1, hev2] at e1
              rw [hevP p₂.1 p₂.2, Bool.and_eq_true, hev1, hev2] at e2
              apply hne; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> ext c
              · by_cases hc : c ∈ bagCons X t
                · exact (e1.1.2 c (hbc1 ▸ hc)).trans (e2.1.2 c (hbc1 ▸ hc)).symm
                · exact iff_of_false (fun h ↦ hc (p₁.1.1.2 h)) (fun h ↦ hc (p₂.1.1.2 h))
              · by_cases hc : c ∈ bagCons X t
                · exact (e1.2.2 c (hbc2 ▸ hc)).trans (e2.2.2 c (hbc2 ▸ hc)).symm
                · exact iff_of_false (fun h ↦ hc (p₁.1.2.2 h)) (fun h ↦ hc (p₂.1.2.2 h))
            obtain ⟨N₂, gOut, hszO, hlamO, hliftO, hevO⟩ :=
              N₁.addOrList pRoot gs hgs_lam hgs_disj
            refine ⟨N₂, gOut, ?_, congrArg Subtype.val hlamO, ?_, ?_⟩
            · have : gs.length = pairs.length := by simp [gs]
              dsimp [B]; omega
            · intro h
              obtain ⟨h₁, hl₁, he₁⟩ := hliftP h
              obtain ⟨h₂, hl₂, he₂⟩ := hliftO h₁
              exact ⟨h₂, hl₂.trans hl₁, fun γ ↦ (he₂ γ).trans (he₁ γ)⟩
            · intro γ
              refine Bool.eq_iff_iff.mpr ?_
              simp only [P, decide_eq_true_eq]
              rw [hevO, hjoin_sem]
              constructor
              · rintro ⟨g, hg, he⟩
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
                rw [hevP p.1 p.2, Bool.and_eq_true, hev1, hev2] at he
                exact ⟨p.1.1, p.1.2, (Finset.mem_filter.mp (Finset.mem_toList.mp p.2)).2, he.1,
                  he.2⟩
              · rintro ⟨S₁, S₂, hun, h1, h2⟩
                have hm : (S₁, S₂) ∈ pairs :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hun⟩)
                refine ⟨outP (S₁, S₂) hm, List.mem_map.mpr ⟨⟨(S₁, S₂), hm⟩, List.mem_attach _ _,
                  rfl⟩, ?_⟩
                rw [hevP (S₁, S₂) hm, Bool.and_eq_true, hev1, hev2]
                exact ⟨h1, h2⟩
          obtain ⟨M_out, out_l, hsz_out, _, hlam_out, hev_out⟩ :=
            GateSeq.buildTable B M₀ xs P hstep
          have hxs_len : xs.length ≤ 2 ^ (k + 1) := by
            simp only [xs, Idx, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
            have hsubcard : Fintype.card {S : Finset I // S ⊆ bagCons X t} =
                2 ^ (bagCons X t).card :=
              card_subtype_subset_finset (bagCons X t)
            rw [hsubcard, ← pow_add]
            exact Nat.pow_le_pow_right (by decide) (hcard_bag t)
          have hB_le : B ≤ 2 * 4 ^ (k + 1) + 1 := by
            have : (bagCons X t).card ≤ k + 1 := (Nat.le_add_left _ _).trans (hcard_bag t)
            have := Nat.pow_le_pow_right (by decide : 0 < 4) this
            dsimp [B]; omega
          have hadd_le : xs.length * B + 3 ≤ M0 := by
            have hpow : 2 ^ (k + 1) * (2 * 4 ^ (k + 1) + 1) + 3 ≤ 8 * 8 ^ (k + 1) := by
              have h2 : 2 ^ (k + 1) * 4 ^ (k + 1) = 8 ^ (k + 1) := by
                rw [← Nat.mul_pow]
              have h3 : 2 ^ (k + 1) ≤ 8 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
              have h4 : 8 ≤ 8 ^ (k + 1) := by
                simpa using Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.succ_pos k)
              nlinarith
            have := Nat.mul_le_mul hxs_len hB_le
            dsimp [M0]; omega
          have hcard_fv : (forgottenVars hT r X t).card =
              (forgottenVars hT r X t₁).card + (forgottenVars hT r X t₂).card := by
            rw [hfv_union, Finset.card_union_of_disjoint hfv_disj]
          have hcard_fc : (forgottenCons hT r X t).card =
              (forgottenCons hT r X t₁).card + (forgottenCons hT r X t₂).card := by
            rw [hfc_union, Finset.card_union_of_disjoint hfc_disj]
          refine ⟨τ, M_out, fun α S ↦ out_l (α, S) (Finset.mem_toList.mpr (Finset.mem_univ _)),
            hτval, hτvars, ?_,
            fun α S ↦ hlam_out (α, S) _,
            fun α S γ ↦ by rw [hev_out (α, S) _ γ]; simp [P]⟩
          rw [hcard_fv, hcard_fc]
          have hM0_le : M_out.circ.numGates ≤ M₁.circ.numGates + M₂.circ.numGates + M0 := by
            simp only [GateSeq.shiftStep_numGates] at hM0_sz
            omega
          calc
            M_out.circ.numGates + M0
              ≤ (M₁.circ.numGates + M0) + (M₂.circ.numGates + M0) := by omega
            _ ≤ (2 * M0 * (forgottenVars hT r X t₁).card +
                  2 ^ (k + 1) * (forgottenCons hT r X t₁).card) +
                (2 * M0 * (forgottenVars hT r X t₂).card +
                  2 ^ (k + 1) * (forgottenCons hT r X t₂).card) := Nat.add_le_add hsz1 hsz2
            _ = 2 * M0 * ((forgottenVars hT r X t₁).card + (forgottenVars hT r X t₂).card) +
                2 ^ (k + 1) * ((forgottenCons hT r X t₁).card +
                  (forgottenCons hT r X t₂).card) := by
                ring
        · -- Degenerate join: `forgottenVars t₂ = ∅`, reuse `t₁` with zero new gates!
          have hfv2_empty : forgottenVars hT r X t₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfv2
          have hfv_eq : forgottenVars hT r X t = forgottenVars hT r X t₁ := by
            rw [hfv_union, hfv2_empty, Finset.union_empty]
          obtain ⟨τ, M, out₁, hτval, hτvars, hsz1, hlam1, hev1⟩ :=
            ih _ hsec1_lt t₁ rfl hfv1
          let sideOk : (bagVars X t → Bool) → Bool := fun α ↦
            decide (∀ c ∈ forgottenCons hT r X t₂,
              (F.clauses c).evalClause (fun v ↦ if h : v ∈ bagVars X t₂ then α ⟨v,
                hbv2 ▸ h⟩ else false) =
                true)
          let out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} →
            Fin M.circ.numGates :=
            fun α S ↦
              if sideOk α then out₁ (fun w ↦ α ⟨w.1, hbv1 ▸ w.2⟩) ⟨S.1, hbc1.symm ▸ S.2⟩
              else M.circ.output
          refine ⟨τ, M, out, hτval, hfv_eq.symm ▸ hτvars, ?_, ?_, ?_⟩
          · rw [hfv_eq]
            have hle : (forgottenCons hT r X t₁).card ≤ (forgottenCons hT r X t).card :=
              Finset.card_le_card (hfc_union ▸ Finset.subset_union_left)
            exact hsz1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
          · intro α S
            by_cases h : sideOk α = true
            · simp [out, h, hlam1]
            · simp [out, h, M.hlam0]
          · intro α S γ
            rw [hjoin_sem]
            have h2_iff : ∀ S₂ : {S : Finset I // S ⊆ bagCons X t},
                cnfNodeProp F hT r X t₂ (fun w ↦ α ⟨w.1, hbv2 ▸ w.2⟩) ⟨S₂.1, hbc2.symm ▸ S₂.2⟩ γ ↔
                  (S₂.1 = ∅ ∧ sideOk α = true) := fun S₂ ↦ by
              rw [cnfNodeProp_empty_vars F hTD hfv2_empty]
              simp [sideOk]
            by_cases h : sideOk α = true
            · simp only [out, h, ↓reduceIte, hev1]
              constructor
              · intro h1; exact ⟨S, ⟨∅, Finset.empty_subset _⟩, Finset.union_empty _, h1,
                  (h2_iff _).mpr ⟨rfl, h⟩⟩
              · rintro ⟨S₁, S₂, hun, h1, h2⟩
                obtain ⟨hS2, _⟩ := (h2_iff S₂).mp h2
                have hS1 : S₁ = S := Subtype.ext (by simpa [hS2] using hun)
                subst hS1; exact h1
            · simp only [out, h, ↓reduceIte, M.eval_output, Bool.false_eq_true, false_iff]
              rintro ⟨_, S₂, _, _, h2⟩
              exact h ((h2_iff S₂).mp h2).2
      · -- Degenerate join: `forgottenVars t₁ = ∅`, reuse `t₂` with zero new gates!
        have hfv1_empty : forgottenVars hT r X t₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfv1
        have hfv_eq : forgottenVars hT r X t = forgottenVars hT r X t₂ := by
          rw [hfv_union, hfv1_empty, Finset.empty_union]
        have hfv2 : (forgottenVars hT r X t₂).Nonempty := hfv_eq ▸ hne
        obtain ⟨τ, M, out₂, hτval, hτvars, hsz2, hlam2, hev2⟩ :=
          ih _ hsec2_lt t₂ rfl hfv2
        let sideOk : (bagVars X t → Bool) → Bool := fun α ↦
          decide (∀ c ∈ forgottenCons hT r X t₁,
            (F.clauses c).evalClause (fun v ↦ if h : v ∈ bagVars X t₁ then α ⟨v,
              hbv1 ▸ h⟩ else false) =
              true)
        let out : (bagVars X t → Bool) → {S : Finset I // S ⊆ bagCons X t} → Fin M.circ.numGates :=
          fun α S ↦
            if sideOk α then out₂ (fun w ↦ α ⟨w.1, hbv2 ▸ w.2⟩) ⟨S.1, hbc2.symm ▸ S.2⟩
            else M.circ.output
        refine ⟨τ, M, out, hτval, hfv_eq.symm ▸ hτvars, ?_, ?_, ?_⟩
        · rw [hfv_eq]
          have hle : (forgottenCons hT r X t₂).card ≤ (forgottenCons hT r X t).card :=
            Finset.card_le_card (hfc_union ▸ Finset.subset_union_right)
          exact hsz2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
        · intro α S
          by_cases h : sideOk α = true
          · simp [out, h, hlam2]
          · simp [out, h, M.hlam0]
        · intro α S γ
          rw [hjoin_sem]
          have h1_iff : ∀ S₁ : {S : Finset I // S ⊆ bagCons X t},
              cnfNodeProp F hT r X t₁ (fun w ↦ α ⟨w.1, hbv1 ▸ w.2⟩) ⟨S₁.1, hbc1.symm ▸ S₁.2⟩ γ ↔
                (S₁.1 = ∅ ∧ sideOk α = true) := fun S₁ ↦ by
            rw [cnfNodeProp_empty_vars F hTD hfv1_empty]
            simp [sideOk]
          by_cases h : sideOk α = true
          · simp only [out, h, ↓reduceIte, hev2]
            constructor
            · intro h2; exact ⟨⟨∅, Finset.empty_subset _⟩, S, Finset.empty_union _,
                (h1_iff _).mpr ⟨rfl, h⟩, h2⟩
            · rintro ⟨S₁, S₂, hun, h1, h2⟩
              obtain ⟨hS1, _⟩ := (h1_iff S₁).mp h1
              have hS2 : S₂ = S := Subtype.ext (by simpa [hS1] using hun)
              subst hS2; exact h2
          · simp only [out, h, ↓reduceIte, M.eval_output, Bool.false_eq_true, false_iff]
            rintro ⟨S₁, _, _, h1, _⟩
            exact h ((h1_iff S₁).mp h1).2

private lemma withOutput_evalGate_and_vars {V : Type*} (C : NNFCircuit V) (o : Fin C.numGates)
    (g : Fin C.numGates) :
    let D : NNFCircuit V := { numGates := C.numGates, gates := C.gates, output := o }
    (∀ α, D.evalGate α g = C.evalGate α g) ∧ D.subcircuitVars g = C.subcircuitVars g := by
  intro D
  obtain ⟨k, hk⟩ := g
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases hm : C.gates ⟨k, hk⟩ with
    | const b =>
      exact ⟨fun _ ↦ by rw [D.evalGate_const hm, C.evalGate_const hm],
        by rw [D.subcircuitVars_const hm, C.subcircuitVars_const hm]⟩
    | lit v pos =>
      exact ⟨fun _ ↦ by rw [D.evalGate_lit hm, C.evalGate_lit hm],
        by rw [D.subcircuitVars_lit hm, C.subcircuitVars_lit hm]⟩
    | and g₁ g₂ =>
      have h1 := ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk)
      have h2 := ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)
      exact ⟨fun α ↦ by rw [D.evalGate_and hm, C.evalGate_and hm, h1.1, h2.1],
        by rw [D.subcircuitVars_and hm, C.subcircuitVars_and hm, h1.2, h2.2]⟩
    | or g₁ g₂ =>
      have h1 := ih g₁.1 g₁.2 (Nat.lt_trans g₁.2 hk)
      have h2 := ih g₂.1 g₂.2 (Nat.lt_trans g₂.2 hk)
      exact ⟨fun α ↦ by rw [D.evalGate_or hm, C.evalGate_or hm, h1.1, h2.1],
        by rw [D.subcircuitVars_or hm, C.subcircuitVars_or hm, h1.2, h2.2]⟩

/-- **CNF FPT Compilation Theorem (`\label{theorem:cnf_fpt_compile}`, Bova–Capelli–Mengel–Slivovsky
2015)**: every finite CNF formula `F` over a nonempty variable set `V` whose incidence graph has
treewidth at most `k` admits an equivalent d-SDNNF circuit `D` structured by a full vtree `τ` over
`V`, with `D.numGates ≤ 2 ^ (3 * k + 7) * (Fintype.card V + Fintype.card I)`. -/
theorem cnf_fpt_compile {V I : Type*} [Fintype V] [Fintype I] [Nonempty V] (F : CNFFormula V I)
    {k : ℕ} (htw : F.incidenceGraph.HasTreewidthLe k) :
    ∃ (D : NNFCircuit V) (τ : Vtree V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      τ.IsFullOver ∧ D.IsDSDNNF τ lam ∧
      D.numGates ≤ 2 ^ (3 * k + 7) * (Fintype.card V + Fintype.card I) ∧
      (∀ α : V → Bool, D.eval α = F.eval α) := by
  classical
  obtain ⟨n, T, X, r, hNice, hWidth⟩ := exists_isNice_of_hasTreewidthLe htw
  have hTD_cs : F.toConstraintSystem.incidenceGraph.IsTreeDecomposition T X :=
    F.incidenceGraph_eq_toConstraintSystem ▸ hNice.isTreeDecomposition
  have hfv_root : forgottenVars hNice.isTree r X r = Finset.univ :=
    forgottenVars_root_eq_univ F.toConstraintSystem hTD_cs hNice.bag_root_eq_empty
  have hfc_root : forgottenCons hNice.isTree r X r = Finset.univ :=
    forgottenCons_root_eq_univ F.toConstraintSystem hTD_cs hNice.bag_root_eq_empty
  have hne : (forgottenVars hNice.isTree r X r).Nonempty := hfv_root ▸ Finset.univ_nonempty
  obtain ⟨τ, M, out, hτval, hτvars, hsz, _, hev⟩ := cnf_nice_compile_ind F hNice hWidth r hne
  have hbv_r : bagVars X r = ∅ := bagVars_eq_empty_of_bag_eq_empty hNice.bag_root_eq_empty
  have hbc_r : bagCons X r = ∅ := bagCons_eq_empty_of_bag_eq_empty hNice.bag_root_eq_empty
  let α₀ : bagVars X r → Bool := fun w ↦ False.elim (Finset.notMem_empty w.1 (hbv_r ▸ w.2))
  let S₀ : {S : Finset I // S ⊆ bagCons X r} := ⟨∅, Finset.empty_subset _⟩
  let D : NNFCircuit V :=
    { numGates := M.circ.numGates, gates := M.circ.gates, output := out α₀ S₀ }
  have hfull : τ.IsFullOver := ⟨hτval, fun v ↦ by
    rw [← Vtree.mem_varSet_iff, hτvars, hfv_root]; exact Finset.mem_univ v⟩
  have hds_D : D.IsDSDNNF τ M.lam := by
    refine ⟨⟨fun g ↦ ?_, M.hds.1.2.1, M.hds.1.2.2⟩, fun g g₁ g₂ hg α ⟨h1, h2⟩ ↦ ?_⟩
    · rw [(withOutput_evalGate_and_vars M.circ (out α₀ S₀) g).2]; exact M.hds.1.1 g
    · rw [(withOutput_evalGate_and_vars M.circ (out α₀ S₀) _).1] at h1 h2
      exact M.hds.2 g g₁ g₂ hg α ⟨h1, h2⟩
  refine ⟨D, τ, M.lam, hfull, hds_D, ?_, fun α ↦ ?_⟩
  · have hpow : 2 * (8 * 8 ^ (k + 1)) = 2 ^ (3 * k + 7) := by
      have : 8 ^ (k + 1) = 2 ^ (3 * k + 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 from by norm_num, ← pow_mul]; ring_nf
      rw [this]; ring
    have hle1 : 2 ^ (k + 1) ≤ 2 ^ (3 * k + 7) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hfv_root, hfc_root, Finset.card_univ, Finset.card_univ] at hsz
    change M.circ.numGates ≤ _
    calc M.circ.numGates
        ≤ 2 * (8 * 8 ^ (k + 1)) * Fintype.card V + 2 ^ (k + 1) * Fintype.card I := by omega
      _ ≤ 2 ^ (3 * k + 7) * Fintype.card V + 2 ^ (3 * k + 7) * Fintype.card I := by
          rw [hpow]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle1) _
      _ = 2 ^ (3 * k + 7) * (Fintype.card V + Fintype.card I) := by ring
  · refine Bool.eq_iff_iff.mpr ?_
    rw [D.eval_def, CNFFormula.eval_eq_true_iff,
      (withOutput_evalGate_and_vars M.circ (out α₀ S₀) (out α₀ S₀)).1]
    change M.eval α (out α₀ S₀) = true ↔ F.satisfies α
    rw [hev α₀ S₀ α]
    simp only [cnfNodeProp, hfc_root, hbc_r, Finset.mem_univ, forall_const, Finset.notMem_empty,
      IsEmpty.forall_iff, CNFFormula.satisfies_iff]
    have hcomb : combineAssign X r α₀ α = α := funext fun v ↦ by simp [combineAssign, hbv_r]
    rw [hcomb]; simp

end CNFFPTCompile

end Papers.arxiv_2502_00434
