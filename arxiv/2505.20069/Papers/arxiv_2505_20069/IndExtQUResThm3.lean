module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.IndExtQUResAx
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 (`mainlncs.tex:948`): `IndExt QU-Res` P-Simulates `IndExtFrege + ∀red`

This module completes the proof of **Theorem 3** (`mainlncs.tex:948`):
- `indExtQURes_psim_indExtFrege`: repaired `IndExt QU-Res` p-simulates `IndExtFrege + ∀red` on CNF
  DQBFs in `O((maxLineSize L + 1) * (s + 1))` steps via Tseitin/NAND encoding (`NandEnc`),
  Frege axiom derivations (`impliesIn_of_fregeAx`), conditional independent-extension encodings
  (`impliesIn_of_indExtFormula`), and universal reduction on the substituted formula
  (`nandEnc_subst_bool`).
- `indExtQURes_pequiv_indExtFrege`: **Theorem 3 (`mainlncs.tex:948`)**, combining both directions
  (`indExtFrege_psim_indExtQURes` and `indExtQURes_psim_indExtFrege`) into full p-equivalence.

## Main results

- `Papers.arxiv_2505_20069.indExtQURes_psim_indExtFrege`
- `Papers.arxiv_2505_20069.indExtQURes_pequiv_indExtFrege`: **Theorem 3 (`mainlncs.tex:948`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

private theorem propSize_propConj_ge_length {W : Type*} (ls : List (Literal W)) :
    ls.length ≤ propSize (propConj (ls.map litToProp)) := by
  induction ls with
  | nil => simp [propConj_nil]
  | cons l rest ih =>
    simp only [List.map_cons, propConj_cons, propSize_and, List.length_cons]
    have := one_le_propSize (litToProp l)
    omega

private theorem propSize_propDisj_ge_length {W : Type*} (ls : List (Literal W)) :
    ls.length ≤ propSize (propDisj (ls.map litToProp)) := by
  induction ls with
  | nil => simp [propDisj_nil]
  | cons l rest ih =>
    simp only [List.map_cons, propDisj_cons, propSize_or, List.length_cons]
    have := one_le_propSize (litToProp l)
    omega

private theorem propVars_propConj_litToProp_eq {W : Type*} [DecidableEq W] (ls : List (Literal W)) :
    propVars (propConj (ls.map litToProp)) = (ls.map Prod.fst).toFinset := by
  induction ls with
  | nil => simp [propConj_nil, Proposition.verum]
  | cons y rest ih =>
    ext w
    simp only [List.map_cons, propConj_cons, propVars_and, propVars_litToProp,
      Finset.mem_union, Finset.mem_singleton, List.toFinset_cons, Finset.mem_insert, ih]

private theorem propVars_propDisj_litToProp_eq {W : Type*} [DecidableEq W] (ls : List (Literal W)) :
    propVars (propDisj (ls.map litToProp)) = (ls.map Prod.fst).toFinset := by
  induction ls with
  | nil => simp [propDisj_nil]
  | cons y rest ih =>
    ext w
    simp only [List.map_cons, propDisj_cons, propVars_or, propVars_litToProp,
      Finset.mem_union, Finset.mem_singleton, List.toFinset_cons, Finset.mem_insert, ih]

/-- Simulation invariant for `indExtQURes_psim_indExtFrege`. -/
private def SimState (pfx0 : DQBFPrefix ℕ) (φ : CNF ℕ)
    (pfx1 : DQBFPrefix ℕ) (L₁ : List (Proposition ℕ)) (bound : ℕ) : Prop :=
  ∃ (pfxQ : DQBFPrefix ℕ) (π : List (Clause ℕ)) (f : ℕ) (ρ : ℕ → ℕ),
    IndExtQUResGrows pfx0 φ pfx0 [] pfxQ π bound ∧
    f ∈ pfxQ.existVars ∧
    pfxQ.deps f = ∅ ∧
    [(f, false)] ∈ π ∧
    (∀ u ∈ pfx1.univVars, ρ u ∈ pfxQ.univVars) ∧
    (∀ x ∈ pfx1.existVars, ρ x ∈ pfxQ.existVars ∧ pfxQ.deps (ρ x) = (pfx1.deps x).image ρ) ∧
    (∀ v ∈ pfx0.allVars, ρ v = v) ∧
    (∀ v₁ ∈ pfx1.allVars, ∀ v₂ ∈ pfx1.allVars, ρ v₁ = ρ v₂ → v₁ = v₂) ∧
    (∀ A ∈ L₁, ∃ e, NandEnc pfxQ π f ρ (projProp pfx1 A) e ∧ ImpliesIn π [e])

private theorem simStep_indExt {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {L₁ : List (Proposition ℕ)} {M s₁ : ℕ} {α Y : List (Literal ℕ)} {v : ℕ}
    (isAnd : Bool)
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) (hM1 : 1 ≤ M)
    (hext0 : pfx0.Extends pfx1) (hvU : v ∉ pfx1.univVars) (hvE : v ∉ pfx1.existVars)
    (hlv : ∀ B ∈ L₁, v ∉ propVars B) (hαU : ∀ l ∈ α, l.1 ∈ pfx1.univVars)
    (hY : ∀ y ∈ Y, y.1 ∈ pfx1.allVars)
    (st : SimState pfx0 φ pfx1 L₁ (5 + 1024 * M * s₁))
    (hszF : propSize (if isAnd then indExtAndFormula α v Y else indExtOrFormula α v Y) ≤ M) :
    let pfx1' := pfx1.addExist v (indExtDepSet pfx1 α Y) hvU hvE (indExtDepSet_subset_univ _ _ _)
    let form := if isAnd then indExtAndFormula α v Y else indExtOrFormula α v Y
    SimState pfx0 φ pfx1' (form :: L₁) (5 + 1024 * M * (s₁ + 1)) := by
  intro pfx1' form
  rcases st with ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
  have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  set B : Proposition ℕ := if isAnd then propConj (Y.map litToProp) else propDisj (Y.map litToProp)
  have hvarsB : propVars B = (Y.map Prod.fst).toFinset := by
    cases isAnd
    · simpa only [B, Bool.false_eq_true, ↓reduceIte] using propVars_propDisj_litToProp_eq Y
    · simpa only [B, ↓reduceIte] using propVars_propConj_litToProp_eq Y
  have hB_in_Q : ∀ w ∈ propVars B, ρ w ∈ pfxQ.allVars := fun w hw => by
    rw [hvarsB] at hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    rcases Finset.mem_union.1 (hY y hy) with hU | hE
    · exact Finset.mem_union_left _ (hρU y.1 hU)
    · exact Finset.mem_union_right _ (hρE y.1 hE).1
  obtain ⟨pfxQ1, π₁, eB, hgEB, heB⟩ := encodeProp B hφ hπv hg.1 hfE hfD hfC hB_in_Q
  have hπ₁v := hgEB.varsInPrefix hπv
  have hext1 : pfxQ.Extends pfxQ1 := hgEB.1
  have hdep_ρ : ∀ w ∈ pfx1.allVars, pfxQ1.depSet (ρ w) = (pfx1.depSet w).image ρ := fun w hw => by
    rcases Finset.mem_union.1 hw with hU | hE
    · rw [pfx1.depSet_univ hU, pfxQ1.depSet_univ (hext1.1 (hρU w hU))]; simp
    · rw [pfx1.depSet_exist hE, pfxQ1.depSet_exist (hext1.2.1 (hρE w hE).1),
        hext1.2.2 _ (hρE w hE).1, (hρE w hE).2]
  have hdep_eB : pfxQ1.depSet eB.1 = (pfx1.litListDeps Y).image ρ := by
    rw [heB.depSet_eq, hvarsB]
    ext u
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, Finset.mem_image,
      DQBFPrefix.mem_litListDeps]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, hu⟩
      rw [hdep_ρ y.1 (hY y hy), Finset.mem_image] at hu
      obtain ⟨u₀, hu₀, rfl⟩ := hu; exact ⟨u₀, ⟨y, hy, hu₀⟩, rfl⟩
    · rintro ⟨u₀, ⟨y, hy, hu₀⟩, rfl⟩
      refine ⟨y.1, ⟨y, hy, rfl⟩, ?_⟩
      rw [hdep_ρ y.1 (hY y hy)]; exact Finset.mem_image_of_mem ρ hu₀
  let v' := pfxQ1.freshVar
  have hv' : v' ∉ pfxQ1.allVars := pfxQ1.freshVar_not_mem
  have hv'U : v' ∉ pfxQ1.univVars := fun h => hv' (Finset.mem_union_left _ h)
  have hv'E : v' ∉ pfxQ1.existVars := fun h => hv' (Finset.mem_union_right _ h)
  let α' := α.map (fun l => (ρ l.1, l.2))
  have hα'U : ∀ l ∈ α', l.1 ∈ pfxQ1.univVars := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact hext1.1 (hρU k.1 (hαU k hk))
  have heBn_in : eB.negate.1 ∈ pfxQ1.allVars := by
    simpa [Std.Sat.Literal.negate] using heB.var_in_allVars
  have hgIE := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfxQ1) (π₁ := π₁)
    (α := α') (v := v') (y₁ := eB.negate) (y₂ := eB.negate)
    hφ hπ₁v (hg.1.trans hext1) hv' hα'U heBn_in heBn_in
  set pfxQ2 := pfxQ1.addExist v' (indExtDepSet pfxQ1 α' [eB.negate.negate, eB.negate.negate])
    hv'U hv'E (indExtDepSet_subset_univ _ _ _)
  set π₂ := indExtNandClause3 α' v' eB.negate eB.negate ::
    indExtNandClause2 α' v' eB.negate :: indExtNandClause1 α' v' eB.negate :: π₁
  have hπ₂v := hgIE.varsInPrefix hπ₁v
  have hext2 : pfxQ1.Extends pfxQ2 := hgIE.1
  have hdv' : pfxQ2.deps v' = (indExtDepSet pfx1 α Y).image ρ := by
    simp only [pfxQ2, DQBFPrefix.addExist_deps_eq, Function.update_self]
    ext u
    simp only [indExtDepSet_eq_sdiff, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_toFinset, List.mem_map, Finset.mem_image, α']
    constructor
    · rintro ⟨⟨k, rfl | rfl, hu⟩, hna⟩
      · have hu' : u ∈ pfxQ1.depSet eB.1 := by simpa [Std.Sat.Literal.negate] using hu
        rw [hdep_eB, Finset.mem_image] at hu'
        obtain ⟨u₀, hu₀, rfl⟩ := hu'
        refine ⟨u₀, ⟨(DQBFPrefix.mem_litListDeps pfx1).1 hu₀, fun h => hna ?_⟩, rfl⟩
        obtain ⟨l, hl, hlu⟩ := h; exact ⟨(ρ l.1, l.2), ⟨l, hl, rfl⟩, congrArg ρ hlu⟩
      · have hu' : u ∈ pfxQ1.depSet eB.1 := by simpa [Std.Sat.Literal.negate] using hu
        rw [hdep_eB, Finset.mem_image] at hu'
        obtain ⟨u₀, hu₀, rfl⟩ := hu'
        refine ⟨u₀, ⟨(DQBFPrefix.mem_litListDeps pfx1).1 hu₀, fun h => hna ?_⟩, rfl⟩
        obtain ⟨l, hl, hlu⟩ := h; exact ⟨(ρ l.1, l.2), ⟨l, hl, rfl⟩, congrArg ρ hlu⟩
    · rintro ⟨u₀, ⟨hu₀, hna⟩, rfl⟩
      have hu₀' : u₀ ∈ pfx1.litListDeps Y := (DQBFPrefix.mem_litListDeps pfx1).2 hu₀
      refine ⟨⟨eB.negate.negate, Or.inl rfl, ?_⟩, fun h => hna ?_⟩
      · have : ρ u₀ ∈ pfxQ1.depSet eB.1 := by rw [hdep_eB]; exact Finset.mem_image_of_mem ρ hu₀'
        simpa [Std.Sat.Literal.negate] using this
      · obtain ⟨_, ⟨l, hl, rfl⟩, hlu⟩ := h
        have hu₀U : u₀ ∈ pfx1.univVars := pfx1.litListDeps_subset_univ Y hu₀'
        exact ⟨l, hl, hρInj l.1 (Finset.mem_union_left _ (hαU l hl)) u₀
          (Finset.mem_union_left _ hu₀U) hlu⟩
  let ρ' := Function.update ρ v v'
  have hv1 : v ∉ pfx1.allVars := fun h => (Finset.mem_union.1 h).elim hvU hvE
  have hv0 : v ∉ pfx0.allVars := fun h =>
    (Finset.mem_union.1 (Finset.union_subset_union hext0.1 hext0.2.1 h)).elim hvU hvE
  have hform_eq : form = .imp (propConj (α.map litToProp)) (propIff (.atom v) B) := by
    cases isAnd <;> rfl
  have hForm_vars : propVars form ⊆ pfx1'.allVars := by
    intro w hw
    have hw' : w ∈ insert v ((α.map Prod.fst).toFinset ∪ (Y.map Prod.fst).toFinset) := by
      cases isAnd
      · exact propVars_indExtOrFormula_subset α v Y hw
      · exact propVars_indExtAndFormula_subset α v Y hw
    simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map] at hw'
    rcases hw' with hEq | ⟨l, hl, rfl⟩ | ⟨y, hy, rfl⟩
    · exact hEq ▸ Finset.mem_union_right _ (Finset.mem_insert_self v _)
    · exact Finset.mem_union_left _ (hαU l hl)
    · exact (Finset.union_subset_union (DQBFPrefix.extends_addExist _ _ _ _ _ _).1
        (DQBFPrefix.extends_addExist _ _ _ _ _ _).2.1) (hY y hy)
  have hForm_proj : projProp pfx1' form = form := projProp_of_vars_subset hForm_vars
  have hForm_in_Q2 : ∀ w ∈ propVars form, ρ' w ∈ pfxQ2.allVars := fun w hw => by
    have hw1' := hForm_vars hw
    by_cases hwv : w = v
    · subst hwv; simp only [ρ', Function.update_self]
      exact Finset.mem_union_right _ (Finset.mem_insert_self v' _)
    · simp only [ρ', Function.update_of_ne hwv]
      have hw1 : w ∈ pfx1.allVars := by
        simp only [pfx1', DQBFPrefix.allVars_eq_union, DQBFPrefix.addExist_univVars,
      DQBFPrefix.addExist_existVars, Finset.mem_union,
          Finset.mem_insert] at hw1'
        rcases hw1' with h | rfl | h
        · exact Finset.mem_union_left _ h
        · exact absurd rfl hwv
        · exact Finset.mem_union_right _ h
      rcases Finset.mem_union.1 hw1 with hU | hE
      · exact Finset.mem_union_left _ ((hext1.trans hext2).1 (hρU w hU))
      · exact Finset.mem_union_right _ ((hext1.trans hext2).2.1 (hρE w hE).1)
  have hfE2 : f ∈ pfxQ2.existVars := (hext1.trans hext2).2.1 hfE
  have hfD2 : pfxQ2.deps f = ∅ := by rw [(hext1.trans hext2).2.2 f hfE, hfD]
  have hfC2 : [(f, false)] ∈ π₂ := (List.Subset.trans hgEB.subset hgIE.subset) hfC
  obtain ⟨pfxQ3, π₃, eF, hgEF, heF⟩ :=
    encodeProp form hφ hπ₂v ((hg.1.trans hext1).trans hext2) hfE2 hfD2 hfC2 hForm_in_Q2
  have hπ₃v := hgEF.varsInPrefix hπ₂v
  have hext3 : pfxQ2.Extends pfxQ3 := hgEF.1
  have heB' : NandEnc pfxQ3 π₃ f ρ' B eB :=
    (heB.mono (hext2.trans hext3) (List.Subset.trans hgIE.subset hgEF.subset)).congr_ren
      fun w hw => by
      rw [hvarsB] at hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      have hne : y.1 ≠ v := fun h => hv1 (h ▸ hY y hy)
      simp [ρ', Function.update_of_ne hne]
  have hα_neg_eq : α'.map Std.Sat.Literal.negate = α.map (fun l => (ρ' l.1, !l.2)) := by
    simp only [α', List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hne : l.1 ≠ v := fun h => hvU (h ▸ hαU l hl)
    simp [Std.Sat.Literal.negate, ρ', Function.update_of_ne hne]
  have hpos_imp : ImpliesIn π₃ (α.map (fun l => (ρ' l.1, !l.2)) ++ [(ρ' v, true), eB.negate]) := by
    have hmem : indExtNandClause1 α' v' eB.negate ∈ π₃ :=
      hgEF.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa [indExtNandClause1_eq_append, hα_neg_eq, ρ'] using ImpliesIn.of_mem hmem
  have hneg_imp : ImpliesIn π₃ (α.map (fun l => (ρ' l.1, !l.2)) ++ [(ρ' v, false), eB]) := by
    have hmem : indExtNandClause3 α' v' eB.negate eB.negate ∈ π₃ := hgEF.subset List.mem_cons_self
    have hnn : eB.negate.negate = eB := by rcases eB with ⟨w, b⟩; cases b <;> rfl
    refine (ImpliesIn.of_mem hmem).mono (fun _ x => x) fun k hk => ?_
    simp only [indExtNandClause3_eq_append, hα_neg_eq, hnn, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, ρ', Function.update_self] at hk ⊢
    rcases hk with h | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨π₄, hgFin, heF_imp⟩ :=
    impliesIn_of_indExtFormula (pfx0 := pfx0) (φ := φ) hπ₃v heB' (hform_eq ▸ heF) hpos_imp hneg_imp
  have hszF' : propSize form ≤ M := hszF
  have hszB : propSize B ≤ M := by
    rw [hform_eq, propSize_imp, propSize_propIff] at hszF'; omega
  have hlenα : α.length ≤ M := by
    have h1 := propSize_propConj_ge_length α
    rw [hform_eq, propSize_imp] at hszF'; omega
  have hextQ : pfxQ.Extends pfxQ3 := (hext1.trans hext2).trans hext3
  have hsubQ : π ⊆ π₄ :=
    List.Subset.trans (List.Subset.trans (List.Subset.trans hgEB.subset hgIE.subset)
      hgEF.subset) hgFin.subset
  refine ⟨pfxQ3, π₄, f, ρ', ((((hg.trans hgEB).trans hgIE).trans hgEF).trans hgFin).mono
    (by nlinarith), hextQ.2.1 hfE, by rw [hextQ.2.2 f hfE, hfD], hsubQ hfC,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hne : w ≠ v := fun h => hvU (h ▸ hw)
    simp only [ρ', Function.update_of_ne hne]; exact hextQ.1 (hρU w hw)
  · intro y hy
    simp only [pfx1', DQBFPrefix.addExist_existVars, Finset.mem_insert] at hy
    rcases hy with hyEq | hy
    · subst y
      simp only [ρ', Function.update_self, pfx1', DQBFPrefix.addExist_deps_eq]
      refine ⟨hext3.2.1 (Finset.mem_insert_self v' _), ?_⟩
      rw [hext3.2.2 v' (Finset.mem_insert_self v' _), hdv']
      refine Finset.image_congr fun u hu => ?_
      have hne : u ≠ v := fun h => hvU (h ▸ indExtDepSet_subset_univ pfx1 α Y hu)
      simp [Function.update_of_ne hne]
    · have hne : y ≠ v := fun h => hvE (h ▸ hy)
      simp only [ρ', Function.update_of_ne hne, pfx1', DQBFPrefix.addExist_deps_eq]
      refine ⟨hextQ.2.1 (hρE y hy).1, ?_⟩
      rw [hextQ.2.2 _ (hρE y hy).1, (hρE y hy).2]
      refine Finset.image_congr fun u hu => ?_
      have hne' : u ≠ v := fun h => hvU (h ▸ pfx1.deps_subset y hu)
      simp [Function.update_of_ne hne']
  · intro w hw
    have hne : w ≠ v := fun h => hv0 (h ▸ hw)
    simp [ρ', Function.update_of_ne hne, hρ0 w hw]
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 : v₁ = v ∨ v₁ ∈ pfx1.allVars := by
      simpa [pfx1', DQBFPrefix.allVars_eq_union] using hv₁
    have h2 : v₂ = v ∨ v₂ ∈ pfx1.allVars := by
      simpa [pfx1', DQBFPrefix.allVars_eq_union] using hv₂
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h1.trans h2.symm
    · exfalso
      have hne : v₂ ≠ v := fun h => hv1 (h ▸ h2)
      rw [h1] at heq
      simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
      rcases Finset.mem_union.1 h2 with hU | hE
      · exact hv' (heq ▸ Finset.mem_union_left _ (hext1.1 (hρU v₂ hU)))
      · exact hv' (heq ▸ Finset.mem_union_right _ (hext1.2.1 (hρE v₂ hE).1))
    · exfalso
      have hne : v₁ ≠ v := fun h => hv1 (h ▸ h1)
      rw [h2] at heq
      simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
      rcases Finset.mem_union.1 h1 with hU | hE
      · exact hv' (heq.symm ▸ Finset.mem_union_left _ (hext1.1 (hρU v₁ hU)))
      · exact hv' (heq.symm ▸ Finset.mem_union_right _ (hext1.2.1 (hρE v₁ hE).1))
    · have hne1 : v₁ ≠ v := fun h => hv1 (h ▸ h1)
      have hne2 : v₂ ≠ v := fun h => hv1 (h ▸ h2)
      simp only [ρ', Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
      exact hρInj v₁ h1 v₂ h2 heq
  · intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · rw [hForm_proj]
      exact ⟨eF, heF.mono (DQBFPrefix.Extends.refl _) hgFin.subset, heF_imp⟩
    · obtain ⟨eD, heD, himpD⟩ := hL D hD
      have hproj : projProp pfx1' D = projProp pfx1 D := by
        refine projProp_congr_prefix fun w hw => ?_
        have hne : w ≠ v := fun h => hlv D hD (h ▸ hw)
        simp [pfx1', DQBFPrefix.allVars_eq_union, hne]
      rw [hproj]
      refine ⟨eD, (heD.mono hextQ hsubQ).congr_ren fun w hw => ?_,
        himpD.mono hsubQ (fun _ x => x)⟩
      have hne : w ≠ v := fun h =>
        hlv D hD (h ▸ (Finset.mem_inter.1 (propVars_projProp_subset pfx1 D hw)).1)
      simp [ρ', Function.update_of_ne hne]

private theorem simStep_forallRed {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {L₁ : List (Proposition ℕ)} {M s₁ : ℕ} {A : Proposition ℕ} {u : ℕ} {b : Bool}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) (hM1 : 1 ≤ M)
    (hA : A ∈ L₁) (hu : u ∈ pfx1.univVars)
    (hnd : ∀ x ∈ propVars A, x ∈ pfx1.existVars → u ∉ pfx1.deps x)
    (hszA : propSize A ≤ M)
    (st : SimState pfx0 φ pfx1 L₁ (5 + 1024 * M * s₁)) :
    SimState pfx0 φ pfx1 (propSubstVar u (boolToProp b) A :: L₁) (5 + 1024 * M * (s₁ + 1)) := by
  rcases st with ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
  have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  obtain ⟨e₁, he₁, himp1⟩ := hL A hA
  have hproj_sub : projProp pfx1 (propSubstVar u (boolToProp b) A) =
      propSubstVar u (boolToProp b) (projProp pfx1 A) :=
    projProp_propSubstVar_bool (Finset.mem_union_left _ hu) b A
  have hsub_in_Q : ∀ w ∈ propVars (propSubstVar u (boolToProp b) (projProp pfx1 A)),
      ρ w ∈ pfxQ.allVars := fun w hw => by
    rw [propVars_propSubstVar_bool] at hw
    have hw1 : w ∈ pfx1.allVars :=
      (Finset.mem_inter.1 (propVars_projProp_subset pfx1 A (Finset.mem_erase.1 hw).2)).2
    rcases Finset.mem_union.1 hw1 with hU | hE
    · exact Finset.mem_union_left _ (hρU w hU)
    · exact Finset.mem_union_right _ (hρE w hE).1
  obtain ⟨pfxQ1, π₁, e₂, hgE, he₂⟩ :=
    encodeProp (propSubstVar u (boolToProp b) (projProp pfx1 A)) hφ hπv hg.1 hfE hfD hfC hsub_in_Q
  have hπ₁v := hgE.varsInPrefix hπv
  have hext1 : pfxQ.Extends pfxQ1 := hgE.1
  obtain ⟨π₂, hgSub, h12, _⟩ := nandEnc_subst_bool (pfx0 := pfx0) (φ := φ) u b hπ₁v
    (he₁.mono hext1 hgE.subset) he₂
  have hπ₂v := hgSub.varsInPrefix hπ₁v
  have hr_a : ImpliesIn π₂ ((e₁.1, true) :: [(ρ u, !b), e₂]) := by
    rcases e₁ with ⟨v₁, b₁⟩
    cases b₁
    · exact h12
    · exact himp1.mono (List.Subset.trans hgE.subset hgSub.subset) fun k hk => by
        rw [List.mem_singleton.1 hk]; exact List.mem_cons_self
  have hr_b : ImpliesIn π₂ ((e₁.1, false) :: [(ρ u, !b), e₂]) := by
    rcases e₁ with ⟨v₁, b₁⟩
    cases b₁
    · exact himp1.mono (List.Subset.trans hgE.subset hgSub.subset) fun k hk => by
        rw [List.mem_singleton.1 hk]; exact List.mem_cons_self
    · exact h12
  obtain ⟨π₃, hgRes, himpU⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₂v hr_a hr_b
  have hπ₃v := hgRes.varsInPrefix hπ₂v
  have hnotDep : ρ u ∉ pfxQ1.depSet e₂.1 := by
    rw [he₂.depSet_eq, Finset.mem_biUnion]
    rintro ⟨w, hw, hru⟩
    rw [propVars_propSubstVar_bool, Finset.mem_erase] at hw
    obtain ⟨hwne, hwP⟩ := hw
    obtain ⟨hwA, hw1⟩ := Finset.mem_inter.1 (propVars_projProp_subset pfx1 A hwP)
    rcases Finset.mem_union.1 hw1 with hU | hE
    · rw [pfxQ1.depSet_univ (hext1.1 (hρU w hU)), Finset.mem_singleton] at hru
      exact hwne (hρInj w hw1 u (Finset.mem_union_left _ hu) hru.symm)
    · rw [pfxQ1.depSet_exist (hext1.2.1 (hρE w hE).1), hext1.2.2 _ (hρE w hE).1,
        (hρE w hE).2, Finset.mem_image] at hru
      obtain ⟨u₀, hu₀, hru₀⟩ := hru
      have heq := hρInj u₀ (Finset.mem_union_left _ (pfx1.deps_subset w hu₀)) u
        (Finset.mem_union_left _ hu) hru₀
      exact hnd w hwA hE (heq ▸ hu₀)
  have he2_ne_u : e₂.1 ≠ ρ u := fun heq => hnotDep (by
    rw [heq, pfxQ1.depSet_univ (hext1.1 (hρU u hu))]; exact Finset.mem_singleton_self _)
  have hnotTaut : ¬ ∃ k : Literal ℕ, k ∈ [(ρ u, !b), e₂] ∧ k.negate ∈ [(ρ u, !b), e₂] := by
    rintro ⟨k, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · subst k; cases b <;> simp [Std.Sat.Literal.negate] at h2
    · subst k; exact he2_ne_u (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2.symm)
    · subst k; exact he2_ne_u (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2)
    · subst k; rcases e₂ with ⟨ve, be⟩; cases be <;> simp [Std.Sat.Literal.negate] at h2
  obtain ⟨D, hD3, hDsub⟩ := himpU.resolve_left hnotTaut
  have hnotOpp : (ρ u, !!b) ∉ D := fun h => by
    have h' := hDsub h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h'
    · cases b <;> simp at h'
    · exact he2_ne_u (congrArg Prod.fst h'.symm)
  have hDnd : ∀ l ∈ D, l.1 ∈ pfxQ1.existVars → ρ u ∉ pfxQ1.deps l.1 := fun l hl hlE => by
    have h' := hDsub hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl
    · exact absurd hlE (Finset.disjoint_left.1 pfxQ1.disjoint (hext1.1 (hρU u hu)))
    · rwa [← pfxQ1.depSet_exist hlE]
  have hgRed := IndExtQUResGrows.addRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfxQ1) (π₁ := π₃)
    (!b) hD3 (hext1.1 (hρU u hu)) hnotOpp hDnd (hπ₃v D hD3)
  have himp2 : ImpliesIn (D.filter (· ≠ (ρ u, !b)) :: π₃) [e₂] := by
    refine Or.inr ⟨D.filter (· ≠ (ρ u, !b)), List.mem_cons_self, fun l hl => ?_⟩
    obtain ⟨hlD, hlne⟩ := List.mem_filter.1 hl
    simp only [decide_eq_true_eq] at hlne
    rcases List.mem_cons.1 (hDsub hlD) with h | h
    · exact absurd h hlne
    · exact h
  have hszP : propSize (projProp pfx1 A) ≤ M := by rw [propSize_projProp]; exact hszA
  have hszSub : propSize (propSubstVar u (boolToProp b) (projProp pfx1 A)) ≤ 3 * M :=
    (propSize_propSubstVar_bool_le u b _).trans (Nat.mul_le_mul_left 3 hszP)
  have hsubQ : π ⊆ D.filter (· ≠ (ρ u, !b)) :: π₃ :=
    List.Subset.trans (List.Subset.trans (List.Subset.trans hgE.subset hgSub.subset)
      hgRes.subset) hgRed.subset
  refine ⟨pfxQ1, D.filter (· ≠ (ρ u, !b)) :: π₃, f, ρ,
    ((((hg.trans hgE).trans hgSub).trans hgRes).trans hgRed).mono (by nlinarith),
    hext1.2.1 hfE, by rw [hext1.2.2 f hfE, hfD], hsubQ hfC,
    fun w hw => hext1.1 (hρU w hw),
    fun x hx => ⟨hext1.2.1 (hρE x hx).1, by rw [hext1.2.2 _ (hρE x hx).1, (hρE x hx).2]⟩,
    hρ0, hρInj, fun B hB => ?_⟩
  rcases List.mem_cons.1 hB with rfl | hB
  · rw [hproj_sub]
    exact ⟨e₂, he₂.mono (DQBFPrefix.Extends.refl _)
      (List.Subset.trans (List.Subset.trans hgSub.subset hgRes.subset) hgRed.subset), himp2⟩
  · obtain ⟨eB, heB, himpB⟩ := hL B hB
    exact ⟨eB, heB.mono hext1 hsubQ, himpB.mono hsubQ (fun _ x => x)⟩

/-- **Theorem 3 (backward direction, `mainlncs.tex:948`)**: repaired `IndExt QU-Res` p-simulates
`IndExtFrege + ∀red` on CNF DQBFs in `O((maxLineSize L + 1) * (s + 1))` steps. -/
theorem indExtQURes_psim_indExtFrege :
    ∃ k : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ : CNF ℕ} {L : List (Proposition ℕ)} {s : ℕ},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      IndExtFregeProof pfx0 (φ.map clauseToProp) pfx L s →
      Proposition.falsum ∈ L →
      ∃ pfx' π s',
        s' ≤ k * (maxLineSize L + 1) * (s + 1) ∧
        IndExtQUResProof pfx0 φ pfx' π s' ∧
        [] ∈ π := by
  refine ⟨1040, fun {pfx0 pfx φ L s} hφ hproof hbot => ?_⟩
  set M := maxLineSize L + 1
  have hM1 : 1 ≤ M := by omega
  have hsim : ∀ {pfx1 : DQBFPrefix ℕ} {L₁ : List (Proposition ℕ)} {s₁ : ℕ},
      IndExtFregeProof pfx0 (φ.map clauseToProp) pfx1 L₁ s₁ →
      (∀ A ∈ L₁, propSize A ≤ M) →
      SimState pfx0 φ pfx1 L₁ (5 + 1024 * M * s₁) := by
    intro pfx1 L₁ s₁ hp
    induction hp with
    | nil =>
      intro _
      obtain ⟨pfxQ, π, f, hg, hfE, hfD, hfC⟩ := init_false_const hφ
      exact ⟨pfxQ, π, f, id, hg.mono (by simp), hfE, hfD, hfC,
        fun u hu => hg.1.1 hu,
        fun x hx => ⟨hg.1.2.1 hx, by simp only [id_eq]; rw [hg.1.2.2 x hx]; simp⟩,
        fun _ _ => rfl, fun _ _ _ _ h => h, by simp⟩
    | @axiomLine pfx1 L₁ s₁ A hprev hA ih =>
      intro hsz
      rcases ih (fun B hB => hsz B (List.mem_cons_of_mem _ hB)) with
        ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
      have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨C, hCφ, rfl⟩ := List.mem_map.1 hA
      have hCv0 : ∀ l ∈ C, l.1 ∈ pfx0.allVars := hφ C hCφ
      have hext0 := hprev.prefix_extends
      have hC_proj : projProp pfx1 (clauseToProp C) = clauseToProp C := by
        refine projProp_of_vars_subset fun v hv => ?_
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
        exact (Finset.union_subset_union hext0.1 hext0.2.1) (hCv0 l hl)
      have hC_in_Q : ∀ w ∈ propVars (clauseToProp C), ρ w ∈ pfxQ.allVars := fun w hw => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
        rw [hρ0 l.1 (hCv0 l hl)]
        exact (Finset.union_subset_union hg.1.1 hg.1.2.1) (hCv0 l hl)
      obtain ⟨pfxQ1, π₁, eC, hgE, heC⟩ :=
        encodeProp (clauseToProp C) hφ hπv hg.1 hfE hfD hfC hC_in_Q
      have hπ₁v := hgE.varsInPrefix hπv
      have hCvQ1 : ∀ l ∈ C, l.1 ∈ pfxQ1.allVars := fun l hl =>
        (Finset.union_subset_union (hg.1.trans hgE.1).1 (hg.1.trans hgE.1).2.1) (hCv0 l hl)
      have hgAx := IndExtQUResGrows.addAx (pfx0 := pfx0) (φ := φ) (pfx1 := pfxQ1) (π₁ := π₁)
        hCφ hCvQ1
      have hC_ren : C.map (fun l => (ρ l.1, l.2)) = C := by
        calc C.map (fun l => (ρ l.1, l.2)) = C.map id :=
              List.map_congr_left fun l hl => by simp [hρ0 l.1 (hCv0 l hl)]
          _ = C := List.map_id C
      have hπ₂v := hgAx.varsInPrefix hπ₁v
      obtain ⟨π₃, hgCl, heC_imp⟩ := impliesIn_of_clauseToProp (pfx0 := pfx0) (φ := φ) hπ₂v
        (heC.mono (DQBFPrefix.Extends.refl _) hgAx.subset)
        (by rw [hC_ren, List.append_nil]; exact ImpliesIn.of_mem List.mem_cons_self)
      have hszC : propSize (clauseToProp C) ≤ M := hsz _ List.mem_cons_self
      have hlenC : C.length ≤ propSize (clauseToProp C) := by
        have haux : ∀ D : Clause ℕ, D.length ≤ propSize (clauseToProp D) := fun D => by
          induction D with
          | nil => simp [clauseToProp_nil]
          | cons l rest ihc =>
            simp only [clauseToProp_cons, propSize_or, List.length_cons]
            have := one_le_propSize (litToProp l); omega
        exact haux C
      have hextQ : pfxQ.Extends pfxQ1 := hgE.1
      refine ⟨pfxQ1, π₃, f, ρ, (((hg.trans hgE).trans hgAx).trans hgCl).mono (by nlinarith),
        hextQ.2.1 hfE, by rw [hextQ.2.2 f hfE, hfD],
        (List.Subset.trans hgE.subset (List.Subset.trans hgAx.subset hgCl.subset)) hfC,
        fun u hu => hextQ.1 (hρU u hu),
        fun x hx => ⟨hextQ.2.1 (hρE x hx).1, by rw [hextQ.2.2 _ (hρE x hx).1, (hρE x hx).2]⟩,
        hρ0, hρInj, fun B hB => ?_⟩
      rcases List.mem_cons.1 hB with rfl | hB
      · rw [hC_proj]
        exact ⟨eC, heC.mono (DQBFPrefix.Extends.refl _) (List.Subset.trans hgAx.subset hgCl.subset),
          heC_imp⟩
      · obtain ⟨eB, heB, himpB⟩ := hL B hB
        exact ⟨eB, heB.mono hextQ
          (List.Subset.trans hgE.subset (List.Subset.trans hgAx.subset hgCl.subset)),
          himpB.mono (List.Subset.trans hgE.subset (List.Subset.trans hgAx.subset hgCl.subset))
            (fun _ x => x)⟩
    | @fregeAx pfx1 L₁ s₁ A _ hax ih =>
      intro hsz
      rcases ih (fun B hB => hsz B (List.mem_cons_of_mem _ hB)) with
        ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
      have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      have hA_in_Q : ∀ w ∈ propVars (projProp pfx1 A), ρ w ∈ pfxQ.allVars := fun w hw => by
        have hw1 : w ∈ pfx1.allVars := (Finset.mem_inter.1 (propVars_projProp_subset pfx1 A hw)).2
        rcases Finset.mem_union.1 hw1 with hU | hE
        · exact Finset.mem_union_left _ (hρU w hU)
        · exact Finset.mem_union_right _ (hρE w hE).1
      obtain ⟨pfxQ1, π₁, eA, hgE, heA⟩ :=
        encodeProp (projProp pfx1 A) hφ hπv hg.1 hfE hfD hfC hA_in_Q
      have hπ₁v := hgE.varsInPrefix hπv
      obtain ⟨π₂, hgAx, himpA⟩ :=
        impliesIn_of_fregeAx (pfx0 := pfx0) (φ := φ) hπ₁v (projProp_isAxiom hax) heA
      have hszA : propSize (projProp pfx1 A) ≤ M := by
        rw [propSize_projProp]; exact hsz A List.mem_cons_self
      have hextQ : pfxQ.Extends pfxQ1 := hgE.1
      refine ⟨pfxQ1, π₂, f, ρ, ((hg.trans hgE).trans hgAx).mono (by nlinarith), hextQ.2.1 hfE,
        by rw [hextQ.2.2 f hfE, hfD], (List.Subset.trans hgE.subset hgAx.subset) hfC,
        fun u hu => hextQ.1 (hρU u hu),
        fun x hx => ⟨hextQ.2.1 (hρE x hx).1, by rw [hextQ.2.2 _ (hρE x hx).1, (hρE x hx).2]⟩,
        hρ0, hρInj, fun B hB => ?_⟩
      rcases List.mem_cons.1 hB with rfl | hB
      · exact ⟨eA, heA.mono (DQBFPrefix.Extends.refl _) hgAx.subset, himpA⟩
      · obtain ⟨eB, heB, himpB⟩ := hL B hB
        exact ⟨eB, heB.mono hextQ (List.Subset.trans hgE.subset hgAx.subset),
          himpB.mono (List.Subset.trans hgE.subset hgAx.subset) (fun _ x => x)⟩
    | @mp pfx1 L₁ s₁ A B _ hA hAB ih =>
      intro hsz
      rcases ih (fun D hD => hsz D (List.mem_cons_of_mem _ hD)) with
        ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
      have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨eAB, heAB, himpAB⟩ := hL (.imp A B) hAB
      obtain ⟨eA, heA, himpA⟩ := hL A hA
      change NandEnc pfxQ π f ρ (.imp (projProp pfx1 A) (projProp pfx1 B)) eAB at heAB
      cases heAB with
      | @imp _ _ l₁ l₂ g hA' hB hgGate _ _ =>
        obtain ⟨π₂, hgEq, hA12, _⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπv heA hA'
        have hπ₂v := hgEq.varsInPrefix hπv
        let Γ : List (Clause ℕ) :=
          [[(g, true)], [(g, false), l₁.negate, l₂], [eA], [eA.negate, l₁]]
        have hnn : ∀ y : Literal ℕ, y.negate.negate = y := fun ⟨w, b⟩ => by cases b <;> rfl
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl
          · exact himpAB.mono hgEq.subset (fun _ x => x)
          · simpa [hnn] using ImpliesIn.of_mem (hgEq.subset hgGate.2.2)
          · exact himpA.mono hgEq.subset (fun _ x => x)
          · exact hA12
        obtain ⟨π₃, hgMP, himpB⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [g, eA.1, l₁.1] [l₂] hπ₂v hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have h1 := hτ [(g, true)] (by simp [Γ])
            have h2 := hτ [(g, false), l₁.negate, l₂] (by simp [Γ])
            have h3 := hτ [eA] (by simp [Γ])
            have h4 := hτ [eA.negate, l₁] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_negate] at h1 h2 h3 h4 ⊢
            have hp : Literal.eval τ (g, true) = τ g := rfl
            have hn : Literal.eval τ (g, false) = !(τ g) := by
              simp [Literal.eval]
            rw [hp] at h1; rw [hn] at h2
            cases htg : τ g <;> cases hte : Literal.eval τ eA <;> cases htl : Literal.eval τ l₁ <;>
              simp_all
        have hszA : propSize (projProp pfx1 A) ≤ M := by
          rw [propSize_projProp]; exact hsz A (List.mem_cons_of_mem _ hA)
        have hsub : π ⊆ π₃ := List.Subset.trans hgEq.subset hgMP.subset
        refine ⟨pfxQ, π₃, f, ρ, ((hg.trans hgEq).trans hgMP).mono (by simp; nlinarith), hfE, hfD,
          hsub hfC, hρU, hρE, hρ0, hρInj, fun D hD => ?_⟩
        rcases List.mem_cons.1 hD with rfl | hD
        · exact ⟨l₂, hB.mono (DQBFPrefix.Extends.refl _) hsub, himpB⟩
        · obtain ⟨eD, heD, himpD⟩ := hL D hD
          exact ⟨eD, heD.mono (DQBFPrefix.Extends.refl _) hsub, himpD.mono hsub (fun _ x => x)⟩
    | @weakenUniv pfx1 L₁ s₁ u hprev huU huE hφu hlu ih =>
      intro hsz
      rcases ih hsz with ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
      have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      let u' := pfxQ.freshVar
      have hu' : u' ∉ pfxQ.allVars := pfxQ.freshVar_not_mem
      have hu'E : u' ∉ pfxQ.existVars := fun h => hu' (Finset.mem_union_right _ h)
      have hgW := IndExtQUResGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ) (pfx1 := pfxQ) (π₁ := π)
        hφ hπv hg.1 hu'
      set pfxQ1 := pfxQ.addUniv u' hu'E
      let ρ' := Function.update ρ u u'
      have hext0 := hprev.prefix_extends
      have hu0 : u ∉ pfx0.allVars := fun h =>
        (Finset.mem_union.1 (Finset.union_subset_union hext0.1 hext0.2.1 h)).elim huU huE
      have hu1 : u ∉ pfx1.allVars := fun h => (Finset.mem_union.1 h).elim huU huE
      have hextQ : pfxQ.Extends pfxQ1 := hgW.1
      refine ⟨pfxQ1, π, f, ρ', (hg.trans hgW).mono (by nlinarith), hextQ.2.1 hfE,
        by rw [hextQ.2.2 f hfE, hfD], hfC, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [DQBFPrefix.addUniv_univVars, Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp [ρ', pfxQ1]
        · have hne : w ≠ u := fun h => huU (h ▸ hw)
          simp only [ρ', Function.update_of_ne hne]; exact hextQ.1 (hρU w hw)
      · intro x hx
        have hne : x ≠ u := fun h => huE (h ▸ hx)
        simp only [DQBFPrefix.addUniv_existVars, DQBFPrefix.addUniv_deps, ρ',
          Function.update_of_ne hne] at hx ⊢
        refine ⟨hextQ.2.1 (hρE x hx).1, ?_⟩
        rw [hextQ.2.2 _ (hρE x hx).1, (hρE x hx).2]
        refine Finset.image_congr fun w hw => ?_
        have hwu : w ≠ u := fun h => huU (h ▸ pfx1.deps_subset x hw)
        simp [Function.update_of_ne hwu]
      · intro v hv
        have hne : v ≠ u := fun h => hu0 (h ▸ hv)
        simp [ρ', Function.update_of_ne hne, hρ0 v hv]
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : v₁ = u ∨ v₁ ∈ pfx1.allVars := by
          simpa [DQBFPrefix.allVars_eq_union] using hv₁
        have h2 : v₂ = u ∨ v₂ ∈ pfx1.allVars := by
          simpa [DQBFPrefix.allVars_eq_union] using hv₂
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exfalso
          have hne : v₂ ≠ u := fun h => hu1 (h ▸ h2)
          rw [h1] at heq
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
          rcases Finset.mem_union.1 h2 with hU | hE
          · exact hu' (heq ▸ Finset.mem_union_left _ (hρU v₂ hU))
          · exact hu' (heq ▸ Finset.mem_union_right _ (hρE v₂ hE).1)
        · exfalso
          have hne : v₁ ≠ u := fun h => hu1 (h ▸ h1)
          rw [h2] at heq
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
          rcases Finset.mem_union.1 h1 with hU | hE
          · exact hu' (heq.symm ▸ Finset.mem_union_left _ (hρU v₁ hU))
          · exact hu' (heq.symm ▸ Finset.mem_union_right _ (hρE v₁ hE).1)
        · have hne1 : v₁ ≠ u := fun h => hu1 (h ▸ h1)
          have hne2 : v₂ ≠ u := fun h => hu1 (h ▸ h2)
          simp only [ρ', Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
          exact hρInj v₁ h1 v₂ h2 heq
      · intro B hB
        obtain ⟨eB, heB, himpB⟩ := hL B hB
        have hproj : projProp (pfx1.addUniv u huE) B = projProp pfx1 B := by
          refine projProp_congr_prefix fun w hw => ?_
          have hne : w ≠ u := fun h => hlu B hB (h ▸ hw)
          simp [DQBFPrefix.allVars_eq_union, hne]
        rw [hproj]
        refine ⟨eB, (heB.mono hextQ (fun _ x => x)).congr_ren fun w hw => ?_, himpB⟩
        have hne : w ≠ u := fun h =>
          hlu B hB (h ▸ (Finset.mem_inter.1 (propVars_projProp_subset pfx1 B hw)).1)
        simp [ρ', Function.update_of_ne hne]
    | @weakenExist pfx1 L₁ s₁ x D hprev hxU hxE hD hφx hlx ih =>
      intro hsz
      rcases ih hsz with ⟨pfxQ, π, f, ρ, hg, hfE, hfD, hfC, hρU, hρE, hρ0, hρInj, hL⟩
      have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      let x' := pfxQ.freshVar
      have hx' : x' ∉ pfxQ.allVars := pfxQ.freshVar_not_mem
      have hx'U : x' ∉ pfxQ.univVars := fun h => hx' (Finset.mem_union_left _ h)
      have hx'E : x' ∉ pfxQ.existVars := fun h => hx' (Finset.mem_union_right _ h)
      have hD' : D.image ρ ⊆ pfxQ.univVars := fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw; exact hρU u (hD hu)
      have hgW := IndExtQUResGrows.addWeakenExist (pfx0 := pfx0) (φ := φ) (pfx1 := pfxQ) (π₁ := π)
        hφ hπv hg.1 hx' hD'
      set pfxQ1 := pfxQ.addExist x' (D.image ρ) hx'U hx'E hD'
      let ρ' := Function.update ρ x x'
      have hext0 := hprev.prefix_extends
      have hx0 : x ∉ pfx0.allVars := fun h =>
        (Finset.mem_union.1 (Finset.union_subset_union hext0.1 hext0.2.1 h)).elim hxU hxE
      have hx1 : x ∉ pfx1.allVars := fun h => (Finset.mem_union.1 h).elim hxU hxE
      have hextQ : pfxQ.Extends pfxQ1 := hgW.1
      refine ⟨pfxQ1, π, f, ρ', (hg.trans hgW).mono (by nlinarith), hextQ.2.1 hfE,
        by rw [hextQ.2.2 f hfE, hfD], hfC, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        have hne : w ≠ x := fun h => hxU (h ▸ hw)
        simp only [ρ', Function.update_of_ne hne]; exact hextQ.1 (hρU w hw)
      · intro y hy
        simp only [DQBFPrefix.addExist_existVars, Finset.mem_insert] at hy
        rcases hy with hyEq | hy
        · subst y
          simp only [ρ', Function.update_self, DQBFPrefix.addExist_existVars,
            DQBFPrefix.addExist_deps_eq, pfxQ1]
          refine ⟨Finset.mem_insert_self _ _, Finset.image_congr fun u hu => ?_⟩
          have hne : u ≠ x := fun h => hxU (h ▸ hD hu)
          simp [Function.update_of_ne hne]
        · have hne : y ≠ x := fun h => hxE (h ▸ hy)
          simp only [ρ', Function.update_of_ne hne, DQBFPrefix.addExist_deps_eq]
          refine ⟨hextQ.2.1 (hρE y hy).1, ?_⟩
          rw [hextQ.2.2 _ (hρE y hy).1, (hρE y hy).2]
          refine Finset.image_congr fun u hu => ?_
          have hne' : u ≠ x := fun h => hxU (h ▸ pfx1.deps_subset y hu)
          simp [Function.update_of_ne hne']
      · intro v hv
        have hne : v ≠ x := fun h => hx0 (h ▸ hv)
        simp [ρ', Function.update_of_ne hne, hρ0 v hv]
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : v₁ = x ∨ v₁ ∈ pfx1.allVars := by
          simpa [DQBFPrefix.allVars_eq_union] using hv₁
        have h2 : v₂ = x ∨ v₂ ∈ pfx1.allVars := by
          simpa [DQBFPrefix.allVars_eq_union] using hv₂
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exfalso
          have hne : v₂ ≠ x := fun h => hx1 (h ▸ h2)
          rw [h1] at heq
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
          rcases Finset.mem_union.1 h2 with hU | hE
          · exact hx' (heq ▸ Finset.mem_union_left _ (hρU v₂ hU))
          · exact hx' (heq ▸ Finset.mem_union_right _ (hρE v₂ hE).1)
        · exfalso
          have hne : v₁ ≠ x := fun h => hx1 (h ▸ h1)
          rw [h2] at heq
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at heq
          rcases Finset.mem_union.1 h1 with hU | hE
          · exact hx' (heq.symm ▸ Finset.mem_union_left _ (hρU v₁ hU))
          · exact hx' (heq.symm ▸ Finset.mem_union_right _ (hρE v₁ hE).1)
        · have hne1 : v₁ ≠ x := fun h => hx1 (h ▸ h1)
          have hne2 : v₂ ≠ x := fun h => hx1 (h ▸ h2)
          simp only [ρ', Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
          exact hρInj v₁ h1 v₂ h2 heq
      · intro B hB
        obtain ⟨eB, heB, himpB⟩ := hL B hB
        have hproj : projProp (pfx1.addExist x D hxU hxE hD) B = projProp pfx1 B := by
          refine projProp_congr_prefix fun w hw => ?_
          have hne : w ≠ x := fun h => hlx B hB (h ▸ hw)
          simp [DQBFPrefix.allVars_eq_union, hne]
        rw [hproj]
        refine ⟨eB, (heB.mono hextQ (fun _ x => x)).congr_ren fun w hw => ?_, himpB⟩
        have hne : w ≠ x := fun h =>
          hlx B hB (h ▸ (Finset.mem_inter.1 (propVars_projProp_subset pfx1 B hw)).1)
        simp [ρ', Function.update_of_ne hne]
    | @indExtAnd pfx1 L₁ s₁ α v Y hprev hvU hvE _ hlv hαU hY ih =>
      intro hsz
      exact simStep_indExt true hφ hM1 hprev.prefix_extends hvU hvE hlv hαU hY
        (ih fun B hB => hsz B (List.mem_cons_of_mem _ hB)) (hsz _ List.mem_cons_self)
    | @indExtOr pfx1 L₁ s₁ α v Y hprev hvU hvE _ hlv hαU hY ih =>
      intro hsz
      exact simStep_indExt false hφ hM1 hprev.prefix_extends hvU hvE hlv hαU hY
        (ih fun B hB => hsz B (List.mem_cons_of_mem _ hB)) (hsz _ List.mem_cons_self)
    | @forallRed pfx1 L₁ s₁ A u b _ hA hu hnd ih =>
      intro hsz
      exact simStep_forallRed hφ hM1 hA hu hnd (hsz A (List.mem_cons_of_mem _ hA))
        (ih fun B hB => hsz B (List.mem_cons_of_mem _ hB))
  rcases hsim hproof (fun A hA => (propSize_le_maxLineSize hA).trans (Nat.le_succ _)) with
    ⟨pfxQ, π, f, ρ, hg, _, _, hfC, _, _, _, _, hL⟩
  obtain ⟨eF, heF, himpF⟩ := hL .falsum hbot
  change NandEnc pfxQ π f ρ .falsum eF at heF
  cases heF with
  | falsum =>
    have hπv := hg.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
    obtain ⟨π', hgFin, hnil⟩ :=
      ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπv himpF (ImpliesIn.of_mem hfC)
    have hnil_mem : [] ∈ π' := by
      rcases hnil with ⟨l, hl, _⟩ | ⟨D, hD, hsub⟩
      · exact absurd hl List.not_mem_nil
      · obtain rfl : D = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
          absurd (hsub hl) List.not_mem_nil
        exact hD
    obtain ⟨s', hs', hpr⟩ := (hg.trans hgFin).2.2 0 .nil
    refine ⟨pfxQ, π', s', ?_, hpr, hnil_mem⟩
    dsimp only [M] at hs' ⊢
    nlinarith

/-- **Theorem 3 (`mainlncs.tex:948`)**: `IndExtFrege + ∀red` and repaired `IndExt QU-Res`
p-simulate each other on CNF DQBFs (full p-equivalence). -/
theorem indExtQURes_pequiv_indExtFrege :
    (∃ k B : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (Clause ℕ)} {s : ℕ},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      IndExtQUResProof pfx0 φ pfx π s → [] ∈ π →
      let W := indExtQUResMaxWidth π + 1
      ∃ L s',
        s' ≤ k * W * (s + 1) ∧
        IndExtFregeProof pfx0 (φ.map clauseToProp) pfx L s' ∧
        Proposition.falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * W) ∧
    (∃ k : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ : CNF ℕ} {L : List (Proposition ℕ)} {s : ℕ},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      IndExtFregeProof pfx0 (φ.map clauseToProp) pfx L s →
      Proposition.falsum ∈ L →
      ∃ pfx' π s',
        s' ≤ k * (maxLineSize L + 1) * (s + 1) ∧
        IndExtQUResProof pfx0 φ pfx' π s' ∧
        [] ∈ π) :=
  ⟨indExtFrege_psim_indExtQURes, indExtQURes_psim_indExtFrege⟩

end Papers.arxiv_2505_20069
