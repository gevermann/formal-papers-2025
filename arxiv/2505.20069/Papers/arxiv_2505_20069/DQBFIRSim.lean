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

public import Papers.arxiv_2505_20069.DQBFIRHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (`mainlncs.tex:778`): `DQBF-IR-calc` P-Simulation by `IndExtFrege + ∀red`

This module proves **Theorem 1** (`indExtFrege_psim_dqbfIR`, `mainlncs.tex:778`) with the sharp
repaired `O((dqbfIRWidth π + matrixWidth φ + 1)^2 * (π.length + 1))` bound.

## Main definitions

- `Papers.arxiv_2505_20069.encodeAnnClause`: maps an annotated clause to a propositional clause.

## Main results

- `Papers.arxiv_2505_20069.indExtFrege_psim_dqbfIR_grows`: `IndExtGrows` form of Theorem 1.
- `Papers.arxiv_2505_20069.indExtFrege_psim_dqbfIR`: **Theorem 1 (`mainlncs.tex:778`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### Theorem 1 (`mainlncs.tex:778`): `O((w + w_φ + 1)^2 * (l + 1))` p-simulation -/

/-- Encode an annotated clause using a mapping `ρ : (ℕ × Finset (Literal ℕ)) → ℕ` from annotated
existential variables `(x, α)` to fresh extension variables. -/
def encodeAnnClause (ρ : ℕ × Finset (Literal ℕ) → ℕ) (C : AnnClause ℕ) : Clause ℕ :=
  C.map (fun a => (ρ (a.lit.1, a.ann), a.lit.2))

@[simp] theorem encodeAnnClause_nil (ρ : ℕ × Finset (Literal ℕ) → ℕ) :
    encodeAnnClause ρ [] = [] := by
  simp [encodeAnnClause]

private theorem encodeAnnClause_filter_ne (ρ : ℕ × Finset (Literal ℕ) → ℕ)
    (C : AnnClause ℕ) (x : ℕ) (b : Bool) (τ : Finset (Literal ℕ))
    (hinj : ∀ a ∈ C, ρ (a.lit.1, a.ann) = ρ (x, τ) → (a.lit.1, a.ann) = (x, τ)) :
    encodeAnnClause ρ (C.filter (· ≠ ⟨(x, b), τ⟩)) =
      (encodeAnnClause ρ C).filter (· ≠ (ρ (x, τ), b)) := by
  induction C with
  | nil => rfl
  | cons a rest ih =>
    have hrest : ∀ a' ∈ rest, ρ (a'.lit.1, a'.ann) = ρ (x, τ) → (a'.lit.1, a'.ann) = (x, τ) :=
      fun a' ha' => hinj a' (List.mem_cons_of_mem _ ha')
    have hiff : (ρ (a.lit.1, a.ann), a.lit.2) ≠ (ρ (x, τ), b) ↔ a ≠ ⟨(x, b), τ⟩ := by
      obtain ⟨⟨ax, ab⟩, aα⟩ := a
      simp only [ne_eq, Prod.mk.injEq, AnnLit.ext_iff, not_and]
      refine ⟨fun h ⟨h1, h2⟩ h3 => h (congrArg ρ (Prod.ext h1 h3)) h2,
        fun h hρ hb => ?_⟩
      have hp := hinj ⟨(ax, ab), aα⟩ List.mem_cons_self hρ
      exact h ⟨congrArg Prod.fst hp, hb⟩ (congrArg Prod.snd hp)
    simp only [encodeAnnClause, List.filter_cons, List.map_cons]
    by_cases ha : a = ⟨(x, b), τ⟩
    · simp only [ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · have ha' : (ρ (a.lit.1, a.ann), a.lit.2) ≠ (ρ (x, τ), b) := hiff.2 ha
      simp only [ha, ha', ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
      exact congrArg _ (ih hrest)

/-- **Theorem 1 (`mainlncs.tex:778`), `IndExtGrows` form (repaired bound)**: given a `DQBF-IR-calc`
derivation `π` from `(Π₀, φ)` with `W = dqbfIRWidth π + matrixWidth φ + 1`, `IndExtFrege + ∀red`
simulates every clause of `π` in `O(W^2 * (|π| + 1))` steps and `O(W)` max formula size. -/
theorem indExtFrege_psim_dqbfIR_grows :
    ∃ k B : ℕ, ∀ {pfx0 : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (AnnClause ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      DQBFIRProof pfx0 φ π →
      let W := dqbfIRWidth π + matrixWidth φ + 1
      ∃ (pfx' : DQBFPrefix ℕ) (L : List (Proposition ℕ)) (ρ : ℕ × Finset (Literal ℕ) → ℕ),
        IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx' L (k * W ^ 2 * (π.length + 1)) (B * W) ∧
        ∀ C ∈ π, clauseToProp (encodeAnnClause ρ C) ∈ L := by
  obtain ⟨cD, BD, hDef⟩ := frege_def_clauses_of_indExt (V := ℕ)
  obtain ⟨cE, BE, hEl⟩ := frege_clause_elim_sum
  obtain ⟨cM, BM, hMem⟩ := frege_disj_mem
  obtain ⟨cL, BL, hLit⟩ := frege_lit_imp_of_clause (V := ℕ)
  obtain ⟨cR, BR, hRes⟩ := frege_clause_res (V := ℕ)
  obtain ⟨kRed, BRed, hRed⟩ := IndExtGrows.reduceUnivList (V := ℕ)
  let k := 128 * (cD + cE + cM + cL + cR + kRed + 8)
  let B := 64 * (BD + BE + BM + BL + BR + BRed + 16)
  refine ⟨k, B, fun {pfx0 φ π} hφ hproof => ?_⟩
  intro W
  have hW1 : 1 ≤ W := by omega
  have hφ_vars : VarsInPrefix pfx0 (φ.map clauseToProp) := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
    exact hφ C hC l hl
  -- Step 1: allocate one fresh extension variable `ρ (x, α)` per distinct annotated variable.
  let allVarsList : List (ℕ × Finset (Literal ℕ)) :=
    (π.flatten.map (fun a => (a.lit.1, a.ann))).dedup
  have hall_len : allVarsList.length ≤ dqbfIRWidth π * π.length := by
    have h1 : allVarsList.length ≤ (π.flatten.map (fun a => (a.lit.1, a.ann))).length :=
      List.Sublist.length_le (List.dedup_sublist _)
    rw [List.length_map] at h1
    have h2 : ∀ (xs : List (AnnClause ℕ)), (∀ C ∈ xs, annClauseWidth C ≤ dqbfIRWidth π) →
        xs.flatten.length ≤ dqbfIRWidth π * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hxs
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          Nat.mul_add, Nat.mul_one]
        have hC := (length_le_annClauseWidth C).trans (hxs C List.mem_cons_self)
        have hr := ih fun D hD => hxs D (List.mem_cons_of_mem _ hD)
        omega
    exact h1.trans (h2 π fun C hC => annClauseWidth_le_dqbfIRWidth hC)
  have hall_wf : ∀ p ∈ allVarsList,
      p.1 ∈ pfx0.existVars ∧ IsUnivAssign pfx0 p.2 ∧ (∀ l ∈ p.2, l.1 ∈ pfx0.deps p.1) ∧
      p.2.card ≤ W := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hp)
    obtain ⟨C, hC, haC⟩ := List.mem_flatten.1 ha
    obtain ⟨h1, h2, h3⟩ := hproof.wf C hC a haC
    have h4 : a.ann.card ≤ W :=
      (Nat.le_add_left _ 1).trans
        ((ann_card_le_annClauseWidth haC).trans
          ((annClauseWidth_le_dqbfIRWidth hC).trans (by omega)))
    exact ⟨h1, h2, h3, h4⟩
  have hdefine : ∀ (vs : List (ℕ × Finset (Literal ℕ))),
      (∀ p ∈ vs, p.1 ∈ pfx0.existVars ∧ IsUnivAssign pfx0 p.2 ∧ (∀ l ∈ p.2, l.1 ∈ pfx0.deps p.1) ∧
        p.2.card ≤ W) →
      ∃ (pfx1 : DQBFPrefix ℕ) (L₁ : List (Proposition ℕ)) (ρ : ℕ × Finset (Literal ℕ) → ℕ),
        IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx1 L₁
            ((4 * cD + 4) * W * vs.length) (B * W) ∧
        pfx1.univVars = pfx0.univVars ∧
        (∀ p ∈ vs, ρ p ∈ pfx1.existVars ∧
          pfx1.deps (ρ p) = pfx0.deps p.1 \ (p.2.toList.map Prod.fst).toFinset ∧
          clauseToProp (annDefClause p.2.toList (ρ p) p.1 true) ∈ L₁ ∧
          clauseToProp (annDefClause p.2.toList (ρ p) p.1 false) ∈ L₁) ∧
        (∀ p ∈ vs, ∀ q ∈ vs, ρ p = ρ q → p = q) := by
    intro vs
    induction vs with
    | nil =>
      intro _
      exact ⟨pfx0, [], fun _ => 0, IndExtGrows.refl.mono (by simp) (by omega), rfl,
        by simp, by simp⟩
    | cons p rest ih =>
      intro hvs
      obtain ⟨pfx1, L₁, ρ, hg, hU1, hdef1, hinj1⟩ :=
        ih fun q hq => hvs q (List.mem_cons_of_mem _ hq)
      by_cases hp_in : p ∈ rest
      · refine ⟨pfx1, L₁, ρ, hg.mono
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega) le_rfl, hU1,
          fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hdef1 q hp_in
            · exact hdef1 q hq,
          fun q₁ hq₁ q₂ hq₂ => hinj1 q₁ (by rcases List.mem_cons.1 hq₁ with rfl | h <;> assumption)
            q₂ (by rcases List.mem_cons.1 hq₂ with rfl | h <;> assumption)⟩
      · obtain ⟨hpE, hpU, hpDep, hpCard⟩ := hvs p List.mem_cons_self
        have hL1v := hg.varsInPrefix (by intro _ h; simp at h)
        have hαU : ∀ l ∈ p.2.toList, l.1 ∈ pfx1.univVars := fun l hl =>
          hU1 ▸ hpU.2 l (Finset.mem_toList.1 hl)
        have hxAll : p.1 ∈ pfx1.allVars := Finset.mem_union_right _ (hg.1.2.1 hpE)
        obtain ⟨pfx2, v, hgv, hv_fresh, hvE, hU2, hdepv⟩ :=
          IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ.map clauseToProp) (L₁ := L₁)
            p.2.toList [(p.1, true)] hφ_vars hL1v hg.1 hαU (by simp [hxAll])
        have hdepv_eq : pfx2.deps v = pfx0.deps p.1 \ (p.2.toList.map Prod.fst).toFinset := by
          rw [hdepv]
          ext w
          simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps, pfx1.depSet_exist (hg.1.2.1 hpE),
            hg.1.2.2 _ hpE]
        have hL2v := hgv.varsInPrefix hL1v
        obtain ⟨hFp, hFn⟩ := hDef [indExtAndFormula p.2.toList v [(p.1, true)]]
          p.2.toList v p.1 List.mem_cons_self
        have hdef_vars : ∀ b : Bool,
            propVars (clauseToProp (annDefClause p.2.toList v p.1 b)) ⊆ pfx2.allVars := by
          intro b w hw
          obtain ⟨l, hl, rfl⟩ :=
            List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
          simp only [annDefClause_eq_append, List.mem_append, List.mem_map, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with ⟨m, hm, rfl⟩ | rfl | rfl
          · exact Finset.mem_union_left _ (hU2 ▸ hαU m hm)
          · exact Finset.mem_union_right _ hvE
          · exact Finset.mem_union_right _ (hgv.1.2.1 (hg.1.2.1 hpE))
        obtain ⟨La, hga, hpos_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
          (φ := φ.map clauseToProp) (pfx1 := pfx2)
          (L₁ := indExtAndFormula p.2.toList v [(p.1, true)] :: L₁)
          (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
          (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hL2v _ List.mem_cons_self)
          (hdef_vars true) hFp
        obtain ⟨Lb, hgb, hneg_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
          (φ := φ.map clauseToProp) (pfx1 := pfx2) (L₁ := La)
          (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hga.subset List.mem_cons_self)
          (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hL2v _ List.mem_cons_self)
          (hdef_vars false) hFn
        have hstep := (hgv.trans hga).trans hgb
        let ρ' := Function.update ρ p v
        have hlen_p : p.2.toList.length ≤ W := by rw [Finset.length_toList]; exact hpCard
        refine ⟨pfx2, Lb, ρ', (hg.trans hstep).mono ?_ ?_, hU2.trans hU1, ?_, ?_⟩
        · simp only [List.length_cons]
          have h1 : cD * (p.2.toList.length + 1) ≤ 2 * cD * W := by
            calc _ ≤ cD * (2 * W) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * cD * W := by ring
          have h3 : 1 + 2 * cD * W + 2 * cD * W ≤ (4 * cD + 4) * W := by
            linarith [show (4 * cD + 4) * W = 4 * cD * W + 4 * W by ring]
          have h4 : (4 * cD + 4) * W * (rest.length + 1) =
              (4 * cD + 4) * W * rest.length + (4 * cD + 4) * W := by ring
          omega
        · have hBD_le : BD * (p.2.toList.length + 1) ≤ B * W := by
            calc _ ≤ BD * (2 * W) := Nat.mul_le_mul_left _ (by omega)
              _ = (2 * BD) * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              _ ≤ B * W := Nat.mul_le_mul_right W (by dsimp only [B]; omega)
          have h10_le : 10 * (p.2.toList.length + [(p.1, true)].length + 2) ≤ B * W := by
            simp only [List.length_cons, List.length_nil]
            have h1 : 10 * (p.2.toList.length + 1 + 2) ≤ 40 * W := by omega
            exact h1.trans (Nat.mul_le_mul_right W (by dsimp only [B]; omega))
          exact max_le le_rfl (max_le (max_le h10_le hBD_le) hBD_le)
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only [ρ', Function.update_self]
            exact ⟨hvE, hdepv_eq, hgb.subset hpos_mem, hneg_mem⟩
          · have hne : q ≠ p := fun h => hp_in (h ▸ hq)
            obtain ⟨h1, h2, h3, h4⟩ := hdef1 q hq
            simp only [ρ', Function.update_of_ne hne]
            exact ⟨hgv.1.2.1 h1, (hgv.1.2.2 _ h1).trans h2, hstep.subset h3, hstep.subset h4⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          by_cases h1p : q₁ = p <;> by_cases h2p : q₂ = p
          · exact h1p.trans h2p.symm
          · subst h1p
            have hq2' : q₂ ∈ rest := (List.mem_cons.1 hq₂).resolve_left h2p
            simp only [ρ', Function.update_self, Function.update_of_ne h2p] at heq
            exact absurd (heq ▸ Finset.mem_union_right _ (hdef1 q₂ hq2').1) hv_fresh
          · subst h2p
            have hq1' : q₁ ∈ rest := (List.mem_cons.1 hq₁).resolve_left h1p
            simp only [ρ', Function.update_self, Function.update_of_ne h1p] at heq
            exact absurd (heq.symm ▸ Finset.mem_union_right _ (hdef1 q₁ hq1').1) hv_fresh
          · simp only [ρ', Function.update_of_ne h1p, Function.update_of_ne h2p] at heq
            exact hinj1 q₁ ((List.mem_cons.1 hq₁).resolve_left h1p)
              q₂ ((List.mem_cons.1 hq₂).resolve_left h2p) heq
  obtain ⟨pfx1, L₁, ρ, hg_def, hU1, hdef, hinj⟩ := hdefine allVarsList hall_wf
  -- Step 2: replay `π` line-by-line on top of `(Π₁, L₁)`.
  have hL1v := hg_def.varsInPrefix (by intro _ h; simp at h)
  have hmem_all : ∀ {C : AnnClause ℕ}, C ∈ π → ∀ a ∈ C, (a.lit.1, a.ann) ∈ allVarsList := by
    intro C hC a ha
    rw [List.mem_dedup]
    exact List.mem_map.2 ⟨a, List.mem_flatten.2 ⟨C, hC, ha⟩, rfl⟩
  have hreplay : ∀ {π₁ : List (AnnClause ℕ)}, DQBFIRProof pfx0 φ π₁ →
      (∀ C ∈ π₁, C ∈ π) →
      ∃ L₂, IndExtGrows pfx0 (φ.map clauseToProp) pfx1 L₁ pfx1 L₂
          ((64 * (cE + cM + cL + cR + kRed + 4)) * W ^ 2 * π₁.length) (B * W) ∧
        ∀ C ∈ π₁, clauseToProp (encodeAnnClause ρ C) ∈ L₂ := by
    intro π₁ hp₁
    induction hp₁ with
    | nil =>
      intro _
      exact ⟨L₁, IndExtGrows.refl.mono (by simp) (by omega), by simp⟩
    | @ax π₁ C hprev hCφ hnotaut ih =>
      intro hsub
      obtain ⟨L₂, hg, hmem⟩ := ih fun D hD => hsub D (List.mem_cons_of_mem _ hD)
      have hL2v := hg.varsInPrefix hL1v
      have hax_in : axiomClause pfx0 C ∈ π := hsub _ List.mem_cons_self
      have hCw : C.length ≤ W := (length_le_matrixWidth hCφ).trans (by omega)
      have hAxw : annClauseWidth (axiomClause pfx0 C) ≤ W :=
        (annClauseWidth_le_dqbfIRWidth hax_in).trans (by omega)
      have hCv : propVars (clauseToProp C) ⊆ pfx1.allVars :=
        (hφ_vars _ (List.mem_map_of_mem hCφ)).trans
          (Finset.union_subset_union hg_def.1.1 hg_def.1.2.1)
      have hg_ax := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx1)
        (L₁ := L₂) (List.mem_map_of_mem hCφ) hCv
      let univs : Clause ℕ := C.filter (fun l => decide (l.1 ∈ pfx0.univVars))
      let enc : Clause ℕ := encodeAnnClause ρ (axiomClause pfx0 C)
      let T : Clause ℕ := univs ++ enc
      have hTlen : T.length ≤ W := by
        have h1 : ∀ D : Clause ℕ,
            (D.filter (fun l => decide (l.1 ∈ pfx0.univVars))).length +
              (D.filter (fun l => decide (l.1 ∈ pfx0.existVars))).length ≤ D.length := by
          intro D
          induction D with
          | nil => simp
          | cons l rest ihl =>
            have hdisj : ¬ (l.1 ∈ pfx0.univVars ∧ l.1 ∈ pfx0.existVars) := fun ⟨hu, he⟩ =>
              Finset.disjoint_left.1 pfx0.disjoint hu he
            simp only [List.filter_cons, List.length_cons]
            by_cases hu : l.1 ∈ pfx0.univVars
            · have hne : l.1 ∉ pfx0.existVars := fun he => hdisj ⟨hu, he⟩
              simp only [hu, hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.length_cons]; omega
            · by_cases he : l.1 ∈ pfx0.existVars
              · simp only [hu, he, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]; omega
              · simp only [hu, he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        have h2 : enc.length = (C.filter (fun l => decide (l.1 ∈ pfx0.existVars))).length := by
          simp [enc, encodeAnnClause, axiomClause_eq_map]
        have h1C := h1 C
        simp only [T, univs, List.length_append, h2]; omega
      let L₂' := clauseToProp C :: L₂
      have hL2'v := hg_ax.varsInPrefix hL2v
      let litCost (l : Literal ℕ) : ℕ :=
        if l.1 ∈ pfx0.existVars then
          cL * ((restrictDep pfx0 l.1 (axiomTau pfx0 C)).card + 3) * (T.length + 1)
        else cM * (T.length + 1)
      have hEach : ∀ l ∈ C, FregeBounded L₂' (.imp (litToProp l) (clauseToProp T)) (litCost l)
          (max (BM * (4 * W + 1)) (BL * (2 * W + 3))) := by
        intro l hlC
        by_cases hlE : l.1 ∈ pfx0.existVars
        · have htau_in : ⟨l, restrictDep pfx0 l.1 (axiomTau pfx0 C)⟩ ∈ axiomClause pfx0 C :=
            List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hlC, decide_eq_true hlE⟩, rfl⟩
          have hp_in := hmem_all hax_in _ htau_in
          obtain ⟨_, _, hpos, hneg⟩ := hdef (l.1, restrictDep pfx0 l.1 (axiomTau pfx0 C)) hp_in
          let α := (restrictDep pfx0 l.1 (axiomTau pfx0 C)).toList
          let v := ρ (l.1, restrictDep pfx0 l.1 (axiomTau pfx0 C))
          have hDmem : clauseToProp (annDefClause α v l.1 l.2) ∈ L₂' := by
            cases hl2 : l.2
            · exact List.mem_cons_of_mem _ (hg.subset hneg)
            · exact List.mem_cons_of_mem _ (hg.subset hpos)
          have hsubD : ∀ m ∈ annDefClause α v l.1 l.2, m = l.negate ∨ m ∈ T := by
            intro m hm
            simp only [annDefClause_eq_append, List.mem_append, List.mem_map, List.mem_cons,
              List.not_mem_nil, or_false] at hm
            rcases hm with ⟨k', hk', rfl⟩ | rfl | rfl
            · right; apply List.mem_append_left
              have hk'' := (Finset.mem_filter.1 (Finset.mem_toList.1 hk')).1
              simp only [axiomTau_eq_toFinset, List.mem_toFinset, List.mem_map, List.mem_filter,
                decide_eq_true_eq] at hk''
              obtain ⟨m', ⟨hm'C, hm'U⟩, rfl⟩ := hk''
              rw [negate_negate]
              exact List.mem_filter.2 ⟨hm'C, decide_eq_true hm'U⟩
            · right; apply List.mem_append_right
              exact List.mem_map.2 ⟨⟨l, restrictDep pfx0 l.1 (axiomTau pfx0 C)⟩, htau_in, rfl⟩
            · left; cases l; rfl
          have hF := hLit L₂' (annDefClause α v l.1 l.2) T l hDmem hsubD
          have hαlen : (annDefClause α v l.1 l.2).length = α.length + 2 := by
            simp [annDefClause_eq_append]
          have hαcard : α.length = (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card :=
            Finset.length_toList _
          have hαW : α.length ≤ W := by
            rw [hαcard]
            have h := ann_card_le_annClauseWidth htau_in
            dsimp only at h; omega
          refine hF.mono (List.Subset.refl _)
            (by simp only [litCost, hlE, ↓reduceIte, hαlen, hαcard]; rfl) ?_
          exact (Nat.mul_le_mul_left BL (by omega)).trans (le_max_right _ _)
        · have hlU : l.1 ∈ pfx0.univVars := (Finset.mem_union.1 (hφ C hCφ l hlC)).resolve_right hlE
          have hlin : l ∈ T := List.mem_append_left _ (List.mem_filter.2 ⟨hlC, decide_eq_true hlU⟩)
          have hF := hMem L₂' (litToProp l) (T.map litToProp) (List.mem_map_of_mem hlin)
          have hEq : propDisj (T.map litToProp) = clauseToProp T := by
            clear hF
            induction T with
            | nil => simp [clauseToProp_nil]
            | cons x xs ihx => simp [clauseToProp_cons, ihx]
          rw [hEq] at hF
          have hszT : propSize (clauseToProp T) ≤ 4 * W + 1 :=
            (propSize_clauseToProp_le T).trans (by omega)
          refine hF.mono (List.Subset.refl _)
            (by simp only [litCost, hlE, ↓reduceIte, List.length_map]; rfl) ?_
          exact (Nat.mul_le_mul_left BM hszT).trans (le_max_left _ _)
      have hF_T := (hEl L₂' C (clauseToProp T) litCost
        (max (BM * (4 * W + 1)) (BL * (2 * W + 3))) hEach).mp (FregeBounded.hyp List.mem_cons_self)
      have hsum_bound : (C.map (fun l => cE + litCost l)).sum ≤
          (cE + cM + 3 * cL) * W * (T.length + 1) := by
        have hstep : ∀ (D : Clause ℕ),
            (D.map (fun l => cE + litCost l)).sum ≤
              (cE + cM) * D.length * (T.length + 1) +
                3 * cL * (annClauseWidth ((D.filter (fun l => decide (l.1 ∈ pfx0.existVars))).map
                  (fun a => ⟨a, restrictDep pfx0 a.1 (axiomTau pfx0 C)⟩))) * (T.length + 1) := by
          intro D
          induction D with
          | nil => simp [annClauseWidth_eq_sum]
          | cons l rest ihr =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
            by_cases hlE : l.1 ∈ pfx0.existVars
            · simp only [litCost, hlE, decide_true, ↓reduceIte, List.map_cons,
              annClauseWidth_eq_sum,
                List.sum_cons] at ihr ⊢
              have h1 : cE ≤ (cE + cM) * (T.length + 1) :=
                (by omega : cE ≤ cE + cM).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
              have h2 : cL * ((restrictDep pfx0 l.1 (axiomTau pfx0 C)).card + 3) * (T.length + 1) ≤
                  3 * cL * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card) *
                    (T.length + 1) := by
                have hc : (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card + 3 ≤
                    3 * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card) := by omega
                have := Nat.mul_le_mul_right (T.length + 1) (Nat.mul_le_mul_left cL hc)
                linarith [show cL * (3 * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card)) *
                  (T.length + 1) =
                  3 * cL * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card) *
                    (T.length + 1) by ring]
              have hr1 : (cE + cM) * (rest.length + 1) * (T.length + 1) =
                  (cE + cM) * rest.length * (T.length + 1) + (cE + cM) * (T.length + 1) := by ring
              have hr2 : 3 * cL * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card +
                    ((rest.filter (fun l => decide (l.1 ∈ pfx0.existVars))).map
                      (fun a => 1 + (restrictDep pfx0 a.1 (axiomTau pfx0 C)).card)).sum) *
                    (T.length + 1) =
                  3 * cL * (1 + (restrictDep pfx0 l.1 (axiomTau pfx0 C)).card) * (T.length + 1) +
                    3 * cL * ((rest.filter (fun l => decide (l.1 ∈ pfx0.existVars))).map
                      (fun a => 1 + (restrictDep pfx0 a.1 (axiomTau pfx0 C)).card)).sum *
                      (T.length + 1) := by ring
              simp only [List.map_map, Function.comp_def] at ihr ⊢
              omega
            · simp only [litCost, hlE, decide_false, Bool.false_eq_true, ↓reduceIte] at ihr ⊢
              have h1 : cE + cM * (T.length + 1) ≤ (cE + cM) * (T.length + 1) := by
                have : cE ≤ cE * (T.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                linarith [show (cE + cM) * (T.length + 1) =
                  cE * (T.length + 1) + cM * (T.length + 1) by ring]
              have hr1 : (cE + cM) * (rest.length + 1) * (T.length + 1) =
                  (cE + cM) * rest.length * (T.length + 1) + (cE + cM) * (T.length + 1) := by ring
              omega
        have h0 := hstep C
        change _ ≤ (cE + cM) * C.length * (T.length + 1) +
          3 * cL * annClauseWidth (axiomClause pfx0 C) * (T.length + 1) at h0
        have h1 : (cE + cM) * C.length * (T.length + 1) ≤ (cE + cM) * W * (T.length + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCw)
        have h2 : 3 * cL * annClauseWidth (axiomClause pfx0 C) * (T.length + 1) ≤
            3 * cL * W * (T.length + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAxw)
        linarith [show (cE + cM + 3 * cL) * W * (T.length + 1) =
          (cE + cM) * W * (T.length + 1) + 3 * cL * W * (T.length + 1) by ring]
      have hT_all : ∀ l ∈ T, l.1 ∈ pfx1.allVars := by
        intro l hl
        rcases List.mem_append.1 hl with hu | he
        · exact Finset.mem_union_left _ (hU1 ▸ of_decide_eq_true (List.mem_filter.1 hu).2)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
          exact Finset.mem_union_right _ (hdef _ (hmem_all hax_in a ha)).1
      have hTv : propVars (clauseToProp T) ⊆ pfx1.allVars := fun v hv => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset T hv))
        exact hT_all l hl
      obtain ⟨L₃, hg_T, hT_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
        (φ := φ.map clauseToProp) (pfx1 := pfx1) (L₁ := L₂') (fun _ h => h) hL2'v hTv hF_T
      have hunivs_ok : ∀ ub ∈ univs, ub.1 ∈ pfx1.univVars ∧ (ub.1, !ub.2) ∉ T ∧
          ∀ l ∈ T, l.1 ∈ pfx1.existVars → ub.1 ∉ pfx1.deps l.1 := by
        intro ub hub
        obtain ⟨hubC, hubU⟩ := List.mem_filter.1 hub
        have hubU0 : ub.1 ∈ pfx0.univVars := of_decide_eq_true hubU
        refine ⟨hU1 ▸ hubU0, fun hneg => ?_, fun l hl hlE => ?_⟩
        · rcases List.mem_append.1 hneg with hu | he
          · have hnegC := (List.mem_filter.1 hu).1
            obtain ⟨u, b⟩ := ub
            cases b
            · exact hnotaut u hubU0 ⟨hnegC, hubC⟩
            · exact hnotaut u hubU0 ⟨hubC, hnegC⟩
          · obtain ⟨a, ha, haeq⟩ := List.mem_map.1 he
            have hE : ub.1 ∈ pfx1.existVars := by
              have h1 : ub.1 = ρ (a.lit.1, a.ann) := (congrArg Prod.fst haeq).symm
              rw [h1]
              exact (hdef _ (hmem_all hax_in a ha)).1
            exact Finset.disjoint_left.1 pfx1.disjoint (hU1 ▸ hubU0) hE
        · rcases List.mem_append.1 hl with hu | he
          · exact absurd (hU1 ▸ of_decide_eq_true (List.mem_filter.1 hu).2)
              (Finset.disjoint_right.1 pfx1.disjoint hlE)
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
            rw [(hdef _ (hmem_all hax_in a ha)).2.1]
            intro hmem_dep
            obtain ⟨hdep0, hnot_tau⟩ := Finset.mem_sdiff.1 hmem_dep
            apply hnot_tau
            obtain ⟨l₀, _, ha_eq⟩ := List.mem_map.1 ha
            have hann_eq : a.ann = restrictDep pfx0 a.lit.1 (axiomTau pfx0 C) := by
              rw [← ha_eq]
            have hub_neg : ub.negate ∈ a.ann := by
              rw [hann_eq]
              refine Finset.mem_filter.2 ⟨?_, ?_⟩
              · simp only [axiomTau_eq_toFinset, List.mem_toFinset, List.mem_map, List.mem_filter,
                  decide_eq_true_eq]
                exact ⟨ub, ⟨hubC, hubU0⟩, rfl⟩
              · simpa [Std.Sat.Literal.negate] using hdep0
            exact List.mem_toFinset.2 (List.mem_map.2 ⟨ub.negate, Finset.mem_toList.2 hub_neg,
              by simp [Std.Sat.Literal.negate]⟩)
      obtain ⟨L₄, hg_red, hred_mem⟩ := hRed T univs hT_mem hT_all hunivs_ok
      have hfilt_eq : T.filter (fun l => decide (l ∉ univs)) = enc := by
        simp only [T, List.filter_append]
        have h1 : univs.filter (fun l => decide (l ∉ univs)) = [] := by
          rw [List.filter_eq_nil_iff]; intro l hl; simp [hl]
        have h2 : enc.filter (fun l => decide (l ∉ univs)) = enc := by
          rw [List.filter_eq_self]
          intro l hl
          simp only [decide_eq_true_eq]
          intro hlu
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
          have hE := (hdef _ (hmem_all hax_in a ha)).1
          have hU := hU1 ▸ of_decide_eq_true (List.mem_filter.1 hlu).2
          exact Finset.disjoint_left.1 pfx1.disjoint hU hE
        rw [h1, h2, List.nil_append]
      rw [hfilt_eq] at hred_mem
      have huniv_len : univs.length ≤ W := (List.length_filter_le _ _).trans hCw
      have hszC : propSize (clauseToProp C) ≤ 4 * W + 1 :=
        (propSize_clauseToProp_le C).trans (by omega)
      have hszT : propSize (clauseToProp T) ≤ 4 * W + 1 :=
        (propSize_clauseToProp_le T).trans (by omega)
      refine ⟨L₄, (hg.trans ((hg_ax.trans hg_T).trans hg_red)).mono ?_ ?_, fun D hD => ?_⟩
      · simp only [List.length_cons]
        have h1 : (cE + cM + 3 * cL) * W * (T.length + 1) ≤ (2 * cE + 2 * cM + 6 * cL) * W ^ 2 := by
          calc _ ≤ (cE + cM + 3 * cL) * W * (2 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * cE + 2 * cM + 6 * cL) * W ^ 2 := by ring
        have h2 : (univs.length + 1) * (T.length + 1) ≤ 4 * W ^ 2 := by
          calc _ ≤ (2 * W) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 4 * W ^ 2 := by ring
        have h3 : kRed * (univs.length + 1) * (T.length + 1) ≤ 4 * (kRed + 1) * W ^ 2 := by
          calc _ ≤ (kRed + 1) * ((univs.length + 1) * (T.length + 1)) := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            _ ≤ (kRed + 1) * (4 * W ^ 2) := Nat.mul_le_mul_left _ h2
            _ = 4 * (kRed + 1) * W ^ 2 := by ring
        have h4 : cE + 3 ≤ (cE + 3) * W ^ 2 :=
          Nat.le_mul_of_pos_right _ (by rw [sq]; exact Nat.mul_pos (by omega) (by omega))
        have hsum : (2 * cE + 2 * cM + 6 * cL) + 4 * (kRed + 1) + (cE + 3) ≤
            64 * (cE + cM + cL + cR + kRed + 4) := by omega
        have htot := Nat.mul_le_mul_right (W ^ 2) hsum
        rw [Nat.add_mul, Nat.add_mul] at htot
        have hrhs : 64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 * (π₁.length + 1) =
            64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 * π₁.length +
            64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 := by ring
        linarith
      · have hB_ge : ∀ x, x ≤ B → x * W ≤ B * W := fun x hx => Nat.mul_le_mul_right W hx
        have hBM_le : BM * (4 * W + 1) ≤ B * W := by
          calc _ ≤ BM * (5 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (5 * BM) * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have hBL_le : BL * (2 * W + 3) ≤ B * W := by
          calc _ ≤ BL * (5 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (5 * BL) * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have hBE_le : BE * (propSize (clauseToProp C) + propSize (clauseToProp T)) ≤ B * W := by
          calc _ ≤ BE * (10 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (10 * BE) * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have hBRed_le : BRed * (T.length + 1) ≤ B * W := by
          calc _ ≤ BRed * (2 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * BRed) * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have h64W : 64 * W ≤ B * W := hB_ge 64 (by dsimp only [B]; omega)
        repeat' apply max_le
        all_goals
          first
          | exact le_rfl
          | exact hBM_le
          | exact hBL_le
          | exact hBE_le
          | exact hBRed_le
          | omega
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hred_mem
        · exact ((hg_ax.trans hg_T).trans hg_red).subset (hmem D hD)
    | @res π₁ C₁ C₂ x τ hprev h1 h2 hx1 hx2 ih =>
      intro hsub
      obtain ⟨L₂, hg, hmem⟩ := ih fun D hD => hsub D (List.mem_cons_of_mem _ hD)
      have hL2v := hg.varsInPrefix hL1v
      have hC1_in : C₁ ∈ π := hsub C₁ (List.mem_cons_of_mem _ h1)
      have hC2_in : C₂ ∈ π := hsub C₂ (List.mem_cons_of_mem _ h2)
      have hlen1 : (encodeAnnClause ρ C₁).length ≤ W := by
        simp only [encodeAnnClause, List.length_map]
        exact (length_le_annClauseWidth C₁).trans
          ((annClauseWidth_le_dqbfIRWidth hC1_in).trans (by omega))
      have hlen2 : (encodeAnnClause ρ C₂).length ≤ W := by
        simp only [encodeAnnClause, List.length_map]
        exact (length_le_annClauseWidth C₂).trans
          ((annClauseWidth_le_dqbfIRWidth hC2_in).trans (by omega))
      have hF := hRes [clauseToProp (encodeAnnClause ρ C₁), clauseToProp (encodeAnnClause ρ C₂)]
        (encodeAnnClause ρ C₁) (encodeAnnClause ρ C₂) (ρ (x, τ)) (by simp) (by simp)
      have hres_eq : encodeAnnClause ρ (resClause C₁ C₂ x τ) =
          (encodeAnnClause ρ C₁).resolvent (encodeAnnClause ρ C₂) (ρ (x, τ)) := by
        simp only [encodeAnnClause, resClause_eq_append, Clause.resolvent, List.map_append]
        congr 1
        · exact encodeAnnClause_filter_ne ρ C₁ x true τ fun a ha =>
            hinj _ (hmem_all hC1_in a ha) _ (hmem_all hC1_in _ hx1)
        · exact encodeAnnClause_filter_ne ρ C₂ x false τ fun a ha =>
            hinj _ (hmem_all hC2_in a ha) _ (hmem_all hC2_in _ hx2)
      have hres_vars : propVars (clauseToProp ((encodeAnnClause ρ C₁).resolvent
          (encodeAnnClause ρ C₂) (ρ (x, τ)))) ⊆ pfx1.allVars := by
        intro v hv
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
        rcases Clause.mem_resolvent.1 hl with ⟨hl', _⟩ | ⟨hl', _⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl'
          exact Finset.mem_union_right _ (hdef _ (hmem_all hC1_in a ha)).1
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl'
          exact Finset.mem_union_right _ (hdef _ (hmem_all hC2_in a ha)).1
      obtain ⟨L₃, hg_res, hres_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
        (φ := φ.map clauseToProp) (pfx1 := pfx1) (L₁ := L₂)
        (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact hmem C₁ h1
          · exact hmem C₂ h2)
        (fun δ hδ => hL2v δ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          rcases hδ with rfl | rfl
          · exact hmem C₁ h1
          · exact hmem C₂ h2))
        hres_vars hF
      have hW2 : W ≤ W ^ 2 := by nlinarith
      refine ⟨L₃, (hg.trans hg_res).mono ?_ ?_, fun D hD => ?_⟩
      · simp only [List.length_cons]; nlinarith
      · dsimp only [B]; exact max_le (by omega) (by nlinarith)
      · rcases List.mem_cons.1 hD with rfl | hD
        · rwa [hres_eq]
        · exact hg_res.subset (hmem D hD)
    | @inst π₁ C β hprev hC hβ ih =>
      intro hsub
      obtain ⟨L₂, hg, hmem⟩ := ih fun D hD => hsub D (List.mem_cons_of_mem _ hD)
      have hL2v := hg.varsInPrefix hL1v
      have hC_in : C ∈ π := hsub C (List.mem_cons_of_mem _ hC)
      have hC'_in : instClause pfx0 C β ∈ π := hsub _ List.mem_cons_self
      have hCw : annClauseWidth C ≤ W := (annClauseWidth_le_dqbfIRWidth hC_in).trans (by omega)
      have hC'w : annClauseWidth (instClause pfx0 C β) ≤ W :=
        (annClauseWidth_le_dqbfIRWidth hC'_in).trans (by omega)
      -- Collect the universal literals of `β` actually added to annotations of `C`.
      let β_used : List (Literal ℕ) :=
        (C.flatMap fun a =>
          (restrictDep pfx0 a.lit.1 (composeAssign a.ann β) \ a.ann).toList).dedup
      have hβu_sub_β : ∀ l ∈ β_used, l ∈ β := by
        intro l hl
        obtain ⟨a, _, hla⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hl)
        obtain ⟨h1, hna⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hla)
        have hcomp := (Finset.mem_filter.1 h1).1
        rcases Finset.mem_union.1 hcomp with ha | hb
        · exact absurd ha hna
        · exact (Finset.mem_filter.1 hb).1
      have hβu_len : β_used.length ≤ W := by
        have h1 : β_used.length ≤
            (C.flatMap fun a =>
              (restrictDep pfx0 a.lit.1 (composeAssign a.ann β) \ a.ann).toList).length :=
          List.Sublist.length_le (List.dedup_sublist _)
        have h2 : ∀ (D : AnnClause ℕ),
            (D.flatMap fun a =>
              (restrictDep pfx0 a.lit.1 (composeAssign a.ann β) \ a.ann).toList).length ≤
              annClauseWidth (instClause pfx0 D β) := by
          intro D
          induction D with
          | nil => simp [instClause_eq_map, annClauseWidth_eq_sum]
          | cons a rest ihr =>
            simp only [List.flatMap_cons, List.length_append, Finset.length_toList,
              instClause_eq_map,
              List.map_cons, annClauseWidth_eq_sum, List.sum_cons] at ihr ⊢
            have hcard : (restrictDep pfx0 a.lit.1 (composeAssign a.ann β) \ a.ann).card ≤
                (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card :=
              Finset.card_le_card Finset.sdiff_subset
            omega
        exact (h1.trans (h2 C)).trans hC'w
      let β_neg : Clause ℕ := β_used.map Std.Sat.Literal.negate
      let enc' : Clause ℕ := encodeAnnClause ρ (instClause pfx0 C β)
      let T : Clause ℕ := β_neg ++ enc'
      have hTlen : T.length ≤ 2 * W := by
        have h1 : enc'.length ≤ W := by
          simp only [enc', encodeAnnClause, List.length_map]
          exact (length_le_annClauseWidth _).trans hC'w
        simp only [T, β_neg, List.length_append, List.length_map]; omega
      -- Step 2a: for each `a ∈ C`, derive a bridge clause `B_a` with `|B_a| ≤ |α'| + 3` and
      -- `B_a ⊆ ((ρ a, !b) :: T)`.
      have hbridges : ∀ (D : AnnClause ℕ), (∀ a ∈ D, a ∈ C) →
          ∃ L_b, IndExtGrows pfx0 (φ.map clauseToProp) pfx1 L₂ pfx1 L_b
              ((8 * cR + 8 * kRed + 8) * W * annClauseWidth D) (B * W) ∧
            ∀ a ∈ D, ∃ B_a : Clause ℕ, clauseToProp B_a ∈ L_b ∧
              B_a.length ≤ (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card + 3 ∧
              ∀ m ∈ B_a, m = (ρ (a.lit.1, a.ann), !a.lit.2) ∨ m ∈ T := by
        intro D
        induction D with
        | nil =>
          intro _
          exact ⟨L₂, IndExtGrows.refl.mono (by simp [annClauseWidth_eq_sum]) (by omega), by simp⟩
        | cons a rest ihD =>
          intro hDC
          obtain ⟨Lb, hgb, hbr⟩ := ihD fun a' ha' => hDC a' (List.mem_cons_of_mem _ ha')
          have haC : a ∈ C := hDC a List.mem_cons_self
          have ha'C' : ⟨a.lit, restrictDep pfx0 a.lit.1 (composeAssign a.ann β)⟩ ∈
              instClause pfx0 C β := List.mem_map.2 ⟨a, haC, rfl⟩
          obtain ⟨haE, haA, haDep⟩ := hproof.wf C hC_in a haC
          set α := a.ann
          set α' := restrictDep pfx0 a.lit.1 (composeAssign α β)
          set x := a.lit.1
          set b := a.lit.2
          set v := ρ (x, α)
          set v' := ρ (x, α')
          have hα_sub_α' : α ⊆ α' := fun l hl =>
            Finset.mem_filter.2 ⟨Finset.mem_union_left _ hl, haDep l hl⟩
          obtain ⟨hvE, hdepv, hposv, hnegv⟩ := hdef (x, α) (hmem_all hC_in a haC)
          obtain ⟨hv'E, hdepv', hposv', hnegv'⟩ := hdef (x, α') (hmem_all hC'_in _ ha'C')
          have hα_len : α.toList.length ≤ W := by
            rw [Finset.length_toList]
            have h := ann_card_le_annClauseWidth haC; dsimp only [α] at h ⊢; omega
          have hα'_len : α'.toList.length ≤ W := by
            rw [Finset.length_toList]
            have h := ann_card_le_annClauseWidth ha'C'; dsimp only [α'] at h ⊢; omega
          let D₁ := annDefClause α.toList v x (!b)
          let D₂ := annDefClause α'.toList v' x b
          have hD1_mem : clauseToProp D₁ ∈ Lb := by
            have h1 : clauseToProp D₁ ∈ L₁ := by
              cases hb : b
              · simpa [D₁, hb] using hposv
              · simpa [D₁, hb] using hnegv
            exact hgb.subset (hg.subset h1)
          have hD2_mem : clauseToProp D₂ ∈ Lb := by
            have h2 : clauseToProp D₂ ∈ L₁ := by
              cases hb : b
              · simpa [D₂, hb] using hnegv'
              · simpa [D₂, hb] using hposv'
            exact hgb.subset (hg.subset h2)
          -- Resolve `D₁` and `D₂` on `x` (ordering depends on `b`).
          let R : Clause ℕ := if b then D₁.resolvent D₂ x else D₂.resolvent D₁ x
          have hF_res : FregeBounded [clauseToProp D₁, clauseToProp D₂] (clauseToProp R)
              (cR * (D₁.length + D₂.length + 1)) (BR * (D₁.length + D₂.length + 1)) := by
            cases hb : b
            · simp only [R, hb, Bool.false_eq_true, ↓reduceIte]
              have h := hRes [clauseToProp D₁, clauseToProp D₂] D₂ D₁ x (by simp) (by simp)
              rw [Nat.add_comm D₂.length D₁.length] at h
              exact h
            · simp only [R, hb, ↓reduceIte]
              exact hRes [clauseToProp D₁, clauseToProp D₂] D₁ D₂ x (by simp) (by simp)
          have hR_sub : ∀ m ∈ R, m ∈ α.toList.map Std.Sat.Literal.negate ∨
              m ∈ α'.toList.map Std.Sat.Literal.negate ∨ m = (v, !b) ∨ m = (v', b) := by
            intro m hm
            have hmemR : (m ∈ D₁ ∧ m ≠ (x, b)) ∨ (m ∈ D₂ ∧ m ≠ (x, !b)) := by
              cases hb : b
              · simp only [R, hb, Bool.false_eq_true, ↓reduceIte] at hm
                rcases Clause.mem_resolvent.1 hm with ⟨h2, hne⟩ | ⟨h1, hne⟩
                · exact Or.inr ⟨h2, by simpa [hb] using hne⟩
                · exact Or.inl ⟨h1, by simpa [hb] using hne⟩
              · simp only [R, hb, ↓reduceIte] at hm
                rcases Clause.mem_resolvent.1 hm with ⟨h1, hne⟩ | ⟨h2, hne⟩
                · exact Or.inl ⟨h1, by simpa [hb] using hne⟩
                · exact Or.inr ⟨h2, by simpa [hb] using hne⟩
            rcases hmemR with ⟨hm1, hne⟩ | ⟨hm2, hne⟩
            · simp only [D₁, annDefClause_eq_append, List.mem_append, List.mem_cons,
              List.not_mem_nil,
                or_false, Bool.not_not] at hm1
              rcases hm1 with hαm | rfl | rfl
              · exact Or.inl hαm
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd rfl hne
            · simp only [D₂, annDefClause_eq_append, List.mem_append, List.mem_cons,
              List.not_mem_nil,
                or_false] at hm2
              rcases hm2 with hα'm | rfl | rfl
              · exact Or.inr (Or.inl hα'm)
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd rfl hne
          have hR_all : ∀ m ∈ R, m.1 ∈ pfx1.allVars := by
            intro m hm
            rcases hR_sub m hm with h1 | h2 | rfl | rfl
            · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 h1
              exact Finset.mem_union_left _ (hU1 ▸ haA.2 k' (Finset.mem_toList.1 hk'))
            · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 h2
              exact Finset.mem_union_left _
                (hU1 ▸ ((haA.compose hβ).restrictDep.2 k' (Finset.mem_toList.1 hk')))
            · exact Finset.mem_union_right _ hvE
            · exact Finset.mem_union_right _ hv'E
          have hLbv := (hg.trans hgb).varsInPrefix hL1v
          obtain ⟨Lr, hgr, hR_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
            (φ := φ.map clauseToProp) (pfx1 := pfx1) (L₁ := Lb)
            (fun δ hδ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
              rcases hδ with rfl | rfl
              · exact hD1_mem
              · exact hD2_mem)
            (fun δ hδ => hLbv δ (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
              rcases hδ with rfl | rfl
              · exact hD1_mem
              · exact hD2_mem))
            (fun w hw => by
              obtain ⟨m, hm, rfl⟩ :=
                List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset R hw))
              exact hR_all m hm)
            hF_res
          -- Reduce `us_a := α.toList.map negate` from `R`.
          let us_a := α.toList.map Std.Sat.Literal.negate
          have hus_a_ok : ∀ ub ∈ us_a, ub.1 ∈ pfx1.univVars ∧ (ub.1, !ub.2) ∉ R ∧
              ∀ m ∈ R, m.1 ∈ pfx1.existVars → ub.1 ∉ pfx1.deps m.1 := by
            intro ub hub
            obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hub
            have hkα : k' ∈ α := Finset.mem_toList.1 hk'
            have hkU : k'.1 ∈ pfx1.univVars := hU1 ▸ haA.2 k' hkα
            have hcons' : IsConsistent α' := (haA.compose hβ).restrictDep.1
            refine ⟨by simpa [Std.Sat.Literal.negate] using hkU, fun hneg => ?_,
              fun m hm hmE => ?_⟩
            · have hk_eq : (k'.negate.1, !k'.negate.2) = k' := by
                cases k'; simp [Std.Sat.Literal.negate]
              rw [hk_eq] at hneg
              rcases hR_sub k' hneg with h1 | h2 | h3 | h4
              · obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 h1
                have hjα : j ∈ α := Finset.mem_toList.1 hj
                have : j = k'.negate := by
                  have := congrArg Std.Sat.Literal.negate hjeq
                  simpa [Std.Sat.Literal.negate] using this
                subst this
                obtain ⟨u, bk⟩ := k'
                cases bk
                · exact haA.1 u ⟨hjα, hkα⟩
                · exact haA.1 u ⟨hkα, hjα⟩
              · obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 h2
                have hjα' : j ∈ α' := Finset.mem_toList.1 hj
                have hkα' : k' ∈ α' := hα_sub_α' hkα
                have : j = k'.negate := by
                  have := congrArg Std.Sat.Literal.negate hjeq
                  simpa [Std.Sat.Literal.negate] using this
                subst this
                obtain ⟨u, bk⟩ := k'
                cases bk
                · exact hcons' u ⟨hjα', hkα'⟩
                · exact hcons' u ⟨hkα', hjα'⟩
              · exact Finset.disjoint_left.1 pfx1.disjoint hkU (congrArg Prod.fst h3 ▸ hvE)
              · exact Finset.disjoint_left.1 pfx1.disjoint hkU (congrArg Prod.fst h4 ▸ hv'E)
            · rcases hR_sub m hm with h1 | h2 | rfl | rfl
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
                exact absurd (hU1 ▸ haA.2 j (Finset.mem_toList.1 hj))
                  (Finset.disjoint_right.1 pfx1.disjoint
                    (by simpa [Std.Sat.Literal.negate] using hmE))
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h2
                exact absurd (hU1 ▸ (haA.compose hβ).restrictDep.2 j (Finset.mem_toList.1 hj))
                  (Finset.disjoint_right.1 pfx1.disjoint
                    (by simpa [Std.Sat.Literal.negate] using hmE))
              · rw [hdepv]
                simp only [Std.Sat.Literal.negate, Finset.mem_sdiff, not_and, not_not]
                intro _
                exact List.mem_toFinset.2 (List.mem_map.2 ⟨k', hk', rfl⟩)
              · rw [hdepv']
                simp only [Std.Sat.Literal.negate, Finset.mem_sdiff, not_and, not_not]
                intro _
                exact List.mem_toFinset.2
                  (List.mem_map.2 ⟨k', Finset.mem_toList.2 (hα_sub_α' hkα), rfl⟩)
          obtain ⟨Lr2, hgr2, hB_mem⟩ := hRed R us_a hR_mem hR_all hus_a_ok
          have hR_len : R.length ≤ 2 * W + 4 := by
            have h1 : D₁.length = α.toList.length + 2 := by simp [D₁, annDefClause_eq_append]
            have h2 : D₂.length = α'.toList.length + 2 := by simp [D₂, annDefClause_eq_append]
            cases hb : b <;> simp only [R, hb, Bool.false_eq_true, ↓reduceIte] <;>
              exact (Clause.length_resolvent_le _ _ _).trans (by omega)
          have hDlen_sum : D₁.length + D₂.length + 1 ≤ 2 * W + 5 := by
            have h1 : D₁.length = α.toList.length + 2 := by simp [D₁, annDefClause_eq_append]
            have h2 : D₂.length = α'.toList.length + 2 := by simp [D₂, annDefClause_eq_append]
            omega
          have hB_len : (R.filter (fun l => decide (l ∉ us_a))).length ≤ α'.card + 3 := by
            have hD2_len : D₂.length = α'.card + 2 := by
              simp [D₂, annDefClause_eq_append, Finset.length_toList]
            have hfilt_two : ∀ (p q : Literal ℕ → Bool) (a1 a2 : Literal ℕ),
                q a2 = false → ((([a1, a2].filter q).filter p).length) ≤ 1 := by
              intro p q a1 a2 hq
              simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
              cases q a1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                List.filter_nil, List.length_nil]
              · omega
              · cases p a1 <;> simp
            cases hb : b
            · simp only [R, hb, Bool.false_eq_true, ↓reduceIte, Clause.resolvent,
                List.filter_append, List.length_append]
              have h1 : ((D₂.filter (· ≠ (x, true))).filter (fun l => decide (l ∉ us_a))).length ≤
                  D₂.length :=
                (List.length_filter_le _ _).trans (List.length_filter_le _ _)
              have h3 : ((D₁.filter (· ≠ (x, false))).filter
                  (fun l => decide (l ∉ us_a))).length ≤ 1 := by
                simp only [D₁, annDefClause_eq_append, hb, Bool.not_false, List.filter_append]
                have ha0 : ((α.toList.map Std.Sat.Literal.negate).filter (· ≠ (x, false))).filter
                    (fun l => decide (l ∉ us_a)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro l hl; simp [us_a, (List.mem_filter.1 hl).1]
                rw [ha0, List.nil_append]
                exact hfilt_two _ _ (v, true) (x, false) (by simp)
              omega
            · simp only [R, hb, ↓reduceIte, Clause.resolvent, List.filter_append,
                List.length_append]
              have h2 : ((D₂.filter (· ≠ (x, false))).filter (fun l => decide (l ∉ us_a))).length ≤
                  D₂.length :=
                (List.length_filter_le _ _).trans (List.length_filter_le _ _)
              have h3 : ((D₁.filter (· ≠ (x, true))).filter
                  (fun l => decide (l ∉ us_a))).length ≤ 1 := by
                simp only [D₁, annDefClause_eq_append, hb, Bool.not_true, List.filter_append]
                have ha0 : ((α.toList.map Std.Sat.Literal.negate).filter (· ≠ (x, true))).filter
                    (fun l => decide (l ∉ us_a)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro l hl; simp [us_a, (List.mem_filter.1 hl).1]
                rw [ha0, List.nil_append]
                exact hfilt_two _ _ (v, false) (x, true) (by simp)
              omega
          have hB_sub : ∀ m ∈ R.filter (fun l => decide (l ∉ us_a)),
              m = (v, !b) ∨ m ∈ T := by
            intro m hm
            obtain ⟨hmR, hnot_us⟩ := List.mem_filter.1 hm
            have hnot_us' : m ∉ us_a := of_decide_eq_true hnot_us
            rcases hR_sub m hmR with h1 | h2 | rfl | rfl
            · exact absurd h1 hnot_us'
            · right; apply List.mem_append_left
              obtain ⟨k', hk', rfl⟩ := List.mem_map.1 h2
              have hkα' : k' ∈ α' := Finset.mem_toList.1 hk'
              have hk_nα : k' ∉ α := fun hkα =>
                hnot_us' (List.mem_map.2 ⟨k', Finset.mem_toList.2 hkα, rfl⟩)
              refine List.mem_map.2 ⟨k', List.mem_dedup.2 (List.mem_flatMap.2
                ⟨a, haC, Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hkα', hk_nα⟩)⟩), rfl⟩
            · exact Or.inl rfl
            · right; apply List.mem_append_right
              exact List.mem_map.2 ⟨⟨a.lit, α'⟩, ha'C', rfl⟩
          have hstep := hgr.trans hgr2
          refine ⟨Lr2, (hgb.trans hstep).mono ?_ ?_, fun a' ha' => ?_⟩
          · simp only [annClauseWidth_eq_sum, List.map_cons, List.sum_cons]
            have hus_len : us_a.length = α.card := by simp [us_a, Finset.length_toList]
            have hm1 : cR * (D₁.length + D₂.length + 1) ≤ (7 * cR) * W * (1 + α.card) := by
              calc cR * (D₁.length + D₂.length + 1) ≤ cR * (7 * W) :=
                    Nat.mul_le_mul_left cR (by omega)
                _ = (7 * cR) * W := by ring
                _ ≤ (7 * cR) * W * (1 + α.card) := Nat.le_mul_of_pos_right _ (by omega)
            have hm2 : (kRed + 1) * (us_a.length + 1) * (R.length + 1) ≤
                (7 * kRed + 7) * W * (1 + α.card) := by
              have h1 : (us_a.length + 1) * (R.length + 1) ≤ (1 + α.card) * (7 * W) :=
                Nat.mul_le_mul (by omega) (by omega)
              calc (kRed + 1) * (us_a.length + 1) * (R.length + 1)
                  = (kRed + 1) * ((us_a.length + 1) * (R.length + 1)) := Nat.mul_assoc _ _ _
                _ ≤ (kRed + 1) * ((1 + α.card) * (7 * W)) := Nat.mul_le_mul_left _ h1
                _ = (7 * kRed + 7) * W * (1 + α.card) := by ring
            have hadd : (7 * cR) * W * (1 + α.card) + (7 * kRed + 7) * W * (1 + α.card) ≤
                (8 * cR + 8 * kRed + 8) * W * (1 + α.card) := by
              have := Nat.mul_le_mul_right (1 + α.card) (Nat.mul_le_mul_right W
                (show 7 * cR + (7 * kRed + 7) ≤ 8 * cR + 8 * kRed + 8 by omega))
              linarith [show (7 * cR + (7 * kRed + 7)) * W * (1 + α.card) =
                (7 * cR) * W * (1 + α.card) + (7 * kRed + 7) * W * (1 + α.card) by ring]
            have hdist : (8 * cR + 8 * kRed + 8) * W * (1 + α.card + (rest.map
                (fun a => 1 + a.ann.card)).sum) =
                (8 * cR + 8 * kRed + 8) * W * (1 + α.card) +
                (8 * cR + 8 * kRed + 8) * W * (rest.map (fun a => 1 + a.ann.card)).sum := by ring
            have hk_le : kRed * (us_a.length + 1) * (R.length + 1) ≤
                (kRed + 1) * (us_a.length + 1) * (R.length + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            change _ ≤ (8 * cR + 8 * kRed + 8) * W * (1 + α.card + (rest.map
              (fun a => 1 + a.ann.card)).sum)
            linarith
          · dsimp only [B]
            exact max_le (by omega) (max_le (by nlinarith) (by nlinarith))
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · exact ⟨R.filter (fun l => decide (l ∉ us_a)), hB_mem, hB_len, hB_sub⟩
            · obtain ⟨Ba, hBa_mem, hBa_len, hBa_sub⟩ := hbr a' ha'
              exact ⟨Ba, hstep.subset hBa_mem, hBa_len, hBa_sub⟩
      obtain ⟨Lb, hgb, hbr⟩ := hbridges C (fun _ h => h)
      -- Step 2b: use `frege_clause_elim_sum` with exact per-literal cost
      -- `cL * (|α'| + 4) * (|T| + 1)`.
      let instLitCost (l : Literal ℕ) : ℕ :=
        match C.find? (fun a => decide ((ρ (a.lit.1, a.ann), a.lit.2) = l)) with
        | some a =>
            cL * ((restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card + 4) * (T.length + 1)
        | none => 0
      have hT_all : ∀ l ∈ T, l.1 ∈ pfx1.allVars := by
        intro l hl
        rcases List.mem_append.1 hl with hu | he
        · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hu
          exact Finset.mem_union_left _ (hU1 ▸ hβ.2 k' (hβu_sub_β k' hk'))
        · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 he
          exact Finset.mem_union_right _ (hdef _ (hmem_all hC'_in a' ha')).1
      have hfind_eq : ∀ a ∈ C,
          instLitCost (ρ (a.lit.1, a.ann), a.lit.2) =
            cL * ((restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card + 4) *
              (T.length + 1) := by
        intro a haC
        have hex : ∃ a' ∈ C, decide ((ρ (a'.lit.1, a'.ann), a'.lit.2) =
            (ρ (a.lit.1, a.ann), a.lit.2)) = true := ⟨a, haC, by simp⟩
        obtain ⟨a', hfa'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
        have ha'C := List.mem_of_find?_eq_some hfa'
        have ha'eq : (ρ (a'.lit.1, a'.ann), a'.lit.2) = (ρ (a.lit.1, a.ann), a.lit.2) :=
          of_decide_eq_true (List.find?_eq_some_iff_append.1 hfa').1
        have hpair : (a'.lit.1, a'.ann) = (a.lit.1, a.ann) :=
          hinj _ (hmem_all hC_in a' ha'C) _ (hmem_all hC_in a haC) (congrArg Prod.fst ha'eq)
        have h1 : a'.lit.1 = a.lit.1 := (Prod.mk.inj hpair).1
        have h2 : a'.ann = a.ann := (Prod.mk.inj hpair).2
        simp only [instLitCost, hfa', h1, h2]
      have hEach : ∀ l ∈ encodeAnnClause ρ C,
          FregeBounded Lb (.imp (litToProp l) (clauseToProp T)) (instLitCost l)
            (BL * (3 * W + 4)) := by
        intro l hl
        obtain ⟨a, haC, rfl⟩ := List.mem_map.1 hl
        obtain ⟨Ba, hBa_mem, hBa_len, hBa_sub⟩ := hbr a haC
        have hF := hLit Lb Ba T (ρ (a.lit.1, a.ann), a.lit.2) hBa_mem fun m hm => by
          rcases hBa_sub m hm with rfl | hmT
          · exact Or.inl (by simp [Std.Sat.Literal.negate])
          · exact Or.inr hmT
        have hα'W : (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card ≤ W := by
          have ha'C' : ⟨a.lit, restrictDep pfx0 a.lit.1 (composeAssign a.ann β)⟩ ∈
              instClause pfx0 C β := List.mem_map.2 ⟨a, haC, rfl⟩
          have h := ann_card_le_annClauseWidth ha'C'
          dsimp only at h; omega
        rw [hfind_eq a haC]
        refine hF.mono (List.Subset.refl _) ?_ ?_
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cL (by omega))
        · exact Nat.mul_le_mul_left BL (by omega)
      have hF_T := (hEl Lb (encodeAnnClause ρ C) (clauseToProp T) instLitCost
        (BL * (3 * W + 4)) hEach).mp (FregeBounded.hyp (hgb.subset (hmem C hC)))
      have hLbv := (hg.trans hgb).varsInPrefix hL1v
      have hTv : propVars (clauseToProp T) ⊆ pfx1.allVars := fun w hw => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset T hw))
        exact hT_all l hl
      obtain ⟨L₃, hg_T, hT_mem⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
        (φ := φ.map clauseToProp) (pfx1 := pfx1) (L₁ := Lb) (fun _ h => h) hLbv hTv hF_T
      -- Step 2c: universally reduce all literals of `β_neg` from `T`.
      have hβ_ok : ∀ ub ∈ β_neg, ub.1 ∈ pfx1.univVars ∧ (ub.1, !ub.2) ∉ T ∧
          ∀ l ∈ T, l.1 ∈ pfx1.existVars → ub.1 ∉ pfx1.deps l.1 := by
        intro ub hub
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hub
        have hkβ : k' ∈ β := hβu_sub_β k' hk'
        have hkU : k'.1 ∈ pfx1.univVars := hU1 ▸ hβ.2 k' hkβ
        refine ⟨by simpa [Std.Sat.Literal.negate] using hkU, fun hneg => ?_,
          fun l hl hlE => ?_⟩
        · have hk_eq : (k'.negate.1, !k'.negate.2) = k' := by
            cases k'; simp [Std.Sat.Literal.negate]
          rw [hk_eq] at hneg
          rcases List.mem_append.1 hneg with hu | he
          · obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 hu
            have hjβ : j ∈ β := hβu_sub_β j hj
            have : j = k'.negate := by
              have := congrArg Std.Sat.Literal.negate hjeq
              simpa [Std.Sat.Literal.negate] using this
            subst this
            obtain ⟨u, bk⟩ := k'
            cases bk
            · exact hβ.1 u ⟨hjβ, hkβ⟩
            · exact hβ.1 u ⟨hkβ, hjβ⟩
          · obtain ⟨a', ha', haeq⟩ := List.mem_map.1 he
            have hE : k'.1 ∈ pfx1.existVars := by
              have h1 : k'.1 = ρ (a'.lit.1, a'.ann) := (congrArg Prod.fst haeq).symm
              rw [h1]
              exact (hdef _ (hmem_all hC'_in a' ha')).1
            exact Finset.disjoint_left.1 pfx1.disjoint hkU hE
        · rcases List.mem_append.1 hl with hu | he
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
            exact absurd (hU1 ▸ hβ.2 j (hβu_sub_β j hj))
              (Finset.disjoint_right.1 pfx1.disjoint (by simpa [Std.Sat.Literal.negate] using hlE))
          · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 he
            obtain ⟨a, haC, rfl⟩ := List.mem_map.1 ha'
            rw [(hdef _ (hmem_all hC'_in _ ha')).2.1]
            simp only [Std.Sat.Literal.negate, Finset.mem_sdiff, not_and, not_not]
            intro hkD
            by_cases hneg_a : k'.negate ∈ a.ann
            · have hkn_in : k'.negate ∈ restrictDep pfx0 a.lit.1 (composeAssign a.ann β) :=
                Finset.mem_filter.2 ⟨Finset.mem_union_left _ hneg_a, by
                  simpa [Std.Sat.Literal.negate] using hkD⟩
              exact List.mem_toFinset.2 (List.mem_map.2
                ⟨k'.negate, Finset.mem_toList.2 hkn_in, by simp [Std.Sat.Literal.negate]⟩)
            · have hk_in : k' ∈ restrictDep pfx0 a.lit.1 (composeAssign a.ann β) :=
                Finset.mem_filter.2 ⟨Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨hkβ, hneg_a⟩), hkD⟩
              exact List.mem_toFinset.2 (List.mem_map.2 ⟨k', Finset.mem_toList.2 hk_in, rfl⟩)
      obtain ⟨L₄, hg_red, hred_mem⟩ := hRed T β_neg hT_mem hT_all hβ_ok
      have hfilt_eq : T.filter (fun l => decide (l ∉ β_neg)) = enc' := by
        simp only [T, List.filter_append]
        have h1 : β_neg.filter (fun l => decide (l ∉ β_neg)) = [] := by
          rw [List.filter_eq_nil_iff]; intro l hl; simp [hl]
        have h2 : enc'.filter (fun l => decide (l ∉ β_neg)) = enc' := by
          rw [List.filter_eq_self]
          intro l hl
          simp only [decide_eq_true_eq]
          intro hlβ
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hl
          obtain ⟨k', hk', hkeq⟩ := List.mem_map.1 hlβ
          have hE := (hdef _ (hmem_all hC'_in a' ha')).1
          have hU : k'.negate.1 ∈ pfx1.univVars := by
            simpa [Std.Sat.Literal.negate] using hU1 ▸ hβ.2 k' (hβu_sub_β k' hk')
          rw [congrArg Prod.fst hkeq] at hU
          exact Finset.disjoint_left.1 pfx1.disjoint hU hE
        rw [h1, h2, List.nil_append]
      rw [hfilt_eq] at hred_mem
      have hsum_el : ((encodeAnnClause ρ C).map (fun l => cE + instLitCost l)).sum ≤
          (cE + 12 * cL) * W ^ 2 := by
        have hstep : ∀ (D : AnnClause ℕ), (∀ a ∈ D, a ∈ C) →
            ((encodeAnnClause ρ D).map (fun l => cE + instLitCost l)).sum ≤
              (cE + 4 * cL * (T.length + 1)) * annClauseWidth (instClause pfx0 D β) := by
          intro D
          induction D with
          | nil => intro _; simp [encodeAnnClause, instClause_eq_map, annClauseWidth_eq_sum]
          | cons a rest ihd =>
            intro hDC
            have h1 := ihd fun a' ha' => hDC a' (List.mem_cons_of_mem _ ha')
            simp only [encodeAnnClause, List.map_cons, List.sum_cons, instClause_eq_map,
              annClauseWidth_eq_sum] at h1 ⊢
            rw [hfind_eq a (hDC a List.mem_cons_self)]
            have hcard : (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card + 4 ≤
                4 * (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) := by omega
            have h2 : cL * ((restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card + 4) *
                  (T.length + 1) ≤
                4 * cL * (T.length + 1) *
                  (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) := by
              have := Nat.mul_le_mul_right (T.length + 1) (Nat.mul_le_mul_left cL hcard)
              linarith [show cL * (4 * (1 + (restrictDep pfx0 a.lit.1
                  (composeAssign a.ann β)).card)) * (T.length + 1) =
                4 * cL * (T.length + 1) *
                  (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) by ring]
            have hce : cE ≤ cE * (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) :=
              Nat.le_mul_of_pos_right _ (by omega)
            have hdist : (cE + 4 * cL * (T.length + 1)) *
                  (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card +
                    (rest.map (fun a => 1 +
                      (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card)).sum) =
                cE * (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) +
                4 * cL * (T.length + 1) *
                  (1 + (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card) +
                (cE + 4 * cL * (T.length + 1)) * (rest.map (fun a => 1 +
                  (restrictDep pfx0 a.lit.1 (composeAssign a.ann β)).card)).sum := by ring
            simp only [List.map_map, Function.comp_def] at h1 ⊢
            omega
        have h0 := hstep C (fun _ h => h)
        have h1 : (cE + 4 * cL * (T.length + 1)) * annClauseWidth (instClause pfx0 C β) ≤
            (cE + 12 * cL * W) * W := by
          have hT3 : T.length + 1 ≤ 3 * W := by omega
          have hcl : 4 * cL * (T.length + 1) ≤ 12 * cL * W := by
            have := Nat.mul_le_mul_left (4 * cL) hT3
            linarith [show 4 * cL * (3 * W) = 12 * cL * W by ring]
          exact Nat.mul_le_mul (by omega) hC'w
        have hceW : cE * W ≤ cE * W ^ 2 :=
          Nat.mul_le_mul_left cE (by rw [sq]; exact Nat.le_mul_of_pos_right W (by omega))
        linarith [show (cE + 12 * cL * W) * W = cE * W + 12 * cL * W ^ 2 by ring,
          show (cE + 12 * cL) * W ^ 2 = cE * W ^ 2 + 12 * cL * W ^ 2 by ring]
      have hC_len : (encodeAnnClause ρ C).length ≤ W := by
        simp only [encodeAnnClause, List.length_map]
        exact (length_le_annClauseWidth C).trans hCw
      have hszC : propSize (clauseToProp (encodeAnnClause ρ C)) ≤ 4 * W + 1 :=
        (propSize_clauseToProp_le _).trans (by omega)
      have hszT : propSize (clauseToProp T) ≤ 8 * W + 1 :=
        (propSize_clauseToProp_le T).trans (by omega)
      have hβneg_len : β_neg.length ≤ W := by simpa [β_neg] using hβu_len
      refine ⟨L₄, (hg.trans ((hgb.trans hg_T).trans hg_red)).mono ?_ ?_, fun D hD => ?_⟩
      · simp only [List.length_cons]
        have hbr_le : (8 * cR + 8 * kRed + 8) * W * annClauseWidth C ≤
            (8 * cR + 8 * kRed + 8) * W ^ 2 := by
          calc _ ≤ (8 * cR + 8 * kRed + 8) * W * W := Nat.mul_le_mul_left _ hCw
            _ = (8 * cR + 8 * kRed + 8) * W ^ 2 := by ring
        have h1 : (β_neg.length + 1) * (T.length + 1) ≤ 6 * W ^ 2 := by
          calc _ ≤ (2 * W) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 6 * W ^ 2 := by ring
        have h2 : kRed * (β_neg.length + 1) * (T.length + 1) ≤ 6 * (kRed + 1) * W ^ 2 := by
          calc _ ≤ (kRed + 1) * ((β_neg.length + 1) * (T.length + 1)) := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            _ ≤ (kRed + 1) * (6 * W ^ 2) := Nat.mul_le_mul_left _ h1
            _ = 6 * (kRed + 1) * W ^ 2 := by ring
        have h3 : cE + 2 ≤ (cE + 2) * W ^ 2 :=
          Nat.le_mul_of_pos_right _ (by rw [sq]; exact Nat.mul_pos (by omega) (by omega))
        have hsum : (8 * cR + 8 * kRed + 8) + (cE + 12 * cL) + 6 * (kRed + 1) + (cE + 2) ≤
            64 * (cE + cM + cL + cR + kRed + 4) := by omega
        have htot := Nat.mul_le_mul_right (W ^ 2) hsum
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at htot
        have hrhs : 64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 * (π₁.length + 1) =
            64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 * π₁.length +
            64 * (cE + cM + cL + cR + kRed + 4) * W ^ 2 := by ring
        linarith
      · have hB_ge : ∀ x, x ≤ B → x * W ≤ B * W := fun x hx => Nat.mul_le_mul_right W hx
        have hBL_le : BL * (3 * W + 4) ≤ B * W := by
          calc _ ≤ BL * (7 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (7 * BL) * W := by ring
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have hBE_le : BE * (propSize (clauseToProp (encodeAnnClause ρ C)) +
            propSize (clauseToProp T)) ≤ B * W := by
          calc _ ≤ BE * (14 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (14 * BE) * W := by ring
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have hBRed_le : BRed * (T.length + 1) ≤ B * W := by
          calc _ ≤ BRed * (3 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = (3 * BRed) * W := by ring
            _ ≤ B * W := hB_ge _ (by dsimp only [B]; omega)
        have h64W : 64 * W ≤ B * W := hB_ge 64 (by dsimp only [B]; omega)
        repeat' apply max_le
        all_goals
          first
          | exact le_rfl
          | exact hBL_le
          | exact hBE_le
          | exact hBRed_le
          | omega
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hred_mem
        · exact ((hgb.trans hg_T).trans hg_red).subset (hmem D hD)
  obtain ⟨L₂, hg_rep, hmem⟩ := hreplay hproof (fun _ h => h)
  refine ⟨pfx1, L₂, ρ, (hg_def.trans hg_rep).mono ?_ (max_le le_rfl le_rfl), hmem⟩
  dsimp only [k]
  have hdef_le : (4 * cD + 4) * W * allVarsList.length ≤ (4 * cD + 4) * W ^ 2 * π.length := by
    calc (4 * cD + 4) * W * allVarsList.length
        ≤ (4 * cD + 4) * W * (dqbfIRWidth π * π.length) := Nat.mul_le_mul_left _ hall_len
      _ = (4 * cD + 4) * (W * dqbfIRWidth π) * π.length := by ring
      _ ≤ (4 * cD + 4) * (W * W) * π.length := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = (4 * cD + 4) * W ^ 2 * π.length := by rw [sq]
  have hrep_le : (64 * (cE + cM + cL + cR + kRed + 4)) * W ^ 2 * π.length ≤
      (64 * (cE + cM + cL + cR + kRed + 4)) * W ^ 2 * (π.length + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdef_le' : (4 * cD + 4) * W ^ 2 * π.length ≤ (4 * cD + 4) * W ^ 2 * (π.length + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsum : (4 * cD + 4) + 64 * (cE + cM + cL + cR + kRed + 4) ≤
      128 * (cD + cE + cM + cL + cR + kRed + 8) := by omega
  have htot := Nat.mul_le_mul_right (π.length + 1) (Nat.mul_le_mul_right (W ^ 2) hsum)
  rw [Nat.add_mul, Nat.add_mul] at htot
  omega

/-- **Theorem 1 (`mainlncs.tex:778`), sharp repaired bound**: `IndExtFrege + ∀red` p-simulates
`DQBF-IR-calc` in `O((dqbfIRWidth π + matrixWidth φ + 1)^2 * (π.length + 1))` steps and
`O(dqbfIRWidth π + matrixWidth φ + 1)` maximum formula size. -/
theorem indExtFrege_psim_dqbfIR :
    ∃ k B : ℕ, ∀ {pfx0 : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (AnnClause ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      DQBFIRProof pfx0 φ π → [] ∈ π →
      let W := dqbfIRWidth π + matrixWidth φ + 1
      ∃ pfx' L s,
        s ≤ k * W ^ 2 * (π.length + 1) ∧
        IndExtFregeProof pfx0 (φ.map clauseToProp) pfx' L s ∧
        .falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * W := by
  obtain ⟨k, B, hG⟩ := indExtFrege_psim_dqbfIR_grows
  refine ⟨k, B, fun {pfx0 φ π} hφ hproof hnil => ?_⟩
  obtain ⟨pfx', L, ρ, hg, hmem⟩ := hG hφ hproof
  obtain ⟨s, hs, hp, hsz⟩ := hg.toProof
  have hbot : .falsum ∈ L := by
    have := hmem [] hnil
    rwa [encodeAnnClause_nil, clauseToProp_nil] at this
  exact ⟨pfx', L, s, hs, hp, hbot, hsz⟩

end Papers.arxiv_2505_20069
