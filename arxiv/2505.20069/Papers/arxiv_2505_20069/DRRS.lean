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

public import Papers.arxiv_2505_20069.DRRSSim
public import Papers.arxiv_2505_20069.QRATSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Corollary 4 (`IR(D^{rrs})-calc`) and Corollary 5 (`DQRAT`) (Section 4.3)

This module proves the two headline corollaries of Section 4.3 (`mainlncs.tex:1607–1614`):
- **Corollary 4 (`indExtFrege_psim_irDrrs_dqbf`, `indExtFrege_psim_irDrrs`, `mainlncs.tex:1607`)**:
  `IndExtFrege + ∀red` p-simulates `IR(D^{rrs})-calc` for false DQBFs (and in particular false
  prenex QBFs).
- **Corollary 5 (`indExtFrege_psim_dqrat`, `mainlncs.tex:1611`)**: `IndExtFrege + ∀red`
  p-simulates `DQRAT` for false DQBFs.

## Main results

- `Papers.arxiv_2505_20069.indExtFrege_psim_irDrrs_dqbf`,
  `Papers.arxiv_2505_20069.indExtFrege_psim_irDrrs`: **Corollary 4 (`mainlncs.tex:1607`)**.
- `Papers.arxiv_2505_20069.indExtFrege_psim_dqrat`: **Corollary 5 (`mainlncs.tex:1611`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Corollary 4 (`mainlncs.tex:1607`): `IndExtFrege + ∀red` P-Simulates `IR(D^{rrs})-calc` -/

private theorem cnfSize_cons_erase {φ : CNF ℕ} {C : Clause ℕ} (hC : C ∈ φ) :
    cnfSize (C :: φ.erase C) = cnfSize φ := by
  induction φ with
  | nil => simp at hC
  | cons D rs ih =>
    simp only [List.erase_cons]
    by_cases hD : D = C
    · subst hD; simp [cnfSize_eq_sum]
    · simp only [beq_iff_eq, hD, ↓reduceIte]
      have hC' : C ∈ rs := (List.mem_cons.1 hC).resolve_left (Ne.symm hD)
      have h1 := ih hC'
      have hcs1 : cnfSize (D :: rs) = D.length + 1 + cnfSize rs := rfl
      have hcs2 : cnfSize (C :: D :: rs.erase C) =
          C.length + 1 + (D.length + 1 + cnfSize (rs.erase C)) := rfl
      have hcs3 : cnfSize (C :: rs.erase C) = C.length + 1 + cnfSize (rs.erase C) := rfl
      omega

/-- Rename existential variables of a `DQBFIRProof` along a map `f` that fixes `univVars`, maps
`existVars` into `pfx2.existVars` injectively, and maps `pfx1.deps x` to `pfx2.deps (f x)`. -/
private theorem dqbfIR_rename {pfx1 pfx2 : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (AnnClause ℕ)}
    {f : ℕ → ℕ}
    (hU : pfx2.univVars = pfx1.univVars)
    (hfu : ∀ u ∈ pfx1.univVars, f u = u)
    (hfe : ∀ x ∈ pfx1.existVars, f x ∈ pfx2.existVars ∧ pfx2.deps (f x) = pfx1.deps x)
    (hfinj : ∀ x ∈ pfx1.existVars, ∀ y ∈ pfx1.existVars, f x = f y → x = y)
    (hφV : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hproof : DQBFIRProof pfx1 φ π) :
    let renAnn : AnnLit ℕ → AnnLit ℕ := fun a => ⟨(f a.lit.1, a.lit.2), a.ann⟩
    let renCl : AnnClause ℕ → AnnClause ℕ := fun C => C.map renAnn
    DQBFIRProof pfx2 (φ.map (substClauseVars f)) (π.map renCl) ∧
    dqbfIRWidth (π.map renCl) = dqbfIRWidth π := by
  intro renAnn renCl
  have hcl_w : ∀ C : AnnClause ℕ, annClauseWidth (renCl C) = annClauseWidth C := fun C => by
    simp [renCl, renAnn, annClauseWidth_eq_sum, List.map_map, Function.comp_def]
  have hπ_w : ∀ xs : List (AnnClause ℕ), dqbfIRWidth (xs.map renCl) = dqbfIRWidth xs := fun xs => by
    induction xs with
    | nil => rfl
    | cons C rest ih =>
      simp only [List.map_cons, dqbfIRWidth_cons, hcl_w, ih]
  refine ⟨?_, hπ_w π⟩
  have hmem_exist : ∀ π' : List (AnnClause ℕ), DQBFIRProof pfx1 φ π' →
      ∀ C ∈ π', ∀ a ∈ C, a.lit.1 ∈ pfx1.existVars := by
    intro π' hp; induction hp with
    | nil => intro _ h; simp at h
    | @ax π' C _ _ _ ih =>
      intro D hD a ha
      rcases List.mem_cons.1 hD with rfl | hD
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
        exact of_decide_eq_true (List.mem_filter.1 hl).2
      · exact ih D hD a ha
    | @inst π' C β _ hC _ ih =>
      intro D hD a ha
      rcases List.mem_cons.1 hD with rfl | hD
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact ih C hC b hb
      · exact ih D hD a ha
    | @res π' C₁ C₂ x τ _ h1 h2 _ _ ih =>
      intro D hD a ha
      rcases List.mem_cons.1 hD with rfl | hD
      · rcases List.mem_append.1 ha with ha | ha
        · exact ih C₁ h1 a (List.mem_filter.1 ha).1
        · exact ih C₂ h2 a (List.mem_filter.1 ha).1
      · exact ih D hD a ha
  induction hproof with
  | nil => exact DQBFIRProof.nil
  | @ax π' C hprev hCφ hnt ih =>
    simp only [List.map_cons]
    have hnt' : ∀ u ∈ pfx2.univVars, ¬ ((u, true) ∈ substClauseVars f C ∧
        (u, false) ∈ substClauseVars f C) := by
      intro u hu ⟨hT, hF⟩
      rw [hU] at hu
      have hpull : ∀ b : Bool, (u, b) ∈ substClauseVars f C → (u, b) ∈ C := by
        intro b hm
        obtain ⟨l, hl, hEq⟩ := List.mem_map.1 hm
        have h1 : f l.1 = u := (Prod.mk.inj hEq).1
        have h2 : l.2 = b := (Prod.mk.inj hEq).2
        have hlU : l.1 ∈ pfx1.univVars := by
          rcases Finset.mem_union.1 (hφV C hCφ l hl) with hU' | hE'
          · exact hU'
          · exact absurd (h1 ▸ (hfe l.1 hE').1)
              (Finset.disjoint_left.1 pfx2.disjoint (hU.symm ▸ hu))
        rw [hfu l.1 hlU] at h1
        rcases l with ⟨lv, lb⟩; dsimp only at h1 h2; subst h1; subst h2; exact hl
      exact hnt u hu ⟨hpull true hT, hpull false hF⟩
    have hax_eq : renCl (axiomClause pfx1 C) = axiomClause pfx2 (substClauseVars f C) := by
      have htau : axiomTau pfx2 (substClauseVars f C) = axiomTau pfx1 C := by
        ext l
        simp only [axiomTau_eq_toFinset, substClauseVars_eq_map, List.mem_toFinset, List.mem_map,
          List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨r, ⟨⟨q, hqC, rfl⟩, hrU⟩, rfl⟩
          have hqU : q.1 ∈ pfx1.univVars := by
            rcases Finset.mem_union.1 (hφV C hCφ q hqC) with hU' | hE'
            · exact hU'
            · exact absurd (hfe q.1 hE').1 (Finset.disjoint_left.1 pfx2.disjoint hrU)
          exact ⟨q, ⟨hqC, hqU⟩, by
            rcases q with ⟨qv, qb⟩; simp [Std.Sat.Literal.negate, hfu qv hqU]⟩
        · rintro ⟨q, ⟨hqC, hqU⟩, rfl⟩
          refine ⟨(f q.1, q.2), ⟨⟨q, hqC, rfl⟩, ?_⟩, ?_⟩
          · rw [hfu q.1 hqU, hU]; exact hqU
          · rcases q with ⟨qv, qb⟩; simp [Std.Sat.Literal.negate, hfu qv hqU]
      have hfilt : (substClauseVars f C).filter (fun l => decide (l.1 ∈ pfx2.existVars)) =
          (C.filter (fun l => decide (l.1 ∈ pfx1.existVars))).map (fun l => (f l.1, l.2)) := by
        have haux : ∀ xs : Clause ℕ, (∀ l ∈ xs, l.1 ∈ pfx1.allVars) →
            (substClauseVars f xs).filter (fun l => decide (l.1 ∈ pfx2.existVars)) =
            (xs.filter (fun l => decide (l.1 ∈ pfx1.existVars))).map (fun l => (f l.1, l.2)) := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons l rs ihr =>
            intro hxs
            have hl := hxs l List.mem_cons_self
            have ihr' := ihr fun r hr => hxs r (List.mem_cons_of_mem _ hr)
            simp only [substClauseVars_cons, List.filter_cons]
            rcases Finset.mem_union.1 hl with hU' | hE'
            · have h1 : l.1 ∉ pfx1.existVars := Finset.disjoint_left.1 pfx1.disjoint hU'
              have h2 : f l.1 ∉ pfx2.existVars := by
                rw [hfu l.1 hU']; exact Finset.disjoint_left.1 pfx2.disjoint (hU.symm ▸ hU')
              rw [decide_eq_false h1, decide_eq_false h2]
              simp only [Bool.false_eq_true, ↓reduceIte, ihr']
            · have h2 : f l.1 ∈ pfx2.existVars := (hfe l.1 hE').1
              rw [decide_eq_true hE', decide_eq_true h2]
              simp only [↓reduceIte, List.map_cons, ihr']
        exact haux C (hφV C hCφ)
      simp only [renCl, axiomClause_eq_map, hfilt, htau, List.map_map, Function.comp_def]
      refine List.map_congr_left fun l hl => ?_
      have hlE : l.1 ∈ pfx1.existVars := of_decide_eq_true (List.mem_filter.1 hl).2
      simp only [renAnn, restrictDep, (hfe l.1 hlE).2]
    rw [hax_eq]
    exact ih.ax (List.mem_map.2 ⟨C, hCφ, rfl⟩) hnt'
  | @inst π' C β hprev hC hβ ih =>
    simp only [List.map_cons]
    have hβ' : IsUnivAssign pfx2 β := ⟨hβ.1, fun l hl => hU.symm ▸ hβ.2 l hl⟩
    have hinst_eq : renCl (instClause pfx1 C β) = instClause pfx2 (renCl C) β := by
      simp only [renCl, instClause_eq_map, List.map_map, Function.comp_def]
      refine List.map_congr_left fun a ha => ?_
      have haE : a.lit.1 ∈ pfx1.existVars := hmem_exist π' hprev C hC a ha
      simp only [renAnn, restrictDep, (hfe a.lit.1 haE).2]
    rw [hinst_eq]
    exact ih.inst (List.mem_map.2 ⟨C, hC, rfl⟩) hβ'
  | @res π' C₁ C₂ x τ hprev h1 h2 hx1 hx2 ih =>
    simp only [List.map_cons]
    have hxE : x ∈ pfx1.existVars := hmem_exist π' hprev C₁ h1 ⟨(x, true), τ⟩ hx1
    have hres_eq : renCl (resClause C₁ C₂ x τ) = resClause (renCl C₁) (renCl C₂) (f x) τ := by
      have hfilt : ∀ (D : AnnClause ℕ) (b : Bool), (∀ a ∈ D, a.lit.1 ∈ pfx1.existVars) →
          renCl (D.filter (· ≠ ⟨(x, b), τ⟩)) = (renCl D).filter (· ≠ ⟨(f x, b), τ⟩) := by
        intro D b hDE
        induction D with
        | nil => rfl
        | cons a rs ihr =>
          have haE := hDE a List.mem_cons_self
          have ihr' := ihr fun r hr => hDE r (List.mem_cons_of_mem _ hr)
          simp only [renCl, List.filter_cons, List.map_cons] at ihr' ⊢
          have hiff : (renAnn a ≠ ⟨(f x, b), τ⟩) ↔ (a ≠ ⟨(x, b), τ⟩) := by
            constructor
            · intro h hEq; exact h (by rw [hEq])
            · intro h hEq
              apply h
              have h1' : f a.lit.1 = f x := (Prod.mk.inj (congrArg AnnLit.lit hEq)).1
              have h2' : a.lit.2 = b := (Prod.mk.inj (congrArg AnnLit.lit hEq)).2
              have h3' : a.ann = τ := congrArg AnnLit.ann hEq
              have hax : a.lit.1 = x := hfinj a.lit.1 haE x hxE h1'
              cases a with
              | mk lit ann =>
                cases lit with
                | mk av ab =>
                  dsimp only at hax h2' h3'; subst hax; subst h2'; subst h3'; rfl
          by_cases ha : a ≠ ⟨(x, b), τ⟩
          · have ha' : renAnn a ≠ ⟨(f x, b), τ⟩ := hiff.2 ha
            simp only [decide_eq_true ha, decide_eq_true ha', ↓reduceIte, List.map_cons, ihr']
          · have ha' : ¬ (renAnn a ≠ ⟨(f x, b), τ⟩) := fun h => ha (hiff.1 h)
            simp only [decide_eq_false ha, decide_eq_false ha', Bool.false_eq_true, ↓reduceIte,
              ihr']
      simp only [resClause_eq_append]
      rw [show renCl (C₁.filter (· ≠ ⟨(x, true), τ⟩) ++ C₂.filter (· ≠ ⟨(x, false), τ⟩)) =
            renCl (C₁.filter (· ≠ ⟨(x, true), τ⟩)) ++ renCl (C₂.filter (· ≠ ⟨(x, false), τ⟩)) from
          List.map_append ..,
        hfilt C₁ true (hmem_exist π' hprev C₁ h1), hfilt C₂ false (hmem_exist π' hprev C₂ h2)]
    rw [hres_eq]
    exact ih.res (List.mem_map.2 ⟨C₁, h1, rfl⟩) (List.mem_map.2 ⟨C₂, h2, rfl⟩)
      (List.mem_map.2 ⟨⟨(x, true), τ⟩, hx1, rfl⟩) (List.mem_map.2 ⟨⟨(x, false), τ⟩, hx2, rfl⟩)

/-- **Corollary 4 (DQBF form, `mainlncs.tex:1607`)**: `IndExtFrege + ∀red` p-simulates
`IR(D^{rrs})-calc` for all false DQBFs in `O(M^6 + W^2 * (|π| + 1))` steps and `O(M^2 + W)` max
formula size, where `M = cnfSize φ + |E| + |U| + 1` and `W = dqbfIRWidth π + matrixWidth φ + 1`. -/
theorem indExtFrege_psim_irDrrs_dqbf :
    ∃ k B : ℕ, ∀ {pfx0 : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (AnnClause ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      IRDrrsProof pfx0 φ π → [] ∈ π →
      let M := cnfSize φ + pfx0.existVars.card + pfx0.univVars.card + 1
      let W := dqbfIRWidth π + matrixWidth φ + 1
      ∃ pfx' L s,
        s ≤ k * (M ^ 6 + W ^ 2 * (π.length + 1)) ∧
        IndExtFregeProof pfx0 (φ.map clauseToProp) pfx' L s ∧
        .falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * (M ^ 2 + W) := by
  obtain ⟨kP, BP, hP⟩ := lem_drrs_prefix_sim
  obtain ⟨kIR, BIR, hIR⟩ := indExtFrege_psim_dqbfIR_grows
  refine ⟨kP + kIR + 4, BP + BIR + 8, fun {pfx0 φ π} hφV hproof hnil => ?_⟩
  intro M W
  have hφ₀_v : VarsInPrefix pfx0 (φ.map clauseToProp) := fun A hA w hw => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hφV C hC l hl
  -- Step 1: emit all input clause axioms of `φ` into `L₀`.
  have hemit : ∀ (xs : CNF ℕ), (∀ C ∈ xs, C ∈ φ) →
      ∃ L₀, IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx0 L₀ xs.length (5 * M) ∧
        ∀ C ∈ xs, clauseToProp C ∈ L₀ := by
    intro xs; induction xs with
    | nil =>
      intro _
      exact ⟨[], IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons C rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmr⟩ := ih fun D hD => hxs D (List.mem_cons_of_mem _ hD)
      have hCφ : C ∈ φ := hxs C List.mem_cons_self
      have hg1 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx0)
        (L₁ := Lr) (List.mem_map.2 ⟨C, hCφ, rfl⟩)
        (hφ₀_v _ (List.mem_map.2 ⟨C, hCφ, rfl⟩))
      have hClen : C.length ≤ M := (clause_length_le_cnfSize hCφ).trans (by omega)
      have hszC : propSize (clauseToProp C) ≤ 5 * M :=
        (propSize_clauseToProp_le C).trans (by omega)
      refine ⟨clauseToProp C :: Lr, (hgr.trans hg1).mono (by simp [List.length_cons])
        (max_le le_rfl hszC), fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmr D hD')
  obtain ⟨L₀, hg₀, hL₀_mem⟩ := hemit φ (fun _ h => h)
  have hL₀v : VarsInPrefix pfx0 L₀ := hg₀.varsInPrefix (by simp)
  -- Step 2: simulate full-prefix `D^{rrs}` reduction via `lem_drrs_prefix_sim`.
  obtain ⟨pfx1, L₁, f, hg1, hU1, hf_u, hf_info, hf_inj, hφ1⟩ :=
    hP pfx0.existVars pfx0.univVars pfx0.univVars.card hφ₀_v hL₀v (DQBFPrefix.Extends.refl _)
      (Finset.Subset.refl _) (Finset.Subset.refl _) (fun x _ => pfx0.deps_subset x) le_rfl
      hL₀_mem hφV (fun _ _ _ _ hE => hE)
  -- Step 3: rename the `DQBFIRProof (drrsPrefix pfx0 φ) φ π` along `f` to `(pfx1, φ.map f)`.
  obtain ⟨hproof', hw_eq⟩ := dqbfIR_rename (pfx1 := drrsPrefix pfx0 φ) (pfx2 := pfx1)
    (φ := φ) (π := π) (f := f) hU1 hf_u hf_info hf_inj hφV hproof
  have hφ'_V : ∀ C ∈ φ.map (substClauseVars f), ∀ l ∈ C, l.1 ∈ pfx1.allVars := by
    intro C hC l hl
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    rcases Finset.mem_union.1 (hφV D hD r hr) with hU | hE
    · rw [hf_u r.1 hU]; exact Finset.mem_union_left _ (hU1.symm ▸ hU)
    · exact Finset.mem_union_right _ (hf_info r.1 hE).1
  have hnil' : ([] : AnnClause ℕ) ∈
      π.map (fun C => C.map (fun a => ⟨(f a.lit.1, a.lit.2), a.ann⟩)) :=
    List.mem_map.2 ⟨([] : AnnClause ℕ), hnil, rfl⟩
  -- Step 4: run Theorem 1 (`indExtFrege_psim_dqbfIR_grows`) on `(pfx1, φ.map f, π')` and lift.
  obtain ⟨pfx2, L₂, ρIR, hgIR, hL₂_mem⟩ := hIR hφ'_V hproof'
  have hbot₂ : .falsum ∈ L₂ := by
    have := hL₂_mem [] hnil'
    rwa [encodeAnnClause_nil, clauseToProp_nil] at this
  have hmw_eq : matrixWidth (φ.map (substClauseVars f)) = matrixWidth φ := by
    have haux : ∀ xs : CNF ℕ, matrixWidth (xs.map (substClauseVars f)) = matrixWidth xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons C rs ih =>
        simp only [List.map_cons, matrixWidth_cons, substClauseVars_length, ih]
    exact haux φ
  have hW_eq : dqbfIRWidth (π.map (fun C => C.map (fun a => ⟨(f a.lit.1, a.lit.2), a.ann⟩))) +
      matrixWidth (φ.map (substClauseVars f)) + 1 = W := by
    rw [hw_eq, hmw_eq]
  obtain ⟨L₃, hg2, hL₃_sub⟩ := IndExtGrows.lift_axioms hφ₀_v
    ((hg₀.trans hg1).varsInPrefix (by simp)) hg1.1
    (fun A hA => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
      exact hφ1 D hD)
    hgIR
  have htot := (hg₀.trans hg1).trans hg2
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM6 : M ≤ M ^ 6 := hM2.trans (by
    have h1 : M ^ 2 ≤ M ^ 4 := by
      rw [show M ^ 4 = M ^ 2 * M ^ 2 by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : M ^ 4 ≤ M ^ 6 := by
      rw [show M ^ 6 = M ^ 4 * M ^ 2 by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans h2)
  have hφ_len : φ.length ≤ M := (length_le_cnfSize φ).trans (by omega)
  have hmono : IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx2 L₃
      ((kP + kIR + 4) * (M ^ 6 + W ^ 2 * (π.length + 1))) ((BP + BIR + 8) * (M ^ 2 + W)) := by
    refine htot.mono ?_ ?_
    · rw [hW_eq, List.length_map]
      have h1 : φ.length ≤ 4 * M ^ 6 := by omega
      have h2 : kP * M ^ 6 + kIR * W ^ 2 * (π.length + 1) + φ.length ≤
          (kP + kIR + 4) * (M ^ 6 + W ^ 2 * (π.length + 1)) := by
        have h3 : (kP + 4) * M ^ 6 ≤ (kP + kIR + 4) * M ^ 6 := Nat.mul_le_mul_right _ (by omega)
        have h4 : kIR * (W ^ 2 * (π.length + 1)) ≤ (kP + kIR + 4) * (W ^ 2 * (π.length + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        have h5 : kIR * W ^ 2 * (π.length + 1) = kIR * (W ^ 2 * (π.length + 1)) := by ring
        calc kP * M ^ 6 + kIR * W ^ 2 * (π.length + 1) + φ.length
            ≤ (kP + 4) * M ^ 6 + kIR * (W ^ 2 * (π.length + 1)) := by
              rw [Nat.add_mul, h5]; omega
          _ ≤ (kP + kIR + 4) * M ^ 6 + (kP + kIR + 4) * (W ^ 2 * (π.length + 1)) :=
              Nat.add_le_add h3 h4
          _ = (kP + kIR + 4) * (M ^ 6 + W ^ 2 * (π.length + 1)) := by ring
      dsimp only [M] at h2 ⊢; omega
    · rw [hW_eq]
      have h1 : 5 * M ≤ (BP + BIR + 8) * (M ^ 2 + W) := by
        calc 5 * M ≤ 5 * M ^ 2 := Nat.mul_le_mul_left 5 hM2
          _ ≤ (BP + BIR + 8) * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (BP + BIR + 8) * (M ^ 2 + W) := Nat.mul_le_mul_left _ (by omega)
      have h2 : BP * M ^ 2 ≤ (BP + BIR + 8) * (M ^ 2 + W) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : BIR * W ≤ (BP + BIR + 8) * (M ^ 2 + W) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact max_le (max_le h1 h2) h3
  obtain ⟨s, hs, hp, hsz⟩ := hmono.toProof
  exact ⟨pfx2, L₃, s, hs, hp, hL₃_sub .falsum hbot₂, hsz⟩

/-- **Corollary 4 (QBF form, `mainlncs.tex:1607`)**: `IndExtFrege + ∀red` p-simulates
`IR(D^{rrs})-calc` for false prenex QBFs `(P, φ)`. -/
theorem indExtFrege_psim_irDrrs :
    ∃ k B : ℕ, ∀ {P : PrenexPrefix ℕ} {φ : CNF ℕ} {π : List (AnnClause ℕ)},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      IRDrrsProof P.toDQBFPrefix φ π → [] ∈ π →
      let M := cnfSize φ + P.toDQBFPrefix.existVars.card + P.toDQBFPrefix.univVars.card + 1
      let W := dqbfIRWidth π + matrixWidth φ + 1
      ∃ pfx' L s,
        s ≤ k * (M ^ 6 + W ^ 2 * (π.length + 1)) ∧
        IndExtFregeProof P.toDQBFPrefix (φ.map clauseToProp) pfx' L s ∧
        .falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * (M ^ 2 + W) := by
  obtain ⟨k, B, h⟩ := indExtFrege_psim_irDrrs_dqbf
  exact ⟨k, B, fun hφ hpr hnil => h hφ hpr hnil⟩

/-! ### 2. Corollary 5 (`mainlncs.tex:1611`): `IndExtFrege + ∀red` P-Simulates `DQRAT` -/

/-- **Corollary 5 (`mainlncs.tex:1611`)**: `IndExtFrege + ∀red` p-simulates `DQRAT` for false
DQBFs: every size-bounded `DQRAT` refutation (`DQRATProofBounded pfx0 φ₀ W pfx φ s` with `[] ∈ φ`)
is simulated in `O((W + 1)^6 * (s + 1))` steps and `O((W + 1)^2)` max formula size. -/
theorem indExtFrege_psim_dqrat :
    ∃ k B : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ₀ φ : CNF ℕ} {W s : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      [] ∈ φ →
      ∃ pfx' L t,
        t ≤ k * (W + 1) ^ 6 * (s + 1) ∧
        IndExtFregeProof pfx0 (φ₀.map clauseToProp) pfx' L t ∧
        .falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * (W + 1) ^ 2 := by
  obtain ⟨kATA, BATA, hATA⟩ := lem_ATA
  obtain ⟨kQA, BQA, hQA⟩ := lem_QRATA
  obtain ⟨kUR, BUR, hUR⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨kCW, BCW, hCW⟩ := frege_clause_weaken
  obtain ⟨kMR, BMR, hMR⟩ := lem_mixedred_active
  obtain ⟨kDR, BDR, hDR⟩ := lem_drrs_prefix_sim
  let K := 256 * (kATA + kQA + kUR + kCW + kMR + kDR + 16)
  let B0 := 64 * (BATA + BQA + BUR + BCW + BMR + BDR + 16)
  refine ⟨K, B0, fun {pfx0 pfx φ₀ φ W s} hφ₀V hproof hnil => ?_⟩
  set M := W + 1
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM4 : M ^ 3 ≤ M ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (M ^ 3) hM1
  have hM6 : M ^ 4 ≤ M ^ 6 := by
    rw [show M ^ 6 = M ^ 4 * M ^ 2 by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hφ₀_v : VarsInPrefix pfx0 (φ₀.map clauseToProp) := fun A hA w hw => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hφ₀V C hC l hl
  -- Main invariant over `DQRATProofBounded`: maintain an injection `ρ : ℕ → ℕ` on `pfx'.allVars`
  -- matching `univVars`, `existVars`, and `deps`, with `substClauseVars ρ C ∈ L₁` for all `C ∈ φ'`.
  have hsim : ∀ {pfx' : DQBFPrefix ℕ} {φ' : CNF ℕ} {t : ℕ},
      DQRATProofBounded pfx0 φ₀ W pfx' φ' t →
      ∃ (pfx1 : DQBFPrefix ℕ) (L₁ : List (Proposition ℕ)) (ρ : ℕ → ℕ),
        IndExtGrows pfx0 (φ₀.map clauseToProp) pfx0 [] pfx1 L₁ (K * M ^ 6 * (t + 1)) (B0 * M ^ 2) ∧
        (∀ u ∈ pfx'.univVars, ρ u ∈ pfx1.univVars) ∧
        (∀ x ∈ pfx'.existVars, ρ x ∈ pfx1.existVars ∧ pfx1.deps (ρ x) = (pfx'.deps x).image ρ) ∧
        (∀ v₁ ∈ pfx'.allVars, ∀ v₂ ∈ pfx'.allVars, ρ v₁ = ρ v₂ → v₁ = v₂) ∧
        (∀ C ∈ φ', ∀ l ∈ C, l.1 ∈ pfx'.allVars) ∧
        (cnfSize φ' + pfx'.existVars.card + pfx'.univVars.card ≤ W) ∧
        (∀ C ∈ φ', clauseToProp (substClauseVars ρ C) ∈ L₁) := by
    intro pfx' φ' t hp
    induction hp with
    | init hW0 =>
      -- Emit all axioms of `φ₀` with `ρ = id`.
      have hemit : ∀ (xs : CNF ℕ), (∀ C ∈ xs, C ∈ φ₀) →
          ∃ L₀, IndExtGrows pfx0 (φ₀.map clauseToProp) pfx0 [] pfx0 L₀ xs.length (5 * M) ∧
            ∀ C ∈ xs, clauseToProp C ∈ L₀ := by
        intro xs; induction xs with
        | nil =>
          intro _
          exact ⟨[], IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
            fun _ h => absurd h List.not_mem_nil⟩
        | cons C rest ihc =>
          intro hxs
          obtain ⟨Lr, hgr, hmr⟩ := ihc fun D hD => hxs D (List.mem_cons_of_mem _ hD)
          have hCφ : C ∈ φ₀ := hxs C List.mem_cons_self
          have hg1 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ₀.map clauseToProp)
            (pfx1 := pfx0) (L₁ := Lr) (List.mem_map.2 ⟨C, hCφ, rfl⟩)
            (hφ₀_v _ (List.mem_map.2 ⟨C, hCφ, rfl⟩))
          have hClen : C.length ≤ M := ((clause_length_le_cnfSize hCφ).trans (by omega))
          have hszC : propSize (clauseToProp C) ≤ 5 * M :=
            (propSize_clauseToProp_le C).trans (by omega)
          refine ⟨clauseToProp C :: Lr, (hgr.trans hg1).mono (by simp [List.length_cons])
            (max_le le_rfl hszC), fun D hD => ?_⟩
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmr D hD')
      obtain ⟨L₀, hg₀, hL₀⟩ := hemit φ₀ (fun _ h => h)
      have hlen : φ₀.length ≤ M := (length_le_cnfSize φ₀).trans (by omega)
      refine ⟨pfx0, L₀, id, hg₀.mono ?_ ?_, fun _ h => h, fun x _ => ⟨by assumption, by simp⟩,
        fun _ _ _ _ h => h, hφ₀V, hW0, fun C hC => by simpa [substClauseVars_eq_map] using hL₀ C hC⟩
      · calc φ₀.length ≤ M := hlen
          _ ≤ M ^ 6 := hM2.trans (hM3.trans (hM4.trans hM6))
          _ ≤ K * M ^ 6 * (0 + 1) := by
              rw [Nat.zero_add, Nat.mul_one]
              exact Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
      · calc 5 * M ≤ 5 * M ^ 2 := Nat.mul_le_mul_left 5 hM2
          _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
    | @ata pfx_c φ_c t_c C hprev hClen hW' hCV hup ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      have hup' : UPRefutes ((substClauseVars ρ C).map (fun l => [l.negate]) ++
          φ_c.map (substClauseVars ρ)) := by
        have h1 := upRefutes_substClauseVars (f := ρ) (φ := C.map (fun l => [l.negate]) ++ φ_c)
          (fun D₁ hD₁ l₁ hl₁ D₂ hD₂ l₂ hl₂ hEq => by
            have hmemV : ∀ D ∈ C.map (fun l => [l.negate]) ++ φ_c,
                ∀ l ∈ D, l.1 ∈ pfx_c.allVars := by
              intro D hD l hl
              rcases List.mem_append.1 hD with h1 | h2
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
                rw [List.mem_singleton.1 hl]; simpa [Std.Sat.Literal.negate] using hCV r hr
              · exact hφV D h2 l hl
            exact hρInj _ (hmemV D₁ hD₁ l₁ hl₁) _ (hmemV D₂ hD₂ l₂ hl₂) hEq) hup
        have hmap_eq : (C.map (fun l => [l.negate]) ++ φ_c).map (substClauseVars ρ) =
            (substClauseVars ρ C).map (fun l => [l.negate]) ++ φ_c.map (substClauseVars ρ) := by
          rw [List.map_append]; congr 1
          simp only [substClauseVars_eq_map, List.map_map, Function.comp_def]
          refine List.map_congr_left fun l _ => ?_
          rcases l with ⟨v, b⟩; cases b <;> rfl
        rwa [hmap_eq] at h1
      have hρ_all : ∀ v ∈ pfx_c.allVars, ρ v ∈ pfx1.allVars := fun v hv =>
        (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_left _ (hρU v h))
          (fun h => Finset.mem_union_right _ (hρE v h).1)
      obtain ⟨L₂, hg2, hC_in⟩ := hATA (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀.map clauseToProp)
        (L₁ := L₁) (φ := φ_c.map (substClauseVars ρ)) (C := substClauseVars ρ C)
        (fun D hD => by obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD; exact hφL E hE)
        (fun D hD r hr => by
          obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
          exact hρ_all l.1 (hφV E hE l hl))
        (fun r hr => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr; exact hρ_all l.1 (hCV l hl))
        hup'
      have hsz_le : cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length + 1 ≤
          2 * M := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length]; omega
      refine ⟨pfx1, L₂, ρ, (hg1.trans hg2).mono ?_ ?_, hρU, hρE, hρInj,
        fun D hD => (List.mem_cons.1 hD).elim (fun h => h ▸ hCV) (hφV D),
        hW', fun D hD => by
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact hC_in
          · exact hg2.subset (hφL D hD')⟩
      · have h1 : kATA * (cnfSize (φ_c.map (substClauseVars ρ)) +
            (substClauseVars ρ C).length + 1) ^ 3 ≤ K * M ^ 6 := by
          have hp3 : (cnfSize (φ_c.map (substClauseVars ρ)) +
              (substClauseVars ρ C).length + 1) ^ 3 ≤ 8 * M ^ 3 := by
            calc _ ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left hsz_le 3
              _ = 8 * M ^ 3 := by ring
          calc _ ≤ kATA * (8 * M ^ 3) := Nat.mul_le_mul_left _ hp3
            _ = (8 * kATA) * M ^ 3 := by ring
            _ ≤ K * M ^ 3 := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
            _ ≤ K * M ^ 6 := Nat.mul_le_mul_left _ (hM4.trans hM6)
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [hrhs]; omega
      · have h1 : BATA * (cnfSize (φ_c.map (substClauseVars ρ)) +
            (substClauseVars ρ C).length + 1) ≤ B0 * M ^ 2 := by
          calc _ ≤ BATA * (2 * M) := Nat.mul_le_mul_left _ hsz_le
            _ = (2 * BATA) * M := by ring
            _ ≤ B0 * M := Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_left _ hM2
        exact max_le le_rfl h1
    | @dqratExist pfx_c φ_c t_c C l hprev hClen hW' hlC hlE hCV hup ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      have hρ_all : ∀ v ∈ pfx_c.allVars, ρ v ∈ pfx1.allVars := fun v hv =>
        (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_left _ (hρU v h))
          (fun h => Finset.mem_union_right _ (hρE v h).1)
      have hl_sub : (ρ l.1, l.2) ∈ substClauseVars ρ C := List.mem_map.2 ⟨l, hlC, rfl⟩
      have hO_sub : ∀ D ∈ φ_c,
          substClauseVars ρ (outerClauseDQBFExist pfx_c l D) ⊆
          outerClauseDQBFExist pfx1 (ρ l.1, l.2) (substClauseVars ρ D) := fun D _ r hr => by
        obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 hr
        obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hkO
        simp only [decide_eq_true_eq] at hcond
        refine List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hkD, rfl⟩, decide_eq_true ?_⟩
        rcases hcond with ⟨hkE, hsubD, hne⟩ | ⟨hkU, hmemD⟩
        · left
          refine ⟨(hρE k.1 hkE).1, ?_, fun hEq => hne (hρInj k.1 (Finset.mem_union_right _ hkE)
            l.1 (Finset.mem_union_right _ hlE) hEq)⟩
          rw [(hρE k.1 hkE).2, (hρE l.1 hlE).2]
          exact Finset.image_subset_image hsubD
        · right
          refine ⟨hρU k.1 hkU, ?_⟩
          rw [(hρE l.1 hlE).2]
          exact Finset.mem_image_of_mem ρ hmemD
      obtain ⟨pfx2, L₂, x', hx'F, hx'E, hx'D, hg2, hnew_in⟩ :=
        hQA (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀.map clauseToProp) (L₁ := L₁)
          (φ := φ_c.map (substClauseVars ρ)) (C := substClauseVars ρ C) (l := (ρ l.1, l.2))
          hφ₀_v (hg1.varsInPrefix (by simp)) hg1.1
          (fun D hD => by obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD; exact hφL E hE)
          (fun D hD r hr => by
            obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
            exact hρ_all q.1 (hφV E hE q hq))
          (fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact hρ_all q.1 (hCV q hq))
          hl_sub (hρE l.1 hlE).1
          (fun D hD hneg => by
            obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
            have hlnegE : l.negate ∈ E := by
              obtain ⟨q, hq, hEq⟩ := List.mem_map.1 hneg
              rcases q with ⟨qv, qb⟩; rcases l with ⟨lv, lb⟩
              simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
              have h1 := hρInj qv (hφV E hE (qv, qb) hq) lv (Finset.mem_union_right _ hlE) hEq.1
              have h2 := hEq.2; subst h1; subst h2; exact hq
            have hbase := upRefutes_substClauseVars (f := ρ)
              (φ := C.map (fun r => [r.negate]) ++
                (outerClauseDQBFExist pfx_c l E).map (fun r => [r.negate]) ++ φ_c)
              (fun D₁ hD₁ l₁ hl₁ D₂ hD₂ l₂ hl₂ hEq => by
                have hmemV : ∀ K ∈ C.map (fun r => [r.negate]) ++
                    (outerClauseDQBFExist pfx_c l E).map (fun r => [r.negate]) ++ φ_c,
                    ∀ q ∈ K, q.1 ∈ pfx_c.allVars := by
                  intro K hK q hq
                  rcases List.mem_append.1 hK with h12 | h3
                  · rcases List.mem_append.1 h12 with h1 | h2
                    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
                      rw [List.mem_singleton.1 hq]; simpa [Std.Sat.Literal.negate] using hCV r hr
                    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
                      rw [List.mem_singleton.1 hq]
                      simpa [Std.Sat.Literal.negate] using hφV E hE r (List.mem_filter.1 hr).1
                  · exact hφV K h3 q hq
                exact hρInj _ (hmemV D₁ hD₁ l₁ hl₁) _ (hmemV D₂ hD₂ l₂ hl₂) hEq)
              (hup E hE hlnegE)
            refine hbase.mono fun K hK => ?_
            obtain ⟨K₀, hK₀, rfl⟩ := List.mem_map.1 hK
            simp only [List.mem_append, List.mem_map] at hK₀ ⊢
            rcases hK₀ with (⟨r, hrC, rfl⟩ | ⟨r, hrO, rfl⟩) | hKφ
            · left; left
              refine ⟨(ρ r.1, r.2), List.mem_map.2 ⟨r, hrC, rfl⟩, ?_⟩
              rcases r with ⟨rv, rb⟩; cases rb <;> rfl
            · left; right
              refine ⟨(ρ r.1, r.2), hO_sub E hE (List.mem_map.2 ⟨r, hrO, rfl⟩), ?_⟩
              rcases r with ⟨rv, rb⟩; cases rb <;> rfl
            · exact Or.inr ⟨K₀, hKφ, rfl⟩)
      let ρ' : ℕ → ℕ := Function.update ρ l.1 x'
      have hren_eq : ∀ D : Clause ℕ, (∀ r ∈ D, r.1 ∈ pfx_c.allVars) →
          renameVarClause (ρ l.1) x' (substClauseVars ρ D) = substClauseVars ρ' D := by
        intro D hDV
        simp only [renameVarClause_eq_map, substClauseVars_eq_map, List.map_map]
        refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_def, renameVarLit_eq_ite, ρ']
        by_cases hrl : r.1 = l.1
        · simp [hrl]
        · have hne : ρ r.1 ≠ ρ l.1 := fun h =>
            hrl (hρInj r.1 (hDV r hr) l.1 (Finset.mem_union_right _ hlE) h)
          simp [hne, hrl]
      have hS_le : cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
          (pfx1.deps (ρ l.1)).card + 1 ≤ 3 * M := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length, (hρE l.1 hlE).2]
        have h1 : ((pfx_c.deps l.1).image ρ).card ≤ pfx_c.univVars.card :=
          Finset.card_image_le.trans (Finset.card_le_card (pfx_c.deps_subset l.1))
        omega
      refine ⟨pfx2, L₂, ρ', (hg1.trans hg2).mono ?_ ?_, ?_, ?_, ?_,
        fun D hD => (List.mem_cons.1 hD).elim (fun h => h ▸ hCV) (hφV D),
        hW', fun D hD => ?_⟩
      · have hp4 : (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 4 ≤ 81 * M ^ 4 := by
          calc _ ≤ (3 * M) ^ 4 := Nat.pow_le_pow_left hS_le 4
            _ = 81 * M ^ 4 := by ring
        have h1 : kQA * (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 4 ≤ K * M ^ 6 := by
          calc _ ≤ kQA * (81 * M ^ 4) := Nat.mul_le_mul_left _ hp4
            _ = (81 * kQA) * M ^ 4 := by ring
            _ ≤ K * M ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
            _ ≤ K * M ^ 6 := Nat.mul_le_mul_left _ hM6
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        dsimp only; rw [hrhs]; omega
      · have hp2 : (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 2 ≤ 9 * M ^ 2 := by
          calc _ ≤ (3 * M) ^ 2 := Nat.pow_le_pow_left hS_le 2
            _ = 9 * M ^ 2 := by ring
        have h1 : BQA * (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 2 ≤ B0 * M ^ 2 := by
          calc _ ≤ BQA * (9 * M ^ 2) := Nat.mul_le_mul_left _ hp2
            _ = (9 * BQA) * M ^ 2 := by ring
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
        dsimp only; exact max_le le_rfl h1
      · intro u hu
        have hne : u ≠ l.1 := fun h => Finset.disjoint_left.1 pfx_c.disjoint hu (h ▸ hlE)
        simp only [ρ', Function.update_of_ne hne]; exact hg2.1.1 (hρU u hu)
      · intro x hx
        have himg : (pfx_c.deps x).image ρ' = (pfx_c.deps x).image ρ :=
          Finset.image_congr fun u hu => by
            have hne : u ≠ l.1 := fun h =>
              Finset.disjoint_left.1 pfx_c.disjoint (pfx_c.deps_subset x hu) (h ▸ hlE)
            simp [ρ', hne]
        rw [himg]
        by_cases hxl : x = l.1
        · subst hxl; simp only [ρ', Function.update_self]
          exact ⟨hx'E, hx'D.trans (hρE l.1 hlE).2⟩
        · simp only [ρ', Function.update_of_ne hxl]
          exact ⟨hg2.1.2.1 (hρE x hx).1, (hg2.1.2.2 _ (hρE x hx).1).trans (hρE x hx).2⟩
      · intro v₁ hv₁ v₂ hv₂ hEq
        by_cases h1 : v₁ = l.1 <;> by_cases h2 : v₂ = l.1
        · exact h1.trans h2.symm
        · simp only [ρ', h1, Function.update_self, Function.update_of_ne h2] at hEq
          exact absurd (hEq ▸ hρ_all v₂ hv₂) hx'F
        · simp only [ρ', h2, Function.update_self, Function.update_of_ne h1] at hEq
          exact absurd (hEq.symm ▸ hρ_all v₁ hv₁) hx'F
        · simp only [ρ', Function.update_of_ne h1, Function.update_of_ne h2] at hEq
          exact hρInj v₁ hv₁ v₂ hv₂ hEq
      · rcases List.mem_cons.1 hD with hDC | hD'
        · rw [hDC, ← hren_eq C hCV]; exact hnew_in _ List.mem_cons_self
        · rw [← hren_eq D (hφV D hD')]
          exact hnew_in _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨D, hD', rfl⟩))
    | @ur pfx_c φ_c t_c C u hprev huC huU hnegC hnd ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      have hρ_all : ∀ v ∈ pfx_c.allVars, ρ v ∈ pfx1.allVars := fun v hv =>
        (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_left _ (hρU v h))
          (fun h => Finset.mem_union_right _ (hρE v h).1)
      have huC_V : ∀ r ∈ u :: C, r.1 ∈ pfx_c.allVars := hφV (u :: C) huC
      have hno_neg : (ρ u.1, !u.2) ∉ substClauseVars ρ (u :: C) := fun h => by
        obtain ⟨r, hr, hEq⟩ := List.mem_map.1 h
        have h1 := hρInj r.1 (huC_V r hr) u.1 (Finset.mem_union_left _ huU) (Prod.mk.inj hEq).1
        have h2 : r.2 = !u.2 := (Prod.mk.inj hEq).2
        rcases List.mem_cons.1 hr with hru | hrC
        · rw [hru] at h2; cases u.2 <;> simp at h2
        · rcases r with ⟨rv, rb⟩; rcases u with ⟨uv, ub⟩
          dsimp only at h1 h2; subst h1; subst h2; exact hnegC hrC
      obtain ⟨L₂, hg2, hfilt_in⟩ := hUR (pfx0 := pfx0) (φ := φ₀.map clauseToProp) (pfx1 := pfx1)
        (L₁ := L₁) (substClauseVars ρ (u :: C)) (ρ u.1) u.2 (hφL (u :: C) huC) (hρU u.1 huU)
        hno_neg
        (fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact hρ_all q.1 (huC_V q hq))
        (fun r hr hrE => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          have hqE : q.1 ∈ pfx_c.existVars := by
            rcases Finset.mem_union.1 (huC_V q hq) with hU | hE
            · exact absurd (hρU q.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact hE
          rcases List.mem_cons.1 hq with rfl | hqC
          · exact absurd huU (Finset.disjoint_right.1 pfx_c.disjoint hqE)
          · rw [(hρE q.1 hqE).2]; intro hm
            obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hm
            have hwEq := hρInj w (Finset.mem_union_left _ (pfx_c.deps_subset q.1 hw)) u.1
              (Finset.mem_union_left _ huU) hEq
            exact hnd q hqC hqE (hwEq ▸ hw))
      -- Weaken `(substClauseVars ρ (u :: C)).filter (· ≠ (ρ u.1, u.2))` to `substClauseVars ρ C`.
      set Cf := (substClauseVars ρ (u :: C)).filter (· ≠ (ρ u.1, u.2))
      have hCf_sub : Cf ⊆ substClauseVars ρ C := fun r hr => by
        obtain ⟨hr', hne⟩ := List.mem_filter.1 hr
        simp only [decide_eq_true_eq] at hne
        rcases List.mem_cons.1 hr' with rfl | hrC
        · exact absurd rfl hne
        · exact hrC
      have hW_FB := (hCW [clauseToProp Cf] Cf (substClauseVars ρ C) hCf_sub).mp
        (FregeBounded.hyp List.mem_cons_self)
      have hC_vars : propVars (clauseToProp (substClauseVars ρ C)) ⊆ pfx1.allVars := fun w hw => by
        obtain ⟨r, hr, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        exact hρ_all q.1 (huC_V q (List.mem_cons_of_mem _ hq))
      have hCf_vars : propVars (clauseToProp Cf) ⊆ pfx1.allVars := fun w hw => by
        obtain ⟨r, hr, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hw))
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hCf_sub hr)
        exact hρ_all q.1 (huC_V q (List.mem_cons_of_mem _ hq))
      obtain ⟨L₃, hg3, hC_in⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0)
        (φ := φ₀.map clauseToProp) (pfx1 := pfx1) (L₁ := L₂)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hfilt_in)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hCf_vars)
        hC_vars hW_FB
      have huC_len : (u :: C).length ≤ M := (clause_length_le_cnfSize huC).trans (by omega)
      have hC_len : C.length ≤ M := by simp only [List.length_cons] at huC_len; omega
      have hCf_len : Cf.length ≤ M :=
        (List.length_filter_le _ _).trans (by rw [substClauseVars_length]; exact huC_len)
      have hW_next : cnfSize (C :: φ_c.erase (u :: C)) + pfx_c.existVars.card +
          pfx_c.univVars.card ≤ W := by
        have hcs := cnfSize_cons_erase huC
        have hcs1 : cnfSize (C :: φ_c.erase (u :: C)) ≤
            cnfSize ((u :: C) :: φ_c.erase (u :: C)) := by
          simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons, List.length_cons]; omega
        omega
      refine ⟨pfx1, L₃, ρ, (hg1.trans (hg2.trans hg3)).mono ?_ ?_, hρU, hρE, hρInj,
        fun D hD => by
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact fun r hr => huC_V r (List.mem_cons_of_mem _ hr)
          · exact hφV D (List.mem_of_mem_erase hD'),
        hW_next, fun D hD => by
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact hC_in
          · exact hg3.subset (hg2.subset (hφL D (List.mem_of_mem_erase hD')))⟩
      · have h1 : kUR * ((substClauseVars ρ (u :: C)).length + 1) ≤ (2 * kUR) * M ^ 6 := by
          rw [substClauseVars_length]
          calc _ ≤ kUR * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * kUR) * M := by ring
            _ ≤ (2 * kUR) * M ^ 6 := Nat.mul_le_mul_left _ (hM2.trans (hM3.trans (hM4.trans hM6)))
        have h2 : kCW * (Cf.length + 1) * ((substClauseVars ρ C).length + 1) ≤
            (4 * kCW) * M ^ 6 := by
          rw [substClauseVars_length]
          calc _ ≤ kCW * (2 * M) * (2 * M) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
            _ = (4 * kCW) * M ^ 2 := by ring
            _ ≤ (4 * kCW) * M ^ 6 := Nat.mul_le_mul_left _ (hM3.trans (hM4.trans hM6))
        have h3 : 2 ≤ 2 * M ^ 6 := by
          have := hM1.trans (hM2.trans (hM3.trans (hM4.trans hM6))); omega
        have hsum : (2 * kUR + 4 * kCW + 2) * M ^ 6 ≤ K * M ^ 6 :=
          Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [Nat.add_mul, Nat.add_mul] at hsum; rw [hrhs]; omega
      · have h1 : BUR * ((substClauseVars ρ (u :: C)).length + 1) ≤ B0 * M ^ 2 := by
          rw [substClauseVars_length]
          calc _ ≤ BUR * (2 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * BUR) * M := by ring
            _ ≤ B0 * M := Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have h2 : BCW * (Cf.length + (substClauseVars ρ C).length + 1) ≤ B0 * M ^ 2 := by
          rw [substClauseVars_length]
          calc _ ≤ BCW * (3 * M) := Nat.mul_le_mul_left _ (by omega)
            _ = (3 * BCW) * M := by ring
            _ ≤ B0 * M := Nat.mul_le_mul_right M (by dsimp only [B0]; omega)
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have hszCf : propSize (clauseToProp Cf) ≤ 5 * M :=
          (propSize_clauseToProp_le Cf).trans (by omega)
        have hszC : propSize (clauseToProp (substClauseVars ρ C)) ≤ 5 * M := by
          have := propSize_clauseToProp_le (substClauseVars ρ C)
          rw [substClauseVars_length] at this; omega
        have h16 : 16 * M ≤ B0 * M ^ 2 :=
          (Nat.mul_le_mul_right M (by dsimp only [B0]; omega)).trans (Nat.mul_le_mul_left _ hM2)
        exact max_le le_rfl (max_le h1 (max_le (max_le h2 (by omega)) (by omega)))
    | @dqratUniv pfx_c φ_c t_c C u hprev huC huU hnegC hup ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      have hρ_all : ∀ v ∈ pfx_c.allVars, ρ v ∈ pfx1.allVars := fun v hv =>
        (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_left _ (hρU v h))
          (fun h => Finset.mem_union_right _ (hρE v h).1)
      have huC_V : ∀ r ∈ u :: C, r.1 ∈ pfx_c.allVars := hφV (u :: C) huC
      let E1 : Finset ℕ := pfx_c.existVars.image ρ
      have hE1_sub : E1 ⊆ pfx1.existVars := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw; exact (hρE x hx).1
      have hE1_card : E1.card ≤ pfx_c.existVars.card := Finset.card_image_le
      have hUbound1 : ∀ w ∈ E1, (pfx1.deps w).card ≤ pfx_c.univVars.card := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        rw [(hρE x hx).2]
        exact Finset.card_image_le.trans (Finset.card_le_card (pfx_c.deps_subset x))
      have hno_negC : Std.Sat.Literal.negate (ρ u.1, u.2) ∉ substClauseVars ρ C := fun h => by
        obtain ⟨r, hr, hEq⟩ := List.mem_map.1 h
        have h1 := hρInj r.1 (huC_V r (List.mem_cons_of_mem _ hr)) u.1
          (Finset.mem_union_left _ huU) (Prod.mk.inj hEq).1
        have h2 : r.2 = !u.2 := (Prod.mk.inj hEq).2
        rcases r with ⟨rv, rb⟩; rcases u with ⟨uv, ub⟩
        dsimp only [Std.Sat.Literal.negate] at h1 h2 ⊢; subst h1; subst h2; exact hnegC hr
      have hS_img : depExistVarsIn pfx1 E1 (ρ u.1) = (depExistVars pfx_c u.1).image ρ := by
        ext w
        simp only [depExistVarsIn_eq_filter, depExistVars_eq_filter, E1, Finset.mem_filter,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, huw⟩
          rw [(hρE x hxE).2] at huw
          obtain ⟨v, hv, hEq⟩ := Finset.mem_image.1 huw
          have hvu := hρInj v (Finset.mem_union_left _ (pfx_c.deps_subset x hv)) u.1
            (Finset.mem_union_left _ huU) hEq
          exact ⟨x, ⟨hxE, hvu ▸ hv⟩, rfl⟩
        · rintro ⟨x, ⟨hxE, hux⟩, rfl⟩
          exact ⟨⟨x, hxE, rfl⟩, by rw [(hρE x hxE).2]; exact Finset.mem_image.2 ⟨u.1, hux, rfl⟩⟩
      have hO_sub : ∀ D ∈ φ_c,
          substClauseVars ρ (outerClauseDQBFUniv pfx_c u D) ⊆
          outerClauseDQBFUnivIn pfx1 E1 (ρ u.1, u.2) (substClauseVars ρ D) := fun D _ r hr => by
        obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 hr
        obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hkO
        simp only [decide_eq_true_eq] at hcond
        have hT_img : ∀ v ∈ outerUnivSet pfx_c u.1,
            ρ v ∈ outerUnivSetIn pfx1 E1 (ρ u.1) := fun v hv => by
          obtain ⟨hvU, hvne, hvall⟩ := Finset.mem_filter.1 hv
          refine Finset.mem_filter.2 ⟨hρU v hvU, fun hEq => hvne
            (hρInj v (Finset.mem_union_left _ hvU) u.1 (Finset.mem_union_left _ huU) hEq),
            fun y hy => ?_⟩
          rw [hS_img] at hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hy
          rw [(hρE x (Finset.mem_filter.1 hxS).1).2]
          exact Finset.mem_image_of_mem ρ (hvall x hxS)
        refine List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hkD, rfl⟩, decide_eq_true ?_⟩
        rcases hcond with ⟨hkE, hsubD⟩ | ⟨hkU, hmemT⟩
        · left
          refine ⟨Finset.mem_image_of_mem ρ hkE, ?_⟩
          rw [(hρE k.1 hkE).2]
          intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          exact hT_img v (hsubD hv)
        · right; exact ⟨hρU k.1 hkU, hT_img k.1 hmemT⟩
      obtain ⟨pfx2, L₂, primeVar, hg2, hU2, hpv_info, hpv_inj, hC_p, hφ_p⟩ :=
        hMR (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀.map clauseToProp) (L₁ := L₁)
          (φ := φ_c.map (substClauseVars ρ)) (C := substClauseVars ρ C) (u := (ρ u.1, u.2))
          E1 pfx_c.univVars.card hφ₀_v (hg1.varsInPrefix (by simp)) hg1.1
          hE1_sub hUbound1 (hρU u.1 huU) hno_negC
          (fun D hD => by obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD; exact hφL E hE)
          (by simpa [substClauseVars_cons] using hφL (u :: C) huC)
          (fun D hD r hr => by
            obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
            exact hρ_all q.1 (hφV E hE q hq))
          (fun r hr => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
            exact hρ_all q.1 (huC_V q (List.mem_cons_of_mem _ hq)))
          (fun D hD r hr hrE => by
            obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hφV E hE q hq) with hU | hE'
            · exact absurd (hρU q.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image.2 ⟨q.1, hE', rfl⟩)
          (fun r hr hrE => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (huC_V q (List.mem_cons_of_mem _ hq)) with hU | hE'
            · exact absurd (hρU q.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image.2 ⟨q.1, hE', rfl⟩)
          (fun D _ hDφ hneg => by
            obtain ⟨E, hEφ, rfl⟩ := List.mem_map.1 hDφ
            have hunegE : u.negate ∈ E := by
              obtain ⟨q, hq, hEq⟩ := List.mem_map.1 hneg
              rcases q with ⟨qv, qb⟩; rcases u with ⟨uv, ub⟩
              simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
              have h1 := hρInj qv (hφV E hEφ (qv, qb) hq) uv (Finset.mem_union_left _ huU) hEq.1
              have h2 := hEq.2; subst h1; subst h2; exact hq
            have hbase := upRefutes_substClauseVars (f := ρ)
              (φ := C.map (fun r => [r.negate]) ++
                (outerClauseDQBFUniv pfx_c u E).map (fun r => [r.negate]) ++ φ_c)
              (fun D₁ hD₁ l₁ hl₁ D₂ hD₂ l₂ hl₂ hEq => by
                have hmemV : ∀ K ∈ C.map (fun r => [r.negate]) ++
                    (outerClauseDQBFUniv pfx_c u E).map (fun r => [r.negate]) ++ φ_c,
                    ∀ q ∈ K, q.1 ∈ pfx_c.allVars := by
                  intro K hK q hq
                  rcases List.mem_append.1 hK with h12 | h3
                  · rcases List.mem_append.1 h12 with h1 | h2
                    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
                      rw [List.mem_singleton.1 hq]
                      simpa [Std.Sat.Literal.negate] using huC_V r (List.mem_cons_of_mem _ hr)
                    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
                      rw [List.mem_singleton.1 hq]
                      simpa [Std.Sat.Literal.negate] using hφV E hEφ r (List.mem_filter.1 hr).1
                  · exact hφV K h3 q hq
                exact hρInj _ (hmemV D₁ hD₁ l₁ hl₁) _ (hmemV D₂ hD₂ l₂ hl₂) hEq)
              (hup E hEφ hunegE)
            refine hbase.mono fun K hK => ?_
            obtain ⟨K₀, hK₀, rfl⟩ := List.mem_map.1 hK
            simp only [List.mem_append, List.mem_map] at hK₀ ⊢
            rcases hK₀ with (⟨r, hrC, rfl⟩ | ⟨r, hrO, rfl⟩) | hKφ
            · left; left
              refine ⟨(ρ r.1, r.2), List.mem_map.2 ⟨r, hrC, rfl⟩, ?_⟩
              rcases r with ⟨rv, rb⟩; cases rb <;> rfl
            · left; right
              refine ⟨(ρ r.1, r.2), hO_sub E hEφ (List.mem_map.2 ⟨r, hrO, rfl⟩), ?_⟩
              rcases r with ⟨rv, rb⟩; cases rb <;> rfl
            · exact Or.inr ⟨K₀, hKφ, rfl⟩)
      let S1 : Finset ℕ := depExistVarsIn pfx1 E1 (ρ u.1)
      let fPrime : ℕ → ℕ := fun v => if v ∈ S1 then primeVar v else v
      let ρ' : ℕ → ℕ := fPrime ∘ ρ
      have hρ'_univ : ∀ v ∈ pfx_c.univVars, ρ' v = ρ v := fun v hv => by
        have hnotS : ρ v ∉ S1 := fun h =>
          Finset.disjoint_left.1 pfx1.disjoint (hρU v hv) (hE1_sub (Finset.mem_filter.1 h).1)
        simp [ρ', fPrime, hnotS]
      have huC_len : (u :: C).length ≤ cnfSize φ_c := clause_length_le_cnfSize huC
      have hC_len : C.length ≤ W := by simp only [List.length_cons] at huC_len; omega
      have hMR_le : cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
          E1.card + pfx_c.univVars.card + 1 ≤ 2 * M := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length]; omega
      have hW_next : cnfSize (C :: φ_c.erase (u :: C)) + pfx_c.existVars.card +
          pfx_c.univVars.card ≤ W := by
        have hcs := cnfSize_cons_erase huC
        have hcs1 : cnfSize (C :: φ_c.erase (u :: C)) ≤
            cnfSize ((u :: C) :: φ_c.erase (u :: C)) := by
          simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons, List.length_cons]; omega
        omega
      refine ⟨pfx2, L₂, ρ', (hg1.trans hg2).mono ?_ ?_, ?_, ?_, ?_,
        fun D hD => by
          rcases List.mem_cons.1 hD with rfl | hD'
          · exact fun r hr => huC_V r (List.mem_cons_of_mem _ hr)
          · exact hφV D (List.mem_of_mem_erase hD'),
        hW_next, fun D hD => ?_⟩
      · have hp4 : (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            E1.card + pfx_c.univVars.card + 1) ^ 4 ≤ 16 * M ^ 4 := by
          calc _ ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left hMR_le 4
            _ = 16 * M ^ 4 := by ring
        have h1 : kMR * (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            E1.card + pfx_c.univVars.card + 1) ^ 4 ≤ K * M ^ 6 := by
          calc _ ≤ kMR * (16 * M ^ 4) := Nat.mul_le_mul_left _ hp4
            _ = (16 * kMR) * M ^ 4 := by ring
            _ ≤ K * M ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
            _ ≤ K * M ^ 6 := Nat.mul_le_mul_left _ hM6
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [hrhs]; omega
      · have hp2 : (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            E1.card + pfx_c.univVars.card + 1) ^ 2 ≤ 4 * M ^ 2 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hMR_le 2
            _ = 4 * M ^ 2 := by ring
        have h1 : BMR * (cnfSize (φ_c.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            E1.card + pfx_c.univVars.card + 1) ^ 2 ≤ B0 * M ^ 2 := by
          calc _ ≤ BMR * (4 * M ^ 2) := Nat.mul_le_mul_left _ hp2
            _ = (4 * BMR) * M ^ 2 := by ring
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
        exact max_le le_rfl h1
      · intro v hv; rw [hρ'_univ v hv, hU2]; exact hρU v hv
      · intro x hx
        have himg : (pfx_c.deps x).image ρ' = (pfx_c.deps x).image ρ :=
          Finset.image_congr fun v hv => hρ'_univ v (pfx_c.deps_subset x hv)
        rw [himg]
        by_cases hxS : ρ x ∈ S1
        · simp only [ρ', Function.comp_apply, fPrime, hxS, ↓reduceIte]
          exact ⟨(hpv_info (ρ x) hxS).2.1, (hpv_info (ρ x) hxS).2.2.trans (hρE x hx).2⟩
        · simp only [ρ', Function.comp_apply, fPrime, hxS, ↓reduceIte]
          exact ⟨hg2.1.2.1 (hρE x hx).1, (hg2.1.2.2 _ (hρE x hx).1).trans (hρE x hx).2⟩
      · intro v₁ hv₁ v₂ hv₂ hEq
        by_cases h1 : ρ v₁ ∈ S1 <;> by_cases h2 : ρ v₂ ∈ S1
        · simp only [ρ', Function.comp_apply, fPrime, h1, h2, ↓reduceIte] at hEq
          exact hρInj v₁ hv₁ v₂ hv₂ (hpv_inj _ h1 _ h2 hEq)
        · simp only [ρ', Function.comp_apply, fPrime, h1, h2, ↓reduceIte] at hEq
          exact absurd (hEq ▸ hρ_all v₂ hv₂) (hpv_info (ρ v₁) h1).1
        · simp only [ρ', Function.comp_apply, fPrime, h1, h2, ↓reduceIte] at hEq
          exact absurd (hEq.symm ▸ hρ_all v₁ hv₁) (hpv_info (ρ v₂) h2).1
        · simp only [ρ', Function.comp_apply, fPrime, h1, h2, ↓reduceIte] at hEq
          exact hρInj v₁ hv₁ v₂ hv₂ hEq
      · rcases List.mem_cons.1 hD with rfl | hD'
        · simpa [ρ', fPrime, S1, substClauseVars_eq_map, List.map_map, Function.comp_def] using hC_p
        · have := hφ_p (substClauseVars ρ D)
            (List.mem_map.2 ⟨D, List.mem_of_mem_erase hD', rfl⟩)
          simpa [ρ', fPrime, S1, substClauseVars_eq_map, List.map_map, Function.comp_def] using this
    | @bpmUniv pfx_c φ_c t_c u hprev huU huE hW' ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      let u' := pfx1.freshVar
      have hu'U : u' ∉ pfx1.univVars := pfx1.freshVar_not_mem_univ
      have hu'E : u' ∉ pfx1.existVars := pfx1.freshVar_not_mem_exist
      have hu'All : u' ∉ pfx1.allVars := fun h => (Finset.mem_union.1 h).elim hu'U hu'E
      have hg2 := IndExtGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ₀.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) (u := u') hφ₀_v (hg1.varsInPrefix (by simp))
        hg1.1 hu'All
      let ρ' : ℕ → ℕ := Function.update ρ u u'
      have hcard' : (pfx_c.addUniv u huE).univVars.card = pfx_c.univVars.card + 1 := by
        simp [Finset.card_insert_of_notMem huU]
      have hW_ok : cnfSize φ_c + (pfx_c.addUniv u huE).existVars.card +
          (pfx_c.addUniv u huE).univVars.card ≤ W := by
        rw [hcard']; exact hW'
      refine ⟨pfx1.addUniv u' hu'E, L₁, ρ', (hg1.trans hg2).mono ?_ (max_le le_rfl (Nat.zero_le _)),
        ?_, ?_, ?_, fun D hD l hl => Finset.mem_union.2 ((Finset.mem_union.1 (hφV D hD l hl)).imp
          (fun h => Finset.mem_insert_of_mem h) id), hW_ok, fun D hD => ?_⟩
      · have h1 : 0 < K * M ^ 6 := Nat.mul_pos (by dsimp only [K]; omega) (by positivity)
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [hrhs]; omega
      · intro v hv
        simp only [DQBFPrefix.addUniv_univVars, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hv
        · simp [ρ']
        · have hne : v ≠ u := fun h => huU (h ▸ hv)
          simp only [ρ', Function.update_of_ne hne]; exact Or.inr (hρU v hv)
      · intro x hx
        have hne : x ≠ u := fun h => huE (h ▸ hx)
        simp only [ρ', Function.update_of_ne hne, DQBFPrefix.addUniv_existVars,
          DQBFPrefix.addUniv_deps]
        refine ⟨(hρE x hx).1, ((hρE x hx).2).trans (Finset.image_congr fun w hw => ?_)⟩
        have hwu : w ≠ u := fun h => huU (h ▸ pfx_c.deps_subset x hw)
        simp [hwu]
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hnot1 : u ∉ pfx_c.allVars := fun h => (Finset.mem_union.1 h).elim huU huE
        have hmem_iff : ∀ v, v ∈ (pfx_c.addUniv u huE).allVars ↔ v = u ∨ v ∈ pfx_c.allVars := by
          intro v; simp [DQBFPrefix.allVars_eq_union]
        rcases (hmem_iff v₁).1 hv₁ with rfl | h1 <;> rcases (hmem_iff v₂).1 hv₂ with rfl | h2
        · rfl
        · have hne : v₂ ≠ v₁ := fun h => hnot1 (h ▸ h2)
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
          have h2a : ρ v₂ ∈ pfx1.allVars := (Finset.mem_union.1 h2).elim
            (fun h => Finset.mem_union_left _ (hρU v₂ h))
            (fun h => Finset.mem_union_right _ (hρE v₂ h).1)
          exact absurd (hEq ▸ h2a) (fun h => (Finset.mem_union.1 h).elim hu'U hu'E)
        · have hne : v₁ ≠ v₂ := fun h => hnot1 (h ▸ h1)
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
          have h1a : ρ v₁ ∈ pfx1.allVars := (Finset.mem_union.1 h1).elim
            (fun h => Finset.mem_union_left _ (hρU v₁ h))
            (fun h => Finset.mem_union_right _ (hρE v₁ h).1)
          exact absurd (hEq.symm ▸ h1a) (fun h => (Finset.mem_union.1 h).elim hu'U hu'E)
        · have hne1 : v₁ ≠ u := fun h => hnot1 (h ▸ h1)
          have hne2 : v₂ ≠ u := fun h => hnot1 (h ▸ h2)
          simp only [ρ', Function.update_of_ne hne1, Function.update_of_ne hne2] at hEq
          exact hρInj v₁ h1 v₂ h2 hEq
      · have hsub_eq : substClauseVars ρ' D = substClauseVars ρ D := by
          refine List.map_congr_left fun l hl => ?_
          have hne : l.1 ≠ u := fun h =>
            (Finset.mem_union.1 (hφV D hD l hl)).elim (fun hU => huU (h ▸ hU))
              (fun hE => huE (h ▸ hE))
          simp [ρ', hne]
        rw [hsub_eq]; exact hφL D hD
    | @bpmExist pfx_c φ_c t_c x D hprev hxU hxE hD hW' ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      let x' := pfx1.freshVar
      have hx'U : x' ∉ pfx1.univVars := pfx1.freshVar_not_mem_univ
      have hx'E : x' ∉ pfx1.existVars := pfx1.freshVar_not_mem_exist
      have hx'All : x' ∉ pfx1.allVars := fun h => (Finset.mem_union.1 h).elim hx'U hx'E
      have hD' : D.image ρ ⊆ pfx1.univVars := fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw; exact hρU u (hD hu)
      have hg2 := IndExtGrows.addWeakenExist (pfx0 := pfx0) (φ := φ₀.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) (x := x') (D := D.image ρ) hφ₀_v
        (hg1.varsInPrefix (by simp)) hg1.1 hx'All hD'
      let ρ' : ℕ → ℕ := Function.update ρ x x'
      have hcard' : (pfx_c.addExist x D hxU hxE hD).existVars.card = pfx_c.existVars.card + 1 := by
        simp [Finset.card_insert_of_notMem hxE]
      have hW_ok : cnfSize φ_c + (pfx_c.addExist x D hxU hxE hD).existVars.card +
          (pfx_c.addExist x D hxU hxE hD).univVars.card ≤ W := by
        rw [hcard']; exact hW'
      refine ⟨pfx1.addExist x' (D.image ρ) hx'U hx'E hD', L₁, ρ',
        (hg1.trans hg2).mono ?_ (max_le le_rfl (Nat.zero_le _)), ?_, ?_, ?_,
        fun K hK l hl => Finset.mem_union.2 ((Finset.mem_union.1 (hφV K hK l hl)).imp
          id (fun h => Finset.mem_insert_of_mem h)), hW_ok, fun K hK => ?_⟩
      · have h1 : 0 < K * M ^ 6 := Nat.mul_pos (by dsimp only [K]; omega) (by positivity)
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [hrhs]; omega
      · intro u hu
        have hne : u ≠ x := fun h => hxU (h ▸ hu)
        simp only [ρ', Function.update_of_ne hne, DQBFPrefix.addExist_univVars]; exact hρU u hu
      · intro y hy
        simp only [DQBFPrefix.addExist_existVars, DQBFPrefix.addExist_deps_eq,
          Finset.mem_insert] at hy ⊢
        rcases hy with rfl | hy
        · simp only [ρ', Function.update_self]
          refine ⟨Or.inl trivial, (Finset.image_congr fun u hu => ?_).symm⟩
          have hne : u ≠ y := fun h => hxU (h ▸ hD hu)
          simp [hne]
        · have hne : y ≠ x := fun h => hxE (h ▸ hy)
          simp only [ρ', Function.update_of_ne hne]
          have hne' : ρ y ≠ x' := fun h => hx'E (h ▸ (hρE y hy).1)
          simp only [Function.update_of_ne hne']
          refine ⟨Or.inr (hρE y hy).1, ((hρE y hy).2).trans (Finset.image_congr fun u hu => ?_)⟩
          have hux : u ≠ x := fun h => hxU (h ▸ pfx_c.deps_subset y hu)
          simp [hux]
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hnot1 : x ∉ pfx_c.allVars := fun h => (Finset.mem_union.1 h).elim hxU hxE
        have hmem_iff : ∀ v, v ∈ (pfx_c.addExist x D hxU hxE hD).allVars ↔
            v = x ∨ v ∈ pfx_c.allVars := by
          intro v; simp [DQBFPrefix.allVars_eq_union]
        rcases (hmem_iff v₁).1 hv₁ with rfl | h1 <;> rcases (hmem_iff v₂).1 hv₂ with rfl | h2
        · rfl
        · have hne : v₂ ≠ v₁ := fun h => hnot1 (h ▸ h2)
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
          have h2a : ρ v₂ ∈ pfx1.allVars := (Finset.mem_union.1 h2).elim
            (fun h => Finset.mem_union_left _ (hρU v₂ h))
            (fun h => Finset.mem_union_right _ (hρE v₂ h).1)
          exact absurd (hEq ▸ h2a) (fun h => (Finset.mem_union.1 h).elim hx'U hx'E)
        · have hne : v₁ ≠ v₂ := fun h => hnot1 (h ▸ h1)
          simp only [ρ', Function.update_self, Function.update_of_ne hne] at hEq
          have h1a : ρ v₁ ∈ pfx1.allVars := (Finset.mem_union.1 h1).elim
            (fun h => Finset.mem_union_left _ (hρU v₁ h))
            (fun h => Finset.mem_union_right _ (hρE v₁ h).1)
          exact absurd (hEq.symm ▸ h1a) (fun h => (Finset.mem_union.1 h).elim hx'U hx'E)
        · have hne1 : v₁ ≠ x := fun h => hnot1 (h ▸ h1)
          have hne2 : v₂ ≠ x := fun h => hnot1 (h ▸ h2)
          simp only [ρ', Function.update_of_ne hne1, Function.update_of_ne hne2] at hEq
          exact hρInj v₁ h1 v₂ h2 hEq
      · have hsub_eq : substClauseVars ρ' K = substClauseVars ρ K := by
          refine List.map_congr_left fun l hl => ?_
          have hne : l.1 ≠ x := fun h =>
            (Finset.mem_union.1 (hφV K hK l hl)).elim (fun hU => hxU (h ▸ hU))
              (fun hE => hxE (h ▸ hE))
          simp [ρ', hne]
        rw [hsub_eq]; exact hφL K hK
    | @drrs pfx_c φ_c t_c hprev ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      let E1 : Finset ℕ := pfx_c.existVars.image ρ
      let U1 : Finset ℕ := pfx_c.univVars.image ρ
      have hE1_sub : E1 ⊆ pfx1.existVars := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw; exact (hρE x hx).1
      have hU1_sub : U1 ⊆ pfx1.univVars := fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw; exact hρU u hu
      have hdepsU1 : ∀ w ∈ E1, pfx1.deps w ⊆ U1 := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        rw [(hρE x hx).2]; exact Finset.image_subset_image (pfx_c.deps_subset x)
      have hρ_all : ∀ v ∈ pfx_c.allVars, ρ v ∈ pfx1.allVars := fun v hv =>
        (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_left _ (hρU v h))
          (fun h => Finset.mem_union_right _ (hρE v h).1)
      obtain ⟨pfx2, L₂, f, hg2, hU2, hf_u, hf_info, hf_inj, hφ2⟩ :=
        hDR (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀.map clauseToProp) (L₁ := L₁)
          (φ := φ_c.map (substClauseVars ρ)) E1 U1 pfx_c.univVars.card
          hφ₀_v (hg1.varsInPrefix (by simp)) hg1.1 hE1_sub hU1_sub hdepsU1
          Finset.card_image_le
          (fun D hD => by obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD; exact hφL K hK)
          (fun D hD r hr => by
            obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
            exact hρ_all l.1 (hφV K hK l hl))
          (fun D hD r hr hrE => by
            obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hD
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hφV K hK l hl) with hU | hE
            · exact absurd (hρU l.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image.2 ⟨l.1, hE, rfl⟩)
      let ρ' : ℕ → ℕ := f ∘ ρ
      have hM_le : cnfSize (φ_c.map (substClauseVars ρ)) + E1.card + pfx_c.univVars.card + 1 ≤
          M := by
        rw [cnfSize_map_substClauseVars]
        have : E1.card ≤ pfx_c.existVars.card := Finset.card_image_le
        omega
      -- Bijection equivalence for `drrsRelIn pfx1 E1 (φ_c.map ρ)` and `drrsRel pfx_c φ_c`.
      have hdrrs_iff : ∀ u ∈ pfx_c.univVars, ∀ x ∈ pfx_c.existVars,
          drrsRelIn pfx1 E1 (φ_c.map (substClauseVars ρ)) (ρ u) (ρ x) ↔
          drrsRel pfx_c φ_c u x := by
        intro u hu x hx
        have hS_img : depExistVarsIn pfx1 E1 (ρ u) = (depExistVars pfx_c u).image ρ := by
          ext w
          simp only [depExistVarsIn_eq_filter, depExistVars_eq_filter, E1, Finset.mem_filter,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨y, hyE, rfl⟩, huw⟩
            rw [(hρE y hyE).2] at huw
            obtain ⟨v, hv, hEq⟩ := Finset.mem_image.1 huw
            have hvu := hρInj v (Finset.mem_union_left _ (pfx_c.deps_subset y hv)) u
              (Finset.mem_union_left _ hu) hEq
            exact ⟨y, ⟨hyE, hvu ▸ hv⟩, rfl⟩
          · rintro ⟨y, ⟨hyE, huy⟩, rfl⟩
            exact ⟨⟨y, hyE, rfl⟩, by rw [(hρE y hyE).2]; exact Finset.mem_image.2 ⟨u, huy, rfl⟩⟩
        have hlit_iff : ∀ b pol : Bool,
            (ρ x, pol) ∈ drrsLitSet (φ_c.map (substClauseVars ρ)) (depExistVarsIn pfx1 E1 (ρ u))
              (ρ u, b) ↔
            (x, pol) ∈ drrsLitSet φ_c (depExistVars pfx_c u) (u, b) := by
          intro b pol
          constructor
          · intro hm
            have hfp := rpath_fixpoint φ_c (clausesWithLit φ_c (u, b)) (depExistVars pfx_c u)
            have hind := rpath_induction
              (φ := φ_c.map (substClauseVars ρ))
              (χ := clausesWithLit (φ_c.map (substClauseVars ρ)) (ρ u, b))
              (S := depExistVarsIn pfx1 E1 (ρ u))
              (PL := fun r => ∃ y ∈ depExistVars pfx_c u, ρ y = r.1 ∧
                (y, r.2) ∈ drrsLitSet φ_c (depExistVars pfx_c u) (u, b))
              (PC := fun _ => True)
              (fun C hC r hr hrS => by
                obtain ⟨hCm, hulC⟩ := List.mem_filter.1 hC
                simp only [decide_eq_true_eq] at hulC
                obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hCm
                obtain ⟨lu, hluD, hluEq⟩ := List.mem_map.1 hulC
                have hlu_eq : lu = (u, b) := by
                  rcases lu with ⟨lv, lb⟩
                  have h1 := hρInj lv (hφV D hDφ (lv, lb) hluD) u (Finset.mem_union_left _ hu)
                    (Prod.mk.inj hluEq).1
                  have h2 : lb = b := (Prod.mk.inj hluEq).2
                  subst h1; subst h2; rfl
                obtain ⟨l, hlD, rfl⟩ := List.mem_map.1 hr
                rw [hS_img] at hrS
                obtain ⟨y, hyS, hEq⟩ := Finset.mem_image.1 hrS
                have hly := hρInj l.1 (hφV D hDφ l hlD) y
                  (Finset.mem_union_right _ (Finset.mem_filter.1 hyS).1) hEq.symm
                exact ⟨l.1, hly ▸ hyS, rfl, hfp.2.1 D
                  (List.mem_filter.2 ⟨hDφ, decide_eq_true (hlu_eq ▸ hluD)⟩) l hlD (hly ▸ hyS)⟩)
              (fun _ _ => trivial)
              (fun C hC p hp hpn q hq hne hqS => by
                obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hC
                obtain ⟨y, hyS, hfy, hyL⟩ := hp
                obtain ⟨lp, hlpD, hlpEq⟩ := List.mem_map.1 hpn
                obtain ⟨lq, hlqD, rfl⟩ := List.mem_map.1 hq
                have hlp_v := hρInj lp.1 (hφV D hDφ lp hlpD) y
                  (Finset.mem_union_right _ (Finset.mem_filter.1 hyS).1)
                  ((Prod.mk.inj hlpEq).1.trans hfy.symm)
                have hlp_b : lp.2 = !p.2 := (Prod.mk.inj hlpEq).2
                have hyneg_D : (y, !p.2) ∈ D := by
                  rcases lp with ⟨lv, lb⟩; dsimp only at hlp_v hlp_b; subst hlp_v; subst hlp_b
                  exact hlpD
                rw [hS_img] at hqS
                obtain ⟨z, hzS, hfz⟩ := Finset.mem_image.1 hqS
                have hlqz := hρInj lq.1 (hφV D hDφ lq hlqD) z
                  (Finset.mem_union_right _ (Finset.mem_filter.1 hzS).1) hfz.symm
                have hlq_ne : lq ≠ (y, !p.2) := fun hEq => by
                  apply hne
                  rcases p with ⟨pv, pb⟩; rcases lq with ⟨qv, qb⟩
                  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  exact Prod.ext hfy rfl
                exact ⟨lq.1, hlqz ▸ hzS, rfl,
                  (hfp.2.2.1 (y, p.2) hyL D hDφ
                    (by simpa [Std.Sat.Literal.negate] using hyneg_D)).2
                    lq hlqD (by simpa [Std.Sat.Literal.negate] using hlq_ne) (hlqz ▸ hzS)⟩)
              (fun _ _ _ _ _ => trivial)
            obtain ⟨y, hyS, hfy, hyL⟩ := hind.1 (ρ x, pol) hm
            have hyx := hρInj y (Finset.mem_union_right _ (Finset.mem_filter.1 hyS).1) x
              (Finset.mem_union_right _ hx) hfy
            rwa [← hyx]
          · intro hm
            have hfp := rpath_fixpoint (φ_c.map (substClauseVars ρ))
              (clausesWithLit (φ_c.map (substClauseVars ρ)) (ρ u, b))
              (depExistVarsIn pfx1 E1 (ρ u))
            have hind := rpath_induction
              (φ := φ_c) (χ := clausesWithLit φ_c (u, b)) (S := depExistVars pfx_c u)
              (PL := fun r => r.1 ∈ depExistVars pfx_c u ∧
                (ρ r.1, r.2) ∈ drrsLitSet (φ_c.map (substClauseVars ρ))
                  (depExistVarsIn pfx1 E1 (ρ u)) (ρ u, b))
              (PC := fun _ => True)
              (fun C hC l hl hlS => by
                obtain ⟨hCφ, hulC⟩ := List.mem_filter.1 hC
                simp only [decide_eq_true_eq] at hulC
                exact ⟨hlS, hfp.2.1 (substClauseVars ρ C)
                  (List.mem_filter.2 ⟨List.mem_map.2 ⟨C, hCφ, rfl⟩,
                    decide_eq_true (List.mem_map.2 ⟨(u, b), hulC, rfl⟩)⟩)
                  (ρ l.1, l.2) (List.mem_map.2 ⟨l, hl, rfl⟩)
                  (by rw [hS_img]; exact Finset.mem_image.2 ⟨l.1, hlS, rfl⟩)⟩)
              (fun _ _ => trivial)
              (fun D hD p hp hpn q hq hne hqS => by
                have hpn_sub : Std.Sat.Literal.negate (ρ p.1, p.2) ∈ substClauseVars ρ D :=
                  List.mem_map.2 ⟨p.negate, hpn, by rcases p with ⟨pv, pb⟩; rfl⟩
                have hq_ne : (ρ q.1, q.2) ≠ Std.Sat.Literal.negate (ρ p.1, p.2) := fun hEq => by
                  apply hne
                  rcases p with ⟨pv, pb⟩; rcases q with ⟨qv, qb⟩
                  simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq ⊢
                  exact ⟨hρInj qv (Finset.mem_union_right _ (Finset.mem_filter.1 hqS).1)
                    pv (Finset.mem_union_right _ (Finset.mem_filter.1 hp.1).1) hEq.1, hEq.2⟩
                exact ⟨hqS, (hfp.2.2.1 (ρ p.1, p.2) hp.2 (substClauseVars ρ D)
                  (List.mem_map.2 ⟨D, hD, rfl⟩) hpn_sub).2 (ρ q.1, q.2)
                  (List.mem_map.2 ⟨q, hq, rfl⟩) hq_ne
                  (by rw [hS_img]; exact Finset.mem_image.2 ⟨q.1, hqS, rfl⟩)⟩)
              (fun _ _ _ _ _ => trivial)
            exact (hind.1 (x, pol) hm).2
        simp only [drrsRel_iff_in, drrsRelIn_iff, depExistVars_eq_filter, (hρE x hx).2, hlit_iff]
        constructor
        · rintro ⟨_, hm, hc⟩
          obtain ⟨v, hv, hEq⟩ := Finset.mem_image.1 hm
          have hvu := hρInj v (Finset.mem_union_left _ (pfx_c.deps_subset x hv)) u
            (Finset.mem_union_left _ hu) hEq
          exact ⟨hx, hvu ▸ hv, hc⟩
        · rintro ⟨_, hux, hc⟩
          exact ⟨Finset.mem_image.2 ⟨x, hx, rfl⟩, Finset.mem_image.2 ⟨u, hux, rfl⟩, hc⟩
      refine ⟨pfx2, L₂, ρ', (hg1.trans hg2).mono ?_ ?_, ?_, ?_, ?_, hφV, hWc, ?_⟩
      · have h1 : kDR * (cnfSize (φ_c.map (substClauseVars ρ)) + E1.card +
            pfx_c.univVars.card + 1) ^ 6 ≤ K * M ^ 6 := by
          calc _ ≤ kDR * M ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le 6)
            _ ≤ K * M ^ 6 := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
        have hrhs : K * M ^ 6 * (t_c + 1 + 1) = K * M ^ 6 * (t_c + 1) + K * M ^ 6 := by ring
        rw [hrhs]; omega
      · have h1 : BDR * (cnfSize (φ_c.map (substClauseVars ρ)) + E1.card +
            pfx_c.univVars.card + 1) ^ 2 ≤ B0 * M ^ 2 := by
          calc _ ≤ BDR * M ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le 2)
            _ ≤ B0 * M ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
        exact max_le le_rfl h1
      · intro u hu
        simp only [ρ', Function.comp_apply, hf_u (ρ u) (hρU u hu), hU2]; exact hρU u hu
      · intro x hx
        have hI := hf_info (ρ x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
        refine ⟨hI.1, ?_⟩
        dsimp only [ρ', Function.comp_apply]
        rw [hI.2, (hρE x hx).2]
        ext w
        simp only [drrsPrefix_deps_eq, Finset.mem_filter, Finset.mem_image, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨u, hux, rfl⟩, hrel⟩
          have huU : u ∈ pfx_c.univVars := pfx_c.deps_subset x hux
          exact ⟨u, ⟨hux, (hdrrs_iff u huU x hx).1 hrel⟩, by simp [hf_u (ρ u) (hρU u huU)]⟩
        · rintro ⟨u, ⟨hux, hrel⟩, rfl⟩
          have huU : u ∈ pfx_c.univVars := pfx_c.deps_subset x hux
          simp only [Function.comp_apply, hf_u (ρ u) (hρU u huU)]
          exact ⟨⟨u, hux, rfl⟩, (hdrrs_iff u huU x hx).2 hrel⟩
      · intro v₁ hv₁ v₂ hv₂ hEq
        rcases Finset.mem_union.1 hv₁ with h1U | h1E <;>
          rcases Finset.mem_union.1 hv₂ with h2U | h2E
        · simp only [ρ', Function.comp_apply, hf_u (ρ v₁) (hρU v₁ h1U),
            hf_u (ρ v₂) (hρU v₂ h2U)] at hEq
          exact hρInj v₁ hv₁ v₂ hv₂ hEq
        · simp only [ρ', Function.comp_apply, hf_u (ρ v₁) (hρU v₁ h1U)] at hEq
          exact absurd (hEq ▸ (hf_info (ρ v₂) (Finset.mem_image.2 ⟨v₂, h2E, rfl⟩)).1)
            (Finset.disjoint_left.1 pfx2.disjoint (hU2.symm ▸ hρU v₁ h1U))
        · simp only [ρ', Function.comp_apply, hf_u (ρ v₂) (hρU v₂ h2U)] at hEq
          exact absurd (hEq.symm ▸ (hf_info (ρ v₁) (Finset.mem_image.2 ⟨v₁, h1E, rfl⟩)).1)
            (Finset.disjoint_left.1 pfx2.disjoint (hU2.symm ▸ hρU v₂ h2U))
        · exact hρInj v₁ hv₁ v₂ hv₂ (hf_inj (ρ v₁) (Finset.mem_image.2 ⟨v₁, h1E, rfl⟩) (ρ v₂)
            (Finset.mem_image.2 ⟨v₂, h2E, rfl⟩) hEq)
      · intro D hD
        have := hφ2 (substClauseVars ρ D) (List.mem_map.2 ⟨D, hD, rfl⟩)
        simpa [ρ', substClauseVars_eq_map, List.map_map, Function.comp_def] using this
    | @del pfx_c φ_c t_c C hprev hC ih =>
      obtain ⟨pfx1, L₁, ρ, hg1, hρU, hρE, hρInj, hφV, hWc, hφL⟩ := ih
      have hW' : cnfSize (φ_c.erase C) + pfx_c.existVars.card + pfx_c.univVars.card ≤ W := by
        have h1 : cnfSize (C :: φ_c.erase C) = cnfSize φ_c := cnfSize_cons_erase hC
        have h2 : cnfSize (C :: φ_c.erase C) = C.length + 1 + cnfSize (φ_c.erase C) := rfl
        omega
      refine ⟨pfx1, L₁, ρ, hg1.mono ?_ le_rfl, hρU, hρE, hρInj,
        fun D hD => hφV D (List.mem_of_mem_erase hD), hW',
        fun D hD => hφL D (List.mem_of_mem_erase hD)⟩
      exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨pfx1, L₁, ρ, hg, _, _, _, _, _, hφL⟩ := hsim hproof
  obtain ⟨t, ht, hp, hsz⟩ := hg.toProof
  have hbot : .falsum ∈ L₁ := by
    have := hφL [] hnil
    simpa [substClauseVars_eq_map, clauseToProp_nil] using this
  exact ⟨pfx1, L₁, t, ht, hp, hbot, hsz⟩

end Papers.arxiv_2505_20069
