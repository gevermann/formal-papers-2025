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

public import Papers.arxiv_2505_20069.IndExtQUResSim
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 (`⇒`, `mainlncs.tex:956–964`): `IndExt QU-Res` P-Simulates `IndExtFrege + ∀red`

This module completes **Theorem 3** (`mainlncs.tex:948`) by proving that repaired `IndExt QU-Res`
p-simulates `IndExtFrege + ∀red` on CNF matrices (`indExtQURes_psim_indExtFrege`), and combines
both directions into full p-equivalence (`indExtQURes_pequiv_indExtFrege`).

## Main definitions

- `Papers.arxiv_2505_20069.maxLineSize`: maximum formula size across a list of proof lines.

## Main results

- `Papers.arxiv_2505_20069.indExtQURes_psim_indExtFrege`: **Theorem 3 (`⇒`, `mainlncs.tex:956`)**.
- `Papers.arxiv_2505_20069.indExtQURes_pequiv_indExtFrege`: **Theorem 3 (`mainlncs.tex:948`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-- Maximum `propSize` across a list of propositional proof lines. -/
def maxLineSize {V : Type*} (L : List (Proposition V)) : ℕ :=
  L.foldr (fun A acc => max (propSize A) acc) 0

theorem propSize_le_maxLineSize {V : Type*} {L : List (Proposition V)} {A : Proposition V}
    (hA : A ∈ L) : propSize A ≤ maxLineSize L := by
  induction L with
  | nil => simp at hA
  | cons B rest ih =>
    simp only [maxLineSize, List.foldr_cons]
    rcases List.mem_cons.1 hA with rfl | hA
    · exact le_max_left _ _
    · exact (ih hA).trans (le_max_right _ _)

/-! ### 1. Variable projection onto declared prefix variables -/

/-- Project a proposition onto variables declared in `pfx`, replacing outside atoms by `⊥`. -/
@[expose] def projProp (pfx : DQBFPrefix ℕ) (A : Proposition ℕ) : Proposition ℕ :=
  A.subst (fun w => if w ∈ pfx.allVars then .atom w else .falsum)

theorem propSize_projProp (pfx : DQBFPrefix ℕ) (A : Proposition ℕ) :
    propSize (projProp pfx A) = propSize A := by
  induction A with
  | atom v =>
    simp only [projProp, Proposition.subst]
    split_ifs <;> simp
  | falsum => rfl
  | and A B ihA ihB =>
    change propSize (.and (projProp pfx A) (projProp pfx B)) = _
    rw [propSize_and, propSize_and, ihA, ihB]
  | or A B ihA ihB =>
    change propSize (.or (projProp pfx A) (projProp pfx B)) = _
    rw [propSize_or, propSize_or, ihA, ihB]
  | imp A B ihA ihB =>
    change propSize (.imp (projProp pfx A) (projProp pfx B)) = _
    rw [propSize_imp, propSize_imp, ihA, ihB]

theorem propVars_projProp_subset (pfx : DQBFPrefix ℕ) (A : Proposition ℕ) :
    propVars (projProp pfx A) ⊆ propVars A ∩ pfx.allVars := by
  induction A with
  | atom v =>
    simp only [projProp, Proposition.subst, propVars_atom]
    split_ifs with hv
    · intro w hw; simp only [propVars_atom, Finset.mem_singleton] at hw; subst hw
      exact Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, hv⟩
    · simp
  | falsum => simp [projProp, Proposition.subst]
  | and A B ihA ihB =>
    intro w hw
    change w ∈ propVars (.and (projProp pfx A) (projProp pfx B)) at hw
    rw [propVars_and, Finset.mem_union] at hw
    rw [propVars_and]
    rcases hw with hw | hw
    · have := Finset.mem_inter.1 (ihA hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ this.1, this.2⟩
    · have := Finset.mem_inter.1 (ihB hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ this.1, this.2⟩
  | or A B ihA ihB =>
    intro w hw
    change w ∈ propVars (.or (projProp pfx A) (projProp pfx B)) at hw
    rw [propVars_or, Finset.mem_union] at hw
    rw [propVars_or]
    rcases hw with hw | hw
    · have := Finset.mem_inter.1 (ihA hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ this.1, this.2⟩
    · have := Finset.mem_inter.1 (ihB hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ this.1, this.2⟩
  | imp A B ihA ihB =>
    intro w hw
    change w ∈ propVars (.imp (projProp pfx A) (projProp pfx B)) at hw
    rw [propVars_imp, Finset.mem_union] at hw
    rw [propVars_imp]
    rcases hw with hw | hw
    · have := Finset.mem_inter.1 (ihA hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ this.1, this.2⟩
    · have := Finset.mem_inter.1 (ihB hw)
      exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ this.1, this.2⟩

theorem projProp_of_vars_subset {pfx : DQBFPrefix ℕ} {A : Proposition ℕ}
    (h : propVars A ⊆ pfx.allVars) : projProp pfx A = A := by
  induction A with
  | atom v =>
    have hv : v ∈ pfx.allVars := h (propVars_atom v ▸ Finset.mem_singleton_self v)
    simp [projProp, Proposition.subst, hv]
  | falsum => rfl
  | and A B ihA ihB =>
    simp only [propVars_and, Finset.union_subset_iff] at h
    exact congrArg₂ Proposition.and (ihA h.1) (ihB h.2)
  | or A B ihA ihB =>
    simp only [propVars_or, Finset.union_subset_iff] at h
    exact congrArg₂ Proposition.or (ihA h.1) (ihB h.2)
  | imp A B ihA ihB =>
    simp only [propVars_imp, Finset.union_subset_iff] at h
    exact congrArg₂ Proposition.imp (ihA h.1) (ihB h.2)

theorem projProp_congr_prefix {pfx1 pfx2 : DQBFPrefix ℕ} {A : Proposition ℕ}
    (h : ∀ v ∈ propVars A, v ∈ pfx1.allVars ↔ v ∈ pfx2.allVars) :
    projProp pfx1 A = projProp pfx2 A := by
  induction A with
  | atom v =>
    have hv := h v (propVars_atom v ▸ Finset.mem_singleton_self v)
    simp [projProp, Proposition.subst, hv]
  | falsum => rfl
  | and A B ihA ihB =>
    exact congrArg₂ Proposition.and
      (ihA fun v hv => h v (by simp [hv])) (ihB fun v hv => h v (by simp [hv]))
  | or A B ihA ihB =>
    exact congrArg₂ Proposition.or
      (ihA fun v hv => h v (by simp [hv])) (ihB fun v hv => h v (by simp [hv]))
  | imp A B ihA ihB =>
    exact congrArg₂ Proposition.imp
      (ihA fun v hv => h v (by simp [hv])) (ihB fun v hv => h v (by simp [hv]))

theorem projProp_propSubstVar_bool {pfx : DQBFPrefix ℕ} {u : ℕ} (hu : u ∈ pfx.allVars)
    (b : Bool) (A : Proposition ℕ) :
    projProp pfx (propSubstVar u (boolToProp b) A) =
      propSubstVar u (boolToProp b) (projProp pfx A) := by
  induction A with
  | atom v =>
    by_cases hvu : v = u
    · subst hvu
      cases b
      · simp only [propSubstVar_atom, ↓reduceIte, boolToProp_false, projProp, Proposition.subst, hu]
      · simp only [propSubstVar_atom, ↓reduceIte, boolToProp_true, Proposition.verum, projProp,
          Proposition.subst, hu]; rfl
    · simp only [propSubstVar_atom, hvu, ↓reduceIte, projProp, Proposition.subst]
      split_ifs <;> simp [propSubstVar_atom, hvu, propSubstVar_falsum]
  | falsum => simp only [projProp, Proposition.subst, propSubstVar_falsum]
  | and A B ihA ihB =>
    rw [propSubstVar_and]
    change Proposition.and (projProp pfx (propSubstVar u (boolToProp b) A))
        (projProp pfx (propSubstVar u (boolToProp b) B)) =
      propSubstVar u (boolToProp b) (Proposition.and (projProp pfx A) (projProp pfx B))
    rw [propSubstVar_and, ihA, ihB]
  | or A B ihA ihB =>
    rw [propSubstVar_or]
    change Proposition.or (projProp pfx (propSubstVar u (boolToProp b) A))
        (projProp pfx (propSubstVar u (boolToProp b) B)) =
      propSubstVar u (boolToProp b) (Proposition.or (projProp pfx A) (projProp pfx B))
    rw [propSubstVar_or, ihA, ihB]
  | imp A B ihA ihB =>
    rw [propSubstVar_imp]
    change Proposition.imp (projProp pfx (propSubstVar u (boolToProp b) A))
        (projProp pfx (propSubstVar u (boolToProp b) B)) =
      propSubstVar u (boolToProp b) (Proposition.imp (projProp pfx A) (projProp pfx B))
    rw [propSubstVar_imp, ihA, ihB]

theorem projProp_isAxiom {pfx : DQBFPrefix ℕ} {A : Proposition ℕ}
    (h : Frege.IsAxiom A) : Frege.IsAxiom (projProp pfx A) := by
  cases h with
  | k P Q => exact .k _ _
  | s P Q R => exact .s _ _ _
  | dne P => exact .dne _
  | andElimL P Q => exact .andElimL _ _
  | andElimR P Q => exact .andElimR _ _
  | andIntro P Q => exact .andIntro _ _
  | orIntroL P Q => exact .orIntroL _ _
  | orIntroR P Q => exact .orIntroR _ _
  | orElim P Q R => exact .orElim _ _ _

/-! ### 2. Structural NAND circuit helpers for clauses, conjunctions, and Frege axioms -/

theorem impliesIn_lit_to_enc {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {f : ℕ} {ρ : ℕ → ℕ} {l : Literal ℕ} {e : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (he : NandEnc pfx1 π₁ f ρ (litToProp l) e) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ 2 ∧
      ImpliesIn π₂ [(ρ l.1, !l.2), e] ∧ ImpliesIn π₂ [(ρ l.1, l.2), e.negate] := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [litToProp_false] at he
    cases he with
    | @imp _ _ l₁ l₂ g hA hF hg _ _ =>
      cases hA; cases hF with
      | falsum _ _ hfc =>
        let Γ : List (Clause ℕ) :=
          [[(g, true), (ρ v, true)], [(g, false), (ρ v, false), (f, true)], [(f, false)]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₁ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl
          · exact .of_mem hg.1
          · exact .of_mem hg.2.2
          · exact .of_mem hfc
        have hvfn : ∀ C : Clause ℕ, g ∈ C.map Prod.fst → ρ v ∈ C.map Prod.fst →
            ∀ D ∈ Γ, ∀ k ∈ D, k.1 ∈ [f] ∨ k.1 ∈ C.map Prod.fst := fun C hgC hvC D hD k hk => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
            rcases hk with rfl | rfl | rfl <;> simp [hgC, hvC]
        have hsem : ∀ τ : ℕ → Bool, (∀ D ∈ Γ, D.eval τ = true) → τ g = !(τ (ρ v)) := fun τ hτ => by
          have hg' := NandGate.eval_eq (g := g) (y₁ := (ρ v, true)) (y₂ := (f, false))
            (hτ _ (by simp [Γ])) (by
              have hfc' := hτ [(f, false)] (by simp [Γ])
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hfc' ⊢
              rw [← eval_litToProp τ (f, false), litToProp_false, eval_neg,
                Proposition.eval_atom_bool] at hfc'
              have hff : τ f = false := by cases h : τ f <;> simp_all
              simp [Literal.eval, hff]) (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
          have hfc' := hτ [(f, false)] (by simp [Γ])
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hfc'
          rw [← eval_litToProp τ (f, false), litToProp_false, eval_neg,
            Proposition.eval_atom_bool] at hfc'
          have hff : τ f = false := by cases h : τ f <;> simp_all
          rw [← eval_litToProp τ (ρ v, true), litToProp_true, Proposition.eval_atom_bool] at hg'
          simp only [Literal.eval, hff, beq_self_eq_true, Bool.and_true] at hg'
          exact hg'
        obtain ⟨π₂, hg1, h1⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ [f]
          [(ρ v, true), (g, true)] hπ₁ hΓ (hvfn _ (by simp) (by simp)) fun τ hτ => by
            have := hsem τ hτ
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
            rw [← eval_litToProp, ← eval_litToProp, litToProp_true, litToProp_true,
              Proposition.eval_atom_bool, Proposition.eval_atom_bool, this]
            cases τ (ρ v) <;> simp
        have hπ₂ := hg1.varsInPrefix hπ₁
        obtain ⟨π₃, hg2, h2⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ [f]
          [(ρ v, false), (g, false)] hπ₂ (fun D hD => (hΓ D hD).mono hg1.subset (fun _ x => x))
          (hvfn _ (by simp) (by simp)) fun τ hτ => by
            have := hsem τ hτ
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
            rw [← eval_litToProp, ← eval_litToProp, litToProp_false, litToProp_false, eval_neg,
              eval_neg, Proposition.eval_atom_bool, Proposition.eval_atom_bool, this]
            cases τ (ρ v) <;> simp
        exact ⟨π₃, (hg1.trans hg2).mono (by simp), h1.mono hg2.subset (fun _ x => x), h2⟩
  · simp only [litToProp_true] at he
    cases he with
    | atom =>
      exact ⟨π₁, IndExtQUResGrows.refl.mono (by simp),
        Or.inl ⟨(ρ v, false), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩,
        Or.inl ⟨(ρ v, true), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

/-- From `ImpliesIn π₁ (C.map ρ ++ R)` and a NAND encoding `e` of `clauseToProp C`, derive
`ImpliesIn π₂ (e :: R)` in at most `5 * C.length` `IndExt QU-Res` steps. -/
theorem impliesIn_of_clauseToProp {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ : ℕ → ℕ} {C R : Clause ℕ} {e : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (he : NandEnc pfx1 π₁ f ρ (clauseToProp C) e)
    (hCR : ImpliesIn π₁ (C.map (fun l => (ρ l.1, l.2)) ++ R)) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (5 * C.length) ∧
      ImpliesIn π₂ (e :: R) := by
  induction C generalizing π₁ R e with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, mul_zero] at hCR ⊢
    exact ⟨π₁, IndExtQUResGrows.refl, hCR.mono (fun _ x => x) (fun _ h => List.mem_cons_of_mem _ h)⟩
  | cons l rest ih =>
    simp only [clauseToProp_cons] at he
    cases he with
    | @or _ _ l₁ l₂ g hL hR hg _ _ =>
      obtain ⟨π₂, hg1, hl_to, _⟩ := impliesIn_lit_to_enc (pfx0 := pfx0) (φ := φ) hπ₁ hL
      have hπ₂ := hg1.varsInPrefix hπ₁
      -- Resolve `[(ρ l.1, !l.2), l₁]` with `[(g, true), l₁.negate]` → `[(ρ l.1, !l.2), (g, true)]`.
      have hres1_a : ImpliesIn π₂ ((l₁.1, true) :: [(ρ l.1, !l.2), (g, true)]) := by
        rcases l₁ with ⟨v₁, b₁⟩
        cases b₁
        · exact (ImpliesIn.of_mem (hg1.subset hg.1)).mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
        · exact hl_to.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
      have hres1_b : ImpliesIn π₂ ((l₁.1, false) :: [(ρ l.1, !l.2), (g, true)]) := by
        rcases l₁ with ⟨v₁, b₁⟩
        cases b₁
        · exact hl_to.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        · exact (ImpliesIn.of_mem (hg1.subset hg.1)).mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
      obtain ⟨π₃, hg2, hlg⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₂ hres1_a hres1_b
      have hπ₃ := hg2.varsInPrefix hπ₂
      have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hg1.subset hg2.subset
      -- Resolve `(ρ l.1, l.2) :: rest' ++ R` with `[(ρ l.1, !l.2), (g, true)]`.
      let R' := rest.map (fun k => (ρ k.1, k.2)) ++ ((g, true) :: R)
      have hpa : ImpliesIn π₃ ((ρ l.1, true) :: R') := by
        rcases l with ⟨v, b⟩
        cases b
        · exact hlg.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R', List.mem_append] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hCR.mono hsub13 fun k hk => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, R'] at hk ⊢
            rcases hk with rfl | hk | hk
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hk)
            · exact Or.inr (Or.inr (Or.inr hk)))
      have hpb : ImpliesIn π₃ ((ρ l.1, false) :: R') := by
        rcases l with ⟨v, b⟩
        cases b
        · exact (hCR.mono hsub13 fun k hk => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, R'] at hk ⊢
            rcases hk with rfl | hk | hk
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hk)
            · exact Or.inr (Or.inr (Or.inr hk)))
        · exact hlg.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R', List.mem_append] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
      obtain ⟨π₄, hg3, hR'⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₃ hpa hpb
      have hπ₄ := hg3.varsInPrefix hπ₃
      have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hg3.subset
      obtain ⟨π₅, hg4, hl2⟩ := ih hπ₄ (hR.mono (DQBFPrefix.Extends.refl _) hsub14) hR'
      have hπ₅ := hg4.varsInPrefix hπ₄
      have hsub15 : π₁ ⊆ π₅ := List.Subset.trans hsub14 hg4.subset
      -- Resolve `l₂ :: (g, true) :: R` with `[(g, true), l₂.negate]`.
      have hq1 : ImpliesIn π₅ ((l₂.1, true) :: (g, true) :: R) := by
        rcases l₂ with ⟨v₂, b₂⟩
        cases b₂
        · exact (ImpliesIn.of_mem (hsub15 hg.2.1)).mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        · exact hl2
      have hq2 : ImpliesIn π₅ ((l₂.1, false) :: (g, true) :: R) := by
        rcases l₂ with ⟨v₂, b₂⟩
        cases b₂
        · exact hl2
        · exact (ImpliesIn.of_mem (hsub15 hg.2.1)).mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
      obtain ⟨π₆, hg5, hfin⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₅ hq1 hq2
      refine ⟨π₆, ((((hg1.trans hg2).trans hg3).trans hg4).trans hg5).mono (by simp; omega), hfin⟩

/-- From `ImpliesIn π₁ (α.map (fun l => (ρ l.1, !l.2)) ++ R)` and a NAND encoding `e` of
`propConj (α.map litToProp)`, derive `ImpliesIn π₂ (e.negate :: R)` in at most `8 * α.length`
steps. -/
theorem impliesIn_of_propConj {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ : ℕ → ℕ} {α R : Clause ℕ} {e : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (he : NandEnc pfx1 π₁ f ρ (propConj (α.map litToProp)) e)
    (hαR : ImpliesIn π₁ (α.map (fun l => (ρ l.1, !l.2)) ++ R)) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (8 * α.length) ∧
      ImpliesIn π₂ (e.negate :: R) := by
  induction α generalizing π₁ R e with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, mul_zero] at hαR ⊢
    exact ⟨π₁, IndExtQUResGrows.refl,
      hαR.mono (fun _ x => x) (fun _ h => List.mem_cons_of_mem _ h)⟩
  | cons l rest ih =>
    simp only [List.map_cons, propConj_cons] at he
    cases he with
    | @and _ _ l₁ l₂ g₁ g₂ hL hR hg₁ hg₂ _ _ _ _ =>
      obtain ⟨π₂, hg1, _, hl_from⟩ := impliesIn_lit_to_enc (pfx0 := pfx0) (φ := φ) hπ₁ hL
      have hπ₂ := hg1.varsInPrefix hπ₁
      -- From `hg₁` (`g₁ = NAND(l₁, l₂)`) and `hg₂` (`g₂ = NAND(g₁, g₁)`), derive
      -- `[(g₂, false), l₁]` and `[(g₂, false), l₂]` in 2 steps total!
      let Γ : List (Clause ℕ) :=
        [[(g₁, true), l₁], [(g₁, true), l₂], [(g₂, false), (g₁, false), (g₁, false)]]
      have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl
        · exact .of_mem (hg1.subset hg₁.1)
        · exact .of_mem (hg1.subset hg₁.2.1)
        · exact .of_mem (hg1.subset hg₂.2.2)
      obtain ⟨π₃, hg2, hg2_l1⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ)
        [[(g₁, true), l₁], [(g₂, false), (g₁, false), (g₁, false)]] [g₁]
        [(g₂, false), l₁] hπ₂ (fun D hD => hΓ D (by simp [Γ] at hD ⊢; tauto))
        (fun D hD k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
            rcases hk with rfl | rfl | rfl <;> simp)
        fun τ hτ => by
          have h1 := hτ [(g₁, true), l₁] (by simp)
          have h2 := hτ [(g₂, false), (g₁, false), (g₁, false)] (by simp)
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at h1 h2 ⊢
          rw [← eval_litToProp τ (g₁, true), litToProp_true, Proposition.eval_atom_bool] at h1
          rw [← eval_litToProp τ (g₂, false), ← eval_litToProp τ (g₁, false), litToProp_false,
            litToProp_false, eval_neg, eval_neg, Proposition.eval_atom_bool,
            Proposition.eval_atom_bool] at h2
          rw [← eval_litToProp τ (g₂, false), litToProp_false, eval_neg, Proposition.eval_atom_bool]
          cases hg1' : τ g₁ <;> cases hg2' : τ g₂ <;> simp_all
      have hπ₃ := hg2.varsInPrefix hπ₂
      obtain ⟨π₄, hg3, hg2_l2⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ)
        [[(g₁, true), l₂], [(g₂, false), (g₁, false), (g₁, false)]] [g₁]
        [(g₂, false), l₂] hπ₃
        (fun D hD => (hΓ D (by simp [Γ] at hD ⊢; tauto)).mono hg2.subset (fun _ x => x))
        (fun D hD k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
            rcases hk with rfl | rfl | rfl <;> simp)
        fun τ hτ => by
          have h1 := hτ [(g₁, true), l₂] (by simp)
          have h2 := hτ [(g₂, false), (g₁, false), (g₁, false)] (by simp)
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at h1 h2 ⊢
          rw [← eval_litToProp τ (g₁, true), litToProp_true, Proposition.eval_atom_bool] at h1
          rw [← eval_litToProp τ (g₂, false), ← eval_litToProp τ (g₁, false), litToProp_false,
            litToProp_false, eval_neg, eval_neg, Proposition.eval_atom_bool,
            Proposition.eval_atom_bool] at h2
          rw [← eval_litToProp τ (g₂, false), litToProp_false, eval_neg, Proposition.eval_atom_bool]
          cases hg1' : τ g₁ <;> cases hg2' : τ g₂ <;> simp_all
      have hπ₄ := hg3.varsInPrefix hπ₃
      -- Combine `[(g₂, false), l₁]` with `[(ρ l.1, l.2), l₁.negate]`
      -- to get `[(g₂, false), (ρ l.1, l.2)]`.
      have hcomb_a : ImpliesIn π₄ ((l₁.1, true) :: [(g₂, false), (ρ l.1, l.2)]) := by
        rcases l₁ with ⟨v₁, b₁⟩
        cases b₁
        · exact (hl_from.mono (List.Subset.trans hg2.subset hg3.subset) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        · exact (hg2_l1.mono hg3.subset fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
      have hcomb_b : ImpliesIn π₄ ((l₁.1, false) :: [(g₂, false), (ρ l.1, l.2)]) := by
        rcases l₁ with ⟨v₁, b₁⟩
        cases b₁
        · exact (hg2_l1.mono hg3.subset fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
        · exact (hl_from.mono (List.Subset.trans hg2.subset hg3.subset) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
      obtain ⟨π₅, hg4, hg2_l⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₄ hcomb_a hcomb_b
      have hπ₅ := hg4.varsInPrefix hπ₄
      have hsub15 : π₁ ⊆ π₅ :=
        List.Subset.trans (List.Subset.trans (List.Subset.trans hg1.subset hg2.subset)
          hg3.subset) hg4.subset
      -- Resolve `[(g₂, false), (ρ l.1, l.2)]` with `(ρ l.1, !l.2) :: rest' ++ R`.
      let R' := rest.map (fun k => (ρ k.1, !k.2)) ++ ((g₂, false) :: R)
      have hpa : ImpliesIn π₅ ((ρ l.1, true) :: R') := by
        rcases l with ⟨v, b⟩
        cases b
        · exact hαR.mono hsub15 fun k hk => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, R',
              Bool.not_false] at hk ⊢
            rcases hk with rfl | hk | hk
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hk)
            · exact Or.inr (Or.inr (Or.inr hk))
        · exact hg2_l.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R', List.mem_append] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
      have hpb : ImpliesIn π₅ ((ρ l.1, false) :: R') := by
        rcases l with ⟨v, b⟩
        cases b
        · exact hg2_l.mono (fun _ x => x) fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R', List.mem_append] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
        · exact hαR.mono hsub15 fun k hk => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, R',
              Bool.not_true] at hk ⊢
            rcases hk with rfl | hk | hk
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hk)
            · exact Or.inr (Or.inr (Or.inr hk))
      obtain ⟨π₆, hg5, hR'⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₅ hpa hpb
      have hπ₆ := hg5.varsInPrefix hπ₅
      have hsub16 : π₁ ⊆ π₆ := List.Subset.trans hsub15 hg5.subset
      obtain ⟨π₇, hg6, hl2n⟩ := ih hπ₆ (hR.mono (DQBFPrefix.Extends.refl _) hsub16) hR'
      have hπ₇ := hg6.varsInPrefix hπ₆
      have hsub47 : π₄ ⊆ π₇ :=
        List.Subset.trans (List.Subset.trans hg4.subset hg5.subset) hg6.subset
      -- Resolve `l₂.negate :: (g₂, false) :: R` with `[(g₂, false), l₂]`.
      have hq1 : ImpliesIn π₇ ((l₂.1, true) :: (g₂, false) :: R) := by
        rcases l₂ with ⟨v₂, b₂⟩
        cases b₂
        · exact hl2n
        · exact hg2_l2.mono hsub47 fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
      have hq2 : ImpliesIn π₇ ((l₂.1, false) :: (g₂, false) :: R) := by
        rcases l₂ with ⟨v₂, b₂⟩
        cases b₂
        · exact hg2_l2.mono hsub47 fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        · exact hl2n
      obtain ⟨π₈, hg7, hfin⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₇ hq1 hq2
      refine ⟨π₈, ((((((hg1.trans hg2).trans hg3).trans hg4).trans hg5).trans hg6).trans hg7).mono
        (by simp; omega), hfin⟩

/-- Substitute an input literal in a NAND gate via a proven equivalence `[a.negate, b]`,
`[b.negate, a]` in at most `3` steps. -/
theorem nandGate_subst_inputs {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {g : ℕ} {a₁ a₂ b₁ b₂ : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (hg : NandGate π₁ g a₁ a₂)
    (h12 : ImpliesIn π₁ [a₁.negate, b₁]) (h21 : ImpliesIn π₁ [b₁.negate, a₁])
    (k12 : ImpliesIn π₁ [a₂.negate, b₂]) (k21 : ImpliesIn π₁ [b₂.negate, a₂]) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ 9 ∧
      ImpliesIn π₂ [(g, true), b₁] ∧ ImpliesIn π₂ [(g, true), b₂] ∧
      ImpliesIn π₂ [(g, false), b₁.negate, b₂.negate] := by
  let Γ : List (Clause ℕ) :=
    [[(g, true), a₁], [(g, true), a₂], [(g, false), a₁.negate, a₂.negate],
     [a₁.negate, b₁], [b₁.negate, a₁], [a₂.negate, b₂], [b₂.negate, a₂]]
  have hΓ : ∀ D ∈ Γ, ImpliesIn π₁ D := fun D hD => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .of_mem hg.1
    · exact .of_mem hg.2.1
    · exact .of_mem hg.2.2
    · exact h12
    · exact h21
    · exact k12
    · exact k21
  have hneval : ∀ (τ : ℕ → Bool) (x : Literal ℕ),
      Literal.eval τ x.negate = !(Literal.eval τ x) := fun τ ⟨v, b⟩ => by
    rw [← eval_litToProp, ← eval_litToProp]; cases b <;>
      simp [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
  -- Clause 1: `[(g, true), b₁]` using `vs = [a₁.1]` (1 step)
  obtain ⟨π₂, hg1, hc1⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ)
    [[(g, true), a₁], [a₁.negate, b₁]] [a₁.1] [(g, true), b₁] hπ₁
    (fun D hD => hΓ D (by simp [Γ] at hD ⊢; tauto))
    (fun D hD k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
        rcases hk with rfl | rfl <;> simp [Std.Sat.Literal.negate])
    fun τ hτ => by
      have h1 := hτ [(g, true), a₁] (by simp)
      have h2 := hτ [a₁.negate, b₁] (by simp)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, hneval] at h1 h2 ⊢
      cases ha1 : Literal.eval τ a₁ <;> simp_all
  have hπ₂ := hg1.varsInPrefix hπ₁
  -- Clause 2: `[(g, true), b₂]` using `vs = [a₂.1]` (1 step)
  obtain ⟨π₃, hg2, hc2⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ)
    [[(g, true), a₂], [a₂.negate, b₂]] [a₂.1] [(g, true), b₂] hπ₂
    (fun D hD => (hΓ D (by simp [Γ] at hD ⊢; tauto)).mono hg1.subset (fun _ x => x))
    (fun D hD k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
        rcases hk with rfl | rfl <;> simp [Std.Sat.Literal.negate])
    fun τ hτ => by
      have h1 := hτ [(g, true), a₂] (by simp)
      have h2 := hτ [a₂.negate, b₂] (by simp)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, hneval] at h1 h2 ⊢
      cases ha2 : Literal.eval τ a₂ <;> simp_all
  have hπ₃ := hg2.varsInPrefix hπ₂
  -- Clause 3: `[(g, false), b₁.negate, b₂.negate]` using `vs = [a₁.1, a₂.1]` (3 steps)
  obtain ⟨π₄, hg3, hc3⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ)
    [[(g, false), a₁.negate, a₂.negate], [b₁.negate, a₁], [b₂.negate, a₂]] [a₁.1, a₂.1]
    [(g, false), b₁.negate, b₂.negate] hπ₃
    (fun D hD => (hΓ D (by simp [Γ] at hD ⊢; tauto)).mono (List.Subset.trans hg1.subset hg2.subset)
      (fun _ x => x))
    (fun D hD k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
        rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
    fun τ hτ => by
      have h1 := hτ [(g, false), a₁.negate, a₂.negate] (by simp)
      have h2 := hτ [b₁.negate, a₁] (by simp)
      have h3 := hτ [b₂.negate, a₂] (by simp)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, hneval] at h1 h2 h3 ⊢
      cases ha1 : Literal.eval τ a₁ <;> cases ha2 : Literal.eval τ a₂ <;> simp_all
  refine ⟨π₄, ((hg1.trans hg2).trans hg3).mono (by simp),
    hc1.mono (List.Subset.trans hg2.subset hg3.subset) (fun _ x => x),
    hc2.mono hg3.subset (fun _ x => x), hc3⟩

theorem eval_lit_negate (τ : ℕ → Bool) (x : Literal ℕ) :
    Literal.eval τ x.negate = !(Literal.eval τ x) := by
  rw [← eval_litToProp, ← eval_litToProp]
  rcases x with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate, litToProp_true, litToProp_false]

private theorem eval_lit_pos (τ : ℕ → Bool) (v : ℕ) : Literal.eval τ (v, true) = τ v := by
  rw [← eval_litToProp, litToProp_true, Proposition.eval_atom_bool]

private theorem eval_lit_neg (τ : ℕ → Bool) (v : ℕ) : Literal.eval τ (v, false) = !(τ v) := by
  rw [← eval_litToProp, litToProp_false, eval_neg, Proposition.eval_atom_bool]

private theorem impliesIn_of_fregeAx_ksd {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ : ℕ → ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars) :
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp P (.imp Q P)) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp P (.imp Q P)) + 256) ∧ ImpliesIn π₂ [e]) ∧
    (∀ P Q R e, NandEnc pfx1 π₁ f ρ (.imp (.imp P (.imp Q R)) (.imp (.imp P Q) (.imp P R))) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp (.imp P (.imp Q R)) (.imp (.imp P Q) (.imp P R))) + 256) ∧
        ImpliesIn π₂ [e]) ∧
    (∀ P e, NandEnc pfx1 π₁ f ρ (.imp (.imp (.imp P .falsum) .falsum) P) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp (.imp (.imp P .falsum) .falsum) P) + 256) ∧
        ImpliesIn π₂ [e]) := by
  have hnn : ∀ y : Literal ℕ, y.negate.negate = y := fun ⟨v, b⟩ => by cases b <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro P Q e he
    cases he with
    | @imp _ _ p1 gQP gK hP1 hQP hgK _ _ =>
      cases hQP with
      | @imp _ _ q1 p2 gQP' hQ hP2 hgQP _ _ =>
        obtain ⟨π₂, hgEq, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
        have hπ₂ := hgEq.varsInPrefix hπ₁
        let Γ : List (Clause ℕ) := [
          [(gK, true), p1], [(gK, true), (gQP', false)], [(gK, false), p1.negate, (gQP', true)],
          [(gQP', true), q1], [(gQP', true), p2.negate], [(gQP', false), q1.negate, p2],
          [p1.negate, p2], [p2.negate, p1]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .of_mem (hgEq.subset hgK.1)
          · exact .of_mem (hgEq.subset hgK.2.1)
          · exact .of_mem (hgEq.subset hgK.2.2)
          · exact .of_mem (hgEq.subset hgQP.1)
          · exact .of_mem (hgEq.subset hgQP.2.1)
          · simpa [hnn] using ImpliesIn.of_mem (hgEq.subset hgQP.2.2)
          · exact hp12
          · exact hp21
        obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [p1.1, p2.1, q1.1, gQP'] [(gK, true)] hπ₂ hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have egK := NandGate.eval_eq (g := gK) (y₁ := p1) (y₂ := (gQP', false))
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
            have egQP := NandGate.eval_eq (g := gQP') (y₁ := q1) (y₂ := p2.negate)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (by simpa [hnn] using hτ [(gQP', false), q1.negate, p2] (by simp [Γ]))
            have h12' := hτ [p1.negate, p2] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_negate, eval_lit_pos, eval_lit_neg] at h12' egK egQP ⊢
            rw [egK, egQP]
            cases hp1 : Literal.eval τ p1 <;> cases hp2 : Literal.eval τ p2 <;>
              cases hq1 : Literal.eval τ q1 <;> simp_all
        refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
        simp only [propSize_imp, List.length_cons, List.length_nil]; omega
  · intro P Q R e he
    cases he with
    | @imp _ _ l1 l2 gS h1 h2 hgS _ _ =>
      cases h1 with
      | @imp _ _ p1 lQR g1 hP1 hQR hg1 _ _ =>
        cases hQR with
        | @imp _ _ q1 r1 gQR hQ1 hR1 hgQR _ _ =>
          cases h2 with
          | @imp _ _ lPQ lPR g2 hPQ hPR hg2 _ _ =>
            cases hPQ with
            | @imp _ _ p2 q2 gPQ hP2 hQ2 hgPQ _ _ =>
              cases hPR with
              | @imp _ _ p3 r2 gPR hP3 hR2 hgPR _ _ =>
                obtain ⟨π₂, hgP12, hp12, hp21⟩ :=
                  nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
                have hπ₂ := hgP12.varsInPrefix hπ₁
                obtain ⟨π₃, hgP13, hp13, hp31⟩ :=
                  nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₂
                    (hP1.mono (DQBFPrefix.Extends.refl _) hgP12.subset)
                    (hP3.mono (DQBFPrefix.Extends.refl _) hgP12.subset)
                have hπ₃ := hgP13.varsInPrefix hπ₂
                have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgP12.subset hgP13.subset
                obtain ⟨π₄, hgQ12, hq12, hq21⟩ :=
                  nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₃
                    (hQ1.mono (DQBFPrefix.Extends.refl _) hsub13)
                    (hQ2.mono (DQBFPrefix.Extends.refl _) hsub13)
                have hπ₄ := hgQ12.varsInPrefix hπ₃
                have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgQ12.subset
                obtain ⟨π₅, hgR12, hr12, hr21⟩ :=
                  nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₄
                    (hR1.mono (DQBFPrefix.Extends.refl _) hsub14)
                    (hR2.mono (DQBFPrefix.Extends.refl _) hsub14)
                have hπ₅ := hgR12.varsInPrefix hπ₄
                have hsub15 : π₁ ⊆ π₅ := List.Subset.trans hsub14 hgR12.subset
                have hq21n : ImpliesIn π₅ [q2.negate.negate, q1.negate] := by
                  rw [hnn]; exact (hq12.mono hgR12.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
                have hq12n : ImpliesIn π₅ [q1.negate.negate, q2.negate] := by
                  rw [hnn]; exact (hq21.mono hgR12.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
                obtain ⟨π₆, hgNPQ, hpq1, hpq2, hpq3⟩ :=
                  nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₅ (hgPQ.mono hsub15)
                    (hp21.mono (List.Subset.trans hgP13.subset
                      (List.Subset.trans hgQ12.subset hgR12.subset)) (fun _ x => x))
                    (hp12.mono (List.Subset.trans hgP13.subset
                      (List.Subset.trans hgQ12.subset hgR12.subset)) (fun _ x => x))
                    hq21n hq12n
                have hπ₆ := hgNPQ.varsInPrefix hπ₅
                have hr21n : ImpliesIn π₆ [r2.negate.negate, r1.negate] := by
                  rw [hnn]; exact (hr12.mono hgNPQ.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
                have hr12n : ImpliesIn π₆ [r1.negate.negate, r2.negate] := by
                  rw [hnn]; exact (hr21.mono hgNPQ.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
                have hsub16 : π₁ ⊆ π₆ := List.Subset.trans hsub15 hgNPQ.subset
                obtain ⟨π₇, hgNPR, hpr1, hpr2, hpr3⟩ :=
                  nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₆ (hgPR.mono hsub16)
                    (hp31.mono (List.Subset.trans (List.Subset.trans hgQ12.subset hgR12.subset)
                      hgNPQ.subset) (fun _ x => x))
                    (hp13.mono (List.Subset.trans (List.Subset.trans hgQ12.subset hgR12.subset)
                      hgNPQ.subset) (fun _ x => x))
                    hr21n hr12n
                have hπ₇ := hgNPR.varsInPrefix hπ₆
                have hsub17 : π₁ ⊆ π₇ := List.Subset.trans hsub16 hgNPR.subset
                let Γ : List (Clause ℕ) := [
                  [(gS, true), (g1, true)], [(gS, true), (g2, false)],
                  [(gS, false), (g1, false), (g2, true)],
                  [(g1, true), p1], [(g1, true), (gQR, false)],
                  [(g1, false), p1.negate, (gQR, true)],
                  [(gQR, true), q1], [(gQR, true), r1.negate], [(gQR, false), q1.negate, r1],
                  [(g2, true), (gPQ, true)], [(g2, true), (gPR, false)],
                  [(g2, false), (gPQ, false), (gPR, true)],
                  [(gPQ, true), p1], [(gPQ, true), q1.negate], [(gPQ, false), p1.negate, q1],
                  [(gPR, true), p1], [(gPR, true), r1.negate], [(gPR, false), p1.negate, r1]]
                have hΓ : ∀ D ∈ Γ, ImpliesIn π₇ D := fun D hD => by
                  simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
                  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact .of_mem (hsub17 hgS.1)
                  · exact .of_mem (hsub17 hgS.2.1)
                  · exact .of_mem (hsub17 hgS.2.2)
                  · exact .of_mem (hsub17 hg1.1)
                  · exact .of_mem (hsub17 hg1.2.1)
                  · exact .of_mem (hsub17 hg1.2.2)
                  · exact .of_mem (hsub17 hgQR.1)
                  · exact .of_mem (hsub17 hgQR.2.1)
                  · simpa [hnn] using ImpliesIn.of_mem (hsub17 hgQR.2.2)
                  · exact .of_mem (hsub17 hg2.1)
                  · exact .of_mem (hsub17 hg2.2.1)
                  · exact .of_mem (hsub17 hg2.2.2)
                  · exact hpq1.mono hgNPR.subset (fun _ x => x)
                  · exact hpq2.mono hgNPR.subset (fun _ x => x)
                  · simpa [hnn] using hpq3.mono hgNPR.subset (fun _ x => x)
                  · exact hpr1
                  · exact hpr2
                  · simpa [hnn] using hpr3
                obtain ⟨π₈, hgFin, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
                  [p1.1, q1.1, r1.1, gQR, g1, gPQ, gPR, g2] [(gS, true)] hπ₇ hΓ
                  (fun D hD k hk => by
                    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
                    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                      rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
                  fun τ hτ => by
                    have egS := NandGate.eval_eq (g := gS) (y₁ := (g1, true)) (y₂ := (g2, false))
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                    have eg1 := NandGate.eval_eq (g := g1) (y₁ := p1) (y₂ := (gQR, false))
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                    have egQR := NandGate.eval_eq (g := gQR) (y₁ := q1) (y₂ := r1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gQR, false), q1.negate, r1] (by simp [Γ]))
                    have eg2 := NandGate.eval_eq (g := g2) (y₁ := (gPQ, true)) (y₂ := (gPR, false))
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                    have egPQ := NandGate.eval_eq (g := gPQ) (y₁ := p1) (y₂ := q1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gPQ, false), p1.negate, q1] (by simp [Γ]))
                    have egPR := NandGate.eval_eq (g := gPR) (y₁ := p1) (y₂ := r1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gPR, false), p1.negate, r1] (by simp [Γ]))
                    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                      eval_lit_pos, eval_lit_neg, eval_lit_negate] at egS eg1 egQR eg2 egPQ egPR ⊢
                    rw [egS, eg1, eg2, egQR, egPQ, egPR]
                    cases Literal.eval τ p1 <;> cases Literal.eval τ q1 <;>
                      cases Literal.eval τ r1 <;> simp
                refine ⟨π₈, ((((((hgP12.trans hgP13).trans hgQ12).trans hgR12).trans
                  hgNPQ).trans hgNPR).trans hgFin).mono ?_, hfin⟩
                simp only [propSize_imp, List.length_cons, List.length_nil]; omega
  · intro P e he
    cases he with
    | @imp _ _ lNN p2 gDNE hNN hP2 hgDNE _ _ =>
      cases hNN with
      | @imp _ _ lN lF2 gNN hN hF2 hgNN _ _ =>
        cases hN with
        | @imp _ _ p1 lF1 gN hP1 hF1 hgN _ _ =>
          cases hF1 with
          | falsum _ _ hfc =>
            cases hF2
            obtain ⟨π₂, hgEq, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
            have hπ₂ := hgEq.varsInPrefix hπ₁
            let Γ : List (Clause ℕ) := [
              [(gDNE, true), (gNN, true)], [(gDNE, true), p2.negate],
              [(gDNE, false), (gNN, false), p2],
              [(gNN, true), (gN, true)], [(gNN, true), (f, false)],
              [(gNN, false), (gN, false), (f, true)],
              [(gN, true), p1], [(gN, true), (f, false)], [(gN, false), p1.negate, (f, true)],
              [(f, false)], [p1.negate, p2], [p2.negate, p1]]
            have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
              rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl
              · exact .of_mem (hgEq.subset hgDNE.1)
              · exact .of_mem (hgEq.subset hgDNE.2.1)
              · simpa [hnn, Std.Sat.Literal.negate] using ImpliesIn.of_mem (hgEq.subset hgDNE.2.2)
              · exact .of_mem (hgEq.subset hgNN.1)
              · exact .of_mem (hgEq.subset hgNN.2.1)
              · exact .of_mem (hgEq.subset hgNN.2.2)
              · exact .of_mem (hgEq.subset hgN.1)
              · exact .of_mem (hgEq.subset hgN.2.1)
              · exact .of_mem (hgEq.subset hgN.2.2)
              · exact .of_mem (hgEq.subset hfc)
              · exact hp12
              · exact hp21
            obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
              [p1.1, p2.1, f, gN, gNN] [(gDNE, true)] hπ₂ hΓ
              (fun D hD k hk => by
                simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
                rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                  rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
              fun τ hτ => by
                have egD := NandGate.eval_eq (g := gDNE) (y₁ := (gNN, true)) (y₂ := p2.negate)
                  (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                  (by simpa [hnn, Std.Sat.Literal.negate] using
                    hτ [(gDNE, false), (gNN, false), p2] (by simp [Γ]))
                have egNN := NandGate.eval_eq (g := gNN) (y₁ := (gN, true)) (y₂ := (f, false))
                  (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                  (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                have egN := NandGate.eval_eq (g := gN) (y₁ := p1) (y₂ := (f, false))
                  (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                  (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                have hfc' := hτ [(f, false)] (by simp [Γ])
                have h12' := hτ [p1.negate, p2] (by simp [Γ])
                have h21' := hτ [p2.negate, p1] (by simp [Γ])
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                  eval_lit_pos, eval_lit_neg, eval_lit_negate] at egD egNN egN hfc' h12' h21' ⊢
                rw [egD, egNN, egN]
                cases hf' : τ f <;> cases hp1 : Literal.eval τ p1 <;>
                  cases hp2 : Literal.eval τ p2 <;> simp_all
            refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
            simp only [propSize_imp, List.length_cons, List.length_nil]; omega

private theorem impliesIn_of_fregeAx_and {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ : ℕ → ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars) :
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp (.and P Q) P) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp (.and P Q) P) + 256) ∧ ImpliesIn π₂ [e]) ∧
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp (.and P Q) Q) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp (.and P Q) Q) + 256) ∧ ImpliesIn π₂ [e]) ∧
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp P (.imp Q (.and P Q))) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp P (.imp Q (.and P Q))) + 256) ∧ ImpliesIn π₂ [e]) := by
  have hnn : ∀ y : Literal ℕ, y.negate.negate = y := fun ⟨v, b⟩ => by cases b <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro P Q e he
    cases he with
    | @imp _ _ lA p2 gI hA hP2 hgI _ _ =>
      cases hA with
      | @and _ _ p1 q1 g1 g2 hP1 hQ hg1 hg2 _ _ _ _ =>
        obtain ⟨π₂, hgEq, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
        have hπ₂ := hgEq.varsInPrefix hπ₁
        let Γ : List (Clause ℕ) := [
          [(gI, true), (g2, true)], [(gI, true), p2.negate], [(gI, false), (g2, false), p2],
          [(g2, true), (g1, true)], [(g2, false), (g1, false), (g1, false)],
          [(g1, true), p1], [(g1, true), q1], [(g1, false), p1.negate, q1.negate],
          [p1.negate, p2], [p2.negate, p1]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .of_mem (hgEq.subset hgI.1)
          · exact .of_mem (hgEq.subset hgI.2.1)
          · simpa [hnn, Std.Sat.Literal.negate] using ImpliesIn.of_mem (hgEq.subset hgI.2.2)
          · exact .of_mem (hgEq.subset hg2.1)
          · exact .of_mem (hgEq.subset hg2.2.2)
          · exact .of_mem (hgEq.subset hg1.1)
          · exact .of_mem (hgEq.subset hg1.2.1)
          · exact .of_mem (hgEq.subset hg1.2.2)
          · exact hp12
          · exact hp21
        obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [p1.1, p2.1, q1.1, g1, g2] [(gI, true)] hπ₂ hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have egI := NandGate.eval_eq (g := gI) (y₁ := (g2, true)) (y₂ := p2.negate)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (by simpa [hnn, Std.Sat.Literal.negate] using
                hτ [(gI, false), (g2, false), p2] (by simp [Γ]))
            have eg2 := NandGate.eval_eq (g := g2) (y₁ := (g1, true)) (y₂ := (g1, true))
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
            have eg1 := NandGate.eval_eq (g := g1) (y₁ := p1) (y₂ := q1)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
            have h12' := hτ [p1.negate, p2] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_pos, eval_lit_negate] at egI eg2 eg1 h12' ⊢
            rw [egI, eg2, eg1]
            cases hp1 : Literal.eval τ p1 <;> cases hp2 : Literal.eval τ p2 <;>
              cases hq1 : Literal.eval τ q1 <;> simp_all
        refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
        simp only [propSize_imp, propSize_and, List.length_cons, List.length_nil]; omega
  · intro P Q e he
    cases he with
    | @imp _ _ lA q2 gI hA hQ2 hgI _ _ =>
      cases hA with
      | @and _ _ p1 q1 g1 g2 hP1 hQ1 hg1 hg2 _ _ _ _ =>
        obtain ⟨π₂, hgEq, hq12, hq21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hQ1 hQ2
        have hπ₂ := hgEq.varsInPrefix hπ₁
        let Γ : List (Clause ℕ) := [
          [(gI, true), (g2, true)], [(gI, true), q2.negate], [(gI, false), (g2, false), q2],
          [(g2, true), (g1, true)], [(g2, false), (g1, false), (g1, false)],
          [(g1, true), p1], [(g1, true), q1], [(g1, false), p1.negate, q1.negate],
          [q1.negate, q2], [q2.negate, q1]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .of_mem (hgEq.subset hgI.1)
          · exact .of_mem (hgEq.subset hgI.2.1)
          · simpa [hnn, Std.Sat.Literal.negate] using ImpliesIn.of_mem (hgEq.subset hgI.2.2)
          · exact .of_mem (hgEq.subset hg2.1)
          · exact .of_mem (hgEq.subset hg2.2.2)
          · exact .of_mem (hgEq.subset hg1.1)
          · exact .of_mem (hgEq.subset hg1.2.1)
          · exact .of_mem (hgEq.subset hg1.2.2)
          · exact hq12
          · exact hq21
        obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [p1.1, q1.1, q2.1, g1, g2] [(gI, true)] hπ₂ hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have egI := NandGate.eval_eq (g := gI) (y₁ := (g2, true)) (y₂ := q2.negate)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (by simpa [hnn, Std.Sat.Literal.negate] using
                hτ [(gI, false), (g2, false), q2] (by simp [Γ]))
            have eg2 := NandGate.eval_eq (g := g2) (y₁ := (g1, true)) (y₂ := (g1, true))
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
            have eg1 := NandGate.eval_eq (g := g1) (y₁ := p1) (y₂ := q1)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
            have h12' := hτ [q1.negate, q2] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_pos, eval_lit_negate] at egI eg2 eg1 h12' ⊢
            rw [egI, eg2, eg1]
            cases hp1 : Literal.eval τ p1 <;> cases hq1 : Literal.eval τ q1 <;>
              cases hq2 : Literal.eval τ q2 <;> simp_all
        refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
        simp only [propSize_imp, propSize_and, List.length_cons, List.length_nil]; omega
  · intro P Q e he
    cases he with
    | @imp _ _ p1 lQ gI1 hP1 hQAnd hgI1 _ _ =>
      cases hQAnd with
      | @imp _ _ q1 lA gI2 hQ1 hA hgI2 _ _ =>
        cases hA with
        | @and _ _ p2 q2 g1 g2 hP2 hQ2 hg1 hg2 _ _ _ _ =>
          obtain ⟨π₂, hgP, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
          have hπ₂ := hgP.varsInPrefix hπ₁
          obtain ⟨π₃, hgQ, hq12, hq21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₂
            (hQ1.mono (DQBFPrefix.Extends.refl _) hgP.subset)
            (hQ2.mono (DQBFPrefix.Extends.refl _) hgP.subset)
          have hπ₃ := hgQ.varsInPrefix hπ₂
          have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgP.subset hgQ.subset
          obtain ⟨π₄, hgN1, ha1, ha2, ha3⟩ := nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₃
            (hg1.mono hsub13) (hp21.mono hgQ.subset (fun _ x => x))
            (hp12.mono hgQ.subset (fun _ x => x)) hq21 hq12
          have hπ₄ := hgN1.varsInPrefix hπ₃
          have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgN1.subset
          let Γ : List (Clause ℕ) := [
            [(gI1, true), p1], [(gI1, true), (gI2, false)], [(gI1, false), p1.negate, (gI2, true)],
            [(gI2, true), q1], [(gI2, true), (g2, false)], [(gI2, false), q1.negate, (g2, true)],
            [(g2, true), (g1, true)], [(g2, false), (g1, false), (g1, false)],
            [(g1, true), p1], [(g1, true), q1], [(g1, false), p1.negate, q1.negate]]
          have hΓ : ∀ D ∈ Γ, ImpliesIn π₄ D := fun D hD => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact .of_mem (hsub14 hgI1.1)
            · exact .of_mem (hsub14 hgI1.2.1)
            · exact .of_mem (hsub14 hgI1.2.2)
            · exact .of_mem (hsub14 hgI2.1)
            · exact .of_mem (hsub14 hgI2.2.1)
            · exact .of_mem (hsub14 hgI2.2.2)
            · exact .of_mem (hsub14 hg2.1)
            · exact .of_mem (hsub14 hg2.2.2)
            · exact ha1
            · exact ha2
            · exact ha3
          obtain ⟨π₅, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
            [p1.1, q1.1, g1, g2, gI2] [(gI1, true)] hπ₄ hΓ
            (fun D hD k hk => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
              rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
            fun τ hτ => by
              have egI1 := NandGate.eval_eq (g := gI1) (y₁ := p1) (y₂ := (gI2, false))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have egI2 := NandGate.eval_eq (g := gI2) (y₁ := q1) (y₂ := (g2, false))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have eg2 := NandGate.eval_eq (g := g2) (y₁ := (g1, true)) (y₂ := (g1, true))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have eg1 := NandGate.eval_eq (g := g1) (y₁ := p1) (y₂ := q1)
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                eval_lit_pos, eval_lit_neg] at egI1 egI2 eg2 eg1 ⊢
              rw [egI1, egI2, eg2, eg1]
              cases Literal.eval τ p1 <;> cases Literal.eval τ q1 <;> simp
          refine ⟨π₅, (((hgP.trans hgQ).trans hgN1).trans hgR).mono ?_, hfin⟩
          simp only [propSize_imp, propSize_and, List.length_cons, List.length_nil]; omega

private theorem impliesIn_of_fregeAx_or {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ : ℕ → ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars) :
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp P (.or P Q)) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp P (.or P Q)) + 256) ∧ ImpliesIn π₂ [e]) ∧
    (∀ P Q e, NandEnc pfx1 π₁ f ρ (.imp Q (.or P Q)) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp Q (.or P Q)) + 256) ∧ ImpliesIn π₂ [e]) ∧
    (∀ P Q R e, NandEnc pfx1 π₁ f ρ (.imp (.imp P R) (.imp (.imp Q R) (.imp (.or P Q) R))) e →
      ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
          (256 * propSize (.imp (.imp P R) (.imp (.imp Q R) (.imp (.or P Q) R))) + 256) ∧
        ImpliesIn π₂ [e]) := by
  have hnn : ∀ y : Literal ℕ, y.negate.negate = y := fun ⟨v, b⟩ => by cases b <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro P Q e he
    cases he with
    | @imp _ _ p1 lO gI hP1 hO hgI _ _ =>
      cases hO with
      | @or _ _ p2 q1 gO hP2 hQ hgO _ _ =>
        obtain ⟨π₂, hgEq, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
        have hπ₂ := hgEq.varsInPrefix hπ₁
        let Γ : List (Clause ℕ) := [
          [(gI, true), p1], [(gI, true), (gO, false)], [(gI, false), p1.negate, (gO, true)],
          [(gO, true), p2.negate], [(gO, true), q1.negate], [(gO, false), p2, q1],
          [p1.negate, p2], [p2.negate, p1]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .of_mem (hgEq.subset hgI.1)
          · exact .of_mem (hgEq.subset hgI.2.1)
          · exact .of_mem (hgEq.subset hgI.2.2)
          · exact .of_mem (hgEq.subset hgO.1)
          · exact .of_mem (hgEq.subset hgO.2.1)
          · simpa [hnn] using ImpliesIn.of_mem (hgEq.subset hgO.2.2)
          · exact hp12
          · exact hp21
        obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [p1.1, p2.1, q1.1, gO] [(gI, true)] hπ₂ hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have egI := NandGate.eval_eq (g := gI) (y₁ := p1) (y₂ := (gO, false))
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
            have egO := NandGate.eval_eq (g := gO) (y₁ := p2.negate) (y₂ := q1.negate)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (by simpa [hnn] using hτ [(gO, false), p2, q1] (by simp [Γ]))
            have h12' := hτ [p1.negate, p2] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_pos, eval_lit_neg, eval_lit_negate] at egI egO h12' ⊢
            rw [egI, egO]
            cases hp1 : Literal.eval τ p1 <;> cases hp2 : Literal.eval τ p2 <;>
              cases hq1 : Literal.eval τ q1 <;> simp_all
        refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
        simp only [propSize_imp, propSize_or, List.length_cons, List.length_nil]; omega
  · intro P Q e he
    cases he with
    | @imp _ _ q1 lO gI hQ1 hO hgI _ _ =>
      cases hO with
      | @or _ _ p1 q2 gO hP hQ2 hgO _ _ =>
        obtain ⟨π₂, hgEq, hq12, hq21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hQ1 hQ2
        have hπ₂ := hgEq.varsInPrefix hπ₁
        let Γ : List (Clause ℕ) := [
          [(gI, true), q1], [(gI, true), (gO, false)], [(gI, false), q1.negate, (gO, true)],
          [(gO, true), p1.negate], [(gO, true), q2.negate], [(gO, false), p1, q2],
          [q1.negate, q2], [q2.negate, q1]]
        have hΓ : ∀ D ∈ Γ, ImpliesIn π₂ D := fun D hD => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
          rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .of_mem (hgEq.subset hgI.1)
          · exact .of_mem (hgEq.subset hgI.2.1)
          · exact .of_mem (hgEq.subset hgI.2.2)
          · exact .of_mem (hgEq.subset hgO.1)
          · exact .of_mem (hgEq.subset hgO.2.1)
          · simpa [hnn] using ImpliesIn.of_mem (hgEq.subset hgO.2.2)
          · exact hq12
          · exact hq21
        obtain ⟨π₃, hgR, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
          [p1.1, q1.1, q2.1, gO] [(gI, true)] hπ₂ hΓ
          (fun D hD k hk => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
              rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
          fun τ hτ => by
            have egI := NandGate.eval_eq (g := gI) (y₁ := q1) (y₂ := (gO, false))
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
            have egO := NandGate.eval_eq (g := gO) (y₁ := p1.negate) (y₂ := q2.negate)
              (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
              (by simpa [hnn] using hτ [(gO, false), p1, q2] (by simp [Γ]))
            have h12' := hτ [q1.negate, q2] (by simp [Γ])
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
              eval_lit_pos, eval_lit_neg, eval_lit_negate] at egI egO h12' ⊢
            rw [egI, egO]
            cases hp1 : Literal.eval τ p1 <;> cases hq1 : Literal.eval τ q1 <;>
              cases hq2 : Literal.eval τ q2 <;> simp_all
        refine ⟨π₃, (hgEq.trans hgR).mono ?_, hfin⟩
        simp only [propSize_imp, propSize_or, List.length_cons, List.length_nil]; omega
  · intro P Q R e he
    cases he with
    | @imp _ _ lPR l2 gE hPR h2 hgE _ _ =>
      cases hPR with
      | @imp _ _ p1 r1 gPR hP1 hR1 hgPR _ _ =>
        cases h2 with
        | @imp _ _ lQR lO g2 hQR hO hg2 _ _ =>
          cases hQR with
          | @imp _ _ q1 r2 gQR hQ1 hR2 hgQR _ _ =>
            cases hO with
            | @imp _ _ lPQ r3 gO hPQ hR3 hgO _ _ =>
              cases hPQ with
              | @or _ _ p2 q2 gPQ hP2 hQ2 hgPQ _ _ =>
                obtain ⟨π₂, hgP, hp12, hp21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₁ hP1 hP2
                have hπ₂ := hgP.varsInPrefix hπ₁
                obtain ⟨π₃, hgQ, hq12, hq21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₂
                  (hQ1.mono (DQBFPrefix.Extends.refl _) hgP.subset)
                  (hQ2.mono (DQBFPrefix.Extends.refl _) hgP.subset)
                have hπ₃ := hgQ.varsInPrefix hπ₂
                have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgP.subset hgQ.subset
                obtain ⟨π₄, hgR12, hr12, hr21⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₃
                  (hR1.mono (DQBFPrefix.Extends.refl _) hsub13)
                  (hR2.mono (DQBFPrefix.Extends.refl _) hsub13)
                have hπ₄ := hgR12.varsInPrefix hπ₃
                have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgR12.subset
                obtain ⟨π₅, hgR13, hr13, hr31⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₄
                  (hR1.mono (DQBFPrefix.Extends.refl _) hsub14)
                  (hR3.mono (DQBFPrefix.Extends.refl _) hsub14)
                have hπ₅ := hgR13.varsInPrefix hπ₄
                have hsub15 : π₁ ⊆ π₅ := List.Subset.trans hsub14 hgR13.subset
                have hr21n : ImpliesIn π₅ [r2.negate.negate, r1.negate] := by
                  rw [hnn]; exact hr12.mono hgR13.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                have hr12n : ImpliesIn π₅ [r1.negate.negate, r2.negate] := by
                  rw [hnn]; exact hr21.mono hgR13.subset fun k hk => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                obtain ⟨π₆, hgNQR, hqr1, hqr2, hqr3⟩ :=
                  nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₅ (hgQR.mono hsub15)
                    (Or.inl ⟨q1.negate, List.mem_cons_self,
                      List.mem_cons_of_mem _ (by rw [hnn]; exact List.mem_cons_self)⟩)
                    (Or.inl ⟨q1.negate, List.mem_cons_self,
                      List.mem_cons_of_mem _ (by rw [hnn]; exact List.mem_cons_self)⟩)
                    hr21n hr12n
                have hπ₆ := hgNQR.varsInPrefix hπ₅
                have hsub16 : π₁ ⊆ π₆ := List.Subset.trans hsub15 hgNQR.subset
                have hp21n : ImpliesIn π₆ [p2.negate.negate, p1.negate] := by
                  rw [hnn]; exact hp12.mono
                    (List.Subset.trans (List.Subset.trans
                      (List.Subset.trans hgQ.subset hgR12.subset) hgR13.subset) hgNQR.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                have hp12n : ImpliesIn π₆ [p1.negate.negate, p2.negate] := by
                  rw [hnn]; exact hp21.mono
                    (List.Subset.trans (List.Subset.trans
                      (List.Subset.trans hgQ.subset hgR12.subset) hgR13.subset) hgNQR.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                have hq21n : ImpliesIn π₆ [q2.negate.negate, q1.negate] := by
                  rw [hnn]; exact hq12.mono
                    (List.Subset.trans (List.Subset.trans hgR12.subset hgR13.subset) hgNQR.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                have hq12n : ImpliesIn π₆ [q1.negate.negate, q2.negate] := by
                  rw [hnn]; exact hq21.mono
                    (List.Subset.trans (List.Subset.trans hgR12.subset hgR13.subset) hgNQR.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                obtain ⟨π₇, hgNPQ, hpq1, hpq2, hpq3⟩ :=
                  nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₆ (hgPQ.mono hsub16)
                    hp21n hp12n hq21n hq12n
                have hπ₇ := hgNPQ.varsInPrefix hπ₆
                have hsub17 : π₁ ⊆ π₇ := List.Subset.trans hsub16 hgNPQ.subset
                have hr31n : ImpliesIn π₇ [r3.negate.negate, r1.negate] := by
                  rw [hnn]; exact hr13.mono (List.Subset.trans hgNQR.subset hgNPQ.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                have hr13n : ImpliesIn π₇ [r1.negate.negate, r3.negate] := by
                  rw [hnn]; exact hr31.mono (List.Subset.trans hgNQR.subset hgNPQ.subset)
                    fun k hk => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
                obtain ⟨π₈, hgNO, ho1, ho2, ho3⟩ :=
                  nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₇ (hgO.mono hsub17)
                    (Or.inl ⟨(gPQ, false), List.mem_cons_self,
                      List.mem_cons_of_mem _ List.mem_cons_self⟩)
                    (Or.inl ⟨(gPQ, false), List.mem_cons_self,
                      List.mem_cons_of_mem _ List.mem_cons_self⟩)
                    hr31n hr13n
                have hπ₈ := hgNO.varsInPrefix hπ₇
                have hsub18 : π₁ ⊆ π₈ := List.Subset.trans hsub17 hgNO.subset
                let Γ : List (Clause ℕ) := [
                  [(gE, true), (gPR, true)], [(gE, true), (g2, false)],
                  [(gE, false), (gPR, false), (g2, true)],
                  [(gPR, true), p1], [(gPR, true), r1.negate], [(gPR, false), p1.negate, r1],
                  [(g2, true), (gQR, true)], [(g2, true), (gO, false)],
                  [(g2, false), (gQR, false), (gO, true)],
                  [(gQR, true), q1], [(gQR, true), r1.negate], [(gQR, false), q1.negate, r1],
                  [(gO, true), (gPQ, true)], [(gO, true), r1.negate],
                  [(gO, false), (gPQ, false), r1],
                  [(gPQ, true), p1.negate], [(gPQ, true), q1.negate], [(gPQ, false), p1, q1]]
                have hΓ : ∀ D ∈ Γ, ImpliesIn π₈ D := fun D hD => by
                  simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
                  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact .of_mem (hsub18 hgE.1)
                  · exact .of_mem (hsub18 hgE.2.1)
                  · exact .of_mem (hsub18 hgE.2.2)
                  · exact .of_mem (hsub18 hgPR.1)
                  · exact .of_mem (hsub18 hgPR.2.1)
                  · simpa [hnn] using ImpliesIn.of_mem (hsub18 hgPR.2.2)
                  · exact .of_mem (hsub18 hg2.1)
                  · exact .of_mem (hsub18 hg2.2.1)
                  · exact .of_mem (hsub18 hg2.2.2)
                  · exact hqr1.mono (List.Subset.trans hgNPQ.subset hgNO.subset) (fun _ x => x)
                  · exact hqr2.mono (List.Subset.trans hgNPQ.subset hgNO.subset) (fun _ x => x)
                  · simpa [hnn] using hqr3.mono (List.Subset.trans hgNPQ.subset hgNO.subset)
                      (fun _ x => x)
                  · exact ho1
                  · exact ho2
                  · simpa [hnn, Std.Sat.Literal.negate] using ho3
                  · exact hpq1.mono hgNO.subset (fun _ x => x)
                  · exact hpq2.mono hgNO.subset (fun _ x => x)
                  · simpa [hnn] using hpq3.mono hgNO.subset (fun _ x => x)
                obtain ⟨π₉, hgFin, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
                  [p1.1, q1.1, r1.1, gPR, gQR, gPQ, gO, g2] [(gE, true)] hπ₈ hΓ
                  (fun D hD k hk => by
                    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
                    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                      rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
                  fun τ hτ => by
                    have egE := NandGate.eval_eq (g := gE) (y₁ := (gPR, true)) (y₂ := (g2, false))
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                    have egPR := NandGate.eval_eq (g := gPR) (y₁ := p1) (y₂ := r1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gPR, false), p1.negate, r1] (by simp [Γ]))
                    have eg2 := NandGate.eval_eq (g := g2) (y₁ := (gQR, true)) (y₂ := (gO, false))
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
                    have egQR := NandGate.eval_eq (g := gQR) (y₁ := q1) (y₂ := r1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gQR, false), q1.negate, r1] (by simp [Γ]))
                    have egO := NandGate.eval_eq (g := gO) (y₁ := (gPQ, true)) (y₂ := r1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn, Std.Sat.Literal.negate] using
                        hτ [(gO, false), (gPQ, false), r1] (by simp [Γ]))
                    have egPQ := NandGate.eval_eq (g := gPQ) (y₁ := p1.negate) (y₂ := q1.negate)
                      (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                      (by simpa [hnn] using hτ [(gPQ, false), p1, q1] (by simp [Γ]))
                    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                      eval_lit_pos, eval_lit_neg, eval_lit_negate] at egE egPR eg2 egQR egO egPQ ⊢
                    rw [egE, egPR, eg2, egQR, egO, egPQ]
                    cases Literal.eval τ p1 <;> cases Literal.eval τ q1 <;>
                      cases Literal.eval τ r1 <;> simp
                refine ⟨π₉, (((((((hgP.trans hgQ).trans hgR12).trans hgR13).trans
                  hgNQR).trans hgNPQ).trans hgNO).trans hgFin).mono ?_, hfin⟩
                simp only [propSize_imp, propSize_or, List.length_cons, List.length_nil]; omega

/-- Derive `ImpliesIn π₂ [e]` for any Frege axiom `A` encoded as `NandEnc pfx1 π₁ f ρ A e`,
in at most `256 * propSize A + 256` `IndExt QU-Res` steps. -/
theorem impliesIn_of_fregeAx {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {f : ℕ} {ρ : ℕ → ℕ} {A : Proposition ℕ} {e : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (hax : Frege.IsAxiom A) (he : NandEnc pfx1 π₁ f ρ A e) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (256 * propSize A + 256) ∧
      ImpliesIn π₂ [e] := by
  cases hax with
  | k P Q => exact (impliesIn_of_fregeAx_ksd (pfx0 := pfx0) (φ := φ) hπ₁).1 P Q e he
  | s P Q R => exact (impliesIn_of_fregeAx_ksd (pfx0 := pfx0) (φ := φ) hπ₁).2.1 P Q R e he
  | dne P => exact (impliesIn_of_fregeAx_ksd (pfx0 := pfx0) (φ := φ) hπ₁).2.2 P e he
  | andElimL P Q => exact (impliesIn_of_fregeAx_and (pfx0 := pfx0) (φ := φ) hπ₁).1 P Q e he
  | andElimR P Q => exact (impliesIn_of_fregeAx_and (pfx0 := pfx0) (φ := φ) hπ₁).2.1 P Q e he
  | andIntro P Q => exact (impliesIn_of_fregeAx_and (pfx0 := pfx0) (φ := φ) hπ₁).2.2 P Q e he
  | orIntroL P Q => exact (impliesIn_of_fregeAx_or (pfx0 := pfx0) (φ := φ) hπ₁).1 P Q e he
  | orIntroR P Q => exact (impliesIn_of_fregeAx_or (pfx0 := pfx0) (φ := φ) hπ₁).2.1 P Q e he
  | orElim P Q R => exact (impliesIn_of_fregeAx_or (pfx0 := pfx0) (φ := φ) hπ₁).2.2 P Q R e he

/-- Given `ImpliesIn π₁ [eα.negate, (v', true), eB.negate]` and
`ImpliesIn π₁ [eα.negate, (v', false), eB]` together with a NAND encoding `eForm` of
`.imp (propConj (α.map litToProp)) (propIff (.atom v) B)` (under `ρ'` with `ρ' v = v'`),
derive `ImpliesIn π₂ [eForm]` in at most `128 * propSize B + 16 * α.length + 160` steps. -/
theorem impliesIn_of_indExtFormula {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ}
    {π₁ : List (Clause ℕ)} {f : ℕ} {ρ' : ℕ → ℕ} {α : List (Literal ℕ)} {v : ℕ} {B : Proposition ℕ}
    {eB eForm : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ k ∈ D, k.1 ∈ pfx1.allVars)
    (heB : NandEnc pfx1 π₁ f ρ' B eB)
    (heF : NandEnc pfx1 π₁ f ρ' (.imp (propConj (α.map litToProp)) (propIff (.atom v) B)) eForm)
    (hpos : ImpliesIn π₁ (α.map (fun l => (ρ' l.1, !l.2)) ++ [(ρ' v, true), eB.negate]))
    (hneg : ImpliesIn π₁ (α.map (fun l => (ρ' l.1, !l.2)) ++ [(ρ' v, false), eB])) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂
        (128 * propSize B + 16 * α.length + 160) ∧
      ImpliesIn π₂ [eForm] := by
  have hnn : ∀ y : Literal ℕ, y.negate.negate = y := fun ⟨w, b⟩ => by cases b <;> rfl
  cases heF with
  | @imp _ _ eα lIff gF hα hIff hgF _ _ =>
    cases hIff with
    | @and _ _ lVB lBV g1 g2 hVB hBV hg1 hg2 _ _ _ _ =>
      cases hVB with
      | @imp _ _ lV1 eB1 gVB hV1 hB1 hgVB _ _ =>
        cases hV1
        cases hBV with
        | @imp _ _ eB2 lV2 gBV hB2 hV2 hgBV _ _ =>
          cases hV2
          obtain ⟨π₂, hgC1, hα_pos⟩ := impliesIn_of_propConj (pfx0 := pfx0) (φ := φ) hπ₁ hα hpos
          have hπ₂ := hgC1.varsInPrefix hπ₁
          obtain ⟨π₃, hgC2, hα_neg⟩ := impliesIn_of_propConj (pfx0 := pfx0) (φ := φ) hπ₂
            (hα.mono (DQBFPrefix.Extends.refl _) hgC1.subset)
            (hneg.mono hgC1.subset (fun _ x => x))
          have hπ₃ := hgC2.varsInPrefix hπ₂
          have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgC1.subset hgC2.subset
          obtain ⟨π₄, hgE1, hb1_to, hb1_from⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₃
            (heB.mono (DQBFPrefix.Extends.refl _) hsub13)
            (hB1.mono (DQBFPrefix.Extends.refl _) hsub13)
          have hπ₄ := hgE1.varsInPrefix hπ₃
          have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgE1.subset
          obtain ⟨π₅, hgE2, hb2_to, hb2_from⟩ := nandEnc_equiv (pfx0 := pfx0) (φ := φ) hπ₄
            (heB.mono (DQBFPrefix.Extends.refl _) hsub14)
            (hB2.mono (DQBFPrefix.Extends.refl _) hsub14)
          have hπ₅ := hgE2.varsInPrefix hπ₄
          have hsub15 : π₁ ⊆ π₅ := List.Subset.trans hsub14 hgE2.subset
          -- Normalize `gVB` to `((ρ' v, true), eB.negate)` and `gBV` to `(eB, (ρ' v, false))`.
          have hb1n_a : ImpliesIn π₅ [eB1.negate.negate, eB.negate] := by
            rw [hnn]; exact hb1_to.mono hgE2.subset fun k hk => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
          have hb1n_b : ImpliesIn π₅ [eB.negate.negate, eB1.negate] := by
            rw [hnn]; exact hb1_from.mono hgE2.subset fun k hk => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto
          obtain ⟨π₆, hgNVB, hvb1, hvb2, hvb3⟩ :=
            nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₅ (hgVB.mono hsub15)
              (Or.inl ⟨(ρ' v, false), List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
              (Or.inl ⟨(ρ' v, false), List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
              hb1n_a hb1n_b
          have hπ₆ := hgNVB.varsInPrefix hπ₅
          have hsub16 : π₁ ⊆ π₆ := List.Subset.trans hsub15 hgNVB.subset
          obtain ⟨π₇, hgNBV, hbv1, hbv2, hbv3⟩ :=
            nandGate_subst_inputs (pfx0 := pfx0) (φ := φ) hπ₆ (hgBV.mono hsub16)
              (hb2_from.mono hgNVB.subset (fun _ x => x))
              (hb2_to.mono hgNVB.subset (fun _ x => x))
              (Or.inl ⟨(ρ' v, true), List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
              (Or.inl ⟨(ρ' v, true), List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩)
          have hπ₇ := hgNBV.varsInPrefix hπ₆
          have hsub17 : π₁ ⊆ π₇ := List.Subset.trans hsub16 hgNBV.subset
          let Γ : List (Clause ℕ) := [
            [(gF, true), eα], [(gF, true), (g2, false)], [(gF, false), eα.negate, (g2, true)],
            [(g2, true), (g1, true)], [(g2, false), (g1, false), (g1, false)],
            [(g1, true), (gVB, true)], [(g1, true), (gBV, true)],
            [(g1, false), (gVB, false), (gBV, false)],
            [(gVB, true), (ρ' v, true)], [(gVB, true), eB.negate],
            [(gVB, false), (ρ' v, false), eB],
            [(gBV, true), eB], [(gBV, true), (ρ' v, false)],
            [(gBV, false), eB.negate, (ρ' v, true)],
            [eα.negate, (ρ' v, true), eB.negate], [eα.negate, (ρ' v, false), eB]]
          have hΓ : ∀ D ∈ Γ, ImpliesIn π₇ D := fun D hD => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact .of_mem (hsub17 hgF.1)
            · exact .of_mem (hsub17 hgF.2.1)
            · exact .of_mem (hsub17 hgF.2.2)
            · exact .of_mem (hsub17 hg2.1)
            · exact .of_mem (hsub17 hg2.2.2)
            · exact .of_mem (hsub17 hg1.1)
            · exact .of_mem (hsub17 hg1.2.1)
            · exact .of_mem (hsub17 hg1.2.2)
            · exact hvb1.mono hgNBV.subset (fun _ x => x)
            · exact hvb2.mono hgNBV.subset (fun _ x => x)
            · simpa [hnn] using hvb3.mono hgNBV.subset (fun _ x => x)
            · exact hbv1
            · exact hbv2
            · simpa [hnn] using hbv3
            · exact hα_pos.mono
                (List.Subset.trans (List.Subset.trans (List.Subset.trans
                  (List.Subset.trans hgC2.subset hgE1.subset) hgE2.subset) hgNVB.subset)
                  hgNBV.subset) (fun _ x => x)
            · exact hα_neg.mono
                (List.Subset.trans (List.Subset.trans (List.Subset.trans hgE1.subset hgE2.subset)
                  hgNVB.subset) hgNBV.subset)
                (fun _ x => x)
          obtain ⟨π₈, hgFin, hfin⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ
            [eα.1, ρ' v, eB.1, gVB, gBV, g1, g2] [(gF, true)] hπ₇ hΓ
            (fun D hD k hk => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
              rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
                rcases hk with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate])
            fun τ hτ => by
              have egF := NandGate.eval_eq (g := gF) (y₁ := eα) (y₂ := (g2, false))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have eg2 := NandGate.eval_eq (g := g2) (y₁ := (g1, true)) (y₂ := (g1, true))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have eg1 := NandGate.eval_eq (g := g1) (y₁ := (gVB, true)) (y₂ := (gBV, true))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (hτ _ (by simp [Γ, Std.Sat.Literal.negate]))
              have egVB := NandGate.eval_eq (g := gVB) (y₁ := (ρ' v, true)) (y₂ := eB.negate)
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (by simpa [hnn, Std.Sat.Literal.negate] using
                  hτ [(gVB, false), (ρ' v, false), eB] (by simp [Γ]))
              have egBV := NandGate.eval_eq (g := gBV) (y₁ := eB) (y₂ := (ρ' v, false))
                (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
                (by simpa [hnn, Std.Sat.Literal.negate] using
                  hτ [(gBV, false), eB.negate, (ρ' v, true)] (by simp [Γ]))
              have hp' := hτ [eα.negate, (ρ' v, true), eB.negate] (by simp [Γ])
              have hn' := hτ [eα.negate, (ρ' v, false), eB] (by simp [Γ])
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                eval_lit_pos, eval_lit_neg, eval_lit_negate] at egF eg2 eg1 egVB egBV hp' hn' ⊢
              rw [egF, eg2, eg1, egVB, egBV]
              cases heα : Literal.eval τ eα <;> cases hv' : τ (ρ' v) <;>
                cases heB' : Literal.eval τ eB <;> simp_all
          refine ⟨π₈, ((((((hgC1.trans hgC2).trans hgE1).trans hgE2).trans hgNVB).trans
            hgNBV).trans hgFin).mono ?_, hfin⟩
          simp only [List.length_cons, List.length_nil]; omega

end Papers.arxiv_2505_20069
