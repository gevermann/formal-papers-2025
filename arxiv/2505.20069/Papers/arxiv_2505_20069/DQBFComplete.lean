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

public import Papers.arxiv_2505_20069.DQBFIRSim

/-!
# Corollary 1 (`mainlncs.tex:812`): Refutational Completeness of `IndExtFrege + ∀red`

This module proves **Corollary 1** (`indExtFrege_complete`, `mainlncs.tex:812`):
`IndExtFrege + ∀red` is refutationally complete for all S-form DQBFs with arbitrary propositional
matrices. Any propositional matrix `φ` over `Π₀.allVars` is converted to an equivalent CNF `ψ` by
enumerating all falsifying assignments, each clause of `ψ` is Frege-derived from `φ`, and the
`DQBF-IR-calc` refutation of `(Π₀, ψ)` is simulated via Theorem 1 (`indExtFrege_psim_dqbfIR`).

## Main results

- `Papers.arxiv_2505_20069.IndExtFregeProof.of_derived_axioms`: composition of an
  `IndExtFrege + ∀red` proof from derived axioms `φ₂ ⊆ L₁`.
- `Papers.arxiv_2505_20069.indExtFrege_complete`: **Corollary 1 (`mainlncs.tex:812`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-- Compose an `IndExtFregeProof pfx0 φ₂ pfx₂ L₂ s₂` on top of an initial derivation
`IndExtFregeProof pfx0 φ₁ pfx0 L₁ s₁` that already contains every `A ∈ φ₂` and stays within
`pfx0`. -/
theorem IndExtFregeProof.of_derived_axioms [DecidableEq V] {pfx0 pfx₂ : DQBFPrefix V}
    {φ₁ φ₂ L₁ L₂ : List (Proposition V)} {s₁ s₂ : ℕ}
    (hφ₁ : VarsInPrefix pfx0 φ₁) (hL₁ : VarsInPrefix pfx0 L₁)
    (hinit : IndExtFregeProof pfx0 φ₁ pfx0 L₁ s₁)
    (hsub : ∀ A ∈ φ₂, A ∈ L₁)
    (h2 : IndExtFregeProof pfx0 φ₂ pfx₂ L₂ s₂) :
    ∃ L', L₂ ⊆ L' ∧ ∃ s', IndExtFregeProof pfx0 φ₁ pfx₂ L' s' := by
  have hrec : ∀ {pfx L s}, IndExtFregeProof pfx0 φ₂ pfx L s →
      ∃ L', L ⊆ L' ∧ L₁ ⊆ L' ∧ (∀ M ∈ L', M ∈ L ∨ M ∈ L₁) ∧
        ∃ s', IndExtFregeProof pfx0 φ₁ pfx L' s' := by
    intro pfx L s hp
    induction hp with
    | nil =>
      exact ⟨L₁, List.nil_subset _, fun _ h => h, fun _ h => Or.inr h, s₁, hinit⟩
    | axiomLine _ hA ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      exact ⟨L', fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hL1' (hsub x hA)
        · exact hsubL hx,
        hL1', fun M hM => (hor M hM).imp (List.mem_cons_of_mem _) id, s', hp'⟩
    | fregeAx _ hax ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      exact ⟨_ :: L', List.cons_subset_cons _ hsubL,
        fun A hA => List.mem_cons_of_mem _ (hL1' hA),
        fun M hM => by
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl List.mem_cons_self
          · exact (hor M hM).imp (List.mem_cons_of_mem _) id,
        s' + 1, hp'.fregeAx hax⟩
    | mp _ h1 h2 ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      exact ⟨_ :: L', List.cons_subset_cons _ hsubL,
        fun A hA => List.mem_cons_of_mem _ (hL1' hA),
        fun M hM => by
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl List.mem_cons_self
          · exact (hor M hM).imp (List.mem_cons_of_mem _) id,
        s' + 1, hp'.mp (hsubL h1) (hsubL h2)⟩
    | @weakenUniv pfx L s u hprev huU huE _ hlu ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      have hu0 : u ∉ pfx0.allVars := fun h => by
        rcases Finset.mem_union.1 ((Finset.union_subset_union hprev.prefix_extends.1
          hprev.prefix_extends.2.1) h) with hU | hE
        · exact huU hU
        · exact huE hE
      exact ⟨L', hsubL, hL1', hor, s' + 1, hp'.weakenUniv huU huE
        (fun M hM hu => hu0 (hφ₁ M hM hu))
        (fun M hM => (hor M hM).elim (hlu M) (fun h1 hu => hu0 (hL₁ M h1 hu)))⟩
    | @weakenExist pfx L s x D hprev hxU hxE hD _ hlx ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      have hx0 : x ∉ pfx0.allVars := fun h => by
        rcases Finset.mem_union.1 ((Finset.union_subset_union hprev.prefix_extends.1
          hprev.prefix_extends.2.1) h) with hU | hE
        · exact hxU hU
        · exact hxE hE
      exact ⟨L', hsubL, hL1', hor, s' + 1, hp'.weakenExist hxU hxE hD
        (fun M hM hx => hx0 (hφ₁ M hM hx))
        (fun M hM => (hor M hM).elim (hlx M) (fun h1 hx => hx0 (hL₁ M h1 hx)))⟩
    | @indExtAnd pfx L s α v Y hprev hvU hvE _ hlv hα hY ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      have hv0 : v ∉ pfx0.allVars := fun h => by
        rcases Finset.mem_union.1 ((Finset.union_subset_union hprev.prefix_extends.1
          hprev.prefix_extends.2.1) h) with hU | hE
        · exact hvU hU
        · exact hvE hE
      exact ⟨_ :: L', List.cons_subset_cons _ hsubL,
        fun A hA => List.mem_cons_of_mem _ (hL1' hA),
        fun M hM => by
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl List.mem_cons_self
          · exact (hor M hM).imp (List.mem_cons_of_mem _) id,
        s' + 1, hp'.indExtAnd hvU hvE
          (fun M hM hv => hv0 (hφ₁ M hM hv))
          (fun M hM => (hor M hM).elim (hlv M) (fun h1 hv => hv0 (hL₁ M h1 hv))) hα hY⟩
    | @indExtOr pfx L s α v Y hprev hvU hvE _ hlv hα hY ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      have hv0 : v ∉ pfx0.allVars := fun h => by
        rcases Finset.mem_union.1 ((Finset.union_subset_union hprev.prefix_extends.1
          hprev.prefix_extends.2.1) h) with hU | hE
        · exact hvU hU
        · exact hvE hE
      exact ⟨_ :: L', List.cons_subset_cons _ hsubL,
        fun A hA => List.mem_cons_of_mem _ (hL1' hA),
        fun M hM => by
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl List.mem_cons_self
          · exact (hor M hM).imp (List.mem_cons_of_mem _) id,
        s' + 1, hp'.indExtOr hvU hvE
          (fun M hM hv => hv0 (hφ₁ M hM hv))
          (fun M hM => (hor M hM).elim (hlv M) (fun h1 hv => hv0 (hL₁ M h1 hv))) hα hY⟩
    | @forallRed pfx L s A u b _ hA hu hnd ih =>
      obtain ⟨L', hsubL, hL1', hor, s', hp'⟩ := ih
      exact ⟨_ :: L', List.cons_subset_cons _ hsubL,
        fun M hM => List.mem_cons_of_mem _ (hL1' hM),
        fun M hM => by
          rcases List.mem_cons.1 hM with rfl | hM
          · exact Or.inl List.mem_cons_self
          · exact (hor M hM).imp (List.mem_cons_of_mem _) id,
        s' + 1, hp'.forallRed (hsubL hA) hu hnd⟩
  obtain ⟨L', hsubL, _, _, s', hp'⟩ := hrec h2
  exact ⟨L', hsubL, s', hp'⟩

private def allTotalClauses : List ℕ → List (Clause ℕ)
  | [] => [[]]
  | v :: vs =>
    (allTotalClauses vs).map ((v, true) :: ·) ++ (allTotalClauses vs).map ((v, false) :: ·)

private theorem mem_allTotalClauses_vars {vs : List ℕ} {C : Clause ℕ}
    (hC : C ∈ allTotalClauses vs) : ∀ l ∈ C, l.1 ∈ vs := by
  induction vs generalizing C with
  | nil => simp only [allTotalClauses, List.mem_singleton] at hC; subst hC; simp
  | cons v vs ih =>
    simp only [allTotalClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C', hC', rfl⟩ | ⟨C', hC', rfl⟩ <;> intro l hl
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hC' l hl)
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hC' l hl)

private theorem mem_allTotalClauses_eval_false {vs : List ℕ} {C : Clause ℕ} {τ : ℕ → Bool}
    (hnd : vs.Nodup) (hC : C ∈ allTotalClauses vs) (heval : C.eval τ = false) :
    ∀ v ∈ vs, τ v = decide ((v, false) ∈ C) := by
  induction vs generalizing C with
  | nil => intro v hv; simp at hv
  | cons w vs ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [allTotalClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C', hC', rfl⟩ | ⟨C', hC', rfl⟩
    · simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval,
        beq_eq_false_iff_ne, ne_eq] at heval
      have hw_not_C' : ∀ b, (w, b) ∉ C' := fun b hb => hw_not (mem_allTotalClauses_vars hC' _ hb)
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · have : τ v = false := by cases h : τ v <;> simp_all
        simp [this, hw_not_C' false]
      · have hne : v ≠ w := fun h => hw_not (h ▸ hv)
        simpa [hne] using ih hnd' hC' heval.2 v hv
    · simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval,
        beq_eq_false_iff_ne, ne_eq] at heval
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · have : τ v = true := by cases h : τ v <;> simp_all
        simp [this]
      · have hne : v ≠ w := fun h => hw_not (h ▸ hv)
        simpa [hne] using ih hnd' hC' heval.2 v hv

private theorem map_neg_mem_allTotalClauses (vs : List ℕ) (τ : ℕ → Bool) :
    vs.map (fun v => (v, !τ v)) ∈ allTotalClauses vs := by
  induction vs with
  | nil => simp [allTotalClauses]
  | cons v vs ih =>
    simp only [List.map_cons, allTotalClauses, List.mem_append, List.mem_map]
    cases h : τ v
    · exact Or.inl ⟨_, ih, by simp⟩
    · exact Or.inr ⟨_, ih, by simp⟩

/-- **Corollary 1 (`mainlncs.tex:812`)**: `IndExtFrege + ∀red` is refutationally complete for
S-form DQBFs with arbitrary propositional matrices. -/
theorem indExtFrege_complete {pfx0 : DQBFPrefix ℕ} {φ : List (Proposition ℕ)}
    (hφ : VarsInPrefix pfx0 φ) (hfalse : ¬ DQBFTrueLines pfx0 φ) :
    IndExtFregeRefutes pfx0 φ := by
  let vs : List ℕ := pfx0.allVars.toList
  have hvs_nd : vs.Nodup := Finset.nodup_toList _
  let falsify (C : Clause ℕ) : ℕ → Bool := fun v => decide ((v, false) ∈ C)
  let ψ : CNF ℕ := (allTotalClauses vs).filter (fun C => !φ.all (fun L => L.eval (falsify C)))
  have hψ_vars : ∀ C ∈ ψ, ∀ l ∈ C, l.1 ∈ pfx0.allVars := fun C hC l hl =>
    Finset.mem_toList.1 (mem_allTotalClauses_vars (List.mem_filter.1 hC).1 l hl)
  have hψ_equiv : ∀ τ : ℕ → Bool,
      (∀ C ∈ ψ, C.eval τ = true) ↔ (∀ L ∈ φ, L.eval τ = true) := by
    intro τ
    constructor
    · intro hC L hL
      let Cτ : Clause ℕ := vs.map (fun v => (v, !τ v))
      have hCτ_mem : Cτ ∈ allTotalClauses vs := map_neg_mem_allTotalClauses vs τ
      have hCτ_eval : Cτ.eval τ = false := by
        simp only [Cτ, Clause.eval, List.any_map, List.any_eq_false, Function.comp_def,
          Literal.eval]
        intro v _
        cases τ v <;> simp
      have hnotψ : Cτ ∉ ψ := fun hm => by have := hC Cτ hm; simp [hCτ_eval] at this
      have hall : φ.all (fun M => M.eval (falsify Cτ)) = true := by
        by_contra h
        have hf : φ.all (fun M => M.eval (falsify Cτ)) = false := by
          cases h' : φ.all (fun M => M.eval (falsify Cτ)) <;> simp_all
        exact hnotψ (List.mem_filter.2 ⟨hCτ_mem, by simp [hf]⟩)
      have hagree := mem_allTotalClauses_eval_false hvs_nd hCτ_mem hCτ_eval
      rw [prop_eval_congr fun v hv => hagree v (Finset.mem_toList.2 (hφ L hL hv))]
      exact List.all_eq_true.1 hall L hL
    · intro hL C hC
      obtain ⟨hC_all, hC_fail⟩ := List.mem_filter.1 hC
      cases hev : C.eval τ with
      | true => rfl
      | false =>
        have hagree := mem_allTotalClauses_eval_false hvs_nd hC_all hev
        have hall : φ.all (fun M => M.eval (falsify C)) = true :=
          List.all_eq_true.2 fun M hM => by
            rw [← prop_eval_congr fun v hv => hagree v (Finset.mem_toList.2 (hφ M hM hv))]
            exact hL M hM
        simp [hall] at hC_fail
  have hψ_false : ¬ DQBFTrueCNF pfx0 ψ := by
    rintro ⟨σ, hval, hsat⟩
    exact hfalse ⟨σ, hval, fun α L hL =>
      (hψ_equiv _).1 (fun C hC => (CNF.eval_eq_true_iff _ _).1 (hsat α) C hC) L hL⟩
  obtain ⟨π, hπ_proof, hπ_nil⟩ := dqbfIR_complete hψ_false
  obtain ⟨_, _, hsim⟩ := indExtFrege_psim_dqbfIR
  obtain ⟨pfx₂, L₂, s₂, _, hproof₂, hbot₂, _⟩ := hsim hψ_vars hπ_proof hπ_nil
  -- Derive all axioms of `φ`, then derive every `clauseToProp C` (`C ∈ ψ`) via Frege completeness.
  have hemit : ∀ Δ : List (Proposition ℕ), (∀ A ∈ Δ, A ∈ φ) →
      ∃ L₀ s₀ M₀, IndExtGrows pfx0 φ pfx0 [] pfx0 L₀ s₀ M₀ ∧ ∀ A ∈ Δ, A ∈ L₀ := by
    intro Δ
    induction Δ with
    | nil =>
      intro _
      exact ⟨[], 0, 0, IndExtGrows.refl, fun _ h => absurd h List.not_mem_nil⟩
    | cons A rest ih =>
      intro hsub
      obtain ⟨L₀, s₀, M₀, hg₀, hmem₀⟩ := ih fun B hB => hsub B (List.mem_cons_of_mem _ hB)
      have hAφ : A ∈ φ := hsub A List.mem_cons_self
      have hg₁ := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ) (pfx1 := pfx0) (L₁ := L₀)
        hAφ (hφ A hAφ)
      refine ⟨A :: L₀, s₀ + 1, max M₀ (propSize A), hg₀.trans hg₁, fun B hB => ?_⟩
      rcases List.mem_cons.1 hB with rfl | hB
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem₀ B hB)
  obtain ⟨L₀, s₀, M₀, hg₀, hφL₀⟩ := hemit φ (fun _ h => h)
  have hderive_ψ : ∀ ψ' : List (Clause ℕ), (∀ C ∈ ψ', C ∈ ψ) →
      ∃ L₁ s₁ M₁, IndExtGrows pfx0 φ pfx0 L₀ pfx0 L₁ s₁ M₁ ∧
        ∀ C ∈ ψ', clauseToProp C ∈ L₁ := by
    intro ψ'
    induction ψ' with
    | nil =>
      intro _
      exact ⟨L₀, 0, 0, IndExtGrows.refl, fun _ h => absurd h List.not_mem_nil⟩
    | cons C rest ih =>
      intro hsub
      obtain ⟨L₁, s₁, M₁, hg₁, hmem₁⟩ := ih fun D hD => hsub D (List.mem_cons_of_mem _ hD)
      have hCψ : C ∈ ψ := hsub C List.mem_cons_self
      obtain ⟨M, hMproof, hCM⟩ := frege_implicational_complete (Γ := φ) (A := clauseToProp C)
        fun τ hτ => by
          rw [eval_clauseToProp]
          exact (hψ_equiv τ).2 hτ C hCψ
      have hle_sum : ∀ {xs : List ℕ} {a : ℕ}, a ∈ xs → a ≤ xs.sum := by
        intro xs a ha
        induction xs with
        | nil => simp at ha
        | cons x rest ihs =>
          simp only [List.sum_cons]
          rcases List.mem_cons.1 ha with rfl | ha'
          · omega
          · have := ihs ha'; omega
      have hFB : FregeBounded φ (clauseToProp C) M.length (M.map propSize).sum :=
        ⟨M, hMproof, hCM, le_rfl, fun B hB => hle_sum (List.mem_map_of_mem hB)⟩
      have hCv : propVars (clauseToProp C) ⊆ pfx0.allVars := fun v hv => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
        exact hψ_vars C hCψ l hl
      obtain ⟨L₂', hg₂, hCin⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ) (pfx1 := pfx0) (L₁ := L₁)
        (fun A hA => hg₁.subset (hφL₀ A hA)) hφ hCv hFB
      refine ⟨L₂', _, _, hg₁.trans hg₂, fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD
      · exact hCin
      · exact hg₂.subset (hmem₁ D hD)
  obtain ⟨L₁, s₁, M₁, hg₁, hψL₁⟩ := hderive_ψ ψ (fun _ h => h)
  have hg_all := hg₀.trans hg₁
  obtain ⟨s_init, _, hinit, _⟩ := hg_all.toProof
  have hL₁_vars : VarsInPrefix pfx0 L₁ :=
    hg_all.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  have hsub_ψ : ∀ A ∈ ψ.map clauseToProp, A ∈ L₁ := fun A hA => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    exact hψL₁ C hC
  obtain ⟨L', hsubL', s', hproof'⟩ :=
    IndExtFregeProof.of_derived_axioms hφ hL₁_vars hinit hsub_ψ hproof₂
  exact ⟨pfx₂, L', s', hproof', hsubL' hbot₂⟩

end Papers.arxiv_2505_20069
