module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusaku Nishimiya, Masaya Taniguchi,
   "Non-commutative linear logic fragments with sub-context-free complexity", arXiv:2511.02348
   (v1), https://arxiv.org/abs/2511.02348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02348.Defs

/-!
# Cut Elimination and Reducibility Characterizations

This module formalizes:
- **Theorem 1** (`Cut-Elim`): Cut elimination for the fragments `L(/→)` and `L(/→, \→)`.
- **Lemma 3** (`lem:uni-reducible`): Exact structural reducibility condition for provable sequents
  in `L(/→)` (both for a distinguished primitive type `S_G` and for arbitrary types `τ`).
- **Degree-1 Reducibility**: Structural characterization of provable sequents over `Tp_1(/, \)`
  in `L(/→, \→)` and over `Tp_1(/)` in `L(/→)`, used in Proposition 6 and Corollary 7.
-/

public section

namespace Papers.arxiv_2511_02348

variable {Pr : Type*}

/-! ### Theorem 1: Cut Elimination for `L(/→)` and `L(/→, \→)` -/

/-- Cut admissibility in cut-free `L(/→)` (Theorem 1, `Cut-Elim`):
from cut-free derivations of `Γ, α, Θ → β` and `Δ → α`, there is a cut-free derivation of
`Γ, Δ, Θ → β`. -/
theorem cut_admissible_slashLeft {Γ Δ Θ : List (LambekType Pr)} {α β : LambekType Pr}
    (h₁ : SequentDerives .slashLeft false (Γ ++ [α] ++ Θ) β)
    (h₂ : SequentDerives .slashLeft false Δ α) :
    SequentDerives .slashLeft false (Γ ++ Δ ++ Θ) β := by
  induction h₂ generalizing Γ Θ β with
  | ax _ => exact h₁
  | cut hcut => cases hcut
  | lslashR hr => simp at hr
  | lslashL hr => simp at hr
  | rslashR hr => simp at hr
  | prodR hr => simp at hr
  | prodL hr => simp at hr
  | @rslashL _ Ξ Δ' Θ' α' β' _ h₂a _ _ ih₂ =>
    have hcut' : SequentDerives .slashLeft false ((Γ ++ Δ') ++ [β'] ++ (Θ' ++ Θ)) β := by
      have := ih₂ h₁
      simpa [List.append_assoc] using this
    have hres := SequentDerives.rslashL LambekFragment.slashLeft_rslashL h₂a hcut'
    simpa [List.append_assoc] using hres

/-- **Theorem 1 (`Cut-Elim`, `L(/→)` case)**: Eliminating Cut from `L(/→)` does not change the
set of provable sequents. -/
theorem cut_elim_slashLeft {Γ : List (LambekType Pr)} {α : LambekType Pr} :
    SequentDerives .slashLeft true Γ α ↔ SequentDerives .slashLeft false Γ α := by
  constructor
  · intro h
    induction h with
    | ax _ => exact .ax _
    | cut _ _ _ ih₁ ih₂ => exact cut_admissible_slashLeft ih₁ ih₂
    | lslashR hr => simp at hr
    | lslashL hr => simp at hr
    | rslashR hr => simp at hr
    | rslashL _ _ _ ih₁ ih₂ => exact .rslashL LambekFragment.slashLeft_rslashL ih₁ ih₂
    | prodR hr => simp at hr
    | prodL hr => simp at hr
  · exact SequentDerives.of_cutFree

/-- Cut admissibility in cut-free `L(/→, \→)` (Theorem 1, `Cut-Elim`):
from cut-free derivations of `Γ, α, Θ → β` and `Δ → α`, there is a cut-free derivation of
`Γ, Δ, Θ → β`. -/
theorem cut_admissible_slashBackslashLeft {Γ Δ Θ : List (LambekType Pr)} {α β : LambekType Pr}
    (h₁ : SequentDerives .slashBackslashLeft false (Γ ++ [α] ++ Θ) β)
    (h₂ : SequentDerives .slashBackslashLeft false Δ α) :
    SequentDerives .slashBackslashLeft false (Γ ++ Δ ++ Θ) β := by
  induction h₂ generalizing Γ Θ β with
  | ax _ => exact h₁
  | cut hcut => cases hcut
  | lslashR hr => simp at hr
  | rslashR hr => simp at hr
  | prodR hr => simp at hr
  | prodL hr => simp at hr
  | @lslashL _ Ξ Δ' Θ' α' β' _ h₂a _ _ ih₂ =>
    have hcut' :
        SequentDerives .slashBackslashLeft false ((Γ ++ Δ') ++ [β'] ++ (Θ' ++ Θ)) β := by
      have := ih₂ h₁
      simpa [List.append_assoc] using this
    have hres := SequentDerives.lslashL LambekFragment.slashBackslashLeft_lslashL h₂a hcut'
    simpa [List.append_assoc] using hres
  | @rslashL _ Ξ Δ' Θ' α' β' _ h₂a _ _ ih₂ =>
    have hcut' :
        SequentDerives .slashBackslashLeft false ((Γ ++ Δ') ++ [β'] ++ (Θ' ++ Θ)) β := by
      have := ih₂ h₁
      simpa [List.append_assoc] using this
    have hres := SequentDerives.rslashL LambekFragment.slashBackslashLeft_rslashL h₂a hcut'
    simpa [List.append_assoc] using hres

/-- **Theorem 1 (`Cut-Elim`, `L(/→, \→)` case)**: Eliminating Cut from `L(/→, \→)` does not
change the set of provable sequents. -/
theorem cut_elim_slashBackslashLeft {Γ : List (LambekType Pr)} {α : LambekType Pr} :
    SequentDerives .slashBackslashLeft true Γ α ↔
      SequentDerives .slashBackslashLeft false Γ α := by
  constructor
  · intro h
    induction h with
    | ax _ => exact .ax _
    | cut _ _ _ ih₁ ih₂ => exact cut_admissible_slashBackslashLeft ih₁ ih₂
    | lslashR hr => simp at hr
    | lslashL _ _ _ ih₁ ih₂ =>
      exact .lslashL LambekFragment.slashBackslashLeft_lslashL ih₁ ih₂
    | rslashR hr => simp at hr
    | rslashL _ _ _ ih₁ ih₂ =>
      exact .rslashL LambekFragment.slashBackslashLeft_rslashL ih₁ ih₂
    | prodR hr => simp at hr
    | prodL hr => simp at hr
  · exact SequentDerives.of_cutFree

/-! ### Lemma 3: Reducibility Condition for `L(/→)` -/

private theorem rslashIter_derives_of_forall₂ {τ : LambekType Pr}
    {βs : List (LambekType Pr)} {Δs : List (List (LambekType Pr))}
    (h : List.Forall₂ (fun Δ β => SequentDerives .slashLeft false Δ β) Δs βs) :
    SequentDerives .slashLeft false (τ.rslashIter βs :: Δs.flatten) τ := by
  induction h with
  | nil => simpa using SequentDerives.ax (F := .slashLeft) (withCut := false) τ
  | @cons Δ β Δs' βs' hΔ _ ih =>
    have hstep := SequentDerives.rslashL (Δ := []) (Θ := Δs'.flatten)
      LambekFragment.slashLeft_rslashL hΔ (by simpa using ih)
    simpa [LambekType.rslashIter_cons] using hstep

private theorem replace_in_flatten {P : List (LambekType Pr) → LambekType Pr → Prop}
    {β' γ' : LambekType Pr} {Ξ : List (LambekType Pr)}
    (hstep : ∀ u v β₀, P (u ++ [β'] ++ v) β₀ → P (u ++ [γ'] ++ Ξ ++ v) β₀)
    {Δs : List (List (LambekType Pr))} {βs : List (LambekType Pr)}
    (hf : List.Forall₂ P Δs βs) :
    ∀ {Δ Θ : List (LambekType Pr)}, Δ ++ [β'] ++ Θ = Δs.flatten →
      ∃ Δs', Δ ++ [γ'] ++ Ξ ++ Θ = Δs'.flatten ∧ List.Forall₂ P Δs' βs := by
  induction hf with
  | nil =>
    intro Δ Θ heq
    simp at heq
  | @cons d β Δs' βs' h₁ h₂ ih =>
    intro Δ Θ heq
    simp only [List.flatten_cons, List.append_assoc] at heq
    rcases List.append_eq_append_iff.mp heq with ⟨l, hd, htail⟩ | ⟨l, hΔ, htail⟩
    · cases l with
      | nil =>
        simp only [List.append_nil] at hd
        simp only [List.nil_append] at htail
        obtain ⟨Δs'', hflat, hf''⟩ := ih (Δ := []) (Θ := Θ) (by simpa using htail)
        refine ⟨d :: Δs'', ?_, List.Forall₂.cons h₁ hf''⟩
        subst hd
        simpa [List.append_assoc] using congrArg (d ++ ·) hflat
      | cons x v =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, hΘ⟩
        have h₁' : P (Δ ++ [γ'] ++ Ξ ++ v) β := by
          apply hstep Δ v β
          simpa [hd, List.append_assoc] using h₁
        refine ⟨(Δ ++ [γ'] ++ Ξ ++ v) :: Δs', ?_, List.Forall₂.cons h₁' h₂⟩
        simp only [List.flatten_cons, List.append_assoc]
        simpa [List.append_assoc] using hΘ
    · have htail' : l ++ [β'] ++ Θ = Δs'.flatten := by
        simpa [List.append_assoc] using htail.symm
      obtain ⟨Δs'', hflat, hf''⟩ := ih (Δ := l) (Θ := Θ) htail'
      refine ⟨d :: Δs'', ?_, List.Forall₂.cons h₁ hf''⟩
      rw [hΔ]
      simpa [List.append_assoc] using congrArg (d ++ ·) hflat

private theorem reducibility_slashLeft_cutFree {Γ : List (LambekType Pr)} {τ : LambekType Pr}
    (h : SequentDerives .slashLeft false Γ τ) :
    ∃ (βs : List (LambekType Pr)) (Δs : List (List (LambekType Pr))),
      Γ = τ.rslashIter βs :: Δs.flatten ∧
      List.Forall₂ (fun Δ β => SequentDerives .slashLeft false Δ β) Δs βs := by
  induction h with
  | ax _ => exact ⟨[], [], by simp, List.Forall₂.nil⟩
  | cut hcut => cases hcut
  | lslashR hr => simp at hr
  | lslashL hr => simp at hr
  | rslashR hr => simp at hr
  | prodR hr => simp at hr
  | prodL hr => simp at hr
  | @rslashL _ Ξ Δ Θ α' β' _ h₁ _ _ ih₂ =>
    obtain ⟨βs, Δs, heq, hf⟩ := ih₂
    cases Δ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨α' :: βs, Ξ :: Δs, ?_, List.Forall₂.cons h₁ hf⟩
      simp [LambekType.rslashIter_cons]
    | cons d Δ' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hstep : ∀ u v β₀,
          SequentDerives .slashLeft false (u ++ [β'] ++ v) β₀ →
          SequentDerives .slashLeft false (u ++ [.rslash β' α'] ++ Ξ ++ v) β₀ :=
        fun u v _ hsub => SequentDerives.rslashL LambekFragment.slashLeft_rslashL h₁ hsub
      obtain ⟨Δs', hflat, hf'⟩ := replace_in_flatten hstep hf htail
      refine ⟨βs, Δs', ?_, hf'⟩
      simp only [List.cons_append, List.cons.injEq]
      exact ⟨trivial, by simpa [List.append_assoc] using hflat⟩

/-- **Lemma 3 (`lem:uni-reducible`, general consequent)**: For any sequence `Γ` and any type `τ`,
`L(/→) ⊢ Γ → τ` holds iff `Γ = α :: Δ₁ ++ ⋯ ++ Δₙ` where
`α = (⋯((τ / βₙ) / βₙ₋₁) / ⋯) / β₁` and `L(/→) ⊢ Δ_k → β_k` for all `k`. -/
theorem reducibility_slashLeft_iff {Γ : List (LambekType Pr)} {τ : LambekType Pr} :
    SequentDerives .slashLeft true Γ τ ↔
      ∃ (βs : List (LambekType Pr)) (Δs : List (List (LambekType Pr))),
        Γ = τ.rslashIter βs :: Δs.flatten ∧
        List.Forall₂ (fun Δ β => SequentDerives .slashLeft true Δ β) Δs βs := by
  rw [cut_elim_slashLeft]
  constructor
  · intro h
    obtain ⟨βs, Δs, rfl, hf⟩ := reducibility_slashLeft_cutFree h
    exact ⟨βs, Δs, rfl, hf.imp (fun _ _ hd => cut_elim_slashLeft.mpr hd)⟩
  · rintro ⟨βs, Δs, rfl, hf⟩
    exact rslashIter_derives_of_forall₂ (hf.imp (fun _ _ hd => cut_elim_slashLeft.mp hd))

/-- **Lemma 3 (`lem:uni-reducible`, primitive consequent `S_G`)**: Specialization of
`reducibility_slashLeft_iff` to a primitive type `S : Pr`. -/
theorem reducibility_slashLeft_atom_iff {Γ : List (LambekType Pr)} {S : Pr} :
    SequentDerives .slashLeft true Γ (.atom S) ↔
      ∃ (βs : List (LambekType Pr)) (Δs : List (List (LambekType Pr))),
        Γ = (LambekType.atom S).rslashIter βs :: Δs.flatten ∧
        List.Forall₂ (fun Δ β => SequentDerives .slashLeft true Δ β) Δs βs :=
  reducibility_slashLeft_iff

/-- In `L(/→)`, if every type in `Γ` lies in `Tp(/)` and `L(/→) ⊢ Γ → τ`, then `τ` also lies in
`Tp(/)`. -/
theorem isSlashOnly_of_derives_slashLeft {Γ : List (LambekType Pr)} {τ : LambekType Pr}
    (hΓ : ∀ γ ∈ Γ, γ.IsSlashOnly) (hd : SequentDerives .slashLeft true Γ τ) :
    τ.IsSlashOnly := by
  obtain ⟨βs, Δs, rfl, _⟩ := reducibility_slashLeft_iff.mp hd
  have hhead : (τ.rslashIter βs).IsSlashOnly := hΓ _ (List.mem_cons_self ..)
  exact (LambekType.rslashIter_isSlashOnly_iff.mp hhead).1

/-! ### Degree-1 Reducibility in `L(/→, \→)` and `L(/→)` -/

private theorem reducibility_slashBackslashLeft_tp1_cutFree
    {Γ : List (LambekType Pr)} {τ : LambekType Pr}
    (h : SequentDerives .slashBackslashLeft false Γ τ) :
    ∀ {S : Pr}, τ = .atom S → (∀ γ ∈ Γ, γ.IsTp1SlashBackslash) →
      Γ = [.atom S] ∨
      (∃ (A : Pr) (Δ : List (LambekType Pr)),
        Γ = .rslash (.atom S) (.atom A) :: Δ ∧
        SequentDerives .slashBackslashLeft false Δ (.atom A)) ∨
      (∃ (A : Pr) (Δ : List (LambekType Pr)),
        Γ = Δ ++ [.lslash (.atom A) (.atom S)] ∧
        SequentDerives .slashBackslashLeft false Δ (.atom A)) := by
  induction h with
  | ax _ =>
    intro S hτ _
    subst hτ
    exact Or.inl rfl
  | cut hcut => cases hcut
  | lslashR hr => simp at hr
  | rslashR hr => simp at hr
  | prodR hr => simp at hr
  | prodL hr => simp at hr
  | @rslashL _ Ξ Δ Θ α' β' γ h₁ _ _ ih₂ =>
    intro S hγ htp
    have hslash : (LambekType.rslash β' α').IsTp1SlashBackslash :=
      htp _ (by simp)
    have hdeg : β'.degree + α'.degree + 1 ≤ 1 := by
      simpa using ((LambekType.isTp1SlashBackslash_iff _).mp hslash).2
    obtain ⟨B, rfl⟩ := LambekType.degree_eq_zero_iff.mp (by omega : β'.degree = 0)
    obtain ⟨A, rfl⟩ := LambekType.degree_eq_zero_iff.mp (by omega : α'.degree = 0)
    have htp₂ : ∀ δ ∈ Δ ++ [.atom B] ++ Θ, δ.IsTp1SlashBackslash := by
      intro δ hδ
      simp only [List.mem_append, List.mem_singleton] at hδ
      rcases hδ with (hδ | rfl) | hδ
      · exact htp δ (by simp [hδ])
      · simp
      · exact htp δ (by simp [hδ])
    rcases ih₂ hγ htp₂ with heq | ⟨C, Δ₀, heq, hΔ₀⟩ | ⟨C, Δ₀, heq, hΔ₀⟩
    · have hΔnil : Δ = [] := by
        cases Δ with
        | nil => rfl
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have := congrArg List.length heq.2
          simp at this
      subst hΔnil
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨hBS, hΘnil⟩
      cases hBS
      subst hΘnil
      exact Or.inr (Or.inl ⟨A, Ξ, by simp, h₁⟩)
    · cases Δ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, reduceCtorEq] at heq
        exact False.elim heq.1
      | cons d Δ' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        have hΔ₀' :
            SequentDerives .slashBackslashLeft false (Δ' ++ [.atom B] ++ Θ) (.atom C) := by
          simpa [htail, List.append_assoc] using hΔ₀
        refine Or.inr (Or.inl ⟨C, Δ' ++ [.rslash (.atom B) (.atom A)] ++ Ξ ++ Θ, ?_, ?_⟩)
        · simp [List.append_assoc]
        · exact SequentDerives.rslashL LambekFragment.slashBackslashLeft_rslashL h₁ hΔ₀'
    · cases hΘ : Θ.reverse with
      | nil =>
        have hΘnil : Θ = [] := List.reverse_eq_nil_iff.mp hΘ
        subst hΘnil
        simp only [List.append_nil] at heq
        have hlast := congrArg List.getLast? heq
        simp at hlast
      | cons t ts =>
        have hΘeq : Θ = ts.reverse ++ [t] := by
          have := congrArg List.reverse hΘ
          simpa using this
        rw [hΘeq] at heq ⊢
        have heq' : (Δ ++ [.atom B] ++ ts.reverse) ++ [t] =
            Δ₀ ++ [.lslash (.atom C) (.atom S)] := by
          simpa [List.append_assoc] using heq
        have hinit : Δ ++ [.atom B] ++ ts.reverse = Δ₀ :=
          List.append_inj_left' heq' rfl
        have ht : t = .lslash (.atom C) (.atom S) := by
          have := List.append_inj_right' heq' rfl
          simpa using this
        subst ht
        have hΔ₀' : SequentDerives .slashBackslashLeft false
            (Δ ++ [.atom B] ++ ts.reverse) (.atom C) := by
          simpa [hinit] using hΔ₀
        refine Or.inr (Or.inr ⟨C, Δ ++ [.rslash (.atom B) (.atom A)] ++ Ξ ++ ts.reverse, ?_, ?_⟩)
        · simp [List.append_assoc]
        · exact SequentDerives.rslashL LambekFragment.slashBackslashLeft_rslashL h₁ hΔ₀'
  | @lslashL _ Ξ Δ Θ α' β' γ h₁ _ _ ih₂ =>
    intro S hγ htp
    have hslash : (LambekType.lslash α' β').IsTp1SlashBackslash :=
      htp _ (by simp)
    have hdeg : α'.degree + β'.degree + 1 ≤ 1 := by
      simpa using ((LambekType.isTp1SlashBackslash_iff _).mp hslash).2
    obtain ⟨A, rfl⟩ := LambekType.degree_eq_zero_iff.mp (by omega : α'.degree = 0)
    obtain ⟨B, rfl⟩ := LambekType.degree_eq_zero_iff.mp (by omega : β'.degree = 0)
    have htp₂ : ∀ δ ∈ Δ ++ [.atom B] ++ Θ, δ.IsTp1SlashBackslash := by
      intro δ hδ
      simp only [List.mem_append, List.mem_singleton] at hδ
      rcases hδ with (hδ | rfl) | hδ
      · exact htp δ (by simp [hδ])
      · simp
      · exact htp δ (by simp [hδ])
    rcases ih₂ hγ htp₂ with heq | ⟨C, Δ₀, heq, hΔ₀⟩ | ⟨C, Δ₀, heq, hΔ₀⟩
    · have hΔnil : Δ = [] := by
        cases Δ with
        | nil => rfl
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have := congrArg List.length heq.2
          simp at this
      subst hΔnil
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨hBS, hΘnil⟩
      cases hBS
      subst hΘnil
      exact Or.inr (Or.inr ⟨A, Ξ, by simp, h₁⟩)
    · cases Δ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, reduceCtorEq] at heq
        exact False.elim heq.1
      | cons d Δ' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        have hΔ₀' :
            SequentDerives .slashBackslashLeft false (Δ' ++ [.atom B] ++ Θ) (.atom C) := by
          simpa [htail, List.append_assoc] using hΔ₀
        refine Or.inr (Or.inl ⟨C, Δ' ++ Ξ ++ [.lslash (.atom A) (.atom B)] ++ Θ, ?_, ?_⟩)
        · simp [List.append_assoc]
        · exact SequentDerives.lslashL LambekFragment.slashBackslashLeft_lslashL h₁ hΔ₀'
    · cases hΘ : Θ.reverse with
      | nil =>
        have hΘnil : Θ = [] := List.reverse_eq_nil_iff.mp hΘ
        subst hΘnil
        simp only [List.append_nil] at heq
        have hlast := congrArg List.getLast? heq
        simp at hlast
      | cons t ts =>
        have hΘeq : Θ = ts.reverse ++ [t] := by
          have := congrArg List.reverse hΘ
          simpa using this
        rw [hΘeq] at heq ⊢
        have heq' : (Δ ++ [.atom B] ++ ts.reverse) ++ [t] =
            Δ₀ ++ [.lslash (.atom C) (.atom S)] := by
          simpa [List.append_assoc] using heq
        have hinit : Δ ++ [.atom B] ++ ts.reverse = Δ₀ :=
          List.append_inj_left' heq' rfl
        have ht : t = .lslash (.atom C) (.atom S) := by
          have := List.append_inj_right' heq' rfl
          simpa using this
        subst ht
        have hΔ₀' : SequentDerives .slashBackslashLeft false
            (Δ ++ [.atom B] ++ ts.reverse) (.atom C) := by
          simpa [hinit] using hΔ₀
        refine Or.inr (Or.inr ⟨C, Δ ++ Ξ ++ [.lslash (.atom A) (.atom B)] ++ ts.reverse, ?_, ?_⟩)
        · simp [List.append_assoc]
        · exact SequentDerives.lslashL LambekFragment.slashBackslashLeft_lslashL h₁ hΔ₀'

/-- **Degree-1 Reducibility in `L(/→, \→)`** (Proposition 6 proof, lines 403–406):
for any sequence `Γ` of types in `Tp_1(/, \)`, `L(/→, \→) ⊢ Γ → S` iff `Γ = [S]`, or
`Γ = (S / A) :: Δ` with `L(/→, \→) ⊢ Δ → A`, or `Γ = Δ ++ [A \ S]` with `L(/→, \→) ⊢ Δ → A`. -/
theorem reducibility_slashBackslashLeft_tp1_iff {Γ : List (LambekType Pr)} {S : Pr}
    (hΓ : ∀ γ ∈ Γ, γ.IsTp1SlashBackslash) :
    SequentDerives .slashBackslashLeft true Γ (.atom S) ↔
      Γ = [.atom S] ∨
      (∃ (A : Pr) (Δ : List (LambekType Pr)),
        Γ = .rslash (.atom S) (.atom A) :: Δ ∧
        SequentDerives .slashBackslashLeft true Δ (.atom A)) ∨
      (∃ (A : Pr) (Δ : List (LambekType Pr)),
        Γ = Δ ++ [.lslash (.atom A) (.atom S)] ∧
        SequentDerives .slashBackslashLeft true Δ (.atom A)) := by
  constructor
  · intro hd
    rcases reducibility_slashBackslashLeft_tp1_cutFree
      (cut_elim_slashBackslashLeft.mp hd) rfl hΓ with
      rfl | ⟨A, Δ, rfl, hΔ⟩ | ⟨A, Δ, rfl, hΔ⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨A, Δ, rfl, cut_elim_slashBackslashLeft.mpr hΔ⟩)
    · exact Or.inr (Or.inr ⟨A, Δ, rfl, cut_elim_slashBackslashLeft.mpr hΔ⟩)
  · rintro (rfl | ⟨A, Δ, rfl, hΔ⟩ | ⟨A, Δ, rfl, hΔ⟩)
    · exact .ax (.atom S)
    · have h := SequentDerives.rslashL (F := .slashBackslashLeft) (withCut := true)
        (Δ := []) (Θ := []) LambekFragment.slashBackslashLeft_rslashL hΔ (.ax (.atom S))
      simpa using h
    · have h := SequentDerives.lslashL (F := .slashBackslashLeft) (withCut := true)
        (Δ := []) (Θ := []) LambekFragment.slashBackslashLeft_lslashL hΔ (.ax (.atom S))
      simpa using h

/-- **Degree-1 Reducibility in `L(/→)`** (Corollary 7):
for any sequence `Γ` of types in `Tp_1(/)`, `L(/→) ⊢ Γ → S` iff `Γ = [S]` or
`Γ = (S / A) :: Δ` with `L(/→) ⊢ Δ → A`. -/
theorem reducibility_slashLeft_tp1_iff {Γ : List (LambekType Pr)} {S : Pr}
    (hΓ : ∀ γ ∈ Γ, γ.IsTp1Slash) :
    SequentDerives .slashLeft true Γ (.atom S) ↔
      Γ = [.atom S] ∨
      (∃ (A : Pr) (Δ : List (LambekType Pr)),
        Γ = .rslash (.atom S) (.atom A) :: Δ ∧
        SequentDerives .slashLeft true Δ (.atom A)) := by
  constructor
  · intro hd
    obtain ⟨βs, Δs, rfl, hf⟩ := reducibility_slashLeft_iff.mp hd
    have hhead : ((LambekType.atom S).rslashIter βs).IsTp1Slash :=
      hΓ _ (List.mem_cons_self ..)
    cases βs with
    | nil =>
      cases hf
      exact Or.inl (by simp)
    | cons β βs' =>
      cases βs' with
      | nil =>
        cases hf with
        | cons hΔ hnil =>
          cases hnil
          have hdeg : β.degree = 0 := by
            have := ((LambekType.isTp1Slash_iff _).mp hhead).2
            simp only [LambekType.rslashIter_cons, LambekType.rslashIter_nil,
              LambekType.degree_rslash, LambekType.degree_atom] at this
            omega
          obtain ⟨A, rfl⟩ := LambekType.degree_eq_zero_iff.mp hdeg
          exact Or.inr ⟨A, _, by simp, hΔ⟩
      | cons β' βs'' =>
        exfalso
        have hdeg := ((LambekType.isTp1Slash_iff _).mp hhead).2
        simp only [LambekType.rslashIter_cons, LambekType.degree_rslash] at hdeg
        omega
  · rintro (rfl | ⟨A, Δ, rfl, hΔ⟩)
    · exact .ax (.atom S)
    · have h := SequentDerives.rslashL (F := .slashLeft) (withCut := true)
        (Δ := []) (Θ := []) LambekFragment.slashLeft_rslashL hΔ (.ax (.atom S))
      simpa using h

end Papers.arxiv_2511_02348
