module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.Axioms

/-!
# Hyperintensional Intention: Deduction Theorem, Compactness, and Lindenbaum's Lemma

This module formalizes monotonicity of local derivability, empty-premise characterization, the
Deduction Theorem, finite list and finset syntactic compactness, consistency lemmas, closure
properties of maximally $\mathsf{Log}$-consistent sets (Appendix B Lemma 4,
`\label{lem:prop.mcs:Log}`), and Lindenbaum's Extension Lemma (Appendix B Lemma 5,
`\label{lem:lindenbaum}`) for the Hilbert system $\mathsf{Log}$ in Daniil Khaitovich and
Aybüke Özgün, *"Hyperintensional Intention"* (`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64).
-/

public section

namespace Papers.arxiv_2511_22371

universe u

variable {Atom : Type u} [LinearOrder Atom]

section DeductionAndCompactness

/-! ### Monotonicity and the Deduction Theorem -/

/-- Monotonicity of local derivability $\Gamma \vdash \varphi$ under premise inclusion. -/
theorem LogProves.mono {Γ Δ : Set (IntFormula Atom)} {φ : IntFormula Atom}
    (h : LogProves Γ φ) (hsub : Γ ⊆ Δ) : LogProves Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | thm hthm => exact .thm hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Derivability from empty assumptions coincides with theoremhood in $\mathsf{Log}$:
$\emptyset \vdash \varphi \iff \vdash \varphi$. -/
theorem logProves_empty_iff {φ : IntFormula Atom} :
    LogProves (∅ : Set (IntFormula Atom)) φ ↔ LogTheorem φ := by
  refine ⟨fun h ↦ ?_, LogProves.thm⟩
  induction h with
  | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
  | thm hthm => exact hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction Theorem for $\mathsf{Log}$:
$\Gamma \vdash \varphi \to \psi \iff \Gamma \cup \{\varphi\} \vdash \psi$. -/
theorem logProves_imp_iff {Γ : Set (IntFormula Atom)} {φ ψ : IntFormula Atom} :
    LogProves Γ (φ.imp ψ) ↔ LogProves (insert φ Γ) ψ := by
  refine ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), fun h ↦ ?_⟩
  let φ₀ := φ
  induction h with
  | hyp hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact .thm (LogTheorem.imp_self φ₀)
    · exact .mp (.thm (LogTheorem.imp_k _ φ₀)) (.hyp hΓ)
  | thm hthm => exact .mp (.thm (LogTheorem.imp_k _ φ₀)) (.thm hthm)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (LogTheorem.imp_s φ₀ _ _)) ih₁) ih₂

/-! ### Finite-List and Finite-Set Syntactic Compactness -/

/-- Finite-list conjunction introduction for local derivability: if $\Gamma \vdash \psi$ for every
$\psi \in L$, then $\Gamma \vdash \bigwedge L$. -/
theorem LogProves.conjList_of_forall_mem {Γ : Set (IntFormula Atom)}
    {L : List (IntFormula Atom)} (h : ∀ ψ ∈ L, LogProves Γ ψ) :
    LogProves Γ (IntFormula.conjList L) := by
  match L with
  | [] => exact .thm (.cpl fun _ ↦ rfl)
  | [ψ] => exact h ψ List.mem_cons_self
  | ψ :: χ :: L' =>
    have hand : LogTheorem (ψ.imp ((IntFormula.conjList (χ :: L')).imp
        (ψ.and (IntFormula.conjList (χ :: L'))))) :=
      .cpl fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
        cases ψ.evalBool v <;> cases (IntFormula.conjList (χ :: L')).evalBool v <;> rfl
    exact .mp (.mp (.thm hand) (h ψ List.mem_cons_self))
      (LogProves.conjList_of_forall_mem fun θ hθ ↦ h θ (List.mem_cons_of_mem ψ hθ))

private theorem logProves_imp_of_list {L₁ L₂ : List (IntFormula Atom)} {χ φ : IntFormula Atom}
    (h₁ : LogTheorem ((IntFormula.conjList L₁).imp (χ.imp φ)))
    (h₂ : LogTheorem ((IntFormula.conjList L₂).imp χ)) :
    LogTheorem ((IntFormula.conjList (L₁ ++ L₂)).imp φ) := by
  have h₁' := LogTheorem.imp_trans
    (LogTheorem.conjList_imp_conjList_of_subset fun θ hθ ↦ List.mem_append_left L₂ hθ) h₁
  have h₂' := LogTheorem.imp_trans
    (LogTheorem.conjList_imp_conjList_of_subset fun θ hθ ↦ List.mem_append_right L₁ hθ) h₂
  exact .mp (.mp (LogTheorem.imp_s (IntFormula.conjList (L₁ ++ L₂)) χ φ) h₁') h₂'

/-- Finite-list syntactic compactness of $\mathsf{Log}$: $\Gamma \vdash \varphi$ iff there exists
a finite list $L$ of formulas in $\Gamma$ such that $\vdash \bigwedge L \to \varphi$. -/
theorem logProves_iff_exists_list {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    LogProves Γ φ ↔
      ∃ L : List (IntFormula Atom),
        (∀ ψ ∈ L, ψ ∈ Γ) ∧ LogTheorem ((IntFormula.conjList L).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hL, hthm⟩ ↦
    .mp (.thm hthm) (LogProves.conjList_of_forall_mem fun ψ hψ ↦ .hyp (hL ψ hψ))⟩
  induction h with
  | hyp hmem =>
    exact ⟨[_], fun ψ hψ ↦ by rw [List.mem_singleton.mp hψ]; exact hmem, LogTheorem.imp_self _⟩
  | thm hthm =>
    exact ⟨[], fun _ hψ ↦ False.elim (List.not_mem_nil hψ),
      .mp (LogTheorem.imp_k _ .top) hthm⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hL₁, h₁⟩
    rcases ih₂ with ⟨L₂, hL₂, h₂⟩
    exact ⟨L₁ ++ L₂, fun θ hθ ↦ (List.mem_append.mp hθ).elim (hL₁ θ) (hL₂ θ),
      logProves_imp_of_list h₁ h₂⟩

/-- Finite-set syntactic compactness of $\mathsf{Log}$: $\Gamma \vdash \varphi$ iff
$\Delta \vdash \varphi$ for some finite subset $\Delta \subseteq \Gamma$. -/
theorem logProves_iff_exists_finset {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    LogProves Γ φ ↔
      ∃ Δ : Finset (IntFormula Atom),
        (↑Δ : Set (IntFormula Atom)) ⊆ Γ ∧ LogProves (↑Δ : Set (IntFormula Atom)) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Δ, hsub, hΔ⟩ ↦ hΔ.mono hsub⟩
  obtain ⟨L, hL, hthm⟩ := logProves_iff_exists_list.mp h
  refine ⟨L.toFinset, fun ψ hψ ↦ hL ψ (List.mem_toFinset.mp hψ), ?_⟩
  exact .mp (.thm hthm) (LogProves.conjList_of_forall_mem fun ψ hψ ↦
    .hyp (Finset.mem_coe.mpr (List.mem_toFinset.mpr hψ)))

end DeductionAndCompactness

section ConsistencyAndMCS

/-! ### $\mathsf{Log}$-Consistency and Maximally $\mathsf{Log}$-Consistent Sets -/

/-- Definitional unfolding of `IsLogConsistent`. -/
theorem isLogConsistent_def (Γ : Set (IntFormula Atom)) :
    IsLogConsistent Γ = ¬ LogProves Γ .bot := rfl

/-- Characterization of $\mathsf{Log}$-consistency as underivability of $\bot$. -/
@[simp, grind =] theorem isLogConsistent_iff {Γ : Set (IntFormula Atom)} :
    IsLogConsistent Γ ↔ ¬ LogProves Γ .bot := Iff.rfl

/-- Every subset of a $\mathsf{Log}$-consistent set is $\mathsf{Log}$-consistent. -/
theorem IsLogConsistent.subset {Γ Δ : Set (IntFormula Atom)} (hΔ : IsLogConsistent Δ)
    (hsub : Γ ⊆ Δ) : IsLogConsistent Γ :=
  fun hΓ ↦ hΔ (hΓ.mono hsub)

/-- The empty premise set is $\mathsf{Log}$-consistent, witnessed by a one-world model over the
complete-lattice problem set `Set Atom`. -/
theorem isLogConsistent_empty : IsLogConsistent (∅ : Set (IntFormula Atom)) := by
  intro hbot
  have hthm : LogTheorem (.bot : IntFormula Atom) := logProves_empty_iff.mp hbot
  have hsat := hthm.sound_model (W := PUnit) (P := Set Atom)
    (R := (Set.univ : SetRel PUnit PUnit)) (fun _ ↦ ⟨(), trivial⟩)
    (fun _ ↦ ⊤) (fun _ ↦ ∅) (fun _ ↦ ∅) ()
  exact hsat trivial

private theorem logProves_neg_imp_bot_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    LogProves Γ (φ.neg.imp .bot) ↔ LogProves Γ φ := by
  have h1 : LogTheorem ((φ.neg.imp .bot).imp φ) := .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg, IntFormula.evalBool_bot]
    cases φ.evalBool v <;> rfl
  have h2 : LogTheorem (φ.imp (φ.neg.imp .bot)) := .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg, IntFormula.evalBool_bot]
    cases φ.evalBool v <;> rfl
  exact ⟨fun h ↦ .mp (.thm h1) h, fun h ↦ .mp (.thm h2) h⟩

private theorem logProves_imp_bot_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    LogProves Γ (φ.imp .bot) ↔ LogProves Γ φ.neg := by
  have h1 : LogTheorem ((φ.imp .bot).imp φ.neg) := .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg, IntFormula.evalBool_bot]
    cases φ.evalBool v <;> rfl
  have h2 : LogTheorem (φ.neg.imp (φ.imp .bot)) := .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg, IntFormula.evalBool_bot]
    cases φ.evalBool v <;> rfl
  exact ⟨fun h ↦ .mp (.thm h1) h, fun h ↦ .mp (.thm h2) h⟩

/-- Adding $\neg \varphi$ preserves $\mathsf{Log}$-consistency iff $\Gamma \not\vdash \varphi$. -/
theorem isLogConsistent_insert_neg_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    IsLogConsistent (insert φ.neg Γ) ↔ ¬ LogProves Γ φ := by
  rw [isLogConsistent_iff, ← logProves_imp_iff, logProves_neg_imp_bot_iff]

/-- Adding $\varphi$ preserves $\mathsf{Log}$-consistency iff $\Gamma \not\vdash \neg \varphi$. -/
theorem isLogConsistent_insert_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    IsLogConsistent (insert φ Γ) ↔ ¬ LogProves Γ φ.neg := by
  rw [isLogConsistent_iff, ← logProves_imp_iff, logProves_imp_bot_iff]

/-- Definitional unfolding of `IsLogMaxConsistent`. -/
theorem isLogMaxConsistent_def (Γ : Set (IntFormula Atom)) :
    IsLogMaxConsistent Γ =
      (IsLogConsistent Γ ∧ ∀ φ : IntFormula Atom, IsLogConsistent (insert φ Γ) → φ ∈ Γ) := rfl

/-- Characterization of maximally $\mathsf{Log}$-consistent sets. -/
@[simp, grind =] theorem isLogMaxConsistent_iff {Γ : Set (IntFormula Atom)} :
    IsLogMaxConsistent Γ ↔
      IsLogConsistent Γ ∧ ∀ φ : IntFormula Atom, IsLogConsistent (insert φ Γ) → φ ∈ Γ := Iff.rfl

/-- A maximally $\mathsf{Log}$-consistent set is deductively closed:
$\Gamma \vdash \varphi \iff \varphi \in \Gamma$. -/
theorem IsLogMaxConsistent.proves_iff_mem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ : IntFormula Atom} :
    LogProves Γ φ ↔ φ ∈ Γ := by
  refine ⟨fun hφ ↦ hΓ.2 φ fun hbot ↦ ?_, LogProves.hyp⟩
  exact hΓ.1 (.mp (logProves_imp_iff.mpr hbot) hφ)

/-- Maximally $\mathsf{Log}$-consistent sets are closed under modus ponens:
if $\varphi \in \Gamma$ and $\varphi \to \psi \in \Gamma$, then $\psi \in \Gamma$. -/
theorem IsLogMaxConsistent.mem_of_imp_mem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ ψ : IntFormula Atom}
    (hφ : φ ∈ Γ) (himp : φ.imp ψ ∈ Γ) : ψ ∈ Γ :=
  hΓ.proves_iff_mem.mp (.mp (.hyp himp) (.hyp hφ))

/-- Maximally $\mathsf{Log}$-consistent sets contain every $\mathsf{Log}$-theorem:
if $\vdash \varphi$, then $\varphi \in \Gamma$. -/
theorem IsLogMaxConsistent.mem_of_thm {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ : IntFormula Atom} (hφ : LogTheorem φ) : φ ∈ Γ :=
  hΓ.proves_iff_mem.mp (.thm hφ)

/-- Conjunction membership in a maximally $\mathsf{Log}$-consistent set:
$\varphi \land \psi \in \Gamma \iff \varphi \in \Gamma \land \psi \in \Gamma$. -/
theorem IsLogMaxConsistent.and_mem_iff {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ ψ : IntFormula Atom} :
    φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  constructor
  · intro hand
    have h1 : LogTheorem ((φ.and ψ).imp φ) := .cpl fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
    have h2 : LogTheorem ((φ.and ψ).imp ψ) := .cpl fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
    exact ⟨hΓ.proves_iff_mem.mp (.mp (.thm h1) (.hyp hand)),
      hΓ.proves_iff_mem.mp (.mp (.thm h2) (.hyp hand))⟩
  · rintro ⟨hφ, hψ⟩
    have hand : LogTheorem (φ.imp (ψ.imp (φ.and ψ))) := .cpl fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
    exact hΓ.proves_iff_mem.mp (.mp (.mp (.thm hand) (.hyp hφ)) (.hyp hψ))

/-- Negation completeness and consistency of a maximally $\mathsf{Log}$-consistent set:
$\varphi \in \Gamma \iff \neg \varphi \notin \Gamma$. -/
theorem IsLogMaxConsistent.mem_iff_neg_notMem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ : IntFormula Atom} :
    φ ∈ Γ ↔ φ.neg ∉ Γ := by
  constructor
  · intro hφ hneg
    have hbot : LogTheorem (φ.imp (φ.neg.imp .bot)) := .cpl fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg, IntFormula.evalBool_bot]
      cases φ.evalBool v <;> rfl
    exact hΓ.1 (.mp (.mp (.thm hbot) (.hyp hφ)) (.hyp hneg))
  · intro hnotneg
    have hnotcons : ¬ IsLogConsistent (insert φ.neg Γ) := fun hcons ↦ hnotneg (hΓ.2 φ.neg hcons)
    rw [isLogConsistent_insert_neg_iff, not_not] at hnotcons
    exact hΓ.proves_iff_mem.mp hnotcons

/-- Dual negation membership in a maximally $\mathsf{Log}$-consistent set:
$\neg \varphi \in \Gamma \iff \varphi \notin \Gamma$. -/
theorem IsLogMaxConsistent.neg_mem_iff_notMem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ : IntFormula Atom} :
    φ.neg ∈ Γ ↔ φ ∉ Γ :=
  iff_not_comm.mp hΓ.mem_iff_neg_notMem

/-- Every maximally $\mathsf{Log}$-consistent set contains $\top$. -/
theorem IsLogMaxConsistent.top_mem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) : (.top : IntFormula Atom) ∈ Γ :=
  hΓ.mem_of_thm (.cpl fun _ ↦ rfl)

/-- No maximally $\mathsf{Log}$-consistent set contains $\bot$. -/
theorem IsLogMaxConsistent.bot_notMem {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) : (.bot : IntFormula Atom) ∉ Γ :=
  fun hbot ↦ hΓ.1 (.hyp hbot)

/-- Disjunction membership in a maximally $\mathsf{Log}$-consistent set:
$\varphi \lor \psi \in \Gamma \iff \varphi \in \Gamma \lor \psi \in \Gamma$. -/
theorem IsLogMaxConsistent.or_mem_iff {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ ψ : IntFormula Atom} :
    φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro hor
    by_cases hφ : φ ∈ Γ
    · exact Or.inl hφ
    · refine Or.inr ?_
      have hneg : φ.neg ∈ Γ := hΓ.neg_mem_iff_notMem.mpr hφ
      have himp : LogTheorem ((φ.or ψ).imp (φ.neg.imp ψ)) := .cpl fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_or, IntFormula.evalBool_neg]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
      exact hΓ.proves_iff_mem.mp (.mp (.mp (.thm himp) (.hyp hor)) (.hyp hneg))
  · rintro (hφ | hψ)
    · have h1 : LogTheorem (φ.imp (φ.or ψ)) := .cpl fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_or]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
      exact hΓ.proves_iff_mem.mp (.mp (.thm h1) (.hyp hφ))
    · have h2 : LogTheorem (ψ.imp (φ.or ψ)) := .cpl fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_or]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
      exact hΓ.proves_iff_mem.mp (.mp (.thm h2) (.hyp hψ))

/-- Material implication membership in a maximally $\mathsf{Log}$-consistent set:
$\varphi \to \psi \in \Gamma \iff (\varphi \in \Gamma \to \psi \in \Gamma)$. -/
theorem IsLogMaxConsistent.imp_mem_iff {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ ψ : IntFormula Atom} :
    φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  rw [IntFormula.imp_def, hΓ.or_mem_iff, hΓ.neg_mem_iff_notMem, imp_iff_not_or]

/-- Material biconditional membership in a maximally $\mathsf{Log}$-consistent set:
$\varphi \leftrightarrow \psi \in \Gamma \iff
(\varphi \in \Gamma \leftrightarrow \psi \in \Gamma)$. -/
theorem IsLogMaxConsistent.biimp_mem_iff {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) {φ ψ : IntFormula Atom} :
    φ.biimp ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [IntFormula.biimp_def, hΓ.and_mem_iff, hΓ.imp_mem_iff, hΓ.imp_mem_iff]
  exact iff_iff_implies_and_implies.symm

/-- Finite-list conjunction membership in a maximally $\mathsf{Log}$-consistent set:
$\bigwedge L \in \Gamma \iff \forall \varphi \in L, \varphi \in \Gamma$. -/
theorem IsLogMaxConsistent.conjList_mem_iff {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogMaxConsistent Γ) (L : List (IntFormula Atom)) :
    IntFormula.conjList L ∈ Γ ↔ ∀ φ ∈ L, φ ∈ Γ := by
  match L with
  | [] => simp [IntFormula.conjList_nil, hΓ.top_mem]
  | [φ] => simp [IntFormula.conjList_singleton]
  | φ :: ψ :: L' =>
    have ih := hΓ.conjList_mem_iff (ψ :: L')
    simp only [IntFormula.conjList_cons_cons, hΓ.and_mem_iff, ih, List.mem_cons, forall_eq_or_imp]

/-! ### Lindenbaum's Extension Lemma -/

omit [LinearOrder Atom] in
private theorem exists_mem_chain_of_forall_mem_sUnion {c : Set (Set (IntFormula Atom))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List (IntFormula Atom))
    (hL : ∀ ψ ∈ L, ψ ∈ ⋃₀ c) :
    ∃ Δ ∈ c, ∀ ψ ∈ L, ψ ∈ Δ := by
  induction L with
  | nil =>
    obtain ⟨Δ₀, hΔ₀⟩ := hne
    exact ⟨Δ₀, hΔ₀, fun _ hψ ↦ False.elim (List.not_mem_nil hψ)⟩
  | cons ψ L' ih =>
    obtain ⟨Δ₁, hΔ₁c, hψΔ₁⟩ := Set.mem_sUnion.mp (hL ψ List.mem_cons_self)
    obtain ⟨Δ₂, hΔ₂c, hL'Δ₂⟩ := ih fun θ hθ ↦ hL θ (List.mem_cons_of_mem ψ hθ)
    rcases hc.total hΔ₁c hΔ₂c with h12 | h21
    · refine ⟨Δ₂, hΔ₂c, fun θ hθ ↦ ?_⟩
      rcases List.mem_cons.mp hθ with rfl | hrest
      · exact h12 hψΔ₁
      · exact hL'Δ₂ θ hrest
    · refine ⟨Δ₁, hΔ₁c, fun θ hθ ↦ ?_⟩
      rcases List.mem_cons.mp hθ with rfl | hrest
      · exact hψΔ₁
      · exact h21 (hL'Δ₂ θ hrest)

/-- Lindenbaum's Extension Lemma: every $\mathsf{Log}$-consistent set $\Gamma \subseteq \mathcal{L}$
can be extended to a maximally $\mathsf{Log}$-consistent set $\Delta \supseteq \Gamma$. -/
theorem exists_isLogMaxConsistent_superset {Γ : Set (IntFormula Atom)}
    (hΓ : IsLogConsistent Γ) :
    ∃ Δ : Set (IntFormula Atom), Γ ⊆ Δ ∧ IsLogMaxConsistent Δ := by
  let S : Set (Set (IntFormula Atom)) := {Δ | Γ ⊆ Δ ∧ IsLogConsistent Δ}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcSub hcChain hne
    obtain ⟨Δ₀, hΔ₀c⟩ := hne
    refine ⟨⋃₀ c, ⟨Set.Subset.trans (hcSub hΔ₀c).1 (Set.subset_sUnion_of_mem hΔ₀c), ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro hbot
    obtain ⟨L, hL, hthm⟩ := logProves_iff_exists_list.mp hbot
    obtain ⟨Δ, hΔc, hΔL⟩ := exists_mem_chain_of_forall_mem_sUnion hcChain ⟨Δ₀, hΔ₀c⟩ L hL
    exact (hcSub hΔc).2 (logProves_iff_exists_list.mpr ⟨L, hΔL, hthm⟩)
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hzorn Γ ⟨Set.Subset.rfl, hΓ⟩
  refine ⟨Δ, hΓΔ, hmax.prop.2, fun φ hcons ↦ ?_⟩
  have hmem : insert φ Δ ∈ S := ⟨Set.Subset.trans hΓΔ (Set.subset_insert φ Δ), hcons⟩
  have heq : insert φ Δ = Δ := hmax.eq_of_ge hmem (Set.subset_insert φ Δ)
  rw [← heq]
  exact Set.mem_insert φ Δ

end ConsistencyAndMCS

end Papers.arxiv_2511_22371
