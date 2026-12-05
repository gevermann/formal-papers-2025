module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cecilia, "A Formalization of the
   Reversible Concurrent Calculus CCSKP in Beluga", arXiv:2508.13612 (v1),
   https://arxiv.org/abs/2508.13612v1, DOI: 10.4204/EPTCS.425.5. Original paper copyright (c) 2025
   Gabriele Cecilia, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13612.Causality
public import Papers.arxiv_2508_13612.Semantics

/-!
# Transition Connectivity and Proof-Label Connectivity in $\mathrm{CCSK}^{\mathrm{P}}$

This module establishes the two-way correspondence between semantic connectivity of reversible
transitions (`Transition.Connected`, `StepConnected`) and syntactic connectivity of proof keyed
labels (`ProofLabel.Conn`, `CanonicalProofLabel.Conn`) in $\mathrm{CCSK}^{\mathrm{P}}$, together
with the two-phase forward-realization proof strategy, sharpness counterexamples, and concrete
multi-operator witnesses.

## Main declarations

- `Papers.arxiv_2508_13612.conn_of_toStd_eq`, `Papers.arxiv_2508_13612.conn_of_path_src`,
  `Papers.arxiv_2508_13612.StepConnected.conn`,
  `Papers.arxiv_2508_13612.Transition.Connected.conn`,
  `Papers.arxiv_2508_13612.Transition.Connected.conn_of_isReachable`,
  `Papers.arxiv_2508_13612.Transition.Connected.xor_indep_dep`: any two combined transitions
  from processes with the same key erasure (hence any two connected transitions, even without
  assuming reachability) carry connected proof labels, which therefore partition into mutually
  exclusive independent or dependent pairs.
- `Papers.arxiv_2508_13612.ProofLabel.isValid_of_label_ne_tau`,
  `Papers.arxiv_2508_13612.MaxOneStep`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.maxOneStep`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.exists_fstep_max_one_step`: base phase of the
  existence strategy when neither underlying communication label is $\tau$, producing forward
  transitions whose sources are equal or one step apart with at least one standard source.
- `Papers.arxiv_2508_13612.ProofLabel.Conn.exists_fstep_connected`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.exists_connected_transitions`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.exists_stepConnected`: general forward-realization
  phase and existence of reachable connected transitions realizing any connected pair of valid
  proof labels.
- `Papers.arxiv_2508_13612.ProofLabel.conn_iff_exists_connected_transitions`,
  `Papers.arxiv_2508_13612.ProofLabel.valid_and_conn_iff_exists_connected_transitions`,
  `Papers.arxiv_2508_13612.CanonicalProofLabel.conn_iff_exists_connected_transitions`:
  biconditional characterizations of proof-label connectivity on incremental and canonical proof
  labels.
- `Papers.arxiv_2508_13612.not_exists_connected_transitions_of_not_isValid_left`,
  `Papers.arxiv_2508_13612.invalidSync_conn_without_transitions`,
  `Papers.arxiv_2508_13612.exists_unreachable_connected_transitions`,
  `Papers.arxiv_2508_13612.restrictedSyncInit`,
  `Papers.arxiv_2508_13612.alpha_transitions_connected`: sharpness of validity in the incremental
  encoding, strictness of the reachability-free generalization, a multi-operator witness under
  channel restriction, and connected transitions across $\alpha$-conversion.

## Source correspondence

- Section 2.3: correspondence between connected transitions and connected proof labels
  (`arXiv:2508.13612v1`).
- Section 3.3.2 (`\label{thm:rev-conn}`, `conn_rel_one`, `conn_rel_two_base`,
  `conn_rel_two_fstep`, `conn_rel_two`): refined reachability formulation and two-phase forward
  transition construction. `Transition.Connected.conn_of_isReachable` formalizes
  `\label{thm:rev-conn-one}` directly with explicit `IsReachable`, while `Transition.Connected.conn`
  strictly generalizes both `\label{thm:conn-one}` and `\label{thm:rev-conn-one}` by inducting on
  the canonical key erasure `toStd` without requiring reachability of `t₁.src`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13612

universe u
variable {N : Type u}

/-! ### 1. Connected Transitions Have Connected Proof Labels -/

private theorem step_of_toStd_eq_pref {X X' S : Process N} {α : Label N} {θ : ProofLabel N}
    (hstd : X.toStd = .pref α S) (hs : Step X θ X') :
    (∃ k : Key, θ = .base α k) ∨ (∃ Y Y' : Process N, Y.toStd = S ∧ Step Y θ Y') := by
  induction X using Process.inductionOn with
  | pref _ Y _ =>
    rw [Process.toStd_pref] at hstd
    obtain ⟨rfl, rfl⟩ := Process.pref.inj hstd
    obtain ⟨k, rfl, _, _⟩ := Step.of_pref_left hs
    exact .inl ⟨k, rfl⟩
  | kpref _ k Y _ =>
    rw [Process.toStd_kpref] at hstd
    obtain ⟨rfl, rfl⟩ := Process.pref.inj hstd
    rcases Step.of_kpref_left hs with ⟨rfl, _, _⟩ | ⟨Y', _, hsY, _⟩
    · exact .inl ⟨k, rfl⟩
    · exact .inr ⟨Y, Y', rfl, hsY⟩
  | _ => simp at hstd

private theorem of_toStd_eq_nil {X : Process N} (h : X.toStd = .nil) : X = .nil := by
  induction X using Process.inductionOn with
  | nil => rfl
  | _ => simp at h

private theorem of_toStd_eq_sum {X S₁ S₂ : Process N} (h : X.toStd = .sum S₁ S₂) :
    ∃ Y Z : Process N, X = .sum Y Z ∧ Y.toStd = S₁ ∧ Z.toStd = S₂ := by
  induction X using Process.inductionOn with
  | sum Y Z _ _ => rw [Process.toStd_sum] at h; exact ⟨Y, Z, rfl, Process.sum.inj h⟩
  | _ => simp at h

private theorem of_toStd_eq_par {X S₁ S₂ : Process N} (h : X.toStd = .par S₁ S₂) :
    ∃ Y Z : Process N, X = .par Y Z ∧ Y.toStd = S₁ ∧ Z.toStd = S₂ := by
  induction X using Process.inductionOn with
  | par Y Z _ _ => rw [Process.toStd_par] at h; exact ⟨Y, Z, rfl, Process.par.inj h⟩
  | _ => simp at h

private theorem of_toStd_eq_nu {X S : Process N} {a : N} (h : X.toStd = .nu a S) :
    ∃ Y : Process N, X = .nu a Y ∧ Y.toStd = S := by
  induction X using Process.inductionOn with
  | nu b Y₀ _ =>
    classical
    rw [Process.toStd_nu] at h
    by_cases hba : b = a
    · subst hba
      rw [Process.nu_eq_self_iff] at h
      exact ⟨Y₀, rfl, h⟩
    · have hnaS : ¬ Y₀.toStd.IsFree a := Process.not_isFree_of_nu_eq hba h
      have hnaY : ¬ Y₀.IsFree a := by simpa using hnaS
      have hswap_toStd : (Y₀.swap b a).toStd = S := by
        rw [Process.swap_toStd]
        exact Process.nu_eq_nu_swap h
      exact ⟨Y₀.swap b a, Process.nu_alpha (Or.inl hnaY), hswap_toStd⟩
  | _ => simp at h

private theorem step_of_par_components {Y Z W : Process N} {θ : ProofLabel N}
    (hs : Step (.par Y Z) θ W) :
    (∃ τ : ProofLabel N, ∃ Y' : Process N, θ = .parL τ ∧ Step Y τ Y') ∨
      (∃ τ : ProofLabel N, ∃ Z' : Process N, θ = .parR τ ∧ Step Z τ Z') ∨
      (∃ τL τR : ProofLabel N, ∃ Y' Z' : Process N,
        θ = .sync τL τR ∧ Step Y τL Y' ∧ Step Z τR Z') := by
  rcases Step.of_par_left hs with
    ⟨τ, Y', rfl, _, hsY, _⟩ | ⟨τ, Z', rfl, _, hsZ, _⟩ |
    ⟨τL, τR, Y', Z', rfl, _, (⟨hfY, hfZ⟩ | ⟨hbY, hbZ⟩), _, _⟩
  · exact .inl ⟨τ, Y', rfl, hsY⟩
  · exact .inr (.inl ⟨τ, Z', rfl, hsZ⟩)
  · exact .inr (.inr ⟨τL, τR, Y', Z', rfl, .fwd hfY, .fwd hfZ⟩)
  · exact .inr (.inr ⟨τL, τR, Y', Z', rfl, .bwd hbY, .bwd hbZ⟩)

private theorem conn_of_toStd_eq_aux :
    ∀ (S : Process N) {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N},
      X₁.toStd = S → X₂.toStd = S → Step X₁ θ₁ X₁' → Step X₂ θ₂ X₂' → θ₁.Conn θ₂ := by
  intro S
  induction S using Process.inductionOn with
  | nil =>
    intro X₁ X₁' X₂ X₂' θ₁ θ₂ h₁ _ hs₁ _
    have hX₁ : X₁ = .nil := of_toStd_eq_nil h₁
    subst hX₁
    exact absurd hs₁ (not_step_nil _ _)
  | pref α S ih =>
    intro X₁ X₁' X₂ X₂' θ₁ θ₂ h₁ h₂ hs₁ hs₂
    rcases step_of_toStd_eq_pref h₁ hs₁ with ⟨k₁, rfl⟩ | ⟨Y₁, Y₁', hY₁, hsY₁⟩
    · exact .actL α k₁ _
    · rcases step_of_toStd_eq_pref h₂ hs₂ with ⟨k₂, rfl⟩ | ⟨Y₂, Y₂', hY₂, hsY₂⟩
      · exact .actR _ α k₂
      · exact ih hY₁ hY₂ hsY₁ hsY₂
  | kpref _ _ _ _ =>
    intro X₁ _ _ _ _ _ h₁ _ _ _
    have : False := by
      induction X₁ using Process.inductionOn with
      | _ => simp at h₁
    exact this.elim
  | sum S₁ S₂ ih₁ ih₂ =>
    intro X₁ X₁' X₂ X₂' θ₁ θ₂ h₁ h₂ hs₁ hs₂
    obtain ⟨Y₁, Z₁, rfl, hY₁, hZ₁⟩ := of_toStd_eq_sum h₁
    obtain ⟨Y₂, Z₂, rfl, hY₂, hZ₂⟩ := of_toStd_eq_sum h₂
    rcases Step.of_sum_left hs₁ with ⟨τ₁, _, rfl, _, hsY₁, _⟩ | ⟨τ₁, _, rfl, _, hsZ₁, _⟩ <;>
      rcases Step.of_sum_left hs₂ with ⟨τ₂, _, rfl, _, hsY₂, _⟩ | ⟨τ₂, _, rfl, _, hsZ₂, _⟩
    · exact .sumLL (ih₁ hY₁ hY₂ hsY₁ hsY₂)
    · exact .sumLR τ₁ τ₂
    · exact .sumRL τ₁ τ₂
    · exact .sumRR (ih₂ hZ₁ hZ₂ hsZ₁ hsZ₂)
  | par S₁ S₂ ih₁ ih₂ =>
    intro X₁ X₁' X₂ X₂' θ₁ θ₂ h₁ h₂ hs₁ hs₂
    obtain ⟨Y₁, Z₁, rfl, hY₁, hZ₁⟩ := of_toStd_eq_par h₁
    obtain ⟨Y₂, Z₂, rfl, hY₂, hZ₂⟩ := of_toStd_eq_par h₂
    rcases step_of_par_components hs₁ with
      ⟨τ₁, _, rfl, hsY₁⟩ | ⟨τ₁, _, rfl, hsZ₁⟩ | ⟨τ₁L, τ₁R, _, _, rfl, hsY₁, hsZ₁⟩ <;>
      rcases step_of_par_components hs₂ with
        ⟨τ₂, _, rfl, hsY₂⟩ | ⟨τ₂, _, rfl, hsZ₂⟩ | ⟨τ₂L, τ₂R, _, _, rfl, hsY₂, hsZ₂⟩
    · exact .parLL (ih₁ hY₁ hY₂ hsY₁ hsY₂)
    · exact .parLR τ₁ τ₂
    · exact .syncParLL (ih₁ hY₁ hY₂ hsY₁ hsY₂)
    · exact .parRL τ₁ τ₂
    · exact .parRR (ih₂ hZ₁ hZ₂ hsZ₁ hsZ₂)
    · exact .syncParLR (ih₂ hZ₁ hZ₂ hsZ₁ hsZ₂)
    · exact .syncParRL (ih₁ hY₁ hY₂ hsY₁ hsY₂)
    · exact .syncParRR (ih₂ hZ₁ hZ₂ hsZ₁ hsZ₂)
    · exact .syncSync (ih₁ hY₁ hY₂ hsY₁ hsY₂) (ih₂ hZ₁ hZ₂ hsZ₁ hsZ₂)
  | nu a S ih =>
    intro X₁ X₁' X₂ X₂' θ₁ θ₂ h₁ h₂ hs₁ hs₂
    classical
    obtain ⟨Y₁, rfl, hY₁⟩ := of_toStd_eq_nu h₁
    obtain ⟨Y₂, rfl, hY₂⟩ := of_toStd_eq_nu h₂
    obtain ⟨b₁, Y₁', _, hsY₁, _⟩ := Step.of_nu_left_swap hs₁
    obtain ⟨b₂, Y₂', _, hsY₂, _⟩ := Step.of_nu_left_swap hs₂
    have hconn := ih hY₁ hY₂ hsY₁ hsY₂
    rw [ProofLabel.conn_swap_left_iff] at hconn
    rw [ProofLabel.conn_swap_right_iff] at hconn
    exact hconn

/-- Any two combined transitions starting from processes with equal key erasures (`toStd`) have
connected proof labels. -/
theorem conn_of_toStd_eq {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N}
    (hstd : X₁.toStd = X₂.toStd) (hs₁ : Step X₁ θ₁ X₁') (hs₂ : Step X₂ θ₂ X₂') :
    θ₁.Conn θ₂ :=
  conn_of_toStd_eq_aux X₂.toStd hstd rfl hs₁ hs₂

/-- Any two combined transitions whose source processes are joined by a path have connected proof
labels. -/
theorem conn_of_path_src {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N}
    (hp : Path X₁ X₂) (hs₁ : Step X₁ θ₁ X₁') (hs₂ : Step X₂ θ₂ X₂') :
    θ₁.Conn θ₂ :=
  conn_of_toStd_eq hp.toStd_eq hs₁ hs₂

/-- Unbundled connected transitions always carry connected proof labels. -/
theorem StepConnected.conn {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N}
    (h : StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂') : θ₁.Conn θ₂ := by
  obtain ⟨hs₁, hs₂, _⟩ := (stepConnected_def X₁ θ₁ X₁' X₂ θ₂ X₂').mp h
  exact conn_of_toStd_eq h.toStd_eq hs₁ hs₂

/-- Connected bundled transitions always carry connected proof labels, without requiring either
endpoint to be reachable. -/
theorem Transition.Connected.conn {t₁ t₂ : Transition N} (h : t₁.Connected t₂) :
    t₁.label.Conn t₂.label :=
  StepConnected.conn h.stepConnected

/-- Connected bundled transitions starting from a reachable process carry connected proof labels. -/
theorem Transition.Connected.conn_of_isReachable {t₁ t₂ : Transition N}
    (h : t₁.Connected t₂) (_hr : t₁.src.IsReachable) : t₁.label.Conn t₂.label :=
  Transition.Connected.conn h

/-- The proof labels of any two connected transitions are either causally independent or causally
dependent. -/
theorem Transition.Connected.indep_or_dep {t₁ t₂ : Transition N} (h : t₁.Connected t₂) :
    t₁.label.Indep t₂.label ∨ t₁.label.Dep t₂.label :=
  (Transition.Connected.conn h).indep_or_dep

/-- The proof labels of any two connected transitions satisfy exclusive-or between causal
independence and causal dependence. -/
theorem Transition.Connected.xor_indep_dep {t₁ t₂ : Transition N} (h : t₁.Connected t₂) :
    Xor (t₁.label.Indep t₂.label) (t₁.label.Dep t₂.label) :=
  (Transition.Connected.conn h).xor_indep_dep

/-! ### 2. Reachability Lifting and Fresh-Key Base Realization Strategy -/

namespace Process

/-- A sum `sum X Y` is reachable when `X` is reachable and `Y` is standard. -/
theorem IsReachable.sum_of_isStd_right {X Y : Process N} (hX : X.IsReachable) (hY : Y.IsStd) :
    (sum X Y).IsReachable :=
  (isReachable_def _).mpr ⟨.sum X.toStd Y, by simp [hY], Path.sumL_of_isStd hY hX.path_toStd⟩

/-- A sum `sum X Y` is reachable when `X` is standard and `Y` is reachable. -/
theorem IsReachable.sum_of_isStd_left {X Y : Process N} (hX : X.IsStd) (hY : Y.IsReachable) :
    (sum X Y).IsReachable :=
  (isReachable_def _).mpr ⟨.sum X Y.toStd, by simp [hX], Path.sumR_of_isStd hX hY.path_toStd⟩

/-- A parallel composition `par X Y` is reachable when `X` is reachable and `Y` is standard. -/
theorem IsReachable.par_of_isStd_right {X Y : Process N} (hX : X.IsReachable) (hY : Y.IsStd) :
    (par X Y).IsReachable :=
  (isReachable_def _).mpr ⟨.par X.toStd Y, by simp [hY], Path.parL_of_isStd hY hX.path_toStd⟩

/-- A parallel composition `par X Y` is reachable when `X` is standard and `Y` is reachable. -/
theorem IsReachable.par_of_isStd_left {X Y : Process N} (hX : X.IsStd) (hY : Y.IsReachable) :
    (par X Y).IsReachable :=
  (isReachable_def _).mpr ⟨.par X Y.toStd, by simp [hX], Path.parR_of_isStd hX hY.path_toStd⟩

end Process

/-- Every incremental proof label whose underlying communication label is distinct from `tau`
contains no `sync` constructor and is therefore automatically valid. -/
theorem ProofLabel.isValid_of_label_ne_tau {θ : ProofLabel N} (h : θ.label ≠ .tau) :
    θ.IsValid := by
  induction θ with
  | base α k => exact .base α k
  | sync θ₁ θ₂ => exact absurd (ProofLabel.label_sync θ₁ θ₂) h
  | sumL _ ih => exact .sumL (ih (by rwa [ProofLabel.label_sumL] at h))
  | sumR _ ih => exact .sumR (ih (by rwa [ProofLabel.label_sumR] at h))
  | parL _ ih => exact .parL (ih (by rwa [ProofLabel.label_parL] at h))
  | parR _ ih => exact .parR (ih (by rwa [ProofLabel.label_parR] at h))

private theorem exists_gt_of_finset (s : Finset Key) : ∃ m : Key, ∀ x ∈ s, x < m :=
  Finset.induction_on s ⟨0, by simp⟩ fun a _ _ ⟨m, hm⟩ ↦
    ⟨max m (a + 1), fun x hx ↦ (Finset.mem_insert.mp hx).elim
      (fun hxa ↦ hxa.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_right _ _))
      (fun hxs ↦ Nat.lt_of_lt_of_le (hm x hxs) (Nat.le_max_left _ _))⟩

private theorem exists_key_not_mem (s : Finset Key) : ∃ m : Key, m ∉ s := by
  obtain ⟨m, hm⟩ := exists_gt_of_finset s
  exact ⟨m, fun hms ↦ Nat.lt_irrefl m (hm m hms)⟩

private def FreshStepLink (avoid : Finset Key) (X Y : Process N) : Prop :=
  (X = Y ∧ X.IsStd) ∨
    (X.IsStd ∧ ∃ μ : ProofLabel N, μ.key ∉ avoid ∧ FStep X μ Y) ∨
    (Y.IsStd ∧ ∃ μ : ProofLabel N, μ.key ∉ avoid ∧ FStep Y μ X)

private theorem FreshStepLink.eq_or_step {avoid : Finset Key} {X Y : Process N} :
    FreshStepLink avoid X Y → X = Y ∨ ∃ μ : ProofLabel N, Step X μ Y
  | .inl ⟨rfl, _⟩ => .inl rfl
  | .inr (.inl ⟨_, μ, _, hf⟩) => .inr ⟨μ, .fwd hf⟩
  | .inr (.inr ⟨_, μ, _, hf⟩) => .inr ⟨μ, .bwd hf.toBStep⟩

private theorem FreshStepLink.isStd_or {avoid : Finset Key} {X Y : Process N} :
    FreshStepLink avoid X Y → X.IsStd ∨ Y.IsStd
  | .inl ⟨_, hX⟩ | .inr (.inl ⟨hX, _⟩) => .inl hX
  | .inr (.inr ⟨hY, _⟩) => .inr hY

private theorem FreshStepLink.isReachable_left {avoid : Finset Key} {X Y : Process N} :
    FreshStepLink avoid X Y → X.IsReachable
  | .inl ⟨_, hX⟩ | .inr (.inl ⟨hX, _⟩) => hX.isReachable
  | .inr (.inr ⟨hY, _, _, hf⟩) => hY.isReachable.of_step (.fwd hf)

private theorem FreshStepLink.toPath {avoid : Finset Key} {X Y : Process N}
    (h : FreshStepLink avoid X Y) : Path X Y :=
  h.eq_or_step.elim (fun heq ↦ heq ▸ .refl X) fun ⟨_, hs⟩ ↦ hs.toPath

private theorem FreshStepLink.lift {avoid : Finset Key} {X Y : Process N}
    (F : Process N → Process N) (G : ProofLabel N → ProofLabel N)
    (hstd : ∀ {Z : Process N}, Z.IsStd → (F Z).IsStd) (hkey : ∀ μ, (G μ).key = μ.key)
    (hstep : ∀ {Z Z' : Process N} {μ : ProofLabel N}, FStep Z μ Z' → FStep (F Z) (G μ) (F Z')) :
    FreshStepLink avoid X Y → FreshStepLink avoid (F X) (F Y)
  | .inl ⟨rfl, hX⟩ => .inl ⟨rfl, hstd hX⟩
  | .inr (.inl ⟨hX, μ, hμ, hf⟩) => .inr (.inl ⟨hstd hX, G μ, (hkey μ).symm ▸ hμ, hstep hf⟩)
  | .inr (.inr ⟨hY, μ, hμ, hf⟩) => .inr (.inr ⟨hstd hY, G μ, (hkey μ).symm ▸ hμ, hstep hf⟩)

private theorem FreshStepLink.sumL {avoid : Finset Key} {X Y : Process N}
    (h : FreshStepLink avoid X Y) : FreshStepLink avoid (.sum X .nil) (.sum Y .nil) :=
  h.lift (·.sum .nil) .sumL (fun hZ ↦ (Process.isStd_sum _ _).mpr ⟨hZ, Process.isStd_nil⟩)
    ProofLabel.key_sumL (fun hf ↦ .sumL hf Process.isStd_nil)

private theorem FreshStepLink.sumR {avoid : Finset Key} {X Y : Process N}
    (h : FreshStepLink avoid X Y) : FreshStepLink avoid (.sum .nil X) (.sum .nil Y) :=
  h.lift (.sum .nil) .sumR (fun hZ ↦ (Process.isStd_sum _ _).mpr ⟨Process.isStd_nil, hZ⟩)
    ProofLabel.key_sumR (fun hf ↦ .sumR hf Process.isStd_nil)

private theorem FreshStepLink.parL {avoid : Finset Key} {X Y : Process N}
    (h : FreshStepLink avoid X Y) : FreshStepLink avoid (.par X .nil) (.par Y .nil) :=
  h.lift (·.par .nil) .parL (fun hZ ↦ (Process.isStd_par _ _).mpr ⟨hZ, Process.isStd_nil⟩)
    ProofLabel.key_parL (fun hf ↦ .parL hf (Process.isStd_nil.not_mem_keys _))

private theorem FreshStepLink.parR {avoid : Finset Key} {X Y : Process N}
    (h : FreshStepLink avoid X Y) : FreshStepLink avoid (.par .nil X) (.par .nil Y) :=
  h.lift (.par .nil) .parR (fun hZ ↦ (Process.isStd_par _ _).mpr ⟨Process.isStd_nil, hZ⟩)
    ProofLabel.key_parR (fun hf ↦ .parR hf (Process.isStd_nil.not_mem_keys _))

private theorem FreshStepLink.par_reachable_and_path {A₁ B₁' A₂ B₂' : Process N}
    (h₁ : FreshStepLink ∅ A₁ B₁') (h₂ : FreshStepLink (A₁.keys ∪ B₁'.keys) A₂ B₂') :
    (Process.par A₁ A₂).IsReachable ∧ Path (.par A₁ A₂) (.par B₁' B₂') := by
  have hr₁ := h₁.isReachable_left; have hp₁ := h₁.toPath
  rcases h₂ with ⟨rfl, hA₂⟩ | ⟨hA₂, μ₂, hμ₂, hf₂⟩ | ⟨hB₂, μ₂, hμ₂, hf₂⟩
  · exact ⟨Process.IsReachable.par_of_isStd_right hr₁ hA₂, Path.parL_of_isStd hA₂ hp₁⟩
  · exact ⟨Process.IsReachable.par_of_isStd_right hr₁ hA₂, (Path.parL_of_isStd hA₂ hp₁).snoc
      (.fwd (.parR hf₂ fun hm ↦ hμ₂ (Finset.mem_union_right _ hm)))⟩
  · have hp : Path (.par A₁ A₂) (.par B₁' B₂') := .cons
      ((Step.bwd hf₂.toBStep).parR_of_not_mem fun hm ↦ hμ₂ (Finset.mem_union_left _ hm))
      (Path.parL_of_isStd hB₂ hp₁)
    exact ⟨(Process.IsReachable.par_of_isStd_right (hr₁.of_path hp₁) hB₂).of_path_rev hp, hp⟩

private theorem actL_freshStepLink (α : Label N) (k : Key) {τ : ProofLabel N}
    (avoid : Finset Key) (hτ : τ.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ (.base α k) X₁' ∧ FStep X₂' τ X₂ ∧ FreshStepLink avoid X₁ X₂' := by
  obtain ⟨hstdR, R', hfR⟩ := ProofLabel.stronglyRealises_realizer hτ
  obtain ⟨m, hm⟩ := exists_key_not_mem (insert τ.key avoid)
  exact ⟨.pref α τ.realizer, .kpref α k τ.realizer, .kpref α m R', .kpref α m τ.realizer,
    .pref hstdR, .kpref hfR (fun h ↦ hm (Finset.mem_insert.mpr (.inl h.symm))),
    .inr (.inl ⟨(Process.isStd_pref α _).mpr hstdR, .base α m,
      fun h ↦ hm (Finset.mem_insert_of_mem h), .pref hstdR⟩)⟩

private theorem actR_freshStepLink {τ : ProofLabel N} (α : Label N) (k : Key)
    (avoid : Finset Key) (hτ : τ.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ τ X₁' ∧ FStep X₂' (.base α k) X₂ ∧ FreshStepLink avoid X₁ X₂' := by
  obtain ⟨hstdR, R', hfR⟩ := ProofLabel.stronglyRealises_realizer hτ
  obtain ⟨m, hm⟩ := exists_key_not_mem (insert τ.key avoid)
  exact ⟨.kpref α m τ.realizer, .kpref α m R', .kpref α k τ.realizer, .pref α τ.realizer,
    .kpref hfR (fun h ↦ hm (Finset.mem_insert.mpr (.inl h.symm))), .pref hstdR,
    .inr (.inr ⟨(Process.isStd_pref α _).mpr hstdR, .base α m,
      fun h ↦ hm (Finset.mem_insert_of_mem h), .pref hstdR⟩)⟩

private theorem sumLR_freshStepLink {τ₁ τ₂ : ProofLabel N} (avoid : Finset Key)
    (h₁ : τ₁.IsValid) (h₂ : τ₂.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ (.sumL τ₁) X₁' ∧ FStep X₂' (.sumR τ₂) X₂ ∧ FreshStepLink avoid X₁ X₂' :=
  let ⟨hstd₁, R₁', hf₁⟩ := ProofLabel.stronglyRealises_realizer h₁
  let ⟨hstd₂, R₂', hf₂⟩ := ProofLabel.stronglyRealises_realizer h₂
  ⟨.sum τ₁.realizer τ₂.realizer, .sum R₁' τ₂.realizer,
    .sum τ₁.realizer R₂', .sum τ₁.realizer τ₂.realizer,
    .sumL hf₁ hstd₂, .sumR hf₂ hstd₁, .inl ⟨rfl, (Process.isStd_sum _ _).mpr ⟨hstd₁, hstd₂⟩⟩⟩

private theorem sumRL_freshStepLink {τ₁ τ₂ : ProofLabel N} (avoid : Finset Key)
    (h₁ : τ₁.IsValid) (h₂ : τ₂.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ (.sumR τ₁) X₁' ∧ FStep X₂' (.sumL τ₂) X₂ ∧ FreshStepLink avoid X₁ X₂' :=
  let ⟨hstd₁, R₁', hf₁⟩ := ProofLabel.stronglyRealises_realizer h₁
  let ⟨hstd₂, R₂', hf₂⟩ := ProofLabel.stronglyRealises_realizer h₂
  ⟨.sum τ₂.realizer τ₁.realizer, .sum τ₂.realizer R₁',
    .sum R₂' τ₁.realizer, .sum τ₂.realizer τ₁.realizer,
    .sumR hf₁ hstd₂, .sumL hf₂ hstd₁, .inl ⟨rfl, (Process.isStd_sum _ _).mpr ⟨hstd₂, hstd₁⟩⟩⟩

private theorem parLR_freshStepLink {τ₁ τ₂ : ProofLabel N} (avoid : Finset Key)
    (h₁ : τ₁.IsValid) (h₂ : τ₂.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ (.parL τ₁) X₁' ∧ FStep X₂' (.parR τ₂) X₂ ∧ FreshStepLink avoid X₁ X₂' :=
  let ⟨hstd₁, R₁', hf₁⟩ := ProofLabel.stronglyRealises_realizer h₁
  let ⟨hstd₂, R₂', hf₂⟩ := ProofLabel.stronglyRealises_realizer h₂
  ⟨.par τ₁.realizer τ₂.realizer, .par R₁' τ₂.realizer,
    .par τ₁.realizer R₂', .par τ₁.realizer τ₂.realizer,
    .parL hf₁ (hstd₂.not_mem_keys _), .parR hf₂ (hstd₁.not_mem_keys _),
    .inl ⟨rfl, (Process.isStd_par _ _).mpr ⟨hstd₁, hstd₂⟩⟩⟩

private theorem parRL_freshStepLink {τ₁ τ₂ : ProofLabel N} (avoid : Finset Key)
    (h₁ : τ₁.IsValid) (h₂ : τ₂.IsValid) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ (.parR τ₁) X₁' ∧ FStep X₂' (.parL τ₂) X₂ ∧ FreshStepLink avoid X₁ X₂' :=
  let ⟨hstd₁, R₁', hf₁⟩ := ProofLabel.stronglyRealises_realizer h₁
  let ⟨hstd₂, R₂', hf₂⟩ := ProofLabel.stronglyRealises_realizer h₂
  ⟨.par τ₂.realizer τ₁.realizer, .par τ₂.realizer R₁',
    .par R₂' τ₁.realizer, .par τ₂.realizer τ₁.realizer,
    .parR hf₁ (hstd₂.not_mem_keys _), .parL hf₂ (hstd₁.not_mem_keys _),
    .inl ⟨rfl, (Process.isStd_par _ _).mpr ⟨hstd₂, hstd₁⟩⟩⟩

private theorem exists_freshStepLink_of_conn {θ₁ θ₂ : ProofLabel N} (avoid : Finset Key)
    (hn₁ : θ₁.label ≠ .tau) (hn₂ : θ₂.label ≠ .tau) (hc : θ₁.Conn θ₂) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧ FreshStepLink avoid X₁ X₂' := by
  induction hc with
  | actL α k _ =>
    exact actL_freshStepLink α k avoid (ProofLabel.isValid_of_label_ne_tau hn₂)
  | actR _ α k =>
    exact actR_freshStepLink α k avoid (ProofLabel.isValid_of_label_ne_tau hn₁)
  | sumLL _ ih =>
    rw [ProofLabel.label_sumL] at hn₁ hn₂
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := ih hn₁ hn₂
    exact ⟨.sum X₁ .nil, .sum X₁' .nil, .sum X₂ .nil, .sum X₂' .nil,
      .sumL hf₁ Process.isStd_nil, .sumL hf₂ Process.isStd_nil, hlink.sumL⟩
  | sumRR _ ih =>
    rw [ProofLabel.label_sumR] at hn₁ hn₂
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := ih hn₁ hn₂
    exact ⟨.sum .nil X₁, .sum .nil X₁', .sum .nil X₂, .sum .nil X₂',
      .sumR hf₁ Process.isStd_nil, .sumR hf₂ Process.isStd_nil, hlink.sumR⟩
  | sumLR _ _ =>
    rw [ProofLabel.label_sumL] at hn₁; rw [ProofLabel.label_sumR] at hn₂
    exact sumLR_freshStepLink avoid
      (ProofLabel.isValid_of_label_ne_tau hn₁) (ProofLabel.isValid_of_label_ne_tau hn₂)
  | sumRL _ _ =>
    rw [ProofLabel.label_sumR] at hn₁; rw [ProofLabel.label_sumL] at hn₂
    exact sumRL_freshStepLink avoid
      (ProofLabel.isValid_of_label_ne_tau hn₁) (ProofLabel.isValid_of_label_ne_tau hn₂)
  | parLL _ ih =>
    rw [ProofLabel.label_parL] at hn₁ hn₂
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := ih hn₁ hn₂
    exact ⟨.par X₁ .nil, .par X₁' .nil, .par X₂ .nil, .par X₂' .nil,
      .parL hf₁ (Process.isStd_nil.not_mem_keys _),
      .parL hf₂ (Process.isStd_nil.not_mem_keys _), hlink.parL⟩
  | parRR _ ih =>
    rw [ProofLabel.label_parR] at hn₁ hn₂
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := ih hn₁ hn₂
    exact ⟨.par .nil X₁, .par .nil X₁', .par .nil X₂, .par .nil X₂',
      .parR hf₁ (Process.isStd_nil.not_mem_keys _),
      .parR hf₂ (Process.isStd_nil.not_mem_keys _), hlink.parR⟩
  | parLR _ _ =>
    rw [ProofLabel.label_parL] at hn₁; rw [ProofLabel.label_parR] at hn₂
    exact parLR_freshStepLink avoid
      (ProofLabel.isValid_of_label_ne_tau hn₁) (ProofLabel.isValid_of_label_ne_tau hn₂)
  | parRL _ _ =>
    rw [ProofLabel.label_parR] at hn₁; rw [ProofLabel.label_parL] at hn₂
    exact parRL_freshStepLink avoid
      (ProofLabel.isValid_of_label_ne_tau hn₁) (ProofLabel.isValid_of_label_ne_tau hn₂)
  | syncParLL _ _ | syncParLR _ _ => exact absurd (ProofLabel.label_sync _ _) hn₂
  | syncParRL _ _ | syncParRR _ _ | syncSync _ _ _ _ =>
    exact absurd (ProofLabel.label_sync _ _) hn₁

/-- Base-phase configuration for two proof labels `θ₁` and `θ₂`: there exist forward transitions
`FStep X₁ θ₁ X₁'` and `FStep X₂' θ₂ X₂` whose sources `X₁` and `X₂'` are either identical or
joined by a single combined transition, with at least one of `X₁` and `X₂'` standard. -/
def MaxOneStep (θ₁ θ₂ : ProofLabel N) : Prop :=
  ∃ X₁ X₁' X₂ X₂' : Process N,
    FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧
      (X₁ = X₂' ∨ ∃ θm : ProofLabel N, Step X₁ θm X₂') ∧
      (X₁.IsStd ∨ X₂'.IsStd)

/-- Unfolding characterization of `MaxOneStep`. -/
theorem maxOneStep_def (θ₁ θ₂ : ProofLabel N) :
    MaxOneStep θ₁ θ₂ ↔
      ∃ X₁ X₁' X₂ X₂' : Process N,
        FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧
          (X₁ = X₂' ∨ ∃ θm : ProofLabel N, Step X₁ θm X₂') ∧
          (X₁.IsStd ∨ X₂'.IsStd) := Iff.rfl

/-- Any two connected proof labels whose underlying communication labels are distinct from `tau`
admit forward transitions from identical or one-step-adjacent processes, at least one of which is
standard. -/
theorem ProofLabel.Conn.exists_fstep_max_one_step {θ₁ θ₂ : ProofLabel N}
    (hn₁ : θ₁.label ≠ .tau) (hn₂ : θ₂.label ≠ .tau) (hc : θ₁.Conn θ₂) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧
        (X₁ = X₂' ∨ ∃ θm : ProofLabel N, Step X₁ θm X₂') ∧
        (X₁.IsStd ∨ X₂'.IsStd) := by
  obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := exists_freshStepLink_of_conn ∅ hn₁ hn₂ hc
  exact ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink.eq_or_step, hlink.isStd_or⟩

/-- Connected non-`tau` proof labels satisfy `MaxOneStep`. -/
theorem ProofLabel.Conn.maxOneStep {θ₁ θ₂ : ProofLabel N}
    (hn₁ : θ₁.label ≠ .tau) (hn₂ : θ₂.label ≠ .tau) (hc : θ₁.Conn θ₂) :
    MaxOneStep θ₁ θ₂ :=
  ProofLabel.Conn.exists_fstep_max_one_step hn₁ hn₂ hc

/-- Every `MaxOneStep` configuration yields reachable forward transitions joined by a path between
their sources. -/
theorem MaxOneStep.exists_fstep_connected {θ₁ θ₂ : ProofLabel N} (h : MaxOneStep θ₁ θ₂) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      X₁.IsReachable ∧ FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧ Path X₁ X₂' := by
  obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, heq_or_step, hstd⟩ := h
  rcases heq_or_step with rfl | ⟨θm, hs⟩
  · have hstd₁ : X₁.IsStd := hstd.elim id id
    exact ⟨X₁, X₁', X₂, X₁, hstd₁.isReachable, hf₁, hf₂, .refl X₁⟩
  · have hr₁ : X₁.IsReachable :=
      hstd.elim Process.IsStd.isReachable (fun hstd₂ ↦ hstd₂.isReachable.of_step hs.symm)
    exact ⟨X₁, X₁', X₂, X₂', hr₁, hf₁, hf₂, hs.toPath⟩

/-! ### 3. General Forward Strategy and Connected-Transition Realization -/

/-- For any two valid proof labels `θ₁` and `θ₂` with `θ₁.Conn θ₂`, there exist forward transitions
`FStep X₁ θ₁ X₁'` and `FStep X₂' θ₂ X₂` with `X₁` reachable and `Path X₁ X₂'`. -/
theorem ProofLabel.Conn.exists_fstep_connected {θ₁ θ₂ : ProofLabel N}
    (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) (hc : θ₁.Conn θ₂) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      X₁.IsReachable ∧ FStep X₁ θ₁ X₁' ∧ FStep X₂' θ₂ X₂ ∧ Path X₁ X₂' := by
  induction hc with
  | actL α k _ =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := actL_freshStepLink α k ∅ h₂
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | actR _ α k =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := actR_freshStepLink α k ∅ h₁
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | sumLL _ ih =>
    obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
      ih (ProofLabel.isValid_sumL_iff.mp h₁) (ProofLabel.isValid_sumL_iff.mp h₂)
    exact ⟨.sum X₁ .nil, .sum X₁' .nil, .sum X₂ .nil, .sum X₂' .nil,
      Process.IsReachable.sum_of_isStd_right hr Process.isStd_nil,
      .sumL hf₁ Process.isStd_nil, .sumL hf₂ Process.isStd_nil,
      Path.sumL_of_isStd Process.isStd_nil hp⟩
  | sumRR _ ih =>
    obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
      ih (ProofLabel.isValid_sumR_iff.mp h₁) (ProofLabel.isValid_sumR_iff.mp h₂)
    exact ⟨.sum .nil X₁, .sum .nil X₁', .sum .nil X₂, .sum .nil X₂',
      Process.IsReachable.sum_of_isStd_left Process.isStd_nil hr,
      .sumR hf₁ Process.isStd_nil, .sumR hf₂ Process.isStd_nil,
      Path.sumR_of_isStd Process.isStd_nil hp⟩
  | sumLR _ _ =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := sumLR_freshStepLink ∅
      (ProofLabel.isValid_sumL_iff.mp h₁) (ProofLabel.isValid_sumR_iff.mp h₂)
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | sumRL _ _ =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := sumRL_freshStepLink ∅
      (ProofLabel.isValid_sumR_iff.mp h₁) (ProofLabel.isValid_sumL_iff.mp h₂)
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | parLL _ ih =>
    obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
      ih (ProofLabel.isValid_parL_iff.mp h₁) (ProofLabel.isValid_parL_iff.mp h₂)
    exact ⟨.par X₁ .nil, .par X₁' .nil, .par X₂ .nil, .par X₂' .nil,
      Process.IsReachable.par_of_isStd_right hr Process.isStd_nil,
      .parL hf₁ (Process.isStd_nil.not_mem_keys _),
      .parL hf₂ (Process.isStd_nil.not_mem_keys _),
      Path.parL_of_isStd Process.isStd_nil hp⟩
  | parRR _ ih =>
    obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
      ih (ProofLabel.isValid_parR_iff.mp h₁) (ProofLabel.isValid_parR_iff.mp h₂)
    exact ⟨.par .nil X₁, .par .nil X₁', .par .nil X₂, .par .nil X₂',
      Process.IsReachable.par_of_isStd_left Process.isStd_nil hr,
      .parR hf₁ (Process.isStd_nil.not_mem_keys _),
      .parR hf₂ (Process.isStd_nil.not_mem_keys _),
      Path.parR_of_isStd Process.isStd_nil hp⟩
  | parLR _ _ =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := parLR_freshStepLink ∅
      (ProofLabel.isValid_parL_iff.mp h₁) (ProofLabel.isValid_parR_iff.mp h₂)
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | parRL _ _ =>
    obtain ⟨X₁, X₁', X₂, X₂', hf₁, hf₂, hlink⟩ := parRL_freshStepLink ∅
      (ProofLabel.isValid_parR_iff.mp h₁) (ProofLabel.isValid_parL_iff.mp h₂)
    exact ⟨X₁, X₁', X₂, X₂', hlink.isReachable_left, hf₁, hf₂, hlink.toPath⟩
  | syncParLL _ ih =>
    obtain ⟨A, A', BL, BL', hrA, hfA, hfBL, hp⟩ :=
      ih (ProofLabel.isValid_parL_iff.mp h₁) h₂.sync_left
    obtain ⟨hstdR, R', hfR⟩ := ProofLabel.stronglyRealises_realizer h₂.sync_right
    exact ⟨.par A _, .par A' _, .par BL R', .par BL' _,
      Process.IsReachable.par_of_isStd_right hrA hstdR,
      .parL hfA (hstdR.not_mem_keys _),
      .syn hfBL hfR h₂.sync_label_compl h₂.sync_key_eq,
      Path.parL_of_isStd hstdR hp⟩
  | syncParLR _ ih =>
    obtain ⟨A, A', BR, BR', hrA, hfA, hfBR, hp⟩ :=
      ih (ProofLabel.isValid_parR_iff.mp h₁) h₂.sync_right
    obtain ⟨hstdL, L', hfL⟩ := ProofLabel.stronglyRealises_realizer h₂.sync_left
    exact ⟨.par _ A, .par _ A', .par L' BR, .par _ BR',
      Process.IsReachable.par_of_isStd_left hstdL hrA,
      .parR hfA (hstdL.not_mem_keys _),
      .syn hfL hfBR h₂.sync_label_compl h₂.sync_key_eq,
      Path.parR_of_isStd hstdL hp⟩
  | syncParRL _ ih =>
    obtain ⟨AL, AL', B, B', hrAL, hfAL, hfB, hp⟩ :=
      ih h₁.sync_left (ProofLabel.isValid_parL_iff.mp h₂)
    obtain ⟨hstdR, R', hfR⟩ := ProofLabel.stronglyRealises_realizer h₁.sync_right
    exact ⟨.par AL _, .par AL' R', .par B _, .par B' _,
      Process.IsReachable.par_of_isStd_right hrAL hstdR,
      .syn hfAL hfR h₁.sync_label_compl h₁.sync_key_eq,
      .parL hfB (hstdR.not_mem_keys _),
      Path.parL_of_isStd hstdR hp⟩
  | syncParRR _ ih =>
    obtain ⟨AR, AR', B, B', hrAR, hfAR, hfB, hp⟩ :=
      ih h₁.sync_right (ProofLabel.isValid_parR_iff.mp h₂)
    obtain ⟨hstdL, L', hfL⟩ := ProofLabel.stronglyRealises_realizer h₁.sync_left
    exact ⟨.par _ AR, .par L' AR', .par _ B, .par _ B',
      Process.IsReachable.par_of_isStd_left hstdL hrAR,
      .syn hfL hfAR h₁.sync_label_compl h₁.sync_key_eq,
      .parR hfB (hstdL.not_mem_keys _),
      Path.parR_of_isStd hstdL hp⟩
  | syncSync hc₁ hc₂ _ _ =>
    have hcpl₁ := h₁.sync_label_compl
    have hcpl₂ := h₂.sync_label_compl
    obtain ⟨A₁, A₁', B₁, B₁', hfA₁, hfB₁, hlink₁⟩ :=
      exists_freshStepLink_of_conn ∅ hcpl₁.ne_tau_left hcpl₂.ne_tau_left hc₁
    obtain ⟨A₂, A₂', B₂, B₂', hfA₂, hfB₂, hlink₂⟩ :=
      exists_freshStepLink_of_conn (A₁.keys ∪ B₁'.keys) hcpl₁.ne_tau_right hcpl₂.ne_tau_right hc₂
    obtain ⟨hrPar, hpPar⟩ := FreshStepLink.par_reachable_and_path hlink₁ hlink₂
    exact ⟨.par A₁ A₂, .par A₁' A₂', .par B₁ B₂, .par B₁' B₂',
      hrPar, .syn hfA₁ hfA₂ hcpl₁ h₁.sync_key_eq, .syn hfB₁ hfB₂ hcpl₂ h₂.sync_key_eq, hpPar⟩

/-- For any two valid connected proof labels `θ₁` and `θ₂`, there exist bundled transitions `t₁`
and `t₂` with labels `θ₁` and `θ₂`, reachable source `t₁.src`, and `t₁.Connected t₂`. -/
theorem ProofLabel.Conn.exists_connected_transitions {θ₁ θ₂ : ProofLabel N}
    (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) (hc : θ₁.Conn θ₂) :
    ∃ t₁ t₂ : Transition N,
      t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.src.IsReachable ∧ t₁.Connected t₂ := by
  obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
    ProofLabel.Conn.exists_fstep_connected h₁ h₂ hc
  exact ⟨.bwd hf₁.toBStep, .fwd hf₂, rfl, rfl, hr.of_step hf₁.toStep,
    (Transition.connected_def _ _).mpr hp⟩

/-- Unbundled counterpart of `ProofLabel.Conn.exists_connected_transitions`: any two valid
connected proof labels are realized by `StepConnected` transitions from a reachable process. -/
theorem ProofLabel.Conn.exists_stepConnected {θ₁ θ₂ : ProofLabel N}
    (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) (hc : θ₁.Conn θ₂) :
    ∃ X₁ X₁' X₂ X₂' : Process N,
      X₁.IsReachable ∧ StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂' := by
  obtain ⟨X₁, X₁', X₂, X₂', hr, hf₁, hf₂, hp⟩ :=
    ProofLabel.Conn.exists_fstep_connected h₁ h₂ hc
  exact ⟨X₁', X₁, X₂', X₂, hr.of_step hf₁.toStep,
    (stepConnected_def _ _ _ _ _ _).mpr ⟨.bwd hf₁.toBStep, .fwd hf₂, hp⟩⟩

/-! ### 4. Biconditional Characterizations on Incremental and Canonical Proof Labels -/

/-- Two valid incremental proof labels are connected if and only if they label a connected pair of
bundled transitions with reachable source. -/
theorem ProofLabel.conn_iff_exists_connected_transitions {θ₁ θ₂ : ProofLabel N}
    (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) :
    θ₁.Conn θ₂ ↔
      ∃ t₁ t₂ : Transition N,
        t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.src.IsReachable ∧ t₁.Connected t₂ :=
  ⟨fun hc ↦ ProofLabel.Conn.exists_connected_transitions h₁ h₂ hc,
    fun ⟨_, _, hlbl₁, hlbl₂, _, hconn⟩ ↦ hlbl₁ ▸ hlbl₂ ▸ Transition.Connected.conn hconn⟩

/-- Two valid incremental proof labels are connected if and only if they label some connected pair
of bundled transitions. -/
theorem ProofLabel.conn_iff_exists_connected_transitions_unrestricted {θ₁ θ₂ : ProofLabel N}
    (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) :
    θ₁.Conn θ₂ ↔
      ∃ t₁ t₂ : Transition N, t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.Connected t₂ :=
  ⟨fun hc ↦
    let ⟨t₁, t₂, hl₁, hl₂, _, hconn⟩ := ProofLabel.Conn.exists_connected_transitions h₁ h₂ hc
    ⟨t₁, t₂, hl₁, hl₂, hconn⟩,
    fun ⟨_, _, hlbl₁, hlbl₂, hconn⟩ ↦ hlbl₁ ▸ hlbl₂ ▸ Transition.Connected.conn hconn⟩

/-- Joint validity and connectivity characterization on arbitrary incremental proof labels:
`θ₁` and `θ₂` are both valid and connected if and only if they label a connected pair of bundled
transitions with reachable source. -/
theorem ProofLabel.valid_and_conn_iff_exists_connected_transitions {θ₁ θ₂ : ProofLabel N} :
    (θ₁.IsValid ∧ θ₂.IsValid ∧ θ₁.Conn θ₂) ↔
      ∃ t₁ t₂ : Transition N,
        t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.src.IsReachable ∧ t₁.Connected t₂ :=
  ⟨fun ⟨h₁, h₂, hc⟩ ↦ ProofLabel.Conn.exists_connected_transitions h₁ h₂ hc,
    fun ⟨t₁, t₂, hl₁, hl₂, _, hconn⟩ ↦
      ⟨hl₁ ▸ t₁.isValid, hl₂ ▸ t₂.isValid, hl₁ ▸ hl₂ ▸ Transition.Connected.conn hconn⟩⟩

namespace CanonicalProofLabel

/-- Connected canonical proof labels are always realized by a connected pair of bundled transitions
with reachable source. -/
theorem Conn.exists_connected_transitions {c₁ c₂ : CanonicalProofLabel N} (hc : c₁.Conn c₂) :
    ∃ t₁ t₂ : Transition N,
      t₁.label = c₁.toProofLabel ∧ t₂.label = c₂.toProofLabel ∧
        t₁.src.IsReachable ∧ t₁.Connected t₂ :=
  ProofLabel.Conn.exists_connected_transitions
    c₁.isValid_toProofLabel c₂.isValid_toProofLabel (conn_iff.mp hc)

/-- Biconditional equivalence between syntactic connectivity of canonical proof labels and the
existence of reachable connected transitions carrying their encodings. -/
theorem conn_iff_exists_connected_transitions {c₁ c₂ : CanonicalProofLabel N} :
    c₁.Conn c₂ ↔
      ∃ t₁ t₂ : Transition N,
        t₁.label = c₁.toProofLabel ∧ t₂.label = c₂.toProofLabel ∧
          t₁.src.IsReachable ∧ t₁.Connected t₂ :=
  ⟨Conn.exists_connected_transitions,
    fun ⟨_, _, hl₁, hl₂, _, hconn⟩ ↦ conn_iff.mpr (hl₁ ▸ hl₂ ▸ Transition.Connected.conn hconn)⟩

/-- Reachability-free biconditional equivalence between syntactic connectivity of canonical proof
labels and the existence of connected transitions carrying their encodings. -/
theorem conn_iff_exists_connected_transitions_unrestricted {c₁ c₂ : CanonicalProofLabel N} :
    c₁.Conn c₂ ↔
      ∃ t₁ t₂ : Transition N,
        t₁.label = c₁.toProofLabel ∧ t₂.label = c₂.toProofLabel ∧ t₁.Connected t₂ :=
  ⟨fun hc ↦ let ⟨t₁, t₂, hl₁, hl₂, _, hconn⟩ := Conn.exists_connected_transitions hc
    ⟨t₁, t₂, hl₁, hl₂, hconn⟩,
    fun ⟨_, _, hl₁, hl₂, hconn⟩ ↦ conn_iff.mpr (hl₁ ▸ hl₂ ▸ Transition.Connected.conn hconn)⟩

end CanonicalProofLabel

/-! ### 5. Sharpness Witnesses and Multi-Operator Intended-Domain Example -/

/-- No bundled transition can carry an invalid incremental proof label. -/
theorem not_exists_transition_of_not_isValid {θ : ProofLabel N} (h : ¬ θ.IsValid) :
    ¬ ∃ t : Transition N, t.label = θ :=
  fun ⟨t, hlbl⟩ ↦ h (hlbl ▸ t.isValid)

/-- If `θ₁` is invalid, no connected pair of bundled transitions can have labels `θ₁` and `θ₂`,
even when `θ₁.Conn θ₂` holds. -/
theorem not_exists_connected_transitions_of_not_isValid_left {θ₁ θ₂ : ProofLabel N}
    (h₁ : ¬ θ₁.IsValid) :
    ¬ ∃ t₁ t₂ : Transition N, t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.Connected t₂ :=
  fun ⟨t₁, _, hl₁, _, _⟩ ↦ h₁ (hl₁ ▸ t₁.isValid)

/-- If `θ₂` is invalid, no connected pair of bundled transitions can have labels `θ₁` and `θ₂`,
even when `θ₁.Conn θ₂` holds. -/
theorem not_exists_connected_transitions_of_not_isValid_right {θ₁ θ₂ : ProofLabel N}
    (h₂ : ¬ θ₂.IsValid) :
    ¬ ∃ t₁ t₂ : Transition N, t₁.label = θ₁ ∧ t₂.label = θ₂ ∧ t₁.Connected t₂ :=
  fun ⟨_, t₂, _, hl₂, _⟩ ↦ h₂ (hl₂ ▸ t₂.isValid)

/-- Concrete sharpness witness for `IsValid` in `ProofLabel.Conn.exists_connected_transitions`:
`base (inp a) 0` is valid and connected to the ill-formed synchronization
`sync (base (inp a) 0) (base (inp a) 0)`, yet no connected transitions realize the pair. -/
theorem invalidSync_conn_without_transitions (a : N) :
    (ProofLabel.base (.inp a) 0).IsValid ∧
      ¬ (ProofLabel.sync (.base (.inp a) 0) (.base (.inp a) 0)).IsValid ∧
      (ProofLabel.base (.inp a) 0).Conn (.sync (.base (.inp a) 0) (.base (.inp a) 0)) ∧
      ¬ ∃ t₁ t₂ : Transition N,
          t₁.label = .base (.inp a) 0 ∧
            t₂.label = .sync (.base (.inp a) 0) (.base (.inp a) 0) ∧
            t₁.Connected t₂ :=
  ⟨by simp, by simp, by simp, not_exists_connected_transitions_of_not_isValid_right (by simp)⟩

/-- Strictness witness for `Transition.Connected.conn`: there exist connected transitions with
distinct proof labels starting from an unreachable process, showing that omitting `IsReachable`
genuinely broadens the scope of `Transition.Connected.conn`. -/
theorem exists_unreachable_connected_transitions (a b : N) :
    ∃ t₁ t₂ : Transition N,
      ¬ t₁.src.IsReachable ∧ t₁.label ≠ t₂.label ∧ t₁.Connected t₂ ∧
        t₁.label.Conn t₂.label := by
  let U : Process N := .par (.kpref (.inp a) 0 .nil) (.kpref (.inp a) 0 .nil)
  have hU_keys : (1 : Key) ∉ U.keys := by simp [U]
  have hU_keys2 : (2 : Key) ∉ U.keys := by simp [U]
  have hf₁ : FStep (.par U (.pref (.inp b) .nil)) (.parR (.base (.inp b) 1))
      (.par U (.kpref (.inp b) 1 .nil)) :=
    .parR (.pref Process.isStd_nil) hU_keys
  have hf₂ : FStep (.par U (.pref (.inp b) .nil)) (.parR (.base (.inp b) 2))
      (.par U (.kpref (.inp b) 2 .nil)) :=
    .parR (.pref Process.isStd_nil) hU_keys2
  let t₁ : Transition N := .fwd hf₁
  let t₂ : Transition N := .fwd hf₂
  have hconn : t₁.Connected t₂ := (Transition.connected_def _ _).mpr hf₁.toBStep.toPath
  have hunreach : ¬ t₁.src.IsReachable := fun hr ↦
    not_isReachable_par_same_key a a 0 hr.of_par_left
  exact ⟨t₁, t₂, hunreach, by simp [t₁, t₂], hconn, Transition.Connected.conn hconn⟩

/-- Standard multi-operator process `((a.b.0) | (bar(a).0 | c.0)) \ a` combining channel
restriction, parallel composition, and sequential prefixing. -/
def restrictedSyncInit (a b c : N) : Process N :=
  .nu a (.par (.pref (.inp a) (.pref (.inp b) .nil))
    (.par (.pref (.out a) .nil) (.pref (.inp c) .nil)))

/-- Intermediate process reached from `restrictedSyncInit a b c` after synchronizing on restricted
channel `a` with key `0`. -/
def restrictedSyncAfterA (a b c : N) : Process N :=
  .nu a (.par (.kpref (.inp a) 0 (.pref (.inp b) .nil))
    (.par (.kpref (.out a) 0 .nil) (.pref (.inp c) .nil)))

/-- Proof label for the restricted synchronization on channel `a` with key `0` in
`restrictedSyncInit`. -/
def restrictedSyncLabelA (a : N) : ProofLabel N :=
  .sync (.base (.inp a) 0) (.parL (.base (.out a) 0))

/-- Forward synchronization step of `restrictedSyncInit a b c` on restricted channel `a`. -/
theorem fstep_restrictedSyncInit (a b c : N) :
    FStep (restrictedSyncInit a b c) (restrictedSyncLabelA a) (restrictedSyncAfterA a b c) :=
  .nu (.syn (.pref (by simp)) (.parL (.pref Process.isStd_nil) (by simp))
    (Label.isCompl_inp_out a) rfl) (by simp [restrictedSyncLabelA])

/-- Non-degenerate intended-domain witness under channel restriction: from
`restrictedSyncAfterA a b c`, the sequential continuation on `b` (when `b ≠ a`) is connected to and
causally dependent with the preceding restricted synchronization, whereas the concurrent action on
`c` (when `c ≠ a`) is connected to and causally independent of both. -/
theorem restrictedSync_connected_dep_and_indep {a b c : N} (hab : b ≠ a) (hca : c ≠ a) :
    ∃ t_sync t_b t_c : Transition N,
      t_sync.src = restrictedSyncInit a b c ∧
        t_sync.src.IsReachable ∧
        t_sync.Connected t_b ∧
        t_sync.Connected t_c ∧
        t_b.rev.Connected t_c ∧
        t_sync.label.Dep t_b.label ∧
        t_sync.label.Indep t_c.label ∧
        t_b.label.Indep t_c.label := by
  have hf_sync := fstep_restrictedSyncInit a b c
  have hf_b : FStep (restrictedSyncAfterA a b c) (.parL (.base (.inp b) 1))
      (.nu a (.par (.kpref (.inp a) 0 (.kpref (.inp b) 1 .nil))
        (.par (.kpref (.out a) 0 .nil) (.pref (.inp c) .nil)))) :=
    .nu (.parL (.kpref (.pref Process.isStd_nil) (by simp)) (by simp)) (by simp [hab])
  have hf_c : FStep (restrictedSyncAfterA a b c) (.parR (.parR (.base (.inp c) 2)))
      (.nu a (.par (.kpref (.inp a) 0 (.pref (.inp b) .nil))
        (.par (.kpref (.out a) 0 .nil) (.kpref (.inp c) 2 .nil)))) :=
    .nu (.parR (.parR (.pref Process.isStd_nil) (by simp)) (by simp)) (by simp [hca])
  have hstd_init : (restrictedSyncInit a b c).IsStd := by simp [restrictedSyncInit]
  refine ⟨.fwd hf_sync, .fwd hf_b, .fwd hf_c, rfl, hstd_init.isReachable,
    (Transition.connected_def _ _).mpr (.refl _),
    (Transition.connected_def _ _).mpr (.refl _),
    (Transition.connected_def _ _).mpr (.refl _), ?_, ?_, ?_⟩
  · simp [restrictedSyncLabelA]
  · simp [restrictedSyncLabelA]
  · simp

/-- $\alpha$-equivalent restriction sources `(a.0 | bar(a).0)\a` and `(b.0 | bar(b).0)\b` admit
connected synchronization transitions with distinct channel proof labels, witnessing `Connected`
across $\alpha$-conversion. -/
theorem alpha_transitions_connected (a b : N) (k₁ k₂ : Key) :
    ∃ t₁ t₂ : Transition N,
      t₁.src = Process.nu a (.par (.pref (.inp a) .nil) (.pref (.out a) .nil)) ∧
        t₂.src = Process.nu b (.par (.pref (.inp b) .nil) (.pref (.out b) .nil)) ∧
        t₁.label = .sync (.base (.inp a) k₁) (.base (.out a) k₁) ∧
        t₂.label = .sync (.base (.inp b) k₂) (.base (.out b) k₂) ∧
        t₁.Connected t₂ ∧ t₁.label.Conn t₂.label := by
  classical
  have hf₁ :
      FStep (Process.nu a (.par (.pref (.inp a) .nil) (.pref (.out a) .nil)))
        (.sync (.base (.inp a) k₁) (.base (.out a) k₁))
        (Process.nu a (.par (.kpref (.inp a) k₁ .nil) (.kpref (.out a) k₁ .nil))) :=
    .nu (.syn (.pref Process.isStd_nil) (.pref Process.isStd_nil)
      (Label.isCompl_inp_out a) rfl) (by simp)
  have hf₂ :
      FStep (Process.nu b (.par (.pref (.inp b) .nil) (.pref (.out b) .nil)))
        (.sync (.base (.inp b) k₂) (.base (.out b) k₂))
        (Process.nu b (.par (.kpref (.inp b) k₂ .nil) (.kpref (.out b) k₂ .nil))) :=
    .nu (.syn (.pref Process.isStd_nil) (.pref Process.isStd_nil)
      (Label.isCompl_inp_out b) rfl) (by simp)
  have heq :
      Process.nu a (.par (.pref (.inp a) .nil) (.pref (.out a) .nil)) =
        Process.nu b (.par (.pref (.inp b) .nil) (.pref (.out b) .nil)) := by
    have hnb : ¬ (Process.par (.pref (.inp a) .nil) (.pref (.out a) .nil)).IsFree b ∨ b = a := by
      by_cases hba : b = a
      · exact Or.inr hba
      · exact Or.inl (by simp [Ne.symm hba])
    simpa using Process.nu_alpha hnb
  let t₁ : Transition N := .fwd hf₁
  let t₂ : Transition N := .fwd hf₂
  have hconn : t₁.Connected t₂ :=
    (Transition.connected_def _ _).mpr (by simpa [t₁, t₂, heq] using hf₁.toBStep.toPath)
  exact ⟨t₁, t₂, rfl, rfl, rfl, rfl, hconn, Transition.Connected.conn hconn⟩

end Papers.arxiv_2508_13612
