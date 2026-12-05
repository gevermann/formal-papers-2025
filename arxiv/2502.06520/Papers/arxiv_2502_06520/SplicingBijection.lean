module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06520.TrajectoryDecomposition
import Mathlib.Tactic.LinearCombination

/-!
# Splicing Bijection and Trajectory Weight Cancellation

Formalization of the weight-cancellation bijection (Lemma 3.3, Figure 5), the splicing bijection
`φ : T₁ × T₂ ≃ Z₁ ⊕ Z₂` with its signed weight identities (Figures 6--7, Equations (1)--(3)), and
the sharp repaired trajectory-weight difference formula together with a minimal counterexample to
the literal endpoint typo in Lemma 3.4 from `boundary.tex`
(`arXiv:2502.06520`), Section 3. All proofs use standard Lean axioms only.
-/

public section
noncomputable section
namespace Papers.arxiv_2502_06520
open TauCeti.SetLike (Face)
open AbstractSimplicialComplex
universe u v

/-! ### 1. Local trajectory utilities -/

section Helpers
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private theorem sp_app {V' : Set K.FacePair} {a b c : K.RealizationCell (m + 1)}
    (T₁ : K.Trajectory V' a b) (T₂ : K.Trajectory V' b c) :
    (T₁.append T₂).stepPairs = T₁.stepPairs ++ T₂.stepPairs := by
  induction T₁ with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) (ih T₂)

private theorem sp_appSt {V' : Set K.FacePair} {a b : K.RealizationCell (m + 1)}
    {τ : K.RealizationCell m} (T : K.Trajectory V' a b) (S : K.StepTrajectory V' b τ) :
    (T.appendStep S).init.stepPairs = T.stepPairs ++ S.init.stepPairs := sp_app T S.init

private theorem st_sp {V' : Set K.FacePair} {a b : K.RealizationCell (m + 1)}
    {τ α : K.RealizationCell m} (hs : α.1.1 ⊆ a.1.1) (hu : (α.1, a.1) ∉ V')
    (hp : (α.1, b.1) ∈ V') (r : K.StepTrajectory V' b τ) :
    (StepTrajectory.consCell α hs hu hp r).init.stepPairs = (α.1, b.1) :: r.init.stepPairs := rfl

private theorem st_wt [LinearOrder ι] (R : Type v) [Ring R] {V' : Set K.FacePair}
    {a : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (S : K.StepTrajectory V' a τ) :
    S.weight R = S.init.weight R * S.lastUpper.incidence R τ := rfl

private def sL {V' : Set K.FacePair} {a a' : K.RealizationCell (m + 1)} {τ : K.RealizationCell m}
    (h : a = a') (S : K.StepTrajectory V' a τ) : K.StepTrajectory V' a' τ := h ▸ S

private theorem sp_sL {V' : Set K.FacePair} {a a' : K.RealizationCell (m + 1)}
    {τ : K.RealizationCell m} (h : a = a') (S : K.StepTrajectory V' a τ) :
    (sL h S).init.stepPairs = S.init.stepPairs := by subst h; rfl

private theorem step_heq_of_sp {V' : Set K.FacePair} {a : K.RealizationCell (m + 1)}
    {τ₁ τ₂ : K.RealizationCell m} {T₁ : K.StepTrajectory V' a τ₁}
    {T₂ : K.StepTrajectory V' a τ₂} (hτ : τ₁ = τ₂)
    (hsp : T₁.init.stepPairs = T₂.init.stepPairs) : HEq T₁ T₂ := by
  subst hτ; exact heq_of_eq (StepTrajectory.ext_stepPairs hsp)

private theorem st_len_lo (P₀ : K.StepTrajectory V σ₀ τ₀) :
    P₀.lowerFaces.length = P₀.length + 1 := by
  change (P₀.init.lowerFaces ++ [τ₀.1]).length = P₀.init.length + 1
  rw [List.length_append, Trajectory.length_lowerFaces, List.length_singleton]

private theorem lo_inj (P₀ : K.StepTrajectory V σ₀ τ₀) (hV : K.IsGradientVectorField V) :
    Function.Injective (fun s ↦ (P₀.lowerGet s).1) := fun ⟨i, hi⟩ ⟨j, hj⟩ e ↦ Fin.ext (Fin.mk.inj
  ((List.nodup_iff_injective_getElem.mp (hV.nodup_lowerFaces_stepTrajectory P₀))
    (a₁ := ⟨i, st_len_lo P₀ ▸ hi⟩) (a₂ := ⟨j, st_len_lo P₀ ▸ hj⟩) e))

private theorem mem_V_upperGet (P₀ : K.StepTrajectory V σ₀ τ₀) (hV : K.IsDiscreteVectorField V)
    (hσ₀ : K.IsFieldCritical V σ₀.1) {s : Fin (P₀.length + 1)} {δ : Face K}
    (hp : (δ, (P₀.upperGet s).1) ∈ V) :
    ∃ u : Fin P₀.length, s = u.succ ∧ δ = (P₀.lowerGet u.castSucc).1 := by
  rcases s with ⟨_ | k, hs⟩
  · exact absurd ((congrArg Subtype.val P₀.upperGet_zero) ▸ hp) (hσ₀.2 δ)
  · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hs⟩, rfl, hV.eq_of_mem_right hp (mem_V_fwdEnter P₀ ⟨k, _⟩)⟩

private theorem mem_V_lowerGet (P₀ : K.StepTrajectory V σ₀ τ₀) (hV : K.IsDiscreteVectorField V)
    (hτ₀ : K.IsFieldCritical V τ₀.1) {t : Fin (P₀.length + 1)} {γ : Face K}
    (hp : ((P₀.lowerGet t).1, γ) ∈ V) :
    ∃ u : Fin P₀.length, t = u.castSucc ∧ γ = (P₀.upperGet u.succ).1 := by
  rcases t with ⟨t, ht⟩; by_cases hlt : t < P₀.length
  · exact ⟨⟨t, hlt⟩, rfl, hV.eq_of_mem_left hp (mem_V_fwdEnter P₀ ⟨t, hlt⟩)⟩
  · have hl : (⟨t, ht⟩ : Fin (P₀.length + 1)) = Fin.last P₀.length := Fin.ext (by simp; omega)
    exact absurd ((hl ▸ congrArg Subtype.val P₀.lowerGet_last) ▸ hp) (hτ₀.1 γ)

private theorem upperGet_ne_cancel_crit (hpair : K.IsCancellablePair V σ₀ τ₀)
    {c : K.RealizationCell (m + 1)} (hc : K.IsFieldCritical (K.cancelPair V hpair) c.1)
    (s : Fin (hpair.uniqueTrajectory.length + 1)) :
    c ≠ hpair.uniqueTrajectory.upperGet s := fun e ↦
  (K.cancelPair_def V hpair ▸ hc).2 _
    ((congrArg Subtype.val e.symm) ▸ mem_W_revEnter hpair.uniqueTrajectory s)

private def entersCancelEquiv (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ : K.RealizationCell (m + 1)) (α : K.RealizationCell m) :
    {T : K.StepTrajectory (K.cancelPair V hpair) σ α //
        EntersP0Cleanly hpair.uniqueTrajectory T} ≃
      {T : K.StepTrajectory V σ α // EntersP0Cleanly hpair.uniqueTrajectory T} :=
  entersP0CleanlyEquiv hpair.uniqueTrajectory σ α

private theorem weight_entersCancelEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (hpair : K.IsCancellablePair V σ₀ τ₀) (σ : K.RealizationCell (m + 1))
    (α : K.RealizationCell m) (T) :
    (entersCancelEquiv hpair σ α T).1.weight R = T.1.weight R :=
  weight_entersP0CleanlyEquiv R hpair.uniqueTrajectory σ α T

private def leavesCancelEquiv (hpair : K.IsCancellablePair V σ₀ τ₀)
    (β : K.RealizationCell (m + 1)) (τ : K.RealizationCell m) :
    {S : K.StepTrajectory (K.cancelPair V hpair) β τ //
        LeavesP0Cleanly hpair.uniqueTrajectory S} ≃
      {S : K.StepTrajectory V β τ // LeavesP0Cleanly hpair.uniqueTrajectory S} :=
  leavesP0CleanlyEquiv hpair.uniqueTrajectory β τ

private theorem weight_leavesCancelEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (hpair : K.IsCancellablePair V σ₀ τ₀) (β : K.RealizationCell (m + 1))
    (τ : K.RealizationCell m) (S) :
    (leavesCancelEquiv hpair β τ S).1.weight R = S.1.weight R :=
  weight_leavesP0CleanlyEquiv R hpair.uniqueTrajectory β τ S

private theorem step_V_from_upperGet_to_tau0 (hpair : K.IsCancellablePair V σ₀ τ₀)
    (s : Fin (hpair.uniqueTrajectory.length + 1))
    (S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet s) τ₀) :
    S = hpair.uniqueTrajectory.suffixStepTrajectory s := by
  let P₀ := hpair.uniqueTrajectory
  let P' : K.StepTrajectory V σ₀ τ₀ :=
    sL P₀.upperGet_zero ((fwdSegment P₀ 0 s (Fin.zero_le s)).appendStep S)
  have h1 := congrArg (·.init.stepPairs) ((hpair.eq_uniqueTrajectory P').trans
    (P₀.prefixTrajectory_appendStep_suffixStepTrajectory s).symm)
  rw [sp_sL, sp_appSt, sp_appSt, stepPairs_fwdSegment_zero] at h1
  exact StepTrajectory.ext_stepPairs (List.append_cancel_left h1)

private theorem list_split_eq_len {α : Type*} {p : α → Prop} {l₁ l₂ r₁ r₂ : List α} {x₁ x₂ : α}
    (hx₁ : p x₁) (hx₂ : p x₂) (h₁ : ∀ a ∈ l₁, ¬ p a) (h₂ : ∀ a ∈ l₂, ¬ p a)
    (heq : l₁ ++ x₁ :: r₁ = l₂ ++ x₂ :: r₂) : l₁.length = l₂.length := by
  have chk {a₁ a₂ b₁ b₂ : List α} {y₁ y₂ : α} (hy₁ : p y₁) (ha₂ : ∀ a ∈ a₂, ¬ p a)
      (he : a₁ ++ y₁ :: b₁ = a₂ ++ y₂ :: b₂) (hlt : a₁.length < a₂.length) : False := by
    have h := congrArg (·[a₁.length]?) he
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at h
    exact ha₂ _ (List.getElem_mem hlt) ((Option.some.inj h).symm ▸ hy₁)
  by_contra hne; exact (lt_or_gt_of_ne hne).elim (chk hx₁ h₂ heq) (chk hx₂ h₁ heq.symm)

private theorem lowerFaces_eq_map_fst {V' : Set K.FacePair}
    {x y : K.RealizationCell (m + 1)} :
    ∀ (A : K.Trajectory V' x y), A.lowerFaces = A.stepPairs.map Prod.fst
  | .nil => rfl
  | .cons _ _ _ _ _ r => congrArg (_ :: ·) (lowerFaces_eq_map_fst r)

private theorem sigma_eq_enters {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {c : K.RealizationCell (m + 1)} {t₁ t₂ : Fin (P₀.length + 1)}
    {T₁ : K.StepTrajectory V' c (P₀.lowerGet t₁)} {T₂ : K.StepTrajectory V' c (P₀.lowerGet t₂)}
    {h₁ : EntersP0Cleanly P₀ T₁} {h₂ : EntersP0Cleanly P₀ T₂} (ht : t₁ = t₂) (hT : HEq T₁ T₂) :
    (⟨t₁, ⟨T₁, h₁⟩⟩ : Σ t, {T : K.StepTrajectory V' c (P₀.lowerGet t) // EntersP0Cleanly P₀ T}) =
      ⟨t₂, ⟨T₂, h₂⟩⟩ := by subst ht; cases eq_of_heq hT; rfl

private theorem weight_stepTrajectory_last [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) :
    P₀.weight R = (fwdSegment P₀ 0 (Fin.last P₀.length) (Fin.zero_le _)).weight R *
      (P₀.upperGet (Fin.last P₀.length)).incidence R (P₀.lowerGet (Fin.last P₀.length)) := by
  have hw := congrArg (StepTrajectory.weight R)
    (P₀.prefixTrajectory_appendStep_suffixStepTrajectory (Fin.last P₀.length))
  rw [Trajectory.weight_appendStep, weight_prefixTrajectory_eq_fwdSegment] at hw
  have hlen : (P₀.suffixStepTrajectory (Fin.last P₀.length)).init.length = 0 := by
    have h0 := congrArg StepTrajectory.length
      (P₀.prefixTrajectory_appendStep_suffixStepTrajectory (Fin.last P₀.length))
    rw [Trajectory.length_appendStep, P₀.length_prefixTrajectory] at h0
    change P₀.length + (P₀.suffixStepTrajectory (Fin.last P₀.length)).init.length = P₀.length at h0
    omega
  have hsuf : (P₀.suffixStepTrajectory (Fin.last P₀.length)).weight R =
      (P₀.upperGet (Fin.last P₀.length)).incidence R τ₀ := by
    rcases hS : P₀.suffixStepTrajectory (Fin.last P₀.length) with ⟨lastU, init, hs, hu⟩
    rw [hS] at hlen
    cases init with
    | nil => exact StepTrajectory.weight_single R hs hu
    | cons => simp at hlen
  rw [← hw, hsuf, P₀.lowerGet_last]

private theorem subset_lowerGet_upperGet (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (s : Fin (hpair.uniqueTrajectory.length + 1)) :
    (hpair.uniqueTrajectory.lowerGet s).1.1 ⊆ (hpair.uniqueTrajectory.upperGet s).1.1 :=
  (isDiscreteVectorField_reverseAlong hV hpair.isCritical_upper hpair.isCritical_lower
    hpair.uniqueTrajectory).subset_of_mem (mem_W_revEnter hpair.uniqueTrajectory s)

end Helpers

/-! ### 2. Weight-cancellation bijection between `W`-trajectories to `σ₀` and `V`-steps to `τ₀` -/

section Lemma33
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private structure FirstHitToTau0 (P₀ : K.StepTrajectory V σ₀ τ₀)
    {b : K.RealizationCell (m + 1)} (P : K.StepTrajectory V b τ₀) where
  t₀ : Fin (P₀.length + 1)
  prefixStep : K.StepTrajectory V b (P₀.lowerGet t₀)
  clean : EntersP0Cleanly P₀ prefixStep
  eq_sp :
    if hlt : t₀.1 < P₀.length then
      P.init.stepPairs = prefixStep.init.stepPairs ++
        ((P₀.lowerGet t₀).1, (P₀.upperGet ⟨t₀.1 + 1, Nat.succ_lt_succ hlt⟩).1) ::
          (P₀.suffixStepTrajectory ⟨t₀.1 + 1, Nat.succ_lt_succ hlt⟩).init.stepPairs
    else
      P.init.stepPairs = prefixStep.init.stepPairs

private def splitToTau0 (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀) :
    ∀ {b lastU : K.RealizationCell (m + 1)} (init : K.Trajectory V b lastU)
      (hs : τ₀.1.1 ⊆ lastU.1.1) (hu : (τ₀.1, lastU.1) ∉ V),
      (∀ s, b ≠ hpair.uniqueTrajectory.upperGet s) →
      FirstHitToTau0 hpair.uniqueTrajectory ⟨lastU, init, hs, hu⟩
  | b, _, .nil, hs, hu, hb =>
    let P₀ := hpair.uniqueTrajectory
    have hτ : τ₀ = P₀.lowerGet (Fin.last P₀.length) := P₀.lowerGet_last.symm
    ⟨Fin.last P₀.length,
      ⟨b, .nil, congrArg (·.1.1) hτ ▸ hs, congrArg Subtype.val hτ ▸ hu⟩,
      ⟨fun β hβ s e ↦ hb s ((List.mem_singleton.mp hβ) ▸ e), fun _ h ↦ by cases h⟩,
      by rw [dite_eq_right (fun h ↦ absurd h (by simp [P₀]))]⟩
  | b, lastU, .cons (β₁ := β₁) α hs₀ hc₀ hu₀ hp₀ r, hs, hu, hb => by
    classical
    let P₀ := hpair.uniqueTrajectory
    by_cases hα : ∃ t₀, α = (P₀.lowerGet t₀).1
    · let t₀ := hα.choose; have ht₀ : α = (P₀.lowerGet t₀).1 := hα.choose_spec
      have hex := mem_V_lowerGet P₀ hV.1 hpair.isCritical_lower (ht₀ ▸ hp₀)
      have hlt : t₀.1 < P₀.length := let ⟨u, htu, _⟩ := hex; htu ▸ u.2
      have hβe : β₁ = P₀.upperGet ⟨t₀.1 + 1, Nat.succ_lt_succ hlt⟩ :=
        let ⟨u, htu, hβ⟩ := hex
        Subtype.ext (hβ.trans (congrArg (fun x ↦ (P₀.upperGet x).1)
          (Fin.ext (congrArg (· + 1) (congrArg Fin.val htu.symm)))))
      have hS := step_V_from_upperGet_to_tau0 hpair ⟨t₀.1 + 1, Nat.succ_lt_succ hlt⟩
        (sL hβe ⟨lastU, r, hs, hu⟩)
      have hrsp : r.stepPairs =
          (P₀.suffixStepTrajectory ⟨t₀.1 + 1, Nat.succ_lt_succ hlt⟩).init.stepPairs := by
        have h1 := congrArg (·.init.stepPairs) hS; rwa [sp_sL] at h1
      refine ⟨t₀, .single b (P₀.lowerGet t₀) (ht₀ ▸ hs₀) (ht₀ ▸ hu₀),
        ⟨fun β hβ s e ↦ hb s ((List.mem_singleton.mp hβ) ▸ e), fun _ h ↦ by cases h⟩, ?_⟩
      rw [dite_eq_left hlt]
      change (α, β₁.1) :: r.stepPairs = [] ++ _ :: _
      rw [List.nil_append, ht₀, Subtype.val_inj.mpr hβe, hrsp]
    · have hβ₁ : ∀ s, β₁ ≠ P₀.upperGet s := fun s e ↦
        let ⟨u, _, hδ⟩ := mem_V_upperGet P₀ hV.1 hpair.isCritical_upper (e ▸ hp₀)
        hα ⟨u.castSucc, hδ⟩
      let fh := splitToTau0 hV hpair r hs hu hβ₁
      refine ⟨fh.t₀, .consCell ⟨α, Nat.succ.inj (hc₀.symm.trans b.2)⟩ hs₀ hu₀ hp₀ fh.prefixStep,
        ⟨fun β hβ s e ↦ (List.mem_cons.mp hβ).elim (fun e' ↦ hb s (e' ▸ e))
          (fh.clean.1 β · s e), fun γ hγ t e ↦ (List.mem_cons.mp hγ).elim
            (fun e' ↦ hα ⟨t, e'.symm.trans e⟩) (fh.clean.2 γ · t e)⟩, ?_⟩
      by_cases hlt : fh.t₀.1 < P₀.length
      · rw [dite_eq_left hlt]
        have h1 := fh.eq_sp; rw [dite_eq_left hlt] at h1
        exact congrArg ((α, β₁.1) :: ·) h1
      · rw [dite_eq_right hlt]
        have h1 := fh.eq_sp; rw [dite_eq_right hlt] at h1
        exact congrArg ((α, β₁.1) :: ·) h1

private def vStepToTau0Inv (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (p : Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
      {T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀) //
        EntersP0Cleanly hpair.uniqueTrajectory T}) :
    K.StepTrajectory V σ_j.1 τ₀ :=
  if hlt : p.1.1 < hpair.uniqueTrajectory.length then
    let u : Fin hpair.uniqueTrajectory.length := ⟨p.1.1, hlt⟩
    p.2.1.init.appendStep (.consCell (hpair.uniqueTrajectory.lowerGet u.castSucc)
      p.2.1.subset_last p.2.1.unpaired_last (mem_V_fwdEnter hpair.uniqueTrajectory u)
      (hpair.uniqueTrajectory.suffixStepTrajectory u.succ))
  else
    have hτ : hpair.uniqueTrajectory.lowerGet p.1 = τ₀ :=
      (congrArg hpair.uniqueTrajectory.lowerGet (Fin.ext (by simp; have := p.1.2; omega))).trans
        hpair.uniqueTrajectory.lowerGet_last
    ⟨p.2.1.lastUpper, p.2.1.init, congrArg (·.1.1) hτ ▸ p.2.1.subset_last,
      congrArg Subtype.val hτ ▸ p.2.1.unpaired_last⟩

/-- Explicit bijection decomposing every `V`-step trajectory from a `W`-critical `(m + 1)`-cell
`σ_j` to `τ₀` at its first entry into `P₀`. -/
def vStepToTau0Equiv (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    K.StepTrajectory V σ_j.1 τ₀ ≃
      Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
        {T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀) //
          EntersP0Cleanly hpair.uniqueTrajectory T} where
  toFun P :=
    let fh := splitToTau0 hV hpair P.init P.subset_last P.unpaired_last
      (upperGet_ne_cancel_crit hpair σ_j.2)
    ⟨fh.t₀, fh.prefixStep, fh.clean⟩
  invFun := vStepToTau0Inv hpair σ_j
  left_inv P := by
    let fh := splitToTau0 hV hpair P.init P.subset_last P.unpaired_last
      (upperGet_ne_cancel_crit hpair σ_j.2)
    apply StepTrajectory.ext_stepPairs
    dsimp only [vStepToTau0Inv]
    by_cases hlt : fh.t₀.1 < hpair.uniqueTrajectory.length
    · rw [dite_eq_left hlt, sp_appSt, st_sp]
      have h1 := fh.eq_sp; rw [dite_eq_left hlt] at h1; exact h1.symm
    · rw [dite_eq_right hlt]
      have h1 := fh.eq_sp; rw [dite_eq_right hlt] at h1; exact h1.symm
  right_inv p := by
    let P₀ := hpair.uniqueTrajectory
    let P := vStepToTau0Inv hpair σ_j p
    let fh := splitToTau0 hV hpair P.init P.subset_last P.unpaired_last
      (upperGet_ne_cancel_crit hpair σ_j.2)
    have hlo_map {V' : Set K.FacePair} {a b : K.RealizationCell (m + 1)}
        (A : K.Trajectory V' a b) : A.lowerFaces = A.stepPairs.map Prod.fst :=
      lowerFaces_eq_map_fst A
    by_cases hp : p.1.1 < hpair.uniqueTrajectory.length
    · have hPsp : P.init.stepPairs = p.2.1.init.stepPairs ++
          ((P₀.lowerGet p.1).1, (P₀.upperGet ⟨p.1.1 + 1, Nat.succ_lt_succ hp⟩).1) ::
            (P₀.suffixStepTrajectory ⟨p.1.1 + 1, Nat.succ_lt_succ hp⟩).init.stepPairs := by
        dsimp only [P, vStepToTau0Inv]; rw [dite_eq_left hp, sp_appSt, st_sp]; rfl
      by_cases hfh : fh.t₀.1 < hpair.uniqueTrajectory.length
      · have hfhsp := fh.eq_sp; rw [dite_eq_left hfh] at hfhsp
        have heq := hfhsp.symm.trans hPsp
        have hlo : fh.prefixStep.init.lowerFaces ++ (P₀.lowerGet fh.t₀).1 ::
            (P₀.suffixStepTrajectory ⟨fh.t₀.1 + 1, Nat.succ_lt_succ hfh⟩).init.lowerFaces =
            p.2.1.init.lowerFaces ++ (P₀.lowerGet p.1).1 ::
            (P₀.suffixStepTrajectory ⟨p.1.1 + 1, Nat.succ_lt_succ hp⟩).init.lowerFaces := by
          simpa [hlo_map] using congrArg (List.map Prod.fst) heq
        have hlen : fh.prefixStep.init.length = p.2.1.init.length := by
          simpa [Trajectory.length_lowerFaces] using list_split_eq_len
            (p := fun γ ↦ ∃ t, γ = (P₀.lowerGet t).1) ⟨fh.t₀, rfl⟩ ⟨p.1, rfl⟩
            (fun γ hγ ⟨t, e⟩ ↦ fh.clean.2 γ hγ t e) (fun γ hγ ⟨t, e⟩ ↦ p.2.2.2 γ hγ t e) hlo
        obtain ⟨hTsp, htail⟩ := List.append_inj heq
          (by rw [Trajectory.length_stepPairs, Trajectory.length_stepPairs, hlen])
        obtain ⟨hh, _⟩ := List.cons.inj htail
        have ht : fh.t₀ = p.1 := lo_inj P₀ hV (Prod.mk.inj hh).1
        exact sigma_eq_enters ht (step_heq_of_sp (congrArg P₀.lowerGet ht) hTsp)
      · exfalso
        have hfhsp := fh.eq_sp; rw [dite_eq_right hfh] at hfhsp
        have hmem : (P₀.lowerGet p.1).1 ∈ fh.prefixStep.init.lowerFaces := by
          rw [hlo_map, ← hfhsp, hPsp, List.map_append, List.map_cons]
          exact List.mem_append_right _ (.head _)
        exact fh.clean.2 _ hmem p.1 rfl
    · have hPsp : P.init.stepPairs = p.2.1.init.stepPairs := by
        dsimp only [P, vStepToTau0Inv]; rw [dite_eq_right hp]
      by_cases hfh : fh.t₀.1 < hpair.uniqueTrajectory.length
      · exfalso
        have hfhsp := fh.eq_sp; rw [dite_eq_left hfh] at hfhsp
        have hmem : (P₀.lowerGet fh.t₀).1 ∈ p.2.1.init.lowerFaces := by
          rw [hlo_map, ← hPsp, hfhsp, List.map_append, List.map_cons]
          exact List.mem_append_right _ (.head _)
        exact p.2.2.2 _ hmem fh.t₀ rfl
      · have hfhsp := fh.eq_sp; rw [dite_eq_right hfh] at hfhsp
        have ht : fh.t₀ = p.1 := Fin.ext (by have := fh.t₀.2; have := p.1.2; omega)
        exact sigma_eq_enters ht (step_heq_of_sp (congrArg P₀.lowerGet ht) (hfhsp.symm.trans hPsp))

/-- Explicit bijection between `W`-trajectories from `σ_j` to `σ₀` and `V`-step trajectories from
`σ_j` to `τ₀`. -/
def wTrajSigma0EquivVStepTau0 (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀ ≃ K.StepTrajectory V σ_j.1 τ₀ :=
  (observation_3_2_part3_equiv hV hpair σ_j).trans <|
    (Equiv.sigmaCongrRight fun t₀ ↦
      entersCancelEquiv hpair σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀)).trans
      (vStepToTau0Equiv hV hpair σ_j).symm

private theorem weight_vStepToTau0Equiv_symm [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (p : Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
      {T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀) //
        EntersP0Cleanly hpair.uniqueTrajectory T}) :
    ((vStepToTau0Equiv hV hpair σ_j).symm p).weight R =
      if hlt : p.1.1 < hpair.uniqueTrajectory.length then
        -(p.2.1.weight R *
          (hpair.uniqueTrajectory.upperGet ⟨p.1.1 + 1, Nat.succ_lt_succ hlt⟩).incidence R
            (hpair.uniqueTrajectory.lowerGet p.1) *
          (hpair.uniqueTrajectory.suffixStepTrajectory
            ⟨p.1.1 + 1, Nat.succ_lt_succ hlt⟩).weight R)
      else p.2.1.weight R := by
  change (vStepToTau0Inv hpair σ_j p).weight R = _
  dsimp only [vStepToTau0Inv]
  by_cases hlt : p.1.1 < hpair.uniqueTrajectory.length
  · rw [dite_eq_left hlt, dite_eq_left hlt, Trajectory.weight_appendStep,
      StepTrajectory.weight_consCell]
    simp only [st_wt, neg_mul, mul_neg, mul_assoc]; rfl
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    have hτ : hpair.uniqueTrajectory.lowerGet p.1 = τ₀ :=
      (congrArg hpair.uniqueTrajectory.lowerGet (Fin.ext (by simp; have := p.1.2; omega))).trans
        hpair.uniqueTrajectory.lowerGet_last
    exact congrArg (p.2.1.init.weight R * p.2.1.lastUpper.incidence R ·) hτ.symm

/-- Forman weight identity for the bijection between `W`-trajectories to `σ₀` and `V`-step
trajectories to `τ₀`. -/
@[simp] theorem weight_wTrajSigma0EquivVStepTau0 [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (P : K.StepTrajectory V σ_j.1 τ₀) :
    ((wTrajSigma0EquivVStepTau0 hV hpair σ_j).symm P).weight R =
      -(hpair.uniqueTrajectory.weight R * P.weight R) := by
  rw [← Trajectory.intCast_intWeight R, ← StepTrajectory.intCast_intWeight R,
    ← StepTrajectory.intCast_intWeight R, ← Int.cast_mul, ← Int.cast_neg]
  congr 1
  change ((wTrajSigma0EquivVStepTau0 hV hpair σ_j).symm P).weight ℤ =
    -(hpair.uniqueTrajectory.weight ℤ * P.weight ℤ)
  let P₀ := hpair.uniqueTrajectory
  let p := vStepToTau0Equiv hV hpair σ_j P
  have hP : P = (vStepToTau0Equiv hV hpair σ_j).symm p :=
    ((vStepToTau0Equiv hV hpair σ_j).symm_apply_apply P).symm
  have hQ : ((wTrajSigma0EquivVStepTau0 hV hpair σ_j).symm P).weight ℤ =
      -(p.2.1.weight ℤ * (P₀.upperGet p.1).incidence ℤ (P₀.lowerGet p.1) *
        (fwdSegment P₀ 0 p.1 (Fin.zero_le p.1)).weight ℤ) := by
    dsimp only [wTrajSigma0EquivVStepTau0, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
    rw [weight_observation_3_2_part3]
    have he : ((entersCancelEquiv hpair σ_j.1 (P₀.lowerGet p.1)).symm p.2).1.weight ℤ =
        p.2.1.weight ℤ := by
      have := weight_entersCancelEquiv ℤ hpair σ_j.1 (P₀.lowerGet p.1)
        ((entersCancelEquiv hpair σ_j.1 (P₀.lowerGet p.1)).symm p.2)
      rw [Equiv.apply_symm_apply] at this; exact this.symm
    exact congrArg (fun x ↦ -(x * _ * _)) he
  rw [hQ, hP, weight_vStepToTau0Equiv_symm ℤ hV hpair σ_j p]
  by_cases hlt : p.1.1 < hpair.uniqueTrajectory.length
  · rw [dite_eq_left hlt]
    let u : Fin P₀.length := ⟨p.1.1, hlt⟩
    have hP0 := weight_stepTrajectory_split ℤ P₀ u
    have hsq1 : (P₀.upperGet u.succ).incidence ℤ (P₀.lowerGet u.castSucc) *
        (P₀.upperGet u.succ).incidence ℤ (P₀.lowerGet u.castSucc) = 1 :=
      RealizationCell.incidence_mul_self_of_subset ℤ (hV.1.subset_of_mem (mem_V_fwdEnter P₀ u))
    have hsq2 : (P₀.suffixStepTrajectory u.succ).weight ℤ *
        (P₀.suffixStepTrajectory u.succ).weight ℤ = 1 :=
      StepTrajectory.weight_mul_self ℤ hV.1 _
    change -(p.2.1.weight ℤ * (P₀.upperGet u.castSucc).incidence ℤ (P₀.lowerGet u.castSucc) *
        (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ) =
      -(P₀.weight ℤ * -(p.2.1.weight ℤ *
        (P₀.upperGet u.succ).incidence ℤ (P₀.lowerGet u.castSucc) *
        (P₀.suffixStepTrajectory u.succ).weight ℤ))
    rw [hP0]
    linear_combination
      p.2.1.weight ℤ * (P₀.upperGet u.castSucc).incidence ℤ (P₀.lowerGet u.castSucc) *
        (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ *
        ((P₀.suffixStepTrajectory u.succ).weight ℤ *
          (P₀.suffixStepTrajectory u.succ).weight ℤ * hsq1 + hsq2)
  · rw [dite_eq_right hlt]
    have hpLast : p.1 = Fin.last P₀.length := Fin.ext (by simp [P₀]; have := p.1.2; omega)
    have hP0 : P₀.weight ℤ = (fwdSegment P₀ 0 p.1 (Fin.zero_le p.1)).weight ℤ *
        (P₀.upperGet p.1).incidence ℤ (P₀.lowerGet p.1) := by
      have hL := weight_stepTrajectory_last ℤ P₀
      generalize hq : p.1 = q at hpLast ⊢
      subst hpLast; exact hL
    rw [hP0]; ring

/-- Weight-sum relation expressing the total weight of `W`-trajectories from `σ_j` to `σ₀` as the
negated `P₀`-weight times the total weight of `V`-step trajectories from `σ_j` to `τ₀`. -/
theorem lemma_3_3 [LinearOrder ι] [Finite ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    ∑ᶠ Q : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀, Q.weight R =
      -(hpair.uniqueTrajectory.weight R) *
        ∑ᶠ P : K.StepTrajectory V σ_j.1 τ₀, P.weight R := by
  have := hV.finite_stepTrajectory σ_j.1 τ₀
  let _ : Fintype (K.StepTrajectory V σ_j.1 τ₀) := Fintype.ofFinite _
  rw [← finsum_comp_equiv (wTrajSigma0EquivVStepTau0 hV hpair σ_j).symm]
  simp only [weight_wTrajSigma0EquivVStepTau0, ← neg_mul]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]

end Lemma33

/-! ### 3. Splicing bijection `φ` and signed weight identities -/

section Splicing
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private def spliceIndexSplit (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    (Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
        {T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀) //
          EntersP0Cleanly hpair.uniqueTrajectory T}) ×
      (Σ s₀ : Fin (hpair.uniqueTrajectory.length + 1),
        {S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet s₀) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S}) ≃
      (Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
          Fin (hpair.uniqueTrajectory.length + 1) // ts.2 ≤ ts.1},
        {T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1
          (hpair.uniqueTrajectory.lowerGet p.1.1) // EntersP0Cleanly hpair.uniqueTrajectory T} ×
        {S : K.StepTrajectory (K.cancelPair V hpair)
          (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S}) ⊕
      (Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
          Fin (hpair.uniqueTrajectory.length + 1) // ts.1 < ts.2},
        {T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet p.1.1) //
          EntersP0Cleanly hpair.uniqueTrajectory T} ×
        {S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S}) where
  toFun x :=
    if h : x.2.1 ≤ x.1.1 then
      .inl ⟨⟨(x.1.1, x.2.1), h⟩, x.1.2,
        (leavesCancelEquiv hpair (hpair.uniqueTrajectory.upperGet x.2.1) τ_i.1).symm x.2.2⟩
    else
      .inr ⟨⟨(x.1.1, x.2.1), lt_of_not_ge h⟩,
        entersCancelEquiv hpair σ_j.1 (hpair.uniqueTrajectory.lowerGet x.1.1) x.1.2, x.2.2⟩
  invFun
    | .inl ⟨⟨(t₀, s₀), _⟩, T_W, S_W⟩ =>
      (⟨t₀, T_W⟩, ⟨s₀, leavesCancelEquiv hpair
        (hpair.uniqueTrajectory.upperGet s₀) τ_i.1 S_W⟩)
    | .inr ⟨⟨(t₀, s₀), _⟩, T_V, S_V⟩ =>
      (⟨t₀, (entersCancelEquiv hpair σ_j.1
        (hpair.uniqueTrajectory.lowerGet t₀)).symm T_V⟩, ⟨s₀, S_V⟩)
  left_inv := fun ⟨⟨t₀, T_W⟩, ⟨s₀, S_V⟩⟩ ↦ by
    by_cases h : s₀ ≤ t₀ <;> simp [h]
  right_inv
    | .inl ⟨⟨(t₀, s₀), h⟩, T_W, S_W⟩ => by simp [h]
    | .inr ⟨⟨(t₀, s₀), h⟩, T_V, S_V⟩ => by simp [not_le_of_gt h]

/-- Splicing bijection pairing pairs of trajectories `(P₁, P₂)` through `σ₀` with the disjoint
union of `W`- and `V`-step trajectories from `σ_j` to `τ_i` meeting `P₀`. -/
def splicingEquiv (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀ × K.StepTrajectory V σ₀ τ_i.1 ≃
      {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
          StepMeetsP0 hpair.uniqueTrajectory Q} ⊕
        {P : K.StepTrajectory V σ_j.1 τ_i.1 //
          StepMeetsP0 hpair.uniqueTrajectory P} :=
  ((observation_3_2_part3_equiv hV hpair σ_j).prodCongr
      (observation_3_2_part2_equiv hV hpair τ_i)).trans <|
    (spliceIndexSplit hpair σ_j τ_i).trans <|
      (observation_3_2_part5_equiv hV hpair σ_j τ_i).symm.sumCongr
        (observation_3_2_part4_equiv hV hpair σ_j τ_i).symm

/-- Signed weight identity for spliced `V`-step trajectories meeting `P₀` (forward branch). -/
theorem weight_splicingEquiv_inr [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (P₁ : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀)
    (P₂ : K.StepTrajectory V σ₀ τ_i.1)
    (P : {P : K.StepTrajectory V σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P})
    (h : splicingEquiv hV hpair σ_j τ_i (P₁, P₂) = .inr P) :
    P.1.weight R = -(P₁.weight R * P₂.weight R) := by
  rw [← StepTrajectory.intCast_intWeight R, ← Trajectory.intCast_intWeight R,
    ← StepTrajectory.intCast_intWeight R, ← Int.cast_mul, ← Int.cast_neg]
  congr 1
  change P.1.weight ℤ = -(P₁.weight ℤ * P₂.weight ℤ)
  let P₀ := hpair.uniqueTrajectory
  let p₁ := observation_3_2_part3_equiv hV hpair σ_j P₁
  let p₂ := observation_3_2_part2_equiv hV hpair τ_i P₂
  have hP₁ : P₁.weight ℤ = -(p₁.2.1.weight ℤ *
      (P₀.upperGet p₁.1).incidence ℤ (P₀.lowerGet p₁.1) *
      (fwdSegment P₀ 0 p₁.1 (Fin.zero_le p₁.1)).weight ℤ) := by
    have := congrArg (Trajectory.weight ℤ)
      ((observation_3_2_part3_equiv hV hpair σ_j).symm_apply_apply P₁)
    rw [weight_observation_3_2_part3] at this; exact this.symm
  have hP₂ : P₂.weight ℤ =
      (fwdSegment P₀ 0 p₂.1 (Fin.zero_le p₂.1)).weight ℤ * p₂.2.1.weight ℤ := by
    have := congrArg (StepTrajectory.weight ℤ)
      ((observation_3_2_part2_equiv hV hpair τ_i).symm_apply_apply P₂)
    rw [weight_observation_3_2_part2] at this; exact this.symm
  simp only [splicingEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    spliceIndexSplit, Equiv.coe_fn_mk] at h
  by_cases hle : p₂.1 ≤ p₁.1
  · rw [dite_eq_left hle] at h; cases h
  · rw [dite_eq_right hle, Equiv.sumCongr_apply, Sum.map_inr] at h
    obtain rfl := Sum.inr.inj h
    have hlt : p₁.1 < p₂.1 := lt_of_not_ge hle
    let u : Fin P₀.length := ⟨p₁.1.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p₂.1.2)⟩
    rw [weight_observation_3_2_part4, weight_entersCancelEquiv, hP₁, hP₂]
    have hsplit := fwdSegment_split ℤ P₀ u (Fin.zero_le u.castSucc) hlt
    have hsq1 : (P₀.upperGet u.castSucc).incidence ℤ (P₀.lowerGet u.castSucc) *
        (P₀.upperGet u.castSucc).incidence ℤ (P₀.lowerGet u.castSucc) = 1 :=
      RealizationCell.incidence_mul_self_of_subset ℤ (subset_lowerGet_upperGet hV hpair u.castSucc)
    have hsq2 : (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ *
        (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ = 1 :=
      Trajectory.weight_mul_self ℤ hV.1 _
    change -(p₁.2.1.weight ℤ * (P₀.upperGet u.succ).incidence ℤ (P₀.lowerGet u.castSucc) *
        (fwdSegment P₀ u.succ p₂.1 hlt).weight ℤ * p₂.2.1.weight ℤ) =
      -(-(p₁.2.1.weight ℤ * (P₀.upperGet u.castSucc).incidence ℤ (P₀.lowerGet u.castSucc) *
          (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ) *
        ((fwdSegment P₀ 0 p₂.1 (Fin.zero_le _)).weight ℤ * p₂.2.1.weight ℤ))
    rw [hsplit]
    linear_combination
      p₁.2.1.weight ℤ * (P₀.upperGet u.succ).incidence ℤ (P₀.lowerGet u.castSucc) *
        (fwdSegment P₀ u.succ p₂.1 hlt).weight ℤ * p₂.2.1.weight ℤ *
        ((fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ *
          (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight ℤ * hsq1 + hsq2)

/-- Weight-preservation identity for spliced `W`-step trajectories meeting `P₀` (reversed
branch). -/
theorem weight_splicingEquiv_inl [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (P₁ : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀)
    (P₂ : K.StepTrajectory V σ₀ τ_i.1)
    (Q : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
      StepMeetsP0 hpair.uniqueTrajectory Q})
    (h : splicingEquiv hV hpair σ_j τ_i (P₁, P₂) = .inl Q) :
    Q.1.weight R = P₁.weight R * P₂.weight R := by
  rw [← StepTrajectory.intCast_intWeight R, ← Trajectory.intCast_intWeight R,
    ← StepTrajectory.intCast_intWeight R, ← Int.cast_mul]
  congr 1
  change Q.1.weight ℤ = P₁.weight ℤ * P₂.weight ℤ
  let P₀ := hpair.uniqueTrajectory
  let p₁ := observation_3_2_part3_equiv hV hpair σ_j P₁
  let p₂ := observation_3_2_part2_equiv hV hpair τ_i P₂
  have hP₁ : P₁.weight ℤ = -(p₁.2.1.weight ℤ *
      (P₀.upperGet p₁.1).incidence ℤ (P₀.lowerGet p₁.1) *
      (fwdSegment P₀ 0 p₁.1 (Fin.zero_le p₁.1)).weight ℤ) := by
    have := congrArg (Trajectory.weight ℤ)
      ((observation_3_2_part3_equiv hV hpair σ_j).symm_apply_apply P₁)
    rw [weight_observation_3_2_part3] at this; exact this.symm
  have hP₂ : P₂.weight ℤ =
      (fwdSegment P₀ 0 p₂.1 (Fin.zero_le p₂.1)).weight ℤ * p₂.2.1.weight ℤ := by
    have := congrArg (StepTrajectory.weight ℤ)
      ((observation_3_2_part2_equiv hV hpair τ_i).symm_apply_apply P₂)
    rw [weight_observation_3_2_part2] at this; exact this.symm
  simp only [splicingEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    spliceIndexSplit, Equiv.coe_fn_mk] at h
  by_cases hle : p₂.1 ≤ p₁.1
  · rw [dite_eq_left hle, Equiv.sumCongr_apply, Sum.map_inl] at h
    obtain rfl := Sum.inl.inj h
    rw [weight_observation_3_2_part5, hP₁, hP₂]
    have hle_wt : ((leavesCancelEquiv hpair (P₀.upperGet p₂.1) τ_i.1).symm p₂.2).1.weight ℤ =
        p₂.2.1.weight ℤ := by
      have := weight_leavesCancelEquiv ℤ hpair (P₀.upperGet p₂.1) τ_i.1
        ((leavesCancelEquiv hpair (P₀.upperGet p₂.1) τ_i.1).symm p₂.2)
      rw [Equiv.apply_symm_apply] at this; exact this.symm
    have hfwd : (fwdSegment P₀ 0 p₁.1 (Fin.zero_le p₁.1)).weight ℤ =
        (fwdSegment P₀ 0 p₂.1 (Fin.zero_le p₂.1)).weight ℤ *
          (fwdSegment P₀ p₂.1 p₁.1 hle).weight ℤ := by
      rw [← Trajectory.weight_append, fwdSegment_append_fwdSegment]
    have hsq : (fwdSegment P₀ 0 p₂.1 (Fin.zero_le p₂.1)).weight ℤ *
        (fwdSegment P₀ 0 p₂.1 (Fin.zero_le p₂.1)).weight ℤ = 1 :=
      Trajectory.weight_mul_self ℤ hV.1 _
    rw [hle_wt, hfwd]
    linear_combination
      p₁.2.1.weight ℤ * (P₀.upperGet p₁.1).incidence ℤ (P₀.lowerGet p₁.1) *
        (fwdSegment P₀ p₂.1 p₁.1 hle).weight ℤ * p₂.2.1.weight ℤ * hsq
  · rw [dite_eq_right hle] at h; cases h

/-- Difference of total Forman weights of `W`- and `V`-step trajectories meeting `P₀`, factored as
the product of total weights through `σ₀`. -/
theorem lemma_3_4_eq3 [LinearOrder ι] [Finite ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    (∑ᶠ Q : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory Q}, Q.1.weight R) -
      (∑ᶠ P : {P : K.StepTrajectory V σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory P}, P.1.weight R) =
      (∑ᶠ P₁ : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀, P₁.weight R) *
        (∑ᶠ P₂ : K.StepTrajectory V σ₀ τ_i.1, P₂.weight R) := by
  have hW := hpair.isGradientVectorField_cancelPair hV
  have := hW.finite_trajectory σ_j.1 σ₀
  have := hV.finite_stepTrajectory σ₀ τ_i.1
  have := hW.finite_stepTrajectory σ_j.1 τ_i.1
  have := hV.finite_stepTrajectory σ_j.1 τ_i.1
  let _ := Fintype.ofFinite (K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀)
  let _ := Fintype.ofFinite (K.StepTrajectory V σ₀ τ_i.1)
  let _ := Fintype.ofFinite
    {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
      StepMeetsP0 hpair.uniqueTrajectory Q}
  let _ := Fintype.ofFinite
    {P : K.StepTrajectory V σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P}
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  let f : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
      StepMeetsP0 hpair.uniqueTrajectory Q} ⊕
      {P : K.StepTrajectory V σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P} → R :=
    Sum.elim (fun Q ↦ Q.1.weight R) (fun P ↦ -(P.1.weight R))
  have hsum : (∑ Q : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory Q}, Q.1.weight R) -
      (∑ P : {P : K.StepTrajectory V σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory P}, P.1.weight R) = ∑ x, f x := by
    rw [Fintype.sum_sum_type]
    dsimp only [f, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hsum, ← Fintype.sum_equiv (splicingEquiv hV hpair σ_j τ_i)
      (fun p ↦ p.1.weight R * p.2.weight R) f]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · intro ⟨P₁, P₂⟩
    cases h : splicingEquiv hV hpair σ_j τ_i (P₁, P₂) with
    | inl Q => exact (weight_splicingEquiv_inl R hV hpair σ_j τ_i P₁ P₂ Q h).symm
    | inr P =>
      dsimp only [f, Sum.elim_inr]
      rw [weight_splicingEquiv_inr R hV hpair σ_j τ_i P₁ P₂ P h, neg_neg]

end Splicing

/-! ### 4. Counterexample to the literal endpoint typo and sharp repaired formula -/

section Lemma34
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private theorem eq_or_exists_mem_of_trajectory {a b : K.RealizationCell (m + 1)} :
    ∀ (_ : K.Trajectory V a b), a = b ∨ ∃ α : Face K, (α, b.1) ∈ V
  | .nil => .inl rfl
  | .cons α _ _ _ hp r =>
    (eq_or_exists_mem_of_trajectory r).elim (fun e ↦ .inr ⟨α, e ▸ hp⟩) .inr

/-- No `V`-trajectory exists from any `W`-critical `(m + 1)`-cell `σ_j` to `σ₀`. -/
theorem empty_trajectory_to_critical_upper (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    IsEmpty (K.Trajectory V σ_j.1 σ₀) :=
  ⟨fun P ↦ (eq_or_exists_mem_of_trajectory P).elim
    (fun e ↦ ((hpair.isCritical_cancelPair_iff σ_j.1.1).mp σ_j.2).2.1 (congrArg Subtype.val e))
    (fun ⟨α, hα⟩ ↦ hpair.isCritical_upper.2 α hα)⟩

/-- Sharp repaired weight-sum formula for `W`-step trajectories from `σ_j` to `τ_i` meeting `P₀`,
using `V`-step trajectories from `σ_j` to `τ₀` in the middle factor. -/
theorem lemma_3_4_repaired [LinearOrder ι] [Finite ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    (∑ᶠ Q : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory Q}, Q.1.weight R) =
      (∑ᶠ P : {P : K.StepTrajectory V σ_j.1 τ_i.1 //
          StepMeetsP0 hpair.uniqueTrajectory P}, P.1.weight R) -
        hpair.uniqueTrajectory.weight R *
          (∑ᶠ P : K.StepTrajectory V σ_j.1 τ₀, P.weight R) *
          (∑ᶠ P : K.StepTrajectory V σ₀ τ_i.1, P.weight R) := by
  have h3 := lemma_3_4_eq3 R hV hpair σ_j τ_i
  rw [lemma_3_3 R hV hpair σ_j, neg_mul, neg_mul] at h3
  rw [eq_add_of_sub_eq h3, add_comm, sub_eq_add_neg]

private abbrev K3 : AbstractSimplicialComplex (Fin 3) := ⊤

private def cell3 (q : ℕ) (s : Finset (Fin 3)) (h : s.Nonempty := by decide)
    (hc : s.card = q + 1 := by decide) : K3.RealizationCell q :=
  ⟨⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr h⟩, hc⟩

private theorem stepEmptyUnique {k : ℕ} {σ : K3.RealizationCell (k + 1)}
    {τ : K3.RealizationCell k} (hs : τ.1.1 ⊆ σ.1.1) :
    ∀ P : K3.StepTrajectory ∅ σ τ, P = .single σ τ hs (Set.notMem_empty _)
  | ⟨_, .nil, _, _⟩ => rfl
  | ⟨_, .cons _ _ _ _ hp _, _, _⟩ => False.elim hp

/-- Minimal counterexample on the `2`-simplex with `V = ∅` refuting the literal endpoint `σ₀` in
the middle factor of the trajectory-weight formula. -/
theorem lemma_3_4_literal_counterexample :
    ∃ (V : Set (⊤ : AbstractSimplicialComplex (Fin 3)).FacePair)
      (_ : (⊤ : AbstractSimplicialComplex (Fin 3)).IsGradientVectorField V)
      (σ₀ : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1)
      (τ₀ : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 0)
      (hpair : (⊤ : AbstractSimplicialComplex (Fin 3)).IsCancellablePair V σ₀ τ₀)
      (σ₁ : (⊤ : AbstractSimplicialComplex (Fin 3)).FieldCriticalCell
        ((⊤ : AbstractSimplicialComplex (Fin 3)).cancelPair V hpair) 1)
      (τ₁ : (⊤ : AbstractSimplicialComplex (Fin 3)).FieldCriticalCell
        ((⊤ : AbstractSimplicialComplex (Fin 3)).cancelPair V hpair) 0),
      (∑ᶠ Q : {Q : (⊤ : AbstractSimplicialComplex (Fin 3)).StepTrajectory
          ((⊤ : AbstractSimplicialComplex (Fin 3)).cancelPair V hpair) σ₁.1 τ₁.1 //
          StepMeetsP0 hpair.uniqueTrajectory Q}, Q.1.weight ℤ) ≠
        (∑ᶠ P : {P : (⊤ : AbstractSimplicialComplex (Fin 3)).StepTrajectory V σ₁.1 τ₁.1 //
            StepMeetsP0 hpair.uniqueTrajectory P}, P.1.weight ℤ) -
          hpair.uniqueTrajectory.weight ℤ *
            (∑ᶠ P : (⊤ : AbstractSimplicialComplex (Fin 3)).Trajectory V σ₁.1 σ₀, P.weight ℤ) *
            (∑ᶠ P : (⊤ : AbstractSimplicialComplex (Fin 3)).StepTrajectory V σ₀ τ₁.1,
              P.weight ℤ) := by
  let hV : K3.IsGradientVectorField ∅ := K3.isGradientVectorField_empty
  let σ₀ : K3.RealizationCell 1 := cell3 1 {0, 1}
  let τ₀ : K3.RealizationCell 0 := cell3 0 {0}
  let σ₁c : K3.RealizationCell 1 := cell3 1 {0, 2}
  let τ₁c : K3.RealizationCell 0 := cell3 0 {1}
  have hpair : K3.IsCancellablePair ∅ σ₀ τ₀ :=
    ⟨K3.isFieldCritical_empty σ₀.1, K3.isFieldCritical_empty τ₀.1,
      .single σ₀ τ₀ (by decide) (Set.notMem_empty _), stepEmptyUnique (by decide)⟩
  let σ₁ : K3.FieldCriticalCell (K3.cancelPair ∅ hpair) 1 :=
    ⟨σ₁c, (hpair.isCritical_cancelPair_iff σ₁c.1).mpr
      ⟨K3.isFieldCritical_empty σ₁c.1, by decide, by decide⟩⟩
  let τ₁ : K3.FieldCriticalCell (K3.cancelPair ∅ hpair) 0 :=
    ⟨τ₁c, (hpair.isCritical_cancelPair_iff τ₁c.1).mpr
      ⟨K3.isFieldCritical_empty τ₁c.1, by decide, by decide⟩⟩
  refine ⟨∅, hV, σ₀, τ₀, hpair, σ₁, τ₁, ?_⟩
  rw [lemma_3_4_repaired ℤ hV hpair σ₁ τ₁]
  have hEmpty : IsEmpty (K3.Trajectory ∅ σ₁.1 σ₀) := empty_trajectory_to_critical_upper hpair σ₁
  have hzero : (∑ᶠ P : K3.Trajectory ∅ σ₁.1 σ₀, P.weight ℤ) = 0 := finsum_of_isEmpty _
  rw [hzero, mul_zero, zero_mul, sub_zero]
  have hP0_ne : hpair.uniqueTrajectory.weight ℤ ≠ 0 := by
    rcases hpair.uniqueTrajectory.intWeight_eq_one_or_neg_one hV.1 with h | h <;>
      change hpair.uniqueTrajectory.weight ℤ = _ at h <;> rw [h] <;> decide
  have h1_ne : (∑ᶠ P : K3.StepTrajectory ∅ σ₁.1 τ₀, P.weight ℤ) ≠ 0 := by
    have hsub : τ₀.1.1 ⊆ σ₁.1.1.1 := show ({0} : Finset (Fin 3)) ⊆ {0, 2} by decide
    let S₁ : K3.StepTrajectory ∅ σ₁.1 τ₀ := .single σ₁.1 τ₀ hsub (Set.notMem_empty _)
    let _ : Unique (K3.StepTrajectory ∅ σ₁.1 τ₀) := ⟨⟨S₁⟩, stepEmptyUnique hsub⟩
    rw [finsum_unique]
    change S₁.weight ℤ ≠ 0
    rcases S₁.intWeight_eq_one_or_neg_one hV.1 with h | h <;>
      change S₁.weight ℤ = _ at h <;> rw [h] <;> decide
  have h2_ne : (∑ᶠ P : K3.StepTrajectory ∅ σ₀ τ₁.1, P.weight ℤ) ≠ 0 := by
    have hsub : τ₁.1.1.1 ⊆ σ₀.1.1 := show ({1} : Finset (Fin 3)) ⊆ {0, 1} by decide
    let S₂ : K3.StepTrajectory ∅ σ₀ τ₁.1 := .single σ₀ τ₁.1 hsub (Set.notMem_empty _)
    let _ : Unique (K3.StepTrajectory ∅ σ₀ τ₁.1) := ⟨⟨S₂⟩, stepEmptyUnique hsub⟩
    rw [finsum_unique]
    change S₂.weight ℤ ≠ 0
    rcases S₂.intWeight_eq_one_or_neg_one hV.1 with h | h <;>
      change S₂.weight ℤ = _ at h <;> rw [h] <;> decide
  intro heq
  have hprod : hpair.uniqueTrajectory.weight ℤ *
      (∑ᶠ P : K3.StepTrajectory ∅ σ₁.1 τ₀, P.weight ℤ) *
      (∑ᶠ P : K3.StepTrajectory ∅ σ₀ τ₁.1, P.weight ℤ) = 0 :=
    sub_eq_self.mp heq
  exact mul_ne_zero (mul_ne_zero hP0_ne h1_ne) h2_ne hprod

end Lemma34
end Papers.arxiv_2502_06520
