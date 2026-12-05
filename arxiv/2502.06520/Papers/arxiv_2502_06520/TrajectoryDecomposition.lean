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

public import PaperLib.AlgebraicTopology.DiscreteMorse.Cancellation

/-!
# Trajectory Decomposition along a Cancelled Critical Pair

Formalization of trajectory intersection predicates, forward/reversed segments along `P₀`, Forman
weight preservation, and all five parts of Observation 3.2 (Figures 1--4) from
`boundary.tex` (`arXiv:2502.06520`), Section 3.
Main declarations: `MeetsP0`, `StepMeetsP0`, `LeavesP0Cleanly`, `EntersP0Cleanly`, `fwdSegment`,
`revSegment`, `weight_revSegment_eq_fwdSegment`, `fwdSegment_split`, `weight_stepTrajectory_split`,
`disjointTrajectoryEquiv`, `disjointStepTrajectoryEquiv`, `leavesP0CleanlyEquiv`,
`entersP0CleanlyEquiv`, `traj_V_between_upperGet`, `traj_W_between_upperGet`, and
`observation_3_2_part1` through `observation_3_2_part5` (equivalences, weights, and corollaries).
Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2502_06520
open TauCeti.SetLike (Face)
open AbstractSimplicialComplex
universe u v

/-! ### 1. Intersection predicates and trajectory infrastructure along `P₀` -/

section BasicHelpers
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V' : Set K.FacePair} {q m : ℕ}
  {a a' b b' : K.RealizationCell (m + 1)} {τ α : K.RealizationCell m}
private theorem sp_nil {x : K.RealizationCell q} :
    (Trajectory.nil : K.Trajectory V' x x).stepPairs = [] := rfl
private theorem up_nil_tail : (Trajectory.nil : K.Trajectory V' a a).upperCells.tail = [] := rfl
private theorem sp_app {x y z : K.RealizationCell q} (T₁ : K.Trajectory V' x y)
    (T₂ : K.Trajectory V' y z) : (T₁.append T₂).stepPairs = T₁.stepPairs ++ T₂.stepPairs := by
  induction T₁ with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) (ih T₂)
private theorem sp_appSt (T : K.Trajectory V' a b) (S : K.StepTrajectory V' b τ) :
    (T.appendStep S).init.stepPairs = T.stepPairs ++ S.init.stepPairs := sp_app T S.init
private theorem st_up (S : K.StepTrajectory V' a τ) : S.upperCells = S.init.upperCells := rfl
private theorem st_lo (S : K.StepTrajectory V' a τ) :
    S.lowerFaces = S.init.lowerFaces ++ [τ.1] := rfl
private theorem st_wt [LinearOrder ι] (R : Type v) [Ring R] (S : K.StepTrajectory V' a τ) :
    S.weight R = S.init.weight R * S.lastUpper.incidence R τ := rfl
private theorem st_sp (hs : α.1.1 ⊆ a.1.1) (hu : (α.1, a.1) ∉ V') (hp : (α.1, b.1) ∈ V')
    (r : K.StepTrajectory V' b τ) :
    (StepTrajectory.consCell α hs hu hp r).init.stepPairs = (α.1, b.1) :: r.init.stepPairs := rfl
private theorem tr_sp (hs : α.1.1 ⊆ a.1.1) (hu : (α.1, a.1) ∉ V') (hp : (α.1, b.1) ∈ V')
    (r : K.Trajectory V' b b') :
    (Trajectory.consCell α hs hu hp r).stepPairs = (α.1, b.1) :: r.stepPairs := rfl
private theorem traj_sp_inj {x y z : K.RealizationCell q} {P₁ : K.Trajectory V' x y}
    {P₂ : K.Trajectory V' x z} (h : P₁.stepPairs = P₂.stepPairs) : HEq P₁ P₂ ∧ y = z := by
  induction P₁ with
  | nil => cases P₂ with | nil => exact ⟨.rfl, rfl⟩ | cons => cases h
  | cons _ _ _ _ _ _ ih => cases P₂ with | nil => cases h | cons =>
    obtain ⟨hh, ht⟩ := List.cons.inj h; obtain ⟨rfl, hγ⟩ := Prod.mk.inj hh
    cases Subtype.ext hγ; obtain ⟨hp, rfl⟩ := ih ht; cases eq_of_heq hp; exact ⟨.rfl, rfl⟩
private def tL (h : a = a') (T : K.Trajectory V' a b) : K.Trajectory V' a' b := h ▸ T
private def tR (h : b = b') (T : K.Trajectory V' a b) : K.Trajectory V' a b' := h ▸ T
private def sL (h : a = a') (S : K.StepTrajectory V' a τ) : K.StepTrajectory V' a' τ := h ▸ S
private theorem sp_tL (h : a = a') (T : K.Trajectory V' a b) :
    (tL h T).stepPairs = T.stepPairs := by subst h; rfl
private theorem sp_tR (h : b = b') (T : K.Trajectory V' a b) :
    (tR h T).stepPairs = T.stepPairs := by subst h; rfl
private theorem wt_tL [LinearOrder ι] (R : Type v) [Ring R] (h : a = a')
    (T : K.Trajectory V' a b) : (tL h T).weight R = T.weight R := by subst h; rfl
private theorem sp_sL (h : a = a') (S : K.StepTrajectory V' a τ) :
    (sL h S).init.stepPairs = S.init.stepPairs := by subst h; rfl
private theorem wt_sL [LinearOrder ι] (R : Type v) [Ring R] (h : a = a')
    (S : K.StepTrajectory V' a τ) : (sL h S).weight R = S.weight R := by subst h; rfl
private theorem traj_eq_nil_of_len0 (Q : K.Trajectory V' a b) (h : Q.length = 0) :
    ∃ e : a = b, Q = tR e .nil := by cases Q with | nil => exact ⟨rfl, rfl⟩ | cons => simp at h
private theorem lo_card {x y : K.RealizationCell (m + 1)} :
    ∀ (T : K.Trajectory V' x y) {f}, f ∈ T.lowerFaces → f.1.card = m + 1
  | .nil, _, h => by cases h
  | .cons _ _ hc _ _ r, _, h =>
    (List.mem_cons.mp h).elim (· ▸ Nat.succ.inj (hc.symm.trans x.2)) (lo_card r)
end BasicHelpers

section Predicates
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

/-- `T` meets `P₀` when some face of `P₀` occurs among `T`'s upper cells or lower faces. -/
@[expose] def MeetsP0 (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {β₀ β₁ : K.RealizationCell (m + 1)} (T : K.Trajectory V' β₀ β₁) : Prop :=
  ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ T.upperCells, β.1 = γ) ∨ γ ∈ T.lowerFaces
theorem meetsP0_def (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {β₀ β₁}
    (T : K.Trajectory V' β₀ β₁) : MeetsP0 P₀ T ↔
      ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ T.upperCells, β.1 = γ) ∨ γ ∈ T.lowerFaces := Iff.rfl
@[simp] theorem meetsP0_iff (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {β₀ β₁}
    (T : K.Trajectory V' β₀ β₁) : MeetsP0 P₀ T ↔
      ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ T.upperCells, β.1 = γ) ∨ γ ∈ T.lowerFaces := Iff.rfl

/-- `S` meets `P₀` when some face of `P₀` occurs among `S`'s upper cells or lower faces. -/
@[expose] def StepMeetsP0 (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {σ : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (S : K.StepTrajectory V' σ τ) :
    Prop := ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ S.upperCells, β.1 = γ) ∨ γ ∈ S.lowerFaces
theorem stepMeetsP0_def (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {σ τ}
    (S : K.StepTrajectory V' σ τ) : StepMeetsP0 P₀ S ↔
      ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ S.upperCells, β.1 = γ) ∨ γ ∈ S.lowerFaces := Iff.rfl
@[simp] theorem stepMeetsP0_iff (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {σ τ}
    (S : K.StepTrajectory V' σ τ) : StepMeetsP0 P₀ S ↔
      ∃ γ ∈ P₀.allFacesSet, (∃ β ∈ S.upperCells, β.1 = γ) ∨ γ ∈ S.lowerFaces := Iff.rfl

theorem stepMeetsP0_iff_meetsP0_or_tau (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {σ : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (S : K.StepTrajectory V' σ τ) :
    StepMeetsP0 P₀ S ↔ MeetsP0 P₀ S.init ∨ τ.1 ∈ P₀.allFacesSet := by
  simp only [stepMeetsP0_iff, meetsP0_iff, st_up, st_lo, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ h.elim (fun hu ↦ .inl ⟨γ, hγ, .inl hu⟩) (fun hl ↦
      hl.elim (fun hi ↦ .inl ⟨γ, hγ, .inr hi⟩) fun ht ↦ .inr (ht ▸ hγ)),
    fun h ↦ h.elim (fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h.imp id .inl⟩) fun ht ↦ ⟨τ.1, ht, .inr (.inr rfl)⟩⟩

theorem stepMeetsP0_appendStep_iff (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {σ β : K.RealizationCell (m + 1)} {τ : K.RealizationCell m}
    (T : K.Trajectory V' σ β) (S : K.StepTrajectory V' β τ) :
    StepMeetsP0 P₀ (T.appendStep S) ↔ MeetsP0 P₀ T ∨ StepMeetsP0 P₀ S := by
  have hu : (T.appendStep S).upperCells = T.upperCells ++ S.init.upperCells.tail :=
    T.upperCells_append S.init
  have hl : (T.appendStep S).lowerFaces = T.lowerFaces ++ S.lowerFaces :=
    (congrArg (· ++ [τ.1]) (T.lowerFaces_append S.init)).trans (List.append_assoc _ _ _)
  have hS : S.init.upperCells = β :: S.init.upperCells.tail :=
    (List.cons_head_tail S.init.upperCells_ne_nil).symm.trans
      (congrArg (· :: _) (S.init.head_upperCells S.init.upperCells_ne_nil))
  simp only [stepMeetsP0_iff, meetsP0_iff, hu, hl, st_up, List.mem_append]
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨c, hc | hc, rfl⟩ | (h | h)
    exacts [.inl ⟨_, hγ, .inl ⟨_, hc, rfl⟩⟩, .inr ⟨_, hγ, .inl ⟨_, hS ▸ .tail _ hc, rfl⟩⟩,
      .inl ⟨_, hγ, .inr h⟩, .inr ⟨_, hγ, .inr h⟩]
  · rcases h with ⟨γ, hγ, ⟨c, hc, rfl⟩ | h⟩ | ⟨γ, hγ, ⟨c, hc, rfl⟩ | h⟩
    exacts [⟨_, hγ, .inl ⟨_, .inl hc, rfl⟩⟩, ⟨_, hγ, .inr (.inl h)⟩,
      (List.mem_cons.mp (hS ▸ hc)).elim (fun e ↦ by cases e; exact ⟨_, hγ, .inl
        ⟨_, .inl T.mem_upperCells_of_right, rfl⟩⟩) fun e ↦ ⟨_, hγ, .inl ⟨_, .inr e, rfl⟩⟩,
      ⟨_, hγ, .inr (.inr h)⟩]

theorem not_mem_allFacesSet_of_not_stepMeetsP0 (P₀ : K.StepTrajectory V σ₀ τ₀)
    {V' : Set K.FacePair} {σ : K.RealizationCell (m + 1)} {τ : K.RealizationCell m}
    {S : K.StepTrajectory V' σ τ} (hno : ¬ StepMeetsP0 P₀ S) :
    (∀ β ∈ S.upperCells, β.1 ∉ P₀.allFacesSet) ∧ (∀ γ ∈ S.lowerFaces, γ ∉ P₀.allFacesSet) :=
  ⟨fun β hβ hm ↦ hno ⟨β.1, hm, .inl ⟨β, hβ, rfl⟩⟩, fun γ hγ hm ↦ hno ⟨γ, hm, .inr hγ⟩⟩

theorem not_mem_allFacesSet_of_not_meetsP0 (P₀ : K.StepTrajectory V σ₀ τ₀)
    {V' : Set K.FacePair} {β₀ β₁ : K.RealizationCell (m + 1)} {T : K.Trajectory V' β₀ β₁}
    (hno : ¬ MeetsP0 P₀ T) :
    (∀ β ∈ T.upperCells, β.1 ∉ P₀.allFacesSet) ∧ (∀ γ ∈ T.lowerFaces, γ ∉ P₀.allFacesSet) :=
  ⟨fun β hβ hm ↦ hno ⟨β.1, hm, .inl ⟨β, hβ, rfl⟩⟩, fun γ hγ hm ↦ hno ⟨γ, hm, .inr hγ⟩⟩

/-- `S` leaves `P₀` cleanly when strictly subsequent upper cells and all lower faces avoid `P₀`. -/
@[expose] def LeavesP0Cleanly (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {β : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (S : K.StepTrajectory V' β τ) :
    Prop := (∀ β' ∈ S.init.upperCells.tail, ∀ s, β' ≠ P₀.upperGet s) ∧
      (∀ α ∈ S.lowerFaces, ∀ t, α ≠ (P₀.lowerGet t).1)
theorem leavesP0Cleanly_def (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {β τ}
    (S : K.StepTrajectory V' β τ) : LeavesP0Cleanly P₀ S ↔
      (∀ β' ∈ S.init.upperCells.tail, ∀ s, β' ≠ P₀.upperGet s) ∧
      (∀ α ∈ S.lowerFaces, ∀ t, α ≠ (P₀.lowerGet t).1) := Iff.rfl
@[simp] theorem leavesP0Cleanly_iff (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {β τ}
    (S : K.StepTrajectory V' β τ) : LeavesP0Cleanly P₀ S ↔
      (∀ β' ∈ S.init.upperCells.tail, ∀ s, β' ≠ P₀.upperGet s) ∧
      (∀ α ∈ S.lowerFaces, ∀ t, α ≠ (P₀.lowerGet t).1) := Iff.rfl

/-- `T` enters `P₀` cleanly when all upper cells and intermediate lower faces of `T.init` avoid
`P₀`. -/
@[expose] def EntersP0Cleanly (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {σ : K.RealizationCell (m + 1)} {α : K.RealizationCell m} (T : K.StepTrajectory V' σ α) :
    Prop := (∀ β ∈ T.init.upperCells, ∀ s, β ≠ P₀.upperGet s) ∧
      (∀ γ ∈ T.init.lowerFaces, ∀ t, γ ≠ (P₀.lowerGet t).1)
theorem entersP0Cleanly_def (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {σ α}
    (T : K.StepTrajectory V' σ α) : EntersP0Cleanly P₀ T ↔
      (∀ β ∈ T.init.upperCells, ∀ s, β ≠ P₀.upperGet s) ∧
      (∀ γ ∈ T.init.lowerFaces, ∀ t, γ ≠ (P₀.lowerGet t).1) := Iff.rfl
@[simp] theorem entersP0Cleanly_iff (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {σ α}
    (T : K.StepTrajectory V' σ α) : EntersP0Cleanly P₀ T ↔
      (∀ β ∈ T.init.upperCells, ∀ s, β ≠ P₀.upperGet s) ∧
      (∀ γ ∈ T.init.lowerFaces, ∀ t, γ ≠ (P₀.lowerGet t).1) := Iff.rfl

section P0Props
variable (P₀ : K.StepTrajectory V σ₀ τ₀)
private theorem st_len_lo : P₀.lowerFaces.length = P₀.length + 1 := by
  rw [st_lo, List.length_append, Trajectory.length_lowerFaces, List.length_singleton]; rfl
private theorem unp_len {b₀ b₁ : K.RealizationCell (m + 1)} :
    ∀ (T : K.Trajectory V b₀ b₁) (τ), (T.unpairedListAux τ).length = T.length + 1
  | .nil, _ => rfl | .cons _ _ _ _ _ r, τ => congrArg (· + 1) (unp_len r τ)
private theorem mem_unp {p : K.FacePair} : p ∈ P₀.unpairedSet ↔
    ∃ s : Fin (P₀.length + 1), p = ((P₀.lowerGet s).1, (P₀.upperGet s).1) := by
  let rec ug {b₀ b₁ : K.RealizationCell (m + 1)} : ∀ (T : K.Trajectory V b₀ b₁) (τ s)
      (hs : s < T.length + 1), (T.unpairedListAux τ)[s]'(unp_len T τ ▸ hs) =
        ((T.lowerFaces ++ [τ])[s]'(by simp [hs]), (T.upperCells[s]'(by simp [hs])).1)
    | .nil, _, 0, _ | .cons .., _, 0, _ => rfl | .nil, _, _ + 1, hs => absurd hs (by simp)
    | .cons .., τ, s + 1, hs => ug _ τ s (Nat.lt_of_succ_lt_succ hs)
  change p ∈ P₀.init.unpairedListAux τ₀.1 ↔ _; simp only [List.mem_iff_getElem, unp_len]
  exact ⟨fun ⟨i, hi, e⟩ ↦ ⟨⟨i, hi⟩, e.symm.trans (ug _ _ i hi)⟩,
    fun ⟨⟨i, hi⟩, e⟩ ↦ ⟨i, hi, (ug _ _ i hi).trans e.symm⟩⟩
private theorem stepPairs_getElem_P0 (s : Fin P₀.length) :
    P₀.init.stepPairs[s.1]'(by rw [Trajectory.length_stepPairs]; exact s.2) =
      ((P₀.lowerGet s.castSucc).1, (P₀.upperGet s.succ).1) :=
  let rec sg {a b : K.RealizationCell (m + 1)} : ∀ (T : K.Trajectory V a b) (f : Face K) (u : ℕ)
      (hu : u < T.length), T.stepPairs[u]'(by simp [hu]) =
        ((T.lowerFaces ++ [f])[u]'(by simp; omega), (T.upperCells[u + 1]'(by simp; omega)).1)
    | .nil, _, _, hu => absurd hu (by simp) | .cons _ _ _ _ _ r, _, 0, _ => by cases r <;> rfl
    | .cons .., f, u + 1, hu => sg _ f u (Nat.lt_of_succ_lt_succ hu)
  sg P₀.init τ₀.1 s.1 s.2
private theorem mem_prd {p : K.FacePair} : p ∈ P₀.pairedSet ↔
    ∃ s : Fin P₀.length, p = ((P₀.lowerGet s.castSucc).1, (P₀.upperGet s.succ).1) := by
  change p ∈ P₀.init.stepPairs ↔ _; simp only [List.mem_iff_getElem, Trajectory.length_stepPairs]
  exact ⟨fun ⟨s, hs, e⟩ ↦ ⟨⟨s, hs⟩, e.symm.trans (stepPairs_getElem_P0 P₀ ⟨s, hs⟩)⟩,
    fun ⟨⟨s, hs⟩, e⟩ ↦ ⟨s, hs, (stepPairs_getElem_P0 P₀ ⟨s, hs⟩).trans e.symm⟩⟩
private theorem mem_all {γ : Face K} : γ ∈ P₀.allFacesSet ↔
    (∃ s, (P₀.upperGet s).1 = γ) ∨ (∃ s, (P₀.lowerGet s).1 = γ) := by
  change (∃ β ∈ P₀.upperCells, β.1 = γ) ∨ γ ∈ P₀.lowerFaces ↔ _
  refine or_congr ?_ ?_ <;> simp only [List.mem_iff_getElem]
  · exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨⟨s, P₀.init.length_upperCells ▸ hs⟩, h⟩,
      fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨_, ⟨s, P₀.init.length_upperCells.symm ▸ hs, rfl⟩, h⟩⟩
  · exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨s, st_len_lo P₀ ▸ hs⟩, h⟩,
      fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨s, (st_len_lo P₀).symm ▸ hs, h⟩⟩
private theorem upper_not_mem {β : K.RealizationCell (m + 1)} (h : ∀ s, β ≠ P₀.upperGet s) :
    β.1 ∉ P₀.allFacesSet := fun hm ↦ ((mem_all P₀).mp hm).elim
  (fun ⟨s, e⟩ ↦ h s (Subtype.ext e.symm))
  fun ⟨t, e⟩ ↦ by have h1 := β.2; rw [← e, (P₀.lowerGet t).2] at h1; omega
private theorem lower_not_mem {α : Face K} (hc : α.1.card = m + 1)
    (h : ∀ t, α ≠ (P₀.lowerGet t).1) : α ∉ P₀.allFacesSet := fun hm ↦ ((mem_all P₀).mp hm).elim
  (fun ⟨s, e⟩ ↦ by have h1 := (P₀.upperGet s).2; rw [e, hc] at h1; omega) fun ⟨t, e⟩ ↦ h t e.symm
private theorem unp_sub_notV (s : Fin (P₀.length + 1)) :
    (P₀.lowerGet s).1.1 ⊆ (P₀.upperGet s).1.1 ∧ ((P₀.lowerGet s).1, (P₀.upperGet s).1) ∉ V := by
  let rec usub {b₀ b₁ : K.RealizationCell (m + 1)} {τ : Face K} (hs : τ.1 ⊆ b₁.1.1)
      (hu : (τ, b₁.1) ∉ V) : ∀ (T : K.Trajectory V b₀ b₁) {p},
        p ∈ T.unpairedListAux τ → p.1.1 ⊆ p.2.1 ∧ p ∉ V
    | .nil, _, h => List.mem_singleton.mp h ▸ ⟨hs, hu⟩
    | .cons _ hs₀ _ hu₀ _ r, _, h => (List.mem_cons.mp h).elim (· ▸ ⟨hs₀, hu₀⟩) (usub hs hu r)
  exact usub P₀.subset_last P₀.unpaired_last P₀.init ((mem_unp P₀).mpr ⟨s, rfl⟩)
/-- Forward entry pair `((P₀.lowerGet s.castSucc).1, (P₀.upperGet s.succ).1)` lies in `V`. -/
theorem mem_V_fwdEnter (s : Fin P₀.length) :
    ((P₀.lowerGet s.castSucc).1, (P₀.upperGet s.succ).1) ∈ V :=
  P₀.pairedSet_subset ((mem_prd P₀).mpr ⟨s, rfl⟩)
/-- Reversed entry pair `((P₀.lowerGet s).1, (P₀.upperGet s).1)` lies in `K.reverseAlong V P₀`. -/
theorem mem_W_revEnter (s : Fin (P₀.length + 1)) :
    ((P₀.lowerGet s).1, (P₀.upperGet s).1) ∈ K.reverseAlong V P₀ :=
  mem_reverseAlong_iff.mpr (.inr ((mem_unp P₀).mpr ⟨s, rfl⟩))
private theorem prd_notW (s : Fin P₀.length) :
    ((P₀.lowerGet s.castSucc).1, (P₀.upperGet s.succ).1) ∉ K.reverseAlong V P₀ := fun h ↦
  (mem_reverseAlong_iff.mp h).elim (fun ⟨_, hn⟩ ↦ hn ((mem_prd P₀).mpr ⟨s, rfl⟩))
    (Set.disjoint_left.mp P₀.disjoint_pairedSet_unpairedSet ((mem_prd P₀).mpr ⟨s, rfl⟩))
private theorem up_inj (hV : K.IsGradientVectorField V) : Function.Injective P₀.upperGet :=
  fun ⟨i, hi⟩ ⟨j, hj⟩ e ↦ Fin.ext (Fin.mk.inj
    ((List.nodup_iff_injective_getElem.mp (hV.nodup_upperCells P₀.init))
      (a₁ := ⟨i, P₀.init.length_upperCells ▸ hi⟩) (a₂ := ⟨j, P₀.init.length_upperCells ▸ hj⟩) e))
private theorem lo_inj (hV : K.IsGradientVectorField V) :
    Function.Injective (fun s ↦ (P₀.lowerGet s).1) := fun ⟨i, hi⟩ ⟨j, hj⟩ e ↦ Fin.ext (Fin.mk.inj
  ((List.nodup_iff_injective_getElem.mp (hV.nodup_lowerFaces_stepTrajectory P₀))
    (a₁ := ⟨i, st_len_lo P₀ ▸ hi⟩) (a₂ := ⟨j, st_len_lo P₀ ▸ hj⟩) e))
private theorem mem_V_upperGet (hV : K.IsDiscreteVectorField V) (hσ₀ : K.IsFieldCritical V σ₀.1)
    {s : Fin (P₀.length + 1)} {δ : Face K} (hp : (δ, (P₀.upperGet s).1) ∈ V) :
    ∃ u : Fin P₀.length, s = u.succ ∧ δ = (P₀.lowerGet u.castSucc).1 := by
  rcases s with ⟨_ | k, hs⟩
  · exact absurd ((congrArg Subtype.val P₀.upperGet_zero) ▸ hp) (hσ₀.2 δ)
  · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hs⟩, rfl, hV.eq_of_mem_right hp (mem_V_fwdEnter P₀ ⟨k, _⟩)⟩
private theorem mem_V_lowerGet (hV : K.IsDiscreteVectorField V) (hτ₀ : K.IsFieldCritical V τ₀.1)
    {t : Fin (P₀.length + 1)} {γ : Face K} (hp : ((P₀.lowerGet t).1, γ) ∈ V) :
    ∃ u : Fin P₀.length, t = u.castSucc ∧ γ = (P₀.upperGet u.succ).1 := by
  rcases t with ⟨t, ht⟩; by_cases hlt : t < P₀.length
  · exact ⟨⟨t, hlt⟩, rfl, hV.eq_of_mem_left hp (mem_V_fwdEnter P₀ ⟨t, hlt⟩)⟩
  · have hl : (⟨t, ht⟩ : Fin (P₀.length + 1)) = Fin.last P₀.length := Fin.ext (by simp; omega)
    exact absurd ((hl ▸ congrArg Subtype.val P₀.lowerGet_last) ▸ hp) (hτ₀.1 γ)
private theorem mem_W_upperGet (hV : K.IsGradientVectorField V) (hσ₀ : K.IsFieldCritical V σ₀.1)
    {s : Fin (P₀.length + 1)} {δ : Face K} (hp : (δ, (P₀.upperGet s).1) ∈ K.reverseAlong V P₀) :
    δ = (P₀.lowerGet s).1 := by
  rcases mem_reverseAlong_iff.mp hp with ⟨hpV, hnP⟩ | hU
  · obtain ⟨u, rfl, rfl⟩ := mem_V_upperGet P₀ hV.1 hσ₀ hpV
    exact absurd ((mem_prd P₀).mpr ⟨u, rfl⟩) hnP
  · obtain ⟨t, he⟩ := (mem_unp P₀).mp hU; obtain ⟨rfl, hu⟩ := Prod.mk.inj he
    exact congrArg (fun x ↦ (P₀.lowerGet x).1) (up_inj P₀ hV (Subtype.ext hu.symm))
private theorem mem_W_lowerGet (hV : K.IsGradientVectorField V) (hτ₀ : K.IsFieldCritical V τ₀.1)
    {t : Fin (P₀.length + 1)} {γ : Face K} (hp : ((P₀.lowerGet t).1, γ) ∈ K.reverseAlong V P₀) :
    γ = (P₀.upperGet t).1 := by
  rcases mem_reverseAlong_iff.mp hp with ⟨hpV, hnP⟩ | hU
  · obtain ⟨u, rfl, rfl⟩ := mem_V_lowerGet P₀ hV.1 hτ₀ hpV
    exact absurd ((mem_prd P₀).mpr ⟨u, rfl⟩) hnP
  · obtain ⟨s, he⟩ := (mem_unp P₀).mp hU; obtain ⟨hl, rfl⟩ := Prod.mk.inj he
    exact congrArg (fun x ↦ (P₀.upperGet x).1) (lo_inj P₀ hV hl.symm)
private theorem not_mem_W_crit {γ : Face K} (hc : K.IsFieldCritical (K.reverseAlong V P₀) γ) :
    γ ∉ P₀.allFacesSet := fun hm ↦ ((mem_all P₀).mp hm).elim
  (fun ⟨s, h⟩ ↦ hc.2 _ (h ▸ mem_W_revEnter P₀ s)) fun ⟨s, h⟩ ↦ hc.1 _ (h ▸ mem_W_revEnter P₀ s)
private theorem upperGet_ne_W_crit {c : K.RealizationCell (m + 1)}
    (hc : K.IsFieldCritical (K.reverseAlong V P₀) c.1) (s) : c ≠ P₀.upperGet s := fun e ↦
  not_mem_W_crit P₀ hc ((mem_all P₀).mpr (.inl ⟨s, congrArg Subtype.val e.symm⟩))
end P0Props
end Predicates

/-! ### 2. Forward and reversed segments along `P₀` and weight preservation -/

section Segments
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

/-- Forward `V`-subsegment of `P₀` from `P₀.upperGet s₀` to `P₀.upperGet t₀` for `s₀ ≤ t₀`. -/
def fwdSegment (P₀ : K.StepTrajectory V σ₀ τ₀) (s₀ t₀ : Fin (P₀.length + 1)) (h : s₀ ≤ t₀) :
    K.Trajectory V (P₀.upperGet s₀) (P₀.upperGet t₀) :=
  if hlt : s₀ < t₀ then
    let u : Fin P₀.length := ⟨s₀.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ t₀.2)⟩
    .consCell (P₀.lowerGet s₀) (unp_sub_notV P₀ s₀).1 (unp_sub_notV P₀ s₀).2
      (mem_V_fwdEnter P₀ u) (fwdSegment P₀ u.succ t₀ hlt)
  else (Fin.le_antisymm h (not_lt.mp hlt)) ▸ .nil
termination_by t₀.1 - s₀.1
decreasing_by change t₀.1 - (s₀.1 + 1) < t₀.1 - s₀.1; omega
@[simp] theorem fwdSegment_self (P₀ : K.StepTrajectory V σ₀ τ₀) (s₀ : Fin (P₀.length + 1))
    (h : s₀ ≤ s₀ := le_rfl) : fwdSegment P₀ s₀ s₀ h = .nil := by
  rw [fwdSegment, dite_eq_right fun h ↦ absurd h (lt_irrefl _)]
private theorem fwdSegment_step_lt (P₀ : K.StepTrajectory V σ₀ τ₀)
    {s₀ t₀ : Fin (P₀.length + 1)} (hlt : s₀ < t₀) :
    let u : Fin P₀.length := ⟨s₀.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ t₀.2)⟩
    fwdSegment P₀ s₀ t₀ hlt.le = .consCell (P₀.lowerGet s₀) (unp_sub_notV P₀ s₀).1
      (unp_sub_notV P₀ s₀).2 (mem_V_fwdEnter P₀ u) (fwdSegment P₀ u.succ t₀ hlt) := by
  rw [fwdSegment, dite_eq_left hlt]
private theorem fwd_step (P₀ : K.StepTrajectory V σ₀ τ₀) (u : Fin P₀.length)
    (t₀ : Fin (P₀.length + 1)) (h : u.succ ≤ t₀) :
    fwdSegment P₀ u.castSucc t₀ (le_trans (Fin.castSucc_le_succ u) h) =
      .consCell (P₀.lowerGet u.castSucc) (unp_sub_notV P₀ u.castSucc).1
        (unp_sub_notV P₀ u.castSucc).2 (mem_V_fwdEnter P₀ u) (fwdSegment P₀ u.succ t₀ h) :=
  fwdSegment_step_lt P₀ (lt_of_lt_of_le Fin.castSucc_lt_succ h)
theorem fwdSegment_step (P₀ : K.StepTrajectory V σ₀ τ₀) (u : Fin P₀.length)
    (t₀ : Fin (P₀.length + 1)) (h : u.succ ≤ t₀) :
    ∃ (hs : (P₀.lowerGet u.castSucc).1.1 ⊆ (P₀.upperGet u.castSucc).1.1)
      (hu : ((P₀.lowerGet u.castSucc).1, (P₀.upperGet u.castSucc).1) ∉ V),
      fwdSegment P₀ u.castSucc t₀ (le_trans (Fin.castSucc_le_succ u) h) =
        .consCell (P₀.lowerGet u.castSucc) hs hu (mem_V_fwdEnter P₀ u)
          (fwdSegment P₀ u.succ t₀ h) := ⟨_, _, fwd_step P₀ u t₀ h⟩
theorem fwdSegment_append_fwdSegment (P₀ : K.StepTrajectory V σ₀ τ₀)
    {s₀ u₀ t₀ : Fin (P₀.length + 1)} (h₁ : s₀ ≤ u₀) (h₂ : u₀ ≤ t₀) :
    (fwdSegment P₀ s₀ u₀ h₁).append (fwdSegment P₀ u₀ t₀ h₂) =
      fwdSegment P₀ s₀ t₀ (le_trans h₁ h₂) := by
  by_cases hlt : s₀ < u₀
  · let u : Fin P₀.length := ⟨s₀.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ u₀.2)⟩
    change (fwdSegment P₀ u.castSucc u₀ _).append _ = fwdSegment P₀ u.castSucc t₀ _
    rw [fwd_step P₀ u u₀ hlt, Trajectory.consCell_append,
      fwdSegment_append_fwdSegment P₀ hlt h₂, ← fwd_step P₀ u t₀ (le_trans hlt h₂)]
  · obtain rfl : s₀ = u₀ := Fin.le_antisymm h₁ (not_lt.mp hlt); simp
termination_by u₀.1 - s₀.1
decreasing_by change u₀.1 - (s₀.1 + 1) < u₀.1 - s₀.1; omega
@[simp] theorem length_fwdSegment (P₀ : K.StepTrajectory V σ₀ τ₀) (s₀ t₀ : Fin (P₀.length + 1))
    (h : s₀ ≤ t₀) : (fwdSegment P₀ s₀ t₀ h).length = t₀.1 - s₀.1 := by
  by_cases hlt : s₀ < t₀
  · let u : Fin P₀.length := ⟨s₀.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ t₀.2)⟩
    change (fwdSegment P₀ u.castSucc t₀ _).length = _
    rw [fwd_step P₀ u t₀ hlt, Trajectory.length_consCell, length_fwdSegment P₀ u.succ]
    change (t₀.1 - (s₀.1 + 1)) + 1 = t₀.1 - s₀.1; omega
  · obtain rfl : s₀ = t₀ := Fin.le_antisymm h (not_lt.mp hlt); simp
termination_by t₀.1 - s₀.1
decreasing_by change t₀.1 - (s₀.1 + 1) < t₀.1 - s₀.1; omega

/-- Reversed `(K.reverseAlong V P₀)`-subsegment along `P₀` from `P₀.upperGet t₀` down to
`P₀.upperGet s₀` for `s₀ ≤ t₀`. -/
def revSegment (hV : K.IsDiscreteVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s₀ t₀ : Fin (P₀.length + 1)) (h : s₀ ≤ t₀) :
    K.Trajectory (K.reverseAlong V P₀) (P₀.upperGet t₀) (P₀.upperGet s₀) :=
  if hlt : s₀ < t₀ then
    let u : Fin P₀.length := ⟨t₀.1 - 1, by have := t₀.2; omega⟩
    have htu : u.succ = t₀ := Fin.ext (by simp [u]; have := Nat.zero_lt_of_lt hlt; omega)
    tL (congrArg P₀.upperGet htu) (.consCell (P₀.lowerGet u.castSucc)
      (hV.subset_of_mem (mem_V_fwdEnter P₀ u)) (prd_notW P₀ u) (mem_W_revEnter P₀ u.castSucc)
      (revSegment hV P₀ s₀ u.castSucc (by change s₀.1 ≤ t₀.1 - 1; omega)))
  else (Fin.le_antisymm h (not_lt.mp hlt)) ▸ .nil
termination_by t₀.1 - s₀.1
decreasing_by change (t₀.1 - 1) - s₀.1 < t₀.1 - s₀.1; omega
@[simp] theorem revSegment_self (hV : K.IsDiscreteVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s₀ : Fin (P₀.length + 1)) (h : s₀ ≤ s₀ := le_rfl) : revSegment hV P₀ s₀ s₀ h = .nil := by
  rw [revSegment, dite_eq_right fun h ↦ absurd h (lt_irrefl _)]
private theorem revSegment_step_lt (hV : K.IsDiscreteVectorField V)
    (P₀ : K.StepTrajectory V σ₀ τ₀) {s₀ t₀ : Fin (P₀.length + 1)} (hlt : s₀ < t₀) :
    let u : Fin P₀.length := ⟨t₀.1 - 1, by have := t₀.2; omega⟩
    have htu : u.succ = t₀ := Fin.ext (by simp [u]; have := Nat.zero_lt_of_lt hlt; omega)
    revSegment hV P₀ s₀ t₀ hlt.le = tL (congrArg P₀.upperGet htu)
      (.consCell (P₀.lowerGet u.castSucc) (hV.subset_of_mem (mem_V_fwdEnter P₀ u))
        (prd_notW P₀ u) (mem_W_revEnter P₀ u.castSucc)
        (revSegment hV P₀ s₀ u.castSucc (by change s₀.1 ≤ t₀.1 - 1; omega))) := by
  rw [revSegment, dite_eq_left hlt]
theorem revSegment_step (hV : K.IsDiscreteVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s₀ : Fin (P₀.length + 1)) (u : Fin P₀.length) (h : s₀ ≤ u.castSucc) :
    ∃ (hs : (P₀.lowerGet u.castSucc).1.1 ⊆ (P₀.upperGet u.succ).1.1)
      (hu : ((P₀.lowerGet u.castSucc).1, (P₀.upperGet u.succ).1) ∉ K.reverseAlong V P₀),
      revSegment hV P₀ s₀ u.succ (le_trans h (Fin.castSucc_le_succ u)) =
        .consCell (P₀.lowerGet u.castSucc) hs hu (mem_W_revEnter P₀ u.castSucc)
          (revSegment hV P₀ s₀ u.castSucc h) := by
  refine ⟨hV.subset_of_mem (mem_V_fwdEnter P₀ u), prd_notW P₀ u, ?_⟩
  rw [revSegment_step_lt hV P₀ (lt_of_le_of_lt h Fin.castSucc_lt_succ)]
  have hu : (⟨u.succ.1 - 1, by have := u.2; simp⟩ : Fin P₀.length) = u := by ext; simp
  cases hu; rfl
theorem revSegment_append_revSegment (hV : K.IsDiscreteVectorField V)
    (P₀ : K.StepTrajectory V σ₀ τ₀) {s₀ u₀ t₀ : Fin (P₀.length + 1)}
    (h₁ : s₀ ≤ u₀) (h₂ : u₀ ≤ t₀) :
    (revSegment hV P₀ u₀ t₀ h₂).append (revSegment hV P₀ s₀ u₀ h₁) =
      revSegment hV P₀ s₀ t₀ (le_trans h₁ h₂) := by
  by_cases hlt : u₀ < t₀
  · rw [revSegment_step_lt hV P₀ hlt]
    have appL {a a' b c : K.RealizationCell (m + 1)} (e : a = a')
        (T : K.Trajectory (K.reverseAlong V P₀) a b) (S : K.Trajectory _ b c) :
        (tL e T).append S = tL e (T.append S) := by subst e; rfl
    rw [appL, Trajectory.consCell_append, revSegment_append_revSegment hV P₀ h₁,
      ← revSegment_step_lt hV P₀ (lt_of_le_of_lt h₁ hlt)]
  · obtain rfl : u₀ = t₀ := Fin.le_antisymm h₂ (not_lt.mp hlt); simp
termination_by t₀.1 - u₀.1
decreasing_by change t₀.1 - 1 - u₀.1 < t₀.1 - u₀.1; omega
@[simp] theorem length_revSegment (hV : K.IsDiscreteVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s₀ t₀ : Fin (P₀.length + 1)) (h : s₀ ≤ t₀) :
    (revSegment hV P₀ s₀ t₀ h).length = t₀.1 - s₀.1 := by
  by_cases hlt : s₀ < t₀
  · rw [revSegment_step_lt hV P₀ hlt, show ∀ {a a' b : K.RealizationCell (m + 1)} (e : a = a')
      (T : K.Trajectory (K.reverseAlong V P₀) a b), (tL e T).length = T.length from
      fun e _ ↦ by subst e; rfl, Trajectory.length_consCell, length_revSegment hV P₀ s₀]
    change (t₀.1 - 1 - s₀.1) + 1 = t₀.1 - s₀.1; omega
  · obtain rfl : s₀ = t₀ := Fin.le_antisymm h (not_lt.mp hlt); simp
termination_by t₀.1 - s₀.1
decreasing_by change t₀.1 - 1 - s₀.1 < t₀.1 - s₀.1; omega

private theorem wt_fwdR [LinearOrder ι] (R : Type v) [Ring R] (P₀ : K.StepTrajectory V σ₀ τ₀)
    {s₀ t₀ t₁ : Fin (P₀.length + 1)} (e : t₀ = t₁) (h₀ : s₀ ≤ t₀) (h₁ : s₀ ≤ t₁) :
    (fwdSegment P₀ s₀ t₀ h₀).weight R = (fwdSegment P₀ s₀ t₁ h₁).weight R := by subst e; rfl
/-- Forward and reversed segments between `s₀ ≤ t₀` along `P₀` have equal Forman weights. -/
@[simp] theorem weight_revSegment_eq_fwdSegment [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsDiscreteVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s₀ t₀ : Fin (P₀.length + 1)) (h : s₀ ≤ t₀) :
    (revSegment hV P₀ s₀ t₀ h).weight R = (fwdSegment P₀ s₀ t₀ h).weight R := by
  by_cases hlt : s₀ < t₀
  · let u : Fin P₀.length := ⟨t₀.1 - 1, by have := t₀.2; omega⟩
    have htu : u.succ = t₀ := Fin.ext (by simp [u]; have := Nat.zero_lt_of_lt hlt; omega)
    have hle : s₀ ≤ u.castSucc := by change s₀.1 ≤ t₀.1 - 1; omega
    rw [revSegment_step_lt hV P₀ hlt, wt_tL, Trajectory.weight_consCell,
      weight_revSegment_eq_fwdSegment R hV P₀ s₀ u.castSucc hle,
      ← wt_fwdR R P₀ htu (le_trans hle (Fin.castSucc_le_succ u)) hlt.le,
      ← fwdSegment_append_fwdSegment P₀ hle (Fin.castSucc_le_succ u), Trajectory.weight_append,
      fwd_step P₀ u u.succ le_rfl, fwdSegment_self, Trajectory.weight_consCell,
      Trajectory.weight_nil, mul_one,
      ((P₀.upperGet u.succ).commute_incidence R (P₀.lowerGet u.castSucc) _).eq,
      (Trajectory.commute_weight R (fwdSegment P₀ s₀ u.castSucc hle) _).eq]
  · obtain rfl : s₀ = t₀ := Fin.le_antisymm h (not_lt.mp hlt); simp
termination_by t₀.1 - s₀.1
decreasing_by change t₀.1 - 1 - s₀.1 < t₀.1 - s₀.1; omega
private theorem sp_pre_suf (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    (P₀.prefixTrajectory s).stepPairs ++ (P₀.suffixStepTrajectory s).init.stepPairs =
      P₀.init.stepPairs := by
  have h := congrArg (·.init.stepPairs) (P₀.prefixTrajectory_appendStep_suffixStepTrajectory s)
  rwa [sp_appSt] at h
theorem stepPairs_fwdSegment_zero (P₀ : K.StepTrajectory V σ₀ τ₀) (s₀ : Fin (P₀.length + 1)) :
    (fwdSegment P₀ 0 s₀ (Fin.zero_le s₀)).stepPairs = (P₀.prefixTrajectory s₀).stepPairs := by
  have htake (s : Fin (P₀.length + 1)) :
      (P₀.prefixTrajectory s).stepPairs = P₀.init.stepPairs.take s.1 := by
    have hl : (P₀.prefixTrajectory s).stepPairs.length = s.1 := by
      rw [Trajectory.length_stepPairs, P₀.length_prefixTrajectory]
    have h1 := congrArg (List.take s.1) (sp_pre_suf P₀ s)
    rwa [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le] at h1
  have hst : ∀ k (hk : k < P₀.length + 1),
      (fwdSegment P₀ 0 ⟨k, hk⟩ (Fin.zero_le _)).stepPairs = P₀.init.stepPairs.take k := by
    intro k; induction k with
    | zero => intro _; change (fwdSegment P₀ 0 0 (Fin.zero_le 0)).stepPairs = []
              rw [fwdSegment_self]; rfl
    | succ k ih =>
      intro hk; have hkLt : k < P₀.length := Nat.lt_of_succ_lt_succ hk
      let u : Fin P₀.length := ⟨k, hkLt⟩
      have hsp := congrArg Trajectory.stepPairs
        (fwdSegment_append_fwdSegment P₀ (Fin.zero_le u.castSucc) (Fin.castSucc_le_succ u))
      rw [sp_app, fwd_step P₀ u u.succ le_rfl, fwdSegment_self] at hsp
      have ihk : (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).stepPairs =
          P₀.init.stepPairs.take k := ih (Nat.lt_succ_of_lt hkLt)
      change (fwdSegment P₀ 0 u.succ (Fin.zero_le _)).stepPairs = P₀.init.stepPairs.take (k + 1)
      rw [← hsp, tr_sp, ihk,
        List.take_succ_eq_append_getElem (by rw [Trajectory.length_stepPairs]; exact hkLt),
        ← stepPairs_getElem_P0 P₀ u]; rfl
  exact (hst s₀.1 s₀.2).trans (htake s₀).symm
theorem weight_prefixTrajectory_eq_fwdSegment [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (s₀ : Fin (P₀.length + 1)) :
    (P₀.prefixTrajectory s₀).weight R = (fwdSegment P₀ 0 s₀ (Fin.zero_le s₀)).weight R := by
  have h := Trajectory.ext_stepPairs
    ((sp_tL P₀.upperGet_zero (fwdSegment P₀ 0 s₀ (Fin.zero_le s₀))).trans
      (stepPairs_fwdSegment_zero P₀ s₀))
  rw [← h, wt_tL]
theorem fwdSegment_split [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) {a b : Fin (P₀.length + 1)} (u : Fin P₀.length)
    (h₁ : a ≤ u.castSucc) (h₂ : u.succ ≤ b) :
    (fwdSegment P₀ a b (le_trans h₁ (le_trans (Fin.castSucc_le_succ u) h₂))).weight R =
      (fwdSegment P₀ a u.castSucc h₁).weight R *
        (-((P₀.upperGet u.castSucc).incidence R (P₀.lowerGet u.castSucc) *
          (P₀.upperGet u.succ).incidence R (P₀.lowerGet u.castSucc))) *
        (fwdSegment P₀ u.succ b h₂).weight R := by
  rw [← fwdSegment_append_fwdSegment P₀ h₁ (le_trans (Fin.castSucc_le_succ u) h₂),
    Trajectory.weight_append, fwd_step P₀ u b h₂, Trajectory.weight_consCell, mul_assoc]
theorem weight_stepTrajectory_split [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (u : Fin P₀.length) :
    P₀.weight R = (fwdSegment P₀ 0 u.castSucc (Fin.zero_le _)).weight R *
      (-((P₀.upperGet u.castSucc).incidence R (P₀.lowerGet u.castSucc) *
        (P₀.upperGet u.succ).incidence R (P₀.lowerGet u.castSucc))) *
      (P₀.suffixStepTrajectory u.succ).weight R := by
  have hw := congrArg (StepTrajectory.weight R)
    (P₀.prefixTrajectory_appendStep_suffixStepTrajectory u.castSucc)
  rw [Trajectory.weight_appendStep, weight_prefixTrajectory_eq_fwdSegment] at hw
  have hsuf : P₀.suffixStepTrajectory u.castSucc =
      .consCell (P₀.lowerGet u.castSucc) (unp_sub_notV P₀ u.castSucc).1
        (unp_sub_notV P₀ u.castSucc).2 (mem_V_fwdEnter P₀ u) (P₀.suffixStepTrajectory u.succ) := by
    apply StepTrajectory.ext_stepPairs
    have h1 := congrArg (List.drop u.1) (sp_pre_suf P₀ u.castSucc)
    have h2 := congrArg (List.drop (u.1 + 1)) (sp_pre_suf P₀ u.succ)
    have hl₁ : (P₀.prefixTrajectory u.castSucc).stepPairs.length = u.1 := by
      rw [Trajectory.length_stepPairs, P₀.length_prefixTrajectory]; rfl
    have hl₂ : (P₀.prefixTrajectory u.succ).stepPairs.length = u.1 + 1 := by
      rw [Trajectory.length_stepPairs, P₀.length_prefixTrajectory]; rfl
    rw [List.drop_append_of_le_length hl₁.ge, List.drop_of_length_le hl₁.le, List.nil_append] at h1
    rw [List.drop_append_of_le_length hl₂.ge, List.drop_of_length_le hl₂.le, List.nil_append] at h2
    rw [h1, ← List.cons_getElem_drop_succ (h := P₀.init.length_stepPairs ▸ u.2),
      stepPairs_getElem_P0 P₀ u, ← h2, st_sp]
  rw [← hw, hsuf, StepTrajectory.weight_consCell, mul_assoc]
end Segments

/-! ### 3. Trajectory rigidity along `P₀` and clean-path equivalences -/

section Rigidity
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

section MapLo
variable (P₀ : K.StepTrajectory V σ₀ τ₀) {V₁ V₂ : Set K.FacePair}
  (heq : ∀ p : K.FacePair, p.1 ∉ P₀.allFacesSet → (p ∈ V₁ ↔ p ∈ V₂))
private def trajMapLo : ∀ {b₀ b₁ : K.RealizationCell (m + 1)} (T : K.Trajectory V₁ b₀ b₁),
    (∀ α ∈ T.lowerFaces, α ∉ P₀.allFacesSet) → K.Trajectory V₂ b₀ b₁
  | _, _, .nil, _ => .nil
  | _, _, .cons α hs hc hu hp r, hlo => have hα := hlo α (.head _)
    .cons α hs hc ((heq _ hα).not.mp hu) ((heq _ hα).mp hp)
      (trajMapLo r fun x hx ↦ hlo x (.tail _ hx))
private theorem sp_mapLo {b₀ b₁ : K.RealizationCell (m + 1)} (T : K.Trajectory V₁ b₀ b₁) (hlo) :
    (trajMapLo P₀ heq T hlo).stepPairs = T.stepPairs := by
  induction T with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) (ih _)
private theorem up_mapLo {b₀ b₁ : K.RealizationCell (m + 1)} (T : K.Trajectory V₁ b₀ b₁) (hlo) :
    (trajMapLo P₀ heq T hlo).upperCells = T.upperCells := by
  induction T with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) (ih _)
private theorem lo_mapLo {b₀ b₁ : K.RealizationCell (m + 1)} (T : K.Trajectory V₁ b₀ b₁) (hlo) :
    (trajMapLo P₀ heq T hlo).lowerFaces = T.lowerFaces := by
  induction T with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) (ih _)
private theorem wt_mapLo [LinearOrder ι] (R : Type v) [Ring R] {b₀ b₁ : K.RealizationCell (m + 1)}
    (T : K.Trajectory V₁ b₀ b₁) (hlo) : (trajMapLo P₀ heq T hlo).weight R = T.weight R := by
  induction T with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ * ·) (ih _)
end MapLo

private def stepEquivOfPred (P₀ : K.StepTrajectory V σ₀ τ₀) {σ : K.RealizationCell (m + 1)}
    {τ : K.RealizationCell m} (Q : ∀ {V'}, K.StepTrajectory V' σ τ → Prop)
    (hlo : ∀ {V'} {S : K.StepTrajectory V' σ τ}, Q S → ∀ γ ∈ S.init.lowerFaces, γ ∉ P₀.allFacesSet)
    (hlast : ∀ {V'} {S : K.StepTrajectory V' σ τ}, Q S →
      τ.1 ∉ P₀.allFacesSet ∨ S.lastUpper.1 ∉ P₀.allFacesSet)
    (hpres : ∀ {V₁ V₂} (heq : ∀ p : K.FacePair, p.1 ∉ P₀.allFacesSet → (p ∈ V₁ ↔ p ∈ V₂))
      (S : K.StepTrajectory V₁ σ τ) (hl) (hu), Q S →
      Q ⟨S.lastUpper, trajMapLo P₀ heq S.init hl, S.subset_last, hu⟩) :
    {S : K.StepTrajectory (K.reverseAlong V P₀) σ τ // Q S} ≃
      {S : K.StepTrajectory V σ τ // Q S} where
  toFun S := have heq : ∀ p : K.FacePair, p.1 ∉ P₀.allFacesSet →
      (p ∈ K.reverseAlong V P₀ ↔ p ∈ V) :=
    fun _ h ↦ mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (.inl h)
    ⟨⟨S.1.lastUpper, trajMapLo P₀ heq S.1.init (hlo S.2), S.1.subset_last, fun hm ↦
      S.1.unpaired_last ((mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (hlast S.2)).mpr hm)⟩,
      hpres heq S.1 _ _ S.2⟩
  invFun S := have heq : ∀ p : K.FacePair, p.1 ∉ P₀.allFacesSet →
      (p ∈ V ↔ p ∈ K.reverseAlong V P₀) :=
    fun _ h ↦ (mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (.inl h)).symm
    ⟨⟨S.1.lastUpper, trajMapLo P₀ heq S.1.init (hlo S.2), S.1.subset_last, fun hm ↦
      S.1.unpaired_last ((mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (hlast S.2)).mp hm)⟩,
      hpres heq S.1 _ _ S.2⟩
  left_inv S := Subtype.ext (StepTrajectory.ext_stepPairs (by simp [sp_mapLo]))
  right_inv S := Subtype.ext (StepTrajectory.ext_stepPairs (by simp [sp_mapLo]))

/-- Weight-preserving bijection between same-dim `W`- and `V`-trajectories disjoint from `P₀`. -/
def disjointTrajectoryEquiv (P₀ : K.StepTrajectory V σ₀ τ₀)
    (β₀ β₁ : K.RealizationCell (m + 1)) :
    {T : K.Trajectory (K.reverseAlong V P₀) β₀ β₁ // ¬ MeetsP0 P₀ T} ≃
      {T : K.Trajectory V β₀ β₁ // ¬ MeetsP0 P₀ T} where
  toFun T := ⟨trajMapLo P₀ (fun _ h ↦ mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (.inl h))
    T.1 (not_mem_allFacesSet_of_not_meetsP0 P₀ T.2).2,
    by simpa [meetsP0_iff, up_mapLo, lo_mapLo] using T.2⟩
  invFun T := ⟨trajMapLo P₀
    (fun _ h ↦ (mem_reverseAlong_iff_of_not_mem_allFacesSet P₀ (.inl h)).symm)
    T.1 (not_mem_allFacesSet_of_not_meetsP0 P₀ T.2).2,
    by simpa [meetsP0_iff, up_mapLo, lo_mapLo] using T.2⟩
  left_inv T := Subtype.ext (Trajectory.ext_stepPairs (by simp [sp_mapLo]))
  right_inv T := Subtype.ext (Trajectory.ext_stepPairs (by simp [sp_mapLo]))
@[simp] theorem weight_disjointTrajectoryEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (β₀ β₁ : K.RealizationCell (m + 1)) (T) :
    (disjointTrajectoryEquiv P₀ β₀ β₁ T).1.weight R = T.1.weight R := wt_mapLo P₀ _ R T.1 _

/-- Weight-preserving bijection between step `W`- and `V`-trajectories disjoint from `P₀`. -/
def disjointStepTrajectoryEquiv (P₀ : K.StepTrajectory V σ₀ τ₀)
    (σ : K.RealizationCell (m + 1)) (τ : K.RealizationCell m) :
    {S : K.StepTrajectory (K.reverseAlong V P₀) σ τ // ¬ StepMeetsP0 P₀ S} ≃
      {S : K.StepTrajectory V σ τ // ¬ StepMeetsP0 P₀ S} :=
  stepEquivOfPred P₀ (fun S ↦ ¬ StepMeetsP0 P₀ S)
    (fun h γ hγ ↦ (not_mem_allFacesSet_of_not_stepMeetsP0 P₀ h).2 γ (List.mem_append_left _ hγ))
    (fun h ↦ .inl ((not_mem_allFacesSet_of_not_stepMeetsP0 P₀ h).2 τ.1
      (List.mem_append_right _ (List.mem_singleton_self _))))
    (fun _ S _ _ h ↦ by simpa [stepMeetsP0_iff, st_up, st_lo, up_mapLo, lo_mapLo] using h)
@[simp] theorem weight_disjointStepTrajectoryEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (σ : K.RealizationCell (m + 1)) (τ : K.RealizationCell m)
    (S) : (disjointStepTrajectoryEquiv P₀ σ τ S).1.weight R = S.1.weight R :=
  congrArg (· * S.1.lastUpper.incidence R τ) (wt_mapLo P₀ _ R S.1.init _)

private theorem leaves_lo {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {β : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} {S : K.StepTrajectory V' β τ}
    (hS : LeavesP0Cleanly P₀ S) : ∀ α ∈ S.lowerFaces, α ∉ P₀.allFacesSet := fun α hα ↦
  lower_not_mem P₀ ((List.mem_append.mp hα).elim (lo_card S.init)
    fun e ↦ (List.mem_singleton.mp e) ▸ τ.2) (hS.2 α hα)
/-- Weight-preserving bijection between `W`- and `V`-step trajectories leaving `P₀` cleanly. -/
def leavesP0CleanlyEquiv (P₀ : K.StepTrajectory V σ₀ τ₀) (β : K.RealizationCell (m + 1))
    (τ : K.RealizationCell m) :
    {S : K.StepTrajectory (K.reverseAlong V P₀) β τ // LeavesP0Cleanly P₀ S} ≃
      {S : K.StepTrajectory V β τ // LeavesP0Cleanly P₀ S} :=
  stepEquivOfPred P₀ (fun S ↦ LeavesP0Cleanly P₀ S)
    (fun h γ hγ ↦ leaves_lo h γ (List.mem_append_left _ hγ))
    (fun h ↦ .inl (leaves_lo h τ.1 (List.mem_append_right _ (List.mem_singleton_self _))))
    (fun _ S _ _ h ↦ by simpa [leavesP0Cleanly_iff, st_lo, up_mapLo, lo_mapLo] using h)
@[simp] theorem weight_leavesP0CleanlyEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (β : K.RealizationCell (m + 1)) (τ : K.RealizationCell m)
    (S) : (leavesP0CleanlyEquiv P₀ β τ S).1.weight R = S.1.weight R :=
  congrArg (· * S.1.lastUpper.incidence R τ) (wt_mapLo P₀ _ R S.1.init _)

/-- Weight-preserving bijection between `W`- and `V`-step trajectories entering `P₀` cleanly. -/
def entersP0CleanlyEquiv (P₀ : K.StepTrajectory V σ₀ τ₀) (σ : K.RealizationCell (m + 1))
    (α : K.RealizationCell m) :
    {T : K.StepTrajectory (K.reverseAlong V P₀) σ α // EntersP0Cleanly P₀ T} ≃
      {T : K.StepTrajectory V σ α // EntersP0Cleanly P₀ T} :=
  stepEquivOfPred P₀ (fun T ↦ EntersP0Cleanly P₀ T)
    (fun hT γ hγ ↦ lower_not_mem P₀ (lo_card _ hγ) (hT.2 γ hγ))
    (fun {V'} {T} hT ↦ .inr (upper_not_mem P₀ (hT.1 _ T.init.mem_upperCells_of_right)))
    (fun _ T _ _ h ↦ by simpa [entersP0Cleanly_iff, up_mapLo, lo_mapLo] using h)
@[simp] theorem weight_entersP0CleanlyEquiv [LinearOrder ι] (R : Type v) [Ring R]
    (P₀ : K.StepTrajectory V σ₀ τ₀) (σ : K.RealizationCell (m + 1)) (α : K.RealizationCell m)
    (T) : (entersP0CleanlyEquiv P₀ σ α T).1.weight R = T.1.weight R :=
  congrArg (· * T.1.lastUpper.incidence R α) (wt_mapLo P₀ _ R T.1.init _)

/-- Every `V`-trajectory between upper cells `P₀.upperGet s` and `P₀.upperGet t` satisfies
`s ≤ t` and equals `fwdSegment`. -/
theorem traj_V_between_upperGet (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) {s t : Fin (hpair.uniqueTrajectory.length + 1)}
    (Q : K.Trajectory V (hpair.uniqueTrajectory.upperGet s) (hpair.uniqueTrajectory.upperGet t)) :
    ∃ hst : s ≤ t, Q = fwdSegment hpair.uniqueTrajectory s t hst := by
  let P₀ := hpair.uniqueTrajectory
  cases hQ : Q.length with
  | zero =>
    obtain ⟨e, hQn⟩ := traj_eq_nil_of_len0 Q hQ; obtain rfl := up_inj P₀ hV e
    exact ⟨le_rfl, hQn.trans (fwdSegment_self P₀ s).symm⟩
  | succ _ =>
    by_cases hts : t ≤ s
    · have hc := hV.2 _ (Q.append (fwdSegment P₀ t s hts))
      rw [Trajectory.length_append, hQ] at hc; omega
    · have hst : s ≤ t := le_of_not_ge hts; refine ⟨hst, ?_⟩
      let mk (R : K.Trajectory V (P₀.upperGet s) (P₀.upperGet t)) : K.StepTrajectory V σ₀ τ₀ :=
        sL P₀.upperGet_zero ((fwdSegment P₀ 0 s (Fin.zero_le s)).appendStep
          (R.appendStep (P₀.suffixStepTrajectory t)))
      have hsp := congrArg (·.init.stepPairs) ((hpair.eq_uniqueTrajectory (mk Q)).trans
        (hpair.eq_uniqueTrajectory (mk (fwdSegment P₀ s t hst))).symm)
      rw [sp_sL, sp_sL, sp_appSt, sp_appSt, sp_appSt, sp_appSt] at hsp
      exact Trajectory.ext_stepPairs (List.append_cancel_right (List.append_cancel_left hsp))

private theorem extend_to_tau0 (P₀ : K.StepTrajectory V σ₀ τ₀)
    (huniq : ∀ P' : K.StepTrajectory V σ₀ τ₀, P' = P₀) {s u : Fin (P₀.length + 1)}
    (T : K.StepTrajectory V (P₀.upperGet s) (P₀.lowerGet u)) :
    s.1 + T.init.length + (P₀.length - u.1) = P₀.length ∧
      ∀ p ∈ T.init.stepPairs, p ∈ P₀.pairedSet := by
  have hlenP : P₀.init.length = P₀.length := rfl
  have hsuf (v : Fin (P₀.length + 1)) :
      (P₀.suffixStepTrajectory v).init.length = P₀.length - v.1 := by
    have h0 := congrArg StepTrajectory.length
      (P₀.prefixTrajectory_appendStep_suffixStepTrajectory v)
    rw [Trajectory.length_appendStep, P₀.length_prefixTrajectory] at h0
    change v.1 + (P₀.suffixStepTrajectory v).init.length = P₀.length at h0; omega
  by_cases hlt : u.1 < P₀.length
  · obtain ⟨u', rfl⟩ : ∃ u' : Fin P₀.length, u = u'.castSucc := ⟨⟨u.1, hlt⟩, Fin.ext rfl⟩
    let P' : K.StepTrajectory V σ₀ τ₀ := sL P₀.upperGet_zero
      ((fwdSegment P₀ 0 s (Fin.zero_le s)).appendStep (T.init.appendStep
        (.consCell (P₀.lowerGet u'.castSucc) T.subset_last T.unpaired_last
          (mem_V_fwdEnter P₀ u') (P₀.suffixStepTrajectory u'.succ))))
    have hsp := congrArg (·.init.stepPairs) (huniq P'); rw [sp_sL, sp_appSt, sp_appSt, st_sp] at hsp
    have hl := congrArg List.length hsp
    simp only [List.length_append, List.length_cons, Trajectory.length_stepPairs,
      length_fwdSegment, hsuf, Fin.val_succ, Fin.val_zero, Nat.sub_zero] at hl
    rw [hlenP] at hl; rw [Fin.val_castSucc]
    exact ⟨by omega, fun p hp ↦ show p ∈ P₀.init.stepPairs from
      hsp ▸ List.mem_append_right _ (List.mem_append_left _ hp)⟩
  · have hlu : u = Fin.last P₀.length := Fin.ext (by simp; have := u.2; omega)
    subst hlu; have hlτ : P₀.lowerGet (Fin.last P₀.length) = τ₀ := P₀.lowerGet_last
    let P' : K.StepTrajectory V σ₀ τ₀ := sL P₀.upperGet_zero
      ((fwdSegment P₀ 0 s (Fin.zero_le s)).appendStep ⟨T.lastUpper, T.init,
        congrArg (·.1.1) hlτ ▸ T.subset_last, congrArg Subtype.val hlτ ▸ T.unpaired_last⟩)
    have hsp := congrArg (·.init.stepPairs) (huniq P'); rw [sp_sL, sp_appSt] at hsp
    have hl := congrArg List.length hsp
    simp only [List.length_append, Trajectory.length_stepPairs, length_fwdSegment,
      Fin.val_zero, Nat.sub_zero] at hl
    rw [hlenP] at hl; rw [Fin.val_last]
    exact ⟨by omega, fun p hp ↦ show p ∈ P₀.init.stepPairs from hsp ▸ List.mem_append_right _ hp⟩

private theorem split_V_prefix_of_W (hV : K.IsGradientVectorField V)
    (hτ₀ : K.IsFieldCritical V τ₀.1)
    (P₀ : K.StepTrajectory V σ₀ τ₀) :
    ∀ {b c : K.RealizationCell (m + 1)} (Q : K.Trajectory (K.reverseAlong V P₀) b c),
      (∃ R : K.Trajectory V b c, R.stepPairs = Q.stepPairs ∧ ∀ p ∈ R.stepPairs, p ∉ P₀.pairedSet) ∨
        ∃ (c' : K.RealizationCell (m + 1)) (R : K.Trajectory V b c') (u : Fin (P₀.length + 1))
          (_ : (P₀.lowerGet u).1.1 ⊆ c'.1.1) (_ : ((P₀.lowerGet u).1, c'.1) ∉ K.reverseAlong V P₀)
          (r : K.Trajectory (K.reverseAlong V P₀) (P₀.upperGet u) c),
          (∀ p ∈ R.stepPairs, p ∉ P₀.pairedSet) ∧ r.length < Q.length ∧
            Q.stepPairs = R.stepPairs ++ ((P₀.lowerGet u).1, (P₀.upperGet u).1) :: r.stepPairs
  | _, _, .nil => .inl ⟨.nil, rfl, fun _ h ↦ by rw [sp_nil] at h; cases h⟩
  | b, _, .cons α hs hc huW hpW r => by
    rcases mem_reverseAlong_iff.mp hpW with ⟨hpV, hnP⟩ | hU
    · have huV : (α, b.1) ∉ V := fun hαV ↦ by
        obtain ⟨u, he⟩ := (mem_prd P₀).mp (by_contra fun hn ↦ huW (.inl ⟨hαV, hn⟩))
        have hβ := mem_W_lowerGet P₀ hV hτ₀ ((Prod.mk.inj he).1 ▸ hpW)
        exact unp_sub_notV P₀ u.castSucc |>.2 ((Prod.mk.inj he).1 ▸ hβ ▸ hpV)
      rcases split_V_prefix_of_W hV hτ₀ P₀ r with
        ⟨R, hsp, hno⟩ | ⟨c', R, u, hs', hu', r', hno, hlt, hsp⟩
      · exact .inl ⟨.cons α hs hc huV hpV R, congrArg (_ :: ·) hsp, fun p hp ↦
          (List.mem_cons.mp hp).elim (· ▸ hnP) (hno p)⟩
      · exact .inr ⟨c', .cons α hs hc huV hpV R, u, hs', hu', r',
          fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ hnP) (hno p),
          Nat.lt_succ_of_lt hlt, congrArg (_ :: ·) hsp⟩
    · obtain ⟨u, he⟩ := (mem_unp P₀).mp hU; obtain ⟨rfl, hβ⟩ := Prod.mk.inj he
      cases Subtype.ext hβ.symm
      refine .inr ⟨b, .nil, u, hs, huW, r, fun _ h ↦ ?_, Nat.lt_succ_self _, rfl⟩
      rw [sp_nil] at h; cases h

private theorem traj_rev_between_upperGet (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) {s t : Fin (hpair.uniqueTrajectory.length + 1)}
    (Q : K.Trajectory (K.reverseAlong V hpair.uniqueTrajectory)
      (hpair.uniqueTrajectory.upperGet s) (hpair.uniqueTrajectory.upperGet t)) :
    ∃ hts : t ≤ s, Q = revSegment hV.1 hpair.uniqueTrajectory t s hts := by
  let P₀ := hpair.uniqueTrajectory; have hdvd := hV.1
  suffices ∀ n (s : Fin (P₀.length + 1)) (Q : K.Trajectory (K.reverseAlong V P₀)
      (P₀.upperGet s) (P₀.upperGet t)), Q.length = n →
      ∃ hts : t ≤ s, Q = revSegment hdvd P₀ t s hts from this Q.length s Q rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s Q hQn
    rcases split_V_prefix_of_W hV hpair.isCritical_lower P₀ Q with
      ⟨R, hsp, hno⟩ | ⟨c', R, u, hs', hu', r, hno, hlt, hsp⟩
    · cases hR : R.length with
      | zero =>
        have hQl : Q.length = 0 := by rw [← Q.length_stepPairs, ← hsp, R.length_stepPairs, hR]
        obtain ⟨e, hQn'⟩ := traj_eq_nil_of_len0 Q hQl; obtain rfl := up_inj P₀ hV e
        exact ⟨le_rfl, hQn'.trans (revSegment_self hdvd P₀ s).symm⟩
      | succ _ =>
        obtain ⟨hst, rfl⟩ := traj_V_between_upperGet hV hpair R
        rcases lt_or_eq_of_le hst with hlt' | rfl
        · rw [fwdSegment_step_lt P₀ hlt', tr_sp] at hno
          exact absurd ((mem_prd P₀).mpr ⟨⟨s.1, Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt_succ t.2)⟩,
            rfl⟩) (hno _ (.head _))
        · simp at hR
    · by_cases hadj : ∃ u' : Fin P₀.length, u = u'.castSucc ∧ s = u'.succ ∧ R.length = 0
      · obtain ⟨u', rfl, rfl, hRl⟩ := hadj
        obtain ⟨htu, hr⟩ := ih r.length (hQn ▸ hlt) u'.castSucc r rfl
        obtain ⟨_, _, hrev⟩ := revSegment_step hdvd P₀ t u' htu
        refine ⟨le_trans htu (Fin.castSucc_le_succ u'), Trajectory.ext_stepPairs ?_⟩
        rw [hsp, List.length_eq_zero_iff.mp (R.length_stepPairs.trans hRl), List.nil_append, hr,
          hrev]; rfl
      · exfalso; by_cases hVmem : ((P₀.lowerGet u).1, c'.1) ∈ V
        · obtain ⟨u', rfl, hc'⟩ := mem_V_lowerGet P₀ hdvd hpair.isCritical_lower hVmem
          cases Subtype.ext hc'; obtain ⟨hst, rfl⟩ := traj_V_between_upperGet hV hpair R
          rcases lt_or_eq_of_le hst with hlt' | hEq
          · rw [fwdSegment_step_lt P₀ hlt', tr_sp] at hno
            exact hno _ (.head _) ((mem_prd P₀).mpr ⟨⟨s.1, _⟩, rfl⟩)
          · exact hadj ⟨u', rfl, hEq, by cases hEq; simp⟩
        · by_cases hus : u < s
          · let u' : Fin P₀.length := ⟨u.1, Nat.lt_of_lt_of_le hus (Nat.le_of_lt_succ s.2)⟩
            have hcz := hV.2 _ (R.append (.consCell (P₀.lowerGet u'.castSucc) hs' hVmem
              (mem_V_fwdEnter P₀ u') (fwdSegment P₀ u'.succ s hus)))
            rw [Trajectory.length_append, Trajectory.length_consCell] at hcz; omega
          · obtain ⟨hlen, hprd⟩ := extend_to_tau0 P₀ hpair.eq_uniqueTrajectory ⟨c', R, hs', hVmem⟩
            cases hR : R.length with
            | zero =>
              have hsuEq : s = u := Fin.ext (by
                have hlen' : s.1 + R.length + (P₀.length - u.1) = P₀.length := hlen
                rw [hR] at hlen'; have : s.1 ≤ u.1 := le_of_not_gt hus
                have : u.1 < P₀.length + 1 := u.2; omega)
              cases hsuEq; cases R with
              | nil => exact hu' (mem_W_revEnter P₀ s) | cons => simp at hR
            | succ _ =>
              cases R with | nil => simp at hR | cons => exact hno _ (.head _) (hprd _ (.head _))

/-- Every `W`-trajectory between upper cells `P₀.upperGet s` and `P₀.upperGet t` satisfies
`t ≤ s` and equals `revSegment`. -/
theorem traj_W_between_upperGet (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) {s t : Fin (hpair.uniqueTrajectory.length + 1)}
    (Q : K.Trajectory (K.cancelPair V hpair) (hpair.uniqueTrajectory.upperGet s)
      (hpair.uniqueTrajectory.upperGet t)) :
    ∃ hts : t ≤ s, Q = revSegment hV.1 hpair.uniqueTrajectory t s hts :=
  traj_rev_between_upperGet hV hpair Q

private theorem ex_up_tail {V' : Set K.FacePair} {b₀ b₁ : K.RealizationCell (m + 1)} {x : Face K} :
    ∀ (T : K.Trajectory V' b₀ b₁), x ∈ T.lowerFaces → ∃ γ ∈ T.upperCells.tail, (x, γ.1) ∈ V'
  | .nil, hx => by cases hx
  | .cons (β₁ := γ) _ _ _ _ hp r, hx => (List.mem_cons.mp hx).elim
      (fun e ↦ ⟨γ, r.mem_upperCells_of_left, e ▸ hp⟩) fun hm ↦
        let ⟨δ, hδ, hpδ⟩ := ex_up_tail r hm; ⟨δ, List.mem_of_mem_tail hδ, hpδ⟩

private structure FirstHit (P₀ : K.StepTrajectory V σ₀ τ₀) (V' : Set K.FacePair)
    {b c : K.RealizationCell (m + 1)} (T : K.Trajectory V' b c) where
  t₀ : Fin (P₀.length + 1)
  nextCell : K.RealizationCell (m + 1)
  prefixStep : K.StepTrajectory V' b (P₀.lowerGet t₀)
  clean : EntersP0Cleanly P₀ prefixStep
  enterMem : ((P₀.lowerGet t₀).1, nextCell.1) ∈ V'
  rest : K.Trajectory V' nextCell c
  eq_sp : T.stepPairs =
    prefixStep.init.stepPairs ++ ((P₀.lowerGet t₀).1, nextCell.1) :: rest.stepPairs

private def splitFirstP0 (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    (hIn : ∀ {s δ}, (δ, (P₀.upperGet s).1) ∈ V' → ∃ t, δ = (P₀.lowerGet t).1) :
    ∀ {b c : K.RealizationCell (m + 1)} (T : K.Trajectory V' b c),
      (∀ s, b ≠ P₀.upperGet s) → MeetsP0 P₀ T → FirstHit P₀ V' T
  | b, _, .nil, hb, hm => absurd hm fun ⟨γ, hγ, h⟩ ↦ h.elim
      (fun ⟨β, hβ, e⟩ ↦ upper_not_mem P₀ hb ((List.mem_singleton.mp hβ) ▸ e ▸ hγ))
      fun hlo ↦ by cases hlo
  | b, _, .cons (β₁ := β₁) α hs hc hu hp r, hb, hm => by
    classical
    by_cases hα : ∃ t₀, α = (P₀.lowerGet t₀).1
    · let t₀ := hα.choose; have ht₀ : α = (P₀.lowerGet t₀).1 := hα.choose_spec
      exact ⟨t₀, β₁, .single b (P₀.lowerGet t₀) (ht₀ ▸ hs) (ht₀ ▸ hu),
        ⟨fun β hβ s e ↦ hb s ((List.mem_singleton.mp hβ) ▸ e), fun _ h ↦ by cases h⟩,
        ht₀ ▸ hp, r, by change (α, β₁.1) :: r.stepPairs = [] ++ _ :: r.stepPairs; simp [ht₀]⟩
    · have hβ₁ : ∀ s, β₁ ≠ P₀.upperGet s := fun s e ↦ let ⟨t, ht⟩ := hIn (e ▸ hp); hα ⟨t, ht⟩
      have hmr : MeetsP0 P₀ r := by
        rcases hm with ⟨γ, hγ, ⟨β, hβ, rfl⟩ | hlo⟩
        · exact (List.mem_cons.mp hβ).elim (fun e ↦ absurd (e ▸ hγ) (upper_not_mem P₀ hb))
            fun hm' ↦ ⟨β.1, hγ, .inl ⟨β, hm', rfl⟩⟩
        · exact (List.mem_cons.mp hlo).elim (fun e ↦ absurd (e ▸ hγ)
            (lower_not_mem P₀ (Nat.succ.inj (hc.symm.trans b.2)) fun t e' ↦ hα ⟨t, e'⟩))
            fun hm' ↦ ⟨γ, hγ, .inr hm'⟩
      let fh := splitFirstP0 P₀ hIn r hβ₁ hmr
      exact ⟨fh.t₀, fh.nextCell, .consCell ⟨α, Nat.succ.inj (hc.symm.trans b.2)⟩ hs hu hp
        fh.prefixStep, ⟨fun β hβ s e ↦ (List.mem_cons.mp hβ).elim (fun e' ↦ hb s (e' ▸ e))
          (fh.clean.1 β · s e), fun γ hγ t e ↦ (List.mem_cons.mp hγ).elim
            (fun e' ↦ hα ⟨t, e'.symm.trans e⟩) (fh.clean.2 γ · t e)⟩,
        fh.enterMem, fh.rest, congrArg ((α, β₁.1) :: ·) fh.eq_sp⟩

private structure LastHit (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    {b : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (S : K.StepTrajectory V' b τ) where
  s₀ : Fin (P₀.length + 1)
  mid : K.Trajectory V' b (P₀.upperGet s₀)
  suffix : K.StepTrajectory V' (P₀.upperGet s₀) τ
  clean : LeavesP0Cleanly P₀ suffix
  eq_step : mid.appendStep suffix = S

private theorem leaves_sL {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {b b' : K.RealizationCell (m + 1)} {τ : K.RealizationCell m} (h : b = b')
    {S : K.StepTrajectory V' b τ} (hS : LeavesP0Cleanly P₀ S) : LeavesP0Cleanly P₀ (sL h S) := by
  subst h; exact hS

private def splitLastP0 (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair}
    (hOut : ∀ {t γ}, ((P₀.lowerGet t).1, γ) ∈ V' → ∃ u, γ = (P₀.upperGet u).1)
    {τ : K.RealizationCell m} (hτ : τ.1 ∉ P₀.allFacesSet) :
    ∀ {b : K.RealizationCell (m + 1)} (lastU : K.RealizationCell (m + 1))
      (init : K.Trajectory V' b lastU) (hs : τ.1.1 ⊆ lastU.1.1) (hu : (τ.1, lastU.1) ∉ V'),
      (∃ β ∈ init.upperCells, ∃ u, β = P₀.upperGet u) → LastHit P₀ ⟨lastU, init, hs, hu⟩
  | b, _, .nil, hs, hu, hhit => by
    classical
    have h0 : ∃ u, b = P₀.upperGet u :=
      let ⟨_, hβ, u, e⟩ := hhit; ⟨u, (List.mem_singleton.mp hβ).symm.trans e⟩
    let s₀ := h0.choose; have hbs₀ : b = P₀.upperGet s₀ := h0.choose_spec
    refine ⟨s₀, tR hbs₀ .nil, sL hbs₀ ⟨b, .nil, hs, hu⟩, leaves_sL hbs₀ ⟨fun _ hm ↦ ?_,
      fun α hα t e ↦ hτ ((List.mem_singleton.mp hα) ▸ (mem_all P₀).mpr (.inr ⟨t, e.symm⟩))⟩,
      StepTrajectory.ext_stepPairs (by rw [sp_appSt, sp_tR, sp_sL]; rfl)⟩
    rw [up_nil_tail] at hm; cases hm
  | b, lastU, .cons (β₁ := β₁) α hs₀ hc₀ hu₀ hp₀ r, hs, hu, hhit => by
    classical
    by_cases hr : ∃ β ∈ r.upperCells, ∃ u, β = P₀.upperGet u
    · let lh := splitLastP0 P₀ hOut hτ lastU r hs hu hr
      refine ⟨lh.s₀, .cons α hs₀ hc₀ hu₀ hp₀ lh.mid, lh.suffix, lh.clean,
        StepTrajectory.ext_stepPairs ?_⟩
      rw [sp_appSt]; exact congrArg ((α, β₁.1) :: ·) (by
        have h1 := congrArg (·.init.stepPairs) lh.eq_step; rwa [sp_appSt] at h1)
    · have h0 : ∃ u, b = P₀.upperGet u := let ⟨β, hβ, u, hbu⟩ := hhit
        (List.mem_cons.mp hβ).elim (fun e ↦ ⟨u, e ▸ hbu⟩) fun hm ↦ absurd ⟨β, hm, u, hbu⟩ hr
      let s₀ := h0.choose; have hbs₀ : b = P₀.upperGet s₀ := h0.choose_spec
      have hclean : LeavesP0Cleanly P₀ (sL hbs₀ ⟨lastU, .cons α hs₀ hc₀ hu₀ hp₀ r, hs, hu⟩) := by
        refine leaves_sL hbs₀ ⟨fun β' hβ' u e ↦ hr ⟨β', hβ', u, e⟩, fun γ hγ t e ↦ ?_⟩
        rcases List.mem_append.mp (show γ ∈ α :: r.lowerFaces ++ [τ.1] from hγ) with hi | hl
        · obtain ⟨β', hβ', hp'⟩ := ex_up_tail (.cons α hs₀ hc₀ hu₀ hp₀ r) hi
          obtain ⟨u, hβeq⟩ := hOut (e ▸ hp'); exact hr ⟨β', hβ', u, Subtype.ext hβeq⟩
        · exact hτ ((List.mem_singleton.mp hl) ▸ (mem_all P₀).mpr (.inr ⟨t, e.symm⟩))
      exact ⟨s₀, tR hbs₀ .nil, sL hbs₀ ⟨lastU, .cons α hs₀ hc₀ hu₀ hp₀ r, hs, hu⟩, hclean,
        StepTrajectory.ext_stepPairs (by rw [sp_appSt, sp_tR, sp_sL]; rfl)⟩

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

private theorem enters_prefix_unique (hV : K.IsGradientVectorField V)
    (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {b c : K.RealizationCell (m + 1)}
    {t₁ t₂ : Fin (P₀.length + 1)} {T₁ : K.StepTrajectory V' b (P₀.lowerGet t₁)}
    {T₂ : K.StepTrajectory V' b (P₀.lowerGet t₂)} (hT₁ : EntersP0Cleanly P₀ T₁)
    (hT₂ : EntersP0Cleanly P₀ T₂) {γ₁ γ₂ : K.RealizationCell (m + 1)}
    {R₁ : K.Trajectory V' γ₁ c} {R₂ : K.Trajectory V' γ₂ c}
    (heq : T₁.init.stepPairs ++ ((P₀.lowerGet t₁).1, γ₁.1) :: R₁.stepPairs =
      T₂.init.stepPairs ++ ((P₀.lowerGet t₂).1, γ₂.1) :: R₂.stepPairs) :
    t₁ = t₂ ∧ γ₁ = γ₂ ∧ HEq T₁ T₂ ∧ HEq R₁ R₂ := by
  let rec lf {x y : K.RealizationCell (m + 1)} : ∀ (A : K.Trajectory V' x y),
      A.lowerFaces = A.stepPairs.map Prod.fst
    | .nil => rfl | .cons _ _ _ _ _ r => congrArg (_ :: ·) (lf r)
  have hlo : T₁.init.lowerFaces ++ (P₀.lowerGet t₁).1 :: R₁.lowerFaces =
      T₂.init.lowerFaces ++ (P₀.lowerGet t₂).1 :: R₂.lowerFaces := by
    simpa [lf] using congrArg (List.map Prod.fst) heq
  have hlen : T₁.init.length = T₂.init.length := by
    simpa [Trajectory.length_lowerFaces] using list_split_eq_len
      (p := fun γ ↦ ∃ t, γ = (P₀.lowerGet t).1) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
      (fun γ hγ ⟨t, e⟩ ↦ hT₁.2 γ hγ t e) (fun γ hγ ⟨t, e⟩ ↦ hT₂.2 γ hγ t e) hlo
  obtain ⟨hTsp, htail⟩ := List.append_inj heq
    (by rw [Trajectory.length_stepPairs, Trajectory.length_stepPairs, hlen])
  obtain ⟨hh, hR⟩ := List.cons.inj htail; obtain ⟨hlo, hγ⟩ := Prod.mk.inj hh
  obtain rfl := lo_inj P₀ hV hlo; cases Subtype.ext hγ
  obtain ⟨hTi, hLu⟩ := traj_sp_inj hTsp
  have hTeq : T₁ = T₂ := by
    rcases T₁ with ⟨_, _, _, _⟩; rcases T₂ with ⟨_, _, _, _⟩; cases hLu; cases eq_of_heq hTi; rfl
  exact ⟨rfl, rfl, heq_of_eq hTeq, heq_of_eq (Trajectory.ext_stepPairs hR)⟩

private theorem leaves_suffix_unique (hV : K.IsGradientVectorField V)
    (P₀ : K.StepTrajectory V σ₀ τ₀) {V' : Set K.FacePair} {b : K.RealizationCell (m + 1)}
    {τ : K.RealizationCell m} {s₁ s₂ : Fin (P₀.length + 1)}
    {M₁ : K.Trajectory V' b (P₀.upperGet s₁)} {M₂ : K.Trajectory V' b (P₀.upperGet s₂)}
    {S₁ : K.StepTrajectory V' (P₀.upperGet s₁) τ} {S₂ : K.StepTrajectory V' (P₀.upperGet s₂) τ}
    (hS₁ : LeavesP0Cleanly P₀ S₁) (hS₂ : LeavesP0Cleanly P₀ S₂)
    (heq : M₁.appendStep S₁ = M₂.appendStep S₂) : s₁ = s₂ ∧ HEq M₁ M₂ ∧ HEq S₁ S₂ := by
  have hu : M₁.upperCells ++ S₁.init.upperCells.tail = M₂.upperCells ++ S₂.init.upperCells.tail :=
    (M₁.upperCells_append S₁.init).symm.trans
      ((congrArg (·.init.upperCells) heq).trans (M₂.upperCells_append S₂.init))
  have chk {u₁ u₂ : Fin (P₀.length + 1)} {A₁ : K.Trajectory V' b (P₀.upperGet u₁)}
      {A₂ : K.Trajectory V' b (P₀.upperGet u₂)} {B₁ : K.StepTrajectory V' (P₀.upperGet u₁) τ}
      {B₂ : K.StepTrajectory V' (P₀.upperGet u₂) τ} (hB₁ : LeavesP0Cleanly P₀ B₁)
      (he : A₁.upperCells ++ B₁.init.upperCells.tail = A₂.upperCells ++ B₂.init.upperCells.tail)
      (hlt : A₁.length < A₂.length) : False := by
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_tail, Trajectory.length_upperCells] at hl
    have h1 := congrArg (·[A₂.length]?) he
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp),
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp)] at h1
    have hA2 : A₂.upperCells[A₂.length]'(by simp) = P₀.upperGet u₂ := by
      simpa [Trajectory.length_upperCells] using
        (List.getLast_eq_getElem A₂.upperCells_ne_nil).symm.trans
          (A₂.getLast_upperCells A₂.upperCells_ne_nil)
    rw [hA2] at h1; exact hB₁.1 _ ((Option.some.inj h1).symm ▸ List.getElem_mem _) u₂ rfl
  have hlen : M₁.length = M₂.length := by
    by_contra hne; exact (lt_or_gt_of_ne hne).elim (chk hS₁ hu) (chk hS₂ hu.symm)
  have hs1 : M₁.stepPairs ++ S₁.init.stepPairs = M₂.stepPairs ++ S₂.init.stepPairs := by
    have hsp := congrArg (·.init.stepPairs) heq; rwa [sp_appSt, sp_appSt] at hsp
  obtain ⟨hM, hS⟩ := List.append_inj hs1
    (by rw [Trajectory.length_stepPairs, Trajectory.length_stepPairs, hlen])
  obtain rfl := up_inj P₀ hV (traj_sp_inj hM).2
  exact ⟨rfl, heq_of_eq (Trajectory.ext_stepPairs hM), heq_of_eq (StepTrajectory.ext_stepPairs hS)⟩
end Rigidity

/-! ### 4. Five-part trajectory decomposition across single-pair cancellation -/

section Observation32
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private theorem mem_cancel_revEnter (hpair : K.IsCancellablePair V σ₀ τ₀)
    (s : Fin (hpair.uniqueTrajectory.length + 1)) :
    ((hpair.uniqueTrajectory.lowerGet s).1, (hpair.uniqueTrajectory.upperGet s).1) ∈
      K.cancelPair V hpair := mem_W_revEnter hpair.uniqueTrajectory s
private theorem not_mem_cancel_crit (hpair : K.IsCancellablePair V σ₀ τ₀) {γ : Face K}
    (hc : K.IsFieldCritical (K.cancelPair V hpair) γ) : γ ∉ hpair.uniqueTrajectory.allFacesSet :=
  not_mem_W_crit _ (K.cancelPair_def V hpair ▸ hc)
private theorem upperGet_ne_cancel_crit (hpair : K.IsCancellablePair V σ₀ τ₀)
    {c : K.RealizationCell (m + 1)} (hc : K.IsFieldCritical (K.cancelPair V hpair) c.1) (s) :
    c ≠ hpair.uniqueTrajectory.upperGet s := upperGet_ne_W_crit _ (K.cancelPair_def V hpair ▸ hc) s
private def revSegCancel (hV : K.IsDiscreteVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (s₀ t₀ : Fin (hpair.uniqueTrajectory.length + 1)) (h : s₀ ≤ t₀) :
    K.Trajectory (K.cancelPair V hpair) (hpair.uniqueTrajectory.upperGet t₀)
      (hpair.uniqueTrajectory.upperGet s₀) :=
  Trajectory.mapOfEq (fun _ _ ↦ by rw [K.cancelPair_def V hpair])
    (revSegment hV hpair.uniqueTrajectory s₀ t₀ h)
private theorem sp_revSegCancel (hV : K.IsDiscreteVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (s₀ t₀) (h : s₀ ≤ t₀) :
    (revSegCancel hV hpair s₀ t₀ h).stepPairs =
      (revSegment hV hpair.uniqueTrajectory s₀ t₀ h).stepPairs :=
  Trajectory.stepPairs_mapOfEq _ _
private theorem wt_mapOfEq [LinearOrder ι] (R : Type v) [Ring R] {V₁ V₂ : Set K.FacePair}
    (heq : ∀ p : K.FacePair, p.1.1.card = m + 1 → (p ∈ V₁ ↔ p ∈ V₂))
    {b₀ b₁ : K.RealizationCell (m + 1)} :
    ∀ (Q : K.Trajectory V₁ b₀ b₁), (Q.mapOfEq heq).weight R = Q.weight R
  | .nil => rfl | .cons _ _ _ _ _ r => congrArg (_ * ·) (wt_mapOfEq R heq r)
private theorem wt_revSegCancel [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsDiscreteVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀) (s₀ t₀) (h : s₀ ≤ t₀) :
    (revSegCancel hV hpair s₀ t₀ h).weight R =
      (fwdSegment hpair.uniqueTrajectory s₀ t₀ h).weight R :=
  (wt_mapOfEq R _ _).trans (weight_revSegment_eq_fwdSegment R hV _ s₀ t₀ h)
private theorem sp_of_heq {a a' b : K.RealizationCell (m + 1)} {V' : Set K.FacePair}
    {T₁ : K.Trajectory V' a b} {T₂ : K.Trajectory V' a' b} (ha : a = a') (h : HEq T₁ T₂) :
    T₁.stepPairs = T₂.stepPairs := by subst ha; cases eq_of_heq h; rfl
private theorem sigma_eq_leaves {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {τ : K.RealizationCell m} {s₁ s₂ : Fin (P₀.length + 1)}
    {S₁ : K.StepTrajectory V' (P₀.upperGet s₁) τ} {S₂ : K.StepTrajectory V' (P₀.upperGet s₂) τ}
    {h₁ : LeavesP0Cleanly P₀ S₁} {h₂ : LeavesP0Cleanly P₀ S₂} (hs : s₁ = s₂) (hS : HEq S₁ S₂) :
    (⟨s₁, ⟨S₁, h₁⟩⟩ : Σ s, {S : K.StepTrajectory V' (P₀.upperGet s) τ // LeavesP0Cleanly P₀ S}) =
      ⟨s₂, ⟨S₂, h₂⟩⟩ := by subst hs; cases eq_of_heq hS; rfl
private theorem sigma_eq_enters {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {c : K.RealizationCell (m + 1)} {t₁ t₂ : Fin (P₀.length + 1)}
    {T₁ : K.StepTrajectory V' c (P₀.lowerGet t₁)} {T₂ : K.StepTrajectory V' c (P₀.lowerGet t₂)}
    {h₁ : EntersP0Cleanly P₀ T₁} {h₂ : EntersP0Cleanly P₀ T₂} (ht : t₁ = t₂) (hT : HEq T₁ T₂) :
    (⟨t₁, ⟨T₁, h₁⟩⟩ : Σ t, {T : K.StepTrajectory V' c (P₀.lowerGet t) // EntersP0Cleanly P₀ T}) =
      ⟨t₂, ⟨T₂, h₂⟩⟩ := by subst ht; cases eq_of_heq hT; rfl
private theorem sigma_eq_part45 {P₀ : K.StepTrajectory V σ₀ τ₀} {V' : Set K.FacePair}
    {Rel : Fin (P₀.length + 1) × Fin (P₀.length + 1) → Prop} {c : K.RealizationCell (m + 1)}
    {τ : K.RealizationCell m} {t₁ t₂ s₁ s₂ : Fin (P₀.length + 1)} {hR₁ : Rel (t₁, s₁)}
    {hR₂ : Rel (t₂, s₂)} {T₁ : K.StepTrajectory V' c (P₀.lowerGet t₁)}
    {T₂ : K.StepTrajectory V' c (P₀.lowerGet t₂)} {S₁ : K.StepTrajectory V' (P₀.upperGet s₁) τ}
    {S₂ : K.StepTrajectory V' (P₀.upperGet s₂) τ} {cT₁ : EntersP0Cleanly P₀ T₁}
    {cT₂ : EntersP0Cleanly P₀ T₂} {cS₁ : LeavesP0Cleanly P₀ S₁} {cS₂ : LeavesP0Cleanly P₀ S₂}
    (ht : t₁ = t₂) (hs : s₁ = s₂) (hT : HEq T₁ T₂) (hS : HEq S₁ S₂) :
    (⟨⟨(t₁, s₁), hR₁⟩, ⟨T₁, cT₁⟩, ⟨S₁, cS₁⟩⟩ :
        Σ p : {ts : Fin (P₀.length + 1) × Fin (P₀.length + 1) // Rel ts},
          {T : K.StepTrajectory V' c (P₀.lowerGet p.1.1) // EntersP0Cleanly P₀ T} ×
          {S : K.StepTrajectory V' (P₀.upperGet p.1.2) τ // LeavesP0Cleanly P₀ S}) =
      ⟨⟨(t₂, s₂), hR₂⟩, ⟨T₂, cT₂⟩, ⟨S₂, cS₂⟩⟩ := by
  subst ht; subst hs; cases eq_of_heq hT; cases eq_of_heq hS; rfl

/-- Observation 3.2(1): step trajectories disjoint from `P₀` coincide bijectively between `W`
and `V` with identical Forman weights. -/
def observation_3_2_part1 (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ : K.RealizationCell (m + 1)) (τ : K.RealizationCell m) :
    {S : K.StepTrajectory (K.cancelPair V hpair) σ τ // ¬ StepMeetsP0 hpair.uniqueTrajectory S} ≃
      {S : K.StepTrajectory V σ τ // ¬ StepMeetsP0 hpair.uniqueTrajectory S} :=
  disjointStepTrajectoryEquiv hpair.uniqueTrajectory σ τ
@[simp] theorem weight_observation_3_2_part1 [LinearOrder ι] (R : Type v) [Ring R]
    (hpair : K.IsCancellablePair V σ₀ τ₀) (σ : K.RealizationCell (m + 1))
    (τ : K.RealizationCell m) (S) :
    (observation_3_2_part1 hpair σ τ S).1.weight R = S.1.weight R :=
  weight_disjointStepTrajectoryEquiv R hpair.uniqueTrajectory σ τ S

/-- Observation 3.2(2) (Figure 1): every `V`-step trajectory from `σ₀` to a `W`-critical `m`-cell
`τ_i` decomposes uniquely as a forward prefix of `P₀` followed by a clean exit from `P₀`. -/
def observation_3_2_part2_equiv (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    K.StepTrajectory V σ₀ τ_i.1 ≃
      Σ s₀ : Fin (hpair.uniqueTrajectory.length + 1),
        {S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet s₀) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S} :=
  let P₀ := hpair.uniqueTrajectory
  let split (P₂ : K.StepTrajectory V σ₀ τ_i.1) : LastHit P₀ P₂ :=
    splitLastP0 P₀ (fun hp ↦ ⟨_, (mem_V_lowerGet P₀ hV.1 hpair.isCritical_lower hp).choose_spec.2⟩)
      (not_mem_cancel_crit hpair τ_i.2) P₂.lastUpper P₂.init P₂.subset_last P₂.unpaired_last
      ⟨σ₀, P₂.init.mem_upperCells_of_left, 0, P₀.upperGet_zero.symm⟩
  { toFun := fun P₂ ↦ let lh := split P₂; ⟨lh.s₀, lh.suffix, lh.clean⟩
    invFun := fun p ↦
      sL P₀.upperGet_zero ((fwdSegment P₀ 0 p.1 (Fin.zero_le p.1)).appendStep p.2.1)
    left_inv := fun P₂ ↦ by
      let lh := split P₂
      obtain ⟨_, hmid⟩ := traj_V_between_upperGet hV hpair (tL P₀.upperGet_zero.symm lh.mid)
      apply StepTrajectory.ext_stepPairs
      rw [sp_sL, sp_appSt, ← hmid, sp_tL, ← sp_appSt, lh.eq_step]
    right_inv := fun p ↦ by
      let lh := split (sL P₀.upperGet_zero
        ((fwdSegment P₀ 0 p.1 (Fin.zero_le p.1)).appendStep p.2.1))
      have happ : (tL P₀.upperGet_zero.symm lh.mid).appendStep lh.suffix =
          (fwdSegment P₀ 0 p.1 (Fin.zero_le p.1)).appendStep p.2.1 := by
        apply StepTrajectory.ext_stepPairs
        have h1 := congrArg (·.init.stepPairs) lh.eq_step
        rw [sp_sL, sp_appSt] at h1; rw [sp_appSt, sp_tL, h1]
      obtain ⟨hs, _, hS⟩ := leaves_suffix_unique hV P₀ lh.clean p.2.2 happ
      exact sigma_eq_leaves hs hS }
@[simp] theorem weight_observation_3_2_part2 [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) (p) :
    ((observation_3_2_part2_equiv hV hpair τ_i).symm p).weight R =
      (fwdSegment hpair.uniqueTrajectory 0 p.1 (Fin.zero_le p.1)).weight R * p.2.1.weight R := by
  dsimp only [observation_3_2_part2_equiv, Equiv.coe_fn_symm_mk]
  rw [wt_sL, Trajectory.weight_appendStep]
theorem observation_3_2_part2 (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (P₂ : K.StepTrajectory V σ₀ τ_i.1) :
    ∃ (s₀ : Fin (hpair.uniqueTrajectory.length + 1))
      (S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet s₀) τ_i.1),
      LeavesP0Cleanly hpair.uniqueTrajectory S ∧ P₂.init.stepPairs =
        (fwdSegment hpair.uniqueTrajectory 0 s₀ (Fin.zero_le s₀)).stepPairs ++
          S.init.stepPairs := by
  let p := observation_3_2_part2_equiv hV hpair τ_i P₂
  have hl := congrArg (·.init.stepPairs) ((observation_3_2_part2_equiv hV hpair τ_i).left_inv P₂)
  dsimp only [observation_3_2_part2_equiv, Equiv.coe_fn_symm_mk] at hl
  rw [sp_sL, sp_appSt] at hl; exact ⟨p.1, p.2.1, p.2.2, hl.symm⟩

/-- Observation 3.2(3) (Figure 2): every `W`-trajectory from a `W`-critical `(m + 1)`-cell `σ_j`
to `σ₀` decomposes uniquely as a clean entry into `P₀` followed by the reversed subsegment to
`σ₀`. -/
def observation_3_2_part3_equiv (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀ ≃
      Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
        {T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1
          (hpair.uniqueTrajectory.lowerGet t₀) // EntersP0Cleanly hpair.uniqueTrajectory T} :=
  let split (P₁ : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀) :
      FirstHit hpair.uniqueTrajectory (K.cancelPair V hpair) P₁ :=
    splitFirstP0 hpair.uniqueTrajectory (V' := K.cancelPair V hpair)
      (fun hp ↦ ⟨_, mem_W_upperGet _ hV hpair.isCritical_upper (K.cancelPair_def V hpair ▸ hp)⟩) P₁
      (upperGet_ne_cancel_crit hpair σ_j.2) ((meetsP0_iff _ P₁).mpr ⟨σ₀.1,
        (mem_all _).mpr (.inl ⟨0, congrArg Subtype.val hpair.uniqueTrajectory.upperGet_zero⟩),
        .inl ⟨σ₀, P₁.mem_upperCells_of_right, rfl⟩⟩)
  let inv (p : Σ t₀ : Fin (hpair.uniqueTrajectory.length + 1),
      {T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1
        (hpair.uniqueTrajectory.lowerGet t₀) // EntersP0Cleanly hpair.uniqueTrajectory T}) :
      K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀ :=
    p.2.1.init.append (.consCell (hpair.uniqueTrajectory.lowerGet p.1) p.2.1.subset_last
      p.2.1.unpaired_last (mem_cancel_revEnter hpair p.1)
      (tR hpair.uniqueTrajectory.upperGet_zero
        (revSegCancel hV.1 hpair 0 p.1 (Fin.zero_le p.1))))
  { toFun := fun P₁ ↦ let fh := split P₁; ⟨fh.t₀, fh.prefixStep, fh.clean⟩
    invFun := inv
    left_inv := fun P₁ ↦ by
      have hdvd : K.IsDiscreteVectorField V := hV.1
      let fh := split P₁
      have hnc : fh.nextCell = hpair.uniqueTrajectory.upperGet fh.t₀ := Subtype.ext
        (mem_W_lowerGet _ hV hpair.isCritical_lower (K.cancelPair_def V hpair ▸ fh.enterMem))
      obtain ⟨_, hr'⟩ := traj_W_between_upperGet hV hpair
        (tR hpair.uniqueTrajectory.upperGet_zero.symm (tL hnc fh.rest))
      apply Trajectory.ext_stepPairs; dsimp only [inv]; rw [sp_app, tr_sp, fh.eq_sp]
      have hsp := (congrArg Trajectory.stepPairs hr').symm
      rw [sp_tR, sp_tL] at hsp
      have hsp' : (revSegCancel hdvd hpair 0 fh.t₀ _).stepPairs = fh.rest.stepPairs :=
        (sp_revSegCancel _ hpair 0 fh.t₀ _).trans hsp
      rw [sp_tR, hsp', Subtype.val_inj.mpr hnc]
    right_inv := fun p ↦ by
      let fh := split (inv p)
      have hsp : fh.prefixStep.init.stepPairs ++
          ((hpair.uniqueTrajectory.lowerGet fh.t₀).1, fh.nextCell.1) :: fh.rest.stepPairs =
          p.2.1.init.stepPairs ++
            ((hpair.uniqueTrajectory.lowerGet p.1).1, (hpair.uniqueTrajectory.upperGet p.1).1) ::
            (tR hpair.uniqueTrajectory.upperGet_zero
              (revSegCancel hV.1 hpair 0 p.1 (Fin.zero_le p.1))).stepPairs := by
        have h1 := fh.eq_sp.symm; dsimp only [inv] at h1; rwa [sp_app, tr_sp] at h1
      obtain ⟨ht, _, hT, _⟩ := enters_prefix_unique hV _ fh.clean p.2.2 hsp
      exact sigma_eq_enters ht hT }
@[simp] theorem weight_observation_3_2_part3 [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) (p) :
    ((observation_3_2_part3_equiv hV hpair σ_j).symm p).weight R =
      -(p.2.1.weight R * (hpair.uniqueTrajectory.upperGet p.1).incidence R
          (hpair.uniqueTrajectory.lowerGet p.1) *
        (fwdSegment hpair.uniqueTrajectory 0 p.1 (Fin.zero_le p.1)).weight R) := by
  dsimp only [observation_3_2_part3_equiv, Equiv.coe_fn_symm_mk]
  rw [Trajectory.weight_append, Trajectory.weight_consCell,
    show ∀ {a b b' : K.RealizationCell (m + 1)} (e : b = b')
      (T : K.Trajectory (K.cancelPair V hpair) a b), (tR e T).weight R = T.weight R from
      fun e _ ↦ by subst e; rfl, wt_revSegCancel, st_wt]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem observation_3_2_part3 (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (P₁ : K.Trajectory (K.cancelPair V hpair) σ_j.1 σ₀) :
    ∃ (t₀ : Fin (hpair.uniqueTrajectory.length + 1))
      (T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀)),
      EntersP0Cleanly hpair.uniqueTrajectory T ∧ P₁.stepPairs = T.init.stepPairs ++
        ((hpair.uniqueTrajectory.lowerGet t₀).1, (hpair.uniqueTrajectory.upperGet t₀).1) ::
          (revSegment hV.1 hpair.uniqueTrajectory 0 t₀ (Fin.zero_le t₀)).stepPairs := by
  let p := observation_3_2_part3_equiv hV hpair σ_j P₁
  have hl := congrArg Trajectory.stepPairs ((observation_3_2_part3_equiv hV hpair σ_j).left_inv P₁)
  dsimp only [observation_3_2_part3_equiv, Equiv.coe_fn_symm_mk] at hl
  rw [sp_app, tr_sp, sp_tR, sp_revSegCancel] at hl; exact ⟨p.1, p.2.1, p.2.2, hl.symm⟩

private structure MeetSpec (hpair : K.IsCancellablePair V σ₀ τ₀) (V' : Set K.FacePair) where
  hIn : ∀ {s δ}, (δ, (hpair.uniqueTrajectory.upperGet s).1) ∈ V' →
    ∃ t, δ = (hpair.uniqueTrajectory.lowerGet t).1
  hOut : ∀ {t γ}, ((hpair.uniqueTrajectory.lowerGet t).1, γ) ∈ V' →
    ∃ u, γ = (hpair.uniqueTrajectory.upperGet u).1
  Rel : Fin (hpair.uniqueTrajectory.length + 1) × Fin (hpair.uniqueTrajectory.length + 1) → Prop
  nxt : ∀ {t s}, Rel (t, s) → Fin (hpair.uniqueTrajectory.length + 1)
  hnxt : ∀ {t s} (h : Rel (t, s)),
    ((hpair.uniqueTrajectory.lowerGet t).1, (hpair.uniqueTrajectory.upperGet (nxt h)).1) ∈ V'
  mid : ∀ {t s} (h : Rel (t, s)),
    K.Trajectory V' (hpair.uniqueTrajectory.upperGet (nxt h)) (hpair.uniqueTrajectory.upperGet s)
  hchar : ∀ {t s c} (_ : ((hpair.uniqueTrajectory.lowerGet t).1, c.1) ∈ V')
    (M : K.Trajectory V' c (hpair.uniqueTrajectory.upperGet s)),
    ∃ h : Rel (t, s), ∃ e : c = hpair.uniqueTrajectory.upperGet (nxt h), M = tL e.symm (mid h)

private def meetP0Inv {hpair : K.IsCancellablePair V σ₀ τ₀} {V' : Set K.FacePair}
    (sp : MeetSpec hpair V') (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (q : Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
        Fin (hpair.uniqueTrajectory.length + 1) // sp.Rel ts},
      {T : K.StepTrajectory V' σ_j.1 (hpair.uniqueTrajectory.lowerGet p.1.1) //
        EntersP0Cleanly hpair.uniqueTrajectory T} ×
      {S : K.StepTrajectory V' (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
        LeavesP0Cleanly hpair.uniqueTrajectory S}) :
    {P : K.StepTrajectory V' σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P} :=
  ⟨q.2.1.1.init.appendStep (.consCell (hpair.uniqueTrajectory.lowerGet q.1.1.1)
    q.2.1.1.subset_last q.2.1.1.unpaired_last (sp.hnxt q.1.2) ((sp.mid q.1.2).appendStep q.2.2.1)),
    (stepMeetsP0_appendStep_iff _ _ _).mpr (.inr ⟨(hpair.uniqueTrajectory.lowerGet q.1.1.1).1,
      (mem_all _).mpr (.inr ⟨q.1.1.1, rfl⟩), .inr (List.mem_append_left _ (.head _))⟩)⟩

private def meetP0Equiv (hV : K.IsGradientVectorField V) {hpair : K.IsCancellablePair V σ₀ τ₀}
    {V' : Set K.FacePair} (sp : MeetSpec hpair V')
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    {P : K.StepTrajectory V' σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P} ≃
      Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
          Fin (hpair.uniqueTrajectory.length + 1) // sp.Rel ts},
        {T : K.StepTrajectory V' σ_j.1 (hpair.uniqueTrajectory.lowerGet p.1.1) //
          EntersP0Cleanly hpair.uniqueTrajectory T} ×
        {S : K.StepTrajectory V' (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S} :=
  let fhit (P : K.StepTrajectory V' σ_j.1 τ_i.1) (hm : StepMeetsP0 hpair.uniqueTrajectory P) :
      FirstHit hpair.uniqueTrajectory V' P.init := splitFirstP0 _ sp.hIn P.init
    (upperGet_ne_cancel_crit hpair σ_j.2)
    (((stepMeetsP0_iff_meetsP0_or_tau _ P).mp hm).resolve_right (not_mem_cancel_crit hpair τ_i.2))
  let lhit (P : K.StepTrajectory V' σ_j.1 τ_i.1) (hm : StepMeetsP0 hpair.uniqueTrajectory P) :
      LastHit hpair.uniqueTrajectory (⟨P.lastUpper, (fhit P hm).rest, P.subset_last,
        P.unpaired_last⟩ : K.StepTrajectory V' _ τ_i.1) :=
    let fh := fhit P hm
    splitLastP0 _ sp.hOut (not_mem_cancel_crit hpair τ_i.2) P.lastUpper fh.rest
      P.subset_last P.unpaired_last ⟨fh.nextCell, fh.rest.mem_upperCells_of_left,
        (sp.hOut fh.enterMem).choose, Subtype.ext (sp.hOut fh.enterMem).choose_spec⟩
  { toFun := fun P ↦ let fh := fhit P.1 P.2; let lh := lhit P.1 P.2
      ⟨⟨(fh.t₀, lh.s₀), (sp.hchar fh.enterMem lh.mid).1⟩, ⟨fh.prefixStep, fh.clean⟩,
        ⟨lh.suffix, lh.clean⟩⟩
    invFun := meetP0Inv sp σ_j τ_i
    left_inv := fun P ↦ by
      let fh := fhit P.1 P.2; let lh := lhit P.1 P.2
      obtain ⟨hRel, hnc, hmid⟩ := sp.hchar fh.enterMem lh.mid
      apply Subtype.ext; apply StepTrajectory.ext_stepPairs; dsimp only [meetP0Inv]
      rw [sp_appSt, fh.eq_sp]; congr 1
      rw [st_sp, sp_appSt, ← sp_tL hnc.symm (sp.mid hRel), ← hmid]
      have hsp := (congrArg (·.init.stepPairs) lh.eq_step).symm; rw [sp_appSt] at hsp
      rw [Subtype.val_inj.mpr hnc, hsp]
    right_inv := fun q ↦ by
      rcases q with ⟨⟨⟨qt, qs⟩, hq⟩, ⟨qT, hqT⟩, ⟨qS, hqS⟩⟩
      let P := meetP0Inv sp σ_j τ_i ⟨⟨(qt, qs), hq⟩, ⟨qT, hqT⟩, ⟨qS, hqS⟩⟩
      let fh := fhit P.1 P.2; let lh := lhit P.1 P.2
      have hsp : fh.prefixStep.init.stepPairs ++
          ((hpair.uniqueTrajectory.lowerGet fh.t₀).1, fh.nextCell.1) :: fh.rest.stepPairs =
          qT.init.stepPairs ++ ((hpair.uniqueTrajectory.lowerGet qt).1,
            (hpair.uniqueTrajectory.upperGet (sp.nxt hq)).1) ::
            ((sp.mid hq).append qS.init).stepPairs := by
        have h1 := fh.eq_sp.symm; dsimp only [P, meetP0Inv] at h1; rwa [sp_appSt, st_sp] at h1
      obtain ⟨ht, hγ, hT, hR⟩ := enters_prefix_unique hV _ fh.clean hqT hsp
      have hS0 : (tL hγ lh.mid).appendStep lh.suffix = (sp.mid hq).appendStep qS := by
        apply StepTrajectory.ext_stepPairs
        have h1 : lh.mid.stepPairs ++ lh.suffix.init.stepPairs = fh.rest.stepPairs := by
          have h0 := congrArg (·.init.stepPairs) lh.eq_step; rwa [sp_appSt] at h0
        rw [sp_appSt, sp_tL, h1, sp_of_heq hγ hR, sp_appSt]; exact sp_app _ _
      obtain ⟨hs, _, hS⟩ := leaves_suffix_unique hV _ lh.clean hqS hS0
      exact sigma_eq_part45 ht hs hT hS }

private theorem meetP0Equiv_symm_sp (hV : K.IsGradientVectorField V)
    {hpair : K.IsCancellablePair V σ₀ τ₀} {V' : Set K.FacePair} (sp : MeetSpec hpair V')
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) (q) :
    ((meetP0Equiv hV sp σ_j τ_i).symm q).1.init.stepPairs = q.2.1.1.init.stepPairs ++
      ((hpair.uniqueTrajectory.lowerGet q.1.1.1).1,
        (hpair.uniqueTrajectory.upperGet (sp.nxt q.1.2)).1) ::
        ((sp.mid q.1.2).stepPairs ++ q.2.2.1.init.stepPairs) := by
  dsimp only [meetP0Equiv, Equiv.coe_fn_symm_mk, meetP0Inv]; rw [sp_appSt, st_sp, sp_appSt]

private theorem wt_meetP0Equiv_symm [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) {hpair : K.IsCancellablePair V σ₀ τ₀} {V' : Set K.FacePair}
    (sp : MeetSpec hpair V') (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) (q) :
    ((meetP0Equiv hV sp σ_j τ_i).symm q).1.weight R = -(q.2.1.1.weight R *
      (hpair.uniqueTrajectory.upperGet (sp.nxt q.1.2)).incidence R
        (hpair.uniqueTrajectory.lowerGet q.1.1.1) *
      (sp.mid q.1.2).weight R * q.2.2.1.weight R) := by
  dsimp only [meetP0Equiv, Equiv.coe_fn_symm_mk, meetP0Inv]
  rw [Trajectory.weight_appendStep, StepTrajectory.weight_consCell, Trajectory.weight_appendStep]
  simp only [st_wt, neg_mul, mul_neg, mul_assoc]

private abbrev part4Spec (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀) :
    MeetSpec hpair V where
  hIn hp := ⟨_, (mem_V_upperGet _ hV.1 hpair.isCritical_upper hp).choose_spec.2⟩
  hOut hp := ⟨_, (mem_V_lowerGet _ hV.1 hpair.isCritical_lower hp).choose_spec.2⟩
  Rel ts := ts.1 < ts.2
  nxt {t s} h := ⟨t.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ s.2))⟩
  hnxt {t s} h := mem_V_fwdEnter _ ⟨t.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ s.2)⟩
  mid h := fwdSegment hpair.uniqueTrajectory _ _ h
  hchar {t s c} hmem M := by
    obtain ⟨u, htu, hc⟩ := mem_V_lowerGet _ hV.1 hpair.isCritical_lower hmem
    have hce : c = hpair.uniqueTrajectory.upperGet u.succ := Subtype.ext hc
    obtain ⟨hle, _⟩ := traj_V_between_upperGet hV hpair (tL hce M)
    have hts : t < s := lt_of_lt_of_le (htu ▸ Fin.castSucc_lt_succ) hle
    have hce' : c = hpair.uniqueTrajectory.upperGet ⟨t.1 + 1, Nat.succ_lt_succ
        (Nat.lt_of_lt_of_le hts (Nat.le_of_lt_succ s.2))⟩ :=
      hce.trans (congrArg _ (Fin.ext (congrArg (· + 1) (congrArg Fin.val htu.symm))))
    obtain ⟨_, hM⟩ := traj_V_between_upperGet hV hpair (tL hce' M)
    exact ⟨hts, hce', by rw [← hM]; cases hce'; rfl⟩

/-- Observation 3.2(4) (Figure 3): every `V`-step trajectory from `σ_j` to `τ_i` meeting `P₀`
decomposes uniquely as a clean entry at `P₀.lowerGet t₀`, a forward segment along `P₀` to
`P₀.upperGet s₀` (`t₀ < s₀`), and a clean exit to `τ_i`. -/
def observation_3_2_part4_equiv (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    {P : K.StepTrajectory V σ_j.1 τ_i.1 // StepMeetsP0 hpair.uniqueTrajectory P} ≃
      Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
          Fin (hpair.uniqueTrajectory.length + 1) // ts.1 < ts.2},
        {T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet p.1.1) //
          EntersP0Cleanly hpair.uniqueTrajectory T} ×
        {S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S} :=
  meetP0Equiv hV (part4Spec hV hpair) σ_j τ_i
@[simp] theorem weight_observation_3_2_part4 [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) (q) :
    ((observation_3_2_part4_equiv hV hpair σ_j τ_i).symm q).1.weight R =
      -(q.2.1.1.weight R * (hpair.uniqueTrajectory.upperGet ⟨q.1.1.1.1 + 1, Nat.succ_lt_succ
          (Nat.lt_of_lt_of_le q.1.2 (Nat.le_of_lt_succ q.1.1.2.2))⟩).incidence R
          (hpair.uniqueTrajectory.lowerGet q.1.1.1) *
        (fwdSegment hpair.uniqueTrajectory ⟨q.1.1.1.1 + 1, Nat.succ_lt_succ
          (Nat.lt_of_lt_of_le q.1.2 (Nat.le_of_lt_succ q.1.1.2.2))⟩ q.1.1.2 q.1.2).weight R *
        q.2.2.1.weight R) :=
  wt_meetP0Equiv_symm R hV (part4Spec hV hpair) σ_j τ_i q
theorem observation_3_2_part4 (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (P : K.StepTrajectory V σ_j.1 τ_i.1) (hm : StepMeetsP0 hpair.uniqueTrajectory P) :
    ∃ (t₀ s₀ : Fin (hpair.uniqueTrajectory.length + 1)) (hts : t₀ < s₀)
      (T : K.StepTrajectory V σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀))
      (S : K.StepTrajectory V (hpair.uniqueTrajectory.upperGet s₀) τ_i.1),
      EntersP0Cleanly hpair.uniqueTrajectory T ∧ LeavesP0Cleanly hpair.uniqueTrajectory S ∧
        P.init.stepPairs = T.init.stepPairs ++ ((hpair.uniqueTrajectory.lowerGet t₀).1,
          (hpair.uniqueTrajectory.upperGet ⟨t₀.1 + 1, Nat.succ_lt_succ
            (Nat.lt_of_lt_of_le hts (Nat.le_of_lt_succ s₀.2))⟩).1) ::
            ((fwdSegment hpair.uniqueTrajectory ⟨t₀.1 + 1, Nat.succ_lt_succ
              (Nat.lt_of_lt_of_le hts (Nat.le_of_lt_succ s₀.2))⟩ s₀ hts).stepPairs ++
              S.init.stepPairs) := by
  let q := observation_3_2_part4_equiv hV hpair σ_j τ_i ⟨P, hm⟩
  have hl := congrArg (·.1.init.stepPairs)
    ((observation_3_2_part4_equiv hV hpair σ_j τ_i).left_inv ⟨P, hm⟩)
  exact ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1.1, q.2.2.1, q.2.1.2, q.2.2.2,
    hl.symm.trans (meetP0Equiv_symm_sp hV (part4Spec hV hpair) σ_j τ_i q)⟩

private abbrev part5Spec (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀) :
    MeetSpec hpair (K.cancelPair V hpair) where
  hIn hp := ⟨_, mem_W_upperGet _ hV hpair.isCritical_upper (K.cancelPair_def V hpair ▸ hp)⟩
  hOut hp := ⟨_, mem_W_lowerGet _ hV hpair.isCritical_lower (K.cancelPair_def V hpair ▸ hp)⟩
  Rel ts := ts.2 ≤ ts.1
  nxt {t _} _ := t
  hnxt {t _} _ := mem_cancel_revEnter hpair t
  mid {t s} h := revSegCancel hV.1 hpair s t h
  hchar {t _ c} hmem M := by
    have hce : c = hpair.uniqueTrajectory.upperGet t := Subtype.ext
      (mem_W_lowerGet _ hV hpair.isCritical_lower (K.cancelPair_def V hpair ▸ hmem))
    obtain ⟨hst, hM⟩ := traj_W_between_upperGet hV hpair (tL hce M)
    exact ⟨hst, hce, Trajectory.ext_stepPairs
      ((sp_tL hce M).symm.trans ((congrArg Trajectory.stepPairs hM).trans
        ((sp_revSegCancel hV.1 hpair _ _ _).symm.trans (sp_tL hce.symm _).symm)))⟩

/-- Observation 3.2(5) (Figure 4): every `W`-step trajectory from `σ_j` to `τ_i` meeting `P₀`
decomposes uniquely as a clean entry at `P₀.lowerGet t₀`, a reversed segment along `P̄₀` to
`P₀.upperGet s₀` (`s₀ ≤ t₀`), and a clean exit to `τ_i`. -/
def observation_3_2_part5_equiv (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
        StepMeetsP0 hpair.uniqueTrajectory Q} ≃
      Σ p : {ts : Fin (hpair.uniqueTrajectory.length + 1) ×
          Fin (hpair.uniqueTrajectory.length + 1) // ts.2 ≤ ts.1},
        {T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1
          (hpair.uniqueTrajectory.lowerGet p.1.1) // EntersP0Cleanly hpair.uniqueTrajectory T} ×
        {S : K.StepTrajectory (K.cancelPair V hpair)
          (hpair.uniqueTrajectory.upperGet p.1.2) τ_i.1 //
          LeavesP0Cleanly hpair.uniqueTrajectory S} :=
  meetP0Equiv hV (part5Spec hV hpair) σ_j τ_i
@[simp] theorem weight_observation_3_2_part5 [LinearOrder ι] (R : Type v) [Ring R]
    (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) (q) :
    ((observation_3_2_part5_equiv hV hpair σ_j τ_i).symm q).1.weight R =
      -(q.2.1.1.weight R * (hpair.uniqueTrajectory.upperGet q.1.1.1).incidence R
          (hpair.uniqueTrajectory.lowerGet q.1.1.1) *
        (fwdSegment hpair.uniqueTrajectory q.1.1.2 q.1.1.1 q.1.2).weight R *
        q.2.2.1.weight R) := by
  have hdvd : K.IsDiscreteVectorField V := hV.1
  have hw := wt_meetP0Equiv_symm R hV (part5Spec hV hpair) σ_j τ_i q
  change _ = -(q.2.1.1.weight R * _ * (revSegCancel hdvd hpair _ _ _).weight R * _) at hw
  rwa [wt_revSegCancel] at hw
theorem observation_3_2_part5 (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1)
    (hm : StepMeetsP0 hpair.uniqueTrajectory Q) :
    ∃ (t₀ s₀ : Fin (hpair.uniqueTrajectory.length + 1)) (hst : s₀ ≤ t₀)
      (T : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 (hpair.uniqueTrajectory.lowerGet t₀))
      (S : K.StepTrajectory (K.cancelPair V hpair) (hpair.uniqueTrajectory.upperGet s₀) τ_i.1),
      EntersP0Cleanly hpair.uniqueTrajectory T ∧ LeavesP0Cleanly hpair.uniqueTrajectory S ∧
        Q.init.stepPairs = T.init.stepPairs ++ ((hpair.uniqueTrajectory.lowerGet t₀).1,
          (hpair.uniqueTrajectory.upperGet t₀).1) ::
            ((revSegment hV.1 hpair.uniqueTrajectory s₀ t₀ hst).stepPairs ++ S.init.stepPairs) := by
  have hdvd : K.IsDiscreteVectorField V := hV.1
  let q := observation_3_2_part5_equiv hV hpair σ_j τ_i ⟨Q, hm⟩
  have hl := congrArg (·.1.init.stepPairs)
    ((observation_3_2_part5_equiv hV hpair σ_j τ_i).left_inv ⟨Q, hm⟩)
  have hs := meetP0Equiv_symm_sp hV (part5Spec hV hpair) σ_j τ_i q
  change _ = q.2.1.1.init.stepPairs ++ _ :: ((revSegCancel hdvd hpair _ _ _).stepPairs ++ _) at hs
  rw [sp_revSegCancel] at hs
  exact ⟨q.1.1.1, q.1.1.2, q.1.2, q.2.1.1, q.2.2.1, q.2.1.2, q.2.2.2, hl.symm.trans hs⟩

end Observation32
end Papers.arxiv_2502_06520
