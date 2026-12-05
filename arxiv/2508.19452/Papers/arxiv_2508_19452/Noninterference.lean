module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Esposito, Francesco P. Rossi, Marco
   Bernardo, Francesco Fabris, Hubert Garavel, "Formal Modeling and Verification of the Algorand
   Consensus Protocol in CADP", arXiv:2508.19452, https://arxiv.org/abs/2508.19452. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2508_19452.ProcessCalculus

import Mathlib.Logic.Relation

/-!
# Branching Bisimilarity and BSNNI Noninterference (`sec:cadp`)

Formalization of the equivalence-checking noninterference framework used in Section 4.4
(`sec:cadp`, `main.tex:2137-2206`) of `arXiv:2508.19452`, built directly on `Cslib.LTS`,
`Cslib.HasTau`, and `Cslib.LTS.WeakBisimilarity`.

## Main definitions

- `Papers.arxiv_2508_19452.restrictLTS` and `Papers.arxiv_2508_19452.hideLTS`: LTS-level
  restriction (`cut H`) and hiding (`hide H`) operators on `Cslib.LTS S (Label A)`.
- `Papers.arxiv_2508_19452.IsBranchingBisimulation` and
  `Papers.arxiv_2508_19452.BranchingBisimilarity`: van Glabbeek–Weijland branching bisimulation
  and branching bisimilarity on `Cslib.LTS`.
- `Papers.arxiv_2508_19452.WeakBSNNI` and `Papers.arxiv_2508_19452.BranchingBSNNI` (and their
  process-term counterparts `ProcWeakBSNNI`, `ProcBranchingBSNNI`): Bisimulation-based Strong
  Nondeterministic Non-Interference (`P \ H ≈ P / H`) with respect to weak and branching
  bisimilarity (`main.tex:2145-2175`).

## Main results

- `BranchingBisimilarity.weakBisimilarity` and `BranchingBSNNI.weakBSNNI`: branching bisimilarity
  (and branching BSNNI) strictly refines `Cslib.LTS.WeakBisimilarity` (and weak BSNNI).
- `HomBranchingBisimilarity.eqv`: branching bisimilarity is an equivalence relation.
- `procWeakBSNNI_iff_weakBSNNI` and `procBranchingBSNNI_iff_branchingBSNNI`: exact equivalence
  between syntactic process-level `P \ H ≈ P / H` and LTS-level `cut H` vs `hide H`.
- `branchingBSNNI_of_noHighActions` and `weakBSNNI_of_noHighActions`: absence of reachable
  high-level transitions implies both branching and weak BSNNI.
- `not_weakBSNNI_of_avoiding_reach`: general weak-bisimulation refutation criterion for BSNNI.
-/

public section

namespace Papers.arxiv_2508_19452

universe u v w

section RestrictionHiding

variable {S : Type u} {A : Type v}

/-- LTS restriction (`cut H`): retains all transitions whose labels do not lie in `H ⊆ A`. -/
def restrictLTS (lts : Cslib.LTS S (Label A)) (H : Set A) : Cslib.LTS S (Label A) where
  Tr s μ s' := ¬ μ.InSyncSet H ∧ lts.Tr s μ s'

/-- LTS hiding (`hide H`): turns every observable transition in `H ⊆ A` into `τ` while preserving
all other transitions. -/
def hideLTS (lts : Cslib.LTS S (Label A)) (H : Set A) : Cslib.LTS S (Label A) where
  Tr s μ s' :=
    (¬ μ.InSyncSet H ∧ lts.Tr s μ s') ∨ (μ = .tau ∧ ∃ a ∈ H, lts.Tr s (.obs a) s')

theorem restrictLTS_tr_iff (lts : Cslib.LTS S (Label A)) (H : Set A)
    {s s' : S} {μ : Label A} :
    (restrictLTS lts H).Tr s μ s' ↔ ¬ μ.InSyncSet H ∧ lts.Tr s μ s' := Iff.rfl

theorem hideLTS_tr_ne_tau_iff (lts : Cslib.LTS S (Label A)) (H : Set A)
    {s s' : S} {μ : Label A} (hμ : μ ≠ .tau) :
    (hideLTS lts H).Tr s μ s' ↔ ¬ μ.InSyncSet H ∧ lts.Tr s μ s' := by
  simp only [hideLTS, hμ, false_and, or_false]

theorem hideLTS_tr_tau_iff (lts : Cslib.LTS S (Label A)) (H : Set A) {s s' : S} :
    (hideLTS lts H).Tr s .tau s' ↔ lts.Tr s .tau s' ∨ ∃ a ∈ H, lts.Tr s (.obs a) s' := by
  simp only [hideLTS, Label.not_inSyncSet_tau, not_false_eq_true, true_and]

/-- Syntactic restriction `P \ H` in `Proc.lts` is strongly bisimilar to `P` in `restrictLTS`. -/
theorem proc_restrict_bisimilar {Const : Type w} (defs : Const → Proc A Const)
    (H : Set A) (P : Proc A Const) :
    Cslib.LTS.Bisimilarity (Proc.lts defs) (restrictLTS (Proc.lts defs) H) (.restrict H P) P := by
  refine ⟨fun q s ↦ q = .restrict H s, rfl, ?_⟩
  intro q s hqs μ
  subst hqs
  constructor
  · intro q' htr
    obtain ⟨hnot, s', hs', rfl⟩ := Proc.restrict_tr_iff.mp ((Proc.lts_tr_iff defs _ _ _).mp htr)
    exact ⟨s', ⟨hnot, (Proc.lts_tr_iff defs _ _ _).mpr hs'⟩, rfl⟩
  · intro s' ⟨hnot, hs'⟩
    have htr' := Proc.restrict_tr_iff.mpr ⟨hnot, s', (Proc.lts_tr_iff defs _ _ _).mp hs', rfl⟩
    exact ⟨.restrict H s', (Proc.lts_tr_iff defs _ _ _).mpr htr', rfl⟩

/-- Syntactic hiding `P / H` in `Proc.lts` is strongly bisimilar to `P` in `hideLTS`. -/
theorem proc_hide_bisimilar {Const : Type w} (defs : Const → Proc A Const)
    (H : Set A) (P : Proc A Const) :
    Cslib.LTS.Bisimilarity (Proc.lts defs) (hideLTS (Proc.lts defs) H) (.hide H P) P := by
  refine ⟨fun q s ↦ q = .hide H s, rfl, ?_⟩
  intro q s hqs μ
  subst hqs
  constructor
  · intro q' htr
    have htr' := (Proc.lts_tr_iff defs _ _ _).mp htr
    cases htr' with
    | hideKeep hnot hs' =>
      exact ⟨_, Or.inl ⟨hnot, (Proc.lts_tr_iff defs _ _ _).mpr hs'⟩, rfl⟩
    | hideTau ha hs' =>
      exact ⟨_, Or.inr ⟨rfl, _, ha, (Proc.lts_tr_iff defs _ _ _).mpr hs'⟩, rfl⟩
  · intro s' htr
    rcases htr with ⟨hnot, hs'⟩ | ⟨rfl, a, ha, hs'⟩
    · exact ⟨.hide H s', (Proc.lts_tr_iff defs _ _ _).mpr
        (Proc.Tr.hideKeep hnot ((Proc.lts_tr_iff defs _ _ _).mp hs')), rfl⟩
    · exact ⟨.hide H s', (Proc.lts_tr_iff defs _ _ _).mpr
        (Proc.Tr.hideTau ha ((Proc.lts_tr_iff defs _ _ _).mp hs')), rfl⟩

end RestrictionHiding

section BranchingBisimulation

variable {S₁ : Type u} {S₂ : Type v} {S₃ : Type w} {L : Type*} [Cslib.HasTau L]

/-- A finite `τ`-path along which every visited state satisfies predicate `P` (the stuttering
condition of van Glabbeek–Weijland branching bisimulation). -/
inductive StutterTauPath (lts : Cslib.LTS S₁ L) (P : S₁ → Prop) : S₁ → S₁ → Prop where
  | refl {s : S₁} : P s → StutterTauPath lts P s s
  | step {s s' s'' : S₁} : P s → lts.Tr s Cslib.HasTau.τ s' →
      StutterTauPath lts P s' s'' → StutterTauPath lts P s s''

/-- Every stuttering `τ`-path is a saturated `τ`-transition `lts.τSTr`. -/
theorem StutterTauPath.to_τSTr {lts : Cslib.LTS S₁ L} {P : S₁ → Prop} {s s' : S₁}
    (h : StutterTauPath lts P s s') : lts.τSTr s s' := by
  induction h with
  | refl _ => exact Relation.ReflTransGen.refl
  | step _ htr _ ih => exact Relation.ReflTransGen.head htr ih

/-- The endpoint of a stuttering `τ`-path satisfies the predicate `P`. -/
theorem StutterTauPath.end_mem {lts : Cslib.LTS S₁ L} {P : S₁ → Prop} {s s' : S₁}
    (h : StutterTauPath lts P s s') : P s' := by
  induction h with
  | refl hp => exact hp
  | step _ _ _ ih => exact ih

/-- Stuttering `τ`-paths compose transitively. -/
theorem StutterTauPath.trans {lts : Cslib.LTS S₁ L} {P : S₁ → Prop} {s₁ s₂ s₃ : S₁}
    (h₁ : StutterTauPath lts P s₁ s₂) (h₂ : StutterTauPath lts P s₂ s₃) :
    StutterTauPath lts P s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp htr _ ih => exact .step hp htr (ih h₂)

/-- Monotonicity of `StutterTauPath` in the state predicate. -/
theorem StutterTauPath.mono {lts : Cslib.LTS S₁ L} {P Q : S₁ → Prop}
    (hPQ : ∀ s, P s → Q s) {s s' : S₁} (h : StutterTauPath lts P s s') :
    StutterTauPath lts Q s s' := by
  induction h with
  | refl hp => exact .refl (hPQ _ hp)
  | step hp htr _ ih => exact .step (hPQ _ hp) htr ih

/-- A relation `r : S₁ → S₂ → Prop` is a branching bisimulation (van Glabbeek & Weijland 1996)
between `lts₁` and `lts₂`. -/
def IsBranchingBisimulation (lts₁ : Cslib.LTS S₁ L) (lts₂ : Cslib.LTS S₂ L)
    (r : S₁ → S₂ → Prop) : Prop :=
  ∀ ⦃s₁ s₂⦄, r s₁ s₂ → ∀ μ,
    (∀ s₁', lts₁.Tr s₁ μ s₁' →
      (μ = Cslib.HasTau.τ ∧ r s₁' s₂) ∨
      ∃ s₂' s₂'', StutterTauPath lts₂ (r s₁) s₂ s₂' ∧ lts₂.Tr s₂' μ s₂'' ∧ r s₁' s₂'') ∧
    (∀ s₂', lts₂.Tr s₂ μ s₂' →
      (μ = Cslib.HasTau.τ ∧ r s₁ s₂') ∨
      ∃ s₁' s₁'', StutterTauPath lts₁ (fun x ↦ r x s₂) s₁ s₁' ∧
        lts₁.Tr s₁' μ s₁'' ∧ r s₁'' s₂')

/-- Two states are branching bisimilar if they are related by some branching bisimulation. -/
def BranchingBisimilarity (lts₁ : Cslib.LTS S₁ L) (lts₂ : Cslib.LTS S₂ L) :
    S₁ → S₂ → Prop :=
  fun s₁ s₂ ↦ ∃ r : S₁ → S₂ → Prop, r s₁ s₂ ∧ IsBranchingBisimulation lts₁ lts₂ r

/-- Homogeneous branching bisimilarity on a single LTS. -/
abbrev HomBranchingBisimilarity (lts : Cslib.LTS S₁ L) : S₁ → S₁ → Prop :=
  BranchingBisimilarity lts lts

/-- Every strong bisimulation is a branching bisimulation. -/
theorem isBranchingBisimulation_of_isBisimulation {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {r : S₁ → S₂ → Prop} (h : Cslib.LTS.IsBisimulation lts₁ lts₂ r) :
    IsBranchingBisimulation lts₁ lts₂ r := by
  intro s₁ s₂ hr μ
  constructor
  · intro s₁' htr
    obtain ⟨s₂', htr₂, hr'⟩ := (h hr μ).1 s₁' htr
    exact Or.inr ⟨s₂, s₂', .refl hr, htr₂, hr'⟩
  · intro s₂' htr
    obtain ⟨s₁', htr₁, hr'⟩ := (h hr μ).2 s₂' htr
    exact Or.inr ⟨s₁, s₁', .refl hr, htr₁, hr'⟩

/-- Strong bisimilarity implies branching bisimilarity. -/
theorem branchingBisimilarity_of_bisimilarity {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {s₁ : S₁} {s₂ : S₂} (h : Cslib.LTS.Bisimilarity lts₁ lts₂ s₁ s₂) :
    BranchingBisimilarity lts₁ lts₂ s₁ s₂ := by
  obtain ⟨r, hr, hbis⟩ := h
  exact ⟨r, hr, isBranchingBisimulation_of_isBisimulation hbis⟩

/-- Every branching bisimulation is an SW-bisimulation, hence a weak bisimulation. -/
theorem IsBranchingBisimulation.isSWBisimulation {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {r : S₁ → S₂ → Prop} (h : IsBranchingBisimulation lts₁ lts₂ r) :
    Cslib.LTS.IsSWBisimulation lts₁ lts₂ r := by
  intro s₁ s₂ hr μ
  constructor
  · intro s₁' htr
    rcases (h hr μ).1 s₁' htr with ⟨rfl, hr'⟩ | ⟨s₂', s₂'', hpath, htr₂, hr'⟩
    · exact ⟨s₂, .refl, hr'⟩
    · exact ⟨s₂'', .tr hpath.to_τSTr htr₂ .refl, hr'⟩
  · intro s₂' htr
    rcases (h hr μ).2 s₂' htr with ⟨rfl, hr'⟩ | ⟨s₁', s₁'', hpath, htr₁, hr'⟩
    · exact ⟨s₁, .refl, hr'⟩
    · exact ⟨s₁'', .tr hpath.to_τSTr htr₁ .refl, hr'⟩

/-- Every branching bisimulation is a `Cslib.LTS.IsWeakBisimulation`. -/
theorem IsBranchingBisimulation.isWeakBisimulation {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {r : S₁ → S₂ → Prop} (h : IsBranchingBisimulation lts₁ lts₂ r) :
    Cslib.LTS.IsWeakBisimulation lts₁ lts₂ r :=
  h.isSWBisimulation.isWeakBisimulation

/-- Branching bisimilarity implies `Cslib.LTS.WeakBisimilarity`. -/
theorem BranchingBisimilarity.weakBisimilarity {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {s₁ : S₁} {s₂ : S₂} (h : BranchingBisimilarity lts₁ lts₂ s₁ s₂) :
    Cslib.LTS.WeakBisimilarity lts₁ lts₂ s₁ s₂ := by
  obtain ⟨r, hr, hbr⟩ := h
  exact ⟨r, hr, hbr.isWeakBisimulation⟩

/-- The inverse of a branching bisimulation is a branching bisimulation. -/
theorem IsBranchingBisimulation.inv {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {r : S₁ → S₂ → Prop} (h : IsBranchingBisimulation lts₁ lts₂ r) :
    IsBranchingBisimulation lts₂ lts₁ (flip r) := by
  intro s₂ s₁ hr μ
  exact ⟨(h hr μ).2, (h hr μ).1⟩

/-- Branching bisimilarity is symmetric. -/
theorem BranchingBisimilarity.symm {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {s₁ : S₁} {s₂ : S₂} (h : BranchingBisimilarity lts₁ lts₂ s₁ s₂) :
    BranchingBisimilarity lts₂ lts₁ s₂ s₁ := by
  obtain ⟨r, hr, hbr⟩ := h
  exact ⟨flip r, hr, hbr.inv⟩

/-- Homogeneous branching bisimilarity is reflexive. -/
theorem HomBranchingBisimilarity.refl {lts : Cslib.LTS S₁ L} (s : S₁) :
    HomBranchingBisimilarity lts s s :=
  branchingBisimilarity_of_bisimilarity (Cslib.LTS.HomBisimilarity.refl s)

/-- Helper: lifting a stuttering `τ`-path across a branching bisimulation. -/
private theorem lift_stutterTauPath_right {lts₂ : Cslib.LTS S₂ L}
    {lts₃ : Cslib.LTS S₃ L} {r₁ : S₁ → S₂ → Prop} {r₂ : S₂ → S₃ → Prop}
    (h₂ : IsBranchingBisimulation lts₂ lts₃ r₂) {s₁ : S₁} {s₂ s₂' : S₂} {s₃ : S₃}
    (hpath : StutterTauPath lts₂ (r₁ s₁) s₂ s₂') (hr₂ : r₂ s₂ s₃) :
    ∃ s₃', StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) s₃ s₃' ∧ r₂ s₂' s₃' := by
  induction hpath generalizing s₃ with
  | refl hr₁ =>
    exact ⟨s₃, .refl ⟨_, hr₁, hr₂⟩, hr₂⟩
  | step hr₁ htr hrest ih =>
    rcases (h₂ hr₂ Cslib.HasTau.τ).1 _ htr with ⟨_, hr₂'⟩ | ⟨t₃, t₃', hp₃, htr₃, hr₂'⟩
    · exact ih hr₂'
    · obtain ⟨s₃', hrest₃, hfin⟩ := ih hr₂'
      have hp₃' : StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) s₃ t₃ :=
        hp₃.mono fun _ h ↦ ⟨_, hr₁, h⟩
      have hstep : StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) t₃ s₃' :=
        .step ⟨_, hr₁, hp₃.end_mem⟩ htr₃ hrest₃
      exact ⟨s₃', hp₃'.trans hstep, hfin⟩

/-- The composition of two branching bisimulations is a branching bisimulation. -/
theorem IsBranchingBisimulation.comp {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {lts₃ : Cslib.LTS S₃ L} {r₁ : S₁ → S₂ → Prop} {r₂ : S₂ → S₃ → Prop}
    (h₁ : IsBranchingBisimulation lts₁ lts₂ r₁) (h₂ : IsBranchingBisimulation lts₂ lts₃ r₂) :
    IsBranchingBisimulation lts₁ lts₃ (Relation.Comp r₁ r₂) := by
  intro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ μ
  constructor
  · intro s₁' htr₁
    rcases (h₁ hr₁ μ).1 s₁' htr₁ with ⟨rfl, hr₁'⟩ | ⟨s₂', s₂'', hpath₂, htr₂, hr₁'⟩
    · exact Or.inl ⟨rfl, ⟨s₂, hr₁', hr₂⟩⟩
    · obtain ⟨s₃', hpath₃, hr₂'⟩ := lift_stutterTauPath_right h₂ hpath₂ hr₂
      rcases (h₂ hr₂' μ).1 s₂'' htr₂ with ⟨rfl, hr₂''⟩ | ⟨t₃, t₃', hp₃, htr₃, hr₂''⟩
      · cases hpath₃ with
        | refl _ =>
          exact Or.inl ⟨rfl, ⟨s₂'', hr₁', hr₂''⟩⟩
        | step hp htr hrest =>
          -- Reach `s₃'` via `hpath₃`: take the last τ step before `s₃'`
          -- Wait: simpler to induct on `hpath₃` to extract either `s₃ = s₃'` or a final step!
          have hlast : ∀ {a b : S₃}, StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) a b →
              a = b ∨ ∃ c, StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) a c ∧
                lts₃.Tr c Cslib.HasTau.τ b := by
            intro a b hpab
            induction hpab with
            | refl _ => exact Or.inl rfl
            | step hpa htra _ ih =>
              rcases ih with rfl | ⟨c, hpc, htrc⟩
              · exact Or.inr ⟨_, .refl hpa, htra⟩
              · exact Or.inr ⟨c, .step hpa htra hpc, htrc⟩
          rcases hlast (.step hp htr hrest) with hEq | ⟨c, hpc, htrc⟩
          · exact Or.inl ⟨rfl, hEq ▸ ⟨s₂'', hr₁', hr₂''⟩⟩
          · exact Or.inr ⟨c, _, hpc, htrc, ⟨s₂'', hr₁', hr₂''⟩⟩
      · have hp₃' : StutterTauPath lts₃ (Relation.Comp r₁ r₂ s₁) s₃' t₃ :=
          hp₃.mono fun _ h ↦ ⟨s₂', hpath₂.end_mem, h⟩
        exact Or.inr ⟨t₃, t₃', hpath₃.trans hp₃', htr₃, ⟨s₂'', hr₁', hr₂''⟩⟩
  · intro s₃' htr₃
    -- By symmetry, apply the forward direction to `h₂.inv` and `h₁.inv`
    have hinv₁ : IsBranchingBisimulation lts₃ lts₂ (flip r₂) := h₂.inv
    have hinv₂ : IsBranchingBisimulation lts₂ lts₁ (flip r₁) := h₁.inv
    rcases (hinv₁ hr₂ μ).1 s₃' htr₃ with ⟨rfl, hr₂'⟩ | ⟨s₂', s₂'', hpath₂, htr₂, hr₂'⟩
    · exact Or.inl ⟨rfl, ⟨s₂, hr₁, hr₂'⟩⟩
    · obtain ⟨s₁', hpath₁, hr₁'⟩ := lift_stutterTauPath_right hinv₂ hpath₂ hr₁
      have hpath₁' : StutterTauPath lts₁ (fun x ↦ Relation.Comp r₁ r₂ x s₃) s₁ s₁' :=
        hpath₁.mono fun x ⟨y, hy₂, hy₁⟩ ↦ ⟨y, hy₁, hy₂⟩
      rcases (hinv₂ hr₁' μ).1 s₂'' htr₂ with ⟨rfl, hr₁''⟩ | ⟨t₁, t₁', hp₁, htr₁, hr₁''⟩
      · have hlast : ∀ {a b : S₁},
            StutterTauPath lts₁ (fun x ↦ Relation.Comp r₁ r₂ x s₃) a b →
            a = b ∨ ∃ c, StutterTauPath lts₁ (fun x ↦ Relation.Comp r₁ r₂ x s₃) a c ∧
              lts₁.Tr c Cslib.HasTau.τ b := by
          intro a b hpab
          induction hpab with
          | refl _ => exact Or.inl rfl
          | step hpa htra _ ih =>
            rcases ih with rfl | ⟨c, hpc, htrc⟩
            · exact Or.inr ⟨_, .refl hpa, htra⟩
            · exact Or.inr ⟨c, .step hpa htra hpc, htrc⟩
        rcases hlast hpath₁' with rfl | ⟨c, hpc, htrc⟩
        · exact Or.inl ⟨rfl, ⟨s₂'', hr₁'', hr₂'⟩⟩
        · exact Or.inr ⟨c, _, hpc, htrc, ⟨s₂'', hr₁'', hr₂'⟩⟩
      · have hp₁' : StutterTauPath lts₁ (fun x ↦ Relation.Comp r₁ r₂ x s₃) s₁' t₁ :=
          hp₁.mono fun x h ↦ ⟨s₂', h, hpath₂.end_mem⟩
        exact Or.inr ⟨t₁, t₁', hpath₁'.trans hp₁', htr₁, ⟨s₂'', hr₁'', hr₂'⟩⟩

/-- Branching bisimilarity is transitive. -/
theorem BranchingBisimilarity.trans {lts₁ : Cslib.LTS S₁ L} {lts₂ : Cslib.LTS S₂ L}
    {lts₃ : Cslib.LTS S₃ L} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    (h₁ : BranchingBisimilarity lts₁ lts₂ s₁ s₂) (h₂ : BranchingBisimilarity lts₂ lts₃ s₂ s₃) :
    BranchingBisimilarity lts₁ lts₃ s₁ s₃ := by
  obtain ⟨r₁, hr₁, hbr₁⟩ := h₁
  obtain ⟨r₂, hr₂, hbr₂⟩ := h₂
  exact ⟨Relation.Comp r₁ r₂, ⟨s₂, hr₁, hr₂⟩, hbr₁.comp hbr₂⟩

/-- Homogeneous branching bisimilarity is an equivalence relation. -/
theorem HomBranchingBisimilarity.eqv {lts : Cslib.LTS S₁ L} :
    Equivalence (HomBranchingBisimilarity lts) where
  refl := HomBranchingBisimilarity.refl
  symm := BranchingBisimilarity.symm
  trans := BranchingBisimilarity.trans

end BranchingBisimulation

section BSNNI

variable {S : Type u} {A : Type v}

/-- Weak BSNNI (Focardi & Gorrieri 2001, `main.tex:2145-2175`): `s` in `lts \ H` is weakly
bisimilar (`Cslib.LTS.WeakBisimilarity`) to `s` in `lts / H`. -/
def WeakBSNNI (lts : Cslib.LTS S (Label A)) (H : Set A) (s : S) : Prop :=
  Cslib.LTS.WeakBisimilarity (restrictLTS lts H) (hideLTS lts H) s s

/-- Branching BSNNI (`main.tex:2145-2175`): `s` in `lts \ H` is branching bisimilar to `s` in
`lts / H`. -/
def BranchingBSNNI (lts : Cslib.LTS S (Label A)) (H : Set A) (s : S) : Prop :=
  BranchingBisimilarity (restrictLTS lts H) (hideLTS lts H) s s

/-- Process-algebraic Weak BSNNI: `P \ H ≈_w P / H` in `Proc.lts defs`. -/
def ProcWeakBSNNI {Const : Type w} (defs : Const → Proc A Const) (H : Set A)
    (P : Proc A Const) : Prop :=
  Cslib.LTS.HomWeakBisimilarity (Proc.lts defs) (.restrict H P) (.hide H P)

/-- Process-algebraic Branching BSNNI: `P \ H ≈_b P / H` in `Proc.lts defs`. -/
def ProcBranchingBSNNI {Const : Type w} (defs : Const → Proc A Const) (H : Set A)
    (P : Proc A Const) : Prop :=
  HomBranchingBisimilarity (Proc.lts defs) (.restrict H P) (.hide H P)

/-- Branching BSNNI implies Weak BSNNI. -/
theorem BranchingBSNNI.weakBSNNI {lts : Cslib.LTS S (Label A)} {H : Set A} {s : S}
    (h : BranchingBSNNI lts H s) : WeakBSNNI lts H s :=
  h.weakBisimilarity

/-- Process-algebraic Branching BSNNI implies Process-algebraic Weak BSNNI. -/
theorem ProcBranchingBSNNI.procWeakBSNNI {Const : Type w} {defs : Const → Proc A Const}
    {H : Set A} {P : Proc A Const} (h : ProcBranchingBSNNI defs H P) :
    ProcWeakBSNNI defs H P :=
  h.weakBisimilarity

/-- Exact equivalence between syntactic `ProcWeakBSNNI` and LTS-level `WeakBSNNI`. -/
theorem procWeakBSNNI_iff_weakBSNNI {Const : Type w} (defs : Const → Proc A Const)
    (H : Set A) (P : Proc A Const) :
    ProcWeakBSNNI defs H P ↔ WeakBSNNI (Proc.lts defs) H P := by
  have hR :=
    (branchingBisimilarity_of_bisimilarity (proc_restrict_bisimilar defs H P)).weakBisimilarity
  have hH :=
    (branchingBisimilarity_of_bisimilarity (proc_hide_bisimilar defs H P)).weakBisimilarity
  constructor
  · intro h
    exact (hR.symm.trans h).trans hH
  · intro h
    exact (hR.trans h).trans hH.symm

/-- Exact equivalence between syntactic `ProcBranchingBSNNI` and LTS-level `BranchingBSNNI`. -/
theorem procBranchingBSNNI_iff_branchingBSNNI {Const : Type w} (defs : Const → Proc A Const)
    (H : Set A) (P : Proc A Const) :
    ProcBranchingBSNNI defs H P ↔ BranchingBSNNI (Proc.lts defs) H P := by
  have hR := branchingBisimilarity_of_bisimilarity (proc_restrict_bisimilar defs H P)
  have hH := branchingBisimilarity_of_bisimilarity (proc_hide_bisimilar defs H P)
  constructor
  · intro h
    exact (hR.symm.trans h).trans hH
  · intro h
    exact (hR.trans h).trans hH.symm

/-- Reachability of state `t` from `s` via a finite transition sequence in `lts`. -/
def Reachable (lts : Cslib.LTS S (Label A)) (s t : S) : Prop :=
  ∃ μs, lts.MTr s μs t

theorem reachable_iff (lts : Cslib.LTS S (Label A)) (s t : S) :
    Reachable lts s t ↔ ∃ μs, lts.MTr s μs t := Iff.rfl

/-- No state reachable from `s` can execute any observable action in `H`. -/
def NoHighActions (lts : Cslib.LTS S (Label A)) (H : Set A) (s : S) : Prop :=
  ∀ t a t', Reachable lts s t → lts.Tr t (.obs a) t' → a ∉ H

theorem noHighActions_iff (lts : Cslib.LTS S (Label A)) (H : Set A) (s : S) :
    NoHighActions lts H s ↔ ∀ t a t', Reachable lts s t → lts.Tr t (.obs a) t' → a ∉ H :=
  Iff.rfl

/-- If no reachable transition from `s` has label in `H`, then `restrictLTS` and `hideLTS` are
strongly bisimilar at `s`. -/
theorem strongBisimilar_restrict_hide_of_noHighActions {lts : Cslib.LTS S (Label A)}
    {H : Set A} {s : S} (hno : NoHighActions lts H s) :
    Cslib.LTS.Bisimilarity (restrictLTS lts H) (hideLTS lts H) s s := by
  refine ⟨fun u v ↦ u = v ∧ Reachable lts s u, ⟨rfl, ⟨[], .refl⟩⟩, ?_⟩
  intro u v ⟨huv, μs, hreach⟩ μ
  subst huv
  constructor
  · intro u' ⟨hnot, htr⟩
    exact ⟨u', Or.inl ⟨hnot, htr⟩, rfl, ⟨μs ++ [μ], hreach.stepR lts htr⟩⟩
  · intro u' htr
    rcases htr with ⟨hnot, htr⟩ | ⟨rfl, a, ha, htr⟩
    · exact ⟨u', ⟨hnot, htr⟩, rfl, ⟨μs ++ [μ], hreach.stepR lts htr⟩⟩
    · exact False.elim (hno u a u' ⟨μs, hreach⟩ htr ha)

/-- Absence of reachable high-level transitions implies Branching BSNNI. -/
theorem branchingBSNNI_of_noHighActions {lts : Cslib.LTS S (Label A)} {H : Set A} {s : S}
    (hno : NoHighActions lts H s) : BranchingBSNNI lts H s :=
  branchingBisimilarity_of_bisimilarity (strongBisimilar_restrict_hide_of_noHighActions hno)

/-- Absence of reachable high-level transitions implies Weak BSNNI. -/
theorem weakBSNNI_of_noHighActions {lts : Cslib.LTS S (Label A)} {H : Set A} {s : S}
    (hno : NoHighActions lts H s) : WeakBSNNI lts H s :=
  (branchingBSNNI_of_noHighActions hno).weakBSNNI

/-- A saturated multi-step transition avoiding a set of labels `avoid` (where `¬ avoid τ`) can be
unrolled into a concrete multi-step `MTr` also avoiding `avoid`. -/
theorem exists_mTr_avoiding_of_saturate_mTr {lts : Cslib.LTS S (Label A)}
    {avoid : Label A → Prop} (htau : ¬ avoid .tau) {s s' : S} {μs : List (Label A)}
    (hm : lts.saturate.MTr s μs s') (hav : ∀ μ ∈ μs, ¬ avoid μ) :
    ∃ νs, lts.MTr s νs s' ∧ (∀ ν ∈ νs, ¬ avoid ν) ∧
      (∀ a, a ≠ .tau → (a ∈ μs ↔ a ∈ νs)) := by
  have hτ : ∀ {u v : S}, lts.τSTr u v →
      ∃ νs, lts.MTr u νs v ∧ ∀ ν ∈ νs, ν = .tau := by
    intro u v h
    induction h with
    | refl => exact ⟨[], .refl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨νs, hmtr, hall⟩ := ih
      have hbc' : lts.Tr b .tau c := hbc
      refine ⟨νs ++ [.tau], hmtr.stepR lts hbc', ?_⟩
      intro ν hν
      rcases List.mem_append.mp hν with h1 | h2
      · exact hall ν h1
      · simpa using h2
  induction hm with
  | refl =>
    exact ⟨[], .refl, by simp, by simp⟩
  | @stepL s1 μ s2 μs s3 hstep hrest ih =>
    have hμ : ¬ avoid μ := hav μ (List.mem_cons_self ..)
    obtain ⟨νs₂, hm₂, hav₂, hmem₂⟩ :=
      ih (fun ν hν ↦ hav ν (List.mem_cons_of_mem μ hν))
    cases hstep with
    | refl =>
      refine ⟨νs₂, hm₂, hav₂, ?_⟩
      intro a ha
      change a ∈ Label.tau :: μs ↔ a ∈ νs₂
      simp only [List.mem_cons, hmem₂ a ha, ha, false_or]
    | tr hτ1 htr hτ2 =>
      obtain ⟨t1, hmt1, hall1⟩ := hτ hτ1
      obtain ⟨t2, hmt2, hall2⟩ := hτ hτ2
      refine ⟨t1 ++ (μ :: t2) ++ νs₂,
        ((hmt1.comp lts (.stepL htr hmt2)).comp lts hm₂), ?_, ?_⟩
      · intro ν hν
        rcases List.mem_append.mp hν with hleft | hright
        · rcases List.mem_append.mp hleft with ht1 | hmid
          · rw [hall1 ν ht1]; exact htau
          · rcases List.mem_cons.mp hmid with rfl | ht2
            · exact hμ
            · rw [hall2 ν ht2]; exact htau
        · exact hav₂ ν hright
      · intro a ha
        simp only [List.mem_cons, List.mem_append, hmem₂ a ha]
        constructor
        · rintro (rfl | h)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr h
        · rintro ((ht1 | (rfl | ht2)) | h)
          · exact False.elim (ha (hall1 a ht1))
          · exact Or.inl rfl
          · exact False.elim (ha (hall2 a ht2))
          · exact Or.inr h

/-- Weak bisimilarity preserves saturated multi-step transitions with identical label lists. -/
theorem weakBisimilarity_sim_saturate_mTr {S₁ S₂ : Type*} {lts₁ : Cslib.LTS S₁ (Label A)}
    {lts₂ : Cslib.LTS S₂ (Label A)} {s₁ s₁' : S₁} {s₂ : S₂} {μs : List (Label A)}
    (hwb : Cslib.LTS.WeakBisimilarity lts₁ lts₂ s₁ s₂)
    (hm : lts₁.saturate.MTr s₁ μs s₁') :
    ∃ s₂', lts₂.saturate.MTr s₂ μs s₂' ∧ Cslib.LTS.WeakBisimilarity lts₁ lts₂ s₁' s₂' := by
  obtain ⟨r, hr, hbis⟩ := hwb
  obtain ⟨s₂', hm₂, hr'⟩ := hbis.isSimulation.sim_trace hr μs s₁' hm
  exact ⟨s₂', hm₂, r, hr', hbis⟩

/-- General refutation criterion for Weak BSNNI (and hence Branching BSNNI):
if `hideLTS` can execute `STr s (.obs a) s_h` to a state `s_h` from which no concrete transition
sequence avoiding `avoid` can ever emit visible action `target`, while every `s_r` reachable from
`s` in `restrictLTS` via `STr s (.obs a) s_r` can execute a concrete transition sequence avoiding
`avoid` that emits `target`, then `¬ WeakBSNNI lts H s` (and `¬ BranchingBSNNI lts H s`). -/
theorem not_weakBSNNI_of_avoiding_reach {lts : Cslib.LTS S (Label A)} {H : Set A} {s s_h : S}
    {a : A} {target : Label A} {avoid : Label A → Prop}
    (htarget_ne_tau : target ≠ .tau) (htau : ¬ avoid .tau)
    (hstep_h : (hideLTS lts H).STr s (.obs a) s_h)
    (hno_h : ∀ μs s', (hideLTS lts H).MTr s_h μs s' → (∀ μ ∈ μs, ¬ avoid μ) → target ∉ μs)
    (hyes_r : ∀ s_r, (restrictLTS lts H).STr s (.obs a) s_r →
      ∃ μs s', (restrictLTS lts H).MTr s_r μs s' ∧ (∀ μ ∈ μs, ¬ avoid μ) ∧ target ∈ μs) :
    ¬ WeakBSNNI lts H s := by
  intro hwb
  have hwb' : Cslib.LTS.WeakBisimilarity (hideLTS lts H) (restrictLTS lts H) s s := hwb.symm
  obtain ⟨s_r, hs_r_m, hwb_sr⟩ :=
    weakBisimilarity_sim_saturate_mTr hwb' (.single (hideLTS lts H).saturate hstep_h)
  have hs_r : (restrictLTS lts H).STr s (.obs a) s_r :=
    (Cslib.LTS.MTr.singleton_iff _ _ _ _).mp hs_r_m
  obtain ⟨μs, s', hm_r, hav_r, hmem_r⟩ := hyes_r s_r hs_r
  have hm_sat_r : (restrictLTS lts H).saturate.MTr s_r μs s' := by
    clear hwb hwb' hwb_sr hs_r hs_r_m hstep_h hno_h hyes_r hav_r hmem_r
    induction hm_r with
    | refl => exact .refl
    | stepL htr _ ih => exact .stepL (Cslib.LTS.STr.single htr) ih
  obtain ⟨s_h', hm_sat_h, _⟩ := weakBisimilarity_sim_saturate_mTr hwb_sr.symm hm_sat_r
  obtain ⟨νs, hm_h, hav_h, hmem_iff⟩ :=
    exists_mTr_avoiding_of_saturate_mTr htau hm_sat_h hav_r
  exact hno_h νs s_h' hm_h hav_h ((hmem_iff target htarget_ne_tau).mp hmem_r)

end BSNNI

end Papers.arxiv_2508_19452
