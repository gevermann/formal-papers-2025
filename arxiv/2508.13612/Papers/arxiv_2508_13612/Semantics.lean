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

public import Papers.arxiv_2508_13612.Syntax

/-!
# Semantics, Paths, Origins, and Realisation of $\mathrm{CCSK}^{\mathrm{P}}$

Forward, backward, and combined transitions, the loop property, paths, reachability, origin
uniqueness, connected transitions, structural decomposition, realisation, and counterexamples.

## Main declarations

- `Papers.arxiv_2508_13612.FStep`, `Papers.arxiv_2508_13612.BStep`,
  `Papers.arxiv_2508_13612.fstep_iff_bstep`, `Papers.arxiv_2508_13612.StepDir`,
  `Papers.arxiv_2508_13612.DirectedStep`, `Papers.arxiv_2508_13612.Step`,
  `Papers.arxiv_2508_13612.Transition`: LTS relations, loop equivalence, and reversible
  transitions.
- `Papers.arxiv_2508_13612.Path`, `Papers.arxiv_2508_13612.Process.IsReachable`,
  `Papers.arxiv_2508_13612.path_iff_toStd_eq`, `Papers.arxiv_2508_13612.Step.swap`,
  `Papers.arxiv_2508_13612.Step.of_nu_left_swap`: paths, reachability, origin uniqueness, and
  $\alpha$-equivariance.
- `Papers.arxiv_2508_13612.Transition.Connected`, `Papers.arxiv_2508_13612.StepConnected`:
  connected transitions and origin equality.
- `Papers.arxiv_2508_13612.Process.Realises`,
  `Papers.arxiv_2508_13612.Process.StronglyRealises`,
  `Papers.arxiv_2508_13612.ProofLabel.realizer`,
  `Papers.arxiv_2508_13612.exists_process_realises`,
  `Papers.arxiv_2508_13612.CanonicalProofLabel.exists_process_realises`: constructive
  realisation of every valid and canonical proof label.
- `Papers.arxiv_2508_13612.not_isReachable_dup_key`,
  `Papers.arxiv_2508_13612.not_isReachable_deadlock`,
  `Papers.arxiv_2508_13612.not_path_par_same_key`, `Papers.arxiv_2508_13612.exampleOneInit`,
  `Papers.arxiv_2508_13612.exampleOneToggled`, `Papers.arxiv_2508_13612.nu_alpha_pref_eq`,
  `Papers.arxiv_2508_13612.alpha_path_nu`, `Papers.arxiv_2508_13612.alpha_realises_sync`:
  counterexamples, webpage toggle example, and $\alpha$-equivalence witnesses.

## Source correspondence

- Section 2.2: LTS, loop,
  paths, reachability, origin `O_X`, counterexamples, toggle (`arXiv:2508.13612v1`).
- Section 2.3: path-origin, connected-origin, and realisation.
- Section 3.2: Beluga-aligned LTS, `StronglyRealises`, paths.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13612

universe u
variable {N : Type u}

/-! ### 1. Forward and Backward Transitions, Loop Property, and Combined Steps -/

/-- Forward proved transition relation $X \xrightarrow{\theta}_{\mathrm{f}} X'$ over `N`. -/
inductive FStep : Process N → ProofLabel N → Process N → Prop
  /-- Execute an unkeyed prefix $\alpha.X$ with fresh key `k` when `X` is standard. -/
  | pref {α : Label N} {k : Key} {X : Process N} :
      X.IsStd → FStep (.pref α X) (.base α k) (.kpref α k X)
  /-- Forward step inside a keyed prefix $\alpha[k].X$ with key distinct from `k`. -/
  | kpref {α : Label N} {k : Key} {X X' : Process N} {θ : ProofLabel N} :
      FStep X θ X' → θ.key ≠ k → FStep (.kpref α k X) θ (.kpref α k X')
  /-- Forward step on the left branch of a sum when the right summand is standard. -/
  | sumL {X X' Y : Process N} {θ : ProofLabel N} :
      FStep X θ X' → Y.IsStd → FStep (.sum X Y) (.sumL θ) (.sum X' Y)
  /-- Forward step on the right branch of a sum when the left summand is standard. -/
  | sumR {X Y Y' : Process N} {θ : ProofLabel N} :
      FStep Y θ Y' → X.IsStd → FStep (.sum X Y) (.sumR θ) (.sum X Y')
  /-- Forward step on the left component of a parallel composition, avoiding right keys. -/
  | parL {X X' Y : Process N} {θ : ProofLabel N} :
      FStep X θ X' → θ.key ∉ Y.keys → FStep (.par X Y) (.parL θ) (.par X' Y)
  /-- Forward step on the right component of a parallel composition, avoiding left keys. -/
  | parR {X Y Y' : Process N} {θ : ProofLabel N} :
      FStep Y θ Y' → θ.key ∉ X.keys → FStep (.par X Y) (.parR θ) (.par X Y')
  /-- Forward synchronization of complementary labels with matching keys across parallel parts. -/
  | syn {X X' Y Y' : Process N} {θ₁ θ₂ : ProofLabel N} :
      FStep X θ₁ X' → FStep Y θ₂ Y' → Label.IsCompl θ₁.label θ₂.label →
      θ₁.key = θ₂.key → FStep (.par X Y) (.sync θ₁ θ₂) (.par X' Y')
  /-- Forward step under channel restriction `nu a`, provided `θ` does not reference `a`. -/
  | nu {a : N} {X X' : Process N} {θ : ProofLabel N} :
      FStep X θ X' → ¬ θ.label.hasName a → FStep (.nu a X) θ (.nu a X')

/-- Backward proved transition relation $X' \xrightarrow{\theta}_{\mathrm{b}} X$ over `N`. -/
inductive BStep : Process N → ProofLabel N → Process N → Prop
  /-- Undo a keyed prefix $\alpha[k].X$ when its continuation `X` is standard. -/
  | pref {α : Label N} {k : Key} {X : Process N} :
      X.IsStd → BStep (.kpref α k X) (.base α k) (.pref α X)
  /-- Backward step inside a keyed prefix $\alpha[k].X'$ with key distinct from `k`. -/
  | kpref {α : Label N} {k : Key} {X' X : Process N} {θ : ProofLabel N} :
      BStep X' θ X → θ.key ≠ k → BStep (.kpref α k X') θ (.kpref α k X)
  /-- Backward step on the left branch of a sum when the right summand is standard. -/
  | sumL {X' X Y : Process N} {θ : ProofLabel N} :
      BStep X' θ X → Y.IsStd → BStep (.sum X' Y) (.sumL θ) (.sum X Y)
  /-- Backward step on the right branch of a sum when the left summand is standard. -/
  | sumR {X Y' Y : Process N} {θ : ProofLabel N} :
      BStep Y' θ Y → X.IsStd → BStep (.sum X Y') (.sumR θ) (.sum X Y)
  /-- Backward step on the left component of a parallel composition, avoiding right keys. -/
  | parL {X' X Y : Process N} {θ : ProofLabel N} :
      BStep X' θ X → θ.key ∉ Y.keys → BStep (.par X' Y) (.parL θ) (.par X Y)
  /-- Backward step on the right component of a parallel composition, avoiding left keys. -/
  | parR {X Y' Y : Process N} {θ : ProofLabel N} :
      BStep Y' θ Y → θ.key ∉ X.keys → BStep (.par X Y') (.parR θ) (.par X Y)
  /-- Backward synchronization of complementary labels with matching keys across parallel parts. -/
  | syn {X' X Y' Y : Process N} {θ₁ θ₂ : ProofLabel N} :
      BStep X' θ₁ X → BStep Y' θ₂ Y → Label.IsCompl θ₁.label θ₂.label →
      θ₁.key = θ₂.key → BStep (.par X' Y') (.sync θ₁ θ₂) (.par X Y)
  /-- Backward step under channel restriction `nu a`, provided `θ` does not reference `a`. -/
  | nu {a : N} {X' X : Process N} {θ : ProofLabel N} :
      BStep X' θ X → ¬ θ.label.hasName a → BStep (.nu a X') θ (.nu a X)

/-- Every forward transition can be reversed into a backward transition with the same label. -/
theorem FStep.toBStep {X X' : Process N} {θ : ProofLabel N} (h : FStep X θ X') :
    BStep X' θ X := by induction h <;> constructor <;> assumption
/-- Every backward transition can be reversed into a forward transition with the same label. -/
theorem BStep.toFStep {X' X : Process N} {θ : ProofLabel N} (h : BStep X' θ X) :
    FStep X θ X' := by induction h <;> constructor <;> assumption
/-- Loop equivalence: `FStep X θ X'` holds if and only if `BStep X' θ X` holds. -/
theorem fstep_iff_bstep {X X' : Process N} {θ : ProofLabel N} :
    FStep X θ X' ↔ BStep X' θ X := ⟨FStep.toBStep, BStep.toFStep⟩

/-- Direction tag for proved transitions: forward (`fwd`) or backward (`bwd`). -/
inductive StepDir : Type
  /-- Forward transition direction. -/
  | fwd
  /-- Backward transition direction. -/
  | bwd
  deriving DecidableEq

namespace StepDir

/-- Reverses a transition direction, swapping forward and backward. -/
def rev : StepDir → StepDir | .fwd => .bwd | .bwd => .fwd
/-- Reversing the forward direction gives the backward direction. -/
@[simp] theorem rev_fwd : (fwd).rev = bwd := rfl
/-- Reversing the backward direction gives the forward direction. -/
@[simp] theorem rev_bwd : (bwd).rev = fwd := rfl
/-- Reversing a direction twice returns the original direction. -/
@[simp] theorem rev_rev (d : StepDir) : d.rev.rev = d := by cases d <;> rfl
/-- Direction reversal is an involution. -/
@[simp] theorem rev_involutive : Function.Involutive rev := rev_rev

end StepDir

/-- Direction-indexed transition relation dispatching to `FStep` or `BStep`. -/
def DirectedStep (d : StepDir) (X : Process N) (θ : ProofLabel N) (Y : Process N) : Prop :=
  match d with | .fwd => FStep X θ Y | .bwd => BStep X θ Y

/-- Combined proved transition relation $X \xrightarrow{\theta} Y$ uniting `FStep` and `BStep`. -/
inductive Step : Process N → ProofLabel N → Process N → Prop
  /-- A forward transition gives a combined transition. -/
  | fwd {X Y : Process N} {θ : ProofLabel N} : FStep X θ Y → Step X θ Y
  /-- A backward transition gives a combined transition. -/
  | bwd {X Y : Process N} {θ : ProofLabel N} : BStep X θ Y → Step X θ Y

section
variable {X Y : Process N} {θ : ProofLabel N}
/-- A forward-directed step is equivalent to `FStep`. -/
@[simp] theorem directedStep_fwd : DirectedStep .fwd X θ Y ↔ FStep X θ Y := Iff.rfl
/-- A backward-directed step is equivalent to `BStep`. -/
@[simp] theorem directedStep_bwd : DirectedStep .bwd X θ Y ↔ BStep X θ Y := Iff.rfl
/-- Reverses a direction-indexed transition via the loop equivalence. -/
theorem DirectedStep.rev {d : StepDir} (h : DirectedStep d X θ Y) : DirectedStep d.rev Y θ X := by
  cases d with | fwd => exact h.toBStep | bwd => exact h.toFStep
/-- Equivalence between a direction-indexed step and its reversal. -/
theorem directedStep_rev_iff {d : StepDir} : DirectedStep d.rev Y θ X ↔ DirectedStep d X θ Y :=
  ⟨fun h ↦ StepDir.rev_rev d ▸ h.rev, DirectedStep.rev⟩
/-- Embeds a forward transition into the combined transition relation. -/
theorem FStep.toStep (h : FStep X θ Y) : Step X θ Y := .fwd h
/-- Embeds a backward transition into the combined transition relation. -/
theorem BStep.toStep (h : BStep X θ Y) : Step X θ Y := .bwd h
/-- Embeds a direction-indexed transition into the combined transition relation. -/
theorem DirectedStep.toStep {d : StepDir} (h : DirectedStep d X θ Y) : Step X θ Y := by
  cases d with | fwd => exact .fwd h | bwd => exact .bwd h
/-- A combined transition holds if and only if either a forward or a backward transition holds. -/
theorem step_iff_fstep_or_bstep : Step X θ Y ↔ FStep X θ Y ∨ BStep X θ Y :=
  ⟨fun | .fwd h => Or.inl h | .bwd h => Or.inr h, fun | Or.inl h => .fwd h | Or.inr h => .bwd h⟩
/-- A combined transition holds if and only if some direction witnesses a `DirectedStep`. -/
theorem step_iff_exists_directedStep : Step X θ Y ↔ ∃ d : StepDir, DirectedStep d X θ Y :=
  ⟨fun | .fwd h => ⟨.fwd, h⟩ | .bwd h => ⟨.bwd, h⟩, fun ⟨_, h⟩ ↦ h.toStep⟩
/-- Every combined transition can be reversed with the same proof label. -/
theorem Step.symm : Step X θ Y → Step Y θ X
  | .fwd hf => .bwd hf.toBStep | .bwd hb => .fwd hb.toFStep
/-- Symmetry equivalence for the combined transition relation. -/
theorem step_comm : Step X θ Y ↔ Step Y θ X := ⟨Step.symm, Step.symm⟩
end

/-- Bundled directed transition carrying source, proof label, target, and derivation witness. -/
inductive Transition (N : Type u) : Type u
  /-- Bundled forward transition witness. -/
  | fwd {src : Process N} {label : ProofLabel N} {tgt : Process N} (step : FStep src label tgt)
  /-- Bundled backward transition witness. -/
  | bwd {src : Process N} {label : ProofLabel N} {tgt : Process N} (step : BStep src label tgt)

namespace Transition

/-- Source process of a bundled transition. -/
def src : Transition N → Process N | .fwd (src := X) _ => X | .bwd (src := X) _ => X
/-- Target process of a bundled transition. -/
def tgt : Transition N → Process N | .fwd (tgt := Y) _ => Y | .bwd (tgt := Y) _ => Y
/-- Proof label of a bundled transition. -/
def label : Transition N → ProofLabel N | .fwd (label := θ) _ => θ | .bwd (label := θ) _ => θ
/-- Extracts the underlying combined transition proposition from a bundled transition. -/
theorem toStep : (t : Transition N) → Step t.src t.label t.tgt
  | .fwd h => .fwd h | .bwd h => .bwd h
/-- Reverses a bundled transition by flipping its direction and inverting the derivation. -/
def rev : Transition N → Transition N | .fwd h => .bwd h.toBStep | .bwd h => .fwd h.toFStep

section
variable {X Y : Process N} {θ : ProofLabel N}
/-- Source of a bundled forward transition. -/
@[simp] theorem src_fwd (h : FStep X θ Y) : (fwd h).src = X := rfl
/-- Target of a bundled forward transition. -/
@[simp] theorem tgt_fwd (h : FStep X θ Y) : (fwd h).tgt = Y := rfl
/-- Proof label of a bundled forward transition. -/
@[simp] theorem label_fwd (h : FStep X θ Y) : (fwd h).label = θ := rfl
/-- Source of a bundled backward transition. -/
@[simp] theorem src_bwd (h : BStep X θ Y) : (bwd h).src = X := rfl
/-- Target of a bundled backward transition. -/
@[simp] theorem tgt_bwd (h : BStep X θ Y) : (bwd h).tgt = Y := rfl
/-- Proof label of a bundled backward transition. -/
@[simp] theorem label_bwd (h : BStep X θ Y) : (bwd h).label = θ := rfl
/-- Reversing a bundled forward transition yields a bundled backward transition. -/
@[simp] theorem rev_fwd (h : FStep X θ Y) : (fwd h).rev = bwd h.toBStep := rfl
/-- Reversing a bundled backward transition yields a bundled forward transition. -/
@[simp] theorem rev_bwd (h : BStep X θ Y) : (bwd h).rev = fwd h.toFStep := rfl
end

/-- Reversing a bundled transition twice recovers the exact original transition. -/
@[simp] theorem rev_rev (t : Transition N) : t.rev.rev = t := by cases t <;> rfl
/-- Reversal of bundled transitions is an involution. -/
theorem rev_involutive : Function.Involutive (rev (N := N)) := rev_rev
/-- Reversal swaps source into target. -/
@[simp] theorem src_rev (t : Transition N) : t.rev.src = t.tgt := by cases t <;> rfl
/-- Reversal swaps target into source. -/
@[simp] theorem tgt_rev (t : Transition N) : t.rev.tgt = t.src := by cases t <;> rfl
/-- Reversal preserves the proof label. -/
@[simp] theorem label_rev (t : Transition N) : t.rev.label = t.label := by cases t <;> rfl

end Transition

/-- Every combined step yields a bundled `Transition` with matching endpoints and label. -/
theorem Step.exists_transition {X Y : Process N} {θ : ProofLabel N} : Step X θ Y →
    ∃ t : Transition N, t.src = X ∧ t.label = θ ∧ t.tgt = Y
  | .fwd hf => ⟨.fwd hf, rfl, rfl, rfl⟩ | .bwd hb => ⟨.bwd hb, rfl, rfl, rfl⟩

/-! ### 2. Validity, Key Sets, and Standardness Preservation -/

/-- Every forward transition is labelled by a valid proof label. -/
theorem FStep.isValid {X X' : Process N} {θ : ProofLabel N} (h : FStep X θ X') : θ.IsValid := by
  induction h with
  | pref => exact .base _ _
  | kpref _ _ ih | nu _ _ ih => exact ih
  | sumL _ _ ih => exact .sumL ih
  | sumR _ _ ih => exact .sumR ih
  | parL _ _ ih => exact .parL ih
  | parR _ _ ih => exact .parR ih
  | syn _ _ hc hk ih₁ ih₂ => exact .sync ih₁ ih₂ hc hk

section
variable {X X' : Process N} {θ : ProofLabel N}
/-- Every backward transition is labelled by a valid proof label. -/
theorem BStep.isValid (h : BStep X' θ X) : θ.IsValid := h.toFStep.isValid
/-- Every combined transition is labelled by a valid proof label. -/
theorem Step.isValid : Step X θ X' → θ.IsValid | .fwd h => h.isValid | .bwd h => h.isValid
end
/-- Every bundled transition carries a valid proof label. -/
theorem Transition.isValid (t : Transition N) : t.label.IsValid := t.toStep.isValid

/-- The key of a forward transition never occurs in its source process. -/
theorem FStep.key_not_mem_src {X X' : Process N} {θ : ProofLabel N} (h : FStep X θ X') :
    θ.key ∉ X.keys := by
  induction h with
  | pref hstd => simp [hstd.keys_eq_empty]
  | kpref _ hk ih => simp [hk, ih]
  | sumL _ hS ih | sumR _ hS ih => simp [hS.keys_eq_empty, ih]
  | parL _ hmem ih | parR _ hmem ih => simp [hmem, ih]
  | syn _ _ _ hk ih₁ ih₂ => simp [ih₁, hk ▸ ih₂]
  | nu _ _ ih => simp [ih]

/-- A forward transition inserts its proof label's key into the key set of the source process. -/
theorem FStep.keys_tgt {X X' : Process N} {θ : ProofLabel N} (h : FStep X θ X') :
    X'.keys = insert θ.key X.keys := by
  induction h with
  | pref => simp
  | kpref _ _ ih => simp [ih, Finset.insert_comm]
  | sumL _ hS ih | sumR _ hS ih => simp [hS.keys_eq_empty, ih]
  | parL _ _ ih => simp [ih, Finset.insert_union]
  | parR _ _ ih => simp [ih, Finset.union_insert]
  | syn _ _ _ hk ih₁ ih₂ => ext k; simp [ih₁, ih₂, hk, or_comm]
  | nu _ _ ih => simp [ih]

section
variable {X X' : Process N} {θ : ProofLabel N}
/-- The key of a forward transition always belongs to its target process. -/
theorem FStep.key_mem_tgt (h : FStep X θ X') : θ.key ∈ X'.keys := by
  rw [h.keys_tgt]; exact Finset.mem_insert_self _ _
/-- The key set of the source of a forward transition is contained in the key set of its target. -/
theorem FStep.keys_src_subset_tgt (h : FStep X θ X') : X.keys ⊆ X'.keys := by
  rw [h.keys_tgt]; exact Finset.subset_insert _ _
/-- The key of a backward transition belongs to its source process. -/
theorem BStep.key_mem_src (h : BStep X' θ X) : θ.key ∈ X'.keys := h.toFStep.key_mem_tgt
/-- The key of a backward transition never belongs to its target process. -/
theorem BStep.key_not_mem_tgt (h : BStep X' θ X) : θ.key ∉ X.keys := h.toFStep.key_not_mem_src
/-- A backward transition satisfies `X'.keys = insert θ.key X.keys`. -/
theorem BStep.keys_src (h : BStep X' θ X) : X'.keys = insert θ.key X.keys := h.toFStep.keys_tgt
/-- The target of any forward transition is never standard. -/
theorem FStep.not_isStd_tgt (h : FStep X θ X') : ¬ X'.IsStd :=
  fun hs ↦ hs.not_mem_keys θ.key h.key_mem_tgt
/-- The source of any backward transition is never standard. -/
theorem BStep.not_isStd_src (h : BStep X' θ X) : ¬ X'.IsStd := h.toFStep.not_isStd_tgt
/-- Stepping forward from a standard process introduces no key other than the transition key. -/
theorem FStep.not_mem_keys_tgt_of_isStd (hstd : X.IsStd) (h : FStep X θ X') :
    ∀ m : Key, m ≠ θ.key → m ∉ X'.keys := by
  intro m hm; rw [h.keys_tgt, hstd.keys_eq_empty]; simp [hm]
end

/-- Stepping preserves membership of every key distinct from the transition label's key. -/
theorem Step.mem_keys_iff_of_ne {X Y : Process N} {θ : ProofLabel N} {m : Key}
    (hm : m ≠ θ.key) : Step X θ Y → (m ∈ X.keys ↔ m ∈ Y.keys)
  | .fwd hf => by simp [hf.keys_tgt, hm]
  | .bwd hb => by simp [hb.keys_src, hm]

section
variable (θ : ProofLabel N) (Y : Process N)
/-- The inactive process `nil` performs no forward transition. -/
@[simp] theorem not_fstep_nil : ¬ FStep (.nil : Process N) θ Y := by
  intro h; generalize hsrc : (Process.nil : Process N) = S at h
  cases h <;> simp at hsrc
/-- The inactive process `nil` performs no backward transition. -/
@[simp] theorem not_bstep_nil : ¬ BStep (.nil : Process N) θ Y := by
  intro h; generalize hsrc : (Process.nil : Process N) = S at h
  cases h <;> simp at hsrc
/-- The inactive process `nil` performs no combined transition. -/
@[simp] theorem not_step_nil : ¬ Step (.nil : Process N) θ Y := by
  rintro (hf | hb)
  · exact not_fstep_nil θ Y hf
  · exact not_bstep_nil θ Y hb
end
section
variable (X : Process N) (θ : ProofLabel N)
/-- No forward transition reaches the inactive process `nil`. -/
@[simp] theorem not_fstep_tgt_nil : ¬ FStep X θ .nil := fun h ↦ not_bstep_nil θ X h.toBStep
/-- No backward transition reaches the inactive process `nil`. -/
@[simp] theorem not_bstep_tgt_nil : ¬ BStep X θ .nil := fun h ↦ not_fstep_nil θ X h.toFStep
/-- No combined transition reaches the inactive process `nil`. -/
@[simp] theorem not_step_tgt_nil : ¬ Step X θ .nil := fun h ↦ not_step_nil θ X h.symm
end
/-- A standard process cannot perform a backward transition. -/
theorem BStep.not_of_isStd {X Y : Process N} {θ : ProofLabel N} (hstd : X.IsStd) :
    ¬ BStep X θ Y := fun h ↦ h.not_isStd_src hstd
/-- Any combined transition out of a standard process must be forward. -/
theorem FStep.of_isStd_step {X Y : Process N} {θ : ProofLabel N} (hstd : X.IsStd) :
    Step X θ Y → FStep X θ Y
  | .fwd hf => hf | .bwd hb => absurd hstd hb.not_isStd_src
/-- Any combined transition reaching a standard process must be backward. -/
theorem BStep.of_isStd_tgt_step {X Y : Process N} {θ : ProofLabel N} (hstd : Y.IsStd)
    (h : Step X θ Y) : BStep X θ Y := (FStep.of_isStd_step hstd h.symm).toBStep

/-! ### 3. Paths, Reachability, Origin, and Connected Transitions -/

/-- Multi-step path relation $X \to^* Y$, the reflexive-transitive closure of `Step`. -/
inductive Path : Process N → Process N → Prop
  /-- Empty path from a process to itself. -/
  | refl (X : Process N) : Path X X
  /-- Prepend a single combined transition to an existing path. -/
  | cons {X Y Z : Process N} {θ : ProofLabel N} : Step X θ Y → Path Y Z → Path X Z

namespace Path

/-- Wraps a single combined transition into a one-step path. -/
theorem single {X Y : Process N} {θ : ProofLabel N} (h : Step X θ Y) : Path X Y := .cons h (.refl Y)
/-- Concatenates two composable paths. -/
theorem trans {X Y Z : Process N} (h₁ : Path X Y) (h₂ : Path Y Z) : Path X Z := by
  induction h₁ with | refl => exact h₂ | cons s _ ih => exact .cons s (ih h₂)
/-- Appends a single combined transition to the right end of a path. -/
theorem snoc {X Y Z : Process N} {θ : ProofLabel N} (h₁ : Path X Y) (h₂ : Step Y θ Z) :
    Path X Z := h₁.trans (.single h₂)
/-- Reverses a path by reversing each constituent transition. -/
theorem symm {X Y : Process N} (h : Path X Y) : Path Y X := by
  induction h with | refl => exact .refl _ | cons s _ ih => exact ih.snoc s.symm
/-- Right-end induction principle for `Path`, extending a path by a single trailing step. -/
@[elab_as_elim]
theorem induction_right {X : Process N} {motive : ∀ (Y : Process N), Path X Y → Prop}
    (refl : motive X (.refl X))
    (snoc : ∀ {Y Z : Process N} {θ : ProofLabel N} (hp : Path X Y) (hs : Step Y θ Z),
      motive Y hp → motive Z (hp.snoc hs))
    {Y : Process N} (h : Path X Y) : motive Y h := by
  suffices ∀ {W X' : Process N} (hw : Path W X') (heq : X' = X), motive W (heq ▸ hw.symm)
    from this h.symm rfl
  intro W X' hw heq
  induction hw with
  | refl => subst heq; exact refl
  | cons hs hw ih => subst heq; exact snoc hw.symm hs.symm (ih rfl)

end Path

section
variable {X X' Y : Process N} {θ : ProofLabel N}
/-- Converts a combined transition into a one-step path. -/
theorem Step.toPath (h : Step X θ Y) : Path X Y := .single h
/-- Converts a forward transition into a one-step path. -/
theorem FStep.toPath (h : FStep X θ Y) : Path X Y := Path.single (.fwd h)
/-- Converts a backward transition into a one-step path. -/
theorem BStep.toPath (h : BStep X θ Y) : Path X Y := Path.single (.bwd h)
/-- Symmetry equivalence for multi-step paths. -/
theorem path_comm : Path X Y ↔ Path Y X := ⟨Path.symm, Path.symm⟩
/-- Forward transitions preserve the key erasure `toStd`. -/
theorem FStep.toStd_eq (h : FStep X θ X') : X.toStd = X'.toStd := by induction h <;> simp [*]
/-- Backward transitions preserve the key erasure `toStd`. -/
theorem BStep.toStd_eq (h : BStep X' θ X) : X'.toStd = X.toStd := h.toFStep.toStd_eq.symm
/-- Combined transitions preserve the key erasure `toStd`. -/
theorem Step.toStd_eq : Step X θ Y → X.toStd = Y.toStd
  | .fwd hf => hf.toStd_eq | .bwd hb => hb.toStd_eq
/-- Multi-step paths preserve the key erasure `toStd`. -/
theorem Path.toStd_eq (h : Path X Y) : X.toStd = Y.toStd := by
  induction h with | refl => rfl | cons s _ ih => exact s.toStd_eq.trans ih
/-- Combined transitions preserve free channel names. -/
theorem Step.isFree_iff (h : Step X θ Y) (z : N) : X.IsFree z ↔ Y.IsFree z := by
  rw [← Process.isFree_toStd z X, h.toStd_eq, Process.isFree_toStd]
/-- Forward transitions preserve free channel names. -/
theorem FStep.isFree_iff (h : FStep X θ X') (z : N) : X.IsFree z ↔ X'.IsFree z :=
  h.toStep.isFree_iff z
/-- Backward transitions preserve free channel names. -/
theorem BStep.isFree_iff (h : BStep X' θ X) (z : N) : X'.IsFree z ↔ X.IsFree z :=
  h.toStep.isFree_iff z
/-- Multi-step paths preserve free channel names. -/
theorem Path.isFree_iff (h : Path X Y) (z : N) : X.IsFree z ↔ Y.IsFree z := by
  rw [← Process.isFree_toStd z X, h.toStd_eq, Process.isFree_toStd]
/-- Swapping channel names preserves forward transitions. -/
theorem FStep.swap [DecidableEq N] (a b : N) (h : FStep X θ X') :
    FStep (X.swap a b) (θ.swap a b) (X'.swap a b) := by
  induction h with
  | pref hstd => simpa using FStep.pref (by simpa using hstd)
  | kpref _ hk ih => simpa using FStep.kpref ih (by simpa using hk)
  | sumL _ hY ih => simpa using FStep.sumL ih (by simpa using hY)
  | sumR _ hX ih => simpa using FStep.sumR ih (by simpa using hX)
  | parL _ hk ih => simpa using FStep.parL ih (by simpa using hk)
  | parR _ hk ih => simpa using FStep.parR ih (by simpa using hk)
  | syn _ _ hc hk ih₁ ih₂ =>
    simpa using FStep.syn ih₁ ih₂ (by simpa using hc) (by simpa using hk)
  | nu _ hna ih =>
    simpa [Process.swap_nu] using FStep.nu ih (by simpa using hna)
/-- Swapping channel names preserves backward transitions. -/
theorem BStep.swap [DecidableEq N] (a b : N) (h : BStep X' θ X) :
    BStep (X'.swap a b) (θ.swap a b) (X.swap a b) :=
  (h.toFStep.swap a b).toBStep
/-- Swapping channel names preserves combined transitions. -/
theorem Step.swap [DecidableEq N] (a b : N) :
    Step X θ Y → Step (X.swap a b) (θ.swap a b) (Y.swap a b)
  | .fwd hf => .fwd (hf.swap a b)
  | .bwd hb => .bwd (hb.swap a b)
/-- Swapping channel names preserves multi-step paths. -/
theorem Path.swap [DecidableEq N] (a b : N) (h : Path X Y) :
    Path (X.swap a b) (Y.swap a b) := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih => exact .cons (hs.swap a b) ih
end

namespace Process

/-- Uniqueness of the origin: any two standard processes connected by paths to `X` are equal. -/
theorem origin_unique {S₁ S₂ X : Process N} (hS₁ : S₁.IsStd) (hp₁ : Path S₁ X)
    (hS₂ : S₂.IsStd) (hp₂ : Path S₂ X) : S₁ = S₂ :=
  (toStd_eq_self_of_isStd hS₁).symm.trans
    (hp₁.toStd_eq.trans (hp₂.toStd_eq.symm.trans (toStd_eq_self_of_isStd hS₂)))
/-- Any standard process with a path to `X` coincides with the key erasure `X.toStd`. -/
theorem eq_toStd_of_isStd_of_path {S X : Process N} (hS : S.IsStd) (hp : Path S X) :
    S = X.toStd := (toStd_eq_self_of_isStd hS).symm.trans hp.toStd_eq
/-- A process `X` is reachable if there exists a standard process `S` with a path `Path S X`. -/
def IsReachable (X : Process N) : Prop := ∃ S : Process N, S.IsStd ∧ Path S X
/-- Unfolding characterization of reachability. -/
theorem isReachable_def (X : Process N) :
    X.IsReachable ↔ ∃ S : Process N, S.IsStd ∧ Path S X := Iff.rfl
/-- Every standard process is reachable. -/
theorem IsStd.isReachable {X : Process N} (h : X.IsStd) : X.IsReachable := ⟨X, h, .refl X⟩
/-- Reachability is preserved forward along any path. -/
theorem IsReachable.of_path {X Y : Process N} (hX : X.IsReachable) (hp : Path X Y) :
    Y.IsReachable := let ⟨S, hS, hpS⟩ := hX; ⟨S, hS, hpS.trans hp⟩
/-- Reachability is preserved along a single combined transition. -/
theorem IsReachable.of_step {X Y : Process N} {θ : ProofLabel N}
    (hX : X.IsReachable) (hs : Step X θ Y) : Y.IsReachable := hX.of_path hs.toPath
/-- Reachability is preserved backward along any path. -/
theorem IsReachable.of_path_rev {X Y : Process N} (hY : Y.IsReachable) (hp : Path X Y) :
    X.IsReachable := hY.of_path hp.symm
/-- A process is reachable if and only if there is a path from `X.toStd` to `X`. -/
theorem isReachable_iff_path_toStd {X : Process N} : X.IsReachable ↔ Path X.toStd X :=
  ⟨fun ⟨_, hS, hp⟩ ↦ eq_toStd_of_isStd_of_path hS hp ▸ hp, fun hp ↦ ⟨X.toStd, isStd_toStd X, hp⟩⟩
/-- Every reachable process admits a path from its canonical origin `X.toStd`. -/
theorem IsReachable.path_toStd {X : Process N} (h : X.IsReachable) : Path X.toStd X :=
  isReachable_iff_path_toStd.mp h

end Process

/-- Two reachable processes are joined by a path if and only if they have the same `toStd`. -/
theorem path_iff_toStd_eq {X Y : Process N} (hX : X.IsReachable) (hY : Y.IsReachable) :
    Path X Y ↔ X.toStd = Y.toStd :=
  ⟨Path.toStd_eq, fun heq ↦ hX.path_toStd.symm.trans (heq ▸ hY.path_toStd)⟩

/-- Two bundled transitions `t₁` and `t₂` are connected when `Path t₁.tgt t₂.src` holds. -/
def Transition.Connected (t₁ t₂ : Transition N) : Prop := Path t₁.tgt t₂.src

namespace Transition

/-- Unfolding characterization of `Transition.Connected`. -/
theorem connected_def (t₁ t₂ : Transition N) : t₁.Connected t₂ ↔ Path t₁.tgt t₂.src := Iff.rfl
/-- Two bundled transitions are connected if and only if their sources are joined by a path. -/
theorem connected_iff_path_src_src (t₁ t₂ : Transition N) :
    t₁.Connected t₂ ↔ Path t₁.src t₂.src :=
  ⟨fun h ↦ t₁.toStep.toPath.trans h, fun h ↦ t₁.toStep.symm.toPath.trans h⟩
/-- Two transitions are connected iff `t₁.src` reaches `t₂.tgt`. -/
theorem connected_iff_path_src_tgt (t₁ t₂ : Transition N) :
    t₁.Connected t₂ ↔ Path t₁.src t₂.tgt :=
  (connected_iff_path_src_src t₁ t₂).trans
    ⟨(·.trans t₂.toStep.toPath), (·.trans t₂.toStep.symm.toPath)⟩
/-- Two bundled transitions are connected if and only if their targets are joined by a path. -/
theorem connected_iff_path_tgt_tgt (t₁ t₂ : Transition N) :
    t₁.Connected t₂ ↔ Path t₁.tgt t₂.tgt :=
  ⟨(·.trans t₂.toStep.toPath), (·.trans t₂.toStep.symm.toPath)⟩
/-- Connectivity of bundled transitions is symmetric. -/
theorem Connected.symm {t₁ t₂ : Transition N} (h : t₁.Connected t₂) : t₂.Connected t₁ :=
  (connected_iff_path_src_src t₂ t₁).mpr ((connected_iff_path_src_src t₁ t₂).mp h).symm
/-- Symmetry equivalence for `Transition.Connected`. -/
theorem connected_comm {t₁ t₂ : Transition N} : t₁.Connected t₂ ↔ t₂.Connected t₁ :=
  ⟨Connected.symm, Connected.symm⟩
/-- Connected transitions share the same source key erasure (`toStd`). -/
theorem Connected.toStd_eq {t₁ t₂ : Transition N} (h : t₁.Connected t₂) :
    t₁.src.toStd = t₂.src.toStd := ((connected_iff_path_src_src t₁ t₂).mp h).toStd_eq

end Transition

/-- Unbundled predicate asserting that `Step X₁ θ₁ X₁'` and `Step X₂ θ₂ X₂'` satisfy
`Path X₁' X₂`. -/
def StepConnected (X₁ : Process N) (θ₁ : ProofLabel N) (X₁' : Process N)
    (X₂ : Process N) (θ₂ : ProofLabel N) (X₂' : Process N) : Prop :=
  Step X₁ θ₁ X₁' ∧ Step X₂ θ₂ X₂' ∧ Path X₁' X₂

/-- Unfolding characterization of `StepConnected`. -/
theorem stepConnected_def (X₁ : Process N) (θ₁ : ProofLabel N) (X₁' : Process N)
    (X₂ : Process N) (θ₂ : ProofLabel N) (X₂' : Process N) :
    StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂' ↔ Step X₁ θ₁ X₁' ∧ Step X₂ θ₂ X₂' ∧ Path X₁' X₂ := Iff.rfl
section
variable {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N}
/-- Symmetry of the unbundled `StepConnected` relation. -/
theorem StepConnected.symm (h : StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂') :
    StepConnected X₂ θ₂ X₂' X₁ θ₁ X₁' :=
  ⟨h.2.1, h.1, h.2.1.symm.toPath.trans (h.2.2.symm.trans h.1.symm.toPath)⟩
/-- Symmetry equivalence for `StepConnected`. -/
theorem stepConnected_comm :
    StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂' ↔ StepConnected X₂ θ₂ X₂' X₁ θ₁ X₁' :=
  ⟨StepConnected.symm, StepConnected.symm⟩
/-- Extracts a path between the source processes of two `StepConnected` transitions. -/
theorem StepConnected.path_src_src (h : StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂') : Path X₁ X₂ :=
  h.1.toPath.trans h.2.2
/-- Two `StepConnected` transitions share the same source key erasure (`toStd`). -/
theorem StepConnected.toStd_eq (h : StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂') : X₁.toStd = X₂.toStd :=
  h.path_src_src.toStd_eq
end
/-- Unpacks a `Transition.Connected` witness into `StepConnected`. -/
theorem Transition.Connected.stepConnected {t₁ t₂ : Transition N} (h : t₁.Connected t₂) :
    StepConnected t₁.src t₁.label t₁.tgt t₂.src t₂.label t₂.tgt := ⟨t₁.toStep, t₂.toStep, h⟩
/-- Relates unbundled `StepConnected` to the existence of bundled connected transitions. -/
theorem stepConnected_iff_exists_transition {X₁ X₁' X₂ X₂' : Process N} {θ₁ θ₂ : ProofLabel N} :
    StepConnected X₁ θ₁ X₁' X₂ θ₂ X₂' ↔
      ∃ t₁ t₂ : Transition N, t₁.src = X₁ ∧ t₁.label = θ₁ ∧ t₁.tgt = X₁' ∧
        t₂.src = X₂ ∧ t₂.label = θ₂ ∧ t₂.tgt = X₂' ∧ t₁.Connected t₂ := by
  refine ⟨fun ⟨hs₁, hs₂, hp⟩ ↦ ?_, fun ⟨t₁, t₂, h⟩ ↦ ?_⟩
  · obtain ⟨t₁, rfl, rfl, rfl⟩ := hs₁.exists_transition
    obtain ⟨t₂, rfl, rfl, rfl⟩ := hs₂.exists_transition
    exact ⟨t₁, t₂, rfl, rfl, rfl, rfl, rfl, rfl, hp⟩
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc⟩; exact hc.stepConnected

/-! ### 4. Structural Step, Path, and Reachability Decomposition -/

/-- No combined transition has the inactive process `nil` as its source. -/
theorem Step.of_nil_left {θ : ProofLabel N} {Y : Process N}
    (h : Step (.nil : Process N) θ Y) : False := not_step_nil θ Y h
/-- Any path starting at `nil` must end at `nil`. -/
theorem Path.of_nil_left {Y : Process N} (h : Path (.nil : Process N) Y) : Y = .nil := by
  cases h with | refl => rfl | cons hs _ => exact absurd hs (not_step_nil _ _)
/-- Any path ending at `nil` must start at `nil`. -/
theorem Path.of_nil_right {X : Process N} (h : Path X .nil) : X = .nil := Path.of_nil_left h.symm
/-- A path starting from `nil` holds if and only if its target is `nil`. -/
@[simp] theorem path_nil_left_iff {Y : Process N} : Path (.nil : Process N) Y ↔ Y = .nil :=
  ⟨Path.of_nil_left, (· ▸ .refl .nil)⟩
/-- A path ending at `nil` holds if and only if its source is `nil`. -/
@[simp] theorem path_nil_right_iff {X : Process N} : Path X (.nil : Process N) ↔ X = .nil :=
  ⟨Path.of_nil_right, (· ▸ .refl .nil)⟩

/-- Inversion lemma for a combined step out of a standard prefix `pref α X`. -/
theorem Step.of_pref_left {α : Label N} {X Y : Process N} {θ : ProofLabel N}
    (h : Step (.pref α X) θ Y) : ∃ k : Key, θ = .base α k ∧ Y = .kpref α k X ∧ X.IsStd := by
  rcases h with hf | hb
  · generalize hsrc : Process.pref α X = S at hf
    cases hf with
    | pref hstd => obtain ⟨rfl, rfl⟩ := Process.pref.inj hsrc; exact ⟨_, rfl, rfl, hstd⟩
    | _ => simp at hsrc
  · generalize hsrc : Process.pref α X = S at hb
    cases hb <;> simp at hsrc

/-- Inversion lemma for a combined step out of a keyed prefix `kpref α k X`. -/
theorem Step.of_kpref_left {α : Label N} {k : Key} {X Y : Process N} {θ : ProofLabel N}
    (h : Step (.kpref α k X) θ Y) :
      (θ = .base α k ∧ Y = .pref α X ∧ X.IsStd) ∨
        (∃ X' : Process N, Y = .kpref α k X' ∧ Step X θ X' ∧ θ.key ≠ k) := by
  rcases h with hf | hb
  · generalize hsrc : Process.kpref α k X = S at hf
    cases hf with
    | kpref hf' hk =>
      obtain ⟨rfl, rfl, rfl⟩ := Process.kpref.inj hsrc
      exact Or.inr ⟨_, rfl, .fwd hf', hk⟩
    | _ => simp at hsrc
  · generalize hsrc : Process.kpref α k X = S at hb
    cases hb with
    | pref hstd =>
      obtain ⟨rfl, rfl, rfl⟩ := Process.kpref.inj hsrc
      exact Or.inl ⟨rfl, rfl, hstd⟩
    | kpref hb' hk =>
      obtain ⟨rfl, rfl, rfl⟩ := Process.kpref.inj hsrc
      exact Or.inr ⟨_, rfl, .bwd hb', hk⟩
    | _ => simp at hsrc

/-- Inversion lemma for a combined step out of a sum `sum X Y`. -/
theorem Step.of_sum_left {X Y Z : Process N} {θ : ProofLabel N} (h : Step (.sum X Y) θ Z) :
    (∃ θ' X', θ = .sumL θ' ∧ Z = .sum X' Y ∧ Step X θ' X' ∧ Y.IsStd) ∨
    (∃ θ' Y', θ = .sumR θ' ∧ Z = .sum X Y' ∧ Step Y θ' Y' ∧ X.IsStd) := by
  rcases h with hf | hb
  · generalize hsrc : Process.sum X Y = S at hf
    cases hf with
    | sumL hf' hY =>
      obtain ⟨rfl, rfl⟩ := Process.sum.inj hsrc
      exact Or.inl ⟨_, _, rfl, rfl, .fwd hf', hY⟩
    | sumR hf' hX =>
      obtain ⟨rfl, rfl⟩ := Process.sum.inj hsrc
      exact Or.inr ⟨_, _, rfl, rfl, .fwd hf', hX⟩
    | _ => simp at hsrc
  · generalize hsrc : Process.sum X Y = S at hb
    cases hb with
    | sumL hb' hY =>
      obtain ⟨rfl, rfl⟩ := Process.sum.inj hsrc
      exact Or.inl ⟨_, _, rfl, rfl, .bwd hb', hY⟩
    | sumR hb' hX =>
      obtain ⟨rfl, rfl⟩ := Process.sum.inj hsrc
      exact Or.inr ⟨_, _, rfl, rfl, .bwd hb', hX⟩
    | _ => simp at hsrc

/-- Inversion lemma for a combined step out of a parallel composition `par X Y`. -/
theorem Step.of_par_left {X Y Z : Process N} {θ : ProofLabel N} (h : Step (.par X Y) θ Z) :
    (∃ θ' X', θ = .parL θ' ∧ Z = .par X' Y ∧ Step X θ' X' ∧ θ'.key ∉ Y.keys) ∨
    (∃ θ' Y', θ = .parR θ' ∧ Z = .par X Y' ∧ Step Y θ' Y' ∧ θ'.key ∉ X.keys) ∨
    (∃ θ₁ θ₂ X' Y', θ = .sync θ₁ θ₂ ∧ Z = .par X' Y' ∧
      ((FStep X θ₁ X' ∧ FStep Y θ₂ Y') ∨ (BStep X θ₁ X' ∧ BStep Y θ₂ Y')) ∧
      θ₁.label.IsCompl θ₂.label ∧ θ₁.key = θ₂.key) := by
  rcases h with hf | hb
  · generalize hsrc : Process.par X Y = S at hf
    cases hf with
    | parL hf' hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inl ⟨_, _, rfl, rfl, .fwd hf', hk⟩
    | parR hf' hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inr (Or.inl ⟨_, _, rfl, rfl, .fwd hf', hk⟩)
    | syn hf₁ hf₂ hc hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inl ⟨hf₁, hf₂⟩, hc, hk⟩)
    | _ => simp at hsrc
  · generalize hsrc : Process.par X Y = S at hb
    cases hb with
    | parL hb' hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inl ⟨_, _, rfl, rfl, .bwd hb', hk⟩
    | parR hb' hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inr (Or.inl ⟨_, _, rfl, rfl, .bwd hb', hk⟩)
    | syn hb₁ hb₂ hc hk =>
      obtain ⟨rfl, rfl⟩ := Process.par.inj hsrc
      exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, Or.inr ⟨hb₁, hb₂⟩, hc, hk⟩)
    | _ => simp at hsrc

/-- Inversion lemma for a combined step out of a restriction `nu a X` modulo
$\alpha$-equivalence. -/
theorem Step.of_nu_left {a : N} {X Y : Process N} {θ : ProofLabel N} (h : Step (.nu a X) θ Y) :
    ∃ (b : N) (U U' : Process N),
      Process.nu a X = Process.nu b U ∧ Y = .nu b U' ∧ Step U θ U' ∧ ¬ θ.label.hasName b := by
  rcases h with hf | hb
  · obtain ⟨S, hsrc, hf⟩ : ∃ S, Process.nu a X = S ∧ FStep S θ Y := ⟨_, rfl, hf⟩
    cases hf with
    | nu hf' hnb => exact ⟨_, _, _, hsrc, rfl, .fwd hf', hnb⟩
    | _ => simp at hsrc
  · obtain ⟨S, hsrc, hb⟩ : ∃ S, Process.nu a X = S ∧ BStep S θ Y := ⟨_, rfl, hb⟩
    cases hb with
    | nu hb' hnb => exact ⟨_, _, _, hsrc, rfl, .bwd hb', hnb⟩
    | _ => simp at hsrc

/-- Inversion lemma for a combined step out of `nu a X`, transported back to binder `a` by
swapping channel names in the proof label and target body. -/
theorem Step.of_nu_left_swap [DecidableEq N] {a : N} {X Y : Process N} {θ : ProofLabel N}
    (h : Step (.nu a X) θ Y) :
    ∃ (b : N) (Y' : Process N),
      Y = .nu a Y' ∧ Step X (θ.swap b a) Y' ∧ ¬ θ.label.hasName b := by
  obtain ⟨b, U, U', hnu, rfl, hs, hnb⟩ := Step.of_nu_left h
  by_cases hba : b = a
  · subst hba
    rw [Process.nu_eq_self_iff] at hnu
    subst hnu
    exact ⟨b, U', rfl, by simpa using hs, hnb⟩
  · have hnaU : ¬ U.IsFree a := Process.not_isFree_of_nu_eq hba hnu.symm
    have hnaU' : ¬ U'.IsFree a := by rwa [← hs.isFree_iff a]
    have hUX : U.swap b a = X := Process.nu_eq_nu_swap hnu.symm
    exact ⟨b, U'.swap b a, Process.nu_alpha (Or.inl hnaU'), hUX ▸ hs.swap b a, hnb⟩

/-- Structural decomposition of any path starting at a standard prefix `pref α X`. -/
theorem Path.of_pref_left {α : Label N} {X Y : Process N} (h : Path (.pref α X) Y) :
    (∃ X' : Process N, Y = .pref α X' ∧ Path X X') ∨
      (∃ k : Key, ∃ X' : Process N, Y = .kpref α k X' ∧ Path X X') := by
  induction h using Path.induction_right with
  | refl => exact Or.inl ⟨X, rfl, .refl X⟩
  | snoc _ hs ih =>
    rcases ih with ⟨X', rfl, hp⟩ | ⟨k, X', rfl, hp⟩
    · obtain ⟨k, _, rfl, _⟩ := Step.of_pref_left hs; exact Or.inr ⟨k, X', rfl, hp⟩
    · rcases Step.of_kpref_left hs with ⟨_, rfl, _⟩ | ⟨X'', rfl, hs', _⟩
      · exact Or.inl ⟨X', rfl, hp⟩
      · exact Or.inr ⟨k, X'', rfl, hp.snoc hs'⟩

/-- Structural decomposition of a path starting at `pref α S` with `S` standard. -/
theorem Path.of_pref_isStd {α : Label N} {S Y : Process N} (hS : S.IsStd)
    (h : Path (.pref α S) Y) :
    Y = .pref α S ∨ ∃ k : Key, ∃ Y' : Process N, Y = .kpref α k Y' ∧ Path S Y' ∧ k ∉ Y'.keys := by
  induction h using Path.induction_right with
  | refl => exact Or.inl rfl
  | snoc _ hs ih =>
    rcases ih with rfl | ⟨k, Y', rfl, hpY', hk⟩
    · obtain ⟨k, _, rfl, _⟩ := Step.of_pref_left hs
      exact Or.inr ⟨k, S, rfl, .refl S, hS.not_mem_keys k⟩
    · rcases Step.of_kpref_left hs with ⟨_, rfl, hY'std⟩ | ⟨Y'', rfl, hs', hne⟩
      · rw [Process.origin_unique hS hpY' hY'std (.refl Y')]; exact Or.inl rfl
      · refine Or.inr ⟨k, Y'', rfl, hpY'.snoc hs', ?_⟩
        rwa [← hs'.mem_keys_iff_of_ne hne.symm]

/-- Structural decomposition of any path starting at a keyed prefix `kpref α k X`. -/
theorem Path.of_kpref_left {α : Label N} {k : Key} {X Y : Process N}
    (h : Path (.kpref α k X) Y) :
    (∃ X' : Process N, Y = .pref α X' ∧ Path X X' ∧ X'.IsStd) ∨
      (∃ k' : Key, ∃ X' : Process N, Y = .kpref α k' X' ∧ Path X X') := by
  induction h using Path.induction_right with
  | refl => exact Or.inr ⟨k, X, rfl, .refl X⟩
  | snoc _ hs ih =>
    rcases ih with ⟨X', rfl, hpX', _⟩ | ⟨k', X', rfl, hpX'⟩
    · obtain ⟨k', _, rfl, _⟩ := Step.of_pref_left hs; exact Or.inr ⟨k', X', rfl, hpX'⟩
    · rcases Step.of_kpref_left hs with ⟨_, rfl, hX'std⟩ | ⟨X'', rfl, hs', _⟩
      · exact Or.inl ⟨X', rfl, hpX', hX'std⟩
      · exact Or.inr ⟨k', X'', rfl, hpX'.snoc hs'⟩

/-- Structural decomposition of any path starting at a sum `sum X₁ X₂`. -/
theorem Path.of_sum_left {X₁ X₂ Y : Process N} (h : Path (.sum X₁ X₂) Y) :
    ∃ Y₁ Y₂ : Process N, Y = .sum Y₁ Y₂ ∧ Path X₁ Y₁ ∧ Path X₂ Y₂ := by
  induction h using Path.induction_right with
  | refl => exact ⟨X₁, X₂, rfl, .refl X₁, .refl X₂⟩
  | snoc _ hs ih =>
    obtain ⟨Y₁, Y₂, rfl, hp₁, hp₂⟩ := ih
    rcases Step.of_sum_left hs with ⟨_, Y₁', _, rfl, hs₁, _⟩ | ⟨_, Y₂', _, rfl, hs₂, _⟩
    · exact ⟨Y₁', Y₂, rfl, hp₁.snoc hs₁, hp₂⟩
    · exact ⟨Y₁, Y₂', rfl, hp₁, hp₂.snoc hs₂⟩

/-- From a standard sum `sum S₁ S₂`, every reachable state keeps one branch untouched. -/
theorem Path.of_sum_isStd {S₁ S₂ Y : Process N} (h₁ : S₁.IsStd) (h₂ : S₂.IsStd)
    (h : Path (.sum S₁ S₂) Y) :
    (∃ Y₁ : Process N, Y = .sum Y₁ S₂ ∧ Path S₁ Y₁) ∨
      (∃ Y₂ : Process N, Y = .sum S₁ Y₂ ∧ Path S₂ Y₂) := by
  induction h using Path.induction_right with
  | refl => exact Or.inl ⟨S₁, rfl, .refl S₁⟩
  | snoc _ hs ih =>
    rcases ih with ⟨Y₁, rfl, hp₁⟩ | ⟨Y₂, rfl, hp₂⟩
    · rcases Step.of_sum_left hs with ⟨_, Y₁', _, rfl, hs₁, _⟩ | ⟨_, Y₂', _, rfl, hs₂, hY₁⟩
      · exact Or.inl ⟨Y₁', rfl, hp₁.snoc hs₁⟩
      · rw [Process.origin_unique h₁ hp₁ hY₁ (.refl Y₁)]; exact Or.inr ⟨Y₂', rfl, hs₂.toPath⟩
    · rcases Step.of_sum_left hs with ⟨_, Y₁', _, rfl, hs₁, hY₂⟩ | ⟨_, Y₂', _, rfl, hs₂, _⟩
      · rw [Process.origin_unique h₂ hp₂ hY₂ (.refl Y₂)]; exact Or.inl ⟨Y₁', rfl, hs₁.toPath⟩
      · exact Or.inr ⟨Y₂', rfl, hp₂.snoc hs₂⟩

/-- Structural decomposition of any path starting at a parallel composition `par X₁ X₂`. -/
theorem Path.of_par_left {X₁ X₂ Y : Process N} (h : Path (.par X₁ X₂) Y) :
    ∃ Y₁ Y₂ : Process N, Y = .par Y₁ Y₂ ∧ Path X₁ Y₁ ∧ Path X₂ Y₂ := by
  induction h using Path.induction_right with
  | refl => exact ⟨X₁, X₂, rfl, .refl X₁, .refl X₂⟩
  | snoc _ hs ih =>
    obtain ⟨Y₁, Y₂, rfl, hp₁, hp₂⟩ := ih
    rcases Step.of_par_left hs with
      ⟨_, Y₁', _, rfl, hs₁, _⟩ | ⟨_, Y₂', _, rfl, hs₂, _⟩ |
      ⟨_, _, Y₁', Y₂', _, rfl, (⟨hf₁, hf₂⟩ | ⟨hb₁, hb₂⟩), _, _⟩
    · exact ⟨Y₁', Y₂, rfl, hp₁.snoc hs₁, hp₂⟩
    · exact ⟨Y₁, Y₂', rfl, hp₁, hp₂.snoc hs₂⟩
    · exact ⟨Y₁', Y₂', rfl, hp₁.snoc (.fwd hf₁), hp₂.snoc (.fwd hf₂)⟩
    · exact ⟨Y₁', Y₂', rfl, hp₁.snoc (.bwd hb₁), hp₂.snoc (.bwd hb₂)⟩

/-- Structural decomposition of any path starting at a channel restriction `nu a X`. -/
theorem Path.of_nu_left {a : N} {X Y : Process N} (h : Path (.nu a X) Y) :
    ∃ Y' : Process N, Y = .nu a Y' ∧ Path X Y' := by
  classical
  induction h using Path.induction_right with
  | refl => exact ⟨X, rfl, .refl X⟩
  | snoc _ hs ih =>
    obtain ⟨Y', rfl, hp⟩ := ih
    obtain ⟨_, Y'', rfl, hs', _⟩ := Step.of_nu_left_swap hs
    exact ⟨Y'', rfl, hp.snoc hs'⟩

/-- Lifts a combined step inside a keyed prefix when the label key differs from `k`. -/
theorem Step.kpref_of_ne {α : Label N} {k : Key} {X X' : Process N} {θ : ProofLabel N}
    (hk : θ.key ≠ k) (h : Step X θ X') : Step (.kpref α k X) θ (.kpref α k X') := by
  cases h with | fwd h => exact .fwd (.kpref h hk) | bwd h => exact .bwd (.kpref h hk)
/-- Lifts a combined step into the left branch of a sum when the right summand is standard. -/
theorem Step.sumL_of_isStd {X X' Y : Process N} {θ : ProofLabel N} (hY : Y.IsStd)
    (h : Step X θ X') : Step (.sum X Y) (.sumL θ) (.sum X' Y) := by
  cases h with | fwd h => exact .fwd (.sumL h hY) | bwd h => exact .bwd (.sumL h hY)
/-- Lifts a combined step into the right branch of a sum when the left summand is standard. -/
theorem Step.sumR_of_isStd {X Y Y' : Process N} {θ : ProofLabel N} (hX : X.IsStd)
    (h : Step Y θ Y') : Step (.sum X Y) (.sumR θ) (.sum X Y') := by
  cases h with | fwd h => exact .fwd (.sumR h hX) | bwd h => exact .bwd (.sumR h hX)
/-- Lifts a path into the left branch of a sum when the right summand is standard. -/
theorem Path.sumL_of_isStd {X X' Y : Process N} (hY : Y.IsStd) (h : Path X X') :
    Path (.sum X Y) (.sum X' Y) := by
  induction h with | refl => exact .refl _ | cons s _ ih => exact .cons (s.sumL_of_isStd hY) ih
/-- Lifts a path into the right branch of a sum when the left summand is standard. -/
theorem Path.sumR_of_isStd {X Y Y' : Process N} (hX : X.IsStd) (h : Path Y Y') :
    Path (.sum X Y) (.sum X Y') := by
  induction h with | refl => exact .refl _ | cons s _ ih => exact .cons (s.sumR_of_isStd hX) ih
/-- Lifts a step into the left component of a parallel composition avoiding `Y.keys`. -/
theorem Step.parL_of_not_mem {X X' Y : Process N} {θ : ProofLabel N} (hk : θ.key ∉ Y.keys)
    (h : Step X θ X') : Step (.par X Y) (.parL θ) (.par X' Y) := by
  cases h with | fwd h => exact .fwd (.parL h hk) | bwd h => exact .bwd (.parL h hk)
/-- Lifts a step into the right component of a parallel composition avoiding `X.keys`. -/
theorem Step.parR_of_not_mem {X Y Y' : Process N} {θ : ProofLabel N} (hk : θ.key ∉ X.keys)
    (h : Step Y θ Y') : Step (.par X Y) (.parR θ) (.par X Y') := by
  cases h with | fwd h => exact .fwd (.parR h hk) | bwd h => exact .bwd (.parR h hk)
/-- Lifts a step into the left parallel component when the right component is standard. -/
theorem Step.parL_of_isStd {X X' Y : Process N} {θ : ProofLabel N} (hY : Y.IsStd)
    (h : Step X θ X') : Step (.par X Y) (.parL θ) (.par X' Y) :=
  h.parL_of_not_mem (hY.not_mem_keys θ.key)
/-- Lifts a step into the right parallel component when the left component is standard. -/
theorem Step.parR_of_isStd {X Y Y' : Process N} {θ : ProofLabel N} (hX : X.IsStd)
    (h : Step Y θ Y') : Step (.par X Y) (.parR θ) (.par X Y') :=
  h.parR_of_not_mem (hX.not_mem_keys θ.key)
/-- Lifts a path into the left parallel component when the right component is standard. -/
theorem Path.parL_of_isStd {X X' Y : Process N} (hY : Y.IsStd) (h : Path X X') :
    Path (.par X Y) (.par X' Y) := by
  induction h with | refl => exact .refl _ | cons s _ ih => exact .cons (s.parL_of_isStd hY) ih
/-- Lifts a path into the right parallel component when the left component is standard. -/
theorem Path.parR_of_isStd {X Y Y' : Process N} (hX : X.IsStd) (h : Path Y Y') :
    Path (.par X Y) (.par X Y') := by
  induction h with | refl => exact .refl _ | cons s _ ih => exact .cons (s.parR_of_isStd hX) ih
/-- Lifts a combined step under a channel restriction `nu a` when `θ` does not reference `a`. -/
theorem Step.nu_of_not_hasName {a : N} {X X' : Process N} {θ : ProofLabel N}
    (hna : ¬ θ.label.hasName a) (h : Step X θ X') : Step (.nu a X) θ (.nu a X') := by
  cases h with | fwd h => exact .fwd (.nu h hna) | bwd h => exact .bwd (.nu h hna)

namespace Process

/-- If a standard-prefix process `pref α X` is reachable, then `X` is standard. -/
theorem IsReachable.isStd_of_pref {α : Label N} {X : Process N}
    (h : (pref α X).IsReachable) : X.IsStd := by
  rcases Path.of_pref_isStd (isStd_toStd X) (toStd_pref α X ▸ h.path_toStd) with
    heq | ⟨_, _, hne, _⟩
  · exact (pref.inj heq).2 ▸ isStd_toStd X
  · simp at hne
/-- If a standard-prefix process `pref α X` is reachable, then `X` is reachable. -/
theorem IsReachable.of_pref {α : Label N} {X : Process N} (h : (pref α X).IsReachable) :
    X.IsReachable := h.isStd_of_pref.isReachable
private theorem isReachable_kpref_aux {α : Label N} {k : Key} {X : Process N}
    (h : (kpref α k X).IsReachable) : Path X.toStd X ∧ k ∉ X.keys := by
  rcases Path.of_pref_isStd (isStd_toStd X) (toStd_kpref α k X ▸ h.path_toStd) with
    hne | ⟨_, _, heq, hpX, hk⟩
  · simp at hne
  · obtain ⟨_, h1, h2⟩ := kpref.inj heq; exact ⟨h2 ▸ hpX, h1 ▸ h2 ▸ hk⟩
/-- If a keyed-prefix process `kpref α k X` is reachable, then `X` is reachable. -/
theorem IsReachable.of_kpref {α : Label N} {k : Key} {X : Process N}
    (h : (kpref α k X).IsReachable) : X.IsReachable :=
  isReachable_iff_path_toStd.mpr (isReachable_kpref_aux h).1
/-- If `kpref α k X` is reachable, then `k` does not occur in `X.keys`. -/
theorem IsReachable.not_mem_keys_kpref {α : Label N} {k : Key} {X : Process N}
    (h : (kpref α k X).IsReachable) : k ∉ X.keys := (isReachable_kpref_aux h).2
/-- If a sum process `sum X Y` is reachable, then `X` is reachable. -/
theorem IsReachable.of_sum_left {X Y : Process N} (h : (sum X Y).IsReachable) : X.IsReachable :=
  let ⟨_, _, heq, hpX, _⟩ := Path.of_sum_left (toStd_sum X Y ▸ h.path_toStd)
  isReachable_iff_path_toStd.mpr ((sum.inj heq).1 ▸ hpX)
/-- If a sum process `sum X Y` is reachable, then `Y` is reachable. -/
theorem IsReachable.of_sum_right {X Y : Process N} (h : (sum X Y).IsReachable) : Y.IsReachable :=
  let ⟨_, _, heq, _, hpY⟩ := Path.of_sum_left (toStd_sum X Y ▸ h.path_toStd)
  isReachable_iff_path_toStd.mpr ((sum.inj heq).2 ▸ hpY)
/-- If a parallel composition `par X Y` is reachable, then `X` is reachable. -/
theorem IsReachable.of_par_left {X Y : Process N} (h : (par X Y).IsReachable) : X.IsReachable :=
  let ⟨_, _, heq, hpX, _⟩ := Path.of_par_left (toStd_par X Y ▸ h.path_toStd)
  isReachable_iff_path_toStd.mpr ((par.inj heq).1 ▸ hpX)
/-- If a parallel composition `par X Y` is reachable, then `Y` is reachable. -/
theorem IsReachable.of_par_right {X Y : Process N} (h : (par X Y).IsReachable) : Y.IsReachable :=
  let ⟨_, _, heq, _, hpY⟩ := Path.of_par_left (toStd_par X Y ▸ h.path_toStd)
  isReachable_iff_path_toStd.mpr ((par.inj heq).2 ▸ hpY)
/-- If a restricted process `nu a X` is reachable, then `X` is reachable. -/
theorem IsReachable.of_nu {a : N} {X : Process N} (h : (nu a X).IsReachable) : X.IsReachable :=
  let ⟨_, heq, hpX⟩ := Path.of_nu_left (toStd_nu a X ▸ h.path_toStd)
  isReachable_iff_path_toStd.mpr ((nu_eq_self_iff.mp heq) ▸ hpX)

/-! ### 5. Realisation of Valid Proof Labels -/

/-- `X` realises `θ` if some state reachable from `X` can perform a `θ`-labelled step. -/
def Realises (X : Process N) (θ : ProofLabel N) : Prop :=
  ∃ X₁ X₂ : Process N, Path X X₁ ∧ Step X₁ θ X₂
/-- `X` strongly realises `θ` if `X` is standard and directly steps forward by `θ`. -/
def StronglyRealises (X : Process N) (θ : ProofLabel N) : Prop :=
  X.IsStd ∧ ∃ X' : Process N, FStep X θ X'
section
variable {X : Process N} {θ : ProofLabel N}
/-- Strong realisation implies realisation. -/
theorem StronglyRealises.realises (h : X.StronglyRealises θ) : X.Realises θ :=
  let ⟨_, X', hf⟩ := h; ⟨X, X', .refl X, .fwd hf⟩
/-- Any proof label realised by a process must be valid. -/
theorem Realises.isValid (h : X.Realises θ) : θ.IsValid := let ⟨_, _, _, hs⟩ := h; hs.isValid
end

end Process

namespace ProofLabel

/-- Canonical standard process realizing a valid proof label `θ`. -/
def realizer : ProofLabel N → Process N
  | .base α _ => .pref α .nil
  | .sumL θ => .sum θ.realizer .nil
  | .sumR θ => .sum .nil θ.realizer
  | .parL θ => .par θ.realizer .nil
  | .parR θ => .par .nil θ.realizer
  | .sync θ₁ θ₂ => .par θ₁.realizer θ₂.realizer

/-- Canonical realizer of `base α k` is `pref α nil`. -/
@[simp] theorem realizer_base (α : Label N) (k : Key) : (base α k).realizer = .pref α .nil := rfl
/-- Canonical realizer of `sumL θ` is `sum θ.realizer nil`. -/
@[simp] theorem realizer_sumL (θ : ProofLabel N) : (sumL θ).realizer = .sum θ.realizer .nil := rfl
/-- Canonical realizer of `sumR θ` is `sum nil θ.realizer`. -/
@[simp] theorem realizer_sumR (θ : ProofLabel N) : (sumR θ).realizer = .sum .nil θ.realizer := rfl
/-- Canonical realizer of `parL θ` is `par θ.realizer nil`. -/
@[simp] theorem realizer_parL (θ : ProofLabel N) : (parL θ).realizer = .par θ.realizer .nil := rfl
/-- Canonical realizer of `parR θ` is `par nil θ.realizer`. -/
@[simp] theorem realizer_parR (θ : ProofLabel N) : (parR θ).realizer = .par .nil θ.realizer := rfl
/-- Canonical realizer of `sync θ₁ θ₂` is `par θ₁.realizer θ₂.realizer`. -/
@[simp] theorem realizer_sync (θ₁ θ₂ : ProofLabel N) :
    (sync θ₁ θ₂).realizer = .par θ₁.realizer θ₂.realizer := rfl
/-- The canonical realizer of every proof label is standard. -/
@[simp] theorem isStd_realizer (θ : ProofLabel N) : θ.realizer.IsStd := by
  induction θ <;> simp [*]

/-- The canonical realizer of a valid proof label strongly realises it. -/
theorem stronglyRealises_realizer {θ : ProofLabel N} (h : θ.IsValid) :
    θ.realizer.StronglyRealises θ := by
  refine ⟨θ.isStd_realizer, ?_⟩
  induction h with
  | base α k => exact ⟨.kpref α k .nil, .pref Process.isStd_nil⟩
  | sumL _ ih => obtain ⟨X', hf⟩ := ih; exact ⟨.sum X' .nil, .sumL hf Process.isStd_nil⟩
  | sumR _ ih => obtain ⟨Y', hf⟩ := ih; exact ⟨.sum .nil Y', .sumR hf Process.isStd_nil⟩
  | parL _ ih => obtain ⟨X', hf⟩ := ih; exact ⟨.par X' .nil, .parL hf (by simp)⟩
  | parR _ ih => obtain ⟨Y', hf⟩ := ih; exact ⟨.par .nil Y', .parR hf (by simp)⟩
  | sync _ _ hc hk ih₁ ih₂ =>
    obtain ⟨X₁', hf₁⟩ := ih₁; obtain ⟨X₂', hf₂⟩ := ih₂
    exact ⟨.par X₁' X₂', .syn hf₁ hf₂ hc hk⟩

/-- The canonical realizer of a valid proof label realises it. -/
theorem realises_realizer {θ : ProofLabel N} (h : θ.IsValid) : θ.realizer.Realises θ :=
  (stronglyRealises_realizer h).realises

end ProofLabel

section
variable {θ : ProofLabel N}
/-- Every valid proof label is realised by at least one process. -/
theorem exists_process_realises (h : θ.IsValid) : ∃ X : Process N, X.Realises θ :=
  ⟨θ.realizer, θ.realises_realizer h⟩
/-- Every valid proof label is strongly realised by at least one standard process. -/
theorem exists_process_stronglyRealises (h : θ.IsValid) : ∃ X : Process N, X.StronglyRealises θ :=
  ⟨θ.realizer, θ.stronglyRealises_realizer h⟩
/-- A proof label is realised by some process if and only if it is valid. -/
theorem exists_process_realises_iff : (∃ X : Process N, X.Realises θ) ↔ θ.IsValid :=
  ⟨fun ⟨_, h⟩ ↦ h.isValid, exists_process_realises⟩
/-- A proof label is strongly realised by some standard process if and only if it is valid. -/
theorem exists_process_stronglyRealises_iff :
    (∃ X : Process N, X.StronglyRealises θ) ↔ θ.IsValid :=
  ⟨fun ⟨_, h⟩ ↦ h.realises.isValid, exists_process_stronglyRealises⟩
end

/-- Every canonical proof label is realised by at least one process. -/
theorem CanonicalProofLabel.exists_process_realises (c : CanonicalProofLabel N) :
    ∃ X : Process N, X.Realises c.toProofLabel :=
  c.toProofLabel.realises_realizer c.isValid_toProofLabel |> fun h ↦ ⟨_, h⟩

/-- Every canonical proof label is strongly realised by at least one standard process. -/
theorem CanonicalProofLabel.exists_process_stronglyRealises (c : CanonicalProofLabel N) :
    ∃ X : Process N, X.StronglyRealises c.toProofLabel :=
  ⟨c.toProofLabel.realizer, c.toProofLabel.stronglyRealises_realizer c.isValid_toProofLabel⟩

/-! ### 6. Unreachable Counterexamples and Webpage Toggle Example -/

private theorem not_isReachable_of_deadlocked {X : Process N}
    (hnstd : ¬ X.IsStd) (hstep : ∀ θ : ProofLabel N, ∀ Y : Process N, ¬ Step X θ Y) :
    ¬ X.IsReachable := by
  rintro ⟨S, hS, hp⟩
  cases hp.symm with | refl => exact hnstd hS | cons hs _ => exact hstep _ _ hs

private theorem not_fstep_kpref_nil {α : Label N} {k : Key} {θ : ProofLabel N} {Y : Process N}
    (h : FStep (.kpref α k .nil) θ Y) : False := by
  generalize hsrc : Process.kpref α k .nil = S at h
  cases h with
  | kpref hf' _ =>
    obtain ⟨_, _, rfl⟩ := Process.kpref.inj hsrc
    exact not_fstep_nil _ _ hf'
  | _ => simp at hsrc

private theorem not_fstep_kpref_kpref_nil {α β : Label N} {k m : Key} {θ : ProofLabel N}
    {Y : Process N} (h : FStep (.kpref α k (.kpref β m .nil)) θ Y) : False := by
  generalize hsrc : Process.kpref α k (.kpref β m .nil) = S at h
  cases h with
  | kpref hf' _ =>
    obtain ⟨_, _, rfl⟩ := Process.kpref.inj hsrc
    exact not_fstep_kpref_nil hf'
  | _ => simp at hsrc

private theorem bstep_kpref_nil {α : Label N} {k : Key} {θ : ProofLabel N} {Y : Process N}
    (h : BStep (.kpref α k .nil) θ Y) : θ = .base α k ∧ Y = .pref α .nil := by
  generalize hsrc : Process.kpref α k .nil = S at h
  cases h with
  | pref => obtain ⟨rfl, rfl, rfl⟩ := Process.kpref.inj hsrc; exact ⟨rfl, rfl⟩
  | kpref h' _ =>
    obtain ⟨_, _, rfl⟩ := Process.kpref.inj hsrc
    exact absurd h' (not_bstep_nil _ _)
  | _ => simp at hsrc

private theorem step_kpref_nil {α : Label N} {k : Key} {θ : ProofLabel N} {Y : Process N}
    (h : Step (.kpref α k .nil) θ Y) : θ = .base α k ∧ Y = .pref α .nil := by
  cases h with
  | fwd hf => exact absurd hf (not_fstep_kpref_nil)
  | bwd hb => exact bstep_kpref_nil hb

private theorem bstep_kpref_kpref_nil {α β : Label N} {k m : Key} {θ : ProofLabel N}
    {Y : Process N} (h : BStep (.kpref α k (.kpref β m .nil)) θ Y) : θ = .base β m ∧ m ≠ k := by
  generalize hsrc : Process.kpref α k (.kpref β m .nil) = S at h
  cases h with
  | pref hstd =>
    obtain ⟨_, _, rfl⟩ := Process.kpref.inj hsrc
    exact absurd hstd (Process.isStd_kpref β m .nil)
  | kpref h' hk =>
    obtain ⟨_, rfl, rfl⟩ := Process.kpref.inj hsrc
    obtain ⟨rfl, _⟩ := bstep_kpref_nil h'
    exact ⟨rfl, by simpa using hk⟩
  | _ => simp at hsrc

private theorem step_kpref_kpref_nil {α β : Label N} {k m : Key} {θ : ProofLabel N}
    {Y : Process N} (h : Step (.kpref α k (.kpref β m .nil)) θ Y) : θ = .base β m ∧ m ≠ k := by
  rcases h with hf | hb
  · exact absurd hf not_fstep_kpref_kpref_nil
  · exact bstep_kpref_kpref_nil hb

/-- Duplicate keys along a sequential chain (`α[k].β[k].0`) yield an unreachable process. -/
theorem not_isReachable_dup_key (α β : Label N) (k : Key) :
    ¬ (Process.kpref α k (.kpref β k .nil)).IsReachable :=
  not_isReachable_of_deadlocked (by simp) fun _ _ hs ↦ (step_kpref_kpref_nil hs).2 rfl

/-- A key cycle across threads (`a[k].b[m] | bar(b)[m].bar(a)[k]` with `k ≠ m`) is unreachable. -/
theorem not_isReachable_deadlock (a b : N) (k m : Key) (hkm : k ≠ m) :
    ¬ (Process.par (.kpref (.inp a) k (.kpref (.inp b) m .nil))
      (.kpref (.out b) m (.kpref (.out a) k .nil))).IsReachable := by
  refine not_isReachable_of_deadlocked (by simp) (fun θ Y hs ↦ ?_)
  rcases Step.of_par_left hs with
    ⟨_, _, _, _, hsL, hkL⟩ | ⟨_, _, _, _, hsR, hkR⟩ |
    ⟨_, _, _, _, _, _, (⟨hf₁, _⟩ | ⟨hb₁, hb₂⟩), _, hk⟩
  · obtain ⟨rfl, _⟩ := step_kpref_kpref_nil hsL; exact hkL (by simp)
  · obtain ⟨rfl, _⟩ := step_kpref_kpref_nil hsR; exact hkR (by simp)
  · exact not_fstep_kpref_kpref_nil hf₁
  · obtain ⟨rfl, _⟩ := bstep_kpref_kpref_nil hb₁; obtain ⟨rfl, _⟩ := bstep_kpref_kpref_nil hb₂
    exact hkm hk.symm

/-- Non-complementary parallel actions with the same key (`a[k] | b[k]`) are unreachable. -/
theorem not_isReachable_par_same_key (a b : N) (k : Key) :
    ¬ (Process.par (.kpref (.inp a) k .nil) (.kpref (.inp b) k .nil)).IsReachable := by
  refine not_isReachable_of_deadlocked (by simp) (fun θ Y hs ↦ ?_)
  rcases Step.of_par_left hs with
    ⟨_, _, _, _, hsL, hkL⟩ | ⟨_, _, _, _, hsR, hkR⟩ |
    ⟨_, _, _, _, _, _, (⟨hf₁, _⟩ | ⟨hb₁, hb₂⟩), hc, _⟩
  · obtain ⟨rfl, _⟩ := step_kpref_nil hsL; exact hkL (by simp)
  · obtain ⟨rfl, _⟩ := step_kpref_nil hsR; exact hkR (by simp)
  · exact not_fstep_kpref_nil hf₁
  · obtain ⟨rfl, _⟩ := bstep_kpref_nil hb₁; obtain ⟨rfl, _⟩ := bstep_kpref_nil hb₂
    exact (Label.isCompl_inp_inp a b) hc

/-- Non-complementary parallel actions `a | b` cannot reach `a[k] | b[k]` with the same key. -/
theorem not_path_par_same_key (a b : N) (k : Key) :
    ¬ Path (.par (.pref (.inp a) .nil) (.pref (.inp b) .nil))
      (.par (.kpref (.inp a) k .nil) (.kpref (.inp b) k .nil)) :=
  fun hp ↦ not_isReachable_par_same_key a b k ⟨_, by simp, hp⟩

/-- Initial standard state of the two-button webpage example: `m | l`. -/
def exampleOneInit (m l : N) : Process N := .par (.pref (.inp m) .nil) (.pref (.inp l) .nil)
/-- State of the webpage example after toggling visual mode `m` with key `k`: `m[k] | l`. -/
def exampleOneToggled (m l : N) (k : Key) : Process N :=
  .par (.kpref (.inp m) k .nil) (.pref (.inp l) .nil)
section
variable (m l : N) (k : Key)
/-- The initial webpage state `exampleOneInit m l` is standard. -/
@[simp] theorem isStd_exampleOneInit : (exampleOneInit m l).IsStd := by simp [exampleOneInit]
/-- Forward transition toggling the visual mode in the webpage example with key `k`. -/
theorem fstep_exampleOne :
    FStep (exampleOneInit m l) (.parL (.base (.inp m) k)) (exampleOneToggled m l k) :=
  .parL (.pref Process.isStd_nil) (by simp)
/-- Backward transition reverting the visual mode toggle in the webpage example. -/
theorem bstep_exampleOne :
    BStep (exampleOneToggled m l k) (.parL (.base (.inp m) k)) (exampleOneInit m l) :=
  (fstep_exampleOne m l k).toBStep
/-- The toggled webpage state `exampleOneToggled m l k` is reachable from `exampleOneInit m l`. -/
theorem isReachable_exampleOneToggled : (exampleOneToggled m l k).IsReachable :=
  (isStd_exampleOneInit m l).isReachable.of_step (fstep_exampleOne m l k).toStep
end

/-- $\alpha$-equivalence of restricted prefixes: $(a.0)\setminus a = (b.0)\setminus b$. -/
theorem nu_alpha_pref_eq (a b : N) :
    Process.nu a (.pref (.inp a) .nil) = Process.nu b (.pref (.inp b) .nil) := by
  classical
  have hnb : ¬ (Process.pref (.inp a) .nil).IsFree b ∨ b = a := by
    by_cases hba : b = a
    · exact Or.inr hba
    · exact Or.inl (by simp [Ne.symm hba])
  simpa using Process.nu_alpha hnb

/-- Forward path across $\alpha$-renamed restriction binders when `c ≠ a` and `c ≠ b`. -/
theorem alpha_path_nu {a b c : N} (hca : c ≠ a) (hcb : c ≠ b) (k : Key) :
    Path (.nu a (.pref (.inp c) .nil)) (.nu b (.kpref (.inp c) k .nil)) := by
  have heq : Process.nu a (.pref (.inp c) .nil) = Process.nu b (.pref (.inp c) .nil) :=
    Process.nu_alpha_unused (by simp [hca]) (by simp [hcb])
  rw [heq]
  exact (FStep.nu (.pref Process.isStd_nil) (by simp [hcb])).toPath

/-- $\alpha$-invariance of `Realises` on restricted synchronizations:
$(b.0 \mid \overline{b}.0)\setminus b$ realises $\langle a[k], \overline{a}[k]\rangle$. -/
theorem alpha_realises_sync (a b : N) (k : Key) :
    (Process.nu b (.par (.pref (.inp b) .nil) (.pref (.out b) .nil))).Realises
      (.sync (.base (.inp a) k) (.base (.out a) k)) := by
  classical
  have heq :
      Process.nu b (.par (.pref (.inp b) .nil) (.pref (.out b) .nil)) =
        Process.nu a (.par (.pref (.inp a) .nil) (.pref (.out a) .nil)) := by
    have hna : ¬ (Process.par (.pref (.inp b) .nil) (.pref (.out b) .nil)).IsFree a ∨ a = b := by
      by_cases hab : a = b
      · exact Or.inr hab
      · exact Or.inl (by simp [Ne.symm hab])
    simpa using Process.nu_alpha hna
  rw [heq]
  refine ⟨_, _, .refl _, .fwd (.nu (.syn (.pref Process.isStd_nil) (.pref Process.isStd_nil)
    (Label.isCompl_inp_out a) rfl) (by simp))⟩

end Papers.arxiv_2508_13612
