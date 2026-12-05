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

public import Mathlib.Logic.Equiv.Defs

/-!
# Keys, Communication Labels, and Proof Keyed Labels of $\mathrm{CCSK}^{\mathrm{P}}$

Communication keys, action labels, full communication labels with complementarity and channel
renaming/swapping, Beluga-style incremental proof keyed labels with validity, and the adequacy
bijection with the canonical string-based grammar over an arbitrary channel-name type `N`.

## Main declarations

- `Papers.arxiv_2508_13612.Key`, `Papers.arxiv_2508_13612.ActionLabel`,
  `Papers.arxiv_2508_13612.Label`, `Papers.arxiv_2508_13612.Label.IsCompl`,
  `Papers.arxiv_2508_13612.Label.hasName`, `Papers.arxiv_2508_13612.swapName`,
  `Papers.arxiv_2508_13612.Label.map`, `Papers.arxiv_2508_13612.Label.swap`: communication
  keys, non-silent ports with involution `compl`, full labels with `tau`, and channel-name
  transpositions.
- `Papers.arxiv_2508_13612.PathSym`, `Papers.arxiv_2508_13612.ProofLabel`,
  `Papers.arxiv_2508_13612.ProofLabel.label`, `Papers.arxiv_2508_13612.ProofLabel.key`,
  `Papers.arxiv_2508_13612.ProofLabel.IsValid`, `Papers.arxiv_2508_13612.ProofLabel.map`,
  `Papers.arxiv_2508_13612.ProofLabel.swap`: incremental Beluga-style proof keyed labels,
  projections, validity, and channel renaming/swapping.
- `Papers.arxiv_2508_13612.CanonicalProofLabel`,
  `Papers.arxiv_2508_13612.validProofLabelEquivCanonical`: string-based canonical grammar of
  proof keyed labels and its label- and key-preserving bijection with
  `{θ : ProofLabel N // θ.IsValid}`.

## Source correspondence

- Section 2.1: names, complements, labels $\mathsf{L}$, and keys
  $\mathsf{K}$ (`arXiv:2508.13612v1`).
- Section 2.2: canonical proof keyed labels
  $\mathsf{L}_{\mathsf{K}}^{\mathsf{P}}$ (`CanonicalProofLabel`) and projections $\ell$, $\kappa$.
- Sections 3.1–3.2:
  incremental proof labels (`ProofLabel`), `IsValid`, and `validProofLabelEquivCanonical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13612

universe u
variable {N : Type u}

/-! ### 1. Keys, Action Labels, and Communication Labels -/

/-- Denumerable keys indexing reversible actions, represented as natural numbers. -/
abbrev Key : Type := Nat

/-- Non-silent communication ports over channel names `N`: input `a` or output $\overline{a}$. -/
inductive ActionLabel (N : Type u) : Type u
  /-- Input action on channel name `a`. -/
  | inp (a : N)
  /-- Output action on complementary channel name $\overline{a}$. -/
  | out (a : N)
  deriving DecidableEq

/-- Communication labels $\mathsf{L} = \mathsf{N} \cup \overline{\mathsf{N}} \cup \{\tau\}$ over
channel names `N`. -/
inductive Label (N : Type u) : Type u
  /-- Input label on channel name `a`. -/
  | inp (a : N)
  /-- Output label on complementary channel name $\overline{a}$. -/
  | out (a : N)
  /-- Silent synchronization label $\tau$. -/
  | tau
  deriving DecidableEq

namespace ActionLabel

/-- Complement $\overline{\lambda}$ of a non-silent action label, swapping input and output. -/
def compl : ActionLabel N → ActionLabel N
  | .inp a => .out a
  | .out a => .inp a

/-- Underlying channel name of a non-silent action label. -/
def name : ActionLabel N → N
  | .inp a => a
  | .out a => a

/-- Embeds a non-silent action label into the full set of communication labels. -/
def toLabel : ActionLabel N → Label N
  | .inp a => .inp a
  | .out a => .out a

/-- Complement of `inp a` is `out a`. -/
@[simp] theorem compl_inp (a : N) : (inp a).compl = out a := rfl
/-- Complement of `out a` is `inp a`. -/
@[simp] theorem compl_out (a : N) : (out a).compl = inp a := rfl
/-- Action complementation is strictly involutive on every action label. -/
@[simp] theorem compl_compl (a : ActionLabel N) : a.compl.compl = a := by cases a <;> rfl
/-- Channel name of `inp a` is `a`. -/
@[simp] theorem name_inp (a : N) : (inp a).name = a := rfl
/-- Channel name of `out a` is `a`. -/
@[simp] theorem name_out (a : N) : (out a).name = a := rfl
/-- Taking the complement of an action label preserves its underlying channel name. -/
@[simp] theorem name_compl (a : ActionLabel N) : a.compl.name = a.name := by cases a <;> rfl
/-- No action label is equal to its own complement. -/
@[simp] theorem compl_ne_self (a : ActionLabel N) : a.compl ≠ a := by cases a <;> simp
/-- Action complementation is an involution. -/
@[simp] theorem compl_involutive : Function.Involutive (compl (N := N)) := compl_compl
/-- Action complementation is injective. -/
@[simp] theorem compl_injective : Function.Injective (compl (N := N)) := compl_involutive.injective
/-- Two action labels have equal complements if and only if they are equal. -/
@[simp] theorem compl_inj {a b : ActionLabel N} : a.compl = b.compl ↔ a = b :=
  compl_injective.eq_iff
/-- Embedding `ActionLabel.inp a` into `Label N` yields `Label.inp a`. -/
@[simp] theorem toLabel_inp (a : N) : (inp a).toLabel = .inp a := rfl
/-- Embedding `ActionLabel.out a` into `Label N` yields `Label.out a`. -/
@[simp] theorem toLabel_out (a : N) : (out a).toLabel = .out a := rfl
/-- An embedded non-silent action label is never `Label.tau`. -/
@[simp] theorem toLabel_ne_tau (a : ActionLabel N) : a.toLabel ≠ .tau := by cases a <;> simp
/-- Embedding non-silent action labels into `Label N` is injective. -/
@[simp] theorem toLabel_injective : Function.Injective (toLabel (N := N)) := by
  intro a b h; cases a <;> cases b <;> simp_all
/-- Two action labels embed to the same communication label if and only if they are equal. -/
@[simp] theorem toLabel_inj {a b : ActionLabel N} : a.toLabel = b.toLabel ↔ a = b :=
  toLabel_injective.eq_iff

end ActionLabel

namespace Label

/-- Extracts the underlying `ActionLabel` from a non-`tau` communication label. -/
def toAction : (α : Label N) → α ≠ .tau → ActionLabel N
  | .inp a, _ => .inp a
  | .out a, _ => .out a
  | .tau, h => nomatch h rfl

private theorem toLabel_toAction (α : Label N) (h : α ≠ .tau) : (toAction α h).toLabel = α := by
  cases α with | inp _ => rfl | out _ => rfl | tau => exact nomatch h rfl

private theorem toAction_eq_of_eq {α : Label N} {a : ActionLabel N} (hα : α = a.toLabel)
    (h : α ≠ .tau) : toAction α h = a := by subst hα; cases a <;> rfl

/-- Complementarity relation on communication labels: `inp a` and `out a` are complementary in
either order, whereas `tau` has no complement. -/
inductive IsCompl : Label N → Label N → Prop
  /-- Input on channel `a` is complementary to output on channel `a`. -/
  | inp_out (a : N) : IsCompl (.inp a) (.out a)
  /-- Output on channel `a` is complementary to input on channel `a`. -/
  | out_inp (a : N) : IsCompl (.out a) (.inp a)

/-- Input `inp a` and output `out a` on the same channel name are complementary. -/
theorem isCompl_inp_out (a : N) : (inp a).IsCompl (out a) := .inp_out a
/-- Output `out a` and input `inp a` on the same channel name are complementary. -/
theorem isCompl_out_inp (a : N) : (out a).IsCompl (inp a) := .out_inp a
/-- `tau` is never complementary on the left to any label. -/
@[simp] theorem isCompl_tau_left (α : Label N) : ¬ tau.IsCompl α := by rintro ⟨⟩
/-- `tau` is never complementary on the right to any label. -/
@[simp] theorem isCompl_tau_right (α : Label N) : ¬ α.IsCompl tau := by rintro ⟨⟩
/-- Two input labels are never complementary. -/
@[simp] theorem isCompl_inp_inp (a b : N) : ¬ (inp a).IsCompl (inp b) := by rintro ⟨⟩
/-- Two output labels are never complementary. -/
@[simp] theorem isCompl_out_out (a b : N) : ¬ (out a).IsCompl (out b) := by rintro ⟨⟩
/-- Input `inp a` is complementary to output `out b` if and only if `a = b`. -/
@[simp] theorem isCompl_inp_out_iff {a b : N} : (inp a).IsCompl (out b) ↔ a = b :=
  ⟨fun | .inp_out _ => rfl, fun h ↦ h ▸ .inp_out a⟩
/-- Output `out a` is complementary to input `inp b` if and only if `a = b`. -/
@[simp] theorem isCompl_out_inp_iff {a b : N} : (out a).IsCompl (inp b) ↔ a = b :=
  ⟨fun | .out_inp _ => rfl, fun h ↦ h ▸ .out_inp a⟩
/-- Label complementarity is symmetric. -/
theorem IsCompl.symm {α β : Label N} (h : α.IsCompl β) : β.IsCompl α := by cases h <;> constructor
/-- Symmetry equivalence for `Label.IsCompl`. -/
theorem isCompl_comm {α β : Label N} : α.IsCompl β ↔ β.IsCompl α := ⟨IsCompl.symm, IsCompl.symm⟩
/-- The left label of a complementary pair is distinct from `tau`. -/
theorem IsCompl.ne_tau_left {α β : Label N} (h : α.IsCompl β) : α ≠ tau := by cases h <;> simp
/-- The right label of a complementary pair is distinct from `tau`. -/
theorem IsCompl.ne_tau_right {α β : Label N} (h : α.IsCompl β) : β ≠ tau := by cases h <;> simp
/-- A label has at most one right complement. -/
theorem IsCompl.eq_right {α β₁ β₂ : Label N} (h₁ : α.IsCompl β₁) (h₂ : α.IsCompl β₂) :
    β₁ = β₂ := by cases h₁ <;> cases h₂ <;> rfl
/-- A label has at most one left complement. -/
theorem IsCompl.eq_left {α₁ α₂ β : Label N} (h₁ : α₁.IsCompl β) (h₂ : α₂.IsCompl β) :
    α₁ = α₂ := by cases h₁ <;> cases h₂ <;> rfl
/-- Every embedded action label is complementary to the embedding of its complement. -/
@[simp] theorem IsCompl.toLabel_compl (a : ActionLabel N) : a.toLabel.IsCompl a.compl.toLabel := by
  cases a <;> constructor

/-- Two labels are complementary if and only if they come from an action label and its
complement. -/
theorem isCompl_iff_exists_actionLabel {α β : Label N} :
    α.IsCompl β ↔ ∃ a : ActionLabel N, α = a.toLabel ∧ β = a.compl.toLabel := by
  refine ⟨fun h ↦ ?_, fun ⟨a, hα, hβ⟩ ↦ hα ▸ hβ ▸ IsCompl.toLabel_compl a⟩
  cases h with | inp_out a => exact ⟨.inp a, rfl, rfl⟩ | out_inp a => exact ⟨.out a, rfl, rfl⟩

/-- Every non-silent label admits a complementary label. -/
theorem exists_isCompl_of_ne_tau : {α : Label N} → α ≠ tau → ∃ β : Label N, α.IsCompl β
  | inp a, _ => ⟨.out a, .inp_out a⟩
  | out a, _ => ⟨.inp a, .out_inp a⟩
  | tau, h => absurd rfl h

/-- Predicate asserting that a communication label uses channel name `a`. -/
def hasName (a : N) : Label N → Prop
  | .inp b => b = a
  | .out b => b = a
  | .tau => False

/-- An input label `inp b` uses channel name `a` if and only if `b = a`. -/
@[simp] theorem hasName_inp (a b : N) : hasName a (inp b) ↔ b = a := Iff.rfl
/-- An output label `out b` uses channel name `a` if and only if `b = a`. -/
@[simp] theorem hasName_out (a b : N) : hasName a (out b) ↔ b = a := Iff.rfl
/-- The silent label `tau` uses no channel name. -/
@[simp] theorem hasName_tau (a : N) : ¬ hasName a tau := id
/-- A communication label uses channel name `a` if and only if it is `inp a` or `out a`. -/
theorem hasName_iff {a : N} {α : Label N} : hasName a α ↔ α = inp a ∨ α = out a := by
  cases α <;> simp [eq_comm]
/-- Complementary labels reference the exact same channel names. -/
theorem IsCompl.hasName_iff {a : N} {α β : Label N} (h : α.IsCompl β) :
    hasName a α ↔ hasName a β := by cases h <;> simp

/-- Maps channel names along `f : N → M` in a communication label. -/
def map {M : Type u} (f : N → M) : Label N → Label M
  | .inp a => .inp (f a)
  | .out a => .out (f a)
  | .tau => .tau

/-- Mapping `inp a` gives `inp (f a)`. -/
@[simp] theorem map_inp {M : Type u} (f : N → M) (a : N) :
    (inp a).map f = inp (f a) := rfl
/-- Mapping `out a` gives `out (f a)`. -/
@[simp] theorem map_out {M : Type u} (f : N → M) (a : N) :
    (out a).map f = out (f a) := rfl
/-- Mapping fixes `tau`. -/
@[simp] theorem map_tau {M : Type u} (f : N → M) : (tau : Label N).map f = tau := rfl
/-- Mapping by `id` leaves every label unchanged. -/
@[simp] theorem map_id (α : Label N) : α.map id = α := by cases α <;> rfl
/-- Functoriality of `Label.map`. -/
@[simp] theorem map_map {M K : Type u} (g : M → K) (f : N → M) (α : Label N) :
    (α.map f).map g = α.map (g ∘ f) := by cases α <;> rfl
/-- Complementarity is preserved by any name map `f : N → M`. -/
theorem IsCompl.map {M : Type u} (f : N → M) {α β : Label N} (h : α.IsCompl β) :
    (α.map f).IsCompl (β.map f) := by cases h <;> constructor
/-- Complementarity is preserved and reflected by injective name maps. -/
theorem isCompl_map_iff_of_inj {M : Type u} {f : N → M} (hf : Function.Injective f)
    {α β : Label N} : (α.map f).IsCompl (β.map f) ↔ α.IsCompl β := by
  refine ⟨fun h ↦ ?_, IsCompl.map f⟩
  cases α <;> cases β <;> simp_all [hf.eq_iff]
/-- `hasName` transfers along injective name maps. -/
theorem hasName_map_iff_of_inj {M : Type u} {f : N → M} (hf : Function.Injective f)
    {a : N} {α : Label N} : (α.map f).hasName (f a) ↔ α.hasName a := by
  cases α <;> simp [hf.eq_iff]

end Label

/-- Transposition swapping channel names `a` and `b` while fixing all other names. -/
def swapName [DecidableEq N] (a b x : N) : N :=
  if x = a then b else if x = b then a else x

/-- `swapName a b` sends `a` to `b`. -/
@[simp] theorem swapName_left [DecidableEq N] (a b : N) : swapName a b a = b := by
  simp [swapName]
/-- `swapName a b` sends `b` to `a`. -/
@[simp] theorem swapName_right [DecidableEq N] (a b : N) : swapName a b b = a := by
  simp only [swapName]; split_ifs <;> simp_all
/-- `swapName a a` is the identity map. -/
@[simp] theorem swapName_self [DecidableEq N] (a x : N) : swapName a a x = x := by
  simp only [swapName]; split_ifs <;> simp_all
/-- `swapName a b` is an involution. -/
@[simp] theorem swapName_swapName [DecidableEq N] (a b x : N) :
    swapName a b (swapName a b x) = x := by
  simp only [swapName]; split_ifs <;> simp_all
/-- `swapName a b` is symmetric in `a` and `b`. -/
theorem swapName_comm [DecidableEq N] (a b x : N) : swapName a b x = swapName b a x := by
  simp only [swapName]; split_ifs <;> simp_all
/-- `swapName a b` is injective. -/
theorem swapName_injective [DecidableEq N] (a b : N) : Function.Injective (swapName a b) :=
  fun _ _ h ↦ by simpa using congrArg (swapName a b) h
/-- `swapName a b` fixes names distinct from `a` and `b`. -/
theorem swapName_of_ne [DecidableEq N] {a b x : N} (ha : x ≠ a) (hb : x ≠ b) :
    swapName a b x = x := by simp [swapName, ha, hb]

/-- Swaps channel names `a` and `b` inside a communication label. -/
def Label.swap [DecidableEq N] (a b : N) (α : Label N) : Label N :=
  α.map (swapName a b)

/-- Swapping names on `Label.inp c`. -/
@[simp] theorem Label.swap_inp [DecidableEq N] (a b c : N) :
    (Label.inp c).swap a b = .inp (swapName a b c) := rfl
/-- Swapping names on `Label.out c`. -/
@[simp] theorem Label.swap_out [DecidableEq N] (a b c : N) :
    (Label.out c).swap a b = .out (swapName a b c) := rfl
/-- Swapping names fixes `Label.tau`. -/
@[simp] theorem Label.swap_tau [DecidableEq N] (a b : N) :
    (Label.tau : Label N).swap a b = .tau := rfl
/-- Swapping `a` and `b` twice in a label returns the original label. -/
@[simp] theorem Label.swap_swap [DecidableEq N] (a b : N) (α : Label N) :
    (α.swap a b).swap a b = α := by cases α <;> simp [Label.swap]
/-- Swapping `a` with `a` fixes every label. -/
@[simp] theorem Label.swap_self [DecidableEq N] (a : N) (α : Label N) :
    α.swap a a = α := by cases α <;> simp [Label.swap]
/-- Swapping `a` and `b` preserves `hasName` up to swapping the queried name. -/
@[simp] theorem Label.hasName_swap_iff [DecidableEq N] (a b z : N) (α : Label N) :
    (α.swap a b).hasName (swapName a b z) ↔ α.hasName z :=
  Label.hasName_map_iff_of_inj (swapName_injective a b)
/-- Swapping `a` and `b` preserves and reflects label complementarity. -/
@[simp] theorem Label.isCompl_swap_iff [DecidableEq N] (a b : N) (α β : Label N) :
    (α.swap a b).IsCompl (β.swap a b) ↔ α.IsCompl β :=
  Label.isCompl_map_iff_of_inj (swapName_injective a b)

/-! ### 2. Incremental Proof Keyed Labels, Context Paths, and Validity -/

/-- Context-path symbols $\{+_{\mathrm{L}}, +_{\mathrm{R}}, \mid_{\mathrm{L}}, \mid_{\mathrm{R}}\}$
recording the sum and parallel branches traversed by a proof keyed label. -/
inductive PathSym : Type
  /-- Left branch of a sum $+_{\mathrm{L}}$. -/
  | sumL
  /-- Right branch of a sum $+_{\mathrm{R}}$. -/
  | sumR
  /-- Left component of a parallel composition $\mid_{\mathrm{L}}$. -/
  | parL
  /-- Right component of a parallel composition $\mid_{\mathrm{R}}$. -/
  | parR
  deriving DecidableEq

/-- Incremental Beluga-style syntax of proof keyed labels over channel names `N`. -/
inductive ProofLabel (N : Type u) : Type u
  /-- Base keyed action label $\alpha[k]$. -/
  | base (α : Label N) (k : Key)
  /-- Left sum context tag $+_{\mathrm{L}}\theta$. -/
  | sumL (θ : ProofLabel N)
  /-- Right sum context tag $+_{\mathrm{R}}\theta$. -/
  | sumR (θ : ProofLabel N)
  /-- Left parallel context tag $\mid_{\mathrm{L}}\theta$. -/
  | parL (θ : ProofLabel N)
  /-- Right parallel context tag $\mid_{\mathrm{R}}\theta$. -/
  | parR (θ : ProofLabel N)
  /-- Synchronization pair
  $\langle \mid_{\mathrm{L}}\theta_1, \mid_{\mathrm{R}}\theta_2 \rangle$. -/
  | sync (θ₁ θ₂ : ProofLabel N)
  deriving DecidableEq

namespace ProofLabel

/-- Underlying communication label $\ell(\theta)$ of a proof label. -/
def label : ProofLabel N → Label N
  | .base α _ => α
  | .sumL θ => θ.label
  | .sumR θ => θ.label
  | .parL θ => θ.label
  | .parR θ => θ.label
  | .sync _ _ => .tau

/-- Underlying key $\kappa(\theta)$ of a proof label. -/
def key : ProofLabel N → Key
  | .base _ k => k
  | .sumL θ => θ.key
  | .sumR θ => θ.key
  | .parL θ => θ.key
  | .parR θ => θ.key
  | .sync θ₁ _ => θ₁.key

/-- Underlying label of `base α k` is `α`. -/
@[simp] theorem label_base (α : Label N) (k : Key) : (base α k).label = α := rfl
/-- Underlying label of `sumL θ` is `θ.label`. -/
@[simp] theorem label_sumL (θ : ProofLabel N) : (sumL θ).label = θ.label := rfl
/-- Underlying label of `sumR θ` is `θ.label`. -/
@[simp] theorem label_sumR (θ : ProofLabel N) : (sumR θ).label = θ.label := rfl
/-- Underlying label of `parL θ` is `θ.label`. -/
@[simp] theorem label_parL (θ : ProofLabel N) : (parL θ).label = θ.label := rfl
/-- Underlying label of `parR θ` is `θ.label`. -/
@[simp] theorem label_parR (θ : ProofLabel N) : (parR θ).label = θ.label := rfl
/-- Underlying label of `sync θ₁ θ₂` is `Label.tau`. -/
@[simp] theorem label_sync (θ₁ θ₂ : ProofLabel N) : (sync θ₁ θ₂).label = .tau := rfl
/-- Underlying key of `base α k` is `k`. -/
@[simp] theorem key_base (α : Label N) (k : Key) : (base α k).key = k := rfl
/-- Underlying key of `sumL θ` is `θ.key`. -/
@[simp] theorem key_sumL (θ : ProofLabel N) : (sumL θ).key = θ.key := rfl
/-- Underlying key of `sumR θ` is `θ.key`. -/
@[simp] theorem key_sumR (θ : ProofLabel N) : (sumR θ).key = θ.key := rfl
/-- Underlying key of `parL θ` is `θ.key`. -/
@[simp] theorem key_parL (θ : ProofLabel N) : (parL θ).key = θ.key := rfl
/-- Underlying key of `parR θ` is `θ.key`. -/
@[simp] theorem key_parR (θ : ProofLabel N) : (parR θ).key = θ.key := rfl
/-- Underlying key of `sync θ₁ θ₂` is `θ₁.key`. -/
@[simp] theorem key_sync (θ₁ θ₂ : ProofLabel N) : (sync θ₁ θ₂).key = θ₁.key := rfl

/-- Well-formedness predicate filtering out spurious synchronization terms in `ProofLabel`:
every `sync θ₁ θ₂` node must combine valid proof labels with complementary underlying labels and
matching keys. -/
inductive IsValid : ProofLabel N → Prop
  /-- Every base keyed label $\alpha[k]$ is valid. -/
  | base (α : Label N) (k : Key) : IsValid (.base α k)
  /-- Left sum tag preserves validity. -/
  | sumL {θ : ProofLabel N} : IsValid θ → IsValid (.sumL θ)
  /-- Right sum tag preserves validity. -/
  | sumR {θ : ProofLabel N} : IsValid θ → IsValid (.sumR θ)
  /-- Left parallel tag preserves validity. -/
  | parL {θ : ProofLabel N} : IsValid θ → IsValid (.parL θ)
  /-- Right parallel tag preserves validity. -/
  | parR {θ : ProofLabel N} : IsValid θ → IsValid (.parR θ)
  /-- Synchronization of valid proof labels with complementary labels and equal keys is valid. -/
  | sync {θ₁ θ₂ : ProofLabel N} :
      IsValid θ₁ → IsValid θ₂ → θ₁.label.IsCompl θ₂.label → θ₁.key = θ₂.key →
      IsValid (.sync θ₁ θ₂)

/-- Every base proof label `base α k` is valid. -/
@[simp] theorem isValid_base (α : Label N) (k : Key) : (base α k).IsValid := .base α k
/-- `sumL θ` is valid if and only if `θ` is valid. -/
@[simp] theorem isValid_sumL_iff {θ : ProofLabel N} : (sumL θ).IsValid ↔ θ.IsValid :=
  ⟨fun | .sumL h => h, .sumL⟩
/-- `sumR θ` is valid if and only if `θ` is valid. -/
@[simp] theorem isValid_sumR_iff {θ : ProofLabel N} : (sumR θ).IsValid ↔ θ.IsValid :=
  ⟨fun | .sumR h => h, .sumR⟩
/-- `parL θ` is valid if and only if `θ` is valid. -/
@[simp] theorem isValid_parL_iff {θ : ProofLabel N} : (parL θ).IsValid ↔ θ.IsValid :=
  ⟨fun | .parL h => h, .parL⟩
/-- `parR θ` is valid if and only if `θ` is valid. -/
@[simp] theorem isValid_parR_iff {θ : ProofLabel N} : (parR θ).IsValid ↔ θ.IsValid :=
  ⟨fun | .parR h => h, .parR⟩
/-- `sync θ₁ θ₂` is valid if and only if both components are valid, their labels are
complementary, and their keys coincide. -/
@[simp] theorem isValid_sync_iff {θ₁ θ₂ : ProofLabel N} :
    (ProofLabel.sync θ₁ θ₂).IsValid ↔
      θ₁.IsValid ∧ θ₂.IsValid ∧ θ₁.label.IsCompl θ₂.label ∧ θ₁.key = θ₂.key :=
  ⟨fun | .sync h₁ h₂ hc hk => ⟨h₁, h₂, hc, hk⟩, fun ⟨h₁, h₂, hc, hk⟩ ↦ .sync h₁ h₂ hc hk⟩
/-- Left component of a valid synchronization is valid. -/
theorem IsValid.sync_left {θ₁ θ₂ : ProofLabel N} (h : (ProofLabel.sync θ₁ θ₂).IsValid) :
    θ₁.IsValid := by cases h with | sync h₁ _ _ _ => exact h₁
/-- Right component of a valid synchronization is valid. -/
theorem IsValid.sync_right {θ₁ θ₂ : ProofLabel N} (h : (ProofLabel.sync θ₁ θ₂).IsValid) :
    θ₂.IsValid := by cases h with | sync _ h₂ _ _ => exact h₂
/-- The two components of a valid synchronization proof label carry equal keys. -/
theorem IsValid.sync_key_eq {θ₁ θ₂ : ProofLabel N} (h : (ProofLabel.sync θ₁ θ₂).IsValid) :
    θ₁.key = θ₂.key := by cases h with | sync _ _ _ hk => exact hk
/-- The two components of a valid synchronization proof label carry complementary labels. -/
theorem IsValid.sync_label_compl {θ₁ θ₂ : ProofLabel N} (h : (ProofLabel.sync θ₁ θ₂).IsValid) :
    θ₁.label.IsCompl θ₂.label := by cases h with | sync _ _ hc _ => exact hc

/-- Maps channel names along `f : N → M` in an incremental proof label. -/
def map {M : Type u} (f : N → M) : ProofLabel N → ProofLabel M
  | .base α k => .base (α.map f) k
  | .sumL θ => .sumL (θ.map f)
  | .sumR θ => .sumR (θ.map f)
  | .parL θ => .parL (θ.map f)
  | .parR θ => .parR (θ.map f)
  | .sync θ₁ θ₂ => .sync (θ₁.map f) (θ₂.map f)

/-- Mapping `base α k` gives `base (α.map f) k`. -/
@[simp] theorem map_base {M : Type u} (f : N → M) (α : Label N) (k : Key) :
    (base α k).map f = base (α.map f) k := rfl
/-- Mapping `sumL θ` gives `sumL (θ.map f)`. -/
@[simp] theorem map_sumL {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (sumL θ).map f = sumL (θ.map f) := rfl
/-- Mapping `sumR θ` gives `sumR (θ.map f)`. -/
@[simp] theorem map_sumR {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (sumR θ).map f = sumR (θ.map f) := rfl
/-- Mapping `parL θ` gives `parL (θ.map f)`. -/
@[simp] theorem map_parL {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (parL θ).map f = parL (θ.map f) := rfl
/-- Mapping `parR θ` gives `parR (θ.map f)`. -/
@[simp] theorem map_parR {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (parR θ).map f = parR (θ.map f) := rfl
/-- Mapping `sync θ₁ θ₂` gives `sync (θ₁.map f) (θ₂.map f)`. -/
@[simp] theorem map_sync {M : Type u} (f : N → M) (θ₁ θ₂ : ProofLabel N) :
    (sync θ₁ θ₂).map f = sync (θ₁.map f) (θ₂.map f) := rfl
/-- Mapping commutes with `ProofLabel.label`. -/
@[simp] theorem label_map {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (θ.map f).label = θ.label.map f := by induction θ <;> simp [*]
/-- Mapping preserves `ProofLabel.key`. -/
@[simp] theorem key_map {M : Type u} (f : N → M) (θ : ProofLabel N) :
    (θ.map f).key = θ.key := by induction θ <;> simp [*]
/-- Mapping by `id` leaves every proof label unchanged. -/
@[simp] theorem map_id (θ : ProofLabel N) : θ.map id = θ := by induction θ <;> simp [*]
/-- Functoriality of `ProofLabel.map`. -/
@[simp] theorem map_map {M K : Type u} (g : M → K) (f : N → M) (θ : ProofLabel N) :
    (θ.map f).map g = θ.map (g ∘ f) := by induction θ <;> simp [*]
/-- Mapping preserves proof-label validity. -/
theorem IsValid.map {M : Type u} (f : N → M) {θ : ProofLabel N} (h : θ.IsValid) :
    (θ.map f).IsValid := by
  induction h with
  | base => exact .base _ _
  | sumL _ ih => exact .sumL ih
  | sumR _ ih => exact .sumR ih
  | parL _ ih => exact .parL ih
  | parR _ ih => exact .parR ih
  | sync _ _ hc hk ih₁ ih₂ => exact .sync ih₁ ih₂ (by simpa using hc.map f) (by simp [hk])
/-- Injective name maps preserve and reflect proof-label validity. -/
theorem isValid_map_iff_of_inj {M : Type u} {f : N → M} (hf : Function.Injective f)
    {θ : ProofLabel N} : (θ.map f).IsValid ↔ θ.IsValid := by
  induction θ with
  | base => simp
  | sumL _ ih | sumR _ ih | parL _ ih | parR _ ih => simp [ih]
  | sync _ _ ih₁ ih₂ => simp [ih₁, ih₂, Label.isCompl_map_iff_of_inj hf]

/-- Swaps channel names `a` and `b` throughout an incremental proof label. -/
def swap [DecidableEq N] (a b : N) (θ : ProofLabel N) : ProofLabel N :=
  θ.map (swapName a b)

/-- Swapping names on `base α k`. -/
@[simp] theorem swap_base [DecidableEq N] (a b : N) (α : Label N) (k : Key) :
    (base α k).swap a b = base (α.swap a b) k := rfl
/-- Swapping names on `sumL θ`. -/
@[simp] theorem swap_sumL [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (sumL θ).swap a b = sumL (θ.swap a b) := rfl
/-- Swapping names on `sumR θ`. -/
@[simp] theorem swap_sumR [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (sumR θ).swap a b = sumR (θ.swap a b) := rfl
/-- Swapping names on `parL θ`. -/
@[simp] theorem swap_parL [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (parL θ).swap a b = parL (θ.swap a b) := rfl
/-- Swapping names on `parR θ`. -/
@[simp] theorem swap_parR [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (parR θ).swap a b = parR (θ.swap a b) := rfl
/-- Swapping names on `sync θ₁ θ₂`. -/
@[simp] theorem swap_sync [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    (sync θ₁ θ₂).swap a b = sync (θ₁.swap a b) (θ₂.swap a b) := rfl
/-- Swapping names commutes with `ProofLabel.label`. -/
@[simp] theorem label_swap [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (θ.swap a b).label = θ.label.swap a b := label_map (swapName a b) θ
/-- Swapping names preserves `ProofLabel.key`. -/
@[simp] theorem key_swap [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (θ.swap a b).key = θ.key := key_map (swapName a b) θ
/-- Swapping `a` and `b` twice in a proof label returns the original proof label. -/
@[simp] theorem swap_swap [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (θ.swap a b).swap a b = θ := by
  induction θ with
  | base => simp
  | sumL _ ih | sumR _ ih | parL _ ih | parR _ ih => simp [ih]
  | sync _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Swapping `a` with itself fixes every proof label. -/
@[simp] theorem swap_self [DecidableEq N] (a : N) (θ : ProofLabel N) :
    θ.swap a a = θ := by
  induction θ with
  | base => simp
  | sumL _ ih | sumR _ ih | parL _ ih | parR _ ih => simp [ih]
  | sync _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Swapping names preserves and reflects proof-label validity. -/
@[simp] theorem isValid_swap_iff [DecidableEq N] (a b : N) (θ : ProofLabel N) :
    (θ.swap a b).IsValid ↔ θ.IsValid :=
  isValid_map_iff_of_inj (swapName_injective a b)

/-- Applies a single context-path symbol to an incremental proof label. -/
def applySym : PathSym → ProofLabel N → ProofLabel N
  | .sumL, θ => .sumL θ
  | .sumR, θ => .sumR θ
  | .parL, θ => .parL θ
  | .parR, θ => .parR θ

/-- Applying `PathSym.sumL` constructs `ProofLabel.sumL`. -/
@[simp] theorem applySym_sumL (θ : ProofLabel N) : applySym .sumL θ = .sumL θ := rfl
/-- Applying `PathSym.sumR` constructs `ProofLabel.sumR`. -/
@[simp] theorem applySym_sumR (θ : ProofLabel N) : applySym .sumR θ = .sumR θ := rfl
/-- Applying `PathSym.parL` constructs `ProofLabel.parL`. -/
@[simp] theorem applySym_parL (θ : ProofLabel N) : applySym .parL θ = .parL θ := rfl
/-- Applying `PathSym.parR` constructs `ProofLabel.parR`. -/
@[simp] theorem applySym_parR (θ : ProofLabel N) : applySym .parR θ = .parR θ := rfl
/-- Applying a path symbol preserves the underlying communication label. -/
@[simp] theorem label_applySym (s : PathSym) (θ : ProofLabel N) :
    (applySym s θ).label = θ.label := by cases s <;> rfl
/-- Applying a path symbol preserves the underlying key. -/
@[simp] theorem key_applySym (s : PathSym) (θ : ProofLabel N) :
    (applySym s θ).key = θ.key := by cases s <;> rfl
/-- Applying a path symbol preserves proof-label validity. -/
@[simp] theorem isValid_applySym_iff (s : PathSym) (θ : ProofLabel N) :
    (applySym s θ).IsValid ↔ θ.IsValid := by cases s <;> simp

/-- Prepends a list of context-path symbols to an incremental proof label. -/
def prependPath : List PathSym → ProofLabel N → ProofLabel N
  | [], θ => θ
  | s :: v, θ => applySym s (prependPath v θ)

/-- Prepending the empty path leaves a proof label unchanged. -/
@[simp] theorem prependPath_nil (θ : ProofLabel N) : prependPath [] θ = θ := rfl
/-- Prepending `s :: v` applies `s` after prepending `v`. -/
@[simp] theorem prependPath_cons (s : PathSym) (v : List PathSym) (θ : ProofLabel N) :
    prependPath (s :: v) θ = applySym s (prependPath v θ) := rfl
/-- Prepending `v₁ ++ v₂` prepends `v₂` and then `v₁`. -/
@[simp] theorem prependPath_append (v₁ v₂ : List PathSym) (θ : ProofLabel N) :
    prependPath (v₁ ++ v₂) θ = prependPath v₁ (prependPath v₂ θ) := by
  induction v₁ with | nil => rfl | cons s v₁ ih => simp [ih]
/-- Prepending any context path preserves the underlying communication label. -/
@[simp] theorem label_prependPath (v : List PathSym) (θ : ProofLabel N) :
    (prependPath v θ).label = θ.label := by
  induction v with | nil => rfl | cons s v ih => simp [ih]
/-- Prepending any context path preserves the underlying key. -/
@[simp] theorem key_prependPath (v : List PathSym) (θ : ProofLabel N) :
    (prependPath v θ).key = θ.key := by
  induction v with | nil => rfl | cons s v ih => simp [ih]
/-- Prepending any context path preserves proof-label validity. -/
@[simp] theorem isValid_prependPath_iff (v : List PathSym) (θ : ProofLabel N) :
    (prependPath v θ).IsValid ↔ θ.IsValid := by
  induction v with | nil => rfl | cons s v ih => simp [ih]

/-- Extracts the outermost context-path prefix of a single-thread proof label. -/
def actionPath : ProofLabel N → List PathSym
  | .base _ _ => []
  | .sumL θ => .sumL :: θ.actionPath
  | .sumR θ => .sumR :: θ.actionPath
  | .parL θ => .parL :: θ.actionPath
  | .parR θ => .parR :: θ.actionPath
  | .sync _ _ => []

private theorem actionPath_prependPath_base (v : List PathSym) (α : Label N) (k : Key) :
    (prependPath v (.base α k)).actionPath = v := by
  induction v with | nil => rfl | cons s v ih => cases s <;> exact congrArg (_ :: ·) ih

private theorem prependPath_actionPath_of_ne_tau {θ : ProofLabel N} (h : θ.label ≠ .tau) :
    prependPath θ.actionPath (.base θ.label θ.key) = θ := by
  induction θ with
  | base => rfl
  | sync => exact absurd rfl h
  | _ _ ih => simp [actionPath, ih h]

end ProofLabel

/-! ### 3. Canonical String-Based Grammar and Adequacy Bijection -/

/-- Canonical string-based grammar of proof keyed labels
$\theta ::= v\alpha[k] \mid v\langle \mid_{\mathrm{L}}v_1\lambda[k],
\mid_{\mathrm{R}}v_2\overline{\lambda}[k]\rangle$. -/
inductive CanonicalProofLabel (N : Type u) : Type u
  /-- Single-thread keyed action proof label $v\alpha[k]$. -/
  | action (v : List PathSym) (α : Label N) (k : Key)
  /-- Binary synchronization proof label
  $v\langle \mid_{\mathrm{L}}v_1\lambda[k], \mid_{\mathrm{R}}v_2\overline{\lambda}[k]\rangle$. -/
  | sync (v v₁ v₂ : List PathSym) (a : ActionLabel N) (k : Key)
  deriving DecidableEq

namespace CanonicalProofLabel

/-- Underlying communication label $\ell(\theta)$ of a canonical proof label. -/
def label : CanonicalProofLabel N → Label N
  | .action _ α _ => α
  | .sync _ _ _ _ _ => .tau

/-- Underlying key $\kappa(\theta)$ of a canonical proof label. -/
def key : CanonicalProofLabel N → Key
  | .action _ _ k => k
  | .sync _ _ _ _ k => k

/-- Underlying label of `action v α k` is `α`. -/
@[simp] theorem label_action (v : List PathSym) (α : Label N) (k : Key) :
    (action v α k).label = α := rfl
/-- Underlying label of `sync v v₁ v₂ a k` is `Label.tau`. -/
@[simp] theorem label_sync (v v₁ v₂ : List PathSym) (a : ActionLabel N) (k : Key) :
    (sync v v₁ v₂ a k).label = .tau := rfl
/-- Underlying key of `action v α k` is `k`. -/
@[simp] theorem key_action (v : List PathSym) (α : Label N) (k : Key) :
    (action v α k).key = k := rfl
/-- Underlying key of `sync v v₁ v₂ a k` is `k`. -/
@[simp] theorem key_sync (v v₁ v₂ : List PathSym) (a : ActionLabel N) (k : Key) :
    (sync v v₁ v₂ a k).key = k := rfl

/-- Translates a canonical string-based proof label into its incremental `ProofLabel` encoding. -/
def toProofLabel : CanonicalProofLabel N → ProofLabel N
  | .action v α k => ProofLabel.prependPath v (.base α k)
  | .sync v v₁ v₂ a k =>
    ProofLabel.prependPath v
      (.sync (ProofLabel.prependPath v₁ (.base a.toLabel k))
        (ProofLabel.prependPath v₂ (.base a.compl.toLabel k)))

/-- Translation of `action v α k` into `ProofLabel`. -/
@[simp] theorem toProofLabel_action (v : List PathSym) (α : Label N) (k : Key) :
    (action v α k).toProofLabel = ProofLabel.prependPath v (.base α k) := rfl
/-- Translation of `sync v v₁ v₂ a k` into `ProofLabel`. -/
@[simp] theorem toProofLabel_sync (v v₁ v₂ : List PathSym) (a : ActionLabel N) (k : Key) :
    (sync v v₁ v₂ a k).toProofLabel =
      ProofLabel.prependPath v
        (.sync (ProofLabel.prependPath v₁ (.base a.toLabel k))
          (ProofLabel.prependPath v₂ (.base a.compl.toLabel k))) := rfl
/-- Every canonical proof label translates to a valid incremental proof label. -/
@[simp] theorem isValid_toProofLabel (c : CanonicalProofLabel N) : c.toProofLabel.IsValid := by
  cases c <;> simp
/-- Translation to `ProofLabel` preserves the underlying communication label. -/
@[simp] theorem label_toProofLabel (c : CanonicalProofLabel N) :
    c.toProofLabel.label = c.label := by cases c <;> simp
/-- Translation to `ProofLabel` preserves the underlying key. -/
@[simp] theorem key_toProofLabel (c : CanonicalProofLabel N) :
    c.toProofLabel.key = c.key := by cases c <;> simp

/-- Prepends a list of context-path symbols to the outermost path of a canonical proof label. -/
def prependPath (v : List PathSym) : CanonicalProofLabel N → CanonicalProofLabel N
  | .action v' α k => .action (v ++ v') α k
  | .sync v' v₁ v₂ a k => .sync (v ++ v') v₁ v₂ a k

private theorem toProofLabel_prependPath_singleton (s : PathSym) (c : CanonicalProofLabel N) :
    (prependPath [s] c).toProofLabel = ProofLabel.applySym s c.toProofLabel := by cases c <;> rfl
private theorem prependPath_nil_eq (c : CanonicalProofLabel N) :
    prependPath [] c = c := by cases c <;> rfl
private theorem prependPath_cons_eq (s : PathSym) (v : List PathSym) (c : CanonicalProofLabel N) :
    prependPath (s :: v) c = prependPath [s] (prependPath v c) := by cases c <;> rfl

end CanonicalProofLabel

/-- Decodes a valid incremental proof label into the canonical string-based grammar. -/
def ProofLabel.toCanonical : (θ : ProofLabel N) → θ.IsValid → CanonicalProofLabel N
  | .base α k, _ => .action [] α k
  | .sumL θ, h => .prependPath [.sumL] (θ.toCanonical (ProofLabel.isValid_sumL_iff.mp h))
  | .sumR θ, h => .prependPath [.sumR] (θ.toCanonical (ProofLabel.isValid_sumR_iff.mp h))
  | .parL θ, h => .prependPath [.parL] (θ.toCanonical (ProofLabel.isValid_parL_iff.mp h))
  | .parR θ, h => .prependPath [.parR] (θ.toCanonical (ProofLabel.isValid_parR_iff.mp h))
  | .sync θ₁ θ₂, h =>
    .sync [] θ₁.actionPath θ₂.actionPath
      (Label.toAction θ₁.label h.sync_label_compl.ne_tau_left) θ₁.key

/-- Decoding a valid incremental proof label and re-encoding recovers the original proof label. -/
@[simp] theorem ProofLabel.toProofLabel_toCanonical :
    ∀ (θ : ProofLabel N) (h : θ.IsValid), (θ.toCanonical h).toProofLabel = θ
  | .base _ _, _ => rfl
  | .sumL θ, h => (CanonicalProofLabel.toProofLabel_prependPath_singleton .sumL _).trans
      (congrArg _ (toProofLabel_toCanonical θ (ProofLabel.isValid_sumL_iff.mp h)))
  | .sumR θ, h => (CanonicalProofLabel.toProofLabel_prependPath_singleton .sumR _).trans
      (congrArg _ (toProofLabel_toCanonical θ (ProofLabel.isValid_sumR_iff.mp h)))
  | .parL θ, h => (CanonicalProofLabel.toProofLabel_prependPath_singleton .parL _).trans
      (congrArg _ (toProofLabel_toCanonical θ (ProofLabel.isValid_parL_iff.mp h)))
  | .parR θ, h => (CanonicalProofLabel.toProofLabel_prependPath_singleton .parR _).trans
      (congrArg _ (toProofLabel_toCanonical θ (ProofLabel.isValid_parR_iff.mp h)))
  | .sync θ₁ θ₂, h => by
    have hc := h.sync_label_compl
    have ha : (Label.toAction θ₁.label hc.ne_tau_left).compl.toLabel = θ₂.label :=
      (Label.IsCompl.toLabel_compl _).eq_right (Label.toLabel_toAction _ _ ▸ hc)
    dsimp [ProofLabel.toCanonical, CanonicalProofLabel.toProofLabel]
    rw [Label.toLabel_toAction, ProofLabel.prependPath_actionPath_of_ne_tau hc.ne_tau_left,
      ha, h.sync_key_eq, ProofLabel.prependPath_actionPath_of_ne_tau hc.ne_tau_right]

private theorem toCanonical_prependPath (v : List PathSym) (θ : ProofLabel N)
    (h : (ProofLabel.prependPath v θ).IsValid) :
    (ProofLabel.prependPath v θ).toCanonical h = CanonicalProofLabel.prependPath v
      (θ.toCanonical ((ProofLabel.isValid_prependPath_iff v θ).mp h)) := by
  induction v with
  | nil => exact (CanonicalProofLabel.prependPath_nil_eq _).symm
  | cons s v ih =>
    cases s <;>
      (dsimp [ProofLabel.prependPath, ProofLabel.applySym, ProofLabel.toCanonical]
       rw [ih, ← CanonicalProofLabel.prependPath_cons_eq])

/-- Encoding a canonical proof label and decoding recovers the original canonical proof label. -/
@[simp] theorem CanonicalProofLabel.toCanonical_toProofLabel (c : CanonicalProofLabel N) :
    c.toProofLabel.toCanonical c.isValid_toProofLabel = c := by
  cases c with
  | action v α k =>
    exact (toCanonical_prependPath v _ _).trans
      (by simp [ProofLabel.toCanonical, CanonicalProofLabel.prependPath])
  | sync v v₁ v₂ a k =>
    refine (toCanonical_prependPath v _ _).trans ?_
    have hlbl : (ProofLabel.prependPath v₁ (.base a.toLabel k)).label = a.toLabel := by simp
    dsimp [ProofLabel.toCanonical, CanonicalProofLabel.prependPath]
    rw [ProofLabel.actionPath_prependPath_base, ProofLabel.actionPath_prependPath_base,
      Label.toAction_eq_of_eq hlbl]; simp

/-- Adequacy bijection between valid incremental proof labels `{θ : ProofLabel N // θ.IsValid}`
and the canonical string-based grammar `CanonicalProofLabel N`. -/
def validProofLabelEquivCanonical : {θ : ProofLabel N // θ.IsValid} ≃ CanonicalProofLabel N where
  toFun θ := θ.1.toCanonical θ.2
  invFun c := ⟨c.toProofLabel, c.isValid_toProofLabel⟩
  left_inv θ := Subtype.ext (ProofLabel.toProofLabel_toCanonical θ.1 θ.2)
  right_inv := CanonicalProofLabel.toCanonical_toProofLabel

/-- Evaluating the inverse of `validProofLabelEquivCanonical` yields `toProofLabel`. -/
@[simp] theorem validProofLabelEquivCanonical_symm_apply (c : CanonicalProofLabel N) :
    validProofLabelEquivCanonical.symm c = ⟨c.toProofLabel, c.isValid_toProofLabel⟩ := rfl
/-- The adequacy equivalence `validProofLabelEquivCanonical` preserves the underlying label. -/
@[simp] theorem validProofLabelEquivCanonical_label (θ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ).label = θ.1.label :=
  (CanonicalProofLabel.label_toProofLabel _).symm.trans <| congrArg ProofLabel.label <|
    congrArg Subtype.val (validProofLabelEquivCanonical.symm_apply_apply θ)
/-- The adequacy equivalence `validProofLabelEquivCanonical` preserves the underlying key. -/
@[simp] theorem validProofLabelEquivCanonical_key (θ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ).key = θ.1.key :=
  (CanonicalProofLabel.key_toProofLabel _).symm.trans <| congrArg ProofLabel.key <|
    congrArg Subtype.val (validProofLabelEquivCanonical.symm_apply_apply θ)

end Papers.arxiv_2508_13612
