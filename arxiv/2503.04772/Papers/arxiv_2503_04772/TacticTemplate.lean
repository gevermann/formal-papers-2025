module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yin, Jing Gao, "Generating Millions
   Of Lean Theorems With Proofs By Exploring State Transition Graphs", arXiv:2503.04772,
   https://arxiv.org/abs/2503.04772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic

/-!
# Tactic Templates, Standardization, and Instantiation Combinatorics

This module formalizes the tactic-template standardization and instantiation pipeline from
Section 3.3 of Yin and Gao, *Generating Millions Of Lean Theorems With Proofs By Exploring
State Transition Graphs* (`arXiv:2503.04772`, `main.tex`
lines 233–246).

## Main definitions

- `TacticToken`, `RawTactic`, `TemplateToken`, and `TacticTemplate`: tokenized Lean tactics
  with variables, hypotheses, and unknown fragments, and templates with canonical variable
  placeholders (`{var0}`, `{var1}`, ...), `{hypothesis}`, and `{unknown}` (`main.tex:241`).
- `abstractTactic`: converts a raw tactic into its standardized template by indexing distinct
  variables in order of first appearance.
- `allInstantiations` and `cappedInstantiations`: enumerates all valid variable and hypothesis
  substitutions of an unknown-free template and applies the LeanNavigator top-`200` cap
  (`leanNavigatorMaxTemplates = 100`, `leanNavigatorMaxGeneratedTactics = 200`, `main.tex:245`).

## Main results

- `abstractTactic_rename_eq` and `templateEmbed_rename_eq`: injective variable renaming and
  arbitrary hypothesis renaming leave the template and any template-level embedding invariant
  (`main.tex:241–243`).
- `allInstantiations_length`: the number of instantiations of a template with `m` variable
  slots and `h` hypothesis slots over `V` variables and `H` hypotheses equals `V ^ m * H ^ h`
  (`main.tex:245`).
- `mem_allInstantiations_of_abstract`: every unknown-free tactic whose variables and hypotheses
  lie in the state context is recovered by instantiating its abstracted template.
- `cappedInstantiations_length_le`: truncating to `cap` (`200`) yields at most `cap` tactics.
-/

public section

namespace Papers.arxiv_2503_04772

universe u v w z

/-- Number of nearest-neighbor tactic templates retrieved from the FAISS index per state
(`main.tex:245`). -/
@[expose] def leanNavigatorMaxTemplates : ℕ := 100

/-- Maximum number of instantiated candidate tactics generated per state (`main.tex:245`). -/
@[expose] def leanNavigatorMaxGeneratedTactics : ℕ := 200

/-- A token inside a raw Lean tactic before template abstraction (`main.tex:241`). -/
inductive TacticToken (Sym : Type u) (Var : Type v) (Hyp : Type w) (Unk : Type z) where
  /-- A fixed tactic keyword, lemma name, or syntactic symbol (e.g., `rw`, `mul_comm`). -/
  | sym (c : Sym)
  /-- A bound or local variable name (e.g., `a`, `b`, `x`, `y`). -/
  | var (v : Var)
  /-- A local hypothesis identifier (e.g., `h`). -/
  | hyp (h : Hyp)
  /-- An unrecognized tactic fragment (`main.tex:241`). -/
  | unk (u : Unk)
  deriving DecidableEq

/-- A tokenized raw Lean tactic (`main.tex:239–241`). -/
abbrev RawTactic (Sym : Type u) (Var : Type v) (Hyp : Type w) (Unk : Type z) :=
  List (TacticToken Sym Var Hyp Unk)

/-- A token inside a standardized tactic template (`main.tex:241`). -/
inductive TemplateToken (Sym : Type u) where
  /-- Fixed keyword or lemma symbol preserved verbatim. -/
  | sym (c : Sym)
  /-- Indexed variable placeholder `{var0}`, `{var1}`, ... (`main.tex:241`). -/
  | varSlot (idx : ℕ)
  /-- Hypothesis placeholder `{hypothesis}` (`main.tex:241`). -/
  | hypSlot
  /-- Unrecognized fragment placeholder `{unknown}` (`main.tex:241`). -/
  | unkSlot
  deriving DecidableEq

/-- A standardized tactic template (`main.tex:241`). -/
abbrev TacticTemplate (Sym : Type u) := List (TemplateToken Sym)

/-! ### Renaming and canonical template abstraction (`main.tex:241–243`) -/

/-- Renames variable, hypothesis, and unknown tokens inside a single tactic token. -/
@[expose] def renameToken {Sym : Type u} {Var₁ Var₂ : Type v} {Hyp₁ Hyp₂ : Type w}
    {Unk₁ Unk₂ : Type z} (f : Var₁ → Var₂) (g : Hyp₁ → Hyp₂) (h : Unk₁ → Unk₂) :
    TacticToken Sym Var₁ Hyp₁ Unk₁ → TacticToken Sym Var₂ Hyp₂ Unk₂
  | .sym c => .sym c
  | .var v => .var (f v)
  | .hyp x => .hyp (g x)
  | .unk u => .unk (h u)

/-- Renames variables, hypotheses, and unknown fragments across a raw tactic. -/
@[expose] def renameTactic {Sym : Type u} {Var₁ Var₂ : Type v} {Hyp₁ Hyp₂ : Type w}
    {Unk₁ Unk₂ : Type z} (f : Var₁ → Var₂) (g : Hyp₁ → Hyp₂) (h : Unk₁ → Unk₂)
    (τ : RawTactic Sym Var₁ Hyp₁ Unk₁) : RawTactic Sym Var₂ Hyp₂ Unk₂ :=
  τ.map (renameToken f g h)

/-- Auxiliary accumulator for canonical first-appearance variable indexing. -/
@[expose] def abstractTacticAux {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] (seen : List Var) :
    RawTactic Sym Var Hyp Unk → TacticTemplate Sym
  | [] => []
  | .sym c :: rest => .sym c :: abstractTacticAux seen rest
  | .hyp _ :: rest => .hypSlot :: abstractTacticAux seen rest
  | .unk _ :: rest => .unkSlot :: abstractTacticAux seen rest
  | .var v :: rest =>
    if v ∈ seen then
      .varSlot (seen.idxOf v) :: abstractTacticAux seen rest
    else
      .varSlot seen.length :: abstractTacticAux (seen ++ [v]) rest

/-- Converts a raw Lean tactic into a standardized tactic template by replacing distinct
variables with `{var0}`, `{var1}`, ... in order of first occurrence, hypotheses with
`{hypothesis}`, and unrecognized fragments with `{unknown}` (`main.tex:241`). -/
@[expose] def abstractTactic {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] (τ : RawTactic Sym Var Hyp Unk) : TacticTemplate Sym :=
  abstractTacticAux [] τ

private theorem idxOf_map_of_injective {α : Type v} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : a = x
    · subst h
      simp
    · have h' : f a ≠ f x := fun heq ↦ h (hf heq)
      simp [beq_false_of_ne h, beq_false_of_ne h', ih]

private theorem abstractTacticAux_rename_eq {Sym : Type u} {Var₁ Var₂ : Type v}
    {Hyp₁ Hyp₂ : Type w} {Unk₁ Unk₂ : Type z} [DecidableEq Var₁] [DecidableEq Var₂]
    {f : Var₁ → Var₂} (hf : Function.Injective f) (g : Hyp₁ → Hyp₂) (h : Unk₁ → Unk₂)
    (seen : List Var₁) (τ : RawTactic Sym Var₁ Hyp₁ Unk₁) :
    abstractTacticAux (seen.map f) (renameTactic f g h τ) = abstractTacticAux seen τ := by
  induction τ generalizing seen with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | sym c =>
      simp only [renameTactic, List.map_cons, renameToken, abstractTacticAux]
      exact congrArg (.sym c :: ·) (ih seen)
    | hyp x =>
      simp only [renameTactic, List.map_cons, renameToken, abstractTacticAux]
      exact congrArg (.hypSlot :: ·) (ih seen)
    | unk u =>
      simp only [renameTactic, List.map_cons, renameToken, abstractTacticAux]
      exact congrArg (.unkSlot :: ·) (ih seen)
    | var v =>
      simp only [renameTactic, List.map_cons, renameToken, abstractTacticAux]
      have hmem : f v ∈ seen.map f ↔ v ∈ seen := List.mem_map_of_injective hf
      by_cases hv : v ∈ seen
      · have hfv : f v ∈ seen.map f := hmem.mpr hv
        simp only [hfv, hv, ↓reduceIte, idxOf_map_of_injective hf]
        exact congrArg (.varSlot (seen.idxOf v) :: ·) (ih seen)
      · have hfv : f v ∉ seen.map f := mt hmem.mp hv
        simp only [hfv, hv, ↓reduceIte, List.length_map]
        have hmap : (seen ++ [v]).map f = seen.map f ++ [f v] := by simp
        rw [← hmap]
        exact congrArg (.varSlot seen.length :: ·) (ih (seen ++ [v]))

/-- Standardization (α-invariance) of tactic templates (§3.3 `main.tex:241–243`): replacing
variables via any injective renaming and replacing hypotheses or unknown fragments arbitrarily
yields the exact same tactic template. -/
theorem abstractTactic_rename_eq {Sym : Type u} {Var₁ Var₂ : Type v} {Hyp₁ Hyp₂ : Type w}
    {Unk₁ Unk₂ : Type z} [DecidableEq Var₁] [DecidableEq Var₂]
    {f : Var₁ → Var₂} (hf : Function.Injective f) (g : Hyp₁ → Hyp₂) (h : Unk₁ → Unk₂)
    (τ : RawTactic Sym Var₁ Hyp₁ Unk₁) :
    abstractTactic (renameTactic f g h τ) = abstractTactic τ := by
  simpa only [abstractTactic, List.map_nil] using
    abstractTacticAux_rename_eq hf g h [] τ

/-- Embedding invariance (§3.3 `main.tex:243`): any embedding function applied to standardized
tactic templates produces identical embeddings for tactics differing only in variable and
hypothesis names. -/
theorem templateEmbed_rename_eq {Sym : Type u} {Var₁ Var₂ : Type v} {Hyp₁ Hyp₂ : Type w}
    {Unk₁ Unk₂ : Type z} {Emb : Type*} [DecidableEq Var₁] [DecidableEq Var₂]
    (embed : TacticTemplate Sym → Emb)
    {f : Var₁ → Var₂} (hf : Function.Injective f) (g : Hyp₁ → Hyp₂) (h : Unk₁ → Unk₂)
    (τ : RawTactic Sym Var₁ Hyp₁ Unk₁) :
    embed (abstractTactic (renameTactic f g h τ)) = embed (abstractTactic τ) :=
  congrArg embed (abstractTactic_rename_eq hf g h τ)

/-! ### Slot counting, exact instantiation, and top-200 capping (`main.tex:245`) -/

/-- Strict upper bound on variable placeholder indices in a template (equal to the number of
distinct variables when the template arises from `abstractTactic`). -/
@[expose] def varSlotBound {Sym : Type u} : TacticTemplate Sym → ℕ
  | [] => 0
  | .varSlot k :: rest => max (k + 1) (varSlotBound rest)
  | _ :: rest => varSlotBound rest

/-- Number of `{hypothesis}` placeholders occurring in a template. -/
@[expose] def hypSlotCount {Sym : Type u} : TacticTemplate Sym → ℕ
  | [] => 0
  | .hypSlot :: rest => hypSlotCount rest + 1
  | _ :: rest => hypSlotCount rest

/-- A template is unknown-free if it contains no `{unknown}` placeholder. -/
@[expose] def IsUnkFree {Sym : Type u} : TacticTemplate Sym → Prop
  | [] => True
  | .unkSlot :: _ => False
  | _ :: rest => IsUnkFree rest

/-- A raw tactic is unknown-free if it contains no `.unk` token. -/
@[expose] def RawTactic.IsUnkFree {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z} :
    RawTactic Sym Var Hyp Unk → Prop
  | [] => True
  | .unk _ :: _ => False
  | _ :: rest => RawTactic.IsUnkFree rest

private theorem abstractTacticAux_isUnkFree {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} [DecidableEq Var] (seen : List Var) (τ : RawTactic Sym Var Hyp Unk)
    (hτ : RawTactic.IsUnkFree τ) : IsUnkFree (abstractTacticAux seen τ) := by
  induction τ generalizing seen with
  | nil => trivial
  | cons tok rest ih =>
    cases tok with
    | sym _ => exact ih seen hτ
    | hyp _ => exact ih seen hτ
    | unk _ => exact False.elim hτ
    | var v =>
      simp only [abstractTacticAux]
      split_ifs
      · exact ih seen hτ
      · exact ih (seen ++ [v]) hτ

/-- Abstracting an unknown-free raw tactic yields an unknown-free template. -/
theorem abstractTactic_isUnkFree {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] {τ : RawTactic Sym Var Hyp Unk} (hτ : RawTactic.IsUnkFree τ) :
    IsUnkFree (abstractTactic τ) :=
  abstractTacticAux_isUnkFree [] τ hτ

/-- Auxiliary instantiation substituting variable and hypothesis functions into an unknown-free
template with an explicit variable-slot bound `m`. -/
@[expose] def instantiateAux {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    {m : ℕ} (σ : Fin m → Var) :
    (T : TacticTemplate Sym) → varSlotBound T ≤ m → IsUnkFree T →
      (Fin (hypSlotCount T) → Hyp) → RawTactic Sym Var Hyp Unk
  | [], _, _, _ => []
  | .sym c :: rest, hm, hu, η => .sym c :: instantiateAux σ rest hm hu η
  | .varSlot k :: rest, hm, hu, η =>
    have hk : k < m := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hm)
    have hrest : varSlotBound rest ≤ m := le_trans (le_max_right _ _) hm
    .var (σ ⟨k, hk⟩) :: instantiateAux σ rest hrest hu η
  | .hypSlot :: rest, hm, hu, η =>
    .hyp (η ⟨0, Nat.zero_lt_succ _⟩) ::
      instantiateAux σ rest hm hu (fun i ↦ η i.succ)
  | .unkSlot :: _, _, hu, _ => False.elim hu

/-- Instantiates an unknown-free template `T` with a variable assignment `σ` and hypothesis
assignment `η` (`main.tex:245`). -/
@[expose] def instantiateTemplate {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    (T : TacticTemplate Sym) (hu : IsUnkFree T)
    (σ : Fin (varSlotBound T) → Var) (η : Fin (hypSlotCount T) → Hyp) :
    RawTactic Sym Var Hyp Unk :=
  instantiateAux σ T le_rfl hu η

/-- Enumerates all `n`-tuples `Fin n → α` whose entries lie in `xs`. -/
@[expose] def vecTuples {α : Type v} : (n : ℕ) → List α → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, xs => xs.flatMap fun x ↦ (vecTuples n xs).map (Fin.cons x)

private theorem list_sum_replicate (n a : ℕ) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

/-- Exact count of `n`-tuples over a list of length `xs.length`: `xs.length ^ n`. -/
theorem vecTuples_length {α : Type v} (n : ℕ) (xs : List α) :
    (vecTuples n xs).length = xs.length ^ n := by
  induction n with
  | zero => simp [vecTuples]
  | succ n ih =>
    simp only [vecTuples, List.length_flatMap, List.length_map, ih, List.map_const',
      list_sum_replicate, Nat.pow_succ, Nat.mul_comm]

/-- Membership characterization for `vecTuples`: `f ∈ vecTuples n xs` iff every coordinate
of `f` belongs to `xs`. -/
theorem mem_vecTuples_iff {α : Type v} {n : ℕ} {xs : List α} {f : Fin n → α} :
    f ∈ vecTuples n xs ↔ ∀ i : Fin n, f i ∈ xs := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      simp only [vecTuples, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    simp only [vecTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases hx (fun j ↦ (ih.mp hg) j) i
    · intro hf
      refine ⟨f 0, hf 0, fun j ↦ f j.succ, ih.mpr (fun j ↦ hf j.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i

/-- All possible variable and hypothesis instantiations of an unknown-free template `T` over
context variables `vars` and context hypotheses `hyps` (`main.tex:245`). -/
@[expose] def allInstantiations {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    (T : TacticTemplate Sym) (hu : IsUnkFree T) (vars : List Var) (hyps : List Hyp) :
    List (RawTactic Sym Var Hyp Unk) :=
  (vecTuples (varSlotBound T) vars).flatMap fun σ ↦
    (vecTuples (hypSlotCount T) hyps).map fun η ↦ instantiateTemplate T hu σ η

/-- Combinatorial growth of placeholder instantiation (§3.3 `main.tex:245`): an unknown-free
template with variable-slot bound `m` and `h` hypothesis slots produces exactly
`vars.length ^ m * hyps.length ^ h` instantiations. -/
theorem allInstantiations_length {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    (T : TacticTemplate Sym) (hu : IsUnkFree T) (vars : List Var) (hyps : List Hyp) :
    (allInstantiations (Unk := Unk) T hu vars hyps).length =
      vars.length ^ varSlotBound T * hyps.length ^ hypSlotCount T := by
  simp only [allInstantiations, List.length_flatMap, List.length_map, vecTuples_length,
    List.map_const', list_sum_replicate]

/-! ### Round-trip completeness and top-200 candidate capping (`main.tex:245`) -/

/-- The ordered list of distinct variables accumulated while abstracting `τ` from initial
table `seen`. -/
@[expose] def seenVarsAux {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] (seen : List Var) : RawTactic Sym Var Hyp Unk → List Var
  | [] => seen
  | .var v :: rest =>
    if v ∈ seen then seenVarsAux seen rest else seenVarsAux (seen ++ [v]) rest
  | _ :: rest => seenVarsAux seen rest

private theorem prefix_seenVarsAux {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] (seen : List Var) (τ : RawTactic Sym Var Hyp Unk) :
    seen <+: seenVarsAux seen τ := by
  induction τ generalizing seen with
  | nil => exact List.prefix_refl seen
  | cons tok rest ih =>
    cases tok with
    | sym _ => exact ih seen
    | hyp _ => exact ih seen
    | unk _ => exact ih seen
    | var v =>
      simp only [seenVarsAux]
      split_ifs
      · exact ih seen
      · exact (List.prefix_append seen [v]).trans (ih (seen ++ [v]))

private theorem mem_seenVarsAux_iff {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    [DecidableEq Var] (seen : List Var) (τ : RawTactic Sym Var Hyp Unk) (w : Var) :
    w ∈ seenVarsAux seen τ ↔ w ∈ seen ∨ TacticToken.var w ∈ τ := by
  induction τ generalizing seen with
  | nil => simp [seenVarsAux]
  | cons tok rest ih =>
    cases tok with
    | sym c =>
      simpa [seenVarsAux] using ih seen
    | hyp x =>
      simpa [seenVarsAux] using ih seen
    | unk u =>
      simpa [seenVarsAux] using ih seen
    | var v =>
      simp only [seenVarsAux, List.mem_cons, TacticToken.var.injEq]
      split_ifs with hv
      · rw [ih seen]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hv
          · exact Or.inr h
      · rw [ih (seen ++ [v])]
        simp only [List.mem_append, List.mem_singleton]
        tauto

private theorem max_seen_varSlotBound_eq {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} [DecidableEq Var] (seen : List Var) (τ : RawTactic Sym Var Hyp Unk) :
    max seen.length (varSlotBound (abstractTacticAux seen τ)) = (seenVarsAux seen τ).length := by
  induction τ generalizing seen with
  | nil => simp [abstractTacticAux, varSlotBound, seenVarsAux]
  | cons tok rest ih =>
    cases tok with
    | sym _ => exact ih seen
    | hyp _ => exact ih seen
    | unk _ => exact ih seen
    | var v =>
      simp only [abstractTacticAux, seenVarsAux]
      split_ifs with hv
      · simp only [varSlotBound]
        have hlt : seen.idxOf v < seen.length := List.idxOf_lt_length_of_mem hv
        have hmax : max seen.length (max (seen.idxOf v + 1) (varSlotBound
            (abstractTacticAux seen rest))) =
            max seen.length (varSlotBound (abstractTacticAux seen rest)) := by omega
        rw [hmax, ih seen]
      · simp only [varSlotBound]
        have hlen : (seen ++ [v]).length = seen.length + 1 := by simp
        have hmax : max seen.length (max (seen.length + 1) (varSlotBound
            (abstractTacticAux (seen ++ [v]) rest))) =
            max (seen ++ [v]).length (varSlotBound (abstractTacticAux (seen ++ [v]) rest)) := by
          omega
        rw [hmax, ih (seen ++ [v])]

/-- The variable-slot bound of `abstractTactic τ` equals the exact number of distinct variables
occurring in `τ`. -/
theorem varSlotBound_abstractTactic_eq {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} [DecidableEq Var] (τ : RawTactic Sym Var Hyp Unk) :
    varSlotBound (abstractTactic τ) = (seenVarsAux [] τ).length := by
  simpa [abstractTactic] using max_seen_varSlotBound_eq ([] : List Var) τ

private theorem getElem_of_prefix {α : Type v} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    (i : ℕ) (hi : i < l₁.length) :
    l₂[i]'(Nat.lt_of_lt_of_le hi h.length_le) = l₁[i] := by
  rcases h with ⟨t, rfl⟩
  exact List.getElem_append_left hi

private theorem instantiateAux_congr {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} {m₁ m₂ : ℕ} {σ₁ : Fin m₁ → Var} {σ₂ : Fin m₂ → Var}
    (T : TacticTemplate Sym) (hm₁ : varSlotBound T ≤ m₁) (hm₂ : varSlotBound T ≤ m₂)
    (hu : IsUnkFree T) (η : Fin (hypSlotCount T) → Hyp)
    (hσ : ∀ (k : ℕ) (hk : k < varSlotBound T),
      σ₁ ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ = σ₂ ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩) :
    instantiateAux (Unk := Unk) σ₁ T hm₁ hu η = instantiateAux (Unk := Unk) σ₂ T hm₂ hu η := by
  induction T with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | sym c =>
      exact congrArg (.sym c :: ·) (ih hm₁ hm₂ hu η hσ)
    | unkSlot => exact False.elim hu
    | hypSlot =>
      exact congrArg (.hyp (η ⟨0, Nat.zero_lt_succ _⟩) :: ·)
        (ih hm₁ hm₂ hu (fun i ↦ η i.succ) hσ)
    | varSlot k =>
      have hk : k < varSlotBound (.varSlot k :: rest) :=
        Nat.lt_of_succ_le (le_max_left (k + 1) (varSlotBound rest))
      have hrest₁ : varSlotBound rest ≤ m₁ := le_trans (le_max_right _ _) hm₁
      have hrest₂ : varSlotBound rest ≤ m₂ := le_trans (le_max_right _ _) hm₂
      exact congrArg₂ List.cons (congrArg TacticToken.var (hσ k hk))
        (ih hrest₁ hrest₂ hu η fun j hj ↦
          hσ j (Nat.lt_of_lt_of_le hj (le_max_right _ _)))

private theorem exists_hypAssign_var_step {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} (full : List Var) (v : Var) (rest : RawTactic Sym Var Hyp Unk)
    (k : ℕ) (hk : k < full.length) (hget : full[k] = v)
    (T T' : TacticTemplate Sym) (hT : T = .varSlot k :: T')
    (hm : varSlotBound T ≤ full.length) (huT : IsUnkFree T) (huT' : IsUnkFree T')
    (ihRes : ∃ η : Fin (hypSlotCount T') → Hyp,
      (∀ i, TacticToken.hyp (η i) ∈ rest) ∧
      instantiateAux (Unk := Unk) (fun i : Fin full.length ↦ full[i.1])
        T' (le_trans (le_max_right _ _) (hT ▸ hm)) huT' η = rest) :
    ∃ η : Fin (hypSlotCount T) → Hyp,
      (∀ i, TacticToken.hyp (η i) ∈ TacticToken.var v :: rest) ∧
      instantiateAux (Unk := Unk) (fun i : Fin full.length ↦ full[i.1]) T hm huT η =
        .var v :: rest := by
  subst hT
  rcases ihRes with ⟨η, hηmem, hηeq⟩
  refine ⟨η, fun i ↦ List.mem_cons_of_mem _ (hηmem i), ?_⟩
  simp only [instantiateAux]
  exact congrArg₂ List.cons (congrArg TacticToken.var hget) hηeq

private theorem exists_hypAssign_instantiateAux {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} [DecidableEq Var] (full : List Var) (seen : List Var)
    (τ : RawTactic Sym Var Hyp Unk)
    (hpfx : seenVarsAux seen τ <+: full) (hu : RawTactic.IsUnkFree τ)
    (hm : varSlotBound (abstractTacticAux seen τ) ≤ full.length) :
    ∃ η : Fin (hypSlotCount (abstractTacticAux seen τ)) → Hyp,
      (∀ i, TacticToken.hyp (η i) ∈ τ) ∧
      instantiateAux (Unk := Unk) (fun i : Fin full.length ↦ full[i.1])
        (abstractTacticAux seen τ) hm (abstractTacticAux_isUnkFree seen τ hu) η = τ := by
  induction τ generalizing seen with
  | nil =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, rfl⟩
  | cons tok rest ih =>
    cases tok with
    | sym c =>
      rcases ih seen hpfx hu hm with ⟨η, hηmem, hηeq⟩
      refine ⟨η, fun i ↦ List.mem_cons_of_mem _ (hηmem i), ?_⟩
      simpa only [abstractTacticAux, instantiateAux] using congrArg (.sym c :: ·) hηeq
    | unk u => exact False.elim hu
    | hyp x =>
      have hm' : varSlotBound (abstractTacticAux seen rest) ≤ full.length := hm
      rcases ih seen hpfx hu hm' with ⟨η, hηmem, hηeq⟩
      refine ⟨Fin.cons x η, ?_, ?_⟩
      · intro i
        refine Fin.cases (List.mem_cons_self) (fun j ↦ List.mem_cons_of_mem _ (hηmem j)) i
      · simp only [abstractTacticAux, instantiateAux]
        exact congrArg (.hyp x :: ·) hηeq
    | var v =>
      simp only [seenVarsAux] at hpfx
      by_cases hv : v ∈ seen
      · simp only [hv, ↓reduceIte] at hpfx
        have hseen_pfx : seen <+: full := (prefix_seenVarsAux seen rest).trans hpfx
        have hidx_lt : seen.idxOf v < seen.length := List.idxOf_lt_length_of_mem hv
        have hk : seen.idxOf v < full.length := Nat.lt_of_lt_of_le hidx_lt hseen_pfx.length_le
        have hget : full[seen.idxOf v]'hk = v := by
          rw [getElem_of_prefix hseen_pfx _ hidx_lt]
          exact List.getElem_idxOf hidx_lt
        have hT : abstractTacticAux seen (.var v :: rest) =
            .varSlot (seen.idxOf v) :: abstractTacticAux seen rest := by
          simp only [abstractTacticAux, hv, ↓reduceIte]
        exact exists_hypAssign_var_step full v rest (seen.idxOf v) hk hget
          (abstractTacticAux seen (.var v :: rest)) (abstractTacticAux seen rest) hT hm
          (abstractTacticAux_isUnkFree seen (.var v :: rest) hu)
          (abstractTacticAux_isUnkFree seen rest hu)
          (ih seen hpfx hu (le_trans (le_max_right _ _) (hT ▸ hm)))
      · simp only [hv, ↓reduceIte] at hpfx
        have hseen_pfx : seen ++ [v] <+: full :=
          (prefix_seenVarsAux (seen ++ [v]) rest).trans hpfx
        have hidx_lt : seen.length < (seen ++ [v]).length := by simp
        have hk : seen.length < full.length := Nat.lt_of_lt_of_le hidx_lt hseen_pfx.length_le
        have hget : full[seen.length]'hk = v := by
          rw [getElem_of_prefix hseen_pfx _ hidx_lt]
          simp
        have hT : abstractTacticAux seen (.var v :: rest) =
            .varSlot seen.length :: abstractTacticAux (seen ++ [v]) rest := by
          simp only [abstractTacticAux, hv, ↓reduceIte]
        exact exists_hypAssign_var_step full v rest seen.length hk hget
          (abstractTacticAux seen (.var v :: rest)) (abstractTacticAux (seen ++ [v]) rest) hT hm
          (abstractTacticAux_isUnkFree seen (.var v :: rest) hu)
          (abstractTacticAux_isUnkFree (seen ++ [v]) rest hu)
          (ih (seen ++ [v]) hpfx hu (le_trans (le_max_right _ _) (hT ▸ hm)))

/-- Round-trip completeness of tactic templates (§3.3 `main.tex:241–245`): every unknown-free
tactic whose variables lie in `vars` and whose hypotheses lie in `hyps` appears among the
instantiations of its own abstracted template `abstractTactic τ`. -/
theorem mem_allInstantiations_of_abstract {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} [DecidableEq Var] {τ : RawTactic Sym Var Hyp Unk}
    (hu : RawTactic.IsUnkFree τ) {vars : List Var} {hyps : List Hyp}
    (hvars : ∀ v, TacticToken.var v ∈ τ → v ∈ vars)
    (hhyps : ∀ h, TacticToken.hyp h ∈ τ → h ∈ hyps) :
    τ ∈ allInstantiations (abstractTactic τ) (abstractTactic_isUnkFree hu) vars hyps := by
  let full := seenVarsAux [] τ
  have hlen : varSlotBound (abstractTactic τ) = full.length := varSlotBound_abstractTactic_eq τ
  let σ : Fin (varSlotBound (abstractTactic τ)) → Var :=
    fun i ↦ full[i.1]'(hlen ▸ i.2)
  have hσmem : σ ∈ vecTuples (varSlotBound (abstractTactic τ)) vars := by
    rw [mem_vecTuples_iff]
    intro i
    have hmem : full[i.1]'(hlen ▸ i.2) ∈ seenVarsAux [] τ := List.getElem_mem _
    rw [mem_seenVarsAux_iff] at hmem
    rcases hmem with hnil | hvar
    · cases hnil
    · exact hvars _ hvar
  rcases exists_hypAssign_instantiateAux full [] τ (List.prefix_refl full) hu (le_of_eq hlen) with
    ⟨η, hηmem, hηeq⟩
  have hηin : η ∈ vecTuples (hypSlotCount (abstractTacticAux [] τ)) hyps := by
    rw [mem_vecTuples_iff]
    intro i
    exact hhyps _ (hηmem i)
  simp only [allInstantiations, List.mem_flatMap, List.mem_map]
  refine ⟨σ, hσmem, η, hηin, ?_⟩
  simpa only [instantiateTemplate, abstractTactic] using
    (instantiateAux_congr (abstractTacticAux [] τ) le_rfl (le_of_eq hlen)
      (abstractTacticAux_isUnkFree [] τ hu) η (fun _ _ ↦ rfl)).trans hηeq

/-- Generates candidate tactics from a list of unknown-free retrieved templates and truncates
the result to at most `cap` tactics (`cap = leanNavigatorMaxGeneratedTactics = 200`,
`main.tex:245`). -/
@[expose] def cappedInstantiations {Sym : Type u} {Var : Type v} {Hyp : Type w} {Unk : Type z}
    (cap : ℕ) (templates : List { T : TacticTemplate Sym // IsUnkFree T })
    (vars : List Var) (hyps : List Hyp) : List (RawTactic Sym Var Hyp Unk) :=
  (templates.flatMap fun T ↦ allInstantiations T.1 T.2 vars hyps).take cap

/-- Truncating template instantiations to `cap` yields at most `cap` candidate tactics
(`main.tex:245`, instantiated at `cap = 200`). -/
theorem cappedInstantiations_length_le {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} (cap : ℕ) (templates : List { T : TacticTemplate Sym // IsUnkFree T })
    (vars : List Var) (hyps : List Hyp) :
    (cappedInstantiations (Unk := Unk) cap templates vars hyps).length ≤ cap := by
  simp only [cappedInstantiations, List.length_take]
  exact Nat.min_le_left _ _

/-- Every tactic emitted by `cappedInstantiations` is a valid instantiation of one of the
retrieved templates (`main.tex:245`). -/
theorem mem_cappedInstantiations_exists {Sym : Type u} {Var : Type v} {Hyp : Type w}
    {Unk : Type z} {cap : ℕ} {templates : List { T : TacticTemplate Sym // IsUnkFree T }}
    {vars : List Var} {hyps : List Hyp} {τ : RawTactic Sym Var Hyp Unk}
    (hτ : τ ∈ cappedInstantiations cap templates vars hyps) :
    ∃ T ∈ templates, τ ∈ allInstantiations T.1 T.2 vars hyps := by
  have hmem := List.mem_of_mem_take hτ
  exact List.mem_flatMap.mp hmem

end Papers.arxiv_2503_04772
