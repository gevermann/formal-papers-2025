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

public import Papers.arxiv_2508_13612.Labels
public import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Syntax, $\alpha$-Equivalence, Standardness, and Key Erasure of $\mathrm{CCSK}^{\mathrm{P}}$

Raw pre-processes, structural $\alpha$-equivalence under binder environments, $\alpha$-quotiented
processes `Papers.arxiv_2508_13612.Process`, active key sets, standardness, key erasure,
structural size, free names, channel-name swapping, and $\alpha$-conversion lemmas over an
arbitrary type `N` of channel names.

## Main declarations

- `Papers.arxiv_2508_13612.PreProcess`, `Papers.arxiv_2508_13612.PreProcess.AlphaRel`,
  `Papers.arxiv_2508_13612.PreProcess.AlphaEq`,
  `Papers.arxiv_2508_13612.PreProcess.alphaSetoid`: raw syntax of $\mathrm{CCSK}^{\mathrm{P}}$
  processes and the equivalence relation identifying $\alpha$-equivalent restrictions.
- `Papers.arxiv_2508_13612.Process`, `Papers.arxiv_2508_13612.Process.nil`,
  `Papers.arxiv_2508_13612.Process.pref`, `Papers.arxiv_2508_13612.Process.kpref`,
  `Papers.arxiv_2508_13612.Process.sum`, `Papers.arxiv_2508_13612.Process.par`,
  `Papers.arxiv_2508_13612.Process.nu`, `Papers.arxiv_2508_13612.Process.inductionOn`:
  $\alpha$-quotiented processes with constructors, structural induction, disjointness, and
  injectivity lemmas.
- `Papers.arxiv_2508_13612.Process.keys`, `Papers.arxiv_2508_13612.Process.IsStd`,
  `Papers.arxiv_2508_13612.Process.toStd`, `Papers.arxiv_2508_13612.Process.size`,
  `Papers.arxiv_2508_13612.Process.IsFree`, `Papers.arxiv_2508_13612.Process.swap`: active key
  sets, standardness ($\mathrm{keys}(X) = \emptyset$), key erasure, structural size, free channel
  names, and channel-name transpositions.
- `Papers.arxiv_2508_13612.Process.nu_alpha`, `Papers.arxiv_2508_13612.Process.nu_alpha_unused`,
  `Papers.arxiv_2508_13612.Process.nu_eq_nu_swap`,
  `Papers.arxiv_2508_13612.Process.nu_eq_self_iff`,
  `Papers.arxiv_2508_13612.Process.not_isFree_of_nu_eq`: $\alpha$-conversion and
  restriction-equality inversion principles.

## Source correspondence

- Section 2.1: processes $\mathbb{X}$ modulo $\alpha$-equivalence,
  `keys`, `IsStd`, and `toStd` (`arXiv:2508.13612v1`).
- Section 3.1: Beluga process syntax with HOAS restriction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_13612

universe u
variable {N : Type u}

/-! ### 1. Raw Pre-Processes and Structural Alpha-Equivalence -/

/-- Raw pre-processes of $\mathrm{CCSK}^{\mathrm{P}}$ over channel names `N`, prior to
identifying $\alpha$-equivalent restrictions. -/
inductive PreProcess (N : Type u) : Type u
  /-- Inactive process $\mathbf{0}$. -/
  | nil
  /-- Standard action prefix $\alpha.X$. -/
  | pref (α : Label N) (X : PreProcess N)
  /-- Keyed action prefix $\alpha[k].X$ recording an executed action with key `k`. -/
  | kpref (α : Label N) (k : Key) (X : PreProcess N)
  /-- Nondeterministic sum $X + Y$. -/
  | sum (X Y : PreProcess N)
  /-- Parallel composition $X \mid Y$. -/
  | par (X Y : PreProcess N)
  /-- Channel name restriction $X \setminus a$. -/
  | nu (a : N) (X : PreProcess N)
  deriving DecidableEq

namespace PreProcess

/-- Finite set of keys occurring in keyed prefixes of a raw pre-process. -/
def keys : PreProcess N → Finset Key
  | .nil => ∅
  | .pref _ X => X.keys
  | .kpref _ k X => insert k X.keys
  | .sum X Y => X.keys ∪ Y.keys
  | .par X Y => X.keys ∪ Y.keys
  | .nu _ X => X.keys

/-- Key erasure on raw pre-processes. -/
def toStd : PreProcess N → PreProcess N
  | .nil => .nil
  | .pref α X => .pref α X.toStd
  | .kpref α _ X => .pref α X.toStd
  | .sum X Y => .sum X.toStd Y.toStd
  | .par X Y => .par X.toStd Y.toStd
  | .nu a X => .nu a X.toStd

/-- Structural AST size of a raw pre-process. -/
def size : PreProcess N → ℕ
  | .nil => 1
  | .pref _ X => X.size + 1
  | .kpref _ _ X => X.size + 1
  | .sum X Y => X.size + Y.size + 1
  | .par X Y => X.size + Y.size + 1
  | .nu _ X => X.size + 1

private def tag : PreProcess N → Fin 6
  | .nil => 0
  | .pref _ _ => 1
  | .kpref _ _ _ => 2
  | .sum _ _ => 3
  | .par _ _ => 4
  | .nu _ _ => 5

/-- Predicate asserting that channel name `z` occurs free in a raw pre-process. -/
def IsFree (z : N) : PreProcess N → Prop
  | .nil => False
  | .pref α X => α.hasName z ∨ X.IsFree z
  | .kpref α _ X => α.hasName z ∨ X.IsFree z
  | .sum X Y => X.IsFree z ∨ Y.IsFree z
  | .par X Y => X.IsFree z ∨ Y.IsFree z
  | .nu a X => z ≠ a ∧ X.IsFree z

/-- Swaps channel names `a` and `b` throughout a raw pre-process (both free and bound). -/
def swap [DecidableEq N] (a b : N) : PreProcess N → PreProcess N
  | .nil => .nil
  | .pref α X => .pref (α.swap a b) (X.swap a b)
  | .kpref α k X => .kpref (α.swap a b) k (X.swap a b)
  | .sum X Y => .sum (X.swap a b) (Y.swap a b)
  | .par X Y => .par (X.swap a b) (Y.swap a b)
  | .nu c X => .nu (swapName a b c) (X.swap a b)

/-- Binder-context name matching relation for $\alpha$-equivalence under binder pairs `env`. -/
inductive NameEq : List (N × N) → N → N → Prop
  /-- Matching outermost bound names `(a, b)`. -/
  | head (env : List (N × N)) (a b : N) : NameEq ((a, b) :: env) a b
  /-- Skipping outermost binder `(a, b)` when both occurrences are distinct from `a` and `b`. -/
  | tail (env : List (N × N)) {a b x y : N} :
      x ≠ a → y ≠ b → NameEq env x y → NameEq ((a, b) :: env) x y
  /-- Free names match identically outside all binders. -/
  | free (x : N) : NameEq [] x x

/-- Label matching under binder pairs `env`. -/
inductive LabelAlpha : List (N × N) → Label N → Label N → Prop
  /-- Matching input labels under `env`. -/
  | inp {env : List (N × N)} {x y : N} : NameEq env x y → LabelAlpha env (.inp x) (.inp y)
  /-- Matching output labels under `env`. -/
  | out {env : List (N × N)} {x y : N} : NameEq env x y → LabelAlpha env (.out x) (.out y)
  /-- Silent labels $\tau$ match unconditionally. -/
  | tau (env : List (N × N)) : LabelAlpha env .tau .tau

/-- Structural $\alpha$-equivalence relation on raw pre-processes under binder pairs `env`. -/
inductive AlphaRel : List (N × N) → PreProcess N → PreProcess N → Prop
  /-- Inactive processes are $\alpha$-equivalent. -/
  | nil (env : List (N × N)) : AlphaRel env .nil .nil
  /-- Standard prefixes are $\alpha$-equivalent when their labels and continuations match. -/
  | pref {env : List (N × N)} {α β : Label N} {X Y : PreProcess N} :
      LabelAlpha env α β → AlphaRel env X Y → AlphaRel env (.pref α X) (.pref β Y)
  /-- Keyed prefixes are $\alpha$-equivalent when labels, keys, and continuations match. -/
  | kpref {env : List (N × N)} {α β : Label N} {k : Key} {X Y : PreProcess N} :
      LabelAlpha env α β → AlphaRel env X Y → AlphaRel env (.kpref α k X) (.kpref β k Y)
  /-- Sums are $\alpha$-equivalent componentwise. -/
  | sum {env : List (N × N)} {X₁ X₂ Y₁ Y₂ : PreProcess N} :
      AlphaRel env X₁ Y₁ → AlphaRel env X₂ Y₂ → AlphaRel env (.sum X₁ X₂) (.sum Y₁ Y₂)
  /-- Parallel compositions are $\alpha$-equivalent componentwise. -/
  | par {env : List (N × N)} {X₁ X₂ Y₁ Y₂ : PreProcess N} :
      AlphaRel env X₁ Y₁ → AlphaRel env X₂ Y₂ → AlphaRel env (.par X₁ X₂) (.par Y₁ Y₂)
  /-- Restrictions are $\alpha$-equivalent when bodies match under extended binder pair `(a, b)`. -/
  | nu {env : List (N × N)} {a b : N} {X Y : PreProcess N} :
      AlphaRel ((a, b) :: env) X Y → AlphaRel env (.nu a X) (.nu b Y)

/-- Top-level $\alpha$-equivalence relation on raw pre-processes. -/
def AlphaEq (X Y : PreProcess N) : Prop := AlphaRel [] X Y

private theorem nameEq_refl_diag (env : List (N × N))
    (hdiag : ∀ p ∈ env, p.1 = p.2) (x : N) : NameEq env x x := by
  classical
  induction env with
  | nil => exact .free x
  | cons p env ih =>
    rcases p with ⟨a, b⟩
    have hab : a = b := hdiag (a, b) List.mem_cons_self
    subst hab
    by_cases hx : x = a
    · subst hx; exact .head env x x
    · exact .tail env hx hx (ih fun q hq ↦ hdiag q (List.mem_cons_of_mem _ hq))

private theorem labelAlpha_refl_diag (env : List (N × N))
    (hdiag : ∀ p ∈ env, p.1 = p.2) (α : Label N) : LabelAlpha env α α := by
  cases α with
  | inp a => exact .inp (nameEq_refl_diag env hdiag a)
  | out a => exact .out (nameEq_refl_diag env hdiag a)
  | tau => exact .tau env

private theorem alphaRel_refl_diag :
    ∀ (env : List (N × N)), (∀ p ∈ env, p.1 = p.2) → ∀ (X : PreProcess N), AlphaRel env X X
  | env, _, .nil => .nil env
  | env, hdiag, .pref α X =>
    .pref (labelAlpha_refl_diag env hdiag α) (alphaRel_refl_diag env hdiag X)
  | env, hdiag, .kpref α _ X =>
    .kpref (labelAlpha_refl_diag env hdiag α) (alphaRel_refl_diag env hdiag X)
  | env, hdiag, .sum X Y =>
    .sum (alphaRel_refl_diag env hdiag X) (alphaRel_refl_diag env hdiag Y)
  | env, hdiag, .par X Y =>
    .par (alphaRel_refl_diag env hdiag X) (alphaRel_refl_diag env hdiag Y)
  | env, hdiag, .nu a X =>
    .nu (alphaRel_refl_diag ((a, a) :: env)
      (fun q hq ↦ (List.mem_cons.mp hq).elim (by rintro rfl; rfl) (hdiag q)) X)

/-- $\alpha$-equivalence is reflexive. -/
theorem alphaEq_refl (X : PreProcess N) : AlphaEq X X :=
  alphaRel_refl_diag [] (by simp) X

private theorem nameEq_symm {env : List (N × N)} {x y : N} (h : NameEq env x y) :
    NameEq (env.map fun p ↦ (p.2, p.1)) y x := by
  induction h with
  | head _ a b => exact .head _ b a
  | tail _ hxa hyb _ ih => exact .tail _ hyb hxa ih
  | free x => exact .free x

private theorem labelAlpha_symm {env : List (N × N)} {α β : Label N}
    (h : LabelAlpha env α β) : LabelAlpha (env.map fun p ↦ (p.2, p.1)) β α := by
  cases h with
  | inp h => exact .inp (nameEq_symm h)
  | out h => exact .out (nameEq_symm h)
  | tau => exact .tau _

private theorem alphaRel_symm {env : List (N × N)} {X Y : PreProcess N}
    (h : AlphaRel env X Y) : AlphaRel (env.map fun p ↦ (p.2, p.1)) Y X := by
  induction h with
  | nil => exact .nil _
  | pref hL _ ih => exact .pref (labelAlpha_symm hL) ih
  | kpref hL _ ih => exact .kpref (labelAlpha_symm hL) ih
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu _ ih => exact .nu ih

/-- $\alpha$-equivalence is symmetric. -/
theorem alphaEq_symm {X Y : PreProcess N} (h : AlphaEq X Y) : AlphaEq Y X :=
  alphaRel_symm h

private theorem nameEq_trans :
    ∀ {env₁₂ env₂₃ env₁₃ : List (N × N)},
      List.Forall₂ (fun p q ↦ p.2 = q.1) env₁₂ env₂₃ →
      env₁₃ = List.zipWith (fun p q ↦ (p.1, q.2)) env₁₂ env₂₃ →
      ∀ {x y z : N}, NameEq env₁₂ x y → NameEq env₂₃ y z → NameEq env₁₃ x z
  | [], [], [], .nil, rfl, x, _, _, h₁, h₂ => by cases h₁; cases h₂; exact .free x
  | (a, b) :: r₁₂, (b', c) :: r₂₃, _, .cons hbc hrest, rfl, _, _, _, h₁, h₂ => by
    dsimp at hbc; subst hbc
    cases h₁ with
    | head =>
      cases h₂ with
      | head => exact .head _ a c
      | tail _ hbb' => exact absurd rfl hbb'
    | tail _ hxa hyb h₁' =>
      cases h₂ with
      | head => exact absurd rfl hyb
      | tail _ _ hzc h₂' => exact .tail _ hxa hzc (nameEq_trans hrest rfl h₁' h₂')

private theorem labelAlpha_trans {env₁₂ env₂₃ env₁₃ : List (N × N)}
    (hf : List.Forall₂ (fun p q ↦ p.2 = q.1) env₁₂ env₂₃)
    (hz : env₁₃ = List.zipWith (fun p q ↦ (p.1, q.2)) env₁₂ env₂₃)
    {α β γ : Label N} (h₁ : LabelAlpha env₁₂ α β) (h₂ : LabelAlpha env₂₃ β γ) :
    LabelAlpha env₁₃ α γ := by
  cases h₁ with
  | inp h₁' => cases h₂ with | inp h₂' => exact .inp (nameEq_trans hf hz h₁' h₂')
  | out h₁' => cases h₂ with | out h₂' => exact .out (nameEq_trans hf hz h₁' h₂')
  | tau => cases h₂ with | tau => exact .tau _

private theorem alphaRel_trans :
    ∀ {env₁₂ env₂₃ env₁₃ : List (N × N)},
      List.Forall₂ (fun p q ↦ p.2 = q.1) env₁₂ env₂₃ →
      env₁₃ = List.zipWith (fun p q ↦ (p.1, q.2)) env₁₂ env₂₃ →
      ∀ {X Y Z : PreProcess N}, AlphaRel env₁₂ X Y → AlphaRel env₂₃ Y Z → AlphaRel env₁₃ X Z
  | _, _, _, _, _, _, _, _, .nil _, h₂ => by cases h₂; exact .nil _
  | _, _, _, hf, hz, _, _, _, .pref hL₁ hX₁, .pref hL₂ hX₂ =>
    .pref (labelAlpha_trans hf hz hL₁ hL₂) (alphaRel_trans hf hz hX₁ hX₂)
  | _, _, _, hf, hz, _, _, _, .kpref hL₁ hX₁, .kpref hL₂ hX₂ =>
    .kpref (labelAlpha_trans hf hz hL₁ hL₂) (alphaRel_trans hf hz hX₁ hX₂)
  | _, _, _, hf, hz, _, _, _, .sum h₁ h₂, .sum h₁' h₂' =>
    .sum (alphaRel_trans hf hz h₁ h₁') (alphaRel_trans hf hz h₂ h₂')
  | _, _, _, hf, hz, _, _, _, .par h₁ h₂, .par h₁' h₂' =>
    .par (alphaRel_trans hf hz h₁ h₁') (alphaRel_trans hf hz h₂ h₂')
  | _, _, _, hf, hz, _, _, _, .nu h₁, .nu h₂ =>
    .nu (alphaRel_trans (List.Forall₂.cons rfl hf) (by subst hz; rfl) h₁ h₂)

/-- $\alpha$-equivalence is transitive. -/
theorem alphaEq_trans {X Y Z : PreProcess N} (h₁ : AlphaEq X Y) (h₂ : AlphaEq Y Z) :
    AlphaEq X Z := alphaRel_trans .nil rfl h₁ h₂

/-- Equivalence relation on raw pre-processes identifying $\alpha$-equivalent terms. -/
def alphaSetoid (N : Type u) : Setoid (PreProcess N) where
  r := AlphaEq
  iseqv := ⟨alphaEq_refl, alphaEq_symm, alphaEq_trans⟩

private theorem keys_eq_of_alphaRel {env : List (N × N)} {X Y : PreProcess N}
    (h : AlphaRel env X Y) : X.keys = Y.keys := by
  induction h with
  | nil => rfl
  | pref _ _ ih => exact ih
  | kpref _ _ ih => exact congrArg (insert _) ih
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => exact congrArg₂ (· ∪ ·) ih₁ ih₂
  | nu _ ih => exact ih

private theorem alphaRel_toStd {env : List (N × N)} {X Y : PreProcess N}
    (h : AlphaRel env X Y) : AlphaRel env X.toStd Y.toStd := by
  induction h with
  | nil => exact .nil _
  | pref hL _ ih | kpref hL _ ih => exact .pref hL ih
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu _ ih => exact .nu ih

private theorem size_eq_of_alphaRel {env : List (N × N)} {X Y : PreProcess N}
    (h : AlphaRel env X Y) : X.size = Y.size := by
  induction h with
  | nil => rfl
  | pref _ _ ih | kpref _ _ ih | nu _ ih => exact congrArg (· + 1) ih
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ (· + ·) ih₁ ih₂)

private theorem tag_eq_of_alphaEq {X Y : PreProcess N} (h : AlphaEq X Y) :
    X.tag = Y.tag := by cases h <;> rfl

private theorem label_eq_of_labelAlpha_nil {α β : Label N} (h : LabelAlpha [] α β) : α = β := by
  cases h with
  | inp hn => cases hn; rfl
  | out hn => cases hn; rfl
  | tau => rfl

private theorem nameEq_not_mem_fst :
    ∀ {env : List (N × N)} {x y : N}, NameEq env x y →
      (∀ p ∈ env, x ≠ p.1) → x = y ∧ (∀ p ∈ env, y ≠ p.2)
  | _, _, _, .head _ _ _, h => absurd rfl (h _ List.mem_cons_self)
  | _, _, _, .tail _ _ hyb h', h => by
    obtain ⟨rfl, hr⟩ := nameEq_not_mem_fst h' fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨rfl, fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hyb) (hr q)⟩
  | _, x, _, .free _, _ => ⟨rfl, by simp⟩

private theorem nameEq_not_mem_snd :
    ∀ {env : List (N × N)} {x y : N}, NameEq env x y →
      (∀ p ∈ env, y ≠ p.2) → x = y ∧ (∀ p ∈ env, x ≠ p.1)
  | _, _, _, .head _ _ _, h => absurd rfl (h _ List.mem_cons_self)
  | _, _, _, .tail _ hxa _ h', h => by
    obtain ⟨rfl, hr⟩ := nameEq_not_mem_snd h' fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨rfl, fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hxa) (hr q)⟩
  | _, x, _, .free _, _ => ⟨rfl, by simp⟩

private theorem not_isFree_right_of_alphaRel :
    ∀ {env : List (N × N)} {X Y : PreProcess N}, AlphaRel env X Y →
      ∀ z : N, (∃ p ∈ env, z = p.1) → (∀ p ∈ env, z ≠ p.2) → ¬ Y.IsFree z
  | _, _, _, .nil _, _, _, _ => id
  | _, _, _, .pref hL hX, z, hz1, hz2 => by
    rintro (h | h)
    · cases hL with
      | inp hn | out hn =>
        cases h; obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := hz1
        exact (nameEq_not_mem_snd hn hz2).2 _ hmem (nameEq_not_mem_snd hn hz2).1
      | tau => exact h
    · exact not_isFree_right_of_alphaRel hX z hz1 hz2 h
  | _, _, _, .kpref hL hX, z, hz1, hz2 => by
    rintro (h | h)
    · cases hL with
      | inp hn | out hn =>
        cases h; obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := hz1
        exact (nameEq_not_mem_snd hn hz2).2 _ hmem (nameEq_not_mem_snd hn hz2).1
      | tau => exact h
    · exact not_isFree_right_of_alphaRel hX z hz1 hz2 h
  | _, _, _, .sum h₁ h₂, z, hz1, hz2 => by
    rintro (h | h)
    · exact not_isFree_right_of_alphaRel h₁ z hz1 hz2 h
    · exact not_isFree_right_of_alphaRel h₂ z hz1 hz2 h
  | _, _, _, .par h₁ h₂, z, hz1, hz2 => by
    rintro (h | h)
    · exact not_isFree_right_of_alphaRel h₁ z hz1 hz2 h
    · exact not_isFree_right_of_alphaRel h₂ z hz1 hz2 h
  | _, _, _, .nu (a := a) (b := b) h, z, hz1, hz2 => by
    classical
    rintro ⟨hzb, hY⟩
    by_cases hza : z = a
    · exact not_isFree_right_of_alphaRel h z ⟨(a, b), List.mem_cons_self, hza⟩
        (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hzb) (hz2 q)) hY
    · obtain ⟨p, hp, rfl⟩ := hz1
      exact not_isFree_right_of_alphaRel h p.1 ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
        (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hzb) (hz2 q)) hY

private theorem isFree_iff_of_alphaRel :
    ∀ {env : List (N × N)} {X Y : PreProcess N}, AlphaRel env X Y →
      ∀ z : N, (∀ p ∈ env, z ≠ p.1) → (∀ p ∈ env, z ≠ p.2) → (X.IsFree z ↔ Y.IsFree z)
  | _, _, _, .nil _, _, _, _ => Iff.rfl
  | _, _, _, .pref hL hX, z, h1, h2 => by
    refine or_congr ?_ (isFree_iff_of_alphaRel hX z h1 h2)
    cases hL with
    | inp hn | out hn =>
      exact ⟨fun h ↦ by cases h; exact (nameEq_not_mem_fst hn h1).1 ▸ rfl,
        fun h ↦ by cases h; exact (nameEq_not_mem_snd hn h2).1 ▸ rfl⟩
    | tau => exact Iff.rfl
  | _, _, _, .kpref hL hX, z, h1, h2 => by
    refine or_congr ?_ (isFree_iff_of_alphaRel hX z h1 h2)
    cases hL with
    | inp hn | out hn =>
      exact ⟨fun h ↦ by cases h; exact (nameEq_not_mem_fst hn h1).1 ▸ rfl,
        fun h ↦ by cases h; exact (nameEq_not_mem_snd hn h2).1 ▸ rfl⟩
    | tau => exact Iff.rfl
  | _, _, _, .sum h₁ h₂, z, h1, h2 =>
    or_congr (isFree_iff_of_alphaRel h₁ z h1 h2) (isFree_iff_of_alphaRel h₂ z h1 h2)
  | _, _, _, .par h₁ h₂, z, h1, h2 =>
    or_congr (isFree_iff_of_alphaRel h₁ z h1 h2) (isFree_iff_of_alphaRel h₂ z h1 h2)
  | _, _, _, .nu (a := a) (b := b) h, z, h1, h2 => by
    classical
    by_cases hza : z = a
    · subst hza
      by_cases hab : z = b
      · subst hab; simp [IsFree]
      · have hnr : ¬ PreProcess.IsFree z _ :=
          not_isFree_right_of_alphaRel h z ⟨(z, b), List.mem_cons_self, rfl⟩
            (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hab) (h2 q))
        simp [IsFree, hnr]
    · by_cases hzb : z = b
      · subst hzb
        have hnl : ¬ PreProcess.IsFree z _ :=
          not_isFree_right_of_alphaRel (alphaRel_symm h) z ⟨(z, a), List.mem_cons_self, rfl⟩
            (fun q hq ↦ by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hza
              · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'; exact h1 p hp)
        simp [IsFree, hnl]
      · simp only [IsFree, ne_eq, hza, not_false_eq_true, true_and, hzb]
        exact isFree_iff_of_alphaRel h z
          (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hza) (h1 q))
          (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hzb) (h2 q))

private theorem nameEq_swap_both [DecidableEq N] (c d : N) :
    ∀ {env : List (N × N)} {x y : N}, NameEq env x y →
      NameEq (env.map fun p ↦ (swapName c d p.1, swapName c d p.2))
        (swapName c d x) (swapName c d y)
  | _, _, _, .head _ _ _ => .head _ _ _
  | _, _, _, .tail _ hx hy h =>
    .tail _ (fun e ↦ hx (swapName_injective c d e)) (fun e ↦ hy (swapName_injective c d e))
      (nameEq_swap_both c d h)
  | _, _, _, .free _ => .free _

private theorem alphaRel_swap_both [DecidableEq N] (c d : N) {env : List (N × N)}
    {X Y : PreProcess N} (h : AlphaRel env X Y) :
    AlphaRel (env.map fun p ↦ (swapName c d p.1, swapName c d p.2)) (X.swap c d) (Y.swap c d) := by
  induction h with
  | nil => exact .nil _
  | pref hL _ ih =>
    refine .pref ?_ ih
    cases hL with
    | inp hn => exact .inp (nameEq_swap_both c d hn)
    | out hn => exact .out (nameEq_swap_both c d hn)
    | tau => exact .tau _
  | kpref hL _ ih =>
    refine .kpref ?_ ih
    cases hL with
    | inp hn => exact .inp (nameEq_swap_both c d hn)
    | out hn => exact .out (nameEq_swap_both c d hn)
    | tau => exact .tau _
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu _ ih => exact .nu ih

private theorem nameEq_swap_tail [DecidableEq N] (c a : N) :
    ∀ (env : List (N × N)) {x y : N}, NameEq (env ++ [(c, a)]) x y →
      NameEq (env.map fun p ↦ (swapName c a p.1, p.2)) (swapName c a x) y
  | [], _, _, h => by
    cases h with
    | head => simp only [List.map_nil, swapName_left]; exact .free a
    | tail _ hxc hya h' => cases h'; rw [swapName_of_ne hxc hya]; exact .free _
  | (_, e) :: env, _, _, h => by
    cases h with
    | head => exact .head _ _ e
    | tail _ hxd hye h' =>
      exact .tail _ (fun eq ↦ hxd (swapName_injective c a eq)) hye (nameEq_swap_tail c a env h')

private theorem alphaRel_swap_tail [DecidableEq N] (c a : N) :
    ∀ {env : List (N × N)} {X Y : PreProcess N}, AlphaRel (env ++ [(c, a)]) X Y →
      AlphaRel (env.map fun p ↦ (swapName c a p.1, p.2)) (X.swap c a) Y
  | _, _, _, .nil _ => .nil _
  | env, _, _, .pref hL hX => by
    refine .pref ?_ (alphaRel_swap_tail c a hX)
    cases hL with
    | inp hn => exact .inp (nameEq_swap_tail c a env hn)
    | out hn => exact .out (nameEq_swap_tail c a env hn)
    | tau => exact .tau _
  | env, _, _, .kpref hL hX => by
    refine .kpref ?_ (alphaRel_swap_tail c a hX)
    cases hL with
    | inp hn => exact .inp (nameEq_swap_tail c a env hn)
    | out hn => exact .out (nameEq_swap_tail c a env hn)
    | tau => exact .tau _
  | _, _, _, .sum h₁ h₂ => .sum (alphaRel_swap_tail c a h₁) (alphaRel_swap_tail c a h₂)
  | _, _, _, .par h₁ h₂ => .par (alphaRel_swap_tail c a h₁) (alphaRel_swap_tail c a h₂)
  | env, _, _, @AlphaRel.nu _ _ d e _ _ h =>
    .nu (alphaRel_swap_tail c a (env := (d, e) :: env) h)

private theorem alphaEq_nu_swap_of_eq [DecidableEq N] {c a : N} {P Q : PreProcess N}
    (h : AlphaEq (.nu c P) (.nu a Q)) : AlphaEq (P.swap c a) Q := by
  cases h with
  | nu h' => simpa [AlphaEq] using alphaRel_swap_tail c a (env := []) h'

private theorem nameEq_swap_of_env [DecidableEq N] (a b : N) :
    ∀ (env : List N) {x : N},
      ((∀ c ∈ env, x ≠ c) → x ≠ b) →
      NameEq (env.map (fun c ↦ (c, swapName a b c)) ++ [(a, b)]) x (swapName a b x)
  | [], x, hx => by
    by_cases hxa : x = a
    · subst hxa; simp only [List.map_nil, List.nil_append, swapName_left]; exact .head [] x b
    · have hxb : x ≠ b := hx fun _ h ↦ nomatch h
      rw [swapName_of_ne hxa hxb]; exact .tail [] hxa hxb (.free x)
  | c :: env, x, hx => by
    by_cases hxc : x = c
    · subst hxc; exact .head _ x (swapName a b x)
    · have hdx : swapName a b x ≠ swapName a b c := fun h ↦ hxc (swapName_injective a b h)
      exact .tail _ hxc hdx (nameEq_swap_of_env a b env fun hmem ↦
        hx fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ hxc) (hmem d))

private theorem alphaRel_nu_swap_env [DecidableEq N] (a b : N) :
    ∀ (env : List N) {X : PreProcess N},
      (X.IsFree b → b ∈ env) →
      AlphaRel (env.map (fun c ↦ (c, swapName a b c)) ++ [(a, b)]) X (X.swap a b)
  | _, .nil, _ => .nil _
  | env, .pref α X, hb => by
    refine .pref ?_ (alphaRel_nu_swap_env a b env fun hX ↦ hb (.inr hX))
    cases α with
    | inp x =>
      exact .inp (nameEq_swap_of_env a b env fun hmem heq ↦
        by subst heq; exact hmem x (hb (.inl (by simp))) rfl)
    | out x =>
      exact .out (nameEq_swap_of_env a b env fun hmem heq ↦
        by subst heq; exact hmem x (hb (.inl (by simp))) rfl)
    | tau => exact .tau _
  | env, .kpref α k X, hb => by
    refine .kpref ?_ (alphaRel_nu_swap_env a b env fun hX ↦ hb (.inr hX))
    cases α with
    | inp x =>
      exact .inp (nameEq_swap_of_env a b env fun hmem heq ↦
        by subst heq; exact hmem x (hb (.inl (by simp))) rfl)
    | out x =>
      exact .out (nameEq_swap_of_env a b env fun hmem heq ↦
        by subst heq; exact hmem x (hb (.inl (by simp))) rfl)
    | tau => exact .tau _
  | env, .sum X Y, hb =>
    .sum (alphaRel_nu_swap_env a b env fun hX ↦ hb (.inl hX))
      (alphaRel_nu_swap_env a b env fun hY ↦ hb (.inr hY))
  | env, .par X Y, hb =>
    .par (alphaRel_nu_swap_env a b env fun hX ↦ hb (.inl hX))
      (alphaRel_nu_swap_env a b env fun hY ↦ hb (.inr hY))
  | env, .nu c X, hb => by
    classical
    refine .nu (alphaRel_nu_swap_env a b (c :: env) fun hX ↦ ?_)
    by_cases hbc : b = c
    · subst hbc; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hb ⟨hbc, hX⟩)

private theorem alphaEq_nu_swap_fresh [DecidableEq N] {a b : N} {X : PreProcess N}
    (hb : ¬ X.IsFree b) : AlphaEq (.nu a X) (.nu b (X.swap a b)) :=
  .nu (alphaRel_nu_swap_env a b [] fun h ↦ absurd h hb)

private theorem nameEq_same_of_env (a b : N) :
    ∀ (env : List N) {x : N},
      ((∀ c ∈ env, x ≠ c) → x ≠ a ∧ x ≠ b) →
      NameEq (env.map (fun c ↦ (c, c)) ++ [(a, b)]) x x
  | [], x, hx => by
    obtain ⟨hxa, hxb⟩ := hx fun _ h ↦ nomatch h
    exact .tail [] hxa hxb (.free x)
  | c :: env, x, hx => by
    classical
    by_cases hxc : x = c
    · subst hxc; exact .head _ x x
    · exact .tail _ hxc hxc (nameEq_same_of_env a b env fun hmem ↦
        hx fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ hxc) (hmem d))

private theorem alphaRel_nu_unused (a b : N) :
    ∀ (env : List N) {X : PreProcess N},
      (X.IsFree a → a ∈ env) → (X.IsFree b → b ∈ env) →
      AlphaRel (env.map (fun c ↦ (c, c)) ++ [(a, b)]) X X
  | _, .nil, _, _ => .nil _
  | env, .pref α X, ha, hb => by
    refine .pref ?_ (alphaRel_nu_unused a b env (fun h ↦ ha (.inr h)) (fun h ↦ hb (.inr h)))
    cases α with
    | inp x =>
      exact .inp (nameEq_same_of_env a b env fun hmem ↦
        ⟨fun hxa ↦ by subst hxa; exact hmem x (ha (.inl (by simp))) rfl,
         fun hxb ↦ by subst hxb; exact hmem x (hb (.inl (by simp))) rfl⟩)
    | out x =>
      exact .out (nameEq_same_of_env a b env fun hmem ↦
        ⟨fun hxa ↦ by subst hxa; exact hmem x (ha (.inl (by simp))) rfl,
         fun hxb ↦ by subst hxb; exact hmem x (hb (.inl (by simp))) rfl⟩)
    | tau => exact .tau _
  | env, .kpref α k X, ha, hb => by
    refine .kpref ?_ (alphaRel_nu_unused a b env (fun h ↦ ha (.inr h)) (fun h ↦ hb (.inr h)))
    cases α with
    | inp x =>
      exact .inp (nameEq_same_of_env a b env fun hmem ↦
        ⟨fun hxa ↦ by subst hxa; exact hmem x (ha (.inl (by simp))) rfl,
         fun hxb ↦ by subst hxb; exact hmem x (hb (.inl (by simp))) rfl⟩)
    | out x =>
      exact .out (nameEq_same_of_env a b env fun hmem ↦
        ⟨fun hxa ↦ by subst hxa; exact hmem x (ha (.inl (by simp))) rfl,
         fun hxb ↦ by subst hxb; exact hmem x (hb (.inl (by simp))) rfl⟩)
    | tau => exact .tau _
  | env, .sum X Y, ha, hb =>
    .sum (alphaRel_nu_unused a b env (fun h ↦ ha (.inl h)) (fun h ↦ hb (.inl h)))
      (alphaRel_nu_unused a b env (fun h ↦ ha (.inr h)) (fun h ↦ hb (.inr h)))
  | env, .par X Y, ha, hb =>
    .par (alphaRel_nu_unused a b env (fun h ↦ ha (.inl h)) (fun h ↦ hb (.inl h)))
      (alphaRel_nu_unused a b env (fun h ↦ ha (.inr h)) (fun h ↦ hb (.inr h)))
  | env, .nu c X, ha, hb => by
    classical
    refine .nu (alphaRel_nu_unused a b (c :: env) (fun h ↦ ?_) (fun h ↦ ?_))
    · by_cases hac : a = c
      · subst hac; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ha ⟨hac, h⟩)
    · by_cases hbc : b = c
      · subst hbc; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hb ⟨hbc, h⟩)

private theorem alphaEq_nu_unused {a b : N} {X : PreProcess N}
    (ha : ¬ X.IsFree a) (hb : ¬ X.IsFree b) : AlphaEq (.nu a X) (.nu b X) :=
  .nu (alphaRel_nu_unused a b [] (fun h ↦ absurd h ha) (fun h ↦ absurd h hb))

private theorem swap_swap [DecidableEq N] (a b : N) (X : PreProcess N) :
    (X.swap a b).swap a b = X := by
  induction X with
  | nil => rfl
  | pref α X ih => simp [swap, ih]
  | kpref α k X ih => simp [swap, ih]
  | sum X Y ih₁ ih₂ => simp [swap, ih₁, ih₂]
  | par X Y ih₁ ih₂ => simp [swap, ih₁, ih₂]
  | nu c X ih => simp [swap, ih]

private theorem swap_self [DecidableEq N] (a : N) (X : PreProcess N) : X.swap a a = X := by
  induction X with
  | nil => rfl
  | pref α X ih => simp [swap, ih]
  | kpref α k X ih => simp [swap, ih]
  | sum X Y ih₁ ih₂ => simp [swap, ih₁, ih₂]
  | par X Y ih₁ ih₂ => simp [swap, ih₁, ih₂]
  | nu c X ih => simp [swap, ih]

private theorem keys_swap [DecidableEq N] (a b : N) (X : PreProcess N) :
    (X.swap a b).keys = X.keys := by
  induction X with
  | nil => rfl
  | pref _ _ ih => exact ih
  | kpref _ _ _ ih => simp [swap, keys, ih]
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => simp [swap, keys, ih₁, ih₂]
  | nu _ _ ih => exact ih

private theorem toStd_swap [DecidableEq N] (a b : N) (X : PreProcess N) :
    (X.swap a b).toStd = X.toStd.swap a b := by
  induction X with
  | nil => rfl
  | pref _ _ ih | kpref _ _ _ ih | nu _ _ ih => simp [swap, toStd, ih]
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => simp [swap, toStd, ih₁, ih₂]

private theorem size_swap [DecidableEq N] (a b : N) (X : PreProcess N) :
    (X.swap a b).size = X.size := by
  induction X with
  | nil => rfl
  | pref _ _ ih | kpref _ _ _ ih | nu _ _ ih => simp [swap, size, ih]
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => simp [swap, size, ih₁, ih₂]

private theorem isFree_toStd (z : N) (X : PreProcess N) : X.toStd.IsFree z ↔ X.IsFree z := by
  induction X with
  | nil => rfl
  | pref _ _ ih | kpref _ _ _ ih => simp [toStd, IsFree, ih]
  | sum _ _ ih₁ ih₂ | par _ _ ih₁ ih₂ => simp [toStd, IsFree, ih₁, ih₂]
  | nu _ _ ih => simp [toStd, IsFree, ih]

private theorem isFree_swap_iff [DecidableEq N] (a b z : N) (X : PreProcess N) :
    (X.swap a b).IsFree (swapName a b z) ↔ X.IsFree z := by
  induction X with
  | nil => rfl
  | pref α X ih | kpref α _ X ih =>
    simp [swap, IsFree, Label.hasName_swap_iff, ih]
  | sum X Y ih₁ ih₂ | par X Y ih₁ ih₂ => simp [swap, IsFree, ih₁, ih₂]
  | nu c X ih => simp [swap, IsFree, (swapName_injective a b).eq_iff, ih]

private theorem nameEq_append_diag (a : N) :
    ∀ {env : List (N × N)} {x y : N}, NameEq env x y → NameEq (env ++ [(a, a)]) x y
  | _, _, _, .head _ b c => .head _ b c
  | _, _, _, .tail _ hx hy h => .tail _ hx hy (nameEq_append_diag a h)
  | _, x, _, .free _ => by
    classical
    by_cases hxa : x = a
    · subst hxa; exact .head [] x x
    · exact .tail [] hxa hxa (.free x)

private theorem alphaRel_append_diag (a : N) {env : List (N × N)} {X Y : PreProcess N}
    (h : AlphaRel env X Y) : AlphaRel (env ++ [(a, a)]) X Y := by
  induction h with
  | nil => exact .nil _
  | pref hL _ ih =>
    refine .pref ?_ ih
    cases hL with
    | inp hn => exact .inp (nameEq_append_diag a hn)
    | out hn => exact .out (nameEq_append_diag a hn)
    | tau => exact .tau _
  | kpref hL _ ih =>
    refine .kpref ?_ ih
    cases hL with
    | inp hn => exact .inp (nameEq_append_diag a hn)
    | out hn => exact .out (nameEq_append_diag a hn)
    | tau => exact .tau _
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu _ ih => exact .nu ih

end PreProcess

/-! ### 2. Alpha-Quotiented Processes, Constructors, and Operations -/

/-- Processes of the reversible concurrent calculus $\mathrm{CCSK}^{\mathrm{P}}$ over channel
names `N`, quotiented by $\alpha$-equivalence of bound restriction names. -/
def Process (N : Type u) : Type u := Quotient (PreProcess.alphaSetoid N)

namespace Process

private def mk (X : PreProcess N) : Process N := Quotient.mk (PreProcess.alphaSetoid N) X

private theorem sound {X Y : PreProcess N} (h : PreProcess.AlphaEq X Y) :
    mk X = mk Y := Quotient.sound h

private theorem exact {X Y : PreProcess N} (h : mk X = mk Y) :
    PreProcess.AlphaEq X Y := Quotient.exact h

/-- Inactive process $\mathbf{0}$. -/
def nil : Process N := mk .nil
/-- Standard action prefix $\alpha.X$. -/
def pref (α : Label N) (X : Process N) : Process N :=
  Quotient.map (PreProcess.pref α)
    (fun _ _ h ↦ .pref (PreProcess.labelAlpha_refl_diag [] (by simp) α) h) X
/-- Keyed action prefix $\alpha[k].X$ recording an executed action with key `k`. -/
def kpref (α : Label N) (k : Key) (X : Process N) : Process N :=
  Quotient.map (PreProcess.kpref α k)
    (fun _ _ h ↦ .kpref (PreProcess.labelAlpha_refl_diag [] (by simp) α) h) X
/-- Nondeterministic sum $X + Y$. -/
def sum (X Y : Process N) : Process N :=
  Quotient.map₂ PreProcess.sum (fun _ _ h₁ _ _ h₂ ↦ .sum h₁ h₂) X Y
/-- Parallel composition $X \mid Y$. -/
def par (X Y : Process N) : Process N :=
  Quotient.map₂ PreProcess.par (fun _ _ h₁ _ _ h₂ ↦ .par h₁ h₂) X Y
/-- Channel name restriction $X \setminus a$, identifying $\alpha$-equivalent binders. -/
def nu (a : N) (X : Process N) : Process N :=
  Quotient.map (PreProcess.nu a)
    (fun _ _ h ↦ .nu (PreProcess.alphaRel_append_diag a h)) X

/-- Structural induction principle for $\alpha$-quotiented processes. -/
@[elab_as_elim]
theorem inductionOn {motive : Process N → Prop} (X : Process N)
    (nil : motive nil)
    (pref : ∀ α X, motive X → motive (pref α X))
    (kpref : ∀ α k X, motive X → motive (kpref α k X))
    (sum : ∀ X Y, motive X → motive Y → motive (sum X Y))
    (par : ∀ X Y, motive X → motive Y → motive (par X Y))
    (nu : ∀ a X, motive X → motive (nu a X)) : motive X := by
  refine Quotient.inductionOn X fun P ↦ ?_
  induction P with
  | nil => exact nil
  | pref α P ih => exact pref α (mk P) ih
  | kpref α k P ih => exact kpref α k (mk P) ih
  | sum P Q ih₁ ih₂ => exact sum (mk P) (mk Q) ih₁ ih₂
  | par P Q ih₁ ih₂ => exact par (mk P) (mk Q) ih₁ ih₂
  | nu a P ih => exact nu a (mk P) ih

private def tag : Process N → Fin 6 :=
  Quotient.lift PreProcess.tag (fun _ _ h ↦ PreProcess.tag_eq_of_alphaEq h)

private theorem tag_nil : (nil : Process N).tag = 0 := rfl
private theorem tag_pref (α : Label N) (X : Process N) : (pref α X).tag = 1 :=
  Quotient.inductionOn X fun _ ↦ rfl
private theorem tag_kpref (α : Label N) (k : Key) (X : Process N) : (kpref α k X).tag = 2 :=
  Quotient.inductionOn X fun _ ↦ rfl
private theorem tag_sum (X Y : Process N) : (sum X Y).tag = 3 :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
private theorem tag_par (X Y : Process N) : (par X Y).tag = 4 :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
private theorem tag_nu (a : N) (X : Process N) : (nu a X).tag = 5 :=
  Quotient.inductionOn X fun _ ↦ rfl

private theorem ne_of_tag {X Y : Process N} (h : X.tag ≠ Y.tag) : X ≠ Y :=
  fun heq ↦ h (congrArg tag heq)

section Disjointness
variable (α : Label N) (k : Key) (a : N) (X Y : Process N)
/-- `nil` is distinct from `pref α X`. -/
@[simp] theorem nil_ne_pref : nil ≠ pref α X := ne_of_tag (by rw [tag_nil, tag_pref]; decide)
/-- `nil` is distinct from `kpref α k X`. -/
@[simp] theorem nil_ne_kpref : nil ≠ kpref α k X := ne_of_tag (by rw [tag_nil, tag_kpref]; decide)
/-- `nil` is distinct from `sum X Y`. -/
@[simp] theorem nil_ne_sum : nil ≠ sum X Y := ne_of_tag (by rw [tag_nil, tag_sum]; decide)
/-- `nil` is distinct from `par X Y`. -/
@[simp] theorem nil_ne_par : nil ≠ par X Y := ne_of_tag (by rw [tag_nil, tag_par]; decide)
/-- `nil` is distinct from `nu a X`. -/
@[simp] theorem nil_ne_nu : nil ≠ nu a X := ne_of_tag (by rw [tag_nil, tag_nu]; decide)
/-- `pref α X` is distinct from `nil`. -/
@[simp] theorem pref_ne_nil : pref α X ≠ nil := ne_of_tag (by rw [tag_pref, tag_nil]; decide)
/-- `kpref α k X` is distinct from `nil`. -/
@[simp] theorem kpref_ne_nil : kpref α k X ≠ nil := ne_of_tag (by rw [tag_kpref, tag_nil]; decide)
/-- `sum X Y` is distinct from `nil`. -/
@[simp] theorem sum_ne_nil : sum X Y ≠ nil := ne_of_tag (by rw [tag_sum, tag_nil]; decide)
/-- `par X Y` is distinct from `nil`. -/
@[simp] theorem par_ne_nil : par X Y ≠ nil := ne_of_tag (by rw [tag_par, tag_nil]; decide)
/-- `nu a X` is distinct from `nil`. -/
@[simp] theorem nu_ne_nil : nu a X ≠ nil := ne_of_tag (by rw [tag_nu, tag_nil]; decide)
end Disjointness

section DisjointnessPairs
variable (α β : Label N) (k : Key) (a : N) (X Y Z W : Process N)
/-- `pref` is distinct from `kpref`. -/
@[simp] theorem pref_ne_kpref : pref α X ≠ kpref β k Y :=
  ne_of_tag (by rw [tag_pref, tag_kpref]; decide)
/-- `pref` is distinct from `sum`. -/
@[simp] theorem pref_ne_sum : pref α X ≠ sum Y Z :=
  ne_of_tag (by rw [tag_pref, tag_sum]; decide)
/-- `pref` is distinct from `par`. -/
@[simp] theorem pref_ne_par : pref α X ≠ par Y Z :=
  ne_of_tag (by rw [tag_pref, tag_par]; decide)
/-- `pref` is distinct from `nu`. -/
@[simp] theorem pref_ne_nu : pref α X ≠ nu a Y :=
  ne_of_tag (by rw [tag_pref, tag_nu]; decide)
/-- `kpref` is distinct from `pref`. -/
@[simp] theorem kpref_ne_pref : kpref α k X ≠ pref β Y :=
  ne_of_tag (by rw [tag_kpref, tag_pref]; decide)
/-- `kpref` is distinct from `sum`. -/
@[simp] theorem kpref_ne_sum : kpref α k X ≠ sum Y Z :=
  ne_of_tag (by rw [tag_kpref, tag_sum]; decide)
/-- `kpref` is distinct from `par`. -/
@[simp] theorem kpref_ne_par : kpref α k X ≠ par Y Z :=
  ne_of_tag (by rw [tag_kpref, tag_par]; decide)
/-- `kpref` is distinct from `nu`. -/
@[simp] theorem kpref_ne_nu : kpref α k X ≠ nu a Y :=
  ne_of_tag (by rw [tag_kpref, tag_nu]; decide)
/-- `sum` is distinct from `pref`. -/
@[simp] theorem sum_ne_pref : sum X Y ≠ pref α Z :=
  ne_of_tag (by rw [tag_sum, tag_pref]; decide)
/-- `sum` is distinct from `kpref`. -/
@[simp] theorem sum_ne_kpref : sum X Y ≠ kpref α k Z :=
  ne_of_tag (by rw [tag_sum, tag_kpref]; decide)
/-- `sum` is distinct from `par`. -/
@[simp] theorem sum_ne_par : sum X Y ≠ par Z W :=
  ne_of_tag (by rw [tag_sum, tag_par]; decide)
/-- `sum` is distinct from `nu`. -/
@[simp] theorem sum_ne_nu : sum X Y ≠ nu a Z :=
  ne_of_tag (by rw [tag_sum, tag_nu]; decide)
/-- `par` is distinct from `pref`. -/
@[simp] theorem par_ne_pref : par X Y ≠ pref α Z :=
  ne_of_tag (by rw [tag_par, tag_pref]; decide)
/-- `par` is distinct from `kpref`. -/
@[simp] theorem par_ne_kpref : par X Y ≠ kpref α k Z :=
  ne_of_tag (by rw [tag_par, tag_kpref]; decide)
/-- `par` is distinct from `sum`. -/
@[simp] theorem par_ne_sum : par X Y ≠ sum Z W :=
  ne_of_tag (by rw [tag_par, tag_sum]; decide)
/-- `par` is distinct from `nu`. -/
@[simp] theorem par_ne_nu : par X Y ≠ nu a Z :=
  ne_of_tag (by rw [tag_par, tag_nu]; decide)
/-- `nu` is distinct from `pref`. -/
@[simp] theorem nu_ne_pref : nu a X ≠ pref α Y :=
  ne_of_tag (by rw [tag_nu, tag_pref]; decide)
/-- `nu` is distinct from `kpref`. -/
@[simp] theorem nu_ne_kpref : nu a X ≠ kpref α k Y :=
  ne_of_tag (by rw [tag_nu, tag_kpref]; decide)
/-- `nu` is distinct from `sum`. -/
@[simp] theorem nu_ne_sum : nu a X ≠ sum Y Z :=
  ne_of_tag (by rw [tag_nu, tag_sum]; decide)
/-- `nu` is distinct from `par`. -/
@[simp] theorem nu_ne_par : nu a X ≠ par Y Z :=
  ne_of_tag (by rw [tag_nu, tag_par]; decide)
end DisjointnessPairs

/-- Injectivity of `Process.pref`. -/
theorem pref.inj {α₁ α₂ : Label N} {X₁ X₂ : Process N}
    (h : pref α₁ X₁ = pref α₂ X₂) : α₁ = α₂ ∧ X₁ = X₂ := by
  refine Quotient.inductionOn₂ X₁ X₂ (fun P₁ P₂ h ↦ ?_) h
  cases exact h with
  | pref hL hP => exact ⟨PreProcess.label_eq_of_labelAlpha_nil hL, sound hP⟩

/-- Two `pref` processes are equal iff their labels and continuations are equal. -/
@[simp] theorem pref_eq_iff {α₁ α₂ : Label N} {X₁ X₂ : Process N} :
    pref α₁ X₁ = pref α₂ X₂ ↔ α₁ = α₂ ∧ X₁ = X₂ :=
  ⟨pref.inj, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- Injectivity of `Process.kpref`. -/
theorem kpref.inj {α₁ α₂ : Label N} {k₁ k₂ : Key} {X₁ X₂ : Process N}
    (h : kpref α₁ k₁ X₁ = kpref α₂ k₂ X₂) : α₁ = α₂ ∧ k₁ = k₂ ∧ X₁ = X₂ := by
  refine Quotient.inductionOn₂ X₁ X₂ (fun P₁ P₂ h ↦ ?_) h
  cases exact h with
  | kpref hL hP => exact ⟨PreProcess.label_eq_of_labelAlpha_nil hL, rfl, sound hP⟩

/-- Two `kpref` processes are equal iff their labels, keys, and continuations are equal. -/
@[simp] theorem kpref_eq_iff {α₁ α₂ : Label N} {k₁ k₂ : Key} {X₁ X₂ : Process N} :
    kpref α₁ k₁ X₁ = kpref α₂ k₂ X₂ ↔ α₁ = α₂ ∧ k₁ = k₂ ∧ X₁ = X₂ :=
  ⟨kpref.inj, fun ⟨h₁, h₂, h₃⟩ ↦ h₁ ▸ h₂ ▸ h₃ ▸ rfl⟩

/-- Injectivity of `Process.sum`. -/
theorem sum.inj {X₁ Y₁ X₂ Y₂ : Process N}
    (h : sum X₁ Y₁ = sum X₂ Y₂) : X₁ = X₂ ∧ Y₁ = Y₂ := by
  refine Quotient.inductionOn₂ X₁ Y₁ (fun P₁ Q₁ h ↦ ?_) h
  refine Quotient.inductionOn₂ X₂ Y₂ (fun P₂ Q₂ h ↦ ?_) h
  cases exact h with
  | sum hP hQ => exact ⟨sound hP, sound hQ⟩

/-- Two `sum` processes are equal iff both summands are equal. -/
@[simp] theorem sum_eq_iff {X₁ Y₁ X₂ Y₂ : Process N} :
    sum X₁ Y₁ = sum X₂ Y₂ ↔ X₁ = X₂ ∧ Y₁ = Y₂ :=
  ⟨sum.inj, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- Injectivity of `Process.par`. -/
theorem par.inj {X₁ Y₁ X₂ Y₂ : Process N}
    (h : par X₁ Y₁ = par X₂ Y₂) : X₁ = X₂ ∧ Y₁ = Y₂ := by
  refine Quotient.inductionOn₂ X₁ Y₁ (fun P₁ Q₁ h ↦ ?_) h
  refine Quotient.inductionOn₂ X₂ Y₂ (fun P₂ Q₂ h ↦ ?_) h
  cases exact h with
  | par hP hQ => exact ⟨sound hP, sound hQ⟩

/-- Two `par` processes are equal iff both components are equal. -/
@[simp] theorem par_eq_iff {X₁ Y₁ X₂ Y₂ : Process N} :
    par X₁ Y₁ = par X₂ Y₂ ↔ X₁ = X₂ ∧ Y₁ = Y₂ :=
  ⟨par.inj, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- Finite set $\mathrm{keys}(X)$ of keys occurring in keyed prefixes of a process `X`. -/
def keys : Process N → Finset Key :=
  Quotient.lift PreProcess.keys (fun _ _ h ↦ PreProcess.keys_eq_of_alphaRel h)

/-- The inactive process contains no keys. -/
@[simp] theorem keys_nil : (nil : Process N).keys = ∅ := by rfl
/-- A standard prefix adds no keys to its continuation. -/
@[simp] theorem keys_pref (α : Label N) (X : Process N) : (pref α X).keys = X.keys :=
  Quotient.inductionOn X fun _ ↦ rfl
/-- A keyed prefix inserts its key `k` into the key set of its continuation. -/
@[simp] theorem keys_kpref (α : Label N) (k : Key) (X : Process N) :
    (kpref α k X).keys = insert k X.keys := Quotient.inductionOn X fun _ ↦ rfl
/-- The key set of a sum is the union of the key sets of its summands. -/
@[simp] theorem keys_sum (X Y : Process N) : (sum X Y).keys = X.keys ∪ Y.keys :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- The key set of a parallel composition is the union of the key sets of its components. -/
@[simp] theorem keys_par (X Y : Process N) : (par X Y).keys = X.keys ∪ Y.keys :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Channel restriction preserves the set of keys of the underlying process. -/
@[simp] theorem keys_nu (a : N) (X : Process N) : (nu a X).keys = X.keys :=
  Quotient.inductionOn X fun _ ↦ rfl

/-- A process `X` is *standard* ($\mathrm{std}(X)$) when no keys occur in `X`. -/
def IsStd (X : Process N) : Prop := X.keys = ∅

/-- Unfolding characterization of `Process.IsStd` via `X.keys = ∅`. -/
theorem isStd_def (X : Process N) : X.IsStd ↔ X.keys = ∅ := Iff.rfl
/-- A standard process has empty key set. -/
theorem IsStd.keys_eq_empty {X : Process N} (h : X.IsStd) : X.keys = ∅ := h
/-- The inactive process `nil` is standard. -/
@[simp] theorem isStd_nil : (nil : Process N).IsStd := by rw [isStd_def, keys_nil]
/-- A standard prefix `pref α X` is standard if and only if `X` is standard. -/
@[simp] theorem isStd_pref (α : Label N) (X : Process N) : (pref α X).IsStd ↔ X.IsStd := by
  simp [IsStd]
/-- A keyed prefix `kpref α k X` is never standard. -/
@[simp] theorem isStd_kpref (α : Label N) (k : Key) (X : Process N) :
    ¬ (kpref α k X).IsStd := by simp [IsStd]
/-- A sum `sum X Y` is standard if and only if both `X` and `Y` are standard. -/
@[simp] theorem isStd_sum (X Y : Process N) : (sum X Y).IsStd ↔ X.IsStd ∧ Y.IsStd := by
  simp [IsStd]
/-- A parallel composition `par X Y` is standard if and only if both `X` and `Y` are standard. -/
@[simp] theorem isStd_par (X Y : Process N) : (par X Y).IsStd ↔ X.IsStd ∧ Y.IsStd := by
  simp [IsStd]
/-- A restricted process `nu a X` is standard if and only if `X` is standard. -/
@[simp] theorem isStd_nu (a : N) (X : Process N) : (nu a X).IsStd ↔ X.IsStd := by
  simp [IsStd]
/-- No key belongs to the key set of a standard process. -/
theorem IsStd.not_mem_keys {X : Process N} (h : X.IsStd) (k : Key) : k ∉ X.keys := by
  simp [h.keys_eq_empty]
/-- A process is standard if and only if no key belongs to its key set. -/
theorem isStd_iff_forall_not_mem_keys {X : Process N} : X.IsStd ↔ ∀ k, k ∉ X.keys := by
  simp [IsStd, Finset.eq_empty_iff_forall_notMem]

/-- Key-erasure map converting any process into a standard process by replacing every keyed prefix
$\alpha[k].X$ with the corresponding unkeyed prefix $\alpha.\mathrm{toStd}(X)$. -/
def toStd : Process N → Process N :=
  Quotient.map PreProcess.toStd (fun _ _ h ↦ PreProcess.alphaRel_toStd h)

/-- Key erasure fixes `nil`. -/
@[simp] theorem toStd_nil : (nil : Process N).toStd = nil := by rfl
/-- Key erasure commutes with `pref`. -/
@[simp] theorem toStd_pref (α : Label N) (X : Process N) : (pref α X).toStd = pref α X.toStd :=
  Quotient.inductionOn X fun _ ↦ rfl
/-- Key erasure turns `kpref α k X` into `pref α X.toStd`. -/
@[simp] theorem toStd_kpref (α : Label N) (k : Key) (X : Process N) :
    (kpref α k X).toStd = pref α X.toStd := Quotient.inductionOn X fun _ ↦ rfl
/-- Key erasure distributes over `sum`. -/
@[simp] theorem toStd_sum (X Y : Process N) : (sum X Y).toStd = sum X.toStd Y.toStd :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Key erasure distributes over `par`. -/
@[simp] theorem toStd_par (X Y : Process N) : (par X Y).toStd = par X.toStd Y.toStd :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Key erasure commutes with `nu`. -/
@[simp] theorem toStd_nu (a : N) (X : Process N) : (nu a X).toStd = nu a X.toStd :=
  Quotient.inductionOn X fun _ ↦ rfl
/-- The key erasure `X.toStd` of any process `X` is standard. -/
@[simp] theorem isStd_toStd (X : Process N) : X.toStd.IsStd := by
  induction X using Process.inductionOn <;> simp [*]
/-- The key erasure `X.toStd` of any process `X` has empty key set. -/
@[simp] theorem keys_toStd (X : Process N) : X.toStd.keys = ∅ := (isStd_toStd X).keys_eq_empty
/-- Key erasure leaves every standard process unchanged. -/
theorem toStd_eq_self_of_isStd {X : Process N} (h : X.IsStd) : X.toStd = X := by
  induction X using Process.inductionOn <;> simp_all
/-- Key erasure is idempotent. -/
@[simp] theorem toStd_toStd (X : Process N) : X.toStd.toStd = X.toStd :=
  toStd_eq_self_of_isStd (isStd_toStd X)
/-- A process is fixed by `toStd` if and only if it is standard. -/
theorem toStd_eq_self_iff {X : Process N} : X.toStd = X ↔ X.IsStd :=
  ⟨fun h ↦ h ▸ isStd_toStd X, toStd_eq_self_of_isStd⟩

/-- Structural AST size of an $\alpha$-quotiented process. -/
def size : Process N → ℕ :=
  Quotient.lift PreProcess.size (fun _ _ h ↦ PreProcess.size_eq_of_alphaRel h)

/-- Size of `nil`. -/
@[simp] theorem size_nil : (nil : Process N).size = 1 := by rfl
/-- Size of `pref`. -/
@[simp] theorem size_pref (α : Label N) (X : Process N) : (pref α X).size = X.size + 1 :=
  Quotient.inductionOn X fun _ ↦ rfl
/-- Size of `kpref`. -/
@[simp] theorem size_kpref (α : Label N) (k : Key) (X : Process N) :
    (kpref α k X).size = X.size + 1 := Quotient.inductionOn X fun _ ↦ rfl
/-- Size of `sum`. -/
@[simp] theorem size_sum (X Y : Process N) : (sum X Y).size = X.size + Y.size + 1 :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Size of `par`. -/
@[simp] theorem size_par (X Y : Process N) : (par X Y).size = X.size + Y.size + 1 :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Size of `nu`. -/
@[simp] theorem size_nu (a : N) (X : Process N) : (nu a X).size = X.size + 1 :=
  Quotient.inductionOn X fun _ ↦ rfl

/-- Predicate asserting that channel name `z` occurs free in a process `X`. -/
def IsFree (z : N) (X : Process N) : Prop :=
  Quotient.lift (PreProcess.IsFree z)
    (fun _ _ h ↦ propext (PreProcess.isFree_iff_of_alphaRel h z (by simp) (by simp))) X

/-- `nil` has no free names. -/
@[simp] theorem isFree_nil (z : N) : ¬ (nil : Process N).IsFree z := id
/-- Free names of `pref α X`. -/
@[simp] theorem isFree_pref (z : N) (α : Label N) (X : Process N) :
    (pref α X).IsFree z ↔ α.hasName z ∨ X.IsFree z := Quotient.inductionOn X fun _ ↦ Iff.rfl
/-- Free names of `kpref α k X`. -/
@[simp] theorem isFree_kpref (z : N) (α : Label N) (k : Key) (X : Process N) :
    (kpref α k X).IsFree z ↔ α.hasName z ∨ X.IsFree z := Quotient.inductionOn X fun _ ↦ Iff.rfl
/-- Free names of `sum X Y`. -/
@[simp] theorem isFree_sum (z : N) (X Y : Process N) :
    (sum X Y).IsFree z ↔ X.IsFree z ∨ Y.IsFree z := Quotient.inductionOn₂ X Y fun _ _ ↦ Iff.rfl
/-- Free names of `par X Y`. -/
@[simp] theorem isFree_par (z : N) (X Y : Process N) :
    (par X Y).IsFree z ↔ X.IsFree z ∨ Y.IsFree z := Quotient.inductionOn₂ X Y fun _ _ ↦ Iff.rfl
/-- Free names of `nu a X`. -/
@[simp] theorem isFree_nu (z a : N) (X : Process N) :
    (nu a X).IsFree z ↔ z ≠ a ∧ X.IsFree z := Quotient.inductionOn X fun _ ↦ Iff.rfl
/-- Key erasure preserves free names. -/
@[simp] theorem isFree_toStd (z : N) (X : Process N) : X.toStd.IsFree z ↔ X.IsFree z :=
  Quotient.inductionOn X fun P ↦ PreProcess.isFree_toStd z P

/-- Swaps channel names `a` and `b` throughout an $\alpha$-quotiented process. -/
def swap [DecidableEq N] (a b : N) : Process N → Process N :=
  Quotient.map (PreProcess.swap a b) fun _ _ h ↦ show PreProcess.AlphaEq _ _ by
    simpa [PreProcess.AlphaEq] using PreProcess.alphaRel_swap_both a b h

/-- Swapping leaves `nil` unchanged. -/
@[simp] theorem swap_nil [DecidableEq N] (a b : N) : (nil : Process N).swap a b = nil := by rfl
/-- Swapping commutes with `pref`. -/
@[simp] theorem swap_pref [DecidableEq N] (a b : N) (α : Label N) (X : Process N) :
    (pref α X).swap a b = pref (α.swap a b) (X.swap a b) := Quotient.inductionOn X fun _ ↦ rfl
/-- Swapping commutes with `kpref`. -/
@[simp] theorem swap_kpref [DecidableEq N] (a b : N) (α : Label N) (k : Key) (X : Process N) :
    (kpref α k X).swap a b = kpref (α.swap a b) k (X.swap a b) :=
  Quotient.inductionOn X fun _ ↦ rfl
/-- Swapping distributes over `sum`. -/
@[simp] theorem swap_sum [DecidableEq N] (a b : N) (X Y : Process N) :
    (sum X Y).swap a b = sum (X.swap a b) (Y.swap a b) :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Swapping distributes over `par`. -/
@[simp] theorem swap_par [DecidableEq N] (a b : N) (X Y : Process N) :
    (par X Y).swap a b = par (X.swap a b) (Y.swap a b) :=
  Quotient.inductionOn₂ X Y fun _ _ ↦ rfl
/-- Swapping commutes with `nu`, renaming the bound channel name via `swapName`. -/
@[simp] theorem swap_nu [DecidableEq N] (a b c : N) (X : Process N) :
    (nu c X).swap a b = nu (swapName a b c) (X.swap a b) := Quotient.inductionOn X fun _ ↦ rfl
/-- Swapping `a` and `b` twice returns the original process. -/
@[simp] theorem swap_swap [DecidableEq N] (a b : N) (X : Process N) :
    (X.swap a b).swap a b = X :=
  Quotient.inductionOn X fun P ↦ congrArg mk (PreProcess.swap_swap a b P)
/-- Swapping `a` with itself leaves every process unchanged. -/
@[simp] theorem swap_self [DecidableEq N] (a : N) (X : Process N) : X.swap a a = X :=
  Quotient.inductionOn X fun P ↦ congrArg mk (PreProcess.swap_self a P)
/-- Swapping names preserves `keys`. -/
@[simp] theorem swap_keys [DecidableEq N] (a b : N) (X : Process N) :
    (X.swap a b).keys = X.keys := Quotient.inductionOn X fun P ↦ PreProcess.keys_swap a b P
/-- Swapping names preserves standardness. -/
@[simp] theorem swap_isStd [DecidableEq N] (a b : N) (X : Process N) :
    (X.swap a b).IsStd ↔ X.IsStd := by simp [IsStd]
/-- Swapping names commutes with `toStd`. -/
@[simp] theorem swap_toStd [DecidableEq N] (a b : N) (X : Process N) :
    (X.swap a b).toStd = X.toStd.swap a b :=
  Quotient.inductionOn X fun P ↦ congrArg mk (PreProcess.toStd_swap a b P)
/-- Swapping names preserves structural size. -/
@[simp] theorem swap_size [DecidableEq N] (a b : N) (X : Process N) :
    (X.swap a b).size = X.size := Quotient.inductionOn X fun P ↦ PreProcess.size_swap a b P
/-- Swapping names preserves free-name membership up to swapping the queried name. -/
@[simp] theorem isFree_swap_iff [DecidableEq N] (a b z : N) (X : Process N) :
    (X.swap a b).IsFree (swapName a b z) ↔ X.IsFree z :=
  Quotient.inductionOn X fun P ↦ PreProcess.isFree_swap_iff a b z P

/-- $\alpha$-conversion under restriction: if `b` is not free in `X` (or `b = a`), then
$X \setminus a = (X \cdot (a \; b)) \setminus b$ in `Process N`. -/
theorem nu_alpha [DecidableEq N] {a b : N} {X : Process N} (hb : ¬ X.IsFree b ∨ b = a) :
    nu a X = nu b (X.swap a b) := by
  rcases hb with hb | rfl
  · exact Quotient.inductionOn X (fun P hb ↦ sound (PreProcess.alphaEq_nu_swap_fresh hb)) hb
  · simp

/-- $\alpha$-renaming when neither `a` nor `b` occurs free in `X`:
$X \setminus a = X \setminus b$. -/
theorem nu_alpha_unused {a b : N} {X : Process N} (ha : ¬ X.IsFree a) (hb : ¬ X.IsFree b) :
    nu a X = nu b X :=
  Quotient.inductionOn X (fun _ ha hb ↦ sound (PreProcess.alphaEq_nu_unused ha hb)) ha hb

/-- Equal restrictions `nu c U = nu a S` satisfy `U.swap c a = S`. -/
theorem nu_eq_nu_swap [DecidableEq N] {c a : N} {U S : Process N} (h : nu c U = nu a S) :
    U.swap c a = S := by
  refine Quotient.inductionOn₂ U S (fun P Q h ↦ ?_) h
  exact sound (PreProcess.alphaEq_nu_swap_of_eq (exact h))

/-- Equal restrictions `nu a X = nu a Y` have equal bodies `X = Y`. -/
@[simp] theorem nu_eq_self_iff {a : N} {X Y : Process N} : nu a X = nu a Y ↔ X = Y := by
  classical
  exact ⟨fun h ↦ by simpa using nu_eq_nu_swap h, fun h ↦ h ▸ rfl⟩

/-- If `nu c U = nu a S` and `c ≠ a`, then `a` is not free in `U`. -/
theorem not_isFree_of_nu_eq {c a : N} {U S : Process N} (hne : c ≠ a) (h : nu c U = nu a S) :
    ¬ U.IsFree a := by
  intro ha
  have hfree : (nu c U).IsFree a := (isFree_nu a c U).mpr ⟨hne.symm, ha⟩
  rw [h] at hfree
  exact ((isFree_nu a a S).mp hfree).1 rfl

end Process

end Papers.arxiv_2508_13612
