module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.Subterms
import Mathlib.Data.List.Nodup

/-!
# Dolev–Yao Derivations with XOR, Normalization, and the Subterm Property

This module formalizes the proof system of Section 1 (`main.tex:251–448`, Table 2) and Lemma
`lem:nfintsub-derive` (`main.tex:572–583`) of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh,
*Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.Rule`: inference rules of Table 2 (`ax`, `split`, `sdec`, `adec`,
  `pk`, `pair`, `senc`, `aenc`, `xor`).
* `Papers.arxiv_2506_24072.Derivation`, `Papers.arxiv_2506_24072.DerivList`: proof trees
  indexed by their normalized conclusion term, together with `axioms`, `terms`, `lastRule`, and
  derivability `Derives`.
* `Papers.arxiv_2506_24072.Derivation.IsNormalLiteral`: literal Definition 2 of normal proofs
  (`main.tex:328–339`).
* `Papers.arxiv_2506_24072.Derivation.IsNormal`: sharp repaired normality adding the XOR
  identity clauses (`0` is not a premise of `xor`, and a `0` conclusion has empty premise list,
  classified as a constructor `xor_c` while `xor_d` strictly has standard nonzero conclusion).

## Main results

* `Papers.arxiv_2506_24072.Derivation.exists_normal_derivation`: Theorem (Normalization for
  `⊢_dy`, `main.tex:341–343`).
* `Papers.arxiv_2506_24072.Derivation.obs_lrxor`: Observation `obs:lrxor` (`main.tex:398–408`)
  for `IsNormal`.
* `Papers.arxiv_2506_24072.Derivation.subterm_property`: Theorem (Subterm property,
  `main.tex:425–427`) for `IsNormal`.
* `Papers.arxiv_2506_24072.Derivation.substDeriv`: Lemma `lem:nfintsub-derive`
  (`main.tex:572–583`).
* `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2a_literal`,
  `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2b_literal`,
  `Papers.arxiv_2506_24072.counterexample_subterm_property_literal`: compiling counterexamples
  under `IsNormalLiteral` documenting the XOR-identity boundary cases.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

/-- Inference rule labels from Table 2 (`main.tex:251–314`). -/
inductive Rule where
  /-- Axiom leaf `ax`. -/
  | ax
  /-- Left projection `split` from `(t₁, t₂)` to `t₁`. -/
  | splitL
  /-- Right projection `split` from `(t₁, t₂)` to `t₂`. -/
  | splitR
  /-- Symmetric decryption `sdec`. -/
  | sdec
  /-- Asymmetric decryption `adec`. -/
  | adec
  /-- Public key construction `pk`. -/
  | pk
  /-- Pairing constructor `pair`. -/
  | pair
  /-- Symmetric encryption constructor `senc`. -/
  | senc
  /-- Asymmetric encryption constructor `aenc`. -/
  | aenc
  /-- XOR rule `xor`. -/
  | xor
  deriving DecidableEq

section Derivations
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

mutual
  /-- A derivation tree (`main.tex:316–326`, Table 2) with conclusion `t`. Every node's conclusion
  is normalized (`Derivation.isNormalized_conc`). -/
  inductive Derivation (zero : N) (keyToName : K ↪ N) : Term V N K → Type (max u v w) where
    /-- Axiom leaf `(t, ax)` for a normalized term `t`. -/
    | ax {t : Term V N K} (ht : Term.IsNormalized zero t) : Derivation zero keyToName t
    /-- Left projection `(t₁, t₂) ⊢ t₁`. -/
    | splitL {t₁ t₂ : Term V N K} (π : Derivation zero keyToName (.pair t₁ t₂)) :
        Derivation zero keyToName t₁
    /-- Right projection `(t₁, t₂) ⊢ t₂`. -/
    | splitR {t₁ t₂ : Term V N K} (π : Derivation zero keyToName (.pair t₁ t₂)) :
        Derivation zero keyToName t₂
    /-- Symmetric decryption `{u}_v, v ⊢ u`. -/
    | sdec {u v : Term V N K} (π₁ : Derivation zero keyToName (.senc u v))
        (π₂ : Derivation zero keyToName v) : Derivation zero keyToName u
    /-- Asymmetric decryption `{u}_{pk(k)}, k ⊢ u`. -/
    | adec {u : Term V N K} {k : K} (π₁ : Derivation zero keyToName (.aenc u k))
        (π₂ : Derivation zero keyToName (.name (keyToName k))) : Derivation zero keyToName u
    /-- Public key formation `k ⊢ pk(k)`. -/
    | pk {k : K} (π : Derivation zero keyToName (.name (keyToName k))) :
        Derivation zero keyToName (.pk k)
    /-- Pairing `u, v ⊢ (u, v)`. -/
    | pair {u v : Term V N K} (π₁ : Derivation zero keyToName u)
        (π₂ : Derivation zero keyToName v) : Derivation zero keyToName (.pair u v)
    /-- Symmetric encryption `u, v ⊢ {u}_v`. -/
    | senc {u v : Term V N K} (π₁ : Derivation zero keyToName u)
        (π₂ : Derivation zero keyToName v) : Derivation zero keyToName (.senc u v)
    /-- Asymmetric encryption `u, pk(k) ⊢ {u}_{pk(k)}`. -/
    | aenc {u : Term V N K} {k : K} (π₁ : Derivation zero keyToName u)
        (π₂ : Derivation zero keyToName (.pk k)) : Derivation zero keyToName (.aenc u k)
    /-- XOR rule `t₁, …, tₙ ⊢ nf(t₁ ⊕ ⋯ ⊕ tₙ)`. -/
    | xor {ts : List (Term V N K)} {t : Term V N K}
        (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
        Derivation zero keyToName t

  /-- Heterogeneous list of derivations matching a list of conclusion terms. -/
  inductive DerivList (zero : N) (keyToName : K ↪ N) : List (Term V N K) → Type (max u v w) where
    /-- Empty list of premise derivations. -/
    | nil : DerivList zero keyToName []
    /-- Cons of a premise derivation onto a list of premise derivations. -/
    | cons {t : Term V N K} {ts : List (Term V N K)}
        (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
        DerivList zero keyToName (t :: ts)
end

namespace Derivation

variable {zero : N} {keyToName : K ↪ N}

/-- The last inference rule `lr(π)` of a derivation (`main.tex:323`). -/
@[expose] def lastRule : {t : Term V N K} → Derivation zero keyToName t → Rule
  | _, .ax _ => .ax
  | _, .splitL _ => .splitL
  | _, .splitR _ => .splitR
  | _, .sdec _ _ => .sdec
  | _, .adec _ _ => .adec
  | _, .pk _ => .pk
  | _, .pair _ _ => .pair
  | _, .senc _ _ => .senc
  | _, .aenc _ _ => .aenc
  | _, .xor _ _ => .xor

@[simp] theorem lastRule_ax {t : Term V N K} (ht : Term.IsNormalized zero t) :
    (Derivation.ax (keyToName := keyToName) ht).lastRule = .ax := rfl
@[simp] theorem lastRule_splitL {u v : Term V N K}
    (π : Derivation zero keyToName (.pair u v)) : (Derivation.splitL π).lastRule = .splitL := rfl
@[simp] theorem lastRule_splitR {u v : Term V N K}
    (π : Derivation zero keyToName (.pair u v)) : (Derivation.splitR π).lastRule = .splitR := rfl
@[simp] theorem lastRule_sdec {u v : Term V N K}
    (π₁ : Derivation zero keyToName (.senc u v)) (π₂ : Derivation zero keyToName v) :
    (Derivation.sdec π₁ π₂).lastRule = .sdec := rfl
@[simp] theorem lastRule_adec {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName (.aenc u k))
    (π₂ : Derivation zero keyToName (.name (keyToName k))) :
    (Derivation.adec π₁ π₂).lastRule = .adec := rfl
@[simp] theorem lastRule_pk {k : K}
    (π : Derivation (V := V) zero keyToName (.name (keyToName k))) :
    (Derivation.pk π).lastRule = .pk := rfl
@[simp] theorem lastRule_pair {u v : Term V N K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v) :
    (Derivation.pair π₁ π₂).lastRule = .pair := rfl
@[simp] theorem lastRule_senc {u v : Term V N K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v) :
    (Derivation.senc π₁ π₂).lastRule = .senc := rfl
@[simp] theorem lastRule_aenc {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName (.pk k)) :
    (Derivation.aenc π₁ π₂).lastRule = .aenc := rfl
@[simp] theorem lastRule_xor {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
    (Derivation.xor ps ht).lastRule = .xor := rfl

/-- Literal constructor classification from Table 2 (`main.tex:312`): `pk`, `pair`, `senc`,
`aenc`, or `xor` with a non-standard conclusion. -/
@[expose] def IsConstructorLiteral {t : Term V N K} (π : Derivation zero keyToName t) : Prop :=
  match π.lastRule with
  | .pk | .pair | .senc | .aenc => True
  | .xor => ¬ t.IsStandard
  | _ => False

/-- Literal destructor classification from Table 2 (`main.tex:312`): `ax`, `split`, `sdec`,
`adec`, or `xor` with a standard conclusion (including `0`). -/
@[expose] def IsDestructorLiteral {t : Term V N K} (π : Derivation zero keyToName t) : Prop :=
  ¬ π.IsConstructorLiteral

/-- Repaired constructor classification: `pk`, `pair`, `senc`, `aenc`, or `xor` whose conclusion
is non-standard or `0` (counting nullary `xor` deriving `0` as a constructor `xor_c`). -/
@[expose] def IsConstructor {t : Term V N K} (π : Derivation zero keyToName t) : Prop :=
  match π.lastRule with
  | .pk | .pair | .senc | .aenc => True
  | .xor => ¬ t.IsStandard ∨ t = .name zero
  | _ => False

/-- Repaired destructor classification: `ax`, `split`, `sdec`, `adec`, or `xor_d` (an `xor` with
standard nonzero conclusion). -/
@[expose] def IsDestructor {t : Term V N K} (π : Derivation zero keyToName t) : Prop :=
  ¬ π.IsConstructor

@[simp] theorem not_isConstructor_ax {t : Term V N K} (ht : Term.IsNormalized zero t) :
    ¬ (Derivation.ax (keyToName := keyToName) ht).IsConstructor := by simp [IsConstructor]
@[simp] theorem not_isConstructor_splitL {u v : Term V N K}
    (π : Derivation zero keyToName (.pair u v)) : ¬ (Derivation.splitL π).IsConstructor := by
  simp [IsConstructor]
@[simp] theorem not_isConstructor_splitR {u v : Term V N K}
    (π : Derivation zero keyToName (.pair u v)) : ¬ (Derivation.splitR π).IsConstructor := by
  simp [IsConstructor]
@[simp] theorem not_isConstructor_sdec {u v : Term V N K}
    (π₁ : Derivation zero keyToName (.senc u v)) (π₂ : Derivation zero keyToName v) :
    ¬ (Derivation.sdec π₁ π₂).IsConstructor := by simp [IsConstructor]
@[simp] theorem not_isConstructor_adec {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName (.aenc u k))
    (π₂ : Derivation zero keyToName (.name (keyToName k))) :
    ¬ (Derivation.adec π₁ π₂).IsConstructor := by simp [IsConstructor]
@[simp] theorem isConstructor_pk {k : K}
    (π : Derivation (V := V) zero keyToName (.name (keyToName k))) :
    (Derivation.pk π).IsConstructor := by simp [IsConstructor]
@[simp] theorem isConstructor_pair {u v : Term V N K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v) :
    (Derivation.pair π₁ π₂).IsConstructor := by simp [IsConstructor]
@[simp] theorem isConstructor_senc {u v : Term V N K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v) :
    (Derivation.senc π₁ π₂).IsConstructor := by simp [IsConstructor]
@[simp] theorem isConstructor_aenc {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName (.pk k)) :
    (Derivation.aenc π₁ π₂).IsConstructor := by simp [IsConstructor]

theorem isConstructor_xor_iff {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
    (Derivation.xor ps ht).IsConstructor ↔ ¬ t.IsStandard ∨ t = .name zero := Iff.rfl

theorem isDestructor_iff_not_isConstructor {t : Term V N K} (π : Derivation zero keyToName t) :
    π.IsDestructor ↔ ¬ π.IsConstructor := Iff.rfl

theorem isConstructorLiteral_xor_iff {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
    (Derivation.xor ps ht).IsConstructorLiteral ↔ ¬ t.IsStandard := Iff.rfl

theorem isDestructorLiteral_iff_not_isConstructorLiteral {t : Term V N K}
    (π : Derivation zero keyToName t) :
    π.IsDestructorLiteral ↔ ¬ π.IsConstructorLiteral := Iff.rfl

mutual
  /-- The finite set `axioms(π)` of terms labelling axiom leaves of `π` (`main.tex:323`). -/
  def axioms : {t : Term V N K} → Derivation zero keyToName t → Finset (Term V N K)
    | t, .ax _ => {t}
    | _, .splitL π | _, .splitR π | _, .pk π => axioms π
    | _, .sdec π₁ π₂ | _, .adec π₁ π₂ | _, .pair π₁ π₂ | _, .senc π₁ π₂ | _, .aenc π₁ π₂ =>
        axioms π₁ ∪ axioms π₂
    | _, .xor ps _ => axiomsList ps

  /-- Combined axioms of a list of derivations. -/
  def axiomsList : {ts : List (Term V N K)} → DerivList zero keyToName ts → Finset (Term V N K)
    | _, .nil => ∅
    | _, .cons π ps => axioms π ∪ axiomsList ps
end

mutual
  /-- The finite set `terms(π)` of conclusions of all subproofs of `π` (`main.tex:426`). -/
  def terms : {t : Term V N K} → Derivation zero keyToName t → Finset (Term V N K)
    | t, .ax _ => {t}
    | t, .splitL π => insert t (terms π)
    | t, .splitR π => insert t (terms π)
    | _, .pk (k := k) π => insert (.pk k) (terms π)
    | t, .sdec π₁ π₂ => insert t (terms π₁ ∪ terms π₂)
    | t, .adec π₁ π₂ => insert t (terms π₁ ∪ terms π₂)
    | _, .pair (u := u) (v := v) π₁ π₂ => insert (.pair u v) (terms π₁ ∪ terms π₂)
    | _, .senc (u := u) (v := v) π₁ π₂ => insert (.senc u v) (terms π₁ ∪ terms π₂)
    | _, .aenc (u := u) (k := k) π₁ π₂ => insert (.aenc u k) (terms π₁ ∪ terms π₂)
    | t, .xor ps _ => insert t (termsList ps)

  /-- Combined terms of a list of derivations. -/
  def termsList : {ts : List (Term V N K)} → DerivList zero keyToName ts → Finset (Term V N K)
    | _, .nil => ∅
    | _, .cons π ps => terms π ∪ termsList ps
end

@[simp] theorem axioms_ax {t : Term V N K} (ht : Term.IsNormalized zero t) :
    (Derivation.ax (keyToName := keyToName) ht).axioms = {t} := by simp [axioms]
@[simp] theorem axioms_splitL {u v : Term V N K} (π : Derivation zero keyToName (.pair u v)) :
    (Derivation.splitL π).axioms = π.axioms := by simp [axioms]
@[simp] theorem axioms_splitR {u v : Term V N K} (π : Derivation zero keyToName (.pair u v)) :
    (Derivation.splitR π).axioms = π.axioms := by simp [axioms]
@[simp] theorem axioms_sdec {u v : Term V N K} (π₁ : Derivation zero keyToName (.senc u v))
    (π₂ : Derivation zero keyToName v) :
    (Derivation.sdec π₁ π₂).axioms = π₁.axioms ∪ π₂.axioms := by simp [axioms]
@[simp] theorem axioms_adec {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName (.aenc u k))
    (π₂ : Derivation zero keyToName (.name (keyToName k))) :
    (Derivation.adec π₁ π₂).axioms = π₁.axioms ∪ π₂.axioms := by simp [axioms]
@[simp] theorem axioms_pk {k : K} (π : Derivation (V := V) zero keyToName (.name (keyToName k))) :
    (Derivation.pk π).axioms = π.axioms := by simp [axioms]
@[simp] theorem axioms_pair {u v : Term V N K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName v) :
    (Derivation.pair π₁ π₂).axioms = π₁.axioms ∪ π₂.axioms := by simp [axioms]
@[simp] theorem axioms_senc {u v : Term V N K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName v) :
    (Derivation.senc π₁ π₂).axioms = π₁.axioms ∪ π₂.axioms := by simp [axioms]
@[simp] theorem axioms_aenc {u : Term V N K} {k : K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName (.pk k)) :
    (Derivation.aenc π₁ π₂).axioms = π₁.axioms ∪ π₂.axioms := by simp [axioms]
@[simp] theorem axioms_xor {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
    (Derivation.xor ps ht).axioms = axiomsList ps := by simp [axioms]
@[simp] theorem axiomsList_nil :
    axiomsList (DerivList.nil (V := V) (zero := zero) (keyToName := keyToName)) = ∅ := by
  simp [axiomsList]
@[simp] theorem axiomsList_cons {t : Term V N K} {ts : List (Term V N K)}
    (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
    axiomsList (DerivList.cons π ps) = π.axioms ∪ axiomsList ps := by simp [axiomsList]

@[simp] theorem terms_ax {t : Term V N K} (ht : Term.IsNormalized zero t) :
    (Derivation.ax (keyToName := keyToName) ht).terms = {t} := by simp [terms]
@[simp] theorem terms_splitL {u v : Term V N K} (π : Derivation zero keyToName (.pair u v)) :
    (Derivation.splitL π).terms = insert u π.terms := by simp [terms]
@[simp] theorem terms_splitR {u v : Term V N K} (π : Derivation zero keyToName (.pair u v)) :
    (Derivation.splitR π).terms = insert v π.terms := by simp [terms]
@[simp] theorem terms_sdec {u v : Term V N K} (π₁ : Derivation zero keyToName (.senc u v))
    (π₂ : Derivation zero keyToName v) :
    (Derivation.sdec π₁ π₂).terms = insert u (π₁.terms ∪ π₂.terms) := by simp [terms]
@[simp] theorem terms_adec {u : Term V N K} {k : K}
    (π₁ : Derivation zero keyToName (.aenc u k))
    (π₂ : Derivation zero keyToName (.name (keyToName k))) :
    (Derivation.adec π₁ π₂).terms = insert u (π₁.terms ∪ π₂.terms) := by simp [terms]
@[simp] theorem terms_pk {k : K} (π : Derivation (V := V) zero keyToName (.name (keyToName k))) :
    (Derivation.pk π).terms = insert (.pk k) π.terms := by simp [terms]
@[simp] theorem terms_pair {u v : Term V N K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName v) :
    (Derivation.pair π₁ π₂).terms = insert (.pair u v) (π₁.terms ∪ π₂.terms) := by simp [terms]
@[simp] theorem terms_senc {u v : Term V N K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName v) :
    (Derivation.senc π₁ π₂).terms = insert (.senc u v) (π₁.terms ∪ π₂.terms) := by simp [terms]
@[simp] theorem terms_aenc {u : Term V N K} {k : K} (π₁ : Derivation zero keyToName u)
    (π₂ : Derivation zero keyToName (.pk k)) :
    (Derivation.aenc π₁ π₂).terms = insert (.aenc u k) (π₁.terms ∪ π₂.terms) := by simp [terms]
@[simp] theorem terms_xor {ts : List (Term V N K)} {t : Term V N K}
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)) :
    (Derivation.xor ps ht).terms = insert t (termsList ps) := by simp [terms]
@[simp] theorem termsList_nil :
    termsList (DerivList.nil (V := V) (zero := zero) (keyToName := keyToName)) = ∅ := by
  simp [termsList]
@[simp] theorem termsList_cons {t : Term V N K} {ts : List (Term V N K)}
    (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
    termsList (DerivList.cons π ps) = π.terms ∪ termsList ps := by simp [termsList]

theorem conc_mem_terms {t : Term V N K} (π : Derivation zero keyToName t) : t ∈ π.terms := by
  cases π <;> simp

/-- Every conclusion of a derivation is normalized. -/
theorem isNormalized_conc :
    {t : Term V N K} → Derivation zero keyToName t → Term.IsNormalized zero t
  | _, .ax ht => ht
  | _, .splitL π => (Term.isNormalized_pair_iff.mp (isNormalized_conc π)).1
  | _, .splitR π => (Term.isNormalized_pair_iff.mp (isNormalized_conc π)).2
  | _, .sdec π₁ _ => (Term.isNormalized_senc_iff.mp (isNormalized_conc π₁)).1
  | _, .adec π₁ _ => Term.isNormalized_aenc_iff.mp (isNormalized_conc π₁)
  | _, .pk _ => Term.isNormalized_pk zero _
  | _, .pair π₁ π₂ => Term.isNormalized_pair_iff.mpr ⟨isNormalized_conc π₁, isNormalized_conc π₂⟩
  | _, .senc π₁ π₂ => Term.isNormalized_senc_iff.mpr ⟨isNormalized_conc π₁, isNormalized_conc π₂⟩
  | _, .aenc π₁ _ => Term.isNormalized_aenc_iff.mpr (isNormalized_conc π₁)
  | _, .xor _ ht => by
    rw [ht]; exact Term.isNormalized_nf zero _

/-! ### List operations and predicate lifting on `DerivList` -/

/-- Lift a predicate on derivations elementwise to a `DerivList`. -/
@[expose] def AllDeriv (P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop) :
    {ts : List (Term V N K)} → DerivList zero keyToName ts → Prop
  | _, .nil => True
  | _, .cons π ps => P π ∧ AllDeriv P ps

@[simp] theorem allDeriv_nil {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop} :
    AllDeriv P (DerivList.nil (zero := zero) (keyToName := keyToName)) := trivial

theorem allDeriv_cons_iff {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    {t : Term V N K} {ts : List (Term V N K)}
    (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
    AllDeriv P (.cons π ps) ↔ P π ∧ AllDeriv P ps := Iff.rfl

/-- Concatenation of two `DerivList`s. -/
def appendList : {ts₁ ts₂ : List (Term V N K)} →
    DerivList zero keyToName ts₁ → DerivList zero keyToName ts₂ →
    DerivList zero keyToName (ts₁ ++ ts₂)
  | _, _, .nil, qs => qs
  | _, _, .cons π ps, qs => .cons π (appendList ps qs)

theorem axiomsList_append : {ts₁ ts₂ : List (Term V N K)} →
    (ps : DerivList zero keyToName ts₁) → (qs : DerivList zero keyToName ts₂) →
    axiomsList (appendList ps qs) = axiomsList ps ∪ axiomsList qs
  | _, _, .nil, _ => by simp [appendList]
  | _, _, .cons π ps, qs => by simp [appendList, axiomsList_append ps qs, Finset.union_assoc]

theorem allDeriv_append {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop} :
    {ts₁ ts₂ : List (Term V N K)} → {ps : DerivList zero keyToName ts₁} →
    {qs : DerivList zero keyToName ts₂} →
    AllDeriv P ps → AllDeriv P qs → AllDeriv P (appendList ps qs)
  | _, _, .nil, _, _, hq => hq
  | _, _, .cons _ _, _, hp, hq => ⟨hp.1, allDeriv_append hp.2 hq⟩

theorem allDeriv_mono {P Q : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    (hPQ : ∀ {t} (π : Derivation zero keyToName t), P π → Q π) :
    {ts : List (Term V N K)} → {ps : DerivList zero keyToName ts} →
    AllDeriv P ps → AllDeriv Q ps
  | _, .nil, _ => trivial
  | _, .cons π _, hp => ⟨hPQ π hp.1, allDeriv_mono hPQ hp.2⟩

/-- Extract a derivation for `u` from `ps : DerivList ts` given `u ∈ ts`. -/
@[expose] def getByMem {u : Term V N K} : {ts : List (Term V N K)} →
    DerivList zero keyToName ts → u ∈ ts → Derivation zero keyToName u
  | _, .nil, h => absurd h (by simp)
  | t :: ts, .cons π ps, h =>
      if heq : u = t then heq ▸ π
      else getByMem ps ((List.mem_cons.mp h).resolve_left heq)

theorem getByMem_axioms_subset {u : Term V N K} : {ts : List (Term V N K)} →
    (ps : DerivList zero keyToName ts) → (hu : u ∈ ts) →
    (getByMem ps hu).axioms ⊆ axiomsList ps
  | _, .nil, hu => absurd hu (by simp)
  | t :: _, .cons π ps, hu => by
    unfold getByMem
    split_ifs with heq
    · subst heq; exact Finset.subset_union_left
    · exact (getByMem_axioms_subset ps _).trans Finset.subset_union_right

theorem getByMem_prop {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    {u : Term V N K} : {ts : List (Term V N K)} →
    (ps : DerivList zero keyToName ts) → (hu : u ∈ ts) → AllDeriv P ps →
    P (getByMem ps hu)
  | _, .nil, hu, _ => absurd hu (by simp)
  | t :: _, .cons π ps, hu, hP => by
    unfold getByMem
    split_ifs with heq
    · subst heq; exact hP.1
    · exact getByMem_prop ps _ hP.2

/-! ### Normal proofs: literal (`main.tex:328–339`) and sharp repaired (`0`-guarded) -/

/-- No premise derivation in `ps` ends in rule `xor`. -/
@[expose] def AllNoXor {ts : List (Term V N K)} (ps : DerivList zero keyToName ts) : Prop :=
  AllDeriv (fun π => π.lastRule ≠ .xor) ps

@[simp] theorem allNoXor_nil :
    AllNoXor (DerivList.nil (V := V) (zero := zero) (keyToName := keyToName)) := trivial

theorem allNoXor_cons_iff {t : Term V N K} {ts : List (Term V N K)}
    (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
    AllNoXor (.cons π ps) ↔ π.lastRule ≠ .xor ∧ AllNoXor ps := Iff.rfl

mutual
  /-- Literal Definition 2 of normal proofs (`main.tex:328–339`). -/
  @[expose] def IsNormalLiteral : {t : Term V N K} → Derivation zero keyToName t → Prop
    | _, .ax _ => True
    | _, .splitL π | _, .splitR π => ¬ π.IsConstructorLiteral ∧ IsNormalLiteral π
    | _, .sdec π₁ π₂ | _, .adec π₁ π₂ =>
        ¬ π₁.IsConstructorLiteral ∧ IsNormalLiteral π₁ ∧ IsNormalLiteral π₂
    | _, .pk π => IsNormalLiteral π
    | _, .pair π₁ π₂ | _, .senc π₁ π₂ | _, .aenc π₁ π₂ =>
        IsNormalLiteral π₁ ∧ IsNormalLiteral π₂
    | t, .xor (ts := ts) ps _ =>
        ts.Nodup ∧ t ∉ ts ∧ AllNoXor ps ∧ IsNormalLiteralList ps

  /-- Elementwise `IsNormalLiteral` on a `DerivList`. -/
  @[expose] def IsNormalLiteralList : {ts : List (Term V N K)} → DerivList zero keyToName ts → Prop
    | _, .nil => True
    | _, .cons π ps => IsNormalLiteral π ∧ IsNormalLiteralList ps
end

mutual
  /-- Repaired Definition 2 of normal proofs: strengthens literal normality with the XOR-identity
  clauses (`0` is not a premise of `xor`, and a `0` conclusion has empty premise list) and uses
  repaired constructor/destructor classification (`0`-ary `xor` is a constructor). -/
  @[expose] def IsNormal : {t : Term V N K} → Derivation zero keyToName t → Prop
    | _, .ax _ => True
    | _, .splitL π | _, .splitR π => ¬ π.IsConstructor ∧ IsNormal π
    | _, .sdec π₁ π₂ | _, .adec π₁ π₂ =>
        ¬ π₁.IsConstructor ∧ IsNormal π₁ ∧ IsNormal π₂
    | _, .pk π => IsNormal π
    | _, .pair π₁ π₂ | _, .senc π₁ π₂ | _, .aenc π₁ π₂ =>
        IsNormal π₁ ∧ IsNormal π₂
    | t, .xor (ts := ts) ps _ =>
        ts.Nodup ∧ t ∉ ts ∧ AllNoXor ps ∧ (.name zero) ∉ ts ∧
          (t = .name zero → ts = []) ∧ IsNormalList ps

  /-- Elementwise `IsNormal` on a `DerivList`. -/
  @[expose] def IsNormalList : {ts : List (Term V N K)} → DerivList zero keyToName ts → Prop
    | _, .nil => True
    | _, .cons π ps => IsNormal π ∧ IsNormalList ps
end

theorem isNormalList_iff_allDeriv : {ts : List (Term V N K)} →
    (ps : DerivList zero keyToName ts) → (IsNormalList ps ↔ AllDeriv IsNormal ps)
  | _, .nil => by simp [IsNormalList, AllDeriv]
  | _, .cons π ps => by simp [IsNormalList, AllDeriv, isNormalList_iff_allDeriv ps]

@[simp] theorem isNormalList_nil :
    IsNormalList (DerivList.nil (V := V) (zero := zero) (keyToName := keyToName)) := trivial

theorem isNormalList_cons_iff {t : Term V N K} {ts : List (Term V N K)}
    (π : Derivation zero keyToName t) (ps : DerivList zero keyToName ts) :
    IsNormalList (DerivList.cons π ps) ↔ IsNormal π ∧ IsNormalList ps := by
  simp [IsNormalList]

/-! ### Normalization (`main.tex:341–396`) and predicate-preserving XOR normalization -/

/-- A predicate on derivations is *subproof-hereditary* if whenever it holds for a derivation, it
holds for all immediate subproofs. -/
@[expose] def SubproofClosed (P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop) : Prop :=
  (∀ {u v} (π : Derivation zero keyToName (.pair u v)), P (.splitL π) → P π) ∧
  (∀ {u v} (π : Derivation zero keyToName (.pair u v)), P (.splitR π) → P π) ∧
  (∀ {u v} (π₁ : Derivation zero keyToName (.senc u v)) (π₂ : Derivation zero keyToName v),
    P (.sdec π₁ π₂) → P π₁ ∧ P π₂) ∧
  (∀ {u} {k} (π₁ : Derivation zero keyToName (.aenc u k))
    (π₂ : Derivation zero keyToName (.name (keyToName k))), P (.adec π₁ π₂) → P π₁ ∧ P π₂) ∧
  (∀ {k} (π : Derivation zero keyToName (.name (keyToName k))), P (.pk π) → P π) ∧
  (∀ {u v} (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v),
    P (.pair π₁ π₂) → P π₁ ∧ P π₂) ∧
  (∀ {u v} (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName v),
    P (.senc π₁ π₂) → P π₁ ∧ P π₂) ∧
  (∀ {u} {k} (π₁ : Derivation zero keyToName u) (π₂ : Derivation zero keyToName (.pk k)),
    P (.aenc π₁ π₂) → P π₁ ∧ P π₂) ∧
  (∀ {ts t} (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts)),
    P (.xor ps ht) → AllDeriv P ps)

private theorem isNormal_subproofClosed :
    SubproofClosed (V := V) (zero := zero) (keyToName := keyToName) IsNormal := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; exact h.2
  · intro _ _ _ h; exact h.2
  · intro _ _ _ _ h; exact h.2
  · intro _ _ _ _ h; exact h.2
  · intro _ _ h; exact h
  · intro _ _ _ _ h; exact h
  · intro _ _ _ _ h; exact h
  · intro _ _ _ _ h; exact h
  · intro _ _ ps _ h; exact (isNormalList_iff_allDeriv ps).mp h.2.2.2.2.2

/-- Flatten any immediate child ending in `xor` into its own immediate subproofs. -/
private def flattenXorList {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    (hP : SubproofClosed P) :
    {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
    IsNormalList ps → AllDeriv P ps →
    Σ ts' : List (Term V N K), { qs : DerivList zero keyToName ts' //
      Term.nf zero (.xor ts') = Term.nf zero (.xor ts) ∧
      axiomsList qs ⊆ axiomsList ps ∧
      IsNormalList qs ∧ AllNoXor qs ∧ AllDeriv P qs }
  | _, .nil, _, _ => ⟨[], ⟨.nil, rfl, Finset.Subset.refl _, trivial, trivial, trivial⟩⟩
  | _ :: _, .cons π ps, hns, hPs =>
    have hπn : IsNormal π := ((isNormalList_cons_iff π ps).mp hns).1
    have hpsn : IsNormalList ps := ((isNormalList_cons_iff π ps).mp hns).2
    have hπP : P π := hPs.1
    have hpsP : AllDeriv P ps := hPs.2
    let ⟨ts₂, ⟨qs₂, hnf₂, hax₂, hn₂, hnx₂, hP₂⟩⟩ := flattenXorList hP ps hpsn hpsP
    match π with
    | .xor (ts := us) rs hru =>
      have hne : AllNoXor rs := hπn.2.2.1
      have hrn : IsNormalList rs := hπn.2.2.2.2.2
      have hrP : AllDeriv P rs := hP.2.2.2.2.2.2.2.2 rs hru hπP
      ⟨us ++ ts₂, ⟨appendList rs qs₂, by
        rw [Term.nf_xor_append, hnf₂, ← hru]
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp [Term.nfXorSet_cons, Term.stdFactors_nf_xor],
        by
          rw [axiomsList_append, axiomsList_cons, axioms_xor]
          exact Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_iff_allDeriv _).mpr
          (allDeriv_append ((isNormalList_iff_allDeriv _).mp hrn)
            ((isNormalList_iff_allDeriv _).mp hn₂)),
        allDeriv_append hne hnx₂,
        allDeriv_append hrP hP₂⟩⟩
    | .ax ht =>
      ⟨_ :: ts₂, ⟨.cons (.ax ht) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .splitL δ =>
      ⟨_ :: ts₂, ⟨.cons (.splitL δ) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .splitR δ =>
      ⟨_ :: ts₂, ⟨.cons (.splitR δ) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .sdec δ₁ δ₂ =>
      ⟨_ :: ts₂, ⟨.cons (.sdec δ₁ δ₂) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .adec δ₁ δ₂ =>
      ⟨_ :: ts₂, ⟨.cons (.adec δ₁ δ₂) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .pk δ =>
      ⟨_ :: ts₂, ⟨.cons (.pk δ) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .pair δ₁ δ₂ =>
      ⟨_ :: ts₂, ⟨.cons (.pair δ₁ δ₂) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .senc δ₁ δ₂ =>
      ⟨_ :: ts₂, ⟨.cons (.senc δ₁ δ₂) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩
    | .aenc δ₁ δ₂ =>
      ⟨_ :: ts₂, ⟨.cons (.aenc δ₁ δ₂) qs₂, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf₂
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax₂,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn₂⟩, ⟨by simp [lastRule], hnx₂⟩, ⟨hπP, hP₂⟩⟩⟩

/-- Remove any derivation with conclusion `0` from a `DerivList`. -/
private def dropZeroList {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop} :
    {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
    IsNormalList ps → AllNoXor ps → AllDeriv P ps →
    Σ ts' : List (Term V N K), { qs : DerivList zero keyToName ts' //
      Term.nf zero (.xor ts') = Term.nf zero (.xor ts) ∧
      axiomsList qs ⊆ axiomsList ps ∧
      IsNormalList qs ∧ AllNoXor qs ∧ (.name zero) ∉ ts' ∧ AllDeriv P qs }
  | _, .nil, _, _, _ =>
    ⟨[], ⟨.nil, rfl, Finset.Subset.refl _, trivial, trivial, by simp, trivial⟩⟩
  | t :: ts, .cons π ps, hns, ⟨hπx, hpsx⟩, ⟨hπP, hpsP⟩ =>
    have hπn : IsNormal π := ((isNormalList_cons_iff π ps).mp hns).1
    have hpsn : IsNormalList ps := ((isNormalList_cons_iff π ps).mp hns).2
    let ⟨ts', ⟨qs, hnf, hax, hn, hnx, hnz, hP⟩⟩ := dropZeroList ps hpsn hpsx hpsP
    if hz : t = .name zero then
      ⟨ts', ⟨qs, by
        rw [hnf, hz, Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons, Term.nf_name, Term.stdFactors_name_zero]
        change Term.nfXorSet zero ts = symmDiff ⊥ (Term.nfXorSet zero ts)
        exact (bot_symmDiff _).symm,
        hax.trans Finset.subset_union_right, hn, hnx, hnz, hP⟩⟩
    else
      ⟨t :: ts', ⟨.cons π qs, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        Finset.union_subset_union (Finset.Subset.refl _) hax,
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn⟩, ⟨hπx, hnx⟩,
        by
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact hz h1.symm
          · exact hnz h2,
        ⟨hπP, hP⟩⟩⟩

/-- Remove the first occurrence of `u` from a `DerivList` (used for pair cancellation). -/
private def eraseOne {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    (u : Term V N K) :
    {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
    u ∈ ts → ts.Nodup → IsNormalList ps → AllNoXor ps → (.name zero) ∉ ts → AllDeriv P ps →
    Σ ts' : List (Term V N K), { qs : DerivList zero keyToName ts' //
      ts.Perm (u :: ts') ∧ ts'.Nodup ∧
      axiomsList qs ⊆ axiomsList ps ∧
      IsNormalList qs ∧ AllNoXor qs ∧ (.name zero) ∉ ts' ∧ AllDeriv P qs }
  | _, .nil, hu, _, _, _, _, _ => absurd hu (by simp)
  | t :: ts, .cons π ps, hu, hnd, hns, ⟨hπx, hpsx⟩, hnz, ⟨hπP, hpsP⟩ =>
    have hπn : IsNormal π := ((isNormalList_cons_iff π ps).mp hns).1
    have hpsn : IsNormalList ps := ((isNormalList_cons_iff π ps).mp hns).2
    if heq : t = u then
      ⟨ts, ⟨ps, by rw [heq], (List.nodup_cons.mp hnd).2, Finset.subset_union_right,
        hpsn, hpsx, fun hm => hnz (List.mem_cons_of_mem t hm), hpsP⟩⟩
    else
      have hu' : u ∈ ts := by
        rcases List.mem_cons.mp hu with rfl | hm
        · exact absurd rfl heq
        · exact hm
      let ⟨ts', ⟨qs, hperm, hnd', hax', hn', hnx', hnz', hP'⟩⟩ :=
        eraseOne u ps hu' (List.nodup_cons.mp hnd).2 hpsn hpsx
          (fun hm => hnz (List.mem_cons_of_mem t hm)) hpsP
      ⟨t :: ts', ⟨.cons π qs,
        (List.Perm.cons t hperm).trans (List.Perm.swap u t ts'),
        List.nodup_cons.mpr ⟨fun ht => (List.nodup_cons.mp hnd).1
          (hperm.symm.subset (List.mem_cons_of_mem u ht)), hnd'⟩,
        Finset.union_subset_union (Finset.Subset.refl _) hax',
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn'⟩, ⟨hπx, hnx'⟩,
        by
          intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hnz (h1 ▸ List.mem_cons_self)
          · exact hnz' h2,
        ⟨hπP, hP'⟩⟩⟩

/-- Repeatedly cancel duplicate conclusions from a `DerivList` (`u ⊕ u = 0`). -/
private def cancelDupsList {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop} :
    {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
    IsNormalList ps → AllNoXor ps → (.name zero) ∉ ts → AllDeriv P ps →
    Σ ts' : List (Term V N K), { qs : DerivList zero keyToName ts' //
      Term.nf zero (.xor ts') = Term.nf zero (.xor ts) ∧
      ts'.Nodup ∧ axiomsList qs ⊆ axiomsList ps ∧
      IsNormalList qs ∧ AllNoXor qs ∧ (.name zero) ∉ ts' ∧ AllDeriv P qs }
  | _, .nil, _, _, _, _ =>
    ⟨[], ⟨.nil, rfl, List.nodup_nil, Finset.Subset.refl _, trivial, trivial, by simp, trivial⟩⟩
  | t :: ts, .cons π ps, hns, ⟨hπx, hpsx⟩, hnz, ⟨hπP, hpsP⟩ =>
    have hπn : IsNormal π := ((isNormalList_cons_iff π ps).mp hns).1
    have hpsn : IsNormalList ps := ((isNormalList_cons_iff π ps).mp hns).2
    let ⟨ts', ⟨qs, hnf, hnd', hax', hn', hnx', hnz', hP'⟩⟩ :=
      cancelDupsList ps hpsn hpsx (fun hm => hnz (List.mem_cons_of_mem t hm)) hpsP
    if hmem : t ∈ ts' then
      let ⟨ts'', ⟨qs'', hperm, hnd'', hax'', hn'', hnx'', hnz'', hP''⟩⟩ :=
        eraseOne t qs hmem hnd' hn' hnx' hnz' hP'
      ⟨ts'', ⟨qs'', by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        have h2 := congrArg (Term.stdFactors zero) hnf
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        have hp := congrArg (Term.stdFactors zero) (Term.nf_xor_perm (zero := zero) hperm)
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at hp
        simp only [Term.nfXorSet_cons] at hp ⊢
        rw [← h2, hp, ← symmDiff_assoc, symmDiff_self]
        exact (bot_symmDiff _).symm,
        hnd'', hax''.trans (hax'.trans Finset.subset_union_right), hn'', hnx'', hnz'', hP''⟩⟩
    else
      ⟨t :: ts', ⟨.cons π qs, by
        rw [Term.nf_eq_iff_stdFactors_eq, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        simp only [Term.nfXorSet_cons]
        have h2 := congrArg (Term.stdFactors zero) hnf
        rw [Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at h2
        rw [h2],
        List.nodup_cons.mpr ⟨hmem, hnd'⟩,
        Finset.union_subset_union (Finset.Subset.refl _) hax',
        (isNormalList_cons_iff _ _).mpr ⟨hπn, hn'⟩, ⟨hπx, hnx'⟩,
        by
          intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hnz (h1 ▸ List.mem_cons_self)
          · exact hnz' h2,
        ⟨hπP, hP'⟩⟩⟩

/-- Predicate-preserving XOR normalization: given already-normal premise derivations satisfying a
subproof-closed predicate `P` (such as `True` for ordinary normalization, or `IsTypedDeriv` for
Theorem `thm:rustur`), constructs a normal derivation of `t = nf(⊕ ts)` whose axioms are a subset
of the given axioms and which either returns one of the flattened premises (preserving `P`) or a
single normal `xor` node whose premises all satisfy `P`. -/
def normalizeXor {P : ∀ {t : Term V N K}, Derivation zero keyToName t → Prop}
    {ts : List (Term V N K)} {t : Term V N K}
    (hP : SubproofClosed P)
    (hP0 : P (Derivation.xor (V := V) (zero := zero) (keyToName := keyToName)
      (t := .name zero) .nil (by simp)))
    (hPxor : ∀ {ts' : List (Term V N K)}
      (qs : DerivList zero keyToName ts') (ht : t = Term.nf zero (.xor ts')),
      IsNormal (.xor qs ht) → AllDeriv P qs → P (.xor qs ht))
    (ps : DerivList zero keyToName ts) (ht : t = Term.nf zero (.xor ts))
    (hpsn : IsNormalList ps) (hpsP : AllDeriv P ps) :
    { π' : Derivation zero keyToName t // π'.IsNormal ∧ π'.axioms ⊆ axiomsList ps ∧ P π' } :=
  if hz : t = .name zero then
    ⟨hz ▸ .xor (t := .name zero) .nil (by simp), by
      subst hz
      refine ⟨?_, by simp, hP0⟩
      simp [IsNormal, IsNormalList, AllNoXor, AllDeriv]⟩
  else
    let ⟨ts₁, ⟨qs₁, hnf₁, hax₁, hn₁, hnx₁, hP₁⟩⟩ := flattenXorList hP ps hpsn hpsP
    let ⟨ts₂, ⟨qs₂, hnf₂, hax₂, hn₂, hnx₂, hnz₂, hP₂⟩⟩ := dropZeroList qs₁ hn₁ hnx₁ hP₁
    let ⟨ts₃, ⟨qs₃, hnf₃, hnd₃, hax₃, hn₃, hnx₃, hnz₃, hP₃⟩⟩ :=
      cancelDupsList qs₂ hn₂ hnx₂ hnz₂ hP₂
    if hmem : t ∈ ts₃ then
      ⟨getByMem qs₃ hmem,
        getByMem_prop qs₃ hmem ((isNormalList_iff_allDeriv qs₃).mp hn₃),
        (getByMem_axioms_subset qs₃ hmem).trans (hax₃.trans (hax₂.trans hax₁)),
        getByMem_prop qs₃ hmem hP₃⟩
    else
      have ht' : t = Term.nf zero (.xor ts₃) := ht.trans (hnf₃.trans (hnf₂.trans hnf₁)).symm
      have hnorm : IsNormal (Derivation.xor qs₃ ht') :=
        ⟨hnd₃, hmem, hnx₃, hnz₃, fun h => absurd h hz, hn₃⟩
      ⟨.xor qs₃ ht', hnorm, hax₃.trans (hax₂.trans hax₁), hPxor qs₃ ht' hnorm hP₃⟩

private theorem allDeriv_true :
    {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) → AllDeriv (fun _ => True) ps
  | _, .nil => trivial
  | _, .cons _ ps => ⟨trivial, allDeriv_true ps⟩

private theorem true_subproofClosed :
    SubproofClosed (V := V) (zero := zero) (keyToName := keyToName) (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩,
   fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩,
   fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩,
   fun ps _ _ => allDeriv_true ps⟩

mutual
  /-- Constructive normalization of any derivation (`main.tex:341–396`). -/
  def normalize : {t : Term V N K} → (π : Derivation zero keyToName t) →
      { π' : Derivation zero keyToName t // π'.IsNormal ∧ π'.axioms ⊆ π.axioms }
    | _, .ax ht => ⟨.ax ht, trivial, Finset.Subset.refl _⟩
    | u, .splitL (t₂ := v) π =>
      let ⟨π', hπ'n, hπ'ax⟩ := normalize π
      match π' with
      | .pair δ₁ _ => ⟨δ₁, hπ'n.1, Finset.subset_union_left.trans hπ'ax⟩
      | .ax ht => ⟨.splitL (.ax ht), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .splitL δ => ⟨.splitL (.splitL δ), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .splitR δ => ⟨.splitL (.splitR δ), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .sdec δ₁ δ₂ => ⟨.splitL (.sdec δ₁ δ₂), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .adec δ₁ δ₂ => ⟨.splitL (.adec δ₁ δ₂), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .xor ps ht => ⟨.splitL (.xor ps ht), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
    | v, .splitR (t₁ := u) π =>
      let ⟨π', hπ'n, hπ'ax⟩ := normalize π
      match π' with
      | .pair _ δ₂ => ⟨δ₂, hπ'n.2, Finset.subset_union_right.trans hπ'ax⟩
      | .ax ht => ⟨.splitR (.ax ht), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .splitL δ => ⟨.splitR (.splitL δ), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .splitR δ => ⟨.splitR (.splitR δ), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .sdec δ₁ δ₂ => ⟨.splitR (.sdec δ₁ δ₂), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .adec δ₁ δ₂ => ⟨.splitR (.adec δ₁ δ₂), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
      | .xor ps ht => ⟨.splitR (.xor ps ht), ⟨by simp [IsConstructor, lastRule], hπ'n⟩, hπ'ax⟩
    | u, .sdec (v := v) π₁ π₂ =>
      let ⟨π₁', h₁n, h₁ax⟩ := normalize π₁
      let ⟨π₂', h₂n, h₂ax⟩ := normalize π₂
      match π₁' with
      | .senc δ₁ _ =>
        ⟨δ₁, h₁n.1, (Finset.subset_union_left.trans h₁ax).trans Finset.subset_union_left⟩
      | .ax ht => ⟨.sdec (.ax ht) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .splitL δ => ⟨.sdec (.splitL δ) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .splitR δ => ⟨.sdec (.splitR δ) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .sdec δ₁ δ₂ => ⟨.sdec (.sdec δ₁ δ₂) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .adec δ₁ δ₂ => ⟨.sdec (.adec δ₁ δ₂) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .xor ps ht => ⟨.sdec (.xor ps ht) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
    | u, .adec (k := k) π₁ π₂ =>
      let ⟨π₁', h₁n, h₁ax⟩ := normalize π₁
      let ⟨π₂', h₂n, h₂ax⟩ := normalize π₂
      match π₁' with
      | .aenc δ₁ _ =>
        ⟨δ₁, h₁n.1, (Finset.subset_union_left.trans h₁ax).trans Finset.subset_union_left⟩
      | .ax ht => ⟨.adec (.ax ht) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .splitL δ => ⟨.adec (.splitL δ) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .splitR δ => ⟨.adec (.splitR δ) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .sdec δ₁ δ₂ => ⟨.adec (.sdec δ₁ δ₂) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .adec δ₁ δ₂ => ⟨.adec (.adec δ₁ δ₂) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
      | .xor ps ht => ⟨.adec (.xor ps ht) π₂', ⟨by simp [IsConstructor, lastRule], h₁n, h₂n⟩,
          Finset.union_subset_union h₁ax h₂ax⟩
    | _, .pk π =>
      let ⟨π', hπ'n, hπ'ax⟩ := normalize π
      ⟨.pk π', hπ'n, hπ'ax⟩
    | _, .pair π₁ π₂ =>
      let ⟨π₁', h₁n, h₁ax⟩ := normalize π₁
      let ⟨π₂', h₂n, h₂ax⟩ := normalize π₂
      ⟨.pair π₁' π₂', ⟨h₁n, h₂n⟩, Finset.union_subset_union h₁ax h₂ax⟩
    | _, .senc π₁ π₂ =>
      let ⟨π₁', h₁n, h₁ax⟩ := normalize π₁
      let ⟨π₂', h₂n, h₂ax⟩ := normalize π₂
      ⟨.senc π₁' π₂', ⟨h₁n, h₂n⟩, Finset.union_subset_union h₁ax h₂ax⟩
    | _, .aenc π₁ π₂ =>
      let ⟨π₁', h₁n, h₁ax⟩ := normalize π₁
      let ⟨π₂', h₂n, h₂ax⟩ := normalize π₂
      ⟨.aenc π₁' π₂', ⟨h₁n, h₂n⟩, Finset.union_subset_union h₁ax h₂ax⟩
    | _, .xor ps ht =>
      let ⟨ps', hps'n, hps'ax⟩ := normalizeList ps
      let ⟨π', hπ'n, hπ'ax, _⟩ :=
        normalizeXor true_subproofClosed trivial (fun _ _ _ _ => trivial) ps' ht hps'n
          (allDeriv_true ps')
      ⟨π', hπ'n, hπ'ax.trans hps'ax⟩

  /-- Elementwise normalization on a `DerivList`. -/
  def normalizeList : {ts : List (Term V N K)} → (ps : DerivList zero keyToName ts) →
      { ps' : DerivList zero keyToName ts // IsNormalList ps' ∧ axiomsList ps' ⊆ axiomsList ps }
    | _, .nil => ⟨.nil, trivial, Finset.Subset.refl _⟩
    | _, .cons π ps =>
      let ⟨π', hπ'n, hπ'ax⟩ := normalize π
      let ⟨ps', hps'n, hps'ax⟩ := normalizeList ps
      ⟨.cons π' ps', (isNormalList_cons_iff _ _).mpr ⟨hπ'n, hps'n⟩,
        Finset.union_subset_union hπ'ax hps'ax⟩
end

/-- **Derivability relation** `X ⊢_dy t` (`main.tex:325`). -/
@[expose] def Derives (zero : N) (keyToName : K ↪ N)
    (X : Finset (Term V N K)) (t : Term V N K) : Prop :=
  ∃ π : Derivation zero keyToName t, π.axioms ⊆ X

/-- **Theorem (Normalization for `⊢_dy`)** (`main.tex:341–343`): if `X ⊢_dy t`, then there is a
normal derivation of `X ⊢ t`. -/
theorem exists_normal_derivation {X : Finset (Term V N K)} {t : Term V N K}
    (h : Derives zero keyToName X t) :
    ∃ π : Derivation zero keyToName t, π.IsNormal ∧ π.axioms ⊆ X := by
  rcases h with ⟨π, hax⟩
  let ⟨π', hnorm, hsub⟩ := normalize π
  exact ⟨π', hnorm, hsub.trans hax⟩

theorem derives_mono {X Y : Finset (Term V N K)} {t : Term V N K}
    (hXY : X ⊆ Y) (h : Derives zero keyToName X t) : Derives zero keyToName Y t := by
  rcases h with ⟨π, hax⟩
  exact ⟨π, hax.trans hXY⟩

theorem derives_zero (X : Finset (Term V N K)) :
    Derives zero keyToName X (.name zero) :=
  ⟨.xor .nil (by simp), by simp⟩

theorem derives_of_mem {X : Finset (Term V N K)} {t : Term V N K}
    (ht : t ∈ X) (hnorm : Term.IsNormalized zero t) : Derives zero keyToName X t :=
  ⟨.ax hnorm, by simpa using ht⟩

end Derivation

end Derivations

end Papers.arxiv_2506_24072
