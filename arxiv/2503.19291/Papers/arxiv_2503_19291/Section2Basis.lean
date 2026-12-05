module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Involution
public import Papers.arxiv_2503_19291.CohnLeavitt
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Symmetric/Skew-Symmetric Subspaces and Normal-Form Basis of `CohnPathAlgebra`

This module establishes the Lie-theoretic definitions of Section 1 and the normal-form basis
$\mathscr{B}$ of `CohnPathAlgebra R E` used in Section 2 of
*Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras* (`arXiv:2503.19291`):

1. **Symmetric/skew-symmetric submodules and commutator subspace**:
   `IsKLinearStar`, `IsInvolutionFirstKind`, `symmSubmodule` ($\mathbf{S}_A$), `skewSubmodule`
   ($\mathbf{K}_A$), Lie-subalgebra bracket closure of `skewSubmodule`, and
   `lieBracketSubmodule K I` ($[I, I]$).
2. **Normal-form basis $\mathscr{B}$ of `CohnPathAlgebra R E`**:
   for an arbitrary directed graph `E` and commutative ring `R`, constructs the normal-form index
   type `GhostMonomialIndex E := Σ w : E, TotalPathTo w × TotalPathTo w` (representing pairs
   `(α, β)` with `r(α) = r(β)`) and proves via an explicit faithful module action on
   `GhostMonomialIndex E →₀ R` that `{cohnPath R α * cohnGhostPath R β | r(α) = r(β)}` is an
   `R`-basis `cohnBasis R E` of `CohnPathAlgebra R E` (Abrams–Ara–Siles Molina Proposition 1.5.6).

## Main declarations

* `Papers.arxiv_2503_19291.IsKLinearStar`, `Papers.arxiv_2503_19291.IsInvolutionFirstKind`,
  `Papers.arxiv_2503_19291.symmSubmodule`, `Papers.arxiv_2503_19291.skewSubmodule`,
  `Papers.arxiv_2503_19291.lieBracketSubmodule`.
* `Papers.arxiv_2503_19291.TotalPathTo`, `Papers.arxiv_2503_19291.GhostMonomialIndex`,
  `Papers.arxiv_2503_19291.cohnMonomial`, `Papers.arxiv_2503_19291.cohnBasis`,
  `Papers.arxiv_2503_19291.cohnBasis_repr_star`.

## Source correspondence

* Section 1 (`Question 1`): `IsKLinearStar`, `IsInvolutionFirstKind`, `symmSubmodule`,
  `skewSubmodule`, `lieBracketSubmodule`.
* Proposition 1.5.6: `GhostMonomialIndex`, `cohnBasis`.

## Formalization Notes

None in this module (note: `arXiv:2503.19291v1` Section 1 remarks informally that the standard
involution on $L_K(E)$ is of the first kind; for the non-simple algebra
$L_K(R_1) \cong K[t, t^{-1}]$, the loop generator is central and $e^\star \neq e$, whereas the
formal results only require `K`-linearity of the involution, which holds for every graph `E`).
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver MulOpposite

universe u v w z

/-! ### 1. Symmetric, skew-symmetric, and commutator subspaces -/

section SkewAndSymm

/-- Scalar-fixing property of an involution on a `K`-module (`star (c • a) = c • star a`). -/
class IsKLinearStar (K : Type w) (A : Type z) [CommRing K] [AddCommGroup A] [Module K A]
    [Star A] : Prop where
  /-- The involution fixes scalars in `K`. -/
  star_smul_eq : ∀ (c : K) (a : A), star (c • a) = c • star a

/-- Scalar-fixing star instance on `DoubledPathAlgebra R E`. -/
instance instIsKLinearStarDoubledPathAlgebra (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    IsKLinearStar R (DoubledPathAlgebra R E) where
  star_smul_eq := DoubledPathAlgebra.star_smul_ring

/-- Scalar-fixing star instance on `CohnPathAlgebra R E`. -/
instance instIsKLinearStarCohnPathAlgebra (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] :
    IsKLinearStar R (CohnPathAlgebra R E) where
  star_smul_eq := CohnPathAlgebra.star_smul_ring R E

/-- Scalar-fixing star instance on `LeavittPathAlgebra R E`. -/
instance instIsKLinearStarLeavittPathAlgebra (R : Type w) (E : Type u) [CommRing R]
    [Quiver.{v} E] : IsKLinearStar R (LeavittPathAlgebra R E) where
  star_smul_eq := LeavittPathAlgebra.star_smul_ring R E

/-- Any `StarModule K A` over a `TrivialStar K` ring has a `K`-linear star operation. -/
instance instIsKLinearStarOfStarModuleTrivial (K : Type w) (A : Type z) [CommRing K] [StarRing K]
    [TrivialStar K] [AddCommGroup A] [Module K A] [Star A] [StarModule K A] :
    IsKLinearStar K A where
  star_smul_eq c a := by rw [star_smul, star_trivial]

/-- An involution `star` on a non-unital `K`-algebra `A` is of the **first kind** if it fixes
`K`-scalars (`IsKLinearStar K A`) and fixes every central element of `A`. -/
def IsInvolutionFirstKind (K : Type w) (A : Type z) [CommRing K] [NonUnitalRing A] [Module K A]
    [StarRing A] : Prop :=
  IsKLinearStar K A ∧ ∀ z : A, (∀ a : A, z * a = a * z) → star z = z

theorem isInvolutionFirstKind_def (K : Type w) (A : Type z) [CommRing K] [NonUnitalRing A]
    [Module K A] [StarRing A] :
    IsInvolutionFirstKind K A =
      (IsKLinearStar K A ∧ ∀ z : A, (∀ a : A, z * a = a * z) → star z = z) := rfl

@[simp, grind =] theorem isInvolutionFirstKind_iff (K : Type w) (A : Type z) [CommRing K]
    [NonUnitalRing A] [Module K A] [StarRing A] :
    IsInvolutionFirstKind K A ↔
      IsKLinearStar K A ∧ ∀ z : A, (∀ a : A, z * a = a * z) → star z = z := Iff.rfl

section Submodules

variable (K : Type w) {A : Type z} [CommRing K] [NonUnitalRing A] [Module K A] [StarRing A]

/-- The `K`-submodule $\mathbf{S}_{\mathcal{A}} = \{x \in A \mid x^\star = x\}$ of symmetric
elements of `A` under a `K`-linear star involution. -/
def symmSubmodule [hlin : IsKLinearStar K A] : Submodule K A where
  carrier := {x : A | star x = x}
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, star_add, hx, hy]
  zero_mem' := star_zero A
  smul_mem' c x hx := by rw [Set.mem_ofPred_eq, hlin.star_smul_eq, hx]

@[simp, grind =] theorem mem_symmSubmodule_iff [IsKLinearStar K A] {x : A} :
    x ∈ symmSubmodule K (A := A) ↔ star x = x := Iff.rfl

/-- The `K`-submodule $\mathbf{K}_{\mathcal{A}} = \{x \in A \mid x^\star = -x\}$ of skew-symmetric
elements of `A` under a `K`-linear star involution. -/
def skewSubmodule [hlin : IsKLinearStar K A] : Submodule K A where
  carrier := {x : A | star x = -x}
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, star_add, hx, hy, neg_add]
  zero_mem' := by rw [Set.mem_ofPred_eq, star_zero, neg_zero]
  smul_mem' c x hx := by rw [Set.mem_ofPred_eq, hlin.star_smul_eq, hx, smul_neg]

@[simp, grind =] theorem mem_skewSubmodule_iff [IsKLinearStar K A] {x : A} :
    x ∈ skewSubmodule K (A := A) ↔ star x = -x := Iff.rfl

/-- If `star` is `K`-linear on `A`, then $\mathbf{K}_{\mathcal{A}}$ is closed under the
associative Lie bracket `[x, y] = x * y - y * x`. -/
theorem mul_sub_mul_mem_skewSubmodule [IsKLinearStar K A] {x y : A}
    (hx : x ∈ skewSubmodule K (A := A)) (hy : y ∈ skewSubmodule K (A := A)) :
    x * y - y * x ∈ skewSubmodule K (A := A) := by
  rw [mem_skewSubmodule_iff] at hx hy ⊢
  rw [star_sub, star_mul, star_mul, hx, hy, neg_mul_neg, neg_mul_neg, neg_sub]

/-- When `2 = 0` in `K` (in particular, `char(K) = 2`), $\mathbf{K}_{\mathcal{A}} =
\mathbf{S}_{\mathcal{A}}$. -/
theorem skewSubmodule_eq_symmSubmodule_of_two_eq_zero [IsKLinearStar K A] (h2 : (2 : K) = 0) :
    skewSubmodule K (A := A) = symmSubmodule K (A := A) := by
  ext x
  rw [mem_skewSubmodule_iff, mem_symmSubmodule_iff]
  have hneg : -x = x := by
    have h2x : (2 : K) • x = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h2x
    exact neg_eq_iff_add_eq_zero.mpr h2x
  rw [hneg]

end Submodules

section LieBracket

variable (K : Type w) {A : Type z} [CommRing K] [NonUnitalRing A] [Module K A]

/-- For any `K`-subspace `I` of `A`, `[I, I] := span_K {a * b - b * a | a, b ∈ I}` is the
`K`-submodule generated by commutators of elements of `I`. -/
def lieBracketSubmodule (I : Submodule K A) : Submodule K A :=
  Submodule.span K {z : A | ∃ a ∈ I, ∃ b ∈ I, z = a * b - b * a}

theorem lieBracketSubmodule_def (I : Submodule K A) :
    lieBracketSubmodule K I =
      Submodule.span K {z : A | ∃ a ∈ I, ∃ b ∈ I, z = a * b - b * a} := rfl

theorem mem_lieBracketSubmodule_of {I : Submodule K A} {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    a * b - b * a ∈ lieBracketSubmodule K I :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem lieBracketSubmodule_mono {I J : Submodule K A} (h : I ≤ J) :
    lieBracketSubmodule K I ≤ lieBracketSubmodule K J := by
  rw [lieBracketSubmodule_def, lieBracketSubmodule_def, Submodule.span_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact mem_lieBracketSubmodule_of K (h ha) (h hb)

/-- `[A, A] = lieBracketSubmodule K ⊤` coincides with `TauCeti.commutatorSubmodule K A`. -/
theorem lieBracketSubmodule_top_eq_commutatorSubmodule :
    lieBracketSubmodule K (⊤ : Submodule K A) = TauCeti.commutatorSubmodule K A := by
  apply le_antisymm
  · rw [lieBracketSubmodule_def, Submodule.span_le]
    rintro z ⟨a, -, b, -, rfl⟩
    exact TauCeti.mul_sub_mul_mem_commutatorSubmodule K A a b
  · rw [← Submodule.ker_mkQ (lieBracketSubmodule K (⊤ : Submodule K A))]
    refine (TauCeti.commutatorSubmodule_le_ker_iff _).mpr fun a b ↦ ?_
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact mem_lieBracketSubmodule_of K Submodule.mem_top Submodule.mem_top

end LieBracket

section SkewLieBracket

variable (K : Type w) {A : Type z} [CommRing K] [NonUnitalRing A] [Module K A] [StarRing A]

theorem lieBracketSubmodule_skew_le_skew [IsKLinearStar K A] :
    lieBracketSubmodule K (skewSubmodule K (A := A)) ≤ skewSubmodule K (A := A) := by
  rw [lieBracketSubmodule_def, Submodule.span_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact mul_sub_mul_mem_skewSubmodule K ha hb

theorem lieBracketSubmodule_skew_le_inter_commutator [IsKLinearStar K A] :
    lieBracketSubmodule K (skewSubmodule K (A := A)) ≤
      skewSubmodule K (A := A) ⊓ TauCeti.commutatorSubmodule K A :=
  le_inf (lieBracketSubmodule_skew_le_skew K)
    ((lieBracketSubmodule_mono K le_top).trans
      (lieBracketSubmodule_top_eq_commutatorSubmodule K).le)

end SkewLieBracket

end SkewAndSymm

/-! ### 2. Normal-form basis `mathscrB` of `CohnPathAlgebra R E` -/

section CohnBasis

variable {E : Type u} [Quiver.{v} E]

/-- A path in `E` ending at a specified target vertex `w : E`. -/
abbrev TotalPathTo (w : E) : Type (max u v) := Σ u : E, Path u w

/-- Indexing type of normal-form monomials `α * β*` with `r(α) = r(β) = w` in
`CohnPathAlgebra R E`. -/
abbrev GhostMonomialIndex (E : Type u) [Quiver.{v} E] : Type (max u v) :=
  Σ w : E, TotalPathTo w × TotalPathTo w

section Operations

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- The monomial `cohnPath R α * cohnGhostPath R β` in `CohnPathAlgebra R E` indexed by
`idx : GhostMonomialIndex E`. -/
noncomputable def cohnMonomial (idx : GhostMonomialIndex E) : CohnPathAlgebra R E :=
  cohnPath R idx.2.1.2 * cohnGhostPath R idx.2.2.2

theorem cohnMonomial_def (w : E) (α : TotalPathTo w) (β : TotalPathTo w) :
    cohnMonomial R ⟨w, α, β⟩ = cohnPath R α.2 * cohnGhostPath R β.2 := rfl

@[simp, grind =] theorem star_cohnMonomial (w : E) (α β : TotalPathTo w) :
    star (cohnMonomial R ⟨w, α, β⟩) = cohnMonomial R ⟨w, β, α⟩ := by
  rw [cohnMonomial_def, cohnMonomial_def, star_cohnPath_mul_cohnGhostPath]

@[simp, grind =] theorem cohnMonomial_nil_nil (v : E) :
    cohnMonomial R ⟨v, ⟨v, Path.nil⟩, ⟨v, Path.nil⟩⟩ = cohnVertex R v := by
  rw [cohnMonomial_def, cohnPath_nil, cohnGhostPath_nil, cohnVertex_mul_self]

private theorem cohnGhostPath_mul_cohnPath_comp {u₁ w₁ w₂ : E}
    (β : Path u₁ w₁) (r : Path w₁ w₂) :
    cohnGhostPath R β * cohnPath R (β.comp r) = cohnPath R r := by
  induction β with
  | nil => rw [cohnGhostPath_nil, Path.nil_comp, cohnVertex_mul_cohnPath]
  | @cons b' c' β' e ih =>
    rw [← Path.comp_toPath_eq_cons, Path.comp_assoc, cohnGhostPath_comp, cohnGhostPath_toPath,
      mul_assoc (cohnGhostEdge R e), ih (e.toPath.comp r), cohnPath_comp, cohnPath_toPath,
      ← mul_assoc, cohnGhostEdge_mul_cohnEdge_self, cohnVertex_mul_cohnPath]

private theorem isPrefix_iff_exists_comp {u₁ w₁ u₂ w₂ : E}
    (β : Path u₁ w₁) (γ : Path u₂ w₂) :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, β⟩ ⟨u₂, w₂, γ⟩ ↔
      ∃ (h : u₁ = u₂) (r : Path w₁ w₂), γ = (h ▸ β).comp r := by
  constructor
  · intro hpref
    rw [TauCeti.Quiver.TotalPath.isPrefix_iff] at hpref
    obtain ⟨⟨a, b, r⟩, hr⟩ := hpref
    by_cases hw : w₁ = a
    · subst hw
      rw [TauCeti.Quiver.TotalPath.mul?_mk, Option.some.injEq] at hr
      obtain ⟨rfl, hr'⟩ := Sigma.mk.inj hr
      obtain ⟨rfl, hγ⟩ := Sigma.mk.inj (eq_of_heq hr')
      exact ⟨rfl, r, (eq_of_heq hγ).symm⟩
    · rw [TauCeti.Quiver.TotalPath.mul?_eq_none hw] at hr
      cases hr
  · rintro ⟨rfl, r, rfl⟩
    rw [TauCeti.Quiver.TotalPath.isPrefix_iff]
    exact ⟨⟨w₁, w₂, r⟩, by rw [TauCeti.Quiver.TotalPath.mul?_mk]⟩

theorem cohnGhostPath_mul_cohnPath_prefix {u₁ w₁ u₂ w₂ : E}
    (β : Path u₁ w₁) (γ : Path u₂ w₂)
    (hpref : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, β⟩ ⟨u₂, w₂, γ⟩) :
    ∃ (h : u₁ = u₂) (r : Path w₁ w₂),
      γ = (h ▸ β).comp r ∧ cohnGhostPath R β * cohnPath R γ = cohnPath R r := by
  obtain ⟨h, r, hr⟩ := (isPrefix_iff_exists_comp β γ).mp hpref
  subst h
  exact ⟨rfl, r, hr, hr ▸ cohnGhostPath_mul_cohnPath_comp R β r⟩

theorem cohnGhostPath_mul_cohnPath_self {u w : E} (p : Path u w) :
    cohnGhostPath R p * cohnPath R p = cohnVertex R w := by
  induction p with
  | nil => rw [cohnGhostPath_nil, cohnPath_nil, cohnVertex_mul_self]
  | cons p' e ih =>
    rw [cohnGhostPath_cons, cohnPath_cons, mul_assoc (cohnGhostEdge R e),
      ← mul_assoc (cohnGhostPath R p'), ih, cohnVertex_mul_cohnEdge,
      cohnGhostEdge_mul_cohnEdge_self]

theorem cohnMonomial_mul_of_prefix_right {w₁ w₂ : E}
    (α : TotalPathTo w₁) (β : TotalPathTo w₁) (γ : TotalPathTo w₂) (δ : TotalPathTo w₂)
    (hpref : TauCeti.Quiver.TotalPath.IsPrefix ⟨β.1, w₁, β.2⟩ ⟨γ.1, w₂, γ.2⟩) :
    ∃ (h : β.1 = γ.1) (r : Path w₁ w₂),
      γ.2 = (h ▸ β.2).comp r ∧
        cohnMonomial R ⟨w₁, α, β⟩ * cohnMonomial R ⟨w₂, γ, δ⟩ =
          cohnMonomial R ⟨w₂, ⟨α.1, α.2.comp r⟩, δ⟩ := by
  obtain ⟨h, r, hr, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix R β.2 γ.2 hpref
  refine ⟨h, r, hr, ?_⟩
  rw [cohnMonomial_def, cohnMonomial_def, cohnMonomial_def, mul_assoc,
    ← mul_assoc (cohnGhostPath R β.2), hmul, ← mul_assoc, ← cohnPath_comp]

theorem cohnMonomial_mul_of_prefix_left {w₁ w₂ : E}
    (α : TotalPathTo w₁) (β : TotalPathTo w₁) (γ : TotalPathTo w₂) (δ : TotalPathTo w₂)
    (hpref : TauCeti.Quiver.TotalPath.IsPrefix ⟨γ.1, w₂, γ.2⟩ ⟨β.1, w₁, β.2⟩) :
    ∃ (h : γ.1 = β.1) (q : Path w₂ w₁),
      β.2 = (h ▸ γ.2).comp q ∧
        cohnMonomial R ⟨w₁, α, β⟩ * cohnMonomial R ⟨w₂, γ, δ⟩ =
          cohnMonomial R ⟨w₁, α, ⟨δ.1, δ.2.comp q⟩⟩ := by
  obtain ⟨h, q, hq, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix R γ.2 β.2 hpref
  refine ⟨h, q, hq, ?_⟩
  have hstar : cohnGhostPath R β.2 * cohnPath R γ.2 = cohnGhostPath R q := by
    have hs := congrArg Star.star hmul
    simpa only [star_mul, star_cohnPath, star_cohnGhostPath] using hs
  rw [cohnMonomial_def, cohnMonomial_def, cohnMonomial_def, mul_assoc,
    ← mul_assoc (cohnGhostPath R β.2), hstar, ← cohnGhostPath_comp]

private theorem isPrefix_nil_mk {a b : E} (q : Path a b) :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨a, a, Path.nil⟩ ⟨a, b, q⟩ := by
  have h := TauCeti.Quiver.TotalPath.isPrefix_nil (⟨a, b, q⟩ : TauCeti.Quiver.TotalPath E)
  rwa [TauCeti.Quiver.TotalPath.nil_def] at h

theorem cohnGhostPath_mul_cohnPath_incomparable {u₁ w₁ u₂ w₂ : E}
    (β : Path u₁ w₁) (γ : Path u₂ w₂)
    (h₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, β⟩ ⟨u₂, w₂, γ⟩)
    (h₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u₂, w₂, γ⟩ ⟨u₁, w₁, β⟩) :
    cohnGhostPath R β * cohnPath R γ = 0 := by
  suffices ∀ n : ℕ, ∀ {a₁ b₁ a₂ b₂ : E} (p : Path a₁ b₁) (q : Path a₂ b₂),
      p.length = n →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a₁, b₁, p⟩ ⟨a₂, b₂, q⟩ →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨a₂, b₂, q⟩ ⟨a₁, b₁, p⟩ →
      cohnGhostPath R p * cohnPath R q = 0 from
    this β.length β γ rfl h₁ h₂
  intro n
  induction n with
  | zero =>
    intro a₁ b₁ a₂ b₂ p q hlen hpq _
    obtain rfl := p.eq_of_length_zero hlen
    obtain rfl := p.eq_nil_of_length_zero hlen
    by_cases ha : a₁ = a₂
    · subst ha; exact absurd (isPrefix_nil_mk q) hpq
    · rw [cohnGhostPath_nil, cohnVertex_mul_cohnPath_of_ne R q ha]
  | succ n ih =>
    intro a₁ b₁ a₂ b₂ p q hlen hpq hqp
    obtain ⟨hp_split, rfl⟩ : ∃ s, p = (TauCeti.pathFirstArrowEquiv a₁ b₁).symm s :=
      ⟨TauCeti.pathFirstArrowEquiv a₁ b₁ p, (Equiv.symm_apply_apply _ _).symm⟩
    rcases hp_split with ⟨⟨rfl⟩⟩ | ⟨c₁, e, p'⟩
    · simp at hlen
    · rw [TauCeti.pathFirstArrowEquiv_symm_inr] at hlen hpq hqp ⊢
      simp only [Path.length_comp, Path.length_toPath] at hlen
      obtain ⟨hq_split, rfl⟩ : ∃ s, q = (TauCeti.pathFirstArrowEquiv a₂ b₂).symm s :=
        ⟨TauCeti.pathFirstArrowEquiv a₂ b₂ q, (Equiv.symm_apply_apply _ _).symm⟩
      rcases hq_split with ⟨⟨rfl⟩⟩ | ⟨c₂, f, q'⟩
      · rw [TauCeti.pathFirstArrowEquiv_symm_inl] at hqp ⊢
        by_cases ha : a₁ = a₂
        · subst ha; exact absurd (isPrefix_nil_mk (e.toPath.comp p')) hqp
        · rw [cohnPath_nil, cohnGhostPath_mul_cohnVertex_of_ne R _ ha]
      · rw [TauCeti.pathFirstArrowEquiv_symm_inr] at hpq hqp ⊢
        rw [cohnGhostPath_comp, cohnGhostPath_toPath, cohnPath_comp, cohnPath_toPath]
        by_cases ha : a₁ = a₂
        · subst ha
          by_cases hstar : (⟨c₁, e⟩ : Star a₁) = ⟨c₂, f⟩
          · obtain ⟨rfl, hef⟩ := Sigma.mk.inj hstar
            obtain rfl := eq_of_heq hef
            have hprefix_lift : ∀ {u' w' v' : E} {x : Path u' w'} {y : Path u' v'}
                (g : a₁ ⟶ u'),
                TauCeti.Quiver.TotalPath.IsPrefix ⟨u', w', x⟩ ⟨u', v', y⟩ →
                TauCeti.Quiver.TotalPath.IsPrefix
                  ⟨a₁, w', g.toPath.comp x⟩ ⟨a₁, v', g.toPath.comp y⟩ := by
              intro u' w' v' x y g hxy
              obtain ⟨-, r, rfl⟩ := (isPrefix_iff_exists_comp x y).mp hxy
              exact (isPrefix_iff_exists_comp _ _).mpr ⟨rfl, r, (Path.comp_assoc _ _ _).symm⟩
            have hpq' : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨c₁, b₁, p'⟩ ⟨c₁, b₂, q'⟩ :=
              fun h ↦ hpq (hprefix_lift e h)
            have hqp' : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨c₁, b₂, q'⟩ ⟨c₁, b₁, p'⟩ :=
              fun h ↦ hqp (hprefix_lift e h)
            calc (cohnGhostPath R p' * cohnGhostEdge R e) * (cohnEdge R e * cohnPath R q')
                = cohnGhostPath R p' * (cohnGhostEdge R e * cohnEdge R e) * cohnPath R q' := by
                    simp only [mul_assoc]
              _ = cohnGhostPath R p' * cohnPath R q' := by
                    rw [cohnGhostEdge_mul_cohnEdge_self, cohnGhostPath_mul_cohnVertex]
              _ = 0 := ih p' q' (by omega) hpq' hqp'
          · calc (cohnGhostPath R p' * cohnGhostEdge R e) * (cohnEdge R f * cohnPath R q')
                = cohnGhostPath R p' * (cohnGhostEdge R e * cohnEdge R f) * cohnPath R q' := by
                    simp only [mul_assoc]
              _ = 0 := by
                    rw [cohnGhostEdge_mul_cohnEdge_of_ne R e f hstar, mul_zero, zero_mul]
        · calc (cohnGhostPath R p' * cohnGhostEdge R e) * (cohnEdge R f * cohnPath R q')
              = cohnGhostPath R p' * (cohnGhostEdge R e * cohnEdge R f) * cohnPath R q' := by
                  simp only [mul_assoc]
            _ = 0 := by
                  rw [cohnGhostEdge_mul_cohnEdge_of_source_ne R e f ha, mul_zero, zero_mul]

theorem cohnMonomial_mul_eq_zero_of_incomparable {w₁ w₂ : E}
    (α : TotalPathTo w₁) (β : TotalPathTo w₁) (γ : TotalPathTo w₂) (δ : TotalPathTo w₂)
    (h₁ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨β.1, w₁, β.2⟩ ⟨γ.1, w₂, γ.2⟩)
    (h₂ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨γ.1, w₂, γ.2⟩ ⟨β.1, w₁, β.2⟩) :
    cohnMonomial R ⟨w₁, α, β⟩ * cohnMonomial R ⟨w₂, γ, δ⟩ = 0 := by
  rw [cohnMonomial_def, cohnMonomial_def, mul_assoc, ← mul_assoc (cohnGhostPath R β.2),
    cohnGhostPath_mul_cohnPath_incomparable R β.2 γ.2 h₁ h₂, zero_mul, mul_zero]

private theorem mul_cohnGhostEdge_mem_span_cohnMonomial {a b : E} (e : a ⟶ b)
    {x : CohnPathAlgebra R E}
    (hx : x ∈ Submodule.span R (Set.range (cohnMonomial R (E := E)))) :
    x * cohnGhostEdge R e ∈ Submodule.span R (Set.range (cohnMonomial R (E := E))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩, rfl⟩
    by_cases hbu : u₂ = b
    · subst hbu
      have heq : cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩ * cohnGhostEdge R e =
          cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨a, e.toPath.comp β⟩⟩ := by
        rw [cohnMonomial_def, cohnMonomial_def, mul_assoc, cohnGhostPath_comp, cohnGhostPath_toPath]
      rw [heq]
      exact Submodule.subset_span ⟨_, rfl⟩
    · have hzero : cohnMonomial R ⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩ * cohnGhostEdge R e = 0 := by
        rw [cohnMonomial_def, mul_assoc, ← cohnGhostPath_mul_cohnVertex R β,
          mul_assoc (cohnGhostPath R β), ← cohnVertex_mul_cohnGhostEdge R e,
          ← mul_assoc (cohnVertex R u₂), cohnVertex_mul_of_ne R hbu, zero_mul, mul_zero, mul_zero]
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro y z _ _ hy hz; rw [add_mul]; exact Submodule.add_mem _ hy hz
  · intro r y _ hy; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

private theorem mul_cohnEdge_mem_span_cohnMonomial {a b : E} (e : a ⟶ b)
    {x : CohnPathAlgebra R E}
    (hx : x ∈ Submodule.span R (Set.range (cohnMonomial R (E := E)))) :
    x * cohnEdge R e ∈ Submodule.span R (Set.range (cohnMonomial R (E := E))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨w, ⟨u₁, α⟩, ⟨u₂, β⟩⟩, rfl⟩
    by_cases hpre₁ : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₂, w, β⟩ ⟨a, b, e.toPath⟩
    · obtain ⟨h, r, -, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix R β e.toPath hpre₁
      subst h
      rw [cohnMonomial_def, mul_assoc, ← cohnPath_toPath, hmul, ← cohnPath_comp]
      exact Submodule.subset_span ⟨⟨b, ⟨u₁, α.comp r⟩, ⟨b, Path.nil⟩⟩, by
        rw [cohnMonomial_def, cohnGhostPath_nil, cohnPath_mul_cohnVertex]⟩
    · by_cases hpre₂ : TauCeti.Quiver.TotalPath.IsPrefix ⟨a, b, e.toPath⟩ ⟨u₂, w, β⟩
      · obtain ⟨h, q, -, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix R e.toPath β hpre₂
        subst h
        have hmul' : cohnGhostPath R β * cohnPath R e.toPath = cohnGhostPath R q := by
          have hs := congrArg Star.star hmul
          simpa only [star_mul, star_cohnPath, star_cohnGhostPath] using hs
        rw [cohnMonomial_def, mul_assoc, ← cohnPath_toPath, hmul']
        exact Submodule.subset_span ⟨⟨w, ⟨u₁, α⟩, ⟨b, q⟩⟩, rfl⟩
      · rw [cohnMonomial_def, mul_assoc, ← cohnPath_toPath,
          cohnGhostPath_mul_cohnPath_incomparable R β e.toPath hpre₁ hpre₂, mul_zero]
        exact Submodule.zero_mem _
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro y z _ _ hy hz; rw [add_mul]; exact Submodule.add_mem _ hy hz
  · intro r y _ hy; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

theorem span_cohnMonomial_eq_top :
    Submodule.span R (Set.range (cohnMonomial R (E := E))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨d, rfl⟩ := CohnPathAlgebra.mk_surjective R E x
  obtain ⟨f, rfl⟩ : ∃ f, op f = d := ⟨unop d, rfl⟩
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => rw [op_zero, map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [op_add, map_add]; exact Submodule.add_mem _ hf hg
  | single y c =>
    rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, op_smul, map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨a, b, p⟩ := y
    induction p with
    | nil =>
      rw [← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
      let a' : E := a
      have ha : CohnPathAlgebra.mk R E (op (TauCeti.PathAlgebra.vertexIdempotent R a)) =
          cohnVertex R a' := by
        change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.vertex R a')
        rw [DoubledPathAlgebra.vertex_def, TauCeti.doubledVertexIdempotent_def]; rfl
      rw [ha, ← cohnMonomial_nil_nil]
      exact Submodule.subset_span ⟨_, rfl⟩
    | @cons b' c' p' arr ih =>
      rw [← TauCeti.PathAlgebra.ofArrow_mul_ofPath, op_mul, map_mul]
      rcases arr with e | e
      · let u : E := b'; let v : E := c'; let e' : u ⟶ v := e
        have he' : CohnPathAlgebra.mk R E (op (TauCeti.PathAlgebra.ofArrow (Sum.inl e : b' ⟶ c'))) =
            cohnEdge R e' := by
          change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.edge R e')
          rw [DoubledPathAlgebra.edge_def, TauCeti.doubledRealArrow_def]; rfl
        rw [he']
        exact mul_cohnEdge_mem_span_cohnMonomial R e' ih
      · let u : E := c'; let v : E := b'; let e' : u ⟶ v := e
        have hg' : CohnPathAlgebra.mk R E (op (TauCeti.PathAlgebra.ofArrow (Sum.inr e : b' ⟶ c'))) =
            cohnGhostEdge R e' := by
          change _ = CohnPathAlgebra.mk R E (DoubledPathAlgebra.ghostEdge R e')
          rw [DoubledPathAlgebra.ghostEdge_def, TauCeti.doubledGhostArrow_def]; rfl
        rw [hg']
        exact mul_cohnGhostEdge_mem_span_cohnMonomial R e' ih

section CohnBasisModel

private noncomputable def endFromSingle (f : GhostMonomialIndex E → GhostMonomialIndex E →₀ R) :
    Module.End R (GhostMonomialIndex E →₀ R) :=
  Finsupp.lsum R (fun idx : GhostMonomialIndex E ↦ (LinearMap.ringLmapEquivSelf R R _).symm (f idx))

private theorem endFromSingle_single (f : GhostMonomialIndex E → GhostMonomialIndex E →₀ R)
    (idx : GhostMonomialIndex E) (c : R) :
    endFromSingle R f (Finsupp.single idx c) = c • f idx := by
  simp only [endFromSingle, Finsupp.lsum_single, LinearMap.ringLmapEquivSelf_symm_apply]
  ext k
  simp

private theorem endFromSingle_ext {g₁ g₂ : Module.End R (GhostMonomialIndex E →₀ R)}
    (h : ∀ idx : GhostMonomialIndex E, g₁ (Finsupp.single idx 1) = g₂ (Finsupp.single idx 1)) :
    g₁ = g₂ := by
  apply Finsupp.lhom_ext
  intro idx c
  have hs : Finsupp.single idx c = c • Finsupp.single idx (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h idx]

private noncomputable def modelVertex (v : E) :
    Module.End R (GhostMonomialIndex E →₀ R) :=
  let _ := Classical.decEq E
  endFromSingle R fun ⟨w, α, β⟩ ↦
    if α.1 = v then Finsupp.single ⟨w, α, β⟩ 1 else 0

private noncomputable def modelEdge {u v : E} (e : u ⟶ v) :
    Module.End R (GhostMonomialIndex E →₀ R) :=
  let _ := Classical.decEq E
  endFromSingle R fun ⟨w, ⟨a, α⟩, β⟩ ↦
    if h : a = v then
      Finsupp.single ⟨w, ⟨u, e.toPath.comp (h ▸ α)⟩, β⟩ 1
    else 0

private noncomputable def modelGhostEdge {u v : E} (e : u ⟶ v) :
    Module.End R (GhostMonomialIndex E →₀ R) :=
  let _ := Classical.decEq E
  endFromSingle R fun ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ ↦
    if h : a = u then
      match TauCeti.pathFirstArrowEquiv u w (h ▸ α) with
      | .inl ⟨rfl⟩ => Finsupp.single ⟨v, ⟨v, Path.nil⟩, ⟨b, β.cons e⟩⟩ 1
      | .inr ⟨c, f, α'⟩ =>
        let _ : Decidable ((⟨c, f⟩ : Star u) = ⟨v, e⟩) := Classical.propDecidable _
        if hce : (⟨c, f⟩ : Star u) = ⟨v, e⟩ then
          Finsupp.single ⟨w, ⟨v, (Sigma.mk.inj hce).1 ▸ α'⟩, ⟨b, β⟩⟩ 1
        else 0
    else 0

private theorem modelVertex_single (v w : E) (α β : TotalPathTo w) :
    let _ := Classical.decEq E
    modelVertex R v (Finsupp.single ⟨w, α, β⟩ 1) =
      if α.1 = v then Finsupp.single ⟨w, α, β⟩ 1 else 0 := by
  classical
  rw [modelVertex, endFromSingle_single, one_smul]

private theorem modelEdge_single {u v : E} (e : u ⟶ v) (w : E) (a : E) (α : Path a w)
    (β : TotalPathTo w) :
    let _ := Classical.decEq E
    modelEdge R e (Finsupp.single ⟨w, ⟨a, α⟩, β⟩ 1) =
      if h : a = v then Finsupp.single ⟨w, ⟨u, e.toPath.comp (h ▸ α)⟩, β⟩ 1 else 0 := by
  classical
  rw [modelEdge, endFromSingle_single, one_smul]

private theorem modelGhostEdge_single {u v : E} (e : u ⟶ v) (w a b : E)
    (α : Path a w) (β : Path b w) :
    let _ := Classical.decEq E
    modelGhostEdge R e (Finsupp.single ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ 1) =
      if h : a = u then
        match TauCeti.pathFirstArrowEquiv u w (h ▸ α) with
        | .inl ⟨rfl⟩ => Finsupp.single ⟨v, ⟨v, Path.nil⟩, ⟨b, β.cons e⟩⟩ 1
        | .inr ⟨c, f, α'⟩ =>
          let _ : Decidable ((⟨c, f⟩ : Star u) = ⟨v, e⟩) := Classical.propDecidable _
          if hce : (⟨c, f⟩ : Star u) = ⟨v, e⟩ then
            Finsupp.single ⟨w, ⟨v, (Sigma.mk.inj hce).1 ▸ α'⟩, ⟨b, β⟩⟩ 1
          else 0
      else 0 := by
  classical
  rw [modelGhostEdge, endFromSingle_single, one_smul]

private theorem modelVertex_mul_self (v : E) :
    modelVertex R v * modelVertex R v = modelVertex R v :=
  endFromSingle_ext R fun ⟨w, α, β⟩ ↦ by
    classical
    change modelVertex R v (modelVertex R v (Finsupp.single ⟨w, α, β⟩ 1)) = _
    rw [modelVertex_single]
    split_ifs with h
    · rw [modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    · simp

private theorem modelVertex_mul_of_ne {u v : E} (huv : u ≠ v) :
    modelVertex R u * modelVertex R v = 0 :=
  endFromSingle_ext R fun ⟨w, α, β⟩ ↦ by
    classical
    change modelVertex R u (modelVertex R v (Finsupp.single ⟨w, α, β⟩ 1)) = 0
    rw [modelVertex_single]
    split_ifs with hv
    · rw [modelVertex_single, ite_eq_right_iff.mpr (fun hu ↦ absurd (hu.symm.trans hv) huv)]
    · simp

private theorem modelVertex_mul_edge {u v : E} (e : u ⟶ v) :
    modelVertex R u * modelEdge R e = modelEdge R e :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, β⟩ ↦ by
    classical
    change modelVertex R u (modelEdge R e (Finsupp.single ⟨w, ⟨a, α⟩, β⟩ 1)) = _
    rw [modelEdge_single]
    split_ifs with ha
    · subst ha; rw [modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    · simp

private theorem modelEdge_mul_vertex {u v : E} (e : u ⟶ v) :
    modelEdge R e * modelVertex R v = modelEdge R e :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, β⟩ ↦ by
    classical
    change modelEdge R e (modelVertex R v (Finsupp.single ⟨w, ⟨a, α⟩, β⟩ 1)) = _
    rw [modelVertex_single]
    split_ifs with ha
    · rw [modelEdge_single]
    · rw [map_zero, modelEdge_single, dite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

private theorem modelVertex_mul_ghostEdge {u v : E} (e : u ⟶ v) :
    modelVertex R v * modelGhostEdge R e = modelGhostEdge R e :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ ↦ by
    classical
    change modelVertex R v (modelGhostEdge R e (Finsupp.single ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ 1)) = _
    rw [modelGhostEdge_single]
    split_ifs with ha
    · subst ha
      dsimp only
      rcases hsplit : TauCeti.pathFirstArrowEquiv a w α with ⟨⟨rfl⟩⟩ | ⟨c, f, α'⟩
      · dsimp only
        rw [modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · dsimp only
        split_ifs with hce
        · rw [modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        · simp
    · simp

private theorem modelGhostEdge_mul_vertex {u v : E} (e : u ⟶ v) :
    modelGhostEdge R e * modelVertex R u = modelGhostEdge R e :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ ↦ by
    classical
    change modelGhostEdge R e (modelVertex R u (Finsupp.single ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ 1)) = _
    rw [modelVertex_single]
    split_ifs with ha
    · rw [modelGhostEdge_single]
    · rw [map_zero, modelGhostEdge_single, dite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

private theorem modelGhostEdge_mul_edge_self {u v : E} (e : u ⟶ v) :
    modelGhostEdge R e * modelEdge R e = modelVertex R v :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ ↦ by
    classical
    change modelGhostEdge R e (modelEdge R e (Finsupp.single ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ 1)) = _
    rw [modelEdge_single]
    split_ifs with ha
    · subst ha
      rw [modelGhostEdge_single]
      split_ifs with h1
      · dsimp only
        rw [TauCeti.pathFirstArrowEquiv_toPath_comp]
        dsimp only
        split_ifs with h2
        · rw [modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        · exact absurd rfl h2
      · exact absurd rfl h1
    · rw [map_zero, modelVertex_single, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

private theorem modelGhostEdge_mul_edge_ne {u v v' : E} (e : u ⟶ v) (f : u ⟶ v')
    (hef : (⟨v, e⟩ : Star u) ≠ ⟨v', f⟩) :
    modelGhostEdge R e * modelEdge R f = 0 :=
  endFromSingle_ext R fun ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ ↦ by
    classical
    change modelGhostEdge R e (modelEdge R f (Finsupp.single ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩ 1)) = 0
    rw [modelEdge_single]
    split_ifs with ha
    · subst ha
      rw [modelGhostEdge_single]
      split_ifs with h1
      · dsimp only
        rw [TauCeti.pathFirstArrowEquiv_toPath_comp]
        dsimp only
        split_ifs with hce
        · exact absurd hce.symm hef
        · rfl
      · rfl
    · simp

private noncomputable def cohnModelHom :
    CohnPathAlgebra R E →ₙₐ[R] Module.End R (GhostMonomialIndex E →₀ R) :=
  CohnPathAlgebra.liftNonUnitalAlgHom R (modelVertex R) (modelEdge R) (modelGhostEdge R)
    (modelVertex_mul_self R) (modelVertex_mul_of_ne R) (modelVertex_mul_edge R)
    (modelEdge_mul_vertex R) (modelVertex_mul_ghostEdge R) (modelGhostEdge_mul_vertex R)
    (modelGhostEdge_mul_edge_self R) (modelGhostEdge_mul_edge_ne R)

private theorem cohnModelHom_vertex (v : E) :
    cohnModelHom R (cohnVertex R v) = modelVertex R v :=
  CohnPathAlgebra.liftNonUnitalAlgHom_vertex R (modelVertex R) (modelEdge R) (modelGhostEdge R)
    (modelVertex_mul_self R) (modelVertex_mul_of_ne R) (modelVertex_mul_edge R)
    (modelEdge_mul_vertex R) (modelVertex_mul_ghostEdge R) (modelGhostEdge_mul_vertex R)
    (modelGhostEdge_mul_edge_self R) (modelGhostEdge_mul_edge_ne R) v

private theorem cohnModelHom_edge {u v : E} (e : u ⟶ v) :
    cohnModelHom R (cohnEdge R e) = modelEdge R e :=
  CohnPathAlgebra.liftNonUnitalAlgHom_edge R (modelVertex R) (modelEdge R) (modelGhostEdge R)
    (modelVertex_mul_self R) (modelVertex_mul_of_ne R) (modelVertex_mul_edge R)
    (modelEdge_mul_vertex R) (modelVertex_mul_ghostEdge R) (modelGhostEdge_mul_vertex R)
    (modelGhostEdge_mul_edge_self R) (modelGhostEdge_mul_edge_ne R) e

private theorem cohnModelHom_ghostEdge {u v : E} (e : u ⟶ v) :
    cohnModelHom R (cohnGhostEdge R e) = modelGhostEdge R e :=
  CohnPathAlgebra.liftNonUnitalAlgHom_ghostEdge R (modelVertex R) (modelEdge R) (modelGhostEdge R)
    (modelVertex_mul_self R) (modelVertex_mul_of_ne R) (modelVertex_mul_edge R)
    (modelEdge_mul_vertex R) (modelVertex_mul_ghostEdge R) (modelGhostEdge_mul_vertex R)
    (modelGhostEdge_mul_edge_self R) (modelGhostEdge_mul_edge_ne R) e

private theorem cohnModelHom_cohnGhostPath {b : E} :
    ∀ {w : E} (β : Path b w),
      cohnModelHom R (cohnGhostPath R β) (Finsupp.single ⟨b, ⟨b, Path.nil⟩, ⟨b, Path.nil⟩⟩ 1) =
        Finsupp.single ⟨w, ⟨w, Path.nil⟩, ⟨b, β⟩⟩ 1
  | _, .nil => by
    classical
    rw [cohnGhostPath_nil, cohnModelHom_vertex, modelVertex_single,
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  | _, .cons β' e => by
    classical
    rw [cohnGhostPath_cons, map_mul, mul_apply_eq_comp, cohnModelHom_ghostEdge,
      cohnModelHom_cohnGhostPath β', modelGhostEdge_single]
    simp

private theorem cohnModelHom_cohnPath {w c : E} :
    ∀ {a : E} (α : Path a c) (γ : Path c w) (β : TotalPathTo w),
      cohnModelHom R (cohnPath R α) (Finsupp.single ⟨w, ⟨c, γ⟩, β⟩ 1) =
        Finsupp.single ⟨w, ⟨a, α.comp γ⟩, β⟩ 1
  | _, .nil, γ, β => by
    classical
    rw [cohnPath_nil, Path.nil_comp, cohnModelHom_vertex, modelVertex_single,
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  | _, .cons α' e, γ, β => by
    classical
    rw [cohnPath_cons, map_mul, mul_apply_eq_comp, cohnModelHom_edge, modelEdge_single]
    split_ifs with h
    · rw [cohnModelHom_cohnPath α' (e.toPath.comp γ) β, ← Path.comp_assoc,
        Path.comp_toPath_eq_cons]
    · exact absurd rfl h

private theorem cohnModelHom_cohnMonomial_single (idx : GhostMonomialIndex E) :
    cohnModelHom R (cohnMonomial R idx)
      (Finsupp.single ⟨idx.2.2.1, ⟨idx.2.2.1, Path.nil⟩, ⟨idx.2.2.1, Path.nil⟩⟩ 1) =
      Finsupp.single idx 1 := by
  rcases idx with ⟨w, ⟨a, α⟩, ⟨b, β⟩⟩
  rw [cohnMonomial_def, map_mul, mul_apply_eq_comp, cohnModelHom_cohnGhostPath R β,
    cohnModelHom_cohnPath R α Path.nil ⟨b, β⟩, Path.comp_nil]

private theorem cohnModelHom_cohnMonomial_single_of_ne (idx : GhostMonomialIndex E)
    {b' : E} (hb : idx.2.2.1 ≠ b') :
    cohnModelHom R (cohnMonomial R idx)
      (Finsupp.single ⟨b', ⟨b', Path.nil⟩, ⟨b', Path.nil⟩⟩ 1) = 0 := by
  classical
  have hv : cohnModelHom R (cohnVertex R b')
      (Finsupp.single ⟨b', ⟨b', Path.nil⟩, ⟨b', Path.nil⟩⟩ 1) =
      Finsupp.single ⟨b', ⟨b', Path.nil⟩, ⟨b', Path.nil⟩⟩ 1 := by
    rw [cohnModelHom_vertex, modelVertex_single, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  have hmul : cohnMonomial R idx * cohnVertex R b' = 0 := by
    rw [cohnMonomial_def, mul_assoc, cohnGhostPath_mul_cohnVertex_of_ne R idx.2.2.2 hb, mul_zero]
  rw [← hv, ← mul_apply_eq_comp, ← map_mul, hmul, map_zero, LinearMap.zero_apply]

theorem finset_sum_finsupp_apply {α : Type*} (s : Finset α)
    (f : α → GhostMonomialIndex E →₀ R) (j : GhostMonomialIndex E) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem linearIndependent_cohnMonomial :
    LinearIndependent R (cohnMonomial R (E := E)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  let v : GhostMonomialIndex E →₀ R :=
    Finsupp.single ⟨j.2.2.1, ⟨j.2.2.1, Path.nil⟩, ⟨j.2.2.1, Path.nil⟩⟩ 1
  have h0 : (cohnModelHom R (∑ idx ∈ s, g idx • cohnMonomial R idx) v) j = 0 := by
    rw [hg, map_zero, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [map_sum, LinearMap.sum_apply, finset_sum_finsupp_apply] at h0
  have hterm : ∀ idx ∈ s, (cohnModelHom R (g idx • cohnMonomial R idx) v) j =
      if idx = j then g idx else 0 := by
    intro idx _
    rw [map_smul, LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hb : idx.2.2.1 = j.2.2.1
    · have hsingle : cohnModelHom R (cohnMonomial R idx) v = Finsupp.single idx 1 := by
        dsimp only [v]; rw [← hb]; exact cohnModelHom_cohnMonomial_single R idx
      rw [hsingle, Finsupp.single_apply]
      split_ifs with hij
      · rw [mul_one]
      · rw [mul_zero]
    · rw [cohnModelHom_cohnMonomial_single_of_ne R idx hb, Finsupp.coe_zero, Pi.zero_apply,
        mul_zero, ite_eq_right_iff.mpr fun hij ↦ absurd (by subst hij; rfl) hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)] at h0
  exact h0

end CohnBasisModel

/-- Normal-form basis $\mathscr{B}$ of $C_R(E)$: the monomials `cohnPath R α * cohnGhostPath R β`
with `r(α) = r(β)` form an `R`-basis of `CohnPathAlgebra R E`. -/
noncomputable def cohnBasis :
    Module.Basis (GhostMonomialIndex E) R (CohnPathAlgebra R E) :=
  Module.Basis.mk (linearIndependent_cohnMonomial R) (span_cohnMonomial_eq_top R).ge

@[simp] theorem coe_cohnBasis :
    ⇑(cohnBasis R (E := E)) = cohnMonomial R (E := E) :=
  Module.Basis.coe_mk _ _

@[simp] theorem cohnBasis_apply (idx : GhostMonomialIndex E) :
    cohnBasis R (E := E) idx = cohnMonomial R idx := by
  rw [coe_cohnBasis]

/-- Swap of endpoints on `GhostMonomialIndex E`, corresponding to `star` on `cohnBasis`. -/
def GhostMonomialIndex.swap (idx : GhostMonomialIndex E) : GhostMonomialIndex E :=
  ⟨idx.1, idx.2.2, idx.2.1⟩

@[simp, grind =] theorem GhostMonomialIndex.swap_swap (idx : GhostMonomialIndex E) :
    idx.swap.swap = idx := by
  rcases idx with ⟨w, α, β⟩; rfl

theorem GhostMonomialIndex.swap_injective :
    Function.Injective (GhostMonomialIndex.swap (E := E)) := by
  intro a b h
  have := congrArg GhostMonomialIndex.swap h
  simpa only [swap_swap] using this

@[simp, grind =] theorem cohnMonomial_swap (idx : GhostMonomialIndex E) :
    cohnMonomial R idx.swap = star (cohnMonomial R idx) := by
  rcases idx with ⟨w, α, β⟩
  rw [GhostMonomialIndex.swap, star_cohnMonomial]

theorem cohnBasis_swap (idx : GhostMonomialIndex E) :
    cohnBasis R idx.swap = star (cohnBasis R idx) := by
  rw [cohnBasis_apply, cohnBasis_apply, cohnMonomial_swap]

theorem cohnBasis_repr_star (x : CohnPathAlgebra R E) (idx : GhostMonomialIndex E) :
    (cohnBasis R).repr (star x) idx = (cohnBasis R).repr x idx.swap := by
  classical
  have hx : x = ∑ i ∈ ((cohnBasis R).repr x).support,
      ((cohnBasis R).repr x i) • cohnBasis R i := by
    conv_lhs => rw [← (cohnBasis R).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hsx : star x = ∑ i ∈ ((cohnBasis R).repr x).support,
      ((cohnBasis R).repr x i) • cohnBasis R i.swap := by
    conv_lhs => rw [hx, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CohnPathAlgebra.star_smul_ring, cohnBasis_swap]
  conv_lhs => rw [hsx]
  rw [map_sum, finset_sum_finsupp_apply]
  have hterm : ∀ i ∈ ((cohnBasis R).repr x).support,
      ((cohnBasis R).repr (((cohnBasis R).repr x i) • cohnBasis R i.swap)) idx =
        if i = idx.swap then (cohnBasis R).repr x i else 0 := by
    intro i _
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h1 : i.swap = idx
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), mul_one,
        ite_eq_left_iff.mpr (fun hn ↦
          absurd (by subst h1; exact GhostMonomialIndex.swap_swap i) hn)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), mul_zero,
        ite_eq_right_iff.mpr (fun h2 ↦
          absurd (by subst h2; exact GhostMonomialIndex.swap_swap idx) h1)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

end Operations

end CohnBasis

end Papers.arxiv_2503_19291
