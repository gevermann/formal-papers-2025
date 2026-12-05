module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Forsman, "Semi-abelian by Design:
   Johnstone Algebras Unifying Implication and Division", arXiv:2504.19877 (v1),
   https://arxiv.org/abs/2504.19877v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_19877.EquationalOrder

import TauCeti.ModelTheory.Term.Substitution

/-!
# Pointed, Malcev, Protomodular, and Semi-Abelian Theories and No-Go Theorems

Formalization of Section 2 (lines 481–594) of David Forsman, *"Semi-abelian by Design: Johnstone
Algebras Unifying Implication and Division"* (`arXiv:2504.19877v1`), over `L : Language.{u, v}`:
1. Pointed (`IsPointedBy`, `IsPointedTheory`), Malcev (`IsMalcevTerm`, `IsMalcevTheory`),
   protomodular (`ProtomodularTerms`, `ProtomodularTerms.HoldsSyntactically`,
   `IsProtomodularTheory`), and semi-abelian (`IsSemiAbelianTheory`) theories, the repaired Malcev
   term from protomodular terms, preservation under extensions, and the bridge to `BournTerms` and
   categorical `CategoryTheory.IsSemiAbelian` on `Variety.ModelCat`.
2. Monotone (`IsMonotoneStructureOrder`, `IsMonotoneAlgebra`, `IsNonDiscreteMonotoneAlgebra`),
   partially inflationary (`IsPartiallyInflationaryOrder`, `IsPartiallyInflationaryAlgebra`), and
   inflationary (`IsInflationaryOrder`, `IsInflationaryAlgebra`) algebras.
3. No-go theorems for balanced, monotone, partially inflationary, and inflationary theories, plus
   applications to monoids, pointed semilattices, reflexivity-free Heyting semilattices, lattices,
   bounded lattices, lattice-ordered monoids, HBCK- and MCK-algebras, and `(∨, →, ⊤)`-theories.

## Main declarations
- `IsPointedBy`, `IsPointedTheory`, `IsMalcevTerm`, `IsMalcevTheory`, `ProtomodularTerms`,
  `ProtomodularTerms.HoldsSyntactically`, `IsProtomodularTheory`, `IsSemiAbelianTheory`.
- `ProtomodularTerms.malcevTerm`, `ProtomodularTerms.HoldsSyntactically.isMalcevTerm`,
  `IsProtomodularTheory.isMalcevTheory`, `IsMalcevTheory.mono`, `IsProtomodularTheory.mono`,
  `IsMalcevTheory.of_lhom`, `IsProtomodularTheory.of_lhom`,
  `isProtomodularTheory_iff_hasBournTerms`, `Variety.ModelCat.isZero_punitObj_of_isPointedBy`,
  `Variety.ModelCat.isSemiAbelian_of_isPointedBy_of_isProtomodular`.
- `IsMonotoneStructureOrder`, `isMonotoneStructureOrder_iff_componentwise`, `IsMonotoneAlgebra`,
  `IsNonDiscreteMonotoneAlgebra`, `IsPartiallyInflationaryOrder`, `IsPartiallyInflationaryAlgebra`,
  `IsInflationaryOrder`, `IsInflationaryAlgebra`.
- `IsBalancedTheory.not_isMalcevTheory`, `IsMonotoneStructureOrder.eq_of_le_of_isMalcevTheory`,
  `not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra`,
  `satisfiesEquation_var_of_isMonotoneStructureOrder_of_isDirected`,
  `IsPartiallyInflationaryAlgebra.satisfiesEquation_var_of_isProtomodularTheory`,
  `IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory`,
  `noGoCounterexample_literal_malcev_zmod3`, `noGoCounterexample_discrete_monotone_zmod2`.

## Source correspondence
- Source preprint: `main.tex` (`arXiv:2504.19877v1`), lines 481–594.
- Definition 2.1 (lines 484–506): `IsPointedBy`–`IsSemiAbelianTheory`,
  `ProtomodularTerms.HoldsSyntactically.isMalcevTerm`, `IsProtomodularTheory.isMalcevTheory`,
  `IsMalcevTheory.mono`, `IsProtomodularTheory.mono`, `IsMalcevTheory.of_lhom`,
  `IsProtomodularTheory.of_lhom`, `isProtomodularTheory_iff_hasBournTerms`,
  `Variety.ModelCat.isSemiAbelian_of_isPointedBy_of_isProtomodular`.
- Definition 2.2 (lines 508–515): `IsMonotoneStructureOrder`,
  `isMonotoneStructureOrder_iff_componentwise`, `IsMonotoneAlgebra`, `IsNonDiscreteMonotoneAlgebra`,
  `IsPartiallyInflationaryOrder`, `IsPartiallyInflationaryAlgebra`, `IsInflationaryOrder`,
  `IsInflationaryAlgebra`.
- Theorem 2.3 (`\label{No-go theorem}`, lines 517–550): `IsBalancedTheory.not_isMalcevTheory`,
  `IsMonotoneStructureOrder.eq_of_le_of_isMalcevTheory`,
  `not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra`,
  `satisfiesEquation_var_of_isMonotoneStructureOrder_of_isDirected`,
  `IsPartiallyInflationaryAlgebra.satisfiesEquation_var_of_isProtomodularTheory`,
  `IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory`.
- Example 2.4 (`\label{ex:nogo_examples}`, lines 553–594): `not_isMalcevTheory_monoidTheory`,
  `not_isMalcevTheory_pointedSemilatticeTheory`,
  `not_isMalcevTheory_reflexivityFreeHeytingTheory`, `not_isMalcevTheory_latticeTheory`,
  `not_isMalcevTheory_boundedLatticeTheory`, `not_isMalcevTheory_latticeOrderedMonoidTheory`,
  `not_isMalcevTheory_of_modelsBoolImp`, `not_isMalcevTheory_hbckTheory`,
  `not_isMalcevTheory_mckTheory`, `not_isMalcevTheory_of_joinImpTop_model`,
  `not_isMalcevTheory_of_modelsBoolJoinImpTop`.

## Formalization Notes
1. **Malcev term from protomodular terms (lines 498–504)**: with
   `\theta(y, \theta_1(x, y), \ldots, \theta_n(x, y)) \approx x`, the literal inline term
   `\theta(x, \theta_1(y, z), \ldots, \theta_n(y, z))` reverses `(y, z)` inside `\theta_i` when
   checking `p(x, x, y) \approx y` (`noGoCounterexample_literal_malcev_zmod3` on `ZMod 3`);
   `ProtomodularTerms.malcevTerm` uses `\theta(x, \theta_1(z, y), \ldots, \theta_n(z, y))`.
2. **Monotone-algebra no-go hypothesis (line 523)**: every algebra is monotone under the discrete
   order (`a \le b \iff a = b`), witnessed on `ZMod 2` by
   `noGoCounterexample_discrete_monotone_zmod2`. Matching the abstract, introduction, proof
   (line 534), and conclusion, we prove order discreteness, the non-discrete no-go theorem, and
   collapse under directed monotone orders.
-/

@[expose] public section

universe u v u' v' w
open CategoryTheory CategoryTheory.Limits FirstOrder

namespace FirstOrder.Language

/-! ### 1. Pointed, Malcev, Protomodular, and Semi-Abelian Theories -/

section CategoricalAlgebraicTheories
variable {L : Language.{u, v}}

private def pairVal {α : Type*} (x y : α) : ℕ → α
  | 0 => x
  | _ + 1 => y

private theorem comp_vec2 {α : Type*} (r : ℕ → α) (i j : ℕ) : r ∘ ![i, j] = ![r i, r j] := by
  funext k; fin_cases k <;> rfl

private theorem comp_vec3 {α : Type*} (r : ℕ → α) (i j m : ℕ) :
    r ∘ ![i, j, m] = ![r i, r j, r m] := by funext k; fin_cases k <;> rfl

/-- `T` is *pointed by* `c : L.Constants` when `T ⊢ f(c, …, c) ≈ c` for all `f : L.Functions n`. -/
def IsPointedBy (T : Set (L.Equation ℕ)) (c : L.Constants) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), Ded T (Term.func f (fun _ ↦ c.term)) c.term
theorem isPointedBy_def (T : Set (L.Equation ℕ)) (c : L.Constants) :
    IsPointedBy T c = ∀ {n : ℕ} (f : L.Functions n), Ded T (Term.func f (fun _ ↦ c.term)) c.term :=
  rfl
@[grind =] theorem isPointedBy_iff {T : Set (L.Equation ℕ)} {c : L.Constants} :
    IsPointedBy T c ↔
      ∀ {n : ℕ} (f : L.Functions n), Ded T (Term.func f (fun _ ↦ c.term)) c.term := Iff.rfl

/-- `T` is *pointed* when some `c : L.Constants` points `T`. -/
def IsPointedTheory (T : Set (L.Equation ℕ)) : Prop := ∃ c : L.Constants, IsPointedBy T c
theorem isPointedTheory_def (T : Set (L.Equation ℕ)) :
    IsPointedTheory T = ∃ c : L.Constants, IsPointedBy T c := rfl
@[grind =] theorem isPointedTheory_iff {T : Set (L.Equation ℕ)} :
    IsPointedTheory T ↔ ∃ c : L.Constants, IsPointedBy T c := Iff.rfl

/-- `p : L.Term (Fin 3)` is a *Malcev term* for `T` when `T ⊢ p(x, y, y) ≈ x` and
`T ⊢ p(x, x, y) ≈ y`. -/
def IsMalcevTerm (T : Set (L.Equation ℕ)) (p : L.Term (Fin 3)) : Prop :=
  Ded T (p.relabel ![0, 1, 1]) (Term.var 0) ∧ Ded T (p.relabel ![0, 0, 1]) (Term.var 1)
theorem isMalcevTerm_def (T : Set (L.Equation ℕ)) (p : L.Term (Fin 3)) :
    IsMalcevTerm T p =
      (Ded T (p.relabel ![0, 1, 1]) (Term.var 0) ∧ Ded T (p.relabel ![0, 0, 1]) (Term.var 1)) := rfl
@[grind =] theorem isMalcevTerm_iff {T : Set (L.Equation ℕ)} {p : L.Term (Fin 3)} :
    IsMalcevTerm T p ↔
      Ded T (p.relabel ![0, 1, 1]) (Term.var 0) ∧ Ded T (p.relabel ![0, 0, 1]) (Term.var 1) :=
  Iff.rfl

/-- Semantic soundness of a Malcev term `p` in any `T`-algebra `M`. -/
theorem IsMalcevTerm.sound {T : Set (L.Equation ℕ)} {p : L.Term (Fin 3)} (hp : IsMalcevTerm T p)
    {M : Type w} [L.Structure M] (hM : ModelsTheory T M) (x y : M) :
    p.realize ![x, y, y] = x ∧ p.realize ![x, x, y] = y := by
  have h1 := satisfiesEquation_iff.mp (Ded.sound hM hp.1) (pairVal x y)
  have h2 := satisfiesEquation_iff.mp (Ded.sound hM hp.2) (pairVal x y)
  simp only [Term.realize_relabel, comp_vec3, pairVal, Term.realize_var] at h1 h2; exact ⟨h1, h2⟩

/-- `T` is *Malcev* when it admits a ternary Malcev term. -/
def IsMalcevTheory (T : Set (L.Equation ℕ)) : Prop := ∃ p : L.Term (Fin 3), IsMalcevTerm T p
theorem isMalcevTheory_def (T : Set (L.Equation ℕ)) :
    IsMalcevTheory T = ∃ p : L.Term (Fin 3), IsMalcevTerm T p := rfl
@[grind =] theorem isMalcevTheory_iff {T : Set (L.Equation ℕ)} :
    IsMalcevTheory T ↔ ∃ p : L.Term (Fin 3), IsMalcevTerm T p := Iff.rfl

/-- Syntactic protomodularity terms over `L`: an arity `n`, an `(n + 1)`-ary reconstruction term
`θ`, `n` binary terms `θᵢ`, and `n` closed constant terms `tᵢ`. -/
@[ext] structure ProtomodularTerms (L : Language.{u, v}) : Type u where
  /-- Number `n` of binary terms and closed constant terms. -/
  arity : ℕ
  /-- Reconstruction `(arity + 1)`-ary term `θ(x₀, x₁, …, xₙ)`. -/
  recon : L.Term (Fin (arity + 1))
  /-- Binary terms `θᵢ(x, y) : L.Term (Fin 2)`. -/
  bin : Fin arity → L.Term (Fin 2)
  /-- Closed constant terms `tᵢ : L.Term Empty`. -/
  const : Fin arity → L.Term Empty

namespace ProtomodularTerms

/-- Syntactic satisfaction of protomodular terms `pt` in `T`:
`T ⊢ θᵢ(x, x) ≈ tᵢ` for all `i` and `T ⊢ θ(y, θ₁(x, y), …, θₙ(x, y)) ≈ x`. -/
def HoldsSyntactically (pt : L.ProtomodularTerms) (T : Set (L.Equation ℕ)) : Prop :=
  (∀ i : Fin pt.arity, Ded T ((pt.bin i).relabel ![0, 0]) ((pt.const i).relabel Empty.elim)) ∧
    Ded T (pt.recon.subst (Fin.cons (Term.var 1) fun i ↦ (pt.bin i).relabel ![0, 1])) (Term.var 0)
theorem holdsSyntactically_def (pt : L.ProtomodularTerms) (T : Set (L.Equation ℕ)) :
    pt.HoldsSyntactically T =
      ((∀ i : Fin pt.arity, Ded T ((pt.bin i).relabel ![0, 0]) ((pt.const i).relabel Empty.elim)) ∧
        Ded T (pt.recon.subst (Fin.cons (Term.var 1) fun i ↦ (pt.bin i).relabel ![0, 1]))
          (Term.var 0)) := rfl
@[grind =] theorem holdsSyntactically_iff {pt : L.ProtomodularTerms} {T : Set (L.Equation ℕ)} :
    pt.HoldsSyntactically T ↔
      (∀ i : Fin pt.arity, Ded T ((pt.bin i).relabel ![0, 0]) ((pt.const i).relabel Empty.elim)) ∧
        Ded T (pt.recon.subst (Fin.cons (Term.var 1) fun i ↦ (pt.bin i).relabel ![0, 1]))
          (Term.var 0) := Iff.rfl

/-- Semantic soundness of syntactic protomodular terms in any `T`-algebra `M`. -/
theorem HoldsSyntactically.sound {pt : L.ProtomodularTerms} {T : Set (L.Equation ℕ)}
    (h : pt.HoldsSyntactically T) {M : Type w} [L.Structure M] (hM : ModelsTheory T M) :
    (∀ (i : Fin pt.arity) (x : M),
      (pt.bin i).realize ![x, x] = (pt.const i).realize Empty.elim) ∧
    (∀ (x y : M), pt.recon.realize (Fin.cons y fun i ↦ (pt.bin i).realize ![x, y]) = x) := by
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · have hi := satisfiesEquation_iff.mp (Ded.sound hM (h.1 i)) (fun _ ↦ x)
    simp only [Term.realize_relabel, comp_vec2] at hi
    exact hi.trans (congrArg (pt.const i).realize (funext fun e ↦ e.elim))
  · have hr := satisfiesEquation_iff.mp (Ded.sound hM h.2) (pairVal x y)
    simp only [Term.realize_subst, Term.realize_var, pairVal] at hr
    refine (congrArg pt.recon.realize (funext fun j ↦ Fin.cases rfl (fun i ↦ ?_) j)).trans hr
    simp only [Fin.cons_succ, Term.realize_relabel, comp_vec2, pairVal]

/-- Repaired ternary Malcev term `p(x, y, z) := θ(x, θ₁(z, y), …, θₙ(z, y))` from `pt`. -/
def malcevTerm (pt : L.ProtomodularTerms) : L.Term (Fin 3) :=
  pt.recon.subst (Fin.cons (Term.var 0) fun i ↦ (pt.bin i).relabel ![2, 1])
theorem malcevTerm_def (pt : L.ProtomodularTerms) :
    pt.malcevTerm = pt.recon.subst (Fin.cons (Term.var 0) fun i ↦ (pt.bin i).relabel ![2, 1]) :=
  rfl
@[simp, grind =] theorem realize_malcevTerm {M : Type w} [L.Structure M]
    (pt : L.ProtomodularTerms) (x y z : M) :
    pt.malcevTerm.realize ![x, y, z] =
      pt.recon.realize (Fin.cons x fun i ↦ (pt.bin i).realize ![z, y]) := by
  rw [malcevTerm_def, Term.realize_subst]
  congr 1; funext j; refine Fin.cases rfl (fun i ↦ ?_) j
  simp only [Fin.cons_succ, Term.realize_relabel]; congr 1; funext k; fin_cases k <;> rfl

/-- If `pt` holds syntactically in `T`, then `pt.malcevTerm` is a Malcev term for `T`. -/
theorem HoldsSyntactically.isMalcevTerm {pt : L.ProtomodularTerms} {T : Set (L.Equation ℕ)}
    (h : pt.HoldsSyntactically T) : IsMalcevTerm T pt.malcevTerm := by
  rw [isMalcevTerm_iff, ded_iff_semConsequence T (_, _), ded_iff_semConsequence T (_, _),
    semConsequence_iff, semConsequence_iff]
  refine ⟨fun M _ hM ↦ ?_, fun M _ hM ↦ ?_⟩ <;> rw [satisfiesEquation_iff] <;> intro v
  · have hs := h.sound hM
    simp only [Term.realize_relabel, comp_vec3, realize_malcevTerm, Term.realize_var]
    rw [show (fun i ↦ (pt.bin i).realize ![v 1, v 1]) = fun i ↦ (pt.bin i).realize ![v 0, v 0]
      from funext fun i ↦ (hs.1 i (v 1)).trans (hs.1 i (v 0)).symm]
    exact hs.2 (v 0) (v 0)
  · simp only [Term.realize_relabel, comp_vec3, realize_malcevTerm, Term.realize_var]
    exact (h.sound hM).2 (v 1) (v 0)

/-- Push protomodular terms forward along a language homomorphism `φ : L →ᴸ L'`. -/
def map {L' : Language.{u', v'}} (φ : L →ᴸ L') (pt : L.ProtomodularTerms) :
    L'.ProtomodularTerms :=
  ⟨pt.arity, φ.onTerm pt.recon, fun i ↦ φ.onTerm (pt.bin i), fun i ↦ φ.onTerm (pt.const i)⟩
theorem map_def {L' : Language.{u', v'}} (φ : L →ᴸ L') (pt : L.ProtomodularTerms) :
    pt.map φ = ⟨pt.arity, φ.onTerm pt.recon, fun i ↦ φ.onTerm (pt.bin i),
      fun i ↦ φ.onTerm (pt.const i)⟩ := rfl

end ProtomodularTerms

/-- `T` is *protomodular* when it admits syntactic protomodular terms. -/
def IsProtomodularTheory (T : Set (L.Equation ℕ)) : Prop :=
  ∃ pt : L.ProtomodularTerms, pt.HoldsSyntactically T
theorem isProtomodularTheory_def (T : Set (L.Equation ℕ)) :
    IsProtomodularTheory T = ∃ pt : L.ProtomodularTerms, pt.HoldsSyntactically T := rfl
@[grind =] theorem isProtomodularTheory_iff {T : Set (L.Equation ℕ)} :
    IsProtomodularTheory T ↔ ∃ pt : L.ProtomodularTerms, pt.HoldsSyntactically T := Iff.rfl

/-- `T` is *semi-abelian* when it is both pointed and protomodular. -/
def IsSemiAbelianTheory (T : Set (L.Equation ℕ)) : Prop :=
  IsPointedTheory T ∧ IsProtomodularTheory T
theorem isSemiAbelianTheory_def (T : Set (L.Equation ℕ)) :
    IsSemiAbelianTheory T = (IsPointedTheory T ∧ IsProtomodularTheory T) := rfl
@[grind =] theorem isSemiAbelianTheory_iff {T : Set (L.Equation ℕ)} :
    IsSemiAbelianTheory T ↔ IsPointedTheory T ∧ IsProtomodularTheory T := Iff.rfl

/-- Every protomodular theory is a Malcev theory. -/
theorem IsProtomodularTheory.isMalcevTheory {T : Set (L.Equation ℕ)}
    (h : IsProtomodularTheory T) : IsMalcevTheory T :=
  let ⟨pt, hpt⟩ := h; ⟨pt.malcevTerm, hpt.isMalcevTerm⟩

/-- Being a Malcev theory is preserved under deductive theory extensions (`T' ⊢ φ` for `φ ∈ T`). -/
theorem IsMalcevTheory.of_ded {T T' : Set (L.Equation ℕ)} (hsub : ∀ e ∈ T, Ded T' e.1 e.2)
    (h : IsMalcevTheory T) : IsMalcevTheory T' :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h1.cut hsub, h2.cut hsub⟩

/-- Monotonicity of `IsMalcevTheory` under inclusion of axiom sets `T ⊆ T'`. -/
theorem IsMalcevTheory.mono {T T' : Set (L.Equation ℕ)} (hsub : T ⊆ T')
    (h : IsMalcevTheory T) : IsMalcevTheory T' := h.of_ded fun _ he ↦ Ded.ext (hsub he)

/-- Being a protomodular theory is preserved under deductive theory extensions. -/
theorem IsProtomodularTheory.of_ded {T T' : Set (L.Equation ℕ)} (hsub : ∀ e ∈ T, Ded T' e.1 e.2)
    (h : IsProtomodularTheory T) : IsProtomodularTheory T' :=
  let ⟨pt, h1, h2⟩ := h; ⟨pt, fun i ↦ (h1 i).cut hsub, h2.cut hsub⟩

/-- Monotonicity of `IsProtomodularTheory` under inclusion of axiom sets `T ⊆ T'`. -/
theorem IsProtomodularTheory.mono {T T' : Set (L.Equation ℕ)} (hsub : T ⊆ T')
    (h : IsProtomodularTheory T) : IsProtomodularTheory T' := h.of_ded fun _ he ↦ Ded.ext (hsub he)

private theorem onTerm_relabel {L' : Language.{u', v'}} (φ : L →ᴸ L') {α β : Type*}
    (g : α → β) (t : L.Term α) : φ.onTerm (t.relabel g) = (φ.onTerm t).relabel g := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, LHom.onTerm_subst]; rfl

/-- Being a Malcev theory is preserved under signature extensions along `φ : L →ᴸ L'`. -/
theorem IsMalcevTheory.of_lhom {L' : Language.{u', v'}} (φ : L →ᴸ L')
    {T : Set (L.Equation ℕ)} {T' : Set (L'.Equation ℕ)}
    (hsub : ∀ e ∈ T, Ded T' (φ.onTerm e.1) (φ.onTerm e.2)) (h : IsMalcevTheory T) :
    IsMalcevTheory T' := by
  obtain ⟨p, h1, h2⟩ := h
  have hcut : ∀ e ∈ (fun e : L.Equation ℕ ↦ (φ.onTerm e.1, φ.onTerm e.2)) '' T, Ded T' e.1 e.2 := by
    rintro _ ⟨e, he, rfl⟩; exact hsub e he
  exact ⟨φ.onTerm p, by simpa only [onTerm_relabel, LHom.onTerm] using (h1.onTerm φ).cut hcut,
    by simpa only [onTerm_relabel, LHom.onTerm] using (h2.onTerm φ).cut hcut⟩

/-- Being a protomodular theory is preserved under signature extensions along `φ : L →ᴸ L'`. -/
theorem IsProtomodularTheory.of_lhom {L' : Language.{u', v'}} (φ : L →ᴸ L')
    {T : Set (L.Equation ℕ)} {T' : Set (L'.Equation ℕ)}
    (hsub : ∀ e ∈ T, Ded T' (φ.onTerm e.1) (φ.onTerm e.2)) (h : IsProtomodularTheory T) :
    IsProtomodularTheory T' := by
  obtain ⟨pt, h1, h2⟩ := h
  have hcut : ∀ e ∈ (fun e : L.Equation ℕ ↦ (φ.onTerm e.1, φ.onTerm e.2)) '' T, Ded T' e.1 e.2 := by
    rintro _ ⟨e, he, rfl⟩; exact hsub e he
  refine ⟨pt.map φ, fun i ↦ ?_, ?_⟩
  · simpa only [ProtomodularTerms.map, onTerm_relabel] using ((h1 i).onTerm φ).cut hcut
  · have hd := (h2.onTerm φ).cut hcut; rw [LHom.onTerm_subst] at hd
    let σL : Fin (pt.arity + 1) → L.Term ℕ :=
      Fin.cons (Term.var 1) fun i ↦ (pt.bin i).relabel ![0, 1]
    have harg : (fun j ↦ φ.onTerm (σL j)) =
        Fin.cons (Term.var 1) (fun i ↦ (φ.onTerm (pt.bin i)).relabel ![0, 1]) := by
      funext j; refine Fin.cases rfl (fun i ↦ ?_) j; simp only [σL, Fin.cons_succ, onTerm_relabel]
    rwa [harg] at hd

end CategoricalAlgebraicTheories

/-! ### 2. Bridge to `BournTerms` and Categorical `CategoryTheory.IsSemiAbelian` -/

section CategoricalBridge
variable {L : Language.{u, v}}

/-- Convert `ProtomodularTerms` (`θ(y, θᵢ(x, y)) ≈ x`) to `BournTerms` (`t(x, tᵢ(x, y)) = y`). -/
def ProtomodularTerms.toBournTerms (pt : L.ProtomodularTerms) : L.BournTerms :=
  ⟨pt.arity, pt.const, fun i ↦ (pt.bin i).relabel ![1, 0], pt.recon⟩
theorem ProtomodularTerms.toBournTerms_def (pt : L.ProtomodularTerms) :
    pt.toBournTerms = ⟨pt.arity, pt.const, fun i ↦ (pt.bin i).relabel ![1, 0], pt.recon⟩ := rfl

/-- Convert `BournTerms` to `ProtomodularTerms` by swapping the binary arguments. -/
def BournTerms.toProtomodularTerms (bt : L.BournTerms) : L.ProtomodularTerms :=
  ⟨bt.arity, bt.recon, fun i ↦ (bt.bin i).relabel ![1, 0], bt.const⟩
theorem BournTerms.toProtomodularTerms_def (bt : L.BournTerms) :
    bt.toProtomodularTerms = ⟨bt.arity, bt.recon, fun i ↦ (bt.bin i).relabel ![1, 0], bt.const⟩ :=
  rfl

private theorem realize_relabel_swap {M : Type w} [L.Structure M] (t : L.Term (Fin 2)) (x y : M) :
    (t.relabel ![1, 0]).realize ![x, y] = t.realize ![y, x] := by
  rw [Term.realize_relabel]; congr 1; funext k; fin_cases k <;> rfl

/-- Modeling `finEquationsToNat V.equations` is equivalent to modeling the variety `V`. -/
theorem modelsTheory_finEquationsToNat_iff (V : L.Variety) (M : Type w) [L.Structure M] :
    ModelsTheory (finEquationsToNat V.equations) M ↔ V.Models M := by
  simp only [modelsTheory_iff, finEquationsToNat_def, Set.forall_mem_image, Variety.models_iff]
  refine forall₂_congr fun e _ ↦ ?_; rw [satisfiesEquation_iff, satisfiesEquation_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · by_cases h0 : e.1 = 0
    · have hterm (t : L.Term (Fin e.1)) (u : ℕ → M) :
          (t.relabel Fin.val).realize u = t.realize v := by
        rw [Term.realize_relabel]; congr 1; funext i; exact (h0 ▸ i : Fin 0).elim0
      by_cases hne : Nonempty M
      · obtain ⟨m⟩ := hne; simpa only [hterm] using h (fun _ ↦ m)
      · have hzero (t : L.Term (Fin e.1)) : False := by
          induction t with
          | var i => exact (h0 ▸ i : Fin 0).elim0
          | func f ts => exact hne ⟨Structure.funMap f (fun j ↦ (ts j).realize v)⟩
        exact (hzero e.2.1).elim
    · let r : ℕ → M := fun k ↦ if hk : k < e.1 then v ⟨k, hk⟩ else v ⟨0, Nat.pos_of_ne_zero h0⟩
      have hcomp : r ∘ Fin.val = v := funext fun i ↦ by simp [r, i.2]
      simpa only [Term.realize_relabel, hcomp] using h r
  · rw [Term.realize_relabel, Term.realize_relabel]; exact h (v ∘ Fin.val)

/-- Syntactic protomodularity of `finEquationsToNat V.equations` is equivalent to
`V.toQuasivariety.HasBournTerms`. -/
theorem isProtomodularTheory_iff_hasBournTerms (V : L.Variety) :
    IsProtomodularTheory (finEquationsToNat V.equations) ↔ V.toQuasivariety.HasBournTerms := by
  refine ⟨fun ⟨pt, hpt⟩ ↦ ⟨pt.toBournTerms, fun M _ hM ↦ ?_⟩, fun ⟨bt, hbt⟩ ↦ ?_⟩
  · have hs := hpt.sound
      ((modelsTheory_finEquationsToNat_iff V M).mpr ((V.toQuasivariety_models_iff M).mp hM))
    refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
    · change ((pt.bin i).relabel ![1, 0]).realize ![x, x] = _
      rw [realize_relabel_swap]; exact hs.1 i x
    · change pt.recon.realize (Fin.cons x fun i ↦ ((pt.bin i).relabel ![1, 0]).realize ![x, y]) = y
      rw [show (fun i ↦ ((pt.bin i).relabel ![1, 0]).realize ![x, y]) =
        fun i ↦ (pt.bin i).realize ![y, x] from funext fun i ↦ realize_relabel_swap _ x y]
      exact hs.2 y x
  · refine ⟨bt.toProtomodularTerms, fun i ↦ ?_, ?_⟩ <;>
      rw [ded_iff_semConsequence _ (_, _), semConsequence_iff] <;> intro M _ hM <;>
      have hb := hbt M ((V.toQuasivariety_models_iff M).mpr
        ((modelsTheory_finEquationsToNat_iff V M).mp hM)) <;>
      rw [satisfiesEquation_iff] <;> intro v
    · change (((bt.bin i).relabel ![1, 0]).relabel ![0, 0]).realize v =
        ((bt.const i).relabel Empty.elim).realize v
      rw [Term.realize_relabel, comp_vec2, realize_relabel_swap, Term.realize_relabel,
        show v ∘ Empty.elim = Empty.elim from funext fun e ↦ e.elim]
      exact hb.bin_diag i (v 0)
    · let σ : Fin (bt.arity + 1) → L.Term ℕ :=
        Fin.cons (Term.var 1) fun i ↦ ((bt.bin i).relabel ![1, 0]).relabel ![0, 1]
      change (bt.recon.subst σ).realize v = (Term.var 0 : L.Term ℕ).realize v
      rw [Term.realize_subst, Term.realize_var]
      have harg : (fun j ↦ (σ j).realize v) =
          Fin.cons (v 1) fun i ↦ (bt.bin i).realize ![v 1, v 0] := by
        funext j; refine Fin.cases rfl (fun i ↦ ?_) j
        simp only [σ, Fin.cons_succ, Term.realize_relabel, comp_vec2]
        congr 1; funext k; fin_cases k <;> rfl
      rw [harg]; exact hb.recon_eq (v 1) (v 0)

namespace Variety.ModelCat

/-- Over `[L.IsAlgebraic]`, if `V` is pointed by `c`, then `punitObj` is a zero object in
`Variety.ModelCat V`. -/
theorem isZero_punitObj_of_isPointedBy [L.IsAlgebraic] {V : L.Variety} {c : L.Constants}
    (hc : IsPointedBy (finEquationsToNat V.equations) c) :
    IsZero (Quasivariety.ModelCat.punitObj.{u, v, w} V.toQuasivariety) := by
  refine ⟨fun Y ↦ ?_, fun Y ↦ ⟨⟨⟨Quasivariety.ModelCat.ofHom (Language.Hom.terminal L Y)⟩,
    fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩⟩⟩
  have hYmod := (modelsTheory_finEquationsToNat_iff V Y).mpr (Variety.ModelCat.models_variety Y)
  let toY : Quasivariety.ModelCat.punitObj.{u, v, w} V.toQuasivariety ⟶ Y :=
    Quasivariety.ModelCat.ofHom
      { toFun := fun _ ↦ (c : Y)
        map_fun' := fun {_} f _ ↦ by
          have hded := satisfiesEquation_iff.mp (Ded.sound hYmod (hc f)) (fun _ ↦ (c : Y))
          simp only [Term.realize_func, Term.realize_constants] at hded; exact hded.symm
        map_rel' := fun {_} r _ _ ↦ isEmptyElim r }
  refine ⟨⟨⟨toY⟩, fun g ↦ Quasivariety.ModelCat.hom_ext fun (u : PUnit.{w + 1}) ↦ ?_⟩⟩
  exact (congrArg g.hom (Subsingleton.elim u (c : PUnit.{w + 1}))).trans (g.hom.map_constants c)

/-- Zero-morphism structure on `Variety.ModelCat V` induced by a pointed constant `c`. -/
@[instance_reducible]
noncomputable def hasZeroMorphismsOfIsPointedBy [L.IsAlgebraic] {V : L.Variety} {c : L.Constants}
    (hc : IsPointedBy (finEquationsToNat V.equations) c) :
    HasZeroMorphisms (Variety.ModelCat.{u, v, w} V) :=
  (isZero_punitObj_of_isPointedBy hc).hasZeroMorphisms

/-- Over `[L.IsAlgebraic]`, if the theory of `V` is pointed by `c` and protomodular, then
`Variety.ModelCat.{u, v, max u w} V` is a semi-abelian category. -/
theorem isSemiAbelian_of_isPointedBy_of_isProtomodular [L.IsAlgebraic] {V : L.Variety}
    {c : L.Constants} (hc : IsPointedBy (finEquationsToNat V.equations) c)
    (hpm : IsProtomodularTheory (finEquationsToNat V.equations)) :
    @IsSemiAbelian (Variety.ModelCat.{u, v, max u w} V) _ (hasZeroMorphismsOfIsPointedBy hc) := by
  let _ : HasZeroMorphisms (Variety.ModelCat.{u, v, max u w} V) :=
    hasZeroMorphismsOfIsPointedBy hc
  have hZero : HasZeroObject (Variety.ModelCat.{u, v, max u w} V) :=
    (isZero_punitObj_of_isPointedBy hc).hasZeroObject
  have hBourn : IsBournProtomodular (Variety.ModelCat.{u, v, max u w} V) :=
    (Variety.isBournProtomodular_max_iff_hasBournTerms V).mpr
      ((isProtomodularTheory_iff_hasBournTerms V).mp hpm)
  exact ⟨⟨hZero⟩, hBourn.isProtomodular, Variety.ModelCat.isBarrExact V,
    inferInstance, inferInstance⟩

end Variety.ModelCat
end CategoricalBridge

/-! ### 3. Monotone, Partially Inflationary, and Inflationary Algebras -/

section OrderedAlgebras

/-- `le` makes `M` a *monotone structure* when every `Structure.funMap f` preserves `le`. -/
def IsMonotoneStructureOrder (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x y : Fin n → M),
    (∀ i, le.le (x i) (y i)) → le.le (Structure.funMap f x) (Structure.funMap f y)
theorem isMonotoneStructureOrder_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) :
    IsMonotoneStructureOrder L M le = ∀ {n : ℕ} (f : L.Functions n) (x y : Fin n → M),
      (∀ i, le.le (x i) (y i)) → le.le (Structure.funMap f x) (Structure.funMap f y) := rfl
@[grind =] theorem isMonotoneStructureOrder_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {le : PartialOrder M} :
    IsMonotoneStructureOrder L M le ↔ ∀ {n : ℕ} (f : L.Functions n) (x y : Fin n → M),
      (∀ i, le.le (x i) (y i)) → le.le (Structure.funMap f x) (Structure.funMap f y) := Iff.rfl

/-- Simultaneous monotonicity on `(M, le)` is equivalent to componentwise monotonicity. -/
theorem isMonotoneStructureOrder_iff_componentwise (L : Language.{u, v}) (M : Type w)
    [L.Structure M] (le : PartialOrder M) :
    IsMonotoneStructureOrder L M le ↔
      ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M) (i : Fin n) (a : M),
        le.le (x i) a →
          le.le (Structure.funMap f x) (Structure.funMap f (Function.update x i a)) := by
  classical
  refine ⟨fun h n f x i a hxa ↦ h f x (Function.update x i a) fun j ↦ ?_, fun h n f x y hxy ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hxa
    · simp only [Function.update_of_ne hji]; exact le.le_refl (x j)
  · have hstep : ∀ k ≤ n, le.le (Structure.funMap f x)
        (Structure.funMap f (fun i : Fin n ↦ if i.1 < k then y i else x i)) := by
      intro k hk; induction k with
      | zero => simpa only [Nat.not_lt_zero, ↓reduceIte] using le.le_refl _
      | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_le hk
        let z : Fin n → M := fun i ↦ if i.1 < k then y i else x i
        have hupd : Function.update z ⟨k, hk'⟩ (y ⟨k, hk'⟩) =
            (fun i : Fin n ↦ if i.1 < k + 1 then y i else x i) := by
          funext i; by_cases hik : i = ⟨k, hk'⟩
          · subst hik; simp
          · simp [Function.update_of_ne hik, z, le_iff_lt_or_eq,
              show i.1 ≠ k from fun hEq ↦ hik (Fin.ext hEq)]
        exact le.le_trans _ _ _ (ih (Nat.le_of_succ_le hk))
          (hupd ▸ h f z ⟨k, hk'⟩ (y ⟨k, hk'⟩) (by simp [z, hxy ⟨k, hk'⟩]))
    have hfin : (fun i : Fin n ↦ if i.1 < n then y i else x i) = y := funext fun i ↦ by simp [i.2]
    simpa only [hfin] using hstep n le_rfl

/-- `M` is a *monotone algebra* when it admits a monotone partial order. -/
def IsMonotoneAlgebra (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le
theorem isMonotoneAlgebra_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsMonotoneAlgebra L M = ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le := rfl
@[grind =] theorem isMonotoneAlgebra_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsMonotoneAlgebra L M ↔ ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le := Iff.rfl

/-- `M` is a *non-discrete monotone algebra* if it admits a non-discrete monotone partial order. -/
def IsNonDiscreteMonotoneAlgebra (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le ∧ ∃ a b : M, @LT.lt M le.toLT a b
theorem isNonDiscreteMonotoneAlgebra_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsNonDiscreteMonotoneAlgebra L M =
      ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le ∧ ∃ a b : M, @LT.lt M le.toLT a b :=
  rfl
@[grind =] theorem isNonDiscreteMonotoneAlgebra_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsNonDiscreteMonotoneAlgebra L M ↔
      ∃ le : PartialOrder M, IsMonotoneStructureOrder L M le ∧ ∃ a b : M, @LT.lt M le.toLT a b :=
  Iff.rfl

/-- `le` on `M` is *partially inflationary* when no constant is minimum and every operation of
arity `n > 0` is inflationary in some coordinate `i : Fin n`. -/
def IsPartiallyInflationaryOrder (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) : Prop :=
  (∀ c : L.Constants, ¬ ∀ x : M, le.le (c : M) x) ∧
    ∀ {n : ℕ}, 0 < n → ∀ f : L.Functions n, ∃ i : Fin n, ∀ x : Fin n → M,
      le.le (x i) (Structure.funMap f x)
theorem isPartiallyInflationaryOrder_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) :
    IsPartiallyInflationaryOrder L M le = ((∀ c : L.Constants, ¬ ∀ x : M, le.le (c : M) x) ∧
      ∀ {n : ℕ}, 0 < n → ∀ f : L.Functions n, ∃ i : Fin n, ∀ x : Fin n → M,
        le.le (x i) (Structure.funMap f x)) := rfl
@[grind =] theorem isPartiallyInflationaryOrder_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {le : PartialOrder M} :
    IsPartiallyInflationaryOrder L M le ↔ (∀ c : L.Constants, ¬ ∀ x : M, le.le (c : M) x) ∧
      ∀ {n : ℕ}, 0 < n → ∀ f : L.Functions n, ∃ i : Fin n, ∀ x : Fin n → M,
        le.le (x i) (Structure.funMap f x) := Iff.rfl

/-- `M` is a *partially inflationary algebra* when it admits a partially inflationary order. -/
def IsPartiallyInflationaryAlgebra (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ le : PartialOrder M, IsPartiallyInflationaryOrder L M le
theorem isPartiallyInflationaryAlgebra_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsPartiallyInflationaryAlgebra L M =
      ∃ le : PartialOrder M, IsPartiallyInflationaryOrder L M le := rfl
@[grind =] theorem isPartiallyInflationaryAlgebra_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsPartiallyInflationaryAlgebra L M ↔
      ∃ le : PartialOrder M, IsPartiallyInflationaryOrder L M le := Iff.rfl

/-- `le` on `M` is *inflationary* when it is partially inflationary and every constant symbol is
interpreted as the maximum element of `(M, le)`. -/
def IsInflationaryOrder (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) : Prop :=
  IsPartiallyInflationaryOrder L M le ∧ ∀ (c : L.Constants) (x : M), le.le x (c : M)
theorem isInflationaryOrder_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (le : PartialOrder M) :
    IsInflationaryOrder L M le =
      (IsPartiallyInflationaryOrder L M le ∧ ∀ (c : L.Constants) (x : M), le.le x (c : M)) := rfl
@[grind =] theorem isInflationaryOrder_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {le : PartialOrder M} :
    IsInflationaryOrder L M le ↔
      IsPartiallyInflationaryOrder L M le ∧ ∀ (c : L.Constants) (x : M), le.le x (c : M) := Iff.rfl

/-- `M` is an *inflationary algebra* when it admits an inflationary partial order. -/
def IsInflationaryAlgebra (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ le : PartialOrder M, IsInflationaryOrder L M le
theorem isInflationaryAlgebra_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsInflationaryAlgebra L M = ∃ le : PartialOrder M, IsInflationaryOrder L M le := rfl
@[grind =] theorem isInflationaryAlgebra_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsInflationaryAlgebra L M ↔ ∃ le : PartialOrder M, IsInflationaryOrder L M le := Iff.rfl

/-- Every inflationary algebra is in particular a partially inflationary algebra. -/
theorem IsInflationaryAlgebra.isPartiallyInflationaryAlgebra {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsInflationaryAlgebra L M) : IsPartiallyInflationaryAlgebra L M :=
  let ⟨le, hle⟩ := h; ⟨le, hle.1⟩

end OrderedAlgebras

/-! ### 4. No-Go Theorems for Malcev and Protomodular Theories -/

section NoGoTheorems
variable {L : Language.{u, v}}

/-- **No-go theorem (Balanced Theories)**: no balanced equational theory `T` can be Malcev. -/
theorem IsBalancedTheory.not_isMalcevTheory {T : Set (L.Equation ℕ)} (hT : IsBalancedTheory T) :
    ¬ IsMalcevTheory T := by
  rintro ⟨p, h1, h2⟩
  have hb1 := Equation.isBalanced_iff.mp (hT.isBalanced_of_ded h1)
  have hb2 := Equation.isBalanced_iff.mp (hT.isBalanced_of_ded h2)
  rw [Term.varFinset_relabel] at hb1 hb2
  have hmem1 : (1 : ℕ) ∈ p.varFinset.image ![0, 0, 1] := by rw [hb2]; simp
  have h2_mem : (2 : Fin 3) ∈ p.varFinset := by
    obtain ⟨k, hk, hk1⟩ := Finset.mem_image.mp hmem1
    fin_cases k
    · simp at hk1
    · simp at hk1
    · exact hk
  have h1_in_hb1 : (1 : ℕ) ∈ p.varFinset.image ![0, 1, 1] := Finset.mem_image.mpr ⟨2, h2_mem, rfl⟩
  rw [hb1] at h1_in_hb1; simp at h1_in_hb1

/-- Every term realization in a monotone structure `(M, le)` is monotone in its valuation. -/
theorem IsMonotoneStructureOrder.realize_le {M : Type w} [L.Structure M] {le : PartialOrder M}
    (hmono : IsMonotoneStructureOrder L M le) {α : Type*} (t : L.Term α) {v₁ v₂ : α → M}
    (hv : ∀ a, le.le (v₁ a) (v₂ a)) : le.le (t.realize v₁) (t.realize v₂) := by
  induction t with
  | var a => exact hv a
  | func f _ ih => simp only [Term.realize_func]; exact hmono f _ _ fun i ↦ ih i

/-- **No-go theorem (Monotone Algebras, order discreteness)**: if `M` models a Malcev theory `T`
and `le` is a monotone partial order on `M`, then `le` is discrete (`a ≤ b → a = b`). -/
theorem IsMonotoneStructureOrder.eq_of_le_of_isMalcevTheory {T : Set (L.Equation ℕ)} {M : Type w}
    [L.Structure M] {le : PartialOrder M} (hM : ModelsTheory T M) (hMal : IsMalcevTheory T)
    (hmono : IsMonotoneStructureOrder L M le) ⦃a b : M⦄ (hab : le.le a b) : a = b := by
  obtain ⟨p, hp⟩ := hMal; have ⟨hxyy, hxxy⟩ := hp.sound hM a b
  have hle : le.le (p.realize ![a, a, b]) (p.realize ![a, b, b]) :=
    hmono.realize_le p fun k ↦ by fin_cases k; exacts [le.le_refl a, hab, le.le_refl b]
  rw [hxxy, hxyy] at hle; exact le.le_antisymm a b hab hle

/-- **No-go theorem (Non-Discrete Monotone Algebras)**: no equational theory `T` admitting a
non-discrete monotone `T`-algebra can be Malcev. -/
theorem not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra {T : Set (L.Equation ℕ)} {M : Type w}
    [L.Structure M] (hM : ModelsTheory T M) (hnd : IsNonDiscreteMonotoneAlgebra L M) :
    ¬ IsMalcevTheory T := by
  intro hMal; obtain ⟨le, hmono, a, b, hlt⟩ := hnd; let _ : PartialOrder M := le
  exact (ne_of_lt hlt) (hmono.eq_of_le_of_isMalcevTheory hM hMal (le_of_lt hlt))

/-- **No-go theorem (Directed Monotone Algebras)**: if `M` models a Malcev theory `T` and admits a
directed monotone partial order `le`, then `M` collapses (`M ⊨ x₀ ≈ x₁`). -/
theorem satisfiesEquation_var_of_isMonotoneStructureOrder_of_isDirected {T : Set (L.Equation ℕ)}
    {M : Type w} [L.Structure M] {le : PartialOrder M} (hM : ModelsTheory T M)
    (hMal : IsMalcevTheory T) (hmono : IsMonotoneStructureOrder L M le)
    (hdir : IsDirected M le.le) : SatisfiesEquation M (Term.var (L := L) 0) (Term.var 1) := by
  rw [satisfiesEquation_iff]; intro v; obtain ⟨c, hac, hbc⟩ := hdir.directed (v 0) (v 1)
  exact (hmono.eq_of_le_of_isMalcevTheory hM hMal hac).trans
    (hmono.eq_of_le_of_isMalcevTheory hM hMal hbc).symm

private theorem const_eq_funMap {M : Type w} [L.Structure M] (c : L.Functions 0)
    (x : Fin 0 → M) : Structure.funMap c x = (c : M) :=
  congrArg (Structure.funMap c) (Subsingleton.elim x default)

private theorem eq_of_realize_le_var_of_isPartiallyInflationaryOrder {M : Type w} [L.Structure M]
    {le : PartialOrder M} (hpi : IsPartiallyInflationaryOrder L M le) {α : Type*}
    (t : L.Term α) (x : α) (hle : ∀ v : α → M, le.le (t.realize v) (v x)) :
    ∀ v : α → M, t.realize v = v x := by
  classical
  induction t with
  | var a =>
    intro v; by_cases hax : a = x
    · rw [hax]; rfl
    · have h2 : le.le (v x) (v a) := by
        let w : α → M := fun y ↦ if y = x then v a else v x
        simpa only [Term.realize_var, w, hax, ↓reduceIte] using hle w
      exact le.le_antisymm _ _ (hle v) h2
  | @func n f ts ih =>
    cases n with
    | zero =>
      exfalso; refine hpi.1 f fun m ↦ ?_
      have hm := hle (fun _ ↦ m); rwa [Term.realize_func, const_eq_funMap] at hm
    | succ k =>
      obtain ⟨i, hi⟩ := hpi.2 (Nat.succ_pos k) f
      have heqi := ih i fun v ↦ le.le_trans _ _ _ (hi fun j ↦ (ts j).realize v) (hle v)
      exact fun v ↦ le.le_antisymm _ _ (hle v) (heqi v ▸ hi fun j ↦ (ts j).realize v)

private theorem exists_subst_eq_var_of_isPartiallyInflationaryOrder {M : Type w} [L.Structure M]
    {le : PartialOrder M} (hpi : IsPartiallyInflationaryOrder L M le) {α β : Type*}
    (t : L.Term α) (σ : α → L.Term β) (x : β)
    (hle : ∀ v : β → M, le.le ((t.subst σ).realize v) (v x)) :
    ∃ a : α, ∀ v : β → M, (σ a).realize v = v x := by
  induction t with
  | var a => exact ⟨a, eq_of_realize_le_var_of_isPartiallyInflationaryOrder hpi (σ a) x hle⟩
  | @func n f ts ih =>
    cases n with
    | zero =>
      exfalso; refine hpi.1 f fun m ↦ ?_
      have hm := hle (fun _ ↦ m); rwa [Term.subst, Term.realize_func, const_eq_funMap] at hm
    | succ k =>
      obtain ⟨i, hi⟩ := hpi.2 (Nat.succ_pos k) f
      exact ih i fun v ↦ le.le_trans _ _ _ (hi fun j ↦ ((ts j).subst σ).realize v) (hle v)

/-- **No-go theorem (Partially Inflationary Algebras, protomodular case)**: if `M` is a partially
inflationary `T`-algebra and `T` is protomodular, then `M` collapses (`M ⊨ x₀ ≈ x₁`). -/
theorem IsPartiallyInflationaryAlgebra.satisfiesEquation_var_of_isProtomodularTheory
    {T : Set (L.Equation ℕ)} {M : Type w} [L.Structure M]
    (hpi : IsPartiallyInflationaryAlgebra L M) (hM : ModelsTheory T M)
    (hpm : IsProtomodularTheory T) : SatisfiesEquation M (Term.var (L := L) 0) (Term.var 1) := by
  obtain ⟨le, hle⟩ := hpi; obtain ⟨pt, hpt⟩ := hpm; have hsound := hpt.sound hM
  let σ : Fin (pt.arity + 1) → L.Term (Fin 2) := Fin.cons (Term.var 1) pt.bin
  have hrecon_le : ∀ v : Fin 2 → M, le.le ((pt.recon.subst σ).realize v) (v 0) := by
    intro v; rw [Term.realize_subst]
    have harg : (fun j : Fin (pt.arity + 1) ↦ (σ j).realize v) =
        Fin.cons (v 1) fun i ↦ (pt.bin i).realize ![v 0, v 1] := by
      funext j; refine Fin.cases rfl (fun i ↦ ?_) j
      simp only [σ, Fin.cons_succ]; congr 1; funext k; fin_cases k <;> rfl
    rw [harg, hsound.2 (v 0) (v 1)]
  obtain ⟨j, hj⟩ := exists_subst_eq_var_of_isPartiallyInflationaryOrder hle pt.recon σ 0 hrecon_le
  revert hj; refine Fin.cases (fun hj ↦ ?_) (fun i hj ↦ ?_) j
  · rw [satisfiesEquation_iff]; intro v; exact (hj ![v 0, v 1]).symm
  · rw [satisfiesEquation_iff]; intro v
    exact (hj ![v 0, v 0]).symm.trans
      ((hsound.1 i (v 0)).trans ((hsound.1 i (v 1)).symm.trans (hj ![v 1, v 1])))

private theorem exists_var_le_realize_of_isInflationaryOrder {M : Type w} [L.Structure M]
    {le : PartialOrder M} (hinf : IsInflationaryOrder L M le) {α : Type*} (t : L.Term α) :
    (∀ v : α → M, ∀ m : M, le.le m (t.realize v)) ∨
      ∃ a : α, ∀ v : α → M, le.le (v a) (t.realize v) := by
  induction t with
  | var a => exact Or.inr ⟨a, fun v ↦ le.le_refl (v a)⟩
  | @func n f ts ih =>
    cases n with
    | zero =>
      exact Or.inl fun v m ↦ by rw [Term.realize_func, const_eq_funMap]; exact hinf.2 f m
    | succ k =>
      obtain ⟨i, hi⟩ := hinf.1.2 (Nat.succ_pos k) f
      rcases ih i with htop | ⟨a, ha⟩
      · exact Or.inl fun v m ↦ le.le_trans _ _ _ (htop v m) (hi fun j ↦ (ts j).realize v)
      · exact Or.inr ⟨a, fun v ↦ le.le_trans _ _ _ (ha v) (hi fun j ↦ (ts j).realize v)⟩

/-- **No-go theorem (Inflationary Algebras, Malcev case)**: if `M` is an inflationary `T`-algebra
and `T` is Malcev, then `M` collapses (`M ⊨ x₀ ≈ x₁`). -/
theorem IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory {T : Set (L.Equation ℕ)}
    {M : Type w} [L.Structure M] (hinf : IsInflationaryAlgebra L M) (hM : ModelsTheory T M)
    (hMal : IsMalcevTheory T) : SatisfiesEquation M (Term.var (L := L) 0) (Term.var 1) := by
  obtain ⟨le, hle⟩ := hinf; obtain ⟨p, hp⟩ := hMal
  have hsound := fun x y ↦ hp.sound hM x y
  have hall : ∀ a b : M, le.le a b := by
    rcases exists_var_le_realize_of_isInflationaryOrder hle p with htop | ⟨k, hk⟩
    · intro a b; have h := htop ![b, b, b] a; rwa [(hsound b b).1] at h
    · fin_cases k
      · intro a b; have h := hk ![a, a, b]; rwa [(hsound a b).2] at h
      · intro a b; have h := hk ![b, a, a]; rwa [(hsound b a).1] at h
      · intro a b; have h := hk ![b, a, a]; rwa [(hsound b a).1] at h
  rw [satisfiesEquation_iff]; intro v
  exact le.le_antisymm _ _ (hall (v 0) (v 1)) (hall (v 1) (v 0))

end NoGoTheorems

/-! ### 5. Binary-Constant Languages and Compiling Source-Errata Counterexamples -/

section SourceErrataCounterexamples

/-- Algebraic language with `m` binary operation symbols (`Fin m`) and `k` constant symbols. -/
def sigLang (m k : ℕ) : Language.{0, 0} where
  Functions | 2 => Fin m | 0 => Fin k | _ => PEmpty
  Relations _ := PEmpty

/-- `sigLang m k` is an algebraic language. -/
instance instIsAlgebraicSigLang (m k : ℕ) : (sigLang m k).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Binary operation term `fᵢ(a, b)` in `sigLang m k`. -/
abbrev sigBin {m k : ℕ} {α : Type*} (i : Fin m) (a b : (sigLang m k).Term α) :
    (sigLang m k).Term α := Term.func (L := sigLang m k) (l := 2) i ![a, b]

/-- Constant term `cⱼ` in `sigLang m k`. -/
abbrev sigConst {m k : ℕ} {α : Type*} (j : Fin k) : (sigLang m k).Term α :=
  Term.func (L := sigLang m k) (l := 0) j Fin.elim0

/-- Construct a `(sigLang m k)`-structure on `M` from `m` binary operations and `k` constants. -/
@[instance_reducible]
def mkSigStructure {m k : ℕ} (M : Type w) (binOps : Fin m → M → M → M) (consts : Fin k → M) :
    (sigLang m k).Structure M where
  funMap {n} f v := match n, f with | 2, i => binOps i (v 0) (v 1) | 0, j => consts j
  RelMap r _ := r.elim

private theorem realize_sigBin {m k : ℕ} {M : Type w} {binOps : Fin m → M → M → M}
    {consts : Fin k → M} {α : Type*} (i : Fin m) (a b : (sigLang m k).Term α) (v : α → M) :
    @Term.realize _ M (mkSigStructure M binOps consts) α v (sigBin i a b) =
      binOps i (@Term.realize _ M (mkSigStructure M binOps consts) α v a)
        (@Term.realize _ M (mkSigStructure M binOps consts) α v b) := rfl

private theorem realize_sigConst {m k : ℕ} {M : Type w} {binOps : Fin m → M → M → M}
    {consts : Fin k → M} {α : Type*} (j : Fin k) (v : α → M) :
    @Term.realize _ M (mkSigStructure M binOps consts) α v (sigConst j) = consts j := rfl

private theorem subst_sigBin {m k : ℕ} {α β : Type*} (i : Fin m) (a b : (sigLang m k).Term α)
    (σ : α → (sigLang m k).Term β) : (sigBin i a b).subst σ = sigBin i (a.subst σ) (b.subst σ) := by
  change Term.func _ (fun r : Fin 2 ↦ (![a, b] r).subst σ) = _
  congr 1; funext r; fin_cases r <;> rfl

private theorem relabel_sigBin {m k : ℕ} {α β : Type*} (i : Fin m) (a b : (sigLang m k).Term α)
    (g : α → β) : (sigBin i a b).relabel g = sigBin i (a.relabel g) (b.relabel g) := by
  change Term.func _ (fun r : Fin 2 ↦ (![a, b] r).relabel g) = _
  congr 1; funext r; fin_cases r <;> rfl

private theorem relabel_sigConst {m k : ℕ} {α β : Type*} (j : Fin k) (g : α → β) :
    (sigConst (m := m) j : (sigLang m k).Term α).relabel g = sigConst j := by
  change Term.func _ (fun r : Fin 0 ↦ _) = Term.func _ Fin.elim0
  congr 1; exact Subsingleton.elim _ _

private theorem varFinset_sigBin {m k : ℕ} {α : Type*} [DecidableEq α] (i : Fin m)
    (a b : (sigLang m k).Term α) : (sigBin i a b).varFinset = a.varFinset ∪ b.varFinset := by
  ext x; simp [Term.varFinset, Fin.exists_fin_two]

private theorem varFinset_sigConst {m k : ℕ} {α : Type*} [DecidableEq α] (j : Fin k) :
    (sigConst (m := m) j : (sigLang m k).Term α).varFinset = ∅ := by ext x; simp [Term.varFinset]

/-- The three Johnstone axioms `(5), (6), (19)` over `sigLang 2 1` (`(*, →, e)`). -/
def noGoJohnstoneTheory : Set ((sigLang 2 1).Equation ℕ) :=
  let mul := sigBin (m := 2) (k := 1) 0; let imp := sigBin (m := 2) (k := 1) 1
  let one : (sigLang 2 1).Term ℕ := sigConst 0
  let x : (sigLang 2 1).Term ℕ := Term.var 0; let y : (sigLang 2 1).Term ℕ := Term.var 1
  let cl := imp (imp x y) y
  {(imp x x, one), (imp one x, x), (mul cl (imp cl x), x)}

/-- Johnstone's protomodular terms `θ(x₀, x₁, x₂) = (x₁ → x₀) * x₂`, `θ₁(x, y) = x → y`,
`θ₂(x, y) = ((x → y) → y) → x` over `sigLang 2 1`. -/
def noGoJohnstoneTerms : (sigLang 2 1).ProtomodularTerms where
  arity := 2; recon := sigBin 0 (sigBin 1 (Term.var 1) (Term.var 0)) (Term.var 2)
  bin := ![sigBin 1 (Term.var 0) (Term.var 1),
    sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 1)) (Term.var 1)) (Term.var 0)]
  const := ![sigConst 0, sigConst 0]

/-- Johnstone's protomodular terms hold syntactically in `noGoJohnstoneTheory`. -/
theorem noGoJohnstoneTerms_holds :
    noGoJohnstoneTerms.HoldsSyntactically noGoJohnstoneTheory := by
  have hRefl : Ded noGoJohnstoneTheory (sigBin 1 (Term.var 0) (Term.var 0)) (sigConst 0) :=
    Ded.ext (Or.inl rfl)
  have hUnit : Ded noGoJohnstoneTheory (sigBin 1 (sigConst 0) (Term.var 0)) (Term.var 0) :=
    Ded.ext (Or.inr (Or.inl rfl))
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change Ded _ ((sigBin 1 (Term.var 0) (Term.var 1)).relabel ![0, 0])
        ((sigConst 0 : (sigLang 2 1).Term Empty).relabel Empty.elim)
      rw [relabel_sigBin, relabel_sigConst]; exact hRefl
    · change Ded _
        ((sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 1)) (Term.var 1))
          (Term.var 0)).relabel ![0, 0])
        ((sigConst 0 : (sigLang 2 1).Term Empty).relabel Empty.elim)
      rw [relabel_sigBin, relabel_sigBin, relabel_sigBin, relabel_sigConst]
      have h1 : Ded noGoJohnstoneTheory
          (sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 0)) (Term.var 0)) (Term.var 0))
          (sigBin 1 (sigBin 1 (sigConst 0) (Term.var 0)) (Term.var 0)) :=
        Ded.func (L := sigLang 2 1) (n := 2) (1 : Fin 2) fun r ↦ by
          fin_cases r
          · exact Ded.func (L := sigLang 2 1) (n := 2) (1 : Fin 2) fun q ↦ by
              fin_cases q; exacts [hRefl, Ded.refl _]
          · exact Ded.refl _
      have h2 : Ded noGoJohnstoneTheory
          (sigBin 1 (sigBin 1 (sigConst 0) (Term.var 0)) (Term.var 0))
          (sigBin 1 (Term.var 0) (Term.var 0)) :=
        Ded.func (L := sigLang 2 1) (n := 2) (1 : Fin 2) fun r ↦ by
          fin_cases r; exacts [hUnit, Ded.refl _]
      exact (h1.trans h2).trans hRefl
  · let σ : Fin 3 → (sigLang 2 1).Term ℕ :=
      Fin.cons (Term.var 1) fun i ↦ (noGoJohnstoneTerms.bin i).relabel ![0, 1]
    change Ded _ ((sigBin 0 (sigBin 1 (Term.var 1) (Term.var 0)) (Term.var 2)).subst σ) (Term.var 0)
    have hσ1 : σ 1 = sigBin 1 (Term.var 0) (Term.var 1) := by
      change ((sigBin 1 (Term.var 0) (Term.var 1)).relabel ![0, 1]) = _; rw [relabel_sigBin]; rfl
    have hσ2 : σ 2 =
        sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 1)) (Term.var 1)) (Term.var 0) := by
      change ((sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 1)) (Term.var 1))
        (Term.var 0)).relabel ![0, 1]) = _
      rw [relabel_sigBin, relabel_sigBin, relabel_sigBin]; rfl
    rw [subst_sigBin, subst_sigBin]; dsimp only [Term.subst]
    rw [show σ 0 = Term.var 1 from rfl, hσ1, hσ2]; exact Ded.ext (Or.inr (Or.inr rfl))

/-- Additive-group `(sigLang 2 1)`-structure on `G` (`x * y = x + y`, `x → y = y - x`, `e = 0`). -/
@[instance_reducible]
def addCommGroupSig21 (G : Type w) [AddCommGroup G] : (sigLang 2 1).Structure G :=
  mkSigStructure G ![(· + ·), fun a b ↦ b - a] ![0]

private theorem modelsTheory_noGoJohnstone_addCommGroup (G : Type w) [AddCommGroup G] :
    @ModelsTheory (sigLang 2 1) noGoJohnstoneTheory G (addCommGroupSig21 G) := by
  let _ : (sigLang 2 1).Structure G := addCommGroupSig21 G
  rintro e (rfl | rfl | rfl) <;> rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, realize_sigConst, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · exact sub_self (v 0)
  · exact sub_zero (v 0)
  · abel

private theorem realize_addCommGroup_mul {G : Type w} [AddCommGroup G] {α : Type*}
    (a b : (sigLang 2 1).Term α) (v : α → G) :
    @Term.realize _ G (addCommGroupSig21 G) α v (sigBin 0 a b) =
      @Term.realize _ G (addCommGroupSig21 G) α v a +
        @Term.realize _ G (addCommGroupSig21 G) α v b := rfl

private theorem realize_addCommGroup_imp {G : Type w} [AddCommGroup G] {α : Type*}
    (a b : (sigLang 2 1).Term α) (v : α → G) :
    @Term.realize _ G (addCommGroupSig21 G) α v (sigBin 1 a b) =
      @Term.realize _ G (addCommGroupSig21 G) α v b -
        @Term.realize _ G (addCommGroupSig21 G) α v a := rfl

/-- Counterexample for the literal inline Malcev formula `θ(x, θ₁(y, z), θ₂(y, z))` on line 498 of
`arXiv:2504.19877v1`: on `ZMod 3`, it evaluates at `(1, 1, 0)` to `2 ≠ 0`, failing
`p(x, x, y) ≈ y`. -/
theorem noGoCounterexample_literal_malcev_zmod3 :
    noGoJohnstoneTerms.HoldsSyntactically noGoJohnstoneTheory ∧
      @ModelsTheory (sigLang 2 1) noGoJohnstoneTheory (ZMod 3) (addCommGroupSig21 (ZMod 3)) ∧
      @Term.realize (sigLang 2 1) (ZMod 3) (addCommGroupSig21 (ZMod 3)) (Fin 3) ![1, 1, 0]
        (noGoJohnstoneTerms.recon.subst
          (Fin.cons (Term.var 0) fun i ↦ (noGoJohnstoneTerms.bin i).relabel ![1, 2])) ≠
        (0 : ZMod 3) := by
  refine ⟨noGoJohnstoneTerms_holds, modelsTheory_noGoJohnstone_addCommGroup (ZMod 3), ?_⟩
  let _ : (sigLang 2 1).Structure (ZMod 3) := addCommGroupSig21 (ZMod 3); rw [Term.realize_subst]
  let σZ : Fin 3 → (sigLang 2 1).Term (Fin 3) :=
    Fin.cons (Term.var 0) fun i ↦ (noGoJohnstoneTerms.bin i).relabel ![1, 2]
  let w : Fin 3 → ZMod 3 := fun j ↦ (σZ j).realize ![1, 1, 0]
  have hw1 : w 1 = 0 - 1 := by
    change ((sigBin 1 (Term.var 0) (Term.var 1)).relabel ![(1 : Fin 3), 2]).realize ![1, 1, 0] = _
    rw [Term.realize_relabel, realize_addCommGroup_imp]; rfl
  have hw2 : w 2 = 1 - (0 - (0 - 1)) := by
    change ((sigBin 1 (sigBin 1 (sigBin 1 (Term.var 0) (Term.var 1)) (Term.var 1))
      (Term.var 0)).relabel ![(1 : Fin 3), 2]).realize ![1, 1, 0] = _
    rw [Term.realize_relabel, realize_addCommGroup_imp, realize_addCommGroup_imp,
      realize_addCommGroup_imp]; rfl
  change @Term.realize _ (ZMod 3) _ _ w
    (sigBin 0 (sigBin 1 (Term.var 1) (Term.var 0)) (Term.var 2)) ≠ 0
  rw [realize_addCommGroup_mul, realize_addCommGroup_imp]
  change (w 0 - w 1) + w 2 ≠ 0; rw [show w 0 = 1 from rfl, hw1, hw2]; decide

/-- Counterexample for the literal monotone-algebra no-go claim on line 523 of `arXiv:2504.19877v1`
(omitting non-discreteness): `ZMod 2` models the Malcev theory `noGoJohnstoneTheory` and is a
monotone algebra (under the discrete partial order), yet does not satisfy `x₀ ≈ x₁`. -/
theorem noGoCounterexample_discrete_monotone_zmod2 :
    IsMalcevTheory noGoJohnstoneTheory ∧
      @ModelsTheory (sigLang 2 1) noGoJohnstoneTheory (ZMod 2) (addCommGroupSig21 (ZMod 2)) ∧
      @IsMonotoneAlgebra (sigLang 2 1) (ZMod 2) (addCommGroupSig21 (ZMod 2)) ∧
      ¬ @SatisfiesEquation (sigLang 2 1) (ZMod 2) (addCommGroupSig21 (ZMod 2)) ℕ
          (Term.var 0) (Term.var 1) := by
  let _ : (sigLang 2 1).Structure (ZMod 2) := addCommGroupSig21 (ZMod 2)
  let discOrder : PartialOrder (ZMod 2) :=
    { le := Eq, le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
      le_antisymm := fun _ _ h _ ↦ h }
  refine ⟨⟨_, noGoJohnstoneTerms_holds.isMalcevTerm⟩,
    modelsTheory_noGoJohnstone_addCommGroup (ZMod 2),
    ⟨discOrder, fun f x y hxy ↦ congrArg (Structure.funMap f) (funext hxy)⟩, fun hsat ↦ ?_⟩
  exact absurd (satisfiesEquation_iff.mp hsat (pairVal (0 : ZMod 2) (1 : ZMod 2))) (by decide)

end SourceErrataCounterexamples

/-! ### 6. Concrete Algebraic Theories Precluded from Being Malcev -/

section ConcreteNoGoExamples

private theorem not_isMalcev_of_bool_mkSig {m k : ℕ} {T : Set ((sigLang m k).Equation ℕ)}
    (binOps : Fin m → Bool → Bool → Bool) (consts : Fin k → Bool)
    (hbin : ∀ (i : Fin m) {a₁ b₁ a₂ b₂ : Bool},
      a₁ ≤ b₁ → a₂ ≤ b₂ → binOps i a₁ a₂ ≤ binOps i b₁ b₂)
    (hM : @ModelsTheory (sigLang m k) T Bool (mkSigStructure Bool binOps consts)) :
    ¬ IsMalcevTheory T := by
  let _ : (sigLang m k).Structure Bool := mkSigStructure Bool binOps consts
  refine not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra (M := Bool) hM
    ⟨inferInstance, fun {n} f x y hxy ↦ ?_, false, true, by decide⟩
  match n, f with
  | 2, i => exact hbin i (hxy 0) (hxy 1)
  | 0, _ => exact le_rfl

private theorem bool_and_mono {a₁ b₁ a₂ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ && a₂) ≤ (b₁ && b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h₁ h₂ <;> decide

private theorem bool_or_mono {a₁ b₁ a₂ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ || a₂) ≤ (b₁ || b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h₁ h₂ <;> decide

/-- Equational theory of monoids over `sigLang 1 1` (`(*, e)`). -/
def monoidTheory : Set ((sigLang 1 1).Equation ℕ) :=
  let mul := sigBin (m := 1) (k := 1) 0; let one : (sigLang 1 1).Term ℕ := sigConst 0
  let x : (sigLang 1 1).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  {(mul (mul x y) z, mul x (mul y z)), (mul x one, x), (mul one x, x)}

/-- Equational theory of pointed semilattices over `sigLang 1 1` (`(*, e)`). -/
def pointedSemilatticeTheory : Set ((sigLang 1 1).Equation ℕ) :=
  let mul := sigBin (m := 1) (k := 1) 0
  monoidTheory ∪ {(mul (Term.var 0) (Term.var 1), mul (Term.var 1) (Term.var 0)),
    (mul (Term.var 0) (Term.var 0), Term.var 0)}

/-- The theory of monoids is balanced. -/
theorem isBalancedTheory_monoidTheory : IsBalancedTheory monoidTheory := by
  rintro e (rfl | rfl | rfl) <;>
    · rw [Equation.isBalanced_iff]; simp only [varFinset_sigBin, varFinset_sigConst]; ext k
      simp only [Finset.mem_union, Finset.mem_singleton, Term.varFinset, Finset.notMem_empty]
      exact ⟨by tauto, by tauto⟩

/-- The theory of monoids cannot be Malcev. -/
theorem not_isMalcevTheory_monoidTheory : ¬ IsMalcevTheory monoidTheory :=
  isBalancedTheory_monoidTheory.not_isMalcevTheory

/-- The theory of pointed semilattices is balanced. -/
theorem isBalancedTheory_pointedSemilatticeTheory : IsBalancedTheory pointedSemilatticeTheory := by
  refine isBalancedTheory_union.mpr ⟨isBalancedTheory_monoidTheory, ?_⟩
  rintro e (rfl | rfl) <;>
    · rw [Equation.isBalanced_iff]; simp only [varFinset_sigBin]; ext k
      simp only [Finset.mem_union, Finset.mem_singleton, Term.varFinset]
      exact ⟨by tauto, by tauto⟩

/-- The theory of pointed semilattices cannot be Malcev. -/
theorem not_isMalcevTheory_pointedSemilatticeTheory : ¬ IsMalcevTheory pointedSemilatticeTheory :=
  isBalancedTheory_pointedSemilatticeTheory.not_isMalcevTheory

/-- Equational theory of Heyting semilattices without Reflexivity (`x → x ≈ e`), comprising axioms
(1)–(4), (6), (7), (8), and (10) over `sigLang 2 1` (`(*, →, e)`). -/
def reflexivityFreeHeytingTheory : Set ((sigLang 2 1).Equation ℕ) :=
  let mul := sigBin (m := 2) (k := 1) 0; let imp := sigBin (m := 2) (k := 1) 1
  let one : (sigLang 2 1).Term ℕ := sigConst 0
  let x : (sigLang 2 1).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  {(mul (mul x y) z, mul x (mul y z)), (mul x one, x), (mul one x, x), (mul x y, mul y x),
   (imp one x, x), (mul x (imp x y), mul y (imp y x)),
   (imp x (imp y z), imp (mul y x) z), (mul x y, mul y (imp y x))}

/-- Reflexivity-free Heyting semilattices form a balanced theory. -/
theorem isBalancedTheory_reflexivityFreeHeytingTheory :
    IsBalancedTheory reflexivityFreeHeytingTheory := by
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · rw [Equation.isBalanced_iff]; simp only [varFinset_sigBin, varFinset_sigConst]; ext k
      simp only [Finset.mem_union, Finset.mem_singleton, Term.varFinset, Finset.notMem_empty]
      exact ⟨by tauto, by tauto⟩

/-- Reflexivity-free Heyting semilattices cannot be Malcev. -/
theorem not_isMalcevTheory_reflexivityFreeHeytingTheory :
    ¬ IsMalcevTheory reflexivityFreeHeytingTheory :=
  isBalancedTheory_reflexivityFreeHeytingTheory.not_isMalcevTheory

/-- Equational theory of lattices over `sigLang 2 0` (`(∧, ∨)`). -/
def latticeTheory : Set ((sigLang 2 0).Equation ℕ) :=
  let inf := sigBin (m := 2) (k := 0) 0; let sup := sigBin (m := 2) (k := 0) 1
  let x : (sigLang 2 0).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  {(inf x y, inf y x), (sup x y, sup y x), (inf (inf x y) z, inf x (inf y z)),
   (sup (sup x y) z, sup x (sup y z)), (inf x (sup x y), x), (sup x (inf x y), x)}

/-- The theory of lattices admits `Bool` (`false < true`) as a non-discrete monotone algebra and
therefore cannot be Malcev. -/
theorem not_isMalcevTheory_latticeTheory : ¬ IsMalcevTheory latticeTheory := by
  refine not_isMalcev_of_bool_mkSig ![(· && ·), (· || ·)] ![]
    (fun i ↦ by fin_cases i; exacts [bool_and_mono, bool_or_mono]) ?_
  let _ : (sigLang 2 0).Structure Bool := mkSigStructure Bool ![(· && ·), (· || ·)] ![]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Equational theory of bounded lattices over `sigLang 2 2` (`(∧, ∨, ⊤, ⊥)`). -/
def boundedLatticeTheory : Set ((sigLang 2 2).Equation ℕ) :=
  let inf := sigBin (m := 2) (k := 2) 0; let sup := sigBin (m := 2) (k := 2) 1
  let top : (sigLang 2 2).Term ℕ := sigConst 0; let bot : (sigLang 2 2).Term ℕ := sigConst 1
  let x : (sigLang 2 2).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  {(inf x y, inf y x), (sup x y, sup y x), (inf (inf x y) z, inf x (inf y z)),
   (sup (sup x y) z, sup x (sup y z)), (inf x (sup x y), x), (sup x (inf x y), x),
   (inf x top, x), (sup x bot, x)}

/-- The theory of bounded lattices admits `Bool` as a non-discrete monotone algebra and therefore
cannot be Malcev. -/
theorem not_isMalcevTheory_boundedLatticeTheory : ¬ IsMalcevTheory boundedLatticeTheory := by
  refine not_isMalcev_of_bool_mkSig ![(· && ·), (· || ·)] ![true, false]
    (fun i ↦ by fin_cases i; exacts [bool_and_mono, bool_or_mono]) ?_
  let _ : (sigLang 2 2).Structure Bool := mkSigStructure Bool ![(· && ·), (· || ·)] ![true, false]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, realize_sigConst, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    (cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Equational theory of bounded lattice-ordered monoids over `sigLang 3 2`
(`(*, ∧, ∨, ⊤, ⊥)`). -/
def latticeOrderedMonoidTheory : Set ((sigLang 3 2).Equation ℕ) :=
  let mul := sigBin (m := 3) (k := 2) 0; let inf := sigBin (m := 3) (k := 2) 1
  let sup := sigBin (m := 3) (k := 2) 2
  let top : (sigLang 3 2).Term ℕ := sigConst 0; let bot : (sigLang 3 2).Term ℕ := sigConst 1
  let x : (sigLang 3 2).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  {(inf x y, inf y x), (sup x y, sup y x), (inf (inf x y) z, inf x (inf y z)),
   (sup (sup x y) z, sup x (sup y z)), (inf x (sup x y), x), (sup x (inf x y), x),
   (inf x top, x), (sup x bot, x), (mul (mul x y) z, mul x (mul y z)),
   (mul x top, x), (mul top x, x),
   (mul x (sup y z), sup (mul x y) (mul x z)), (mul (sup x y) z, sup (mul x z) (mul y z))}

/-- The theory of lattice-ordered monoids admits `Bool` as a non-discrete monotone algebra and
therefore cannot be Malcev. -/
theorem not_isMalcevTheory_latticeOrderedMonoidTheory :
    ¬ IsMalcevTheory latticeOrderedMonoidTheory := by
  refine not_isMalcev_of_bool_mkSig ![(· && ·), (· && ·), (· || ·)] ![true, false]
    (fun i ↦ by fin_cases i; exacts [bool_and_mono, bool_and_mono, bool_or_mono]) ?_
  let _ : (sigLang 3 2).Structure Bool :=
    mkSigStructure Bool ![(· && ·), (· && ·), (· || ·)] ![true, false]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, realize_sigConst, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] <;>
    (cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Boolean implicative `(→, e)`-structure on `Bool` (`x → y = !x || y`, `e = true`). -/
@[instance_reducible]
def boolImpStructure : (sigLang 1 1).Structure Bool :=
  mkSigStructure Bool ![fun a b ↦ !a || b] ![true]

/-- `Bool` with `x → y = !x || y` and `e = true` is an inflationary `(→, e)`-algebra. -/
theorem isInflationaryAlgebra_boolImp :
    @IsInflationaryAlgebra (sigLang 1 1) Bool boolImpStructure := by
  let _ : (sigLang 1 1).Structure Bool := boolImpStructure
  refine ⟨inferInstance, ⟨fun c hmin ↦ ?_, fun {n} hn f ↦ ?_⟩, fun c x ↦ ?_⟩
  · change Fin 1 at c; have hmf := hmin false
    rw [← const_eq_funMap (L := sigLang 1 1) c Fin.elim0, Subsingleton.elim c 0] at hmf
    exact absurd (hmf : true ≤ false) (by decide)
  · match n, f with
    | 2, i =>
      change Fin 1 at i; refine ⟨1, fun x ↦ ?_⟩
      rw [Subsingleton.elim i 0]; change x 1 ≤ (!x 0 || x 1); cases x 0 <;> cases x 1 <;> decide
    | 0, _ => exact (Nat.lt_irrefl 0 hn).elim
  · change Fin 1 at c
    rw [← const_eq_funMap (L := sigLang 1 1) c Fin.elim0, Subsingleton.elim c 0]
    exact le_top (a := x)

/-- Any `(→, e)`-equational theory satisfied by the Boolean implication algebra cannot be Malcev. -/
theorem not_isMalcevTheory_of_modelsBoolImp {T : Set ((sigLang 1 1).Equation ℕ)}
    (hM : @ModelsTheory (sigLang 1 1) T Bool boolImpStructure) : ¬ IsMalcevTheory T := by
  let _ : (sigLang 1 1).Structure Bool := boolImpStructure
  intro hMal
  have hcol :=
    IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory isInflationaryAlgebra_boolImp hM
      hMal
  exact absurd (satisfiesEquation_iff.mp hcol (pairVal false true)) (by decide)

/-- Any `(→, e)`-equational theory satisfied by the Boolean implication algebra cannot be
protomodular. -/
theorem not_isProtomodularTheory_of_modelsBoolImp {T : Set ((sigLang 1 1).Equation ℕ)}
    (hM : @ModelsTheory (sigLang 1 1) T Bool boolImpStructure) : ¬ IsProtomodularTheory T :=
  fun hpm ↦ not_isMalcevTheory_of_modelsBoolImp hM hpm.isMalcevTheory

/-- Equational theory of HBCK-algebras over `(→, e)`: Reflexivity (5), Unit-reduction (6),
K-axiom (14), C-axiom (16), B-axiom (17), H-axiom (20), and Cornish condition J (22). -/
def hbckTheory : Set ((sigLang 1 1).Equation ℕ) :=
  let imp := sigBin (m := 1) (k := 1) 0; let one : (sigLang 1 1).Term ℕ := sigConst 0
  let x : (sigLang 1 1).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  let txy := imp (imp x y) y; let tyx := imp (imp y x) x
  {(imp x x, one), (imp one x, x), (imp x (imp y x), one),
   (imp x (imp y z), imp y (imp x z)), (imp (imp x y) (imp (imp z x) (imp z y)), one),
   (imp (imp x y) (imp x z), imp (imp y x) (imp y z)), (imp (imp txy x) x, imp (imp tyx y) y)}

/-- Equational theory of MCK-algebras over `(→, e)`: Reflexivity (5), Unit-reduction (6),
K-axiom (14), C-axiom (16), B-axiom (17), M-axiom (21), and `t`-anti-symmetry. -/
def mckTheory : Set ((sigLang 1 1).Equation ℕ) :=
  let imp := sigBin (m := 1) (k := 1) 0; let one : (sigLang 1 1).Term ℕ := sigConst 0
  let x : (sigLang 1 1).Term ℕ := Term.var 0; let y := Term.var 1; let z := Term.var 2
  let txy := imp (imp x y) y; let vxy := imp (imp txy x) x
  {(imp x x, one), (imp one x, x), (imp x (imp y x), one),
   (imp x (imp y z), imp y (imp x z)), (imp (imp x y) (imp (imp z x) (imp z y)), one),
   (imp (imp txy x) (imp txy z), imp x z), (vxy, imp (imp vxy y) y)}

/-- The equational theory of HBCK-algebras cannot be Malcev. -/
theorem not_isMalcevTheory_hbckTheory : ¬ IsMalcevTheory hbckTheory := by
  refine not_isMalcevTheory_of_modelsBoolImp ?_
  let _ : (sigLang 1 1).Structure Bool := boolImpStructure
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, realize_sigConst, Term.realize_var, Matrix.cons_val_zero] <;>
    (cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- The equational theory of MCK-algebras cannot be Malcev. -/
theorem not_isMalcevTheory_mckTheory : ¬ IsMalcevTheory mckTheory := by
  refine not_isMalcevTheory_of_modelsBoolImp ?_
  let _ : (sigLang 1 1).Structure Bool := boolImpStructure
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_sigBin, realize_sigConst, Term.realize_var, Matrix.cons_val_zero] <;>
    (cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Any `(∨, →, ⊤)`-theory over `sigLang 2 1` admitting a nontrivial ordered model `(M, le)` with
`x ≤ x ∨ y`, `y ≤ x → y`, and `x ≤ ⊤` cannot be Malcev. -/
theorem not_isMalcevTheory_of_joinImpTop_model {T : Set ((sigLang 2 1).Equation ℕ)} {M : Type w}
    [(sigLang 2 1).Structure M] [Nontrivial M] (le : PartialOrder M) (hM : ModelsTheory T M)
    (hsup : ∀ x y : M, le.le x (Structure.funMap (L := sigLang 2 1) (n := 2) (0 : Fin 2) ![x, y]))
    (himp : ∀ x y : M, le.le y (Structure.funMap (L := sigLang 2 1) (n := 2) (1 : Fin 2) ![x, y]))
    (htop : ∀ x : M,
      le.le x (Structure.funMap (L := sigLang 2 1) (n := 0) (0 : Fin 1) Fin.elim0)) :
    ¬ IsMalcevTheory T := by
  have hc_eq (c : (sigLang 2 1).Constants) :
      (c : M) = Structure.funMap (L := sigLang 2 1) (n := 0) (0 : Fin 1) Fin.elim0 := by
    rw [← const_eq_funMap (L := sigLang 2 1) c Fin.elim0]; change Fin 1 at c
    exact congrArg (fun d : Fin 1 ↦ Structure.funMap (L := sigLang 2 1) (n := 0) d Fin.elim0)
      (Subsingleton.elim c 0)
  have hinf : IsInflationaryAlgebra (sigLang 2 1) M := by
    refine ⟨le, ⟨fun c hmin ↦ ?_, fun {n} hn f ↦ ?_⟩, fun c x ↦ (hc_eq c).symm ▸ htop x⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne M
      exact hab ((le.le_antisymm _ _ (htop a) (hc_eq c ▸ hmin a)).trans
        (le.le_antisymm _ _ (htop b) (hc_eq c ▸ hmin b)).symm)
    · match n, f with
      | 2, i =>
        change Fin 2 at i; fin_cases i
        · refine ⟨0, fun x ↦ ?_⟩
          rw [show x = ![x 0, x 1] from funext fun j ↦ by fin_cases j <;> rfl]; exact hsup _ _
        · refine ⟨1, fun x ↦ ?_⟩
          rw [show x = ![x 0, x 1] from funext fun j ↦ by fin_cases j <;> rfl]; exact himp _ _
      | 0, _ => exact (Nat.lt_irrefl 0 hn).elim
  intro hMal
  have hcol := IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory hinf hM hMal
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  exact hab (satisfiesEquation_iff.mp hcol (pairVal a b))

/-- Boolean `(∨, →, ⊤)`-structure on `Bool` (`∨ = ||`, `x → y = !x || y`, `⊤ = true`). -/
@[instance_reducible]
def boolJoinImpTopStructure : (sigLang 2 1).Structure Bool :=
  mkSigStructure Bool ![(· || ·), fun a b ↦ !a || b] ![true]

/-- Any `(∨, →, ⊤)`-theory modeled by `Bool` with standard join, implication, and top cannot be
Malcev. -/
theorem not_isMalcevTheory_of_modelsBoolJoinImpTop {T : Set ((sigLang 2 1).Equation ℕ)}
    (hM : @ModelsTheory (sigLang 2 1) T Bool boolJoinImpTopStructure) : ¬ IsMalcevTheory T := by
  let _ : (sigLang 2 1).Structure Bool := boolJoinImpTopStructure
  exact not_isMalcevTheory_of_joinImpTop_model (M := Bool) inferInstance hM
    (fun x y ↦ by change x ≤ (x || y); cases x <;> cases y <;> decide)
    (fun x y ↦ by change y ≤ (!x || y); cases x <;> cases y <;> decide)
    (fun x ↦ le_top (a := x))

/-- Any `(∨, →, ⊤)`-theory modeled by `Bool` with standard join, implication, and top cannot be
protomodular. -/
theorem not_isProtomodularTheory_of_modelsBoolJoinImpTop {T : Set ((sigLang 2 1).Equation ℕ)}
    (hM : @ModelsTheory (sigLang 2 1) T Bool boolJoinImpTopStructure) :
    ¬ IsProtomodularTheory T :=
  fun hpm ↦ not_isMalcevTheory_of_modelsBoolJoinImpTop hM hpm.isMalcevTheory

end ConcreteNoGoExamples

end FirstOrder.Language
