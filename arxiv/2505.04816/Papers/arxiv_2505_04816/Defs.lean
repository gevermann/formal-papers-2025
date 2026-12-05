module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.ModelTheory.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompletedGroupAlgebraModule

import Mathlib.GroupTheory.Commutator.Basic

/-!
# Core Definitions for Relatively Free Pro-$p$ Groups and Finite Axiomatizability

This module defines term combinators (`gComm`, `gConj`, `gPow`) in the canonical first-order
language of groups `FirstOrder.Language.group`, syntactic quotient interpretation
$\varphi^{/\nu}$, finite axiomatizability among profinite groups, and the canonical free pro-$p$
group $F$ on two generators together with its closed commutator subgroups $D$, $D_2$, $Q$, $D_3$,
quotients $F/D_2$, $F/Q$, $F/D_3$, $X = F/D$, completed group algebra $R = \mathbb{Z}_p[[X]]$, and
abelian sections $M_1 = D/D_2$, $M_2 = D_2/D_3$ studied in Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`, Sections 1–2).

## Main declarations

* `Papers.arxiv_2505_04816.gComm`, `Papers.arxiv_2505_04816.gConj`,
  `Papers.arxiv_2505_04816.gPow`: commutator, conjugation, and power term combinators in
  `FirstOrder.Language.group`.
* `Papers.arxiv_2505_04816.IsFinitelyAxiomatizableAmongProfinite`: finite axiomatizability of a
  profinite group among all profinite groups via a single first-order sentence in
  `FirstOrder.Language.group`.
* `Papers.arxiv_2505_04816.substParamInBound`,
  `Papers.arxiv_2505_04816.quotientBoundedFormula`,
  `Papers.arxiv_2505_04816.quotientSentence`: syntactic quotient translation $\varphi^{/\nu}$
  interpreting a first-order sentence on $G/N$ inside $G$ when $N$ is defined by a first-order
  formula $\nu$.
* `Papers.arxiv_2505_04816.commElem`: group commutator $[a, b] = a^{-1} b^{-1} a b$.
* `Papers.arxiv_2505_04816.freeProPTwo`, `Papers.arxiv_2505_04816.genX`,
  `Papers.arxiv_2505_04816.genY`, `Papers.arxiv_2505_04816.commU`: the free pro-$p$ group
  $F$ on two generators $x, y$ and $u = [y, x]$.
* `Papers.arxiv_2505_04816.derivedSubgroup`, `Papers.arxiv_2505_04816.secondDerivedSubgroup`,
  `Papers.arxiv_2505_04816.centerByMetabelianKernel`,
  `Papers.arxiv_2505_04816.thirdDerivedSubgroup`: the subgroups $D, D_2, Q, D_3$ of $F$.
* `Papers.arxiv_2505_04816.FreeMetabelianProP`,
  `Papers.arxiv_2505_04816.FreeCentreByMetabelianProP`,
  `Papers.arxiv_2505_04816.FreeN2ByAbelianProP`: the relatively free pro-$p$ quotients
  $F/D_2$, $F/Q$, and $F/D_3$.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`):
  - Section 1 (`Introduction`, lines 29–45): definition of FA among profinite groups
    (`IsFinitelyAxiomatizableAmongProfinite`).
  - Subsection 1.1 (`\label{gtr}`, lines 57–99): subgroups $D, D_2, Q, D_3$, quotients
    $F/D_2, F/Q, F/D_3$, $X = \overline{\langle x, y \rangle}$, $R = \mathbb{Z}_p[[X]]$,
    $M_1 = D/D_2$, $M_2 = D_2/D_3$, and $u = [y, x]$.
  - Section 2 (`Proof of Theorem \ref{mainthm}`, lines 183–185, 338, 402): first-order
    quotient interpretation (`quotientSentence`).

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti
open scoped commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Group-Language Term Combinators and Quotient Interpretation -/

section GroupTerms

variable {α : Type*}

/-- Group commutator term `[t₁, t₂] = t₁⁻¹ * t₂⁻¹ * t₁ * t₂` in `Language.group`. -/
def gComm (t₁ t₂ : Language.group.Term α) : Language.group.Term α :=
  t₁⁻¹ * t₂⁻¹ * t₁ * t₂

/-- Conjugation term `t₁ ^ t₂ = t₂⁻¹ * t₁ * t₂` in `Language.group`. -/
def gConj (t₁ t₂ : Language.group.Term α) : Language.group.Term α :=
  t₂⁻¹ * t₁ * t₂

/-- Natural-number power term `t ^ n` in `Language.group`. -/
def gPow (t : Language.group.Term α) : ℕ → Language.group.Term α
  | 0 => 1
  | n + 1 => gPow t n * t

theorem realize_gComm {G : Type*} [Group G] (v : α → G) (t₁ t₂ : Language.group.Term α) :
    let _ := TauCeti.Group.structureOfGroup G
    (gComm t₁ t₂).realize v =
      (t₁.realize v)⁻¹ * (t₂.realize v)⁻¹ * t₁.realize v * t₂.realize v := by
  let _ := TauCeti.Group.structureOfGroup G
  simp only [gComm, TauCeti.Group.realize_mul, TauCeti.Group.realize_inv]

theorem realize_gConj {G : Type*} [Group G] (v : α → G) (t₁ t₂ : Language.group.Term α) :
    let _ := TauCeti.Group.structureOfGroup G
    (gConj t₁ t₂).realize v = (t₂.realize v)⁻¹ * t₁.realize v * t₂.realize v := by
  let _ := TauCeti.Group.structureOfGroup G
  simp only [gConj, TauCeti.Group.realize_mul, TauCeti.Group.realize_inv]

@[simp]
theorem realize_gPow {G : Type*} [Group G] (v : α → G) (t : Language.group.Term α) (n : ℕ) :
    let _ := TauCeti.Group.structureOfGroup G
    (gPow t n).realize v = (t.realize v) ^ n := by
  let _ := TauCeti.Group.structureOfGroup G
  induction n with
  | zero => simp [gPow]
  | succ n ih => simp [gPow, ih, pow_succ]

end GroupTerms

/-- A profinite group `G` is **finitely axiomatizable (FA) among all profinite groups** if there is
a single sentence `φ` in the first-order language of groups such that `G ⊨ φ` and every profinite
group `H` satisfies `H ⊨ φ` if and only if `H` is topologically isomorphic to `G`. -/
def IsFinitelyAxiomatizableAmongProfinite.{u, v} (G : Type u) [Group G] [TopologicalSpace G] :
    Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G ∧
    ∃ φ : Language.group.Sentence,
      (let _ := TauCeti.Group.structureOfGroup G; G ⊨ φ) ∧
        ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
          [CompactSpace H] [TotallyDisconnectedSpace H],
          (let _ := TauCeti.Group.structureOfGroup H; H ⊨ φ) ↔ Nonempty (H ≃ₜ* G)

/-- Substitute a single free parameter `Unit` in a formula `ν : Language.group.Formula (α ⊕ Unit)`
with a term `t : Language.group.Term (α ⊕ Fin l)`, producing a bounded formula in `l` bound
variables. -/
def substParamInBound {α : Type*} {l : ℕ} (ν : Language.group.Formula (α ⊕ Unit))
    (t : Language.group.Term (α ⊕ Fin l)) : Language.group.BoundedFormula α l :=
  ν.mapTermRel
    (g := fun m ↦ l + m)
    (fun m s ↦ s.subst
      (Sum.elim
        (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (fun _ ↦ t.liftAt m l))
        (fun j ↦ Term.var (Sum.inr (Fin.natAdd l j)))))
    (fun _ r ↦ r)
    (fun _ ψ ↦ ψ.castLE (by omega))

/-- Realization of `substParamInBound ν t` evaluates `ν` at `t.realize (Sum.elim v xs)`. -/
theorem realize_substParamInBound {G : Type*} [Group G] {α : Type*} {l : ℕ}
    (ν : Language.group.Formula (α ⊕ Unit)) (t : Language.group.Term (α ⊕ Fin l))
    (v : α → G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (substParamInBound ν t).Realize v xs) ↔
      (let _ := TauCeti.Group.structureOfGroup G;
        ν.Realize (Sum.elim v (fun _ ↦ t.realize (Sum.elim v xs)))) := by
  let _ := TauCeti.Group.structureOfGroup G
  suffices h : ∀ {m : ℕ} (ψ : Language.group.BoundedFormula (α ⊕ Unit) m) (ys : Fin m → G),
      (ψ.mapTermRel
        (g := fun k ↦ l + k)
        (fun k s ↦ s.subst
          (Sum.elim
            (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (fun _ ↦ t.liftAt k l))
            (fun j ↦ Term.var (Sum.inr (Fin.natAdd l j)))))
        (fun _ r ↦ r)
        (fun _ θ ↦ θ.castLE (by omega))).Realize v (Fin.append xs ys) ↔
      ψ.Realize (Sum.elim v (fun _ ↦ t.realize (Sum.elim v xs))) ys by
    have h0 := h ν default
    have happ : Fin.append xs (default : Fin 0 → G) = xs := by
      ext i; exact Fin.append_left xs default i
    rw [happ] at h0
    exact h0
  intro m ψ
  induction ψ with
  | falsum => intro _; rfl
  | @equal k s₁ s₂ =>
    intro ys
    have hterm : ∀ s : Language.group.Term ((α ⊕ Unit) ⊕ Fin k),
        (s.subst
          (Sum.elim
            (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (fun _ ↦ t.liftAt k l))
            (fun j ↦ Term.var (Sum.inr (Fin.natAdd l j))))).realize
          (Sum.elim v (Fin.append xs ys)) =
        s.realize (Sum.elim (Sum.elim v (fun _ ↦ t.realize (Sum.elim v xs))) ys) := by
      intro s
      rw [Term.realize_subst]
      congr 1
      funext w
      rcases w with (a | u) | j
      · rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Term.realize_liftAt]
        congr 1
        funext z
        rcases z with a | i
        · rfl
        · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, i.isLt, ↓reduceIte]
          exact Fin.append_left xs ys i
      · simp [Fin.append_right]
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize, hterm]
  | rel r _ => cases r
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro ys
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    rw [ih₁ ys, ih₂ ys]
  | @all k ψ ih =>
    intro ys
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    refine forall_congr' fun z ↦ ?_
    have hcast :
        (BoundedFormula.castLE (by omega : l + (k + 1) ≤ l + k + 1)
          (ψ.mapTermRel
            (g := fun r ↦ l + r)
            (fun r s ↦ s.subst
              (Sum.elim
                (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (fun _ ↦ t.liftAt r l))
                (fun j ↦ Term.var (Sum.inr (Fin.natAdd l j)))))
            (fun _ r ↦ r)
            (fun _ θ ↦ θ.castLE (by omega)))).Realize v (Fin.snoc (Fin.append xs ys) z) ↔
        (ψ.mapTermRel
          (g := fun r ↦ l + r)
          (fun r s ↦ s.subst
            (Sum.elim
              (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (fun _ ↦ t.liftAt r l))
              (fun j ↦ Term.var (Sum.inr (Fin.natAdd l j)))))
          (fun _ r ↦ r)
          (fun _ θ ↦ θ.castLE (by omega))).Realize v
          (Fin.snoc (Fin.append xs ys) z ∘ Fin.cast (by omega)) := by
      simp
    have hsnoc : Fin.snoc (Fin.append xs ys) z ∘ Fin.cast (by omega) =
        Fin.append xs (Fin.snoc ys z) := by
      ext i
      refine Fin.addCases
        (fun i₁ ↦ ?_)
        (fun i₂ ↦ ?_) i
      · simp only [Function.comp_apply, Fin.snoc, Fin.val_cast, Fin.val_castAdd,
          Nat.lt_add_right _ i₁.isLt, ↓reduceDIte, Fin.append_left, cast_eq]
        have hc : (Fin.cast (by omega : l + (k + 1) = (l + k) + 1)
            (Fin.castAdd (k + 1) i₁)).castLT
            (by simp [Nat.lt_add_right _ i₁.isLt]) = Fin.castAdd k i₁ := Fin.ext rfl
        rw [hc, Fin.append_left]
      · refine Fin.lastCases (motive := fun j ↦
            (Fin.snoc (Fin.append xs ys) z ∘ Fin.cast (by omega)) (Fin.natAdd l j) =
              Fin.append xs (Fin.snoc ys z) (Fin.natAdd l j)) ?_ (fun j ↦ ?_) i₂
        · have hlast : Fin.cast (by omega : l + (k + 1) = (l + k) + 1)
              (Fin.natAdd l (Fin.last k)) = Fin.last (l + k) := by
            ext; simp
          rw [Function.comp_apply, hlast, Fin.snoc_last, Fin.append_right, Fin.snoc_last]
        · have hcast' : Fin.cast (by omega : l + (k + 1) = (l + k) + 1)
              (Fin.natAdd l j.castSucc) = (Fin.natAdd l j).castSucc := by
            ext; simp
          rw [Function.comp_apply, hcast', Fin.snoc_castSucc, Fin.append_right,
            Fin.append_right, Fin.snoc_castSucc]
    rw [hcast, hsnoc, ih (Fin.snoc ys z)]

/-- Syntactic quotient translation of a bounded `Language.group`-formula along a 1-parameter
membership formula `ν : Language.group.Formula (α ⊕ Unit)` defining a normal subgroup `N`:
equality `t₁ = t₂` is translated as `ν(t₁⁻¹ * t₂)`, while terms and quantifiers range over
coset representatives in `G`. -/
def quotientBoundedFormula {α : Type*} (ν : Language.group.Formula (α ⊕ Unit)) :
    ∀ {l : ℕ}, Language.group.BoundedFormula α l → Language.group.BoundedFormula α l
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => substParamInBound ν (t₁⁻¹ * t₂)
  | _, .rel r _ => nomatch r
  | _, .imp φ₁ φ₂ => (quotientBoundedFormula ν φ₁).imp (quotientBoundedFormula ν φ₂)
  | _, .all φ => .all (quotientBoundedFormula ν φ)

/-- Quotient translation of a `Language.group`-sentence along a parameter-free normal-subgroup
formula `ν : Language.group.Formula Unit`. -/
def quotientSentence (ν : Language.group.Formula Unit)
    (φ : Language.group.Sentence) : Language.group.Sentence :=
  quotientBoundedFormula (ν.relabel Sum.inr) φ

/-- Realization of a `Language.group`-term commutes with the quotient projection `G → G ⧸ N`. -/
theorem realize_term_quotientMk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {β : Type*} (v : β → G) (t : Language.group.Term β) :
    @Term.realize Language.group (G ⧸ N) (TauCeti.Group.structureOfGroup (G ⧸ N)) β
      (fun b ↦ (v b : G ⧸ N)) t =
    (@Term.realize Language.group G (TauCeti.Group.structureOfGroup G) β v t : G ⧸ N) := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    rw [@Term.realize_func Language.group (G ⧸ N) (TauCeti.Group.structureOfGroup (G ⧸ N)),
      @Term.realize_func Language.group G (TauCeti.Group.structureOfGroup G)]
    cases f with
    | one =>
      rw [@TauCeti.Group.funMap_one (G ⧸ N), @TauCeti.Group.funMap_one G, QuotientGroup.mk_one]
    | inv =>
      rw [@TauCeti.Group.funMap_inv (G ⧸ N), @TauCeti.Group.funMap_inv G, ih 0,
        QuotientGroup.mk_inv]
    | mul =>
      rw [@TauCeti.Group.funMap_mul (G ⧸ N), @TauCeti.Group.funMap_mul G, ih 0, ih 1,
        QuotientGroup.mk_mul]

/-- Fundamental theorem of syntactic quotient interpretation: if `N` is a normal subgroup of `G`
defined by `x ∈ N ↔ ν.Realize (Sum.elim v (fun _ ↦ x))`, then `G` realizes
`quotientBoundedFormula ν φ` if and only if `G ⧸ N` realizes `φ`. -/
theorem realize_quotientBoundedFormula_iff {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {α : Type*} (ν : Language.group.Formula (α ⊕ Unit))
    (v : α → G)
    (hν : ∀ x : G, x ∈ N ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) (α ⊕ Unit)
        ν (Sum.elim v (fun _ ↦ x))) :
    ∀ {l : ℕ} (φ : Language.group.BoundedFormula α l) (xs : Fin l → G),
      @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) α l
        (quotientBoundedFormula ν φ) v xs ↔
      @BoundedFormula.Realize Language.group (G ⧸ N) (TauCeti.Group.structureOfGroup (G ⧸ N)) α l
        φ (fun a ↦ (v a : G ⧸ N)) (fun i ↦ (xs i : G ⧸ N))
  | _, .falsum, _ => Iff.rfl
  | l, .equal t₁ t₂, xs => by
    have hsub := @realize_substParamInBound G _ α l ν (t₁⁻¹ * t₂) v xs
    rw [quotientBoundedFormula, hsub, ← hν]
    have hmap : Sum.elim (fun a ↦ QuotientGroup.mk (s := N) (v a))
          (fun i ↦ QuotientGroup.mk (s := N) (xs i)) =
        fun s : α ⊕ Fin l ↦ QuotientGroup.mk (s := N) (Sum.elim v xs s) := by
      funext s; rcases s with a | i <;> rfl
    have h1 : @Term.realize Language.group (G ⧸ N)
        (TauCeti.Group.structureOfGroup (G ⧸ N)) (α ⊕ Fin l)
        (Sum.elim (fun a ↦ (v a : G ⧸ N)) (fun i ↦ (xs i : G ⧸ N))) t₁ =
        (@Term.realize Language.group G (TauCeti.Group.structureOfGroup G) (α ⊕ Fin l)
          (Sum.elim v xs) t₁ : G ⧸ N) := by
      rw [hmap]; exact realize_term_quotientMk N (Sum.elim v xs) t₁
    have h2 : @Term.realize Language.group (G ⧸ N)
        (TauCeti.Group.structureOfGroup (G ⧸ N)) (α ⊕ Fin l)
        (Sum.elim (fun a ↦ (v a : G ⧸ N)) (fun i ↦ (xs i : G ⧸ N))) t₂ =
        (@Term.realize Language.group G (TauCeti.Group.structureOfGroup G) (α ⊕ Fin l)
          (Sum.elim v xs) t₂ : G ⧸ N) := by
      rw [hmap]; exact realize_term_quotientMk N (Sum.elim v xs) t₂
    rw [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv]
    dsimp only [BoundedFormula.Realize]
    rw [h1, h2, QuotientGroup.eq]
  | _, .rel r _, _ => nomatch r
  | l, .imp φ₁ φ₂, xs => by
    change (@BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) α l
        (quotientBoundedFormula ν φ₁) v xs →
      @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) α l
        (quotientBoundedFormula ν φ₂) v xs) ↔
      (@BoundedFormula.Realize Language.group (G ⧸ N)
        (TauCeti.Group.structureOfGroup (G ⧸ N)) α l
        φ₁ (fun a ↦ (v a : G ⧸ N)) (fun i ↦ (xs i : G ⧸ N)) →
      @BoundedFormula.Realize Language.group (G ⧸ N)
        (TauCeti.Group.structureOfGroup (G ⧸ N)) α l
        φ₂ (fun a ↦ (v a : G ⧸ N)) (fun i ↦ (xs i : G ⧸ N)))
    rw [realize_quotientBoundedFormula_iff N ν v hν φ₁ xs,
      realize_quotientBoundedFormula_iff N ν v hν φ₂ xs]
  | l, .all φ, xs => by
    change (∀ x : G, @BoundedFormula.Realize Language.group G
        (TauCeti.Group.structureOfGroup G) α (l + 1)
        (quotientBoundedFormula ν φ) v (Fin.snoc xs x)) ↔
      (∀ q : G ⧸ N, @BoundedFormula.Realize Language.group (G ⧸ N)
        (TauCeti.Group.structureOfGroup (G ⧸ N))
        α (l + 1) φ (fun a ↦ (v a : G ⧸ N))
        (Fin.snoc (fun i : Fin l ↦ (xs i : G ⧸ N)) q))
    constructor
    · intro h q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx := (realize_quotientBoundedFormula_iff N ν v hν φ (Fin.snoc xs x)).mp (h x)
      have hsnoc : Fin.snoc (α := fun _ : Fin (l + 1) ↦ G ⧸ N)
            (fun i : Fin l ↦ QuotientGroup.mk (s := N) (xs i)) (QuotientGroup.mk (s := N) x) =
          fun i : Fin (l + 1) ↦
            QuotientGroup.mk (s := N) (Fin.snoc (α := fun _ : Fin (l + 1) ↦ G) xs x i) := by
        ext i
        refine Fin.lastCases (motive := fun j ↦
            Fin.snoc (α := fun _ : Fin (l + 1) ↦ G ⧸ N)
              (fun i : Fin l ↦ QuotientGroup.mk (s := N) (xs i)) (QuotientGroup.mk (s := N) x) j =
              QuotientGroup.mk (s := N) (Fin.snoc (α := fun _ : Fin (l + 1) ↦ G) xs x j))
          ?_ (fun j ↦ ?_) i
        · simp
        · simp
      rwa [hsnoc]
    · intro h x
      refine (realize_quotientBoundedFormula_iff N ν v hν φ (Fin.snoc xs x)).mpr ?_
      have hsnoc : (fun i : Fin (l + 1) ↦
            QuotientGroup.mk (s := N) (Fin.snoc (α := fun _ : Fin (l + 1) ↦ G) xs x i)) =
          Fin.snoc (α := fun _ : Fin (l + 1) ↦ G ⧸ N)
            (fun i : Fin l ↦ QuotientGroup.mk (s := N) (xs i)) (QuotientGroup.mk (s := N) x) := by
        ext i
        refine Fin.lastCases (motive := fun j ↦
            QuotientGroup.mk (s := N) (Fin.snoc (α := fun _ : Fin (l + 1) ↦ G) xs x j) =
              Fin.snoc (α := fun _ : Fin (l + 1) ↦ G ⧸ N)
                (fun i : Fin l ↦ QuotientGroup.mk (s := N) (xs i)) (QuotientGroup.mk (s := N) x) j)
          ?_ (fun j ↦ ?_) i
        · simp
        · simp
      rw [hsnoc]
      exact h (x : G ⧸ N)

/-- Sentence form of quotient interpretation: `G ⊨ quotientSentence ν φ ↔ (G ⧸ N) ⊨ φ`. -/
theorem realize_quotientSentence_iff {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (ν : Language.group.Formula Unit)
    (hν : ∀ x : G, x ∈ N ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) Unit ν (fun _ ↦ x))
    (φ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ quotientSentence ν φ) ↔
      (let _ := TauCeti.Group.structureOfGroup (G ⧸ N); (G ⧸ N) ⊨ φ) := by
  have hν' : ∀ x : G, x ∈ N ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) (Empty ⊕ Unit)
        (ν.relabel Sum.inr) (Sum.elim default (fun _ ↦ x)) := by
    intro x
    let _ := TauCeti.Group.structureOfGroup G
    simp [Formula.realize_relabel, hν x]
  have h := realize_quotientBoundedFormula_iff N (ν.relabel Sum.inr) default hν' φ default
  exact (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))).trans
    (h.trans (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

/-! ### 2. Group Commutators and Canonical Subgroups of `freeProP p (Fin 2)` -/

/-- Standard group-theoretic commutator `[a, b] = a⁻¹ * b⁻¹ * a * b` matching Segal's convention
`[a, g] = a⁻¹ a^g`. -/
def commElem {G : Type*} [Group G] (a b : G) : G :=
  a⁻¹ * b⁻¹ * a * b

theorem commElem_def {G : Type*} [Group G] (a b : G) :
    commElem a b = a⁻¹ * b⁻¹ * a * b := rfl

@[simp]
theorem commElem_one_left {G : Type*} [Group G] (b : G) : commElem (1 : G) b = 1 := by
  simp [commElem]

@[simp]
theorem commElem_one_right {G : Type*} [Group G] (a : G) : commElem a (1 : G) = 1 := by
  simp [commElem]

@[simp]
theorem commElem_self {G : Type*} [Group G] (a : G) : commElem a a = 1 := by
  simp [commElem]

theorem commElem_inv_eq {G : Type*} [Group G] (a b : G) :
    (commElem a b)⁻¹ = commElem b a := by
  simp [commElem, mul_assoc]

theorem map_commElem {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (commElem a b) = commElem (f a) (f b) := by
  simp [commElem]

theorem commElem_mem_commutator {G : Type*} [Group G] {H K : Subgroup G}
    {a b : G} (ha : a ∈ H) (hb : b ∈ K) :
    commElem a b ∈ ⁅H, K⁆ := by
  have h : ⁅a⁻¹, b⁻¹⁆ ∈ ⁅H, K⁆ :=
    Subgroup.commutator_mem_commutator (H.inv_mem ha) (K.inv_mem hb)
  simpa [commElem, commutatorElement_def] using h

/-- Set of products `[n₁, x] * [n₂, y]` for `n₁, n₂ ∈ N`. -/
def twoGenCommSet {G : Type*} [Group G] (N : Set G) (x y : G) : Set G :=
  {z | ∃ n₁ ∈ N, ∃ n₂ ∈ N, z = commElem n₁ x * commElem n₂ y}

theorem twoGenCommSet_def {G : Type*} [Group G] (N : Set G) (x y : G) :
    twoGenCommSet N x y = {z | ∃ n₁ ∈ N, ∃ n₂ ∈ N, z = commElem n₁ x * commElem n₂ y} := rfl

section FreeProPSetup

variable (p : ℕ)

/-- The free pro-$p$ group `F` on two generators `0, 1 : Fin 2`. -/
noncomputable abbrev freeProPTwo : Type :=
  freeProP p (Fin 2)

/-- First canonical generator `x` of `F = freeProP p (Fin 2)`. -/
noncomputable def genX : freeProPTwo p :=
  freeProP.of 0

theorem genX_def : genX p = freeProP.of 0 := rfl

/-- Second canonical generator `y` of `F = freeProP p (Fin 2)`. -/
noncomputable def genY : freeProPTwo p :=
  freeProP.of 1

theorem genY_def : genY p = freeProP.of 1 := rfl

/-- Basic commutator `u = [y, x]` in `F`. -/
noncomputable def commU : freeProPTwo p :=
  commElem (genY p) (genX p)

theorem commU_def : commU p = commElem (genY p) (genX p) := rfl

/-- The closed derived subgroup `D = F'` of `F`. -/
noncomputable def derivedSubgroup : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅(⊤ : Subgroup (freeProPTwo p)), (⊤ : Subgroup (freeProPTwo p))⁆)

theorem derivedSubgroup_def :
    derivedSubgroup p =
      Subgroup.topologicalClosure
        (⁅(⊤ : Subgroup (freeProPTwo p)), (⊤ : Subgroup (freeProPTwo p))⁆) :=
  rfl

/-- The second closed derived subgroup `D₂ = closure [D, D]` of `F`. -/
noncomputable def secondDerivedSubgroup : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅derivedSubgroup p, derivedSubgroup p⁆)

/-- The closed subgroup `Q = closure [D₂, F]` of `F`. -/
noncomputable def centerByMetabelianKernel : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅secondDerivedSubgroup p, (⊤ : Subgroup (freeProPTwo p))⁆)

theorem centerByMetabelianKernel_def :
    centerByMetabelianKernel p =
      Subgroup.topologicalClosure (⁅secondDerivedSubgroup p, (⊤ : Subgroup (freeProPTwo p))⁆) :=
  rfl

/-- The third term `D₃ = closure [D₂, D]` of the closed lower central series of `D`. -/
noncomputable def thirdDerivedSubgroup : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅secondDerivedSubgroup p, derivedSubgroup p⁆)

instance instNormal_derivedSubgroup : (derivedSubgroup p).Normal :=
  Subgroup.is_normal_topologicalClosure _

instance instNormal_secondDerivedSubgroup : (secondDerivedSubgroup p).Normal :=
  Subgroup.is_normal_topologicalClosure _

instance instNormal_centerByMetabelianKernel : (centerByMetabelianKernel p).Normal :=
  Subgroup.is_normal_topologicalClosure _

instance instNormal_thirdDerivedSubgroup : (thirdDerivedSubgroup p).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem isClosed_derivedSubgroup : IsClosed (derivedSubgroup p : Set (freeProPTwo p)) :=
  Subgroup.isClosed_topologicalClosure _

theorem isClosed_secondDerivedSubgroup :
    IsClosed (secondDerivedSubgroup p : Set (freeProPTwo p)) :=
  Subgroup.isClosed_topologicalClosure _

theorem isClosed_centerByMetabelianKernel :
    IsClosed (centerByMetabelianKernel p : Set (freeProPTwo p)) :=
  Subgroup.isClosed_topologicalClosure _

theorem isClosed_thirdDerivedSubgroup :
    IsClosed (thirdDerivedSubgroup p : Set (freeProPTwo p)) :=
  Subgroup.isClosed_topologicalClosure _

theorem secondDerivedSubgroup_le_derivedSubgroup :
    secondDerivedSubgroup p ≤ derivedSubgroup p :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.commutator_le_self (derivedSubgroup p))
    (isClosed_derivedSubgroup p)

theorem centerByMetabelianKernel_le_secondDerivedSubgroup :
    centerByMetabelianKernel p ≤ secondDerivedSubgroup p :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.commutator_le_left (secondDerivedSubgroup p) ⊤)
    (isClosed_secondDerivedSubgroup p)

theorem thirdDerivedSubgroup_le_centerByMetabelianKernel :
    thirdDerivedSubgroup p ≤ centerByMetabelianKernel p :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.commutator_mono le_rfl le_top).trans (Subgroup.le_topologicalClosure _))
    (isClosed_centerByMetabelianKernel p)

/-- The free 2-generator metabelian pro-$p$ group `F / D₂`. -/
abbrev FreeMetabelianProP : Type :=
  freeProPTwo p ⧸ secondDerivedSubgroup p

/-- The free 2-generator centre-by-metabelian pro-$p$ group `F / Q`. -/
abbrev FreeCentreByMetabelianProP : Type :=
  freeProPTwo p ⧸ centerByMetabelianKernel p

/-- The free 2-generator `𝔑₂`-by-abelian pro-$p$ group `F / D₃`. -/
abbrev FreeN2ByAbelianProP : Type :=
  freeProPTwo p ⧸ thirdDerivedSubgroup p

/-- The free abelian pro-$p$ quotient `X = F / D`. -/
abbrev AbelianQuot : Type :=
  freeProPTwo p ⧸ derivedSubgroup p

/-- The completed group algebra `R = ℤ_p[[X]]` of `X = F / D`. -/
noncomputable abbrev IwasawaAlgebraTwo [Fact p.Prime] : Type :=
  completedGroupAlgebra ℤ_[p] (AbelianQuot p)

end FreeProPSetup

end Papers.arxiv_2505_04816
