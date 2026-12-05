module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.CommutatorTopology
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic

/-!
# First-Order Sentences for Relatively Free Pro-$p$ Groups

This module formalizes the first-order formulas and sentences in the language of groups used in
Section 2 (`Proof of Theorem \ref{mainthm}`, lines 178–408) of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_04816.centerFormula`,
  `Papers.arxiv_2505_04816.centralizerFormula`: first-order definitions of the center
  $\mathrm{Z}(G)$ and centralizer condition $yx = xy$.
* `Papers.arxiv_2505_04816.twoGenCommFormula`,
  `Papers.arxiv_2505_04816.frattiniTwoGenFormula`: first-order formulas defining the sets
  $[G, x][G, y]$ and $\{z^p [n_1, x][n_2, y] \mid z, n_1, n_2 \in G\}$.
* `Papers.arxiv_2505_04816.twoGenRankSentence`,
  `Papers.arxiv_2505_04816.exists_topologicalClosure_eq_top_of_realize_twoGenRankSentence`,
  `Papers.arxiv_2505_04816.realize_twoGenRankSentence_of_isProP_twoGen`: first-order sentence
  expressing $\mathrm{d}(G) = 2$ (Axiom A1 / B1) for pro-$p$ groups via the Frattini index $p^2$
  and complete irredundant coset representatives $x^a y^b$ ($a, b < p$).
* `Papers.arxiv_2505_04816.centerSqNeOneSentence`,
  `Papers.arxiv_2505_04816.axiomA4Sentence`,
  `Papers.arxiv_2505_04816.gammaSentence`,
  `Papers.arxiv_2505_04816.axiomB2Sentence`,
  `Papers.arxiv_2505_04816.axiomB4Sentence`,
  `Papers.arxiv_2505_04816.axiomB5Sentence`,
  `Papers.arxiv_2505_04816.axiomC1Sentence`,
  `Papers.arxiv_2505_04816.axiomC2Sentence`,
  `Papers.arxiv_2505_04816.quotientCenterSentence`: first-order sentences for Axioms A3, A4,
  $\gamma$, B2, B4, B5, C1, C2, and quotient-by-center interpretation $\varphi^{/\mathrm{Z}(G)}$.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`):
  - Section 2 (`Proof of Theorem \ref{mainthm}`, lines 187–200): Axioms A1, A3, A4.
  - Section 2 (lines 247–255): sentence $\gamma$ ($\mathrm{Z}(G) \subseteq [G, x][G, y]$).
  - Section 2 (lines 321–336): Axioms B1, B2, B4, B5.
  - Section 2 (lines 363–406): Lemma `\ref{prof}` and Axioms C1, C2, C3.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti
open scoped commutatorElement

namespace Papers.arxiv_2505_04816

section Formulas

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### 1. Basic Group-Theoretic Formulas and Parameter Binding -/

/-- Bound-variable term `i : Fin l` in `Language.group.Term (α ⊕ Fin l)`. -/
abbrev bVar {α : Type*} {l : ℕ} (i : Fin l) : Language.group.Term (α ⊕ Fin l) :=
  Term.var (Sum.inr i)

/-- First generator parameter `x` in `Language.group.Term (Fin 2 ⊕ Fin l)`. -/
abbrev pX {l : ℕ} : Language.group.Term (Fin 2 ⊕ Fin l) :=
  Term.var (Sum.inl 0)

/-- Second generator parameter `y` in `Language.group.Term (Fin 2 ⊕ Fin l)`. -/
abbrev pY {l : ℕ} : Language.group.Term (Fin 2 ⊕ Fin l) :=
  Term.var (Sum.inl 1)

/-- First-order formula defining the center `Z(G)` (`∀ v, v * x = x * v`). -/
def centerFormula : Language.group.Formula Unit :=
  BoundedFormula.all
    ((bVar 0 * Term.var (Sum.inl ())) =' (Term.var (Sum.inl ()) * bVar 0))

/-- Realization of `centerFormula` characterizes membership in `Subgroup.center G`. -/
theorem realize_centerFormula_iff {G : Type*} [Group G] (x : G) :
    (let _ := TauCeti.Group.structureOfGroup G; centerFormula.Realize (fun _ ↦ x)) ↔
      x ∈ Subgroup.center G := by
  simp only [centerFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Fin.snoc_zero, Subgroup.mem_center_iff]

/-- First-order formula expressing `y * x = x * y` for free variables `(x, y)`. -/
def centralizerFormula : Language.group.Formula (Unit ⊕ Unit) :=
  (Term.var (Sum.inl (Sum.inr ())) * Term.var (Sum.inl (Sum.inl ()))) ='
    (Term.var (Sum.inl (Sum.inl ())) * Term.var (Sum.inl (Sum.inr ())))

/-- Realization of `centralizerFormula` characterizes `y * x = x * y`. -/
theorem realize_centralizerFormula_iff {G : Type*} [Group G] (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     centralizerFormula.Realize (Sum.elim (fun _ ↦ x) (fun _ ↦ y))) ↔ y * x = x * y := by
  simp only [centralizerFormula, Formula.Realize, BoundedFormula.realize_bdEqual,
    TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

/-- First-order formula defining `w ∈ [G, x][G, y]` (`∃ n₁ n₂, w = [n₁, x] * [n₂, y]`). -/
def twoGenCommFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  BoundedFormula.ex (BoundedFormula.ex
    (Term.var (Sum.inl (Sum.inr ())) ='
      (gComm (bVar ⟨0, by omega⟩) (Term.var (Sum.inl (Sum.inl 0))) *
        gComm (bVar ⟨1, by omega⟩) (Term.var (Sum.inl (Sum.inl 1))))))

/-- Realization of `twoGenCommFormula` characterizes `w ∈ twoGenCommSet Set.univ x y`. -/
theorem realize_twoGenCommFormula_iff {G : Type*} [Group G] (x y w : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     twoGenCommFormula.Realize (Sum.elim ![x, y] (fun _ ↦ w))) ↔
      w ∈ twoGenCommSet Set.univ x y := by
  simp only [twoGenCommFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gComm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, twoGenCommSet_def,
    Set.mem_ofPred_eq, Set.mem_univ, true_and]
  refine ⟨fun ⟨n₁, n₂, h⟩ ↦ ⟨n₁, n₂, ?_⟩, fun ⟨n₁, n₂, h⟩ ↦ ⟨n₁, n₂, ?_⟩⟩ <;>
    simpa [commElem_def, Fin.snoc] using h

/-- Set `{z ^ p * [n₁, x] * [n₂, y] | z, n₁, n₂ : G}` approximating the pro-`p` Frattini subgroup
on a 2-generated group. -/
def frattiniTwoGenSet {G : Type*} [Group G] (p : ℕ) (x y : G) : Set G :=
  {w | ∃ z n₁ n₂ : G, w = z ^ p * commElem n₁ x * commElem n₂ y}

/-- First-order formula defining `w ∈ frattiniTwoGenSet p x y`. -/
def frattiniTwoGenFormula (p : ℕ) : Language.group.Formula (Fin 2 ⊕ Unit) :=
  BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
    (Term.var (Sum.inl (Sum.inr ())) ='
      (gPow (bVar ⟨0, by omega⟩) p *
        gComm (bVar ⟨1, by omega⟩) (Term.var (Sum.inl (Sum.inl 0))) *
        gComm (bVar ⟨2, by omega⟩) (Term.var (Sum.inl (Sum.inl 1)))))))

/-- Realization of `frattiniTwoGenFormula p` characterizes
`∃ z n₁ n₂ : G, w = z ^ p * commElem n₁ x * commElem n₂ y`. -/
theorem realize_frattiniTwoGenFormula_iff {G : Type*} [Group G] (p : ℕ) (x y w : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (frattiniTwoGenFormula p).Realize (Sum.elim ![x, y] (fun _ ↦ w))) ↔
      ∃ z n₁ n₂ : G, w = z ^ p * commElem n₁ x * commElem n₂ y := by
  simp only [frattiniTwoGenFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gPow, realize_gComm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨z, n₁, n₂, h⟩ ↦ ⟨z, n₁, n₂, ?_⟩, fun ⟨z, n₁, n₂, h⟩ ↦ ⟨z, n₁, n₂, ?_⟩⟩ <;>
    simpa [commElem_def, Fin.snoc] using h

/-- Bind two `Fin 2` free parameters as the two bound variables in `BoundedFormula α 2`. -/
def bindTwoParams {α : Type*} (ψ : Language.group.Formula (Fin 2)) :
    Language.group.BoundedFormula α 2 :=
  ψ.mapTermRel
    (g := fun m ↦ 2 + m)
    (fun m s ↦ s.subst
      (Sum.elim
        (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd m i)))
        (fun j : Fin m ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
    (fun _ r ↦ r)
    (fun _ θ ↦ θ.castLE (by omega))

/-- Realization of `bindTwoParams ψ` evaluates `ψ` at `![x, y]`. -/
theorem realize_bindTwoParams {G : Type*} [Group G] {α : Type*}
    (ψ : Language.group.Formula (Fin 2)) (v : α → G) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (bindTwoParams ψ).Realize v (Fin.snoc (Fin.snoc default x) y)) ↔
    (let _ := TauCeti.Group.structureOfGroup G; ψ.Realize ![x, y]) := by
  let xy : Fin 2 → G := Fin.snoc (Fin.snoc default x) y
  have hxy : xy = ![x, y] := by ext i; fin_cases i <;> rfl
  suffices h : ∀ {m : ℕ} (φ : Language.group.BoundedFormula (Fin 2) m) (ys : Fin m → G),
      (φ.mapTermRel (g := fun k ↦ 2 + k)
        (fun k s ↦ s.subst
          (Sum.elim (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd k i)))
            (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
        (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega))).Realize v (Fin.append xy ys) ↔
      φ.Realize xy ys by
    have h0 := h ψ default
    have happ : Fin.append xy (default : Fin 0 → G) = xy := by
      ext i; exact Fin.append_left xy default i
    rw [happ, hxy] at h0; simpa only [bindTwoParams, Formula.Realize, xy, hxy] using h0
  intro m φ
  induction φ with
  | falsum => intro _; rfl
  | @equal k s₁ s₂ =>
    intro ys
    have hterm : ∀ s : Language.group.Term (Fin 2 ⊕ Fin k),
        (s.subst (Sum.elim (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd k i)))
          (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd 2 j))))).realize
          (Sum.elim v (Fin.append xy ys)) = s.realize (Sum.elim xy ys) := by
      intro s; rw [Term.realize_subst]; congr 1; funext w
      rcases w with i | j
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize, hterm]
  | rel r _ => cases r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ys; simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]; rw [ih₁ ys, ih₂ ys]
  | @all k φ ih =>
    intro ys
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    refine forall_congr' fun z ↦ ?_
    have hcast :
        (BoundedFormula.castLE (by omega : 2 + (k + 1) ≤ 2 + k + 1)
          (φ.mapTermRel (g := fun r ↦ 2 + r)
            (fun r s ↦ s.subst
              (Sum.elim (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd r i)))
                (fun j : Fin r ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
            (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega)))).Realize v
          (Fin.snoc (Fin.append xy ys) z) ↔
        (φ.mapTermRel (g := fun r ↦ 2 + r)
          (fun r s ↦ s.subst
            (Sum.elim (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd r i)))
              (fun j : Fin r ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
          (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega))).Realize v
          (Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega)) := by simp
    have hsnoc : Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega) =
        Fin.append xy (Fin.snoc ys z) := by
      ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [Function.comp_apply, Fin.snoc, Fin.val_cast, Fin.val_castAdd,
          Nat.lt_add_right _ i₁.isLt, ↓reduceDIte, Fin.append_left, cast_eq]
        have hc : (Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
            (Fin.castAdd (k + 1) i₁)).castLT
            (by simp [Nat.lt_add_right _ i₁.isLt]) = Fin.castAdd k i₁ := Fin.ext rfl
        rw [hc, Fin.append_left]
      · refine Fin.lastCases (motive := fun j ↦
            (Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega)) (Fin.natAdd 2 j) =
              Fin.append xy (Fin.snoc ys z) (Fin.natAdd 2 j)) ?_ (fun j ↦ ?_) i₂
        · have hlast : Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
              (Fin.natAdd 2 (Fin.last k)) = Fin.last (2 + k) := by ext; simp
          rw [Function.comp_apply, hlast, Fin.snoc_last, Fin.append_right, Fin.snoc_last]
        · have hcast' : Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
              (Fin.natAdd 2 j.castSucc) = (Fin.natAdd 2 j).castSucc := by ext; simp
          rw [Function.comp_apply, hcast', Fin.snoc_castSucc, Fin.append_right,
            Fin.append_right, Fin.snoc_castSucc]
    rw [hcast, hsnoc, ih (Fin.snoc ys z)]

/-- Existential closure `∃ x y, ψ(x, y)` of a `Fin 2`-parameter formula. -/
def existsTwoParams (ψ : Language.group.Formula (Fin 2)) : Language.group.Sentence :=
  BoundedFormula.ex (BoundedFormula.ex (bindTwoParams ψ))

/-- Universal closure `∀ x y, ψ(x, y)` of a `Fin 2`-parameter formula. -/
def forallTwoParams (ψ : Language.group.Formula (Fin 2)) : Language.group.Sentence :=
  BoundedFormula.all (BoundedFormula.all (bindTwoParams ψ))

theorem realize_existsTwoParams_iff {G : Type*} [Group G] (ψ : Language.group.Formula (Fin 2)) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ existsTwoParams ψ) ↔
      ∃ x y : G, let _ := TauCeti.Group.structureOfGroup G; ψ.Realize ![x, y] := by
  simp only [existsTwoParams, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_bindTwoParams]

theorem realize_forallTwoParams_iff {G : Type*} [Group G] (ψ : Language.group.Formula (Fin 2)) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ forallTwoParams ψ) ↔
      ∀ x y : G, let _ := TauCeti.Group.structureOfGroup G; ψ.Realize ![x, y] := by
  simp only [forallTwoParams, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    realize_bindTwoParams]

/-- Bind the right `Fin 2` parameters of `ψ : Language.group.Formula (α ⊕ Fin 2)` as the two
bound variables in `Language.group.BoundedFormula α 2`. -/
def bindTwoParamsInr {α : Type*} (ψ : Language.group.Formula (α ⊕ Fin 2)) :
    Language.group.BoundedFormula α 2 :=
  ψ.mapTermRel
    (g := fun m ↦ 2 + m)
    (fun m s ↦ s.subst
      (Sum.elim
        (Sum.elim (fun a ↦ Term.var (Sum.inl a))
          (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd m i))))
        (fun j : Fin m ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
    (fun _ r ↦ r)
    (fun _ θ ↦ θ.castLE (by omega))

/-- Realization of `bindTwoParamsInr ψ` evaluates `ψ` at `Sum.elim v ![x, y]`. -/
theorem realize_bindTwoParamsInr {G : Type*} [Group G] {α : Type*}
    (ψ : Language.group.Formula (α ⊕ Fin 2)) (v : α → G) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (bindTwoParamsInr ψ).Realize v (Fin.snoc (Fin.snoc default x) y)) ↔
    (let _ := TauCeti.Group.structureOfGroup G; ψ.Realize (Sum.elim v ![x, y])) := by
  let xy : Fin 2 → G := Fin.snoc (Fin.snoc default x) y
  have hxy : xy = ![x, y] := by ext i; fin_cases i <;> rfl
  suffices h : ∀ {m : ℕ} (φ : Language.group.BoundedFormula (α ⊕ Fin 2) m) (ys : Fin m → G),
      (φ.mapTermRel (g := fun k ↦ 2 + k)
        (fun k s ↦ s.subst
          (Sum.elim
            (Sum.elim (fun a ↦ Term.var (Sum.inl a))
              (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd k i))))
            (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
        (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega))).Realize v (Fin.append xy ys) ↔
      φ.Realize (Sum.elim v xy) ys by
    have h0 := h ψ default
    have happ : Fin.append xy (default : Fin 0 → G) = xy := by
      ext i; exact Fin.append_left xy default i
    rw [happ, hxy] at h0; simpa only [bindTwoParamsInr, Formula.Realize, xy, hxy] using h0
  intro m φ
  induction φ with
  | falsum => intro _; rfl
  | @equal k s₁ s₂ =>
    intro ys
    have hterm : ∀ s : Language.group.Term ((α ⊕ Fin 2) ⊕ Fin k),
        (s.subst (Sum.elim
          (Sum.elim (fun a ↦ Term.var (Sum.inl a))
            (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd k i))))
          (fun j : Fin k ↦ Term.var (Sum.inr (Fin.natAdd 2 j))))).realize
          (Sum.elim v (Fin.append xy ys)) = s.realize (Sum.elim (Sum.elim v xy) ys) := by
      intro s; rw [Term.realize_subst]; congr 1; funext w
      rcases w with (a | i) | j
      · rfl
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize, hterm]
  | rel r _ => cases r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ys; simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]; rw [ih₁ ys, ih₂ ys]
  | @all k φ ih =>
    intro ys
    simp only [BoundedFormula.mapTermRel, BoundedFormula.Realize]
    refine forall_congr' fun z ↦ ?_
    have hcast :
        (BoundedFormula.castLE (by omega : 2 + (k + 1) ≤ 2 + k + 1)
          (φ.mapTermRel (g := fun r ↦ 2 + r)
            (fun r s ↦ s.subst
              (Sum.elim
                (Sum.elim (fun a ↦ Term.var (Sum.inl a))
                  (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd r i))))
                (fun j : Fin r ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
            (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega)))).Realize v
          (Fin.snoc (Fin.append xy ys) z) ↔
        (φ.mapTermRel (g := fun r ↦ 2 + r)
          (fun r s ↦ s.subst
            (Sum.elim
              (Sum.elim (fun a ↦ Term.var (Sum.inl a))
                (fun i : Fin 2 ↦ Term.var (Sum.inr (Fin.castAdd r i))))
              (fun j : Fin r ↦ Term.var (Sum.inr (Fin.natAdd 2 j)))))
          (fun _ r ↦ r) (fun _ θ ↦ θ.castLE (by omega))).Realize v
          (Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega)) := by simp
    have hsnoc : Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega) =
        Fin.append xy (Fin.snoc ys z) := by
      ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [Function.comp_apply, Fin.snoc, Fin.val_cast, Fin.val_castAdd,
          Nat.lt_add_right _ i₁.isLt, ↓reduceDIte, Fin.append_left, cast_eq]
        have hc : (Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
            (Fin.castAdd (k + 1) i₁)).castLT
            (by simp [Nat.lt_add_right _ i₁.isLt]) = Fin.castAdd k i₁ := Fin.ext rfl
        rw [hc, Fin.append_left]
      · refine Fin.lastCases (motive := fun j ↦
            (Fin.snoc (Fin.append xy ys) z ∘ Fin.cast (by omega)) (Fin.natAdd 2 j) =
              Fin.append xy (Fin.snoc ys z) (Fin.natAdd 2 j)) ?_ (fun j ↦ ?_) i₂
        · have hlast : Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
              (Fin.natAdd 2 (Fin.last k)) = Fin.last (2 + k) := by ext; simp
          rw [Function.comp_apply, hlast, Fin.snoc_last, Fin.append_right, Fin.snoc_last]
        · have hcast' : Fin.cast (by omega : 2 + (k + 1) = 2 + k + 1)
              (Fin.natAdd 2 j.castSucc) = (Fin.natAdd 2 j).castSucc := by ext; simp
          rw [Function.comp_apply, hcast', Fin.snoc_castSucc, Fin.append_right,
            Fin.append_right, Fin.snoc_castSucc]
    rw [hcast, hsnoc, ih (Fin.snoc ys z)]

/-- Existential closure `∃ x₀ y₀, ψ(v, x₀, y₀)` over the right `Fin 2` parameters. -/
def existsTwoParamsInr {α : Type*} (ψ : Language.group.Formula (α ⊕ Fin 2)) :
    Language.group.Formula α :=
  BoundedFormula.ex (BoundedFormula.ex (bindTwoParamsInr ψ))

theorem realize_existsTwoParamsInr_iff {G : Type*} [Group G] {α : Type*}
    (ψ : Language.group.Formula (α ⊕ Fin 2)) (v : α → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (existsTwoParamsInr ψ).Realize v) ↔
      ∃ x y : G, let _ := TauCeti.Group.structureOfGroup G; ψ.Realize (Sum.elim v ![x, y]) := by
  simp only [existsTwoParamsInr, Formula.Realize, BoundedFormula.realize_ex,
    realize_bindTwoParamsInr]

/-- Bounded formula asserting `t ∈ Z(G)`. -/
def inCenterBound {α : Type*} {l : ℕ}
    (t : Language.group.Term (α ⊕ Fin l)) : Language.group.BoundedFormula α l :=
  substParamInBound (centerFormula.relabel Sum.inr) t

theorem realize_inCenterBound {G : Type*} [Group G] {α : Type*} {l : ℕ}
    (t : Language.group.Term (α ⊕ Fin l)) (v : α → G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (inCenterBound t).Realize v xs) ↔
      t.realize (Sum.elim v xs) ∈ Subgroup.center G := by
  rw [inCenterBound, realize_substParamInBound]
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, realize_centerFormula_iff]

/-- Bounded formula asserting `t ∈ [G, x][G, y]`. -/
def inTwoGenCommBound {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) : Language.group.BoundedFormula (Fin 2) l :=
  substParamInBound twoGenCommFormula t

theorem realize_inTwoGenCommBound {G : Type*} [Group G] {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) (x y : G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (inTwoGenCommBound t).Realize ![x, y] xs) ↔
      t.realize (Sum.elim ![x, y] xs) ∈ twoGenCommSet Set.univ x y := by
  rw [inTwoGenCommBound, realize_substParamInBound, realize_twoGenCommFormula_iff]

/-- Bounded formula asserting `t ∈ frattiniTwoGenSet p x y`. -/
def inFrattiniBound (p : ℕ) {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) : Language.group.BoundedFormula (Fin 2) l :=
  substParamInBound (frattiniTwoGenFormula p) t

theorem realize_inFrattiniBound {G : Type*} [Group G] (p : ℕ) {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) (x y : G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (inFrattiniBound p t).Realize ![x, y] xs) ↔
      t.realize (Sum.elim ![x, y] xs) ∈ frattiniTwoGenSet p x y := by
  rw [inFrattiniBound, realize_substParamInBound, realize_frattiniTwoGenFormula_iff]; rfl

/-- Bounded formula asserting `t ∈ Z([G, x][G, y])`. -/
def inMTwoGenBound {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) : Language.group.BoundedFormula (Fin 2) l :=
  let t' := t.relabel (Sum.map id Fin.castSucc)
  inTwoGenCommBound t ⊓
    BoundedFormula.all (inTwoGenCommBound (bVar (Fin.last l)) ⟹
      ((bVar (Fin.last l) * t') =' (t' * bVar (Fin.last l))))

theorem realize_inMTwoGenBound {G : Type*} [Group G] {l : ℕ}
    (t : Language.group.Term (Fin 2 ⊕ Fin l)) (x y : G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (inMTwoGenBound t).Realize ![x, y] xs) ↔
      t.realize (Sum.elim ![x, y] xs) ∈ twoGenCommSet Set.univ x y ∧
        ∀ d ∈ twoGenCommSet Set.univ x y,
          d * t.realize (Sum.elim ![x, y] xs) = t.realize (Sum.elim ![x, y] xs) * d := by
  simp only [inMTwoGenBound, BoundedFormula.realize_inf, realize_inTwoGenCommBound,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Term.realize_relabel]
  have hlift : ∀ d : G,
      t.realize ((Sum.elim ![x, y] (Fin.snoc xs d)) ∘ Sum.map id Fin.castSucc) =
        t.realize (Sum.elim ![x, y] xs) := by
    intro d; congr 1; funext w; rcases w with i | j <;> simp [Fin.snoc_castSucc]
  simp only [hlift]

/-- First-order membership formula defining `w ∈ M = Z([G, x][G, y])`. -/
def inMTwoGenFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  twoGenCommFormula ⊓
    BoundedFormula.all
      (substParamInBound (twoGenCommFormula.relabel (Sum.map Sum.inl id)) (bVar 0) ⟹
        ((bVar 0 * Term.var (Sum.inl (Sum.inr ()))) ='
          (Term.var (Sum.inl (Sum.inr ())) * bVar 0)))

theorem realize_inMTwoGenFormula_iff {G : Type*} [Group G] (x y w : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     inMTwoGenFormula.Realize (Sum.elim ![x, y] (fun _ : Unit ↦ w))) ↔
      w ∈ twoGenCommSet Set.univ x y ∧
        ∀ d ∈ twoGenCommSet Set.univ x y, d * w = w * d := by
  simp only [inMTwoGenFormula, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_substParamInBound,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
  have h1 : (twoGenCommFormula.Realize (Sum.elim ![x, y] (fun _ : Unit ↦ w))) ↔
      w ∈ twoGenCommSet Set.univ x y := realize_twoGenCommFormula_iff x y w
  have h2 (d : G) :
      ((twoGenCommFormula.relabel (Sum.map Sum.inl id)).Realize
        (Sum.elim (Sum.elim ![x, y] (fun _ : Unit ↦ w)) (fun _ : Unit ↦ d))) ↔
      d ∈ twoGenCommSet Set.univ x y := by
    rw [Formula.realize_relabel]
    have hcomp :
        Sum.elim (Sum.elim ![x, y] (fun _ : Unit ↦ w)) (fun _ : Unit ↦ d) ∘ Sum.map Sum.inl id =
          Sum.elim ![x, y] (fun _ : Unit ↦ d) := by
      funext z; rcases z with i | u <;> rfl
    rw [hcomp]; exact realize_twoGenCommFormula_iff x y d
  dsimp only [Formula.Realize] at h1 h2
  simp only [h1, h2]

/-- First-order formula defining `w ∈ [M, x][M, y]` where `M = Z([G, x][G, y])`. -/
def twoGenMCommFormula : Language.group.Formula (Fin 2 ⊕ Unit) :=
  BoundedFormula.ex (BoundedFormula.ex
    (substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id)) (bVar ⟨0, by omega⟩) ⊓
      substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id)) (bVar ⟨1, by omega⟩) ⊓
      (Term.var (Sum.inl (Sum.inr ())) ='
        (gComm (bVar ⟨0, by omega⟩) (Term.var (Sum.inl (Sum.inl 0))) *
          gComm (bVar ⟨1, by omega⟩) (Term.var (Sum.inl (Sum.inl 1)))))))

theorem realize_twoGenMCommFormula_iff {G : Type*} [Group G] (x y w : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     twoGenMCommFormula.Realize (Sum.elim ![x, y] (fun _ : Unit ↦ w))) ↔
      w ∈ twoGenCommSet
        {m | m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}
        x y := by
  simp only [twoGenMCommFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_substParamInBound,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gComm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, twoGenCommSet_def,
    Set.mem_ofPred_eq]
  have hcomp : ∀ b : G,
      Sum.elim (Sum.elim ![x, y] (fun _ : Unit ↦ w)) (fun _ : Unit ↦ b) ∘ Sum.map Sum.inl id =
        Sum.elim ![x, y] (fun _ : Unit ↦ b) := by
    intro b; funext z; rcases z with i | u <;> rfl
  have hm_iff (b : G) :
      ((inMTwoGenFormula.relabel (Sum.map Sum.inl id)).Realize
        (Sum.elim (Sum.elim ![x, y] (fun _ : Unit ↦ w)) (fun _ : Unit ↦ b))) ↔
      (b ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * b = b * d) := by
    rw [Formula.realize_relabel, hcomp b]
    exact realize_inMTwoGenFormula_iff x y b
  dsimp only [Formula.Realize] at hm_iff
  refine ⟨fun ⟨b₁, b₂, ⟨hb₁, hb₂⟩, heq⟩ ↦ ?_, fun ⟨b₁, hb₁, b₂, hb₂, heq⟩ ↦ ?_⟩
  · exact ⟨b₁, (hm_iff b₁).mp (by simpa [Fin.snoc] using hb₁),
      b₂, (hm_iff b₂).mp (by simpa [Fin.snoc] using hb₂),
      by simpa [commElem_def, Fin.snoc] using heq⟩
  · refine ⟨b₁, b₂, ⟨?_, ?_⟩, by simpa [commElem_def, Fin.snoc] using heq⟩
    · simpa [Fin.snoc] using (hm_iff b₁).mpr hb₁
    · simpa [Fin.snoc] using (hm_iff b₂).mpr hb₂

/-! ### 2. Two-Generator Rank Sentence (`d(G) = 2` for Pro-$p$ Groups) -/

/-- Term `x ^ a.1 * y ^ b.1` for a coset index `(a, b) : Fin p × Fin p`. -/
def cosetRepTerm (p : ℕ) {l : ℕ} (ab : Fin p × Fin p) :
    Language.group.Term (Fin 2 ⊕ Fin l) :=
  gPow pX ab.1.1 * gPow pY ab.2.1

@[simp]
theorem realize_cosetRepTerm {G : Type*} [Group G] (p : ℕ) {l : ℕ} (ab : Fin p × Fin p)
    (x y : G) (ys : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (cosetRepTerm p ab).realize (Sum.elim ![x, y] ys) = x ^ ab.1.1 * y ^ ab.2.1) := by
  simp [cosetRepTerm, TauCeti.Group.realize_mul, pX, pY]

/-- Formula expressing that `bVar 0` lies in `(x ^ a.1 * y ^ b.1) * S_{x,y}` for some `a, b`. -/
def cosetCoverFormula (p : ℕ) : Language.group.BoundedFormula (Fin 2) 1 :=
  (List.product (List.finRange p) (List.finRange p)).foldr
    (fun ab acc ↦ inFrattiniBound p ((cosetRepTerm p ab)⁻¹ * bVar 0) ⊔ acc) ⊥

theorem realize_cosetCoverFormula_iff {G : Type*} [Group G] (p : ℕ) (x y g : G) :
    (let _ := TauCeti.Group.structureOfGroup G; (cosetCoverFormula p).Realize ![x, y] (fun _ ↦ g)) ↔
      ∃ a b : Fin p, (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ frattiniTwoGenSet p x y := by
  suffices h : ∀ (L : List (Fin p × Fin p)),
      (L.foldr
        (fun ab acc ↦ inFrattiniBound p ((cosetRepTerm p ab)⁻¹ * bVar 0) ⊔ acc)
        ⊥).Realize ![x, y] (fun _ ↦ g) ↔
      ∃ ab ∈ L, (x ^ ab.1.1 * y ^ ab.2.1)⁻¹ * g ∈ frattiniTwoGenSet p x y by
    rw [cosetCoverFormula, h]; simp [List.mem_finRange]
  intro L
  induction L with
  | nil => simp
  | cons ab tl ih =>
    rw [List.foldr_cons, BoundedFormula.realize_sup, realize_inFrattiniBound, ih]
    simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, cosetRepTerm, realize_gPow,
      pX, pY, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.mem_cons, exists_eq_or_imp]

/-- Formula expressing that the `p ^ 2` cosets `(x ^ a.1 * y ^ b.1) * S_{x,y}` are pairwise
distinct. -/
def cosetDistinctFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  let pairs := List.product (List.finRange p) (List.finRange p)
  (List.product pairs pairs).foldr
    (fun pq acc ↦ if pq.1 = pq.2 then acc else BoundedFormula.not
      (inFrattiniBound p ((cosetRepTerm p pq.1)⁻¹ * cosetRepTerm p pq.2)) ⊓ acc)
    (⊤ : Language.group.Formula (Fin 2))

theorem realize_cosetDistinctFormula_iff {G : Type*} [Group G] (p : ℕ) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G; (cosetDistinctFormula p).Realize ![x, y]) ↔
      ∀ a₁ b₁ a₂ b₂ : Fin p,
        (x ^ a₁.1 * y ^ b₁.1)⁻¹ * (x ^ a₂.1 * y ^ b₂.1) ∈ frattiniTwoGenSet p x y →
          a₁ = a₂ ∧ b₁ = b₂ := by
  suffices h : ∀ (L : List ((Fin p × Fin p) × (Fin p × Fin p))),
      (L.foldr
        (fun pq acc ↦ if pq.1 = pq.2 then acc else BoundedFormula.not
          (inFrattiniBound p ((cosetRepTerm p pq.1)⁻¹ * cosetRepTerm p pq.2)) ⊓ acc)
        (⊤ : Language.group.Formula (Fin 2))).Realize ![x, y] default ↔
      ∀ pq ∈ L,
        (x ^ pq.1.1.1 * y ^ pq.1.2.1)⁻¹ * (x ^ pq.2.1.1 * y ^ pq.2.2.1) ∈
          frattiniTwoGenSet p x y → pq.1 = pq.2 by
    rw [cosetDistinctFormula, Formula.Realize, h]
    refine ⟨fun hall a₁ b₁ a₂ b₂ hm ↦ Prod.mk.inj
      (hall ((a₁, b₁), (a₂, b₂)) (by simp [List.mem_finRange]) hm), ?_⟩
    rintro hall ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ hm; obtain ⟨rfl, rfl⟩ := hall a₁ b₁ a₂ b₂ hm; rfl
  intro L
  induction L with
  | nil => simp
  | cons pq tl ih =>
    rw [List.foldr_cons]; simp only [List.mem_cons, forall_eq_or_imp]
    split_ifs with heq
    · simp only [ih, heq, implies_true, true_and]
    · rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_inFrattiniBound, ih]
      simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv, cosetRepTerm,
        realize_gPow, pX, pY, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact and_congr_left fun _ ↦ ⟨fun hn h ↦ absurd h hn, fun h h' ↦ absurd (h h') heq⟩

/-- First-order formula in `(x, y)` asserting that `S_{x,y} = {z ^ p * [n₁, x] * [n₂, y]}` is a
normal subgroup of `G` and the `p ^ 2` elements `x ^ a * y ^ b` (`a, b : Fin p`) form a complete
irredundant set of coset representatives of `S_{x,y}` in `G`. -/
def twoGenBasisFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  inFrattiniBound p (1 : Language.group.Term (Fin 2 ⊕ Fin 0)) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inFrattiniBound p (bVar ⟨0, by omega⟩) ⟹ inFrattiniBound p (bVar ⟨1, by omega⟩) ⟹
        inFrattiniBound p (bVar ⟨0, by omega⟩ * bVar ⟨1, by omega⟩))) ⊓
    BoundedFormula.all (inFrattiniBound p (bVar 0) ⟹ inFrattiniBound p (bVar 0)⁻¹) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inFrattiniBound p (bVar ⟨1, by omega⟩) ⟹ inFrattiniBound p
        (bVar ⟨0, by omega⟩ * bVar ⟨1, by omega⟩ * (bVar ⟨0, by omega⟩)⁻¹))) ⊓
    BoundedFormula.all (cosetCoverFormula p) ⊓ cosetDistinctFormula p

/-- Semantic characterization of `twoGenBasisFormula p`. -/
theorem realize_twoGenBasisFormula_iff {G : Type*} [Group G] (p : ℕ) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) ↔
      (∃ S : Subgroup G, S.Normal ∧ (S : Set G) = frattiniTwoGenSet p x y) ∧
      (∀ g : G, ∃ a b : Fin p, (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ frattiniTwoGenSet p x y) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin p,
        (x ^ a₁.1 * y ^ b₁.1)⁻¹ * (x ^ a₂.1 * y ^ b₂.1) ∈ frattiniTwoGenSet p x y →
          a₁ = a₂ ∧ b₁ = b₂) := by
  simp only [twoGenBasisFormula, Formula.Realize, BoundedFormula.realize_inf,
    realize_inFrattiniBound, TauCeti.Group.realize_one, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, TauCeti.Group.realize_mul, TauCeti.Group.realize_inv,
    Term.realize_var, Sum.elim_inr, Fin.snoc_zero, realize_cosetCoverFormula_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, hmul⟩, hinv⟩, hconj⟩, hcov⟩, hdist⟩
    rw [← Formula.Realize, realize_cosetDistinctFormula_iff] at hdist
    refine ⟨⟨{ carrier := frattiniTwoGenSet p x y, one_mem' := h1
               mul_mem' := fun ha hb ↦ (by simpa [Fin.snoc] using hmul _ _ ha hb)
               inv_mem' := fun ha ↦ hinv _ ha },
      { conj_mem := fun n hn g ↦ (by simpa [Fin.snoc] using hconj g n hn) }, rfl⟩, hcov, hdist⟩
  · rintro ⟨⟨S, hSnorm, hScar⟩, hcov, hdist⟩
    rw [← realize_cosetDistinctFormula_iff, Formula.Realize] at hdist
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hcov⟩, hdist⟩
    · rw [← hScar]; exact S.one_mem
    · intro a b ha hb; rw [← hScar] at ha hb ⊢; simpa [Fin.snoc] using S.mul_mem ha hb
    · intro a ha; rw [← hScar] at ha ⊢; exact S.inv_mem ha
    · intro g n hn; rw [← hScar] at hn ⊢; simpa [Fin.snoc] using hSnorm.conj_mem n hn g

/-- First-order sentence expressing that there exist `x, y` satisfying `twoGenBasisFormula p`. -/
def twoGenRankSentence (p : ℕ) : Language.group.Sentence :=
  existsTwoParams (twoGenBasisFormula p)

/-- Semantic characterization of `twoGenRankSentence p`. -/
theorem realize_twoGenRankSentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ twoGenRankSentence p) ↔
      ∃ x y : G,
        (∃ S : Subgroup G, S.Normal ∧ (S : Set G) = frattiniTwoGenSet p x y) ∧
        (∀ g : G, ∃ a b : Fin p, (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ frattiniTwoGenSet p x y) ∧
        (∀ a₁ b₁ a₂ b₂ : Fin p,
          (x ^ a₁.1 * y ^ b₁.1)⁻¹ * (x ^ a₂.1 * y ^ b₂.1) ∈ frattiniTwoGenSet p x y →
            a₁ = a₂ ∧ b₁ = b₂) := by
  rw [twoGenRankSentence, realize_existsTwoParams_iff]
  exact exists₂_congr fun x y ↦ realize_twoGenBasisFormula_iff p x y

private theorem exists_normal_index_eq_prime_of_ne_top
    {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {K : Subgroup P} (hK : K ≠ ⊤) :
    ∃ M : Subgroup P, M.Normal ∧ K ≤ M ∧ M.index = p := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card P = n := ⟨Nat.card P, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    subst hn
    have hnt : Nontrivial P := by
      have hex : ∃ g : P, g ∉ K := by
        by_contra hall; push Not at hall; exact hK (eq_top_iff.mpr fun g _ ↦ hall g)
      obtain ⟨g, hg⟩ := hex
      exact ⟨⟨1, g, fun h1 ↦ hg (h1 ▸ K.one_mem)⟩⟩
    obtain ⟨z, hzC, hzp⟩ := hP.exists_mem_center_orderOf_eq_prime
    let Z : Subgroup P := Subgroup.zpowers z
    have hZcomm : ∀ w ∈ Z, ∀ a : P, w * a = a * w := by
      rintro w hw a
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      exact (Subgroup.mem_center_iff.mp ((Subgroup.center P).zpow_mem hzC k) a).symm
    have hZnorm : Z.Normal := ⟨fun a ha g ↦ by
      rw [← hZcomm a ha g, mul_inv_cancel_right]; exact ha⟩
    have hZcard : Nat.card Z = p := by rw [Nat.card_zpowers, hzp]
    by_cases hKZ : K ⊔ Z = ⊤
    · have hnotle : ¬ (Z ≤ K) := fun hle ↦ hK (by rwa [sup_of_le_left hle] at hKZ)
      have hdisj : K ⊓ Z = ⊥ := by
        have hdvd : Nat.card (K ⊓ Z : Subgroup P) ∣ Nat.card Z :=
          Subgroup.card_dvd_of_le inf_le_right
        rw [hZcard] at hdvd
        rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
        · exact Subgroup.card_eq_one.mp h1
        · exfalso
          have heq : (K ⊓ Z : Subgroup P) = Z :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          exact hnotle (heq ▸ inf_le_left)
      have hKnorm : K.Normal := by
        rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hKZ]
        refine sup_le Subgroup.le_normalizer fun w hw ↦ ?_
        rw [Subgroup.mem_normalizer_iff]
        intro a; constructor
        · intro ha; rw [hZcomm w hw a, mul_inv_cancel_right]; exact ha
        · intro ha; rwa [hZcomm w hw a, mul_inv_cancel_right] at ha
      let φ : Z → P ⧸ K := fun w ↦ (w.1 : P ⧸ K)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
        have hmem : w₁⁻¹ * w₂ ∈ K ⊓ Z :=
          ⟨QuotientGroup.eq.mp heq, Z.mul_mem (Z.inv_mem hw₁) hw₂⟩
        rw [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hmem
        exact Subtype.ext hmem
      have hφ_surj : Function.Surjective φ := by
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K u
        let H₀ : Subgroup P := (Z.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K)
        have htopH₀ : (⊤ : Subgroup P) ≤ H₀ := by
          rw [← hKZ]
          refine sup_le (fun k hk ↦ ?_) (fun w hw ↦ Subgroup.mem_map_of_mem _ hw)
          change (k : P ⧸ K) ∈ Z.map (QuotientGroup.mk' K)
          rw [(QuotientGroup.eq_one_iff k).mpr hk]
          exact (Z.map (QuotientGroup.mk' K)).one_mem
        obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.mp (htopH₀ (Subgroup.mem_top g))
        exact ⟨⟨w, hw⟩, hwq⟩
      refine ⟨K, hKnorm, le_rfl, ?_⟩
      rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩),
        hZcard]
    · let q := QuotientGroup.mk' Z
      have hP' : IsPGroup p (P ⧸ Z) := hP.to_quotient Z
      have hcard' : Nat.card (P ⧸ Z) < Nat.card P := by
        have hmul := Subgroup.card_mul_index Z
        rw [hZcard, Subgroup.index_eq_card] at hmul
        have hpos : 0 < Nat.card (P ⧸ Z) := Nat.card_pos
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        nlinarith
      have hK' : (K.map q) ≠ ⊤ := by
        intro htop; have hcomap : (K.map q).comap q = ⊤ := by rw [htop]; rfl
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap; exact hKZ hcomap
      obtain ⟨M', hM'norm, hKM', hM'idx⟩ := ih (Nat.card (P ⧸ Z)) hcard' hP' hK' rfl
      refine ⟨M'.comap q, hM'norm.comap q, Subgroup.map_le_iff_le_comap.mp hKM', ?_⟩
      exact (Subgroup.index_comap_of_surjective M' (QuotientGroup.mk'_surjective Z)).trans hM'idx

/-- **Forward direction for `twoGenBasisFormula`**: if `(x, y)` satisfies `twoGenBasisFormula p`
in a pro-`p` group `G`, then `{x, y}` topologically generates `G`. -/
theorem topologicalClosure_eq_top_of_realize_twoGenBasisFormula
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (h : let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) :
    (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ := by
  obtain ⟨⟨S, hSnorm, hScar⟩, hcov, _⟩ := (realize_twoGenBasisFormula_iff p x y).mp h
  let H : Subgroup G := (Subgroup.closure ({x, y} : Set G)).topologicalClosure
  have hHS : H ⊔ S = ⊤ := by
    rw [eq_top_iff]; intro g _; obtain ⟨a, b, hmem⟩ := hcov g
    have hxH : x ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
    have hyH : y ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
    have habH : x ^ a.1 * y ^ b.1 ∈ H := H.mul_mem (H.pow_mem hxH a.1) (H.pow_mem hyH b.1)
    have hsS : (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ S := by
      change (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ (S : Set G); rwa [hScar]
    have hg : g = (x ^ a.1 * y ^ b.1) * ((x ^ a.1 * y ^ b.1)⁻¹ * g) := by group
    rw [hg]; exact Subgroup.mul_mem_sup habH hsS
  by_contra hHne
  have heq := Subgroup.eq_iInf_sup_openNormalSubgroup H (Subgroup.isClosed_topologicalClosure _)
  have hexU : ∃ U : OpenNormalSubgroup G, H ⊔ U.toSubgroup ≠ ⊤ := by
    by_contra hall; push Not at hall
    have htop : H = ⊤ := by rw [heq, iInf_eq_top]; exact hall
    exact hHne htop
  obtain ⟨U, hHU⟩ := hexU
  let P := G ⧸ U.toSubgroup; let q : G →* P := QuotientGroup.mk' U.toSubgroup
  have hPfin : Finite P := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have hPp : IsPGroup p P := isProP_iff.mp hG U
  let K : Subgroup P := (H ⊔ U.toSubgroup).map q
  have hKne : K ≠ ⊤ := by
    intro htop; have hcomap : K.comap q = ⊤ := by rw [htop]; rfl
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_assoc, sup_idem] at hcomap
    exact hHU hcomap
  obtain ⟨M, hMnorm, hKM, hMidx⟩ :=
    @exists_normal_index_eq_prime_of_ne_top p _ P _ hPfin hPp K hKne
  let Mtilde : Subgroup G := M.comap q
  have hMtilde_norm : Mtilde.Normal := hMnorm.comap q
  have hHMtilde : H ≤ Mtilde := le_sup_left.trans (Subgroup.map_le_iff_le_comap.mp hKM)
  have hMtilde_idx : Mtilde.index = p :=
    (Subgroup.index_comap_of_surjective M (QuotientGroup.mk'_surjective U.toSubgroup)).trans hMidx
  have hSMtilde : S ≤ Mtilde := by
    intro w hw; change w ∈ (S : Set G) at hw; rw [hScar] at hw
    obtain ⟨z, n₁, n₂, rfl⟩ := hw
    have hcard_quot : Nat.card (G ⧸ Mtilde) = p := by rw [← Subgroup.index_eq_card, hMtilde_idx]
    have hfinM : Finite (G ⧸ Mtilde) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_quot]; exact (Fact.out : p.Prime).ne_zero)
    let ftM : Fintype (G ⧸ Mtilde) := @Fintype.ofFinite _ hfinM
    have hz_pow : z ^ p ∈ Mtilde := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard_quot,
        @Nat.card_eq_fintype_card _ ftM]
      exact @pow_card_eq_one _ _ ftM (z : G ⧸ Mtilde)
    have hxM : x ∈ Mtilde := hHMtilde (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simp)))
    have hyM : y ∈ Mtilde := hHMtilde (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simp)))
    have hc1 : commElem n₁ x ∈ Mtilde := by
      have hconj : n₁⁻¹ * x⁻¹ * n₁ ∈ Mtilde := by
        simpa [mul_assoc] using hMtilde_norm.conj_mem x⁻¹ (Mtilde.inv_mem hxM) n₁⁻¹
      simpa [commElem_def, mul_assoc] using Mtilde.mul_mem hconj hxM
    have hc2 : commElem n₂ y ∈ Mtilde := by
      have hconj : n₂⁻¹ * y⁻¹ * n₂ ∈ Mtilde := by
        simpa [mul_assoc] using hMtilde_norm.conj_mem y⁻¹ (Mtilde.inv_mem hyM) n₂⁻¹
      simpa [commElem_def, mul_assoc] using Mtilde.mul_mem hconj hyM
    exact Mtilde.mul_mem (Mtilde.mul_mem hz_pow hc1) hc2
  have htopM : (⊤ : Subgroup G) ≤ Mtilde := by rw [← hHS]; exact sup_le hHMtilde hSMtilde
  have hidx1 : Mtilde.index = 1 := Subgroup.index_eq_one.mpr (top_le_iff.mp htopM)
  exact (Fact.out : p.Prime).ne_one (hMtilde_idx.symm.trans hidx1)

/-- **Forward direction for `twoGenRankSentence`**: if a pro-`p` group `G` satisfies
`twoGenRankSentence p`, then `G` is topologically 2-generated (`d(G) ≤ 2`). -/
theorem exists_topologicalClosure_eq_top_of_realize_twoGenRankSentence
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G)
    (h : let _ := TauCeti.Group.structureOfGroup G; G ⊨ twoGenRankSentence p) :
    ∃ x y : G, (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ := by
  obtain ⟨x, y, hxy⟩ := (realize_existsTwoParams_iff (twoGenBasisFormula p)).mp
    (by simpa [twoGenRankSentence] using h)
  exact ⟨x, y, topologicalClosure_eq_top_of_realize_twoGenBasisFormula hG hxy⟩

/-- **Converse direction for `twoGenBasisFormula`**: if `G` is a pro-`p` group topologically
generated by `{x, y}` and `|G / Φ_p(G)| = p ^ 2`, then `(x, y)` satisfies
`twoGenBasisFormula p`. -/
theorem realize_twoGenBasisFormula_of_isProP_twoGen
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (hcard : Nat.card (G ⧸ TauCeti.proPFrattini p G) = p ^ 2) :
    let _ := TauCeti.Group.structureOfGroup G
    (twoGenBasisFormula p).Realize ![x, y] := by
  have hp : p.Prime := Fact.out
  let C : Subgroup G := commutator G
  have hC_coe : (C : Set G) = twoGenCommSet Set.univ x y := by
    have heq : C = ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := rfl
    rw [heq, ← Subgroup.coe_top]; exact twoGenCommSet_eq_commutator hG hgen ⊤ isClosed_univ
  let πC := QuotientGroup.mk' C
  have hCcomm : IsMulCommutative (G ⧸ C) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  let S₀ : Set G := {w | ∃ z : G, ∃ c ∈ C, w = z ^ p * c}
  have hS₀_sub : S₀ = frattiniTwoGenSet p x y := by
    ext w; simp only [S₀, Set.mem_ofPred_eq, frattiniTwoGenSet]
    constructor
    · rintro ⟨z, c, hc, rfl⟩; have hc' : c ∈ (C : Set G) := hc; rw [hC_coe] at hc'
      obtain ⟨n₁, _, n₂, _, rfl⟩ := hc'; exact ⟨z, n₁, n₂, by group⟩
    · rintro ⟨z, n₁, n₂, rfl⟩
      have hc' : commElem n₁ x * commElem n₂ y ∈ (C : Set G) := by
        rw [hC_coe]; exact ⟨n₁, trivial, n₂, trivial, rfl⟩
      exact ⟨z, commElem n₁ x * commElem n₂ y, hc', by group⟩
  let S : Subgroup G :=
    { carrier := S₀
      one_mem' := ⟨1, 1, C.one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨z₁, c₁, hc₁, rfl⟩ ⟨z₂, c₂, hc₂, rfl⟩
        refine ⟨z₁ * z₂, ?_⟩
        have hq : πC (z₁ ^ p * c₁ * (z₂ ^ p * c₂)) = πC ((z₁ * z₂) ^ p) := by
          have hc₁' : πC c₁ = 1 := (QuotientGroup.eq_one_iff c₁).mpr hc₁
          have hc₂' : πC c₂ = 1 := (QuotientGroup.eq_one_iff c₂).mpr hc₂
          simp only [map_mul, map_pow, hc₁', hc₂', mul_one,
            Commute.mul_pow (hCcomm.is_comm.comm (πC z₁) (πC z₂))]
        exact ⟨_, QuotientGroup.eq.mp hq.symm, by group⟩
      inv_mem' := by
        rintro a ⟨z, c, hc, rfl⟩
        refine ⟨z⁻¹, ?_⟩
        have hq : πC ((z ^ p * c)⁻¹) = πC ((z⁻¹) ^ p) := by
          have hc' : πC c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
          simp only [map_inv, map_mul, map_pow, hc', mul_one, inv_pow]
        exact ⟨_, QuotientGroup.eq.mp hq.symm, by group⟩ }
  have hS_norm : S.Normal := ⟨by
    rintro w ⟨z, c, hc, rfl⟩ g
    refine ⟨g * z * g⁻¹, g * c * g⁻¹, (Subgroup.commutator_normal ⊤ ⊤).conj_mem c hc g, ?_⟩
    simp only [conj_pow]; group⟩
  have hS_eq : S = Subgroup.closure (Set.range fun g : G ↦ g ^ p) ⊔ C := by
    apply le_antisymm
    · rintro w ⟨z, c, hc, rfl⟩; exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨z, rfl⟩) hc
    · refine sup_le (Subgroup.closure_le _ |>.mpr ?_) (fun c hc ↦ ⟨1, c, hc, by simp⟩)
      rintro _ ⟨g, rfl⟩; exact ⟨g, 1, C.one_mem, by simp⟩
  have hS_closed : IsClosed (S : Set G) := by
    have hcar : (S : Set G) = frattiniTwoGenSet p x y := hS₀_sub
    rw [hcar]
    have himg : frattiniTwoGenSet p x y =
        (fun t : G × G × G ↦ t.1 ^ p * commElem t.2.1 x * commElem t.2.2 y) '' Set.univ := by
      ext w; simp only [frattiniTwoGenSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ,
        true_and, Prod.exists]
      exact ⟨fun ⟨z, n₁, n₂, h⟩ ↦ ⟨z, n₁, n₂, h.symm⟩, fun ⟨z, n₁, n₂, h⟩ ↦ ⟨z, n₁, n₂, h.symm⟩⟩
    rw [himg]; refine isCompact_univ.image ?_ |>.isClosed; simp only [commElem_def]; fun_prop
  have hΦ_eq : proPFrattini p G = S := by
    rw [proPFrattini_eq_topologicalClosure hp, ← hS_eq]
    exact hS_closed.subgroup_topologicalClosure_eq
  let Φ := proPFrattini p G; let q := QuotientGroup.mk' Φ
  have hfinQ : Finite (G ⧸ Φ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  have hΦ_open : IsOpen (Φ : Set G) := by
    have hdisc : DiscreteTopology (G ⧸ Φ) := @Finite.instDiscreteTopology (G ⧸ Φ) _ _ hfinQ
    have h1 : IsOpen ({(1 : G ⧸ Φ)} : Set (G ⧸ Φ)) := @isOpen_discrete (G ⧸ Φ) _ hdisc _
    have hpre : (Φ : Set G) = q ⁻¹' {(1 : G ⧸ Φ)} := by ext g; simp [q, QuotientGroup.eq_one_iff]
    rw [hpre]; exact h1.preimage QuotientGroup.continuous_mk
  let f : Fin p × Fin p → G ⧸ Φ := fun ab ↦ q (x ^ ab.1.1 * y ^ ab.2.1)
  have hf_surj : Function.Surjective f := by
    have hcommQ : IsMulCommutative (G ⧸ Φ) := isMulCommutative_quotient_proPFrattini hp
    have hexpQ : ∀ u : G ⧸ Φ, u ^ p = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp exponent_quotient_proPFrattini_dvd
    let HR : Subgroup (G ⧸ Φ) :=
      { carrier := Set.range f
        one_mem' := ⟨(⟨0, hp.pos⟩, ⟨0, hp.pos⟩), by simp [f]⟩
        mul_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          refine ⟨(⟨(a₁.1 + a₂.1) % p, Nat.mod_lt _ hp.pos⟩,
            ⟨(b₁.1 + b₂.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
          have hpow_mod : ∀ (u : G ⧸ Φ) (k : ℕ), u ^ (k % p) = u ^ k := fun u k ↦ by
            conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hexpQ u, one_pow, one_mul]
          simp only [f, map_mul, map_pow, hpow_mod]; rw [pow_add, pow_add]; ac_rfl
        inv_mem' := by
          rintro _ ⟨⟨a, b⟩, rfl⟩
          refine ⟨(⟨(p - a.1) % p, Nat.mod_lt _ hp.pos⟩,
            ⟨(p - b.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
          have hpow_inv : ∀ (u : G ⧸ Φ) (k : Fin p), u ^ ((p - k.1) % p) = (u ^ k.1)⁻¹ := by
            intro u k
            have hmod : u ^ ((p - k.1) % p) = u ^ (p - k.1) := by
              conv_rhs => rw [← Nat.div_add_mod (p - k.1) p, pow_add, pow_mul, hexpQ u, one_pow,
                one_mul]
            rw [hmod, eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel k.isLt.le, hexpQ u]
          simp only [f, map_mul, map_pow, hpow_inv, mul_inv_rev]; ac_rfl }
    have hHR_top : HR = ⊤ := by
      have hcomap : HR.comap q = ⊤ := by
        rw [eq_top_iff, ← hgen]
        refine Subgroup.topologicalClosure_minimal _ (Subgroup.closure_le _ |>.mpr ?_) ?_
        · rintro g (hg | hg)
          · rw [hg]; change q x ∈ HR
            refine ⟨(⟨1 % p, Nat.mod_lt _ hp.pos⟩, ⟨0, hp.pos⟩), ?_⟩
            have hx1 : (q x) ^ (1 % p) = q x := by
              conv_rhs => rw [← pow_one (q x), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
                hexpQ (q x), one_pow, one_mul]
            simp [f, hx1]
          · rw [Set.mem_singleton_iff] at hg; rw [hg]; change q y ∈ HR
            refine ⟨(⟨0, hp.pos⟩, ⟨1 % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
            have hy1 : (q y) ^ (1 % p) = q y := by
              conv_rhs => rw [← pow_one (q y), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
                hexpQ (q y), one_pow, one_mul]
            simp [f, hy1]
        · refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun g hg ↦ ?_) hΦ_open)
          have hqg : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
          change q g ∈ HR; rw [hqg]; exact HR.one_mem
      rw [← Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Φ), ← hcomap,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Φ)]
    intro u
    have hu : u ∈ HR := by rw [hHR_top]; exact Subgroup.mem_top u
    exact hu
  let _ : Fintype (G ⧸ Φ) := @Fintype.ofFinite _ hfinQ
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]; refine ⟨hf_surj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard, sq]
  rw [realize_twoGenBasisFormula_iff]
  refine ⟨⟨S, hS_norm, hS₀_sub⟩, ?_, ?_⟩
  · intro g; obtain ⟨⟨a, b⟩, hab⟩ := hf_surj (q g); refine ⟨a, b, ?_⟩
    rw [← hS₀_sub]; change (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ (S : Set G)
    rw [← hΦ_eq]; exact QuotientGroup.eq.mp hab
  · intro a₁ b₁ a₂ b₂ hmem; rw [← hS₀_sub] at hmem
    change (x ^ a₁.1 * y ^ b₁.1)⁻¹ * (x ^ a₂.1 * y ^ b₂.1) ∈ (S : Set G) at hmem
    rw [← hΦ_eq] at hmem; exact Prod.mk.inj (hf_bij.1 (QuotientGroup.eq.mpr hmem))

/-- **Converse direction for `twoGenRankSentence`**: if `G` is a pro-`p` group topologically
generated by `{x, y}` and `|G / Φ_p(G)| = p ^ 2`, then `G ⊨ twoGenRankSentence p`. -/
theorem realize_twoGenRankSentence_of_isProP_twoGen
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (hcard : Nat.card (G ⧸ TauCeti.proPFrattini p G) = p ^ 2) :
    let _ := TauCeti.Group.structureOfGroup G
    G ⊨ twoGenRankSentence p := by
  rw [twoGenRankSentence, realize_existsTwoParams_iff]
  exact ⟨x, y, realize_twoGenBasisFormula_of_isProP_twoGen hG hgen hcard⟩

/-! ### 3. Section 2 First-Order Sentences (Axioms A3, A4, $\gamma$, B2–B5, C1–C3) -/

/-- Axiom A3 (`Z(G) ^ 2 ≠ 1`): `∃ z ∈ Z(G), z * z ≠ 1`. -/
def centerSqNeOneSentence : Language.group.Sentence :=
  BoundedFormula.ex
    (inCenterBound (bVar 0) ⊓ BoundedFormula.not ((bVar 0 * bVar 0) =' 1))

/-- Semantic characterization of `centerSqNeOneSentence`. -/
theorem realize_centerSqNeOneSentence_iff {G : Type*} [Group G] :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ centerSqNeOneSentence) ↔
      ∃ z ∈ Subgroup.center G, z * z ≠ 1 := by
  simp only [centerSqNeOneSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_inCenterBound,
    BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, TauCeti.Group.realize_one,
    Term.realize_var, Sum.elim_inr, Fin.snoc_zero]

/-- Axiom A4: for every generating pair `(x, y)` satisfying `twoGenBasisFormula p`, putting
`u = [y, x]` and `C = C_{G'}(u)`, every `a ∈ C \ Z(G)` satisfies `C_{G'}(a) = C`. -/
def axiomA4Sentence (p : ℕ) : Language.group.Sentence :=
  forallTwoParams (twoGenBasisFormula p ⟹ BoundedFormula.all
    (inTwoGenCommBound (bVar 0) ⟹
      ((gComm pY pX * bVar 0) =' (bVar 0 * gComm pY pX)) ⟹
      BoundedFormula.not (inCenterBound (bVar 0)) ⟹ BoundedFormula.all
        (inTwoGenCommBound (bVar ⟨1, by omega⟩) ⟹
          (((bVar ⟨0, by omega⟩ * bVar ⟨1, by omega⟩) ='
              (bVar ⟨1, by omega⟩ * bVar ⟨0, by omega⟩)) ⇔
            ((gComm pY pX * bVar ⟨1, by omega⟩) ='
              (bVar ⟨1, by omega⟩ * gComm pY pX))))))

/-- Semantic characterization of `axiomA4Sentence p`. -/
theorem realize_axiomA4Sentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomA4Sentence p) ↔
      ∀ x y : G,
        (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) →
        ∀ a ∈ twoGenCommSet Set.univ x y, commElem y x * a = a * commElem y x →
          a ∉ Subgroup.center G → ∀ c ∈ twoGenCommSet Set.univ x y,
            (a * c = c * a ↔ commElem y x * c = c * commElem y x) := by
  rw [axiomA4Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_inTwoGenCommBound,
    realize_inCenterBound, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul,
    realize_gComm, pX, pY, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.snoc_zero]
  refine ⟨fun h hbasis a ha hc hz d hd ↦ ?_, fun h hbasis a ha hc hz d hd ↦ ?_⟩ <;>
    simpa [commElem_def, Fin.snoc] using
      h hbasis a ha (by simpa [commElem_def, Fin.snoc] using hc) (by simpa [Fin.snoc] using hz)
        d (by simpa [Fin.snoc] using hd)

/-- Sentence `γ`: `∃ x y, Z(G) ⊆ [G, x][G, y]`. -/
def gammaSentence : Language.group.Sentence :=
  existsTwoParams (BoundedFormula.all (inCenterBound (bVar 0) ⟹ inTwoGenCommBound (bVar 0)))

/-- Semantic characterization of `gammaSentence`. -/
theorem realize_gammaSentence_iff {G : Type*} [Group G] :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ gammaSentence) ↔
      ∃ x y : G, ∀ z ∈ Subgroup.center G, z ∈ twoGenCommSet Set.univ x y := by
  rw [gammaSentence, realize_existsTwoParams_iff]
  refine exists₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_inCenterBound, realize_inTwoGenCommBound, Term.realize_var, Sum.elim_inr,
    Fin.snoc_zero]

/-- Axiom B2: for every pair `(x, y)` satisfying `twoGenBasisFormula p`, setting
`D* = [G, x][G, y]` and `M = Z(D*)`, we have `[D*, D*] ⊆ M`. -/
def axiomB2Sentence (p : ℕ) : Language.group.Sentence :=
  forallTwoParams (twoGenBasisFormula p ⟹ BoundedFormula.all (BoundedFormula.all
    (inTwoGenCommBound (bVar ⟨0, by omega⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by omega⟩) ⟹
      inMTwoGenBound (gComm (bVar ⟨0, by omega⟩) (bVar ⟨1, by omega⟩)))))

/-- Semantic characterization of `axiomB2Sentence p`. -/
theorem realize_axiomB2Sentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomB2Sentence p) ↔
      ∀ x y : G,
        (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) →
        ∀ d₁ ∈ twoGenCommSet Set.univ x y, ∀ d₂ ∈ twoGenCommSet Set.univ x y,
          commElem d₁ d₂ ∈ twoGenCommSet Set.univ x y ∧
            ∀ d ∈ twoGenCommSet Set.univ x y, d * commElem d₁ d₂ = commElem d₁ d₂ * d := by
  rw [axiomB2Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    realize_inTwoGenCommBound, realize_inMTwoGenBound, realize_gComm, Term.realize_var,
    Sum.elim_inr]
  refine ⟨fun h hbasis d₁ hd₁ d₂ hd₂ ↦ ?_, fun h hbasis d₁ hd₁ d₂ hd₂ ↦ ?_⟩ <;>
    simpa [commElem_def, Fin.snoc] using h hbasis d₁ d₂ (by simpa [Fin.snoc] using hd₁) hd₂

/-- Quotient translation of a sentence `φ` along `[M, x][M, y]` where `M = Z([G, x][G, y])`
coincides with `(G ⧸ N) ⊨ φ` whenever `N` is a normal subgroup equal to `[M, x][M, y]`. -/
theorem realize_quotientTwoGenMComm_iff {G : Type*} [Group G] (x y : G)
    (N : Subgroup G) [N.Normal]
    (hN : (N : Set G) = twoGenCommSet
      {m | m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}
      x y)
    (φ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G
     Formula.Realize (quotientBoundedFormula twoGenMCommFormula (φ.relabel Empty.elim)) ![x, y]) ↔
      (let _ := TauCeti.Group.structureOfGroup (G ⧸ N); (G ⧸ N) ⊨ φ) := by
  have hν : ∀ w : G, w ∈ N ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) (Fin 2 ⊕ Unit)
        twoGenMCommFormula (Sum.elim ![x, y] (fun _ : Unit ↦ w)) := fun w ↦ by
    rw [← SetLike.mem_coe, hN, ← realize_twoGenMCommFormula_iff x y w]
  have hq := realize_quotientBoundedFormula_iff N twoGenMCommFormula ![x, y] hν
    (φ.relabel Empty.elim) (@default (Fin 0 → G) Unique.instInhabited)
  rw [Formula.Realize, hq]
  dsimp only [Sentence.Realize, Formula.Realize]
  have hdef : (fun i : Fin 0 ↦ ((@default (Fin 0 → G) Unique.instInhabited i) : G ⧸ N)) =
      @default (Fin 0 → G ⧸ N) Unique.instInhabited := Subsingleton.elim _ _
  rw [hdef]
  have hrel := @Formula.realize_relabel Language.group (G ⧸ N)
    (TauCeti.Group.structureOfGroup (G ⧸ N))
    Empty (Fin 2) φ Empty.elim (fun a ↦ (![x, y] a : G ⧸ N))
  dsimp only [Formula.Realize] at hrel
  rw [hrel]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Axiom B3: for every generating pair `(x, y)` satisfying `twoGenBasisFormula p`, the quotient
`G / [M, x][M, y]` satisfies `φQ` (axiomatizing `F / [D₂, F]`). -/
def axiomB3Sentence (p : ℕ) (φQ : Language.group.Sentence) : Language.group.Sentence :=
  forallTwoParams (twoGenBasisFormula p ⟹
    quotientBoundedFormula twoGenMCommFormula (φQ.relabel Empty.elim))

/-- Semantic characterization of `axiomB3Sentence p φQ`. -/
theorem realize_axiomB3Sentence_iff {G : Type*} [Group G] (p : ℕ)
    (φQ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomB3Sentence p φQ) ↔
      ∀ x y : G,
        (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) →
        (let _ := TauCeti.Group.structureOfGroup G
         Formula.Realize
           (quotientBoundedFormula twoGenMCommFormula (φQ.relabel Empty.elim)) ![x, y]) := by
  rw [axiomB3Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_imp]

/-- Axiom B4: for every pair `(x, y)` satisfying `twoGenBasisFormula p`, the maps
`a ↦ [a, x]` and `a ↦ [a, y]` on `M = Z([G, x][G, y])` have trivial kernel. -/
def axiomB4Sentence (p : ℕ) : Language.group.Sentence :=
  forallTwoParams (twoGenBasisFormula p ⟹ BoundedFormula.all
    (inMTwoGenBound (bVar 0) ⟹
      ((gComm (bVar 0) pX =' 1) ⟹ (bVar 0 =' 1)) ⊓
        ((gComm (bVar 0) pY =' 1) ⟹ (bVar 0 =' 1))))

/-- Semantic characterization of `axiomB4Sentence p`. -/
theorem realize_axiomB4Sentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomB4Sentence p) ↔
      ∀ x y : G,
        (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) →
        ∀ a : G, (a ∈ twoGenCommSet Set.univ x y ∧
          ∀ d ∈ twoGenCommSet Set.univ x y, d * a = a * d) →
          (commElem a x = 1 → a = 1) ∧ (commElem a y = 1 → a = 1) := by
  rw [axiomB4Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    realize_inMTwoGenBound, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_gComm, TauCeti.Group.realize_one, pX, pY, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero]
  refine ⟨fun h hbasis a ha ↦ ?_, fun h hbasis a ha ↦ ?_⟩ <;>
    simpa [commElem_def] using h hbasis a ha

/-- Axiom B5: for every pair `(x, y)` satisfying `twoGenBasisFormula p`,
`[M, x] ∩ [M, y] = [M, x, y]`. -/
def axiomB5Sentence (p : ℕ) : Language.group.Sentence :=
  forallTwoParams (twoGenBasisFormula p ⟹ BoundedFormula.all
    (((BoundedFormula.ex (inMTwoGenBound (bVar ⟨1, by omega⟩) ⊓
        (bVar ⟨0, by omega⟩ =' gComm (bVar ⟨1, by omega⟩) pX))) ⊓
      (BoundedFormula.ex (inMTwoGenBound (bVar ⟨1, by omega⟩) ⊓
        (bVar ⟨0, by omega⟩ =' gComm (bVar ⟨1, by omega⟩) pY)))) ⇔
      BoundedFormula.ex (inMTwoGenBound (bVar ⟨1, by omega⟩) ⊓
        (bVar ⟨0, by omega⟩ =' gComm (gComm (bVar ⟨1, by omega⟩) pX) pY))))

/-- Semantic characterization of `axiomB5Sentence p`. -/
theorem realize_axiomB5Sentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomB5Sentence p) ↔
      ∀ x y : G,
        (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) →
        ∀ w : G,
          ((∃ a : G, (a ∈ twoGenCommSet Set.univ x y ∧
            ∀ d ∈ twoGenCommSet Set.univ x y, d * a = a * d) ∧ w = commElem a x) ∧
          (∃ b : G, (b ∈ twoGenCommSet Set.univ x y ∧
            ∀ d ∈ twoGenCommSet Set.univ x y, d * b = b * d) ∧ w = commElem b y)) ↔
          ∃ c : G, (c ∈ twoGenCommSet Set.univ x y ∧
            ∀ d ∈ twoGenCommSet Set.univ x y, d * c = c * d) ∧
            w = commElem (commElem c x) y := by
  rw [axiomB5Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_inMTwoGenBound, BoundedFormula.realize_bdEqual, realize_gComm, pX, pY,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h hbasis w ↦ ?_, fun h hbasis w ↦ ?_⟩ <;>
  · constructor
    · rintro ⟨⟨a, haM, hwa⟩, ⟨b, hbM, hwb⟩⟩
      obtain ⟨c, hcM, hwc⟩ := (h hbasis w).mp
        ⟨⟨a, by simpa [Fin.snoc] using haM, by simpa [commElem_def, Fin.snoc] using hwa⟩,
         ⟨b, by simpa [Fin.snoc] using hbM, by simpa [commElem_def, Fin.snoc] using hwb⟩⟩
      exact ⟨c, by simpa [Fin.snoc] using hcM, by simpa [commElem_def, Fin.snoc] using hwc⟩
    · rintro ⟨c, hcM, hwc⟩
      obtain ⟨⟨a, haM, hwa⟩, ⟨b, hbM, hwb⟩⟩ := (h hbasis w).mpr
        ⟨c, by simpa [Fin.snoc] using hcM, by simpa [commElem_def, Fin.snoc] using hwc⟩
      exact ⟨⟨a, by simpa [Fin.snoc] using haM, by simpa [commElem_def, Fin.snoc] using hwa⟩,
        ⟨b, by simpa [Fin.snoc] using hbM, by simpa [commElem_def, Fin.snoc] using hwb⟩⟩

/-- Formula in `(x, y)` expressing that `[G, x][G, y]` contains every product of `3` commutators. -/
def axiomC1Formula : Language.group.Formula (Fin 2) :=
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
    (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      (inTwoGenCommBound
        (gComm (bVar ⟨0, by omega⟩) (bVar ⟨1, by omega⟩) *
          gComm (bVar ⟨2, by omega⟩) (bVar ⟨3, by omega⟩) *
          gComm (bVar ⟨4, by omega⟩) (bVar ⟨5, by omega⟩))))))))

/-- Axiom C1: there exist `x, y` such that `[G, x][G, y]` contains every product of `3`
commutators. -/
def axiomC1Sentence : Language.group.Sentence :=
  existsTwoParams axiomC1Formula

/-- Semantic characterization of `axiomC1Sentence`. -/
theorem realize_axiomC1Sentence_iff {G : Type*} [Group G] :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomC1Sentence) ↔
      ∃ x y : G, ∀ a₁ b₁ a₂ b₂ a₃ b₃ : G,
        commElem a₁ b₁ * commElem a₂ b₂ * commElem a₃ b₃ ∈ twoGenCommSet Set.univ x y := by
  rw [axiomC1Sentence, realize_existsTwoParams_iff]
  refine exists₂_congr fun x y ↦ ?_; dsimp only
  simp only [axiomC1Formula, Formula.Realize, BoundedFormula.realize_all,
    realize_inTwoGenCommBound, TauCeti.Group.realize_mul, realize_gComm, Term.realize_var,
    Sum.elim_inr]
  refine ⟨fun h a₁ b₁ a₂ b₂ a₃ b₃ ↦ ?_, fun h a₁ b₁ a₂ b₂ a₃ b₃ ↦ ?_⟩ <;>
    simpa [commElem_def, Fin.snoc] using h a₁ b₁ a₂ b₂ a₃ b₃

/-- Bounded formula asserting that `g` centralizes `M = Z([G, x][G, y])`. -/
def centralizesMBound {l : ℕ}
    (g : Language.group.Term (Fin 2 ⊕ Fin l)) : Language.group.BoundedFormula (Fin 2) l :=
  let g' := g.relabel (Sum.map id Fin.castSucc)
  BoundedFormula.all (inMTwoGenBound (bVar (Fin.last l)) ⟹
    ((g'⁻¹ * bVar (Fin.last l) * g') =' bVar (Fin.last l)))

theorem realize_centralizesMBound {G : Type*} [Group G] {l : ℕ}
    (g : Language.group.Term (Fin 2 ⊕ Fin l)) (x y : G) (xs : Fin l → G) :
    (let _ := TauCeti.Group.structureOfGroup G; (centralizesMBound g).Realize ![x, y] xs) ↔
      ∀ m : G,
        (m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d) →
        (g.realize (Sum.elim ![x, y] xs))⁻¹ * m * g.realize (Sum.elim ![x, y] xs) = m := by
  simp only [centralizesMBound, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_inMTwoGenBound, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul,
    TauCeti.Group.realize_inv, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Term.realize_relabel]
  have hlift : ∀ m : G,
      g.realize ((Sum.elim ![x, y] (Fin.snoc xs m)) ∘ Sum.map id Fin.castSucc) =
        g.realize (Sum.elim ![x, y] xs) := by
    intro m; congr 1; funext w; rcases w with i | j <;> simp [Fin.snoc_castSucc]
  simp only [hlift]

/-- Quotient translation of `twoGenBasisFormula p` on `G / M` for `(x₀ M, y₀ M)` where
`M = Z([G, x][G, y])`. -/
theorem realize_quotientTwoGenBasis_iff {G : Type*} [Group G] (p : ℕ) (x y x₀ y₀ : G)
    (M : Subgroup G) [M.Normal]
    (hM : (M : Set G) = {m | m ∈ twoGenCommSet Set.univ x y ∧
      ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}) :
    (let _ := TauCeti.Group.structureOfGroup G
     Formula.Realize (quotientBoundedFormula (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
       ((twoGenBasisFormula p).relabel Sum.inr)) (Sum.elim ![x, y] ![x₀, y₀])) ↔
      (let _ := TauCeti.Group.structureOfGroup (G ⧸ M)
       (twoGenBasisFormula p).Realize ![(x₀ : G ⧸ M), (y₀ : G ⧸ M)]) := by
  have hν : ∀ w : G, w ∈ M ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) ((Fin 2 ⊕ Fin 2) ⊕ Unit)
        (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
        (Sum.elim (Sum.elim ![x, y] ![x₀, y₀]) (fun _ : Unit ↦ w)) := fun w ↦ by
    let _ := TauCeti.Group.structureOfGroup G
    rw [← SetLike.mem_coe, hM, Formula.realize_relabel]
    have hcomp :
        Sum.elim (Sum.elim ![x, y] ![x₀, y₀]) (fun _ : Unit ↦ w) ∘ Sum.map Sum.inl id =
          Sum.elim ![x, y] (fun _ : Unit ↦ w) := by
      funext z; rcases z with i | u <;> rfl
    rw [hcomp, realize_inMTwoGenFormula_iff]; rfl
  have hq := realize_quotientBoundedFormula_iff M (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
    (Sum.elim ![x, y] ![x₀, y₀]) hν ((twoGenBasisFormula p).relabel Sum.inr)
    (@default (Fin 0 → G) Unique.instInhabited)
  rw [Formula.Realize, hq]
  dsimp only [Formula.Realize]
  have hdef : (fun i : Fin 0 ↦ ((@default (Fin 0 → G) Unique.instInhabited i) : G ⧸ M)) =
      @default (Fin 0 → G ⧸ M) Unique.instInhabited := Subsingleton.elim _ _
  rw [hdef]
  have hrel := @Formula.realize_relabel Language.group (G ⧸ M)
    (TauCeti.Group.structureOfGroup (G ⧸ M)) (Fin 2) (Fin 2 ⊕ Fin 2) (twoGenBasisFormula p)
    Sum.inr (fun a ↦ QuotientGroup.mk (s := M) (Sum.elim ![x, y] ![x₀, y₀] a))
  dsimp only [Formula.Realize] at hrel
  rw [hrel]
  have hvec : (fun a ↦ QuotientGroup.mk (s := M) (Sum.elim ![x, y] ![x₀, y₀] a)) ∘ Sum.inr =
      ![(x₀ : G ⧸ M), (y₀ : G ⧸ M)] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]

/-- Part (1) of Axiom C2 in free variables `(x, y)`: there exist `(x₀, y₀)` realizing
`twoGenBasisFormula p` modulo `M = Z([G, x][G, y])` such that `M ≠ M^p [M, x₀][M, y₀]`. -/
def axiomC2Part1Formula (p : ℕ) : Language.group.Formula (Fin 2) :=
  existsTwoParamsInr
    (quotientBoundedFormula (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
      ((twoGenBasisFormula p).relabel Sum.inr) ⊓
      BoundedFormula.ex
        (substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id)) (bVar 0) ⊓
          BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
            (substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
                (bVar ⟨1, by omega⟩) ⟹
              substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
                (bVar ⟨2, by omega⟩) ⟹
              substParamInBound (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
                (bVar ⟨3, by omega⟩) ⟹
              BoundedFormula.not (bVar ⟨0, by omega⟩ ='
                (gPow (bVar ⟨1, by omega⟩) p *
                  gComm (bVar ⟨2, by omega⟩) (Term.var (Sum.inl (Sum.inr 0))) *
                  gComm (bVar ⟨3, by omega⟩) (Term.var (Sum.inl (Sum.inr 1))))))))))

theorem realize_axiomC2Part1Formula_iff {G : Type*} [Group G] (p : ℕ) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G; (axiomC2Part1Formula p).Realize ![x, y]) ↔
      ∃ x₀ y₀ : G,
        (let _ := TauCeti.Group.structureOfGroup G
         Formula.Realize (quotientBoundedFormula (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
           ((twoGenBasisFormula p).relabel Sum.inr)) (Sum.elim ![x, y] ![x₀, y₀])) ∧
        let M : Set G :=
          {m | m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}
        ∃ m ∈ M, ∀ a ∈ M, ∀ b₁ ∈ M, ∀ b₂ ∈ M,
          m ≠ a ^ p * commElem b₁ x₀ * commElem b₂ y₀ := by
  rw [axiomC2Part1Formula, realize_existsTwoParamsInr_iff]
  refine exists₂_congr fun x₀ y₀ ↦ ?_; dsimp only
  simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_substParamInBound, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul,
    realize_gPow, realize_gComm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
  have hcomp : ∀ w : G,
      Sum.elim (Sum.elim ![x, y] ![x₀, y₀]) (fun _ : Unit ↦ w) ∘ Sum.map Sum.inl id =
        Sum.elim ![x, y] (fun _ : Unit ↦ w) := by
    intro w; funext z; rcases z with i | u <;> rfl
  have hm_iff (w : G) :
      ((inMTwoGenFormula.relabel (Sum.map Sum.inl id)).Realize
        (Sum.elim (Sum.elim ![x, y] ![x₀, y₀]) (fun _ : Unit ↦ w))) ↔
      (w ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * w = w * d) := by
    rw [Formula.realize_relabel, hcomp w]
    exact realize_inMTwoGenFormula_iff x y w
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨m, hm, hall⟩
    refine ⟨m, (hm_iff m).mp (by simpa [Formula.Realize, Fin.snoc] using hm),
      fun a ha b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    simpa [commElem_def, Fin.snoc] using hall a b₁ b₂
      (by simpa [Formula.Realize, Fin.snoc] using (hm_iff a).mpr ha)
      (by simpa [Formula.Realize, Fin.snoc] using (hm_iff b₁).mpr hb₁)
      (by simpa [Formula.Realize, Fin.snoc] using (hm_iff b₂).mpr hb₂)
  · rintro ⟨m, hm, hall⟩
    refine ⟨m, by simpa [Formula.Realize, Fin.snoc] using (hm_iff m).mpr hm,
      fun a b₁ b₂ ha hb₁ hb₂ ↦ ?_⟩
    simpa [commElem_def, Fin.snoc] using hall a
      ((hm_iff a).mp (by simpa [Formula.Realize, Fin.snoc] using ha))
      b₁ ((hm_iff b₁).mp (by simpa [Formula.Realize, Fin.snoc] using hb₁))
      b₂ ((hm_iff b₂).mp (by simpa [Formula.Realize, Fin.snoc] using hb₂))

/-- Axiom C2: for any `(x, y)` satisfying C1, setting `D* = [G, x][G, y]`, `M = Z(D*)`, and
`C = C_G(M)`:
1. `∃ x₀ y₀` realizing `twoGenBasisFormula p` on `G / M` such that
   `∃ m ∈ M, ∀ a b₁ b₂ ∈ M, m ≠ a ^ p * [b₁, x₀] * [b₂, y₀]`,
2. `∀ m ∈ M, (∀ g ∉ C, ∃ b ∈ M, m = [b, g]) → m = 1`, and
3. `∀ m ∈ M, m ≠ 1 → ∀ g, g⁻¹ * m * g = m → g ∈ C`. -/
def axiomC2Sentence (p : ℕ) : Language.group.Sentence :=
  forallTwoParams (axiomC1Formula ⟹
    axiomC2Part1Formula p ⊓
    BoundedFormula.all (inMTwoGenBound (bVar 0) ⟹
      (BoundedFormula.all (BoundedFormula.not (centralizesMBound (bVar ⟨1, by omega⟩)) ⟹
        BoundedFormula.ex (inMTwoGenBound (bVar ⟨2, by omega⟩) ⊓
          (bVar ⟨0, by omega⟩ =' gComm (bVar ⟨2, by omega⟩) (bVar ⟨1, by omega⟩))))) ⟹
      (bVar 0 =' 1)) ⊓
    BoundedFormula.all (inMTwoGenBound (bVar 0) ⟹ BoundedFormula.not (bVar 0 =' 1) ⟹
      BoundedFormula.all
        ((((bVar ⟨1, by omega⟩)⁻¹ * bVar ⟨0, by omega⟩ * bVar ⟨1, by omega⟩) ='
            bVar ⟨0, by omega⟩) ⟹ centralizesMBound (bVar ⟨1, by omega⟩))))

/-- Semantic characterization of `axiomC2Sentence p`. -/
theorem realize_axiomC2Sentence_iff {G : Type*} [Group G] (p : ℕ) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomC2Sentence p) ↔
      ∀ x y : G,
        (∀ a₁ b₁ a₂ b₂ a₃ b₃ : G,
          commElem a₁ b₁ * commElem a₂ b₂ * commElem a₃ b₃ ∈ twoGenCommSet Set.univ x y) →
        let M : Set G :=
          {m | m ∈ twoGenCommSet Set.univ x y ∧ ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d}
        (∃ x₀ y₀ : G,
          (let _ := TauCeti.Group.structureOfGroup G
           Formula.Realize (quotientBoundedFormula (inMTwoGenFormula.relabel (Sum.map Sum.inl id))
             ((twoGenBasisFormula p).relabel Sum.inr)) (Sum.elim ![x, y] ![x₀, y₀])) ∧
          ∃ m ∈ M, ∀ a ∈ M, ∀ b₁ ∈ M, ∀ b₂ ∈ M,
            m ≠ a ^ p * commElem b₁ x₀ * commElem b₂ y₀) ∧
        (∀ m ∈ M, (∀ g : G, ¬ (∀ a ∈ M, g⁻¹ * a * g = a) → ∃ b ∈ M, m = commElem b g) → m = 1) ∧
        (∀ m ∈ M, m ≠ 1 → ∀ g : G, g⁻¹ * m * g = m → ∀ a ∈ M, g⁻¹ * a * g = a) := by
  rw [axiomC2Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  have hp1 := realize_axiomC2Part1Formula_iff (G := G) p x y
  dsimp only [Formula.Realize] at hp1
  simp only [axiomC1Formula, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, realize_inTwoGenCommBound, realize_inMTwoGenBound,
    realize_centralizesMBound, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul,
    TauCeti.Group.realize_inv, realize_gComm, TauCeti.Group.realize_one, Term.realize_var,
    Sum.elim_inr, Fin.snoc_zero, Set.mem_ofPred_eq]
  refine ⟨fun h hc1 ↦ ?_, fun h hc1 ↦ ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h fun a₁ b₁ a₂ b₂ a₃ b₃ ↦ by
      simpa [commElem_def, Fin.snoc] using hc1 a₁ b₁ a₂ b₂ a₃ b₃
    refine ⟨hp1.mp h1, fun m hm hcov ↦ h2 m hm fun g hg ↦ ?_, fun m hm hm1 g hgm a ha ↦ ?_⟩
    · obtain ⟨b, hb, hmb⟩ := hcov g (by simpa [Fin.snoc] using hg)
      exact ⟨b, by simpa [Fin.snoc] using hb, by simpa [commElem_def, Fin.snoc] using hmb⟩
    · simpa [Fin.snoc] using h3 m hm hm1 g (by simpa [Fin.snoc] using hgm) a ha
  · obtain ⟨h1, h2, h3⟩ := h fun a₁ b₁ a₂ b₂ a₃ b₃ ↦ by
      simpa [commElem_def, Fin.snoc] using hc1 a₁ b₁ a₂ b₂ a₃ b₃
    refine ⟨⟨hp1.mpr h1, fun m hm hcov ↦ h2 m hm fun g hg ↦ ?_⟩, fun m hm hm1 g hgm a ha ↦ ?_⟩
    · obtain ⟨b, hb, hmb⟩ := hcov g (by simpa [Fin.snoc] using hg)
      exact ⟨b, by simpa [Fin.snoc] using hb, by simpa [commElem_def, Fin.snoc] using hmb⟩
    · simpa [Fin.snoc] using h3 m hm hm1 g (by simpa [Fin.snoc] using hgm) a ha

/-- Quotient translation of a sentence `φ` along `inMTwoGenFormula` coincides with
`(G ⧸ M) ⊨ φ` whenever `M` is a normal subgroup equal to `Z([G, x][G, y])`. -/
theorem realize_quotientInMTwoGen_iff {G : Type*} [Group G] (x y : G)
    (M : Subgroup G) [M.Normal]
    (hM : (M : Set G) = {m | m ∈ twoGenCommSet Set.univ x y ∧
      ∀ d ∈ twoGenCommSet Set.univ x y, d * m = m * d})
    (φ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G
     Formula.Realize (quotientBoundedFormula inMTwoGenFormula (φ.relabel Empty.elim)) ![x, y]) ↔
      (let _ := TauCeti.Group.structureOfGroup (G ⧸ M); (G ⧸ M) ⊨ φ) := by
  have hν : ∀ w : G, w ∈ M ↔
      @Formula.Realize Language.group G (TauCeti.Group.structureOfGroup G) (Fin 2 ⊕ Unit)
        inMTwoGenFormula (Sum.elim ![x, y] (fun _ : Unit ↦ w)) := fun w ↦ by
    rw [← SetLike.mem_coe, hM]
    exact (realize_inMTwoGenFormula_iff x y w).symm
  have hq := realize_quotientBoundedFormula_iff M inMTwoGenFormula ![x, y] hν
    (φ.relabel Empty.elim) (@default (Fin 0 → G) Unique.instInhabited)
  rw [Formula.Realize, hq]
  dsimp only [Sentence.Realize, Formula.Realize]
  have hdef : (fun i : Fin 0 ↦ ((@default (Fin 0 → G) Unique.instInhabited i) : G ⧸ M)) =
      @default (Fin 0 → G ⧸ M) Unique.instInhabited := Subsingleton.elim _ _
  rw [hdef]
  have hrel := @Formula.realize_relabel Language.group (G ⧸ M)
    (TauCeti.Group.structureOfGroup (G ⧸ M))
    Empty (Fin 2) φ Empty.elim (fun a ↦ (![x, y] a : G ⧸ M))
  dsimp only [Formula.Realize] at hrel
  rw [hrel]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Axiom C3: for any `(x, y)` satisfying C1, `G / Z([G, x][G, y])` satisfies `φM`
(axiomatizing `F / D₂`). -/
def axiomC3Sentence (φM : Language.group.Sentence) : Language.group.Sentence :=
  forallTwoParams (axiomC1Formula ⟹
    quotientBoundedFormula inMTwoGenFormula (φM.relabel Empty.elim))

/-- Semantic characterization of `axiomC3Sentence φM`. -/
theorem realize_axiomC3Sentence_iff {G : Type*} [Group G] (φM : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ axiomC3Sentence φM) ↔
      ∀ x y : G,
        (∀ a₁ b₁ a₂ b₂ a₃ b₃ : G,
          commElem a₁ b₁ * commElem a₂ b₂ * commElem a₃ b₃ ∈ twoGenCommSet Set.univ x y) →
        (let _ := TauCeti.Group.structureOfGroup G
         Formula.Realize
           (quotientBoundedFormula inMTwoGenFormula (φM.relabel Empty.elim)) ![x, y]) := by
  rw [axiomC3Sentence, realize_forallTwoParams_iff]
  refine forall₂_congr fun x y ↦ ?_; dsimp only
  simp only [axiomC1Formula, Formula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_all, realize_inTwoGenCommBound, TauCeti.Group.realize_mul,
    realize_gComm, Term.realize_var, Sum.elim_inr]
  refine ⟨fun h hc1 ↦ h fun a₁ b₁ a₂ b₂ a₃ b₃ ↦ ?_,
    fun h hc1 ↦ h fun a₁ b₁ a₂ b₂ a₃ b₃ ↦ ?_⟩ <;>
    simpa [commElem_def, Fin.snoc] using hc1 a₁ b₁ a₂ b₂ a₃ b₃

/-- Quotient-by-center sentence translation `φ^{/Z(G)}`. -/
def quotientCenterSentence (φ : Language.group.Sentence) : Language.group.Sentence :=
  quotientSentence centerFormula φ

/-- Sentence `φ` holds in `G ⧸ Z(G)` if and only if `quotientCenterSentence φ` holds in `G`. -/
theorem realize_quotientCenterSentence_iff {G : Type*} [Group G]
    (φ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ quotientCenterSentence φ) ↔
      (let _ := TauCeti.Group.structureOfGroup (G ⧸ Subgroup.center G)
       (G ⧸ Subgroup.center G) ⊨ φ) :=
  realize_quotientSentence_iff (Subgroup.center G) centerFormula
    (fun x ↦ (realize_centerFormula_iff x).symm) φ

end Formulas

end Papers.arxiv_2505_04816
