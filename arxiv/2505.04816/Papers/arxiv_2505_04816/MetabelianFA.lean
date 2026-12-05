module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.FirstOrderSentences

/-!
# First-Order Sentence Characterizing the Free 2-Generator Metabelian Pro-$p$ Group

This module constructs the first-order group-language sentence `metabelianFASentence p`
characterizing the free 2-generator metabelian pro-$p$ group $F/D_2$ (`FreeMetabelianProP p`)
among all profinite groups (**Theorem `\ref{meta}`**, `[M]`, Th. 1, cited in `main.tex`
lines 174–176) and proves its semantic equivalence `realize_metabelianFASentence_iff`.

## Main declarations

* `Papers.arxiv_2505_04816.indepModTwoGenCommFormula`,
  `Papers.arxiv_2505_04816.cyclicModFrattiniTwoGenFormula`: helper formulas for coset
  independence modulo $G^p A$ and cyclic generation of $A / A^p [A, x][A, y]$.
* `Papers.arxiv_2505_04816.metabelianSubgroupFormula`,
  `Papers.arxiv_2505_04816.metabelianModuleFormula`,
  `Papers.arxiv_2505_04816.metabelianFAFormula`,
  `Papers.arxiv_2505_04816.metabelianFASentence`: first-order axiomatization of $F/D_2$.
* `Papers.arxiv_2505_04816.realize_metabelianFASentence_iff`: semantic characterization of
  `G ⊨ metabelianFASentence p`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Section 2 `\ref{meta}`,
  lines 174–176, 247–255, 329, 399–403): finite axiomatizability of $F/D_2$ in the class of all
  profinite groups.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti
open scoped commutatorElement

namespace Papers.arxiv_2505_04816

section MetabelianSentence

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Formula in `(x, y)` asserting that `x ^ a * y ^ b * g ^ p ∉ [G, x][G, y]` for all
`(a, b) ≠ (0, 0)` in `Fin p × Fin p` and all `g`. -/
def indepModTwoGenCommFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  (List.product (List.finRange p) (List.finRange p)).foldr
    (fun ab acc ↦
      if ab = (⟨0, Nat.zero_lt_of_lt ab.1.isLt⟩, ⟨0, Nat.zero_lt_of_lt ab.1.isLt⟩) then acc
      else BoundedFormula.all
        (BoundedFormula.not
          (inTwoGenCommBound (cosetRepTerm p ab * gPow (bVar 0) p))) ⊓ acc)
    (⊤ : Language.group.Formula (Fin 2))

theorem realize_indepModTwoGenCommFormula_iff {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (indepModTwoGenCommFormula p).Realize ![x, y]) ↔
      ∀ (a b : Fin p) (g : G), x ^ a.1 * y ^ b.1 * g ^ p ∈ twoGenCommSet Set.univ x y →
        a = ⟨0, (Fact.out : p.Prime).pos⟩ ∧ b = ⟨0, (Fact.out : p.Prime).pos⟩ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  suffices h : ∀ L : List (Fin p × Fin p),
      (L.foldr
        (fun ab acc ↦
          if ab = (⟨0, Nat.zero_lt_of_lt ab.1.isLt⟩, ⟨0, Nat.zero_lt_of_lt ab.1.isLt⟩) then acc
          else BoundedFormula.all
            (BoundedFormula.not
              (inTwoGenCommBound (cosetRepTerm p ab * gPow (bVar 0) p))) ⊓ acc)
        (⊤ : Language.group.Formula (Fin 2))).Realize ![x, y] default ↔
      ∀ ab ∈ L, ∀ g : G, x ^ ab.1.1 * y ^ ab.2.1 * g ^ p ∈ twoGenCommSet Set.univ x y →
        ab = (⟨0, hp⟩, ⟨0, hp⟩) by
    rw [indepModTwoGenCommFormula, Formula.Realize, h]
    refine ⟨fun hall a b g hm ↦ Prod.mk.inj (hall (a, b) (by simp [List.mem_finRange]) g hm), ?_⟩
    rintro hall ⟨a, b⟩ _ g hm; obtain ⟨rfl, rfl⟩ := hall a b g hm; rfl
  intro L
  induction L with
  | nil => simp
  | cons ab tl ih =>
    rw [List.foldr_cons]; simp only [List.mem_cons, forall_eq_or_imp]
    split_ifs with heq
    · simp only [ih, heq, implies_true, true_and]
    · rw [BoundedFormula.realize_inf, BoundedFormula.realize_all, ih]
      have hrep : ∀ g : G,
          (cosetRepTerm p ab).realize (Sum.elim ![x, y] (fun _ : Fin 1 ↦ g)) =
            x ^ ab.1.1 * y ^ ab.2.1 := fun _ ↦ realize_cosetRepTerm p ab x y _
      simp only [BoundedFormula.realize_not, realize_inTwoGenCommBound, TauCeti.Group.realize_mul,
        realize_gPow, Term.realize_var, Sum.elim_inr, Fin.snoc_zero, hrep]
      exact and_congr_left fun _ ↦
        ⟨fun hn g h ↦ absurd h (hn g), fun h g h' ↦ absurd (h g h') heq⟩

/-- Formula in `(x, y)` asserting that `A = [G, x][G, y]` satisfies
`A = ⟨u⟩ A ^ p [A, x][A, y]` with `u = [y, x]`. -/
def cyclicModFrattiniTwoGenFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹
    (List.finRange p).foldr
      (fun k acc ↦ BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
        (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⊓ inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
          inTwoGenCommBound (bVar ⟨3, by decide⟩) ⊓
          (bVar ⟨0, by decide⟩ ='
            (gPow (gComm pY pX) k.1 * gPow (bVar ⟨1, by decide⟩) p *
              gComm (bVar ⟨2, by decide⟩) pX * gComm (bVar ⟨3, by decide⟩) pY))))) ⊔ acc)
      (⊥ : Language.group.BoundedFormula (Fin 2) 1))

theorem realize_cyclicModFrattiniTwoGenFormula_iff {G : Type*} [Group G] (p : ℕ) (x y : G) :
    (let _ := TauCeti.Group.structureOfGroup G
     (cyclicModFrattiniTwoGenFormula p).Realize ![x, y]) ↔
      ∀ a ∈ twoGenCommSet Set.univ x y, ∃ (k : Fin p),
        ∃ z ∈ twoGenCommSet Set.univ x y, ∃ b₁ ∈ twoGenCommSet Set.univ x y,
          ∃ b₂ ∈ twoGenCommSet Set.univ x y,
            a = commElem y x ^ k.1 * z ^ p * commElem b₁ x * commElem b₂ y := by
  suffices h : ∀ (L : List (Fin p)) (a : G),
      (L.foldr
        (fun k acc ↦ BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
          (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⊓ inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
            inTwoGenCommBound (bVar ⟨3, by decide⟩) ⊓
            (bVar ⟨0, by decide⟩ ='
              (gPow (gComm pY pX) k.1 * gPow (bVar ⟨1, by decide⟩) p *
                gComm (bVar ⟨2, by decide⟩) pX * gComm (bVar ⟨3, by decide⟩) pY))))) ⊔ acc)
        (⊥ : Language.group.BoundedFormula (Fin 2) 1)).Realize ![x, y] (fun _ ↦ a) ↔
      ∃ k ∈ L, ∃ z ∈ twoGenCommSet Set.univ x y, ∃ b₁ ∈ twoGenCommSet Set.univ x y,
        ∃ b₂ ∈ twoGenCommSet Set.univ x y,
          a = commElem y x ^ k.1 * z ^ p * commElem b₁ x * commElem b₂ y by
    simp only [cyclicModFrattiniTwoGenFormula, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, realize_inTwoGenCommBound, Term.realize_var, Sum.elim_inr,
      Fin.snoc_zero]
    refine forall₂_congr fun a ha ↦ ?_
    exact (h (List.finRange p) a).trans (by simp [List.mem_finRange])
  intro L a
  induction L with
  | nil => simp
  | cons k tl ih =>
    rw [List.foldr_cons, BoundedFormula.realize_sup, ih]
    have hx : ∀ {m : ℕ} (ys : Fin m → G), pX.realize (Sum.elim ![x, y] ys) = x := fun _ ↦ rfl
    have hy : ∀ {m : ℕ} (ys : Fin m → G), pY.realize (Sum.elim ![x, y] ys) = y := fun _ ↦ rfl
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_inTwoGenCommBound,
      BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul, realize_gPow, realize_gComm,
      Term.realize_var, Sum.elim_inr, hx, hy, List.mem_cons, exists_eq_or_imp]
    refine or_congr_left ?_
    constructor
    · rintro ⟨z, b₁, b₂, ⟨⟨hz, hb₁⟩, hb₂⟩, heq⟩
      exact ⟨z, by simpa [Fin.snoc] using hz, b₁, by simpa [Fin.snoc] using hb₁,
        b₂, by simpa [Fin.snoc] using hb₂, by simpa [commElem_def, Fin.snoc] using heq⟩
    · rintro ⟨z, hz, b₁, hb₁, b₂, hb₂, heq⟩
      exact ⟨z, b₁, b₂, ⟨⟨by simpa [Fin.snoc] using hz, by simpa [Fin.snoc] using hb₁⟩,
        by simpa [Fin.snoc] using hb₂⟩, by simpa [commElem_def, Fin.snoc] using heq⟩

/-- First-order formula in `(x, y)` asserting that `A = [G, x][G, y]` is a normal abelian
`p`-torsion-free subgroup containing `u = [y, x]` and all commutators `[g₁, g₂]`, with `G/A`
`p`-torsion-free and `{x ^ a * y ^ b}` forming a complete irredundant coset system mod `G ^ p A`. -/
def metabelianSubgroupFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  inTwoGenCommBound (1 : Language.group.Term (Fin 2 ⊕ Fin 0)) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inTwoGenCommBound (bVar ⟨0, by decide⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹
        inTwoGenCommBound (bVar ⟨0, by decide⟩ * bVar ⟨1, by decide⟩))) ⊓
    BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹ inTwoGenCommBound (bVar 0)⁻¹) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹ inTwoGenCommBound
        (bVar ⟨0, by decide⟩ * bVar ⟨1, by decide⟩ * (bVar ⟨0, by decide⟩)⁻¹))) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inTwoGenCommBound (bVar ⟨0, by decide⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹
        ((bVar ⟨0, by decide⟩ * bVar ⟨1, by decide⟩) ='
          (bVar ⟨1, by decide⟩ * bVar ⟨0, by decide⟩)))) ⊓
    inTwoGenCommBound (gComm pY pX) ⊓
    BoundedFormula.all (BoundedFormula.all
      (inTwoGenCommBound (gComm (bVar ⟨0, by decide⟩) (bVar ⟨1, by decide⟩)))) ⊓
    BoundedFormula.all
      (inTwoGenCommBound (bVar 0) ⟹ (gPow (bVar 0) p =' 1) ⟹ (bVar 0 =' 1)) ⊓
    BoundedFormula.all
      (inTwoGenCommBound (gPow (bVar 0) p) ⟹ inTwoGenCommBound (bVar 0)) ⊓
    BoundedFormula.all (cosetCoverFormula p) ⊓
    indepModTwoGenCommFormula p

/-- First-order formula in `(x, y)` expressing that `A = [G, x][G, y]` satisfies
`[A, G] ⊆ [A, x][A, y]`, the pro-`p` module criterion of Lemma `\ref{prof}`, and is free cyclic
over `ℤ_p[[x - 1, y - 1]]` on `u = [y, x]`. -/
def metabelianModuleFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹ BoundedFormula.all
    (BoundedFormula.ex (BoundedFormula.ex
      (inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓ inTwoGenCommBound (bVar ⟨3, by decide⟩) ⊓
        (gComm (bVar ⟨0, by decide⟩) (bVar ⟨1, by decide⟩) ='
          (gComm (bVar ⟨2, by decide⟩) pX * gComm (bVar ⟨3, by decide⟩) pY)))))) ⊓
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
    (inTwoGenCommBound (bVar ⟨0, by decide⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹
      inTwoGenCommBound (bVar ⟨2, by decide⟩) ⟹
      BoundedFormula.not (gComm pY pX ='
        (gPow (bVar ⟨0, by decide⟩) p * gComm (bVar ⟨1, by decide⟩) pX *
          gComm (bVar ⟨2, by decide⟩) pY))))) ⊓
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹
    (BoundedFormula.all (BoundedFormula.not (inTwoGenCommBound (bVar ⟨1, by decide⟩)) ⟹
      BoundedFormula.ex (inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
        (bVar ⟨0, by decide⟩ =' gComm (bVar ⟨2, by decide⟩) (bVar ⟨1, by decide⟩))))) ⟹
    (bVar 0 =' 1)) ⊓
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹ BoundedFormula.not (bVar 0 =' 1) ⟹
    BoundedFormula.all
      ((((bVar ⟨1, by decide⟩)⁻¹ * bVar ⟨0, by decide⟩ * bVar ⟨1, by decide⟩) ='
          bVar ⟨0, by decide⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by decide⟩))) ⊓
  BoundedFormula.all (BoundedFormula.not (inTwoGenCommBound (bVar 0)) ⟹
    BoundedFormula.all (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹
      BoundedFormula.not (gComm pY pX =' gComm (bVar ⟨1, by decide⟩) (bVar ⟨0, by decide⟩)))) ⊓
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹
    (gComm (bVar 0) pX =' 1) ⟹ (bVar 0 =' 1)) ⊓
  BoundedFormula.all (BoundedFormula.all
    (inTwoGenCommBound (bVar ⟨0, by decide⟩) ⟹ inTwoGenCommBound (bVar ⟨1, by decide⟩) ⟹
      (gComm (bVar ⟨0, by decide⟩) pX =' gComm (bVar ⟨1, by decide⟩) pY) ⟹
      BoundedFormula.ex (inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
        ((bVar ⟨0, by decide⟩ =' gComm (bVar ⟨2, by decide⟩) pY) ⊓
          (bVar ⟨1, by decide⟩ =' gComm (bVar ⟨2, by decide⟩) pX))))) ⊓
  BoundedFormula.all (inTwoGenCommBound (bVar 0) ⟹
    (BoundedFormula.ex (BoundedFormula.ex
      (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⊓ inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
        (gPow (bVar ⟨0, by decide⟩) p ='
          (gComm (bVar ⟨1, by decide⟩) pX * gComm (bVar ⟨2, by decide⟩) pY))))) ⟹
    BoundedFormula.ex (BoundedFormula.ex
      (inTwoGenCommBound (bVar ⟨1, by decide⟩) ⊓ inTwoGenCommBound (bVar ⟨2, by decide⟩) ⊓
        (bVar ⟨0, by decide⟩ ='
          (gComm (bVar ⟨1, by decide⟩) pX * gComm (bVar ⟨2, by decide⟩) pY))))) ⊓
  cyclicModFrattiniTwoGenFormula p

/-- Combined first-order formula in `(x, y)` characterizing the subgroup and module structure of
`F/D₂`. -/
def metabelianFAFormula (p : ℕ) : Language.group.Formula (Fin 2) :=
  metabelianSubgroupFormula p ⊓ metabelianModuleFormula p

/-- First-order sentence characterizing `FreeMetabelianProP p` among profinite groups
(**Theorem `\ref{meta}`**). -/
def metabelianFASentence (p : ℕ) : Language.group.Sentence :=
  twoGenRankSentence p ⊓ existsTwoParams (metabelianFAFormula p)

/-- Semantic characterization of `metabelianFASentence p`. -/
theorem realize_metabelianFASentence_iff {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] :
    (let _ := TauCeti.Group.structureOfGroup G; G ⊨ metabelianFASentence p) ↔
      (let _ := TauCeti.Group.structureOfGroup G; G ⊨ twoGenRankSentence p) ∧
      ∃ x y : G,
        (∃ A : Subgroup G, A.Normal ∧ (A : Set G) = twoGenCommSet Set.univ x y ∧
          (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
          commElem y x ∈ A ∧
          (∀ g₁ g₂ : G, commElem g₁ g₂ ∈ A) ∧
          (∀ a ∈ A, a ^ p = 1 → a = 1) ∧
          (∀ g : G, g ^ p ∈ A → g ∈ A) ∧
          (∀ g : G, ∃ a b : Fin p, (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ frattiniTwoGenSet p x y) ∧
          (∀ (a b : Fin p) (g : G), x ^ a.1 * y ^ b.1 * g ^ p ∈ A →
            a = ⟨0, (Fact.out : p.Prime).pos⟩ ∧ b = ⟨0, (Fact.out : p.Prime).pos⟩)) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y, ∀ g : G,
          ∃ b₁ ∈ twoGenCommSet Set.univ x y, ∃ b₂ ∈ twoGenCommSet Set.univ x y,
            commElem a g = commElem b₁ x * commElem b₂ y) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y, ∀ b₁ ∈ twoGenCommSet Set.univ x y,
          ∀ b₂ ∈ twoGenCommSet Set.univ x y,
            commElem y x ≠ a ^ p * commElem b₁ x * commElem b₂ y) ∧
        (∀ m ∈ twoGenCommSet Set.univ x y,
          (∀ g : G, g ∉ twoGenCommSet Set.univ x y →
            ∃ b ∈ twoGenCommSet Set.univ x y, m = commElem b g) → m = 1) ∧
        (∀ m ∈ twoGenCommSet Set.univ x y, m ≠ 1 →
          ∀ g : G, g⁻¹ * m * g = m → g ∈ twoGenCommSet Set.univ x y) ∧
        (∀ g : G, g ∉ twoGenCommSet Set.univ x y →
          ∀ z ∈ twoGenCommSet Set.univ x y, commElem y x ≠ commElem z g) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y, commElem a x = 1 → a = 1) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y, ∀ b ∈ twoGenCommSet Set.univ x y,
          commElem a x = commElem b y →
          ∃ c ∈ twoGenCommSet Set.univ x y, a = commElem c y ∧ b = commElem c x) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y,
          (∃ b₁ ∈ twoGenCommSet Set.univ x y, ∃ b₂ ∈ twoGenCommSet Set.univ x y,
            a ^ p = commElem b₁ x * commElem b₂ y) →
          ∃ c₁ ∈ twoGenCommSet Set.univ x y, ∃ c₂ ∈ twoGenCommSet Set.univ x y,
            a = commElem c₁ x * commElem c₂ y) ∧
        (∀ a ∈ twoGenCommSet Set.univ x y, ∃ (k : Fin p),
          ∃ z ∈ twoGenCommSet Set.univ x y, ∃ b₁ ∈ twoGenCommSet Set.univ x y,
            ∃ b₂ ∈ twoGenCommSet Set.univ x y,
              a = commElem y x ^ k.1 * z ^ p * commElem b₁ x * commElem b₂ y) := by
  rw [metabelianFASentence, Sentence.realize_inf, realize_existsTwoParams_iff]
  refine and_congr_right fun _ ↦ exists₂_congr fun x y ↦ ?_; dsimp only
  have hx : ∀ {m : ℕ} (ys : Fin m → G), pX.realize (Sum.elim ![x, y] ys) = x := fun _ ↦ rfl
  have hy : ∀ {m : ℕ} (ys : Fin m → G), pY.realize (Sum.elim ![x, y] ys) = y := fun _ ↦ rfl
  simp only [metabelianFAFormula, metabelianSubgroupFormula, metabelianModuleFormula,
    Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_inTwoGenCommBound, BoundedFormula.realize_bdEqual, TauCeti.Group.realize_mul,
    TauCeti.Group.realize_inv, realize_gPow, realize_gComm, TauCeti.Group.realize_one,
    Term.realize_var, Sum.elim_inr, hx, hy, Fin.snoc_zero]
  have hind := realize_indepModTwoGenCommFormula_iff (G := G) p x y
  have hcyc := realize_cyclicModFrattiniTwoGenFormula_iff (G := G) p x y
  dsimp only [Formula.Realize] at hind hcyc
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hmul⟩, hinv⟩, hconj⟩, hcomm⟩, huA⟩, hcomm_all⟩, hatf⟩, htf⟩, hcov_all⟩,
      hind_val⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hmod0, hmod1⟩, hmod2⟩, hmod3⟩, hmod4⟩, hmod5⟩, hmod6⟩, hmod7⟩, hcyc_val⟩⟩
    let A : Subgroup G :=
      { carrier := twoGenCommSet Set.univ x y
        one_mem' := h1
        mul_mem' := fun ha hb ↦ by simpa [Fin.snoc] using hmul _ _ ha hb
        inv_mem' := fun ha ↦ hinv _ ha }
    have hAnorm : A.Normal := ⟨fun n hn g ↦ by
      change g * n * g⁻¹ ∈ twoGenCommSet Set.univ x y
      simpa [Fin.snoc] using hconj g n hn⟩
    refine ⟨⟨A, hAnorm, rfl,
      fun a ha b hb ↦ by simpa [Fin.snoc] using hcomm _ _ ha hb,
      by change commElem y x ∈ twoGenCommSet Set.univ x y; simpa [commElem_def, Fin.snoc] using huA,
      fun g₁ g₂ ↦ by
        change commElem g₁ g₂ ∈ twoGenCommSet Set.univ x y
        simpa [commElem_def, Fin.snoc] using hcomm_all g₁ g₂,
      fun a ha hap ↦ hatf a ha hap,
      fun g hg ↦ htf g hg,
      fun g ↦ ?_, hind.mp hind_val⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcyc.mp hcyc_val⟩
    · have h0 := realize_cosetCoverFormula_iff (G := G) p x y g
      dsimp only [Formula.Realize] at h0
      exact h0.mp (hcov_all g)
    · intro a ha g
      obtain ⟨b₁, b₂, ⟨hb₁, hb₂⟩, heq⟩ := hmod0 a ha g
      exact ⟨b₁, by simpa [Fin.snoc] using hb₁, b₂, hb₂,
        by simpa [commElem_def, Fin.snoc] using heq⟩
    · intro a ha b₁ hb₁ b₂ hb₂
      simpa [commElem_def, Fin.snoc] using hmod1 a b₁ b₂ (by simpa [Fin.snoc] using ha)
        (by simpa [Fin.snoc] using hb₁) hb₂
    · intro m hm hcov
      refine hmod2 m hm fun g hg ↦ ?_
      obtain ⟨b, hb, hmb⟩ := hcov g (by simpa [Fin.snoc] using hg)
      exact ⟨b, by simpa [Fin.snoc] using hb, by simpa [commElem_def, Fin.snoc] using hmb⟩
    · intro m hm hm1 g hgm
      simpa [Fin.snoc] using hmod3 m hm hm1 g (by simpa [Fin.snoc] using hgm)
    · intro g hg z hz
      simpa [commElem_def, Fin.snoc] using hmod4 g hg z (by simpa [Fin.snoc] using hz)
    · intro a ha hax
      simpa [commElem_def, Fin.snoc] using hmod5 a ha (by simpa [commElem_def, Fin.snoc] using hax)
    · intro a ha b hb hab
      obtain ⟨c, hc, hcy, hcx⟩ := hmod6 a b (by simpa [Fin.snoc] using ha) hb
        (by simpa [commElem_def, Fin.snoc] using hab)
      exact ⟨c, by simpa [Fin.snoc] using hc,
        by simpa [commElem_def, Fin.snoc] using hcy,
        by simpa [commElem_def, Fin.snoc] using hcx⟩
    · intro a ha ⟨b₁, hb₁, b₂, hb₂, hp⟩
      obtain ⟨c₁, c₂, ⟨hc₁, hc₂⟩, haeq⟩ := hmod7 a ha
        ⟨b₁, b₂, ⟨by simpa [Fin.snoc] using hb₁, hb₂⟩, by simpa [commElem_def, Fin.snoc] using hp⟩
      exact ⟨c₁, by simpa [Fin.snoc] using hc₁, c₂, hc₂,
        by simpa [commElem_def, Fin.snoc] using haeq⟩
  · rintro ⟨⟨A, hAnorm, hAcar, hAcomm, huA, hcomm_all, hatf, htf, hcov_all, hind_val⟩,
      hmod0, hmod1, hmod2, hmod3, hmod4, hmod5, hmod6, hmod7, hcyc_val⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun g ↦ ?_⟩, hind.mpr ?_⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hcyc.mpr hcyc_val⟩⟩
    · rw [← hAcar]; exact A.one_mem
    · intro a b ha hb; rw [← hAcar] at ha hb ⊢; simpa [Fin.snoc] using A.mul_mem ha hb
    · intro a ha; rw [← hAcar] at ha ⊢; exact A.inv_mem ha
    · intro g n hn; rw [← hAcar] at hn ⊢; simpa [Fin.snoc] using hAnorm.conj_mem n hn g
    · intro a b ha hb; rw [← hAcar] at ha hb; simpa [Fin.snoc] using hAcomm a ha b hb
    · rw [← hAcar]; simpa [commElem_def, Fin.snoc] using huA
    · intro g₁ g₂; rw [← hAcar]; simpa [commElem_def, Fin.snoc] using hcomm_all g₁ g₂
    · intro a ha hap; rw [← hAcar] at ha; exact hatf a ha hap
    · intro g hg; rw [← hAcar] at hg ⊢; exact htf g hg
    · have h0 := realize_cosetCoverFormula_iff (G := G) p x y g
      dsimp only [Formula.Realize] at h0
      exact h0.mpr (hcov_all g)
    · intro a b g hab; rw [← hAcar] at hab; exact hind_val a b g hab
    · intro a ha g
      obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := hmod0 a ha g
      exact ⟨b₁, b₂, ⟨by simpa [Fin.snoc] using hb₁, hb₂⟩,
        by simpa [commElem_def, Fin.snoc] using heq⟩
    · intro a b₁ b₂ ha hb₁ hb₂
      simpa [commElem_def, Fin.snoc] using hmod1 a (by simpa [Fin.snoc] using ha)
        b₁ (by simpa [Fin.snoc] using hb₁) b₂ hb₂
    · intro m hm hcov
      refine hmod2 m hm fun g hg ↦ ?_
      obtain ⟨b, hb, hmb⟩ := hcov g (by simpa [Fin.snoc] using hg)
      exact ⟨b, by simpa [Fin.snoc] using hb, by simpa [commElem_def, Fin.snoc] using hmb⟩
    · intro m hm hm1 g hgm
      simpa [Fin.snoc] using hmod3 m hm hm1 g (by simpa [Fin.snoc] using hgm)
    · intro g hg z hz
      simpa [commElem_def, Fin.snoc] using hmod4 g hg z (by simpa [Fin.snoc] using hz)
    · intro a ha hax
      simpa [commElem_def, Fin.snoc] using hmod5 a ha (by simpa [commElem_def, Fin.snoc] using hax)
    · intro a b ha hb hab
      obtain ⟨c, hc, hcy, hcx⟩ := hmod6 a (by simpa [Fin.snoc] using ha) b hb
        (by simpa [commElem_def, Fin.snoc] using hab)
      exact ⟨c, by simpa [Fin.snoc] using hc,
        by simpa [commElem_def, Fin.snoc] using hcy,
        by simpa [commElem_def, Fin.snoc] using hcx⟩
    · intro a ha ⟨b₁, b₂, ⟨hb₁, hb₂⟩, hp⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, haeq⟩ := hmod7 a ha
        ⟨b₁, by simpa [Fin.snoc] using hb₁, b₂, hb₂, by simpa [commElem_def, Fin.snoc] using hp⟩
      exact ⟨c₁, c₂, ⟨by simpa [Fin.snoc] using hc₁, hc₂⟩,
        by simpa [commElem_def, Fin.snoc] using haeq⟩

end MetabelianSentence

end Papers.arxiv_2505_04816
