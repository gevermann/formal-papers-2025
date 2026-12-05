module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08976.Defs

/-!
# Preliminaries on Subtractive BCK-Algebras

This module formalizes Section 2 (`\label{prelims}`, lines 105–257) of C. Matthew Evans,
*Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Definition & motivating examples** (lines 108–120): the subtractive
  BCK-algebra axioms (`SubtractiveBCKAlgebra`), set-difference-closed collections of sets
  `setCollectionSubtractiveBCKAlgebra` (with a concrete non-vacuity check on
  `Set.univ : Set (Set Bool)`), and the order-dual implication algebra on propositions
  `propDualImpSubtractiveBCKAlgebra`.
- **Basic order & arithmetic properties** (lines 124–170): the induced partial order
  `bck_partialOrder_recall`, Proposition (`\cite{it78}`, Prop. 1: `bckSub_anti_left_recall`,
  `bck_le_trans_recall`), the exchange law Theorem `\label{exchange}` (`bck_exchange`),
  Lemma `\label{elem props}` (`bckSub_le_self_recall`, `bckSub_zero_recall`), and
  non-commutativity of `bckSub` (`bckSub_not_comm_of_ne_zero`).
- **The term operation $\wedge$ & commutativity** (lines 172–192): `paperMeet_le_left`,
  `paperMeet_le_right`, the 3-element chain example $\mathbf{M}_2$ (Table `\label{tab:3}`)
  showing $x \wedge y$ is not in general the greatest lower bound (`table1_m2_paperMeet_ne_glb`),
  `isCommutative_iff_paperMeet`, Remark `\label{comm elmts}` (`paperMeet_self`, `paperMeet_zero`,
  `zero_paperMeet`), and Cornish's equational base (`cornishCommSubtractiveBCKAlgebra`,
  `cornishCommSubtractiveBCKAlgebra_isCommutative`, with concrete non-vacuity witness
  `nonVacuity_cornishCommSubtractiveBCKAlgebra` on `Fin 2`).
- **Homomorphisms, congruences, and ideals** (lines 194–256): $0$-preservation and kernels
  (`map_zero_of_map_bckSub`, `BCKHom.ofMapBckSub`), BCK-congruences `BCKCongr` and their
  $0$-class ideals `BCKCongr.zeroClassIdeal`, ideal congruences `idealCongr` and
  `idealCongr_zeroClass`, relative BCK-congruences `RelBCKCongr` with quotient structure
  `RelBCKCongr.instSubtractiveBCKAlgebra` and complete lattice structure, Proposition
  (`\cite{BR95}`, Prop. 1: the lattice isomorphism `idealCongrOrderIso` with
  `idealCongrOrderIso_map_sup` and `idealCongrOrderIso_map_inf`, and relative $0$-regularity
  `relBCKCongr_zero_regular`), Lemma `\label{ideals are downsets}` (`ideal_isLowerSet`,
  `ideal_isSubalgebra`), and Theorem `\label{ideal gen}` (`ideal_closure_mem_iff`).
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section DefinitionAndExamples

/-- Recall of Definition (`\label{BCK}`, lines 108–116): a subtractive BCK-algebra satisfies
(BCK1)–(BCK5). -/
theorem bck_axioms_recall (A : Type*) [SubtractiveBCKAlgebra A] :
    (∀ x y z : A, bckSub (bckSub (bckSub x y) (bckSub x z)) (bckSub z y) = 0) ∧
    (∀ x y : A, bckSub (bckSub x (bckSub x y)) y = 0) ∧
    (∀ x : A, bckSub x x = 0) ∧
    (∀ x : A, bckSub 0 x = 0) ∧
    (∀ {x y : A}, bckSub x y = 0 → bckSub y x = 0 → x = y) :=
  ⟨bckSub_trans, bckSub_bckSub_self, bckSub_self, zero_bckSub, fun h1 h2 ↦ bckSub_antisymm h1 h2⟩

/-- Any nonempty family `S : Set (Set α)` closed under set difference contains `∅`. -/
theorem empty_mem_of_nonempty_sdiffClosed {α : Type*} {S : Set (Set α)}
    (hne : S.Nonempty) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) : (∅ : Set α) ∈ S := by
  rcases hne with ⟨s, hs⟩
  have h := h_sdiff s hs s hs
  rwa [sdiff_self, Set.bot_eq_empty] at h

/-- Motivating example (`Nilpotent_BCK-algebras__draft_2_.tex:118`): any collection
`S : Set (Set α)` containing `∅` and closed under set difference `\` forms a subtractive
BCK-algebra `(S, \, ∅)` with inclusion order `⊆`. -/
@[instance_reducible]
def setCollectionSubtractiveBCKAlgebra {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) :
    SubtractiveBCKAlgebra S where
  zero := ⟨∅, h_empty⟩
  le a b := a.1 ⊆ b.1
  bckSub a b := ⟨a.1 \ b.1, h_sdiff a.1 a.2 b.1 b.2⟩
  bckSub_trans a b c := Subtype.ext (by
    change ((a.1 \ b.1) \ (a.1 \ c.1)) \ (c.1 \ b.1) = ∅
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false]
    tauto)
  bckSub_bckSub_self a b := Subtype.ext (by
    change (a.1 \ (a.1 \ b.1)) \ b.1 = ∅
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false]
    tauto)
  bckSub_self a := Subtype.ext (by
    change a.1 \ a.1 = ∅
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, and_not_self])
  zero_bckSub a := Subtype.ext (by
    change ∅ \ a.1 = ∅
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, false_and])
  bckSub_antisymm {a b} hab hba := Subtype.ext (Set.Subset.antisymm
    (Set.sdiff_eq_empty.1 (congrArg Subtype.val hab))
    (Set.sdiff_eq_empty.1 (congrArg Subtype.val hba)))
  le_iff_bckSub_eq_zero a b := by
    change a.1 ⊆ b.1 ↔ (⟨a.1 \ b.1, h_sdiff a.1 a.2 b.1 b.2⟩ : S) = ⟨∅, h_empty⟩
    rw [Subtype.mk.injEq, Set.sdiff_eq_empty]

@[simp]
theorem setCollectionSubtractiveBCKAlgebra_zero_val {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) :
    (@Zero.zero S (setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff).toZero).1 = ∅ := by
  rfl

@[simp]
theorem setCollectionSubtractiveBCKAlgebra_bckSub_val {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) (a b : S) :
    (@bckSub S (setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff) a b).1 = a.1 \ b.1 := by
  rfl

theorem setCollectionSubtractiveBCKAlgebra_le_iff {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) (a b : S) :
    @LE.le S (setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff).toLE a b ↔ a.1 ⊆ b.1 :=
  Iff.rfl

/-- Remark (line 172): on `setCollectionSubtractiveBCKAlgebra`, `paperMeet a b` equals `a ∩ b`,
and hence the algebra is commutative. -/
theorem setCollection_paperMeet_val {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) (a b : S) :
    (@paperMeet S (setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff) a b).1 =
      a.1 ∩ b.1 := by
  let inst := setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff
  change a.1 \ (a.1 \ b.1) = a.1 ∩ b.1
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto

theorem setCollection_isCommutative {α : Type*} (S : Set (Set α))
    (h_empty : (∅ : Set α) ∈ S) (h_sdiff : ∀ s ∈ S, ∀ t ∈ S, s \ t ∈ S) :
    @IsCommutative S (setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff) := by
  let inst := setCollectionSubtractiveBCKAlgebra S h_empty h_sdiff
  intro x y
  apply Subtype.ext
  change (paperMeet y x).1 = (paperMeet x y).1
  rw [setCollection_paperMeet_val, setCollection_paperMeet_val, Set.inter_comm]

/-- Non-vacuity witness for `setCollectionSubtractiveBCKAlgebra` on `Set.univ : Set (Set Bool)`:
the resulting BCK-algebra is nontrivial and computes set differences faithfully. -/
theorem nonVacuity_setCollectionSubtractiveBCKAlgebra_bool :
    let S : Set (Set Bool) := Set.univ
    let inst := setCollectionSubtractiveBCKAlgebra S (Set.mem_univ ∅)
      (fun _ _ _ _ ↦ Set.mem_univ _)
    let a : S := ⟨{true}, Set.mem_univ _⟩
    let b : S := ⟨{false}, Set.mem_univ _⟩
    let ab : S := ⟨Set.univ, Set.mem_univ _⟩
    a ≠ @Zero.zero S inst.toZero ∧
      @bckSub S inst ab a = b ∧
      @paperMeet S inst ab a = a ∧
      @IsCommutative S inst := by
  let S : Set (Set Bool) := Set.univ
  let inst := setCollectionSubtractiveBCKAlgebra S (Set.mem_univ ∅)
    (fun _ _ _ _ ↦ Set.mem_univ _)
  let a : S := ⟨{true}, Set.mem_univ _⟩
  let b : S := ⟨{false}, Set.mem_univ _⟩
  let ab : S := ⟨Set.univ, Set.mem_univ _⟩
  refine ⟨?_, ?_, ?_, setCollection_isCommutative S _ _⟩
  · intro h
    have hv : true ∈ ({true} : Set Bool) := rfl
    have he := congrArg Subtype.val h
    change ({true} : Set Bool) = ∅ at he
    rw [he] at hv
    exact hv
  · apply Subtype.ext
    ext x
    cases x <;> simp
  · apply Subtype.ext
    ext x
    change x ∈ (Set.univ : Set Bool) \ ((Set.univ : Set Bool) \ {true}) ↔ x ∈ ({true} : Set Bool)
    cases x <;> simp

/-- Second motivating example (`Nilpotent_BCK-algebras__draft_2_.tex:120`): propositions with
`p · q := q → p` and `0 := True` form a subtractive BCK-algebra (the order-dual of
implication). -/
@[instance_reducible]
def propDualImpSubtractiveBCKAlgebra : SubtractiveBCKAlgebra Prop where
  zero := True
  le p q := q → p
  bckSub p q := q → p
  bckSub_trans p q r := propext ⟨fun _ ↦ trivial, fun _ hqr hqp hr ↦ hqp (hqr hr)⟩
  bckSub_bckSub_self p q := propext ⟨fun _ ↦ trivial, fun _ hq hqp ↦ hqp hq⟩
  bckSub_self p := propext ⟨fun _ ↦ trivial, fun _ hp ↦ hp⟩
  zero_bckSub p := propext ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  bckSub_antisymm {p q} hpq hqp := propext
    ⟨fun hp ↦ (of_eq_true hqp) hp, fun hq ↦ (of_eq_true hpq) hq⟩
  le_iff_bckSub_eq_zero p q := by
    change (q → p) ↔ (q → p) = True
    exact ⟨fun h ↦ eq_true h, fun h ↦ of_eq_true h⟩

/-- Remark (line 172): on `propDualImpSubtractiveBCKAlgebra`, `(p → q) → q` is classically
equivalent to `p ∨ q`, hence commutative. -/
theorem propDualImp_paperMeet_eq_or (p q : Prop) :
    @paperMeet Prop propDualImpSubtractiveBCKAlgebra p q = (p ∨ q) := by
  let inst := propDualImpSubtractiveBCKAlgebra
  change ((q → p) → p) = (p ∨ q)
  apply propext
  constructor
  · intro h
    by_cases hq : q
    · exact Or.inr hq
    · exact Or.inl (h fun hq' ↦ (hq hq').elim)
  · rintro (hp | hq) hqp
    · exact hp
    · exact hqp hq

theorem propDualImp_isCommutative : @IsCommutative Prop propDualImpSubtractiveBCKAlgebra := by
  let inst := propDualImpSubtractiveBCKAlgebra
  intro p q
  change paperMeet q p = paperMeet p q
  rw [propDualImp_paperMeet_eq_or, propDualImp_paperMeet_eq_or, or_comm]

end DefinitionAndExamples

section BasicOrderAndArithmetic

section

variable {A : Type*} [SubtractiveBCKAlgebra A]

/-- Order definition (line 124): $x \le y \iff x \cdot y = 0$. -/
theorem bck_le_iff_recall (x y : A) : x ≤ y ↔ bckSub x y = 0 :=
  le_iff_bckSub_eq_zero x y

/-- Reflexivity of $\le$ from (BCK3) (line 124). -/
theorem bck_le_refl_recall (x : A) : x ≤ x :=
  SubtractiveBCKAlgebra.le_refl x

/-- Antisymmetry of $\le$ from (BCK5) (line 124). -/
theorem bck_le_antisymm_recall {x y : A} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  SubtractiveBCKAlgebra.le_antisymm hxy hyx

/-- Proposition (`\cite{it78}`, Prop. 1(1), lines 126–131): if $x \le y$, then
$z \cdot y \le z \cdot x$. -/
theorem bckSub_anti_left_recall {x y : A} (h : x ≤ y) (z : A) : bckSub z y ≤ bckSub z x :=
  bckSub_anti_left h z

/-- Proposition (`\cite{it78}`, Prop. 1(2), lines 126–131): transitivity of $\le$. -/
theorem bck_le_trans_recall {x y z : A} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  SubtractiveBCKAlgebra.le_trans hxy hyz

end

/-- Proposition (`\cite{it78}`, Prop. 1(2), lines 126–131): $\le$ is a partial order on `A`. -/
@[instance_reducible]
def bck_partialOrder_recall (A : Type*) [SubtractiveBCKAlgebra A] : PartialOrder A :=
  SubtractiveBCKAlgebra.toPartialOrder A

section

variable {A : Type*} [SubtractiveBCKAlgebra A]

theorem bck_partialOrder_recall_le_iff (x y : A) :
    @LE.le A (bck_partialOrder_recall A).toLE x y ↔ x ≤ y := by
  rfl

/-- Remark (line 146): by (BCK4), $0$ is the least element of `A` with respect to $\le$. -/
theorem bck_zero_le_recall (x : A) : (0 : A) ≤ x :=
  SubtractiveBCKAlgebra.zero_le x

/-- Theorem (`\label{exchange}`, lines 147–149; `\cite[Thm 1]{it78}`): the exchange law
$(x \cdot y) \cdot z = (x \cdot z) \cdot y$. -/
theorem bck_exchange (x y z : A) : bckSub (bckSub x y) z = bckSub (bckSub x z) y :=
  bckSub_left_comm x y z

/-- Lemma (`\label{elem props}`(1), `\cite{it78}`, Thm 2, lines 151–157): $x \cdot y \le x$. -/
theorem bckSub_le_self_recall (x y : A) : bckSub x y ≤ x :=
  bckSub_le_self x y

/-- Lemma (`\label{elem props}`(2), `\cite{it78}`, Thm 2, lines 151–157): $x \cdot 0 = x$. -/
theorem bckSub_zero_recall (x : A) : bckSub x 0 = x :=
  bckSub_zero x

/-- Remark (line 170): `bckSub` is not commutative whenever `A` has a nonzero element. -/
theorem bckSub_not_comm_of_ne_zero {x : A} (hx : x ≠ 0) : bckSub x 0 ≠ bckSub 0 x := by
  rw [bckSub_zero, zero_bckSub]
  exact hx

end

end BasicOrderAndArithmetic

section MeetAndCommutativity

/-- Definition (line 186): `A` is commutative iff $x \wedge y = y \wedge x$ for all $x, y$. -/
theorem isCommutative_iff_paperMeet (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative A ↔ ∀ x y : A, paperMeet x y = paperMeet y x := by
  rw [isCommutative_iff]
  constructor
  · intro h x y
    exact h y x
  · intro h x y
    exact h y x

section

variable {A : Type*} [SubtractiveBCKAlgebra A]

/-- Lower bound (line 174): $x \wedge y := x \cdot (x \cdot y) \le x$. -/
theorem paperMeet_le_left (x y : A) : paperMeet x y ≤ x :=
  bckSub_le_self x (bckSub x y)

/-- Lower bound (line 174): $x \wedge y := x \cdot (x \cdot y) \le y$. -/
theorem paperMeet_le_right (x y : A) : paperMeet x y ≤ y :=
  bckSub_bckSub_le x y

/-- Remark (`\label{comm elmts}`, lines 188–190): $x \wedge x = x$. -/
@[simp, grind =]
theorem paperMeet_self (x : A) : paperMeet x x = x := by
  rw [paperMeet_eq_bckMeet_swap, bckMeet_self]

/-- Remark (`\label{comm elmts}`, lines 188–190): $x \wedge 0 = 0$. -/
@[simp, grind =]
theorem paperMeet_zero (x : A) : paperMeet x 0 = 0 := by
  rw [paperMeet_eq_bckMeet_swap, zero_bckMeet]

/-- Remark (`\label{comm elmts}`, lines 188–190): $0 \wedge x = 0$. -/
@[simp, grind =]
theorem zero_paperMeet (x : A) : paperMeet 0 x = 0 := by
  rw [paperMeet_eq_bckMeet_swap, bckMeet_zero]

end

/-- Example $\mathbf{M}_2$ (Table `\label{tab:3}`, lines 174–184): on the 3-element chain
$0 < 1 < 2$, $\mathrm{glb}\{1, 2\} = 1$ whereas $2 \wedge 1 = 2 \cdot (2 \cdot 1) = 0$. -/
theorem table1_m2_paperMeet_ne_glb :
    let inst : SubtractiveBCKAlgebra (Fin 3) := OrderBot.toSubtractiveBCKAlgebra (Fin 3)
    IsGLB ({(1 : Fin 3), 2} : Set (Fin 3)) 1 ∧
      @bckSub (Fin 3) inst 2 1 = 2 ∧
      @paperMeet (Fin 3) inst 2 1 = 0 ∧
      ¬ IsGLB ({(1 : Fin 3), 2} : Set (Fin 3)) (@paperMeet (Fin 3) inst 2 1) := by
  let inst : SubtractiveBCKAlgebra (Fin 3) := OrderBot.toSubtractiveBCKAlgebra (Fin 3)
  have hglb : IsGLB ({(1 : Fin 3), 2} : Set (Fin 3)) 1 := by
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> decide
    · intro z hz
      exact hz (by simp)
  have h21 : @bckSub (Fin 3) inst 2 1 = 2 := by decide
  have hmeet : @paperMeet (Fin 3) inst 2 1 = 0 := by
    change OrderBot.posetSub (Fin 3) 2 (OrderBot.posetSub (Fin 3) 2 1) = 0
    decide
  refine ⟨hglb, h21, hmeet, ?_⟩
  intro h0
  rw [hmeet] at h0
  have h10 : (1 : Fin 3) ≤ 0 := h0.2 hglb.1
  revert h10
  decide

/-- Cornish's equational base (`\cite[Thm 2.2]{cornish82}`, line 192): an algebra `(A, ·, 0)`
satisfying (BCK1), (BCK4), $x \cdot 0 = x$, and $x \cdot (x \cdot y) = y \cdot (y \cdot x)$ is a
commutative subtractive BCK-algebra. -/
@[instance_reducible]
def cornishCommSubtractiveBCKAlgebra (A : Type*) [Zero A] (sub : A → A → A)
    (hbck1 : ∀ x y z : A, sub (sub (sub x y) (sub x z)) (sub z y) = 0)
    (hbck4 : ∀ x : A, sub 0 x = 0)
    (hsub0 : ∀ x : A, sub x 0 = x)
    (hcomm : ∀ x y : A, sub x (sub x y) = sub y (sub y x)) :
    SubtractiveBCKAlgebra A where
  zero := 0
  le x y := sub x y = 0
  bckSub := sub
  bckSub_trans := hbck1
  bckSub_bckSub_self x y := by
    have h1 := hbck1 y (sub y x) 0
    rw [hsub0 y, hbck4 (sub y x), hsub0] at h1
    rwa [hcomm x y]
  bckSub_self x := by
    have h1 := hcomm x 0
    rw [hsub0 x, hbck4 x, hbck4] at h1
    exact h1
  zero_bckSub := hbck4
  bckSub_antisymm {x y} hxy hyx := by
    calc x = sub x 0 := (hsub0 x).symm
      _ = sub x (sub x y) := by rw [hxy]
      _ = sub y (sub y x) := hcomm x y
      _ = sub y 0 := by rw [hyx]
      _ = y := hsub0 y
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

theorem cornishCommSubtractiveBCKAlgebra_isCommutative (A : Type*) [Zero A] (sub : A → A → A)
    (hbck1 : ∀ x y z : A, sub (sub (sub x y) (sub x z)) (sub z y) = 0)
    (hbck4 : ∀ x : A, sub 0 x = 0)
    (hsub0 : ∀ x : A, sub x 0 = x)
    (hcomm : ∀ x y : A, sub x (sub x y) = sub y (sub y x)) :
    @IsCommutative A (cornishCommSubtractiveBCKAlgebra A sub hbck1 hbck4 hsub0 hcomm) := by
  let inst := cornishCommSubtractiveBCKAlgebra A sub hbck1 hbck4 hsub0 hcomm
  intro x y
  exact hcomm y x

/-- Unconditional non-vacuity witness for `cornishCommSubtractiveBCKAlgebra` and
`cornishCommSubtractiveBCKAlgebra_isCommutative` on the nontrivial 2-element algebra `Fin 2` with
subtraction `fun x y ↦ if x ≤ y then 0 else x`. -/
theorem nonVacuity_cornishCommSubtractiveBCKAlgebra :
    let sub : Fin 2 → Fin 2 → Fin 2 := fun x y ↦ if x ≤ y then 0 else x
    (0 : Fin 2) ≠ 1 ∧
      ∃ (hbck1 : ∀ x y z : Fin 2, sub (sub (sub x y) (sub x z)) (sub z y) = 0)
        (hbck4 : ∀ x : Fin 2, sub 0 x = 0)
        (hsub0 : ∀ x : Fin 2, sub x 0 = x)
        (hcomm : ∀ x y : Fin 2, sub x (sub x y) = sub y (sub y x)),
        @bckSub (Fin 2)
            (cornishCommSubtractiveBCKAlgebra (Fin 2) sub hbck1 hbck4 hsub0 hcomm) 1 0 = 1 ∧
          @IsCommutative (Fin 2)
            (cornishCommSubtractiveBCKAlgebra (Fin 2) sub hbck1 hbck4 hsub0 hcomm) := by
  let sub : Fin 2 → Fin 2 → Fin 2 := fun x y ↦ if x ≤ y then 0 else x
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hbck1 : ∀ x y z : Fin 2, sub (sub (sub x y) (sub x z)) (sub z y) = 0 := by
    dsimp only [sub]
    decide
  have hbck4 : ∀ x : Fin 2, sub 0 x = 0 := by
    dsimp only [sub]
    decide
  have hsub0 : ∀ x : Fin 2, sub x 0 = x := by
    dsimp only [sub]
    decide
  have hcomm : ∀ x y : Fin 2, sub x (sub x y) = sub y (sub y x) := by
    dsimp only [sub]
    decide
  have hbckSub10 :
      @bckSub (Fin 2)
          (cornishCommSubtractiveBCKAlgebra (Fin 2) sub hbck1 hbck4 hsub0 hcomm) 1 0 = 1 := by
    change sub 1 0 = 1
    dsimp only [sub]
    decide
  exact ⟨h01, hbck1, hbck4, hsub0, hcomm, hbckSub10,
    cornishCommSubtractiveBCKAlgebra_isCommutative (Fin 2) sub hbck1 hbck4 hsub0 hcomm⟩

end MeetAndCommutativity

section HomomorphismsCongruencesAndIdeals

/-- Line 194: any function `f : A → B` preserving `bckSub` automatically preserves `0` by
(BCK3). -/
theorem map_zero_of_map_bckSub {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (f : A → B) (hf : ∀ x y : A, f (bckSub x y) = bckSub (f x) (f y)) : f 0 = 0 := by
  calc f 0 = f (bckSub 0 0) := by rw [bckSub_self]
    _ = bckSub (f 0) (f 0) := hf 0 0
    _ = 0 := bckSub_self (f 0)

/-- Constructor for `BCKHom` from `bckSub`-preservation alone (lines 194–195). -/
def BCKHom.ofMapBckSub {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (f : A → B) (hf : ∀ x y : A, f (bckSub x y) = bckSub (f x) (f y)) : BCKHom A B where
  toFun := f
  map_zero' := map_zero_of_map_bckSub f hf
  map_bckSub' := hf

@[simp]
theorem BCKHom.ofMapBckSub_apply {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (f : A → B) (hf : ∀ x y : A, f (bckSub x y) = bckSub (f x) (f y)) (x : A) :
    BCKHom.ofMapBckSub f hf x = f x := by
  rfl

/-- Line 195: membership in the kernel ideal $\ker(f) = \{x \in A \mid f(x) = 0\}$. -/
theorem bckHom_mem_ker_recall {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (f : BCKHom A B) (x : A) : x ∈ BCKIdeal.ker f ↔ f x = 0 :=
  BCKIdeal.mem_ker

/-- A congruence on a subtractive BCK-algebra `A`: an equivalence relation compatible with
`bckSub` (lines 196–205). -/
structure BCKCongr (A : Type*) [SubtractiveBCKAlgebra A] extends Setoid A where
  /-- Compatibility of `r` with `bckSub`. -/
  bckSub_congr : ∀ {x₁ x₂ y₁ y₂ : A}, r x₁ x₂ → r y₁ y₂ → r (bckSub x₁ y₁) (bckSub x₂ y₂)

namespace BCKCongr

variable {A : Type*} [SubtractiveBCKAlgebra A]

@[ext]
theorem ext {θ₁ θ₂ : BCKCongr A} (h : ∀ x y : A, θ₁.r x y ↔ θ₂.r x y) : θ₁ = θ₂ := by
  cases θ₁ with
  | mk s₁ h₁ =>
    cases θ₂ with
    | mk s₂ h₂ =>
      have hs : s₁ = s₂ := by
        cases s₁; cases s₂
        congr 1
        funext x y
        exact propext (h x y)
      subst hs
      rfl

/-- Lines 196–205: the $0$-class $[0]_\theta = \{x \in A \mid x \equiv_\theta 0\}$ of any
BCK-congruence $\theta$ is an ideal of `A`. -/
def zeroClassIdeal (θ : BCKCongr A) : BCKIdeal A where
  carrier := {x : A | θ.r x 0}
  zero_mem' := θ.iseqv.refl 0
  mem_of_bckSub_mem' {x y} hxy hy := by
    have hcon : θ.r (bckSub x y) (bckSub x 0) := θ.bckSub_congr (θ.iseqv.refl x) hy
    rw [bckSub_zero] at hcon
    exact θ.iseqv.trans (θ.iseqv.symm hcon) hxy

@[simp]
theorem mem_zeroClassIdeal {θ : BCKCongr A} {x : A} : x ∈ θ.zeroClassIdeal ↔ θ.r x 0 :=
  Iff.rfl

end BCKCongr

/-- Lemma (lines 213–216): the ideal congruence $\theta_I$ associated to an ideal `I`, defined
by $x \,\theta_I\, y \iff x \cdot y \in I \land y \cdot x \in I$. -/
def idealCongr {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) : BCKCongr A where
  toSetoid := BCKIdeal.congr I
  bckSub_congr hx hy := BCKIdeal.Quotient.bckSub_congr I hx hy

@[simp]
theorem idealCongr_r {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) (x y : A) :
    (idealCongr I).r x y ↔ bckSub x y ∈ I ∧ bckSub y x ∈ I :=
  Iff.rfl

/-- Lemma (lines 213–216): the $0$-class ideal of $\theta_I$ equals `I`. -/
@[simp]
theorem idealCongr_zeroClass {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    (idealCongr I).zeroClassIdeal = I := by
  ext x
  simp only [BCKCongr.mem_zeroClassIdeal, idealCongr_r, bckSub_zero, zero_bckSub, I.zero_mem,
    and_true]

/-- Line 228: every congruence $\theta$ is contained in $\theta_{[0]_\theta}$. -/
theorem bckCongr_le_idealCongr_zeroClass {A : Type*} [SubtractiveBCKAlgebra A]
    (θ : BCKCongr A) {x y : A} (h : θ.r x y) :
    (idealCongr θ.zeroClassIdeal).r x y := by
  refine ⟨?_, ?_⟩
  · change θ.r (bckSub x y) 0
    have h1 := θ.bckSub_congr h (θ.iseqv.refl y)
    rwa [bckSub_self] at h1
  · change θ.r (bckSub y x) 0
    have h2 := θ.bckSub_congr (θ.iseqv.refl y) h
    rwa [bckSub_self] at h2

/-- A *relative BCK-congruence* on `A` (lines 230–236): a BCK-congruence `θ` whose quotient
`A / θ` satisfies (BCK5), equivalently $x \cdot y \equiv_\theta 0$ and
$y \cdot x \equiv_\theta 0$ imply $x \equiv_\theta y$. -/
structure RelBCKCongr (A : Type*) [SubtractiveBCKAlgebra A] extends BCKCongr A where
  /-- Quotient (BCK5) condition: $x \cdot y \equiv_\theta 0$ and $y \cdot x \equiv_\theta 0$
  imply $x \equiv_\theta y$. -/
  bck5 : ∀ {x y : A}, r (bckSub x y) 0 → r (bckSub y x) 0 → r x y

namespace RelBCKCongr

variable {A : Type*} [SubtractiveBCKAlgebra A]

@[ext]
theorem ext {θ₁ θ₂ : RelBCKCongr A} (h : ∀ x y : A, θ₁.r x y ↔ θ₂.r x y) : θ₁ = θ₂ := by
  cases θ₁ with
  | mk c₁ h₁ =>
    cases θ₂ with
    | mk c₂ h₂ =>
      have hc : c₁ = c₂ := BCKCongr.ext h
      subst hc
      rfl

/-- The $0$-class ideal $[0]_\theta$ of a relative BCK-congruence $\theta$. -/
def zeroClassIdeal (θ : RelBCKCongr A) : BCKIdeal A :=
  θ.toBCKCongr.zeroClassIdeal

theorem zeroClassIdeal_def (θ : RelBCKCongr A) :
    θ.zeroClassIdeal = θ.toBCKCongr.zeroClassIdeal := by
  rfl

@[simp]
theorem mem_zeroClassIdeal {θ : RelBCKCongr A} {x : A} : x ∈ θ.zeroClassIdeal ↔ θ.r x 0 :=
  Iff.rfl

/-- Equivalence between the `bck5` field of `RelBCKCongr` and (BCK5) on the quotient algebra
`(Quotient θ.toSetoid, ⟦0⟧, Quotient.lift₂ bckSub ...)`. -/
theorem bck5_iff_quotient_bck5 (θ : BCKCongr A) :
    (∀ {x y : A}, θ.r (bckSub x y) 0 → θ.r (bckSub y x) 0 → θ.r x y) ↔
      ∀ q₁ q₂ : Quotient θ.toSetoid,
        Quotient.lift₂ (fun x y ↦ Quotient.mk θ.toSetoid (bckSub x y))
          (fun _ _ _ _ hx hy ↦ Quotient.sound (θ.bckSub_congr hx hy)) q₁ q₂ =
            Quotient.mk θ.toSetoid 0 →
        Quotient.lift₂ (fun x y ↦ Quotient.mk θ.toSetoid (bckSub x y))
          (fun _ _ _ _ hx hy ↦ Quotient.sound (θ.bckSub_congr hx hy)) q₂ q₁ =
            Quotient.mk θ.toSetoid 0 →
        q₁ = q₂ := by
  constructor
  · intro h q₁ q₂ h12 h21
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy hyx ↦ ?_) h12 h21
    exact Quotient.sound (h (Quotient.exact hxy) (Quotient.exact hyx))
  · intro h x y hxy hyx
    exact Quotient.exact (h (Quotient.mk θ.toSetoid x) (Quotient.mk θ.toSetoid y)
      (Quotient.sound hxy) (Quotient.sound hyx))

/-- Every relative BCK-congruence $\theta$ equips the quotient `Quotient θ.toSetoid` with a
canonical `SubtractiveBCKAlgebra` structure (lines 232–233). -/
instance instSubtractiveBCKAlgebra (θ : RelBCKCongr A) :
    SubtractiveBCKAlgebra (Quotient θ.toSetoid) where
  zero := Quotient.mk θ.toSetoid 0
  le := Quotient.lift₂ (fun x y ↦ θ.r (bckSub x y) 0) fun _ _ _ _ hx hy ↦ propext ⟨
    fun h ↦ θ.iseqv.trans (θ.iseqv.symm (θ.bckSub_congr hx hy)) h,
    fun h ↦ θ.iseqv.trans (θ.bckSub_congr hx hy) h⟩
  bckSub := Quotient.map₂ bckSub fun _ _ hx _ _ hy ↦ θ.bckSub_congr hx hy
  bckSub_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
    Quotient.sound (by rw [bckSub_trans]; exact θ.iseqv.refl 0)
  bckSub_bckSub_self q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    Quotient.sound (by rw [bckSub_bckSub_self]; exact θ.iseqv.refl 0)
  bckSub_self q := Quotient.inductionOn q fun x ↦
    Quotient.sound (by rw [bckSub_self]; exact θ.iseqv.refl 0)
  zero_bckSub q := Quotient.inductionOn q fun x ↦
    Quotient.sound (by rw [zero_bckSub]; exact θ.iseqv.refl 0)
  bckSub_antisymm {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun x y hxy hyx ↦
    Quotient.sound (θ.bck5 (Quotient.exact hxy) (Quotient.exact hyx))
  le_iff_bckSub_eq_zero q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    (@Quotient.eq A θ.toSetoid (bckSub x y) 0).symm

@[simp]
theorem quotient_zero (θ : RelBCKCongr A) :
    (0 : Quotient θ.toSetoid) = Quotient.mk θ.toSetoid 0 := rfl

@[simp]
theorem quotient_bckSub (θ : RelBCKCongr A) (x y : A) :
    bckSub (Quotient.mk θ.toSetoid x) (Quotient.mk θ.toSetoid y) =
      Quotient.mk θ.toSetoid (bckSub x y) := rfl

@[simp]
theorem quotient_le_iff (θ : RelBCKCongr A) (x y : A) :
    Quotient.mk θ.toSetoid x ≤ Quotient.mk θ.toSetoid y ↔ θ.r (bckSub x y) 0 := Iff.rfl

/-- Canonical quotient homomorphism $A \to A / \theta$ for a relative BCK-congruence $\theta$. -/
def quotientMk (θ : RelBCKCongr A) : BCKHom A (Quotient θ.toSetoid) where
  toFun := Quotient.mk θ.toSetoid
  map_zero' := rfl
  map_bckSub' _ _ := rfl

@[simp]
theorem quotientMk_apply (θ : RelBCKCongr A) (x : A) :
    θ.quotientMk x = Quotient.mk θ.toSetoid x := by
  rfl

theorem quotientMk_surjective (θ : RelBCKCongr A) : Function.Surjective θ.quotientMk :=
  Quotient.mk_surjective

theorem quotientMk_eq_zero_iff (θ : RelBCKCongr A) (x : A) :
    θ.quotientMk x = 0 ↔ θ.r x 0 :=
  @Quotient.eq A θ.toSetoid x 0

theorem ker_quotientMk (θ : RelBCKCongr A) : BCKIdeal.ker θ.quotientMk = θ.zeroClassIdeal := by
  ext x
  simp only [BCKIdeal.mem_ker, quotientMk_eq_zero_iff, mem_zeroClassIdeal]

instance instPartialOrder : PartialOrder (RelBCKCongr A) where
  le θ₁ θ₂ := ∀ x y : A, θ₁.r x y → θ₂.r x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ x y h := h₂₃ x y (h₁₂ x y h)
  le_antisymm _ _ h₁₂ h₂₁ := RelBCKCongr.ext fun x y ↦ ⟨h₁₂ x y, h₂₁ x y⟩

theorem le_def {θ₁ θ₂ : RelBCKCongr A} : θ₁ ≤ θ₂ ↔ ∀ x y : A, θ₁.r x y → θ₂.r x y := Iff.rfl

instance instInfSet : InfSet (RelBCKCongr A) where
  sInf 𝒮 :=
    { r x y := ∀ θ ∈ 𝒮, θ.r x y
      iseqv :=
        { refl x θ _ := θ.iseqv.refl x
          symm h θ hθ := θ.iseqv.symm (h θ hθ)
          trans h₁ h₂ θ hθ := θ.iseqv.trans (h₁ θ hθ) (h₂ θ hθ) }
      bckSub_congr hx hy θ hθ := θ.bckSub_congr (hx θ hθ) (hy θ hθ)
      bck5 hxy hyx θ hθ := θ.bck5 (hxy θ hθ) (hyx θ hθ) }

@[simp]
theorem sInf_r {𝒮 : Set (RelBCKCongr A)} {x y : A} :
    (sInf 𝒮).r x y ↔ ∀ θ ∈ 𝒮, θ.r x y := Iff.rfl

instance instSupSet : SupSet (RelBCKCongr A) where
  sSup 𝒮 := sInf {η : RelBCKCongr A | ∀ θ ∈ 𝒮, θ ≤ η}

instance instTop : Top (RelBCKCongr A) where
  top :=
    { r _ _ := True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      bckSub_congr _ _ := trivial
      bck5 _ _ := trivial }

instance instBot : Bot (RelBCKCongr A) where
  bot :=
    { r x y := x = y
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      bckSub_congr hx hy := by rw [hx, hy]
      bck5 := @bckSub_antisymm A _ }

instance instMin : Min (RelBCKCongr A) where
  min θ₁ θ₂ :=
    { r x y := θ₁.r x y ∧ θ₂.r x y
      iseqv :=
        { refl x := ⟨θ₁.iseqv.refl x, θ₂.iseqv.refl x⟩
          symm h := ⟨θ₁.iseqv.symm h.1, θ₂.iseqv.symm h.2⟩
          trans h₁ h₂ := ⟨θ₁.iseqv.trans h₁.1 h₂.1, θ₂.iseqv.trans h₁.2 h₂.2⟩ }
      bckSub_congr hx hy := ⟨θ₁.bckSub_congr hx.1 hy.1, θ₂.bckSub_congr hx.2 hy.2⟩
      bck5 hxy hyx := ⟨θ₁.bck5 hxy.1 hyx.1, θ₂.bck5 hxy.2 hyx.2⟩ }

@[simp]
theorem inf_r {θ₁ θ₂ : RelBCKCongr A} {x y : A} :
    (θ₁ ⊓ θ₂).r x y ↔ θ₁.r x y ∧ θ₂.r x y := Iff.rfl

@[simp]
theorem top_r {x y : A} : (⊤ : RelBCKCongr A).r x y ↔ True := Iff.rfl

@[simp]
theorem bot_r {x y : A} : (⊥ : RelBCKCongr A).r x y ↔ x = y := Iff.rfl

instance instCompleteLattice : CompleteLattice (RelBCKCongr A) where
  sup θ₁ θ₂ := sInf {η : RelBCKCongr A | θ₁ ≤ η ∧ θ₂ ≤ η}
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left _ _ _ _ hx _ hη := hη.1 _ _ hx
  le_sup_right _ _ _ _ hx _ hη := hη.2 _ _ hx
  sup_le _ _ _ h₁ h₂ _ _ h := h _ ⟨h₁, h₂⟩
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ _ _ h, h₂ _ _ h⟩
  le_top _ _ _ _ := trivial
  bot_le θ x _ h := h ▸ θ.iseqv.refl x
  isLUB_sSup _ :=
    ⟨fun θ hθ _ _ h _ hη ↦ hη θ hθ _ _ h,
      fun η hη _ _ h ↦ h η hη⟩
  isGLB_sInf _ :=
    ⟨fun θ hθ _ _ h ↦ h θ hθ,
      fun _ hη _ _ h _ hθ ↦ hη hθ _ _ h⟩

end RelBCKCongr

/-- Ideal congruence $I \mapsto \theta_I$ promoted to a relative BCK-congruence. -/
def idealRelCongr {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) : RelBCKCongr A where
  toBCKCongr := idealCongr I
  bck5 {x y} hxy hyx := by
    have hx : bckSub x y ∈ I := by
      have h1 : bckSub (bckSub x y) 0 ∈ I := ((idealCongr_r I (bckSub x y) 0).1 hxy).1
      rwa [bckSub_zero] at h1
    have hy : bckSub y x ∈ I := by
      have h2 : bckSub (bckSub y x) 0 ∈ I := ((idealCongr_r I (bckSub y x) 0).1 hyx).1
      rwa [bckSub_zero] at h2
    exact (idealCongr_r I x y).2 ⟨hx, hy⟩

@[simp]
theorem idealRelCongr_r {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) (x y : A) :
    (idealRelCongr I).r x y ↔ bckSub x y ∈ I ∧ bckSub y x ∈ I :=
  Iff.rfl

@[simp]
theorem idealRelCongr_zeroClass {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    (idealRelCongr I).zeroClassIdeal = I := by
  ext x
  simp only [RelBCKCongr.mem_zeroClassIdeal, idealRelCongr_r, bckSub_zero, zero_bckSub,
    I.zero_mem, and_true]

theorem relBCKCongr_r_iff {A : Type*} [SubtractiveBCKAlgebra A] (θ : RelBCKCongr A) (x y : A) :
    θ.r x y ↔ θ.r (bckSub x y) 0 ∧ θ.r (bckSub y x) 0 := by
  constructor
  · intro h
    exact bckCongr_le_idealCongr_zeroClass θ.toBCKCongr h
  · rintro ⟨hxy, hyx⟩
    exact θ.bck5 hxy hyx

theorem relBCKCongr_le_iff_zeroClass {A : Type*} [SubtractiveBCKAlgebra A]
    (θ₁ θ₂ : RelBCKCongr A) :
    θ₁ ≤ θ₂ ↔ θ₁.zeroClassIdeal ≤ θ₂.zeroClassIdeal := by
  constructor
  · intro h x hx
    exact h x 0 hx
  · intro h x y hxy
    rcases (relBCKCongr_r_iff θ₁ x y).1 hxy with ⟨h1, h2⟩
    exact (relBCKCongr_r_iff θ₂ x y).2 ⟨h h1, h h2⟩

/-- Proposition (`\cite{BR95}`, Prop. 1(1), lines 230–233): the maps $I \mapsto \theta_I$ and
$\theta \mapsto [0]_\theta$ are mutually inverse order (and lattice) isomorphisms between
$\mathrm{Id}(\mathbf{A})$ and $\mathrm{Con}_{\mathbf{BCK}}(\mathbf{A})$. -/
def idealCongrOrderIso (A : Type*) [SubtractiveBCKAlgebra A] : BCKIdeal A ≃o RelBCKCongr A where
  toFun := idealRelCongr
  invFun := RelBCKCongr.zeroClassIdeal
  left_inv I := idealRelCongr_zeroClass I
  right_inv θ := RelBCKCongr.ext fun x y ↦ by
    rw [idealRelCongr_r]
    exact (relBCKCongr_r_iff θ x y).symm
  map_rel_iff' {I J} := by
    change idealRelCongr I ≤ idealRelCongr J ↔ I ≤ J
    rw [relBCKCongr_le_iff_zeroClass, idealRelCongr_zeroClass, idealRelCongr_zeroClass]

@[simp]
theorem idealCongrOrderIso_apply {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    idealCongrOrderIso A I = idealRelCongr I := by
  rfl

@[simp]
theorem idealCongrOrderIso_symm_apply {A : Type*} [SubtractiveBCKAlgebra A]
    (θ : RelBCKCongr A) :
    (idealCongrOrderIso A).symm θ = θ.zeroClassIdeal := by
  rfl

theorem idealCongrOrderIso_map_sup {A : Type*} [SubtractiveBCKAlgebra A] (I J : BCKIdeal A) :
    idealCongrOrderIso A (I ⊔ J) = idealCongrOrderIso A I ⊔ idealCongrOrderIso A J :=
  OrderIso.map_sup (idealCongrOrderIso A) I J

theorem idealCongrOrderIso_map_inf {A : Type*} [SubtractiveBCKAlgebra A] (I J : BCKIdeal A) :
    idealCongrOrderIso A (I ⊓ J) = idealCongrOrderIso A I ⊓ idealCongrOrderIso A J :=
  OrderIso.map_inf (idealCongrOrderIso A) I J

/-- Proposition (`\cite{BR95}`, Prop. 1(2), line 234): any subtractive BCK-algebra `A` is
relatively $0$-regular: two relative BCK-congruences with the same $0$-class are equal. -/
theorem relBCKCongr_zero_regular {A : Type*} [SubtractiveBCKAlgebra A] :
    ∀ θ₁ θ₂ : RelBCKCongr A, (∀ x : A, θ₁.r x 0 ↔ θ₂.r x 0) → θ₁ = θ₂ := by
  intro θ₁ θ₂ h
  apply RelBCKCongr.ext
  intro x y
  rw [relBCKCongr_r_iff θ₁, relBCKCongr_r_iff θ₂, h (bckSub x y), h (bckSub y x)]

/-- Compatibility between `BCKIdeal.Quotient I` and `Quotient (idealRelCongr I).toSetoid`
(line 238): canonical mutually inverse BCK-homomorphisms between $A / \theta_I$ and $A / I$. -/
def idealRelCongrToIdealQuotient {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    BCKHom (Quotient (idealRelCongr I).toSetoid) (BCKIdeal.Quotient I) where
  toFun := Quotient.lift (BCKIdeal.Quotient.mk I) fun x y hxy ↦
    (BCKIdeal.Quotient.mk_eq_mk_iff I x y).2 ((idealRelCongr_r I x y).1 hxy)
  map_zero' := rfl
  map_bckSub' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    change BCKIdeal.Quotient.mk I (bckSub x y) =
      bckSub (BCKIdeal.Quotient.mk I x) (BCKIdeal.Quotient.mk I y)
    exact (BCKIdeal.Quotient.mk I).map_bckSub x y

/-- Inverse BCK-homomorphism from `BCKIdeal.Quotient I` to `Quotient (idealRelCongr I).toSetoid`
(line 238). -/
def idealQuotientToRelCongr {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    BCKHom (BCKIdeal.Quotient I) (Quotient (idealRelCongr I).toSetoid) :=
  BCKIdeal.Quotient.lift I (idealRelCongr I).quotientMk fun x hx ↦ by
    rw [SetLike.mem_coe, BCKIdeal.mem_ker, RelBCKCongr.quotientMk_eq_zero_iff,
      idealRelCongr_r, bckSub_zero, zero_bckSub]
    exact ⟨hx, I.zero_mem⟩

theorem idealRelCongr_quotient_left_inv {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A)
    (q : Quotient (idealRelCongr I).toSetoid) :
    idealQuotientToRelCongr I (idealRelCongrToIdealQuotient I q) = q := by
  rcases (idealRelCongr I).quotientMk_surjective q with ⟨x, rfl⟩
  rfl

theorem idealRelCongr_quotient_right_inv {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A)
    (q : BCKIdeal.Quotient I) :
    idealRelCongrToIdealQuotient I (idealQuotientToRelCongr I q) = q := by
  rcases BCKIdeal.Quotient.mk_surjective I q with ⟨x, rfl⟩
  rfl

/-- Lemma (`\label{ideals are downsets}`, lines 240–242): every ideal of `A` is a downset
(`IsLowerSet`). -/
theorem ideal_isLowerSet {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    IsLowerSet (I : Set A) :=
  fun _ _ hba ha ↦ I.mem_of_le hba ha

/-- Lemma (`\label{ideals are downsets}`, lines 240–242): every ideal of `A` is a subalgebra. -/
theorem ideal_isSubalgebra {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    ∃ S : BCKSubalgebra A, (S : Set A) = I := by
  refine ⟨⟨I, I.zero_mem, fun {x y} hx _ ↦ ?_⟩, rfl⟩
  exact ideal_isLowerSet I (bckSub_le_self x y) hx

theorem ideal_bckSub_mem_recall {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) : bckSub x y ∈ I :=
  I.bckSub_mem hx hy

/-- Theorem (`\label{ideal gen}`, lines 251–256; `\cite[Thm 3]{it76}`): elementwise
characterization of the ideal `(S]` generated by a subset `S ⊆ A`. -/
theorem ideal_closure_mem_iff {A : Type*} [SubtractiveBCKAlgebra A] (S : Set A) (x : A) :
    x ∈ BCKIdeal.closure S ↔
      ∃ l : List A, (∀ s ∈ l, s ∈ S) ∧ l.foldl bckSub x = 0 :=
  BCKIdeal.mem_closure_iff

end HomomorphismsCongruencesAndIdeals

end

end Papers.arxiv_2507_08976
