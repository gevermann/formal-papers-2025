module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2501_00489.CanonicalModel
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Fin.Basic

/-!
# Many-Valued Modal Logic: Duality of Necessity and Possibility via Negation

Order-reversing involution `orderDualNeg` on finite linear truth-value orders, syntactic and
semantic characterization of De Morgan duality between $\Box$ and $\Diamond$ via a unary negation
connective, redundancy of rule `(mvk2)` in the presence of duality axioms, mutual inter-derivability
of the paired modal extension axioms, and canonical three-valued benchmarks for Karniel and
Kaminski's many-valued modal logics, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.orderDualNeg`,
  `Papers.arxiv_2501_00489.orderDualNeg_involutive`,
  `Papers.arxiv_2501_00489.eq_orderDualNeg_of_involutive_antitone`,
  `Papers.arxiv_2501_00489.orderDualNeg_finInf`,
  `Papers.arxiv_2501_00489.orderDualNeg_finSup`: canonical order-dual negation on finite linear
  orders, uniqueness among involutive antitone maps, and De Morgan extrema commutation.
- `Papers.arxiv_2501_00489.negFormula`, `Papers.arxiv_2501_00489.negTable`,
  `Papers.arxiv_2501_00489.dualitySeq₁`, `Papers.arxiv_2501_00489.dualitySeq₂`,
  `Papers.arxiv_2501_00489.negTableAxiom`,
  `Papers.arxiv_2501_00489.mvkDerivable_negTableAxiom_of_eq`: unary negation syntax, duality
  sequents, and truth-table axioms.
- `Papers.arxiv_2501_00489.example23_neg_symm`,
  `Papers.arxiv_2501_00489.dualitySeq₁_rev_derivable`,
  `Papers.arxiv_2501_00489.dualitySeq₂_rev_derivable`,
  `Papers.arxiv_2501_00489.duality_derivable_iff_neg_eq`: symmetric negation sequents,
  reversal derivations, and iff characterization of modal De Morgan duality.
- `Papers.arxiv_2501_00489.DerivableNoMvk2`,
  `Papers.arxiv_2501_00489.duality₁Axioms`,
  `Papers.arxiv_2501_00489.neg_box_neg_step_noMvk2`,
  `Papers.arxiv_2501_00489.derivable_iff_derivableNoMvk2_of_duality₁`,
  `Papers.arxiv_2501_00489.extReflAxioms₁`, `Papers.arxiv_2501_00489.extReflAxioms₂`,
  `Papers.arxiv_2501_00489.extTransAxioms₁`, `Papers.arxiv_2501_00489.extTransAxioms₂`,
  `Papers.arxiv_2501_00489.extSymmAxioms₁`, `Papers.arxiv_2501_00489.extSymmAxioms₂`,
  `Papers.arxiv_2501_00489.extEuclidAxioms₁`, `Papers.arxiv_2501_00489.extEuclidAxioms₂`:
  redundancy of rule `(mvk2)` and mutual derivability of paired extension axioms.

## Source correspondence

- Section 6: duality sequents (eq. 34 `\label{eq: duality 1}` and eq. 35
  `\label{eq: duality 2}`), negation truth table (eq. 36 `\label{eq: neg}`), Example 26
  (`\label{e: neg}`, eq. 37 `\label{eq: neg example}`), Remark 27,
  Theorem 28, and Remark 29.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP uW

section OrderDualNegation

variable {V : Type uV} [LinearOrder V] [Fintype V]

/-- Canonical order-dual negation on a finite linearly ordered truth-value type `V`, mapping the
$k$-th element to the $(n - k + 1)$-th element via `Fintype.orderIsoFinOfCardEq` and `Fin.rev`. -/
def orderDualNeg (k : V) : V :=
  let e := Fintype.orderIsoFinOfCardEq V rfl
  e (Fin.rev (e.symm k))

/-- Definitional expansion of `orderDualNeg`. -/
lemma orderDualNeg_def (k : V) :
    orderDualNeg k =
      let e := Fintype.orderIsoFinOfCardEq V rfl
      e (Fin.rev (e.symm k)) := rfl

/-- `orderDualNeg` is an involution on `V`. -/
theorem orderDualNeg_involutive : Function.Involutive (orderDualNeg (V := V)) := by
  intro k
  simp [orderDualNeg_def]

@[simp, grind =]
theorem orderDualNeg_orderDualNeg (k : V) : orderDualNeg (orderDualNeg k) = k :=
  orderDualNeg_involutive k

theorem orderDualNeg_injective : Function.Injective (orderDualNeg (V := V)) :=
  orderDualNeg_involutive.injective

theorem orderDualNeg_surjective : Function.Surjective (orderDualNeg (V := V)) :=
  orderDualNeg_involutive.surjective

theorem orderDualNeg_bijective : Function.Bijective (orderDualNeg (V := V)) :=
  orderDualNeg_involutive.bijective

theorem orderDualNeg_eq_iff {a b : V} : orderDualNeg a = b ↔ a = orderDualNeg b :=
  orderDualNeg_involutive.eq_iff

@[simp]
theorem orderDualNeg_inj {a b : V} : orderDualNeg a = orderDualNeg b ↔ a = b :=
  orderDualNeg_injective.eq_iff

@[simp, grind =]
theorem orderDualNeg_le_orderDualNeg_iff {a b : V} :
    orderDualNeg b ≤ orderDualNeg a ↔ a ≤ b := by
  let e := Fintype.orderIsoFinOfCardEq V rfl
  change e (Fin.rev (e.symm b)) ≤ e (Fin.rev (e.symm a)) ↔ a ≤ b
  rw [e.le_iff_le, Fin.rev_le_rev, e.symm.le_iff_le]

@[simp, grind =]
theorem orderDualNeg_lt_orderDualNeg_iff {a b : V} :
    orderDualNeg b < orderDualNeg a ↔ a < b := by
  let e := Fintype.orderIsoFinOfCardEq V rfl
  change e (Fin.rev (e.symm b)) < e (Fin.rev (e.symm a)) ↔ a < b
  rw [e.lt_iff_lt, Fin.rev_lt_rev, e.symm.lt_iff_lt]

theorem orderDualNeg_strictAnti : StrictAnti (orderDualNeg (V := V)) :=
  fun _ _ h ↦ orderDualNeg_lt_orderDualNeg_iff.mpr h

theorem orderDualNeg_anti : Antitone (orderDualNeg (V := V)) :=
  orderDualNeg_strictAnti.antitone

theorem orderDualNeg_le_iff {a b : V} : orderDualNeg a ≤ b ↔ orderDualNeg b ≤ a := by
  rw [← orderDualNeg_le_orderDualNeg_iff, orderDualNeg_orderDualNeg]

theorem le_orderDualNeg_iff {a b : V} : a ≤ orderDualNeg b ↔ b ≤ orderDualNeg a := by
  rw [← orderDualNeg_le_orderDualNeg_iff, orderDualNeg_orderDualNeg]

theorem orderDualNeg_lt_iff {a b : V} : orderDualNeg a < b ↔ orderDualNeg b < a := by
  rw [← orderDualNeg_lt_orderDualNeg_iff, orderDualNeg_orderDualNeg]

theorem lt_orderDualNeg_iff {a b : V} : a < orderDualNeg b ↔ b < orderDualNeg a := by
  rw [← orderDualNeg_lt_orderDualNeg_iff, orderDualNeg_orderDualNeg]

section Bounded

variable [BoundedOrder V]

@[simp]
theorem orderDualNeg_top : orderDualNeg (⊤ : V) = ⊥ := by
  have _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.orderIsoFinOfCardEq V rfl
  change e (Fin.rev (e.symm ⊤)) = ⊥
  rw [e.symm.map_top, Fin.rev_top, e.map_bot]

@[simp]
theorem orderDualNeg_bot : orderDualNeg (⊥ : V) = ⊤ := by
  rw [← orderDualNeg_top (V := V), orderDualNeg_orderDualNeg]

@[simp]
theorem orderDualNeg_ne_top_iff {k : V} : orderDualNeg k ≠ ⊤ ↔ k ≠ ⊥ := by
  rw [ne_eq, orderDualNeg_eq_iff, orderDualNeg_top, ne_eq]

@[simp]
theorem orderDualNeg_ne_bot_iff {k : V} : orderDualNeg k ≠ ⊥ ↔ k ≠ ⊤ := by
  rw [ne_eq, orderDualNeg_eq_iff, orderDualNeg_bot, ne_eq]

/-- `orderDualNeg` commutes with `finInf` by turning it into `finSup` of the negated image. -/
theorem orderDualNeg_finInf (T : Set V) :
    orderDualNeg (finInf T) = finSup (orderDualNeg '' T) := by
  refine (finSup_eq_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact orderDualNeg_le_orderDualNeg_iff.mpr (finInf_le_of_mem hx)
  · intro hne
    have htop : finInf T ≠ ⊤ := orderDualNeg_ne_bot_iff.mp hne
    exact ⟨finInf T, (finInf_eq_iff.mp rfl).2 htop, rfl⟩

/-- `orderDualNeg` commutes with `finSup` by turning it into `finInf` of the negated image. -/
theorem orderDualNeg_finSup (T : Set V) :
    orderDualNeg (finSup T) = finInf (orderDualNeg '' T) := by
  refine (finInf_eq_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact orderDualNeg_le_orderDualNeg_iff.mpr (le_finSup_of_mem hx)
  · intro hne
    have hbot : finSup T ≠ ⊥ := orderDualNeg_ne_top_iff.mp hne
    exact ⟨finSup T, (finSup_eq_iff.mp rfl).2 hbot, rfl⟩

end Bounded

private theorem finset_card_filter_lt_eq_val {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun x : Fin m ↦ x < j)).card = j.1 := by
  rw [← Fintype.card_fin j.1, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun y _ ↦ ⟨⟨y.1, y.2.trans j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)

private theorem orderIso_fin_self_eq {m : ℕ} (φ : Fin m ≃o Fin m) (i : Fin m) : φ i = i := by
  apply Fin.ext
  have himg : (Finset.univ.filter (fun x : Fin m ↦ x < i)).image φ =
      Finset.univ.filter (fun y : Fin m ↦ y < φ i) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact φ.lt_iff_lt.mpr hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      simpa using φ.lt_iff_lt.mp (by simpa using hy)
  have hcard : (Finset.univ.filter (fun y : Fin m ↦ y < φ i)).card =
      (Finset.univ.filter (fun x : Fin m ↦ x < i)).card := by
    rw [← himg, Finset.card_image_of_injective _ φ.injective]
  rw [finset_card_filter_lt_eq_val, finset_card_filter_lt_eq_val] at hcard
  exact hcard

/-- On `Fin n`, `orderDualNeg` coincides with `Fin.rev`. -/
@[simp]
theorem orderDualNeg_fin {n : ℕ} (k : Fin n) : orderDualNeg k = Fin.rev k := by
  let e : Fin (Fintype.card (Fin n)) ≃o Fin n := Fintype.orderIsoFinOfCardEq (Fin n) rfl
  let c : Fin n ≃o Fin (Fintype.card (Fin n)) := Fin.castOrderIso (Fintype.card_fin n).symm
  let φ : Fin n ≃o Fin n := c.trans e
  have hφ : ∀ i : Fin n, e (c i) = i := fun i ↦ orderIso_fin_self_eq φ i
  have hc : ∀ i : Fin n, e.symm i = c i := by
    intro i
    apply e.injective
    rw [e.apply_symm_apply, hφ i]
  change e (Fin.rev (e.symm k)) = Fin.rev k
  rw [hc k]
  have hrev : Fin.rev (c k) = c (Fin.rev k) := by
    apply Fin.ext
    simp [c, Fin.val_rev]
  rw [hrev, hφ]

/-- Uniqueness of order-dual negation: any involutive antitone function on a finite linear order
equals `orderDualNeg`. -/
theorem eq_orderDualNeg_of_involutive_antitone {f : V → V}
    (hinv : Function.Involutive f) (hanti : Antitone f) :
    f = orderDualNeg := by
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let g : Fin (Fintype.card V) → Fin (Fintype.card V) := fun i ↦ e.symm (f (e i))
  have hg_inv : Function.Involutive g := fun i ↦ by simp [g, hinv (e i)]
  have hg_strictAnti : StrictAnti g := by
    intro a b hab
    have hle : f (e b) ≤ f (e a) := hanti (e.strictMono hab).le
    have hne : f (e b) ≠ f (e a) := fun heq ↦
      hab.ne (e.injective (hinv.injective heq.symm))
    exact e.symm.strictMono (lt_of_le_of_ne hle hne)
  have hg_eq : ∀ i : Fin (Fintype.card V), g i = Fin.rev i := by
    intro i
    apply Fin.ext
    have himg1 : (Finset.univ.filter (fun x ↦ i < x)).image g =
        Finset.univ.filter (fun y ↦ y < g i) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hg_strictAnti hx
      · intro hy
        refine ⟨g y, ?_, hg_inv y⟩
        by_contra hnot
        have hle : g y ≤ i := not_lt.mp hnot
        rcases hle.lt_or_eq with hlt | heq
        · exact absurd (hg_strictAnti hlt) (not_lt_of_gt (by simpa [hg_inv y] using hy))
        · exact hy.ne (by rw [← heq, hg_inv y])
    have himg2 : (Finset.univ.filter (fun x ↦ i < x)).image Fin.rev =
        Finset.univ.filter (fun y ↦ y < Fin.rev i) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Fin.rev_lt_rev.mpr hx
      · intro hy
        exact ⟨Fin.rev y, Fin.lt_rev_iff.mp hy, Fin.rev_rev y⟩
    have hc1 : (Finset.univ.filter (fun y ↦ y < g i)).card =
        (Finset.univ.filter (fun x ↦ i < x)).card := by
      rw [← himg1, Finset.card_image_of_injective _ hg_inv.injective]
    have hc2 : (Finset.univ.filter (fun y ↦ y < Fin.rev i)).card =
        (Finset.univ.filter (fun x ↦ i < x)).card := by
      rw [← himg2, Finset.card_image_of_injective _ Fin.rev_injective]
    simpa [finset_card_filter_lt_eq_val] using hc1.trans hc2.symm
  funext k
  calc
    f k = f (e (e.symm k)) := by simp
    _ = e (g (e.symm k)) := by simp [g]
    _ = e (Fin.rev (e.symm k)) := by rw [hg_eq]
    _ = orderDualNeg k := rfl

end OrderDualNegation

section NegationSyntaxAndAxioms

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Syntactic application of a unary connective `c : S.Conn` (with `hc : S.arity c = 1`) to a
formula `φ`. -/
def negFormula (c : S.Conn) (_hc : S.arity c = 1) (φ : Formula S P) : Formula S P :=
  .conn c (fun _ ↦ φ)

/-- Definitional expansion of `negFormula`. -/
lemma negFormula_def (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) :
    negFormula c hc φ = .conn c (fun _ ↦ φ) := rfl

/-- Unary truth-table function $V \to V$ induced by a unary connective `c : S.Conn`. -/
def negTable (S : PropSignature.{uC, uV} V) (c : S.Conn) (_hc : S.arity c = 1) (k : V) : V :=
  S.table c (fun _ ↦ k)

/-- Definitional expansion of `negTable`. -/
lemma negTable_def (S : PropSignature.{uC, uV} V) (c : S.Conn) (hc : S.arity c = 1) (k : V) :
    negTable S c hc k = S.table c (fun _ ↦ k) := rfl

/-- First modal De Morgan duality sequent `(\Diamond \varphi, k) \rightarrow (\neg\Box\neg \varphi,
k)`. -/
def dualitySeq₁ (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) : Sequent S P :=
  Sequent.singleton (.dia φ, k) (negFormula c hc (.box (negFormula c hc φ)), k)

/-- Definitional expansion of `dualitySeq₁`. -/
lemma dualitySeq₁_def (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) :
    dualitySeq₁ c hc φ k =
      Sequent.singleton (.dia φ, k) (negFormula c hc (.box (negFormula c hc φ)), k) := rfl

/-- Second modal De Morgan duality sequent `(\Box \varphi, k) \rightarrow (\neg\Diamond\neg \varphi,
k)`. -/
def dualitySeq₂ (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) : Sequent S P :=
  Sequent.singleton (.box φ, k) (negFormula c hc (.dia (negFormula c hc φ)), k)

/-- Definitional expansion of `dualitySeq₂`. -/
lemma dualitySeq₂_def (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) :
    dualitySeq₂ c hc φ k =
      Sequent.singleton (.box φ, k) (negFormula c hc (.dia (negFormula c hc φ)), k) := rfl

/-- The set of all instances of the first modal De Morgan duality sequent `dualitySeq₁`. -/
def duality₁Axioms (c : S.Conn) (hc : S.arity c = 1) : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = dualitySeq₁ c hc φ k}

/-- Definitional expansion of `duality₁Axioms`. -/
lemma duality₁Axioms_def (c : S.Conn) (hc : S.arity c = 1) :
    (duality₁Axioms c hc : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = dualitySeq₁ c hc φ k} := rfl

@[simp, grind =]
theorem mem_duality₁Axioms_iff {c : S.Conn} {hc : S.arity c = 1} {s : Sequent S P} :
    s ∈ (duality₁Axioms c hc : Set (Sequent S P)) ↔
      ∃ (φ : Formula S P) (k : V), s = dualitySeq₁ c hc φ k := Iff.rfl

/-- Truth-table axiom sequent `(\varphi, k) \rightarrow (\neg\varphi, \mathrm{orderDualNeg}\; k)`
for an order-dual unary negation connective. -/
def negTableAxiom [LinearOrder V] [Fintype V]
    (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) : Sequent S P :=
  Sequent.singleton (φ, k) (negFormula c hc φ, orderDualNeg k)

/-- Definitional expansion of `negTableAxiom`. -/
lemma negTableAxiom_def [LinearOrder V] [Fintype V]
    (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V) :
    negTableAxiom c hc φ k = Sequent.singleton (φ, k) (negFormula c hc φ, orderDualNeg k) := rfl

@[simp, grind =]
theorem KripkeModel.eval_negFormula [LinearOrder V] [Fintype V] [BoundedOrder V]
    (M : KripkeModel.{uW} S P) (c : S.Conn) (hc : S.arity c = 1)
    (φ : Formula S P) (u : M.World) :
    M.eval (negFormula c hc φ) u = negTable S c hc (M.eval φ u) := by
  rw [negFormula_def, KripkeModel.eval_conn, negTable_def]

section TableDerivability

variable [LinearOrder V] [Fintype V] [BoundedOrder V]

/-- When `negTable S c hc = orderDualNeg`, the negation truth-table axiom is derivable from any
`(Ax, Th)`. -/
theorem derivable_negTableAxiom_of_eq {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    Derivable Ax Th (negTableAxiom c hc φ k) := by
  refine (Derivable.table c (fun _ ↦ φ) (fun _ ↦ k)).cast ?_ ?_
  · rw [negTableAxiom_def, Sequent.antecedent_singleton]
    ext lf
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hc ▸ Nat.zero_lt_one⟩, h.symm⟩⟩
  · have hval : S.table c (fun _ ↦ k) = orderDualNeg k :=
      (negTable_def S c hc k).symm.trans (congrFun htbl k)
    simp [negTableAxiom_def, negFormula_def, hval]

/-- When `negTable S c hc = orderDualNeg`, the negation truth-table axiom is `mv-K` derivable. -/
theorem mvkDerivable_negTableAxiom_of_eq
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (∅ : Set (Sequent S P)) (negTableAxiom c hc φ k) :=
  derivable_negTableAxiom_of_eq c hc htbl φ k

end TableDerivability

end NegationSyntaxAndAxioms

section DualityTheorems

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

private theorem derivable_singleton_rev_map {Ax Th : Set (Sequent S P)}
    (α β : Formula S P) (f : V → V) (hf : Function.Injective f) (k : V)
    (h : ∀ k' : V, k' ≠ k → Derivable Ax Th (Sequent.singleton (α, k') (β, f k'))) :
    Derivable Ax Th (Sequent.singleton (β, f k) (α, k)) := by
  have hrs : ∀ k' ∈ complSingleton k, (hk' : k' ∈ complSingleton k) →
      Derivable Ax Th
        ⟨insert (α, k') {(β, f k)}, (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ := by
    intro k' _ hk'
    rw [mem_complSingleton_iff] at hk'
    exact Derivable.rightShift' (h k' hk') β (fun heq ↦ hk' (hf heq))
      (by ext x; simp [Set.mem_insert_iff, or_comm]) (by simp)
  refine Derivable.weakening
    (fun lf hlf ↦ by simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2)
    (fun ⟨ψ, m⟩ hlf ↦ by simpa [mem_labelSlice_iff, mem_complSingleton_iff] using hlf)
    (Derivable.multiShift α (complSingleton k) (fun _ ↦ {(β, f k)}) (fun _ ↦ ∅)
      (fun _ _ ↦ Set.finite_singleton _) (fun _ _ ↦ Set.finite_empty) hrs)

private theorem derivable_singleton_rev {Ax Th : Set (Sequent S P)}
    (α β : Formula S P) (k : V)
    (h : ∀ k' : V, k' ≠ k → Derivable Ax Th (Sequent.singleton (α, k') (β, k'))) :
    Derivable Ax Th (Sequent.singleton (β, k) (α, k)) :=
  derivable_singleton_rev_map α β id Function.injective_id k h

/-- Symmetric negation sequent `(\neg \varphi, \mathrm{orderDualNeg}\; k) \rightarrow (\varphi, k)`
is derivable in `mv-K` whenever `negTable S c hc = orderDualNeg`. -/
theorem example23_neg_symm (c : S.Conn) (hc : S.arity c = 1)
    (htbl : negTable S c hc = orderDualNeg) (φ : Formula S P) (k : V) :
    MVKDerivable (∅ : Set (Sequent S P))
      (Sequent.singleton (negFormula c hc φ, orderDualNeg k) (φ, k)) :=
  derivable_singleton_rev_map φ (negFormula c hc φ) orderDualNeg orderDualNeg_injective k
    fun j _ ↦ mvkDerivable_negTableAxiom_of_eq c hc htbl φ j

/-- Reversal of the first duality sequent: if `(\Diamond \varphi, k') \rightarrow (\neg\Box\neg
\varphi, k')` is derivable for all `k' ≠ k`, then `(\neg\Box\neg \varphi, k) \rightarrow (\Diamond
\varphi, k)` is derivable. -/
theorem dualitySeq₁_rev_derivable {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V)
    (h : ∀ k' : V, k' ≠ k → Derivable Ax Th (dualitySeq₁ c hc φ k')) :
    Derivable Ax Th
      (Sequent.singleton (negFormula c hc (.box (negFormula c hc φ)), k) (.dia φ, k)) :=
  derivable_singleton_rev (.dia φ) (negFormula c hc (.box (negFormula c hc φ))) k h

/-- Reversal of the second duality sequent: if `(\Box \varphi, k') \rightarrow (\neg\Diamond\neg
\varphi, k')` is derivable for all `k' ≠ k`, then `(\neg\Diamond\neg \varphi, k) \rightarrow (\Box
\varphi, k)` is derivable. -/
theorem dualitySeq₂_rev_derivable {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (φ : Formula S P) (k : V)
    (h : ∀ k' : V, k' ≠ k → Derivable Ax Th (dualitySeq₂ c hc φ k')) :
    Derivable Ax Th
      (Sequent.singleton (negFormula c hc (.dia (negFormula c hc φ)), k) (.box φ, k)) :=
  derivable_singleton_rev (.box φ) (negFormula c hc (.dia (negFormula c hc φ))) k h

private theorem eval_box_eq_orderDualNeg_dia {M : KripkeModel.{uW} S P}
    {α β : Formula S P} (h : ∀ v : M.World, M.eval α v = orderDualNeg (M.eval β v))
    (u : M.World) :
    M.eval (.box α) u = orderDualNeg (M.eval (.dia β) u) := by
  rw [KripkeModel.eval_box, KripkeModel.eval_dia, orderDualNeg_finSup, Set.image_image]
  congr 1
  ext k
  simp [h]

private theorem eval_dia_eq_orderDualNeg_box {M : KripkeModel.{uW} S P}
    {α β : Formula S P} (h : ∀ v : M.World, M.eval α v = orderDualNeg (M.eval β v))
    (u : M.World) :
    M.eval (.dia α) u = orderDualNeg (M.eval (.box β) u) := by
  rw [KripkeModel.eval_dia, KripkeModel.eval_box, orderDualNeg_finInf, Set.image_image]
  congr 1
  ext k
  simp [h]

private theorem eval_neg_box_neg_eq {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (u : M.World) :
    M.eval (negFormula c hc (.box (negFormula c hc φ))) u = M.eval (.dia φ) u := by
  rw [KripkeModel.eval_negFormula, htbl]
  rw [eval_box_eq_orderDualNeg_dia (β := φ)
    (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]), orderDualNeg_orderDualNeg]

private theorem eval_neg_dia_neg_eq {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (u : M.World) :
    M.eval (negFormula c hc (.dia (negFormula c hc φ))) u = M.eval (.box φ) u := by
  rw [KripkeModel.eval_negFormula, htbl]
  rw [eval_dia_eq_orderDualNeg_box (β := φ)
    (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]), orderDualNeg_orderDualNeg]

/-- When `negTable S c hc = orderDualNeg`, the first duality sequent is `mv-K` derivable. -/
theorem mvkDerivable_dualitySeq₁_of_eq (c : S.Conn) (hc : S.arity c = 1)
    (htbl : negTable S c hc = orderDualNeg) (φ : Formula S P) (k : V) :
    MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₁ c hc φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M _ u hu ↦ ?_
  have hdia : M.eval (.dia φ) u = k := hu (.dia φ, k) rfl
  refine ⟨(negFormula c hc (.box (negFormula c hc φ)), k), rfl, ?_⟩
  change M.eval (negFormula c hc (.box (negFormula c hc φ))) u = k
  rw [eval_neg_box_neg_eq c hc htbl φ u, hdia]

/-- When `negTable S c hc = orderDualNeg`, the second duality sequent is `mv-K` derivable. -/
theorem mvkDerivable_dualitySeq₂_of_eq (c : S.Conn) (hc : S.arity c = 1)
    (htbl : negTable S c hc = orderDualNeg) (φ : Formula S P) (k : V) :
    MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₂ c hc φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M _ u hu ↦ ?_
  have hbox : M.eval (.box φ) u = k := hu (.box φ, k) rfl
  refine ⟨(negFormula c hc (.dia (negFormula c hc φ)), k), rfl, ?_⟩
  change M.eval (negFormula c hc (.dia (negFormula c hc φ))) u = k
  rw [eval_neg_dia_neg_eq c hc htbl φ u, hbox]

private theorem negTable_involutive_of_duality₁ [Nonempty P]
    (c : S.Conn) (hc : S.arity c = 1)
    (h : ∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₁ c hc φ k)) :
    Function.Involutive (negTable S c hc) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  intro a
  let M : KripkeModel.{0} S P :=
    { World := Unit
      world_nonempty := ⟨()⟩
      rel := Set.univ
      val := fun _ _ ↦ a }
  have hsound := MVKDerivable.sound M (fun _ hx ↦ False.elim hx) (h (.var p₀) a) ()
  have hsucc : M.succ () = Set.univ := rfl
  have hdia : M.eval (.dia (.var p₀)) () = a := by
    rw [KripkeModel.eval_dia, hsucc]
    have himg : (fun v : Unit ↦ M.eval (.var p₀) v) '' Set.univ = {a} := by
      ext x; simp [M]
    rw [himg, finSup_singleton]
  have hbox : M.eval (.box (negFormula c hc (.var p₀))) () = negTable S c hc a := by
    rw [KripkeModel.eval_box, hsucc]
    have himg : (fun v : Unit ↦ M.eval (negFormula c hc (.var p₀)) v) '' Set.univ =
        {negTable S c hc a} := by
      ext x; simp [M]
    rw [himg, finInf_singleton]
  obtain ⟨lf, hlf, hsat⟩ := hsound fun lf hlf ↦ by
    rw [dualitySeq₁_def, Sequent.antecedent_singleton, Set.mem_singleton_iff] at hlf
    rw [hlf]
    exact hdia
  rw [dualitySeq₁_def, Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf
  subst hlf
  rw [KripkeModel.satisfiesLabelled_iff, KripkeModel.eval_negFormula, hbox] at hsat
  exact hsat

private theorem negTable_involutive_of_duality₂ [Nonempty P]
    (c : S.Conn) (hc : S.arity c = 1)
    (h : ∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₂ c hc φ k)) :
    Function.Involutive (negTable S c hc) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  intro a
  let M : KripkeModel.{0} S P :=
    { World := Unit
      world_nonempty := ⟨()⟩
      rel := Set.univ
      val := fun _ _ ↦ a }
  have hsound := MVKDerivable.sound M (fun _ hx ↦ False.elim hx) (h (.var p₀) a) ()
  have hsucc : M.succ () = Set.univ := rfl
  have hbox : M.eval (.box (.var p₀)) () = a := by
    rw [KripkeModel.eval_box, hsucc]
    have himg : (fun v : Unit ↦ M.eval (.var p₀) v) '' Set.univ = {a} := by
      ext x; simp [M]
    rw [himg, finInf_singleton]
  have hdia : M.eval (.dia (negFormula c hc (.var p₀))) () = negTable S c hc a := by
    rw [KripkeModel.eval_dia, hsucc]
    have himg : (fun v : Unit ↦ M.eval (negFormula c hc (.var p₀)) v) '' Set.univ =
        {negTable S c hc a} := by
      ext x; simp [M]
    rw [himg, finSup_singleton]
  obtain ⟨lf, hlf, hsat⟩ := hsound fun lf hlf ↦ by
    rw [dualitySeq₂_def, Sequent.antecedent_singleton, Set.mem_singleton_iff] at hlf
    rw [hlf]
    exact hbox
  rw [dualitySeq₂_def, Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf
  subst hlf
  rw [KripkeModel.satisfiesLabelled_iff, KripkeModel.eval_negFormula, hdia] at hsat
  exact hsat

private theorem negTable_anti_of_duality₁ [Nonempty P]
    (c : S.Conn) (hc : S.arity c = 1)
    (h : ∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₁ c hc φ k)) :
    Antitone (negTable S c hc) := by
  have hinv := negTable_involutive_of_duality₁ c hc h
  obtain ⟨p₀⟩ := ‹Nonempty P›
  intro x y hxy
  let M : KripkeModel.{0} S P :=
    { World := Bool
      world_nonempty := ⟨true⟩
      rel := Set.univ
      val := fun b _ ↦ if b then y else x }
  have hsound := MVKDerivable.sound M (fun _ hx ↦ False.elim hx) (h (.var p₀) y) true
  have hsucc : M.succ true = Set.univ := rfl
  have hdia : M.eval (.dia (.var p₀)) true = y := by
    rw [KripkeModel.eval_dia, hsucc]
    refine finSup_eq_iff.mpr ⟨?_, ?_⟩
    · rintro z ⟨b, _, rfl⟩
      cases b <;> simp [M, hxy]
    · intro _
      exact ⟨true, Set.mem_univ _, rfl⟩
  have hbox : M.eval (.box (negFormula c hc (.var p₀))) true =
      min (negTable S c hc x) (negTable S c hc y) := by
    rw [KripkeModel.eval_box, hsucc]
    refine finInf_eq_iff.mpr ⟨?_, ?_⟩
    · rintro z ⟨b, _, rfl⟩
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    · intro _
      rcases le_total (negTable S c hc x) (negTable S c hc y) with hle | hle
      · rw [min_eq_left hle]
        exact ⟨false, Set.mem_univ _, rfl⟩
      · rw [min_eq_right hle]
        exact ⟨true, Set.mem_univ _, rfl⟩
  obtain ⟨lf, hlf, hsat⟩ := hsound fun lf hlf ↦ by
    rw [dualitySeq₁_def, Sequent.antecedent_singleton, Set.mem_singleton_iff] at hlf
    rw [hlf]
    exact hdia
  rw [dualitySeq₁_def, Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf
  subst hlf
  rw [KripkeModel.satisfiesLabelled_iff, KripkeModel.eval_negFormula, hbox] at hsat
  have hmin : min (negTable S c hc x) (negTable S c hc y) = negTable S c hc y := by
    have heq := congrArg (negTable S c hc) hsat
    rw [hinv] at heq
    exact heq
  exact hmin ▸ min_le_left _ _

private theorem negTable_anti_of_duality₂ [Nonempty P]
    (c : S.Conn) (hc : S.arity c = 1)
    (h : ∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₂ c hc φ k)) :
    Antitone (negTable S c hc) := by
  have hinv := negTable_involutive_of_duality₂ c hc h
  obtain ⟨p₀⟩ := ‹Nonempty P›
  intro x y hxy
  let M : KripkeModel.{0} S P :=
    { World := Bool
      world_nonempty := ⟨true⟩
      rel := Set.univ
      val := fun b _ ↦ if b then y else x }
  have hsound := MVKDerivable.sound M (fun _ hx ↦ False.elim hx) (h (.var p₀) x) true
  have hsucc : M.succ true = Set.univ := rfl
  have hbox : M.eval (.box (.var p₀)) true = x := by
    rw [KripkeModel.eval_box, hsucc]
    refine finInf_eq_iff.mpr ⟨?_, ?_⟩
    · rintro z ⟨b, _, rfl⟩
      cases b <;> simp [M, hxy]
    · intro _
      exact ⟨false, Set.mem_univ _, rfl⟩
  have hdia : M.eval (.dia (negFormula c hc (.var p₀))) true =
      max (negTable S c hc x) (negTable S c hc y) := by
    rw [KripkeModel.eval_dia, hsucc]
    refine finSup_eq_iff.mpr ⟨?_, ?_⟩
    · rintro z ⟨b, _, rfl⟩
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    · intro _
      rcases le_total (negTable S c hc x) (negTable S c hc y) with hle | hle
      · rw [max_eq_right hle]
        exact ⟨true, Set.mem_univ _, rfl⟩
      · rw [max_eq_left hle]
        exact ⟨false, Set.mem_univ _, rfl⟩
  obtain ⟨lf, hlf, hsat⟩ := hsound fun lf hlf ↦ by
    rw [dualitySeq₂_def, Sequent.antecedent_singleton, Set.mem_singleton_iff] at hlf
    rw [hlf]
    exact hbox
  rw [dualitySeq₂_def, Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf
  subst hlf
  rw [KripkeModel.satisfiesLabelled_iff, KripkeModel.eval_negFormula, hdia] at hsat
  have hmax : max (negTable S c hc x) (negTable S c hc y) = negTable S c hc x := by
    have heq := congrArg (negTable S c hc) hsat
    rw [hinv] at heq
    exact heq
  exact hmax ▸ le_max_right _ _

/-- The first duality sequent schema is derivable in `mv-K` for all formulas and labels if and only
if the truth table of `c` equals `orderDualNeg`. -/
theorem duality₁_derivable_iff_neg_eq [Nonempty P] (c : S.Conn) (hc : S.arity c = 1) :
    (∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₁ c hc φ k)) ↔
      negTable S c hc = orderDualNeg := by
  constructor
  · intro h
    exact eq_orderDualNeg_of_involutive_antitone
      (negTable_involutive_of_duality₁ c hc h)
      (negTable_anti_of_duality₁ c hc h)
  · intro htbl φ k
    exact mvkDerivable_dualitySeq₁_of_eq c hc htbl φ k

/-- The second duality sequent schema is derivable in `mv-K` for all formulas and labels if and only
if the truth table of `c` equals `orderDualNeg`. -/
theorem duality₂_derivable_iff_neg_eq [Nonempty P] (c : S.Conn) (hc : S.arity c = 1) :
    (∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₂ c hc φ k)) ↔
      negTable S c hc = orderDualNeg := by
  constructor
  · intro h
    exact eq_orderDualNeg_of_involutive_antitone
      (negTable_involutive_of_duality₂ c hc h)
      (negTable_anti_of_duality₂ c hc h)
  · intro htbl φ k
    exact mvkDerivable_dualitySeq₂_of_eq c hc htbl φ k

/-- Characterization of modal De Morgan duality: both duality sequent schemas are derivable in
`mv-K` for all formulas and truth values if and only if the truth table of the unary negation
connective `c` equals `orderDualNeg`. -/
theorem duality_derivable_iff_neg_eq [Nonempty P] (c : S.Conn) (hc : S.arity c = 1) :
    ((∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₁ c hc φ k)) ∧
      (∀ (φ : Formula S P) (k : V), MVKDerivable (∅ : Set (Sequent S P)) (dualitySeq₂ c hc φ k))) ↔
      negTable S c hc = orderDualNeg := by
  rw [duality₁_derivable_iff_neg_eq, duality₂_derivable_iff_neg_eq, and_self]

end DualityTheorems

section RedundancyAndExtensionEquivalence

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Sequent calculus without the `mvk2` possibility rule, identical to `Derivable` except that
`mvk2` is omitted. -/
inductive DerivableNoMvk2 (Ax Th : Set (Sequent S P)) : Sequent S P → Prop where
  | mem_th {s : Sequent S P} : s ∈ Th → DerivableNoMvk2 Ax Th s
  | mem_ax {s : Sequent S P} : s ∈ Ax → DerivableNoMvk2 Ax Th s
  | ordinary (φ : Formula S P) (k : V) :
      DerivableNoMvk2 Ax Th (Sequent.singleton (φ, k) (φ, k))
  | table (c : S.Conn) (args : Fin (S.arity c) → Formula S P) (k : Fin (S.arity c) → V) :
      DerivableNoMvk2 Ax Th
        ⟨Set.range (fun i ↦ (args i, k i)), Set.finite_range _,
          {(Formula.conn c args, S.table c k)}, Set.finite_singleton _⟩
  | mvk1 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊤) :
      DerivableNoMvk2 Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      DerivableNoMvk2 Ax Th ⟨insert (.box φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | leftShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) (k : V) :
      DerivableNoMvk2 Ax Th ⟨insert (φ, k) Γ, hΓ.insert _, Δ, hΔ⟩ →
      DerivableNoMvk2 Ax Th
        ⟨Γ, hΓ, Δ ∪ labelSlice φ (complSingleton k), hΔ.union (labelSlice_finite φ _)⟩
  | rightShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      DerivableNoMvk2 Ax Th ⟨Γ, hΓ, insert (φ, k₁) Δ, hΔ.insert _⟩ →
      DerivableNoMvk2 Ax Th ⟨insert (φ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩
  | leftWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoMvk2 Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoMvk2 Ax Th ⟨insert lf Γ, hΓ.insert _, Δ, hΔ⟩
  | rightWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoMvk2 Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoMvk2 Ax Th ⟨Γ, hΓ, insert lf Δ, hΔ.insert _⟩
  | cut {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoMvk2 Ax Th ⟨Γ₁, hΓ₁, insert lf Δ₁, hΔ₁.insert _⟩ →
      DerivableNoMvk2 Ax Th ⟨insert lf Γ₂, hΓ₂.insert _, Δ₂, hΔ₂⟩ →
      DerivableNoMvk2 Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩
  | resolution {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      DerivableNoMvk2 Ax Th ⟨Γ₁, hΓ₁, insert (φ, k₁) Δ₁, hΔ₁.insert _⟩ →
      DerivableNoMvk2 Ax Th ⟨Γ₂, hΓ₂, insert (φ, k₂) Δ₂, hΔ₂.insert _⟩ →
      DerivableNoMvk2 Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩

/-- Every derivation in `DerivableNoMvk2` is a valid derivation in `Derivable`. -/
theorem derivableNoMvk2_imp_derivable {Ax Th : Set (Sequent S P)} {s : Sequent S P}
    (h : DerivableNoMvk2 Ax Th s) : Derivable Ax Th s := by
  induction h with
  | mem_th hs => exact .mem_th hs
  | mem_ax hs => exact .mem_ax hs
  | ordinary φ k => exact .ordinary φ k
  | table c args k => exact .table c args k
  | mvk1 hΓ hk _ ih => exact .mvk1 hΓ hk ih
  | leftShift hΓ hΔ φ k _ ih => exact .leftShift hΓ hΔ φ k ih
  | rightShift hΓ hΔ φ hk _ ih => exact .rightShift hΓ hΔ φ hk ih
  | leftWeakening hΓ hΔ lf _ ih => exact .leftWeakening hΓ hΔ lf ih
  | rightWeakening hΓ hΔ lf _ ih => exact .rightWeakening hΓ hΔ lf ih
  | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
  | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
    exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂

/-- Transport a `DerivableNoMvk2` proof across extensionally equal sequents. -/
theorem derivableNoMvk2_cast {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : DerivableNoMvk2 Ax Th s₁)
    (hΓ : s₁.antecedent = s₂.antecedent) (hΔ : s₁.succedent = s₂.succedent) :
    DerivableNoMvk2 Ax Th s₂ :=
  Sequent.ext hΓ hΔ ▸ h

private theorem derivableNoMvk2_leftWeakening_finset {Ax Th : Set (Sequent S P)}
    (A : Finset (LabelledFormula S P)) {s : Sequent S P} (h : DerivableNoMvk2 Ax Th s) :
    DerivableNoMvk2 Ax Th
      ⟨s.antecedent ∪ (A : Set (LabelledFormula S P)),
        s.antecedent_finite.union A.finite_toSet, s.succedent, s.succedent_finite⟩ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact derivableNoMvk2_cast h (by simp) rfl
  | @insert a A _ ih =>
    exact derivableNoMvk2_cast (.leftWeakening (s.antecedent_finite.union A.finite_toSet)
      s.succedent_finite a ih) (by simp [Set.union_insert]) rfl

private theorem derivableNoMvk2_rightWeakening_finset {Ax Th : Set (Sequent S P)}
    (B : Finset (LabelledFormula S P)) {s : Sequent S P} (h : DerivableNoMvk2 Ax Th s) :
    DerivableNoMvk2 Ax Th
      ⟨s.antecedent, s.antecedent_finite,
        s.succedent ∪ (B : Set (LabelledFormula S P)),
        s.succedent_finite.union B.finite_toSet⟩ := by
  classical
  induction B using Finset.induction_on with
  | empty => exact derivableNoMvk2_cast h rfl (by simp)
  | @insert b B _ ih =>
    exact derivableNoMvk2_cast (.rightWeakening s.antecedent_finite
      (s.succedent_finite.union B.finite_toSet) b ih) rfl (by simp [Set.union_insert])

/-- Generalized structural weakening for `DerivableNoMvk2`. -/
theorem derivableNoMvk2_weakening {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (hΓ : s₁.antecedent ⊆ s₂.antecedent) (hΔ : s₁.succedent ⊆ s₂.succedent)
    (h : DerivableNoMvk2 Ax Th s₁) : DerivableNoMvk2 Ax Th s₂ := by
  classical
  have h₁ := derivableNoMvk2_leftWeakening_finset s₂.antecedent_finite.toFinset h
  have h₂ := derivableNoMvk2_rightWeakening_finset s₂.succedent_finite.toFinset h₁
  exact derivableNoMvk2_cast h₂ (by simpa using Set.union_eq_right.mpr hΓ)
    (by simpa using Set.union_eq_right.mpr hΔ)

private theorem derivableNoMvk2_rightShift' {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : DerivableNoMvk2 Ax Th s₁) (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂)
    (hΓ : s₂.antecedent = insert (φ, k₂) s₁.antecedent)
    (hΔ : s₁.succedent = insert (φ, k₁) s₂.succedent) :
    DerivableNoMvk2 Ax Th s₂ :=
  derivableNoMvk2_cast
    (DerivableNoMvk2.rightShift s₁.antecedent_finite s₂.succedent_finite φ hk
      (derivableNoMvk2_cast h rfl hΔ))
    hΓ.symm rfl

private theorem derivableNoMvk2_cut' {Ax Th : Set (Sequent S P)} {s₁ s₂ s : Sequent S P}
    (lf : LabelledFormula S P)
    (hΓ : s₁.antecedent ∪ (s₂.antecedent \ {lf}) ⊆ s.antecedent)
    (hΔ : (s₁.succedent \ {lf}) ∪ s₂.succedent ⊆ s.succedent)
    (h₁ : DerivableNoMvk2 Ax Th s₁) (h₂ : DerivableNoMvk2 Ax Th s₂) :
    DerivableNoMvk2 Ax Th s := by
  by_cases hR : lf ∈ s₁.succedent
  · by_cases hL : lf ∈ s₂.antecedent
    · exact derivableNoMvk2_weakening hΓ hΔ
        (DerivableNoMvk2.cut s₁.antecedent_finite s₂.antecedent_finite.sdiff
          s₁.succedent_finite.sdiff s₂.succedent_finite lf
          (derivableNoMvk2_cast h₁ rfl (Set.insert_sdiff_self_of_mem hR).symm)
          (derivableNoMvk2_cast h₂ (Set.insert_sdiff_self_of_mem hL).symm rfl))
    · exact derivableNoMvk2_weakening
        (Set.Subset.trans (fun x hx ↦ Or.inr ⟨hx, fun heq ↦ hL (heq ▸ hx)⟩) hΓ)
        (Set.subset_union_right.trans hΔ) h₂
  · exact derivableNoMvk2_weakening (Set.subset_union_left.trans hΓ)
      (Set.Subset.trans (fun x hx ↦ Or.inl ⟨hx, fun heq ↦ hR (heq ▸ hx)⟩) hΔ) h₁

/-- Universal truth-value partition sequent `→ {φ} × Set.univ` in `DerivableNoMvk2`. -/
theorem derivableNoMvk2_allLabels {Ax Th : Set (Sequent S P)} (φ : Formula S P) :
    DerivableNoMvk2 Ax Th
      ⟨∅, Set.finite_empty, labelSlice φ Set.univ, labelSlice_finite φ _⟩ := by
  have h₁ : DerivableNoMvk2 Ax Th
      ⟨insert (φ, (⊥ : V)) ∅, Set.finite_empty.insert _,
        {(φ, (⊥ : V))}, Set.finite_singleton _⟩ :=
    derivableNoMvk2_cast (.ordinary φ (⊥ : V)) (by simp) (by simp)
  refine derivableNoMvk2_cast
    (.leftShift Set.finite_empty (Set.finite_singleton _) φ (⊥ : V) h₁) rfl ?_
  ext ⟨ψ, k⟩
  simp [mem_labelSlice_iff, mem_complSingleton_iff]
  tauto

private theorem derivableNoMvk2_multiShift_finset {Ax Th : Set (Sequent S P)}
    (φ : Formula S P) (K : Finset V) (Γ Δ : V → Set (LabelledFormula S P))
    (hΓ : ∀ k ∈ K, (Γ k).Finite) (hΔ : ∀ k ∈ K, (Δ k).Finite)
    (h : ∀ k ∈ K, (hk : k ∈ K) →
      DerivableNoMvk2 Ax Th ⟨insert (φ, k) (Γ k), (hΓ k hk).insert _, Δ k, hΔ k hk⟩) :
    DerivableNoMvk2 Ax Th
      ⟨⋃ k ∈ (K : Set V), Γ k, K.finite_toSet.biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ (K : Set V)ᶜ,
       (K.finite_toSet.biUnion fun k hk ↦ hΔ k hk).union (labelSlice_finite φ _)⟩ := by
  classical
  induction K using Finset.induction_on with
  | empty => exact derivableNoMvk2_cast (derivableNoMvk2_allLabels φ) (by simp) (by simp)
  | @insert a K ha ih =>
    have hΓ' : ∀ k ∈ K, (Γ k).Finite := fun k hk ↦ hΓ k (Finset.mem_insert_of_mem hk)
    have hΔ' : ∀ k ∈ K, (Δ k).Finite := fun k hk ↦ hΔ k (Finset.mem_insert_of_mem hk)
    have h' : ∀ k ∈ K, (hk : k ∈ K) →
        DerivableNoMvk2 Ax Th ⟨insert (φ, k) (Γ k), (hΓ' k hk).insert _, Δ k, hΔ' k hk⟩ :=
      fun k hk _ ↦ h k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hk)
    have hΔeq : (⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ (K : Set V)ᶜ =
        insert (φ, a)
          ((⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ ((insert a K : Finset V) : Set V)ᶜ) := by
      ext ⟨ψ, k⟩
      simp only [Set.mem_union, Set.mem_insert_iff, mem_labelSlice_iff, Set.mem_compl_iff,
        Finset.mem_coe, Finset.mem_insert, not_or, Prod.mk.injEq]
      rcases eq_or_ne k a with rfl | hka
      · simp [ha, or_comm]
      · simp [hka]
    have hih' : DerivableNoMvk2 Ax Th
        ⟨⋃ k ∈ (K : Set V), Γ k, K.finite_toSet.biUnion fun k hk ↦ hΓ' k hk,
         insert (φ, a)
           ((⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ ((insert a K : Finset V) : Set V)ᶜ),
         ((K.finite_toSet.biUnion fun k hk ↦ hΔ' k hk).union (labelSlice_finite φ _)).insert _⟩ :=
      derivableNoMvk2_cast (ih hΓ' hΔ' h') rfl hΔeq
    have ha' := h a (Finset.mem_insert_self a K) (Finset.mem_insert_self a K)
    refine derivableNoMvk2_cast
      (.cut (K.finite_toSet.biUnion fun k hk ↦ hΓ' k hk) (hΓ a (Finset.mem_insert_self a K))
        ((K.finite_toSet.biUnion fun k hk ↦ hΔ' k hk).union (labelSlice_finite φ _))
        (hΔ a (Finset.mem_insert_self a K)) (φ, a) hih' ha') ?_ ?_
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, exists_prop]
      exact ⟨by rintro (⟨k, hk, hx⟩ | hx); exacts [⟨k, Or.inr hk, hx⟩, ⟨a, Or.inl rfl, hx⟩],
        by rintro ⟨k, rfl | hk, hx⟩; exacts [Or.inr hx, Or.inl ⟨k, hk, hx⟩]⟩
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, exists_prop]
      exact ⟨by rintro ((⟨k, hk, hx⟩ | hx) | hx); exacts
          [Or.inl ⟨k, Or.inr hk, hx⟩, Or.inr hx, Or.inl ⟨a, Or.inl rfl, hx⟩],
        by rintro (⟨k, rfl | hk, hx⟩ | hx); exacts
          [Or.inr hx, Or.inl (Or.inl ⟨k, hk, hx⟩), Or.inl (Or.inr hx)]⟩

/-- Multi-shift rule over an arbitrary subset `K : Set V` in `DerivableNoMvk2`. -/
theorem derivableNoMvk2_multiShift {Ax Th : Set (Sequent S P)} (φ : Formula S P) (K : Set V)
    (Γ Δ : V → Set (LabelledFormula S P))
    (hΓ : ∀ k ∈ K, (Γ k).Finite) (hΔ : ∀ k ∈ K, (Δ k).Finite)
    (h : ∀ k ∈ K, (hk : k ∈ K) →
      DerivableNoMvk2 Ax Th ⟨insert (φ, k) (Γ k), (hΓ k hk).insert _, Δ k, hΔ k hk⟩) :
    DerivableNoMvk2 Ax Th
      ⟨⋃ k ∈ K, Γ k, (Set.toFinite K).biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ K, Δ k) ∪ labelSlice φ Kᶜ,
       ((Set.toFinite K).biUnion fun k hk ↦ hΔ k hk).union (labelSlice_finite φ _)⟩ := by
  classical
  have hms := derivableNoMvk2_multiShift_finset φ (Set.toFinite K).toFinset Γ Δ
    (fun k hk ↦ hΓ k (by simpa using hk))
    (fun k hk ↦ hΔ k (by simpa using hk))
    (fun k hk _ ↦ h k (by simpa using hk) (by simpa using hk))
  exact derivableNoMvk2_cast hms (by simp) (by simp)

private theorem derivableNoMvk2_negTableAxiom_of_eq {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    DerivableNoMvk2 Ax Th (negTableAxiom c hc φ k) := by
  refine derivableNoMvk2_cast (.table c (fun _ ↦ φ) (fun _ ↦ k)) ?_ ?_
  · rw [negTableAxiom_def, Sequent.antecedent_singleton]
    ext lf
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hc ▸ Nat.zero_lt_one⟩, h.symm⟩⟩
  · have hval : S.table c (fun _ ↦ k) = orderDualNeg k :=
      (negTable_def S c hc k).symm.trans (congrFun htbl k)
    simp [negTableAxiom_def, negFormula_def, hval]

private theorem example23_neg_symm_noMvk2 {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    DerivableNoMvk2 Ax Th (Sequent.singleton (negFormula c hc φ, orderDualNeg k) (φ, k)) := by
  have hrs : ∀ j ∈ complSingleton k, (hj : j ∈ complSingleton k) →
      DerivableNoMvk2 Ax Th
        ⟨insert (φ, j) {(negFormula c hc φ, orderDualNeg k)},
          (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ := by
    intro j _ hj
    rw [mem_complSingleton_iff] at hj
    have hax := derivableNoMvk2_negTableAxiom_of_eq (Ax := Ax) (Th := Th) c hc htbl φ j
    exact derivableNoMvk2_rightShift' hax (negFormula c hc φ)
      (fun heq ↦ hj (orderDualNeg_injective heq))
      (by ext x; simp [negTableAxiom_def, or_comm]) (by simp [negTableAxiom_def])
  refine derivableNoMvk2_weakening
    (fun lf hlf ↦ by simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2)
    (fun ⟨ψ, m⟩ hlf ↦ by simpa [mem_labelSlice_iff, mem_complSingleton_iff] using hlf)
    (derivableNoMvk2_multiShift φ (complSingleton k)
      (fun _ ↦ {(negFormula c hc φ, orderDualNeg k)}) (fun _ ↦ ∅)
      (fun _ _ ↦ Set.finite_singleton _) (fun _ _ ↦ Set.finite_empty) hrs)

/-- Syntactic simulation of the `(mvk2)` premise into `(\neg\Box\neg \varphi, k), \Gamma
\rightarrow` inside `DerivableNoMvk2`, using only `table`, `rightShift`, `multiShift`, `cut`, and
`mvk1`. -/
theorem neg_box_neg_step_noMvk2 {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
    (hk : k ≠ ⊥)
    (hpre : DerivableNoMvk2 Ax Th
      ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩) :
    DerivableNoMvk2 Ax Th
      ⟨insert (negFormula c hc (.box (negFormula c hc φ)), k) Γ, hΓ.insert _,
        ∅, Set.finite_empty⟩ := by
  have h2 : DerivableNoMvk2 Ax Th
      (Sequent.singleton (negFormula c hc φ, orderDualNeg k) (φ, k)) :=
    example23_neg_symm_noMvk2 c hc htbl φ k
  have h3 : DerivableNoMvk2 Ax Th
      ⟨{(negFormula c hc φ, orderDualNeg k)}, Set.finite_singleton _,
        crossSet Γ, crossSet_finite hΓ⟩ := by
    refine derivableNoMvk2_cut' (φ, k) ?_ ?_ h2 hpre
    · rintro x (hx | ⟨hx, hne⟩)
      · exact hx
      · exact absurd hx hne
    · intro x hx
      simp only [Sequent.succedent_singleton, Set.sdiff_self, Set.empty_union] at hx
      exact hx
  have h4 : DerivableNoMvk2 Ax Th
      ⟨insert (.box (negFormula c hc φ), orderDualNeg k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩ :=
    DerivableNoMvk2.mvk1 hΓ (orderDualNeg_ne_top_iff.mpr hk) h3
  have h5 : DerivableNoMvk2 Ax Th
      (Sequent.singleton (negFormula c hc (.box (negFormula c hc φ)), k)
        (.box (negFormula c hc φ), orderDualNeg k)) := by
    simpa [orderDualNeg_orderDualNeg] using
      example23_neg_symm_noMvk2 (Ax := Ax) (Th := Th) c hc htbl
        (.box (negFormula c hc φ)) (orderDualNeg k)
  refine derivableNoMvk2_cut' (.box (negFormula c hc φ), orderDualNeg k) ?_ ?_ h5 h4
  · intro x hx
    simp only [Sequent.antecedent_singleton, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_insert_iff] at hx ⊢
    rcases hx with rfl | ⟨rfl | hmem, hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr hmem
  · intro x hx
    simp only [Sequent.succedent_singleton, Set.sdiff_self, Set.empty_union] at hx
    exact False.elim hx

/-- Redundancy of rule `(mvk2)`: whenever `negTable S c hc = orderDualNeg` and every duality
sequent `dualitySeq₁ c hc φ k` is derivable in `DerivableNoMvk2 Ax Th`, a sequent is derivable
with `(mvk2)` if and only if it is derivable without `(mvk2)`. -/
theorem derivable_iff_derivableNoMvk2_of_noMvk2_duality₁ {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (hdual : ∀ (φ : Formula S P) (k : V), DerivableNoMvk2 Ax Th (dualitySeq₁ c hc φ k))
    {s : Sequent S P} :
    Derivable Ax Th s ↔ DerivableNoMvk2 Ax Th s := by
  refine ⟨fun h ↦ ?_, derivableNoMvk2_imp_derivable⟩
  induction h with
  | mem_th hs => exact .mem_th hs
  | mem_ax hs => exact .mem_ax hs
  | ordinary φ k => exact .ordinary φ k
  | table c args k => exact .table c args k
  | mvk1 hΓ hk _ ih => exact .mvk1 hΓ hk ih
  | @mvk2 φ k Γ hΓ hk _ ih =>
    have h6 := neg_box_neg_step_noMvk2 c hc htbl hΓ hk ih
    refine derivableNoMvk2_cut' (negFormula c hc (.box (negFormula c hc φ)), k) ?_ ?_
      (hdual φ k) h6
    · intro x hx
      simp only [dualitySeq₁_def, Sequent.antecedent_singleton, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff] at hx ⊢
      rcases hx with rfl | ⟨rfl | hmem, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr hmem
    · intro x hx
      simp only [dualitySeq₁_def, Sequent.succedent_singleton, Set.sdiff_self,
        Set.empty_union] at hx
      exact False.elim hx
  | leftShift hΓ hΔ φ k _ ih => exact .leftShift hΓ hΔ φ k ih
  | rightShift hΓ hΔ φ hk _ ih => exact .rightShift hΓ hΔ φ hk ih
  | leftWeakening hΓ hΔ lf _ ih => exact .leftWeakening hΓ hΔ lf ih
  | rightWeakening hΓ hΔ lf _ ih => exact .rightWeakening hΓ hΔ lf ih
  | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
  | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
    exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂

/-- Redundancy of rule `(mvk2)`: whenever `negTable S c hc = orderDualNeg` and `duality₁Axioms c hc
⊆ Ax`, `Derivable Ax Th s ↔ DerivableNoMvk2 Ax Th s`. -/
theorem derivable_iff_derivableNoMvk2_of_duality₁ {Ax Th : Set (Sequent S P)}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (hAx : duality₁Axioms c hc ⊆ Ax) {s : Sequent S P} :
    Derivable Ax Th s ↔ DerivableNoMvk2 Ax Th s :=
  derivable_iff_derivableNoMvk2_of_noMvk2_duality₁ c hc htbl
    (fun φ k ↦ DerivableNoMvk2.mem_ax (hAx ⟨φ, k, rfl⟩))

section SplitExtensions

omit [BoundedOrder V] in
/-- The set of all instances of the first reflexivity axiom schema. -/
def extReflAxioms₁ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extRefl₁ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the second reflexivity axiom schema. -/
def extReflAxioms₂ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extRefl₂ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the first transitivity axiom schema. -/
def extTransAxioms₁ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extTrans₁ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the second transitivity axiom schema. -/
def extTransAxioms₂ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extTrans₂ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the first symmetry axiom schema. -/
def extSymmAxioms₁ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extSymm₁ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the second symmetry axiom schema. -/
def extSymmAxioms₂ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extSymm₂ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the first Euclidean axiom schema. -/
def extEuclidAxioms₁ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extEuclid₁ φ k}

omit [BoundedOrder V] in
/-- The set of all instances of the second Euclidean axiom schema. -/
def extEuclidAxioms₂ : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extEuclid₂ φ k}

omit [BoundedOrder V] in
lemma extReflAxioms₁_def :
    (extReflAxioms₁ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extRefl₁ φ k} := rfl

omit [BoundedOrder V] in
lemma extReflAxioms₂_def :
    (extReflAxioms₂ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extRefl₂ φ k} := rfl

omit [BoundedOrder V] in
lemma extTransAxioms₁_def :
    (extTransAxioms₁ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extTrans₁ φ k} := rfl

omit [BoundedOrder V] in
lemma extTransAxioms₂_def :
    (extTransAxioms₂ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extTrans₂ φ k} := rfl

omit [BoundedOrder V] in
lemma extSymmAxioms₁_def :
    (extSymmAxioms₁ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extSymm₁ φ k} := rfl

omit [BoundedOrder V] in
lemma extSymmAxioms₂_def :
    (extSymmAxioms₂ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extSymm₂ φ k} := rfl

omit [BoundedOrder V] in
lemma extEuclidAxioms₁_def :
    (extEuclidAxioms₁ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extEuclid₁ φ k} := rfl

omit [BoundedOrder V] in
lemma extEuclidAxioms₂_def :
    (extEuclidAxioms₂ : Set (Sequent S P)) =
      {s | ∃ (φ : Formula S P) (k : V), s = extEuclid₂ φ k} := rfl

omit [BoundedOrder V] in
theorem extReflAxioms_eq_union :
    (extReflAxioms : Set (Sequent S P)) = extReflAxioms₁ ∪ extReflAxioms₂ := by
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, k, h | h⟩ <;> [exact Or.inl ⟨φ, k, h⟩; exact Or.inr ⟨φ, k, h⟩]
  · rintro (⟨φ, k, h⟩ | ⟨φ, k, h⟩) <;> [exact ⟨φ, k, Or.inl h⟩; exact ⟨φ, k, Or.inr h⟩]

omit [BoundedOrder V] in
theorem extTransAxioms_eq_union :
    (extTransAxioms : Set (Sequent S P)) = extTransAxioms₁ ∪ extTransAxioms₂ := by
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, k, h | h⟩ <;> [exact Or.inl ⟨φ, k, h⟩; exact Or.inr ⟨φ, k, h⟩]
  · rintro (⟨φ, k, h⟩ | ⟨φ, k, h⟩) <;> [exact ⟨φ, k, Or.inl h⟩; exact ⟨φ, k, Or.inr h⟩]

omit [BoundedOrder V] in
theorem extSymmAxioms_eq_union :
    (extSymmAxioms : Set (Sequent S P)) = extSymmAxioms₁ ∪ extSymmAxioms₂ := by
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, k, h | h⟩ <;> [exact Or.inl ⟨φ, k, h⟩; exact Or.inr ⟨φ, k, h⟩]
  · rintro (⟨φ, k, h⟩ | ⟨φ, k, h⟩) <;> [exact ⟨φ, k, Or.inl h⟩; exact ⟨φ, k, Or.inr h⟩]

omit [BoundedOrder V] in
theorem extEuclidAxioms_eq_union :
    (extEuclidAxioms : Set (Sequent S P)) = extEuclidAxioms₁ ∪ extEuclidAxioms₂ := by
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, k, h | h⟩ <;> [exact Or.inl ⟨φ, k, h⟩; exact Or.inr ⟨φ, k, h⟩]
  · rintro (⟨φ, k, h⟩ | ⟨φ, k, h⟩) <;> [exact ⟨φ, k, Or.inl h⟩; exact ⟨φ, k, Or.inr h⟩]

end SplitExtensions

private theorem modelsSequent_labelAtLeast_iff {M : KripkeModel.{uW} S P}
    {α β : Formula S P} :
    (∀ k : V, M.ModelsSequent
        ⟨{(α, k)}, Set.finite_singleton _, labelAtLeast β k, labelAtLeast_finite _ _⟩) ↔
      ∀ u : M.World, M.eval α u ≤ M.eval β u := by
  constructor
  · intro h u
    obtain ⟨lf, hlf, hsat⟩ := h (M.eval α u) u fun lf' hlf' ↦ by
      rw [Set.mem_singleton_iff.mp hlf']
      rfl
    rw [mem_labelAtLeast_iff] at hlf
    rw [KripkeModel.satisfiesLabelled_iff, hlf.1] at hsat
    exact hsat ▸ hlf.2
  · intro h k u hu
    refine ⟨(β, M.eval β u), ⟨rfl, ?_⟩, rfl⟩
    have ha : M.eval α u = k := hu (α, k) rfl
    exact ha ▸ h u

private theorem modelsTheory_schema_iff {M : KripkeModel.{uW} S P}
    (lhs rhs : Formula S P → Formula S P) (A : Set (Sequent S P))
    (hA : ∀ s, s ∈ A ↔ ∃ (φ : Formula S P) (k : V),
      s = ⟨{(lhs φ, k)}, Set.finite_singleton _,
        labelAtLeast (rhs φ) k, labelAtLeast_finite _ _⟩) :
    M.ModelsTheory A ↔
      ∀ (φ : Formula S P) (u : M.World), M.eval (lhs φ) u ≤ M.eval (rhs φ) u := by
  refine ⟨fun h φ ↦ modelsSequent_labelAtLeast_iff.mp fun k ↦ h _ ((hA _).mpr ⟨φ, k, rfl⟩), ?_⟩
  intro h s hs
  obtain ⟨φ, k, rfl⟩ := (hA s).mp hs
  exact modelsSequent_labelAtLeast_iff.mpr (h φ) k

/-- Semantic equivalence of the two reflexivity axiom schemas under order-dual negation. -/
theorem modelsTheory_extReflAxioms₁_iff_extReflAxioms₂ {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg) :
    M.ModelsTheory extReflAxioms₁ ↔ M.ModelsTheory extReflAxioms₂ := by
  rw [modelsTheory_schema_iff .box (fun φ ↦ φ) extReflAxioms₁ (fun _ ↦ Iff.rfl),
    modelsTheory_schema_iff (fun φ ↦ φ) .dia extReflAxioms₂ (fun _ ↦ Iff.rfl)]
  constructor
  · intro h φ u
    have h1 := h (negFormula c hc φ) u
    have hbox : M.eval (.box (negFormula c hc φ)) u = orderDualNeg (M.eval (.dia φ) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hneg : M.eval (negFormula c hc φ) u = orderDualNeg (M.eval φ u) := by
      rw [KripkeModel.eval_negFormula, htbl]
    rw [hbox, hneg, orderDualNeg_le_orderDualNeg_iff] at h1
    exact h1
  · intro h φ u
    have h2 := h (negFormula c hc φ) u
    have hdia : M.eval (.dia (negFormula c hc φ)) u = orderDualNeg (M.eval (.box φ) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hneg : M.eval (negFormula c hc φ) u = orderDualNeg (M.eval φ u) := by
      rw [KripkeModel.eval_negFormula, htbl]
    rw [hdia, hneg, orderDualNeg_le_orderDualNeg_iff] at h2
    exact h2

/-- Semantic equivalence of the two transitivity axiom schemas under order-dual negation. -/
theorem modelsTheory_extTransAxioms₁_iff_extTransAxioms₂ {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg) :
    M.ModelsTheory extTransAxioms₁ ↔ M.ModelsTheory extTransAxioms₂ := by
  rw [modelsTheory_schema_iff .box (fun φ ↦ .box (.box φ)) extTransAxioms₁ (fun _ ↦ Iff.rfl),
    modelsTheory_schema_iff (fun φ ↦ .dia (.dia φ)) .dia extTransAxioms₂ (fun _ ↦ Iff.rfl)]
  constructor
  · intro h φ u
    have h1 := h (negFormula c hc φ) u
    have hbox1 : M.eval (.box (negFormula c hc φ)) u = orderDualNeg (M.eval (.dia φ) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hbox2 : M.eval (.box (.box (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.dia (.dia φ)) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦
        eval_box_eq_orderDualNeg_dia (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hbox1, hbox2, orderDualNeg_le_orderDualNeg_iff] at h1
    exact h1
  · intro h φ u
    have h2 := h (negFormula c hc φ) u
    have hdia1 : M.eval (.dia (negFormula c hc φ)) u = orderDualNeg (M.eval (.box φ) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hdia2 : M.eval (.dia (.dia (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.box (.box φ)) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦
        eval_dia_eq_orderDualNeg_box (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hdia1, hdia2, orderDualNeg_le_orderDualNeg_iff] at h2
    exact h2

/-- Semantic equivalence of the two symmetry axiom schemas under order-dual negation. -/
theorem modelsTheory_extSymmAxioms₁_iff_extSymmAxioms₂ {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg) :
    M.ModelsTheory extSymmAxioms₁ ↔ M.ModelsTheory extSymmAxioms₂ := by
  rw [modelsTheory_schema_iff (fun φ ↦ φ) (fun φ ↦ .box (.dia φ)) extSymmAxioms₁
      (fun _ ↦ Iff.rfl),
    modelsTheory_schema_iff (fun φ ↦ .dia (.box φ)) (fun φ ↦ φ) extSymmAxioms₂
      (fun _ ↦ Iff.rfl)]
  constructor
  · intro h φ u
    have h1 := h (negFormula c hc φ) u
    have hneg : M.eval (negFormula c hc φ) u = orderDualNeg (M.eval φ u) := by
      rw [KripkeModel.eval_negFormula, htbl]
    have hbd : M.eval (.box (.dia (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.dia (.box φ)) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦
        eval_dia_eq_orderDualNeg_box (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hneg, hbd, orderDualNeg_le_orderDualNeg_iff] at h1
    exact h1
  · intro h φ u
    have h2 := h (negFormula c hc φ) u
    have hneg : M.eval (negFormula c hc φ) u = orderDualNeg (M.eval φ u) := by
      rw [KripkeModel.eval_negFormula, htbl]
    have hdb : M.eval (.dia (.box (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.box (.dia φ)) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦
        eval_box_eq_orderDualNeg_dia (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hneg, hdb, orderDualNeg_le_orderDualNeg_iff] at h2
    exact h2

/-- Semantic equivalence of the two Euclidean axiom schemas under order-dual negation. -/
theorem modelsTheory_extEuclidAxioms₁_iff_extEuclidAxioms₂ {M : KripkeModel.{uW} S P}
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg) :
    M.ModelsTheory extEuclidAxioms₁ ↔ M.ModelsTheory extEuclidAxioms₂ := by
  rw [modelsTheory_schema_iff .dia (fun φ ↦ .box (.dia φ)) extEuclidAxioms₁ (fun _ ↦ Iff.rfl),
    modelsTheory_schema_iff (fun φ ↦ .dia (.box φ)) .box extEuclidAxioms₂ (fun _ ↦ Iff.rfl)]
  constructor
  · intro h φ u
    have h1 := h (negFormula c hc φ) u
    have hdia : M.eval (.dia (negFormula c hc φ)) u = orderDualNeg (M.eval (.box φ) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hbd : M.eval (.box (.dia (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.dia (.box φ)) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦
        eval_dia_eq_orderDualNeg_box (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hdia, hbd, orderDualNeg_le_orderDualNeg_iff] at h1
    exact h1
  · intro h φ u
    have h2 := h (negFormula c hc φ) u
    have hbox : M.eval (.box (negFormula c hc φ)) u = orderDualNeg (M.eval (.dia φ) u) :=
      eval_box_eq_orderDualNeg_dia (fun v ↦ by rw [KripkeModel.eval_negFormula, htbl]) u
    have hdb : M.eval (.dia (.box (negFormula c hc φ))) u =
        orderDualNeg (M.eval (.box (.dia φ)) u) :=
      eval_dia_eq_orderDualNeg_box (fun v ↦
        eval_box_eq_orderDualNeg_dia (fun w ↦ by rw [KripkeModel.eval_negFormula, htbl]) v) u
    rw [hbox, hdb, orderDualNeg_le_orderDualNeg_iff] at h2
    exact h2

/-- Under an order-dual negation connective, the second reflexivity axiom schema is derivable in
`mv-K` from the first reflexivity axiom schema. -/
theorem mvkDerivable_extRefl₂_of_extReflAxioms₁
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extReflAxioms₁ : Set (Sequent S P)) (extRefl₂ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx2 := (modelsTheory_extReflAxioms₁_iff_extReflAxioms₂ c hc htbl).mp hAx
  exact hAx2 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the first reflexivity axiom schema is derivable in
`mv-K` from the second reflexivity axiom schema. -/
theorem mvkDerivable_extRefl₁_of_extReflAxioms₂
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extReflAxioms₂ : Set (Sequent S P)) (extRefl₁ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx1 := (modelsTheory_extReflAxioms₁_iff_extReflAxioms₂ c hc htbl).mpr hAx
  exact hAx1 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the second transitivity axiom schema is derivable in
`mv-K` from the first transitivity axiom schema. -/
theorem mvkDerivable_extTrans₂_of_extTransAxioms₁
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extTransAxioms₁ : Set (Sequent S P)) (extTrans₂ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx2 := (modelsTheory_extTransAxioms₁_iff_extTransAxioms₂ c hc htbl).mp hAx
  exact hAx2 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the first transitivity axiom schema is derivable in
`mv-K` from the second transitivity axiom schema. -/
theorem mvkDerivable_extTrans₁_of_extTransAxioms₂
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extTransAxioms₂ : Set (Sequent S P)) (extTrans₁ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx1 := (modelsTheory_extTransAxioms₁_iff_extTransAxioms₂ c hc htbl).mpr hAx
  exact hAx1 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the second symmetry axiom schema is derivable in
`mv-K` from the first symmetry axiom schema. -/
theorem mvkDerivable_extSymm₂_of_extSymmAxioms₁
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extSymmAxioms₁ : Set (Sequent S P)) (extSymm₂ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx2 := (modelsTheory_extSymmAxioms₁_iff_extSymmAxioms₂ c hc htbl).mp hAx
  exact hAx2 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the first symmetry axiom schema is derivable in
`mv-K` from the second symmetry axiom schema. -/
theorem mvkDerivable_extSymm₁_of_extSymmAxioms₂
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extSymmAxioms₂ : Set (Sequent S P)) (extSymm₁ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx1 := (modelsTheory_extSymmAxioms₁_iff_extSymmAxioms₂ c hc htbl).mpr hAx
  exact hAx1 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the second Euclidean axiom schema is derivable in
`mv-K` from the first Euclidean axiom schema. -/
theorem mvkDerivable_extEuclid₂_of_extEuclidAxioms₁
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extEuclidAxioms₁ : Set (Sequent S P)) (extEuclid₂ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx2 := (modelsTheory_extEuclidAxioms₁_iff_extEuclidAxioms₂ c hc htbl).mp hAx
  exact hAx2 _ ⟨φ, k, rfl⟩

/-- Under an order-dual negation connective, the first Euclidean axiom schema is derivable in
`mv-K` from the second Euclidean axiom schema. -/
theorem mvkDerivable_extEuclid₁_of_extEuclidAxioms₂
    (c : S.Conn) (hc : S.arity c = 1) (htbl : negTable S c hc = orderDualNeg)
    (φ : Formula S P) (k : V) :
    MVKDerivable (extEuclidAxioms₂ : Set (Sequent S P)) (extEuclid₁ φ k) := by
  refine mvkDerivable_iff_semanticallyEntails.mpr fun M hAx ↦ ?_
  have hAx1 := (modelsTheory_extEuclidAxioms₁_iff_extEuclidAxioms₂ c hc htbl).mpr hAx
  exact hAx1 _ ⟨φ, k, rfl⟩

end RedundancyAndExtensionEquivalence

section CanonicalDualityBenchmarks

/-- Three-valued Łukasiewicz and Kleene negation signature over `Fin 3`, with unary negation
mapped by `Fin.rev` (`0 ↦ 2`, `1 ↦ 1`, `2 ↦ 0`). -/
def lukasiewicz3NegSignature : PropSignature.{0, 0} (Fin 3) where
  Conn := Unit
  arity _ := 1
  table _ args := Fin.rev (args 0)

/-- The unary negation in `lukasiewicz3NegSignature` has truth table equal to `orderDualNeg`. -/
theorem lukasiewicz3NegSignature_table_eq_orderDualNeg :
    negTable lukasiewicz3NegSignature () rfl = orderDualNeg := by
  funext k
  rw [negTable_def lukasiewicz3NegSignature () rfl k, orderDualNeg_fin]
  rfl

/-- Benchmark: both modal De Morgan duality sequents and symmetric negation sequents are derivable
in `mv-K` for `lukasiewicz3NegSignature`, and rule `(mvk2)` is redundant relative to
`duality₁Axioms`. -/
theorem lukasiewicz3NegSignature_duality_benchmark (φ : Formula lukasiewicz3NegSignature Bool)
    (k : Fin 3) :
    MVKDerivable (∅ : Set (Sequent lukasiewicz3NegSignature Bool))
        (dualitySeq₁ () rfl φ k) ∧
      MVKDerivable (∅ : Set (Sequent lukasiewicz3NegSignature Bool))
        (dualitySeq₂ () rfl φ k) ∧
      MVKDerivable (∅ : Set (Sequent lukasiewicz3NegSignature Bool))
        (Sequent.singleton (negFormula () rfl φ, orderDualNeg k) (φ, k)) ∧
      (∀ s : Sequent lukasiewicz3NegSignature Bool,
        Derivable (duality₁Axioms () rfl) ∅ s ↔
          DerivableNoMvk2 (duality₁Axioms () rfl) ∅ s) := by
  have htbl := lukasiewicz3NegSignature_table_eq_orderDualNeg
  refine ⟨mvkDerivable_dualitySeq₁_of_eq () rfl htbl φ k,
    mvkDerivable_dualitySeq₂_of_eq () rfl htbl φ k,
    example23_neg_symm () rfl htbl φ k, fun s ↦ ?_⟩
  exact derivable_iff_derivableNoMvk2_of_duality₁
    (S := lukasiewicz3NegSignature) () rfl htbl Set.Subset.rfl

/-- Uniqueness benchmark: on `Fin n` (for every `n`, e.g., `Fin 3`, `Fin 4`), any involutive
antitone negation equals `Fin.rev = orderDualNeg`. -/
theorem fin_unique_involutive_antitone_neg (n : ℕ) {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hanti : Antitone f) :
    f = orderDualNeg ∧ ∀ k : Fin n, f k = Fin.rev k := by
  have h := eq_orderDualNeg_of_involutive_antitone hinv hanti
  exact ⟨h, fun k ↦ by rw [h, orderDualNeg_fin]⟩

/-- Non-tautology benchmark: a constant-`0` unary connective on `Fin 3` fails the duality sequents
in `mv-K`. -/
theorem nonDualNeg3_not_duality_derivable :
    let S : PropSignature.{0, 0} (Fin 3) :=
      { Conn := Unit, arity := fun _ ↦ 1, table := fun _ _ ↦ 0 }
    ¬ ∀ (φ : Formula S Bool) (k : Fin 3),
      MVKDerivable (∅ : Set (Sequent S Bool)) (dualitySeq₁ () rfl φ k) := by
  intro S h
  have heq := (duality₁_derivable_iff_neg_eq (S := S) (P := Bool) () rfl).mp h
  have h2 := congrFun heq (0 : Fin 3)
  have hne : (0 : Fin 3) ≠ orderDualNeg (0 : Fin 3) := by
    rw [orderDualNeg_fin]
    decide
  exact hne h2

end CanonicalDualityBenchmarks

end Papers.arxiv_2501_00489
