module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee-Jian Tan, Andreas Nuyts, Dominique
   Devriese, "Towards Computational UIP in Cubical Agda", arXiv:2511.21209,
   https://arxiv.org/abs/2511.21209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# De Morgan Algebras, Interval Coercion, and the Free De Morgan Algebra

This module formalizes the De Morgan algebra structure of the cubical interval `I`
(Section 2.3.1, Lemma 4.9, and Appendix A.1–A.2 of Yee-Jian Tan, Andreas Nuyts, and
Dominique Devriese, *Towards Computational UIP in Cubical Agda*, `arXiv:2511.21209`).

## Main definitions

* `Papers.arxiv_2511_21209.DeMorganAlgebra`: bounded distributive lattice with an
  involutive De Morgan negation `ᶜ`.
* `Papers.arxiv_2511_21209.dmCoe`: the interval coercion term
  `((kᶜ ⊔ i₁) ⊓ i₀) ⊔ ((k ⊔ i₀) ⊓ i₁)` from Lemma 4.9 and Remark 1.1.
* `Papers.arxiv_2511_21209.dmCoeNaive`, `dmCoeLeft`, `dmCoeRight`: alternative coercion
  candidates compared in Appendix A.1 (Remark 1.1).
* `Papers.arxiv_2511_21209.dmEq`: the Boolean equality formula `(i ⊓ j) ⊔ (iᶜ ⊓ jᶜ)`
  from Appendix A.2 (Remark 1.2).
* `Papers.arxiv_2511_21209.DM3`: the 3-element Kleene/De Morgan chain `{zero < mid < one}`.
* `Papers.arxiv_2511_21209.FreeDeMorgan`: the free De Morgan algebra on `n` generators,
  realized as monotone functions `(Fin n × Bool → Bool) →o Bool`.

## Main results

* `dmCoe_bot`, `dmCoe_top`, `dmCoe_self`: endpoint and `η`-constancy laws for `dmCoe` in
  every De Morgan algebra (Lemma 4.9 and Appendix A.1, Remark 1.1).
* `dmCoeLeft_self`, `dmCoeRight_self`: single-conjunct enrichments also satisfy `η`
  (Appendix A.1, Remark 1.1).
* `DM3.dmCoeNaive_not_self`: failure of `η` for the naive Boolean encoding in `DM3`
  (Appendix A.1, Remark 1.1).
* `dmEq_eq_top_iff_of_boolean`, `no_deMorgan_eq_term`: Boolean equality works in every
  Boolean algebra, while no De Morgan term defines equality in `DM3`
  (Appendix A.2, Remark 1.2).
* `FreeDeMorgan.sup_eq_top_iff`: join-primeness of `⊤` in `FreeDeMorgan n`, enabling
  exact cofibration disjunctions in the De Morgan cubical set model.
-/

public section

namespace Papers.arxiv_2511_21209

/-- A De Morgan algebra is a bounded distributive lattice equipped with an involutive
order-reversing negation `ᶜ` satisfying both De Morgan laws (Section 2.3.1). -/
class DeMorganAlgebra (α : Type*) extends DistribLattice α, BoundedOrder α, Compl α where
  /-- Involution law `~~x = x`. -/
  compl_compl : ∀ x : α, xᶜᶜ = x
  /-- De Morgan law for joins `~(x ⊔ y) = ~x ⊓ ~y`. -/
  compl_sup : ∀ x y : α, (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ
  /-- De Morgan law for meets `~(x ⊓ y) = ~x ⊔ ~y`. -/
  compl_inf : ∀ x y : α, (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ

attribute [simp] DeMorganAlgebra.compl_compl DeMorganAlgebra.compl_sup DeMorganAlgebra.compl_inf

section DeMorganLaws

variable {α : Type*} [DeMorganAlgebra α]

/-- Negation reverses the lattice order in a De Morgan algebra. -/
theorem DeMorganAlgebra.compl_antitone : Antitone (fun x : α ↦ xᶜ) := by
  intro x y hxy
  have h : (x ⊔ y)ᶜ = yᶜ := congrArg (·ᶜ) (sup_eq_right.mpr hxy)
  rw [DeMorganAlgebra.compl_sup] at h
  exact inf_eq_right.mp h

/-- Negation swaps the order relation `x ≤ y ↔ yᶜ ≤ xᶜ`. -/
theorem DeMorganAlgebra.compl_le_compl_iff {x y : α} : xᶜ ≤ yᶜ ↔ y ≤ x := by
  constructor
  · intro h
    simpa only [DeMorganAlgebra.compl_compl] using DeMorganAlgebra.compl_antitone h
  · exact fun h ↦ DeMorganAlgebra.compl_antitone h

/-- Negation sends `⊥` to `⊤`. -/
@[simp]
theorem DeMorganAlgebra.compl_bot : (⊥ : α)ᶜ = ⊤ := by
  apply eq_top_iff.mpr
  simpa only [DeMorganAlgebra.compl_compl] using
    DeMorganAlgebra.compl_antitone (bot_le : (⊥ : α) ≤ (⊤ : α)ᶜ)

/-- Negation sends `⊤` to `⊥`. -/
@[simp]
theorem DeMorganAlgebra.compl_top : (⊤ : α)ᶜ = ⊥ := by
  rw [← DeMorganAlgebra.compl_bot, DeMorganAlgebra.compl_compl]

/-- Negation equals `⊤` if and only if the argument equals `⊥`. -/
@[simp]
theorem DeMorganAlgebra.compl_eq_top_iff {x : α} : xᶜ = ⊤ ↔ x = ⊥ := by
  constructor
  · intro h
    have := congrArg (·ᶜ) h
    simpa only [DeMorganAlgebra.compl_compl, DeMorganAlgebra.compl_top] using this
  · rintro rfl
    exact DeMorganAlgebra.compl_bot

/-- Negation equals `⊥` if and only if the argument equals `⊤`. -/
@[simp]
theorem DeMorganAlgebra.compl_eq_bot_iff {x : α} : xᶜ = ⊥ ↔ x = ⊤ := by
  constructor
  · intro h
    have := congrArg (·ᶜ) h
    simpa only [DeMorganAlgebra.compl_compl, DeMorganAlgebra.compl_bot] using this
  · rintro rfl
    exact DeMorganAlgebra.compl_top

/-- Every Boolean algebra is a De Morgan algebra. -/
@[instance_reducible]
def DeMorganAlgebra.ofBooleanAlgebra (β : Type*) [BooleanAlgebra β] : DeMorganAlgebra β where
  compl_compl := _root_.compl_compl
  compl_sup _ _ := _root_.compl_sup
  compl_inf _ _ := _root_.compl_inf

end DeMorganLaws

/-! ### Interval Coercion with `η` (Lemma 4.9 and Appendix A.1, Remark 1.1) -/

section Coercion

variable {α : Type*} [DeMorganAlgebra α]

/-- The interval coercion operator `coe_k(i₀, i₁) := ((~k ∨ i₁) ∧ i₀) ∨ ((k ∨ i₀) ∧ i₁)`
from Lemma 4.9 (line 418) and Appendix A.1 (Remark 1.1). -/
def dmCoe (k i₀ i₁ : α) : α :=
  ((kᶜ ⊔ i₁) ⊓ i₀) ⊔ ((k ⊔ i₀) ⊓ i₁)

/-- Evaluating `dmCoe` at `k = ⊥` returns `i₀`. -/
@[simp]
theorem dmCoe_bot (i₀ i₁ : α) : dmCoe (⊥ : α) i₀ i₁ = i₀ := by
  unfold dmCoe
  rw [DeMorganAlgebra.compl_bot, top_sup_eq, top_inf_eq, bot_sup_eq]
  exact sup_inf_self

/-- Evaluating `dmCoe` at `k = ⊤` returns `i₁`. -/
@[simp]
theorem dmCoe_top (i₀ i₁ : α) : dmCoe (⊤ : α) i₀ i₁ = i₁ := by
  unfold dmCoe
  rw [DeMorganAlgebra.compl_top, bot_sup_eq, top_sup_eq, top_inf_eq, sup_comm]
  exact sup_inf_self

/-- The `η`-constancy law `coe_k(i, i) = i` holds in every De Morgan algebra
(Appendix A.1, Remark 1.1). -/
@[simp]
theorem dmCoe_self (k i : α) : dmCoe k i i = i := by
  unfold dmCoe
  rw [inf_comm (kᶜ ⊔ i) i, inf_comm (k ⊔ i) i, sup_comm kᶜ i, sup_comm k i,
    inf_sup_self, inf_sup_self, sup_idem]

/-- The naive Boolean if-then-else encoding `coe'_k(i₀, i₁) := (~k ∧ i₀) ∨ (k ∧ i₁)`
discussed in Appendix A.1 (Remark 1.1). -/
def dmCoeNaive (k i₀ i₁ : α) : α :=
  (kᶜ ⊓ i₀) ⊔ (k ⊓ i₁)

/-- At `k = ⊥`, `dmCoeNaive` returns `i₀`. -/
@[simp]
theorem dmCoeNaive_bot (i₀ i₁ : α) : dmCoeNaive (⊥ : α) i₀ i₁ = i₀ := by
  unfold dmCoeNaive
  rw [DeMorganAlgebra.compl_bot, top_inf_eq, bot_inf_eq, sup_bot_eq]

/-- At `k = ⊤`, `dmCoeNaive` returns `i₁`. -/
@[simp]
theorem dmCoeNaive_top (i₀ i₁ : α) : dmCoeNaive (⊤ : α) i₀ i₁ = i₁ := by
  unfold dmCoeNaive
  rw [DeMorganAlgebra.compl_top, bot_inf_eq, top_inf_eq, bot_sup_eq]

/-- On equal arguments, `dmCoeNaive k i i` simplifies to `i ⊓ (k ⊔ kᶜ)`
(Appendix A.1, Remark 1.1). -/
theorem dmCoeNaive_self (k i : α) : dmCoeNaive k i i = i ⊓ (k ⊔ kᶜ) := by
  unfold dmCoeNaive
  rw [inf_comm kᶜ i, inf_comm k i, ← inf_sup_left, sup_comm kᶜ k]

/-- `dmCoeNaive k i i = i` holds for all `i` if and only if excluded middle `k ⊔ kᶜ = ⊤`
holds at `k`. -/
theorem dmCoeNaive_self_forall_iff (k : α) :
    (∀ i : α, dmCoeNaive k i i = i) ↔ k ⊔ kᶜ = ⊤ := by
  constructor
  · intro h
    have htop := h ⊤
    rw [dmCoeNaive_self, top_inf_eq] at htop
    exact htop
  · intro h i
    rw [dmCoeNaive_self, h, inf_top_eq]

/-- Left-enriched coercion `((~k ∨ i₁) ∧ i₀) ∨ (k ∧ i₁)` (Appendix A.1, Remark 1.1). -/
def dmCoeLeft (k i₀ i₁ : α) : α :=
  ((kᶜ ⊔ i₁) ⊓ i₀) ⊔ (k ⊓ i₁)

/-- Right-enriched coercion `(~k ∧ i₀) ∨ ((k ∨ i₀) ∧ i₁)` (Appendix A.1, Remark 1.1). -/
def dmCoeRight (k i₀ i₁ : α) : α :=
  (kᶜ ⊓ i₀) ⊔ ((k ⊔ i₀) ⊓ i₁)

/-- `dmCoeLeft` equals `i₀` at `k = ⊥`. -/
@[simp]
theorem dmCoeLeft_bot (i₀ i₁ : α) : dmCoeLeft (⊥ : α) i₀ i₁ = i₀ := by
  unfold dmCoeLeft
  rw [DeMorganAlgebra.compl_bot, top_sup_eq, top_inf_eq, bot_inf_eq, sup_bot_eq]

/-- `dmCoeLeft` equals `i₁` at `k = ⊤`. -/
@[simp]
theorem dmCoeLeft_top (i₀ i₁ : α) : dmCoeLeft (⊤ : α) i₀ i₁ = i₁ := by
  unfold dmCoeLeft
  rw [DeMorganAlgebra.compl_top, bot_sup_eq, top_inf_eq, sup_comm]
  exact sup_inf_self

/-- Enriching only the left conjunct already yields `η`-constancy (Appendix A.1, Remark 1.1). -/
@[simp]
theorem dmCoeLeft_self (k i : α) : dmCoeLeft k i i = i := by
  unfold dmCoeLeft
  rw [sup_comm kᶜ i, inf_comm (i ⊔ kᶜ) i, inf_sup_self, inf_comm k i, sup_inf_self]

/-- `dmCoeRight` equals `i₀` at `k = ⊥`. -/
@[simp]
theorem dmCoeRight_bot (i₀ i₁ : α) : dmCoeRight (⊥ : α) i₀ i₁ = i₀ := by
  unfold dmCoeRight
  rw [DeMorganAlgebra.compl_bot, top_inf_eq, bot_sup_eq]
  exact sup_inf_self

/-- `dmCoeRight` equals `i₁` at `k = ⊤`. -/
@[simp]
theorem dmCoeRight_top (i₀ i₁ : α) : dmCoeRight (⊤ : α) i₀ i₁ = i₁ := by
  unfold dmCoeRight
  rw [DeMorganAlgebra.compl_top, bot_inf_eq, top_sup_eq, top_inf_eq, bot_sup_eq]

/-- Enriching only the right conjunct already yields `η`-constancy (Appendix A.1, Remark 1.1). -/
@[simp]
theorem dmCoeRight_self (k i : α) : dmCoeRight k i i = i := by
  unfold dmCoeRight
  rw [sup_comm k i, inf_comm (i ⊔ k) i, inf_sup_self, inf_comm kᶜ i, sup_comm, sup_inf_self]

/-! ### Boolean Equality Function (Appendix A.2, Remark 1.2) -/

/-- The Boolean equality formula `eq(i, j) := (i ∧ j) ∨ (~i ∧ ~j)` from Appendix A.2
(Remark 1.2). -/
def dmEq (i j : α) : α :=
  (i ⊓ j) ⊔ (iᶜ ⊓ jᶜ)

/-- On equal arguments, `dmEq i i = i ⊔ iᶜ` (Appendix A.2, Remark 1.2). -/
theorem dmEq_self (i : α) : dmEq i i = i ⊔ iᶜ := by
  unfold dmEq
  rw [inf_idem, inf_idem]

/-- In any Boolean algebra, `dmEq i j = ⊤` characterizes equality `i = j`
(Appendix A.2, Remark 1.2). -/
theorem dmEq_eq_top_iff_of_boolean {β : Type*} [BooleanAlgebra β] (i j : β) :
    @dmEq β (DeMorganAlgebra.ofBooleanAlgebra β) i j = ⊤ ↔ i = j := by
  change (i ⊓ j) ⊔ (iᶜ ⊓ jᶜ) = ⊤ ↔ i = j
  constructor
  · intro h
    apply le_antisymm
    · have h1 : i = (i ⊓ (i ⊓ j)) ⊔ (i ⊓ (iᶜ ⊓ jᶜ)) := by
        rw [← inf_sup_left, h, inf_top_eq]
      rw [← inf_assoc, inf_idem, ← inf_assoc, inf_compl_eq_bot, bot_inf_eq, sup_bot_eq] at h1
      exact inf_eq_left.mp h1.symm
    · have h2 : j = (j ⊓ (i ⊓ j)) ⊔ (j ⊓ (iᶜ ⊓ jᶜ)) := by
        rw [← inf_sup_left, h, inf_top_eq]
      have hjc : j ⊓ (iᶜ ⊓ jᶜ) = ⊥ := by
        rw [inf_comm iᶜ jᶜ, ← inf_assoc, inf_compl_eq_bot, bot_inf_eq]
      rw [hjc, sup_bot_eq, inf_comm i j, ← inf_assoc, inf_idem, inf_comm] at h2
      exact inf_eq_right.mp h2.symm
  · rintro rfl
    rw [inf_idem, inf_idem, sup_compl_eq_top]

end Coercion

/-! ### Concrete Non-Boolean Models: `DM3` and `unitInterval` -/

/-- The 3-element Kleene/De Morgan chain `{zero < mid < one}` with `midᶜ = mid`. -/
inductive DM3 : Type
  | zero
  | mid
  | one
  deriving DecidableEq, Repr

namespace DM3

/-- Numeric rank of `DM3` elements for the linear order `zero < mid < one`. -/
def toNat : DM3 → ℕ
  | zero => 0
  | mid => 1
  | one => 2

/-- Negation on `DM3`: swaps `zero` and `one` and fixes `mid`. -/
def neg : DM3 → DM3
  | zero => one
  | mid => mid
  | one => zero

instance instLinearOrder : LinearOrder DM3 :=
  LinearOrder.lift' toNat (by intro a b h; cases a <;> cases b <;> simp_all [toNat])

instance instBoundedOrder : BoundedOrder DM3 where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

instance instCompl : Compl DM3 where
  compl := neg

instance instDeMorganAlgebra : DeMorganAlgebra DM3 where
  compl_compl x := by cases x <;> rfl
  compl_sup x y := by cases x <;> cases y <;> decide
  compl_inf x y := by cases x <;> cases y <;> decide

/-- `dmCoeNaive` fails the `η`-constancy law in `DM3` (Appendix A.1, Remark 1.1). -/
theorem dmCoeNaive_not_self : dmCoeNaive DM3.mid DM3.one DM3.one ≠ DM3.one := by
  decide

/-- `dmEq` fails reflexivity to `⊤` in `DM3` (Appendix A.2, Remark 1.2). -/
theorem dmEq_mid_ne_top : dmEq DM3.mid DM3.mid ≠ (⊤ : DM3) := by
  decide

end DM3

/-- The topological unit interval `[0, 1]` with `min`, `max`, and `x ↦ 1 - x` forms a
non-Boolean De Morgan algebra (Section 2.3.1). -/
@[instance_reducible]
noncomputable def unitIntervalDeMorganAlgebra : DeMorganAlgebra unitInterval where
  __ := (inferInstance : DistribLattice unitInterval)
  __ := (inferInstance : BoundedOrder unitInterval)
  compl := unitInterval.symm
  compl_compl x := unitInterval.symm_symm x
  compl_sup x y := by
    apply Subtype.ext
    change 1 - max (x : ℝ) (y : ℝ) = min (1 - (x : ℝ)) (1 - (y : ℝ))
    rcases le_total (x : ℝ) (y : ℝ) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  compl_inf x y := by
    apply Subtype.ext
    change 1 - min (x : ℝ) (y : ℝ) = max (1 - (x : ℝ)) (1 - (y : ℝ))
    rcases le_total (x : ℝ) (y : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]

/-! ### Impossibility of an Equality Term in De Morgan Algebras (Appendix A.2) -/

/-- Terms in the language of De Morgan algebras over `n` variables. -/
inductive DMTerm (n : ℕ) : Type
  | var (i : Fin n)
  | bot
  | top
  | sup (a b : DMTerm n)
  | inf (a b : DMTerm n)
  | compl (a : DMTerm n)

/-- Interpretation of a De Morgan algebra term in any `DeMorganAlgebra`. -/
def DMTerm.eval {n : ℕ} {α : Type*} [DeMorganAlgebra α] (v : Fin n → α) : DMTerm n → α
  | .var i => v i
  | .bot => ⊥
  | .top => ⊤
  | .sup a b => a.eval v ⊔ b.eval v
  | .inf a b => a.eval v ⊓ b.eval v
  | .compl a => (a.eval v)ᶜ

private theorem dm3_sup_eq_top_iff (x y : DM3) : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  cases x <;> cases y <;> decide

private theorem dm3_sup_eq_bot_iff (x y : DM3) : x ⊔ y = ⊥ ↔ x = ⊥ ∧ y = ⊥ := by
  cases x <;> cases y <;> decide

private theorem dm3_inf_eq_top_iff (x y : DM3) : x ⊓ y = ⊤ ↔ x = ⊤ ∧ y = ⊤ := by
  cases x <;> cases y <;> decide

private theorem dm3_inf_eq_bot_iff (x y : DM3) : x ⊓ y = ⊥ ↔ x = ⊥ ∨ y = ⊥ := by
  cases x <;> cases y <;> decide

/-- If a De Morgan term evaluates to `⊤` (resp. `⊥`) at the constant `DM3.mid` valuation,
then it evaluates to `⊤` (resp. `⊥`) at every valuation in `DM3`. -/
private theorem dmTerm_eval_mid_imp_all {n : ℕ} (t : DMTerm n) :
    (t.eval (fun _ ↦ DM3.mid) = ⊤ → ∀ v : Fin n → DM3, t.eval v = ⊤) ∧
    (t.eval (fun _ ↦ DM3.mid) = ⊥ → ∀ v : Fin n → DM3, t.eval v = ⊥) := by
  induction t with
  | var i =>
    exact ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
  | bot =>
    exact ⟨(fun h ↦ nomatch h), fun _ _ ↦ rfl⟩
  | top =>
    exact ⟨fun _ _ ↦ rfl, (fun h ↦ nomatch h)⟩
  | sup a b iha ihb =>
    constructor
    · intro h v
      rcases (dm3_sup_eq_top_iff _ _).mp h with ha | hb
      · simp only [DMTerm.eval, iha.1 ha v, top_sup_eq]
      · simp only [DMTerm.eval, ihb.1 hb v, sup_top_eq]
    · intro h v
      rcases (dm3_sup_eq_bot_iff _ _).mp h with ⟨ha, hb⟩
      simp only [DMTerm.eval, iha.2 ha v, ihb.2 hb v, bot_sup_eq]
  | inf a b iha ihb =>
    constructor
    · intro h v
      rcases (dm3_inf_eq_top_iff _ _).mp h with ⟨ha, hb⟩
      simp only [DMTerm.eval, iha.1 ha v, ihb.1 hb v, top_inf_eq]
    · intro h v
      rcases (dm3_inf_eq_bot_iff _ _).mp h with ha | hb
      · simp only [DMTerm.eval, iha.2 ha v, bot_inf_eq]
      · simp only [DMTerm.eval, ihb.2 hb v, inf_bot_eq]
  | compl a iha =>
    constructor
    · intro h v
      have ha : a.eval (fun _ ↦ DM3.mid) = ⊥ := DeMorganAlgebra.compl_eq_top_iff.mp h
      simp only [DMTerm.eval, iha.2 ha v, DeMorganAlgebra.compl_bot]
    · intro h v
      have ha : a.eval (fun _ ↦ DM3.mid) = ⊤ := DeMorganAlgebra.compl_eq_bot_iff.mp h
      simp only [DMTerm.eval, iha.1 ha v, DeMorganAlgebra.compl_top]

/-- No binary De Morgan term `t : DMTerm 2` can express equality `t(i, j) = ⊤ ↔ i = j`
in `DM3` (stronger impossibility confirming Appendix A.2, Remark 1.2). -/
theorem no_deMorgan_eq_term :
    ¬ ∃ t : DMTerm 2, ∀ i j : DM3, t.eval ![i, j] = ⊤ ↔ i = j := by
  rintro ⟨t, ht⟩
  have hmid : t.eval (fun _ ↦ DM3.mid) = ⊤ := by
    have h := (ht DM3.mid DM3.mid).mpr rfl
    have heq : (![DM3.mid, DM3.mid] : Fin 2 → DM3) = fun _ ↦ DM3.mid := by
      funext k
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rwa [heq] at h
  have hall := (dmTerm_eval_mid_imp_all t).1 hmid ![DM3.zero, DM3.one]
  have hneq : DM3.zero = DM3.one := (ht DM3.zero DM3.one).mp hall
  cases hneq

/-! ### The Free De Morgan Algebra `FreeDeMorgan n` -/

/-- Literal truth assignments on `n` variables: `(k, false)` is `x_k` and `(k, true)` is
`~x_k`. -/
abbrev LitVal (n : ℕ) : Type := Fin n × Bool → Bool

/-- Order-reversing involution on literal valuations: `flip v (k, b) = !(v (k, !b))`. -/
def LitVal.flip {n : ℕ} (v : LitVal n) : LitVal n :=
  fun p ↦ !(v (p.1, !p.2))

/-- `LitVal.flip` is an involution. -/
@[simp]
theorem LitVal.flip_flip {n : ℕ} (v : LitVal n) : v.flip.flip = v := by
  funext ⟨k, b⟩
  simp only [LitVal.flip, Bool.not_not]

/-- `LitVal.flip` is antitone. -/
theorem LitVal.flip_antitone {n : ℕ} : Antitone (@LitVal.flip n) := by
  intro u v huv ⟨k, b⟩
  have h := huv (k, !b)
  simp only [LitVal.flip]
  cases hu : u (k, !b) <;> cases hv : v (k, !b) <;> simp_all

/-- The free De Morgan algebra on `n` generators, represented concretely as the bounded
distributive lattice of monotone Boolean functions on the `2n` literals `Fin n × Bool`
with De Morgan negation `fᶜ v := !(f v.flip)`. -/
@[ext]
structure FreeDeMorgan (n : ℕ) : Type where
  /-- Underlying monotone Boolean function on literal valuations. -/
  toFun : LitVal n →o Bool

namespace FreeDeMorgan

instance instFunLike (n : ℕ) : FunLike (FreeDeMorgan n) (LitVal n) Bool where
  coe f := f.toFun
  coe_injective _ _ h := FreeDeMorgan.ext (DFunLike.coe_injective h)

/-- Pointwise evaluation of a `FreeDeMorgan n` element at a literal valuation. -/
@[simp]
theorem toFun_apply {n : ℕ} (f : FreeDeMorgan n) (v : LitVal n) :
    f.toFun v = f v := by rfl

instance instLE (n : ℕ) : LE (FreeDeMorgan n) where
  le f g := ∀ v : LitVal n, f v ≤ g v

instance instLT (n : ℕ) : LT (FreeDeMorgan n) where
  lt f g := f ≤ g ∧ ¬ g ≤ f

instance instMax (n : ℕ) : Max (FreeDeMorgan n) where
  max f g := ⟨⟨fun v ↦ f v || g v, fun u v huv ↦ by
    have hf := f.toFun.monotone huv
    have hg := g.toFun.monotone huv
    cases hfu : f u <;> cases hgu : g u <;> cases hfv : f v <;> cases hgv : g v <;> simp_all⟩⟩

instance instMin (n : ℕ) : Min (FreeDeMorgan n) where
  min f g := ⟨⟨fun v ↦ f v && g v, fun u v huv ↦ by
    have hf := f.toFun.monotone huv
    have hg := g.toFun.monotone huv
    cases hfu : f u <;> cases hgu : g u <;> cases hfv : f v <;> cases hgv : g v <;> simp_all⟩⟩

instance instBot (n : ℕ) : Bot (FreeDeMorgan n) where
  bot := ⟨⟨fun _ ↦ false, fun _ _ _ ↦ le_rfl⟩⟩

instance instTop (n : ℕ) : Top (FreeDeMorgan n) where
  top := ⟨⟨fun _ ↦ true, fun _ _ _ ↦ le_rfl⟩⟩

instance instCompl (n : ℕ) : Compl (FreeDeMorgan n) where
  compl f := ⟨⟨fun v ↦ !(f v.flip), fun u v huv ↦ by
    have h := f.toFun.monotone (LitVal.flip_antitone huv)
    cases hfu : f u.flip <;> cases hfv : f v.flip <;> simp_all⟩⟩

instance instDistribLattice (n : ℕ) : DistribLattice (FreeDeMorgan n) where
  sup := max
  inf := min
  le_refl _ _ := le_rfl
  le_trans _ _ _ hab hbc v := le_trans (hab v) (hbc v)
  le_antisymm _ _ hab hba := DFunLike.ext _ _ fun v ↦ le_antisymm (hab v) (hba v)
  le_sup_left f g v := by
    change f v ≤ (f v || g v)
    cases f v <;> cases g v <;> decide
  le_sup_right f g v := by
    change g v ≤ (f v || g v)
    cases f v <;> cases g v <;> decide
  sup_le f g h hf hg v := by
    have hfv := hf v
    have hgv := hg v
    change (f v || g v) ≤ h v
    cases h1 : f v <;> cases h2 : g v <;> cases h3 : h v <;> simp_all
  inf_le_left f g v := by
    change (f v && g v) ≤ f v
    cases f v <;> cases g v <;> decide
  inf_le_right f g v := by
    change (f v && g v) ≤ g v
    cases f v <;> cases g v <;> decide
  le_inf f g h hf hg v := by
    have hfv := hf v
    have hgv := hg v
    change f v ≤ (g v && h v)
    cases h1 : f v <;> cases h2 : g v <;> cases h3 : h v <;> simp_all
  le_sup_inf f g h v := by
    change ((f v || g v) && (f v || h v)) ≤ (f v || (g v && h v))
    cases f v <;> cases g v <;> cases h v <;> decide

instance instBoundedOrder (n : ℕ) : BoundedOrder (FreeDeMorgan n) where
  le_top f v := by
    change f v ≤ true
    cases f v <;> decide
  bot_le f v := by
    change false ≤ f v
    cases f v <;> decide

/-- Evaluation of `⊥` at any literal valuation is `false`. -/
@[simp]
theorem bot_apply {n : ℕ} (v : LitVal n) : (⊥ : FreeDeMorgan n) v = false := by rfl

/-- Evaluation of `⊤` at any literal valuation is `true`. -/
@[simp]
theorem top_apply {n : ℕ} (v : LitVal n) : (⊤ : FreeDeMorgan n) v = true := by rfl

/-- Evaluation of `f ⊔ g` is pointwise Boolean disjunction. -/
@[simp]
theorem sup_apply {n : ℕ} (f g : FreeDeMorgan n) (v : LitVal n) :
    (f ⊔ g) v = (f v || g v) := by rfl

/-- Evaluation of `f ⊓ g` is pointwise Boolean conjunction. -/
@[simp]
theorem inf_apply {n : ℕ} (f g : FreeDeMorgan n) (v : LitVal n) :
    (f ⊓ g) v = (f v && g v) := by rfl

/-- Evaluation of `fᶜ` is `!(f v.flip)`. -/
@[simp]
theorem compl_apply {n : ℕ} (f : FreeDeMorgan n) (v : LitVal n) :
    fᶜ v = !(f v.flip) := by rfl

instance instDeMorganAlgebra (n : ℕ) : DeMorganAlgebra (FreeDeMorgan n) where
  compl_compl f := by
    apply DFunLike.ext
    intro v
    simp only [compl_apply, LitVal.flip_flip, Bool.not_not]
  compl_sup f g := by
    apply DFunLike.ext
    intro v
    simp only [compl_apply, sup_apply, inf_apply, Bool.not_or]
  compl_inf f g := by
    apply DFunLike.ext
    intro v
    simp only [compl_apply, inf_apply, sup_apply, Bool.not_and]

instance instDecidableEq (n : ℕ) : DecidableEq (FreeDeMorgan n) := fun f g ↦
  decidable_of_iff (∀ v : LitVal n, f v = g v)
    ⟨fun h ↦ DFunLike.ext _ _ h, fun h v ↦ congrArg (fun x : FreeDeMorgan n ↦ x v) h⟩

/-- The `k`-th generator `var k` of `FreeDeMorgan n`. -/
def var {n : ℕ} (k : Fin n) : FreeDeMorgan n :=
  ⟨⟨fun v ↦ v (k, false), fun _ _ huv ↦ huv (k, false)⟩⟩

/-- Evaluating `var k` at `v` reads the positive literal `(k, false)`. -/
@[simp]
theorem var_apply {n : ℕ} (k : Fin n) (v : LitVal n) : var k v = v (k, false) := by rfl

/-- Evaluating `(var k)ᶜ` at `v` reads the negative literal `(k, true)`. -/
theorem var_compl_apply {n : ℕ} (k : Fin n) (v : LitVal n) : (var k)ᶜ v = v (k, true) := by
  simp only [compl_apply, var_apply, LitVal.flip, Bool.not_false, Bool.not_not]

/-- The least literal valuation `fun _ ↦ false`. -/
def botVal (n : ℕ) : LitVal n := fun _ ↦ false

/-- Evaluation of `botVal n` at any literal is `false`. -/
@[simp]
theorem botVal_apply (n : ℕ) (p : Fin n × Bool) : botVal n p = false := by rfl

/-- An element of `FreeDeMorgan n` equals `⊤` if and only if it takes value `true` at
the least valuation `botVal n`. -/
theorem eq_top_iff {n : ℕ} (f : FreeDeMorgan n) : f = ⊤ ↔ f (botVal n) = true := by
  constructor
  · rintro rfl
    exact top_apply (botVal n)
  · intro h
    apply DFunLike.ext
    intro v
    have hle : botVal n ≤ v := fun _ ↦ by simp only [botVal, Bool.false_le]
    have hmon := f.toFun.monotone hle
    rw [toFun_apply, toFun_apply, h] at hmon
    cases hfv : f v
    · rw [hfv] at hmon
      exact absurd (hmon rfl) (by decide)
    · rfl

/-- `⊥ ≠ ⊤` in `FreeDeMorgan n`. -/
theorem bot_ne_top (n : ℕ) : (⊥ : FreeDeMorgan n) ≠ ⊤ := by
  intro h
  have h0 := congrArg (fun f : FreeDeMorgan n ↦ f (botVal n)) h
  rw [bot_apply, top_apply] at h0
  cases h0

/-- Join-primeness of `⊤` in `FreeDeMorgan n`: `f ⊔ g = ⊤ ↔ f = ⊤ ∨ g = ⊤`. -/
theorem sup_eq_top_iff {n : ℕ} (f g : FreeDeMorgan n) :
    f ⊔ g = ⊤ ↔ f = ⊤ ∨ g = ⊤ := by
  simp only [eq_top_iff, sup_apply, Bool.or_eq_true]

/-- Meet equals `⊤` if and only if both factors equal `⊤`. -/
theorem inf_eq_top_iff {n : ℕ} (f g : FreeDeMorgan n) :
    f ⊓ g = ⊤ ↔ f = ⊤ ∧ g = ⊤ := by
  simp only [eq_top_iff, inf_apply, Bool.and_eq_true]

/-- Contradiction `fᶜ ⊓ f = ⊤` is impossible in `FreeDeMorgan n`. -/
theorem compl_inf_self_ne_top {n : ℕ} (f : FreeDeMorgan n) : fᶜ ⊓ f ≠ ⊤ := by
  intro h
  rw [inf_eq_top_iff, DeMorganAlgebra.compl_eq_top_iff] at h
  exact bot_ne_top n (h.1.symm.trans h.2)

/-- Excluded middle `var k ⊔ (var k)ᶜ = ⊤` fails in `FreeDeMorgan n` (Section 2.3.1). -/
theorem var_sup_compl_ne_top {n : ℕ} (k : Fin n) :
    var k ⊔ (var k)ᶜ ≠ ⊤ := by
  intro h
  rw [sup_eq_top_iff, eq_top_iff, eq_top_iff] at h
  rcases h with h | h
  · rw [var_apply] at h; cases h
  · rw [var_compl_apply] at h; cases h

/-- `dmEq (var k) (var k) ≠ ⊤` in `FreeDeMorgan n` (Appendix A.2, Remark 1.2). -/
theorem dmEq_var_self_ne_top {n : ℕ} (k : Fin n) :
    dmEq (var k) (var k) ≠ ⊤ := by
  rw [dmEq_self]
  exact var_sup_compl_ne_top k

/-- `dmCoeNaive (var k) ⊤ ⊤ ≠ ⊤` in `FreeDeMorgan n` (Appendix A.1, Remark 1.1). -/
theorem dmCoeNaive_var_ne_top {n : ℕ} (k : Fin n) :
    dmCoeNaive (var k) ⊤ ⊤ ≠ ⊤ := by
  rw [dmCoeNaive_self, top_inf_eq]
  exact var_sup_compl_ne_top k

/-- Pushforward of a literal valuation along a substitution `σ : Fin n → FreeDeMorgan m`. -/
def pushVal {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (w : LitVal m) : LitVal n :=
  fun p ↦ if p.2 then (σ p.1)ᶜ w else σ p.1 w

/-- Evaluation of `pushVal σ w` on positive literals `(k, false)`. -/
@[simp]
theorem pushVal_false {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (w : LitVal m) (k : Fin n) :
    pushVal σ w (k, false) = σ k w := by rfl

/-- Evaluation of `pushVal σ w` on negative literals `(k, true)`. -/
@[simp]
theorem pushVal_true {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (w : LitVal m) (k : Fin n) :
    pushVal σ w (k, true) = (σ k)ᶜ w := by rfl

/-- `pushVal σ` is monotone. -/
theorem pushVal_monotone {m n : ℕ} (σ : Fin n → FreeDeMorgan m) :
    Monotone (pushVal σ) := by
  intro u v huv ⟨k, b⟩
  cases b
  · exact (σ k).toFun.monotone huv
  · exact (σ k)ᶜ.toFun.monotone huv

/-- `pushVal σ` commutes with `LitVal.flip`. -/
theorem pushVal_flip {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (w : LitVal m) :
    pushVal σ w.flip = (pushVal σ w).flip := by
  funext ⟨k, b⟩
  cases b
  · simp only [pushVal, LitVal.flip, compl_apply, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_not]
  · simp only [pushVal, LitVal.flip, compl_apply, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true, LitVal.flip_flip]

/-- Simultaneous substitution of `σ : Fin n → FreeDeMorgan m` into `f : FreeDeMorgan n`. -/
def subst {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (f : FreeDeMorgan n) : FreeDeMorgan m :=
  ⟨⟨fun w ↦ f (pushVal σ w), fun _ _ huv ↦ f.toFun.monotone (pushVal_monotone σ huv)⟩⟩

/-- Evaluation of `subst σ f` at `w`. -/
@[simp]
theorem subst_apply {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (f : FreeDeMorgan n)
    (w : LitVal m) : subst σ f w = f (pushVal σ w) := by rfl

/-- `subst σ` preserves `⊥`. -/
@[simp]
theorem subst_bot {m n : ℕ} (σ : Fin n → FreeDeMorgan m) :
    subst σ (⊥ : FreeDeMorgan n) = ⊥ := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, bot_apply]

/-- `subst σ` preserves `⊤`. -/
@[simp]
theorem subst_top {m n : ℕ} (σ : Fin n → FreeDeMorgan m) :
    subst σ (⊤ : FreeDeMorgan n) = ⊤ := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, top_apply]

/-- `subst σ` preserves `⊔`. -/
@[simp]
theorem subst_sup {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (f g : FreeDeMorgan n) :
    subst σ (f ⊔ g) = subst σ f ⊔ subst σ g := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, sup_apply]

/-- `subst σ` preserves `⊓`. -/
@[simp]
theorem subst_inf {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (f g : FreeDeMorgan n) :
    subst σ (f ⊓ g) = subst σ f ⊓ subst σ g := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, inf_apply]

/-- `subst σ` preserves `ᶜ`. -/
@[simp]
theorem subst_compl {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (f : FreeDeMorgan n) :
    subst σ fᶜ = (subst σ f)ᶜ := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, compl_apply, pushVal_flip]

/-- `subst σ` maps `var k` to `σ k`. -/
@[simp]
theorem subst_var {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (k : Fin n) :
    subst σ (var k) = σ k := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply, var_apply, pushVal, Bool.false_eq_true, ↓reduceIte]

/-- `subst σ` preserves `dmCoe`. -/
@[simp]
theorem subst_dmCoe {m n : ℕ} (σ : Fin n → FreeDeMorgan m) (k i₀ i₁ : FreeDeMorgan n) :
    subst σ (dmCoe k i₀ i₁) = dmCoe (subst σ k) (subst σ i₀) (subst σ i₁) := by
  simp only [dmCoe, subst_sup, subst_inf, subst_compl]

/-- Substitution by the identity variable map `var` is the identity. -/
@[simp]
theorem subst_id {n : ℕ} (f : FreeDeMorgan n) : subst var f = f := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply]
  congr 1
  funext ⟨k, b⟩
  cases b <;> simp only [pushVal, var_apply, var_compl_apply, Bool.false_eq_true, ↓reduceIte]

/-- Substitution is associative (`subst τ (subst σ f) = subst (fun k ↦ subst τ (σ k)) f`). -/
theorem subst_comp {k m n : ℕ} (τ : Fin m → FreeDeMorgan k) (σ : Fin n → FreeDeMorgan m)
    (f : FreeDeMorgan n) :
    subst τ (subst σ f) = subst (fun i ↦ subst τ (σ i)) f := by
  apply DFunLike.ext
  intro w
  simp only [subst_apply]
  congr 1
  funext ⟨i, b⟩
  cases b
  · simp only [pushVal, Bool.false_eq_true, ↓reduceIte, subst_apply]
  · simp only [pushVal, ↓reduceIte, compl_apply, subst_apply, pushVal_flip]

/-- Evaluation of a `FreeDeMorgan n` element at a Boolean vertex `v : Fin n → Bool`. -/
def evalBool {n : ℕ} (v : Fin n → Bool) (f : FreeDeMorgan n) : Bool :=
  f (fun p ↦ if p.2 then !(v p.1) else v p.1)

/-- `evalBool` preserves `⊥`. -/
@[simp]
theorem evalBool_bot {n : ℕ} (v : Fin n → Bool) : evalBool v (⊥ : FreeDeMorgan n) = false := by
  simp only [evalBool, bot_apply]

/-- `evalBool` preserves `⊤`. -/
@[simp]
theorem evalBool_top {n : ℕ} (v : Fin n → Bool) : evalBool v (⊤ : FreeDeMorgan n) = true := by
  simp only [evalBool, top_apply]

/-- `evalBool` preserves `⊔`. -/
@[simp]
theorem evalBool_sup {n : ℕ} (v : Fin n → Bool) (f g : FreeDeMorgan n) :
    evalBool v (f ⊔ g) = (evalBool v f || evalBool v g) := by
  simp only [evalBool, sup_apply]

/-- `evalBool` preserves `⊓`. -/
@[simp]
theorem evalBool_inf {n : ℕ} (v : Fin n → Bool) (f g : FreeDeMorgan n) :
    evalBool v (f ⊓ g) = (evalBool v f && evalBool v g) := by
  simp only [evalBool, inf_apply]

/-- `evalBool` preserves `ᶜ`. -/
@[simp]
theorem evalBool_compl {n : ℕ} (v : Fin n → Bool) (f : FreeDeMorgan n) :
    evalBool v fᶜ = !(evalBool v f) := by
  simp only [evalBool, compl_apply]
  congr 2
  funext ⟨k, b⟩
  cases b <;> simp only [LitVal.flip, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.not_not]

/-- `evalBool` maps `var k` to `v k`. -/
@[simp]
theorem evalBool_var {n : ℕ} (v : Fin n → Bool) (k : Fin n) :
    evalBool v (var k) = v k := by
  simp only [evalBool, var_apply, Bool.false_eq_true, ↓reduceIte]

/-- `evalBool` commutes with `subst`. -/
theorem evalBool_subst {m n : ℕ} (v : Fin m → Bool) (σ : Fin n → FreeDeMorgan m)
    (f : FreeDeMorgan n) :
    evalBool v (subst σ f) = evalBool (fun k ↦ evalBool v (σ k)) f := by
  simp only [evalBool, subst_apply]
  congr 1
  funext ⟨k, b⟩
  cases b
  · simp only [pushVal, Bool.false_eq_true, ↓reduceIte]
  · simp only [pushVal, ↓reduceIte]
    exact evalBool_compl v (σ k)

/-- If `f = ⊤`, then `evalBool v f = true` for every Boolean vertex `v`. -/
theorem evalBool_eq_true_of_eq_top {n : ℕ} {f : FreeDeMorgan n} (hf : f = ⊤)
    (v : Fin n → Bool) : evalBool v f = true := by
  rw [hf, evalBool_top]

end FreeDeMorgan

end Papers.arxiv_2511_21209
