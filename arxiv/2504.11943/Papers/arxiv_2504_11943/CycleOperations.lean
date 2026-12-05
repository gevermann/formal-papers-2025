module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11943.CycleSemiring

import Mathlib.Tactic.Ring

/-!
# Cycle Length Operations and Reduction Lemmas

Formalization of cycle length multiplication ($A \otimes p$), solution-set finset operations,
cycle length division ($A \oslash p$), contraction ($A \boxslash p$), the inversion lemma, and
the product-reduction lemma from
Section 4 (`lines 603-627`, `788-945`) of `2026-01-07_div_R1.tex`.

## Main declarations

- **Cycle length multiplication**: `CycleSum.cycleScale`, `CycleSum.coeff_cycleScale`,
  `CycleSum.support_cycleScale`, `CycleSum.size_cycleScale`, `CycleSum.cycleScale_mul`,
  `CycleSum.cycleScale_injective`, `CycleSum.cycleScale_ne_zero`, `CycleSum.cycleScale_example`.
- **Finset solution-set operations**: `CycleSum.addCycleFinset`, `CycleSum.mem_addCycleFinset`,
  `CycleSum.scaleCycleFinset`, `CycleSum.mem_scaleCycleFinset`, `CycleSum.card_scaleCycleFinset`.
- **Cycle length division**: `CycleSum.cycleDiv`, `CycleSum.coeff_cycleDiv`,
  `CycleSum.support_cycleDiv`, `CycleSum.size_cycleDiv_le`, `CycleSum.cycleDiv_mul`,
  `CycleSum.cycleDiv_ne_zero_of_dvdAll`, `CycleSum.cycleDiv_le_of_le`, `CycleSum.cycleDiv_example`.
- **Contraction**: `CycleSum.cycleContractPrime`, `CycleSum.coeff_cycleContractPrime`,
  `CycleSum.size_cycleContractPrime`, `CycleSum.support_cycleContractPrime`,
  `CycleSum.cycleContractPrime_comm`, `CycleSum.cycleContract`, `CycleSum.cycleContract_prime`,
  `CycleSum.cycleContract_mul`, `CycleSum.size_cycleContract`, `CycleSum.cycleContract_ne_zero`,
  `CycleSum.support_cycleContract_dvd`, `CycleSum.finsetLcm_support_cycleContract_dvd`,
  `CycleSum.cycleContract_add`, `CycleSum.cycleContract_example_three`,
  `CycleSum.cycleContract_example_six`.
- **Inversion and product reduction**: `CycleSum.cycleDiv_cycleScale`,
  `CycleSum.cycleScale_cycleDiv`, `CycleSum.cycleContractPrime_mul_cycleDiv`,
  `CycleSum.cycleContract_mul_cycleDiv_of_prime`.

## Source correspondence

- Section 4 (`lines 604-619`): `CycleSum.cycleScale`, `CycleSum.coeff_cycleScale`,
  `CycleSum.cycleScale_example`.
- Section 4 (`lines 622-626`): `CycleSum.addCycleFinset`, `CycleSum.scaleCycleFinset`.
- Section 4.2 (`lines 791-801`): `CycleSum.cycleDiv`, `CycleSum.coeff_cycleDiv`,
  `CycleSum.support_cycleDiv`, `CycleSum.cycleDiv_example`.
- Section 4.2 (`lines 803-835`):
  `CycleSum.cycleContractPrime`, `CycleSum.cycleContract`, `CycleSum.cycleScale_mul`,
  `CycleSum.cycleDiv_mul`, `CycleSum.cycleContract_mul`, `CycleSum.cycleContract_example_three`,
  `CycleSum.cycleContract_example_six`.
- Section 4.2 (`lines 887-893`):
  `CycleSum.cycleDiv_cycleScale`, `CycleSum.cycleScale_cycleDiv`.
- Section 4.2 (`lines 897-943`):
  `CycleSum.cycleContractPrime_mul_cycleDiv`, `CycleSum.cycleContract_mul_cycleDiv_of_prime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

private lemma induction_aux {P : CycleSum → Prop} (h0 : P 0)
    (hadd : ∀ (a : ℕ+) (c : ℕ) (A : CycleSum), c ≠ 0 → P A → P (c • cycle a + A))
    (A : CycleSum) : P A := by
  obtain ⟨f⟩ := A
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add a c f _ hc ih =>
    have hsingle : (⟨Finsupp.single a c⟩ : CycleSum) = c • cycle a := by
      apply ext_coeff
      intro l hl
      have hpos : 0 < l := Nat.pos_of_ne_zero hl
      rw [coeff_def, dite_eq_left hpos, coeff_nsmul, coeff_cycle]
      simp only [Finsupp.single_apply, a.pos.ne', ne_eq, not_false_eq_true, true_and]
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact False.elim (h2 (congrArg PNat.val h1.symm))
      · exact False.elim (h1 (Subtype.ext h2.symm))
      · rw [mul_zero]
    have hadd_eq : (⟨Finsupp.single a c + f⟩ : CycleSum) = c • cycle a + ⟨f⟩ := by
      rw [← hsingle]
      rfl
    rw [hadd_eq]
    exact hadd a c ⟨f⟩ hc ih

/-- Monotonicity of `size` with respect to the coefficientwise partial order on `CycleSum`. -/
theorem size_le_of_le {A B : CycleSum} (h : A ≤ B) : A.size ≤ B.size := by
  have hsum : (B - A).size + A.size = B.size := by
    rw [← size.map_add, tsub_add_cancel_of_le h]
  omega

/-! ### Section 4: Cycle Length Multiplication ($A \otimes p$) -/

/-- Cycle length multiplication $A \otimes p$: multiplies the length of every cycle in `A`
by `p` (returning `0` when `p = 0`). -/
noncomputable def cycleScale (A : CycleSum) (p : ℕ) : CycleSum :=
  if hp : 0 < p then
    ⟨Finsupp.embDomain
      ⟨fun q : ℕ+ ↦ Nat.toPNat (p * q) (Nat.mul_pos hp q.pos),
        fun _ _ h ↦ Subtype.ext (Nat.mul_left_cancel hp (congrArg PNat.val h))⟩
      A.toFinsupp⟩
  else 0

/-- Multiplicity formula for `cycleScale A p`. -/
@[simp]
theorem coeff_cycleScale (A : CycleSum) (p a : ℕ) :
    (cycleScale A p).coeff a = if p ∣ a then A.coeff (a / p) else 0 := by
  by_cases hp : 0 < p
  · by_cases ha : 0 < a
    · simp only [cycleScale, hp, ↓reduceDIte]
      rw [coeff_def, dite_eq_left ha]
      by_cases hdvd : p ∣ a
      · have hqpos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hdvd) hp
        have hmul : Nat.toPNat a ha =
            (⟨fun q : ℕ+ ↦ Nat.toPNat (p * q) (Nat.mul_pos hp q.pos),
              fun _ _ h ↦ Subtype.ext (Nat.mul_left_cancel hp (congrArg PNat.val h))⟩ :
              ℕ+ ↪ ℕ+) (Nat.toPNat (a / p) hqpos) :=
          Subtype.ext (Nat.mul_div_cancel' hdvd).symm
        rw [hmul, Finsupp.embDomain_apply_self, ite_eq_left hdvd, coeff_def, dite_eq_left hqpos]
      · rw [ite_eq_right hdvd]
        refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
        rintro ⟨q, hq⟩
        apply hdvd
        have hval : p * (q : ℕ) = a := congrArg PNat.val hq
        exact ⟨q, hval.symm⟩
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      subst ha0
      simp
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    simp only [cycleScale, lt_self_iff_false, ↓reduceDIte, coeff_zero_left]
    symm
    rw [ite_eq_right_iff]
    intro h0
    rw [zero_dvd_iff.mp h0, Nat.zero_div, coeff_zero_right]

/-- Scaling by `0` yields `0`. -/
@[simp]
theorem cycleScale_zero (A : CycleSum) : cycleScale A 0 = 0 :=
  ext_coeff_all fun a ↦ by by_cases ha : a = 0 <;> simp [ha]

/-- Scaling by `1` is the identity. -/
@[simp]
theorem cycleScale_one (A : CycleSum) : cycleScale A 1 = A :=
  ext_coeff_all fun _ ↦ by simp

/-- Scaling `0` by any `p` yields `0`. -/
@[simp]
theorem cycleScale_zero_left (p : ℕ) : cycleScale 0 p = 0 :=
  ext_coeff_all fun _ ↦ by simp

/-- `cycleScale` distributes over addition. -/
@[simp]
theorem cycleScale_add (A B : CycleSum) (p : ℕ) :
    cycleScale (A + B) p = cycleScale A p + cycleScale B p :=
  ext_coeff_all fun a ↦ by simp only [coeff_add, coeff_cycleScale]; split_ifs <;> simp

/-- `cycleScale` commutes with `ℕ`-scalar multiplication. -/
theorem cycleScale_nsmul (n : ℕ) (A : CycleSum) (p : ℕ) :
    cycleScale (n • A) p = n • cycleScale A p :=
  ext_coeff_all fun a ↦ by simp only [coeff_nsmul, coeff_cycleScale]; split_ifs <;> simp

/-- Scaling a single cycle `cycle l` by `p` yields `cycle (p * l)`. -/
theorem cycleScale_cycle (l p : ℕ) : cycleScale (cycle l) p = cycle (p * l) := by
  apply ext_coeff_all
  intro a
  by_cases hp : p = 0
  · subst hp
    simp
  · by_cases hl : l = 0
    · subst hl
      simp
    · rw [coeff_cycleScale, coeff_cycle, coeff_cycle]
      have hpl : p * l ≠ 0 := mul_ne_zero hp hl
      simp only [hl, hpl, ne_eq, not_false_eq_true, true_and]
      by_cases ha : a = p * l
      · subst ha
        simp [Nat.mul_div_right l (Nat.pos_of_ne_zero hp)]
      · rw [ite_eq_right ha]
        split_ifs with hd hdiv
        · exact False.elim (ha (hdiv ▸ (Nat.mul_div_cancel' hd).symm))
        · rfl
        · rfl

/-- Support of `cycleScale A p` for `0 < p` is `scaleFinset p A.support`. -/
theorem support_cycleScale (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    (cycleScale A p).support = scaleFinset p A.support := by
  ext m
  rw [mem_support_iff, mem_scaleFinset, coeff_cycleScale]
  constructor
  · intro hm
    split_ifs at hm with hd
    · exact ⟨m / p, mem_support_iff.mpr hm, Nat.mul_div_cancel' hd⟩
    · exact False.elim (Nat.lt_irrefl 0 hm)
  · rintro ⟨i, hi, rfl⟩
    rw [ite_eq_left (dvd_mul_right p i), Nat.mul_div_right i hp]
    exact mem_support_iff.mp hi

/-- Vertex count of `cycleScale A p` equals `p * A.size`. -/
theorem size_cycleScale (A : CycleSum) (p : ℕ) :
    (cycleScale A p).size = p * A.size := by
  by_cases hp : 0 < p
  · rw [size_def, support_cycleScale A hp, size_def, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun l _ ↦ p * l) ?_ ?_ ?_ ?_
    · intro l hl
      exact mem_scaleFinset.mpr ⟨l, hl, rfl⟩
    · intro a _ b _ h
      exact Nat.mul_left_cancel hp h
    · intro m hm
      obtain ⟨l, hl, rfl⟩ := mem_scaleFinset.mp hm
      exact ⟨l, hl, rfl⟩
    · intro l _
      rw [coeff_cycleScale, ite_eq_left (dvd_mul_right p l), Nat.mul_div_right l hp]
      ring
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    simp

/-- Multiplicativity of cycle length scaling (`\label{eq:pq}` part 1):
`(A ⊗ p) ⊗ q = A ⊗ (p * q)`. -/
theorem cycleScale_mul (A : CycleSum) (p q : ℕ) :
    cycleScale (cycleScale A p) q = cycleScale A (p * q) := by
  apply ext_coeff_all
  intro a
  by_cases hp : p = 0
  · subst hp; simp
  by_cases hq : q = 0
  · subst hq; simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  rw [coeff_cycleScale, coeff_cycleScale, coeff_cycleScale]
  have hiff : (q ∣ a ∧ p ∣ a / q) ↔ p * q ∣ a := by
    constructor
    · rintro ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
      rw [Nat.mul_div_right k hq_pos] at hm
      exact ⟨m, by rw [hm]; ring⟩
    · rintro ⟨m, rfl⟩
      refine ⟨⟨p * m, by ring⟩, ?_⟩
      rw [show p * q * m = q * (p * m) by ring, Nat.mul_div_right _ hq_pos]
      exact dvd_mul_right p m
  by_cases h : p * q ∣ a
  · obtain ⟨hqd, hpd⟩ := hiff.mpr h
    simp [h, hqd, hpd, Nat.div_div_eq_div_mul, mul_comm q p]
  · rw [ite_eq_right h]
    split_ifs with hq1 hp1
    · exact False.elim (h (hiff.mp ⟨hq1, hp1⟩))
    · rfl
    · rfl

/-- Cycle length scaling by a positive integer `p > 0` is injective. -/
theorem cycleScale_injective {p : ℕ} (hp : 0 < p) :
    Function.Injective (cycleScale · p) := fun _ _ h ↦ ext_coeff_all fun a ↦ by
  have hc := congrArg (fun X : CycleSum ↦ X.coeff (p * a)) h
  simpa [coeff_cycleScale, Nat.mul_div_right a hp] using hc

/-- Scaling a nonzero sum of cycles by `p > 0` produces a nonzero sum of cycles. -/
theorem cycleScale_ne_zero {A : CycleSum} {p : ℕ} (hp : 0 < p) (hA : A ≠ 0) :
    cycleScale A p ≠ 0 :=
  fun h ↦ hA (cycleScale_injective hp (h.trans (cycleScale_zero_left p).symm))

/-- Source example (`lines 615-619`): $(2C_1 + 3C_2 + 5C_3) \otimes 3 = 2C_3 + 3C_6 + 5C_9$. -/
theorem cycleScale_example :
    cycleScale (2 • cycle 1 + 3 • cycle 2 + 5 • cycle 3) 3 =
      2 • cycle 3 + 3 • cycle 6 + 5 • cycle 9 := by
  simp only [cycleScale_add, cycleScale_nsmul, cycleScale_cycle]

/-! ### Section 4: Finset Solution-Set Operations -/

/-- Elementwise sum $\boldsymbol{A} + \boldsymbol{B} =
\{A + B \mid A \in \boldsymbol{A}, B \in \boldsymbol{B}\}$ of two finite sets of sums of cycles. -/
noncomputable def addCycleFinset (S₁ S₂ : Finset CycleSum) : Finset CycleSum :=
  Finset.image₂ (· + ·) S₁ S₂

/-- Membership in `addCycleFinset S₁ S₂`. -/
@[simp]
theorem mem_addCycleFinset {S₁ S₂ : Finset CycleSum} {C : CycleSum} :
    C ∈ addCycleFinset S₁ S₂ ↔ ∃ A ∈ S₁, ∃ B ∈ S₂, A + B = C :=
  Finset.mem_image₂

/-- Elementwise cycle length scaling $\boldsymbol{A} \otimes p =
\{A \otimes p \mid A \in \boldsymbol{A}\}$ of a finite set of sums of cycles. -/
noncomputable def scaleCycleFinset (S : Finset CycleSum) (p : ℕ) : Finset CycleSum :=
  S.image (cycleScale · p)

/-- Membership in `scaleCycleFinset S p`. -/
@[simp]
theorem mem_scaleCycleFinset {S : Finset CycleSum} {p : ℕ} {B : CycleSum} :
    B ∈ scaleCycleFinset S p ↔ ∃ A ∈ S, cycleScale A p = B :=
  Finset.mem_image

/-- Scaling a finite set of sums of cycles by `p > 0` preserves cardinality. -/
theorem card_scaleCycleFinset (S : Finset CycleSum) {p : ℕ} (hp : 0 < p) :
    (scaleCycleFinset S p).card = S.card :=
  Finset.card_image_of_injective S (cycleScale_injective hp)

/-! ### Section 4.2: Cycle Length Division ($A \oslash p$) -/

/-- Cycle length division $A \oslash p$: keeps cycles whose length is a multiple of `p` and
divides their lengths by `p` (returning `0` when `p = 0`). -/
noncomputable def cycleDiv (A : CycleSum) (p : ℕ) : CycleSum :=
  if hp : 0 < p then
    ⟨Finsupp.comapDomain
      (fun q : ℕ+ ↦ Nat.toPNat (p * q) (Nat.mul_pos hp q.pos))
      A.toFinsupp
      (Function.Injective.injOn
        (f := fun q : ℕ+ ↦ Nat.toPNat (p * q) (Nat.mul_pos hp q.pos))
        fun _ _ h ↦ Subtype.ext (Nat.mul_left_cancel hp (congrArg PNat.val h)))⟩
  else 0

/-- Multiplicity formula for `cycleDiv A p`: $(A \oslash p)(a) = A(p a)$. -/
@[simp]
theorem coeff_cycleDiv (A : CycleSum) (p a : ℕ) :
    (cycleDiv A p).coeff a = A.coeff (p * a) := by
  by_cases hp : 0 < p
  · by_cases ha : 0 < a
    · simp only [cycleDiv, hp, ↓reduceDIte]
      rw [coeff_def, dite_eq_left ha, Finsupp.comapDomain_apply, coeff_def,
        dite_eq_left (Nat.mul_pos hp ha)]
      rfl
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      subst ha0
      simp
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    simp only [cycleDiv, lt_self_iff_false, ↓reduceDIte, coeff_zero_left, zero_mul,
      coeff_zero_right]

/-- Dividing cycle lengths by `0` yields `0`. -/
@[simp]
theorem cycleDiv_zero (A : CycleSum) : cycleDiv A 0 = 0 :=
  ext_coeff_all fun _ ↦ by simp

/-- Dividing cycle lengths by `1` is the identity. -/
@[simp]
theorem cycleDiv_one (A : CycleSum) : cycleDiv A 1 = A :=
  ext_coeff_all fun _ ↦ by simp

/-- Dividing `0` by any `p` yields `0`. -/
@[simp]
theorem cycleDiv_zero_left (p : ℕ) : cycleDiv 0 p = 0 :=
  ext_coeff_all fun _ ↦ by simp

/-- `cycleDiv` distributes over addition. -/
@[simp]
theorem cycleDiv_add (A B : CycleSum) (p : ℕ) :
    cycleDiv (A + B) p = cycleDiv A p + cycleDiv B p :=
  ext_coeff_all fun _ ↦ by simp

/-- `cycleDiv` commutes with `ℕ`-scalar multiplication. -/
theorem cycleDiv_nsmul (n : ℕ) (A : CycleSum) (p : ℕ) :
    cycleDiv (n • A) p = n • cycleDiv A p :=
  ext_coeff_all fun a ↦ by rw [coeff_cycleDiv, coeff_nsmul, coeff_nsmul, coeff_cycleDiv]

/-- Dividing a single cycle `cycle l` by `p` yields `cycle (l / p)` if `p ≠ 0` and `p ∣ l`,
and `0` otherwise. -/
theorem cycleDiv_cycle (l p : ℕ) :
    cycleDiv (cycle l) p = if p ≠ 0 ∧ p ∣ l then cycle (l / p) else 0 := by
  apply ext_coeff_all
  intro a
  by_cases hp : p = 0
  · subst hp
    simp
  · by_cases hl : l = 0
    · subst hl
      simp
    · rw [coeff_cycleDiv, coeff_cycle]
      by_cases hdvd : p ∣ l
      · simp only [hp, ne_eq, not_false_eq_true, hdvd, and_self, ↓reduceIte, coeff_cycle]
        have hpos : 0 < p := Nat.pos_of_ne_zero hp
        have hq0 : l / p ≠ 0 := by
          intro h
          apply hl
          rw [← Nat.mul_div_cancel' hdvd, h, mul_zero]
        have heq : p * a = l ↔ a = l / p := by
          constructor
          · intro h
            rw [← h, Nat.mul_div_right a hpos]
          · intro h
            rw [h, Nat.mul_div_cancel' hdvd]
        simp [hl, hq0, heq]
      · simp only [hp, ne_eq, not_false_eq_true, hdvd, and_false, ↓reduceIte, coeff_zero_left]
        rw [ite_eq_right_iff]
        rintro ⟨_, hpa⟩
        exact False.elim (hdvd ⟨a, hpa.symm⟩)

/-- Support of `cycleDiv A p` for `0 < p` is `divFinset A.support p`. -/
theorem support_cycleDiv (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    (cycleDiv A p).support = divFinset A.support p := by
  ext m
  rw [mem_support_iff, mem_divFinset, coeff_cycleDiv]
  constructor
  · intro hm
    exact ⟨p * m, mem_support_iff.mpr hm, dvd_mul_right p m, Nat.mul_div_right m hp⟩
  · rintro ⟨i, hi, hpi, rfl⟩
    rw [Nat.mul_div_cancel' hpi]
    exact mem_support_iff.mp hi

/-- Vertex count bound for cycle length division: `p * (cycleDiv A p).size ≤ A.size`. -/
theorem size_cycleDiv_le (A : CycleSum) (p : ℕ) : p * (cycleDiv A p).size ≤ A.size := by
  by_cases hp : 0 < p
  · rw [← size_cycleScale]
    refine size_le_of_le (le_iff_coeff.mpr fun a ↦ ?_)
    rw [coeff_cycleScale, coeff_cycleDiv]
    split_ifs with hd
    · rw [Nat.mul_div_cancel' hd]
    · exact Nat.zero_le _
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    simp

/-- Multiplicativity of cycle length division (`\label{eq:pq}` part 2):
$(A \oslash p) \oslash q = A \oslash (p q)$. -/
theorem cycleDiv_mul (A : CycleSum) (p q : ℕ) :
    cycleDiv (cycleDiv A p) q = cycleDiv A (p * q) :=
  ext_coeff_all fun _ ↦ by simp [coeff_cycleDiv, mul_assoc]

/-- If `0 < p`, `A ≠ 0`, and `p ∣ L(A)`, then `cycleDiv A p ≠ 0`. -/
theorem cycleDiv_ne_zero_of_dvdAll {A : CycleSum} {p : ℕ} (hp : 0 < p) (hA : A ≠ 0)
    (hdvd : DvdAll p A.support) : cycleDiv A p ≠ 0 := by
  obtain ⟨a, ha⟩ := nonempty_support_of_ne_zero hA
  intro hzero
  have hmem : a / p ∈ (cycleDiv A p).support := by
    rw [support_cycleDiv A hp, mem_divFinset]
    exact ⟨a, ha, hdvd a ha, rfl⟩
  rw [hzero, support_zero] at hmem
  exact Finset.notMem_empty _ hmem

/-- `cycleDiv · p` is monotone with respect to the partial order on `CycleSum`. -/
theorem cycleDiv_le_of_le {A B : CycleSum} (h : A ≤ B) (p : ℕ) :
    cycleDiv A p ≤ cycleDiv B p :=
  le_iff_coeff.mpr fun a ↦ by
    rw [coeff_cycleDiv, coeff_cycleDiv]
    exact le_iff_coeff.mp h (p * a)

/-- Source example (`lines 797-801`): $(2C_1 + 3C_3 + 5C_4 + 7C_6) \oslash 3 = 3C_1 + 7C_2$. -/
theorem cycleDiv_example :
    cycleDiv (2 • cycle 1 + 3 • cycle 3 + 5 • cycle 4 + 7 • cycle 6) 3 =
      3 • cycle 1 + 7 • cycle 2 := by
  simp only [cycleDiv_add, cycleDiv_nsmul, cycleDiv_cycle]
  norm_num

/-! ### Section 4.2: Contraction ($A \boxslash p$) -/

/-- Single-step contraction of `A` by `p`, defined for positive `p` (especially primes) by
replacing each cycle of length `p * a` by `p` cycles of length `a`. -/
noncomputable def cycleContractPrime (A : CycleSum) (p : ℕ) : CycleSum :=
  if p = 0 then 0
  else ⟨(A.toFinsupp.filter fun q : ℕ+ ↦ ¬ p ∣ (q : ℕ)) + p • (cycleDiv A p).toFinsupp⟩

/-- Multiplicity formula for `cycleContractPrime A p`. -/
@[simp]
theorem coeff_cycleContractPrime (A : CycleSum) (p a : ℕ) :
    (cycleContractPrime A p).coeff a =
      if p = 0 then 0 else (if p ∣ a then 0 else A.coeff a) + p * A.coeff (p * a) := by
  by_cases hp : p = 0
  · subst hp; simp [cycleContractPrime]
  · simp only [cycleContractPrime, hp, ↓reduceIte]
    by_cases ha : 0 < a
    · rw [coeff_def, dite_eq_left ha, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.filter_apply, ← coeff_pnat A (Nat.toPNat a ha),
        ← coeff_pnat (cycleDiv A p) (Nat.toPNat a ha), coeff_cycleDiv]
      change (if ¬ p ∣ a then A.coeff a else 0) + p * A.coeff (p * a) = _
      split_ifs <;> simp
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      subst ha0; simp

/-- Contracting by `0` yields `0`. -/
@[simp]
theorem cycleContractPrime_zero (A : CycleSum) : cycleContractPrime A 0 = 0 :=
  ext_coeff_all fun _ ↦ by simp

/-- Single-step contraction by `1` is the identity. -/
@[simp]
theorem cycleContractPrime_one (A : CycleSum) : cycleContractPrime A 1 = A :=
  ext_coeff_all fun _ ↦ by simp

/-- Single-step contraction of `0` yields `0`. -/
@[simp]
theorem cycleContractPrime_zero_left (p : ℕ) : cycleContractPrime 0 p = 0 :=
  ext_coeff_all fun _ ↦ by simp

/-- `cycleContractPrime` distributes over addition. -/
@[simp]
theorem cycleContractPrime_add (A B : CycleSum) (p : ℕ) :
    cycleContractPrime (A + B) p = cycleContractPrime A p + cycleContractPrime B p :=
  ext_coeff_all fun a ↦ by simp only [coeff_add, coeff_cycleContractPrime]; split_ifs <;> ring

/-- `cycleContractPrime` commutes with `ℕ`-scalar multiplication. -/
theorem cycleContractPrime_nsmul (n : ℕ) (A : CycleSum) (p : ℕ) :
    cycleContractPrime (n • A) p = n • cycleContractPrime A p :=
  ext_coeff_all fun a ↦ by simp only [coeff_nsmul, coeff_cycleContractPrime]; split_ifs <;> ring

/-- Single-step contraction of a single cycle `cycle l` by `p > 0`. -/
theorem cycleContractPrime_cycle (l p : ℕ) (hp : 0 < p) :
    cycleContractPrime (cycle l) p = if p ∣ l then p • cycle (l / p) else cycle l := by
  apply ext_coeff_all
  intro a
  rw [coeff_cycleContractPrime, ite_eq_right hp.ne']
  by_cases hdvd : p ∣ l
  · rw [ite_eq_left hdvd, coeff_nsmul]
    have hnot : (if p ∣ a then 0 else (cycle l).coeff a) = 0 := by
      split_ifs with hpa
      · rfl
      · rw [coeff_cycle]
        split_ifs with h
        · exact False.elim (hpa (h.2 ▸ hdvd))
        · rfl
    rw [hnot, zero_add, ← coeff_cycleDiv (cycle l) p a, cycleDiv_cycle,
      ite_eq_left ⟨hp.ne', hdvd⟩]
  · rw [ite_eq_right hdvd]
    have hmul0 : (cycle l).coeff (p * a) = 0 := by
      rw [coeff_cycle]
      split_ifs with h
      · exact False.elim (hdvd ⟨a, h.2.symm⟩)
      · rfl
    rw [hmul0, mul_zero, add_zero]
    split_ifs with hpa
    · rw [coeff_cycle]
      split_ifs with h
      · exact False.elim (hdvd (h.2 ▸ hpa))
      · rfl
    · rfl

/-- Single-step contraction by `p > 0` preserves vertex count `size`. -/
theorem size_cycleContractPrime (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    (cycleContractPrime A p).size = A.size := by
  induction A using induction_aux with
  | h0 => simp
  | hadd a c A' _ ih =>
    rw [cycleContractPrime_add, cycleContractPrime_nsmul, size.map_add, map_nsmul,
      size.map_add, map_nsmul, ih, cycleContractPrime_cycle (a : ℕ) p hp]
    congr 2
    split_ifs with hd
    · rw [map_nsmul, size_cycle, size_cycle, smul_eq_mul, Nat.mul_div_cancel' hd]
    · rfl

/-- Support of `cycleContractPrime A p` when `p` is prime:
$a \in L(A \boxslash p) \iff (a \in L(A) \land p \nmid a) \lor p a \in L(A)$. -/
theorem support_cycleContractPrime {A : CycleSum} {p a : ℕ} (hp : p.Prime) :
    a ∈ (cycleContractPrime A p).support ↔ (a ∈ A.support ∧ ¬ p ∣ a) ∨ p * a ∈ A.support := by
  rw [mem_support_iff, coeff_cycleContractPrime, ite_eq_right hp.ne_zero,
    Nat.add_pos_iff_pos_or_pos]
  constructor
  · rintro (h1 | h2)
    · split_ifs at h1 with hd
      · exact False.elim (Nat.lt_irrefl 0 h1)
      · exact Or.inl ⟨mem_support_iff.mpr h1, hd⟩
    · exact Or.inr (mem_support_iff.mpr (Nat.pos_of_mul_pos_left h2))
  · rintro (⟨ha, hndvd⟩ | hpa)
    · exact Or.inl (by rw [ite_eq_right hndvd]; exact mem_support_iff.mp ha)
    · exact Or.inr (Nat.mul_pos hp.pos (mem_support_iff.mp hpa))

/-- Single-step contractions by primes commute:
$(A \boxslash p) \boxslash q = (A \boxslash q) \boxslash p$. -/
theorem cycleContractPrime_comm (A : CycleSum) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    cycleContractPrime (cycleContractPrime A p) q =
      cycleContractPrime (cycleContractPrime A q) p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h ↦
    hpq (hq.eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)
  have hcop_qp : Nat.Coprime q p := hcop_pq.symm
  apply ext_coeff_all
  intro a
  simp only [coeff_cycleContractPrime, hp.ne_zero, hq.ne_zero, ↓reduceIte]
  have hpa : p ∣ q * a ↔ p ∣ a := hcop_pq.dvd_mul_left
  have hqa : q ∣ p * a ↔ q ∣ a := hcop_qp.dvd_mul_left
  by_cases hdivp : p ∣ a <;> by_cases hdivq : q ∣ a
  · simp [hdivp, hdivq, hpa.mpr hdivp, hqa.mpr hdivq, mul_left_comm]
  · simp [hdivp, hdivq, hpa.mpr hdivp, mt hqa.mp hdivq, mul_add, mul_left_comm]
  · simp [hdivp, hdivq, mt hpa.mp hdivp, hqa.mpr hdivq, mul_add, mul_left_comm]
  · simp [hdivp, hdivq, mt hpa.mp hdivp, mt hqa.mp hdivq, mul_add, mul_left_comm]; ring

/-- Contraction $A \boxslash p$ of a sum of cycles `A` by `p`: `0` if `p = 0`, `A` if `p = 1`,
and inductively $(A \boxslash (p / q)) \boxslash q$ where `q = p.minFac` is the least prime
factor of `p`. -/
noncomputable def cycleContract (A : CycleSum) (p : ℕ) : CycleSum :=
  if p = 0 then 0
  else if p = 1 then A
  else cycleContractPrime (cycleContract A (p / p.minFac)) p.minFac
termination_by p
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))

/-- Contraction by `0` yields `0`. -/
@[simp]
theorem cycleContract_zero (A : CycleSum) : cycleContract A 0 = 0 := by rw [cycleContract]; simp

/-- Contraction by `1` is the identity. -/
@[simp]
theorem cycleContract_one (A : CycleSum) : cycleContract A 1 = A := by rw [cycleContract]; simp

private lemma cycleContract_step (A : CycleSum) {p : ℕ} (hp : 1 < p) :
    cycleContract A p = cycleContractPrime (cycleContract A (p / p.minFac)) p.minFac := by
  conv_lhs => rw [cycleContract]
  have hp0 : p ≠ 0 := by omega
  have hp1 : p ≠ 1 := by omega
  simp [hp0, hp1]

/-- Contraction of `0` yields `0`. -/
@[simp]
theorem cycleContract_zero_left (p : ℕ) : cycleContract 0 p = 0 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases eq_or_ne p 1 with rfl | hp1
    · simp
    have hgt : 1 < p := by omega
    rw [cycleContract_step 0 hgt,
      ih (p / p.minFac) (Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime hp1))),
      cycleContractPrime_zero_left]

/-- For prime `p`, `cycleContract A p` agrees with `cycleContractPrime A p`. -/
theorem cycleContract_prime (A : CycleSum) {p : ℕ} (hp : p.Prime) :
    cycleContract A p = cycleContractPrime A p := by
  rw [cycleContract_step A hp.one_lt, hp.minFac_eq, Nat.div_self hp.pos, cycleContract_one]

private lemma cycleContract_eq_prime_step (A : CycleSum) :
    ∀ n : ℕ, ∀ {r : ℕ}, r.Prime → r ∣ n → 0 < n →
      cycleContract A n = cycleContractPrime (cycleContract A (n / r)) r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr hdvd hn
    have hn1 : n ≠ 1 := by
      rintro rfl
      exact hr.not_dvd_one hdvd
    have hgt : 1 < n := by omega
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime hn1
    have hqn : q ∣ n := Nat.minFac_dvd n
    rw [cycleContract_step A hgt]
    by_cases hqr : q = r
    · subst hqr
      rfl
    · have hrq_not : ¬ r ∣ q := fun h ↦
        hqr (hq.eq_one_or_self_of_dvd r h |>.resolve_left hr.ne_one).symm
      have hqr_not : ¬ q ∣ r := fun h ↦
        hqr (hr.eq_one_or_self_of_dvd q h |>.resolve_left hq.ne_one)
      have hdvd_nq : r ∣ n / q := by
        have hmul : r ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
        exact (hr.dvd_mul.mp hmul).resolve_left hrq_not
      have hdvd_nr : q ∣ n / r := by
        have hmul : q ∣ r * (n / r) := by rwa [Nat.mul_div_cancel' hdvd]
        exact (hq.dvd_mul.mp hmul).resolve_left hqr_not
      have hnq_lt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hnr_lt : n / r < n := Nat.div_lt_self hn hr.one_lt
      have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
      have hnr_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hdvd) hr.pos
      rw [ih (n / q) hnq_lt hr hdvd_nq hnq_pos, cycleContractPrime_comm _ hr hq]
      have hdiv_comm : (n / q) / r = (n / r) / q := by
        rw [Nat.div_div_eq_div_mul, mul_comm q r, ← Nat.div_div_eq_div_mul]
      rw [hdiv_comm, ← ih (n / r) hnr_lt hq hdvd_nr hnr_pos]

/-- Multiplicativity of contraction (`\label{eq:pq}` part 3):
$(A \boxslash p) \boxslash q = A \boxslash (p q)$ for `0 < p` and `0 < q`. -/
theorem cycleContract_mul (A : CycleSum) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    cycleContract (cycleContract A p) q = cycleContract A (p * q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases eq_or_ne q 1 with rfl | hq1
    · simp
    have hgt : 1 < q := by omega
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime hq1
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hqr_lt : q / r < q := Nat.div_lt_self hq hr.one_lt
    have hqr_pos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq hrq) hr.pos
    rw [cycleContract_step _ hgt, ih (q / r) hqr_lt hqr_pos]
    change cycleContractPrime (cycleContract A (p * (q / r))) r = cycleContract A (p * q)
    rw [← Nat.mul_div_assoc p hrq,
      ← cycleContract_eq_prime_step A (p * q) hr (dvd_mul_of_dvd_right hrq p) (Nat.mul_pos hp hq)]

/-- Contraction by `p > 0` preserves vertex count `size`. -/
theorem size_cycleContract (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    (cycleContract A p).size = A.size := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases eq_or_ne p 1 with rfl | hp1
    · simp
    have hgt : 1 < p := by omega
    have hmin_prime : p.minFac.Prime := Nat.minFac_prime hp1
    have hdiv_lt : p / p.minFac < p := Nat.div_lt_self hp hmin_prime.one_lt
    have hdiv_pos : 0 < p / p.minFac :=
      Nat.div_pos (Nat.le_of_dvd hp (Nat.minFac_dvd p)) hmin_prime.pos
    rw [cycleContract_step A hgt, size_cycleContractPrime _ hmin_prime.pos,
      ih (p / p.minFac) hdiv_lt hdiv_pos]

/-- Contraction of a nonzero sum of cycles by `p > 0` is nonzero. -/
theorem cycleContract_ne_zero {A : CycleSum} {p : ℕ} (hp : 0 < p) (hA : A ≠ 0) :
    cycleContract A p ≠ 0 := by
  intro h
  apply hA
  rw [← size_eq_zero_iff, ← size_cycleContract A hp, h, size.map_zero]

/-- Every supported length in `cycleContract A p` (`0 < p`) divides some supported length
in `A`. -/
theorem support_cycleContract_dvd {A : CycleSum} {p : ℕ} (hp : 0 < p) :
    ∀ a ∈ (cycleContract A p).support, ∃ m ∈ A.support, a ∣ m := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro a ha
    rcases eq_or_ne p 1 with rfl | hp1
    · rw [cycleContract_one] at ha
      exact ⟨a, ha, dvd_rfl⟩
    · have hgt : 1 < p := by omega
      have hmin_prime : p.minFac.Prime := Nat.minFac_prime hp1
      have hdiv_lt : p / p.minFac < p := Nat.div_lt_self hp hmin_prime.one_lt
      have hdiv_pos : 0 < p / p.minFac :=
        Nat.div_pos (Nat.le_of_dvd hp (Nat.minFac_dvd p)) hmin_prime.pos
      rw [cycleContract_step A hgt, support_cycleContractPrime hmin_prime] at ha
      rcases ha with ⟨ha', _⟩ | hpa'
      · exact ih (p / p.minFac) hdiv_lt hdiv_pos a ha'
      · obtain ⟨m, hm, hdiv⟩ := ih (p / p.minFac) hdiv_lt hdiv_pos (p.minFac * a) hpa'
        exact ⟨m, hm, dvd_trans (dvd_mul_left a p.minFac) hdiv⟩

/-- `finsetLcm (cycleContract A p).support` divides `finsetLcm A.support` for `0 < p`. -/
theorem finsetLcm_support_cycleContract_dvd (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    finsetLcm (cycleContract A p).support ∣ finsetLcm A.support := by
  rw [finsetLcm_dvd_iff]
  intro a ha
  obtain ⟨m, hm, ham⟩ := support_cycleContract_dvd hp a ha
  exact dvd_trans ham (dvd_finsetLcm hm)

/-- `cycleContract` distributes over addition. -/
@[simp]
theorem cycleContract_add (A B : CycleSum) (p : ℕ) :
    cycleContract (A + B) p = cycleContract A p + cycleContract B p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases eq_or_ne p 1 with rfl | hp1
    · simp
    have hgt : 1 < p := by omega
    have hmin_prime : p.minFac.Prime := Nat.minFac_prime hp1
    have hdiv_lt : p / p.minFac < p := Nat.div_lt_self (by omega) hmin_prime.one_lt
    rw [cycleContract_step _ hgt, cycleContract_step A hgt, cycleContract_step B hgt,
      ih (p / p.minFac) hdiv_lt, cycleContractPrime_add]

/-- `cycleContract` commutes with `ℕ`-scalar multiplication. -/
theorem cycleContract_nsmul (n : ℕ) (A : CycleSum) (p : ℕ) :
    cycleContract (n • A) p = n • cycleContract A p := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, cycleContract_zero_left]
  | succ n ih => rw [succ_nsmul, cycleContract_add, ih, succ_nsmul]

/-- Source example (`lines 818-821`):
$(2C_1 + 3C_3 + 5C_4 + 7C_6) \boxslash 3 = 11C_1 + 5C_4 + 21C_2$. -/
theorem cycleContract_example_three :
    cycleContract (2 • cycle 1 + 3 • cycle 3 + 5 • cycle 4 + 7 • cycle 6) 3 =
      11 • cycle 1 + 5 • cycle 4 + 21 • cycle 2 := by
  rw [cycleContract_prime _ (by decide)]
  simp only [cycleContractPrime_add, cycleContractPrime_nsmul]
  rw [cycleContractPrime_cycle 1 3 (by decide), cycleContractPrime_cycle 3 3 (by decide),
    cycleContractPrime_cycle 4 3 (by decide), cycleContractPrime_cycle 6 3 (by decide)]
  simp only [nsmul_eq_mul]
  norm_num
  ring

/-- Source example (`lines 822-827`):
$(2C_1 + 3C_3 + 5C_4 + 7C_6) \boxslash 6 = 53C_1 + 10C_2$. -/
theorem cycleContract_example_six :
    cycleContract (2 • cycle 1 + 3 • cycle 3 + 5 • cycle 4 + 7 • cycle 6) 6 =
      53 • cycle 1 + 10 • cycle 2 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, ← cycleContract_mul _ (by decide) (by decide),
    cycleContract_example_three, cycleContract_prime _ (by decide)]
  simp only [cycleContractPrime_add, cycleContractPrime_nsmul]
  rw [cycleContractPrime_cycle 1 2 (by decide), cycleContractPrime_cycle 4 2 (by decide),
    cycleContractPrime_cycle 2 2 (by decide)]
  simp only [nsmul_eq_mul]
  norm_num
  ring

/-! ### Section 4.2: Inversion and Product-Reduction Lemmas -/

/-- Inversion (`\label{lem:inversion}` part 1): $(A \otimes p) \oslash p = A$ for `0 < p`. -/
theorem cycleDiv_cycleScale (A : CycleSum) {p : ℕ} (hp : 0 < p) :
    cycleDiv (cycleScale A p) p = A :=
  ext_coeff_all fun a ↦ by
    rw [coeff_cycleDiv, coeff_cycleScale, ite_eq_left (dvd_mul_right p a), Nat.mul_div_right a hp]

/-- Inversion (`\label{lem:inversion}` part 2): $(A \oslash p) \otimes p = A$ when `0 < p` and
`p ∣ L(A)`. -/
theorem cycleScale_cycleDiv {A : CycleSum} {p : ℕ} (hp : 0 < p) (hdvd : DvdAll p A.support) :
    cycleScale (cycleDiv A p) p = A := by
  apply CycleSum.ext
  rw [cycleScale, dite_eq_left hp, cycleDiv, dite_eq_left hp]
  refine Finsupp.embDomain_comapDomain fun q hq ↦ ?_
  have hmem : (q : ℕ) ∈ A.support := by
    rw [mem_support_iff, coeff_pnat]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hq))
  have hdiv : p ∣ (q : ℕ) := hdvd (q : ℕ) hmem
  have hqpos : 0 < (q : ℕ) / p := Nat.div_pos (Nat.le_of_dvd q.pos hdiv) hp
  exact ⟨Nat.toPNat ((q : ℕ) / p) hqpos, Subtype.ext (Nat.mul_div_cancel' hdiv)⟩

private lemma cycleContractPrime_cycle_mul_cycleDiv_cycle {p a x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hx : 0 < x) (hpx : p ∣ x) :
    cycleContractPrime (cycle a) p * cycleDiv (cycle x) p = cycleDiv (cycle a * cycle x) p := by
  obtain ⟨x', rfl⟩ := hpx
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left hx
  rw [cycleDiv_cycle, ite_eq_left ⟨hp.ne_zero, dvd_mul_right p x'⟩, Nat.mul_div_right x' hp.pos,
    cycleContractPrime_cycle a p hp.pos, cycle_mul_cycle ha hx]
  split_ifs with hpa
  · obtain ⟨a', rfl⟩ := hpa
    have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
    rw [Nat.mul_div_right a' hp.pos, smul_mul_assoc, cycle_mul_cycle ha' hx',
      cycleDiv_nsmul, Nat.gcd_mul_left, Nat.lcm_mul_left, cycleDiv_cycle,
      ite_eq_left ⟨hp.ne_zero, dvd_mul_right p (Nat.lcm a' x')⟩,
      Nat.mul_div_right _ hp.pos, smul_smul]
  · have hcop : Nat.Coprime a p := ((hp.coprime_iff_not_dvd).mpr hpa).symm
    have hgcd : Nat.gcd a (p * x') = Nat.gcd a x' := hcop.symm.gcd_mul_left_cancel_right x'
    have hgcd_pos : 0 < Nat.gcd a x' := Nat.gcd_pos_of_pos_left x' ha
    have hlcm : Nat.lcm a (p * x') = p * Nat.lcm a x' := by
      apply Nat.mul_left_cancel hgcd_pos
      calc
        Nat.gcd a x' * Nat.lcm a (p * x')
            = Nat.gcd a (p * x') * Nat.lcm a (p * x') := by rw [hgcd]
        _ = a * (p * x') := Nat.gcd_mul_lcm a (p * x')
        _ = p * (a * x') := by ring
        _ = p * (Nat.gcd a x' * Nat.lcm a x') := by rw [Nat.gcd_mul_lcm]
        _ = Nat.gcd a x' * (p * Nat.lcm a x') := by ring
    rw [cycle_mul_cycle ha hx', cycleDiv_nsmul, hgcd, hlcm, cycleDiv_cycle,
      ite_eq_left ⟨hp.ne_zero, dvd_mul_right p (Nat.lcm a x')⟩, Nat.mul_div_right _ hp.pos]

/-- Product reduction for single-step prime contraction:
$(A \boxslash p)(X \oslash p) = (A X) \oslash p$ when `p` is prime and `p ∣ L(X)`. -/
theorem cycleContractPrime_mul_cycleDiv (A : CycleSum) {X : CycleSum} {p : ℕ}
    (hp : p.Prime) (hdvd : DvdAll p X.support) :
    cycleContractPrime A p * cycleDiv X p = cycleDiv (A * X) p := by
  induction X using induction_aux with
  | h0 => simp
  | hadd x c X' hc ihX =>
    have hsupp : (c • cycle x + X').support = {x.1} ∪ X'.support := by
      rw [support_add, support_nsmul_pos (Nat.pos_of_ne_zero hc), support_cycle_pos x.pos]
      rfl
    have hpx : p ∣ (x : ℕ) := by
      apply hdvd (x : ℕ)
      rw [hsupp]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hdvdX' : DvdAll p X'.support := by
      intro y hy
      apply hdvd y
      rw [hsupp]
      exact Finset.mem_union_right _ hy
    rw [cycleDiv_add, cycleDiv_nsmul, left_distrib, mul_smul_comm, left_distrib, mul_smul_comm,
      cycleDiv_add, cycleDiv_nsmul, ihX hdvdX']
    congr 2
    clear hdvd hdvdX' ihX hc X' hsupp
    induction A using induction_aux with
    | h0 => simp
    | hadd a ca A' _ ihA =>
      rw [cycleContractPrime_add, cycleContractPrime_nsmul, right_distrib, smul_mul_assoc,
        right_distrib, smul_mul_assoc, cycleDiv_add, cycleDiv_nsmul, ihA,
        cycleContractPrime_cycle_mul_cycleDiv_cycle hp a.pos x.pos hpx]

/-- Product reduction:
$(A \boxslash p)(X \oslash p) = (A X) \oslash p$ when `p` is prime and `p ∣ L(X)`. -/
theorem cycleContract_mul_cycleDiv_of_prime (A : CycleSum) {X : CycleSum} {p : ℕ}
    (hp : p.Prime) (hdvd : DvdAll p X.support) :
    cycleContract A p * cycleDiv X p = cycleDiv (A * X) p := by
  rw [cycleContract_prime A hp]
  exact cycleContractPrime_mul_cycleDiv A hp hdvd

end CycleSum

end Papers.arxiv_2504_11943
