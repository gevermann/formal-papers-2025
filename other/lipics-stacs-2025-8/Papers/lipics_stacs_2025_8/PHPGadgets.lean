module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.StaticSimulations
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer-Coefficient TreeMPPC Bounds and PHP Gadgets

This module provides integer-coefficient tracking (`PolyIntCoeffsLe`, `TreeMPPC.IntCoeffsLe`),
derived-premise tropical products (`lemma18_derivedListProd`, `lemma18_derivedListProd_bounds`),
and the **short-to-long inequality lemma** (`shortToLongCore`, `shortToLongCore_bounds`) used to
construct polynomial-size treelike `MP-PCR` and static `MP-NSR` refutations of the pigeonhole
principle in `Papers.lipics_stacs_2025_8.PHP`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section IntCoeffBounds

/-- Every nonzero coefficient of a tropical polynomial is an integer `z` with `|z| ≤ M`. -/
@[expose] noncomputable def PolyIntCoeffsLe {V : Type*} (M : ℕ) (p : TropPoly V) : Prop :=
  ∀ m ∈ p.support, ∃ z : ℤ, p.coeff m = ofRat (z : ℚ) ∧ z.natAbs ≤ M

/-- Every line and multiplier in a `TreeMPPC` derivation uses integer coefficients of absolute value
at most `M`. -/
@[expose] noncomputable def TreeMPPC.IntCoeffsLe {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} (M : ℕ) : {I : TropIneq V} → TreeMPPC useRes S I → Prop
  | (p, q), TreeMPPC.ax _ => PolyIntCoeffsLe M p ∧ PolyIntCoeffsLe M q
  | _, TreeMPPC.zero_le_zero => True
  | _, TreeMPPC.weak p => PolyIntCoeffsLe M p
  | _, @TreeMPPC.add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      PolyIntCoeffsLe M (p₁ + p₂) ∧ PolyIntCoeffsLe M (q₁ + q₂) ∧
      τ₁.IntCoeffsLe M ∧ τ₂.IntCoeffsLe M
  | _, @TreeMPPC.mulTerm _ _ _ t p q τ₁ =>
      (∀ q₀ : ℚ, t.coeff = (q₀ : WithTop ℚ) → ∃ z : ℤ, q₀ = (z : ℚ) ∧ z.natAbs ≤ M) ∧
      PolyIntCoeffsLe M (t.toPoly * p) ∧ PolyIntCoeffsLe M (t.toPoly * q) ∧ τ₁.IntCoeffsLe M
  | _, @TreeMPPC.trans _ _ _ p _ r τ₁ τ₂ =>
      PolyIntCoeffsLe M p ∧ PolyIntCoeffsLe M r ∧ τ₁.IntCoeffsLe M ∧ τ₂.IntCoeffsLe M
  | _, @TreeMPPC.res _ _ _ _ t t' f τ₁ τ₂ =>
      (∀ q₀ : ℚ, t.coeff = (q₀ : WithTop ℚ) → ∃ z : ℤ, q₀ = (z : ℚ) ∧ z.natAbs ≤ M) ∧
      (∀ q₀ : ℚ, t'.coeff = (q₀ : WithTop ℚ) → ∃ z : ℤ, q₀ = (z : ℚ) ∧ z.natAbs ≤ M) ∧
      PolyIntCoeffsLe M ((t.mul t').toPoly + f) ∧ PolyIntCoeffsLe M (1 : TropPoly V) ∧
      τ₁.IntCoeffsLe M ∧ τ₂.IntCoeffsLe M

@[simp] theorem TreeMPPC.intCoeffsLe_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (heq : I = J) (τ : TreeMPPC useRes S I) (M : ℕ) :
    (τ.cast heq).IntCoeffsLe M ↔ τ.IntCoeffsLe M := by
  subst heq; rfl

theorem polyIntCoeffsLe_mono {V : Type*} {M N : ℕ} (hMN : M ≤ N) {p : TropPoly V}
    (hp : PolyIntCoeffsLe M p) : PolyIntCoeffsLe N p := by
  intro m hm
  obtain ⟨z, hz, hzm⟩ := hp m hm
  exact ⟨z, hz, hzm.trans hMN⟩

theorem TreeMPPC.intCoeffsLe_mono {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {M N : ℕ} (hMN : M ≤ N) {I : TropIneq V} {τ : TreeMPPC useRes S I}
    (h : τ.IntCoeffsLe M) : τ.IntCoeffsLe N := by
  induction τ with
  | ax _ => exact ⟨polyIntCoeffsLe_mono hMN h.1, polyIntCoeffsLe_mono hMN h.2⟩
  | zero_le_zero => trivial
  | weak _ => exact polyIntCoeffsLe_mono hMN h
  | add _ _ ih₁ ih₂ =>
    exact ⟨polyIntCoeffsLe_mono hMN h.1, polyIntCoeffsLe_mono hMN h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | mulTerm _ _ ih =>
    exact ⟨fun q hq => let ⟨z, hz, hzm⟩ := h.1 q hq; ⟨z, hz, hzm.trans hMN⟩,
      polyIntCoeffsLe_mono hMN h.2.1, polyIntCoeffsLe_mono hMN h.2.2.1, ih h.2.2.2⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨polyIntCoeffsLe_mono hMN h.1, polyIntCoeffsLe_mono hMN h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | res _ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun q hq => let ⟨z, hz, hzm⟩ := h.1 q hq; ⟨z, hz, hzm.trans hMN⟩,
      fun q hq => let ⟨z, hz, hzm⟩ := h.2.1 q hq; ⟨z, hz, hzm.trans hMN⟩,
      polyIntCoeffsLe_mono hMN h.2.2.1, polyIntCoeffsLe_mono hMN h.2.2.2.1,
      ih₁ h.2.2.2.2.1, ih₂ h.2.2.2.2.2⟩

theorem polyIntCoeffsLe_one {V : Type*} (M : ℕ) : PolyIntCoeffsLe M (1 : TropPoly V) :=
  fun m hm => ⟨0, by simpa using coeff_one_eq_ofRat m hm, Nat.zero_le M⟩

theorem polyIntCoeffsLe_zero {V : Type*} (M : ℕ) : PolyIntCoeffsLe M (0 : TropPoly V) :=
  fun _ hm => by simp at hm

theorem polyIntCoeffsLe_add {V : Type*} {M : ℕ} {p₁ p₂ : TropPoly V}
    (h₁ : PolyIntCoeffsLe M p₁) (h₂ : PolyIntCoeffsLe M p₂) : PolyIntCoeffsLe M (p₁ + p₂) := by
  classical
  intro m hm
  rw [trop_coeff_add]
  change ∃ z : ℤ, min (p₁.coeff m) (p₂.coeff m) = ofRat (z : ℚ) ∧ z.natAbs ≤ M
  rcases le_total (p₁.coeff m) (p₂.coeff m) with hle | hle
  · rw [min_eq_left hle]
    have hm1 : m ∈ p₁.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have h2 : p₂.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, h0, h2, add_zero] at this
      exact this rfl
    exact h₁ m hm1
  · rw [min_eq_right hle]
    have hm2 : m ∈ p₂.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have h1 : p₁.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, h1, h0, add_zero] at this
      exact this rfl
    exact h₂ m hm2

theorem polyIntCoeffsLe_C_int {V : Type*} {M : ℕ} (z : ℤ) (hz : z.natAbs ≤ M) :
    PolyIntCoeffsLe M (C (ofRat (z : ℚ)) : TropPoly V) := by
  intro m hm
  have hm0 : m = 0 := Finset.mem_singleton.1 (by
    rw [MvPolynomial.C_apply] at hm
    exact MvPolynomial.support_monomial_subset hm)
  subst hm0
  exact ⟨z, by simp, hz⟩

theorem polyIntCoeffsLe_of_coeffsIn_zero {V : Type*} {M : ℕ} {p : TropPoly V}
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0) :
    PolyIntCoeffsLe M p := by
  intro m hm
  obtain ⟨q, hq, h1, h2⟩ := hp m hm
  have hq0 : q = 0 := le_antisymm h2 h1
  subst hq0
  exact ⟨0, by simpa using hq, Nat.zero_le M⟩

theorem TreeMPPC.intCoeffsLe_of_coeffsIn_zero {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {M : ℕ} {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.CoeffsIn 0 0) :
    τ.IntCoeffsLe M := by
  induction τ with
  | ax _ => exact ⟨polyIntCoeffsLe_of_coeffsIn_zero h.1, polyIntCoeffsLe_of_coeffsIn_zero h.2⟩
  | zero_le_zero => trivial
  | weak _ => exact polyIntCoeffsLe_of_coeffsIn_zero h
  | add _ _ ih₁ ih₂ =>
    exact ⟨polyIntCoeffsLe_of_coeffsIn_zero h.1, polyIntCoeffsLe_of_coeffsIn_zero h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | mulTerm _ _ ih =>
    refine ⟨fun q hq => ?_, polyIntCoeffsLe_of_coeffsIn_zero h.2.1,
      polyIntCoeffsLe_of_coeffsIn_zero h.2.2.1, ih h.2.2.2⟩
    have hq0 : q = 0 := le_antisymm (h.1 q hq).2 (h.1 q hq).1
    subst hq0; exact ⟨0, by simp, Nat.zero_le M⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨polyIntCoeffsLe_of_coeffsIn_zero h.1, polyIntCoeffsLe_of_coeffsIn_zero h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | res _ _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun q hq => ?_, fun q hq => ?_,
      polyIntCoeffsLe_of_coeffsIn_zero h.2.2.1, polyIntCoeffsLe_of_coeffsIn_zero h.2.2.2.1,
      ih₁ h.2.2.2.2.1, ih₂ h.2.2.2.2.2⟩
    · have hq0 : q = 0 := le_antisymm (h.1 q hq).2 (h.1 q hq).1
      subst hq0; exact ⟨0, by simp, Nat.zero_le M⟩
    · have hq0 : q = 0 := le_antisymm (h.2.1 q hq).2 (h.2.1 q hq).1
      subst hq0; exact ⟨0, by simp, Nat.zero_le M⟩

theorem TreeMPPC.intCoeffsLe_conclusion {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {M : ℕ} {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.IntCoeffsLe M) :
    PolyIntCoeffsLe M I.1 ∧ PolyIntCoeffsLe M I.2 := by
  cases τ with
  | ax _ => exact h
  | zero_le_zero => exact ⟨polyIntCoeffsLe_one M, polyIntCoeffsLe_one M⟩
  | weak _ => exact ⟨h, polyIntCoeffsLe_zero M⟩
  | add _ _ => exact ⟨h.1, h.2.1⟩
  | mulTerm _ _ => exact ⟨h.2.1, h.2.2.1⟩
  | trans _ _ => exact ⟨h.1, h.2.1⟩
  | res _ _ _ _ _ _ => exact ⟨h.2.2.1, h.2.2.2.1⟩

private theorem ratBitSize_intCast_le {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    ratBitSize (z : ℚ) ≤ M.size + 1 := by
  simp only [ratBitSize_def, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  exact Nat.add_le_add_right (nat_size_mono hz) 1

private theorem poly_bitSizeLe_of_intCoeffsLe {V : Type*} {M : ℕ} {p : TropPoly V}
    (hp : PolyIntCoeffsLe M p) :
    ∀ m ∈ p.support, ∃ q₀ : ℚ, p.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ M.size + 1 := by
  intro m hm
  obtain ⟨z, hz, hzm⟩ := hp m hm
  exact ⟨(z : ℚ), hz, ratBitSize_intCast_le hzm⟩

theorem TreeMPPC.bitSizeLe_of_intCoeffsLe {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {M : ℕ} {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.IntCoeffsLe M) :
    τ.BitSizeLe (M.size + 1) := by
  induction τ with
  | ax _ =>
    exact ⟨poly_bitSizeLe_of_intCoeffsLe h.1, poly_bitSizeLe_of_intCoeffsLe h.2⟩
  | zero_le_zero =>
    exact Nat.le_add_left 1 M.size
  | weak _ =>
    exact poly_bitSizeLe_of_intCoeffsLe h
  | add _ _ ih₁ ih₂ =>
    exact ⟨poly_bitSizeLe_of_intCoeffsLe h.1, poly_bitSizeLe_of_intCoeffsLe h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | mulTerm _ _ ih =>
    refine ⟨fun q hq => ?_, poly_bitSizeLe_of_intCoeffsLe h.2.1,
      poly_bitSizeLe_of_intCoeffsLe h.2.2.1, ih h.2.2.2⟩
    obtain ⟨z, rfl, hzm⟩ := h.1 q hq
    exact ratBitSize_intCast_le hzm
  | trans _ _ ih₁ ih₂ =>
    exact ⟨poly_bitSizeLe_of_intCoeffsLe h.1, poly_bitSizeLe_of_intCoeffsLe h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | res _ _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun q hq => ?_, fun q hq => ?_,
      poly_bitSizeLe_of_intCoeffsLe h.2.2.1, poly_bitSizeLe_of_intCoeffsLe h.2.2.2.1,
      ih₁ h.2.2.2.2.1, ih₂ h.2.2.2.2.2⟩
    · obtain ⟨z, rfl, hzm⟩ := h.1 q hq
      exact ratBitSize_intCast_le hzm
    · obtain ⟨z, rfl, hzm⟩ := h.2.1 q hq
      exact ratBitSize_intCast_le hzm

theorem polyIntCoeffsLe_mul_int_term {V : Type*} {M N K : ℕ} (t : TropTerm V) (c : ℤ)
    (ht : t.coeff = ((c : ℚ) : WithTop ℚ)) (hc : c.natAbs ≤ M)
    {p : TropPoly V} (hp : PolyIntCoeffsLe N p) (hK : M + N ≤ K) :
    PolyIntCoeffsLe K (t.toPoly * p) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, t.coeff_toPoly_mul'] at hm
  split_ifs at hm with hle
  · have hpm : m - t.monom ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]; intro hz; apply hm; simp [hz]
    obtain ⟨z, hz, hzm⟩ := hp (m - t.monom) hpm
    refine ⟨c + z, ?_, (Int.natAbs_add_le c z).trans ((Nat.add_le_add hc hzm).trans hK)⟩
    rw [t.coeff_toPoly_mul']
    simp only [hle, ↓reduceIte, ht, hz, Int.cast_add]
    exact (ofRat_add (c : ℚ) (z : ℚ)).symm
  · exact absurd rfl hm

theorem polyIntCoeffsLe_mul_zero_term {V : Type*} {M : ℕ} (t : TropTerm V)
    (ht : t.coeff = (0 : WithTop ℚ)) {p : TropPoly V} (hp : PolyIntCoeffsLe M p) :
    PolyIntCoeffsLe M (t.toPoly * p) :=
  polyIntCoeffsLe_mul_int_term (M := 0) t 0 (by simpa [WithTop.coe_zero] using ht) (by simp)
    hp (by simp)

theorem polyIntCoeffsLe_X {V : Type*} (M : ℕ) (v : V) :
    PolyIntCoeffsLe M (X v : TropPoly V) := by
  simpa [TropTerm.toPoly_var] using
    polyIntCoeffsLe_mul_zero_term (TropTerm.var v) rfl (polyIntCoeffsLe_one M)

theorem polyIntCoeffsLe_mul_X {V : Type*} {M : ℕ} (v : V) {p : TropPoly V}
    (hp : PolyIntCoeffsLe M p) : PolyIntCoeffsLe M (X v * p) := by
  simpa [TropTerm.toPoly_var] using polyIntCoeffsLe_mul_zero_term (TropTerm.var v) rfl hp

theorem polyIntCoeffsLe_pow_X {V : Type*} (M : ℕ) (v : Literal V) (k : ℕ) :
    PolyIntCoeffsLe M ((X v : TropPoly (Literal V)) ^ k) :=
  polyIntCoeffsLe_of_coeffsIn_zero (bool01_pow_coeffsIn v k)

theorem polyIntCoeffsLe_listProd_X {V : Type*} (M : ℕ) (ls : List V) :
    PolyIntCoeffsLe M (ls.map fun v => (X v : TropPoly V)).prod := by
  induction ls with
  | nil => simp [polyIntCoeffsLe_one M]
  | cons v rest ih => simpa using polyIntCoeffsLe_mul_X v ih

end IntCoeffBounds

section PHPGadgets

theorem pairNegToPos_eq1 {V : Type*} (a b : Literal V) :
    ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ : TropTerm (Literal V)).toPoly *
        C (ofRat 1),
      (⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ : TropTerm (Literal V)).toPoly *
        (X a.negate * X b.negate)) =
      (X a * X b,
       C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate)) := by
  have hterm : (⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
      TropTerm (Literal V)).toPoly = C (ofRat (-1)) * X a * X b := by
    simp only [TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X, monomial_mul_monomial,
      mul_one, zero_add]
    rfl
  rw [hterm]
  have hneg1 : C (ofRat (-1)) * C (ofRat (1 : ℚ)) = (1 : TropPoly (Literal V)) := by
    rw [← MvPolynomial.C_mul, ← ofRat_add, neg_add_cancel, ofRat_zero, MvPolynomial.C_1]
  refine Prod.ext ?_ (by ring)
  calc (C (ofRat (-1)) * X a * X b) * C (ofRat 1)
      = (C (ofRat (-1)) * C (ofRat 1)) * (X a * X b) := by ring
  _ = X a * X b := by rw [hneg1, one_mul]

theorem pairNegToPos_eq2 {V : Type*} (a b : Literal V) :
    ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ : TropTerm (Literal V)).toPoly *
        (X a * X a.negate),
      (⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ : TropTerm (Literal V)).toPoly *
        C (ofRat 1)) =
      (C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate), X b * X b.negate) := by
  have hterm : (⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
      TropTerm (Literal V)).toPoly = C (ofRat (-1)) * X b * X b.negate := by
    simp only [TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X, monomial_mul_monomial,
      mul_one, zero_add]
    rfl
  rw [hterm]
  have hneg1 : C (ofRat (-1)) * C (ofRat (1 : ℚ)) = (1 : TropPoly (Literal V)) := by
    rw [← MvPolynomial.C_mul, ← ofRat_add, neg_add_cancel, ofRat_zero, MvPolynomial.C_1]
  refine Prod.ext (by ring) ?_
  calc (C (ofRat (-1)) * X b * X b.negate) * C (ofRat 1)
      = (C (ofRat (-1)) * C (ofRat 1)) * (X b * X b.negate) := by ring
  _ = X b * X b.negate := by rw [hneg1, one_mul]

/-- From `1 ≤ \bar{a} \bar{b}` and Boolean axioms, derive `a b ≤ 1` with integer coefficients
in `[-1, 1]`. -/
@[expose] noncomputable def treePairNegToPos {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (a b : Literal V)
    (hneg : (C (ofRat 1), X a.negate * X b.negate) ∈ S) :
    TreeMPPC useRes S (X a * X b, C (ofRat 1)) :=
  let t₁ : TropTerm (Literal V) := ⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩
  let t₂ : TropTerm (Literal V) := ⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩
  let τ₁ := (TreeMPPC.mulTerm t₁ (TreeMPPC.ax hneg)).cast (pairNegToPos_eq1 a b)
  let τ₂ := (TreeMPPC.mulTerm t₂ (TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le a)))).cast
    (pairNegToPos_eq2 a b)
  let τ₃ : TreeMPPC useRes S (X b * X b.negate, C (ofRat 1)) :=
    TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le b))
  TreeMPPC.trans (TreeMPPC.trans τ₁ τ₂) τ₃

theorem treePairNegToPos_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (a b : Literal V)
    (hneg : (C (ofRat 1), X a.negate * X b.negate) ∈ S) :
    (treePairNegToPos (useRes := useRes) hbool a b hneg).numNodes = 7 ∧
    (treePairNegToPos (useRes := useRes) hbool a b hneg).totalTerms ≤ 14 ∧
    (treePairNegToPos (useRes := useRes) hbool a b hneg).maxDeg ≤ 4 ∧
    (treePairNegToPos (useRes := useRes) hbool a b hneg).IntCoeffsLe 1 := by
  unfold treePairNegToPos
  dsimp only
  have hnC1 : numTerms (C (ofRat 1) : TropPoly (Literal V)) ≤ 1 := by
    rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
  have hn_mul : ∀ u v : Literal V, numTerms (X u * X v : TropPoly (Literal V)) ≤ 1 := by
    intro u v
    rw [← TropTerm.toPoly_var u]
    exact (poly_mul_term_numTerms_le (TropTerm.var u) (X v)).trans
      (by simpa using bool01_pow_numTerms v 1)
  have hn_term : ∀ (s : TropTerm (Literal V)) (p : TropPoly (Literal V)),
      numTerms p ≤ 1 → numTerms (s.toPoly * p) ≤ 1 :=
    fun s p hp => (poly_mul_term_numTerms_le s p).trans hp
  have hn_mid : numTerms (C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :
      TropPoly (Literal V)) ≤ 1 := by
    let t : TropTerm (Literal V) := ⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩
    have hEq : C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) =
        t.toPoly * (X a.negate * X b.negate) := by
      have hterm : t.toPoly = C (ofRat (-1)) * X a * X b := by
        simp only [t, TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X,
          monomial_mul_monomial, mul_one, zero_add]; rfl
      rw [hterm]; ring
    rw [hEq]
    exact (poly_mul_term_numTerms_le t _).trans (hn_mul a.negate b.negate)
  have hd_X : ∀ u : Literal V, degTr (X u : TropPoly (Literal V)) ≤ 1 :=
    fun u => by simp [degTr_def]
  have hd_mul : ∀ u v : Literal V, degTr (X u * X v : TropPoly (Literal V)) ≤ 2 := fun u v => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hd_X u; have h2 := hd_X v; dsimp only [degTr_def] at h1 h2; omega
  have hdeg_single_add : ∀ (c : ℚ) (u v : Literal V),
      (⟨c, Finsupp.single u 1 + Finsupp.single v 1⟩ : TropTerm (Literal V)).degTr = 2 := by
    intro c u v
    simp only [TropTerm.degTr_def]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  have hd_mid : degTr (C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :
      TropPoly (Literal V)) ≤ 4 := by
    let t : TropTerm (Literal V) := ⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩
    have hEq : C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) =
        t.toPoly * (X a.negate * X b.negate) := by
      have hterm : t.toPoly = C (ofRat (-1)) * X a * X b := by
        simp only [t, TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X,
          monomial_mul_monomial, mul_one, zero_add]; rfl
      rw [hterm]; ring
    rw [hEq]
    refine (poly_mul_term_degTr_le t _).trans ?_
    have ht_d : t.degTr = 2 := hdeg_single_add (-1) a b
    have hm_d := hd_mul a.negate b.negate
    omega
  have hc_term : ∀ (c : ℤ) (m : Literal V →₀ ℕ), c.natAbs ≤ 1 →
      ∀ q₀ : ℚ, (⟨(c : ℚ), m⟩ : TropTerm (Literal V)).coeff = (q₀ : WithTop ℚ) →
        ∃ z : ℤ, q₀ = (z : ℚ) ∧ z.natAbs ≤ 1 := by
    intro c m hc q₀ hq₀
    have he : q₀ = (c : ℚ) := WithTop.coe_inj.1 hq₀.symm
    exact ⟨c, he, hc⟩
  have hp_C1 : PolyIntCoeffsLe 1 (C (ofRat 1) : TropPoly (Literal V)) :=
    polyIntCoeffsLe_C_int 1 (by decide)
  have hp_mul : ∀ u v : Literal V, PolyIntCoeffsLe 1 (X u * X v : TropPoly (Literal V)) :=
    fun u v => polyIntCoeffsLe_mul_X u (polyIntCoeffsLe_X 1 v)
  have hp_mid : PolyIntCoeffsLe 1
      (C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) : TropPoly (Literal V)) := by
    let t : TropTerm (Literal V) := ⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩
    have hEq : C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) =
        t.toPoly * (X a.negate * X b.negate) := by
      have hterm : t.toPoly = C (ofRat (-1)) * X a * X b := by
        simp only [t, TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X,
          monomial_mul_monomial, mul_one, zero_add]; rfl
      rw [hterm]; ring
    rw [hEq]
    have hp_neg0 : PolyIntCoeffsLe 0 (X a.negate * X b.negate : TropPoly (Literal V)) :=
      polyIntCoeffsLe_mul_X a.negate (polyIntCoeffsLe_X 0 b.negate)
    exact polyIntCoeffsLe_mul_int_term (M := 1) (N := 0) t (-1) rfl (by decide) hp_neg0 (by omega)
  have hnum : (treePairNegToPos (useRes := useRes) hbool a b hneg).numNodes = 7 := by
    rw [treePairNegToPos]
    rw [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_trans, TreeMPPC.numNodes_ax,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_cast, TreeMPPC.numNodes_mulTerm,
      TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_ax, TreeMPPC.numNodes_ax]
  refine ⟨hnum, ?_, ?_, ?_⟩
  · rw [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_ax,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_mulTerm,
      TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_ax, TreeMPPC.totalTerms_ax]
    dsimp only
    have hp1 := pairNegToPos_eq1 a b
    have hp2 := pairNegToPos_eq2 a b
    have htm1 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) = X a * X b :=
      congrArg Prod.fst hp1
    have htm2 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
        TropTerm (Literal V)).toPoly * (X a.negate * X b.negate)) =
        C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :=
      congrArg Prod.snd hp1
    have htm3 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
        TropTerm (Literal V)).toPoly * (X a * X a.negate)) =
        C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :=
      congrArg Prod.fst hp2
    have htm4 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) = X b * X b.negate :=
      congrArg Prod.snd hp2
    rw [htm1, htm2, htm3, htm4]
    have h1 := hn_mul a b; have h2 := hn_mul a.negate b.negate
    have h3 := hn_mul a a.negate; have h4 := hn_mul b b.negate
    have h5 := hnC1; have h6 := hn_mid
    omega
  · rw [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_ax,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_mulTerm,
      TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_ax, TreeMPPC.maxDeg_ax]
    dsimp only
    have hp1 := pairNegToPos_eq1 a b
    have hp2 := pairNegToPos_eq2 a b
    have htm1 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) = X a * X b :=
      congrArg Prod.fst hp1
    have htm2 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
        TropTerm (Literal V)).toPoly * (X a.negate * X b.negate)) =
        C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :=
      congrArg Prod.snd hp1
    have htm3 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
        TropTerm (Literal V)).toPoly * (X a * X a.negate)) =
        C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) :=
      congrArg Prod.fst hp2
    have htm4 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) = X b * X b.negate :=
      congrArg Prod.snd hp2
    rw [htm1, htm2, htm3, htm4]
    have h1 := hd_mul a b; have h2 := hd_mul a.negate b.negate
    have h3 := hd_mul a a.negate; have h4 := hd_mul b b.negate
    have h5 : degTr (C (ofRat 1) : TropPoly (Literal V)) = 0 := by simp [degTr_def]
    have h6 := hd_mid
    have ht1d : (⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
        TropTerm (Literal V)).degTr ≤ 4 := (hdeg_single_add (-1) a b).le.trans (by omega)
    have ht2d : (⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
        TropTerm (Literal V)).degTr ≤ 4 := (hdeg_single_add (-1) b b.negate).le.trans (by omega)
    have h1' : degTr (X a * X b : TropPoly (Literal V)) ≤ 4 := h1.trans (by omega)
    have h2' : degTr (X a.negate * X b.negate : TropPoly (Literal V)) ≤ 4 := h2.trans (by omega)
    have h3' : degTr (X a * X a.negate : TropPoly (Literal V)) ≤ 4 := h3.trans (by omega)
    have h4' : degTr (X b * X b.negate : TropPoly (Literal V)) ≤ 4 := h4.trans (by omega)
    have h5' : degTr (C (ofRat 1) : TropPoly (Literal V)) ≤ 4 := h5.symm ▸ Nat.zero_le 4
    repeat' (first
      | exact ht1d | exact ht2d | exact h1' | exact h2'
      | exact h3' | exact h4' | exact h5' | exact h6
      | apply max_le)
  · refine ⟨hp_mul a b, hp_C1, ⟨hp_mul a b, hp_mul b b.negate, ?_, ?_⟩, ⟨hp_mul b b.negate, hp_C1⟩⟩
    · rw [TreeMPPC.intCoeffsLe_cast]
      have hp1 := pairNegToPos_eq1 a b
      have htm1 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
          TropTerm (Literal V)).toPoly * C (ofRat 1)) = X a * X b := congrArg Prod.fst hp1
      have htm2 : ((⟨(-1 : ℚ), Finsupp.single a 1 + Finsupp.single b 1⟩ :
          TropTerm (Literal V)).toPoly * (X a.negate * X b.negate)) =
          C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) := congrArg Prod.snd hp1
      refine ⟨hc_term (-1) _ (by decide), ?_, ?_, ⟨hp_C1, hp_mul a.negate b.negate⟩⟩
      · rw [htm1]; exact hp_mul a b
      · rw [htm2]; exact hp_mid
    · rw [TreeMPPC.intCoeffsLe_cast]
      have hp2 := pairNegToPos_eq2 a b
      have htm3 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
          TropTerm (Literal V)).toPoly * (X a * X a.negate)) =
          C (ofRat (-1)) * (X a * X a.negate) * (X b * X b.negate) := congrArg Prod.fst hp2
      have htm4 : ((⟨(-1 : ℚ), Finsupp.single b 1 + Finsupp.single b.negate 1⟩ :
          TropTerm (Literal V)).toPoly * C (ofRat 1)) = X b * X b.negate := congrArg Prod.snd hp2
      refine ⟨hc_term (-1) _ (by decide), ?_, ?_, ⟨hp_mul a a.negate, hp_C1⟩⟩
      · rw [htm3]; exact hp_mid
      · rw [htm4]; exact hp_mul b b.negate

theorem pairPosToNegSwap_eq1 {V : Type*} (a b : Literal V) :
    ((TropTerm.var b.negate).toPoly * (X a * X b),
      (TropTerm.var b.negate).toPoly * C (ofRat 1)) =
      (X a * (X b * X b.negate), C (ofRat 1) * X b.negate) := by
  simp only [TropTerm.toPoly_var]
  exact Prod.ext (by ring) (by ring)

theorem pairPosToNegSwap_eq2 {V : Type*} (a b : Literal V) :
    ((TropTerm.var a).toPoly * C (ofRat 1),
      (TropTerm.var a).toPoly * (X b * X b.negate)) =
      (C (ofRat 1) * X a, X a * (X b * X b.negate)) := by
  simp only [TropTerm.toPoly_var]
  exact Prod.ext (by ring) (by ring)

theorem pairPosToNegSwap_eq3 {V : Type*} (a b : Literal V) :
    ((TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly * (C (ofRat 1) * X a),
      (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly * (C (ofRat 1) * X b.negate)) =
      (X a, X b.negate) := by
  have hneg1 : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly * C (ofRat 1) = 1 := by
    simp only [TropTerm.toPoly_const, ← MvPolynomial.C_mul]
    have hmul : (MinTropical.trop ((-1 : ℚ) : WithTop ℚ)) * ofRat 1 = 1 := by
      change ofRat (-1) * ofRat 1 = ofRat 0
      rw [← ofRat_add, neg_add_cancel]
    rw [hmul, MvPolynomial.C_1]
  exact Prod.ext (by dsimp only; rw [← mul_assoc, hneg1, one_mul])
    (by dsimp only; rw [← mul_assoc, hneg1, one_mul])

/-- From `a b ≤ 1` and Boolean axioms, derive `a ≤ \bar{b}` with integer coefficients in
`[-1, 1]`. -/
@[expose] noncomputable def treePairPosToNegSwap {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (a b : Literal V)
    (τ_ab : TreeMPPC useRes S (X a * X b, C (ofRat 1))) :
    TreeMPPC useRes S (X a, X b.negate) :=
  let τ₁ := (TreeMPPC.mulTerm (TropTerm.var b.negate) τ_ab).cast (pairPosToNegSwap_eq1 a b)
  let τ₂ := (TreeMPPC.mulTerm (TropTerm.var a)
    (TreeMPPC.ax (hbool (mem_bool01Axioms_le_mul b)))).cast (pairPosToNegSwap_eq2 a b)
  let τ₃ := TreeMPPC.trans τ₂ τ₁
  (TreeMPPC.mulTerm (TropTerm.const (-1 : ℚ)) τ₃).cast (pairPosToNegSwap_eq3 a b)

theorem treePairPosToNegSwap_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (a b : Literal V)
    (τ_ab : TreeMPPC useRes S (X a * X b, C (ofRat 1)))
    {M : ℕ} (hM : 1 ≤ M) (hτ : τ_ab.IntCoeffsLe M) :
    (treePairPosToNegSwap (useRes := useRes) hbool a b τ_ab).numNodes = τ_ab.numNodes + 5 ∧
    (treePairPosToNegSwap (useRes := useRes) hbool a b τ_ab).totalTerms ≤
      τ_ab.totalTerms + 12 ∧
    (treePairPosToNegSwap (useRes := useRes) hbool a b τ_ab).maxDeg ≤ max τ_ab.maxDeg 3 ∧
    (treePairPosToNegSwap (useRes := useRes) hbool a b τ_ab).IntCoeffsLe M := by
  unfold treePairPosToNegSwap
  dsimp only
  have hn_X : ∀ u : Literal V, numTerms (X u : TropPoly (Literal V)) ≤ 1 :=
    fun u => by simpa using bool01_pow_numTerms u 1
  have hn_C1 : numTerms (C (ofRat 1) : TropPoly (Literal V)) ≤ 1 := by
    rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
  have hC1_eq : (C (ofRat 1) : TropPoly (Literal V)) = (TropTerm.const (1 : ℚ)).toPoly := by
    simp [TropTerm.toPoly_const, ofRat_def]
  have hn_CX : ∀ u : Literal V, numTerms (C (ofRat 1) * X u : TropPoly (Literal V)) ≤ 1 := by
    intro u
    rw [hC1_eq]
    exact (poly_mul_term_numTerms_le (TropTerm.const 1) (X u)).trans (hn_X u)
  have hn_3 : numTerms (X a * (X b * X b.negate) : TropPoly (Literal V)) ≤ 1 := by
    rw [← TropTerm.toPoly_var a, ← TropTerm.toPoly_var b]
    exact (poly_mul_term_numTerms_le (TropTerm.var a) _).trans
      ((poly_mul_term_numTerms_le (TropTerm.var b) _).trans (hn_X b.negate))
  have hn_t : ∀ (s : TropTerm (Literal V)) (p : TropPoly (Literal V)),
      numTerms p ≤ 1 → numTerms (s.toPoly * p) ≤ 1 :=
    fun s p hp => (poly_mul_term_numTerms_le s p).trans hp
  have hn_mul2 : ∀ u v : Literal V, numTerms (X u * X v : TropPoly (Literal V)) ≤ 1 := by
    intro u v; rw [← TropTerm.toPoly_var u]; exact hn_t (TropTerm.var u) (X v) (hn_X v)
  have hd_X : ∀ u : Literal V, degTr (X u : TropPoly (Literal V)) ≤ 1 :=
    fun u => by simp [degTr_def]
  have hd_C1 : degTr (C (ofRat 1) : TropPoly (Literal V)) = 0 := by simp [degTr_def]
  have hd_CX : ∀ u : Literal V, degTr (C (ofRat 1) * X u : TropPoly (Literal V)) ≤ 1 := by
    intro u; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := hd_X u; dsimp only [degTr_def] at this hd_C1 ⊢; omega
  have hd_mul2 : ∀ u v : Literal V, degTr (X u * X v : TropPoly (Literal V)) ≤ 2 := fun u v => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hd_X u; have h2 := hd_X v; dsimp only [degTr_def] at h1 h2; omega
  have hd_3 : degTr (X a * (X b * X b.negate) : TropPoly (Literal V)) ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hd_X a; have h2 := hd_mul2 b b.negate; dsimp only [degTr_def] at h1 h2; omega
  have hp_X : ∀ u : Literal V, PolyIntCoeffsLe M (X u : TropPoly (Literal V)) :=
    polyIntCoeffsLe_X M
  have hp_C1 : PolyIntCoeffsLe M (C (ofRat 1) : TropPoly (Literal V)) :=
    polyIntCoeffsLe_C_int 1 (by simpa using hM)
  have hp_CX : ∀ u : Literal V, PolyIntCoeffsLe M (C (ofRat 1) * X u : TropPoly (Literal V)) := by
    intro u
    rw [mul_comm]
    have h0 := polyIntCoeffsLe_mul_zero_term (TropTerm.var u) rfl hp_C1
    simpa [TropTerm.toPoly_var] using h0
  have hp_3 : PolyIntCoeffsLe M (X a * (X b * X b.negate) : TropPoly (Literal V)) :=
    polyIntCoeffsLe_mul_X a (polyIntCoeffsLe_mul_X b (hp_X b.negate))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TreeMPPC.numNodes_cast, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_trans,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_ax,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_mulTerm]
    omega
  · rw [TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_trans,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_ax,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_mulTerm]
    dsimp only
    have h1 := hn_X a; have h2 := hn_X b.negate
    have h3 := hn_CX a; have h4 := hn_CX b.negate; have h5 := hn_3
    have ha1 := hn_t (TropTerm.const (-1 : ℚ)) (C (ofRat 1) * X a) h3
    have ha2 := hn_t (TropTerm.const (-1 : ℚ)) (C (ofRat 1) * X b.negate) h4
    have ha3 := hn_t (TropTerm.var a) (C (ofRat 1)) hn_C1
    have ha4 := hn_t (TropTerm.var a) (X b * X b.negate) (hn_mul2 b b.negate)
    have ha5 := hn_t (TropTerm.var b.negate) (X a * X b) (hn_mul2 a b)
    have ha6 := hn_t (TropTerm.var b.negate) (C (ofRat 1)) hn_C1
    have hbb := hn_mul2 b b.negate; have hab := hn_mul2 a b; have hC := hn_C1
    omega
  · rw [TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_trans,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_ax,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_mulTerm]
    dsimp only
    let B := max τ_ab.maxDeg 3
    have hB3 : 3 ≤ B := le_max_right _ _
    have hBτ : τ_ab.maxDeg ≤ B := le_max_left _ _
    have hc : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).degTr ≤ B := by
      simp [TropTerm.degTr_def, TropTerm.const_def]
    have hv1 : (TropTerm.var b.negate : TropTerm (Literal V)).degTr ≤ B := by
      rw [TropTerm.degTr_def, TropTerm.var_def, Finsupp.sum_single_index (by simp)]; omega
    have hv2 : (TropTerm.var a : TropTerm (Literal V)).degTr ≤ B := by
      rw [TropTerm.degTr_def, TropTerm.var_def, Finsupp.sum_single_index (by simp)]; omega
    have hd1 : degTr ((TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly *
        (C (ofRat 1) * X a)) ≤ B := by
      have h0 : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).degTr = 0 := by
        simp [TropTerm.degTr_def, TropTerm.const_def]
      have h := (poly_mul_term_degTr_le (TropTerm.const (-1 : ℚ)) (C (ofRat 1) * X a)).trans
        (Nat.add_le_add (le_of_eq h0) (hd_CX a))
      exact h.trans (by omega)
    have hd2 : degTr ((TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly *
        (C (ofRat 1) * X b.negate)) ≤ B := by
      have h0 : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).degTr = 0 := by
        simp [TropTerm.degTr_def, TropTerm.const_def]
      have h := (poly_mul_term_degTr_le (TropTerm.const (-1 : ℚ))
        (C (ofRat 1) * X b.negate)).trans (Nat.add_le_add (le_of_eq h0) (hd_CX b.negate))
      exact h.trans (by omega)
    have hd3 : degTr ((TropTerm.var a : TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ B := by
      have h0 : (TropTerm.var a : TropTerm (Literal V)).degTr = 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      exact ((poly_mul_term_degTr_le _ _).trans (by rw [h0, hd_C1])).trans (by omega)
    have hd4 : degTr ((TropTerm.var a : TropTerm (Literal V)).toPoly *
        (X b * X b.negate)) ≤ B := by
      have h0 : (TropTerm.var a : TropTerm (Literal V)).degTr = 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      have h := (poly_mul_term_degTr_le (TropTerm.var a) (X b * X b.negate)).trans
        (Nat.add_le_add (le_of_eq h0) (hd_mul2 b b.negate))
      exact h.trans (by omega)
    have hd5 : degTr ((TropTerm.var b.negate : TropTerm (Literal V)).toPoly *
        (X a * X b)) ≤ B := by
      have h0 : (TropTerm.var b.negate : TropTerm (Literal V)).degTr = 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      have h := (poly_mul_term_degTr_le (TropTerm.var b.negate) (X a * X b)).trans
        (Nat.add_le_add (le_of_eq h0) (hd_mul2 a b))
      exact h.trans (by omega)
    have hd6 : degTr ((TropTerm.var b.negate : TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ B := by
      have h0 : (TropTerm.var b.negate : TropTerm (Literal V)).degTr = 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      exact ((poly_mul_term_degTr_le _ _).trans (by rw [h0, hd_C1])).trans (by omega)
    have hCXa : degTr (C (ofRat 1) * X a : TropPoly (Literal V)) ≤ B := (hd_CX a).trans (by omega)
    have hCXb : degTr (C (ofRat 1) * X b.negate : TropPoly (Literal V)) ≤ B :=
      (hd_CX b.negate).trans (by omega)
    have hbbB : degTr (X b * X b.negate : TropPoly (Literal V)) ≤ B :=
      (hd_mul2 b b.negate).trans (by omega)
    have hC1B : degTr (C (ofRat 1) : TropPoly (Literal V)) ≤ B := hd_C1 ▸ Nat.zero_le B
    exact max_le (max_le hc (max_le hd1 hd2))
      (max_le (max_le hCXa hCXb)
        (max_le (max_le (max_le hv2 (max_le hd3 hd4)) (max_le hC1B hbbB))
          (max_le (max_le hv1 (max_le hd5 hd6)) hBτ)))
  · rw [TreeMPPC.intCoeffsLe_cast]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_⟩
    · have he : q = (-1 : ℚ) := WithTop.coe_inj.1 hq.symm
      exact ⟨-1, he, by simpa using hM⟩
    · have : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly * (C (ofRat 1) * X a) =
          X a := by
        simpa using congrArg Prod.fst (pairPosToNegSwap_eq3 a b)
      rw [this]; exact hp_X a
    · have : (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly *
          (C (ofRat 1) * X b.negate) = X b.negate := by
        simpa using congrArg Prod.snd (pairPosToNegSwap_eq3 a b)
      rw [this]; exact hp_X b.negate
    · refine ⟨hp_CX a, hp_CX b.negate, ?_, ?_⟩
      · rw [TreeMPPC.intCoeffsLe_cast]
        exact ⟨fun q hq => ⟨0, WithTop.coe_inj.1 hq.symm, Nat.zero_le M⟩,
          by rw [TropTerm.toPoly_var, mul_comm]; exact hp_CX a,
          hp_3, ⟨hp_C1, polyIntCoeffsLe_mul_X b (hp_X b.negate)⟩⟩
      · rw [TreeMPPC.intCoeffsLe_cast]
        refine ⟨fun q hq => ⟨0, WithTop.coe_inj.1 hq.symm, Nat.zero_le M⟩, ?_, ?_, hτ⟩
        · rw [TropTerm.toPoly_var]
          convert hp_3 using 1; ring
        · rw [TropTerm.toPoly_var, mul_comm]; exact hp_CX b.negate

/-- A bundled derived term inequality `(A, B)` together with a `TreeMPPC` derivation of
`(A.toPoly, B.toPoly)`. -/
structure DerivedTermIneq {V : Type*} (useRes : Bool) (S : Set (TropIneq V)) where
  /-- Left-hand tropical term. -/
  lhs : TropTerm V
  /-- Right-hand tropical term. -/
  rhs : TropTerm V
  /-- Treelike `MP-PC` derivation of `(lhs.toPoly, rhs.toPoly)`. -/
  proof : TreeMPPC useRes S (lhs.toPoly, rhs.toPoly)

/-- Derived-premise version of **Lemma 18**: fold a list of derived term inequalities into a
single `TreeMPPC` derivation of their tropical product. -/
@[expose] noncomputable def lemma18_derivedListProd {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} :
    (ls : List (DerivedTermIneq useRes S)) →
    TreeMPPC useRes S
      ((prodTerm (ls.map DerivedTermIneq.lhs)).toPoly,
       (prodTerm (ls.map DerivedTermIneq.rhs)).toPoly)
  | [] => (TreeMPPC.zero_le_zero).cast zero_le_zero_const
  | d :: rest =>
    lemma18_step d.lhs d.rhs
      (prodTerm (rest.map DerivedTermIneq.lhs)) (prodTerm (rest.map DerivedTermIneq.rhs))
      (lemma18_derivedListProd rest) d.proof

private theorem prodTerm_int_coeff {V : Type*} {K : ℕ} (ts : List (TropTerm V))
    (hts : ∀ t ∈ ts, ∃ z : ℤ, t.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ K) :
    ∃ z : ℤ, (prodTerm ts).coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ ts.length * K := by
  induction ts with
  | nil => exact ⟨0, by simp [prodTerm_nil, TropTerm.const_def], by simp⟩
  | cons t ts ih =>
    obtain ⟨zt, hzt, htK⟩ := hts t List.mem_cons_self
    obtain ⟨zr, hzr, hrK⟩ := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
    refine ⟨zt + zr, ?_, ?_⟩
    · simp only [prodTerm_cons, TropTerm.mul_def, hzt, hzr, ← WithTop.coe_add, Int.cast_add]
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      exact (Int.natAbs_add_le zt zr).trans (Nat.add_le_add htK hrK |>.trans (by omega))

private theorem prodTerm_degTr_le {V : Type*} {d : ℕ} (ts : List (TropTerm V))
    (hts : ∀ t ∈ ts, t.degTr ≤ d) : (prodTerm ts).degTr ≤ ts.length * d := by
  induction ts with
  | nil => simp [prodTerm_nil, TropTerm.degTr_def, TropTerm.const_def]
  | cons t ts ih =>
    simp only [prodTerm_cons, List.length_cons, tropTerm_mul_degTr]
    have h1 := hts t List.mem_cons_self
    have h2 := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
    nlinarith

theorem lemma18_derivedListProd_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (ls : List (DerivedTermIneq useRes S))
    {N₀ T₀ D₀ M₀ d K₁ K₂ : ℕ}
    (hN : ∀ x ∈ ls, x.proof.numNodes ≤ N₀)
    (hT : ∀ x ∈ ls, x.proof.totalTerms ≤ T₀)
    (hD : ∀ x ∈ ls, x.proof.maxDeg ≤ D₀)
    (hM : ∀ x ∈ ls, x.proof.IntCoeffsLe M₀)
    (hd : ∀ x ∈ ls, x.lhs.degTr ≤ d ∧ x.rhs.degTr ≤ d)
    (hc₁ : ∀ x ∈ ls, ∃ z : ℤ, x.lhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ K₁)
    (hc₂ : ∀ x ∈ ls, ∃ z : ℤ, x.rhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ K₂) :
    (lemma18_derivedListProd ls).numNodes ≤ ls.length * (N₀ + 3) + 1 ∧
    (lemma18_derivedListProd ls).totalTerms ≤ ls.length * (T₀ + 6) + 2 ∧
    (lemma18_derivedListProd ls).maxDeg ≤ max D₀ (ls.length * d) ∧
    (lemma18_derivedListProd ls).IntCoeffsLe (max M₀ (ls.length * (K₁ + K₂))) := by
  induction ls with
  | nil =>
    simp only [List.length_nil, zero_mul, zero_add, Nat.max_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lemma18_derivedListProd]; erw [TreeMPPC.numNodes_cast]; simp
    · rw [lemma18_derivedListProd]; erw [TreeMPPC.totalTerms_cast]; simp
    · rw [lemma18_derivedListProd]; erw [TreeMPPC.maxDeg_cast]; simp
    · rw [lemma18_derivedListProd]; erw [TreeMPPC.intCoeffsLe_cast]; trivial
  | cons x rest ih =>
    have hxN := hN x List.mem_cons_self
    have hxT := hT x List.mem_cons_self
    have hxD := hD x List.mem_cons_self
    have hxM := hM x List.mem_cons_self
    have hxd := hd x List.mem_cons_self
    have hxc1 := hc₁ x List.mem_cons_self
    have hxc2 := hc₂ x List.mem_cons_self
    have ih' := ih (fun y hy => hN y (List.mem_cons_of_mem _ hy))
      (fun y hy => hT y (List.mem_cons_of_mem _ hy))
      (fun y hy => hD y (List.mem_cons_of_mem _ hy))
      (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
      (fun y hy => hc₁ y (List.mem_cons_of_mem _ hy))
      (fun y hy => hc₂ y (List.mem_cons_of_mem _ hy))
    let M_prev := max M₀ (rest.length * (K₁ + K₂))
    let M_curr := max M₀ ((x :: rest).length * (K₁ + K₂))
    have hMM : M_prev ≤ M_curr :=
      max_le (le_max_left _ _) (le_max_of_le_right (Nat.mul_le_mul_right _ (by simp)))
    have hM0_curr : M₀ ≤ M_curr := le_max_left _ _
    let acc₁ := prodTerm (rest.map DerivedTermIneq.lhs)
    let acc₂ := prodTerm (rest.map DerivedTermIneq.rhs)
    have hacc1_d : acc₁.degTr ≤ rest.length * d := by
      have := prodTerm_degTr_le (rest.map DerivedTermIneq.lhs) fun t ht => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        exact (hd y (List.mem_cons_of_mem _ hy)).1
      simpa using this
    have hacc2_d : acc₂.degTr ≤ rest.length * d := by
      have := prodTerm_degTr_le (rest.map DerivedTermIneq.rhs) fun t ht => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        exact (hd y (List.mem_cons_of_mem _ hy)).2
      simpa using this
    have hacc1_c : ∃ z : ℤ, acc₁.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ rest.length * K₁ := by
      have := prodTerm_int_coeff (rest.map DerivedTermIneq.lhs) fun t ht => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        exact hc₁ y (List.mem_cons_of_mem _ hy)
      simpa using this
    have hacc2_c : ∃ z : ℤ, acc₂.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ rest.length * K₂ := by
      have := prodTerm_int_coeff (rest.map DerivedTermIneq.rhs) fun t ht => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        exact hc₂ y (List.mem_cons_of_mem _ hy)
      simpa using this
    have hstepN : (lemma18_step x.lhs x.rhs acc₁ acc₂
        (lemma18_derivedListProd rest) x.proof).numNodes =
        (lemma18_derivedListProd rest).numNodes + x.proof.numNodes + 3 := by
      simp only [lemma18_step_def, TreeMPPC.numNodes_trans, TreeMPPC.numNodes_mulTerm,
        TreeMPPC.numNodes_cast]; omega
    have hstepT : (lemma18_step x.lhs x.rhs acc₁ acc₂
        (lemma18_derivedListProd rest) x.proof).totalTerms ≤
        (lemma18_derivedListProd rest).totalTerms + x.proof.totalTerms + 6 := by
      simp only [lemma18_step_def, TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_mulTerm,
        TreeMPPC.totalTerms_cast]
      have hn : ∀ t : TropTerm V, numTerms t.toPoly ≤ 1 := fun t => by
        rw [numTerms_def, TropTerm.toPoly_def]; exact card_support_monomial_le_one _ _
      have h1 := hn (x.lhs.mul acc₁)
      have h2 := hn (x.rhs.mul acc₂)
      have h3 : numTerms (x.lhs.toPoly * acc₁.toPoly) ≤ 1 := by
        rw [← TropTerm.toPoly_mul]; exact h1
      have h4 : numTerms (x.lhs.toPoly * acc₂.toPoly) ≤ 1 := by
        rw [← TropTerm.toPoly_mul]; exact hn (x.lhs.mul acc₂)
      have h5 : numTerms (acc₂.toPoly * x.lhs.toPoly) ≤ 1 := by
        rw [← TropTerm.toPoly_mul]; exact hn (acc₂.mul x.lhs)
      have h6 : numTerms (acc₂.toPoly * x.rhs.toPoly) ≤ 1 := by
        rw [← TropTerm.toPoly_mul]; exact hn (acc₂.mul x.rhs)
      omega
    have hstepD : (lemma18_step x.lhs x.rhs acc₁ acc₂
        (lemma18_derivedListProd rest) x.proof).maxDeg ≤
        max D₀ ((x :: rest).length * d) := by
      simp only [lemma18_step_def, TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_mulTerm,
        TreeMPPC.maxDeg_cast, List.length_cons,
        Nat.add_mul, one_mul]
      let M := max D₀ (rest.length * d + d)
      have hM_right : rest.length * d + d ≤ M := le_max_right _ _
      have hM_left : D₀ ≤ M := le_max_left _ _
      have hdt : ∀ t : TropTerm V, degTr t.toPoly ≤ t.degTr := fun t => by
        rw [degTr_def, TropTerm.toPoly_def]; exact MvPolynomial.totalDegree_monomial_le _ _
      have hd_mul := @tropTerm_mul_degTr V
      have hd1 : degTr (x.lhs.mul acc₁).toPoly ≤ M :=
        ((hdt _).trans (by rw [hd_mul]; omega)).trans hM_right
      have hd2 : degTr (x.rhs.mul acc₂).toPoly ≤ M :=
        ((hdt _).trans (by rw [hd_mul]; omega)).trans hM_right
      have hd3 : degTr (x.lhs.toPoly * acc₁.toPoly) ≤ M := by
        rw [← TropTerm.toPoly_mul]; exact hd1
      have hd4 : degTr (x.lhs.toPoly * acc₂.toPoly) ≤ M := by
        rw [← TropTerm.toPoly_mul]
        exact ((hdt _).trans (by rw [hd_mul]; omega)).trans hM_right
      have hd5 : degTr (acc₂.toPoly * x.lhs.toPoly) ≤ M := by
        rw [mul_comm]; exact hd4
      have hd6 : degTr (acc₂.toPoly * x.rhs.toPoly) ≤ M := by
        rw [mul_comm, ← TropTerm.toPoly_mul]; exact hd2
      have hx_lhs : x.lhs.degTr ≤ M := (hxd.1.trans (Nat.le_add_left d _)).trans hM_right
      have hacc2_M : acc₂.degTr ≤ M := (hacc2_d.trans (Nat.le_add_right _ d)).trans hM_right
      have ihD : (lemma18_derivedListProd rest).maxDeg ≤ M :=
        ih'.2.2.1.trans (max_le hM_left ((Nat.le_add_right _ d).trans hM_right))
      have hxD_M : x.proof.maxDeg ≤ M := hxD.trans hM_left
      exact max_le (max_le hd1 hd2)
        (max_le (max_le (max_le hx_lhs (max_le hd3 hd4)) ihD)
          (max_le (max_le hacc2_M (max_le hd5 hd6)) hxD_M))
    refine ⟨?_, ?_, hstepD, ?_⟩
    · change (lemma18_step x.lhs x.rhs acc₁ acc₂
          (lemma18_derivedListProd rest) x.proof).numNodes ≤ _
      rw [hstepN]; simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · change (lemma18_step x.lhs x.rhs acc₁ acc₂
          (lemma18_derivedListProd rest) x.proof).totalTerms ≤ _
      refine hstepT.trans ?_; simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · unfold lemma18_derivedListProd
      simp only [lemma18_step_def]
      have hK_curr : (x :: rest).length * (K₁ + K₂) ≤ M_curr := le_max_right _ _
      have h_mul_term : ∀ (t s : TropTerm V) (Kt Ks : ℕ),
          (∃ z : ℤ, t.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ Kt) →
          (∃ z : ℤ, s.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ Ks) →
          Kt + Ks ≤ M_curr →
          PolyIntCoeffsLe M_curr (t.toPoly * s.toPoly) := by
        intro t s Kt Ks ⟨zt, hzt, hkt⟩ ⟨zs, hzs, hks⟩ hsum
        rw [← TropTerm.toPoly_mul]
        have hres := polyIntCoeffsLe_mul_int_term (M := Kt + Ks) (N := 0) (t.mul s) (zt + zs)
          (by simp [TropTerm.mul_def, hzt, hzs, ← WithTop.coe_add, Int.cast_add])
          ((Int.natAbs_add_le zt zs).trans (Nat.add_le_add hkt hks))
          (polyIntCoeffsLe_one 0) (by simpa using hsum)
        simpa using hres
      have hc_term_bound : ∀ (t : TropTerm V) (Kt : ℕ),
          (∃ z : ℤ, t.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ Kt) →
          Kt ≤ M_curr →
          ∀ q₀ : ℚ, t.coeff = (q₀ : WithTop ℚ) → ∃ z : ℤ, q₀ = (z : ℚ) ∧ z.natAbs ≤ M_curr := by
        intro t Kt ⟨z, hz, hkz⟩ hKM q₀ hq₀
        have heq : t.coeff = ((z : ℚ) : WithTop ℚ) := hz
        rw [hq₀] at heq
        exact ⟨z, WithTop.coe_inj.1 heq, hkz.trans hKM⟩
      have hlen : (x :: rest).length = rest.length + 1 := rfl
      have h1sum : K₁ + rest.length * K₁ ≤ M_curr := by
        refine LE.le.trans ?_ hK_curr
        calc K₁ + rest.length * K₁ = (rest.length + 1) * K₁ := by ring
          _ ≤ (x :: rest).length * (K₁ + K₂) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have h2sum : K₁ + rest.length * K₂ ≤ M_curr := by
        refine LE.le.trans ?_ hK_curr
        calc K₁ + rest.length * K₂
            ≤ (K₁ + K₂) + rest.length * (K₁ + K₂) :=
              Nat.add_le_add (Nat.le_add_right K₁ K₂)
                (Nat.mul_le_mul_left rest.length (Nat.le_add_left K₂ K₁))
          _ = (x :: rest).length * (K₁ + K₂) := by rw [hlen]; ring
      have h3sum : rest.length * K₂ + K₂ ≤ M_curr := by
        refine LE.le.trans ?_ hK_curr
        calc rest.length * K₂ + K₂ = (rest.length + 1) * K₂ := by ring
          _ ≤ (x :: rest).length * (K₁ + K₂) :=
              Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      have hK1_M : K₁ ≤ M_curr := (Nat.le_add_right _ _).trans h1sum
      have hacc2_M : rest.length * K₂ ≤ M_curr := (Nat.le_add_right _ _).trans h3sum
      have h_lhs : PolyIntCoeffsLe M_curr (x.lhs.mul acc₁).toPoly := by
        rw [TropTerm.toPoly_mul]
        exact h_mul_term x.lhs acc₁ K₁ (rest.length * K₁) hxc1 hacc1_c h1sum
      have h_rhs : PolyIntCoeffsLe M_curr (x.rhs.mul acc₂).toPoly := by
        rw [TropTerm.toPoly_mul, mul_comm]
        exact h_mul_term acc₂ x.rhs (rest.length * K₂) K₂ hacc2_c hxc2 h3sum
      refine ⟨h_lhs, h_rhs, ?_, ?_⟩
      · change (TreeMPPC.cast (toPoly_mul_pair x.lhs acc₁ acc₂)
            (TreeMPPC.mulTerm x.lhs (lemma18_derivedListProd rest))).IntCoeffsLe M_curr
        rw [TreeMPPC.intCoeffsLe_cast]
        refine ⟨hc_term_bound x.lhs K₁ hxc1 hK1_M, ?_, ?_,
          TreeMPPC.intCoeffsLe_mono hMM ih'.2.2.2⟩
        · exact h_mul_term x.lhs acc₁ K₁ (rest.length * K₁) hxc1 hacc1_c h1sum
        · exact h_mul_term x.lhs acc₂ K₁ (rest.length * K₂) hxc1 hacc2_c h2sum
      · change (TreeMPPC.cast (toPoly_mul_comm_pair x.lhs x.rhs acc₂)
            (TreeMPPC.mulTerm acc₂ x.proof)).IntCoeffsLe M_curr
        rw [TreeMPPC.intCoeffsLe_cast]
        refine ⟨hc_term_bound acc₂ (rest.length * K₂) hacc2_c hacc2_M, ?_, ?_,
          TreeMPPC.intCoeffsLe_mono hM0_curr hxM⟩
        · have h1 := h_mul_term x.lhs acc₂ K₁ (rest.length * K₂) hxc1 hacc2_c h2sum
          simpa [mul_comm] using h1
        · exact h_mul_term acc₂ x.rhs (rest.length * K₂) K₂ hacc2_c hxc2 h3sum

theorem prodTerm_map_var_toPoly {V : Type*} (ls : List V) :
    (prodTerm (ls.map TropTerm.var)).toPoly = (ls.map fun v => (X v : TropPoly V)).prod := by
  induction ls with
  | nil => simp [prodTerm_nil]
  | cons v rest ih =>
    simp only [List.map_cons, prodTerm_cons, TropTerm.toPoly_mul, TropTerm.toPoly_var,
      List.prod_cons, ih]

private noncomputable def shortToLongItems {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a : Literal V) (ts : List (Literal V))
    (h_rel : ∀ u ∈ ts, (C (ofRat 1), X a.negate * X u.negate) ∈ S) :
    List (DerivedTermIneq useRes S) :=
  ts.pmap
    (fun u (hu : u ∈ ts) =>
      ⟨TropTerm.var u, TropTerm.var a.negate,
        treePairPosToNegSwap (useRes := useRes) hbool u a
          ((treePairNegToPos (useRes := useRes) hbool a u (h_rel u hu)).cast
            (by simp [mul_comm]))⟩)
    (fun _ hu => hu)

private noncomputable def shortToLongProd {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a : Literal V) (ts : List (Literal V))
    (h_rel : ∀ u ∈ ts, (C (ofRat 1), X a.negate * X u.negate) ∈ S) :
    TreeMPPC useRes S ((ts.map fun u => X u).prod, X a.negate ^ ts.length) := by
  let items := shortToLongItems (useRes := useRes) hbool a ts h_rel
  have h1 : items.map DerivedTermIneq.lhs = ts.map TropTerm.var := by
    simp [items, shortToLongItems, List.map_pmap]
  have h2 : items.map DerivedTermIneq.rhs =
      (ts.map (fun _ => a.negate)).map TropTerm.var := by
    simp [items, shortToLongItems, List.map_pmap]
  have hcast : ((prodTerm (items.map DerivedTermIneq.lhs)).toPoly,
      (prodTerm (items.map DerivedTermIneq.rhs)).toPoly) =
      ((ts.map fun u => X u).prod, X a.negate ^ ts.length) := by
    rw [h1, h2, prodTerm_map_var_toPoly, prodTerm_map_var_toPoly]
    refine Prod.ext rfl ?_
    clear h_rel items h1 h2
    induction ts with
    | nil => simp
    | cons _ _ ih => simp [pow_succ']
  exact (lemma18_derivedListProd items).cast hcast

private theorem shortToLongProd_bounds {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a : Literal V) (ts : List (Literal V))
    (h_rel : ∀ u ∈ ts, (C (ofRat 1), X a.negate * X u.negate) ∈ S) :
    (shortToLongProd (useRes := useRes) hbool a ts h_rel).numNodes ≤ 15 * ts.length + 1 ∧
    (shortToLongProd (useRes := useRes) hbool a ts h_rel).totalTerms ≤ 32 * ts.length + 2 ∧
    (shortToLongProd (useRes := useRes) hbool a ts h_rel).maxDeg ≤ max 4 ts.length ∧
    (shortToLongProd (useRes := useRes) hbool a ts h_rel).IntCoeffsLe 1 := by
  unfold shortToLongProd
  dsimp only
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.intCoeffsLe_cast]
  have hlen : (shortToLongItems (useRes := useRes) hbool a ts h_rel).length = ts.length := by
    simp [shortToLongItems]
  have hb : ∀ x ∈ shortToLongItems (useRes := useRes) hbool a ts h_rel,
      x.proof.numNodes ≤ 12 ∧ x.proof.totalTerms ≤ 26 ∧
      x.proof.maxDeg ≤ 4 ∧ x.proof.IntCoeffsLe 1 ∧
      (x.lhs.degTr ≤ 1 ∧ x.rhs.degTr ≤ 1) ∧
      (∃ z : ℤ, x.lhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 0) ∧
      (∃ z : ℤ, x.rhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 0) := by
    intro x hx
    simp only [shortToLongItems, List.mem_pmap] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨hn1, hn2, hn3, hn4⟩ := treePairNegToPos_bounds (useRes := useRes) hbool a u (h_rel u hu)
    obtain ⟨hs1, hs2, hs3, hs4⟩ := treePairPosToNegSwap_bounds (useRes := useRes) (M := 1) hbool u a
      ((treePairNegToPos (useRes := useRes) hbool a u (h_rel u hu)).cast (by simp [mul_comm]))
      le_rfl (by rw [TreeMPPC.intCoeffsLe_cast]; exact hn4)
    refine ⟨?_, ?_, ?_, hs4,
      ⟨by simp [TropTerm.degTr_def, TropTerm.var_def], by simp [TropTerm.degTr_def,
        TropTerm.var_def]⟩,
      ⟨0, rfl, by simp⟩, ⟨0, rfl, by simp⟩⟩
    · dsimp only; erw [hs1, TreeMPPC.numNodes_cast]; rw [hn1]
    · dsimp only
      refine hs2.trans ?_
      erw [TreeMPPC.totalTerms_cast]
      exact Nat.add_le_add_right hn2 12
    · dsimp only
      refine hs3.trans (max_le ?_ (by decide))
      erw [TreeMPPC.maxDeg_cast]
      exact hn3
  have hprod := lemma18_derivedListProd_bounds (shortToLongItems (useRes :=
    useRes) hbool a ts h_rel)
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2.1)
    (fun x hx => (hb x hx).2.2.1) (fun x hx => (hb x hx).2.2.2.1)
    (fun x hx => (hb x hx).2.2.2.2.1) (fun x hx => (hb x hx).2.2.2.2.2.1)
    (fun x hx => (hb x hx).2.2.2.2.2.2)
  rw [hlen] at hprod
  simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at hprod
  refine ⟨hprod.1.trans (by omega), hprod.2.1.trans (by omega), hprod.2.2.1, ?_⟩
  simpa using hprod.2.2.2

private noncomputable def shortToLongStep {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a b c : Literal V) (rs : List (Literal V))
    (h_rel_tail : ∀ u ∈ b :: c :: rs, (C (ofRat 1), X a.negate * X u.negate) ∈ S)
    (τ_ih : TreeMPPC useRes S (((b :: c :: rs).map fun u => X u).prod, C (ofRat 1))) :
    TreeMPPC useRes S (((a :: b :: c :: rs).map fun u => X u).prod, C (ofRat 1)) :=
  let τ₁ : TreeMPPC useRes S
      (((a :: b :: c :: rs).map fun u => X u).prod, C (ofRat 1) * X a) := by
    have hcast : ((TropTerm.var a).toPoly * ((b :: c :: rs).map fun u => X u).prod,
        (TropTerm.var a).toPoly * C (ofRat 1)) =
        (((a :: b :: c :: rs).map fun u => X u).prod, C (ofRat 1) * X a) := by
      simp only [TropTerm.toPoly_var, List.map_cons, List.prod_cons]
      exact Prod.ext rfl (mul_comm _ _)
    exact (TreeMPPC.mulTerm (TropTerm.var a) τ_ih).cast hcast
  let τ_prod : TreeMPPC useRes S
      (((b :: c :: rs).map fun u => X u).prod, X a.negate ^ (rs.length + 2)) :=
    (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).cast
      (by simp [List.length_cons])
  let τ_mul_a : TreeMPPC useRes S
      (((a :: b :: c :: rs).map fun u => X u).prod, X a * X a.negate ^ (rs.length + 2)) := by
    have hcast : ((TropTerm.var a).toPoly * ((b :: c :: rs).map fun u => X u).prod,
        (TropTerm.var a).toPoly * X a.negate ^ (rs.length + 2)) =
        (((a :: b :: c :: rs).map fun u => X u).prod, X a * X a.negate ^ (rs.length + 2)) := by
      simp [TropTerm.toPoly_var]
    exact (TreeMPPC.mulTerm (TropTerm.var a) τ_prod).cast hcast
  let t_pow : TropTerm (Literal V) := ⟨0, Finsupp.single a.negate (rs.length + 1)⟩
  let τ_kill : TreeMPPC useRes S
      (X a * X a.negate ^ (rs.length + 2), C (ofRat 1) * X a.negate ^ (rs.length + 1)) := by
    have hcast : (t_pow.toPoly * (X a * X a.negate), t_pow.toPoly * C (ofRat 1)) =
        (X a * X a.negate ^ (rs.length + 2), C (ofRat 1) * X a.negate ^ (rs.length + 1)) := by
      rw [monomPow_toPoly a.negate (rs.length + 1)]
      refine Prod.ext ?_ (mul_comm _ _)
      calc X a.negate ^ (rs.length + 1) * (X a * X a.negate)
          = X a * (X a.negate ^ (rs.length + 1) * X a.negate) := by ring
        _ = X a * X a.negate ^ (rs.length + 2) := by rw [← pow_succ]
    exact (TreeMPPC.mulTerm t_pow (TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le a)))).cast hcast
  let τ₂ := TreeMPPC.trans τ_mul_a τ_kill
  let τ_sum : TreeMPPC useRes S
      (((a :: b :: c :: rs).map fun u => X u).prod,
       C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1))) := by
    have hcast : (((a :: b :: c :: rs).map fun u => X u).prod +
          ((a :: b :: c :: rs).map fun u => X u).prod,
        C (ofRat 1) * X a + C (ofRat 1) * X a.negate ^ (rs.length + 1)) =
        (((a :: b :: c :: rs).map fun u => X u).prod,
         C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1))) :=
      Prod.ext (trop_add_self _) (mul_add _ _ _).symm
    exact (TreeMPPC.add τ₁ τ₂).cast hcast
  let τ_lem19 : TreeMPPC useRes S
      (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)), C (ofRat 1)) := by
    have hC1 : (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly = C (ofRat 1) := by
      rw [MvPolynomial.C_apply]; rfl
    have hcast : ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly *
          (X a ^ (0 + 1) + X a.negate ^ (rs.length + 1)),
        (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly * 1) =
        (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)), C (ofRat 1)) := by
      rw [hC1, zero_add, pow_one, mul_one]
    exact (TreeMPPC.mulTerm (TropTerm.const (1 : ℚ))
      (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0)).cast hcast
  TreeMPPC.trans τ_sum τ_lem19

/-- Pairwise negated-literal clause axiom condition used by `shortToLongCore`. -/
@[expose] noncomputable def shortPairRel {V : Type*} (S : Set (TropIneq (Literal V)))
    (u v : Literal V) : Prop :=
  (C (ofRat 1), X u.negate * X v.negate) ∈ S

private noncomputable def shortToLongCoreAux {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) :
    (rest : List (Literal V)) → (a b : Literal V) →
    (a :: b :: rest).Pairwise (shortPairRel S) →
    TreeMPPC useRes S (((a :: b :: rest).map fun u => X u).prod, C (ofRat 1))
  | [], a, b, hpair =>
    have hab := List.rel_of_pairwise_cons hpair List.mem_cons_self
    (treePairNegToPos (useRes := useRes) hbool a b hab).cast (by simp)
  | c :: rs, a, b, hpair =>
    shortToLongStep (useRes := useRes) hbool a b c rs
      (fun _ hu => List.rel_of_pairwise_cons hpair hu)
      (shortToLongCoreAux (useRes := useRes) hbool rs b c hpair.tail)

/-- **Short-to-long core construction**: from Boolean axioms and pairwise `1 ≤ \bar{v}_i \bar{v}_j`
for `i < j`, derive `∏ v_i ≤ 1` in treelike `MP-PCR` for lists of length `rest.length + 2`. -/
noncomputable def shortToLongCore {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a b : Literal V) (rest : List (Literal V))
    (hpair : (a :: b :: rest).Pairwise (shortPairRel S)) :
    TreeMPPC useRes S (((a :: b :: rest).map fun u => X u).prod, C (ofRat 1)) :=
  shortToLongCoreAux (useRes := useRes) hbool rest a b hpair

private theorem shortToLongStep_bounds {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (a b c : Literal V) (rs : List (Literal V))
    (h_rel_tail : ∀ u ∈ b :: c :: rs, (C (ofRat 1), X a.negate * X u.negate) ∈ S)
    (τ_ih : TreeMPPC useRes S (((b :: c :: rs).map fun u => X u).prod, C (ofRat 1)))
    (hih1 : τ_ih.numNodes ≤ 40 * (rs.length + 2) ^ 4 + 20)
    (hih2 : τ_ih.totalTerms ≤ 120 * (rs.length + 2) ^ 4 + 40)
    (hih3 : τ_ih.maxDeg ≤ rs.length + 10)
    (hih4 : τ_ih.IntCoeffsLe 1) :
    (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).numNodes ≤
      40 * ((c :: rs).length + 2) ^ 4 + 20 ∧
    (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).totalTerms ≤
      120 * ((c :: rs).length + 2) ^ 4 + 40 ∧
    (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).maxDeg ≤
      (c :: rs).length + 10 ∧
    (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).IntCoeffsLe 1 := by
  have hprod := shortToLongProd_bounds (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail
  have hlem19 := lemma19_eq4_bounds (useRes := useRes) hbool a.negate rs.length 0
  have hl19_num : (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).numNodes ≤
      10 * (rs.length + 1) ^ 2 + 12 * (rs.length + 1) + 30 := by
    erw [lemma19_eq4_symm_def, TreeMPPC.numNodes_cast]
    simpa using hlem19.1
  have hl19_terms : (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).totalTerms ≤
      30 * (rs.length + 1) ^ 2 + 30 * (rs.length + 1) + 76 := by
    erw [lemma19_eq4_symm_def, TreeMPPC.totalTerms_cast]
    simpa using hlem19.2.1
  have hl19_deg : (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).maxDeg ≤
      rs.length + 3 := by
    erw [lemma19_eq4_symm_def, TreeMPPC.maxDeg_cast]
    simpa using hlem19.2.2.1
  have hl19_int : (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).IntCoeffsLe 1 := by
    rw [lemma19_eq4_symm_def, TreeMPPC.intCoeffsLe_cast]
    exact TreeMPPC.intCoeffsLe_of_coeffsIn_zero hlem19.2.2.2
  have hn_prod : ∀ l : List (Literal V),
      numTerms (l.map fun u => (X u : TropPoly (Literal V))).prod ≤ 1 :=
    fun l => poly_prod_numTerms_le_one (l.map fun u => X u) fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨u, _, rfl⟩ := hp; exact ⟨u, rfl⟩
  have hn_C1 : numTerms (C (ofRat 1) : TropPoly (Literal V)) ≤ 1 := by
    rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
  have hn_pow : ∀ u : Literal V, ∀ k : ℕ, numTerms ((X u : TropPoly (Literal V)) ^ k) ≤ 1 :=
    bool01_pow_numTerms
  have hC1_eq : (C (ofRat 1) : TropPoly (Literal V)) = (TropTerm.const (1 : ℚ)).toPoly := by
    rw [MvPolynomial.C_apply]; rfl
  have hn_CX : numTerms (C (ofRat 1) * X a : TropPoly (Literal V)) ≤ 1 := by
    rw [hC1_eq]
    exact (poly_mul_term_numTerms_le (TropTerm.const (1 : ℚ)) (X a)).trans
      (by simpa using hn_pow a 1)
  have hn_Cpow : numTerms (C (ofRat 1) * X a.negate ^ (rs.length + 1) :
      TropPoly (Literal V)) ≤ 1 := by
    rw [hC1_eq]
    exact (poly_mul_term_numTerms_le (TropTerm.const (1 : ℚ)) _).trans
      (hn_pow a.negate (rs.length + 1))
  have hn_add : numTerms (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)) :
      TropPoly (Literal V)) ≤ 2 := by
    classical
    rw [hC1_eq]
    refine (poly_mul_term_numTerms_le (TropTerm.const (1 : ℚ)) _).trans ?_
    rw [numTerms_def]
    refine (Finset.card_le_card MvPolynomial.support_add).trans
      ((Finset.card_union_le _ _).trans ?_)
    have h1 := hn_pow a 1; have h2 := hn_pow a.negate (rs.length + 1)
    simp only [numTerms_def, pow_one] at h1 h2
    omega
  have hd_prod : ∀ l : List (Literal V),
      degTr (l.map fun u => (X u : TropPoly (Literal V))).prod ≤ l.length := by
    intro l
    have h := poly_prod_degTr_le (l.map fun u => X u) fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨u, _, rfl⟩ := hp; exact ⟨u, rfl⟩
    simpa using h
  have hd_C1 : degTr (C (ofRat 1) : TropPoly (Literal V)) = 0 := by simp [degTr_def]
  have hd_CX : degTr (C (ofRat 1) * X a : TropPoly (Literal V)) ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : degTr (X a : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
    dsimp only [degTr_def] at hd_C1 h1; omega
  have hd_xpow : degTr (X a * X a.negate ^ (rs.length + 2) : TropPoly (Literal V)) ≤
      rs.length + 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : degTr (X a : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
    have h2 := bool01_pow_degTr a.negate (rs.length + 2)
    dsimp only [degTr_def] at h1 h2; omega
  have hd_Cpow : degTr (C (ofRat 1) * X a.negate ^ (rs.length + 1) :
      TropPoly (Literal V)) ≤ rs.length + 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h2 := bool01_pow_degTr a.negate (rs.length + 1)
    dsimp only [degTr_def] at hd_C1 h2; omega
  have hd_add : degTr (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)) :
      TropPoly (Literal V)) ≤ rs.length + 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : degTr (X a : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
    have h2 := bool01_pow_degTr a.negate (rs.length + 1)
    dsimp only [degTr_def] at hd_C1 h1 h2
    have ha := (MvPolynomial.totalDegree_add (X a : TropPoly (Literal V))
      (X a.negate ^ (rs.length + 1))).trans (max_le (h1.trans (by omega)) h2)
    omega
  have hstepN : (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).numNodes =
      τ_ih.numNodes +
      (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).numNodes +
      (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).numNodes + 8 := by
    rw [shortToLongStep]
    dsimp only
    rw [TreeMPPC.numNodes_trans,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_cast,
      TreeMPPC.numNodes_add, TreeMPPC.numNodes_mulTerm,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_trans,
      TreeMPPC.numNodes_mulTerm,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_cast,
      TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_mulTerm,
      TreeMPPC.numNodes_cast, TreeMPPC.numNodes_ax]
    omega
  have hstepT : (shortToLongStep (useRes := useRes) hbool a b c rs h_rel_tail τ_ih).totalTerms ≤
      τ_ih.totalTerms +
      (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).totalTerms +
      (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).totalTerms + 18 := by
    rw [shortToLongStep]
    dsimp only
    rw [TreeMPPC.totalTerms_trans,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_cast,
      TreeMPPC.totalTerms_add, TreeMPPC.totalTerms_mulTerm,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_trans,
      TreeMPPC.totalTerms_mulTerm,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_cast,
      TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_mulTerm,
      TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_ax]
    dsimp only
    have h1 := hn_prod (a :: b :: c :: rs)
    have h2 := hn_prod (b :: c :: rs)
    have h3 := hn_C1; have h4 := hn_CX
    have h6 := hn_Cpow; have h7 := hn_add
    have h5 : numTerms (X a * X a.negate ^ (rs.length + 2) : TropPoly (Literal V)) ≤ 1 := by
      rw [← TropTerm.toPoly_var a]
      exact (poly_mul_term_numTerms_le (TropTerm.var a) _).trans (hn_pow a.negate (rs.length + 2))
    have hxa : numTerms (X a * X a.negate : TropPoly (Literal V)) ≤ 1 := by
      rw [← TropTerm.toPoly_var a]
      exact (poly_mul_term_numTerms_le (TropTerm.var a) _).trans
        (by simpa using hn_pow a.negate 1)
    have hself : numTerms ((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod +
        numTerms (((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod) ≤ 2 := by
      omega
    have hpp : numTerms (((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod +
        ((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod) ≤ 1 := by
      rw [trop_add_self]; exact h1
    have hcxc : numTerms (C (ofRat 1) * X a + C (ofRat 1) * X a.negate ^ (rs.length + 1) :
        TropPoly (Literal V)) ≤ 2 := by
      rw [← mul_add]; exact h7
    have hva_prod : numTerms ((TropTerm.var a : TropTerm (Literal V)).toPoly *
        ((b :: c :: rs).map fun u => X u).prod) ≤ 1 :=
      (poly_mul_term_numTerms_le (TropTerm.var a) _).trans h2
    have hva_c1 : numTerms ((TropTerm.var a : TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ 1 :=
      (poly_mul_term_numTerms_le (TropTerm.var a) _).trans h3
    have hva_pow : numTerms ((TropTerm.var a : TropTerm (Literal V)).toPoly *
        X a.negate ^ (rs.length + 2)) ≤ 1 :=
      (poly_mul_term_numTerms_le (TropTerm.var a) _).trans (hn_pow a.negate (rs.length + 2))
    have htp_xa : numTerms ((⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
        TropTerm (Literal V)).toPoly * (X a * X a.negate)) ≤ 1 :=
      (poly_mul_term_numTerms_le _ _).trans hxa
    have htp_c1 : numTerms ((⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ 1 :=
      (poly_mul_term_numTerms_le _ _).trans h3
    have h15 : numTerms ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly *
        (X a ^ (0 + 1) + X a.negate ^ (rs.length + 1))) +
        numTerms ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly * 1) ≤ 3 := by
      rw [← hC1_eq, zero_add, pow_one, mul_one]
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).numNodes ≤
        15 * (rs.length + 2) + 1 := by
      simpa [List.length_cons] using hprod.1
    have hpoly : 40 * (rs.length + 2) ^ 4 + 20 + (15 * (rs.length + 2) + 1) +
        (10 * (rs.length + 1) ^ 2 + 12 * (rs.length + 1) + 30) + 8 ≤
        40 * (rs.length + 1 + 2) ^ 4 + 20 := by nlinarith
    simp only [List.length_cons]; omega
  · have h2 : (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).totalTerms ≤
        32 * (rs.length + 2) + 2 := by
      simpa [List.length_cons] using hprod.2.1
    have hpoly : 120 * (rs.length + 2) ^ 4 + 40 + (32 * (rs.length + 2) + 2) +
        (30 * (rs.length + 1) ^ 2 + 30 * (rs.length + 1) + 76) + 18 ≤
        120 * (rs.length + 1 + 2) ^ 4 + 40 := by nlinarith
    simp only [List.length_cons]; omega
  · rw [shortToLongStep]
    dsimp only
    rw [TreeMPPC.maxDeg_trans,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.maxDeg_add, TreeMPPC.maxDeg_mulTerm,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_trans,
      TreeMPPC.maxDeg_mulTerm,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_mulTerm,
      TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_ax]
    dsimp only
    simp only [List.length_cons]
    let B := rs.length + 1 + 10
    have h1 : degTr ((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod ≤ B :=
      (hd_prod (a :: b :: c :: rs)).trans (by simp [B])
    have h2 : degTr (C (ofRat 1) : TropPoly (Literal V)) ≤ B := hd_C1 ▸ Nat.zero_le _
    have h3 : degTr (C (ofRat 1) * X a : TropPoly (Literal V)) ≤ B := hd_CX.trans (by omega)
    have h4 : degTr (X a * X a.negate ^ (rs.length + 2) : TropPoly (Literal V)) ≤ B :=
      hd_xpow.trans (by omega)
    have h5 : degTr (C (ofRat 1) * X a.negate ^ (rs.length + 1) : TropPoly (Literal V)) ≤ B :=
      hd_Cpow.trans (by omega)
    have h6 : degTr (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)) :
        TropPoly (Literal V)) ≤ B := hd_add.trans (by omega)
    have hprod_mul : degTr (((b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod) ≤
        B := (hd_prod (b :: c :: rs)).trans (by simp [B])
    have hmul_b : degTr (X a * ((b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod) ≤
        B := by simpa [List.map_cons, List.prod_cons] using h1
    have hih_d : τ_ih.maxDeg ≤ B := hih3.trans (by omega)
    have hpr_d : (shortToLongProd (useRes := useRes) hbool a (b :: c :: rs) h_rel_tail).maxDeg ≤
        B := by
      have := hprod.2.2.1; simp only [List.length_cons] at this; omega
    have h19_d : (lemma19_eq4_symm (useRes := useRes) hbool a rs.length 0).maxDeg ≤ B :=
      hl19_deg.trans (by omega)
    have hva_d : (TropTerm.var a : TropTerm (Literal V)).degTr ≤ B := by
      rw [TropTerm.degTr_def, TropTerm.var_def, Finsupp.sum_single_index (by simp)]
      dsimp only [B]; omega
    have htpow_d : (⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
        TropTerm (Literal V)).degTr ≤ B := by
      rw [TropTerm.degTr_def, Finsupp.sum_single_index (by simp)]; dsimp only [B]; omega
    have hc1_d : (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).degTr ≤ B := by
      simp [TropTerm.degTr_def, TropTerm.const_def]
    have hd_amul : degTr (X a * X a.negate : TropPoly (Literal V)) ≤ B := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have ha1 : degTr (X a : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
      have ha2 : degTr (X a.negate : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
      dsimp only [degTr_def] at ha1 ha2; omega
    have hm_va : degTr ((TropTerm.var a : TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ B := by
      simpa [TropTerm.toPoly_var, mul_comm] using h3
    have hm_va_p : degTr ((TropTerm.var a : TropTerm (Literal V)).toPoly *
        X a.negate ^ (rs.length + 2)) ≤ B := by
      simpa [TropTerm.toPoly_var] using h4
    have hm_tp_x : degTr ((⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
        TropTerm (Literal V)).toPoly * (X a * X a.negate)) ≤ B := by
      rw [monomPow_toPoly a.negate (rs.length + 1)]
      have heq : (X a.negate : TropPoly (Literal V)) ^ (rs.length + 1) * (X a * X a.negate) =
          X a * X a.negate ^ (rs.length + 2) := by
        calc (X a.negate : TropPoly (Literal V)) ^ (rs.length + 1) * (X a * X a.negate)
            = X a * (X a.negate ^ (rs.length + 1) * X a.negate) := by ring
          _ = X a * X a.negate ^ (rs.length + 2) := by rw [← pow_succ]
      simpa [heq] using h4
    have hm_tp_c : degTr ((⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
        TropTerm (Literal V)).toPoly * C (ofRat 1)) ≤ B := by
      rw [monomPow_toPoly a.negate (rs.length + 1), mul_comm]; exact h5
    have hm_add_lhs : degTr (((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod +
        ((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod) ≤ B :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h1)
    have hm_add_rhs : degTr (C (ofRat 1) * X a + C (ofRat 1) * X a.negate ^ (rs.length + 1)) ≤
        B := (MvPolynomial.totalDegree_add _ _).trans (max_le h3 h5)
    have hm_19_l : degTr ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly *
        (X a ^ (0 + 1) + X a.negate ^ (rs.length + 1))) ≤ B := by
      rw [← hC1_eq, zero_add, pow_one]; exact h6
    have hm_19_r : degTr ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly * 1) ≤ B := by
      rw [← hC1_eq, mul_one]; exact h2
    exact max_le (max_le h1 h2)
      (max_le (max_le (max_le hm_add_lhs hm_add_rhs)
        (max_le (max_le (max_le hva_d (max_le hmul_b hm_va)) hih_d)
          (max_le (max_le h1 h5)
            (max_le (max_le (max_le hva_d (max_le hmul_b hm_va_p)) hpr_d)
              (max_le (max_le htpow_d (max_le hm_tp_x hm_tp_c)) (max_le hd_amul h2))))))
        (max_le (max_le hc1_d (max_le hm_19_l hm_19_r)) h19_d))
  · rw [shortToLongStep]
    dsimp only
    have hp_prod : PolyIntCoeffsLe 1
        ((a :: b :: c :: rs).map fun u => (X u : TropPoly (Literal V))).prod :=
      polyIntCoeffsLe_listProd_X 1 _
    have hp_C1 : PolyIntCoeffsLe 1 (C (ofRat 1) : TropPoly (Literal V)) :=
      polyIntCoeffsLe_C_int 1 (by decide)
    have hp_CX : PolyIntCoeffsLe 1 (C (ofRat 1) * X a : TropPoly (Literal V)) := by
      rw [mul_comm]
      exact polyIntCoeffsLe_mul_X a hp_C1
    have hp_xpow : PolyIntCoeffsLe 1 (X a * X a.negate ^ (rs.length + 2) :
        TropPoly (Literal V)) :=
      polyIntCoeffsLe_mul_X a (polyIntCoeffsLe_pow_X 1 a.negate (rs.length + 2))
    have hp_Cpow : PolyIntCoeffsLe 1 (C (ofRat 1) * X a.negate ^ (rs.length + 1) :
        TropPoly (Literal V)) := by
      rw [hC1_eq]
      exact polyIntCoeffsLe_mul_int_term (M := 1) (N := 0) (TropTerm.const 1) 1 rfl (by decide)
        (polyIntCoeffsLe_pow_X 0 a.negate (rs.length + 1)) (by omega)
    have hp_add : PolyIntCoeffsLe 1 (C (ofRat 1) * (X a + X a.negate ^ (rs.length + 1)) :
        TropPoly (Literal V)) := by
      rw [mul_add]
      exact polyIntCoeffsLe_add hp_CX hp_Cpow
    refine ⟨hp_prod, hp_C1, ?_, ?_⟩
    · erw [TreeMPPC.intCoeffsLe_cast]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [trop_add_self]; exact hp_prod
      · exact polyIntCoeffsLe_add hp_CX hp_Cpow
      · erw [TreeMPPC.intCoeffsLe_cast]
        refine ⟨fun q hq => ⟨0, WithTop.coe_inj.1 hq.symm, by decide⟩, ?_, ?_, hih4⟩
        · simpa [TropTerm.toPoly_var, List.map_cons, List.prod_cons] using hp_prod
        · simpa [TropTerm.toPoly_var, mul_comm] using hp_CX
      · refine ⟨hp_prod, hp_Cpow, ?_, ?_⟩
        · erw [TreeMPPC.intCoeffsLe_cast]
          refine ⟨fun q hq => ⟨0, WithTop.coe_inj.1 hq.symm, by decide⟩, ?_, ?_, ?_⟩
          · simpa [TropTerm.toPoly_var, List.map_cons, List.prod_cons] using hp_prod
          · simpa [TropTerm.toPoly_var] using hp_xpow
          · erw [TreeMPPC.intCoeffsLe_cast]
            exact hprod.2.2.2
        · erw [TreeMPPC.intCoeffsLe_cast]
          refine ⟨fun q hq => ⟨0, WithTop.coe_inj.1 hq.symm, by decide⟩, ?_, ?_, ?_⟩
          · have heq : (⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
                TropTerm (Literal V)).toPoly * (X a * X a.negate) =
                X a * X a.negate ^ (rs.length + 2) := by
              rw [monomPow_toPoly a.negate (rs.length + 1)]
              calc (X a.negate : TropPoly (Literal V)) ^ (rs.length + 1) * (X a * X a.negate)
                  = X a * (X a.negate ^ (rs.length + 1) * X a.negate) := by ring
                _ = X a * X a.negate ^ (rs.length + 2) := by rw [← pow_succ]
            rw [heq]; exact hp_xpow
          · have heq : (⟨0, Finsupp.single a.negate (rs.length + 1)⟩ :
                TropTerm (Literal V)).toPoly * C (ofRat 1) =
                C (ofRat 1) * X a.negate ^ (rs.length + 1) := by
              rw [monomPow_toPoly a.negate (rs.length + 1), mul_comm]
            rw [heq]; exact hp_Cpow
          · exact ⟨polyIntCoeffsLe_mul_X a (polyIntCoeffsLe_X 1 a.negate), hp_C1⟩
    · erw [TreeMPPC.intCoeffsLe_cast]
      refine ⟨fun q hq => ⟨1, WithTop.coe_inj.1 hq.symm, by decide⟩, ?_, ?_, hl19_int⟩
      · rw [← hC1_eq, zero_add, pow_one]; exact hp_add
      · rw [← hC1_eq, mul_one]; exact hp_C1

attribute [local irreducible] shortToLongStep

private theorem shortToLongCoreAux_bounds {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) :
    (rest : List (Literal V)) → (a b : Literal V) →
    (hpair : (a :: b :: rest).Pairwise (shortPairRel S)) →
    (shortToLongCoreAux (useRes := useRes) hbool rest a b hpair).numNodes ≤
      40 * (rest.length + 2) ^ 4 + 20 ∧
    (shortToLongCoreAux (useRes := useRes) hbool rest a b hpair).totalTerms ≤
      120 * (rest.length + 2) ^ 4 + 40 ∧
    (shortToLongCoreAux (useRes := useRes) hbool rest a b hpair).maxDeg ≤ rest.length + 10 ∧
    (shortToLongCoreAux (useRes := useRes) hbool rest a b hpair).IntCoeffsLe 1
  | [], a, b, hpair => by
    dsimp only [shortToLongCoreAux]
    have hb := treePairNegToPos_bounds (useRes := useRes) hbool a b
      (List.rel_of_pairwise_cons hpair List.mem_cons_self)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [TreeMPPC.numNodes_cast]; exact hb.1.le.trans (by simp)
    · rw [TreeMPPC.totalTerms_cast]; exact hb.2.1.trans (by simp)
    · rw [TreeMPPC.maxDeg_cast]; exact hb.2.2.1.trans (by simp)
    · rw [TreeMPPC.intCoeffsLe_cast]; exact hb.2.2.2
  | c :: rs, a, b, hpair => by
    have ih' := shortToLongCoreAux_bounds (useRes := useRes) hbool rs b c hpair.tail
    dsimp only [shortToLongCoreAux]
    exact shortToLongStep_bounds (useRes := useRes) hbool a b c rs
      (fun _ hu => List.rel_of_pairwise_cons hpair hu)
      (shortToLongCoreAux (useRes := useRes) hbool rs b c hpair.tail)
      ih'.1 ih'.2.1 ih'.2.2.1 ih'.2.2.2

theorem shortToLongCore_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) :
    ∀ (a b : Literal V) (rest : List (Literal V))
      (hpair : (a :: b :: rest).Pairwise (shortPairRel S)),
      (shortToLongCore (useRes := useRes) hbool a b rest hpair).numNodes ≤
        40 * (rest.length + 2) ^ 4 + 20 ∧
      (shortToLongCore (useRes := useRes) hbool a b rest hpair).totalTerms ≤
        120 * (rest.length + 2) ^ 4 + 40 ∧
      (shortToLongCore (useRes := useRes) hbool a b rest hpair).maxDeg ≤ rest.length + 10 ∧
      (shortToLongCore (useRes := useRes) hbool a b rest hpair).IntCoeffsLe 1 :=
  fun a b rest hpair => shortToLongCoreAux_bounds (useRes := useRes) hbool rest a b hpair

theorem shortPairRel_iff {V : Type*} (S : Set (TropIneq (Literal V))) (u v : Literal V) :
    shortPairRel S u v ↔ (C (ofRat 1), X u.negate * X v.negate) ∈ S := Iff.rfl

end PHPGadgets

end Papers.lipics_stacs_2025_8
