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

public import Papers.lipics_stacs_2025_8.TropicalPowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Simulations: Treelike MP-PC in MP-NS

This module formalizes **Theorem 20** from Section 6.1 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* **Theorem 20** (`theorem20_mpns_simulates_treeMPPC`): `MP-NS` polynomially simulates treelike
  `MP-PC`, with linear step count, polynomial degree, and polynomial coefficient bit-sizes.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section BitSizeHelpers

theorem ratBitSize_neg (q : ℚ) : ratBitSize (-q) = ratBitSize q := by
  simp [ratBitSize_def]

theorem ratBitSize_add_le (p q : ℚ) :
    ratBitSize (p + q) ≤ 2 * (ratBitSize p + ratBitSize q) + 1 := by
  rw [← sub_neg_eq_add]
  refine (ratBitSize_sub_le p (-q)).trans ?_
  rw [ratBitSize_neg]

theorem ratBitSize_nonneg_nat_div (k d : ℕ) (hd : 0 < d) :
    ratBitSize ((k : ℚ) / (d : ℚ)) ≤ k.size + d.size := by
  simpa using ratBitSize_div_le (k : ℤ) hd.ne'

theorem nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.lt_size_self b))

private theorem list_sum_rat_repr {b : ℕ} :
    ∀ qs : List ℚ, (∀ q ∈ qs, ratBitSize q ≤ b) →
      ∃ (A : ℤ) (D : ℕ), 0 < D ∧ qs.sum = (A : ℚ) / (D : ℚ) ∧
        D ≤ 2 ^ (qs.length * b) ∧ A.natAbs ≤ qs.length * 2 ^ (qs.length * b)
  | [], _ => ⟨0, 1, Nat.one_pos, by simp, by simp, by simp⟩
  | q :: rest, hqs => by
    have hq_sz := hqs q List.mem_cons_self
    have hq_num_lt : q.num.natAbs < 2 ^ b :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by
        simp only [ratBitSize_def] at hq_sz; omega))
    have hq_den_lt : q.den < 2 ^ b :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by
        simp only [ratBitSize_def] at hq_sz; omega))
    obtain ⟨A, D, hD, hsum, hD_le, hA_le⟩ :=
      list_sum_rat_repr rest fun x hx => hqs x (List.mem_cons_of_mem _ hx)
    refine ⟨q.num * (D : ℤ) + A * (q.den : ℤ), q.den * D, Nat.mul_pos q.den_pos hD, ?_, ?_, ?_⟩
    · rw [List.sum_cons, hsum]
      conv_lhs => rw [← Rat.num_div_den q]
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      have hDd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
      rw [div_add_div _ _ hqd hDd]
      push_cast
      ring
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      calc q.den * D ≤ 2 ^ b * 2 ^ (rest.length * b) :=
            Nat.mul_le_mul hq_den_lt.le hD_le
        _ = 2 ^ (rest.length * b + b) := by rw [pow_add]; ring
    · simp only [List.length_cons]
      have hpow : 2 ^ (rest.length * b + b) = 2 ^ b * 2 ^ (rest.length * b) := by
        rw [pow_add, mul_comm]
      calc (q.num * (D : ℤ) + A * (q.den : ℤ)).natAbs
          ≤ (q.num * (D : ℤ)).natAbs + (A * (q.den : ℤ)).natAbs := Int.natAbs_add_le _ _
        _ = q.num.natAbs * D + A.natAbs * q.den := by simp [Int.natAbs_mul]
        _ ≤ 2 ^ b * 2 ^ (rest.length * b) + (rest.length * 2 ^ (rest.length * b)) * 2 ^ b :=
            Nat.add_le_add (Nat.mul_le_mul hq_num_lt.le hD_le) (Nat.mul_le_mul hA_le hq_den_lt.le)
        _ = (rest.length + 1) * 2 ^ (rest.length * b + b) := by rw [← hpow]; ring
        _ = (rest.length + 1) * 2 ^ ((rest.length + 1) * b) := by
            rw [show (rest.length + 1) * b = rest.length * b + b by ring]

theorem ratBitSize_list_sum_le {b : ℕ} (qs : List ℚ) (hqs : ∀ q ∈ qs, ratBitSize q ≤ b) :
    ratBitSize qs.sum ≤ qs.length + 2 * qs.length * b + 1 := by
  obtain ⟨A, D, hD, hsum, hD_le, hA_le⟩ := list_sum_rat_repr qs hqs
  rw [hsum]
  refine (ratBitSize_div_le A hD.ne').trans ?_
  have hk_lt : qs.length < 2 ^ qs.length := Nat.lt_two_pow_self
  have hA_lt : A.natAbs < 2 ^ (qs.length + qs.length * b) := by
    calc A.natAbs ≤ qs.length * 2 ^ (qs.length * b) := hA_le
      _ < 2 ^ qs.length * 2 ^ (qs.length * b) :=
          Nat.mul_lt_mul_of_pos_right hk_lt (pow_pos (by decide) _)
      _ = 2 ^ (qs.length + qs.length * b) := (pow_add 2 _ _).symm
  have hD_lt : D < 2 ^ (qs.length * b + 1) := by
    calc D ≤ 2 ^ (qs.length * b) := hD_le
      _ < 2 ^ (qs.length * b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hAsz : A.natAbs.size ≤ qs.length + qs.length * b := Nat.size_le.2 hA_lt
  have hDsz : D.size ≤ qs.length * b + 1 := Nat.size_le.2 hD_lt
  calc A.natAbs.size + D.size
      ≤ (qs.length + qs.length * b) + (qs.length * b + 1) := Nat.add_le_add hAsz hDsz
    _ = qs.length + 2 * qs.length * b + 1 := by ring

theorem gap_lower_bound_of_ratBitSize {b : ℕ} {p q : ℚ}
    (hp : ratBitSize p ≤ b) (hq : ratBitSize q ≤ b) (hlt : q < p) :
    (1 : ℚ) / (2 ^ (2 * b) : ℚ) ≤ p - q := by
  have hden_p : p.den ≤ 2 ^ b :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by
      simp only [ratBitSize_def] at hp; omega))
  have hden_q : q.den ≤ 2 ^ b :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by
      simp only [ratBitSize_def] at hq; omega))
  have hsub : p - q = ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) /
      ((p.den * q.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
    have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.den_nz
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    rw [div_sub_div _ _ hpd hqd]
    push_cast
    ring
  have hden_pos : (0 : ℚ) < ((p.den * q.den : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos p.den_pos q.den_pos
  have hpos : (0 : ℚ) < p - q := sub_pos.2 hlt
  rw [hsub] at hpos
  have hnum_pos : (0 : ℚ) < ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) := by
    by_contra hle
    have hle' : ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) ≤ 0 := not_lt.1 hle
    have hdiv_le : ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) /
        ((p.den * q.den : ℕ) : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle' hden_pos.le
    exact not_lt.2 hdiv_le hpos
  have hnum_int : (1 : ℤ) ≤ p.num * (q.den : ℤ) - q.num * (p.den : ℤ) := by
    have : (0 : ℤ) < p.num * (q.den : ℤ) - q.num * (p.den : ℤ) := by exact_mod_cast hnum_pos
    omega
  have hnum_q : (1 : ℚ) ≤ ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hnum_int
  have hden_le : ((p.den * q.den : ℕ) : ℚ) ≤ (2 ^ (2 * b) : ℚ) := by
    have hnat : p.den * q.den ≤ 2 ^ (2 * b) := by
      calc p.den * q.den ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hden_p hden_q
        _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    exact_mod_cast hnat
  have h2pos : (0 : ℚ) < (2 ^ (2 * b) : ℚ) := pow_pos (by norm_num) _
  rw [hsub]
  calc (1 : ℚ) / (2 ^ (2 * b) : ℚ)
      ≤ (1 : ℚ) / ((p.den * q.den : ℕ) : ℚ) := by
        rw [div_le_div_iff₀ h2pos hden_pos]
        linarith
    _ ≤ ((p.num * (q.den : ℤ) - q.num * (p.den : ℤ) : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right hnum_q hden_pos.le

end BitSizeHelpers

section Theorem20

/-- Every finite coefficient appearing in a `TreeMPPC` derivation has `ratBitSize` at most `b`. -/
@[expose] noncomputable def TreeMPPC.BitSizeLe {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} (b : ℕ) : {I : TropIneq V} → TreeMPPC useRes S I → Prop
  | (p, q), TreeMPPC.ax _ =>
      (∀ m ∈ p.support, ∃ q₀ : ℚ, p.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ q.support, ∃ q₀ : ℚ, q.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b)
  | _, TreeMPPC.zero_le_zero => 1 ≤ b
  | _, TreeMPPC.weak p =>
      ∀ m ∈ p.support, ∃ q₀ : ℚ, p.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b
  | _, @TreeMPPC.add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      (∀ m ∈ (p₁ + p₂).support, ∃ q₀ : ℚ, (p₁ + p₂).coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ (q₁ + q₂).support, ∃ q₀ : ℚ, (q₁ + q₂).coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      τ₁.BitSizeLe b ∧ τ₂.BitSizeLe b
  | _, @TreeMPPC.mulTerm _ _ _ t p q τ₁ =>
      (∀ q₀ : ℚ, t.coeff = (q₀ : WithTop ℚ) → ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ (t.toPoly * p).support, ∃ q₀ : ℚ, (t.toPoly * p).coeff m = ofRat q₀ ∧
        ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ (t.toPoly * q).support, ∃ q₀ : ℚ, (t.toPoly * q).coeff m = ofRat q₀ ∧
        ratBitSize q₀ ≤ b) ∧
      τ₁.BitSizeLe b
  | _, @TreeMPPC.trans _ _ _ p _ r τ₁ τ₂ =>
      (∀ m ∈ p.support, ∃ q₀ : ℚ, p.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ r.support, ∃ q₀ : ℚ, r.coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      τ₁.BitSizeLe b ∧ τ₂.BitSizeLe b
  | _, @TreeMPPC.res _ _ _ _ t₁ t₂ f τ₁ τ₂ =>
      (∀ q₀ : ℚ, t₁.coeff = (q₀ : WithTop ℚ) → ratBitSize q₀ ≤ b) ∧
      (∀ q₀ : ℚ, t₂.coeff = (q₀ : WithTop ℚ) → ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ ((t₁.mul t₂).toPoly + f).support, ∃ q₀ : ℚ,
        ((t₁.mul t₂).toPoly + f).coeff m = ofRat q₀ ∧ ratBitSize q₀ ≤ b) ∧
      (∀ m ∈ (1 : TropPoly V).support, ∃ q₀ : ℚ, (1 : TropPoly V).coeff m = ofRat q₀ ∧
        ratBitSize q₀ ≤ b) ∧
      τ₁.BitSizeLe b ∧ τ₂.BitSizeLe b

theorem TreeMPPC.bitSizeLe_conclusion {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {b : ℕ} {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.BitSizeLe b) :
    (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ ratBitSize q ≤ b) ∧
    (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ ratBitSize q ≤ b) := by
  cases τ with
  | ax _ => exact h
  | zero_le_zero =>
    have hb : 1 ≤ b := h
    have hz : ratBitSize 0 ≤ b := by
      simp only [ratBitSize_def, Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero,
        Nat.size_one, zero_add]
      exact hb
    exact ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, hz⟩,
      fun m hm => ⟨0, coeff_one_eq_ofRat m hm, hz⟩⟩
  | weak _ => exact ⟨h, fun m hm => by simp at hm⟩
  | add _ _ => exact ⟨h.1, h.2.1⟩
  | mulTerm _ _ => exact ⟨h.2.1, h.2.2.1⟩
  | trans _ _ => exact ⟨h.1, h.2.1⟩
  | res _ _ _ _ _ _ => exact ⟨h.2.2.1, h.2.2.2.1⟩

private noncomputable def weakSteps {V : Type*} (p : TropPoly V) : List (AlgStep V) :=
  p.support.toList.map fun m => ⟨⟨(p.coeff m).untrop, m⟩, (1, 0)⟩

private noncomputable def weakComb {V : Type*} (p : TropPoly V) : AlgCombination V where
  steps := if weakSteps p = [] then [⟨⟨⊤, 0⟩, (1, 0)⟩] else weakSteps p
  nonempty := by split_ifs with h <;> simp [h]

private theorem weakComb_usesFrom {V : Type*} (S : Set (TropIneq V)) (p : TropPoly V) :
    (weakComb p).UsesFrom (mpnsAxioms S) := by
  intro s hs
  dsimp only [weakComb] at hs
  split_ifs at hs with h
  · simp only [List.mem_singleton] at hs
    rw [hs]
    exact Or.inr rfl
  · rw [weakSteps, List.mem_map] at hs
    obtain ⟨m, _, rfl⟩ := hs
    exact Or.inr rfl

private theorem weakSteps_lhs_coeff {V : Type*} (p : TropPoly V) :
    ∀ l : List (V →₀ ℕ), l.Nodup → (∀ m ∈ l, m ∈ p.support) → ∀ d : V →₀ ℕ,
      (l.map fun m => (⟨(p.coeff m).untrop, m⟩ : TropTerm V).toPoly * 1).sum.coeff d =
        @ite _ (d ∈ l) (Classical.propDecidable _) (p.coeff d) 0
  | [], _, _, d => by simp
  | m :: ms, hnodup, hmem, d => by
    classical
    rw [List.map_cons, List.sum_cons, trop_coeff_add, mul_one, TropTerm.toPoly_def,
      MvPolynomial.coeff_monomial]
    have hm_nodup : ms.Nodup := (List.nodup_cons.1 hnodup).2
    have hm_not : m ∉ ms := (List.nodup_cons.1 hnodup).1
    have hms_mem : ∀ x ∈ ms, x ∈ p.support := fun x hx => hmem x (List.mem_cons_of_mem _ hx)
    have ih := weakSteps_lhs_coeff p ms hm_nodup hms_mem d
    simp only [mul_one] at ih ⊢
    rw [ih]
    by_cases hmd : m = d
    · subst hmd
      simp only [↓reduceIte, List.mem_cons, true_or]
      simp only [hm_not, ↓reduceIte]
      change min (MinTropical.trop (p.coeff m).untrop) 0 = p.coeff m
      exact min_eq_left (MinTropical.le_zero (p.coeff m))
    · simp only [hmd, ↓reduceIte, List.mem_cons, Ne.symm hmd, false_or]
      by_cases hd : d ∈ ms <;> simp [hd]

private theorem weakComb_lhs {V : Type*} (p : TropPoly V) : (weakComb p).lhs = p := by
  classical
  ext d
  dsimp only [AlgCombination.lhs_def, weakComb]
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one,
      TropTerm.toPoly_top, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hsupp : p.support = ∅ := by
      rw [weakSteps, List.map_eq_nil_iff, Finset.toList_eq_nil] at h
      exact h
    symm
    exact MvPolynomial.notMem_support_iff.1 (by simp [hsupp])
  · rw [weakSteps, List.map_map]
    have heq := weakSteps_lhs_coeff p p.support.toList (Finset.nodup_toList p.support)
      (fun m hm => Finset.mem_toList.1 hm) d
    have hfn : ((fun s : AlgStep V => s.term.toPoly * s.ineq.1) ∘
        fun m : V →₀ ℕ => (⟨⟨(p.coeff m).untrop, m⟩, (1, 0)⟩ : AlgStep V)) =
        fun m => (⟨(p.coeff m).untrop, m⟩ : TropTerm V).toPoly * 1 := rfl
    rw [hfn, heq]
    simp only [Finset.mem_toList]
    split_ifs with hd
    · rfl
    · exact (MvPolynomial.notMem_support_iff.1 hd).symm

private theorem weakComb_rhs {V : Type*} (p : TropPoly V) : (weakComb p).rhs = 0 := by
  dsimp only [AlgCombination.rhs_def, weakComb]
  split_ifs
  · simp
  · rw [weakSteps, List.map_map]
    have hz : ∀ l : List (V →₀ ℕ),
        (l.map ((fun s : AlgStep V => s.term.toPoly * s.ineq.2) ∘
          fun m => ⟨⟨(p.coeff m).untrop, m⟩, (1, 0)⟩)).sum = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons m ms ih => simp [ih]
    exact hz p.support.toList

private theorem weakComb_size {V : Type*} (p : TropPoly V) :
    (weakComb p).size ≤ numTerms p + 1 := by
  classical
  dsimp only [AlgCombination.size_def, weakComb, numTerms_def]
  split_ifs
  · simp
  · rw [weakSteps, List.length_map, Finset.length_toList]
    omega

private theorem list_sum_coeffs_mono {V : Type*} (P : AlgStep V → Bool) :
    ∀ (l : List (AlgStep V)) (m : V →₀ ℕ),
      (l.map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m ≤
        ((l.filter P).map fun s : AlgStep V => s.term.toPoly * s.ineq.1).sum.coeff m
  | [], _ => by simp
  | s :: ss, m => by
    have ih := list_sum_coeffs_mono P ss m
    by_cases hP : P s = true
    · rw [List.filter_cons_of_pos hP, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        trop_coeff_add, trop_coeff_add]
      exact min_le_min le_rfl ih
    · rw [List.filter_cons_of_neg hP, List.map_cons, List.sum_cons, trop_coeff_add]
      exact (min_le_right _ _).trans ih

/-- Eliminate all `(1, 0)` weak steps from a refutation over `mpnsAxioms S` to produce a valid
`IsMPNSRefutation S` (using only `mpnsSystem S`), without increasing size, degree, or bit-sizes. -/
theorem dropOneZero_refutation {V : Type*} {S : Set (TropIneq V)}
    (comb : AlgCombination V) (huses : comb.UsesFrom (mpnsAxioms S))
    (hsucc : strictSucc comb.lhs comb.rhs) (h0 : (0 : V →₀ ℕ) ∈ comb.rhs.support) :
    ∃ comb' : AlgCombination V, IsMPNSRefutation S comb' ∧ comb'.rhs = comb.rhs ∧
      comb'.size ≤ comb.size ∧
      (∀ s ∈ comb'.steps, s ∈ comb.steps) := by
  classical
  let P : AlgStep V → Bool := fun s => decide (s.ineq ≠ (1, 0))
  let kept := comb.steps.filter P
  have hrhs_eq : ∀ l : List (AlgStep V),
      ((l.filter P).map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum =
        (l.map fun s : AlgStep V => s.term.toPoly * s.ineq.2).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : P a = true
      · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons, ih]
      · have hnot : a.ineq = (1, 0) := by simpa [P] using ha
        rw [List.filter_cons_of_neg ha, List.map_cons, List.sum_cons, hnot, mul_zero, zero_add]
        exact ih
  have hrhs : (kept.map fun s => s.term.toPoly * s.ineq.2).sum = comb.rhs :=
    hrhs_eq comb.steps
  have hne : kept ≠ [] := by
    intro hemp
    rw [hemp, List.map_nil, List.sum_nil] at hrhs
    have h0' := h0
    rw [← hrhs] at h0'
    simp at h0'
  let comb' : AlgCombination V := ⟨kept, hne⟩
  refine ⟨comb', ⟨?_, ?_, ?_⟩, hrhs, ?_, fun s hs => (List.mem_filter.1 hs).1⟩
  · intro s hs
    obtain ⟨hs_mem, hs_P⟩ := List.mem_filter.1 hs
    have hax := huses s hs_mem
    have hs_ne : s.ineq ≠ (1, 0) := by simpa [P] using hs_P
    rcases hax with hsys | h10
    · exact hsys
    · exact absurd h10 hs_ne
  · rw [strictSucc_iff] at hsucc ⊢
    intro m hm
    have hle : comb.lhs.coeff m ≤ comb'.lhs.coeff m := list_sum_coeffs_mono P comb.steps m
    have hm_orig : comb.lhs.coeff m ≠ 0 := by
      intro hz
      rw [hz] at hle
      exact hm (le_antisymm (MinTropical.le_zero _) hle)
    have hlt := hsucc m hm_orig
    change comb'.rhs.coeff m < comb'.lhs.coeff m
    rw [show comb'.rhs = comb.rhs from hrhs]
    exact lt_of_lt_of_le hlt hle
  · rwa [show comb'.rhs = comb.rhs from hrhs]
  · exact List.length_filter_le P comb.steps

private theorem tropTerm_const_toPoly {V : Type*} (q : ℚ) :
    ({ coeff := (q : WithTop ℚ), monom := 0 } : TropTerm V).toPoly = C (ofRat q) := by
  exact (MvPolynomial.C_apply).symm

private theorem tropTerm_zero_toPoly {V : Type*} :
    ({ coeff := (0 : WithTop ℚ), monom := 0 } : TropTerm V).toPoly = 1 := by
  simp [TropTerm.toPoly_def]

private noncomputable def scaleComb {V : Type*} (q : ℚ) (c : AlgCombination V) :
    AlgCombination V :=
  c.mulTerm ⟨(q : WithTop ℚ), 0⟩

private theorem lhs_scaleComb {V : Type*} (q : ℚ) (c : AlgCombination V) :
    (scaleComb q c).lhs = C (ofRat q) * c.lhs := by
  rw [scaleComb, AlgCombination.lhs_mulTerm, tropTerm_const_toPoly]

private theorem rhs_scaleComb {V : Type*} (q : ℚ) (c : AlgCombination V) :
    (scaleComb q c).rhs = C (ofRat q) * c.rhs := by
  rw [scaleComb, AlgCombination.rhs_mulTerm, tropTerm_const_toPoly]

private theorem coeff_mul_C_ofRat {V : Type*} (r : ℚ) (p : TropPoly V) (m : V →₀ ℕ) :
    (C (ofRat r) * p).coeff m = ofRat r * p.coeff m := by
  rw [← tropTerm_const_toPoly r, TropTerm.coeff_toPoly_mul']
  simp [ofRat_def]

private structure SimState {V : Type*} {S : Set (TropIneq V)}
    {p q : TropPoly V} (τ : TreeMPPC false S (p, q)) (ε : ℚ) (b : ℕ) where
  comb : AlgCombination V
  q' : TropPoly V
  Γ : TropPoly V
  Δ : TropPoly V
  uses : comb.UsesFrom (mpnsAxioms S)
  lhs_eq : comb.lhs = p + Γ
  rhs_eq : comb.rhs = q' + Δ
  succ : strictSucc Γ Δ
  q_pre : preceq q q'
  q_shift : ∀ m ∈ q.support, ∃ q₀ q₁ : ℚ, q.coeff m = ofRat q₀ ∧ q'.coeff m = ofRat q₁ ∧
    q₁ ≤ q₀ + ((τ.numNodes - 1 : ℕ) : ℚ) * ε
  size_le : comb.size ≤ τ.totalTerms + τ.numNodes
  deg_le : ∀ s ∈ comb.steps,
    s.term.degTr ≤ τ.numNodes * τ.maxDeg ∧
    degTr s.ineq.1 ≤ τ.maxDeg ∧ degTr s.ineq.2 ≤ τ.maxDeg
  coeff_form : ∀ s ∈ comb.steps, ∀ c : ℚ, s.term.coeff = (c : WithTop ℚ) →
    ∃ (qs : List ℚ) (k : ℕ), qs.length ≤ τ.numNodes ∧ (∀ r ∈ qs, ratBitSize r ≤ b) ∧
      k ≤ τ.numNodes ∧ c = qs.sum + (k : ℚ) * ε

private theorem preceq_mul_C_ofRat {V : Type*} {r : ℚ} (hr : 0 ≤ r) (p : TropPoly V) :
    preceq p (C (ofRat r) * p) := by
  intro m
  rw [coeff_mul_C_ofRat]
  rcases eq_or_ne (p.coeff m) 0 with h0 | hne
  · simp [h0]
  · obtain ⟨q, hq⟩ := eq_ofRat_of_ne_zero hne
    rw [hq, ← ofRat_add, ofRat_le_ofRat]
    linarith

private noncomputable def treeMPPC_to_simState {V : Type*} {S : Set (TropIneq V)}
    {ε : ℚ} (hε : 0 < ε) {b : ℕ} :
    {I : TropIneq V} → (τ : TreeMPPC false S I) → τ.BitSizeLe b → SimState τ ε b
  | (p, q), TreeMPPC.ax hI, _ =>
    let comb : AlgCombination V := ⟨[⟨⟨0, 0⟩, (p, q)⟩], by simp⟩
    { comb := comb
      q' := q
      Γ := 0
      Δ := 0
      uses := by
        intro s hs
        simp only [comb, List.mem_singleton] at hs
        subst hs
        exact Or.inl (subset_mpnsSystem S hI)
      lhs_eq := by simp [comb, AlgCombination.lhs_def, tropTerm_zero_toPoly]
      rhs_eq := by simp [comb, AlgCombination.rhs_def, tropTerm_zero_toPoly]
      succ := strictSucc_zero_left 0
      q_pre := preceq_refl q
      q_shift := fun m hm => by
        obtain ⟨q₀, hq₀⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
        exact ⟨q₀, q₀, hq₀, hq₀, by simp [TreeMPPC.numNodes_ax]⟩
      size_le := by
        simp only [comb, AlgCombination.size_def, List.length_singleton, TreeMPPC.totalTerms_ax,
          TreeMPPC.numNodes_ax]
        omega
      deg_le := fun s hs => by
        simp only [comb, List.mem_singleton] at hs
        subst hs
        simp [TropTerm.degTr_def, TreeMPPC.maxDeg_ax]
      coeff_form := fun s hs c hc => by
        simp only [comb, List.mem_singleton] at hs
        subst hs
        have h0 : c = 0 := WithTop.coe_inj.1 hc.symm
        subst h0
        exact ⟨[], 0, by simp, by simp, by simp, by simp⟩ }
  | (_, _), TreeMPPC.zero_le_zero, _ =>
    let comb : AlgCombination V := ⟨[⟨⟨0, 0⟩, (1, 1)⟩], by simp⟩
    { comb := comb
      q' := 1
      Γ := 0
      Δ := 0
      uses := by
        intro s hs
        simp only [comb, List.mem_singleton] at hs
        subst hs
        exact Or.inl (Or.inl (Or.inr rfl))
      lhs_eq := by simp [comb, AlgCombination.lhs_def, tropTerm_zero_toPoly]
      rhs_eq := by simp [comb, AlgCombination.rhs_def, tropTerm_zero_toPoly]
      succ := strictSucc_zero_left 0
      q_pre := preceq_refl 1
      q_shift := fun m hm => by
        obtain ⟨q₀, hq₀⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
        exact ⟨q₀, q₀, hq₀, hq₀, by simp [TreeMPPC.numNodes_zero_le_zero]⟩
      size_le := by
        simp only [comb, AlgCombination.size_def, List.length_singleton,
          TreeMPPC.totalTerms_zero_le_zero,
          TreeMPPC.numNodes_zero_le_zero]
        omega
      deg_le := fun s hs => by
        simp only [comb, List.mem_singleton] at hs
        subst hs
        simp [TropTerm.degTr_def, TreeMPPC.maxDeg_zero_le_zero, degTr_def]
      coeff_form := fun s hs c hc => by
        simp only [comb, List.mem_singleton] at hs
        subst hs
        have h0 : c = 0 := WithTop.coe_inj.1 hc.symm
        subst h0
        exact ⟨[], 0, by simp, by simp, by simp, by simp⟩ }
  | (_, _), TreeMPPC.weak p, hbit =>
    { comb := weakComb p
      q' := 0
      Γ := 0
      Δ := 0
      uses := weakComb_usesFrom S p
      lhs_eq := by simp [weakComb_lhs p]
      rhs_eq := by simp [weakComb_rhs p]
      succ := strictSucc_zero_left 0
      q_pre := preceq_refl 0
      q_shift := fun m hm => by simp at hm
      size_le := by
        simp only [TreeMPPC.totalTerms_weak, TreeMPPC.numNodes_weak]
        exact (weakComb_size p).trans (by omega)
      deg_le := fun s hs => by
        dsimp only [weakComb] at hs
        split_ifs at hs with heq
        · simp only [List.mem_singleton] at hs
          subst hs
          simp [TropTerm.degTr_def, TreeMPPC.maxDeg_weak, degTr_def]
        · rw [weakSteps, List.mem_map] at hs
          obtain ⟨m, hm, rfl⟩ := hs
          have hms : m ∈ p.support := Finset.mem_toList.1 hm
          refine ⟨?_, by simp [degTr_def], by simp [degTr_def]⟩
          simp only [TreeMPPC.maxDeg_weak, TreeMPPC.numNodes_weak, TropTerm.degTr_def, degTr_def,
            one_mul]
          exact MvPolynomial.le_totalDegree hms
      coeff_form := fun s hs c hc => by
        dsimp only [weakComb] at hs
        split_ifs at hs with heq
        · simp only [List.mem_singleton] at hs
          subst hs
          simp at hc
        · rw [weakSteps, List.mem_map] at hs
          obtain ⟨m, hm, rfl⟩ := hs
          have hms : m ∈ p.support := Finset.mem_toList.1 hm
          obtain ⟨q₀, hq₀, hqsz⟩ := ((TreeMPPC.weak p).bitSizeLe_conclusion hbit).1 m hms
          have hceq : c = q₀ := by
            have hc' : (p.coeff m).untrop = (c : WithTop ℚ) := hc
            have hq' : (p.coeff m).untrop = (q₀ : WithTop ℚ) := by rw [hq₀, untrop_ofRat]
            exact WithTop.coe_inj.1 (hc'.symm.trans hq')
          subst hceq
          exact ⟨[c], 0, by simp [TreeMPPC.numNodes_weak], by simpa using hqsz, by simp, by simp⟩ }
  | (_, _), @TreeMPPC.add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂, hbit =>
    let st₁ := treeMPPC_to_simState hε τ₁ hbit.2.2.1
    let st₂ := treeMPPC_to_simState hε τ₂ hbit.2.2.2
    { comb := st₁.comb.append st₂.comb
      q' := st₁.q' + st₂.q'
      Γ := st₁.Γ + st₂.Γ
      Δ := st₁.Δ + st₂.Δ
      uses := AlgCombination.usesFrom_append st₁.uses st₂.uses
      lhs_eq := by
        rw [AlgCombination.lhs_append, st₁.lhs_eq, st₂.lhs_eq]
        exact add_add_add_comm p₁ st₁.Γ p₂ st₂.Γ
      rhs_eq := by
        rw [AlgCombination.rhs_append, st₁.rhs_eq, st₂.rhs_eq]
        exact add_add_add_comm st₁.q' st₁.Δ st₂.q' st₂.Δ
      succ := strictSucc_add st₁.succ st₂.succ
      q_pre := preceq_add st₁.q_pre st₂.q_pre
      q_shift := fun m hm => by
        rw [MvPolynomial.mem_support_iff, trop_coeff_add] at hm
        change min (q₁.coeff m) (q₂.coeff m) ≠ 0 at hm
        rcases le_total (q₁.coeff m) (q₂.coeff m) with hle | hle
        · have hm1 : m ∈ q₁.support := by
            rw [MvPolynomial.mem_support_iff]
            intro h0
            rw [h0] at hle
            have h2 : q₂.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
            rw [h0, h2, min_self] at hm
            exact hm rfl
          obtain ⟨q₀, q₁', hq₀, hq₁', hsh⟩ := st₁.q_shift m hm1
          have hqeq : (q₁ + q₂).coeff m = ofRat q₀ := by
            rw [trop_coeff_add]
            change min (q₁.coeff m) (q₂.coeff m) = ofRat q₀
            rw [min_eq_left hle, hq₀]
          have hq'le : (st₁.q' + st₂.q').coeff m ≤ ofRat q₁' := by
            rw [trop_coeff_add]
            exact (min_le_left _ _).trans_eq hq₁'
          have hq'ne : (st₁.q' + st₂.q').coeff m ≠ 0 := by
            intro h0
            rw [h0] at hq'le
            exact absurd (le_antisymm (MinTropical.le_zero (ofRat q₁')) hq'le) (ofRat_ne_zero q₁')
          obtain ⟨q₁'', hq₁''⟩ := eq_ofRat_of_ne_zero hq'ne
          rw [hq₁'', ofRat_le_ofRat] at hq'le
          refine ⟨q₀, q₁'', hqeq, hq₁'', ?_⟩
          have hmon : ((τ₁.numNodes - 1 : ℕ) : ℚ) ≤
              (((τ₁.add τ₂).numNodes - 1 : ℕ) : ℚ) := by
            simp only [TreeMPPC.numNodes_add]
            exact_mod_cast (by omega : τ₁.numNodes - 1 ≤ τ₁.numNodes + τ₂.numNodes)
          nlinarith
        · have hm2 : m ∈ q₂.support := by
            rw [MvPolynomial.mem_support_iff]
            intro h0
            rw [h0] at hle
            have h1 : q₁.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
            rw [h1, h0, min_self] at hm
            exact hm rfl
          obtain ⟨q₀, q₂', hq₀, hq₂', hsh⟩ := st₂.q_shift m hm2
          have hqeq : (q₁ + q₂).coeff m = ofRat q₀ := by
            rw [trop_coeff_add]
            change min (q₁.coeff m) (q₂.coeff m) = ofRat q₀
            rw [min_eq_right hle, hq₀]
          have hq'le : (st₁.q' + st₂.q').coeff m ≤ ofRat q₂' := by
            rw [trop_coeff_add]
            exact (min_le_right _ _).trans_eq hq₂'
          have hq'ne : (st₁.q' + st₂.q').coeff m ≠ 0 := by
            intro h0
            rw [h0] at hq'le
            exact absurd (le_antisymm (MinTropical.le_zero (ofRat q₂')) hq'le) (ofRat_ne_zero q₂')
          obtain ⟨q₁'', hq₁''⟩ := eq_ofRat_of_ne_zero hq'ne
          rw [hq₁'', ofRat_le_ofRat] at hq'le
          refine ⟨q₀, q₁'', hqeq, hq₁'', ?_⟩
          have hmon : ((τ₂.numNodes - 1 : ℕ) : ℚ) ≤
              (((τ₁.add τ₂).numNodes - 1 : ℕ) : ℚ) := by
            simp only [TreeMPPC.numNodes_add]
            exact_mod_cast (by omega : τ₂.numNodes - 1 ≤ τ₁.numNodes + τ₂.numNodes)
          nlinarith
      size_le := by
        have hsz1 := st₁.size_le
        have hsz2 := st₂.size_le
        simp only [AlgCombination.size_def] at hsz1 hsz2
        simp only [AlgCombination.size_def, AlgCombination.append_steps, List.length_append,
          TreeMPPC.totalTerms_add, TreeMPPC.numNodes_add]
        omega
      deg_le := fun s hs => by
        simp only [AlgCombination.append_steps, List.mem_append] at hs
        simp only [TreeMPPC.numNodes_add, TreeMPPC.maxDeg_add]
        rcases hs with hs | hs
        · obtain ⟨h1, h2, h3⟩ := st₁.deg_le s hs
          have hN : τ₁.numNodes ≤ τ₁.numNodes + τ₂.numNodes + 1 := by omega
          have hD : τ₁.maxDeg ≤ max (max (degTr (p₁ + p₂)) (degTr (q₁ + q₂)))
              (max τ₁.maxDeg τ₂.maxDeg) :=
            le_max_of_le_right (le_max_left _ _)
          exact ⟨h1.trans (Nat.mul_le_mul hN hD), h2.trans hD, h3.trans hD⟩
        · obtain ⟨h1, h2, h3⟩ := st₂.deg_le s hs
          have hN : τ₂.numNodes ≤ τ₁.numNodes + τ₂.numNodes + 1 := by omega
          have hD : τ₂.maxDeg ≤ max (max (degTr (p₁ + p₂)) (degTr (q₁ + q₂)))
              (max τ₁.maxDeg τ₂.maxDeg) :=
            le_max_of_le_right (le_max_right _ _)
          exact ⟨h1.trans (Nat.mul_le_mul hN hD), h2.trans hD, h3.trans hD⟩
      coeff_form := fun s hs c hc => by
        simp only [AlgCombination.append_steps, List.mem_append] at hs
        simp only [TreeMPPC.numNodes_add]
        rcases hs with hs | hs
        · obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st₁.coeff_form s hs c hc
          exact ⟨qs, k, hql.trans (by omega), hqb, hk.trans (by omega), hceq⟩
        · obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st₂.coeff_form s hs c hc
          exact ⟨qs, k, hql.trans (by omega), hqb, hk.trans (by omega), hceq⟩ }
  | (_, _), @TreeMPPC.mulTerm _ _ _ t p q τ₁, hbit =>
    if ht : t.coeff = ⊤ then
      let comb : AlgCombination V := ⟨[⟨⟨⊤, 0⟩, (1, 1)⟩], by simp⟩
      have ht0 : t.toPoly = 0 := by simp [TropTerm.toPoly_def, ht]
      { comb := comb
        q' := 0
        Γ := 0
        Δ := 0
        uses := fun s hs => by
          simp only [comb, List.mem_singleton] at hs
          subst hs
          exact Or.inl (Or.inl (Or.inr rfl))
        lhs_eq := by simp [comb, AlgCombination.lhs_def, ht0]
        rhs_eq := by simp [comb, AlgCombination.rhs_def]
        succ := strictSucc_zero_left 0
        q_pre := by simp [ht0, preceq_refl]
        q_shift := fun m hm => by simp [ht0] at hm
        size_le := by
          simp only [comb, AlgCombination.size_def, List.length_singleton,
            TreeMPPC.totalTerms_mulTerm,
            TreeMPPC.numNodes_mulTerm]
          omega
        deg_le := fun s hs => by
          simp only [comb, List.mem_singleton] at hs
          subst hs
          simp [TropTerm.degTr_def, degTr_def]
        coeff_form := fun s hs c hc => by
          simp only [comb, List.mem_singleton] at hs
          subst hs
          simp at hc }
    else
      let st₁ := treeMPPC_to_simState hε τ₁ hbit.2.2.2
      let ht_fin : t.IsFinite := ht
      let ct : ℚ := (WithTop.ne_top_iff_exists.1 ht).choose
      let hct : t.coeff = (ct : WithTop ℚ) := (WithTop.ne_top_iff_exists.1 ht).choose_spec.symm
      { comb := st₁.comb.mulTerm t
        q' := t.toPoly * st₁.q'
        Γ := t.toPoly * st₁.Γ
        Δ := t.toPoly * st₁.Δ
        uses := AlgCombination.usesFrom_mulTerm st₁.uses
        lhs_eq := by rw [AlgCombination.lhs_mulTerm, st₁.lhs_eq, mul_add]
        rhs_eq := by rw [AlgCombination.rhs_mulTerm, st₁.rhs_eq, mul_add]
        succ := by
          rw [mul_comm t.toPoly st₁.Γ, mul_comm t.toPoly st₁.Δ]
          exact strictSucc_mul_term st₁.succ ht_fin
        q_pre := preceq_mul_left st₁.q_pre t.toPoly
        q_shift := fun m hm => by
          rw [MvPolynomial.mem_support_iff, t.coeff_toPoly_mul'] at hm
          split_ifs at hm with hle
          · have hqm : m - t.monom ∈ q.support := by
              rw [MvPolynomial.mem_support_iff]
              intro h0
              apply hm
              simp [h0]
            obtain ⟨q₀, q₁, hq₀, hq₁, hsh⟩ := st₁.q_shift (m - t.monom) hqm
            have hL : (t.toPoly * q).coeff m = ofRat (ct + q₀) := by
              rw [t.coeff_toPoly_mul']
              simp only [hle, ↓reduceIte, hct, hq₀]
              exact (ofRat_add ct q₀).symm
            have hR : (t.toPoly * st₁.q').coeff m = ofRat (ct + q₁) := by
              rw [t.coeff_toPoly_mul']
              simp only [hle, ↓reduceIte, hct, hq₁]
              exact (ofRat_add ct q₁).symm
            refine ⟨ct + q₀, ct + q₁, hL, hR, ?_⟩
            have hmon : ((τ₁.numNodes - 1 : ℕ) : ℚ) ≤
                (((τ₁.mulTerm t).numNodes - 1 : ℕ) : ℚ) := by
              simp only [TreeMPPC.numNodes_mulTerm]
              exact_mod_cast (by omega : τ₁.numNodes - 1 ≤ τ₁.numNodes)
            nlinarith
          · exact absurd rfl hm
        size_le := by
          have hsz1 := st₁.size_le
          simp only [AlgCombination.size_def] at hsz1
          simp only [AlgCombination.size_def, AlgCombination.mulTerm_steps, List.length_map,
            TreeMPPC.totalTerms_mulTerm, TreeMPPC.numNodes_mulTerm]
          omega
        deg_le := fun s hs => by
          rw [AlgCombination.mulTerm_steps, List.mem_map] at hs
          obtain ⟨s₁, hs₁, rfl⟩ := hs
          obtain ⟨h1, h2, h3⟩ := st₁.deg_le s₁ hs₁
          simp only [TreeMPPC.numNodes_mulTerm, TreeMPPC.maxDeg_mulTerm]
          have hd_t : t.degTr ≤ max (max t.degTr (max (degTr (t.toPoly * p))
              (degTr (t.toPoly * q)))) τ₁.maxDeg :=
            le_max_of_le_left (le_max_left _ _)
          have hd_τ : τ₁.maxDeg ≤ max (max t.degTr (max (degTr (t.toPoly * p))
              (degTr (t.toPoly * q)))) τ₁.maxDeg :=
            le_max_right _ _
          refine ⟨?_, h2.trans hd_τ, h3.trans hd_τ⟩
          rw [tropTerm_mul_degTr]
          calc t.degTr + s₁.term.degTr
              ≤ max (max t.degTr (max (degTr (t.toPoly * p)) (degTr (t.toPoly * q))))
                    τ₁.maxDeg +
                  τ₁.numNodes * τ₁.maxDeg :=
                Nat.add_le_add hd_t h1
            _ ≤ max (max t.degTr (max (degTr (t.toPoly * p)) (degTr (t.toPoly * q))))
                    τ₁.maxDeg +
                  τ₁.numNodes * max (max t.degTr (max (degTr (t.toPoly * p))
                    (degTr (t.toPoly * q)))) τ₁.maxDeg :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hd_τ) _
            _ = (τ₁.numNodes + 1) * max (max t.degTr (max (degTr (t.toPoly * p))
                    (degTr (t.toPoly * q)))) τ₁.maxDeg := by ring
        coeff_form := fun s hs c hc => by
          rw [AlgCombination.mulTerm_steps, List.mem_map] at hs
          obtain ⟨s₁, hs₁, rfl⟩ := hs
          have hc_eq : t.coeff + s₁.term.coeff = (c : WithTop ℚ) := hc
          have hs1_ne : s₁.term.coeff ≠ ⊤ := by
            intro htop
            rw [htop, add_top] at hc_eq
            exact WithTop.top_ne_coe hc_eq
          obtain ⟨c₁, hc₁⟩ := WithTop.ne_top_iff_exists.1 hs1_ne
          have hsum_c : c = ct + c₁ := by
            rw [hct, ← hc₁, ← WithTop.coe_add] at hc_eq
            exact (WithTop.coe_inj.1 hc_eq).symm
          obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st₁.coeff_form s₁ hs₁ c₁ hc₁.symm
          refine ⟨ct :: qs, k, by simp [TreeMPPC.numNodes_mulTerm]; omega, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.1 hr with rfl | hr
            · exact hbit.1 ct hct
            · exact hqb r hr
          · simp only [TreeMPPC.numNodes_mulTerm]; omega
          · rw [hsum_c, hceq, List.sum_cons]; ring }
  | (_, _), @TreeMPPC.trans _ _ _ p h r τ₁ τ₂, hbit =>
    let st₁ := treeMPPC_to_simState hε τ₁ hbit.2.2.1
    let st₂ := treeMPPC_to_simState hε τ₂ hbit.2.2.2
    let η : ℚ := (τ₁.numNodes : ℚ) * ε
    let comb₂' := scaleComb η st₂.comb
    have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hε.le
    have hsucc_mid : strictSucc (C (ofRat η) * h) st₁.q' := by
      rw [strictSucc_iff]
      intro m hm
      rw [coeff_mul_C_ofRat] at hm ⊢
      have hm_h : m ∈ h.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        apply hm
        simp [h0]
      obtain ⟨h₀, q₁, hh₀, hq₁, hsh⟩ := st₁.q_shift m hm_h
      rw [hh₀, hq₁, ← ofRat_add, ofRat_lt_ofRat]
      have hsub : ((τ₁.numNodes - 1 : ℕ) : ℚ) + 1 = (τ₁.numNodes : ℚ) := by
        have hp := τ₁.numNodes_pos
        exact_mod_cast Nat.sub_add_cancel hp
      have hlt : ((τ₁.numNodes - 1 : ℕ) : ℚ) * ε < η := by
        dsimp only [η]
        rw [← hsub, add_mul, one_mul]
        linarith
      linarith
    { comb := st₁.comb.append comb₂'
      q' := C (ofRat η) * st₂.q'
      Γ := st₁.Γ + C (ofRat η) * st₂.Γ + C (ofRat η) * h
      Δ := st₁.Δ + C (ofRat η) * st₂.Δ + st₁.q'
      uses := AlgCombination.usesFrom_append st₁.uses (AlgCombination.usesFrom_mulTerm st₂.uses)
      lhs_eq := by
        rw [AlgCombination.lhs_append, st₁.lhs_eq, lhs_scaleComb, st₂.lhs_eq, mul_add]
        rw [add_assoc p st₁.Γ _, add_comm (C (ofRat η) * h) (C (ofRat η) * st₂.Γ),
          ← add_assoc st₁.Γ]
      rhs_eq := by
        rw [AlgCombination.rhs_append, st₁.rhs_eq, rhs_scaleComb, st₂.rhs_eq, mul_add]
        calc (st₁.q' + st₁.Δ) + (C (ofRat η) * st₂.q' + C (ofRat η) * st₂.Δ)
            = st₁.q' + (st₁.Δ + C (ofRat η) * st₂.q' + C (ofRat η) * st₂.Δ) := by
                rw [add_assoc, add_assoc]
          _ = st₁.q' + (C (ofRat η) * st₂.q' + (st₁.Δ + C (ofRat η) * st₂.Δ)) := by
                rw [add_comm st₁.Δ (C (ofRat η) * st₂.q'), add_assoc]
          _ = C (ofRat η) * st₂.q' + (st₁.q' + (st₁.Δ + C (ofRat η) * st₂.Δ)) :=
                add_left_comm _ _ _
          _ = C (ofRat η) * st₂.q' + (st₁.Δ + C (ofRat η) * st₂.Δ + st₁.q') := by
                rw [add_comm st₁.q' (st₁.Δ + C (ofRat η) * st₂.Δ)]
      succ := by
        refine strictSucc_add (strictSucc_add st₁.succ ?_) hsucc_mid
        rw [mul_comm (C (ofRat η)) st₂.Γ, mul_comm (C (ofRat η)) st₂.Δ]
        rw [← tropTerm_const_toPoly η]
        exact strictSucc_mul_term st₂.succ (TropTerm.isFinite_const_coe η)
      q_pre := preceq_trans (preceq_mul_C_ofRat hη r) (preceq_mul_left st₂.q_pre _)
      q_shift := fun m hm => by
        obtain ⟨q₀, q₂', hq₀, hq₂', hsh⟩ := st₂.q_shift m hm
        have hR : (C (ofRat η) * st₂.q').coeff m = ofRat (η + q₂') := by
          rw [coeff_mul_C_ofRat, hq₂', ← ofRat_add]
        refine ⟨q₀, η + q₂', hq₀, hR, ?_⟩
        have hsum_nodes : (τ₁.numNodes : ℚ) + ((τ₂.numNodes - 1 : ℕ) : ℚ) ≤
            (((τ₁.trans τ₂).numNodes - 1 : ℕ) : ℚ) := by
          simp only [TreeMPPC.numNodes_trans]
          exact_mod_cast (by omega : τ₁.numNodes + (τ₂.numNodes - 1) ≤ τ₁.numNodes + τ₂.numNodes)
        dsimp only [η]
        calc η + q₂' ≤ (τ₁.numNodes : ℚ) * ε + (q₀ + ((τ₂.numNodes - 1 : ℕ) : ℚ) * ε) := by
              linarith
          _ = q₀ + ((τ₁.numNodes : ℚ) + ((τ₂.numNodes - 1 : ℕ) : ℚ)) * ε := by ring
          _ ≤ q₀ + (((τ₁.trans τ₂).numNodes - 1 : ℕ) : ℚ) * ε := by
              nlinarith
      size_le := by
        have hsz1 := st₁.size_le
        have hsz2 := st₂.size_le
        simp only [AlgCombination.size_def] at hsz1 hsz2
        simp only [AlgCombination.size_def, AlgCombination.append_steps, List.length_append,
          comb₂', scaleComb, AlgCombination.mulTerm_steps, List.length_map,
          TreeMPPC.totalTerms_trans, TreeMPPC.numNodes_trans]
        omega
      deg_le := fun s hs => by
        simp only [AlgCombination.append_steps, List.mem_append] at hs
        simp only [TreeMPPC.numNodes_trans, TreeMPPC.maxDeg_trans]
        rcases hs with hs | hs
        · obtain ⟨h1, h2, h3⟩ := st₁.deg_le s hs
          have hN : τ₁.numNodes ≤ τ₁.numNodes + τ₂.numNodes + 1 := by omega
          have hD : τ₁.maxDeg ≤ max (max (degTr p) (degTr r)) (max τ₁.maxDeg τ₂.maxDeg) :=
            le_max_of_le_right (le_max_left _ _)
          exact ⟨h1.trans (Nat.mul_le_mul hN hD), h2.trans hD, h3.trans hD⟩
        · dsimp only [comb₂', scaleComb, AlgCombination.mulTerm_steps] at hs
          rw [List.mem_map] at hs
          obtain ⟨s₂, hs₂, rfl⟩ := hs
          obtain ⟨h1, h2, h3⟩ := st₂.deg_le s₂ hs₂
          have ht0 : ({ coeff := (η : WithTop ℚ), monom := 0 } : TropTerm V).degTr = 0 := by
            simp [TropTerm.degTr_def]
          have hN : τ₂.numNodes ≤ τ₁.numNodes + τ₂.numNodes + 1 := by omega
          have hD : τ₂.maxDeg ≤ max (max (degTr p) (degTr r)) (max τ₁.maxDeg τ₂.maxDeg) :=
            le_max_of_le_right (le_max_right _ _)
          rw [tropTerm_mul_degTr, ht0, zero_add]
          exact ⟨h1.trans (Nat.mul_le_mul hN hD), h2.trans hD, h3.trans hD⟩
      coeff_form := fun s hs c hc => by
        simp only [AlgCombination.append_steps, List.mem_append] at hs
        simp only [TreeMPPC.numNodes_trans]
        rcases hs with hs | hs
        · obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st₁.coeff_form s hs c hc
          exact ⟨qs, k, hql.trans (by omega), hqb, hk.trans (by omega), hceq⟩
        · dsimp only [comb₂', scaleComb, AlgCombination.mulTerm_steps] at hs
          rw [List.mem_map] at hs
          obtain ⟨s₂, hs₂, rfl⟩ := hs
          have hc_eq : (η : WithTop ℚ) + s₂.term.coeff = (c : WithTop ℚ) := hc
          have hs2_ne : s₂.term.coeff ≠ ⊤ := by
            intro htop
            rw [htop, add_top] at hc_eq
            exact WithTop.top_ne_coe hc_eq
          obtain ⟨c₂, hc₂⟩ := WithTop.ne_top_iff_exists.1 hs2_ne
          have hc_sum : c = η + c₂ := by
            rw [← hc₂, ← WithTop.coe_add] at hc_eq
            exact (WithTop.coe_inj.1 hc_eq).symm
          obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st₂.coeff_form s₂ hs₂ c₂ hc₂.symm
          refine ⟨qs, τ₁.numNodes + k, hql.trans (by omega), hqb, by omega, ?_⟩
          rw [hc_sum, hceq]
          dsimp only [η]
          push_cast
          ring }
  | _, TreeMPPC.res huse _ _ _ _ _, _ => by cases huse

/-- **Theorem 20**: `MP-NS` polynomially simulates treelike `MP-PC`.
Any treelike `MP-PC` refutation `τ : TreeMPPC false S (p, q)` with rational coefficients of
bit-size `≤ b` yields an explicit `IsMPNSRefutation S comb` of size at most `τ.totalTerms +
τ.numNodes`, step degree `≤ τ.numNodes * τ.maxDeg`, axiom degree `≤ τ.maxDeg`, and rational
coefficient bit-size bounded polynomially in `(b, τ.numNodes)`. -/
theorem theorem20_mpns_simulates_treeMPPC {V : Type*} {S : Set (TropIneq V)}
    {p q : TropPoly V} (τ : TreeMPPC false S (p, q)) {b : ℕ} (hbit : τ.BitSizeLe b)
    (hsucc : strictSucc p q) (h0 : (0 : V →₀ ℕ) ∈ q.support) :
    ∃ comb : AlgCombination V, IsMPNSRefutation S comb ∧
      comb.size ≤ τ.totalTerms + τ.numNodes ∧
      (∀ s ∈ comb.steps,
        s.term.degTr ≤ τ.numNodes * τ.maxDeg ∧
        degTr s.ineq.1 ≤ τ.maxDeg ∧ degTr s.ineq.2 ≤ τ.maxDeg) ∧
      (∀ s ∈ comb.steps, ∀ c : ℚ, s.term.coeff = (c : WithTop ℚ) →
        ratBitSize c ≤ 2 * (τ.numNodes + 2 * τ.numNodes * b + 1 +
          τ.numNodes.size + (2 * τ.numNodes * 2 ^ (2 * b)).size) + 1) := by
  let D : ℕ := 2 * τ.numNodes * 2 ^ (2 * b)
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (by decide) τ.numNodes_pos) (pow_pos (by decide) _)
  let ε : ℚ := (1 : ℚ) / (D : ℚ)
  have hε : 0 < ε := div_pos one_pos (by exact_mod_cast hD_pos)
  let st := treeMPPC_to_simState hε τ hbit
  have hcomb_succ : strictSucc st.comb.lhs st.comb.rhs := by
    rw [strictSucc_iff]
    intro m hm
    rw [st.lhs_eq, trop_coeff_add] at hm
    change min (p.coeff m) (st.Γ.coeff m) ≠ 0 at hm
    rw [st.lhs_eq, st.rhs_eq, trop_coeff_add, trop_coeff_add]
    change min (st.q'.coeff m) (st.Δ.coeff m) < min (p.coeff m) (st.Γ.coeff m)
    rcases le_total (p.coeff m) (st.Γ.coeff m) with hle | hle
    · rw [min_eq_left hle]
      have hmp : m ∈ p.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0p
        rw [h0p] at hle
        have hΓ0 : st.Γ.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
        rw [h0p, hΓ0, min_self] at hm
        exact hm rfl
      obtain ⟨p₀, hp₀, hp_sz⟩ := (τ.bitSizeLe_conclusion hbit).1 m hmp
      obtain ⟨q₀, q₁, hq₀, hq₁, hsh⟩ := st.q_shift m (by
        rw [MvPolynomial.mem_support_iff]
        intro h0q
        have hlt := hsucc m hmp
        rw [h0q] at hlt
        exact absurd hlt (not_lt_of_ge (MinTropical.le_zero _)))
      have hq_sz : ratBitSize q₀ ≤ b := by
        have hmq : m ∈ q.support := MvPolynomial.mem_support_iff.2 (by simp [hq₀])
        obtain ⟨q₀', hq₀', hsz'⟩ := (τ.bitSizeLe_conclusion hbit).2 m hmq
        rw [hq₀] at hq₀'
        simpa [ofRat_inj.1 hq₀'] using hsz'
      have hlt_pq : q₀ < p₀ := by
        have hlt := hsucc m hmp
        rwa [hp₀, hq₀, ofRat_lt_ofRat] at hlt
      have hgap := gap_lower_bound_of_ratBitSize hp_sz hq_sz hlt_pq
      have hshift_lt : ((τ.numNodes - 1 : ℕ) : ℚ) * ε < (1 : ℚ) / (2 ^ (2 * b) : ℚ) := by
        have hnode_lt : ((τ.numNodes - 1 : ℕ) : ℚ) < (τ.numNodes : ℚ) := by
          exact_mod_cast Nat.sub_lt τ.numNodes_pos Nat.one_pos
        have h1 : ((τ.numNodes - 1 : ℕ) : ℚ) * ε < (τ.numNodes : ℚ) * ε :=
          mul_lt_mul_of_pos_right hnode_lt hε
        have h2 : (τ.numNodes : ℚ) * ε = (1 : ℚ) / (2 * (2 ^ (2 * b) : ℚ)) := by
          dsimp only [ε, D]
          have hnz : (τ.numNodes : ℚ) ≠ 0 := Nat.cast_ne_zero.2 τ.numNodes_pos.ne'
          push_cast
          rw [mul_comm (2 : ℚ) (τ.numNodes : ℚ), mul_assoc, mul_one_div,
            ← div_div, div_self hnz, one_div]
        have h2p : (0 : ℚ) < (2 ^ (2 * b) : ℚ) := pow_pos (by norm_num) _
        have h3 : (1 : ℚ) / (2 * (2 ^ (2 * b) : ℚ)) < (1 : ℚ) / (2 ^ (2 * b) : ℚ) := by
          exact div_lt_div_of_pos_left one_pos h2p (by linarith)
        linarith
      have hq1_lt : q₁ < p₀ := by linarith
      refine (min_le_left _ _).trans_lt ?_
      rw [hq₁, hp₀, ofRat_lt_ofRat]
      exact hq1_lt
    · rw [min_eq_right hle]
      have hmΓ : m ∈ st.Γ.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0Γ
        have hp0 : p.coeff m = 0 := by
          rw [h0Γ] at hle; exact le_antisymm (MinTropical.le_zero _) hle
        rw [hp0, h0Γ, min_self] at hm
        exact hm rfl
      exact (min_le_right _ _).trans_lt (st.succ m hmΓ)
  have hcomb_0 : (0 : V →₀ ℕ) ∈ st.comb.rhs.support := by
    rw [MvPolynomial.mem_support_iff, st.rhs_eq, trop_coeff_add]
    intro hzero
    obtain ⟨q₀, q₁, _, hq₁, _⟩ := st.q_shift 0 h0
    have hle : (st.comb.rhs.coeff 0) ≤ ofRat q₁ := by
      rw [st.rhs_eq, trop_coeff_add]
      exact (min_le_left _ _).trans_eq hq₁
    rw [st.rhs_eq, trop_coeff_add] at hle
    rw [hzero] at hle
    exact absurd (le_antisymm (MinTropical.le_zero (ofRat q₁)) hle) (ofRat_ne_zero q₁)
  obtain ⟨comb', href', _, hsz', hmem'⟩ :=
    dropOneZero_refutation st.comb st.uses hcomb_succ hcomb_0
  refine ⟨comb', href', hsz'.trans st.size_le, ?_, ?_⟩
  · intro s hs
    exact st.deg_le s (hmem' s hs)
  · intro s hs c hc
    obtain ⟨qs, k, hql, hqb, hk, hceq⟩ := st.coeff_form s (hmem' s hs) c hc
    rw [hceq]
    have hsum_sz := ratBitSize_list_sum_le qs hqb
    have hdiv_sz : ratBitSize ((k : ℚ) * ε) ≤ k.size + D.size := by
      dsimp only [ε]
      rw [mul_one_div]
      exact ratBitSize_nonneg_nat_div k D hD_pos
    dsimp only [D] at hdiv_sz
    have hadd_sz := ratBitSize_add_le qs.sum ((k : ℚ) * ε)
    have hk_sz : k.size ≤ τ.numNodes.size := nat_size_mono hk
    have hql2 : 2 * qs.length * b ≤ 2 * τ.numNodes * b :=
      Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hql)
    omega

end Theorem20

end Papers.lipics_stacs_2025_8
