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

public import Papers.lipics_stacs_2025_8.ResLP
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23 (Forward Direction): Simulating `Res(LP)` in `MP-PCR + (⊙RES)`

This module completes the forward half of **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
every `Res(LP)` refutation of a CNF formula `φ` is polynomially simulated by an `MP-PCR + (⊙RES)`
refutation of `bool01Axioms V ∪ cnfToI φ` (`theorem23_resLP_to_mpPCR`), with polynomial step count
and polynomial coefficient and degree bit-sizes.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section ResLPForward

/-- Upper bound on the coefficient bit-size and exponent bit-size of every inequality occurring in
an `IsMPPCProof` trace. -/
@[expose] noncomputable def mppcTraceBounded {V : Type*} (bCoeff bDeg : ℕ)
    (ls : List (TropIneq V)) : Prop :=
  ∀ I ∈ ls,
    (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ ratBitSize q ≤ bCoeff) ∧
    (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ ratBitSize q ≤ bCoeff) ∧
    (∀ m ∈ I.1.support, ∀ v : V, (m v).size ≤ bDeg) ∧
    (∀ m ∈ I.2.support, ∀ v : V, (m v).size ≤ bDeg)

/-- Complexity parameters of a `Res(LP)` derivation `steps` for a CNF formula `φ`. -/
structure ResLPComplexity {V : Type*} (φ : CNF V) (steps : List (ResLPStep V)) where
  /-- Upper bound on the number of variables appearing in any affine form. -/
  maxVars : ℕ
  /-- Upper bound on the length of any derived LP clause. -/
  maxClauseLen : ℕ
  /-- Upper bound on integer/rational coefficient bit-sizes. -/
  maxBit : ℕ
  maxBit_pos : 1 ≤ maxBit
  init_bound : ∀ c ∈ φ, c.length ≤ maxVars ∧ c.Nodup
  step_vars : ∀ s ∈ steps, ∀ f ∈ s.concl, f.coeff.support.card ≤ maxVars
  step_clause_len : ∀ s ∈ steps, s.concl.length ≤ maxClauseLen
  step_coeff_bit : ∀ s ∈ steps, ∀ f ∈ s.concl,
    ratBitSize f.const ≤ maxBit ∧ ∀ v : V, (f.coeff v).natAbs.size ≤ maxBit
  step_rule_bit : ∀ s ∈ steps, match s with
    | .posRes f₁ f₂ _ α₁ α₂ _ _ =>
        α₁.size ≤ maxBit ∧ α₂.size ≤ maxBit ∧
        f₁.coeff.support.card ≤ maxVars ∧ f₂.coeff.support.card ≤ maxVars ∧
        ratBitSize f₁.const ≤ maxBit ∧ (∀ v : V, (f₁.coeff v).natAbs.size ≤ maxBit) ∧
        ratBitSize f₂.const ≤ maxBit ∧ (∀ v : V, (f₂.coeff v).natAbs.size ≤ maxBit)
    | .dropNegConst c _ _ => ratBitSize c ≤ maxBit
    | .constNonneg c _ => ratBitSize c ≤ maxBit
    | _ => True

theorem ratBitSize_int_le (z : ℤ) {M : ℕ} (h : z.natAbs ≤ M) :
    ratBitSize (z : ℚ) ≤ M.size + 1 := by
  simp only [ratBitSize_def, Rat.num_intCast, Rat.den_intCast]
  have h1 : (1 : ℕ).size = 1 := by decide
  rw [h1]
  exact Nat.add_le_add_right (nat_size_mono h) 1

theorem ratBitSize_nat_mul_le (k : ℕ) (q : ℚ) :
    ratBitSize ((k : ℚ) * q) ≤ k.size + ratBitSize q + 1 := by
  have hrep : (k : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast; ring
  rw [hrep]
  refine (ratBitSize_div_le ((k : ℤ) * q.num) q.den_nz).trans ?_
  have hsz : ((k : ℤ) * q.num).natAbs.size ≤ k.size + q.num.natAbs.size := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.size_le]
    have h1 : k < 2 ^ k.size := Nat.lt_size_self k
    have h2 : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _
    calc k * q.num.natAbs < 2 ^ k.size * 2 ^ q.num.natAbs.size :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (k.size + q.num.natAbs.size) := (pow_add 2 _ _).symm
  simp only [ratBitSize_def]
  omega

theorem mppcTraceBounded_mono {V : Type*} {b₁ b₂ d₁ d₂ : ℕ}
    (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) {ls : List (TropIneq V)}
    (h : mppcTraceBounded b₁ d₁ ls) : mppcTraceBounded b₂ d₂ ls := by
  intro I hI
  obtain ⟨hc1, hc2, hd1, hd2⟩ := h I hI
  refine ⟨fun m hm => let ⟨q, hq, hqb⟩ := hc1 m hm; ⟨q, hq, hqb.trans hb⟩,
    fun m hm => let ⟨q, hq, hqb⟩ := hc2 m hm; ⟨q, hq, hqb.trans hb⟩,
    fun m hm v => (hd1 m hm v).trans hd,
    fun m hm v => (hd2 m hm v).trans hd⟩

theorem mppcTraceBounded_append {V : Type*} {b d : ℕ} {l₁ l₂ : List (TropIneq V)}
    (h₁ : mppcTraceBounded b d l₁) (h₂ : mppcTraceBounded b d l₂) :
    mppcTraceBounded b d (l₁ ++ l₂) := by
  intro I hI
  rcases List.mem_append.1 hI with h | h
  · exact h₁ I h
  · exact h₂ I h

theorem mppcTraceBounded_cons {V : Type*} {b d : ℕ} {I : TropIneq V}
    {ls : List (TropIneq V)}
    (hI : (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ ratBitSize q ≤ b) ∧
      (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ ratBitSize q ≤ b) ∧
      (∀ m ∈ I.1.support, ∀ v : V, (m v).size ≤ d) ∧
      (∀ m ∈ I.2.support, ∀ v : V, (m v).size ≤ d))
    (hls : mppcTraceBounded b d ls) : mppcTraceBounded b d (I :: ls) := by
  intro J hJ
  rcases List.mem_cons.1 hJ with rfl | hJ
  · exact hI
  · exact hls J hJ

private theorem monom_entry_size_of_deg {V : Type*} {p : TropPoly V} {bDeg : ℕ}
    (hp : degTr p ≤ bDeg) : ∀ m ∈ p.support, ∀ v : V, (m v).size ≤ bDeg.size := by
  intro m hm v
  refine nat_size_mono ?_
  classical
  have hv : m v ≤ m.sum fun _ k => k := by
    by_cases hvs : v ∈ m.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvs
    · simp [Finsupp.notMem_support_iff.1 hvs]
  exact hv.trans ((MvPolynomial.le_totalDegree hm).trans hp)

private theorem treeMPPC_toList_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (h : I = J) (τ : TreeMPPC useRes S I) :
    (τ.cast h).toList = τ.toList := by
  subst h
  rfl

private theorem treeTermLeSelf_toList {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) :
    (treeTermLeSelf (useRes := useRes) (S := S) t).toList =
      [(t.toPoly * 1, t.toPoly * 1), (1, 1)] :=
  treeTermLeSelf_toList_eq t

private theorem treeMonomialLeSelf_toList {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (c : TropVal) (m : V →₀ ℕ) :
    (treeMonomialLeSelf (useRes := useRes) (S := S) c m).toList =
      [(monomial m c, monomial m c), (1, 1)] := by
  have h := treeTermLeSelf_toList (useRes := useRes) (S := S) ⟨c.untrop, m⟩
  have h2 : [(({ coeff := c.untrop, monom := m } : TropTerm V).toPoly * 1,
      ({ coeff := c.untrop, monom := m } : TropTerm V).toPoly * 1), (1, 1)] =
      [(monomial m c, monomial m c), (1, 1)] := by
    simp [TropTerm.toPoly_def]
  exact h.trans h2

theorem mppcTraceBounded_treePolyLeSelf {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} (p : TropPoly V) {bCoeff bDeg : ℕ} (hb : 1 ≤ bCoeff)
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ ratBitSize q ≤ bCoeff)
    (hdeg : ∀ m ∈ p.support, ∀ v : V, (m v).size ≤ bDeg) :
    mppcTraceBounded bCoeff bDeg (treePolyLeSelf (useRes := useRes) (S := S) p).toList := by
  classical
  have hsum_mem : ∀ l : List (V →₀ ℕ), (∀ m ∈ l, m ∈ p.support) →
      ∀ d ∈ (l.map fun m => monomial m (p.coeff m)).sum.support,
        (∃ q : ℚ, (l.map fun m => monomial m (p.coeff m)).sum.coeff d = ofRat q ∧
          ratBitSize q ≤ bCoeff) ∧ ∀ v : V, (d v).size ≤ bDeg := by
    intro l hl d hd
    induction l with
    | nil => simp at hd
    | cons a ms ih =>
      simp only [List.map_cons, List.sum_cons] at hd ⊢
      have had : ∀ x ∈ (monomial a (p.coeff a) : TropPoly V).support, x = a := fun x hx =>
        Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hx)
      rw [trop_coeff_add]
      change (∃ q : ℚ, min ((monomial a (p.coeff a) : TropPoly V).coeff d) _ = ofRat q ∧
        ratBitSize q ≤ bCoeff) ∧ ∀ v : V, (d v).size ≤ bDeg
      rcases le_total ((monomial a (p.coeff a) : TropPoly V).coeff d)
          ((ms.map fun m => monomial m (p.coeff m)).sum.coeff d) with hle | hle
      · rw [min_eq_left hle]
        have hda : d ∈ (monomial a (p.coeff a) : TropPoly V).support := by
          rw [MvPolynomial.mem_support_iff]; intro h0
          rw [h0] at hle
          have h2 : (ms.map fun m => (monomial m (p.coeff m) : TropPoly V)).sum.coeff d = 0 :=
            le_antisymm (MinTropical.le_zero _) hle
          have hm := MvPolynomial.mem_support_iff.1 hd
          rw [trop_coeff_add, h0, h2, add_zero] at hm; exact hm rfl
        have rfl_da := had d hda; subst rfl_da
        simpa [MvPolynomial.coeff_monomial] using
          ⟨hp d (hl d List.mem_cons_self), hdeg d (hl d List.mem_cons_self)⟩
      · rw [min_eq_right hle]
        have hdms : d ∈ (ms.map fun m => monomial m (p.coeff m)).sum.support := by
          rw [MvPolynomial.mem_support_iff]; intro h0
          rw [h0] at hle
          have h1 : (monomial a (p.coeff a) : TropPoly V).coeff d = 0 :=
            le_antisymm (MinTropical.le_zero _) hle
          have hm := MvPolynomial.mem_support_iff.1 hd
          rw [trop_coeff_add, h1, h0, add_zero] at hm; exact hm rfl
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hdms
  have hlist : ∀ l : List (V →₀ ℕ), (∀ m ∈ l, m ∈ p.support) →
      mppcTraceBounded bCoeff bDeg
        (treeListTermsLeSelf (useRes := useRes) (S := S) p l).toList := by
    intro l hl
    induction l with
    | nil =>
      intro I hI
      have hnil : (treeListTermsLeSelf (useRes := useRes) (S := S) p []).toList = [(0, 0)] :=
        (congrArg (fun τ : TreeMPPC useRes S (0, 0) => τ.toList)
          (treeListTermsLeSelf_nil p)).trans (TreeMPPC.toList_weak 0)
      rw [hnil, List.mem_singleton] at hI
      subst hI
      exact ⟨fun m hm => by simp at hm, fun m hm => by simp at hm,
        fun m hm => by simp at hm, fun m hm => by simp at hm⟩
    | cons a ms ih =>
      have hcons : (treeListTermsLeSelf (useRes := useRes) (S := S) p (a :: ms)).toList =
          (((a :: ms).map fun m => monomial m (p.coeff m)).sum,
           ((a :: ms).map fun m => monomial m (p.coeff m)).sum) ::
          ((treeMonomialLeSelf (useRes := useRes) (S := S) (p.coeff a) a).toList ++
            (treeListTermsLeSelf (useRes := useRes) (S := S) p ms).toList) :=
        (congrArg (fun τ : TreeMPPC useRes S
            (monomial a (p.coeff a) + (ms.map fun m => monomial m (p.coeff m)).sum,
             monomial a (p.coeff a) + (ms.map fun m => monomial m (p.coeff m)).sum) =>
              τ.toList) (treeListTermsLeSelf_cons p a ms)).trans (TreeMPPC.toList_add _ _)
      rw [hcons]
      refine mppcTraceBounded_cons ?_ (mppcTraceBounded_append ?_ (ih fun x hx =>
        hl x (List.mem_cons_of_mem _ hx)))
      · have hsum_c : ∀ d ∈ ((a :: ms).map fun m => monomial m (p.coeff m)).sum.support,
            (∃ q : ℚ, ((a :: ms).map fun m => monomial m (p.coeff m)).sum.coeff d = ofRat q ∧
              ratBitSize q ≤ bCoeff) ∧ ∀ v : V, (d v).size ≤ bDeg :=
          fun d hd => hsum_mem (a :: ms) hl d hd
        exact ⟨fun m hm => (hsum_c m hm).1, fun m hm => (hsum_c m hm).1,
          fun m hm => (hsum_c m hm).2, fun m hm => (hsum_c m hm).2⟩
      · have hma : a ∈ p.support := hl a List.mem_cons_self
        have hca : ∀ m ∈ (monomial a (p.coeff a) : TropPoly V).support,
            (∃ q : ℚ, (monomial a (p.coeff a) : TropPoly V).coeff m = ofRat q ∧
              ratBitSize q ≤ bCoeff) ∧ ∀ v : V, (m v).size ≤ bDeg := by
          intro m hm
          have hma' : m = a := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
          subst hma'
          simpa [MvPolynomial.coeff_monomial] using ⟨hp m hma, hdeg m hma⟩
        intro I hI
        rw [treeMonomialLeSelf_toList] at hI
        rcases List.mem_cons.1 hI with rfl | hI
        · refine ⟨fun m hm => (hca m hm).1, fun m hm => (hca m hm).1,
            fun m hm => (hca m hm).2, fun m hm => (hca m hm).2⟩
        · rw [List.mem_singleton] at hI; subst hI
          refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by
              have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
              omega⟩,
            fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by
              have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
              omega⟩,
            fun m hm v => ?_, fun m hm v => ?_⟩ <;>
          · have hm0 : m = 0 := Finset.mem_singleton.1 (by
              rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
              exact MvPolynomial.support_monomial_subset hm)
            subst hm0; simp
  have hcast : (treePolyLeSelf (useRes := useRes) (S := S) p).toList =
      (treeListTermsLeSelf (useRes := useRes) (S := S) p p.support.toList).toList := by
    exact treePolyLeSelf_toList_eq p
  rw [hcast]
  exact hlist p.support.toList (fun m hm => Finset.mem_toList.1 hm)

theorem list_sum_coeffs_bound {V : Type*} (ps : List (TropPoly V)) {bCoeff bDeg : ℕ}
    (hps : ∀ p ∈ ps, (∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ ratBitSize q ≤ bCoeff) ∧
      (∀ m ∈ p.support, ∀ v : V, (m v).size ≤ bDeg)) :
    (∀ m ∈ ps.sum.support, ∃ q : ℚ, ps.sum.coeff m = ofRat q ∧ ratBitSize q ≤ bCoeff) ∧
    (∀ m ∈ ps.sum.support, ∀ v : V, (m v).size ≤ bDeg) := by
  classical
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.sum_cons]
    have hp := hps p List.mem_cons_self
    have hr := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [trop_coeff_add]
      change ∃ q : ℚ, min (p.coeff m) (rest.sum.coeff m) = ofRat q ∧ ratBitSize q ≤ bCoeff
      rcases le_total (p.coeff m) (rest.sum.coeff m) with hle | hle
      · rw [min_eq_left hle]
        have hmp : m ∈ p.support := by
          rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0] at hle
          have h2 : rest.sum.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
          have hms := MvPolynomial.mem_support_iff.1 hm
          rw [trop_coeff_add, h0, h2, add_zero] at hms; exact hms rfl
        exact hp.1 m hmp
      · rw [min_eq_right hle]
        have hmr : m ∈ rest.sum.support := by
          rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0] at hle
          have h1 : p.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
          have hms := MvPolynomial.mem_support_iff.1 hm
          rw [trop_coeff_add, h1, h0, add_zero] at hms; exact hms rfl
        exact hr.1 m hmr
    · intro m hm v
      rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hm1 | hm2
      · exact hp.2 m hm1 v
      · exact hr.2 m hm2 v

theorem affForm_negTropTerm_bounds {V : Type*} (f : AffForm V) {V0 B0 : ℕ}
    (hV : f.coeff.support.card ≤ V0) (hconst : ratBitSize f.const ≤ B0)
    (hcoeff : ∀ v : V, (f.coeff v).natAbs.size ≤ B0) :
    ratBitSize f.tropCoeff ≤ 2 * (B0 + V0.size + B0 + 2) + 1 ∧
    ∀ l : Literal V, (f.tropMonom l).size ≤ B0 := by
  have hpos_int : ∃ pSum : ℕ, f.posSum = (pSum : ℚ) ∧ pSum ≤ V0 * 2 ^ B0 := by
    refine ⟨∑ v ∈ f.coeff.support, posPart (f.coeff v), by simp [AffForm.posSum_def], ?_⟩
    calc ∑ v ∈ f.coeff.support, posPart (f.coeff v)
        ≤ ∑ _v ∈ f.coeff.support, 2 ^ B0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (posPart_add_negPart_le (f.coeff v)).1
          have h2 : (f.coeff v).natAbs < 2 ^ B0 :=
            (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hcoeff v))
          exact h1.trans h2.le
      _ = f.coeff.support.card * 2 ^ B0 := Finset.sum_const _
      _ ≤ V0 * 2 ^ B0 := Nat.mul_le_mul_right _ hV
  obtain ⟨pSum, hpSum_eq, hpSum_le⟩ := hpos_int
  have hpSum_nat_sz : pSum.size ≤ V0.size + B0 := by
    rw [Nat.size_le]
    have h1 : V0 < 2 ^ V0.size := Nat.lt_size_self V0
    calc pSum ≤ V0 * 2 ^ B0 := hpSum_le
      _ < 2 ^ V0.size * 2 ^ B0 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
      _ = 2 ^ (V0.size + B0) := (pow_add 2 _ _).symm
  have hpSum_sz : ratBitSize f.posSum ≤ V0.size + B0 + 1 := by
    rw [hpSum_eq]
    exact_mod_cast ratBitSize_int_le (pSum : ℤ) (by simp : (pSum : ℤ).natAbs ≤ pSum) |>.trans
      (by omega)
  have htc : ratBitSize f.tropCoeff ≤ 2 * (B0 + V0.size + B0 + 2) + 1 := by
    rw [AffForm.tropCoeff_def, sub_eq_add_neg]
    refine (ratBitSize_add_le (-f.const) (-f.posSum)).trans ?_
    rw [ratBitSize_neg, ratBitSize_neg]
    omega
  refine ⟨htc, fun ⟨v, b⟩ => ?_⟩
  cases b
  · rw [f.tropMonom_apply_false]
    exact (nat_size_mono (posPart_add_negPart_le (f.coeff v)).1).trans (hcoeff v)
  · rw [f.tropMonom_apply_true]
    exact (nat_size_mono (posPart_add_negPart_le (f.coeff v)).2).trans (hcoeff v)

private theorem list_countP_filter_partition {α : Type*} (p q : α → Bool) (xs : List α) :
    xs.countP q = (xs.filter p).countP q + (xs.filter fun x => !p x).countP q := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp [List.countP_cons] at ih ⊢ <;> omega

private theorem list_length_filter_partition {α : Type*} (p : α → Bool) (xs : List α) :
    xs.length = (xs.filter p).length + (xs.filter fun x => !p x).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases p x <;> simp [List.length_cons] at ih ⊢ <;> omega

private theorem clause_count_false_eq {V : Type*} [DecidableEq V] (c : Clause V) :
    c.countP (fun l => !l.2) = ((c.map Prod.fst).dedup.map fun v => c.count (v, false)).sum := by
  have h1 : ∀ (l : List V) (a : Clause V), (∀ x ∈ a, x.1 ∈ l) → l.Nodup →
      a.countP (fun x => !x.2) = (l.map fun v => a.count (v, false)).sum := by
    intro l a ha hnd
    induction l generalizing a with
    | nil =>
      cases a with
      | nil => simp
      | cons hd tl => exact absurd (ha hd List.mem_cons_self) (by simp)
    | cons w ws ih =>
      simp only [List.nodup_cons] at hnd
      have hsplit_p : a.countP (fun x => !x.2) =
          (a.filter fun x => decide (x.1 = w)).countP (fun x => !x.2) +
          (a.filter fun x => !decide (x.1 = w)).countP (fun x => !x.2) :=
        list_countP_filter_partition (fun x => decide (x.1 = w)) (fun x => !x.2) a
      have haw_eq : (a.filter fun x => decide (x.1 = w)).countP (fun x => !x.2) =
          a.count (w, false) := by
        clear ih ha hnd hsplit_p
        induction a with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨u, b⟩
          simp only [List.filter_cons, List.count_cons, beq_iff_eq]
          by_cases hu : u = w
          · cases b <;> simp [hu, ihx]
          · cases b <;> simp [hu, ihx]
      have hsub_r : ∀ x ∈ a.filter (fun x => !decide (x.1 = w)), x.1 ∈ ws := by
        intro x hx
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
        rcases List.mem_cons.1 (ha x hx.1) with heq | hws
        · exact absurd heq hx.2
        · exact hws
      have har_count : ∀ v ∈ ws,
          (a.filter fun x => !decide (x.1 = w)).count (v, false) = a.count (v, false) := by
        intro v hv
        have hvw : v ≠ w := fun heq => hnd.1 (heq ▸ hv)
        clear ih ha hnd hsub_r hsplit_p haw_eq
        induction a with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons]
          by_cases hx : x.1 = w
          · have hne : x ≠ (v, false) := fun heq => hvw (by rw [← hx, heq])
            simp [hx, hne, ihx]
          · simp [hx, List.count_cons, ihx]
      rw [hsplit_p, haw_eq, ih (a.filter fun x => !decide (x.1 = w)) hsub_r hnd.2]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      exact congrArg List.sum (List.map_congr_left har_count)
  exact h1 (c.map Prod.fst).dedup c
    (fun x hx => List.mem_dedup.2 (List.mem_map.2 ⟨x, hx, rfl⟩)) (List.nodup_dedup _)

private noncomputable def clauseMinPairs {V : Type*} [DecidableEq V] (c : Clause V) :
    List (V × ℕ) :=
  (c.map Prod.fst).dedup.map fun v => (v, min (c.count (v, true)) (c.count (v, false)))

private theorem clauseMinPairs_nodup {V : Type*} [DecidableEq V] (c : Clause V) :
    ((clauseMinPairs c).map Prod.fst).Nodup := by
  simp [clauseMinPairs, Function.comp_def, List.nodup_dedup]

private theorem clause_count_le_length {V : Type*} [DecidableEq V] (c : Clause V) (l : Literal V) :
    c.count l ≤ c.length := by
  induction c with
  | nil => simp
  | cons a rest ih =>
    rw [List.count_cons, List.length_cons]
    split_ifs <;> omega

private theorem list_sum_count_literal {V : Type*} [DecidableEq V] (c : Clause V) (v : V) :
    ((c.map fun l => Finsupp.single l.negate 1).sum : Literal V →₀ ℕ) (v, true) =
      c.count (v, false) ∧
    ((c.map fun l => Finsupp.single l.negate 1).sum : Literal V →₀ ℕ) (v, false) =
      c.count (v, true) := by
  classical
  induction c with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨w, b⟩
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply,
      List.count_cons, beq_iff_eq]
    have h1 := ih.1
    have h2 := ih.2
    dsimp only [Std.Sat.Literal.negate] at h1 h2 ⊢
    rw [h1, h2]
    constructor <;> by_cases hw : w = v <;> cases b <;> simp [hw] <;> omega

private theorem clauseToAff_coeff_eq {V : Type*} [DecidableEq V] (c : Clause V) (v : V) :
    (clauseToAff c).coeff v = (c.count (v, true) : ℤ) - (c.count (v, false) : ℤ) := by
  classical
  induction c with
  | nil => simp [clauseToAff_def]
  | cons a rest ih =>
    rcases a with ⟨w, b⟩
    change (litAff (w, b)).coeff v + (clauseToAff rest).coeff v = _
    rw [ih]
    simp only [litAff_def, List.count_cons, beq_iff_eq]
    by_cases hw : w = v <;> cases b <;> simp [hw] <;> omega

private theorem clauseToAff_const_eq {V : Type*} (c : Clause V) :
    (clauseToAff c).const = -1 + ((c.countP fun l => !l.2 : ℕ) : ℚ) := by
  induction c with
  | nil => simp [clauseToAff_def]
  | cons a rest ih =>
    rcases a with ⟨w, b⟩
    change (litAff (w, b)).const + (clauseToAff rest).const = _
    rw [ih]
    simp only [litAff_def, List.countP_cons]
    cases b <;> simp

private theorem clause_length_eq_sum_counts {V : Type*} [DecidableEq V] (c : Clause V) :
    c.length = ((c.map Prod.fst).dedup.map fun v => c.count (v, true) +
      c.count (v, false)).sum := by
  have h1 : ∀ (l : List V) (a : Clause V), (∀ x ∈ a, x.1 ∈ l) → l.Nodup →
      a.length = (l.map fun v => a.count (v, true) + a.count (v, false)).sum := by
    intro l a ha hnd
    induction l generalizing a with
    | nil =>
      cases a with
      | nil => simp
      | cons hd tl => exact absurd (ha hd List.mem_cons_self) (by simp)
    | cons w ws ih =>
      simp only [List.nodup_cons] at hnd
      have hlen : a.length =
          (a.filter fun x => decide (x.1 = w)).length +
          (a.filter fun x => !decide (x.1 = w)).length :=
        list_length_filter_partition (fun x => decide (x.1 = w)) a
      have haw_len : (a.filter fun x => decide (x.1 = w)).length =
          a.count (w, true) + a.count (w, false) := by
        clear ih ha hnd hlen
        induction a with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨u, b⟩
          simp only [List.filter_cons, List.count_cons, beq_iff_eq]
          by_cases hu : u = w <;> cases b <;> simp [hu, ihx] <;> omega
      have hsub_r : ∀ x ∈ a.filter (fun x => !decide (x.1 = w)), x.1 ∈ ws := by
        intro x hx
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
        rcases List.mem_cons.1 (ha x hx.1) with heq | hws
        · exact absurd heq hx.2
        · exact hws
      have har_count : ∀ v ∈ ws,
          (a.filter fun x => !decide (x.1 = w)).count (v, true) +
            (a.filter fun x => !decide (x.1 = w)).count (v, false) =
          a.count (v, true) + a.count (v, false) := by
        intro v hv
        have hvw : v ≠ w := fun heq => hnd.1 (heq ▸ hv)
        clear ih ha hnd hsub_r hlen haw_len
        have hc : ∀ b : Bool,
            (a.filter fun x => !decide (x.1 = w)).count (v, b) = a.count (v, b) := by
          intro b
          induction a with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.filter_cons]
            by_cases hx : x.1 = w
            · have hne : x ≠ (v, b) := fun heq => hvw (by rw [← hx, heq])
              simp [hx, hne, ihx]
            · simp [hx, List.count_cons, ihx]
        rw [hc true, hc false]
      rw [hlen, haw_len, ih (a.filter fun x => !decide (x.1 = w)) hsub_r hnd.2]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      exact congrArg List.sum (List.map_congr_left har_count)
  exact h1 (c.map Prod.fst).dedup c
    (fun x hx => List.mem_dedup.2 (List.mem_map.2 ⟨x, hx, rfl⟩)) (List.nodup_dedup _)

private theorem init_unit_cancel_eq {V : Type*} [DecidableEq V] (c : Clause V) :
    TropTerm.ofRatMonom (1 - (c.length : ℚ)) (c.map fun l => Finsupp.single l.negate 1).sum =
      (clauseToAff c).negTropTerm.mul (dualUnitProd (clauseMinPairs c)) := by
  let vList := (c.map Prod.fst).dedup
  have hnd : vList.Nodup := List.nodup_dedup _
  have hfind : ∀ v : V, (clauseMinPairs c).find? (fun p => decide (p.1 = v)) =
      if v ∈ vList then some (v, min (c.count (v, true)) (c.count (v, false))) else none := by
    intro v
    have hfind_v : ∀ l : List V, l.find? (fun x => decide (x = v)) =
        if v ∈ l then some v else none := by
      intro l
      induction l with
      | nil => simp
      | cons w ws ih =>
        simp only [List.find?_cons]
        by_cases hwv : w = v
        · simp [hwv]
        · simp [hwv, Ne.symm hwv, ih]
    dsimp only [clauseMinPairs]
    rw [List.find?_map]
    change Option.map (fun v => (v, min (c.count (v, true)) (c.count (v, false))))
        (vList.find? (fun x => decide (x = v))) = _
    rw [hfind_v vList]
    split_ifs <;> rfl
  ext
  · simp only [TropTerm.ofRatMonom_def, TropTerm.mul_def, AffForm.negTropTerm_def,
    mem_dualUnitProd_coeff,
      AffForm.tropCoeff_def]
    have hpSum : (clauseToAff c).posSum =
        ((vList.map fun v => c.count (v, true) -
          min (c.count (v, true)) (c.count (v, false))).sum : ℚ) := by
      rw [AffForm.posSum_def]
      have hsupp : (clauseToAff c).coeff.support ⊆ vList.toFinset := by
        intro v hv
        rw [List.mem_toFinset]
        by_contra hnv
        have hct : c.count (v, true) = 0 := List.count_eq_zero.2 fun hmem =>
          hnv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, true), hmem, rfl⟩))
        have hcf : c.count (v, false) = 0 := List.count_eq_zero.2 fun hmem =>
          hnv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, false), hmem, rfl⟩))
        rw [Finsupp.mem_support_iff, clauseToAff_coeff_eq, hct, hcf] at hv
        exact hv (by simp)
      rw [Finset.sum_subset hsupp (fun v _ hv => by
        simp [Finsupp.notMem_support_iff.1 hv, posPart_zero])]
      rw [← List.sum_toFinset _ hnd]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [clauseToAff_coeff_eq, posPart_nat_sub_eq]
    have hconst : (clauseToAff c).const =
        -1 + ((vList.map fun v => c.count (v, false)).sum : ℚ) := by
      rw [clauseToAff_const_eq, clause_count_false_eq]
    have hmin_sum : ((clauseMinPairs c).map Prod.snd).sum =
        (vList.map fun v => min (c.count (v, true)) (c.count (v, false))).sum := by
      simp only [clauseMinPairs, List.map_map, Function.comp_def]; rfl
    have hnat : (vList.map fun v => c.count (v, true) -
      min (c.count (v, true)) (c.count (v, false))).sum +
        (vList.map fun v => c.count (v, false)).sum +
        (vList.map fun v => min (c.count (v, true)) (c.count (v, false))).sum =
        c.length := by
      have hlen : c.length =
          (vList.map fun v => c.count (v, true) + c.count (v, false)).sum :=
        clause_length_eq_sum_counts c
      rw [hlen]
      clear hnd hfind hpSum hconst hmin_sum hlen
      induction vList with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        have hle1 : min (c.count (w, true)) (c.count (w, false)) ≤ c.count (w, true) :=
          min_le_left _ _
        omega
    have hnatq : (((vList.map fun v => c.count (v, true) -
          min (c.count (v, true)) (c.count (v, false))).sum : ℕ) : ℚ) +
        ((vList.map fun v => c.count (v, false)).sum : ℚ) +
        ((vList.map fun v => min (c.count (v, true)) (c.count (v, false))).sum : ℚ) =
        (c.length : ℚ) := by
      exact_mod_cast hnat
    have hmin_q : (((((clauseMinPairs c).map Prod.snd).sum : ℕ) : ℤ) : ℚ) =
        ((vList.map fun v => min (c.count (v, true)) (c.count (v, false))).sum : ℚ) := by
      rw [Int.cast_natCast, hmin_sum]
    rw [hpSum, hconst, ← WithTop.coe_add]
    congr 1
    rw [Int.cast_neg, Int.cast_natCast, hmin_sum]
    linarith [hnatq]
  · rename_i l
    rcases l with ⟨v, b⟩
    simp only [TropTerm.ofRatMonom_def, TropTerm.mul_def, AffForm.negTropTerm_def,
      Finsupp.add_apply,
      mem_dualUnitProd_monom _ (clauseMinPairs_nodup c) v b, hfind v]
    by_cases hv : v ∈ vList
    · simp only [hv, ↓reduceIte]
      cases b
      · rw [(list_sum_count_literal c v).2, AffForm.tropMonom_apply_false, clauseToAff_coeff_eq,
          posPart_nat_sub_eq, Nat.sub_add_cancel (min_le_left _ _)]
      · rw [(list_sum_count_literal c v).1, AffForm.tropMonom_apply_true, clauseToAff_coeff_eq,
          negPart_nat_sub_eq, Nat.sub_add_cancel (min_le_right _ _)]
    · have hct : c.count (v, true) = 0 := List.count_eq_zero.2 fun hmem =>
        hv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, true), hmem, rfl⟩))
      have hcf : c.count (v, false) = 0 := List.count_eq_zero.2 fun hmem =>
        hv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, false), hmem, rfl⟩))
      simp only [hv, ↓reduceIte, add_zero]
      cases b
      · rw [(list_sum_count_literal c v).2, AffForm.tropMonom_apply_false, clauseToAff_coeff_eq,
          hct, hcf]
        simp [posPart_zero]
      · rw [(list_sum_count_literal c v).1, AffForm.tropMonom_apply_true, clauseToAff_coeff_eq,
          hct, hcf]
        simp [negPart_zero]

private noncomputable def initProdPref {V : Type*} :
    Clause V → TropPoly (Literal V) × List (TropIneq (Literal V))
  | [] => (1, [(1, 1)])
  | l :: rest =>
    let r := initProdPref rest
    let p := r.1
    let c := (rest.length : ℚ)
    let f := X l * X l.negate
    let ax : TropIneq (Literal V) := (f, C (ofRat 1))
    let m1 : TropIneq (Literal V) := (f * p, f * C (ofRat c))
    let m2 : TropIneq (Literal V) := (f * C (ofRat c), C (ofRat 1) * C (ofRat c))
    let tr : TropIneq (Literal V) := (f * p, C (ofRat ((rest.length + 1 : ℕ) : ℚ)))
    (f * p, tr :: m2 :: m1 :: ax :: r.2)

private noncomputable def clausePairTerm {V : Type*} (c : Clause V) : TropTerm (Literal V) :=
  ⟨0, (c.map fun l => Finsupp.single l 1 + Finsupp.single l.negate 1).sum⟩

private theorem clausePairTerm_toPoly {V : Type*} (c : Clause V) :
    (clausePairTerm c).toPoly = (c.map fun l => X l * X l.negate).prod := by
  induction c with
  | nil => simp [clausePairTerm, TropTerm.toPoly_def]
  | cons l rest ih =>
    simp only [clausePairTerm, List.map_cons, List.sum_cons, List.prod_cons, ← ih]
    have hmul : (X l * X l.negate : TropPoly (Literal V)) =
        (⟨0, Finsupp.single l 1 + Finsupp.single l.negate 1⟩ : TropTerm (Literal V)).toPoly := by
      simp [TropTerm.toPoly_def, MvPolynomial.X, monomial_mul_monomial, mul_one]
    rw [hmul, ← TropTerm.toPoly_mul]
    congr 1
    ext <;> simp [TropTerm.mul_def, add_zero]

private theorem sum_neg_add_sum_pos {V : Type*} (c : Clause V) :
    (c.map fun l => Finsupp.single l.negate 1).sum +
      (c.map fun l => Finsupp.single l 1).sum = (clausePairTerm c).monom := by
  induction c with
  | nil => simp [clausePairTerm]
  | cons l rest ihc =>
    simp only [List.map_cons, List.sum_cons, clausePairTerm] at ihc ⊢
    calc (Finsupp.single l.negate 1 + (rest.map fun u => Finsupp.single u.negate 1).sum) +
          (Finsupp.single l 1 + (rest.map fun u => Finsupp.single u 1).sum)
        = ((rest.map fun u => Finsupp.single u.negate 1).sum +
            (rest.map fun u => Finsupp.single u 1).sum) +
          (Finsupp.single l 1 + Finsupp.single l.negate 1) := by abel
      _ = (rest.map fun u => Finsupp.single u 1 + Finsupp.single u.negate 1).sum +
          (Finsupp.single l 1 + Finsupp.single l.negate 1) := by rw [ihc]
      _ = (Finsupp.single l 1 + Finsupp.single l.negate 1) +
          (rest.map fun u => Finsupp.single u 1 + Finsupp.single u.negate 1).sum := add_comm _ _

private theorem clausePairTerm_monom_le {V : Type*} (c : Clause V) (u : Literal V) :
    (clausePairTerm c).monom u ≤ c.length := by
  classical
  induction c with
  | nil => simp [clausePairTerm]
  | cons l rest ih =>
    simp only [clausePairTerm, List.map_cons, List.sum_cons, Finsupp.add_apply,
      Finsupp.single_apply, List.length_cons] at ih ⊢
    have hne : l ≠ l.negate := by
      intro h
      have h2 := congrArg Prod.snd h
      simp [Std.Sat.Literal.negate] at h2
    have h1 : (if l = u then 1 else 0) + (if l.negate = u then 1 else 0) ≤ 1 := by
      by_cases hu : l = u
      · subst hu; simp [hne.symm]
      · simp [hu]; split_ifs <;> omega
    omega

theorem term_pair_mppcTraceBounded {V : Type*} {t₁ t₂ : TropTerm V} {V0 bC bD : ℕ}
    (hb : V0.size + 1 ≤ bC) (hd : V0.size ≤ bD)
    (hz₁ : ∃ z : ℤ, t₁.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ V0)
    (hz₂ : ∃ z : ℤ, t₂.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ V0)
    (hm₁ : ∀ v : V, t₁.monom v ≤ V0) (hm₂ : ∀ v : V, t₂.monom v ≤ V0) :
    (∀ m ∈ t₁.toPoly.support, ∃ q : ℚ, t₁.toPoly.coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
    (∀ m ∈ t₂.toPoly.support, ∃ q : ℚ, t₂.toPoly.coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
    (∀ m ∈ t₁.toPoly.support, ∀ v : V, (m v).size ≤ bD) ∧
    (∀ m ∈ t₂.toPoly.support, ∀ v : V, (m v).size ≤ bD) := by
  classical
  have h1 : ∀ (t : TropTerm V) (z : ℤ), t.coeff = ((z : ℚ) : WithTop ℚ) → z.natAbs ≤ V0 →
      (∀ v : V, t.monom v ≤ V0) →
      (∀ m ∈ t.toPoly.support, ∃ q : ℚ, t.toPoly.coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
      (∀ m ∈ t.toPoly.support, ∀ v : V, (m v).size ≤ bD) := by
    intro t z hz hzn hm
    refine ⟨fun m hm_s => ?_, fun m hm_s v => ?_⟩
    · rw [TropTerm.toPoly_def] at hm_s ⊢
      have hmt : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm_s)
      subst hmt
      refine ⟨(z : ℚ), ?_, (ratBitSize_int_le z hzn).trans hb⟩
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hz]
      rfl
    · rw [TropTerm.toPoly_def] at hm_s
      have hmt : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm_s)
      subst hmt
      exact (nat_size_mono (hm v)).trans hd
  obtain ⟨z₁, hz₁', hn₁⟩ := hz₁
  obtain ⟨z₂, hz₂', hn₂⟩ := hz₂
  exact ⟨(h1 t₁ z₁ hz₁' hn₁ hm₁).1, (h1 t₂ z₂ hz₂' hn₂ hm₂).1,
    (h1 t₁ z₁ hz₁' hn₁ hm₁).2, (h1 t₂ z₂ hz₂' hn₂ hm₂).2⟩

private theorem initProdPref_spec {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) {ls : List (TropIneq (Literal V))}
    (hls : IsMPPCProof useRes S ls) (c : Clause V) {V0 : ℕ} (hV : c.length ≤ V0) :
    IsMPPCProof useRes S ((initProdPref c).2 ++ ls) ∧
    (initProdPref c).1 = (c.map fun l => X l * X l.negate).prod ∧
    ((c.map fun l => X l * X l.negate).prod, C (ofRat (c.length : ℚ))) ∈
      (initProdPref c).2 ++ ls ∧
    (initProdPref c).2.length ≤ 4 * c.length + 1 ∧
    mppcTraceBounded (V0.size + 1) (V0.size + 2) (initProdPref c).2 := by
  induction c with
  | nil =>
    refine ⟨hls.zero_le_zero, by simp [initProdPref], ?_, by simp [initProdPref], ?_⟩
    · left
    · intro I hI
      simp only [initProdPref, List.mem_singleton] at hI
      subst hI
      refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by simp [ratBitSize_def]⟩,
        fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by simp [ratBitSize_def]⟩,
        fun m hm v => ?_, fun m hm v => ?_⟩ <;>
      · have hm0 : m = 0 := Finset.mem_singleton.1 (by
          rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
          exact MvPolynomial.support_monomial_subset hm)
        subst hm0; simp
  | cons l rest ih =>
    have hV_rest : rest.length ≤ V0 := by simp only [List.length_cons] at hV; omega
    obtain ⟨ih_prf, ih_eq, ih_mem, ih_len, ih_bd⟩ := ih hV_rest
    dsimp only [initProdPref]
    rw [ih_eq]
    let f : TropPoly (Literal V) := X l * X l.negate
    let p : TropPoly (Literal V) := (rest.map fun u => X u * X u.negate).prod
    let tf : TropTerm (Literal V) := (TropTerm.var l).mul (TropTerm.var l.negate)
    let tc : TropTerm (Literal V) := TropTerm.const (rest.length : ℚ)
    have htf : tf.toPoly = f := by simp [tf, f, TropTerm.toPoly_mul, TropTerm.toPoly_var]
    have htc : tc.toPoly = C (ofRat (rest.length : ℚ)) := by
      simp [tc, TropTerm.toPoly_const, ofRat_def]
    have hc1 : C (ofRat 1) * C (ofRat (rest.length : ℚ)) =
        (C (ofRat ((rest.length + 1 : ℕ) : ℚ)) : TropPoly (Literal V)) := by
      rw [← C_mul, ← ofRat_add]
      congr 2; push_cast; ring
    have h1 : IsMPPCProof useRes S ((f, C (ofRat 1)) :: ((initProdPref rest).2 ++ ls)) :=
      ih_prf.ax (hbool (mem_bool01Axioms_mul_le l))
    have h2 : IsMPPCProof useRes S ((f * p, f * C (ofRat (rest.length : ℚ))) ::
        (f, C (ofRat 1)) :: ((initProdPref rest).2 ++ ls)) := by
      have h2' := h1.mulTerm tf (List.mem_cons_of_mem _ ih_mem)
      rw [htf] at h2'
      exact h2'
    have h3 : IsMPPCProof useRes S ((f * C (ofRat (rest.length : ℚ)),
        C (ofRat 1) * C (ofRat (rest.length : ℚ))) ::
        (f * p, f * C (ofRat (rest.length : ℚ))) ::
        (f, C (ofRat 1)) :: ((initProdPref rest).2 ++ ls)) := by
      have h3' := h2.mulTerm tc (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [htc, mul_comm (C (ofRat (rest.length : ℚ))) f,
        mul_comm (C (ofRat (rest.length : ℚ))) (C (ofRat 1))] at h3'
      exact h3'
    have h4 : IsMPPCProof useRes S ((f * p, C (ofRat ((rest.length + 1 : ℕ) : ℚ))) ::
        (f * C (ofRat (rest.length : ℚ)), C (ofRat 1) * C (ofRat (rest.length : ℚ))) ::
        (f * p, f * C (ofRat (rest.length : ℚ))) ::
        (f, C (ofRat 1)) :: ((initProdPref rest).2 ++ ls)) := by
      rw [← hc1]
      exact h3.trans (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have htf_m : ∀ u : Literal V, tf.monom u ≤ 1 := by
      classical
      intro u
      simp only [tf, TropTerm.mul_def, TropTerm.var_def, Finsupp.add_apply, Finsupp.single_apply]
      have hne : l ≠ l.negate := fun h => by
        have h2 := congrArg Prod.snd h; simp [Std.Sat.Literal.negate] at h2
      by_cases hu : l = u
      · subst hu; simp [hne.symm]
      · simp [hu]; split_ifs <;> omega
    have hfp_term : f * p = (clausePairTerm (l :: rest)).toPoly := by
      rw [clausePairTerm_toPoly, List.map_cons, List.prod_cons]
    have hfc_term : f * C (ofRat (rest.length : ℚ)) = (tf.mul tc).toPoly := by
      rw [TropTerm.toPoly_mul, htf, htc]
    have h_m2_rhs : C (ofRat 1) * C (ofRat (rest.length : ℚ)) =
        (TropTerm.const ((rest.length + 1 : ℕ) : ℚ) : TropTerm (Literal V)).toPoly := by
      rw [hc1, TropTerm.toPoly_const]; rfl
    have htr_rhs : C (ofRat ((rest.length + 1 : ℕ) : ℚ)) =
        (TropTerm.const ((rest.length + 1 : ℕ) : ℚ) : TropTerm (Literal V)).toPoly := by
      rw [TropTerm.toPoly_const]; rfl
    have hax_rhs : (C (ofRat 1) : TropPoly (Literal V)) =
        (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly := by
      rw [TropTerm.toPoly_const]; rfl
    have hV_pos : 1 ≤ V0 := by simp only [List.length_cons] at hV; omega
    refine ⟨h4, by simp [List.map_cons, List.prod_cons], ?_, by simp; omega, ?_⟩
    · left
    · intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · rw [hfp_term, htr_rhs]
        exact term_pair_mppcTraceBounded le_rfl (by omega)
          ⟨0, rfl, by simp⟩
          ⟨(rest.length : ℤ) + 1, by push_cast; rfl, by
            simp only [List.length_cons] at hV; omega⟩
          (fun u => (clausePairTerm_monom_le (l :: rest) u).trans hV)
          (fun _ => by simp [TropTerm.const_def])
      · rcases List.mem_cons.1 hI with rfl | hI
        · rw [hfc_term, h_m2_rhs]
          exact term_pair_mppcTraceBounded le_rfl (by omega)
            ⟨(rest.length : ℤ), by simp [tf, tc, TropTerm.mul_def, TropTerm.var_def,
              TropTerm.const_def],
              by simp only [Int.natAbs_natCast]; omega⟩
            ⟨(rest.length : ℤ) + 1, by push_cast; rfl, by
              simp only [List.length_cons] at hV; omega⟩
            (fun u => (htf_m u).trans hV_pos) (fun _ => by simp [TropTerm.const_def])
        · rcases List.mem_cons.1 hI with rfl | hI
          · rw [hfp_term, hfc_term]
            exact term_pair_mppcTraceBounded le_rfl (by omega)
              ⟨0, rfl, by simp⟩
              ⟨(rest.length : ℤ), by simp [tf, tc, TropTerm.mul_def, TropTerm.var_def,
                TropTerm.const_def],
                by simp only [Int.natAbs_natCast]; omega⟩
              (fun u => (clausePairTerm_monom_le (l :: rest) u).trans hV)
              (fun u => by simp only [tf, tc, TropTerm.mul_def, TropTerm.const_def,
                Finsupp.add_apply,
                add_zero]; exact (htf_m u).trans hV_pos)
          · rcases List.mem_cons.1 hI with rfl | hI
            · have heq : (f, (C (ofRat 1) : TropPoly (Literal V))) =
                  (tf.toPoly, (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly) :=
                Prod.ext htf.symm hax_rhs
              dsimp only [f] at heq
              rw [heq]
              exact term_pair_mppcTraceBounded le_rfl (by omega)
                ⟨0, by simp [tf, TropTerm.mul_def, TropTerm.var_def], by simp⟩
                ⟨1, rfl, by simpa using hV_pos⟩
                (fun u => (htf_m u).trans hV_pos) (fun _ => by simp [TropTerm.const_def])
            · exact ih_bd I hI

theorem exists_init_derivation {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    {φ : CNF V} (hcnf : cnfToI φ ⊆ S)
    {ls : List (TropIneq (Literal V))} (hls : IsMPPCProof useRes S ls)
    {c : Clause V} (hc : c ∈ φ) {V0 B0 : ℕ} (hV : c.length ≤ V0) (hV0 : 1 ≤ V0)
    (hB0 : V0.size + 4 ≤ B0) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof useRes S (pref ++ ls) ∧
      ((clauseToAff c).negTropTerm.toPoly, 1) ∈ pref ++ ls ∧
      pref.length ≤ V0 * (4 * V0.size + 10) + 12 ∧
      mppcTraceBounded (4 * B0 + 10) (4 * B0 + 10) pref := by
  classical
  let negSum : Literal V →₀ ℕ := (c.map fun l => Finsupp.single l.negate 1).sum
  let tMult : TropTerm (Literal V) := TropTerm.ofRatMonom (-(c.length : ℚ)) negSum
  let U1 : TropTerm (Literal V) := TropTerm.ofRatMonom (1 - (c.length : ℚ)) negSum
  obtain ⟨hprf0, _, hmem0, hlen0, hbd0⟩ := initProdPref_spec hbool hls c hV
  let axLine : TropIneq (Literal V) := clauseToI c
  let mulLine : TropIneq (Literal V) := (tMult.toPoly * axLine.1, tMult.toPoly * axLine.2)
  let tNegLen : TropTerm (Literal V) := TropTerm.const (-(c.length : ℚ) : ℚ)
  let cMulLine : TropIneq (Literal V) :=
    (tNegLen.toPoly * (c.map fun l => X l * X l.negate).prod,
     tNegLen.toPoly * C (ofRat (c.length : ℚ)))
  let u1Line : TropIneq (Literal V) := (U1.toPoly, 1)
  have h1 : IsMPPCProof useRes S (axLine :: ((initProdPref c).2 ++ ls)) :=
    hprf0.ax (hcnf ⟨c, hc, rfl⟩)
  have h2 : IsMPPCProof useRes S (mulLine :: axLine :: ((initProdPref c).2 ++ ls)) :=
    h1.mulTerm tMult List.mem_cons_self
  have hmem_prod : ((c.map fun l => X l * X l.negate).prod, C (ofRat (c.length : ℚ))) ∈
      mulLine :: axLine :: ((initProdPref c).2 ++ ls) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem0)
  have h3 : IsMPPCProof useRes S (cMulLine :: mulLine :: axLine :: ((initProdPref c).2 ++ ls)) :=
    h2.mulTerm tNegLen hmem_prod
  have h_prod_pos : ∀ cs : Clause V,
      ((cs.map fun l => X l : List (TropPoly (Literal V))).prod) =
      (⟨0, (cs.map fun l => Finsupp.single l 1).sum⟩ : TropTerm (Literal V)).toPoly := by
    intro cs
    induction cs with
    | nil => simp [TropTerm.toPoly_def]
    | cons a rest iha =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, iha]
      rw [← TropTerm.toPoly_var, ← TropTerm.toPoly_mul]
      congr 1; ext <;> simp [TropTerm.var_def, TropTerm.mul_def]
  have hmul_lhs : mulLine.1 = U1.toPoly := by
    simp only [mulLine, axLine, clauseToI_def]
    have hC1 : (C (ofRat (1 : ℚ)) : TropPoly (Literal V)) = (TropTerm.const (1 : ℚ)).toPoly := by
      rw [TropTerm.toPoly_const]; rfl
    rw [hC1, ← TropTerm.toPoly_mul]
    congr 1
    ext
    · simp only [tMult, U1, TropTerm.mul_def, TropTerm.ofRatMonom_def, TropTerm.const_def,
      ← WithTop.coe_add]
      exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by ring)
    · simp [tMult, U1, TropTerm.mul_def, TropTerm.ofRatMonom_def, TropTerm.const_def]
  have hmul_rhs : mulLine.2 = cMulLine.1 := by
    simp only [mulLine, cMulLine, axLine, clauseToI_def]
    rw [← clausePairTerm_toPoly, h_prod_pos, ← TropTerm.toPoly_mul, ← TropTerm.toPoly_mul]
    congr 1
    ext
    · simp only [tMult, tNegLen, TropTerm.mul_def, TropTerm.ofRatMonom_def, TropTerm.const_def,
        clausePairTerm, add_zero]
    · simp only [tMult, tNegLen, TropTerm.mul_def, TropTerm.ofRatMonom_def, TropTerm.const_def,
        negSum, zero_add]
      exact congrArg (fun m : Literal V →₀ ℕ => m _) (sum_neg_add_sum_pos c)
  have hcmul_rhs : cMulLine.2 = 1 := by
    simp only [cMulLine]
    have hC : (C (ofRat (c.length : ℚ)) : TropPoly (Literal V)) =
        (TropTerm.const (c.length : ℚ)).toPoly := by
      rw [TropTerm.toPoly_const]; rfl
    rw [hC, ← TropTerm.toPoly_mul]
    have heq : tNegLen.mul (TropTerm.const (c.length : ℚ)) = TropTerm.const 0 := by
      ext
      · simp only [tNegLen, TropTerm.mul_def, TropTerm.const_def]
        exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by ring)
      · simp [tNegLen, TropTerm.mul_def, TropTerm.const_def]
    rw [heq, TropTerm.toPoly_const_zero]
  let prefMid : List (TropIneq (Literal V)) :=
    u1Line :: cMulLine :: mulLine :: axLine :: (initProdPref c).2
  have h4 : IsMPPCProof useRes S (prefMid ++ ls) := by
    have hm1 : (U1.toPoly, mulLine.2) ∈
        cMulLine :: mulLine :: axLine :: ((initProdPref c).2 ++ ls) := by
      rw [← hmul_lhs]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hm2 : (mulLine.2, (1 : TropPoly (Literal V))) ∈
        cMulLine :: mulLine :: axLine :: ((initProdPref c).2 ++ ls) := by
      rw [hmul_rhs, ← hcmul_rhs]
      exact List.mem_cons_self
    simpa [prefMid, u1Line, List.cons_append] using h3.trans hm1 hm2
  have hxs_K : ∀ p ∈ clauseMinPairs c, p.2 ≤ V0 := by
    intro ⟨w, k⟩ hp
    simp only [clauseMinPairs, List.mem_map] at hp
    obtain ⟨w', _, hweq⟩ := hp
    have hkw : k = min (c.count (w', true)) (c.count (w', false)) := by
      simpa using congrArg Prod.snd hweq.symm
    rw [hkw]
    exact (min_le_left _ _).trans ((clause_count_le_length c (w', true)).trans hV)
  obtain ⟨pref_du, hprf_du, hmem_du, hlen_du, hc1_du, hc2_du, hm1_du, hm2_du⟩ :=
    exists_dualUnitProd_derivation hbool h4 (clauseMinPairs c) (B := V0.size) hxs_K le_rfl
  let f : AffForm V := clauseToAff c
  let duMulLine : TropIneq (Literal V) :=
    (f.negTropTerm.toPoly * 1,
     f.negTropTerm.toPoly * (dualUnitProd (clauseMinPairs c)).toPoly)
  let finalLine : TropIneq (Literal V) := (f.negTropTerm.toPoly, 1)
  have h5 : IsMPPCProof useRes S (duMulLine :: (pref_du ++ prefMid ++ ls)) := by
    rw [List.append_assoc]
    exact hprf_du.mulTerm f.negTropTerm hmem_du
  have hdu_rhs : duMulLine.2 = U1.toPoly := by
    simp only [duMulLine]
    rw [← TropTerm.toPoly_mul, ← init_unit_cancel_eq c]
  have h6 : IsMPPCProof useRes S (finalLine :: duMulLine :: (pref_du ++ prefMid ++ ls)) := by
    have hm1 : (f.negTropTerm.toPoly, U1.toPoly) ∈
        duMulLine :: (pref_du ++ prefMid ++ ls) := by
      have heq : (f.negTropTerm.toPoly, U1.toPoly) = duMulLine :=
        Prod.ext (mul_one _).symm hdu_rhs.symm
      rw [heq]; exact List.mem_cons_self
    have hm2 : (U1.toPoly, (1 : TropPoly (Literal V))) ∈
        duMulLine :: (pref_du ++ prefMid ++ ls) := by
      refine List.mem_cons_of_mem _ ?_
      rw [List.append_assoc]
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      simp only [prefMid, u1Line]
      exact List.mem_cons_self
    exact h5.trans hm1 hm2
  let pref := finalLine :: duMulLine :: pref_du ++ prefMid
  have hpref_assoc : pref ++ ls = finalLine :: duMulLine :: (pref_du ++ prefMid ++ ls) := by
    simp [pref, List.append_assoc]
  have hmin_len : (clauseMinPairs c).length ≤ V0 := by
    calc (clauseMinPairs c).length = (c.map Prod.fst).dedup.length := by simp [clauseMinPairs]
      _ ≤ (c.map Prod.fst).length := List.Sublist.length_le (List.dedup_sublist _)
      _ = c.length := by simp
      _ ≤ V0 := hV
  have hf_m : ∀ u : Literal V, f.negTropTerm.monom u ≤ V0 := by
    intro ⟨w, b⟩
    simp only [f, AffForm.negTropTerm_def, TropTerm.ofRatMonom_def]
    cases b
    · rw [AffForm.tropMonom_apply_false, clauseToAff_coeff_eq, posPart_nat_sub_eq]
      exact (Nat.sub_le _ _).trans ((clause_count_le_length c (w, true)).trans hV)
    · rw [AffForm.tropMonom_apply_true, clauseToAff_coeff_eq, negPart_nat_sub_eq]
      exact (Nat.sub_le _ _).trans ((clause_count_le_length c (w, false)).trans hV)
  have hf_b : ∃ z : ℤ, f.negTropTerm.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 2 * V0 + 1 := by
    have hpos_int : ∃ pSum : ℕ, f.posSum = (pSum : ℚ) ∧ pSum ≤ c.length := by
      let vList := (c.map Prod.fst).dedup
      have hnd := List.nodup_dedup (c.map Prod.fst)
      have hsupp : f.coeff.support ⊆ vList.toFinset := by
        intro v hv
        rw [List.mem_toFinset]
        by_contra hnv
        have hct : c.count (v, true) = 0 := List.count_eq_zero.2 fun hmem =>
          hnv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, true), hmem, rfl⟩))
        have hcf : c.count (v, false) = 0 := List.count_eq_zero.2 fun hmem =>
          hnv (List.mem_dedup.2 (List.mem_map.2 ⟨(v, false), hmem, rfl⟩))
        rw [Finsupp.mem_support_iff, clauseToAff_coeff_eq, hct, hcf] at hv
        exact hv (by simp)
      refine ⟨∑ v ∈ vList.toFinset, posPart (f.coeff v), ?_, ?_⟩
      · rw [AffForm.posSum_def, Finset.sum_subset hsupp (fun v _ hv => by
          simp [Finsupp.notMem_support_iff.1 hv, posPart_zero])]
        simp
      · have htofin : ∑ v ∈ vList.toFinset, posPart (f.coeff v) =
            (vList.map fun v => posPart (f.coeff v)).sum := by
          rw [← List.sum_toFinset _ hnd]
        rw [htofin]
        have hle_sum : (vList.map fun v => posPart (f.coeff v)).sum ≤
            (vList.map fun v => c.count (v, true) + c.count (v, false)).sum := by
          clear hsupp hnd htofin
          induction vList with
          | nil => simp
          | cons w ws ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : posPart (f.coeff w) ≤ c.count (w, true) := by
              rw [clauseToAff_coeff_eq, posPart_nat_sub_eq]
              exact Nat.sub_le _ _
            exact Nat.add_le_add (h1.trans (Nat.le_add_right _ _)) ih
        exact hle_sum.trans (le_of_eq (clause_length_eq_sum_counts c).symm)
    obtain ⟨pSum, hpSum_eq, hpSum_le⟩ := hpos_int
    have hconst : f.const = -1 + ((c.countP fun l => !l.2 : ℕ) : ℚ) := clauseToAff_const_eq c
    have hcnt_le : (c.countP fun l => !l.2) ≤ c.length := List.countP_le_length
    refine ⟨1 - (c.countP fun l => !l.2 : ℤ) - (pSum : ℤ), ?_, by omega⟩
    simp only [f, AffForm.negTropTerm_def, TropTerm.ofRatMonom_def, AffForm.tropCoeff_def, hconst,
      hpSum_eq]
    congr 1; push_cast; ring
  have h2V_sz : (2 * V0 + 1).size ≤ V0.size + 2 := by
    have h1 : 2 * V0 + 1 < 2 ^ (V0.size + 2) := by
      have hlt := Nat.lt_size_self V0
      calc 2 * V0 + 1 ≤ 2 * V0 + 2 := by omega
        _ = 2 * (V0 + 1) := by ring
        _ ≤ 2 * 2 ^ V0.size := Nat.mul_le_mul_left 2 hlt
        _ < 2 * (2 * 2 ^ V0.size) := by have := Nat.one_le_two_pow (n := V0.size); omega
        _ = 2 ^ (V0.size + 2) := by rw [← pow_succ', ← pow_succ']
    exact Nat.size_le.2 h1
  have hdu_bd : ∀ N : ℕ, N ≤ (clauseMinPairs c).length * V0 + V0 →
      N.size + 1 ≤ 4 * B0 + 10 := by
    intro N hN
    have hle : N < 2 ^ (2 * V0.size + 2) := by
      have hlt := Nat.lt_size_self V0
      have hpow1 : V0 * V0 + V0 ≤ 2 * (2 ^ V0.size * 2 ^ V0.size) := by
        have hmul : V0 * V0 ≤ 2 ^ V0.size * 2 ^ V0.size := Nat.mul_le_mul hlt.le hlt.le
        have hpos : 1 ≤ 2 ^ V0.size := Nat.one_le_two_pow
        nlinarith
      have hmul2 : (clauseMinPairs c).length * V0 + V0 ≤ V0 * V0 + V0 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right V0 hmin_len) V0
      have hpow2 : 2 * (2 ^ V0.size * 2 ^ V0.size) < 2 ^ (2 * V0.size + 2) := by
        have heq : 2 ^ (2 * V0.size + 2) = 4 * (2 ^ V0.size * 2 ^ V0.size) := by
          rw [pow_add, two_mul, pow_add]; ring
        have hpos : 0 < 2 ^ V0.size * 2 ^ V0.size := by positivity
        omega
      exact (hN.trans hmul2).trans_lt (hpow1.trans_lt hpow2)
    have hsz := Nat.size_le.2 hle
    omega
  have hnegSum_le : ∀ u : Literal V, negSum u ≤ V0 := by
    intro u
    have h1 : ∀ cs : Clause V, (cs.map fun l => Finsupp.single l.negate 1).sum u ≤ cs.length := by
      intro cs
      induction cs with
      | nil => simp
      | cons a rest iha =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply,
          List.length_cons]
        split_ifs <;> omega
    exact (h1 c).trans hV
  have hmid_bd : mppcTraceBounded (4 * B0 + 10) (4 * B0 + 10) prefMid := by
    intro I hI
    rcases List.mem_cons.1 hI with rfl | hI
    · have h1_poly : (1 : TropPoly (Literal V)) =
          (TropTerm.const (0 : ℚ) : TropTerm (Literal V)).toPoly := by
        rw [TropTerm.toPoly_const]; rfl
      dsimp only [u1Line]
      rw [h1_poly]
      exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
        (bD := 4 * B0 + 10) (by omega) (by omega)
        ⟨1 - (c.length : ℤ), by
          dsimp only [U1, TropTerm.ofRatMonom_def]; congr 1; push_cast; ring, by omega⟩
        ⟨0, rfl, by simp⟩
        (fun u => (hnegSum_le u).trans (by omega)) (fun _ => by simp [TropTerm.const_def])
    · rcases List.mem_cons.1 hI with rfl | hI
      · have heq1 : cMulLine.1 = (TropTerm.ofRatMonom (-(c.length : ℚ))
            (clausePairTerm c).monom).toPoly := by
          simp only [cMulLine]
          rw [← clausePairTerm_toPoly, ← TropTerm.toPoly_mul]
          congr 1; ext <;> simp [tNegLen, clausePairTerm, TropTerm.mul_def, TropTerm.ofRatMonom_def,
            TropTerm.const_def]
        have heq2 : cMulLine.2 = (TropTerm.const (0 : ℚ) : TropTerm (Literal V)).toPoly := by
          rw [hcmul_rhs, TropTerm.toPoly_const]; rfl
        rw [heq1, heq2]
        exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
          (bD := 4 * B0 + 10) (by omega) (by omega)
          ⟨-(c.length : ℤ), rfl, by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega⟩
          ⟨0, rfl, by simp⟩
          (fun u => (clausePairTerm_monom_le c u).trans (by omega))
          (fun _ => by simp [TropTerm.const_def])
      · rcases List.mem_cons.1 hI with rfl | hI
        · have heq2 : mulLine.2 = (TropTerm.ofRatMonom (-(c.length : ℚ))
              (clausePairTerm c).monom).toPoly := by
            rw [hmul_rhs]
            simp only [cMulLine]
            rw [← clausePairTerm_toPoly, ← TropTerm.toPoly_mul]
            congr 1; ext <;> simp [tNegLen, clausePairTerm, TropTerm.mul_def,
              TropTerm.ofRatMonom_def,
              TropTerm.const_def]
          rw [hmul_lhs, heq2]
          exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
            (bD := 4 * B0 + 10) (by omega) (by omega)
            ⟨1 - (c.length : ℤ), by
              dsimp only [U1, TropTerm.ofRatMonom_def]; congr 1; push_cast; ring, by omega⟩
            ⟨-(c.length : ℤ), rfl, by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega⟩
            (fun u => (hnegSum_le u).trans (by omega))
            (fun u => (clausePairTerm_monom_le c u).trans (by omega))
        · rcases List.mem_cons.1 hI with rfl | hI
          · have heq1 : axLine.1 = (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly := by
              simp [axLine, clauseToI_def, TropTerm.toPoly_const]; rfl
            have heq2 : axLine.2 = (⟨0, (c.map fun l => Finsupp.single l 1).sum⟩ :
                TropTerm (Literal V)).toPoly := by
              simp [axLine, clauseToI_def, h_prod_pos]
            rw [heq1, heq2]
            have hpos_le : ∀ u : Literal V, (c.map fun l => Finsupp.single l 1).sum u ≤
              2 * V0 + 1 := by
              intro u
              have h1 : ∀ cs : Clause V, (cs.map fun l => Finsupp.single l 1).sum u ≤
                cs.length := by
                intro cs
                induction cs with
                | nil => simp
                | cons a rest iha =>
                  simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply,
                    List.length_cons]
                  split_ifs <;> omega
              exact (h1 c).trans (by omega)
            exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
              (bD := 4 * B0 + 10) (by omega) (by omega)
              ⟨1, rfl, by omega⟩ ⟨0, rfl, by simp⟩
              (fun _ => by simp [TropTerm.const_def]) hpos_le
          · exact mppcTraceBounded_mono (by omega) (by omega) hbd0 I hI
  refine ⟨pref, ?_, ?_, ?_, ?_⟩
  · rw [hpref_assoc]; exact h6
  · rw [hpref_assoc]; exact List.mem_cons_self
  · simp only [pref, prefMid, List.length_append, List.length_cons]
    have hdu_le : pref_du.length ≤ V0 * (4 * V0.size + 4) + 1 :=
      hlen_du.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmin_len) 1)
    have hcalc : V0 * (4 * V0.size + 4) + 4 * V0 ≤ V0 * (4 * V0.size + 10) := by
      nlinarith
    omega
  · intro I hI
    have h1_sz : (1 : ℕ).size = 1 := by decide
    rcases List.mem_append.1 hI with hI1 | hImid
    · rcases List.mem_cons.1 hI1 with rfl | hI1
      · have h1_poly : (1 : TropPoly (Literal V)) =
            (TropTerm.const (0 : ℚ) : TropTerm (Literal V)).toPoly := by
          rw [TropTerm.toPoly_const]; rfl
        dsimp only [finalLine]
        rw [h1_poly]
        exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
          (bD := 4 * B0 + 10) (by omega) (by omega) hf_b ⟨0, rfl, by simp⟩
          (fun u => (hf_m u).trans (by omega)) (fun _ => by simp [TropTerm.const_def])
      · rcases List.mem_cons.1 hI1 with rfl | hIdu
        · dsimp only [duMulLine]
          rw [mul_one]
          have hdu_r : f.negTropTerm.toPoly * (dualUnitProd (clauseMinPairs c)).toPoly =
              U1.toPoly := hdu_rhs
          rw [hdu_r]
          exact term_pair_mppcTraceBounded (V0 := 2 * V0 + 1) (bC := 4 * B0 + 10)
            (bD := 4 * B0 + 10) (by omega) (by omega) hf_b
            ⟨1 - (c.length : ℤ), by
              dsimp only [U1, TropTerm.ofRatMonom_def]; congr 1; push_cast; ring, by omega⟩
            (fun u => (hf_m u).trans (by omega)) (fun u => (hnegSum_le u).trans (by omega))
        · refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm v => ?_, fun m hm v => ?_⟩
          · obtain ⟨q, hq1, hq2, hq3⟩ := hc1_du I hIdu m hm
            refine ⟨q, hq1, ?_⟩
            have hqsz : ratBitSize q ≤ q.num.natAbs.size + 1 := by
              rw [ratBitSize_def, hq2, h1_sz]
            exact hqsz.trans (hdu_bd q.num.natAbs hq3)
          · obtain ⟨q, hq1, hq2, hq3⟩ := hc2_du I hIdu m hm
            refine ⟨q, hq1, ?_⟩
            have hqsz : ratBitSize q ≤ q.num.natAbs.size + 1 := by
              rw [ratBitSize_def, hq2, h1_sz]
            exact hqsz.trans (hdu_bd q.num.natAbs hq3)
          · have hsz := hm1_du I hIdu m hm v
            exact (Nat.le_add_right (m v).size 1).trans (hdu_bd (m v) hsz)
          · have hsz := hm2_du I hIdu m hm v
            exact (Nat.le_add_right (m v).size 1).trans (hdu_bd (m v) hsz)
    · exact hmid_bd I hImid

end ResLPForward

end Papers.lipics_stacs_2025_8

