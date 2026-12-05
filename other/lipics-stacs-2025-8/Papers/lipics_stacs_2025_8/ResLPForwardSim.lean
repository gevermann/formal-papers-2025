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

public import Papers.lipics_stacs_2025_8.ResLPForward
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23 (Forward Simulation Completion): `Res(LP)` to `MP-PCR + (⊙RES)`

This module finishes the forward simulation of **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
every `Res(LP)` refutation is polynomially simulated by an `MP-PCR + (⊙RES)` refutation of
`bool01Axioms V ∪ cnfToI φ` (`theorem23_resLP_to_mpPCR`).
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section ResLPForwardSim

private noncomputable def posResMinPairs {V : Type*} (f₁ f₂ : AffForm V) (α₁ α₂ : ℕ) :
    List (V × ℕ) :=
  by classical
     exact (f₁.coeff.support ∪ f₂.coeff.support).toList.map fun v =>
       (v, min (α₁ * posPart (f₁.coeff v) + α₂ * posPart (f₂.coeff v))
               (α₁ * negPart (f₁.coeff v) + α₂ * negPart (f₂.coeff v)))

private theorem posResMinPairs_nodup {V : Type*} (f₁ f₂ : AffForm V) (α₁ α₂ : ℕ) :
    ((posResMinPairs f₁ f₂ α₁ α₂).map Prod.fst).Nodup := by
  classical
  simp only [posResMinPairs, List.map_map, Function.comp_def, List.map_id']
  exact Finset.nodup_toList _

private theorem posRes_unit_cancel_eq {V : Type*}
    (f₁ f₂ : AffForm V) (α₁ α₂ : ℕ) :
    ((f₁.negTropTerm.tpow α₁).mul (f₂.negTropTerm.tpow α₂)) =
      ((AffForm.add (f₁.smul α₁) (f₂.smul α₂)).negTropTerm.mul
        (dualUnitProd (posResMinPairs f₁ f₂ α₁ α₂))) := by
  classical
  let f := AffForm.add (f₁.smul α₁) (f₂.smul α₂)
  let S : Finset V := f₁.coeff.support ∪ f₂.coeff.support
  let P : V → ℕ := fun v => α₁ * posPart (f₁.coeff v) + α₂ * posPart (f₂.coeff v)
  let N : V → ℕ := fun v => α₁ * negPart (f₁.coeff v) + α₂ * negPart (f₂.coeff v)
  have hf_coeff : ∀ v : V, f.coeff v = (P v : ℤ) - (N v : ℤ) := by
    intro v
    dsimp only [f, AffForm.add_def, AffForm.smul_def, P, N]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := posPart_sub_negPart (f₁.coeff v)
    have h2 := posPart_sub_negPart (f₂.coeff v)
    calc (α₁ : ℤ) * f₁.coeff v + (α₂ : ℤ) * f₂.coeff v
        = (α₁ : ℤ) * ((posPart (f₁.coeff v) : ℤ) - (negPart (f₁.coeff v) : ℤ)) +
          (α₂ : ℤ) * ((posPart (f₂.coeff v) : ℤ) - (negPart (f₂.coeff v) : ℤ)) := by
          rw [h1, h2]
      _ = ((α₁ * posPart (f₁.coeff v) + α₂ * posPart (f₂.coeff v) : ℕ) : ℤ) -
          ((α₁ * negPart (f₁.coeff v) + α₂ * negPart (f₂.coeff v) : ℕ) : ℤ) := by
          push_cast; ring
  have hS_sub : f.coeff.support ⊆ S := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    by_contra hnv
    rw [Finset.mem_union, not_or] at hnv
    have h1 : f₁.coeff v = 0 := Finsupp.notMem_support_iff.1 hnv.1
    have h2 : f₂.coeff v = 0 := Finsupp.notMem_support_iff.1 hnv.2
    apply hv
    simp [f, AffForm.add_def, AffForm.smul_def, h1, h2]
  have hS1_sub : f₁.coeff.support ⊆ S := Finset.subset_union_left
  have hS2_sub : f₂.coeff.support ⊆ S := Finset.subset_union_right
  have hfind : ∀ v : V, (posResMinPairs f₁ f₂ α₁ α₂).find? (fun p => decide (p.1 = v)) =
      if v ∈ S.toList then some (v, min (P v) (N v)) else none := by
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
    dsimp only [posResMinPairs]
    rw [List.find?_map]
    have hcomp : ((fun p : V × ℕ => decide (p.1 = v)) ∘
        fun x => (x, min (P x) (N x))) = (fun x => decide (x = v)) := rfl
    change Option.map (fun x => (x, min (P x) (N x)))
        (S.toList.find? ((fun p : V × ℕ => decide (p.1 = v)) ∘
          fun x => (x, min (P x) (N x)))) = _
    rw [hcomp, hfind_v S.toList]
    split_ifs <;> rfl
  ext
  · have ht1 : (f₁.negTropTerm.tpow α₁).coeff =
        (((α₁ : ℚ) * f₁.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl α₁
    have ht2 : (f₂.negTropTerm.tpow α₂).coeff =
        (((α₂ : ℚ) * f₂.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl α₂
    have hconst : f.const = (α₁ : ℚ) * f₁.const + (α₂ : ℚ) * f₂.const := rfl
    have hmin_sum : ((posResMinPairs f₁ f₂ α₁ α₂).map Prod.snd).sum =
        ∑ v ∈ S, min (P v) (N v) := by
      dsimp only [posResMinPairs]
      rw [List.map_map]
      calc (List.map (Prod.snd ∘ fun v => (v, min (P v) (N v))) S.toList).sum
          = (Multiset.map (fun v => min (P v) (N v)) (S.toList : Multiset V)).sum := by
            simp [Function.comp_def]
        _ = ∑ v ∈ S, min (P v) (N v) := by rw [Finset.coe_toList]; rfl
    have hpos_eq : f.posSum + ((∑ v ∈ S, min (P v) (N v) : ℕ) : ℚ) =
        (α₁ : ℚ) * f₁.posSum + (α₂ : ℚ) * f₂.posSum := by
      have hf_sum : f.posSum = ∑ v ∈ S, (posPart (f.coeff v) : ℚ) := by
        rw [AffForm.posSum_def, Finset.sum_subset hS_sub fun v _ hv => by
          simp [Finsupp.notMem_support_iff.1 hv, posPart_zero]]
      have h1_sum : f₁.posSum = ∑ v ∈ S, (posPart (f₁.coeff v) : ℚ) := by
        rw [AffForm.posSum_def, Finset.sum_subset hS1_sub fun v _ hv => by
          simp [Finsupp.notMem_support_iff.1 hv, posPart_zero]]
      have h2_sum : f₂.posSum = ∑ v ∈ S, (posPart (f₂.coeff v) : ℚ) := by
        rw [AffForm.posSum_def, Finset.sum_subset hS2_sub fun v _ hv => by
          simp [Finsupp.notMem_support_iff.1 hv, posPart_zero]]
      rw [hf_sum, h1_sum, h2_sum, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hf_coeff v, posPart_nat_sub_eq]
      have hsub := Nat.sub_add_cancel (min_le_left (P v) (N v))
      have hsubq : ((P v - min (P v) (N v) : ℕ) : ℚ) + (min (P v) (N v) : ℚ) = (P v : ℚ) := by
        exact_mod_cast hsub
      dsimp only [P] at hsubq ⊢
      push_cast at hsubq ⊢
      exact hsubq
    rw [TropTerm.mul_def, ht1, ht2, ← WithTop.coe_add]
    simp only [TropTerm.mul_def, AffForm.negTropTerm_def, TropTerm.ofRatMonom_def,
      mem_dualUnitProd_coeff, ← WithTop.coe_add]
    congr 1
    rw [AffForm.tropCoeff_def, AffForm.tropCoeff_def, AffForm.tropCoeff_def, hconst, Int.cast_neg,
      Int.cast_natCast, hmin_sum]
    linarith [hpos_eq]
  · rename_i l
    rcases l with ⟨v, b⟩
    simp only [TropTerm.mul_def, Finsupp.add_apply, TropTerm.tpow_monom, Finsupp.smul_apply,
      smul_eq_mul, AffForm.negTropTerm_def, TropTerm.ofRatMonom_def,
      mem_dualUnitProd_monom _ (posResMinPairs_nodup f₁ f₂ α₁ α₂) v b, hfind v]
    by_cases hv : v ∈ S
    · have hv' : v ∈ S.toList := Finset.mem_toList.2 hv
      simp only [hv', ↓reduceIte]
      cases b
      · rw [f₁.tropMonom_apply_false, f₂.tropMonom_apply_false, f.tropMonom_apply_false,
          hf_coeff v, posPart_nat_sub_eq]
        exact (Nat.sub_add_cancel (min_le_left (P v) (N v))).symm
      · rw [f₁.tropMonom_apply_true, f₂.tropMonom_apply_true, f.tropMonom_apply_true,
          hf_coeff v, negPart_nat_sub_eq]
        exact (Nat.sub_add_cancel (min_le_right (P v) (N v))).symm
    · have hnv' : ¬ v ∈ S.toList := fun h => hv (Finset.mem_toList.1 h)
      have h1 : f₁.coeff v = 0 :=
        Finsupp.notMem_support_iff.1 fun h => hv (hS1_sub h)
      have h2 : f₂.coeff v = 0 :=
        Finsupp.notMem_support_iff.1 fun h => hv (hS2_sub h)
      have h3 : f.coeff v = 0 :=
        Finsupp.notMem_support_iff.1 fun h => hv (hS_sub h)
      simp only [hnv', ↓reduceIte, add_zero]
      cases b
      · rw [f₁.tropMonom_apply_false, f₂.tropMonom_apply_false, f.tropMonom_apply_false,
          h1, h2, h3, posPart_zero]
        simp
      · rw [f₁.tropMonom_apply_true, f₂.tropMonom_apply_true, f.tropMonom_apply_true,
          h1, h2, h3, negPart_zero]
        simp

private theorem eval_C_ofRat_add_min {V : Type*} (a b : ℚ) :
    (C (ofRat a) : TropPoly V) + C (ofRat b) = C (ofRat (min a b)) := by
  rw [← C_add, ← ofRat_min]

/-- Positive constant polynomial `0` (`+∞`) or `C (ofRat δ)` with `0 < δ` and `ratBitSize δ ≤ B`.
-/
@[expose] noncomputable def IsPosConstBounded {V : Type*} (B : ℕ) (P : TropPoly V) : Prop :=
  P = 0 ∨ ∃ δ : ℚ, 0 < δ ∧ P = C (ofRat δ) ∧ ratBitSize δ ≤ B

private theorem isPosConstBounded_zero {V : Type*} (B : ℕ) :
    IsPosConstBounded B (0 : TropPoly V) := Or.inl rfl

private theorem isPosConstBounded_neg {V : Type*} {B : ℕ} {c : ℚ} (hc : c < 0)
    (hb : ratBitSize c ≤ B) : IsPosConstBounded B (C (ofRat (-c)) : TropPoly V) :=
  Or.inr ⟨-c, by linarith, rfl, by rwa [ratBitSize_neg]⟩

private theorem isPosConstBounded_add {V : Type*} {B : ℕ} {P₁ P₂ : TropPoly V}
    (h₁ : IsPosConstBounded B P₁) (h₂ : IsPosConstBounded B P₂) :
    IsPosConstBounded B (P₁ + P₂) := by
  rcases h₁ with rfl | ⟨δ₁, hδ₁, rfl, hb₁⟩
  · simpa using h₂
  · rcases h₂ with rfl | ⟨δ₂, hδ₂, rfl, hb₂⟩
    · rw [add_zero]
      exact Or.inr ⟨δ₁, hδ₁, rfl, hb₁⟩
    · refine Or.inr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, eval_C_ofRat_add_min δ₁ δ₂, ?_⟩
      rcases min_choice δ₁ δ₂ with h | h <;> rw [h]
      · exact hb₁
      · exact hb₂

private theorem isPosConstBounded_bounds {V : Type*} {B : ℕ} {P : TropPoly V}
    (h : IsPosConstBounded B P) :
    (∀ m ∈ P.support, ∃ q : ℚ, P.coeff m = ofRat q ∧ ratBitSize q ≤ B) ∧
    (∀ m ∈ P.support, ∀ v : V, (m v).size ≤ B) ∧
    P.support.card ≤ 1 := by
  rcases h with rfl | ⟨δ, _, rfl, hb⟩
  · simp
  · refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hm0 : m = 0 := Finset.mem_singleton.1 (by
        rw [MvPolynomial.C_apply] at hm; exact MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨δ, by simp, hb⟩
    · intro m hm v
      have hm0 : m = 0 := Finset.mem_singleton.1 (by
        rw [MvPolynomial.C_apply] at hm; exact MvPolynomial.support_monomial_subset hm)
      subst hm0; simp
    · rw [MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _

private theorem affForm_negTropTerm_poly_bounds {V : Type*} (f : AffForm V)
    {V0 B0 : ℕ} (hV : f.coeff.support.card ≤ V0) (hconst : ratBitSize f.const ≤ B0)
    (hcoeff : ∀ v : V, (f.coeff v).natAbs.size ≤ B0) :
    (∀ m ∈ f.negTropTerm.toPoly.support,
      ∃ q : ℚ, f.negTropTerm.toPoly.coeff m = ofRat q ∧
        ratBitSize q ≤ 2 * (B0 + V0.size + B0 + 2) + 1) ∧
    (∀ m ∈ f.negTropTerm.toPoly.support, ∀ u : Literal V, (m u).size ≤ B0) := by
  classical
  obtain ⟨hc, hm⟩ := affForm_negTropTerm_bounds f hV hconst hcoeff
  refine ⟨fun m hms => ?_, fun m hms u => ?_⟩
  · rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom] at hms ⊢
    have heq : m = f.tropMonom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hms)
    subst heq
    exact ⟨f.tropCoeff, by simp, hc⟩
  · rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom] at hms
    have heq : m = f.tropMonom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hms)
    subst heq
    exact hm u

private theorem poly_add_coeff_bounds {V : Type*} {p q : TropPoly V} {bC bD : ℕ}
    (hp : (∀ m ∈ p.support, ∃ r : ℚ, p.coeff m = ofRat r ∧ ratBitSize r ≤ bC) ∧
      (∀ m ∈ p.support, ∀ v : V, (m v).size ≤ bD))
    (hq : (∀ m ∈ q.support, ∃ r : ℚ, q.coeff m = ofRat r ∧ ratBitSize r ≤ bC) ∧
      (∀ m ∈ q.support, ∀ v : V, (m v).size ≤ bD)) :
    (∀ m ∈ (p + q).support, ∃ r : ℚ, (p + q).coeff m = ofRat r ∧ ratBitSize r ≤ bC) ∧
    (∀ m ∈ (p + q).support, ∀ v : V, (m v).size ≤ bD) := by
  have h := list_sum_coeffs_bound [p, q] (fun s hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hp
    · rw [List.mem_singleton] at hs; subst hs; exact hq)
  simpa using h

private theorem lpClauseToPoly_bounds {V : Type*} (Γ : LPClause V) {V0 B0 : ℕ}
    (hV : ∀ f ∈ Γ, f.coeff.support.card ≤ V0)
    (hconst : ∀ f ∈ Γ, ratBitSize f.const ≤ B0)
    (hcoeff : ∀ f ∈ Γ, ∀ v : V, (f.coeff v).natAbs.size ≤ B0) :
    (∀ m ∈ (lpClauseToPoly Γ).support, ∃ r : ℚ, (lpClauseToPoly Γ).coeff m = ofRat r ∧
      ratBitSize r ≤ 2 * (B0 + V0.size + B0 + 2) + 1) ∧
    (∀ m ∈ (lpClauseToPoly Γ).support, ∀ u : Literal V, (m u).size ≤ B0) ∧
    (lpClauseToPoly Γ).support.card ≤ Γ.length := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine (list_sum_coeffs_bound (bCoeff := 2 * (B0 + V0.size + B0 + 2) + 1) (bDeg := B0)
        (Γ.map fun f => f.negTropTerm.toPoly) fun p hp => ?_).1
    rw [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    exact affForm_negTropTerm_poly_bounds f (hV f hf) (hconst f hf) (hcoeff f hf)
  · refine (list_sum_coeffs_bound (bCoeff := 2 * (B0 + V0.size + B0 + 2) + 1) (bDeg := B0)
        (Γ.map fun f => f.negTropTerm.toPoly) fun p hp => ?_).2
    rw [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    exact affForm_negTropTerm_poly_bounds f (hV f hf) (hconst f hf) (hcoeff f hf)
  · simp only [lpClauseToPoly_def]
    induction Γ with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      refine (Finset.card_le_card MvPolynomial.support_add).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : f.negTropTerm.toPoly.support.card ≤ 1 := by
        rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom]
        exact card_support_monomial_le_one _ _
      have ih' := ih (fun g hg => hV g (List.mem_cons_of_mem _ hg))
        (fun g hg => hconst g (List.mem_cons_of_mem _ hg))
        (fun g hg => hcoeff g (List.mem_cons_of_mem _ hg))
      omega

private theorem boolLe_pref_derivation {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    {ls : List (TropIneq (Literal V))} (hls : IsMPPCProof useRes S ls)
    (l : Literal V) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof useRes S (pref ++ ls) ∧
      (C (ofRat (-1 : ℚ)) * X l, (1 : TropPoly (Literal V))) ∈ pref ++ ls ∧
      pref.length = 10 ∧
      mppcTraceBounded 4 2 pref := by
  let x : TropPoly (Literal V) := X l
  let nx : TropPoly (Literal V) := X l.negate
  let l1 : TropIneq (Literal V) := (1, nx + x)
  let l2 : TropIneq (Literal V) := (1, 1)
  let l3 : TropIneq (Literal V) := (nx * 1, nx * 1)
  let l4 : TropIneq (Literal V) := (x, 0)
  let l5 : TropIneq (Literal V) := (nx + x, nx)
  let l6 : TropIneq (Literal V) := (1, nx)
  let l7 : TropIneq (Literal V) := (x * 1, x * nx)
  let l8 : TropIneq (Literal V) := (x * nx, C (ofRat 1))
  let l9 : TropIneq (Literal V) := (x, C (ofRat 1))
  let l10 : TropIneq (Literal V) := (C (ofRat (-1 : ℚ)) * x, C (ofRat (-1 : ℚ)) * C (ofRat 1))
  let pref : List (TropIneq (Literal V)) := [l10, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  have hneg_neg : l.negate.negate = l := by
    rcases l with ⟨v, b⟩; cases b <;> rfl
  have hp1 : IsMPPCProof useRes S (l1 :: ls) :=
    hls.ax (hbool (mem_bool01Axioms_le_add l.negate |> fun h => by
      simpa [hneg_neg] using h))
  have hp2 : IsMPPCProof useRes S (l2 :: l1 :: ls) := hp1.zero_le_zero
  have hp3 : IsMPPCProof useRes S (l3 :: l2 :: l1 :: ls) :=
    hp2.mulTerm (TropTerm.var l.negate) List.mem_cons_self
  have hp4 : IsMPPCProof useRes S (l4 :: l3 :: l2 :: l1 :: ls) := hp3.weak x
  have hp5 : IsMPPCProof useRes S (l5 :: l4 :: l3 :: l2 :: l1 :: ls) := by
    have hadd := hp4.add (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    simpa [l3, l4, l5, mul_one, add_zero] using hadd
  have hp6 : IsMPPCProof useRes S (l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: ls) :=
    hp5.trans (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))) List.mem_cons_self
  have hp7 : IsMPPCProof useRes S (l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: ls) :=
    hp6.mulTerm (TropTerm.var l) List.mem_cons_self
  have hp8 : IsMPPCProof useRes S (l8 :: l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: ls) :=
    hp7.ax (hbool (mem_bool01Axioms_mul_le l))
  have hp9 : IsMPPCProof useRes S (l9 :: l8 :: l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: ls) :=
    hp8.trans (by
      have heq : (x, x * nx) = l7 := Prod.ext (mul_one x).symm rfl
      rw [heq]
      exact List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hp10 : IsMPPCProof useRes S (pref ++ ls) := by
    change IsMPPCProof useRes S (l10 :: l9 :: l8 :: l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: ls)
    have hm := hp9.mulTerm (TropTerm.const (-1 : ℚ)) List.mem_cons_self
    simpa [l10, l9, TropTerm.toPoly_const, ofRat_def] using hm
  have hl10_rhs : (C (ofRat (-1 : ℚ)) * C (ofRat 1) : TropPoly (Literal V)) = 1 := by
    rw [← C_mul, ← ofRat_add]
    simp [ofRat_zero]
  have hmem10 : (C (ofRat (-1 : ℚ)) * X l, (1 : TropPoly (Literal V))) ∈ pref ++ ls := by
    refine List.mem_cons.2 (Or.inl ?_)
    exact Prod.ext rfl hl10_rhs.symm
  have hbd_var : ∀ (u : Literal V),
      (∀ m ∈ (X u : TropPoly (Literal V)).support,
        ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (X u : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ 2) := by
    intro u
    have heq : (X u : TropPoly (Literal V)) = (TropTerm.var u).toPoly := by
      simp [TropTerm.toPoly_var]
    rw [heq]
    have htp := term_pair_mppcTraceBounded (t₁ := TropTerm.var u) (t₂ := TropTerm.var u)
      (V0 := 1) (bC := 4) (bD := 2) (by decide) (by decide)
      ⟨0, rfl, by simp⟩ ⟨0, rfl, by simp⟩
      (fun w => by classical simp [TropTerm.var_def, Finsupp.single_apply]; split_ifs <;> omega)
      (fun w => by classical simp [TropTerm.var_def, Finsupp.single_apply]; split_ifs <;> omega)
    exact ⟨htp.1, htp.2.2.1⟩
  have hbd_one : (∀ m ∈ (1 : TropPoly (Literal V)).support,
        ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (1 : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ 2) := by
    refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by decide⟩, fun m hm v => ?_⟩
    have hm0 : m = 0 := Finset.mem_singleton.1 (by
      rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
      exact MvPolynomial.support_monomial_subset hm)
    subst hm0; simp
  have hbd_C1 : (∀ m ∈ (C (ofRat 1) : TropPoly (Literal V)).support,
        ∃ q : ℚ, (C (ofRat 1) : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (C (ofRat 1) : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ 2) := by
    have heq : (C (ofRat 1) : TropPoly (Literal V)) = (TropTerm.const (1 : ℚ)).toPoly := by
      simp [TropTerm.toPoly_const, ofRat_def]
    rw [heq]
    have htp := term_pair_mppcTraceBounded (V := Literal V)
      (t₁ := TropTerm.const (1 : ℚ)) (t₂ := TropTerm.const (1 : ℚ))
      (V0 := 1) (bC := 4) (bD := 2) (by decide) (by decide)
      ⟨1, rfl, by simp⟩ ⟨1, rfl, by simp⟩
      (fun _ => by simp [TropTerm.const_def]) (fun _ => by simp [TropTerm.const_def])
    exact ⟨htp.1, htp.2.2.1⟩
  have hbd_pair : (∀ m ∈ (x * nx : TropPoly (Literal V)).support,
        ∃ q : ℚ, (x * nx).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (x * nx : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ 2) := by
    have heq : (x * nx : TropPoly (Literal V)) =
        ((TropTerm.var l).mul (TropTerm.var l.negate)).toPoly := by
      simp [x, nx, TropTerm.toPoly_mul, TropTerm.toPoly_var]
    rw [heq]
    have hne : l ≠ l.negate := fun h => by
      have h2 := congrArg Prod.snd h; simp [Std.Sat.Literal.negate] at h2
    have hm_le : ∀ v : Literal V, ((TropTerm.var l).mul (TropTerm.var l.negate)).monom v ≤ 1 := by
      classical
      intro v
      simp only [TropTerm.mul_def, TropTerm.var_def, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hv : l = v
      · subst hv; simp [hne.symm]
      · simp [hv]; split_ifs <;> omega
    have htp := term_pair_mppcTraceBounded
      (t₁ := (TropTerm.var l).mul (TropTerm.var l.negate))
      (t₂ := (TropTerm.var l).mul (TropTerm.var l.negate))
      (V0 := 1) (bC := 4) (bD := 2) (by decide) (by decide)
      ⟨0, by simp [TropTerm.mul_def, TropTerm.var_def], by simp⟩
      ⟨0, by simp [TropTerm.mul_def, TropTerm.var_def], by simp⟩
      hm_le hm_le
    exact ⟨htp.1, htp.2.2.1⟩
  have hbd_negX : (∀ m ∈ (C (ofRat (-1 : ℚ)) * x : TropPoly (Literal V)).support,
        ∃ q : ℚ, (C (ofRat (-1 : ℚ)) * x).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (C (ofRat (-1 : ℚ)) * x : TropPoly (Literal V)).support,
        ∀ v : Literal V, (m v).size ≤ 2) := by
    have heq : (C (ofRat (-1 : ℚ)) * x : TropPoly (Literal V)) =
        ((TropTerm.const (-1 : ℚ)).mul (TropTerm.var l)).toPoly := by
      simp [x, TropTerm.toPoly_mul, TropTerm.toPoly_const, TropTerm.toPoly_var, ofRat_def]
    rw [heq]
    have htp := term_pair_mppcTraceBounded
      (t₁ := (TropTerm.const (-1 : ℚ)).mul (TropTerm.var l))
      (t₂ := (TropTerm.const (-1 : ℚ)).mul (TropTerm.var l))
      (V0 := 1) (bC := 4) (bD := 2) (by decide) (by decide)
      ⟨-1, by simp [TropTerm.mul_def, TropTerm.const_def, TropTerm.var_def], by simp⟩
      ⟨-1, by simp [TropTerm.mul_def, TropTerm.const_def, TropTerm.var_def], by simp⟩
      (fun v => by
        classical
        simp [TropTerm.mul_def, TropTerm.const_def, TropTerm.var_def, Finsupp.single_apply]
        split_ifs <;> omega)
      (fun v => by
        classical
        simp [TropTerm.mul_def, TropTerm.const_def, TropTerm.var_def, Finsupp.single_apply]
        split_ifs <;> omega)
    exact ⟨htp.1, htp.2.2.1⟩
  have hbd_sum : (∀ m ∈ (nx + x : TropPoly (Literal V)).support,
        ∃ q : ℚ, (nx + x).coeff m = ofRat q ∧ ratBitSize q ≤ 4) ∧
      (∀ m ∈ (nx + x).support, ∀ v : Literal V, (m v).size ≤ 2) :=
    poly_add_coeff_bounds (hbd_var l.negate) (hbd_var l)
  refine ⟨pref, hp10, hmem10, rfl, fun I hI => ?_⟩
  rcases List.mem_cons.1 hI with rfl | hI
  · dsimp only [l10]
    rw [hl10_rhs]
    exact ⟨hbd_negX.1, hbd_one.1, hbd_negX.2, hbd_one.2⟩
  · rcases List.mem_cons.1 hI with rfl | hI
    · exact ⟨(hbd_var l).1, hbd_C1.1, (hbd_var l).2, hbd_C1.2⟩
    · rcases List.mem_cons.1 hI with rfl | hI
      · exact ⟨hbd_pair.1, hbd_C1.1, hbd_pair.2, hbd_C1.2⟩
      · rcases List.mem_cons.1 hI with rfl | hI
        · simp only [l7, mul_one]
          exact ⟨(hbd_var l).1, hbd_pair.1, (hbd_var l).2, hbd_pair.2⟩
        · rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨hbd_one.1, (hbd_var l.negate).1, hbd_one.2, (hbd_var l.negate).2⟩
          · rcases List.mem_cons.1 hI with rfl | hI
            · exact ⟨hbd_sum.1, (hbd_var l.negate).1, hbd_sum.2, (hbd_var l.negate).2⟩
            · rcases List.mem_cons.1 hI with rfl | hI
              · exact ⟨(hbd_var l).1, fun _ h => by simp [l4] at h,
                  (hbd_var l).2, fun _ h => by simp [l4] at h⟩
              · rcases List.mem_cons.1 hI with rfl | hI
                · simp only [l3, mul_one]
                  exact ⟨(hbd_var l.negate).1, (hbd_var l.negate).1,
                    (hbd_var l.negate).2, (hbd_var l.negate).2⟩
                · rcases List.mem_cons.1 hI with rfl | hI
                  · exact ⟨hbd_one.1, hbd_one.1, hbd_one.2, hbd_one.2⟩
                  · rw [List.mem_singleton] at hI; subst hI
                    exact ⟨hbd_one.1, hbd_sum.1, hbd_one.2, hbd_sum.2⟩

private theorem ratBitSize_le_bound_of_lt_pow {q : ℚ} {B : ℕ} (hq : ratBitSize q ≤ B) :
    q.num.natAbs < 2 ^ B ∧ q.den < 2 ^ B ∧ -(2 ^ B : ℚ) ≤ q ∧ q ≤ (2 ^ B : ℚ) := by
  have h1 : q.num.natAbs.size ≤ B := by simp only [ratBitSize_def] at hq; omega
  have h2 : q.den.size ≤ B := by simp only [ratBitSize_def] at hq; omega
  have hn : q.num.natAbs < 2 ^ B :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) h1)
  have hd : q.den < 2 ^ B := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) h2)
  have hden_ge1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  have hnum_le : -(2 ^ B : ℚ) ≤ q.num ∧ (q.num : ℚ) ≤ 2 ^ B := by
    have hz : -(q.num.natAbs : ℤ) ≤ q.num ∧ q.num ≤ (q.num.natAbs : ℤ) := by omega
    have hq1 : -(2 ^ B : ℤ) ≤ q.num ∧ q.num ≤ (2 ^ B : ℤ) := by
      have : (q.num.natAbs : ℤ) ≤ (2 ^ B : ℤ) := by exact_mod_cast hn.le
      omega
    exact ⟨by exact_mod_cast hq1.1, by exact_mod_cast hq1.2⟩
  refine ⟨hn, hd, ?_, ?_⟩
  · rw [← Rat.num_div_den q, le_div_iff₀ (by linarith)]
    nlinarith
  · rw [← Rat.num_div_den q, div_le_iff₀ (by linarith)]
    nlinarith

private theorem step_posRes_derivation {V : Type*}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    {ls : List (TropIneq (Literal V))} (hls : IsMPPCProof true S ls)
    (f₁ f₂ : AffForm V) (Γ : LPClause V) (α₁ α₂ : ℕ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {C₁ C₂ : TropPoly (Literal V)}
    (hm₁ : (C₁ + lpClauseToPoly (f₁ :: Γ), 1) ∈ ls)
    (hm₂ : (C₂ + lpClauseToPoly (f₂ :: Γ), 1) ∈ ls)
    {V0 B0 : ℕ} (_hV0 : 1 ≤ V0) (hV1 : f₁.coeff.support.card ≤ V0)
    (hV2 : f₂.coeff.support.card ≤ V0)
    (hc1 : ratBitSize f₁.const ≤ B0) (hc2 : ratBitSize f₂.const ≤ B0)
    (ha1 : ∀ v, (f₁.coeff v).natAbs.size ≤ B0) (ha2 : ∀ v, (f₂.coeff v).natAbs.size ≤ B0)
    (hα₁B : α₁.size ≤ B0) (hα₂B : α₂.size ≤ B0)
    (hfV : (AffForm.add (f₁.smul α₁) (f₂.smul α₂)).coeff.support.card ≤ V0)
    (hfc : ratBitSize (AffForm.add (f₁.smul α₁) (f₂.smul α₂)).const ≤ B0)
    (hfa : ∀ v, ((AffForm.add (f₁.smul α₁) (f₂.smul α₂)).coeff v).natAbs.size ≤ B0)
    {L : ℕ} (hΓ_len : Γ.length ≤ L)
    (hΓV : ∀ g ∈ Γ, g.coeff.support.card ≤ V0)
    (hΓc : ∀ g ∈ Γ, ratBitSize g.const ≤ B0)
    (hΓa : ∀ g ∈ Γ, ∀ v, (g.coeff v).natAbs.size ≤ B0)
    (hC1 : IsPosConstBounded B0 C₁) (hC2 : IsPosConstBounded B0 C₂)
    (hB0 : V0.size + 4 ≤ B0) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof true S (pref ++ ls) ∧
      ((C₁ + C₂) + lpClauseToPoly ((AffForm.add (f₁.smul α₁) (f₂.smul α₂)) :: Γ), 1) ∈
        pref ++ ls ∧
      pref.length ≤ 2 * V0 * (8 * B0 + 12) + 3 * L + 4 * B0 + 15 ∧
      mppcTraceBounded (30 * B0 + 30) (6 * B0 + 20) pref := by
  classical
  let f := AffForm.add (f₁.smul α₁) (f₂.smul α₂)
  let Q : TropPoly (Literal V) := (C₁ + C₂) + lpClauseToPoly Γ
  let t₁ : TropTerm (Literal V) := f₁.negTropTerm
  let t₂ : TropTerm (Literal V) := f₂.negTropTerm
  have hq1_line : (t₁.toPoly + Q, (1 : TropPoly (Literal V))) =
      (C₂ + (C₁ + lpClauseToPoly (f₁ :: Γ)), (1 : TropPoly (Literal V))) := by
    simp only [lpClauseToPoly_def, List.map_cons, List.sum_cons, Q, t₁]
    refine Prod.ext ?_ rfl
    abel_nf
  have hq2_line : (t₂.toPoly + Q, (1 : TropPoly (Literal V))) =
      (C₁ + (C₂ + lpClauseToPoly (f₂ :: Γ)), (1 : TropPoly (Literal V))) := by
    simp only [lpClauseToPoly_def, List.map_cons, List.sum_cons, Q, t₂]
    refine Prod.ext ?_ rfl
    abel_nf
  let w₁ : TropIneq (Literal V) := (C₂, 0)
  let a₁ : TropIneq (Literal V) := (t₁.toPoly + Q, 1)
  let w₂ : TropIneq (Literal V) := (C₁, 0)
  let a₂ : TropIneq (Literal V) := (t₂.toPoly + Q, 1)
  have h1 : IsMPPCProof true S (w₁ :: ls) := hls.weak C₂
  have h2 : IsMPPCProof true S (a₁ :: w₁ :: ls) := by
    have hadd := h1.add (List.mem_cons_self) (List.mem_cons_of_mem _ hm₁)
    have heq : (w₁.1 + (C₁ + lpClauseToPoly (f₁ :: Γ)),
        w₁.2 + (1 : TropPoly (Literal V))) = a₁ := by
      simp only [w₁, zero_add]
      exact hq1_line.symm
    rw [← heq]
    exact hadd
  have h3 : IsMPPCProof true S (w₂ :: a₁ :: w₁ :: ls) := h2.weak C₁
  have h4 : IsMPPCProof true S (a₂ :: w₂ :: a₁ :: w₁ :: ls) := by
    have hadd := h3.add (List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm₂)))
    have heq : (w₂.1 + (C₂ + lpClauseToPoly (f₂ :: Γ)),
        w₂.2 + (1 : TropPoly (Literal V))) = a₂ := by
      simp only [w₂, zero_add]
      exact hq2_line.symm
    rw [← heq]
    exact hadd
  let prefPow₁ := powResPref t₁ Q α₁
  have ha1_mem : a₁ ∈ a₂ :: w₂ :: a₁ :: w₁ :: ls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hp_pow1, hmem_pow1, hlen_pow1, hI_pow1⟩ := powResPref_spec h4 ha1_mem α₁ hα₁
  have ha2_mem : a₂ ∈ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls) :=
    List.mem_append_right _ List.mem_cons_self
  let prefPow₂ := powResPref t₂ Q α₂
  obtain ⟨hp_pow2, hmem_pow2, hlen_pow2, hI_pow2⟩ := powResPref_spec hp_pow1 ha2_mem α₂ hα₂
  let u₁ := t₁.tpow α₁
  let u₂ := t₂.tpow α₂
  let resLine : TropIneq (Literal V) := ((u₁.mul u₂).toPoly + Q, 1)
  have hu1_mem : (u₁.toPoly + Q, 1) ∈
      prefPow₂ ++ (prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)) :=
    List.mem_append_right _ hmem_pow1
  have hu2_mem : (u₂.toPoly + Q, 1) ∈
      prefPow₂ ++ (prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)) :=
    hmem_pow2
  have h5' : IsMPPCProof true S
      (resLine :: (prefPow₂ ++ (prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))) :=
    hp_pow2.res rfl u₁ u₂ Q hu1_mem hu2_mem
  have h5 : IsMPPCProof true S (resLine :: (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))
      := by
    rw [List.append_assoc]; exact h5'
  let xs := posResMinPairs f₁ f₂ α₁ α₂
  let d := dualUnitProd xs
  have hxs_len : xs.length ≤ 2 * V0 := by
    dsimp only [xs, posResMinPairs]
    simp only [List.length_map, Finset.length_toList]
    exact (Finset.card_union_le _ _).trans (by omega)
  let K : ℕ := 2 ^ (2 * B0 + 1)
  have hxs_K : ∀ p ∈ xs, p.2 ≤ K := by
    intro p hp
    dsimp only [xs, posResMinPairs] at hp
    rw [List.mem_map] at hp
    obtain ⟨v, _, rfl⟩ := hp
    have hα1_lt : α₁ < 2 ^ B0 :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hα₁B)
    have hα2_lt : α₂ < 2 ^ B0 :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hα₂B)
    have hp1_lt : posPart (f₁.coeff v) < 2 ^ B0 :=
      (posPart_add_negPart_le _).1.trans_lt
        ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (ha1 v)))
    have hp2_lt : posPart (f₂.coeff v) < 2 ^ B0 :=
      (posPart_add_negPart_le _).1.trans_lt
        ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (ha2 v)))
    have hm1 : α₁ * posPart (f₁.coeff v) < 2 ^ (2 * B0) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hα1_lt hp1_lt
    have hm2 : α₂ * posPart (f₂.coeff v) < 2 ^ (2 * B0) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hα2_lt hp2_lt
    refine (min_le_left _ _).trans ?_
    dsimp only [K]; rw [pow_succ, Nat.mul_two]
    omega
  have hK_B : K.size ≤ 2 * B0 + 2 := by
    dsimp only [K]; rw [Nat.size_le]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨pref_du, hprf_du, hmem_du, hlen_du, hc1_du, hc2_du, hm1_du, hm2_du⟩ :=
    exists_dualUnitProd_derivation hbool h5 xs (B := 2 * B0 + 2) hxs_K hK_B
  let tf := f.negTropTerm
  let mulLine : TropIneq (Literal V) := (tf.toPoly * 1, tf.toPoly * d.toPoly)
  let treeQ := treePolyLeSelf (useRes := true) (S := S) Q
  let addLine : TropIneq (Literal V) := (tf.toPoly + Q, (tf.mul d).toPoly + Q)
  let finalLine : TropIneq (Literal V) := (tf.toPoly + Q, 1)
  have h6 : IsMPPCProof true S (mulLine :: (pref_du ++ resLine ::
      (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))) :=
    hprf_du.mulTerm tf hmem_du
  have h7 : IsMPPCProof true S (treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
      (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls))))) :=
    TreeMPPC.isMPPCProof_append treeQ.isMPPCProof_toList h6
  have hmul_eq : mulLine = (tf.toPoly, (tf.mul d).toPoly) := by
    simp only [mulLine, mul_one, TropTerm.toPoly_mul]
  have haddLine_mem1 : (tf.toPoly, (tf.mul d).toPoly) ∈
      treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
        (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))) := by
    refine List.mem_append_right _ (List.mem_cons.2 (Or.inl hmul_eq.symm))
  have haddLine_mem2 : (Q, Q) ∈ treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
      (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))) :=
    List.mem_append_left _ treeQ.head_mem_toList
  have h8 : IsMPPCProof true S (addLine :: (treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
      (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls)))))) :=
    h7.add haddLine_mem1 haddLine_mem2
  have hres_eq : resLine = ((tf.mul d).toPoly + Q, 1) :=
    congrArg (fun t => (t.toPoly + Q, (1 : TropPoly (Literal V))))
      (posRes_unit_cancel_eq f₁ f₂ α₁ α₂)
  have h8_m1 : (tf.toPoly + Q, (tf.mul d).toPoly + Q) ∈
      addLine :: (treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
        (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls))))) :=
    List.mem_cons_self
  have h8_m2 : ((tf.mul d).toPoly + Q, (1 : TropPoly (Literal V))) ∈
      addLine :: (treeQ.toList ++ (mulLine :: (pref_du ++ resLine ::
        (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls))))) := by
    refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons.2 (Or.inl hres_eq.symm)))))
  have h9 := h8.trans h8_m1 h8_m2
  let pref : List (TropIneq (Literal V)) :=
    [finalLine, addLine] ++ treeQ.toList ++ [mulLine] ++ pref_du ++
      [resLine] ++ prefPow₂ ++ prefPow₁ ++ [a₂, w₂, a₁, w₁]
  have hpref_assoc : pref ++ ls = finalLine :: addLine :: (treeQ.toList ++ (mulLine ::
      (pref_du ++ resLine :: (prefPow₂ ++ prefPow₁ ++ (a₂ :: w₂ :: a₁ :: w₁ :: ls))))) := by
    simp [pref, List.append_assoc]
  have hfinal_eq : finalLine =
      ((C₁ + C₂) + lpClauseToPoly (f :: Γ), (1 : TropPoly (Literal V))) := by
    simp only [finalLine, tf, Q, lpClauseToPoly_def, List.map_cons, List.sum_cons]
    refine Prod.ext ?_ rfl
    abel_nf
  -- Complexity and bit-size bounds
  have hQ_bd : (∀ m ∈ Q.support, ∃ q : ℚ, Q.coeff m = ofRat q ∧ ratBitSize q ≤ 6 * B0 + 5) ∧
      (∀ m ∈ Q.support, ∀ v : Literal V, (m v).size ≤ B0) ∧
      Q.support.card ≤ L + 1 := by
    have hc12 := isPosConstBounded_add hC1 hC2
    have hcb := isPosConstBounded_bounds hc12
    have hgb := lpClauseToPoly_bounds Γ hΓV hΓc hΓa
    have hadd_b := poly_add_coeff_bounds (bC := 6 * B0 + 5) (bD := B0)
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hcb.1 m hm; ⟨q, hq, hb.trans (by omega)⟩, hcb.2.1⟩
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hgb.1 m hm; ⟨q, hq, hb.trans (by omega)⟩, hgb.2.1⟩
    refine ⟨hadd_b.1, hadd_b.2, ?_⟩
    refine (Finset.card_le_card MvPolynomial.support_add).trans
      ((Finset.card_union_le _ _).trans (by omega))
  have htreeQ_len : treeQ.toList.length ≤ 3 * L + 4 := by
    dsimp only [treeQ]
    rw [TreeMPPC.toList_length_eq_numNodes]
    let M : ℚ := (2 ^ (6 * B0 + 5) : ℚ)
    have hM : 0 ≤ M := by positivity
    have hbnd := (treePolyLeSelf_bounds (useRes := true) (S := S) Q (lo := -M) (hi := M)
      (by linarith) hM fun m hm => by
        obtain ⟨q, hq, hqb⟩ := hQ_bd.1 m hm
        have hql := (ratBitSize_le_bound_of_lt_pow hqb)
        exact ⟨q, hq, hql.2.2.1, hql.2.2.2⟩).1
    have hnum : numTerms Q ≤ L + 1 := hQ_bd.2.2
    exact hbnd.trans (by omega)
  have hC1_b := isPosConstBounded_bounds hC1
  have hC2_b := isPosConstBounded_bounds hC2
  have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
  have h1_bd : (∀ m ∈ (1 : TropPoly (Literal V)).support,
        ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧
          ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ (1 : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ 6 * B0 + 20) := by
    refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩, fun m hm v => ?_⟩
    have hm0 : m = 0 := Finset.mem_singleton.1 (by
      rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
      exact MvPolynomial.support_monomial_subset hm)
    subst hm0; simp
  have hf_pb := affForm_negTropTerm_poly_bounds f hfV hfc hfa
  have hf_addQ : (∀ m ∈ (tf.toPoly + Q).support,
        ∃ q : ℚ, (tf.toPoly + Q).coeff m = ofRat q ∧ ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ (tf.toPoly + Q).support, ∀ v : Literal V, (m v).size ≤ 6 * B0 + 20) :=
    poly_add_coeff_bounds
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hf_pb.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
       fun m hm v => (hf_pb.2 m hm v).trans (by omega)⟩
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hQ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
       fun m hm v => (hQ_bd.2.1 m hm v).trans (by omega)⟩
  have hf1_pb := affForm_negTropTerm_bounds f₁ hV1 hc1 ha1
  have hf2_pb := affForm_negTropTerm_bounds f₂ hV2 hc2 ha2
  have hpow1_bd : ∀ j : ℕ, 1 ≤ j → j ≤ α₁ →
      (∀ m ∈ ((t₁.tpow j).toPoly + Q).support,
        ∃ q : ℚ, ((t₁.tpow j).toPoly + Q).coeff m = ofRat q ∧
          ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ ((t₁.tpow j).toPoly + Q).support, ∀ v : Literal V,
        (m v).size ≤ 6 * B0 + 20) := by
    intro j hj1 hj2
    have hc_j : (t₁.tpow j).coeff = (((j : ℚ) * f₁.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl j
    have hcb : ratBitSize ((j : ℚ) * f₁.tropCoeff) ≤ 30 * B0 + 30 := by
      have hj_sz : j.size ≤ B0 := (nat_size_mono hj2).trans hα₁B
      have hmul := ratBitSize_nat_mul_le j f₁.tropCoeff
      omega
    have hmb : ∀ v : Literal V, ((t₁.tpow j).monom v).size ≤ 6 * B0 + 20 := by
      intro v
      rw [TropTerm.tpow_monom, Finsupp.smul_apply, smul_eq_mul]
      have hj_lt : j < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) ((nat_size_mono hj2).trans hα₁B))
      have hm_lt : t₁.monom v < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) (hf1_pb.2 v))
      have hmul : j * t₁.monom v < 2 ^ (2 * B0) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hj_lt hm_lt
      exact (Nat.size_le.2 hmul).trans (by omega)
    refine poly_add_coeff_bounds ⟨?_, ?_⟩
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hQ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
       fun m hm v => (hQ_bd.2.1 m hm v).trans (by omega)⟩
    · intro m hm
      rw [TropTerm.toPoly_def] at hm ⊢
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨(j : ℚ) * f₁.tropCoeff, by simp [hc_j, ofRat_def], hcb⟩
    · intro m hm v
      rw [TropTerm.toPoly_def] at hm
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact hmb v
  have hpow2_bd : ∀ j : ℕ, 1 ≤ j → j ≤ α₂ →
      (∀ m ∈ ((t₂.tpow j).toPoly + Q).support,
        ∃ q : ℚ, ((t₂.tpow j).toPoly + Q).coeff m = ofRat q ∧
          ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ ((t₂.tpow j).toPoly + Q).support, ∀ v : Literal V,
        (m v).size ≤ 6 * B0 + 20) := by
    intro j hj1 hj2
    have hc_j : (t₂.tpow j).coeff = (((j : ℚ) * f₂.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl j
    have hcb : ratBitSize ((j : ℚ) * f₂.tropCoeff) ≤ 30 * B0 + 30 := by
      have hj_sz : j.size ≤ B0 := (nat_size_mono hj2).trans hα₂B
      have hmul := ratBitSize_nat_mul_le j f₂.tropCoeff
      omega
    have hmb : ∀ v : Literal V, ((t₂.tpow j).monom v).size ≤ 6 * B0 + 20 := by
      intro v
      rw [TropTerm.tpow_monom, Finsupp.smul_apply, smul_eq_mul]
      have hj_lt : j < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) ((nat_size_mono hj2).trans hα₂B))
      have hm_lt : t₂.monom v < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) (hf2_pb.2 v))
      have hmul : j * t₂.monom v < 2 ^ (2 * B0) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hj_lt hm_lt
      exact (Nat.size_le.2 hmul).trans (by omega)
    refine poly_add_coeff_bounds ⟨?_, ?_⟩
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hQ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
       fun m hm v => (hQ_bd.2.1 m hm v).trans (by omega)⟩
    · intro m hm
      rw [TropTerm.toPoly_def] at hm ⊢
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨(j : ℚ) * f₂.tropCoeff, by simp [hc_j, ofRat_def], hcb⟩
    · intro m hm v
      rw [TropTerm.toPoly_def] at hm
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact hmb v
  have hu12_bd : (∀ m ∈ (u₁.mul u₂).toPoly.support,
        ∃ q : ℚ, (u₁.mul u₂).toPoly.coeff m = ofRat q ∧ ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ (u₁.mul u₂).toPoly.support, ∀ v : Literal V, (m v).size ≤ 6 * B0 + 20) := by
    have hc1 : u₁.coeff = (((α₁ : ℚ) * f₁.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl α₁
    have hc2 : u₂.coeff = (((α₂ : ℚ) * f₂.tropCoeff : ℚ) : WithTop ℚ) :=
      TropTerm.tpow_coeff_rat _ rfl α₂
    have hadd_q := ratBitSize_add_le ((α₁ : ℚ) * f₁.tropCoeff) ((α₂ : ℚ) * f₂.tropCoeff)
    have hb1 := ratBitSize_nat_mul_le α₁ f₁.tropCoeff
    have hb2 := ratBitSize_nat_mul_le α₂ f₂.tropCoeff
    have hcb : ratBitSize ((α₁ : ℚ) * f₁.tropCoeff + (α₂ : ℚ) * f₂.tropCoeff) ≤ 30 * B0 + 30 := by
      omega
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [TropTerm.toPoly_def] at hm ⊢
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨(α₁ : ℚ) * f₁.tropCoeff + (α₂ : ℚ) * f₂.tropCoeff, by
        simp [TropTerm.mul_def, hc1, hc2, ← WithTop.coe_add, ofRat_def], hcb⟩
    · intro m hm v
      rw [TropTerm.toPoly_def] at hm
      have hm0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      rw [TropTerm.mul_def, Finsupp.add_apply, TropTerm.tpow_monom, TropTerm.tpow_monom,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hα1_lt : α₁ < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) hα₁B)
      have hα2_lt : α₂ < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) hα₂B)
      have hm1_lt : t₁.monom v < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) (hf1_pb.2 v))
      have hm2_lt : t₂.monom v < 2 ^ B0 := (Nat.lt_size_self _).trans_le
        (Nat.pow_le_pow_right (by decide) (hf2_pb.2 v))
      have hlt : α₁ * t₁.monom v + α₂ * t₂.monom v < 2 ^ (2 * B0 + 1) := by
        have h1 : α₁ * t₁.monom v < 2 ^ (2 * B0) := by
          rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hα1_lt hm1_lt
        have h2 : α₂ * t₂.monom v < 2 ^ (2 * B0) := by
          rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hα2_lt hm2_lt
        rw [pow_succ, Nat.mul_two]; omega
      exact (Nat.size_le.2 hlt).trans (by omega)
  have hu12Q_bd : (∀ m ∈ ((u₁.mul u₂).toPoly + Q).support,
        ∃ q : ℚ, ((u₁.mul u₂).toPoly + Q).coeff m = ofRat q ∧
          ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ ((u₁.mul u₂).toPoly + Q).support, ∀ v : Literal V, (m v).size ≤ 6 * B0 + 20) :=
    poly_add_coeff_bounds hu12_bd
      ⟨fun m hm => let ⟨q, hq, hb⟩ := hQ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
       fun m hm v => (hQ_bd.2.1 m hm v).trans (by omega)⟩
  have htfd_eq : (tf.mul d).toPoly = (u₁.mul u₂).toPoly := by
    rw [← posRes_unit_cancel_eq f₁ f₂ α₁ α₂]
  have htfd_bd : (∀ m ∈ (tf.mul d).toPoly.support,
        ∃ q : ℚ, (tf.mul d).toPoly.coeff m = ofRat q ∧ ratBitSize q ≤ 30 * B0 + 30) ∧
      (∀ m ∈ (tf.mul d).toPoly.support, ∀ v : Literal V, (m v).size ≤ 6 * B0 + 20) := by
    rw [htfd_eq]; exact hu12_bd
  have hdu_sz : ∀ N : ℕ, N ≤ xs.length * K + K → N.size ≤ 3 * B0 + 2 := by
    intro N hN
    have hlt : N < 2 ^ (3 * B0 + 2) := by
      have h1 : xs.length + 1 ≤ 2 * V0 + 1 := by omega
      have h2 : 2 * V0 + 1 ≤ 2 ^ (V0.size + 1) := by
        have hltV := Nat.lt_size_self V0
        rw [pow_succ, Nat.mul_two]; omega
      have hmul : (xs.length + 1) * K ≤ 2 ^ (V0.size + 1) * 2 ^ (2 * B0 + 1) :=
        Nat.mul_le_mul (h1.trans h2) le_rfl
      have hpow : 2 ^ (V0.size + 1) * 2 ^ (2 * B0 + 1) ≤ 2 ^ (3 * B0 + 1) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (3 * B0 + 1) < 2 ^ (3 * B0 + 2) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      calc N ≤ xs.length * K + K := hN
        _ = (xs.length + 1) * K := by ring
        _ ≤ 2 ^ (3 * B0 + 1) := hmul.trans hpow
        _ < 2 ^ (3 * B0 + 2) := hpow2
    exact Nat.size_le.2 hlt
  have hadd_r_eq : (tf.mul d).toPoly + Q = (u₁.mul u₂).toPoly + Q :=
    congrArg (· + Q) htfd_eq
  refine ⟨pref, ?_, ?_, ?_, ?_⟩
  · rw [hpref_assoc]; exact h9
  · rw [hpref_assoc]
    exact List.mem_cons.2 (Or.inl hfinal_eq.symm)
  · simp only [pref, List.length_append, List.length_cons, List.length_nil]
    have hdu_le : pref_du.length ≤ 2 * V0 * (8 * B0 + 12) + 1 := by
      rw [show 4 * (2 * B0 + 2) + 4 = 8 * B0 + 12 by ring] at hlen_du
      exact hlen_du.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (8 * B0 + 12) hxs_len) 1)
    have hp1_le : prefPow₁.length ≤ 2 * B0 := by
      refine hlen_pow1.trans (Nat.mul_le_mul_left 2 ?_); omega
    have hp2_le : prefPow₂.length ≤ 2 * B0 := by
      refine hlen_pow2.trans (Nat.mul_le_mul_left 2 ?_); omega
    omega
  · refine mppcTraceBounded_append (mppcTraceBounded_append (mppcTraceBounded_append
      (mppcTraceBounded_append (mppcTraceBounded_append (mppcTraceBounded_append
      (mppcTraceBounded_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · exact ⟨hf_addQ.1, h1_bd.1, hf_addQ.2, h1_bd.2⟩
      · rw [List.mem_singleton] at hI; subst hI
        dsimp only [addLine]
        rw [hadd_r_eq]
        exact ⟨hf_addQ.1, hu12Q_bd.1, hf_addQ.2, hu12Q_bd.2⟩
    · refine mppcTraceBounded_treePolyLeSelf Q (by omega)
        (fun m hm => let ⟨q, hq, hb⟩ := hQ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩)
        (fun m hm v => (hQ_bd.2.1 m hm v).trans (by omega))
    · intro I hI; rw [List.mem_singleton] at hI; subst hI
      rw [hmul_eq]
      exact ⟨fun m hm => let ⟨q, hq, hb⟩ := hf_pb.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
        htfd_bd.1, fun m hm v => (hf_pb.2 m hm v).trans (by omega), htfd_bd.2⟩
    · have h1_sz : (1 : ℕ).size = 1 := by decide
      intro I hI
      refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm v => ?_, fun m hm v => ?_⟩
      · obtain ⟨q, hq1, hq2, hq3⟩ := hc1_du I hI m hm
        have hqsz : ratBitSize q ≤ q.num.natAbs.size + 1 := by rw [ratBitSize_def, hq2, h1_sz]
        exact ⟨q, hq1, hqsz.trans ((Nat.add_le_add_right (hdu_sz _ hq3) 1).trans (by omega))⟩
      · obtain ⟨q, hq1, hq2, hq3⟩ := hc2_du I hI m hm
        have hqsz : ratBitSize q ≤ q.num.natAbs.size + 1 := by rw [ratBitSize_def, hq2, h1_sz]
        exact ⟨q, hq1, hqsz.trans ((Nat.add_le_add_right (hdu_sz _ hq3) 1).trans (by omega))⟩
      · exact (hdu_sz (m v) (hm1_du I hI m hm v)).trans (by omega)
      · exact (hdu_sz (m v) (hm2_du I hI m hm v)).trans (by omega)
    · intro I hI; rw [List.mem_singleton] at hI; subst hI
      exact ⟨hu12Q_bd.1, h1_bd.1, hu12Q_bd.2, h1_bd.2⟩
    · intro I hI
      obtain ⟨j, hj1, hj2, rfl⟩ := hI_pow2 I hI
      exact ⟨(hpow2_bd j hj1 hj2).1, h1_bd.1, (hpow2_bd j hj1 hj2).2, h1_bd.2⟩
    · intro I hI
      obtain ⟨j, hj1, hj2, rfl⟩ := hI_pow1 I hI
      exact ⟨(hpow1_bd j hj1 hj2).1, h1_bd.1, (hpow1_bd j hj1 hj2).2, h1_bd.2⟩
    · have hpow1_1 : (t₁.tpow 1).toPoly = t₁.toPoly := by
        simp [TropTerm.toPoly_mul]
      have hpow2_1 : (t₂.tpow 1).toPoly = t₂.toPoly := by
        simp [TropTerm.toPoly_mul]
      intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · dsimp only [a₂]
        rw [← hpow2_1]
        exact ⟨(hpow2_bd 1 (by decide) hα₂).1, h1_bd.1,
          (hpow2_bd 1 (by decide) hα₂).2, h1_bd.2⟩
      · rcases List.mem_cons.1 hI with rfl | hI
        · dsimp only [w₂]
          exact ⟨fun m hm => let ⟨q, hq, hb⟩ := hC1_b.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
            fun _ h => by simp at h,
            fun m hm v => (hC1_b.2.1 m hm v).trans (by omega), fun _ h => by simp at h⟩
        · rcases List.mem_cons.1 hI with rfl | hI
          · dsimp only [a₁]
            rw [← hpow1_1]
            exact ⟨(hpow1_bd 1 (by decide) hα₁).1, h1_bd.1,
              (hpow1_bd 1 (by decide) hα₁).2, h1_bd.2⟩
          · rw [List.mem_singleton] at hI; subst hI
            dsimp only [w₁]
            exact ⟨fun m hm => let ⟨q, hq, hb⟩ := hC2_b.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
              fun _ h => by simp at h,
              fun m hm v => (hC2_b.2.1 m hm v).trans (by omega), fun _ h => by simp at h⟩

private theorem aff_zero_negTropTerm {V : Type*} (c : ℚ) :
    ((⟨0, c⟩ : AffForm V).negTropTerm.toPoly) = C (ofRat (-c)) := by
  have hm : (⟨0, c⟩ : AffForm V).tropMonom = 0 := by
    ext ⟨u, b⟩
    cases b <;> simp [AffForm.tropMonom_apply_false, AffForm.tropMonom_apply_true,
      posPart_zero, negPart_zero]
  have hc : (⟨0, c⟩ : AffForm V).tropCoeff = -c := by
    simp [AffForm.tropCoeff_def, AffForm.posSum_def]
  rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom, hm, hc, monomial_zero']

private theorem aff_pos1_negTropTerm {V : Type*} (v : V) (c : ℚ) :
    ((⟨Finsupp.single v 1, c⟩ : AffForm V).negTropTerm.toPoly) =
      C (ofRat (-c - 1)) * X (v, false) := by
  classical
  have hm : (⟨Finsupp.single v 1, c⟩ : AffForm V).tropMonom = Finsupp.single (v, false) 1 := by
    ext ⟨u, b⟩
    cases b <;> by_cases huv : v = u <;>
      simp [AffForm.tropMonom_apply_false, AffForm.tropMonom_apply_true, huv, posPart_def,
        negPart_def]
  have hc : (⟨Finsupp.single v 1, c⟩ : AffForm V).tropCoeff = -c - 1 := by
    simp [AffForm.tropCoeff_def, AffForm.posSum_def, Finsupp.support_single, posPart_def]
  rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom, hm, hc, MvPolynomial.X,
    MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

private theorem aff_neg1_negTropTerm {V : Type*} (v : V) (c : ℚ) :
    ((⟨Finsupp.single v (-1), c⟩ : AffForm V).negTropTerm.toPoly) =
      C (ofRat (-c)) * X (v, true) := by
  classical
  have hm : (⟨Finsupp.single v (-1), c⟩ : AffForm V).tropMonom = Finsupp.single (v, true) 1 := by
    ext ⟨u, b⟩
    cases b <;> by_cases huv : v = u <;>
      simp [AffForm.tropMonom_apply_false, AffForm.tropMonom_apply_true, huv, posPart_def,
        negPart_def]
  have hc : (⟨Finsupp.single v (-1), c⟩ : AffForm V).tropCoeff = -c := by
    simp [AffForm.tropCoeff_def, AffForm.posSum_def, Finsupp.support_single, posPart_def]
  rw [AffForm.negTropTerm_def, TropTerm.toPoly_ofRatMonom, hm, hc, MvPolynomial.X,
    MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

/-- **Theorem 23 (Forward Direction)**: every `Res(LP)` refutation `steps` of a CNF formula `φ`
can be polynomially simulated by an `MP-PCR + (⊙RES)` refutation of `bool01Axioms V ∪ cnfToI φ`
in polynomial steps and polynomial coefficient/exponent bit-sizes. -/
theorem theorem23_resLP_to_mpPCR {V : Type*} {φ : CNF V}
    {steps : List (ResLPStep V)} (hC : ResLPComplexity φ steps)
    (href : IsResLPRefutation φ steps) :
    ∃ ls : List (TropIneq (Literal V)),
      IsMPPCRefutation true (bool01Axioms V ∪ cnfToI φ) ls ∧
      ls.length ≤ steps.length * (2 * (max hC.maxVars 1) *
        (8 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 12) +
        3 * hC.maxClauseLen + 4 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 15) + 1 ∧
      mppcTraceBounded (30 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 30)
        (6 * (hC.maxBit + (max hC.maxVars 1).size + 4) + 20) ls := by
  classical
  have hseq_fn : ∀ i : ℕ, ∀ hi : i < steps.length,
      steps[i].sideCond φ ∧
      ∀ p ∈ steps[i].prems, ∃ j : ℕ, ∃ hj : j < i, steps[j].concl = p := by
    cases hst : steps with
    | nil => intro i hi; simp at hi
    | cons hd tl =>
      intro i hi
      have hseq' := href.1
      rw [hst] at hseq'
      simpa [hst] using hseq' i (by simpa [hst] using hi)
  let S : Set (TropIneq (Literal V)) := bool01Axioms V ∪ cnfToI φ
  have hbool : bool01Axioms V ⊆ S := Set.subset_union_left
  have hcnf : cnfToI φ ⊆ S := Set.subset_union_right
  let V0 : ℕ := max hC.maxVars 1
  let B0 : ℕ := hC.maxBit + V0.size + 4
  let perStep : ℕ := 2 * V0 * (8 * B0 + 12) + 3 * hC.maxClauseLen + 4 * B0 + 15
  let bC : ℕ := 30 * B0 + 30
  let bD : ℕ := 6 * B0 + 20
  have hV0_pos : 1 ≤ V0 := le_max_right _ _
  have hV0_max : hC.maxVars ≤ V0 := le_max_left _ _
  have hB0_max : hC.maxBit ≤ B0 := by omega
  have hB0_V : V0.size + 4 ≤ B0 := by omega
  have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
  have h1_sz : (1 : ℕ).size = 1 := by decide
  have hpref_inv : ∀ k : ℕ, k ≤ steps.length →
      ∃ ls : List (TropIneq (Literal V)),
        IsMPPCProof true S ls ∧
        ls.length ≤ k * perStep + 1 ∧
        mppcTraceBounded bC bD ls ∧
        ∀ j : ℕ, (hj : j < k) → ∀ hj_len : j < steps.length,
          ∃ Cj : TropPoly (Literal V),
            IsPosConstBounded B0 Cj ∧
            (Cj + lpClauseToPoly steps[j].concl, 1) ∈ ls := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[(1, 1)], IsMPPCProof.nil.zero_le_zero, by simp, ?_, fun j hj _ => by omega⟩
      intro I hI; rw [List.mem_singleton] at hI; subst hI
      refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩,
        fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩,
        fun m hm v => ?_, fun m hm v => ?_⟩ <;>
      · have hm0 : m = 0 := Finset.mem_singleton.1 (by
          rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
          exact MvPolynomial.support_monomial_subset hm)
        subst hm0; simp
    | succ k ih =>
      obtain ⟨ls, hprf, hlen, hbd, hmem⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < steps.length := hk
      have hstep_mem : steps[k] ∈ steps := List.getElem_mem hk_lt
      obtain ⟨hside, hprems⟩ := hseq_fn k hk_lt
      have hstep_sim : ∃ pref : List (TropIneq (Literal V)), ∃ Ck : TropPoly (Literal V),
          IsMPPCProof true S (pref ++ ls) ∧
          IsPosConstBounded B0 Ck ∧
          (Ck + lpClauseToPoly steps[k].concl, 1) ∈ pref ++ ls ∧
          pref.length ≤ perStep ∧
          mppcTraceBounded bC bD pref := by
        cases hst : steps[k] with
        | init c =>
          rw [hst] at hside
          obtain ⟨hc_len, _⟩ := hC.init_bound c hside
          obtain ⟨pref, hp, hm, hl, hb⟩ := exists_init_derivation hbool hcnf hprf hside
            (hc_len.trans hV0_max) hV0_pos hB0_V
          have hconcl : ((0 : TropPoly (Literal V)) +
              lpClauseToPoly (ResLPStep.init c).concl, (1 : TropPoly (Literal V))) =
              ((clauseToAff c).negTropTerm.toPoly, 1) := by
            simp [ResLPStep.concl_def, lpClauseToPoly_def]
          have hlen_le : pref.length ≤ perStep := by
            have h1 : V0 * (4 * V0.size + 10) + 12 ≤ 2 * V0 * (8 * B0 + 12) + 12 := by
              have : 4 * V0.size + 10 ≤ 2 * (8 * B0 + 12) := by omega
              nlinarith
            omega
          exact ⟨pref, 0, hp, isPosConstBounded_zero B0, by rw [hconcl]; exact hm,
            hlen_le, mppcTraceBounded_mono (by omega) (by omega) hb⟩
        | constNonneg c hc =>
          let lc1 : TropIneq (Literal V) := (C (ofRat (-c)), 0)
          let lc2 : TropIneq (Literal V) := (1, 1)
          let lc3 : TropIneq (Literal V) := (C (ofRat (-c)), 1)
          have h1 : IsMPPCProof true S (lc1 :: ls) := hprf.weak _
          have h2 : IsMPPCProof true S (lc2 :: lc1 :: ls) := h1.zero_le_zero
          have h3 : IsMPPCProof true S (lc3 :: lc2 :: lc1 :: ls) := by
            have hadd := h2.add (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            have hL : (C (ofRat (-c)) : TropPoly (Literal V)) + 1 = C (ofRat (-c)) := by
              have hle : ofRat (-c) ≤ (1 : TropVal) := by
                change ofRat (-c) ≤ ofRat 0
                rw [ofRat_le_ofRat]; linarith
              change C (ofRat (-c)) + C (1 : TropVal) = C (ofRat (-c))
              rw [← C_add]
              congr 1
              exact min_eq_left hle
            simpa [lc1, lc2, lc3, hL, zero_add] using hadd
          have hrb : ratBitSize c ≤ hC.maxBit := by
            have hr := hC.step_rule_bit steps[k] hstep_mem
            rw [hst] at hr; exact hr
          have hconcl : ((0 : TropPoly (Literal V)) +
              lpClauseToPoly (ResLPStep.constNonneg c hc).concl, (1 : TropPoly (Literal V))) =
              lc3 := by
            simp only [ResLPStep.concl_def, lpClauseToPoly_def, List.map_singleton,
              List.sum_singleton,
              zero_add, aff_zero_negTropTerm]
            rfl
          have hbd_lc1 : (∀ m ∈ (C (ofRat (-c)) : TropPoly (Literal V)).support,
                ∃ q : ℚ, (C (ofRat (-c)) : TropPoly (Literal V)).coeff m = ofRat q ∧
                  ratBitSize q ≤ bC) ∧
              (∀ m ∈ (C (ofRat (-c)) : TropPoly (Literal V)).support,
                ∀ v : Literal V, (m v).size ≤ bD) := by
            refine ⟨fun m hm => ?_, fun m hm v => ?_⟩ <;>
            · have hm0 : m = 0 := Finset.mem_singleton.1 (by
                rw [MvPolynomial.C_apply] at hm; exact MvPolynomial.support_monomial_subset hm)
              subst hm0
              · first
                | exact ⟨-c, by simp, by rw [ratBitSize_neg]; omega⟩
                | simp
          have hbd_1 : (∀ m ∈ (1 : TropPoly (Literal V)).support,
                ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
              (∀ m ∈ (1 : TropPoly (Literal V)).support, ∀ v : Literal V, (m v).size ≤ bD) := by
            refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩,
              fun m hm v => ?_⟩
            have hm0 : m = 0 := Finset.mem_singleton.1 (by
              rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
              exact MvPolynomial.support_monomial_subset hm)
            subst hm0; simp
          refine ⟨[lc3, lc2, lc1], 0, h3, isPosConstBounded_zero B0,
            by rw [hconcl]; exact List.mem_cons_self,
            by dsimp only [perStep]; simp, fun I hI => ?_⟩
          rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨hbd_lc1.1, hbd_1.1, hbd_lc1.2, hbd_1.2⟩
          · rcases List.mem_cons.1 hI with rfl | hI
            · exact ⟨hbd_1.1, hbd_1.1, hbd_1.2, hbd_1.2⟩
            · rw [List.mem_singleton] at hI; subst hI
              exact ⟨hbd_lc1.1, fun _ h => by simp [lc1] at h,
                hbd_lc1.2, fun _ h => by simp [lc1] at h⟩
        | boolZeroLe v =>
          obtain ⟨pref, hp, hm, hlen_p, hbd_p⟩ := boolLe_pref_derivation hbool hprf (v, false)
          have heq : ((0 : TropPoly (Literal V)) +
              lpClauseToPoly (ResLPStep.boolZeroLe v).concl, (1 : TropPoly (Literal V))) =
              (C (ofRat (-1 : ℚ)) * X (v, false), 1) := by
            simp only [ResLPStep.concl_def, lpClauseToPoly_def, List.map_singleton,
              List.sum_singleton,
              zero_add, aff_pos1_negTropTerm, neg_zero, zero_sub]
          exact ⟨pref, 0, hp, isPosConstBounded_zero B0, by rw [heq]; exact hm,
            by omega, mppcTraceBounded_mono (by omega) (by omega) hbd_p⟩
        | boolLeOne v =>
          obtain ⟨pref, hp, hm, hlen_p, hbd_p⟩ := boolLe_pref_derivation hbool hprf (v, true)
          have heq : ((0 : TropPoly (Literal V)) +
              lpClauseToPoly (ResLPStep.boolLeOne v).concl, (1 : TropPoly (Literal V))) =
              (C (ofRat (-1 : ℚ)) * X (v, true), 1) := by
            simp only [ResLPStep.concl_def, lpClauseToPoly_def, List.map_singleton,
              List.sum_singleton,
              zero_add, aff_neg1_negTropTerm]
          exact ⟨pref, 0, hp, isPosConstBounded_zero B0, by rw [heq]; exact hm,
            by omega, mppcTraceBounded_mono (by omega) (by omega) hbd_p⟩
        | split v =>
          have hax : (X (v, false) + X (v, true), (1 : TropPoly (Literal V))) ∈ S := by
            rw [add_comm]
            exact hbool (mem_bool01Axioms_add_le (v, true))
          have h1 : IsMPPCProof true S ((X (v, false) + X (v, true), 1) :: ls) := hprf.ax hax
          have heq : ((0 : TropPoly (Literal V)) +
              lpClauseToPoly (ResLPStep.split v).concl, (1 : TropPoly (Literal V))) =
              (X (v, false) + X (v, true), 1) := by
            simp only [ResLPStep.concl_def, lpClauseToPoly_def, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, zero_add,
              aff_pos1_negTropTerm, aff_neg1_negTropTerm, neg_neg, sub_self, neg_zero,
              ofRat_zero, map_one, one_mul]
          refine ⟨[(X (v, false) + X (v, true), 1)], 0, h1, isPosConstBounded_zero B0,
            by rw [heq]; exact List.mem_cons_self,
            by dsimp only [perStep]; simp, ?_⟩
          intro I hI; rw [List.mem_singleton] at hI; subst hI
          have hxv : ∀ u : Literal V,
              (∀ m ∈ (X u : TropPoly (Literal V)).support,
                ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
              (∀ m ∈ (X u : TropPoly (Literal V)).support, ∀ w : Literal V, (m w).size ≤ bD) := by
            intro u
            rw [← TropTerm.toPoly_var]
            have htp := term_pair_mppcTraceBounded
              (t₁ := TropTerm.var u) (t₂ := TropTerm.var u) (V0 := 1) (bC := bC) (bD := bD)
              (by dsimp only [bC, B0]; rw [h1_sz]; omega)
              (by dsimp only [bD, B0]; rw [h1_sz]; omega)
              ⟨0, rfl, by simp⟩ ⟨0, rfl, by simp⟩
              (fun w => by
                classical simp [TropTerm.var_def, Finsupp.single_apply]; split_ifs <;> omega)
              (fun w => by
                classical simp [TropTerm.var_def, Finsupp.single_apply]; split_ifs <;> omega)
            exact ⟨htp.1, htp.2.2.1⟩
          have hs := poly_add_coeff_bounds (bC := bC) (bD := bD) (hxv (v, false)) (hxv (v, true))
          refine ⟨hs.1, fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩, hs.2,
            fun m hm w => ?_⟩
          have hm0 : m = 0 := Finset.mem_singleton.1 (by
            rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
            exact MvPolynomial.support_monomial_subset hm)
          subst hm0; simp
        | weaken prem Δ hsub =>
          rw [hst] at hprems
          obtain ⟨j, hj, hjc⟩ := hprems prem (by simp [ResLPStep.prems_def])
          obtain ⟨Cj, hCj_bd, hj_mem⟩ := hmem j hj (hj.trans hk_lt)
          rw [hjc] at hj_mem
          let wL : TropIneq (Literal V) := (lpClauseToPoly Δ, 0)
          let aL : TropIneq (Literal V) := (Cj + lpClauseToPoly Δ, 1)
          have h1 : IsMPPCProof true S (wL :: ls) := hprf.weak (lpClauseToPoly Δ)
          have h2 : IsMPPCProof true S (aL :: wL :: ls) := by
            have hadd := h1.add List.mem_cons_self (List.mem_cons_of_mem _ hj_mem)
            have heq : (lpClauseToPoly Δ + (Cj + lpClauseToPoly prem),
                (0 : TropPoly (Literal V)) + 1) = aL := by
              rw [zero_add, add_left_comm, lpClauseToPoly_add_sub hsub]
            change IsMPPCProof true S (aL :: wL :: ls)
            rw [← heq]
            exact hadd
          have hΔ_bd := lpClauseToPoly_bounds Δ (V0 := V0) (B0 := B0)
            (fun g hg => (hC.step_vars steps[k] hstep_mem g (by rw [hst]; exact hg)).trans
              hV0_max)
            (fun g hg => (hC.step_coeff_bit steps[k] hstep_mem g
              (by rw [hst]; exact hg)).1.trans hB0_max)
            (fun g hg u => ((hC.step_coeff_bit steps[k] hstep_mem g
              (by rw [hst]; exact hg)).2 u).trans hB0_max)
          have hCj_b := isPosConstBounded_bounds hCj_bd
          have haL_b := poly_add_coeff_bounds (bC := bC) (bD := bD)
            ⟨fun m hm => let ⟨q, hq, hb⟩ := hCj_b.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
             fun m hm u => (hCj_b.2.1 m hm u).trans (by omega)⟩
            ⟨fun m hm => let ⟨q, hq, hb⟩ := hΔ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
             fun m hm u => (hΔ_bd.2.1 m hm u).trans (by omega)⟩
          have h1_b : (∀ m ∈ (1 : TropPoly (Literal V)).support,
                ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ ratBitSize q ≤ bC) ∧
              (∀ m ∈ (1 : TropPoly (Literal V)).support, ∀ w : Literal V, (m w).size ≤ bD) := by
            refine ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, by rw [h0_sz]; omega⟩,
              fun m hm w => ?_⟩
            have hm0 : m = 0 := Finset.mem_singleton.1 (by
              rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
              exact MvPolynomial.support_monomial_subset hm)
            subst hm0; simp
          refine ⟨[aL, wL], Cj, h2, hCj_bd, by simp [aL, ResLPStep.concl_def],
            by dsimp only [perStep]; simp,
            fun I hI => ?_⟩
          rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨haL_b.1, h1_b.1, haL_b.2, h1_b.2⟩
          · rw [List.mem_singleton] at hI; subst hI
            exact ⟨fun m hm => let ⟨q, hq, hb⟩ := hΔ_bd.1 m hm; ⟨q, hq, hb.trans (by omega)⟩,
              fun _ h => by simp [wL] at h,
              fun m hm u => (hΔ_bd.2.1 m hm u).trans (by omega), fun _ h => by simp [wL] at h⟩
        | dropNegConst c hc Γ =>
          rw [hst] at hprems
          obtain ⟨j, hj, hjc⟩ := hprems (⟨0, c⟩ :: Γ) (by simp [ResLPStep.prems_def])
          obtain ⟨Cj, hCj_bd, hj_mem⟩ := hmem j hj (hj.trans hk_lt)
          rw [hjc] at hj_mem
          have hc_bd : ratBitSize c ≤ hC.maxBit := by
            have hr := hC.step_rule_bit steps[k] hstep_mem
            rw [hst] at hr; exact hr
          have hCk : IsPosConstBounded B0 (Cj + C (ofRat (-c))) :=
            isPosConstBounded_add hCj_bd (isPosConstBounded_neg hc (hc_bd.trans hB0_max))
          have heq : ((Cj + C (ofRat (-c))) +
            lpClauseToPoly (ResLPStep.dropNegConst c hc Γ).concl,
              (1 : TropPoly (Literal V))) = (Cj + lpClauseToPoly (⟨0, c⟩ :: Γ), 1) := by
            simp only [ResLPStep.concl_def, lpClauseToPoly_def, List.map_cons, List.sum_cons,
              aff_zero_negTropTerm]
            refine Prod.ext ?_ rfl
            change (Cj + C (ofRat (-c))) + (Γ.map fun f => f.negTropTerm.toPoly).sum =
              Cj + (C (ofRat (-c)) + (Γ.map fun f => f.negTropTerm.toPoly).sum)
            abel
          refine ⟨[], Cj + C (ofRat (-c)), hprf, hCk, by simpa [heq] using hj_mem,
            by simp, fun _ h => by simp at h⟩
        | posRes f₁ f₂ Γ α₁ α₂ hα₁ hα₂ =>
          rw [hst] at hprems
          obtain ⟨j₁, hj₁, hj₁c⟩ := hprems (f₁ :: Γ) (by simp [ResLPStep.prems_def])
          obtain ⟨j₂, hj₂, hj₂c⟩ := hprems (f₂ :: Γ) (by simp [ResLPStep.prems_def])
          obtain ⟨C₁, hC1_bd, hj1_mem⟩ := hmem j₁ hj₁ (hj₁.trans hk_lt)
          obtain ⟨C₂, hC2_bd, hj2_mem⟩ := hmem j₂ hj₂ (hj₂.trans hk_lt)
          rw [hj₁c] at hj1_mem; rw [hj₂c] at hj2_mem
          have hrb := hC.step_rule_bit steps[k] hstep_mem
          rw [hst] at hrb
          obtain ⟨hα₁B, hα₂B, hV1, hV2, hc1, ha1, hc2, ha2⟩ := hrb
          have hconcl_V : (AffForm.add (f₁.smul α₁) (f₂.smul α₂)).coeff.support.card ≤ V0 :=
            (hC.step_vars steps[k] hstep_mem _
              (by rw [hst]; exact List.mem_cons_self)).trans hV0_max
          have hconcl_c : ratBitSize (AffForm.add (f₁.smul α₁) (f₂.smul α₂)).const ≤ B0 :=
            (hC.step_coeff_bit steps[k] hstep_mem _
              (by rw [hst]; exact List.mem_cons_self)).1.trans hB0_max
          have hconcl_a : ∀ v,
              ((AffForm.add (f₁.smul α₁) (f₂.smul α₂)).coeff v).natAbs.size ≤ B0 :=
            fun v => ((hC.step_coeff_bit steps[k] hstep_mem _
              (by rw [hst]; exact List.mem_cons_self)).2 v).trans hB0_max
          have hΓ_len : Γ.length ≤ hC.maxClauseLen := by
            have hl := hC.step_clause_len steps[k] hstep_mem
            rw [hst, ResLPStep.concl_def, List.length_cons] at hl
            omega
          have hΓ_V : ∀ g ∈ Γ, g.coeff.support.card ≤ V0 := fun g hg =>
            (hC.step_vars steps[k] hstep_mem g
              (by rw [hst]; exact List.mem_cons_of_mem _ hg)).trans hV0_max
          have hΓ_c : ∀ g ∈ Γ, ratBitSize g.const ≤ B0 := fun g hg =>
            (hC.step_coeff_bit steps[k] hstep_mem g
              (by rw [hst]; exact List.mem_cons_of_mem _ hg)).1.trans hB0_max
          have hΓ_a : ∀ g ∈ Γ, ∀ v, (g.coeff v).natAbs.size ≤ B0 := fun g hg v =>
            ((hC.step_coeff_bit steps[k] hstep_mem g
              (by rw [hst]; exact List.mem_cons_of_mem _ hg)).2 v).trans hB0_max
          obtain ⟨pref, hp, hm, hl, hb⟩ := step_posRes_derivation hbool hprf f₁ f₂ Γ α₁ α₂ hα₁ hα₂
            hj1_mem hj2_mem hV0_pos (hV1.trans hV0_max) (hV2.trans hV0_max)
            (hc1.trans hB0_max) (hc2.trans hB0_max) (fun v => (ha1 v).trans hB0_max)
            (fun v => (ha2 v).trans hB0_max) (hα₁B.trans hB0_max) (hα₂B.trans hB0_max)
            hconcl_V hconcl_c hconcl_a hΓ_len hΓ_V hΓ_c hΓ_a hC1_bd hC2_bd hB0_V
          refine ⟨pref, C₁ + C₂, hp, isPosConstBounded_add hC1_bd hC2_bd,
            by simp only [ResLPStep.concl_def]; exact hm, hl, hb⟩
      obtain ⟨pref, Ck, hp_prf, hp_Ck, hp_mem, hp_len, hp_bd⟩ := hstep_sim
      refine ⟨pref ++ ls, hp_prf, ?_, mppcTraceBounded_append hp_bd hbd, fun j hj hj_len => ?_⟩
      · simp only [List.length_append, Nat.succ_mul]
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj_lt | rfl
        · obtain ⟨Cj, hCj_bd, hCj_mem⟩ := hmem j hj_lt (hj_lt.trans hk_lt)
          exact ⟨Cj, hCj_bd, List.mem_append_right _ hCj_mem⟩
        · exact ⟨Ck, hp_Ck, hp_mem⟩
  obtain ⟨ls, hprf, hlen, hbd, hmem⟩ := hpref_inv steps.length le_rfl
  obtain ⟨i, hi, hic⟩ := href.2
  obtain ⟨Ci, hCi_bd, hCi_mem⟩ := hmem i hi hi
  have hzero : lpClauseToPoly steps[i].concl = 0 := by rw [hic]; simp [lpClauseToPoly_def]
  rw [hzero, add_zero] at hCi_mem
  have hsucc : strictSucc Ci (1 : TropPoly (Literal V)) := by
    rcases hCi_bd with rfl | ⟨δ, hδ, rfl, _⟩
    · exact strictSucc_zero_left 1
    · rw [strictSucc_iff]
      intro m hm
      have hm0 : m = 0 := Finset.mem_singleton.1 (by
        have hsup := MvPolynomial.mem_support_iff.2 hm
        rw [MvPolynomial.C_apply] at hsup
        exact MvPolynomial.support_monomial_subset hsup)
      subst hm0
      simp only [MvPolynomial.coeff_C, ↓reduceIte, MvPolynomial.coeff_one, ← ofRat_zero,
        ofRat_lt_ofRat]
      exact hδ
  have h0_mem : (0 : Literal V →₀ ℕ) ∈ (1 : TropPoly (Literal V)).support := by
    rw [MvPolynomial.support_one]; exact Finset.mem_singleton_self 0
  exact ⟨ls, ⟨hprf, (Ci, 1), hCi_mem, hsucc, h0_mem⟩, hlen, hbd⟩

end ResLPForwardSim

end Papers.lipics_stacs_2025_8
