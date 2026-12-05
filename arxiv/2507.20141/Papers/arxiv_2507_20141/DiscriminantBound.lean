module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2507_20141.Defs
public import TauCeti.FieldTheory.Minpoly.Primitive

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Multiplicity
import Papers.arxiv_2507_20141.ArchimedeanDiscriminant
import Papers.arxiv_2507_20141.PadicValuation
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Local and Global $p$-adic Discriminant Valuation Lower Bounds

This module proves the single-local-field and multi-field $p$-adic discriminant lower bounds
for the primitive minimal polynomial `TauCeti.primitiveMinpoly α` of an algebraic number $\alpha$,
as used in Section 3 of Anup B. Dixit and Sushant Kala, *A $p$-adic criterion for Lehmer's
conjecture* (`arXiv:2507.20141`).

## Main declarations

* `Papers.arxiv_2507_20141.padicValInt_discr_primitiveMinpoly_ge_single` and
  `Papers.arxiv_2507_20141.padicValInt_discr_primitiveMinpoly_ge_single_natDegree`:
  single-field lower bounds on `ord_p(D(m_α))` in terms of `|S_K(α)|` and `q_K`.
* `Papers.arxiv_2507_20141.padicValInt_discr_primitiveMinpoly_ge_multi_fiber` and
  `Papers.arxiv_2507_20141.padicValInt_discr_primitiveMinpoly_ge_multi`: multi-field lower
  bounds on `ord_p(D(m_α))` over `K ∈ Q_{p, α}` for algebraic integers $\alpha$.
* `Papers.arxiv_2507_20141.padicValInt_mul_log_le_log_abs`: single-prime bound
  `(padicValInt p D : ℝ) * Real.log p ≤ Real.log |D|`.
* `Papers.arxiv_2507_20141.log_abs_discr_primitiveMinpoly_ge_multi_fiber` and
  `Papers.arxiv_2507_20141.log_abs_discr_primitiveMinpoly_ge_multi`: global lower bounds on
  `log |D(m_α)|` summed over any finite set of primes `P`.
* `Papers.arxiv_2507_20141.localDegree_le_natDegree_of_mem_generatedLocalFields` and
  `Papers.arxiv_2507_20141.multiPrime_summand_eq_zero_of_natDegree_sq_le`: degree bound and
  finite-support threshold `p ≥ deg(α)^2` for multi-prime sums.

## Source correspondence

* Section 3 (`p-adic.tex`, lines 308–371 and 425–492):
  Equations `\ref{eqn-1}`, `\ref{eqn-11}`, `\ref{disc-inequality}`, `\ref{A}`, and `\ref{B}`
  with the fiber correction replacing `|S_K(α)|` by `|E_K(α)|` where needed.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in intermediate proof steps of
Theorem `\ref{Main Theorem 3}` equating `|E_K(α)|` with `|S_K(α)|`.
-/

public section
noncomputable section

open scoped Polynomial ValuativeRel IsLocalRing

namespace Papers.arxiv_2507_20141

section LocalAndGlobalDiscriminant

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

private lemma fin_strictMono_val_le {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f) (i : Fin n) :
    (i : ℕ) ≤ f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk1 : k < n + 1 := Nat.lt_of_succ_lt hk
      have hprev := ih (fun j : Fin n ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun a b hab ↦ hf hab) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hlt : f ⟨k, hk1⟩ < f ⟨k + 1, hk⟩ := hf (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private lemma sum_nat_ge_range_card (A : Finset ℕ) :
    ∑ k ∈ Finset.range A.card, k ≤ ∑ a ∈ A, a := by
  let e := A.orderIsoOfFin rfl
  have h1 : ∑ a ∈ A, a = ∑ i : Fin A.card, (e i : ℕ) :=
    (Finset.sum_bij (fun i _ ↦ (e i : ℕ)) (fun i _ ↦ (e i).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun a ha ↦ ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmono : StrictMono (fun k : Fin A.card ↦ (e k : ℕ)) := fun a b hab ↦ e.lt_iff_lt.mpr hab
  exact fin_strictMono_val_le (fun k ↦ (e k : ℕ)) hmono i

private lemma two_mul_sum_range_eq (m : ℕ) :
    (2 : ℝ) * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma ordered_conjugate_enum {α : Kbar} :
    ∃ σ : Fin (minpoly ℚ α).natDegree ≃ conjugateSet α,
      ∀ i j : Fin (minpoly ℚ α).natDegree, i ≤ j →
        padicValAlgCl p (ip (σ j)) ≤ padicValAlgCl p (ip (σ i)) := by
  classical
  let w : conjugateSet α → ℝ := fun a ↦ padicValAlgCl p (ip a)
  let e0 : conjugateSet α ≃ Fin (Fintype.card (conjugateSet α)) :=
    Fintype.equivFin (conjugateSet α)
  let r : conjugateSet α → conjugateSet α → Prop :=
    fun a b ↦ w b < w a ∨ (w b = w a ∧ e0 a ≤ e0 b)
  have hr_refl : Std.Refl r := ⟨fun _ ↦ Or.inr ⟨rfl, le_rfl⟩⟩
  have hr_trans : IsTrans (conjugateSet α) r :=
    ⟨fun a b c hab hbc ↦ by
      rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
      · exact Or.inl (hbc.trans hab)
      · exact Or.inl (hbc1 ▸ hab)
      · exact Or.inl (hab1 ▸ hbc)
      · exact Or.inr ⟨hbc1.trans hab1, hab2.trans hbc2⟩⟩
  have hr_anti : Std.Antisymm r :=
    ⟨fun a b hab hba ↦ by
      rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
      · exact absurd (hab.trans hba) (lt_irrefl _)
      · exact absurd hab (by linarith)
      · exact absurd hba (by linarith)
      · exact e0.injective (le_antisymm hab2 hba2)⟩
  have hr_tot : Std.Total r :=
    ⟨fun a b ↦ by
      rcases lt_trichotomy (w b) (w a) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total (e0 a) (e0 b) with h2 | h2
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
      · exact Or.inr (Or.inl h)⟩
  let _ := hr_refl
  let _ := hr_trans
  let _ := hr_anti
  let _ := hr_tot
  let L : List (conjugateSet α) := (Finset.univ : Finset (conjugateSet α)).sort r
  have hlen : L.length = (minpoly ℚ α).natDegree := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_coe, card_conjugateSet_eq_natDegree α]
  have hnd : L.Nodup := Finset.sort_nodup (s := Finset.univ) (r := r)
  have hmem : ∀ a : conjugateSet α, a ∈ L := fun a ↦
    (Finset.mem_sort r).mpr (Finset.mem_univ a)
  have hbij : Function.Bijective (fun i : Fin L.length ↦ L[i.1]) := by
    constructor
    · intro i j hij
      exact Fin.ext (hnd.getElem_inj_iff.mp hij)
    · intro a
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hmem a)
      exact ⟨⟨k, hk⟩, hget⟩
  let σ0 : Fin L.length ≃ conjugateSet α :=
    Equiv.ofBijective (fun i : Fin L.length ↦ L[i.1]) hbij
  let σ : Fin (minpoly ℚ α).natDegree ≃ conjugateSet α := (finCongr hlen).symm.trans σ0
  refine ⟨σ, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hsorted : L.Pairwise r := Finset.pairwise_sort Finset.univ r
    have hlt' : (finCongr hlen).symm i < (finCongr hlen).symm j := hlt
    have hrel : r (L[((finCongr hlen).symm i).1]) (L[((finCongr hlen).symm j).1]) :=
      List.pairwise_iff_getElem.mp hsorted _ _ _ _ hlt'
    change w (σ j) < w (σ i) ∨ (w (σ j) = w (σ i) ∧ _) at hrel
    rcases hrel with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

private theorem master_padicValInt_discr_bound {α : Kbar} (hα : IsAlgebraic ℚ α) :
    ∃ (σ : Fin (minpoly ℚ α).natDegree ≃ conjugateSet α) (r : ℕ),
      r ≤ (minpoly ℚ α).natDegree ∧
      (∀ i : Fin (minpoly ℚ α).natDegree,
        ((i : ℕ) < r ↔ 0 ≤ padicValAlgCl p (ip (σ i)))) ∧
      (∀ i j : Fin (minpoly ℚ α).natDegree, i ≤ j →
        padicValAlgCl p (ip (σ j)) ≤ padicValAlgCl p (ip (σ i))) ∧
      (2 * ∑ i : Fin (minpoly ℚ α).natDegree,
          ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin (minpoly ℚ α).natDegree ↦ (j : ℕ) < r),
            padicValAlgCl p (ip (σ i) - ip (σ j)) +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (minpoly ℚ α).natDegree ↦ r ≤ (j : ℕ)),
          (((minpoly ℚ α).natDegree - 1 - (j : ℕ) : ℕ) : ℝ) *
            (-padicValAlgCl p (ip (σ j))) ≤
        (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ)) := by
  classical
  let d : ℕ := (minpoly ℚ α).natDegree
  obtain ⟨σ, hσ_anti⟩ := ordered_conjugate_enum p ip
  let w : Fin d → ℝ := fun i ↦ padicValAlgCl p (ip (σ i))
  let S_pos : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 ≤ w i
  let r : ℕ := S_pos.card
  have hr_le : r ≤ d := (Finset.card_le_univ S_pos).trans_eq (Fintype.card_fin d)
  have hS_eq : S_pos = Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < r := by
    ext i
    simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra hlt
      push Not at hlt
      have hsub : Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) ≤ (i : ℕ)) ⊆ S_pos := by
        intro k hk
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hi.trans (hσ_anti k i hk)
      have hcard := Finset.card_le_card hsub
      have hcard_Iic : (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) ≤ (i : ℕ))).card =
          (i : ℕ) + 1 := by
        rw [show (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) ≤ (i : ℕ))) = Finset.Iic i by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          exact Fin.le_def, Fin.card_Iic]
      rw [hcard_Iic] at hcard
      change (i : ℕ) + 1 ≤ r at hcard
      omega
    · intro hi
      by_contra hneg
      push Not at hneg
      have hsub : S_pos ⊆ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ)) := by
        intro k hk
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hki
        push Not at hki
        exact hneg.not_ge (hk.trans (hσ_anti i k hki))
      have hcard := Finset.card_le_card hsub
      have hcard_Iio : (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ))).card =
          (i : ℕ) := by
        rw [show (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ))) = Finset.Iio i by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          exact Fin.lt_def, Fin.card_Iio]
      rw [hcard_Iio] at hcard
      change r ≤ (i : ℕ) at hcard
      omega
  have hr_iff : ∀ i : Fin d, (i : ℕ) < r ↔ 0 ≤ w i := fun i ↦ by
    have h := Finset.ext_iff.mp hS_eq i
    simpa [S_pos] using h.symm
  refine ⟨σ, r, hr_le, hr_iff, hσ_anti, ?_⟩
  let R := AlgebraicClosure ℚ_[p]
  let m : ℤ[X] := TauCeti.primitiveMinpoly α
  let ρ : Fin d → R := fun i ↦ ip (σ i)
  have hdiscr_ne : m.discr ≠ 0 := discr_primitiveMinpoly_ne_zero hα
  have hlc_ne : (m.leadingCoeff : R) ≠ 0 :=
    Int.cast_ne_zero.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne'
  have hρ_inj : Function.Injective ρ := fun i j hij ↦ σ.injective (Subtype.ext (ip.injective hij))
  have hdeg_m : m.natDegree = d := TauCeti.natDegree_primitiveMinpoly α
  let ρ' : Fin m.natDegree → R := ρ ∘ finCongr hdeg_m
  have hsplit : ((minpoly ℚ α).map (algebraMap ℚ R)).Splits := IsAlgClosed.splits _
  have hcomp : algebraMap ℤ R = (algebraMap ℚ R).comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  have hnd_Kbar : ((minpoly ℚ α).aroots Kbar).Nodup :=
    Polynomial.nodup_roots (minpoly.irreducible hα.isIntegral).separable.map
  have haroots_R : (minpoly ℚ α).aroots R = Finset.univ.val.map ρ' := by
    have h1 : Finset.univ.val.map ρ' = (conjugateSet α).val.map ip := by
      have hρ' : (Finset.univ : Finset (Fin m.natDegree)).val.map ρ' =
          (Finset.univ : Finset (Fin d)).val.map ρ := by
        rw [← Multiset.map_map]
        congr 1
        exact Multiset.map_univ_val_equiv (finCongr hdeg_m)
      rw [hρ']
      have hσ : (Finset.univ : Finset (Fin d)).val.map (fun i ↦ (σ i : Kbar)) =
          (conjugateSet α).val := by
        have hsub : (Finset.univ : Finset (Fin d)).val.map σ =
            (Finset.univ : Finset (conjugateSet α)).val :=
          Multiset.map_univ_val_equiv σ
        have hcomp_val : (fun i : Fin d ↦ (σ i : Kbar)) = Subtype.val ∘ ⇑σ := rfl
        rw [hcomp_val, ← Multiset.map_map, hsub]
        have hmap := congrArg Finset.val (Finset.attach_map_val (s := conjugateSet α))
        simpa [Finset.univ_eq_attach] using hmap
      rw [← hσ, Multiset.map_map]
      rfl
    rw [h1]
    have hval : (conjugateSet α).val = (minpoly ℚ α).aroots Kbar := by
      rw [conjugateSet_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd_Kbar]
    rw [hval]
    refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
    · refine (Multiset.le_iff_subset (hnd_Kbar.map ip.injective)).mpr ?_
      intro z hz
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hz
      rw [Polynomial.mem_aroots] at hβ ⊢
      refine ⟨hβ.1, ?_⟩
      have h0 := congrArg ip hβ.2
      rw [map_zero] at h0
      simpa [Polynomial.aeval_algHom_apply] using h0
    · rw [Multiset.card_map, ← Multiset.toFinset_card_of_nodup hnd_Kbar,
        ← conjugateSet_def, card_conjugateSet_eq_natDegree α,
        Polynomial.aroots_def, ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have henum : Polynomial.IsRootEnumeration m ρ' := by
    rw [Polynomial.isRootEnumeration_iff, hcomp, ← Polynomial.map_map,
      TauCeti.map_primitiveMinpoly hα, Polynomial.map_mul, Polynomial.map_C]
    have hlc_q : ((algebraMap ℚ R) ((m.leadingCoeff : ℤ) : ℚ)) = (m.leadingCoeff : R) := by simp
    rw [hlc_q, Polynomial.roots_C_mul _ hlc_ne, ← Polynomial.aroots_def, haroots_R]
  have hdiscr_prod := Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq henum
  simp only [eq_intCast] at hdiscr_prod
  have hprod_reidx :
      (∏ i : Fin m.natDegree, ∏ j ∈ Finset.Ioi i, (ρ' i - ρ' j) ^ 2) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (ρ i - ρ j) ^ 2 := by
    refine Finset.prod_bij (fun i _ ↦ finCongr hdeg_m i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (finCongr hdeg_m).injective h)
      (fun i _ ↦ ⟨(finCongr hdeg_m).symm i, Finset.mem_univ _, by simp⟩)
      fun i _ ↦ ?_
    refine Finset.prod_bij (fun j _ ↦ finCongr hdeg_m j)
      (fun j hj ↦ Finset.mem_Ioi.mpr (show i < j from Finset.mem_Ioi.mp hj))
      (fun _ _ _ _ h ↦ (finCongr hdeg_m).injective h)
      (fun j hj ↦ ⟨(finCongr hdeg_m).symm j,
        Finset.mem_Ioi.mpr (show (finCongr hdeg_m) i < j from Finset.mem_Ioi.mp hj), by simp⟩)
      fun j _ ↦ by simp [ρ']
  have hdiscr_prod' : (m.discr : R) =
      (m.leadingCoeff : R) ^ (2 * d - 2) *
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (ρ i - ρ j) ^ 2 := by
    rw [hdiscr_prod, hprod_reidx]
    simp only [hdeg_m]
  have hdiff_ne : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i, (ρ i - ρ j) ^ 2 ≠ 0 := fun i j hj ↦
    pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hρ_inj h))
  have hval_discr : (padicValInt p m.discr : ℝ) =
      ((2 * d - 2 : ℕ) : ℝ) * padicValAlgCl p (m.leadingCoeff : R) +
        2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, padicValAlgCl p (ρ i - ρ j) := by
    rw [← padicValAlgCl_intCast p hdiscr_ne, hdiscr_prod',
      padicValAlgCl_mul p (pow_ne_zero _ hlc_ne)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hdiff_ne i)),
      padicValAlgCl_pow p hlc_ne,
      padicValAlgCl_prod p _ _ fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hdiff_ne i)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [padicValAlgCl_prod p _ _ (hdiff_ne i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [padicValAlgCl_pow p (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hρ_inj h)) 2]
    push_cast
    ring
  have hsplit_pairs :
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, padicValAlgCl p (ρ i - ρ j) =
        (∑ i : Fin d, ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
          padicValAlgCl p (ρ i - ρ j)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
            ∑ i ∈ Finset.Iio j, padicValAlgCl p (ρ i - ρ j) := by
    have h1 : ∀ i : Fin d, ∑ j ∈ Finset.Ioi i, padicValAlgCl p (ρ i - ρ j) =
        (∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
          padicValAlgCl p (ρ i - ρ j)) +
          ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ ¬ (j : ℕ) < r),
            padicValAlgCl p (ρ i - ρ j) := fun i ↦
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    simp only [not_lt]
    exact Finset.sum_comm' fun i j ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_univ, true_and]
  have hneg_pair_ge : ∀ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
      ((j : ℕ) : ℝ) * w j ≤ ∑ i ∈ Finset.Iio j, padicValAlgCl p (ρ i - ρ j) := by
    intro j _
    calc ((j : ℕ) : ℝ) * w j
        = ∑ _i ∈ Finset.Iio j, w j := by simp [Fin.card_Iio]
      _ ≤ ∑ i ∈ Finset.Iio j, padicValAlgCl p (ρ i - ρ j) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i < j := Finset.mem_Iio.mp hi
          have hne : ρ i ≠ ρ j := fun h ↦ hij.ne (hρ_inj h)
          calc w j = min (w i) (w j) := (min_eq_right (hσ_anti i j hij.le)).symm
            _ ≤ padicValAlgCl p (ρ i - ρ j) := min_padicValAlgCl_le_sub p hne
  have hgauss := padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero p ip hα
  have hsum_min : ∑ β ∈ conjugateSet α, min 0 (padicValAlgCl p (ip β)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), w j := by
    rw [← Finset.sum_bij (fun i _ ↦ (σ i : Kbar)) (fun i _ ↦ (σ i).2)
      (fun _ _ _ _ h ↦ σ.injective (Subtype.ext h))
      (fun β hβ ↦ ⟨σ.symm ⟨β, hβ⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ r ≤ (j : ℕ))]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), min 0 (w j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), w j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : ¬ (j : ℕ) < r := not_lt.mpr (Finset.mem_filter.mp hj).2
      have hwj : w j < 0 := lt_of_not_ge ((hr_iff j).not.mp hjr)
      exact min_eq_right hwj.le
    have hzero2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ r ≤ (j : ℕ)), min 0 (w j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjr : (j : ℕ) < r := lt_of_not_ge (Finset.mem_filter.mp hj).2
      exact min_eq_left ((hr_iff j).mp hjr)
    rw [hzero, hzero2, add_zero]
  rw [hsum_min] at hgauss
  have hlc_eq : padicValAlgCl p (m.leadingCoeff : R) =
      -∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), w j :=
    eq_neg_of_add_eq_zero_left hgauss
  have hd_ge_one : 1 ≤ d := minpoly.natDegree_pos hα.isIntegral
  have h2d_cast : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    have : 2 ≤ 2 * d := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  rw [hval_discr, hsplit_pairs, hlc_eq, h2d_cast]
  have hcomb : (2 * (d : ℝ) - 2) *
        (-∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), w j) +
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), ((j : ℕ) : ℝ) * w j =
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
          ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-w j) := by
    have hneg_mul : (2 * (d : ℝ) - 2) *
          (-∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)), w j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
          (-(2 * (d : ℝ) - 2)) * w j := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htwo_mul : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
          ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-w j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
          2 * (((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-w j)) := Finset.mul_sum _ _ _
    rw [Finset.mul_sum, hneg_mul, htwo_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) ≤ d - 1 := by have := j.isLt; omega
    rw [Nat.cast_sub hj_le, Nat.cast_sub hd_ge_one]
    push_cast
    ring
  linarith [Finset.sum_le_sum hneg_pair_ge]

private lemma residue_fiber_pair_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (res : ι → κ) (c : ℝ)
    (f : ι → ι → ℝ)
    (hf_nonneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ f i j)
    (hf : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → res i = res j → c ≤ f i j) :
    c * ∑ x : κ, ((S.filter fun i ↦ res i = x).card : ℝ) *
        (((S.filter fun i ↦ res i = x).card : ℝ) - 1) ≤
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j := by
  classical
  have hpart : ∑ x : κ, ∑ i ∈ S.filter (fun i ↦ res i = x),
        ∑ j ∈ S.filter (fun j ↦ res j = x ∧ i ≠ j), f i j ≤
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j := by
    have hsplit_i : ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j =
        ∑ x : κ, ∑ i ∈ S.filter (fun i ↦ res i = x),
          ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j := by
      have hcomm : (∑ x : κ, ∑ i ∈ S.filter (fun i ↦ res i = x),
          ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j) =
          ∑ i ∈ S, ∑ _x ∈ Finset.univ.filter (fun x : κ ↦ res i = x),
            ∑ j ∈ S.filter (fun j ↦ i ≠ j), f i j := by
        refine Finset.sum_comm' fun x i ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hx, hi⟩ ↦ ⟨hi, hx⟩, fun ⟨hi, hx⟩ ↦ ⟨hx, hi⟩⟩
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsing : Finset.univ.filter (fun x : κ ↦ res i = x) = {res i} := by
        ext x
        simp [eq_comm]
      rw [hsing, Finset.sum_singleton]
    rw [hsplit_i]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i hi ↦ ?_
    have hiF := Finset.mem_filter.mp hi
    have hsub : (S.filter fun j ↦ res j = x ∧ i ≠ j) ⊆ (S.filter fun j ↦ i ≠ j) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.2⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ ?_
    simp only [Finset.mem_filter] at hj
    exact hf_nonneg i hiF.1 j hj.1 hj.2
  have hfib : ∀ x : κ,
      c * (((S.filter fun i ↦ res i = x).card : ℝ) *
        (((S.filter fun i ↦ res i = x).card : ℝ) - 1)) ≤
        ∑ i ∈ S.filter (fun i ↦ res i = x),
          ∑ j ∈ S.filter (fun j ↦ res j = x ∧ i ≠ j), f i j := by
    intro x
    let Fx := S.filter fun i ↦ res i = x
    have hinner : ∀ i ∈ Fx,
        c * ((Fx.card : ℝ) - 1) ≤ ∑ j ∈ S.filter (fun j ↦ res j = x ∧ i ≠ j), f i j := by
      intro i hi
      have hset : (S.filter fun j ↦ res j = x ∧ i ≠ j) = Fx.erase i := by
        ext j
        simp only [Fx, Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hset]
      calc c * ((Fx.card : ℝ) - 1)
          = ∑ _j ∈ Fx.erase i, c := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
              Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one, mul_comm]
        _ ≤ ∑ j ∈ Fx.erase i, f i j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' := Finset.mem_erase.mp hj
            have hiF := Finset.mem_filter.mp hi
            have hjF := Finset.mem_filter.mp hj'.2
            exact hf i hiF.1 j hjF.1 hj'.1.symm (hiF.2.trans hjF.2.symm)
    rw [← mul_assoc]
    calc (c * (Fx.card : ℝ)) * ((Fx.card : ℝ) - 1)
        = ∑ _i ∈ Fx, c * ((Fx.card : ℝ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Fx, ∑ j ∈ S.filter (fun j ↦ res j = x ∧ i ≠ j), f i j :=
          Finset.sum_le_sum hinner
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun x _ ↦ hfib x).trans hpart

private lemma symm_ordered_pair_sum {d : ℕ} (I : Finset (Fin d)) (f : Fin d → Fin d → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i ≠ j), f i j =
      2 * ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), f i j := by
  have hsplit : ∀ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i ≠ j), f i j =
      (∑ j ∈ I.filter (fun j ↦ i < j), f i j) +
        ∑ j ∈ I.filter (fun j ↦ j < i), f i j := fun i _ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (I.filter fun j ↦ i ≠ j) (fun j ↦ i < j)]
    congr 1
    · refine Finset.sum_congr (by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hj, _⟩, hij⟩ ↦ ⟨hj, hij⟩, fun ⟨hj, hij⟩ ↦ ⟨⟨hj, hij.ne⟩, hij⟩⟩)
        fun _ _ ↦ rfl
    · refine Finset.sum_congr (by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hj, hne⟩, hnot⟩ ↦ ⟨hj, lt_of_le_of_ne (le_of_not_gt hnot) hne.symm⟩,
          fun ⟨hj, hlt⟩ ↦ ⟨⟨hj, hlt.ne'⟩, not_lt.mpr hlt.le⟩⟩) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, two_mul]
  congr 1
  calc ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ j < i), f i j
      = ∑ j ∈ I, ∑ i ∈ I.filter (fun i ↦ j < i), f i j := by
        refine Finset.sum_comm' fun i j ↦ ?_
        simp only [Finset.mem_filter]
        tauto
    _ = ∑ j ∈ I, ∑ i ∈ I.filter (fun i ↦ j < i), f j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hf i j

omit [IsAlgClosed Kbar] in
private lemma local_integral_residue_bound
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [FiniteDimensional ℚ_[p] K]
    {α : Kbar} {d : ℕ} (σ : Fin d ≃ conjugateSet α)
    (I : Finset (Fin d))
    (hI_in : ∀ i ∈ I, ip (σ i) ∈ K)
    (hI_int : ∀ i ∈ I, 0 ≤ padicValAlgCl p (ip (σ i))) :
    ∃ (κ : Type) (inst : Fintype κ) (N : κ → ℕ),
      (@Fintype.card κ inst : ℝ) = (localResidueCard p K : ℝ) ∧
      @Finset.sum κ ℕ _ (@Finset.univ κ inst) N = I.card ∧
      (1 / (localRamificationIndex p K : ℝ)) *
        @Finset.sum κ ℝ _ (@Finset.univ κ inst)
          (fun x ↦ (N x : ℝ) * ((N x : ℝ) - 1)) ≤
        2 * ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j)) := by
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  obtain ⟨instFT⟩ : Nonempty (Fintype 𝓀[K]) := ⟨Fintype.ofFinite _⟩
  let _ := instFT
  obtain ⟨decK⟩ : Nonempty (DecidableEq 𝓀[K]) := ⟨Classical.decEq _⟩
  let _ := decK
  let res : Fin d → 𝓀[K] := fun i ↦
    if hi : i ∈ I then
      IsLocalRing.residue 𝒪[K]
        ⟨⟨ip (σ i), hI_in i hi⟩, mem_integer_of_padicValAlgCl_nonneg p (hI_int i hi)⟩
    else 0
  let N : 𝓀[K] → ℕ := fun x ↦ (I.filter fun i ↦ res i = x).card
  have hq_eq : (Fintype.card 𝓀[K] : ℝ) = (localResidueCard p K : ℝ) := by
    have hc := natCard_residueField_eq_localResidueCard p K
    dsimp only at hc
    rw [Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc
  have hsum_N : ∑ x : 𝓀[K], N x = I.card :=
    (Finset.card_eq_sum_card_fiberwise (f := res) (s := I) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsymm := symm_ordered_pair_sum I (fun i j ↦ padicValAlgCl p (ip (σ i) - ip (σ j)))
    fun i j ↦ by rw [← neg_sub, padicValAlgCl_neg]
  have hbound := residue_fiber_pair_sum I res (1 / (localRamificationIndex p K : ℝ))
    (fun i j ↦ padicValAlgCl p (ip (σ i) - ip (σ j)))
    (by
      intro i hi j hj hne
      have hval_ne : ip (σ i) ≠ ip (σ j) := fun h ↦
        hne (σ.injective (Subtype.ext (ip.injective h)))
      exact (le_min (hI_int i hi) (hI_int j hj)).trans (min_padicValAlgCl_le_sub p hval_ne))
    (by
      intro i hi j hj hne hres_eq
      let xi : K := ⟨ip (σ i), hI_in i hi⟩
      let xj : K := ⟨ip (σ j), hI_in j hj⟩
      have hval_ne : xi ≠ xj := fun h ↦
        hne (σ.injective (Subtype.ext (ip.injective (congrArg Subtype.val h))))
      have hres_eq' : IsLocalRing.residue 𝒪[K]
          ⟨xi, mem_integer_of_padicValAlgCl_nonneg p (hI_int i hi)⟩ =
          IsLocalRing.residue 𝒪[K]
          ⟨xj, mem_integer_of_padicValAlgCl_nonneg p (hI_int j hj)⟩ := by
        dsimp only [res] at hres_eq
        rwa [dite_eq_left hi, dite_eq_left hj] at hres_eq
      exact one_div_localRamificationIndex_le_padicValAlgCl_sub p (x := xi) (y := xj)
        (hI_int i hi) (hI_int j hj) hval_ne hres_eq')
  rw [hsymm] at hbound
  exact ⟨𝓀[K], instFT, N, hq_eq, hsum_N, hbound⟩

/-- Local discriminant lower bound for a single finite extension `K / ℚ_[p]`:
`((s ^ 2 / (q + 1)) - s) / e ≤ padicValInt p (TauCeti.primitiveMinpoly α).discr`, where
`s = (inLocalFieldSet p ip K α).card`, `e = localRamificationIndex p K`, and
`q = localResidueCard p K`. -/
theorem padicValInt_discr_primitiveMinpoly_ge_single
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    (((inLocalFieldSet p ip K α).card : ℝ) ^ 2 / ((localResidueCard p K : ℝ) + 1) -
        ((inLocalFieldSet p ip K α).card : ℝ)) /
      (localRamificationIndex p K : ℝ) ≤
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
  classical
  obtain ⟨σ, r, _, hr_iff, hσ_anti, hmaster⟩ := master_padicValInt_discr_bound p ip hα
  let d : ℕ := (minpoly ℚ α).natDegree
  let IK : Finset (Fin d) :=
    Finset.univ.filter fun i : Fin d ↦ (σ i : Kbar) ∈ inLocalFieldSet p ip K α
  have hIK_card : IK.card = (inLocalFieldSet p ip K α).card := by
    refine Finset.card_bij (fun i _ ↦ (σ i : Kbar))
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ σ.injective (Subtype.ext h))
      (fun β hβ ↦ ⟨σ.symm ⟨β, inLocalFieldSet_subset p ip K α hβ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hβ⟩, by simp⟩)
  let I_int : Finset (Fin d) := IK.filter fun i : Fin d ↦ (i : ℕ) < r
  let I_nonint : Finset (Fin d) := IK.filter fun i : Fin d ↦ ¬ (i : ℕ) < r
  have hI_card : I_int.card + I_nonint.card = IK.card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin d ↦ (i : ℕ) < r) (s := IK)
  have hI_in : ∀ i ∈ IK, ip (σ i) ∈ K := fun i hi ↦
    (mem_inLocalFieldSet_iff p ip K α (σ i)).mp (Finset.mem_filter.mp hi).2 |>.2
  have hI_int : ∀ i ∈ I_int, 0 ≤ padicValAlgCl p (ip (σ i)) := fun i hi ↦
    (hr_iff i).mp (Finset.mem_filter.mp hi).2
  obtain ⟨κ, hFT, N, hq_eq, hsum_N, hclust⟩ := local_integral_residue_bound p ip σ I_int
    (fun i hi ↦ hI_in i (Finset.filter_subset _ _ hi)) hI_int
  have hpart1 :
      (1 / (localRamificationIndex p K : ℝ)) *
          @Finset.sum κ ℝ _ (@Finset.univ κ hFT)
            (fun x ↦ (N x : ℝ) * ((N x : ℝ) - 1)) ≤
        2 * ∑ i : Fin d,
          ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
            padicValAlgCl p (ip (σ i) - ip (σ j)) := by
    refine hclust.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_int) fun i _ _ ↦
        Finset.sum_nonneg fun j hj ↦ ?_)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioi] at hj ⊢
      exact ⟨hj.2, (Finset.mem_filter.mp hj.1).2⟩
    · intro j hj _
      simp only [Finset.mem_filter, Finset.mem_Ioi] at hj
      have hwj : 0 ≤ padicValAlgCl p (ip (σ j)) := (hr_iff j).mp hj.2
      have hne : ip (σ i) ≠ ip (σ j) := fun h ↦
        hj.1.ne (σ.injective (Subtype.ext (ip.injective h)))
      exact hwj.trans ((min_eq_right (hσ_anti i j hj.1.le)).symm.trans_le
        (min_padicValAlgCl_le_sub p hne))
    · simp only [Finset.mem_filter, Finset.mem_Ioi] at hj
      have hwj : 0 ≤ padicValAlgCl p (ip (σ j)) := (hr_iff j).mp hj.2
      have hne : ip (σ i) ≠ ip (σ j) := fun h ↦
        hj.1.ne (σ.injective (Subtype.ext (ip.injective h)))
      exact hwj.trans ((min_eq_right (hσ_anti i j hj.1.le)).symm.trans_le
        (min_padicValAlgCl_le_sub p hne))
  have hpart2 :
      (1 / (localRamificationIndex p K : ℝ)) *
        ((I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1)) ≤
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
          ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j))) := by
    let e := localRamificationIndex p K
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (localRamificationIndex_pos p K)
    let A : Finset ℕ := I_nonint.image fun j : Fin d ↦ d - 1 - (j : ℕ)
    have hinj : Set.InjOn (fun j : Fin d ↦ d - 1 - (j : ℕ)) I_nonint := by
      intro j₁ _ j₂ _ h
      dsimp only at h
      have h1 : (j₁ : ℕ) ≤ d - 1 := by have := j₁.isLt; omega
      have h2 : (j₂ : ℕ) ≤ d - 1 := by have := j₂.isLt; omega
      exact Fin.ext (by omega)
    have hA_card : A.card = I_nonint.card := Finset.card_image_of_injOn hinj
    have hsum_A : (I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1) ≤
        2 * ∑ j ∈ I_nonint, ((d - 1 - (j : ℕ) : ℕ) : ℝ) := by
      rw [← hA_card, ← two_mul_sum_range_eq]
      have hnat : ∑ k ∈ Finset.range A.card, k ≤ ∑ a ∈ A, a := sum_nat_ge_range_card A
      have hle : (∑ k ∈ Finset.range A.card, (k : ℝ)) ≤ ∑ a ∈ A, (a : ℝ) := by
        have hc : ((∑ k ∈ Finset.range A.card, k : ℕ) : ℝ) ≤ ((∑ a ∈ A, a : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa using hc
      rw [Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)] at hle
      exact mul_le_mul_of_nonneg_left hle zero_le_two
    have hterm_ge : ∀ j ∈ I_nonint,
        (1 / (e : ℝ)) * ((d - 1 - (j : ℕ) : ℕ) : ℝ) ≤
          ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j))) := by
      intro j hj
      have hj_in : ip (σ j) ∈ K := hI_in j (Finset.filter_subset _ _ hj)
      have hj_not : ¬ (j : ℕ) < r := (Finset.mem_filter.mp hj).2
      have hwj : padicValAlgCl p (ip (σ j)) < 0 := lt_of_not_ge ((hr_iff j).not.mp hj_not)
      have hneg := one_div_localRamificationIndex_le_neg_padicValAlgCl p
        (x := (⟨ip (σ j), hj_in⟩ : K)) hwj
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg _)
    calc (1 / (e : ℝ)) * ((I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1))
        ≤ (1 / (e : ℝ)) * (2 * ∑ j ∈ I_nonint, ((d - 1 - (j : ℕ) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_A (by positivity)
      _ = 2 * ∑ j ∈ I_nonint, (1 / (e : ℝ)) * ((d - 1 - (j : ℕ) : ℕ) : ℝ) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * ∑ j ∈ I_nonint, ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) zero_le_two
      _ ≤ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
            ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            zero_le_two
          · intro j hj
            simp only [I_nonint, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj ⊢
            exact hj.2
          · intro j hj _
            have hjr : ¬ (j : ℕ) < r := not_lt.mpr (Finset.mem_filter.mp hj).2
            have hwj : padicValAlgCl p (ip (σ j)) < 0 := lt_of_not_ge ((hr_iff j).not.mp hjr)
            exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hwj.le)
  let _ := hFT
  let s : ℝ := (inLocalFieldSet p ip K α).card
  let q : ℝ := localResidueCard p K
  let e : ℝ := localRamificationIndex p K
  have he_pos : 0 < e := Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have htotal_s : (I_nonint.card : ℝ) + ∑ x : κ, (N x : ℝ) = s := by
    have hnat : I_nonint.card + ∑ x : κ, N x = (inLocalFieldSet p ip K α).card := by
      rw [hsum_N, add_comm, hI_card, hIK_card]
    simpa [s] using congrArg (Nat.cast (R := ℝ)) hnat
  let g : Option κ → ℝ := fun o ↦ match o with
    | none => (I_nonint.card : ℝ)
    | some x => (N x : ℝ)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Option κ)) g
    (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
  simp only [div_one, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
    mul_one, Fintype.sum_option, g, hq_eq, htotal_s, Nat.cast_add, Nat.cast_one] at hcs
  have hquad : s ^ 2 / (q + 1) - s ≤
      (I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1) +
        ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) := by
    have hid : (I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1) +
        ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) =
        ((I_nonint.card : ℝ) ^ 2 + ∑ x : κ, (N x : ℝ) ^ 2) - s := by
      rw [← htotal_s]
      simp_rw [mul_sub, mul_one, ← sq]
      rw [Finset.sum_sub_distrib]
      ring
    linarith
  calc (s ^ 2 / (q + 1) - s) / e
      = (1 / e) * (s ^ 2 / (q + 1) - s) := by ring
    _ ≤ (1 / e) * ((I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1) +
          ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = (1 / e) * ((I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1)) +
          (1 / e) * ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) := mul_add _ _ _
    _ ≤ (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
        have hstep1 : (1 / e) * ((I_nonint.card : ℝ) * ((I_nonint.card : ℝ) - 1)) +
              (1 / e) * ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) ≤
            (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
              ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j)))) +
            (2 * ∑ i : Fin d,
              ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
                padicValAlgCl p (ip (σ i) - ip (σ j))) :=
          add_le_add hpart2 hpart1
        linarith

/-- Local discriminant lower bound for a single finite extension `K / ℚ_[p]` with `-d` in place
of `-s`. -/
theorem padicValInt_discr_primitiveMinpoly_ge_single_natDegree
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    (((inLocalFieldSet p ip K α).card : ℝ) ^ 2 / ((localResidueCard p K : ℝ) + 1) -
        ((minpoly ℚ α).natDegree : ℝ)) /
      (localRamificationIndex p K : ℝ) ≤
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
  have hs_le : ((inLocalFieldSet p ip K α).card : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast card_inLocalFieldSet_le p ip K α
  have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
    Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  refine (div_le_div_of_nonneg_right ?_ he_pos.le).trans
    (padicValInt_discr_primitiveMinpoly_ge_single p ip K hα)
  linarith

/-- Multi-field fiber lower bound on `padicValInt p (TauCeti.primitiveMinpoly α).discr` for an
algebraic integer `α`. -/
theorem padicValInt_discr_primitiveMinpoly_ge_multi_fiber
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    ∑ K ∈ (generatedLocalFields p ip α).attach,
      (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
       (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ) -
         ((exactLocalFiber p ip K.1 α).card : ℝ)) /
         (localRamificationIndex p K.1 : ℝ)) ≤
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
  classical
  obtain ⟨σ, r, hr_le, hr_iff, hσ_anti, hmaster⟩ := master_padicValInt_discr_bound p ip hα
  let d : ℕ := (minpoly ℚ α).natDegree
  have hall_int : ∀ i : Fin d, 0 ≤ padicValAlgCl p (ip (σ i)) := by
    intro i
    have hβ_int : IsIntegral ℤ (σ i : Kbar) := isIntegral_of_mem_conjugateSet hα_int (σ i).2
    have hmin_eq : TauCeti.primitiveMinpoly (ip (σ i)) = minpoly ℤ (σ i : Kbar) := by
      have hm1 : TauCeti.primitiveMinpoly (ip (σ i : Kbar)) =
          TauCeti.primitiveMinpoly (σ i : Kbar) :=
        TauCeti.primitiveMinpoly_map ip.toRingHom (σ i : Kbar)
      rw [hm1, TauCeti.primitiveMinpoly_eq_minpoly_int hβ_int]
    have hmin_alg : IsAlgebraic ℚ (ip (σ i)) :=
      (isAlgebraic_of_mem_conjugateSet (σ i).2).isIntegral.map ip |>.isAlgebraic
    have hg := padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero p
      (AlgHom.id ℚ (AlgebraicClosure ℚ_[p])) hmin_alg
    have hlc_one : (TauCeti.primitiveMinpoly (ip (σ i))).leadingCoeff = 1 := by
      rw [hmin_eq, (minpoly.monic hβ_int).leadingCoeff]
    simp only [hlc_one, Int.cast_one, padicValAlgCl_one, zero_add, AlgHom.coe_id, id_eq] at hg
    have hnonpos : ∀ γ ∈ conjugateSet (ip (σ i)), min 0 (padicValAlgCl p γ) ≤ 0 := fun _ _ ↦
      min_le_left _ _
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hg (ip (σ i))
      (self_mem_conjugateSet hmin_alg)
    exact min_eq_left_iff.mp hzero
  have hr_eq_d : r = d := by
    have huniv : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < r) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ (hr_iff i).mpr (hall_int i)⟩
    by_contra hne
    have hlt : r < d := lt_of_le_of_ne hr_le hne
    have hmem : (⟨r, hlt⟩ : Fin d) ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < r) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hmem
  let FK : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) → Finset (Fin d) := fun K ↦
    Finset.univ.filter fun i : Fin d ↦ (σ i : Kbar) ∈ exactLocalFiber p ip K α
  have hFK_card : ∀ K, (FK K).card = (exactLocalFiber p ip K α).card := by
    intro K
    refine Finset.card_bij (fun i _ ↦ (σ i : Kbar))
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ σ.injective (Subtype.ext h))
      (fun β hβ ↦ ⟨σ.symm ⟨β, (mem_exactLocalFiber_iff p ip K α β).mp hβ |>.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hβ⟩, by simp⟩)
  have hFK_disj : Set.PairwiseDisjoint
      (generatedLocalFields p ip α :
        Set (IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))) FK := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint (FK K₁) (FK K₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Finset.disjoint_left.mp (pairwiseDisjoint_exactLocalFiber p ip α hK₁ hK₂ hne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  have hpair_nonneg : ∀ i j : Fin d, i < j → 0 ≤ padicValAlgCl p (ip (σ i) - ip (σ j)) := by
    intro i j hij
    have hne : ip (σ i) ≠ ip (σ j) := fun h ↦ hij.ne (σ.injective (Subtype.ext (ip.injective h)))
    exact (hall_int j).trans ((min_eq_right (hσ_anti i j hij.le)).symm.trans_le
      (min_padicValAlgCl_le_sub p hne))
  have hK_bound : ∀ K ∈ (generatedLocalFields p ip α).attach,
      (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
       (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ) -
         ((exactLocalFiber p ip K.1 α).card : ℝ)) /
         (localRamificationIndex p K.1 : ℝ)) ≤
        2 * ∑ i ∈ FK K.1, ∑ j ∈ (FK K.1).filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j)) := by
    rintro ⟨K, hK⟩ _
    dsimp only
    let _ := finiteDimensional_of_mem_generatedLocalFields p ip K hK
    have hFK_in : ∀ i ∈ FK K, ip (σ i) ∈ K := fun i hi ↦
      (mem_inLocalFieldSet_iff p ip K α (σ i)).mp
        (exactLocalFiber_subset_inLocalFieldSet p ip K α (Finset.mem_filter.mp hi).2) |>.2
    obtain ⟨κ, hFT, N, hq_eq, hsum_N, hclust⟩ :=
      local_integral_residue_bound p ip σ (FK K) hFK_in fun i _ ↦ hall_int i
    let _ := hFT
    have hsum_N' : ∑ x : κ, (N x : ℝ) = ((exactLocalFiber p ip K α).card : ℝ) := by
      rw [← hFK_card]
      exact_mod_cast hsum_N
    have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset κ)
      (fun x ↦ (N x : ℝ)) (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
    simp only [div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hq_eq,
      hsum_N'] at hcs
    have hquad : ((exactLocalFiber p ip K α).card : ℝ) ^ 2 / (localResidueCard p K : ℝ) -
        ((exactLocalFiber p ip K α).card : ℝ) ≤
        ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) := by
      simp_rw [mul_sub, mul_one, ← sq]
      rw [Finset.sum_sub_distrib]
      linarith
    have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
      Nat.cast_pos.mpr (localRamificationIndex_pos p K)
    calc (((exactLocalFiber p ip K α).card : ℝ) ^ 2 / (localResidueCard p K : ℝ) -
            ((exactLocalFiber p ip K α).card : ℝ)) / (localRamificationIndex p K : ℝ)
        = (1 / (localRamificationIndex p K : ℝ)) *
            (((exactLocalFiber p ip K α).card : ℝ) ^ 2 / (localResidueCard p K : ℝ) -
              ((exactLocalFiber p ip K α).card : ℝ)) := by ring
      _ ≤ (1 / (localRamificationIndex p K : ℝ)) *
            ∑ x : κ, (N x : ℝ) * ((N x : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ ≤ 2 * ∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j),
            padicValAlgCl p (ip (σ i) - ip (σ j)) := hclust
  have hdisj_sum :
      (∑ K ∈ generatedLocalFields p ip α,
        ∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j))) ≤
      ∑ i : Fin d, ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
        padicValAlgCl p (ip (σ i) - ip (σ j)) := by
    let pairsOf : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) → Finset (Fin d × Fin d) :=
      fun K ↦ (FK K ×ˢ FK K).filter fun pq ↦ pq.1 < pq.2
    have hp_disj : Set.PairwiseDisjoint
        (generatedLocalFields p ip α : Set (IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])))
        pairsOf := by
      intro K₁ hK₁ K₂ hK₂ hne
      change Disjoint (pairsOf K₁) (pairsOf K₂)
      rw [Finset.disjoint_left]
      intro pq hpq₁ hpq₂
      simp only [pairsOf, Finset.mem_filter, Finset.mem_product] at hpq₁ hpq₂
      exact Finset.disjoint_left.mp (hFK_disj hK₁ hK₂ hne) hpq₁.1.1 hpq₂.1.1
    have hK_pair : ∀ K,
        (∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j))) =
        ∑ pq ∈ pairsOf K, padicValAlgCl p (ip (σ pq.1) - ip (σ pq.2)) := fun K ↦ by
      simp only [pairsOf, Finset.sum_filter, Finset.sum_product]
    simp_rw [hK_pair]
    rw [← Finset.sum_biUnion hp_disj]
    let allPairs : Finset (Fin d × Fin d) :=
      (Finset.univ ×ˢ Finset.univ).filter fun pq : Fin d × Fin d ↦ pq.1 < pq.2
    have hall_eq :
        (∑ i : Fin d, ∑ j ∈ (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r),
          padicValAlgCl p (ip (σ i) - ip (σ j))) =
        ∑ pq ∈ allPairs, padicValAlgCl p (ip (σ pq.1) - ip (σ pq.2)) := by
      have hr_univ : ∀ i : Fin d,
          (Finset.Ioi i).filter (fun j : Fin d ↦ (j : ℕ) < r) =
          Finset.univ.filter (fun j : Fin d ↦ i < j) := fun i ↦ by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr_eq_d ▸ j.isLt⟩⟩
      simp_rw [hr_univ]
      simp only [allPairs, Finset.sum_filter, Finset.sum_product]
    rw [hall_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro pq hpq
      obtain ⟨K, _, hmem⟩ := Finset.mem_biUnion.mp hpq
      simp only [pairsOf, allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hmem ⊢
      exact hmem.2
    · intro pq hpq _
      simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hpq
      exact hpair_nonneg pq.1 pq.2 hpq
  have hnonint_zero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ r ≤ (j : ℕ)),
        ((d - 1 - (j : ℕ) : ℕ) : ℝ) * (-padicValAlgCl p (ip (σ j)))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr : r ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    have := j.isLt
    omega
  have hattach_sum :
      (∑ K ∈ (generatedLocalFields p ip α).attach,
        2 * ∑ i ∈ FK K.1, ∑ j ∈ (FK K.1).filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j))) =
      2 * ∑ K ∈ generatedLocalFields p ip α,
        ∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j),
          padicValAlgCl p (ip (σ i) - ip (σ j)) := by
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_attach (generatedLocalFields p ip α) fun K ↦
      ∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j), padicValAlgCl p (ip (σ i) - ip (σ j))
  calc ∑ K ∈ (generatedLocalFields p ip α).attach,
        (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
         (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ) -
           ((exactLocalFiber p ip K.1 α).card : ℝ)) /
           (localRamificationIndex p K.1 : ℝ))
      ≤ ∑ K ∈ (generatedLocalFields p ip α).attach,
          2 * ∑ i ∈ FK K.1, ∑ j ∈ (FK K.1).filter (fun j ↦ i < j),
            padicValAlgCl p (ip (σ i) - ip (σ j)) :=
        Finset.sum_le_sum hK_bound
    _ = 2 * ∑ K ∈ generatedLocalFields p ip α,
          ∑ i ∈ FK K, ∑ j ∈ (FK K).filter (fun j ↦ i < j),
            padicValAlgCl p (ip (σ i) - ip (σ j)) := hattach_sum
    _ ≤ (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
        rw [hnonint_zero, mul_zero, add_zero] at hmaster
        linarith

/-- Multi-field local discriminant lower bound for an algebraic integer `α`. -/
theorem padicValInt_discr_primitiveMinpoly_ge_multi
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    ((minpoly ℚ α).natDegree : ℝ) ^ 2 /
        (∑ K ∈ (generatedLocalFields p ip α).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
          (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) -
      (∑ K ∈ (generatedLocalFields p ip α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) ≤
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) := by
  classical
  let Q := (generatedLocalFields p ip α).attach
  let f : {K // K ∈ generatedLocalFields p ip α} → ℝ := fun K ↦
    ((exactLocalFiber p ip K.1 α).card : ℝ)
  let g : {K // K ∈ generatedLocalFields p ip α} → ℝ := fun K ↦
    let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
    (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)
  have hg_pos : ∀ K ∈ Q, 0 < g K := by
    intro K _
    let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
    have he : 0 < (localRamificationIndex p K.1 : ℝ) :=
      Nat.cast_pos.mpr (localRamificationIndex_pos p K.1)
    have hq : 0 < (localResidueCard p K.1 : ℝ) := by
      have : 2 ≤ localResidueCard p K.1 := two_le_localResidueCard p K.1
      positivity
    exact mul_pos he hq
  have hsum_f : ∑ K ∈ Q, f K = ((minpoly ℚ α).natDegree : ℝ) := by
    have hnat : ∑ K ∈ Q, (exactLocalFiber p ip K.1 α).card = (minpoly ℚ α).natDegree := by
      rw [Finset.sum_attach (generatedLocalFields p ip α)
        fun K ↦ (exactLocalFiber p ip K α).card]
      exact sum_card_exactLocalFiber_eq_natDegree p ip α
    simpa [f] using congrArg (Nat.cast (R := ℝ)) hnat
  have hcs := Finset.sq_sum_div_le_sum_sq_div Q f hg_pos
  rw [hsum_f] at hcs
  have hquad_term : ∀ K ∈ Q,
      f K ^ 2 / g K =
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
      (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ)) /
        (localRamificationIndex p K.1 : ℝ) := by
    intro K _
    dsimp only [f, g]
    rw [div_div, mul_comm]
  have hsub_term :
      (∑ K ∈ Q,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        ((exactLocalFiber p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) ≤
      ∑ K ∈ Q,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ) := by
    refine Finset.sum_le_sum fun K _ ↦ ?_
    let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
    have he_pos : (0 : ℝ) < (localRamificationIndex p K.1 : ℝ) :=
      Nat.cast_pos.mpr (localRamificationIndex_pos p K.1)
    have hle : ((exactLocalFiber p ip K.1 α).card : ℝ) ≤
        ((inLocalFieldSet p ip K.1 α).card : ℝ) := by
      exact_mod_cast card_exactLocalFiber_le_card_inLocalFieldSet p ip K.1 α
    exact div_le_div_of_nonneg_right hle he_pos.le
  have hfib_split :
      (∑ K ∈ Q,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ) -
          ((exactLocalFiber p ip K.1 α).card : ℝ)) /
          (localRamificationIndex p K.1 : ℝ)) =
      (∑ K ∈ Q, f K ^ 2 / g K) -
        ∑ K ∈ Q,
          let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
          ((exactLocalFiber p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [hquad_term K hK]
    dsimp only
    rw [sub_div]
  calc ((minpoly ℚ α).natDegree : ℝ) ^ 2 / (∑ K ∈ Q, g K) -
        ∑ K ∈ Q,
          (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
           ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ))
      ≤ (∑ K ∈ Q, f K ^ 2 / g K) -
          ∑ K ∈ Q,
            (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
             ((exactLocalFiber p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) :=
        sub_le_sub hcs hsub_term
    _ = ∑ K ∈ Q,
          (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
           (((exactLocalFiber p ip K.1 α).card : ℝ) ^ 2 / (localResidueCard p K.1 : ℝ) -
             ((exactLocalFiber p ip K.1 α).card : ℝ)) /
             (localRamificationIndex p K.1 : ℝ)) := hfib_split.symm
    _ ≤ (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) :=
        padicValInt_discr_primitiveMinpoly_ge_multi_fiber p ip hα hα_int

private lemma log_abs_int_ge_sum_padicValInt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D : ℤ} (hD : D ≠ 0) :
    ∑ p ∈ P, (padicValInt p D : ℝ) * Real.log (p : ℝ) ≤ Real.log |(D : ℝ)| := by
  classical
  let N : ℕ := D.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hD
  have habs_eq : |(D : ℝ)| = (N : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdvd : (∏ p ∈ P, p ^ padicValNat p N) ∣ N := by
    have hpow_dvd : ∀ p ∈ P, p ^ padicValNat p N ∣ N := fun p _ ↦ by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    induction P using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.prod_insert hq]
      have hqP : q ∈ insert q S := Finset.mem_insert_self q S
      have hS_sub : ∀ p ∈ S, p ∈ insert q S := fun p hp ↦ Finset.mem_insert_of_mem hp
      have hcop : Nat.Coprime (q ^ padicValNat q N) (∏ p ∈ S, p ^ padicValNat p N) := by
        refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hne : q ≠ p := fun heq ↦ hq (heq ▸ hp)
        exact ((hP q hqP).coprime_iff_not_dvd.mpr fun hd ↦
          hne ((Nat.prime_dvd_prime_iff_eq (hP q hqP) (hP p (hS_sub p hp))).mp hd)).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (hpow_dvd q hqP)
        (ih (fun p hp ↦ hP p (hS_sub p hp)) (fun p hp ↦ hpow_dvd p (hS_sub p hp)))
  have hle_nat : ∏ p ∈ P, p ^ padicValNat p N ≤ N := Nat.le_of_dvd hN_pos hdvd
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) ^ padicValNat p N :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.cast_pos.mpr (hP p hp).pos) _
  have hle_real : ∏ p ∈ P, (p : ℝ) ^ padicValNat p N ≤ (N : ℝ) := by exact_mod_cast hle_nat
  have hlog := Real.log_le_log hprod_pos hle_real
  rw [Real.log_prod fun p hp ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP p hp).ne_zero),
    ← habs_eq] at hlog
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans hlog
  rw [Real.log_pow, padicValInt, Nat.padicValNat_def]

/-- For a prime `p` and nonzero integer `D`, `(padicValInt p D : ℝ) * Real.log p ≤ Real.log |D|`.
-/
theorem padicValInt_mul_log_le_log_abs {D : ℤ} (hD : D ≠ 0) :
    (padicValInt p D : ℝ) * Real.log (p : ℝ) ≤ Real.log |(D : ℝ)| := by
  have h := log_abs_int_ge_sum_padicValInt {p} (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq
    exact hq ▸ (Fact.out : p.Prime)) hD
  simpa using h

omit [IsAlgClosed Kbar] in
private lemma sum_max_zero_mul_log_le_log_abs_discr
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {α : Kbar} (hα : IsAlgebraic ℚ α)
    (g : (p : ℕ) → [Fact p.Prime] → ℝ)
    (hg : ∀ (p : ℕ) [Fact p.Prime], g p ≤ (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ)) :
    ∑ p ∈ P.attach,
      (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
       max 0 (g p.1) * Real.log (p.1 : ℝ)) ≤
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| := by
  classical
  have hsum_attach :
      ∑ p ∈ P.attach, (padicValInt p.1 (TauCeti.primitiveMinpoly α).discr : ℝ) *
        Real.log (p.1 : ℝ) =
      ∑ p ∈ P, (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) * Real.log (p : ℝ) :=
    Finset.sum_attach P fun p ↦
      (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) * Real.log (p : ℝ)
  calc ∑ p ∈ P.attach,
        (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
         max 0 (g p.1) * Real.log (p.1 : ℝ))
      ≤ ∑ p ∈ P.attach, (padicValInt p.1 (TauCeti.primitiveMinpoly α).discr : ℝ) *
          Real.log (p.1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
        have hlogp : 0 ≤ Real.log (p.1 : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (hP p.1 p.2).one_lt.le)
        have hval_nonneg : (0 : ℝ) ≤ (padicValInt p.1 (TauCeti.primitiveMinpoly α).discr : ℝ) :=
          Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (max_le hval_nonneg (hg p.1)) hlogp
    _ = ∑ p ∈ P, (padicValInt p (TauCeti.primitiveMinpoly α).discr : ℝ) * Real.log (p : ℝ) :=
        hsum_attach
    _ ≤ Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| :=
        log_abs_int_ge_sum_padicValInt P hP (discr_primitiveMinpoly_ne_zero hα)

/-- Global log-discriminant lower bound summed over any finite set of primes `P`, in exact-fiber
form. -/
theorem log_abs_discr_primitiveMinpoly_ge_multi_fiber
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    ∑ p ∈ P.attach,
      (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
       max 0 (∑ K ∈ (generatedLocalFields p.1 (ip p.1) α).attach,
         let _ := finiteDimensional_of_mem_generatedLocalFields p.1 (ip p.1) K.1 K.2
         (((exactLocalFiber p.1 (ip p.1) K.1 α).card : ℝ) ^ 2 /
           (localResidueCard p.1 K.1 : ℝ) -
           ((exactLocalFiber p.1 (ip p.1) K.1 α).card : ℝ)) /
           (localRamificationIndex p.1 K.1 : ℝ)) * Real.log (p.1 : ℝ)) ≤
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| :=
  sum_max_zero_mul_log_le_log_abs_discr P hP hα
    (fun q _ ↦ ∑ K ∈ (generatedLocalFields q (ip q) α).attach,
      let _ := finiteDimensional_of_mem_generatedLocalFields q (ip q) K.1 K.2
      (((exactLocalFiber q (ip q) K.1 α).card : ℝ) ^ 2 / (localResidueCard q K.1 : ℝ) -
        ((exactLocalFiber q (ip q) K.1 α).card : ℝ)) /
        (localRamificationIndex q K.1 : ℝ))
    fun q _ ↦ padicValInt_discr_primitiveMinpoly_ge_multi_fiber q (ip q) hα hα_int

/-- Global log-discriminant lower bound summed over any finite set of primes `P`, in
Cauchy-Schwarz local-field form. -/
theorem log_abs_discr_primitiveMinpoly_ge_multi
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (ip : ∀ (p : ℕ) [Fact p.Prime], Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {α : Kbar} (hα : IsAlgebraic ℚ α) (hα_int : IsIntegral ℤ α) :
    ∑ p ∈ P.attach,
      (let _ : Fact p.1.Prime := ⟨hP p.1 p.2⟩
       max 0 (((minpoly ℚ α).natDegree : ℝ) ^ 2 /
           (∑ K ∈ (generatedLocalFields p.1 (ip p.1) α).attach,
             let _ := finiteDimensional_of_mem_generatedLocalFields p.1 (ip p.1) K.1 K.2
             (localRamificationIndex p.1 K.1 : ℝ) * (localResidueCard p.1 K.1 : ℝ)) -
         (∑ K ∈ (generatedLocalFields p.1 (ip p.1) α).attach,
           let _ := finiteDimensional_of_mem_generatedLocalFields p.1 (ip p.1) K.1 K.2
           ((inLocalFieldSet p.1 (ip p.1) K.1 α).card : ℝ) /
             (localRamificationIndex p.1 K.1 : ℝ))) * Real.log (p.1 : ℝ)) ≤
      Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| :=
  sum_max_zero_mul_log_le_log_abs_discr P hP hα
    (fun q _ ↦ ((minpoly ℚ α).natDegree : ℝ) ^ 2 /
        (∑ K ∈ (generatedLocalFields q (ip q) α).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields q (ip q) K.1 K.2
          (localRamificationIndex q K.1 : ℝ) * (localResidueCard q K.1 : ℝ)) -
      (∑ K ∈ (generatedLocalFields q (ip q) α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields q (ip q) K.1 K.2
        ((inLocalFieldSet q (ip q) K.1 α).card : ℝ) / (localRamificationIndex q K.1 : ℝ)))
    fun q _ ↦ padicValInt_discr_primitiveMinpoly_ge_multi q (ip q) hα hα_int

omit [IsAlgClosed Kbar] in
/-- Every local field `K ∈ generatedLocalFields p ip α` satisfies `[K : ℚ_[p]] ≤ deg_ℚ(α)`. -/
theorem localDegree_le_natDegree_of_mem_generatedLocalFields {α : Kbar}
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (hK : K ∈ generatedLocalFields p ip α) :
    localDegree p K ≤ (minpoly ℚ α).natDegree := by
  obtain ⟨β, hβ, rfl⟩ := (mem_generatedLocalFields_iff p ip K α).mp hK
  have halg_β : IsAlgebraic ℚ β := isAlgebraic_of_mem_conjugateSet hβ
  have hint_qp : IsIntegral ℚ_[p] (ip β) :=
    IsIntegral.tower_top (A := ℚ_[p]) (halg_β.isIntegral.map ip)
  rw [localDegree_def, IntermediateField.adjoin.finrank hint_qp]
  have hq : IsAlgebraic ℚ α := ((mem_conjugateSet_iff α β).mp hβ).1
  have hroot : Polynomial.aeval (ip β) ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply]
    rw [aeval_minpoly_of_mem_conjugateSet hβ, map_zero]
  have hdvd : minpoly ℚ_[p] (ip β) ∣ (minpoly ℚ α).map (algebraMap ℚ ℚ_[p]) :=
    minpoly.dvd ℚ_[p] (ip β) hroot
  have hne : ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])) ≠ 0 :=
    ((minpoly.monic hq.isIntegral).map (algebraMap ℚ ℚ_[p])).ne_zero
  calc (minpoly ℚ_[p] (ip β)).natDegree
      ≤ ((minpoly ℚ α).map (algebraMap ℚ ℚ_[p])).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic hint_qp) hne hdvd
    _ = (minpoly ℚ α).natDegree := Polynomial.natDegree_map_eq_of_injective
        (algebraMap ℚ ℚ_[p]).injective _

/-- For algebraic `α` of degree `d` and any prime `p ≥ d ^ 2`, the multi-field local contribution
at `p` vanishes. -/
theorem multiPrime_summand_eq_zero_of_natDegree_sq_le {α : Kbar} (hα : IsAlgebraic ℚ α)
    (hp_ge : (minpoly ℚ α).natDegree ^ 2 ≤ p) :
    max 0 (((minpoly ℚ α).natDegree : ℝ) ^ 2 /
        (∑ K ∈ (generatedLocalFields p ip α).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
          (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) -
      (∑ K ∈ (generatedLocalFields p ip α).attach,
        let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
        ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ))) = 0 := by
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hα.isIntegral
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hpR_ge : (d : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
  obtain ⟨K₀, hK₀⟩ := generatedLocalFields_nonempty p ip hα
  have hden_ge : (p : ℝ) ≤ ∑ K ∈ (generatedLocalFields p ip α).attach,
      (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
       (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) := by
    let f_den : {K // K ∈ generatedLocalFields p ip α} → ℝ := fun K ↦
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
      (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)
    have hf_nonneg : ∀ K ∈ (generatedLocalFields p ip α).attach, 0 ≤ f_den K := by
      intro K _
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
      positivity
    have hK₀_le := Finset.single_le_sum hf_nonneg (Finset.mem_attach _ ⟨K₀, hK₀⟩)
    let _ := finiteDimensional_of_mem_generatedLocalFields p ip K₀ hK₀
    have he₀ : (1 : ℝ) ≤ (localRamificationIndex p K₀ : ℝ) := by
      exact_mod_cast localRamificationIndex_pos p K₀
    have hq₀ : (p : ℝ) ≤ (localResidueCard p K₀ : ℝ) := by
      rw [localResidueCard_def]
      have hf₀ : 1 ≤ localInertiaDegree p K₀ := localInertiaDegree_pos p K₀
      have hnat : p ≤ p ^ localInertiaDegree p K₀ := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ localInertiaDegree p K₀ :=
            Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf₀
      exact_mod_cast hnat
    have hprod : (p : ℝ) ≤ f_den ⟨K₀, hK₀⟩ := by
      dsimp only [f_den]
      nlinarith
    exact hprod.trans hK₀_le
  have hfirst_le : (d : ℝ) ^ 2 / ∑ K ∈ (generatedLocalFields p ip α).attach,
      (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
       (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) ≤ 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hden_pos : (0 : ℝ) < ∑ K ∈ (generatedLocalFields p ip α).attach,
        (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
         (localRamificationIndex p K.1 : ℝ) * (localResidueCard p K.1 : ℝ)) :=
      hp_pos.trans_le hden_ge
    rw [div_le_one hden_pos]
    exact hpR_ge.trans hden_ge
  have hsecond_ge : (1 : ℝ) ≤ ∑ K ∈ (generatedLocalFields p ip α).attach,
      (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
       ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) := by
    have h1 : (∑ K ∈ (generatedLocalFields p ip α).attach,
        ((exactLocalFiber p ip K.1 α).card : ℝ) / (d : ℝ)) ≤
        ∑ K ∈ (generatedLocalFields p ip α).attach,
          (let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
           ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ)) := by
      refine Finset.sum_le_sum fun K _ ↦ ?_
      let _ := finiteDimensional_of_mem_generatedLocalFields p ip K.1 K.2
      have he_pos : (0 : ℝ) < (localRamificationIndex p K.1 : ℝ) :=
        Nat.cast_pos.mpr (localRamificationIndex_pos p K.1)
      have he_le_d : (localRamificationIndex p K.1 : ℝ) ≤ (d : ℝ) := by
        have hf_ge : 1 ≤ localInertiaDegree p K.1 := localInertiaDegree_pos p K.1
        have hnat : localRamificationIndex p K.1 ≤ d := by
          calc localRamificationIndex p K.1
              ≤ localRamificationIndex p K.1 * localInertiaDegree p K.1 :=
                Nat.le_mul_of_pos_right _ hf_ge
            _ = localDegree p K.1 := localRamificationIndex_mul_localInertiaDegree p K.1
            _ ≤ d := localDegree_le_natDegree_of_mem_generatedLocalFields p ip K.2
        exact_mod_cast hnat
      have hcard_le : ((exactLocalFiber p ip K.1 α).card : ℝ) ≤
          ((inLocalFieldSet p ip K.1 α).card : ℝ) := by
        exact_mod_cast card_exactLocalFiber_le_card_inLocalFieldSet p ip K.1 α
      calc ((exactLocalFiber p ip K.1 α).card : ℝ) / (d : ℝ)
          ≤ ((exactLocalFiber p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ) := by
            gcongr
        _ ≤ ((inLocalFieldSet p ip K.1 α).card : ℝ) / (localRamificationIndex p K.1 : ℝ) := by
            gcongr
    have hsum_exact : (∑ K ∈ (generatedLocalFields p ip α).attach,
        ((exactLocalFiber p ip K.1 α).card : ℝ) / (d : ℝ)) = 1 := by
      rw [← Finset.sum_div]
      have hattach : (∑ K ∈ (generatedLocalFields p ip α).attach,
          ((exactLocalFiber p ip K.1 α).card : ℝ)) =
          ∑ K ∈ generatedLocalFields p ip α, ((exactLocalFiber p ip K α).card : ℝ) :=
        Finset.sum_attach (generatedLocalFields p ip α) fun K ↦
          ((exactLocalFiber p ip K α).card : ℝ)
      rw [hattach]
      have hnat := sum_card_exactLocalFiber_eq_natDegree p ip α
      have hcast : (∑ K ∈ generatedLocalFields p ip α,
          ((exactLocalFiber p ip K α).card : ℝ)) = (d : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, div_self hdR_pos.ne']
    exact hsum_exact ▸ h1
  exact max_eq_left (sub_nonpos.mpr (hfirst_le.trans hsecond_ge))

end LocalAndGlobalDiscriminant

end Papers.arxiv_2507_20141
