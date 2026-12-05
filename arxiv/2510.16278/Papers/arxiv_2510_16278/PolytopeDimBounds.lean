module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2510_16278.Cones
public import Papers.arxiv_2510_16278.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_16278.ColumnRowPolytopes

/-!
# Dimension Upper Bound for Column-Row Polytopes

Formalization of Section 7 of *On the computation of
Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16278.dimBound`: upper bound expression
  $p q r - \binom{p}{2} - \binom{q}{2} - (p + q + r) + 2$ for the affine dimension of
  $\mathrm{CR}(\lambda, \mu; \tau)$.
* `Papers.arxiv_2510_16278.isFreePolyPos`, `Papers.arxiv_2510_16278.card_isFreePolyPos`,
  `Papers.arxiv_2510_16278.polyDiffToTensor`,
  `Papers.arxiv_2510_16278.affineDim_crPolytope_le`: free polytope coordinate parametrization
  and affine dimension upper bound $\dim \mathrm{CR}(\lambda, \mu; \tau) \le \mathrm{dimBound}\,
  p\, q\, r$ for $2 \le r$ and $p \le q \le p r$.
* `Papers.arxiv_2510_16278.crPolytope_rOne_eq_singleton`,
  `Papers.arxiv_2510_16278.crPolytope_rOne_eq_empty`,
  `Papers.arxiv_2510_16278.dimBound_le_of_perm`: characterization of the trivial $r = 1$ case
  and permutation optimality of $r \le \min(p, q)$.
* `Papers.arxiv_2510_16278.dimBound_three_six_three`,
  `Papers.arxiv_2510_16278.card_isFreePolyPos_three_six_three`: explicit degree-of-freedom count
  $26$ for $(p, q, r) = (3, 6, 3)$.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{teor:dim-crpolytope}` & `\label{ecua:dim-cr-polytope}`: `dimBound`,
  `dimBound_eq_degreesOfFreedom`, `isFreePolyPos`, `card_isFreePolyPos`, `polyDiffToTensor`,
  `polyDiffToTensor_apply_of_isFreePolyPos`, `polyDiffToTensor_injective`,
  `affineDim_crPolytope_le`.
* `\label{obses:condiciones en parametros de CR-2}` (1)–(2): `crPolytope_rOne_eq_singleton`,
  `crPolytope_rOne_eq_empty`, `lrMultitableauCount_rOne_eq_ite`, `dimBound_le_of_perm`,
  `dimBound_le_swap_fst_thd`, `dimBound_le_swap_snd_thd`.
* `\label{ejem:grados-de-libertad-cr-363}`: `dimBound_three_six_three`,
  `card_isFreePolyPos_three_six_three`, `affineDim_crPolytope_three_six_three_le`,
  `isFreePolyPos_three_six_three_pattern`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Dimension bound formula and free polytope positions -/

section PolytopeDimFormula

/-- Algebraic dimension upper bound $p q r - \binom{p}{2} - \binom{q}{2} - (p + q + r) + 2$,
written in natural numbers as `p * q * r + 2 - p.choose 2 - q.choose 2 - (p + q + r)` to avoid
premature subtraction truncation. -/
@[expose] def dimBound (p q r : ℕ) : ℕ :=
  p * q * r + 2 - p.choose 2 - q.choose 2 - (p + q + r)

theorem dimBound_def (p q r : ℕ) :
    dimBound p q r = p * q * r + 2 - p.choose 2 - q.choose 2 - (p + q + r) := rfl

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases m with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, Nat.succ_sub_one]; ring

/-- Under $0 < p$ and $p \le q \le p r$, the cone subtraction $\binom{p}{2} + \binom{q}{2}$ does
not exceed $p q r$. -/
theorem choose_two_add_choose_two_le {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqpr : q ≤ p * r) :
    p.choose 2 + q.choose 2 ≤ p * q * r := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqpr; omega
  have h2p := two_mul_choose_two p
  have h2q := two_mul_choose_two q
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  zify [hp, hq] at h2p h2q
  zify at hp hpq hqpr hr ⊢
  nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ p) (sub_nonneg.mpr hpq),
    mul_nonneg (by positivity : (0 : ℤ) ≤ q) (sub_nonneg.mpr hqpr),
    mul_nonneg (by positivity : (0 : ℤ) ≤ p * q) (sub_nonneg.mpr hr)]

/-- Free coordinate positions of a column-row polytope for $2 \le r$ and $p \le q \le p r$: cone
positions excluding `(k, 0, 0)` across all levels and `(r - 1, 0, j)`, `(r - 1, i, 0)` in the
final level. -/
@[expose] def isFreePolyPos (p q r : ℕ) (x : Fin r × Fin p × Fin q) : Prop :=
  isFreeConePos p q r x ∧ ¬(x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∧
    ¬(x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))

instance instDecidablePredIsFreePolyPos (p q r : ℕ) : DecidablePred (isFreePolyPos p q r) :=
  fun x ↦ inferInstanceAs (Decidable (isFreeConePos p q r x ∧ ¬(x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∧
    ¬(x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))))

theorem isFreePolyPos_def (p q r : ℕ) (x : Fin r × Fin p × Fin q) :
    isFreePolyPos p q r x = (isFreeConePos p q r x ∧ ¬(x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∧
      ¬(x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))) := rfl

@[simp, grind =]
theorem isFreePolyPos_iff {p q r : ℕ} {x : Fin r × Fin p × Fin q} :
    isFreePolyPos p q r x ↔ isFreeConePos p q r x ∧ ¬(x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∧
      ¬(x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0)) := Iff.rfl

private lemma card_srem_eq {p q r : ℕ} (hp : 0 < p) (hr : 2 ≤ r) (hpq : p ≤ q) :
    (Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
      (x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∨ (x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))).card =
      p + q + r - 2 := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let Srem := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
    (x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∨ (x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))
  let S1 := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
    x.1.1 < r - 1 ∧ x.2.1.1 = 0 ∧ x.2.2.1 = 0
  let S2 := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
    x.1.1 = r - 1 ∧ x.2.1.1 = 0
  let S3 := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
    x.1.1 = r - 1 ∧ 0 < x.2.1.1 ∧ x.2.2.1 = 0
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx1 hx2
    rcases hx1 with h | h <;> omega
  have hu : (S1 ∪ S2) ∪ S3 = Srem := by
    ext x
    simp only [S1, S2, S3, Srem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := x.1.isLt
    omega
  have hc1 : S1.card = r - 1 := by
    rw [← Finset.card_range (r - 1)]
    refine Finset.card_bij (fun x _ ↦ x.1.1)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [S1, Finset.mem_filter] at hx₁ hx₂
        exact Prod.ext (Fin.ext h) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      fun k hk ↦ ⟨(⟨k, by have := Finset.mem_range.mp hk; omega⟩, ⟨0, hp⟩, ⟨0, hq⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk, rfl, rfl⟩, rfl⟩
  have hc2 : S2.card = q := by
    refine (Finset.card_bij (fun x _ ↦ x.2.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) h))
      fun j _ ↦ ⟨(⟨r - 1, by omega⟩, ⟨0, hp⟩, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have hc3 : S3.card = p - 1 := by
    rw [← Finset.card_range (p - 1)]
    refine Finset.card_bij (fun x _ ↦ x.2.1.1 - 1)
      (fun x hx ↦ by
        simp only [S3, Finset.mem_filter, Finset.mem_range] at hx ⊢
        have := x.2.1.isLt; omega)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [S3, Finset.mem_filter] at hx₁ hx₂
        exact Prod.ext (Fin.ext (by omega))
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ⟨(⟨r - 1, by omega⟩, ⟨i + 1, by omega⟩, ⟨0, hq⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Nat.succ_pos _, rfl⟩, rfl⟩
  change Srem.card = _
  rw [← hu, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]
  omega

/-- The number of free polytope coordinates equals `dimBound p q r` when $0 < p$, $2 \le r$, and
$p \le q \le p r$. -/
theorem card_isFreePolyPos {p q r : ℕ} (hp : 0 < p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) :
    Fintype.card {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} = dimBound p q r := by
  let Sf := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦ isFreeConePos p q r x
  let Sp := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦ isFreePolyPos p q r x
  let Srem := Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦
    (x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∨ (x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))
  have hsub : Srem ⊆ Sf := fun x hx ↦ by
    simp only [Srem, Sf, Finset.mem_filter, Finset.mem_univ, true_and, isFreeConePos_iff] at hx ⊢
    rcases hx with ⟨hi, hj⟩ | ⟨hk, hij⟩
    · refine ⟨?_, fun _ ↦ hi⟩
      rw [hi, hj, zero_add]
      exact mul_pos hp (Nat.succ_pos _)
    · refine ⟨?_, fun hk0 ↦ by omega⟩
      have hk1 : x.1.1 + 1 = r := by omega
      rw [hk1]
      rcases hij with hi | hj
      · have := x.2.2.isLt; omega
      · have := x.2.1.isLt
        have hpr : p ≤ p * r := Nat.le_mul_of_pos_right p (by omega)
        omega
  have hd : Disjoint Sp Srem := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
    rw [isFreePolyPos_iff] at h1; tauto
  have hu : Sp ∪ Srem = Sf := by
    ext x
    simp only [Sp, Srem, Sf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isFreePolyPos_iff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ by
      have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      simpa [Sf] using this), fun h ↦ by tauto⟩
  have hsum : Sp.card + Srem.card = Sf.card := by
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hcone : Sf.card = p * q * r - p.choose 2 - q.choose 2 := by
    simpa [Sf, Fintype.card_subtype] using card_isFreeConePos hp hpq hqpr
  have hrem : Srem.card = p + q + r - 2 := card_srem_eq hp hr hpq
  have hle := choose_two_add_choose_two_le hp hpq hqpr
  rw [Fintype.card_subtype]; change Sp.card = dimBound p q r; rw [dimBound_def]
  omega

/-- Equivalence between `dimBound p q r` and the levelwise degree-of-freedom count
$(p - 1) + (p q - 1)(r - 2) + (p - 1)(q - 1) - \binom{q - p}{2}$ when $0 < p$, $2 \le r$, and
$p \le q \le p r$. -/
theorem dimBound_eq_degreesOfFreedom {p q r : ℕ} (hp : 0 < p) (hr : 2 ≤ r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) :
    dimBound p q r = (p - 1) + (p * q - 1) * (r - 2) + (p - 1) * (q - 1) - (q - p).choose 2 := by
  have hcard := card_isFreePolyPos hp hr hpq hqpr
  have hle1 : p.choose 2 + q.choose 2 ≤ p * q * r := choose_two_add_choose_two_le hp hpq hqpr
  have hle2 : p.choose 2 + q.choose 2 + (p + q + r) ≤ p * q * r + 2 := by
    rw [dimBound_def] at hcard
    have hrem := card_srem_eq hp hr hpq
    have hsf := card_isFreeConePos hp hpq hqpr
    have hsp : (Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦ isFreePolyPos p q r x).card +
        (p + q + r - 2) = p * q * r - p.choose 2 - q.choose 2 := by
      rw [← hsf, Fintype.card_subtype]
      have hd : Disjoint
          (Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦ isFreePolyPos p q r x)
          (Finset.univ.filter fun x : Fin r × Fin p × Fin q ↦ (x.2.1.1 = 0 ∧ x.2.2.1 = 0) ∨
            (x.1.1 = r - 1 ∧ (x.2.1.1 = 0 ∨ x.2.2.1 = 0))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [isFreePolyPos_iff] at h1; tauto
      rw [← hrem, ← Finset.card_union_of_disjoint hd]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isFreePolyPos_iff]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ ?_), fun h ↦ by tauto⟩
      rcases h' with ⟨hi, hj⟩ | ⟨hk, hij⟩
      · exact ⟨by rw [hi, hj]; exact mul_pos hp (Nat.succ_pos _), fun _ ↦ hi⟩
      · refine ⟨?_, fun hk0 ↦ by omega⟩
        have hk1 : x.1.1 + 1 = r := by omega
        rw [hk1]
        rcases hij with hi | hj
        · have := x.2.2.isLt; omega
        · have := x.2.1.isLt; have hpr : p ≤ p * r := Nat.le_mul_of_pos_right p (by omega); omega
    omega
  have h2p := two_mul_choose_two p
  have h2q := two_mul_choose_two q
  have h2qp := two_mul_choose_two (q - p)
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hpq1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' hq.ne')
  have h2eq : (2 : ℤ) * (dimBound p q r : ℤ) =
      2 * ((p : ℤ) - 1 + (p * q - 1) * (r - 2) + (p - 1) * (q - 1)) -
        2 * ((q - p).choose 2 : ℤ) := by
    rw [dimBound_def, Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc]
    by_cases hpq_eq : p = q
    · subst hpq_eq
      rw [Nat.cast_sub hle2]
      simp only [Nat.sub_self, Nat.choose_eq_zero_of_lt (by decide : 0 < 2),
        Nat.cast_zero, mul_zero, sub_zero]
      zify [hp, hr, hpq1] at h2p ⊢
      linear_combination -2 * h2p
    · have h1qp : 1 ≤ q - p := by omega
      rw [Nat.cast_sub hle2]
      zify [hp, hq, hr, hpq, hpq1, h1qp] at h2p h2q h2qp ⊢
      linear_combination h2qp - h2p - h2q
  have hle3 : (q - p).choose 2 ≤ (p - 1) + (p * q - 1) * (r - 2) + (p - 1) * (q - 1) := by
    have hnn : (0 : ℤ) ≤ 2 * (dimBound p q r : ℤ) := by positivity
    zify [hp, hq, hr, hpq, hpq1]
    linarith
  zify [hle3, hp, hq, hr, hpq, hpq1] at h2eq ⊢
  linarith

end PolytopeDimFormula

/-! ### Affine dimension bound for column-row polytopes (`teor:dim-crpolytope`) -/

section PolytopeDimBound

private lemma affineDim_le_of_subset_vadd_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (X₀ : F) (f : E →ₗ[ℝ] F) (S : Set F) (hS : S ⊆ {Y | ∃ v, Y = X₀ + f v}) :
    Convex.affineDim S ≤ Module.finrank ℝ E := by
  have hle : vectorSpan ℝ S ≤ LinearMap.range f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    obtain ⟨v₁, rfl⟩ := hS hX
    obtain ⟨v₂, rfl⟩ := hS hY
    exact ⟨v₁ - v₂, by simp only [vsub_eq_sub, map_sub]; abel⟩
  rw [Convex.affineDim_def]
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)

private def freeEntry (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (m : Fin r) (a : Fin p) (b : Fin q) : ℝ :=
  if hm0 : m.1 = 0 then
    if h : 2 ≤ r ∧ 1 ≤ a.1 + b.1 ∧ a.1 + b.1 < p ∧ a.1 + b.1 < q then
      v ⟨(m, ⟨0, a.pos⟩, ⟨a.1 + b.1, h.2.2.2⟩),
        ⟨⟨by simp [hm0, h.2.2.1], fun _ ↦ rfl⟩,
          fun h0 ↦ Nat.not_succ_le_zero 0 (le_of_le_of_eq h.2.1 (h0.2 : a.1 + b.1 = 0)),
          fun hlast ↦ absurd (hm0.symm.trans (hlast.1 : m.1 = r - 1))
            (Nat.ne_of_lt (Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two h.1)))⟩⟩
    else 0
  else if hm_last : m.1 = r - 1 then
    if h : a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.1 + b.1 < p * (m.1 + 1) then
      v ⟨(m, a, b), ⟨⟨h.2.2, fun h0 ↦ absurd h0 hm0⟩, fun h0 ↦ h.1 h0.1,
        fun hlast ↦ by rcases hlast.2 with ha | hb <;> [exact h.1 ha; exact h.2.1 hb]⟩⟩
    else 0
  else
    if h : ¬(a.1 = 0 ∧ b.1 = 0) ∧ a.1 + b.1 < p * (m.1 + 1) then
      v ⟨(m, a, b), ⟨⟨h.2, fun h0 ↦ absurd h0 hm0⟩, h.1, fun hlast ↦ absurd hlast.1 hm_last⟩⟩
    else 0

private lemma freeEntry_add (p q r : ℕ)
    (v₁ v₂ : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (m : Fin r) (a : Fin p) (b : Fin q) :
    freeEntry p q r (v₁ + v₂) m a b =
      freeEntry p q r v₁ m a b + freeEntry p q r v₂ m a b := by
  simp only [freeEntry]; split_ifs <;> simp

private lemma freeEntry_smul (p q r : ℕ) (c : ℝ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (m : Fin r) (a : Fin p) (b : Fin q) :
    freeEntry p q r (c • v) m a b = c * freeEntry p q r v m a b := by
  simp only [freeEntry]; split_ifs <;> simp

private def lastRowZeroEntry (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (i : Fin p) : ℝ :=
  -∑ m : Fin r, ∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then freeEntry p q r v m i b else 0

private lemma lastRowZeroEntry_add (p q r : ℕ)
    (v₁ v₂ : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (i : Fin p) :
    lastRowZeroEntry p q r (v₁ + v₂) k i =
      lastRowZeroEntry p q r v₁ k i + lastRowZeroEntry p q r v₂ k i := by
  simp only [lastRowZeroEntry, freeEntry_add]
  have h1 : ∀ m : Fin r, (∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then
      freeEntry p q r v₁ m i b + freeEntry p q r v₂ m i b else 0) =
      (∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then freeEntry p q r v₁ m i b else 0) +
      (∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then freeEntry p q r v₂ m i b else 0) := by
    intro m; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_add_distrib, neg_add]

private lemma lastRowZeroEntry_smul (p q r : ℕ) (c : ℝ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (i : Fin p) :
    lastRowZeroEntry p q r (c • v) k i = c * lastRowZeroEntry p q r v k i := by
  simp only [lastRowZeroEntry, freeEntry_smul]
  have h1 : ∀ m : Fin r, (∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then
      c * freeEntry p q r v m i b else 0) =
      c * (∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then freeEntry p q r v m i b else 0) := by
    intro m; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.mul_sum, mul_neg]

private def lastColZeroEntry (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (j : Fin q) : ℝ :=
  -∑ m : Fin r, ∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then freeEntry p q r v m a j else 0

private lemma lastColZeroEntry_add (p q r : ℕ)
    (v₁ v₂ : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (j : Fin q) :
    lastColZeroEntry p q r (v₁ + v₂) k j =
      lastColZeroEntry p q r v₁ k j + lastColZeroEntry p q r v₂ k j := by
  simp only [lastColZeroEntry, freeEntry_add]
  have h1 : ∀ m : Fin r, (∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then
      freeEntry p q r v₁ m a j + freeEntry p q r v₂ m a j else 0) =
      (∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then freeEntry p q r v₁ m a j else 0) +
      (∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then freeEntry p q r v₂ m a j else 0) := by
    intro m; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_add_distrib, neg_add]

private lemma lastColZeroEntry_smul (p q r : ℕ) (c : ℝ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (j : Fin q) :
    lastColZeroEntry p q r (c • v) k j = c * lastColZeroEntry p q r v k j := by
  simp only [lastColZeroEntry, freeEntry_smul]
  have h1 : ∀ m : Fin r, (∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then
      c * freeEntry p q r v m a j else 0) =
      c * (∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then freeEntry p q r v m a j else 0) := by
    intro m; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.mul_sum, mul_neg]

private def lastCornerEntry (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ) (k : Fin r) : ℝ :=
  -∑ a : Fin p, ∑ b : Fin q,
    if a.1 = 0 ∧ b.1 = 0 then 0
    else if a.1 = 0 then lastColZeroEntry p q r v k b
    else if b.1 = 0 then lastRowZeroEntry p q r v k a
    else freeEntry p q r v k a b

private lemma lastCornerEntry_add (p q r : ℕ)
    (v₁ v₂ : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ) (k : Fin r) :
    lastCornerEntry p q r (v₁ + v₂) k =
      lastCornerEntry p q r v₁ k + lastCornerEntry p q r v₂ k := by
  simp only [lastCornerEntry, freeEntry_add, lastColZeroEntry_add, lastRowZeroEntry_add]
  have h1 : ∀ a : Fin p, (∑ b : Fin q,
      if a.1 = 0 ∧ b.1 = 0 then 0
      else if a.1 = 0 then lastColZeroEntry p q r v₁ k b + lastColZeroEntry p q r v₂ k b
      else if b.1 = 0 then lastRowZeroEntry p q r v₁ k a + lastRowZeroEntry p q r v₂ k a
      else freeEntry p q r v₁ k a b + freeEntry p q r v₂ k a b) =
      (∑ b : Fin q, if a.1 = 0 ∧ b.1 = 0 then 0
        else if a.1 = 0 then lastColZeroEntry p q r v₁ k b
        else if b.1 = 0 then lastRowZeroEntry p q r v₁ k a
        else freeEntry p q r v₁ k a b) +
      (∑ b : Fin q, if a.1 = 0 ∧ b.1 = 0 then 0
        else if a.1 = 0 then lastColZeroEntry p q r v₂ k b
        else if b.1 = 0 then lastRowZeroEntry p q r v₂ k a
        else freeEntry p q r v₂ k a b) := by
    intro a; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_add_distrib, neg_add]

private lemma lastCornerEntry_smul (p q r : ℕ) (c : ℝ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ) (k : Fin r) :
    lastCornerEntry p q r (c • v) k = c * lastCornerEntry p q r v k := by
  simp only [lastCornerEntry, freeEntry_smul, lastColZeroEntry_smul, lastRowZeroEntry_smul]
  have h1 : ∀ a : Fin p, (∑ b : Fin q,
      if a.1 = 0 ∧ b.1 = 0 then 0
      else if a.1 = 0 then c * lastColZeroEntry p q r v k b
      else if b.1 = 0 then c * lastRowZeroEntry p q r v k a
      else c * freeEntry p q r v k a b) =
      c * (∑ b : Fin q, if a.1 = 0 ∧ b.1 = 0 then 0
        else if a.1 = 0 then lastColZeroEntry p q r v k b
        else if b.1 = 0 then lastRowZeroEntry p q r v k a
        else freeEntry p q r v k a b) := by
    intro a; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.mul_sum, mul_neg]

/-- Linear map reconstructing a difference tensor `X - X₀` of two points in a column-row polytope
from its free polytope coordinates (`isFreePolyPos p q r`). -/
def polyDiffToTensor (p q r : ℕ) :
    ({x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ) →ₗ[ℝ] Tensor3 p q r ℝ where
  toFun v k := Matrix.of fun i j ↦
    if k.1 = r - 1 then
      if k.1 = 0 then 0
      else if i.1 = 0 then
        if j.1 = 0 then lastCornerEntry p q r v k
        else lastColZeroEntry p q r v k j
      else if j.1 = 0 then lastRowZeroEntry p q r v k i
      else freeEntry p q r v k i j
    else if i.1 = 0 ∧ j.1 = 0 then -∑ a : Fin p, ∑ b : Fin q, freeEntry p q r v k a b
    else freeEntry p q r v k i j
  map_add' v₁ v₂ := by
    ext k i j
    simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply, freeEntry_add,
      lastCornerEntry_add, lastColZeroEntry_add, lastRowZeroEntry_add]
    split_ifs <;>
      first | rfl | rw [add_zero] | (simp only [Finset.sum_add_distrib]; ring)
  map_smul' c v := by
    ext k i j
    simp only [Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      freeEntry_smul, lastCornerEntry_smul, lastColZeroEntry_smul, lastRowZeroEntry_smul]
    split_ifs <;> simp [← Finset.mul_sum, mul_neg]

private lemma polyDiffToTensor_apply (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    (k : Fin r) (i : Fin p) (j : Fin q) :
    polyDiffToTensor p q r v k i j =
      if k.1 = r - 1 then
        if k.1 = 0 then 0
        else if i.1 = 0 then
          if j.1 = 0 then lastCornerEntry p q r v k
          else lastColZeroEntry p q r v k j
        else if j.1 = 0 then lastRowZeroEntry p q r v k i
        else freeEntry p q r v k i j
      else if i.1 = 0 ∧ j.1 = 0 then -∑ a : Fin p, ∑ b : Fin q, freeEntry p q r v k a b
      else freeEntry p q r v k i j := rfl

/-- On every free polytope coordinate `(k, i, j)`, `polyDiffToTensor p q r v` evaluates to
`v ⟨(k, i, j), hx⟩` (assuming $p \le q$). -/
theorem polyDiffToTensor_apply_of_isFreePolyPos {p q r : ℕ} (hpq : p ≤ q)
    (v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ)
    {k : Fin r} {i : Fin p} {j : Fin q} (hx : isFreePolyPos p q r (k, i, j)) :
    polyDiffToTensor p q r v k i j = v ⟨(k, i, j), hx⟩ := by
  have hx' := hx
  rw [isFreePolyPos_iff, isFreeConePos_iff] at hx'
  rcases hx' with ⟨⟨hvan, hk0_imp⟩, hnot00, hnot_last⟩
  dsimp only at hvan hk0_imp hnot00 hnot_last
  rw [polyDiffToTensor_apply]
  by_cases hr2 : r < 2
  · exfalso; have := k.isLt; have hi0 := hk0_imp (by omega)
    exact hnot_last ⟨by omega, Or.inl hi0⟩
  have hr : 2 ≤ r := not_lt.mp hr2
  by_cases hk_last : k.1 = r - 1
  · have hk0 : k.1 ≠ 0 := by omega
    have hi0 : i.1 ≠ 0 := fun hi ↦ hnot_last ⟨hk_last, Or.inl hi⟩
    have hj0 : j.1 ≠ 0 := fun hj ↦ hnot_last ⟨hk_last, Or.inr hj⟩
    simp only [eq_true hk_last, eq_false hk0, eq_false hi0, eq_false hj0, ↓reduceIte]
    simp only [freeEntry, eq_false hk0, eq_true hk_last, eq_true hi0, eq_true hj0,
      eq_true hvan, and_self, ↓reduceDIte]
  · simp only [eq_false hk_last, eq_false hnot00, ↓reduceIte]
    by_cases hk0 : k.1 = 0
    · have hi0 : i.1 = 0 := hk0_imp hk0
      have hj_pos : 1 ≤ j.1 := by omega
      have hjp : j.1 < p := by simpa [hk0, hi0] using hvan
      have hsum1 : 1 ≤ i.1 + j.1 := by omega
      have hsump : i.1 + j.1 < p := by omega
      have hsumq : i.1 + j.1 < q := lt_of_lt_of_le hsump hpq
      simp only [freeEntry, eq_true hk0, eq_true hr, eq_true hsum1, eq_true hsump,
        eq_true hsumq, and_self, ↓reduceDIte]
      congr 1
      exact Subtype.ext (Prod.ext rfl
        (Prod.ext (Fin.ext hi0.symm) (Fin.ext (by dsimp; omega))))
    · simp only [freeEntry, eq_false hk0, eq_false hk_last, eq_true hnot00, eq_true hvan,
        and_self, ↓reduceDIte]

theorem polyDiffToTensor_injective {p q r : ℕ} (hpq : p ≤ q) :
    Function.Injective (polyDiffToTensor p q r) := by
  intro v₁ v₂ h
  ext ⟨⟨k, i, j⟩, hx⟩
  have h1 := congrFun (congrFun (congrFun h k) i) j
  rwa [polyDiffToTensor_apply_of_isFreePolyPos hpq v₁ hx,
    polyDiffToTensor_apply_of_isFreePolyPos hpq v₂ hx] at h1

private lemma sub_eq_polyDiffToTensor_of_marginals {p q r : ℕ} (hr : 2 ≤ r) (hpq : p ≤ q)
    {X₀ X : Tensor3 p q r ℝ} (hX₀_cone : X₀ ∈ crCone p q r) (hX_cone : X ∈ crCone p q r)
    (hrowZ : ∀ i : Fin p, rowMarginal (X - X₀) i = 0)
    (hcolZ : ∀ j : Fin q, colMarginal (X - X₀) j = 0)
    (hlevZ : ∀ k : Fin r, levelMarginal (X - X₀) k = 0) :
    ∃ v, X = X₀ + polyDiffToTensor p q r v := by
  let Z : Tensor3 p q r ℝ := X - X₀
  let v : {x : Fin r × Fin p × Fin q // isFreePolyPos p q r x} → ℝ :=
    fun x ↦ Z x.1.1 x.1.2.1 x.1.2.2
  refine ⟨v, ?_⟩
  have hZ : Z = polyDiffToTensor p q r v := by
    have hZ_van (k : Fin r) (i : Fin p) (j : Fin q) (h : p * (k.1 + 1) < i.1 + j.1 + 1) :
        Z k i j = 0 := by
      have h1 := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX_cone).2.1).1 k i j h
      have h0 := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX₀_cone).2.1).1 k i j h
      simp [Z, h1, h0]
    have hZ_lvl0 (k : Fin r) (hk0 : k.1 = 0) (i : Fin p) (j : Fin q) :
        Z k i j = if hij : i.1 + j.1 < p then if hq : i.1 + j.1 < q then
          Z k ⟨0, i.pos⟩ ⟨i.1 + j.1, hq⟩ else 0 else 0 := by
      obtain ⟨kv, hkv⟩ := k; dsimp at hk0; subst hk0
      have hfl := firstLevel_apply_eq_diagEntry hpq hkv hX_cone i j
      have hfl₀ := firstLevel_apply_eq_diagEntry hpq hkv hX₀_cone i j
      change X ⟨0, hkv⟩ i j - X₀ ⟨0, hkv⟩ i j = _
      rw [hfl, hfl₀]
      split_ifs with hij hq
      · rw [diagEntry_of_lt X hkv hij hq, diagEntry_of_lt X₀ hkv hij hq]; rfl
      · exact absurd (lt_of_lt_of_le hij hpq) hq
      · ring
    have hfree_eq (m : Fin r) (a : Fin p) (b : Fin q) :
        (m.1 = r - 1 → a.1 ≠ 0 ∧ b.1 ≠ 0) → (m.1 ≠ r - 1 → ¬(a.1 = 0 ∧ b.1 = 0)) →
          freeEntry p q r v m a b = Z m a b := by
      intro hlast hnot
      simp only [freeEntry]
      by_cases hm0 : m.1 = 0
      · have hm_nl : m.1 ≠ r - 1 := by omega
        have hnot' := hnot hm_nl
        have h1 : 1 ≤ a.1 + b.1 := by omega
        simp only [eq_true hm0, eq_true hr, eq_true h1, true_and, ↓reduceDIte]
        by_cases hap : a.1 + b.1 < p
        · have haq : a.1 + b.1 < q := lt_of_lt_of_le hap hpq
          simp only [eq_true hap, eq_true haq, and_self, ↓reduceDIte]
          rw [hZ_lvl0 m hm0 a b]
          simp only [eq_true hap, eq_true haq, ↓reduceDIte]
          rfl
        · simp only [eq_false hap, false_and, ↓reduceDIte]
          rw [hZ_lvl0 m hm0 a b]
          simp only [eq_false hap, ↓reduceDIte]
      · by_cases hm_last : m.1 = r - 1
        · have ⟨ha0, hb0⟩ := hlast hm_last
          simp only [eq_false hm0, eq_true hm_last, eq_true ha0, eq_true hb0, true_and,
            ↓reduceDIte]
          split_ifs with hvan
          · rfl
          · exact (hZ_van m a b (by omega)).symm
        · have hnot' := hnot hm_last
          simp only [eq_false hm0, eq_false hm_last, eq_true hnot', true_and, ↓reduceDIte]
          split_ifs with hvan
          · rfl
          · exact (hZ_van m a b (by omega)).symm
    have hfree_00 (m : Fin r) (hm_nl : m.1 ≠ r - 1) (a : Fin p) (b : Fin q)
        (ha0 : a.1 = 0) (hb0 : b.1 = 0) : freeEntry p q r v m a b = 0 := by
      simp only [freeEntry]; split_ifs <;> first | rfl | omega
    have hlast_row (k : Fin r) (hk_last : k.1 = r - 1) (i : Fin p) (hi0 : i.1 ≠ 0)
        (hq0 : 0 < q) : lastRowZeroEntry p q r v k i = Z k i ⟨0, hq0⟩ := by
      have hrw := hrowZ i
      change rowMarginal Z i = 0 at hrw
      rw [rowMarginal_apply,
        ← Fintype.sum_prod_type (f := fun y : Fin r × Fin q ↦ Z y.1 i y.2)] at hrw
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k, (⟨0, hq0⟩ : Fin q)))] at hrw
      dsimp only at hrw
      have hsum : (∑ y ∈ Finset.univ.erase (k, (⟨0, hq0⟩ : Fin q)), Z y.1 i y.2) =
          ∑ m : Fin r, ∑ b : Fin q, if m ≠ k ∨ b.1 ≠ 0 then freeEntry p q r v m i b else 0 := by
        have her : Finset.univ.erase (k, (⟨0, hq0⟩ : Fin q)) =
            Finset.univ.filter (fun y : Fin r × Fin q ↦ y.1 ≠ k ∨ y.2.1 ≠ 0) := by
          ext y; simp [Prod.ext_iff, Fin.ext_iff]; tauto
        rw [her, Finset.sum_filter, ← Fintype.sum_prod_type
          (f := fun y : Fin r × Fin q ↦
            if y.1 ≠ k ∨ y.2.1 ≠ 0 then freeEntry p q r v y.1 i y.2 else 0)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y.1 ≠ k ∨ y.2.1 ≠ 0
        · simp only [eq_true hy, ↓reduceIte]
          exact (hfree_eq y.1 i y.2
            (fun hy_last ↦ ⟨hi0, by
              rcases hy with hmk | hb0
              · exact absurd (Fin.ext (hy_last.trans hk_last.symm)) hmk
              · exact hb0⟩)
            (fun _ ⟨ha0, _⟩ ↦ hi0 ha0)).symm
        · simp only [eq_false hy, ↓reduceIte]
      rw [lastRowZeroEntry]; linarith
    have hlast_col (k : Fin r) (hk_last : k.1 = r - 1) (j : Fin q) (hj0 : j.1 ≠ 0)
        (hp0 : 0 < p) : lastColZeroEntry p q r v k j = Z k ⟨0, hp0⟩ j := by
      have hcw := hcolZ j
      change colMarginal Z j = 0 at hcw
      rw [colMarginal_apply,
        ← Fintype.sum_prod_type (f := fun y : Fin r × Fin p ↦ Z y.1 y.2 j)] at hcw
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k, (⟨0, hp0⟩ : Fin p)))] at hcw
      dsimp only at hcw
      have hsum : (∑ y ∈ Finset.univ.erase (k, (⟨0, hp0⟩ : Fin p)), Z y.1 y.2 j) =
          ∑ m : Fin r, ∑ a : Fin p, if m ≠ k ∨ a.1 ≠ 0 then freeEntry p q r v m a j else 0 := by
        have her : Finset.univ.erase (k, (⟨0, hp0⟩ : Fin p)) =
            Finset.univ.filter (fun y : Fin r × Fin p ↦ y.1 ≠ k ∨ y.2.1 ≠ 0) := by
          ext y; simp [Prod.ext_iff, Fin.ext_iff]; tauto
        rw [her, Finset.sum_filter, ← Fintype.sum_prod_type
          (f := fun y : Fin r × Fin p ↦
            if y.1 ≠ k ∨ y.2.1 ≠ 0 then freeEntry p q r v y.1 y.2 j else 0)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y.1 ≠ k ∨ y.2.1 ≠ 0
        · simp only [eq_true hy, ↓reduceIte]
          exact (hfree_eq y.1 y.2 j
            (fun hy_last ↦ ⟨by
              rcases hy with hmk | ha0
              · exact absurd (Fin.ext (hy_last.trans hk_last.symm)) hmk
              · exact ha0, hj0⟩)
            (fun _ ⟨_, hb0⟩ ↦ hj0 hb0)).symm
        · simp only [eq_false hy, ↓reduceIte]
      rw [lastColZeroEntry]; linarith
    ext k i j
    rw [polyDiffToTensor_apply]
    by_cases hk_last : k.1 = r - 1
    · have hk0 : k.1 ≠ 0 := by omega
      simp only [eq_true hk_last, eq_false hk0, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      · by_cases hj0 : j.1 = 0
        · simp only [eq_true hi0, eq_true hj0, ↓reduceIte]
          rw [lastCornerEntry]
          have hlw := hlevZ k
          change levelMarginal Z k = 0 at hlw
          rw [levelMarginal_apply,
            ← Fintype.sum_prod_type (f := fun y : Fin p × Fin q ↦ Z k y.1 y.2)] at hlw
          rw [← Finset.add_sum_erase Finset.univ _
            (Finset.mem_univ ((⟨0, i.pos⟩ : Fin p), (⟨0, j.pos⟩ : Fin q)))] at hlw
          dsimp only at hlw
          have hsum : (∑ y ∈ Finset.univ.erase ((⟨0, i.pos⟩ : Fin p), (⟨0, j.pos⟩ : Fin q)),
                Z k y.1 y.2) =
              ∑ a : Fin p, ∑ b : Fin q,
                if a.1 = 0 ∧ b.1 = 0 then 0
                else if a.1 = 0 then lastColZeroEntry p q r v k b
                else if b.1 = 0 then lastRowZeroEntry p q r v k a
                else freeEntry p q r v k a b := by
            rw [← Fintype.sum_prod_type (f := fun y : Fin p × Fin q ↦
              if y.1.1 = 0 ∧ y.2.1 = 0 then 0
              else if y.1.1 = 0 then lastColZeroEntry p q r v k y.2
              else if y.2.1 = 0 then lastRowZeroEntry p q r v k y.1
              else freeEntry p q r v k y.1 y.2)]
            have h00 : (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then (0 : ℝ) else
                if (0 : ℕ) = 0 then lastColZeroEntry p q r v k ⟨0, j.pos⟩
                else if (0 : ℕ) = 0 then lastRowZeroEntry p q r v k ⟨0, i.pos⟩
                else freeEntry p q r v k ⟨0, i.pos⟩ ⟨0, j.pos⟩) = 0 := by simp
            rw [← Finset.add_sum_erase Finset.univ _
              (Finset.mem_univ ((⟨0, i.pos⟩ : Fin p), (⟨0, j.pos⟩ : Fin q)))]
            dsimp only; rw [h00, zero_add]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hne : ¬(y.1.1 = 0 ∧ y.2.1 = 0) := by
              rintro ⟨h1, h2⟩
              exact (Finset.mem_erase.mp hy).1 (Prod.ext (Fin.ext h1) (Fin.ext h2))
            by_cases hy1 : y.1.1 = 0
            · have hy2 : y.2.1 ≠ 0 := fun h2 ↦ hne ⟨hy1, h2⟩
              simp only [eq_true hy1, eq_false hy2, and_false, ↓reduceIte]
              rw [hlast_col k hk_last y.2 hy2 i.pos,
                show (⟨0, i.pos⟩ : Fin p) = y.1 from Fin.ext hy1.symm]
            · by_cases hy2 : y.2.1 = 0
              · simp only [eq_false hy1, eq_true hy2, false_and, ↓reduceIte]
                rw [hlast_row k hk_last y.1 hy1 j.pos,
                  show (⟨0, j.pos⟩ : Fin q) = y.2 from Fin.ext hy2.symm]
              · simp only [eq_false hy1, eq_false hy2, false_and, ↓reduceIte]
                exact (hfree_eq k y.1 y.2 (fun _ ↦ ⟨hy1, hy2⟩) (fun h ↦ absurd hk_last h)).symm
          rw [show i = ⟨0, i.pos⟩ from Fin.ext hi0, show j = ⟨0, j.pos⟩ from Fin.ext hj0]
          linarith
        · simp only [eq_true hi0, eq_false hj0, ↓reduceIte]
          rw [hlast_col k hk_last j hj0 i.pos, show i = ⟨0, i.pos⟩ from Fin.ext hi0]
      · by_cases hj0 : j.1 = 0
        · simp only [eq_false hi0, eq_true hj0, ↓reduceIte]
          rw [hlast_row k hk_last i hi0 j.pos, show j = ⟨0, j.pos⟩ from Fin.ext hj0]
        · simp only [eq_false hi0, eq_false hj0, ↓reduceIte]
          exact (hfree_eq k i j (fun _ ↦ ⟨hi0, hj0⟩) (fun h ↦ absurd hk_last h)).symm
    · simp only [eq_false hk_last, ↓reduceIte]
      by_cases h00 : i.1 = 0 ∧ j.1 = 0
      · simp only [eq_true h00, ↓reduceIte]
        have hlw := hlevZ k
        change levelMarginal Z k = 0 at hlw
        rw [levelMarginal_apply,
          ← Fintype.sum_prod_type (f := fun y : Fin p × Fin q ↦ Z k y.1 y.2)] at hlw
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, j))] at hlw
        dsimp only at hlw
        have hsum : (∑ y ∈ Finset.univ.erase (i, j), Z k y.1 y.2) =
            ∑ a : Fin p, ∑ b : Fin q, freeEntry p q r v k a b := by
          rw [← Fintype.sum_prod_type
            (f := fun y : Fin p × Fin q ↦ freeEntry p q r v k y.1 y.2),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, j))]
          dsimp only
          rw [hfree_00 k hk_last i j h00.1 h00.2, zero_add]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hne : ¬(y.1.1 = 0 ∧ y.2.1 = 0) := by
            rintro ⟨h1, h2⟩
            exact (Finset.mem_erase.mp hy).1
              (Prod.ext (Fin.ext (h1.trans h00.1.symm)) (Fin.ext (h2.trans h00.2.symm)))
          exact (hfree_eq k y.1 y.2 (fun h ↦ absurd h hk_last) (fun _ ↦ hne)).symm
        linarith
      · simp only [eq_false h00, ↓reduceIte]
        exact (hfree_eq k i j (fun h ↦ absurd h hk_last) (fun _ ↦ h00)).symm
  rw [← hZ]
  ext k i j
  simp [Z]

private lemma crPolytope_sub_mem_range_polyDiffToTensor {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    {X₀ X : Tensor3 lam.parts.card mu.parts.card r ℝ}
    (hX₀ : X₀ ∈ crPolytope lam mu tau) (hX : X ∈ crPolytope lam mu tau) :
    ∃ v, X = X₀ + polyDiffToTensor lam.parts.card mu.parts.card r v := by
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff] at hX₀ hX
  refine sub_eq_polyDiffToTensor_of_marginals hr hpq hX₀.2 hX.2 (fun i ↦ ?_) (fun j ↦ ?_)
    fun k ↦ ?_
  · rw [rowMarginal_apply]
    simp only [Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib, ← rowMarginal_apply]
    linarith [congrFun hX.1.1 i, congrFun hX₀.1.1 i]
  · rw [colMarginal_apply]
    simp only [Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib, ← colMarginal_apply]
    linarith [congrFun hX.1.2.1 j, congrFun hX₀.1.2.1 j]
  · rw [levelMarginal_apply]
    simp only [Pi.sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib, ← levelMarginal_apply]
    linarith [congrFun hX.1.2.2 k, congrFun hX₀.1.2.2 k]

/-- **Affine dimension upper bound for column-row polytopes (`teor:dim-crpolytope`)**: if $2 \le r$
and $p \le q \le p r$, then `Convex.affineDim (crPolytope lam mu tau) ≤ dimBound p q r`. -/
theorem affineDim_crPolytope_le {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (hr : 2 ≤ r) (hpq : lam.parts.card ≤ mu.parts.card)
    (hqpr : mu.parts.card ≤ lam.parts.card * r) :
    Convex.affineDim (crPolytope lam mu tau) ≤ dimBound lam.parts.card mu.parts.card r := by
  by_cases hp : lam.parts.card = 0
  · have hsub : (crPolytope lam mu tau).Subsingleton := fun X _ Y _ ↦ by
      ext k i j; exact Fin.elim0 ⟨i.1, by omega⟩
    rw [Convex.affineDim_eq_zero_iff_subsingleton.mpr hsub]
    exact Nat.zero_le _
  have hp_pos : 0 < lam.parts.card := Nat.pos_of_ne_zero hp
  by_cases hne : (crPolytope lam mu tau).Nonempty
  · obtain ⟨X₀, hX₀⟩ := hne
    refine (affineDim_le_of_subset_vadd_range X₀
      (polyDiffToTensor lam.parts.card mu.parts.card r) (crPolytope lam mu tau)
      fun Y hY ↦ crPolytope_sub_mem_range_polyDiffToTensor hr hpq hX₀ hY).trans_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, card_isFreePolyPos hp_pos hr hpq hqpr]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Convex.affineDim_empty]
    exact Nat.zero_le _

end PolytopeDimBound

/-! ### Remarks on $r = 1$ and permutation optimality (`obses:condiciones en parametros de CR-2`) -/

section ParameterRemarks

private lemma crPolytope_rOne_eq_empty_of_le_of_ne {n : ℕ} {lam mu : n.Partition}
    (tau : Fin 1 → ℕ) (hpq : lam.parts.card ≤ mu.parts.card) (hne : lam ≠ mu) :
    crPolytope lam mu tau = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff] at hX
  rcases hX with ⟨⟨hrm, hcm, _⟩, hXc⟩
  let p := lam.parts.card; let q := mu.parts.card
  have hfl := firstLevel_apply_eq_diagEntry hpq one_pos hXc
  have hsum_row (i : Fin p) : (partVec lam i : ℝ) = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := by
    rw [← congrFun hrm i, rowMarginal_apply, Fin.sum_univ_one]
    calc ∑ j : Fin q, X 0 i j
        = ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i.1 + j.1 < p), diagEntry X (i.1 + j.1) := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ hfl i j
      _ = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun u hu ↦ ⟨⟨u - i.1, lt_of_lt_of_le (by have := Finset.mem_Ico.mp hu; omega) hpq⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
              by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
            fun _ _ ↦ rfl
  have hsum_col (j : Fin q) (hj : j.1 < p) :
      (partVec mu j : ℝ) = ∑ u ∈ Finset.Ico j.1 p, diagEntry X u := by
    rw [← congrFun hcm j, colMarginal_apply, Fin.sum_univ_one]
    calc ∑ i : Fin p, X 0 i j
        = ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 + j.1 < p), diagEntry X (i.1 + j.1) := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ hfl i j
      _ = ∑ u ∈ Finset.Ico j.1 p, diagEntry X u := Finset.sum_bij (fun i _ ↦ i.1 + j.1)
            (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun u hu ↦ ⟨⟨u - j.1, by have := Finset.mem_Ico.mp hu; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
              by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
            fun _ _ ↦ rfl
  have hpq_eq : p = q := by
    by_contra hne_pq
    have hp_lt : p < q := lt_of_le_of_ne hpq hne_pq
    let jq : Fin q := ⟨p, hp_lt⟩
    have h0 : (partVec mu jq : ℝ) = 0 := by
      rw [← congrFun hcm jq, colMarginal_apply, Fin.sum_univ_one]
      refine Finset.sum_eq_zero fun i _ ↦ (hfl i jq).trans (dite_eq_right_iff.mpr fun h ↦ ?_)
      dsimp only [jq, p] at h; omega
    have hpos : (0 : ℝ) < partVec mu jq := by exact_mod_cast partVec_pos mu jq
    linarith
  have hrow_eq : ∀ i : ℕ, (YoungDiagram.ofPartition lam).rowLen i =
      (YoungDiagram.ofPartition mu).rowLen i := by
    intro i
    by_cases hip : i < p
    · have hiq : i < q := by omega
      have heq : (partVec lam ⟨i, hip⟩ : ℝ) = partVec mu ⟨i, hiq⟩ :=
        (hsum_row ⟨i, hip⟩).trans (hsum_col ⟨i, hiq⟩ hip).symm
      rw [partVec_apply, partVec_apply] at heq
      exact Nat.cast_injective heq
    · have hlam0 : (YoungDiagram.ofPartition lam).rowLen i = 0 :=
        (YoungDiagram.ofPartition lam).rowLen_eq_zero_of_colLen_le
          ((YoungDiagram.colLen_zero_ofPartition lam).le.trans (not_lt.mp hip))
      have hmu0 : (YoungDiagram.ofPartition mu).rowLen i = 0 :=
        (YoungDiagram.ofPartition mu).rowLen_eq_zero_of_colLen_le
          ((YoungDiagram.colLen_zero_ofPartition mu).le.trans (by omega))
      exact hlam0.trans hmu0.symm
  exact hne (YoungDiagram.ofPartition_injective
    (YoungDiagram.rowLen_injective (funext hrow_eq)))

/-- **Remark (1), empty case**: for $r = 1$, $\mathrm{CR}(\lambda, \mu; \tau) = \varnothing$
whenever $\lambda \ne \mu$ (or whenever $\tau_1 \ne n$). -/
theorem crPolytope_rOne_eq_empty {n : ℕ} (lam mu : n.Partition) (tau : Fin 1 → ℕ)
    (h : lam ≠ mu ∨ tau 0 ≠ n) : crPolytope lam mu tau = ∅ := by
  rcases h with hne | htau
  · by_cases hpq : lam.parts.card ≤ mu.parts.card
    · exact crPolytope_rOne_eq_empty_of_le_of_ne tau hpq hne
    · have hE := crPolytope_rOne_eq_empty_of_le_of_ne (lam := mu) (mu := lam)
        tau (by omega) hne.symm
      rw [Set.eq_empty_iff_forall_notMem] at hE ⊢
      intro X hX
      exact hE (transpose3 X) (mem_crPolytope_transpose3_iff.mpr hX)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro X hX
    rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
      mem_marginalAffineSpace_iff] at hX
    have hsum1 : ∑ i : Fin lam.parts.card, (partVec lam i : ℝ) = n := by
      exact_mod_cast sum_partVec lam
    have hsum2 : ∑ i : Fin lam.parts.card, rowMarginal X i =
        ∑ k : Fin 1, levelMarginal X k := by
      simp only [rowMarginal_apply, levelMarginal_apply, Fin.sum_univ_one]
    have hsum_row : ∑ i : Fin lam.parts.card, rowMarginal X i = n := by
      simp_rw [congrFun hX.1.1]; exact hsum1
    have hsum_lev : ∑ k : Fin 1, levelMarginal X k = (tau 0 : ℝ) := by
      simp_rw [congrFun hX.1.2.2, Fin.sum_univ_one]
    have hcast : (tau 0 : ℝ) = (n : ℝ) := by linarith
    exact htau (Nat.cast_injective hcast)

/-- **Remark (1), singleton case**: when $r = 1$, $\tau_1 = n$, and $\lambda = \mu$, the
column-row polytope $\mathrm{CR}(\lambda, \lambda; (n))$ contains a unique real tensor, and every
tensor in it is integral. -/
theorem crPolytope_rOne_eq_singleton {n : ℕ} (lam : n.Partition) (tau : Fin 1 → ℕ)
    (htau : tau 0 = n) :
    (∃! X : Tensor3 lam.parts.card lam.parts.card 1 ℝ, X ∈ crPolytope lam lam tau) ∧
      ∀ X : Tensor3 lam.parts.card lam.parts.card 1 ℝ,
        X ∈ crPolytope lam lam tau → IsIntTensor X := by
  let p := lam.parts.card
  let diff (d : ℕ) : ℕ :=
    if hd : d < p then partVec lam ⟨d, hd⟩ -
      if hd1 : d + 1 < p then partVec lam ⟨d + 1, hd1⟩ else 0 else 0
  let A : Tensor3 p p 1 ℕ := fun _ ↦ Matrix.of fun i j ↦ diff (i.1 + j.1)
  let X₀ : Tensor3 p p 1 ℝ := natToRealTensor A
  have hdiff_tele (a : ℕ) (ha : a ≤ p) :
      (∑ u ∈ Finset.Ico a p, diff u) = if h : a < p then partVec lam ⟨a, h⟩ else 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
    induction d generalizing a with
    | zero =>
      rw [show a = p by omega, Finset.Ico_self, Finset.sum_empty,
        dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl p)]
    | succ d ih =>
      have hap : a < p := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hap, ih (a + 1) (by omega) (by omega)]
      simp only [diff, dite_eq_left_of_eq_true (eq_true hap)]
      by_cases ha1 : a + 1 < p
      · have hanti : partVec lam ⟨a + 1, ha1⟩ ≤ partVec lam ⟨a, hap⟩ :=
          antitone_partVec lam (Fin.mk_le_mk.mpr (Nat.le_succ a))
        simp only [dite_eq_left_of_eq_true (eq_true ha1)]; omega
      · simp [ha1]
  have hrow_A (i : Fin p) : (∑ j : Fin p, A 0 i j) = partVec lam i := by
    have hbij : (∑ j : Fin p, A 0 i j) = ∑ u ∈ Finset.Ico i.1 p, diff u := by
      calc ∑ j : Fin p, A 0 i j
          = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i.1 + j.1 < p), diff (i.1 + j.1) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [A, Matrix.of_apply, diff]; split_ifs <;> rfl
        _ = ∑ u ∈ Finset.Ico i.1 p, diff u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun u hu ↦ ⟨⟨u - i.1, by have := Finset.mem_Ico.mp hu; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
              fun _ _ ↦ rfl
    rw [hbij, hdiff_tele i.1 i.isLt.le, dite_eq_left_of_eq_true (eq_true i.isLt)]
  have hX₀_val (k : Fin 1) (i j : Fin p) : X₀ k i j = (diff (i.1 + j.1) : ℝ) := by
    simp [X₀, A]
  have hX₀_cone : X₀ ∈ crCone p p 1 := by
    have h0 : ∀ k i j, 0 ≤ X₀ k i j := fun _ _ _ ↦ by simp [X₀, Nat.cast_nonneg]
    have hvan : SatisfiesVanishing X₀ := by
      rw [satisfiesVanishing_iff_entries]
      refine ⟨fun k i j h ↦ ?_, fun k i j h ↦ ?_⟩ <;>
        (obtain rfl : k = 0 := Fin.ext (Fin.val_eq_zero k)
         simp only [Fin.val_zero, zero_add, mul_one] at h
         simp [hX₀_val, diff, show ¬ i.1 + j.1 < p by omega])
    have hcol : SatisfiesColIneq X₀ := by
      rw [satisfiesColIneq_iff, matrixColIneq_iff]; intro j hj i hi1 hij
      have hj' : j + 1 < p := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      rw [mul_one] at hij
      refine le_of_eq (Finset.sum_bij
        (fun k hk ↦ (⟨k.1 + 1, by simp only [Finset.mem_filter] at hk; omega⟩ : Fin (p * 1)))
        (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
        (fun k' hk' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          exact ⟨⟨k'.1 - 1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by dsimp; omega)⟩)
        fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [matCol_apply, hX₀_val, Nat.mod_eq_of_lt (by omega : k.1 < p),
        Nat.mod_eq_of_lt (by omega : k.1 + 1 < p)]
      ring_nf
    have hrow : SatisfiesRowIneq X₀ := by
      rw [satisfiesRowIneq_iff, matrixRowIneq_iff]; intro i hi j hj1 hji
      have hi' : i + 1 < p := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [mul_one] at hji
      refine le_of_eq (Finset.sum_bij
        (fun l hl ↦ (⟨l.1 + 1, by simp only [Finset.mem_filter] at hl; omega⟩ : Fin (p * 1)))
        (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
        (fun l' hl' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
          exact ⟨⟨l'.1 - 1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by dsimp; omega)⟩)
        fun l hl ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [matRow_apply, hX₀_val, Nat.mod_eq_of_lt (by omega : l.1 < p),
        Nat.mod_eq_of_lt (by omega : l.1 + 1 < p)]
      ring_nf
    exact mem_crCone_iff.mpr ⟨h0, hvan, hcol, hrow⟩
  have hX₀_mem : X₀ ∈ crPolytope lam lam tau := by
    rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
      mem_marginalAffineSpace_iff]
    refine ⟨⟨funext fun i ↦ ?_, funext fun j ↦ ?_, funext fun k ↦ ?_⟩, hX₀_cone⟩
    · rw [rowMarginal_apply, Fin.sum_univ_one]
      simp only [X₀, natToRealTensor_apply]; exact_mod_cast hrow_A i
    · rw [colMarginal_apply, Fin.sum_univ_one]
      have hsym : ∑ i : Fin p, A 0 i j = ∑ i : Fin p, A 0 j i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [A, Nat.add_comm]
      simp only [X₀, natToRealTensor_apply]; exact_mod_cast hsym.trans (hrow_A j)
    · obtain rfl : k = 0 := Fin.ext (Fin.val_eq_zero k)
      rw [levelMarginal_apply, htau]
      have hsumA : ∑ i : Fin p, ∑ j : Fin p, A 0 i j = n := by
        simp_rw [hrow_A]; exact sum_partVec lam
      simp only [X₀, natToRealTensor_apply]; exact_mod_cast hsumA
  have huniq : ∀ X : Tensor3 p p 1 ℝ, X ∈ crPolytope lam lam tau → X = X₀ := by
    intro X hX
    rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
      mem_marginalAffineSpace_iff] at hX
    have hfl := firstLevel_apply_eq_diagEntry le_rfl one_pos hX.2
    have hsum_row (i : Fin p) : (partVec lam i : ℝ) = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := by
      rw [← congrFun hX.1.1 i, rowMarginal_apply, Fin.sum_univ_one]
      calc ∑ j : Fin p, X 0 i j
          = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i.1 + j.1 < p),
              diagEntry X (i.1 + j.1) := by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ hfl i j
        _ = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun u hu ↦ ⟨⟨u - i.1, by have := Finset.mem_Ico.mp hu; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
              fun _ _ ↦ rfl
    have hdiag (d : ℕ) (hd : d < p) : diagEntry X d = (diff d : ℝ) := by
      simp only [diff, dite_eq_left_of_eq_true (eq_true hd)]
      by_cases hd1 : d + 1 < p
      · have h1 := hsum_row ⟨d, hd⟩; have h2 := hsum_row ⟨d + 1, hd1⟩
        rw [Finset.sum_eq_sum_Ico_succ_bot hd] at h1
        have hanti : partVec lam ⟨d + 1, hd1⟩ ≤ partVec lam ⟨d, hd⟩ :=
          antitone_partVec lam (Fin.mk_le_mk.mpr (Nat.le_succ d))
        simp only [dite_eq_left_of_eq_true (eq_true hd1), Nat.cast_sub hanti]
        linarith
      · have h1 := hsum_row ⟨d, hd⟩
        have hd_eq : d + 1 = p := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hd, hd_eq, Finset.Ico_self, Finset.sum_empty,
          add_zero] at h1
        simp only [hd1, ↓reduceDIte, Nat.sub_zero]; exact h1.symm
    ext k i j
    obtain rfl : k = 0 := Fin.ext (Fin.val_eq_zero k)
    rw [hX₀_val 0 i j, show (0 : Fin 1) = ⟨0, one_pos⟩ from rfl, hfl i j]
    split_ifs with hij
    · exact hdiag (i.1 + j.1) hij
    · simp [diff, hij]
  exact ⟨⟨X₀, hX₀_mem, huniq⟩, fun X hX ↦ huniq X hX ▸ isIntTensor_natToRealTensor A⟩

/-- **Remark (1), Littlewood–Richardson count for $r = 1$**: `lrMultitableauCount lam mu tau` is
$1$ if $\lambda = \mu$ and $\tau_1 = n$, and $0$ otherwise. -/
theorem lrMultitableauCount_rOne_eq_ite {n : ℕ} (lam mu : n.Partition) (tau : Fin 1 → ℕ) :
    lrMultitableauCount lam mu tau = if lam = mu ∧ tau 0 = n then 1 else 0 := by
  rw [lrMultitableauCount_eq_intPointCount_crPolytope, intPointCount_def]
  split_ifs with h
  · obtain ⟨rfl, htau⟩ := h
    obtain ⟨⟨X₀, hX₀, huniq⟩, hint⟩ := crPolytope_rOne_eq_singleton lam tau htau
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ Subtype.ext ((huniq a.1 a.2.1).trans (huniq b.1 b.2.1).symm)⟩,
        ⟨⟨X₀, hX₀, hint X₀ hX₀⟩⟩⟩
  · push Not at h
    have hnot : lam ≠ mu ∨ tau 0 ≠ n := by
      by_cases heq : lam = mu <;> [exact Or.inr (h heq); exact Or.inl heq]
    have hem := crPolytope_rOne_eq_empty lam mu tau hnot
    have his : IsEmpty {X : Tensor3 lam.parts.card mu.parts.card 1 ℝ //
        X ∈ crPolytope lam mu tau ∧ IsIntTensor X} :=
      ⟨fun X ↦ Set.notMem_empty X.1 (hem ▸ X.2.1)⟩
    exact Nat.card_eq_zero.mpr (Or.inl his)

/-- Swapping the first two arguments leaves `dimBound` invariant. -/
theorem dimBound_comm_fst_snd (p q r : ℕ) : dimBound p q r = dimBound q p r := by
  simp only [dimBound_def]
  rw [mul_comm p q]
  have h1 : p * q * r + 2 - p.choose 2 - q.choose 2 - (p + q + r) =
      p * q * r + 2 - (p.choose 2 + q.choose 2) - (p + q + r) := by omega
  have h2 : q * p * r + 2 - q.choose 2 - p.choose 2 - (q + p + r) =
      q * p * r + 2 - (q.choose 2 + p.choose 2) - (q + p + r) := by omega
  rw [mul_comm q p] at h2; omega

/-- **Remark (2), permutation optimality**: when $r \le p$ and $r \le q$, `dimBound p q r` is at
most `dimBound a b c` for every permutation `(a, b, c)` of `(p, q, r)`. -/
theorem dimBound_le_of_perm {p q r a b c : ℕ} (hrp : r ≤ p) (hrq : r ≤ q)
    (hperm : [a, b, c].Perm [p, q, r]) : dimBound p q r ≤ dimBound a b c := by
  have hprod : a * b * c = p * q * r := by
    have hp := hperm.prod_eq
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    linarith
  have hsum : a + b + c = p + q + r := by
    have hs := hperm.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    omega
  have hchoose_sum : a.choose 2 + b.choose 2 + c.choose 2 =
      p.choose 2 + q.choose 2 + r.choose 2 := by
    have hc := (hperm.map (·.choose 2)).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
    omega
  have hc_mem : c ∈ [p, q, r] := hperm.mem_iff.mp (by simp)
  have hrc : r ≤ c := by
    rcases List.mem_cons.mp hc_mem with rfl | h
    · exact hrp
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hrq
      · rw [List.mem_singleton.mp h']
  have hrc_choose : r.choose 2 ≤ c.choose 2 := Nat.choose_le_choose 2 hrc
  rw [dimBound_def, dimBound_def]
  omega

/-- Choosing $r \le p$ minimizes `dimBound` over swapping the first and third coordinates. -/
theorem dimBound_le_swap_fst_thd {p q r : ℕ} (hrp : r ≤ p) (hrq : r ≤ q) :
    dimBound p q r ≤ dimBound r q p :=
  dimBound_le_of_perm hrp hrq
    ((List.Perm.swap q r [p]).trans
      ((List.Perm.cons q (List.Perm.swap p r [])).trans (List.Perm.swap p q [r])))

/-- Choosing $r \le q$ minimizes `dimBound` over swapping the second and third coordinates. -/
theorem dimBound_le_swap_snd_thd {p q r : ℕ} (hrp : r ≤ p) (hrq : r ≤ q) :
    dimBound p q r ≤ dimBound p r q :=
  dimBound_le_of_perm hrp hrq (List.Perm.cons p (List.Perm.swap q r []))

end ParameterRemarks

/-! ### Degree-of-freedom example $(p, q, r) = (3, 6, 3)$ (`ejem:grados-de-libertad-cr-363`) -/

section Example363

theorem dimBound_three_six_three : dimBound 3 6 3 = 26 := by decide

theorem card_isFreePolyPos_three_six_three :
    Fintype.card {x : Fin 3 × Fin 3 × Fin 6 // isFreePolyPos 3 6 3 x} = 26 := by
  rw [card_isFreePolyPos (by decide) (by decide) (by decide) (by decide),
    dimBound_three_six_three]

theorem affineDim_crPolytope_three_six_three_le {n : ℕ} (lam mu : n.Partition)
    (tau : Fin 3 → ℕ) (hp : lam.parts.card = 3) (hq : mu.parts.card = 6) :
    Convex.affineDim (crPolytope lam mu tau) ≤ 26 := by
  have h := affineDim_crPolytope_le lam mu tau (by decide) (by omega) (by omega)
  exact h.trans_eq (by rw [hp, hq, dimBound_three_six_three])

theorem isFreePolyPos_three_six_three_pattern :
    ¬isFreePolyPos 3 6 3 (0, 0, 0) ∧ isFreePolyPos 3 6 3 (0, 0, 1) ∧
      ¬isFreePolyPos 3 6 3 (0, 1, 1) ∧ ¬isFreePolyPos 3 6 3 (1, 0, 0) ∧
      isFreePolyPos 3 6 3 (1, 0, 1) ∧ ¬isFreePolyPos 3 6 3 (1, 1, 5) ∧
      ¬isFreePolyPos 3 6 3 (2, 0, 1) ∧ isFreePolyPos 3 6 3 (2, 1, 1) := by
  norm_num [isFreePolyPos_iff, isFreeConePos_iff]

end Example363

end Papers.arxiv_2510_16278
