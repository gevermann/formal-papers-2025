module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.LinearAlgebraic
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Folded Reed–Solomon List Recovery and Euclidean Duality (Section 5 Coding Theory)

This module proves the coding-theoretic ingredients needed for **Lemma 5.2** (`[LLPY24]` Lemma 6.1)
and **Theorem 5.3** of Agarwal and Kundu (`arXiv:2504.19470`):

1. Irreducibility of `X ^ (q - 1) - C γ` over a finite field `F` of size `q` for any primitive
   element `γ` (`orderOf γ = q - 1`).
2. Guruswami–Rudra combinatorial list recovery for `InformationTheory.frsCode γ m N K` via
   multiplicity-`r` multivariate interpolation and Frobenius root-finding mod `X ^ (q - 1) - C γ`,
   giving the list-size upper bound `≤ q ^ s`.
3. Exact Euclidean duality of `frsCode γ m N K` via `TauCeti.euclideanDual_reedSolomonCode`,
   identifying `frsDualCode γ m N K` as a coordinatewise-rescaled folded Reed–Solomon code
   `frsCode γ m N (m * N - K)` with block-Hamming-distance-preserving scaling.

## Main definitions

* `Papers.arxiv_2504_19470.FoldedRS.frsDualCode`: Euclidean dual of `frsCode γ m N K`.
* `Papers.arxiv_2504_19470.FoldedRS.frsDualScale`: coordinatewise nodal rescaling units.

## Main results

* `Papers.arxiv_2504_19470.FoldedRS.irreducible_X_pow_sub_C_of_orderOf`: irreducibility of
  `X ^ (q - 1) - C γ`.
* `Papers.arxiv_2504_19470.FoldedRS.card_frsListRecovery_le`: Guruswami–Rudra combinatorial
  list-recovery bound `≤ Fintype.card F ^ s`.
* `Papers.arxiv_2504_19470.FoldedRS.mem_frsDualCode_iff`: explicit duality characterization.
* `Papers.arxiv_2504_19470.FoldedRS.natCard_frsDualCode_list_le`: linear-algebraic list-decoding
  bound for `frsDualCode`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace FoldedRS

open Polynomial Finset
open scoped BigOperators

/-! ### 1. Irreducibility of `X ^ (q - 1) - C γ` over `𝔽_q` -/

section Irreducibility

private theorem geom_sum_mul_pred (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ j ∈ Finset.range r, q ^ j) = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    have h2 : q ^ r ≤ q ^ (r + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    zify [hq, h1, h2, Nat.one_le_pow (r + 1) q (by omega)]
    rw [pow_succ]
    ring

private theorem pred_dvd_pow_sub_one (q j : ℕ) (hq : 1 ≤ q) : q - 1 ∣ q ^ j - 1 := by
  rw [← geom_sum_mul_pred q j hq]
  exact dvd_mul_right _ _

/-- Over a finite field `F` of size `q`, if `γ : F` has multiplicative order `q - 1`, then
`X ^ (q - 1) - C γ ∈ F[X]` is irreducible. -/
theorem irreducible_X_pow_sub_C_of_orderOf {F : Type*} [Field F] [Fintype F]
    {γ : F} (hord : orderOf γ = Fintype.card F - 1) :
    Irreducible ((Polynomial.X : F[X]) ^ (Fintype.card F - 1) - Polynomial.C γ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0, orderOf_zero] at hord; omega
  set E : F[X] := Polynomial.X ^ (q - 1) - Polynomial.C γ
  have hE_monic : E.Monic := by
    refine (Polynomial.monic_X_pow (q - 1)).sub_of_left ?_
    calc (Polynomial.C γ).degree ≤ 0 := Polynomial.degree_C_le
      _ < ((q - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hq1_pos
      _ = (Polynomial.X ^ (q - 1) : F[X]).degree := (Polynomial.degree_X_pow _).symm
  have hE_deg : E.natDegree = q - 1 := by
    rw [show E = Polynomial.X ^ (q - 1) - Polynomial.C γ from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (q - 1)
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hq1_pos
  have hE_ne : E ≠ 0 := hE_monic.ne_zero
  have hE_not_unit : ¬IsUnit E := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨p, hp_irred, hpE⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_ne
  have hp_ne : p ≠ 0 := hp_irred.ne_zero
  have hp_deg_pos : 0 < p.natDegree := by
    by_contra h0
    have hz : p.natDegree = 0 := by omega
    have hunit : IsUnit p := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_ne, hz]
      rfl
    exact hp_irred.not_isUnit hunit
  -- Work in the finite extension field `L = AdjoinRoot p` of size `q ^ p.natDegree`.
  let _ : Fact (Irreducible p) := ⟨hp_irred⟩
  set L := AdjoinRoot p
  let pb := AdjoinRoot.powerBasis hp_ne
  have hpb_dim : pb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp_ne
  let _ : Fintype L := Fintype.ofEquiv (Fin pb.dim → F) pb.basis.equivFun.toEquiv.symm
  have hcardL : Fintype.card L = q ^ p.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, hpb_dim]
  set α : L := AdjoinRoot.root p
  have hα_pow : α ^ (q - 1) = algebraMap F L γ := by
    have h0 : AdjoinRoot.mk p E = 0 := AdjoinRoot.mk_eq_zero.mpr hpE
    have hE_mk : AdjoinRoot.mk p E = α ^ (q - 1) - algebraMap F L γ := by
      simp only [E, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, α]
      rfl
    exact sub_eq_zero.mp (hE_mk.symm.trans h0)
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 : α ^ (q - 1) = 0 := by rw [h0]; exact zero_pow (by omega)
    rw [hα_pow] at h1
    exact hγ0 ((algebraMap F L).injective (by simpa using h1))
  let u : Lˣ := Units.mk0 α hα0
  have hu_pow_ord : orderOf (u ^ (q - 1)) = q - 1 := by
    have hcoe : ((u ^ (q - 1) : Lˣ) : L) = algebraMap F L γ := by
      simp [u, hα_pow]
    rw [← orderOf_units, hcoe]
    exact (orderOf_injective (algebraMap F L).toMonoidHom (algebraMap F L).injective γ).trans hord
  have hu_ord : orderOf u = (q - 1) * (q - 1) := by
    have hpow := orderOf_pow (x := u) (n := q - 1)
    rw [hu_pow_ord] at hpow
    set d := orderOf u
    set g := Nat.gcd d (q - 1)
    have hd_eq : d = (q - 1) * g := by
      have hg_dvd : g ∣ d := Nat.gcd_dvd_left d (q - 1)
      have := Nat.div_mul_cancel hg_dvd
      rw [← hpow] at this
      exact this.symm
    have hq1_dvd_d : q - 1 ∣ d := ⟨g, hd_eq⟩
    have hg_eq : g = q - 1 := Nat.gcd_eq_right hq1_dvd_d
    rw [hd_eq, hg_eq]
  have hdvd_card : (q - 1) * (q - 1) ∣ q ^ p.natDegree - 1 := by
    have h1 : orderOf u ∣ Fintype.card Lˣ := orderOf_dvd_card
    rw [hu_ord, Fintype.card_units, hcardL] at h1
    exact h1
  have hdvd_sum : q - 1 ∣ ∑ j ∈ Finset.range p.natDegree, q ^ j := by
    rw [← geom_sum_mul_pred q p.natDegree (by omega)] at hdvd_card
    exact (Nat.mul_dvd_mul_iff_left hq1_pos).mp hdvd_card
  have hdvd_deg : q - 1 ∣ p.natDegree := by
    have hsum_eq : ∑ j ∈ Finset.range p.natDegree, q ^ j =
        p.natDegree + ∑ j ∈ Finset.range p.natDegree, (q ^ j - 1) := by
      have hsub : ∀ j ∈ Finset.range p.natDegree, q ^ j = 1 + (q ^ j - 1) := fun j _ => by
        have := Nat.one_le_pow j q (by omega); omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_one]
    have hdvd_tail : q - 1 ∣ ∑ j ∈ Finset.range p.natDegree, (q ^ j - 1) :=
      Finset.dvd_sum fun j _ => pred_dvd_pow_sub_one q j (by omega)
    rw [hsum_eq] at hdvd_sum
    exact (Nat.dvd_add_left hdvd_tail).mp hdvd_sum
  have hp_ge : q - 1 ≤ p.natDegree := Nat.le_of_dvd hp_deg_pos hdvd_deg
  obtain ⟨c, hc⟩ := hpE
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hE_ne hc
  have hdeg_sum : E.natDegree = p.natDegree + c.natDegree := by
    rw [hc, Polynomial.natDegree_mul hp_ne hc_ne]
  have hc_deg0 : c.natDegree = 0 := by omega
  have hc_unit : IsUnit c := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hc_ne, hc_deg0]
    rfl
  exact hc ▸ (associated_mul_unit_right p c hc_unit).irreducible hp_irred

end Irreducibility

/-! ### 2. Simplex Counting and Weighted Monomials -/

section Combinatorics

/-- Finite set of `d`-tuples of natural numbers with sum strictly less than `U`. -/
def simplexFinset (d U : ℕ) : Finset (Fin d → ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin U)).image fun f i => (f i : ℕ)).filter fun a =>
    ∑ i : Fin d, a i < U

theorem mem_simplexFinset {d U : ℕ} {a : Fin d → ℕ} :
    a ∈ simplexFinset d U ↔ ∑ i : Fin d, a i < U := by
  simp only [simplexFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun i => ⟨a i, lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h⟩, rfl⟩, h⟩⟩

/-- Exact stars-and-bars cardinality:
`|{a : Fin (s + 1) → ℕ | ∑ i, a i < U}| = choose (U + s) (s + 1)`. -/
theorem card_simplexFinset (s U : ℕ) :
    (simplexFinset (s + 1) U).card = Nat.choose (U + s) (s + 1) := by
  induction U generalizing s with
  | zero =>
    have hempty : simplexFinset (s + 1) 0 = ∅ := by
      ext a; simp [mem_simplexFinset]
    rw [hempty, Finset.card_empty, zero_add, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
  | succ U ihU =>
    induction s with
    | zero =>
      have hbij : (simplexFinset 1 (U + 1)).card = (Finset.univ : Finset (Fin (U + 1))).card := by
        refine Finset.card_bij (fun a ha => ⟨a 0, by
            have := mem_simplexFinset.mp ha; simpa using this⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => funext fun i => by
            fin_cases i; exact congrArg Fin.val h)
          (fun x _ => ⟨fun _ => x.1, mem_simplexFinset.mpr (by simpa using x.2), Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin, add_zero, Nat.choose_one_right]
    | succ s ihs =>
      let S0 := (simplexFinset (s + 2) (U + 1)).filter fun a => a 0 = 0
      let S1 := (simplexFinset (s + 2) (U + 1)).filter fun a => ¬(a 0 = 0)
      have hpart : S0.card + S1.card = (simplexFinset (s + 2) (U + 1)).card :=
        Finset.card_filter_add_card_filter_not _
      have hS0 : S0.card = (simplexFinset (s + 1) (U + 1)).card := by
        refine Finset.card_bij (fun a _ => fun i : Fin (s + 1) => a i.succ)
          (fun a ha => by
            rw [Finset.mem_filter, mem_simplexFinset] at ha
            rw [mem_simplexFinset]
            have h1 := ha.1
            rw [Fin.sum_univ_succ, ha.2, zero_add] at h1
            exact h1)
          (fun a₁ ha₁ a₂ ha₂ h => by
            rw [Finset.mem_filter] at ha₁ ha₂
            funext i
            refine Fin.cases ?_ (fun j => congrFun h j) i
            rw [ha₁.2, ha₂.2])
          (fun b hb => ⟨Fin.cons 0 b, (by
            rw [Finset.mem_filter, mem_simplexFinset]
            refine ⟨?_, rfl⟩
            rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
            simpa only [Fin.cons_succ] using mem_simplexFinset.mp hb),
            by funext j; simp⟩)
      have hS1 : S1.card = (simplexFinset (s + 2) U).card := by
        refine Finset.card_bij
          (fun a _ => Fin.cons (a 0 - 1) (fun j : Fin (s + 1) => a j.succ))
          (fun a ha => by
            rw [Finset.mem_filter, mem_simplexFinset] at ha
            rw [mem_simplexFinset, Fin.sum_univ_succ, Fin.cons_zero]
            have h1 := ha.1
            rw [Fin.sum_univ_succ] at h1
            have hpos : 1 ≤ a 0 := Nat.pos_of_ne_zero ha.2
            simp only [Fin.cons_succ]
            omega)
          (fun a₁ ha₁ a₂ ha₂ h => by
            rw [Finset.mem_filter] at ha₁ ha₂
            funext i
            refine Fin.cases ?_ (fun j => by
              have := congrFun h j.succ; simpa using this) i
            have h0 := congrFun h 0
            simp only [Fin.cons_zero] at h0
            have := Nat.pos_of_ne_zero ha₁.2
            have := Nat.pos_of_ne_zero ha₂.2
            omega)
          (fun b hb => ⟨Fin.cons (b 0 + 1) (fun j : Fin (s + 1) => b j.succ), (by
            rw [Finset.mem_filter, mem_simplexFinset]
            refine ⟨?_, by simp⟩
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            have hb' := mem_simplexFinset.mp hb
            rw [Fin.sum_univ_succ] at hb'
            simp only [Fin.cons_succ]
            omega), by
            funext i
            refine Fin.cases ?_ (fun j => by simp) i
            simp⟩)
      rw [← hpart, hS0, hS1, ihs, ihU (s + 1)]
      have hchoose : Nat.choose (U + 1 + s) (s + 1) + Nat.choose (U + (s + 1)) (s + 2) =
          Nat.choose (U + 1 + (s + 1)) (s + 2) := by
        rw [show U + 1 + s = U + s + 1 by omega, show U + (s + 1) = U + s + 1 by omega,
          show U + 1 + (s + 1) = (U + s + 1) + 1 by omega]
        exact (Nat.choose_succ_succ (U + s + 1) (s + 1)).symm
      exact hchoose

/-- `(1, K)`-weighted exponent vectors `e : Fin (s + 1) →₀ ℕ` with weighted degree `< D`. -/
noncomputable def weightedMonomials (s K D : ℕ) : Finset (Fin (s + 1) →₀ ℕ) :=
  ((Finset.univ : Finset (Fin (s + 1) → Fin D)).image
      fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)).filter
    fun e => e 0 + K * ∑ u : Fin s, e u.succ < D

theorem mem_weightedMonomials {s K D : ℕ} (hK : 1 ≤ K) {e : Fin (s + 1) →₀ ℕ} :
    e ∈ weightedMonomials s K D ↔ e 0 + K * ∑ u : Fin s, e u.succ < D := by
  simp only [weightedMonomials, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun i => ⟨e i, ?_⟩, ?_⟩, h⟩⟩
  · refine Fin.cases (by omega) (fun u => ?_) i
    have hle : e u.succ ≤ ∑ v : Fin s, e v.succ :=
      Finset.single_le_sum (f := fun v : Fin s => e v.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hmul : e u.succ ≤ K * ∑ v : Fin s, e v.succ :=
      hle.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  · ext i; simp

/-- Lower bound on the number of `(1, K)`-weighted monomials of weighted degree `< D`:
`K * choose (D / K + s) (s + 1) ≤ (weightedMonomials s K D).card`. -/
theorem card_weightedMonomials_ge (s K D : ℕ) (hK : 1 ≤ K) :
    K * Nat.choose (D / K + s) (s + 1) ≤ (weightedMonomials s K D).card := by
  rw [← card_simplexFinset s (D / K), mul_comm]
  have hprod : (simplexFinset (s + 1) (D / K) ×ˢ (Finset.univ : Finset (Fin K))).card =
      (simplexFinset (s + 1) (D / K)).card * K := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hprod]
  let φ : (Fin (s + 1) → ℕ) × Fin K → (Fin (s + 1) →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm (Fin.cons (p.1 0 * K + p.2.1) (fun u : Fin s => p.1 u.succ))
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, mem_simplexFinset] at hp
    rw [Finset.mem_coe, mem_weightedMonomials hK]
    have h0 : φ p 0 = p.1 0 * K + p.2.1 := by simp [φ]
    have htail : ∀ u : Fin s, φ p u.succ = p.1 u.succ := fun u => by simp [φ]
    simp only [h0, htail]
    have hsum : p.1 0 + ∑ u : Fin s, p.1 u.succ < D / K := by
      simpa [Fin.sum_univ_succ] using hp.1
    have hmul : (p.1 0 + ∑ u : Fin s, p.1 u.succ + 1) * K ≤ D := by
      calc (p.1 0 + ∑ u : Fin s, p.1 u.succ + 1) * K
          ≤ (D / K) * K := Nat.mul_le_mul_right K hsum
        _ ≤ D := Nat.div_mul_le_self D K
    have hp2 := p.2.2
    rw [add_mul, add_mul, one_mul, mul_comm (∑ u : Fin s, p.1 u.succ) K] at hmul
    omega
  · intro p₁ _ p₂ _ h
    have hf : ∀ i : Fin (s + 1),
        (Fin.cons (p₁.1 0 * K + p₁.2.1) (fun u : Fin s => p₁.1 u.succ) : Fin (s + 1) → ℕ) i =
        (Fin.cons (p₂.1 0 * K + p₂.2.1) (fun u : Fin s => p₂.1 u.succ) : Fin (s + 1) → ℕ) i :=
      fun i => by
        have := DFunLike.congr_fun h i
        simpa [φ] using this
    have h0 : p₁.1 0 * K + p₁.2.1 = p₂.1 0 * K + p₂.2.1 := by simpa using hf 0
    have hq : p₁.1 0 = p₂.1 0 := by
      have h1 := congrArg (· / K) h0
      rw [mul_comm (p₁.1 0) K, mul_comm (p₂.1 0) K,
        Nat.mul_add_div (by omega : 0 < K), Nat.mul_add_div (by omega : 0 < K),
        Nat.div_eq_of_lt p₁.2.2, Nat.div_eq_of_lt p₂.2.2, add_zero, add_zero] at h1
      exact h1
    have hr : p₁.2 = p₂.2 := Fin.ext (by rw [hq] at h0; omega)
    refine Prod.ext (funext fun i => Fin.cases hq (fun u => ?_) i) hr
    simpa using hf u.succ

end Combinatorics

/-! ### 3. Shifted Multiplicity Vanishing and Root Divisibility -/

section ShiftedMultiplicity

variable {F : Type*} [Field F]

/-- Shift algebra homomorphism `Q(X_0, …, X_s) ↦ Q(X_0 + a_0, …, X_s + a_s)`. -/
noncomputable def shiftMv {s : ℕ} (a : Fin (s + 1) → F) :
    MvPolynomial (Fin (s + 1)) F →ₐ[F] MvPolynomial (Fin (s + 1)) F :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)

/-- Vanishing of `Q` at `a` with multiplicity at least `r`, defined directly via vanishing of all
total-degree `< r` coefficients of `shiftMv a Q`. -/
def vanishesMult {s : ℕ} (r : ℕ) (a : Fin (s + 1) → F) (Q : MvPolynomial (Fin (s + 1)) F) : Prop :=
  ∀ e ∈ simplexFinset (s + 1) r, (shiftMv a Q).coeff (Finsupp.equivFunOnFinite.symm e) = 0

/-- If `Q` vanishes with multiplicity `≥ r` at `(x₀, f(x₀), f(γ x₀), …, f(γ^{s-1} x₀))`, then
`(X - C x₀) ^ r` divides the univariate polynomial `Q(X, f(X), f(γ X), …, f(γ^{s-1} X))`. -/
theorem X_sub_C_pow_dvd_eval_of_vanishesMult {s r : ℕ} {γ x₀ : F} {f : F[X]}
    {Q : MvPolynomial (Fin (s + 1)) F}
    (hv : vanishesMult r
      (Fin.cons x₀ fun u : Fin s => f.eval (γ ^ (u : ℕ) * x₀)) Q) :
    (Polynomial.X - Polynomial.C x₀) ^ r ∣
      MvPolynomial.aeval
        (Fin.cons Polynomial.X fun u : Fin s =>
          f.comp (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X)) Q := by
  let a : Fin (s + 1) → F := Fin.cons x₀ fun u : Fin s => f.eval (γ ^ (u : ℕ) * x₀)
  let h : Fin (s + 1) → F[X] :=
    Fin.cons Polynomial.X fun u : Fin s => f.comp (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X)
  let P : F[X] := MvPolynomial.aeval h Q
  let g : Fin (s + 1) → F[X] := fun i => (h i).comp (Polynomial.X + Polynomial.C x₀) -
    Polynomial.C (a i)
  have hg_dvd : ∀ i : Fin (s + 1), Polynomial.X ∣ g i := fun i => by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [g, h, a]
    · simp [g, h, a]
  have hP_shift : P.comp (Polynomial.X + Polynomial.C x₀) = MvPolynomial.aeval g (shiftMv a Q) := by
    let compHom : F[X] →ₐ[F] F[X] :=
      Polynomial.aeval (Polynomial.X + Polynomial.C x₀)
    have hcomp_eq : ∀ q : F[X], compHom q = q.comp (Polynomial.X + Polynomial.C x₀) := fun q => by
      simp [compHom, Polynomial.aeval_def, Polynomial.comp, Polynomial.eval₂_eq_eval_map]
    rw [← hcomp_eq P]
    change (compHom.comp (MvPolynomial.aeval h)) Q =
      ((MvPolynomial.aeval g).comp (shiftMv a)) Q
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, shiftMv, map_add, MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one, hcomp_eq, g]
    ring
  have hXr_dvd : Polynomial.X ^ r ∣ P.comp (Polynomial.X + Polynomial.C x₀) := by
    rw [hP_shift, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.dvd_sum fun d hd => ?_
    have hsum_ge : r ≤ ∑ i : Fin (s + 1), d i := by
      by_contra hlt
      push Not at hlt
      have he : (fun i => d i) ∈ simplexFinset (s + 1) r := mem_simplexFinset.mpr hlt
      have hc0 := hv (fun i => d i) he
      have hdeq : Finsupp.equivFunOnFinite.symm (fun i => d i) = d := by ext i; simp
      rw [hdeq] at hc0
      exact MvPolynomial.mem_support_iff.mp hd hc0
    refine dvd_mul_of_dvd_right ?_ _
    calc Polynomial.X ^ r
        ∣ Polynomial.X ^ (∑ i : Fin (s + 1), d i) := pow_dvd_pow Polynomial.X hsum_ge
      _ = ∏ i : Fin (s + 1), Polynomial.X ^ d i := by rw [Finset.prod_pow_eq_pow_sum]
      _ ∣ ∏ i : Fin (s + 1), g i ^ d i :=
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (hg_dvd i) (d i)
  obtain ⟨q, hq⟩ := hXr_dvd
  have hback := congrArg (fun u : F[X] => u.comp (Polynomial.X - Polynomial.C x₀)) hq
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp] at hback
  exact ⟨q.comp (Polynomial.X - Polynomial.C x₀), hback⟩

end ShiftedMultiplicity

/-! ### 4. Guruswami–Rudra Combinatorial List Recovery for Folded Reed–Solomon Codes -/

section ListRecovery

/-- Base-`q` digit uniqueness on `Fin s → ℕ`. -/
private theorem base_q_injective {q s : ℕ} (hq : 1 ≤ q) {a b : Fin s → ℕ}
    (ha : ∀ u, a u < q) (hb : ∀ u, b u < q)
    (heq : ∑ u : Fin s, a u * q ^ (u : ℕ) = ∑ u : Fin s, b u * q ^ (u : ℕ)) : a = b := by
  induction s with
  | zero => funext u; exact Fin.elim0 u
  | succ s ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc] at heq
    have hsum_a : ∑ x : Fin s, a x.succ * q * q ^ (x : ℕ) =
        q * ∑ x : Fin s, a x.succ * q ^ (x : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    have hsum_b : ∑ x : Fin s, b x.succ * q * q ^ (x : ℕ) =
        q * ∑ x : Fin s, b x.succ * q ^ (x : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [hsum_a, hsum_b] at heq
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % q) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hm
      exact hm
    have hrest : ∑ x : Fin s, a x.succ * q ^ (x : ℕ) = ∑ x : Fin s, b x.succ * q ^ (x : ℕ) := by
      have hmul : q * ∑ x : Fin s, a x.succ * q ^ (x : ℕ) =
          q * ∑ x : Fin s, b x.succ * q ^ (x : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have htail := ih (fun u => ha u.succ) (fun u => hb u.succ) hrest
    funext i
    exact Fin.cases h0 (fun u => congrFun htail u) i

/-- Base-`q` upper bound: if `a u < q` for all `u : Fin s`, then `∑ u, a u * q^u < q^s`. -/
private theorem base_q_sum_lt {q s : ℕ} {a : Fin s → ℕ}
    (ha : ∀ u, a u < q) : ∑ u : Fin s, a u * q ^ (u : ℕ) < q ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ, pow_succ']
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc]
    have hsum : ∑ x : Fin s, a x.succ * q * q ^ (x : ℕ) =
        q * ∑ x : Fin s, a x.succ * q ^ (x : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [hsum]
    have h1 : ∑ x : Fin s, a x.succ * q ^ (x : ℕ) + 1 ≤ q ^ s := ih (fun u => ha u.succ)
    have h2 : a 0 < q := ha 0
    have h3 : q * (∑ x : Fin s, a x.succ * q ^ (x : ℕ) + 1) ≤ q * q ^ s :=
      Nat.mul_le_mul_left q h1
    rw [mul_add, mul_one] at h3
    omega

/-- In `AdjoinRoot (X ^ (q - 1) - C γ)` over a finite field `F` of size `q`, the `q`-th power map
corresponds to the shift `f(X) ↦ f(γ X)`. -/
private theorem adjoinRoot_mk_comp_pow {F : Type*} [Field F] [Fintype F]
    {γ : F} (hord : orderOf γ = Fintype.card F - 1) (f : F[X]) :
    ∀ u : ℕ,
      AdjoinRoot.mk ((Polynomial.X : F[X]) ^ (Fintype.card F - 1) - Polynomial.C γ)
          (f.comp (Polynomial.C (γ ^ u) * Polynomial.X)) =
        (AdjoinRoot.mk ((Polynomial.X : F[X]) ^ (Fintype.card F - 1) - Polynomial.C γ) f) ^
          (Fintype.card F ^ u) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set E : F[X] := Polynomial.X ^ (q - 1) - Polynomial.C γ
  have hE_irred : Irreducible E := irreducible_X_pow_sub_C_of_orderOf hord
  let _ : Fact (Irreducible E) := ⟨hE_irred⟩
  -- First establish the `u = 1` Frobenius step: `(mk E f) ^ q = mk E (f.comp (C γ * X))`.
  have hstep1 : ∀ g : F[X],
      AdjoinRoot.mk E (g.comp (Polynomial.C γ * Polynomial.X)) = (AdjoinRoot.mk E g) ^ q := by
    have hchar : ∃ p : ℕ, Nat.Prime p ∧ CharP F p := by
      obtain ⟨p, hp⟩ := CharP.exists F
      have hp_prime : Nat.Prime p := by
        rcases CharP.char_is_prime_or_zero F p with hpr | h0
        · exact hpr
        · exfalso
          rw [h0] at hp
          have : CharZero F := CharP.charP_to_charZero F
          exact (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective).not_finite
            inferInstance
      exact ⟨p, hp_prime, hp⟩
    obtain ⟨p, hp_prime, hp_char⟩ := hchar
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP F p := hp_char
    have : CharP (AdjoinRoot E) p :=
      charP_of_injective_algebraMap (algebraMap F (AdjoinRoot E)).injective p
    obtain ⟨n, _, hcard_q⟩ := FiniteField.card F p
    have hq_eq : q = p ^ (n : ℕ) := by simpa [q, Nat.card_eq_fintype_card] using hcard_q
    have hadd_pow : ∀ x y : AdjoinRoot E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
      rw [hq_eq]; exact add_pow_char_pow x y p (n : ℕ)
    have hroot_pow :
        (AdjoinRoot.root E) ^ q = AdjoinRoot.mk E (Polynomial.C γ) * AdjoinRoot.root E := by
      have h0 : AdjoinRoot.mk E E = 0 := AdjoinRoot.mk_self
      have h1 : (AdjoinRoot.root E) ^ (q - 1) = AdjoinRoot.mk E (Polynomial.C γ) := by
        simp only [E, map_sub, map_pow, AdjoinRoot.mk_X] at h0
        exact sub_eq_zero.mp h0
      rw [show q = (q - 1) + 1 by omega, pow_succ, h1]
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, map_add, ih₁, ih₂, map_add, hadd_pow]
    | monomial k c =>
      have hcq : (AdjoinRoot.mk E (Polynomial.C c)) ^ q = AdjoinRoot.mk E (Polynomial.C c) := by
        rw [← map_pow, ← map_pow, FiniteField.pow_card]
      have hroot_k : (AdjoinRoot.root E ^ k) ^ q =
          AdjoinRoot.mk E (Polynomial.C (γ ^ k)) * AdjoinRoot.root E ^ k := by
        rw [← pow_mul, mul_comm k q, pow_mul, hroot_pow, mul_pow, ← map_pow, ← map_pow]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, AdjoinRoot.mk_X,
        map_mul, map_pow, AdjoinRoot.mk_X, mul_pow, mul_pow, hcq, hroot_k]
      rw [← map_pow (AdjoinRoot.mk E), ← map_pow Polynomial.C]
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    have hcomp_eq : f.comp (Polynomial.C (γ ^ (u + 1)) * Polynomial.X) =
        (f.comp (Polynomial.C (γ ^ u) * Polynomial.X)).comp (Polynomial.C γ * Polynomial.X) := by
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← map_mul, ← pow_succ]
    rw [hcomp_eq, hstep1, ih, ← pow_mul, pow_succ]

/-- Factor out all powers of a monic positive-degree polynomial `E` from a nonzero `MvPolynomial`
over `F[X]`, keeping support contained in the original support. -/
private theorem exists_not_dvd_of_mvPolynomial_ne_zero {F : Type*} [Field F] {s : ℕ}
    {E : F[X]} (hE_monic : E.Monic) (hE_deg : 0 < E.natDegree)
    {Q : MvPolynomial (Fin s) F[X]} (hQ : Q ≠ 0) :
    ∃ (a : ℕ) (Q' : MvPolynomial (Fin s) F[X]),
      Q = MvPolynomial.C (E ^ a) * Q' ∧
      Q'.support ⊆ Q.support ∧
      ∃ e₀ ∈ Q'.support, ¬(E ∣ Q'.coeff e₀) := by
  classical
  suffices h : ∀ N : ℕ, ∀ Q : MvPolynomial (Fin s) F[X], Q ≠ 0 →
      (∑ e ∈ Q.support, (Q.coeff e).natDegree) ≤ N →
      ∃ (a : ℕ) (Q' : MvPolynomial (Fin s) F[X]),
        Q = MvPolynomial.C (E ^ a) * Q' ∧ Q'.support ⊆ Q.support ∧
        ∃ e₀ ∈ Q'.support, ¬(E ∣ Q'.coeff e₀) by
    exact h _ Q hQ le_rfl
  intro N
  induction N with
  | zero =>
    intro Q hQ hN
    refine ⟨0, Q, by simp, Subset.rfl, ?_⟩
    obtain ⟨e₀, he₀⟩ :=
      Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hQ)
    refine ⟨e₀, he₀, fun hdvd => ?_⟩
    have hc_ne : Q.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
    have hdeg_le : (Q.coeff e₀).natDegree ≤ 0 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he₀).trans hN
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hc_ne hc
    have hE0 : E ≠ 0 := hE_monic.ne_zero
    have := Polynomial.natDegree_mul hE0 hc0
    rw [← hc] at this
    omega
  | succ N ih =>
    intro Q hQ hN
    by_cases hall : ∀ e ∈ Q.support, E ∣ Q.coeff e
    · let Q1 : MvPolynomial (Fin s) F[X] :=
        ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e /ₘ E)
      have hQ1_coeff : ∀ e, Q1.coeff e = if e ∈ Q.support then Q.coeff e /ₘ E else 0 := fun e => by
        simp only [Q1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases he : e ∈ Q.support
        · rw [Finset.sum_eq_single e (fun b _ hne => ite_eq_right hne) (fun h => (h he).elim),
            ite_eq_left rfl, ite_eq_left he]
        · rw [Finset.sum_eq_zero fun b hb => ite_eq_right (fun h : b = e => he (h ▸ hb)),
            ite_eq_right he]
      have hdiv_eq : ∀ e ∈ Q.support, E * (Q.coeff e /ₘ E) = Q.coeff e := fun e he => by
        have hrem : Q.coeff e %ₘ E = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (hall e he)
        have hmd := Polynomial.modByMonic_add_div (Q.coeff e) E
        rw [hrem, zero_add] at hmd
        exact hmd
      have hQ_eq : Q = MvPolynomial.C E * Q1 := by
        ext e
        rw [MvPolynomial.coeff_C_mul, hQ1_coeff]
        by_cases he : e ∈ Q.support
        · rw [ite_eq_left he, hdiv_eq e he]
        · rw [ite_eq_right he, mul_zero, MvPolynomial.notMem_support_iff.mp he]
      have hQ1_ne : Q1 ≠ 0 := fun h0 => hQ (by rw [hQ_eq, h0, mul_zero])
      have hQ1_sub : Q1.support ⊆ Q.support := fun e he => by
        by_contra hnot
        have hc0 : Q1.coeff e = 0 := by rw [hQ1_coeff, ite_eq_right hnot]
        exact MvPolynomial.mem_support_iff.mp he hc0
      have hsum_lt : ∑ e ∈ Q1.support, (Q1.coeff e).natDegree <
          ∑ e ∈ Q.support, (Q.coeff e).natDegree := by
        have h1 : ∑ e ∈ Q1.support, (Q1.coeff e).natDegree <
            ∑ e ∈ Q1.support, (Q.coeff e).natDegree := by
          refine Finset.sum_lt_sum (fun e he => ?_) ?_
          · have hce : Q1.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
            have hmul : E * Q1.coeff e = Q.coeff e := by
              rw [hQ1_coeff, ite_eq_left (hQ1_sub he), hdiv_eq e (hQ1_sub he)]
            rw [← hmul, Polynomial.natDegree_mul hE_monic.ne_zero hce]
            omega
          · obtain ⟨e₁, he₁⟩ :=
              Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hQ1_ne)
            have hce : Q1.coeff e₁ ≠ 0 := MvPolynomial.mem_support_iff.mp he₁
            have hmul : E * Q1.coeff e₁ = Q.coeff e₁ := by
              rw [hQ1_coeff, ite_eq_left (hQ1_sub he₁), hdiv_eq e₁ (hQ1_sub he₁)]
            exact ⟨e₁, he₁, by rw [← hmul, Polynomial.natDegree_mul hE_monic.ne_zero hce]; omega⟩
        exact lt_of_lt_of_le h1 (Finset.sum_le_sum_of_subset hQ1_sub)
      obtain ⟨a, Q', hQ1_fact, hQ'_sub, he₀⟩ := ih Q1 hQ1_ne (by omega)
      refine ⟨a + 1, Q', ?_, hQ'_sub.trans hQ1_sub, he₀⟩
      rw [hQ_eq, hQ1_fact, ← mul_assoc, ← map_mul, pow_succ']
    · push Not at hall
      exact ⟨0, Q, by simp, Subset.rfl, hall⟩

/-- Convert `MvPolynomial (Fin (s + 1)) F` into `MvPolynomial (Fin s) F[X]` by sending `X_0 ↦ X`
and `X_{u+1} ↦ Y_u`. -/
private noncomputable def splitX {F : Type*} [Field F] {s : ℕ} :
    MvPolynomial (Fin (s + 1)) F →ₐ[F] MvPolynomial (Fin s) F[X] :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C Polynomial.X) (fun u : Fin s => MvPolynomial.X u))

private theorem splitX_monomial {F : Type*} [Field F] {s : ℕ}
    (e : Fin (s + 1) →₀ ℕ) (c : F) :
    splitX (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u : Fin s => e u.succ)
        (Polynomial.C c * Polynomial.X ^ e 0) := by
  simp only [splitX, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, map_finsuppProd, map_pow, MvPolynomial.aeval_X]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← mul_assoc]
  congr 1
  · rw [Algebra.smul_def, mul_one]
    have halg : (algebraMap F (MvPolynomial (Fin s) F[X])) c = MvPolynomial.C (Polynomial.C c) :=
      rfl
    rw [halg]

private theorem coeff_coeff_splitX {F : Type*} [Field F] {s : ℕ}
    (Q : MvPolynomial (Fin (s + 1)) F) (d : Fin s →₀ ℕ) (k : ℕ) :
    ((splitX Q).coeff d).coeff k =
      Q.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k fun u : Fin s => d u)) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial e c =>
    rw [splitX_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : (Finsupp.equivFunOnFinite.symm fun u : Fin s => e u.succ) = d
    · rw [ite_eq_left hd, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k = e 0
      · have he : e = Finsupp.equivFunOnFinite.symm (Fin.cons k fun u : Fin s => d u) := by
          ext i
          refine Fin.cases ?_ (fun u => ?_) i
          · simp [hk]
          · have hdu := congrArg (fun f : Fin s →₀ ℕ => f u) hd
            simpa using hdu
        rw [ite_eq_left hk, ite_eq_left he]
      · have hne : e ≠ Finsupp.equivFunOnFinite.symm (Fin.cons k fun u : Fin s => d u) := by
          intro h
          have h0 := congrArg (fun f : Fin (s + 1) →₀ ℕ => f 0) h
          simp at h0
          exact hk h0.symm
        rw [ite_eq_right hk, ite_eq_right hne]
    · have hne : e ≠ Finsupp.equivFunOnFinite.symm (Fin.cons k fun u : Fin s => d u) := by
        intro h
        apply hd
        ext u
        have hu := congrArg (fun f : Fin (s + 1) →₀ ℕ => f u.succ) h
        simpa using hu
      rw [ite_eq_right hd, Polynomial.coeff_zero, ite_eq_right hne]

private theorem eval_splitX {F : Type*} [Field F] {s : ℕ}
    (g : Fin s → F[X]) (Q : MvPolynomial (Fin (s + 1)) F) :
    MvPolynomial.eval g (splitX Q) =
      MvPolynomial.aeval (Fin.cons Polynomial.X g) Q := by
  let lhs : MvPolynomial (Fin (s + 1)) F →+* F[X] :=
    (MvPolynomial.eval g).comp splitX.toRingHom
  let rhs : MvPolynomial (Fin (s + 1)) F →+* F[X] :=
    (MvPolynomial.aeval (Fin.cons Polynomial.X g)).toRingHom
  change lhs Q = rhs Q
  have hring : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        splitX, MvPolynomial.aeval_C]
      change MvPolynomial.eval g (MvPolynomial.C (Polynomial.C c)) = Polynomial.C c
      exact MvPolynomial.eval_C _
    · intro i
      refine Fin.cases ?_ (fun u => ?_) i <;>
        simp [lhs, rhs, splitX]
  rw [hring]

/-- **Guruswami–Rudra combinatorial list recovery** for `m`-folded Reed–Solomon codes over a finite
field `F` of size `q` with primitive element `γ`: if `S : Fin N → Finset (Fin m → F)` has lists
of size `≤ ℓ` and the multiplicity-`r` interpolation condition holds with `D = r * t * (m - s + 1)`
satisfying `D ≤ K * q`, then at most `q ^ s` polynomials `f ∈ Polynomial.degreeLT F K` agree with
`S i` on at least `t` blocks `i : Fin N`. -/
theorem card_frsListRecovery_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K s r ℓ t : ℕ)
    (hord : orderOf γ = Fintype.card F - 1)
    (hs1 : 1 ≤ s) (hsm : s ≤ m) (hK1 : 1 ≤ K) (hK : K ≤ m * N)
    (hmN_le : m * N ≤ Fintype.card F - 1) (hr1 : 1 ≤ r) (ht1 : 1 ≤ t)
    (S : Fin N → Finset (Fin m → F)) (hS_card : ∀ i, (S i).card ≤ ℓ)
    (hD_le : r * t * (m - s + 1) ≤ K * Fintype.card F)
    (hcount : N * ℓ * (m - s + 1) * Nat.choose (r + s) (s + 1) <
      K * Nat.choose (r * t * (m - s + 1) / K + s) (s + 1)) :
    Nat.card ↥{f : Polynomial.degreeLT F K |
      t ≤ (Finset.univ.filter fun i : Fin N =>
        (fun j : Fin m => f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))) ∈ S i).card} ≤
      Fintype.card F ^ s := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hγ0 : γ ≠ 0 := by intro h0; rw [h0, orderOf_zero] at hord; omega
  have hinj : Function.Injective fun u : Fin (m * N) => γ ^ (u : ℕ) :=
    InformationTheory.injective_pow_fin_of_le_orderOf hγ0 (hord ▸ hmN_le)
  set D := r * t * (m - s + 1)
  set Mset := weightedMonomials s K D
  -- Step 1: Linear-algebraic interpolation to find a nonzero `Q` supported on `Mset`.
  let buildQ : (Mset → F) →ₗ[F] MvPolynomial (Fin (s + 1)) F :=
    { toFun := fun c => ∑ e : Mset, MvPolynomial.monomial e.1 (c e)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          MvPolynomial.smul_monomial, smul_eq_mul] }
  have hbuildQ_coeff : ∀ (c : Mset → F) (e : Fin (s + 1) →₀ ℕ),
      (buildQ c).coeff e = if he : e ∈ Mset then c ⟨e, he⟩ else 0 := fun c e => by
    simp only [buildQ, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases he : e ∈ Mset
    · rw [dite_eq_left he,
        Finset.sum_eq_single ⟨e, he⟩ (fun b _ hne => ite_eq_right (fun h => hne (Subtype.ext h)))
          (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
    · rw [dite_eq_right he,
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h : b.1 = e => he (h ▸ b.2))]
  have hbuildQ_inj : Function.Injective buildQ := by
    intro c₁ c₂ h
    funext ⟨e, he⟩
    have := congrArg (fun P => P.coeff e) h
    simpa [hbuildQ_coeff, he] using this
  let Idx := Σ i : Fin N, S i × Fin (m - s + 1) × simplexFinset (s + 1) r
  let pt : (i : Fin N) → (Fin m → F) → Fin (m - s + 1) → (Fin (s + 1) → F) :=
    fun i y j => Fin.cons (γ ^ ((i : ℕ) * m + (j : ℕ)))
      (fun u : Fin s => y ⟨(j : ℕ) + (u : ℕ), by omega⟩)
  let Φ : (Mset → F) →ₗ[F] (Idx → F) :=
    { toFun := fun c idx =>
        (shiftMv (pt idx.1 idx.2.1.1 idx.2.2.1) (buildQ c)).coeff
          (Finsupp.equivFunOnFinite.symm idx.2.2.2.1)
      map_add' := fun c₁ c₂ => by
        funext idx; simp [map_add]
      map_smul' := fun a c => by
        funext idx; simp [map_smul] }
  have hcard_Idx : Fintype.card Idx ≤ N * ℓ * (m - s + 1) * Nat.choose (r + s) (s + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ i : Fin N, Fintype.card (S i × Fin (m - s + 1) × simplexFinset (s + 1) r)
        = ∑ i : Fin N, (S i).card * ((m - s + 1) * (simplexFinset (s + 1) r).card) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      _ ≤ ∑ _i : Fin N, ℓ * ((m - s + 1) * Nat.choose (r + s) (s + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [card_simplexFinset s r]
          exact Nat.mul_le_mul_right _ (hS_card i)
      _ = N * ℓ * (m - s + 1) * Nat.choose (r + s) (s + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hfin_lt : Module.finrank F (Idx → F) < Module.finrank F (Mset → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact lt_of_le_of_lt hcard_Idx (lt_of_lt_of_le hcount (card_weightedMonomials_ge s K D hK1))
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin_lt)
  set Q : MvPolynomial (Fin (s + 1)) F := buildQ c₀
  have hQ_ne : Q ≠ 0 := fun h => hc₀_ne (hbuildQ_inj (by simpa [Q] using h))
  have hQ_supp : Q.support ⊆ Mset := fun e he => by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp he (by simp [Q, hbuildQ_coeff, hnot])
  have hQ_van : ∀ (i : Fin N) (y : Fin m → F), y ∈ S i → ∀ j : Fin (m - s + 1),
      vanishesMult r (pt i y j) Q := fun i y hy j e he => by
    have hmem : Φ c₀ = 0 := LinearMap.mem_ker.mp hc₀_ker
    exact congrFun hmem ⟨i, ⟨y, hy⟩, j, ⟨e, he⟩⟩
  -- Step 2: Every `f` in the list-recovery set satisfies `Q(X, f(X), …, f(γ^{s-1} X)) = 0`.
  have hQ_eval_zero : ∀ f : Polynomial.degreeLT F K,
      t ≤ (Finset.univ.filter fun i : Fin N =>
        (fun j : Fin m => f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))) ∈ S i).card →
      MvPolynomial.aeval
        (Fin.cons Polynomial.X fun u : Fin s =>
          f.1.comp (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X)) Q = 0 := by
    intro f hf_agree
    let g : Fin s → F[X] := fun u => f.1.comp (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X)
    let hvec : Fin (s + 1) → F[X] := Fin.cons Polynomial.X g
    let P : F[X] := MvPolynomial.aeval hvec Q
    change P = 0
    by_contra hP_ne
    -- Upper bound `P.natDegree < D`.
    have hP_deg : P.natDegree < D := by
      have hf_deg : f.1.natDegree ≤ K - 1 := by
        by_cases hf0 : f.1 = 0
        · simp [hf0]
        · have := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
          omega
      have hg_deg : ∀ u : Fin s, (g u).natDegree ≤ K - 1 := fun u => by
        have hcomp : (g u).natDegree ≤
            f.1.natDegree * (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
        have hlin : (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X).natDegree ≤ 1 := by
          calc (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X).natDegree
              ≤ (Polynomial.C (γ ^ (u : ℕ))).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 := by simp
        calc (g u).natDegree ≤ f.1.natDegree * 1 := hcomp.trans (Nat.mul_le_mul_left _ hlin)
          _ = f.1.natDegree := mul_one _
          _ ≤ K - 1 := hf_deg
      have hP_eq : P = ∑ e ∈ Q.support,
          Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), hvec i ^ e i := by
        rw [show P = MvPolynomial.eval₂ Polynomial.C hvec Q from rfl, MvPolynomial.eval₂_eq']
      rw [hP_eq]
      have hterm_lt : ∀ e ∈ Q.support,
          (Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), hvec i ^ e i).natDegree < D :=
        fun e he => by
          have hm := (mem_weightedMonomials hK1).mp (hQ_supp he)
          have h1 : (Polynomial.C (Q.coeff e) *
              ∏ i : Fin (s + 1), hvec i ^ e i).natDegree ≤
              (∏ i : Fin (s + 1), hvec i ^ e i).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          have h2 : (∏ i : Fin (s + 1), hvec i ^ e i).natDegree ≤
              ∑ i : Fin (s + 1), (hvec i ^ e i).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have h3 : ∑ i : Fin (s + 1), (hvec i ^ e i).natDegree ≤
              e 0 + K * ∑ u : Fin s, e u.succ := by
            rw [Fin.sum_univ_succ]
            have h0 : (hvec 0 ^ e 0).natDegree ≤ e 0 := by simp [hvec]
            have htail : ∑ u : Fin s, (hvec u.succ ^ e u.succ).natDegree ≤
                K * ∑ u : Fin s, e u.succ := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun u _ => ?_
              have hgu : hvec u.succ = g u := rfl
              rw [hgu]
              calc ((g u) ^ e u.succ).natDegree ≤ e u.succ * (g u).natDegree :=
                    Polynomial.natDegree_pow_le
                _ ≤ e u.succ * K := Nat.mul_le_mul_left _ (by have := hg_deg u; omega)
                _ = K * e u.succ := mul_comm _ _
            omega
          exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hm
      have hD_pos : 0 < D := by
        have : 0 < m - s + 1 := by omega
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) this
      have hsum_le : ∀ (A : Finset (Fin (s + 1) →₀ ℕ)), (∀ e ∈ A,
          (Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), hvec i ^ e i).natDegree < D) →
          (∑ e ∈ A, Polynomial.C (Q.coeff e) *
            ∏ i : Fin (s + 1), hvec i ^ e i).natDegree < D := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; simpa using hD_pos
        | insert a s ha ih =>
          intro hall
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt (hall a (Finset.mem_insert_self a s))
              (ih fun e he => hall e (Finset.mem_insert_of_mem he)))
      exact hsum_le Q.support hterm_lt
    -- Lower bound: `D ≤ P.natDegree` via `t * (m - s + 1)` distinct roots of multiplicity `r`.
    let Iset : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
      (fun j : Fin m => f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))) ∈ S i
    let Pts : Finset (Fin N × Fin (m - s + 1)) := Iset ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))
    have hPts_card : t * (m - s + 1) ≤ Pts.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hf_agree
    have hα_inj : Function.Injective (fun p : Fin N × Fin (m - s + 1) =>
        γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ))) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hj₁ : (j₁ : ℕ) < m := by have := j₁.isLt; omega
      have hj₂ : (j₂ : ℕ) < m := by have := j₂.isLt; omega
      have h1 : (i₁ : ℕ) * m + (j₁ : ℕ) < m * N := by
        have hmul : ((i₁ : ℕ) + 1) * m ≤ N * m := Nat.mul_le_mul_right m i₁.isLt
        rw [add_mul, one_mul, mul_comm N m] at hmul
        omega
      have h2 : (i₂ : ℕ) * m + (j₂ : ℕ) < m * N := by
        have hmul : ((i₂ : ℕ) + 1) * m ≤ N * m := Nat.mul_le_mul_right m i₂.isLt
        rw [add_mul, one_mul, mul_comm N m] at hmul
        omega
      have hidx : (i₁ : ℕ) * m + (j₁ : ℕ) = (i₂ : ℕ) * m + (j₂ : ℕ) :=
        congrArg Fin.val (hinj (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) heq)
      have hi : (i₁ : ℕ) = (i₂ : ℕ) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hmul : ((i₁ : ℕ) + 1) * m ≤ (i₂ : ℕ) * m := Nat.mul_le_mul_right m hlt
          rw [add_mul, one_mul] at hmul; omega
        · have hmul : ((i₂ : ℕ) + 1) * m ≤ (i₁ : ℕ) * m := Nat.mul_le_mul_right m hlt
          rw [add_mul, one_mul] at hmul; omega
      rw [hi] at hidx
      exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel hidx))
    have hdvd_each : ∀ p ∈ Pts,
        (Polynomial.X - Polynomial.C (γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)))) ^ r ∣ P := fun p hp => by
      have hi_mem : (fun j : Fin m => f.1.eval (γ ^ ((p.1 : ℕ) * m + (j : ℕ)))) ∈ S p.1 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hv :=
        hQ_van p.1 (fun j : Fin m => f.1.eval (γ ^ ((p.1 : ℕ) * m + (j : ℕ)))) hi_mem p.2
      have hpt_eq : pt p.1 (fun j : Fin m => f.1.eval (γ ^ ((p.1 : ℕ) * m + (j : ℕ)))) p.2 =
          Fin.cons (γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)))
            fun u : Fin s => f.1.eval (γ ^ (u : ℕ) * γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ))) := by
        funext a
        refine Fin.cases rfl (fun u => ?_) a
        simp only [pt, Fin.cons_succ]
        congr 1
        rw [← pow_add, add_comm (u : ℕ), add_assoc]
      rw [hpt_eq] at hv
      exact X_sub_C_pow_dvd_eval_of_vanishesMult hv
    have hcop : Set.Pairwise (Pts : Set (Fin N × Fin (m - s + 1))) fun p₁ p₂ =>
        IsCoprime ((Polynomial.X - Polynomial.C (γ ^ ((p₁.1 : ℕ) * m + (p₁.2 : ℕ)))) ^ r)
          ((Polynomial.X - Polynomial.C (γ ^ ((p₂.1 : ℕ) * m + (p₂.2 : ℕ)))) ^ r) := by
      intro p₁ _ p₂ _ hne
      have hsub_ne :
          γ ^ ((p₁.1 : ℕ) * m + (p₁.2 : ℕ)) - γ ^ ((p₂.1 : ℕ) * m + (p₂.2 : ℕ)) ≠ 0 :=
        sub_ne_zero.mpr (hα_inj.ne hne)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hsub_ne)).pow
    have hprod_dvd :
        (∏ p ∈ Pts, (Polynomial.X - Polynomial.C (γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)))) ^ r) ∣ P :=
      Finset.prod_dvd_of_coprime hcop hdvd_each
    have hprod_deg :
        (∏ p ∈ Pts, (Polynomial.X - Polynomial.C (γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)))) ^ r).natDegree =
          Pts.card * r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun p _ => (Polynomial.monic_X_sub_C _).pow r]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, smul_eq_mul]
    have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hP_ne
    rw [hprod_deg] at hdeg_le
    have hD_le_deg : D ≤ Pts.card * r := by
      calc D = r * t * (m - s + 1) := rfl
        _ = t * (m - s + 1) * r := by ring
        _ ≤ Pts.card * r := Nat.mul_le_mul_right r hPts_card
    omega
  -- Step 3: Reduce `splitX Q` modulo `E = X ^ (q - 1) - C γ` over `AdjoinRoot E`.
  set E : F[X] := Polynomial.X ^ (q - 1) - Polynomial.C γ
  have hE_irred : Irreducible E := irreducible_X_pow_sub_C_of_orderOf hord
  let _ : Fact (Irreducible E) := ⟨hE_irred⟩
  have hE_monic : E.Monic := Polynomial.monic_X_pow_sub_C γ (by omega : q - 1 ≠ 0)
  have hE_deg : E.natDegree = q - 1 := Polynomial.natDegree_X_pow_sub_C γ
  have hsplit_ne : splitX Q ≠ 0 := by
    intro h0
    obtain ⟨e, he⟩ :=
      Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hQ_ne)
    have hc :=
      coeff_coeff_splitX Q (Finsupp.equivFunOnFinite.symm fun u : Fin s => e u.succ) (e 0)
    rw [h0] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    have he_eq : Finsupp.equivFunOnFinite.symm
        (Fin.cons (e 0) fun u : Fin s =>
          (Finsupp.equivFunOnFinite.symm fun v : Fin s => e v.succ) u) = e := by
      ext i
      refine Fin.cases (by simp) (fun u => by simp) i
    rw [he_eq] at hc
    exact MvPolynomial.mem_support_iff.mp he hc.symm
  obtain ⟨a, Q', hQ_fact, hQ'_sub, d₀, hd₀_supp, hd₀_ndvd⟩ :=
    exists_not_dvd_of_mvPolynomial_ne_zero hE_monic (by omega : 0 < E.natDegree) hsplit_ne
  have hd_lt_q : ∀ d ∈ Q'.support, ∀ u : Fin s, d u < q := fun d hd u => by
    have hd_split : d ∈ (splitX Q).support := hQ'_sub hd
    have hcoeff_ne : (splitX Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_split
    obtain ⟨k, hk_ne⟩ : ∃ k, ((splitX Q).coeff d).coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcoeff_ne (by ext k; simpa using hall k)
    rw [coeff_coeff_splitX] at hk_ne
    set e := Finsupp.equivFunOnFinite.symm (Fin.cons k fun v : Fin s => d v)
    have he_mem : e ∈ Mset := hQ_supp (MvPolynomial.mem_support_iff.mpr hk_ne)
    have hw := (mem_weightedMonomials hK1).mp he_mem
    have hdu_le : d u ≤ ∑ v : Fin s, e v.succ := by
      have : e u.succ = d u := by simp [e]
      rw [← this]
      exact Finset.single_le_sum (f := fun v : Fin s => e v.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hmul : K * d u < K * q := by
      calc K * d u ≤ K * ∑ v : Fin s, e v.succ := Nat.mul_le_mul_left K hdu_le
        _ < D := by omega
        _ ≤ K * q := hD_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  let π : F[X] →+* AdjoinRoot E := AdjoinRoot.mk E
  let expOf : (Fin s →₀ ℕ) → ℕ := fun d => ∑ u : Fin s, d u * q ^ (u : ℕ)
  let R : (AdjoinRoot E)[X] :=
    ∑ d ∈ Q'.support, Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d
  have hexp_inj : Set.InjOn expOf (Q'.support : Set (Fin s →₀ ℕ)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hfun := base_q_injective (by omega : 1 ≤ q) (hd_lt_q d₁ hd₁) (hd_lt_q d₂ hd₂) heq
    ext u
    exact congrFun hfun u
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hc := congrArg (Polynomial.lcoeff (AdjoinRoot E) (expOf d₀)) hR0
    simp only [R, map_sum, map_zero, Polynomial.lcoeff_apply] at hc
    have hterm : ∀ d ∈ Q'.support,
        (Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d).coeff (expOf d₀) =
          if expOf d = expOf d₀ then π (Q'.coeff d) else 0 := fun d _ => by
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : expOf d = expOf d₀
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single d₀
        (fun d hd hne => ite_eq_right (fun h => hne (hexp_inj hd hd₀_supp h)))
        (fun h => (h hd₀_supp).elim), ite_eq_left rfl] at hc
    exact hd₀_ndvd (AdjoinRoot.mk_eq_zero.mp hc)
  have hR_deg : R.natDegree ≤ q ^ s := by
    have hterm : ∀ d ∈ Q'.support,
        (Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d).natDegree ≤ q ^ s :=
      fun d hd => by
        calc (Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d).natDegree
            ≤ (Polynomial.X ^ expOf d : (AdjoinRoot E)[X]).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
          _ ≤ expOf d := by simp
          _ ≤ q ^ s := (base_q_sum_lt (hd_lt_q d hd)).le
    have hsum_le : ∀ (A : Finset (Fin s →₀ ℕ)), (∀ d ∈ A,
        (Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d).natDegree ≤ q ^ s) →
        (∑ d ∈ A, Polynomial.C (π (Q'.coeff d)) * Polynomial.X ^ expOf d).natDegree ≤ q ^ s := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hall a (Finset.mem_insert_self a s))
            (ih fun d hd => hall d (Finset.mem_insert_of_mem hd)))
    exact hsum_le Q'.support hterm
  -- Step 4: Every `f` in the list-recovery set maps injectively via `π` into `R.roots.toFinset`.
  let Lset : Set (Polynomial.degreeLT F K) :=
    {f | t ≤ (Finset.univ.filter fun i : Fin N =>
      (fun j : Fin m => f.1.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))) ∈ S i).card}
  have hπ_root : ∀ f ∈ Lset, π f.1 ∈ R.roots.toFinset := fun f hf => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    let g : Fin s → F[X] := fun u => f.1.comp (Polynomial.C (γ ^ (u : ℕ)) * Polynomial.X)
    have h0 : MvPolynomial.eval g (splitX Q) = 0 := by
      rw [eval_splitX]
      exact hQ_eval_zero f hf
    rw [hQ_fact, map_mul, MvPolynomial.eval_C] at h0
    have hQ'_eval0 : MvPolynomial.eval g Q' = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero a hE_monic.ne_zero)
    have hEval : R.eval (π f.1) = π (MvPolynomial.eval g Q') := by
      rw [show R.eval (π f.1) = Polynomial.evalRingHom (π f.1) R from rfl]
      simp only [R, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [map_prod]
      dsimp only [expOf]
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [map_pow, pow_mul', ← adjoinRoot_mk_comp_pow hord f.1 (u : ℕ)]
    rw [hEval, hQ'_eval0, map_zero]
  have hπ_inj :
      Function.Injective (fun f : ↥Lset => (⟨π f.1.1, hπ_root f.1 f.2⟩ : R.roots.toFinset)) := by
    intro f₁ f₂ heq
    have hmk : π (f₁.1.1 - f₂.1.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val heq
    have hdvd : E ∣ (f₁.1.1 - f₂.1.1) := AdjoinRoot.mk_eq_zero.mp hmk
    have hsub0 : f₁.1.1 - f₂.1.1 = 0 := by
      by_contra hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
      have hsub_mem : f₁.1.1 - f₂.1.1 ∈ Polynomial.degreeLT F K :=
        Submodule.sub_mem _ f₁.1.2 f₂.1.2
      have hdeg_lt : (f₁.1.1 - f₂.1.1).natDegree < K :=
        (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp hsub_mem)
      omega
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hsub0))
  calc Nat.card ↥Lset
      ≤ Nat.card ↥(R.roots.toFinset) := Nat.card_le_card_of_injective _ hπ_inj
    _ = R.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ q ^ s := hR_deg

end ListRecovery

/-! ### 5. Euclidean Duality of Folded Reed–Solomon Codes -/

section Duality

variable {F : Type*} [Field F]

/-- Row-major equivalence `Fin N × Fin m ≃ Fin (m * N)` sending `(i, j)` to `i * m + j`. -/
def blockIndexEquiv (m N : ℕ) : Fin N × Fin m ≃ Fin (m * N) where
  toFun p := ⟨(p.1 : ℕ) * m + (p.2 : ℕ), by
    have hm : 0 < m := p.2.pos
    have hi : (p.1 : ℕ) + 1 ≤ N := p.1.isLt
    have h1 : (p.1 : ℕ) * m + (p.2 : ℕ) < ((p.1 : ℕ) + 1) * m := by nlinarith [p.2.isLt]
    have h2 : ((p.1 : ℕ) + 1) * m ≤ N * m := Nat.mul_le_mul_right m hi
    nlinarith⟩
  invFun t :=
    have hm : 0 < m := Nat.pos_of_mul_pos_right t.pos
    (⟨(t : ℕ) / m, Nat.div_lt_of_lt_mul t.isLt⟩, ⟨(t : ℕ) % m, Nat.mod_lt (t : ℕ) hm⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < m := j.pos
    ext
    · simp [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt]
    · simp [Nat.mod_eq_of_lt j.isLt]
  right_inv t := by
    ext
    exact Nat.div_add_mod' (t : ℕ) m

theorem blockIndexEquiv_val (m N : ℕ) (i : Fin N) (j : Fin m) :
    (blockIndexEquiv m N (i, j) : ℕ) = (i : ℕ) * m + (j : ℕ) := by rfl

/-- Linear flattening equivalence `(Fin N → Fin m → F) ≃ₗ[F] (Fin (m * N) → F)`. -/
def flattenBlock (m N : ℕ) : (Fin N → Fin m → F) ≃ₗ[F] (Fin (m * N) → F) where
  toFun x t := x ((blockIndexEquiv m N).symm t).1 ((blockIndexEquiv m N).symm t).2
  invFun y i j := y (blockIndexEquiv m N (i, j))
  left_inv x := by ext i j; simp
  right_inv y := by ext t; simp
  map_add' x₁ x₂ := by ext t; rfl
  map_smul' c x := by ext t; rfl

/-- Standard Euclidean inner product on `Fin N → Fin m → F`. -/
def frsInner {m N : ℕ} (x y : Fin N → Fin m → F) : F :=
  ∑ i : Fin N, ∑ j : Fin m, x i j * y i j

theorem frsInner_eq {m N : ℕ} (x y : Fin N → Fin m → F) :
    frsInner x y = ∑ i : Fin N, ∑ j : Fin m, x i j * y i j := by
  simp [frsInner]

theorem frsInner_eq_dotProduct_flattenBlock {m N : ℕ} (x y : Fin N → Fin m → F) :
    frsInner x y = flattenBlock m N x ⬝ᵥ flattenBlock m N y := by
  simp only [frsInner, dotProduct, flattenBlock, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (blockIndexEquiv m N) _ _ fun ⟨i, j⟩ => ?_
  simp

/-- The Euclidean dual of `InformationTheory.frsCode γ m N K` inside `Fin N → Fin m → F`. -/
def frsDualCode (γ : F) (m N K : ℕ) : Submodule F (Fin N → Fin m → F) where
  carrier := {y | ∀ x ∈ InformationTheory.frsCode γ m N K, frsInner x y = 0}
  add_mem' {a b} ha hb x hx := by
    have ha0 : frsInner x a = 0 := ha x hx
    have hb0 : frsInner x b = 0 := hb x hx
    have hadd : frsInner x (a + b) = frsInner x a + frsInner x b := by
      simp only [frsInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, ha0, hb0, add_zero]
  zero_mem' x _ := by simp [frsInner]
  smul_mem' c {y} hy x hx := by
    have hy0 : frsInner x y = 0 := hy x hx
    have hmul : frsInner x (c • y) = c * frsInner x y := by
      simp only [frsInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, hy0, mul_zero]

theorem mem_frsDualCode {γ : F} {m N K : ℕ} {y : Fin N → Fin m → F} :
    y ∈ frsDualCode γ m N K ↔ ∀ x ∈ InformationTheory.frsCode γ m N K, frsInner x y = 0 :=
  Iff.rfl

/-- Barycentric nodal dual scaling units `w_{i, j} ∈ Fˣ` identifying `frsDualCode γ m N K` with a
coordinatewise-rescaled folded Reed–Solomon code `frsCode γ m N (m * N - K)`. -/
noncomputable def frsDualScale {γ : F} {m N : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ))
    (i : Fin N) (j : Fin m) : Fˣ :=
  TauCeti.grsNodalUnit hinj (blockIndexEquiv m N (i, j))

theorem frsDualScale_eq {γ : F} {m N : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ))
    (i : Fin N) (j : Fin m) :
    frsDualScale hinj i j = TauCeti.grsNodalUnit hinj (blockIndexEquiv m N (i, j)) := by rfl

/-- Coordinatewise inverse-scaling linear equivalence mapping `frsDualCode γ m N K` onto
`InformationTheory.frsCode γ m N (m * N - K)`. -/
noncomputable def unscaleDual {γ : F} {m N : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ)) :
    (Fin N → Fin m → F) ≃ₗ[F] (Fin N → Fin m → F) where
  toFun y i j := (↑(frsDualScale hinj i j)⁻¹ : F) * y i j
  invFun z i j := (frsDualScale hinj i j : F) * z i j
  left_inv y := by ext i j; simp
  right_inv z := by ext i j; simp
  map_add' y₁ y₂ := by ext i j; simp [mul_add]
  map_smul' c y := by ext i j; simp [mul_left_comm]

theorem unscaleDual_symm_apply {γ : F} {m N : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ))
    (z : Fin N → Fin m → F) (i : Fin N) (j : Fin m) :
    (unscaleDual hinj).symm z i j = (frsDualScale hinj i j : F) * z i j := by rfl

theorem hammingDist_unscaleDual [DecidableEq F] {γ : F} {m N : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ))
    (x y : Fin N → Fin m → F) :
    hammingDist (unscaleDual hinj x) (unscaleDual hinj y) = hammingDist x y := by
  simp only [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · funext j
    have hj := congrFun h j
    simp only [unscaleDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hj
    exact mul_left_cancel₀ (Units.ne_zero _) hj
  · funext j
    simp only [unscaleDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, congrFun h j]

/-- **Euclidean duality of folded Reed–Solomon codes**: for injective evaluation powers
`t ↦ γ ^ t` on `Fin (m * N)` and `K ≤ m * N`, a word `y` lies in `frsDualCode γ m N K` if and only
if `unscaleDual hinj y ∈ InformationTheory.frsCode γ m N (m * N - K)`. -/
theorem mem_frsDualCode_iff {γ : F} {m N K : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ)) (hK : K ≤ m * N)
    (y : Fin N → Fin m → F) :
    y ∈ frsDualCode γ m N K ↔
      unscaleDual hinj y ∈ InformationTheory.frsCode γ m N (m * N - K) := by
  let α : Fin (m * N) → F := fun t => γ ^ (t : ℕ)
  have hflat_frs : ∀ (d : ℕ) (x : Fin N → Fin m → F),
      x ∈ InformationTheory.frsCode γ m N d ↔
        flattenBlock m N x ∈ TauCeti.reedSolomonCode α d := fun d x => by
    rw [InformationTheory.mem_frsCode, TauCeti.mem_reedSolomonCode]
    refine exists_congr fun f => and_congr_right fun _ => ⟨fun h t => ?_, fun h i j => ?_⟩
    · have hspec := h ((blockIndexEquiv m N).symm t).1 ((blockIndexEquiv m N).symm t).2
      have hidx : (((blockIndexEquiv m N).symm t).1 : ℕ) * m +
          (((blockIndexEquiv m N).symm t).2 : ℕ) = (t : ℕ) := by
        simpa [blockIndexEquiv] using congrArg Fin.val ((blockIndexEquiv m N).apply_symm_apply t)
      simpa [α, flattenBlock, hidx] using hspec
    · have hspec := h (blockIndexEquiv m N (i, j))
      simp only [α, flattenBlock, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply] at hspec
      exact hspec
  have hdual_eq : y ∈ frsDualCode γ m N K ↔
      flattenBlock m N y ∈ Submodule.euclideanDual (TauCeti.reedSolomonCode α K) := by
    rw [mem_frsDualCode, Submodule.mem_euclideanDual]
    constructor
    · intro hy u hu
      have hpre := (hflat_frs K ((flattenBlock m N).symm u)).mpr (by simpa using hu)
      have := hy ((flattenBlock m N).symm u) hpre
      simpa [frsInner_eq_dotProduct_flattenBlock] using this
    · intro hy x hx
      rw [frsInner_eq_dotProduct_flattenBlock]
      exact hy (flattenBlock m N x) ((hflat_frs K x).mp hx)
  rw [hdual_eq, TauCeti.euclideanDual_reedSolomonCode hinj (by simpa using hK),
    TauCeti.mem_grsCode, InformationTheory.mem_frsCode]
  simp only [Fintype.card_fin]
  refine exists_congr fun f => and_congr_right fun _ => ⟨fun h i j => ?_, fun h t => ?_⟩
  · have hspec := h (blockIndexEquiv m N (i, j))
    simp only [unscaleDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, frsDualScale]
    have hy : flattenBlock m N y (blockIndexEquiv m N (i, j)) = y i j := by simp [flattenBlock]
    rw [hy] at hspec
    rw [← hspec, ← mul_assoc, Units.inv_mul, one_mul]
    rfl
  · obtain ⟨⟨i, j⟩, rfl⟩ := (blockIndexEquiv m N).surjective t
    have hspec := h i j
    simp only [unscaleDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      frsDualScale] at hspec
    have hy : flattenBlock m N y (blockIndexEquiv m N (i, j)) = y i j := by simp [flattenBlock]
    rw [hy]
    have hαij : ((blockIndexEquiv m N (i, j) : Fin (m * N)) : ℕ) = (i : ℕ) * m + (j : ℕ) := rfl
    rw [hαij, hspec, ← mul_assoc, Units.mul_inv, one_mul]

/-- Exact `F`-dimension of `frsDualCode γ m N K` is `m * N - K`. -/
theorem finrank_frsDualCode {γ : F} {m N K : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ)) (hK : K ≤ m * N) :
    Module.finrank F (frsDualCode γ m N K) = m * N - K := by
  have heq : frsDualCode γ m N K =
      (InformationTheory.frsCode γ m N (m * N - K)).comap (unscaleDual hinj).toLinearMap := by
    ext y; exact mem_frsDualCode_iff hinj hK y
  rw [heq]
  have hequiv :
      ((InformationTheory.frsCode γ m N (m * N - K)).comap (unscaleDual hinj).toLinearMap) ≃ₗ[F]
        InformationTheory.frsCode γ m N (m * N - K) :=
    LinearEquiv.ofSubmodule' (unscaleDual hinj) (InformationTheory.frsCode γ m N (m * N - K))
  rw [hequiv.finrank_eq, InformationTheory.finrank_frsCode hinj (Nat.sub_le _ _)]

/-- Linear-algebraic list-decoding cardinality bound for `frsDualCode γ m N K` transferred from
`InformationTheory.natCard_frsCode_list_le` via the block-Hamming isometry `unscaleDual`. -/
theorem natCard_frsDualCode_list_le [Fintype F] [DecidableEq F]
    {γ : F} {m N K k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) => γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    Nat.card ↥{c ∈ (frsDualCode γ m N K : Set (Fin N → Fin m → F)) |
      (hammingDist c g : ℝ) / N <
        (k : ℝ) / (k + 1) *
          (1 - (m : ℝ) / (m - k + 1) * (((m * N - K : ℕ) : ℝ) / ((m : ℝ) * N)))} ≤
      Fintype.card F ^ min (k - 1) (m * N - K) := by
  let η : ℝ := (k : ℝ) / (k + 1) *
    (1 - (m : ℝ) / (m - k + 1) * (((m * N - K : ℕ) : ℝ) / ((m : ℝ) * N)))
  let A : Set (Fin N → Fin m → F) :=
    {c ∈ (frsDualCode γ m N K : Set (Fin N → Fin m → F)) | (hammingDist c g : ℝ) / N < η}
  let B : Set (Fin N → Fin m → F) :=
    {c ∈ (InformationTheory.frsCode γ m N (m * N - K) : Set (Fin N → Fin m → F)) |
      (hammingDist c (unscaleDual hinj g) : ℝ) / N < η}
  have hmap : ∀ c ∈ A, unscaleDual hinj c ∈ B := fun c ⟨hc_mem, hc_dist⟩ =>
    ⟨(mem_frsDualCode_iff hinj hK c).mp hc_mem, by rwa [hammingDist_unscaleDual]⟩
  have hinj_map : Function.Injective (fun x : ↥A => (⟨unscaleDual hinj x.1, hmap x.1 x.2⟩ : ↥B)) :=
    fun x y h => Subtype.ext ((unscaleDual hinj).injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective _ hinj_map).trans
    (InformationTheory.natCard_frsCode_list_le γ m N (m * N - K) k hk1 hkm hN
      (Nat.sub_le _ _) hinj (unscaleDual hinj g))

end Duality

end FoldedRS

end Papers.arxiv_2504_19470
