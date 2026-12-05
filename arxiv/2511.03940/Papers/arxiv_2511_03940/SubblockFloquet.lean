module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.FourierSquareIdentity

import PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Subblock Floquet Isospectrality via Asymptotic Determinant Extraction (`arXiv:2511.03940`)

This module formalizes the asymptotic determinant extraction and partial lattice-averaging
transport needed for `Theorem \ref{maintheorem325fer}` (lines 509–622 of `cly-Fermi-final.tex`)
from Jifeng Chu, Kang Lyu, and Chuan-Fu Yang, *Weak separability and partial Fermi
isospectrality of discrete periodic Schrödinger operators* (`arXiv:2511.03940v1`), proved under
standard Lean axioms.

## Main Declarations

- `restrictSubFundDom`: restriction of a `d`-dimensional fundamental-domain multi-index along an
  injective coordinate embedding `idx : Fin m → Fin d`.
- `isFloquetIsospectral_subblock_of_isGenFermiIsospectral`: core subblock Floquet isospectrality
  theorem extracted by sending the remaining `≥ 2` free Floquet multipliers to infinity.
- `avgOverOther`, `avgOverOther_periodic_and_dft`, `avg_other_decomp_cancel`: partial lattice
  average over complement coordinates, preserving lattice periodicity, zero cell average, and
  subblock Fourier coefficients.
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix

variable {d : ℕ} {q : Fin d → ℕ}

/-! ### 1. Quadratic Root Selection and Non-Vanishing Coprime Root-of-Unity Sums -/

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  have hsq : ∀ t : ℝ, 0 ≤ t → (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := fun t ht ↦ by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  rw [Complex.sqrt_eq_real_add_ite]
  have hnre : 0 ≤ ‖z‖ + z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
  have hnre' : 0 ≤ ‖z‖ - z.re := by linarith [le_abs_self z.re, Complex.abs_re_le_norm z]
  have h1 := hsq _ (div_nonneg hnre zero_le_two)
  have h2 := hsq _ (div_nonneg hnre' zero_le_two)
  have hsign : (if (0 : ℝ) ≤ z.im then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have him_sq : (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) * Real.sqrt ((‖z‖ - z.re) / 2) =
      (if 0 ≤ z.im then (z.im : ℂ) / 2 else -(z.im : ℂ) / 2) := by
    have hprod_nonneg : 0 ≤ Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod_sq :
        (Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2 = (z.im / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hnre zero_le_two),
        Real.sq_sqrt (div_nonneg hnre' zero_le_two)]
      have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith
    have habs : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im / 2| := by
      have := congrArg Real.sqrt hprod_sq
      rwa [Real.sqrt_sq hprod_nonneg, Real.sqrt_sq_eq_abs] at this
    rw [← Complex.ofReal_mul, habs]
    split_ifs with him
    · rw [abs_of_nonneg (div_nonneg him zero_le_two)]; push_cast; ring
    · have : z.im / 2 < 0 := div_neg_of_neg_of_pos (not_le.mp him) zero_lt_two
      rw [abs_of_neg this]; push_cast; ring
  have hcross : (if (0 : ℝ) ≤ z.im then (1 : ℂ) else -1) *
      ((Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) * Real.sqrt ((‖z‖ - z.re) / 2)) = (z.im : ℂ) / 2 := by
    rw [him_sq]; split_ifs <;> ring
  calc
    (↑√((‖z‖ + z.re) / 2) +
        (if 0 ≤ z.im then (1 : ℂ) else -1) * ↑√((‖z‖ - z.re) / 2) * Complex.I) ^ 2
      = (↑√((‖z‖ + z.re) / 2)) ^ 2 +
          2 * Complex.I * ((if 0 ≤ z.im then (1 : ℂ) else -1) *
            (↑√((‖z‖ + z.re) / 2) * ↑√((‖z‖ - z.re) / 2))) +
          ((if 0 ≤ z.im then (1 : ℂ) else -1) ^ 2) *
            (↑√((‖z‖ - z.re) / 2)) ^ 2 * Complex.I ^ 2 := by
          ring
    _ = ((‖z‖ + z.re : ℂ) / 2) + 2 * Complex.I * ((z.im : ℂ) / 2) +
          1 * ((‖z‖ - z.re : ℂ) / 2) * (-1) := by
          rw [h1, h2, hsign, hcross, Complex.I_sq]; push_cast; ring
    _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by ring
    _ = z := Complex.re_add_im z

private lemma exists_inv_sum_eq_with_norm_ge_one (w : ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ 1 ≤ ‖z‖ ∧ z + z⁻¹ = w := by
  have hex₀ : ∃ z₀ : ℂ, z₀ ≠ 0 ∧ z₀ + z₀⁻¹ = w := by
    by_cases hw2 : w = 2
    · exact ⟨1, one_ne_zero, by norm_num [hw2]⟩
    · by_cases hwm2 : w = -2
      · exact ⟨-1, by norm_num, by norm_num [hwm2]⟩
      · let s : ℂ := Complex.sqrt (w ^ 2 - 4)
        have hs2 : s ^ 2 = w ^ 2 - 4 := complex_sqrt_sq (w ^ 2 - 4)
        have hws_ne : w + s ≠ 0 := fun h0 ↦ by
          have hs_eq : s = -w := eq_neg_of_add_eq_zero_right h0
          rw [hs_eq, neg_sq] at hs2
          have hzero : w ^ 2 - (w ^ 2 - 4) = 0 := sub_eq_zero.mpr hs2
          ring_nf at hzero; norm_num at hzero
        let z₀ : ℂ := (w + s) / 2
        have hz₀_ne : z₀ ≠ 0 := div_ne_zero hws_ne (by norm_num)
        refine ⟨z₀, hz₀_ne, ?_⟩
        dsimp [z₀]; field_simp [hws_ne]; linear_combination hs2
  obtain ⟨z₀, hz₀_ne, hsum₀⟩ := hex₀
  by_cases h1 : 1 ≤ ‖z₀‖
  · exact ⟨z₀, hz₀_ne, h1, hsum₀⟩
  · push Not at h1
    refine ⟨z₀⁻¹, inv_ne_zero hz₀_ne, ?_, ?_⟩
    · rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hz₀_ne)).mpr h1.le
    · rw [inv_inv, add_comm]; exact hsum₀

private lemma rho_nat_eq_one_iff_zero_coord {hq : ∀ j, 0 < q j} (j : Fin d) (n : FundDom q) :
    rho q j (n j : ℕ) = 1 ↔ (n j : ℕ) = 0 := by
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [rho_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq0 : ((q j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq j).ne'
  have hmul : (2 * ↑Real.pi * Complex.I) * ((n j : ℕ) : ℂ) =
      (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * ((q j : ℕ) : ℂ)) := by
    have := congrArg (· * ((q j : ℕ) : ℂ)) hk
    field_simp [hq0] at this
    linear_combination (2 * ↑Real.pi * Complex.I) * this
  have hcast : (((n j : ℕ) : ℤ) : ℂ) = ((k * ((q j : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; exact mul_left_cancel₀ hpi hmul
  have hint : ((n j : ℕ) : ℤ) = k * ((q j : ℕ) : ℤ) := Int.cast_injective hcast
  have h0le : (0 : ℤ) ≤ ((n j : ℕ) : ℤ) := Int.natCast_nonneg _
  have hlt : ((n j : ℕ) : ℤ) < ((q j : ℕ) : ℤ) := Int.ofNat_lt.mpr (n j).isLt
  have hqj : (0 : ℤ) < ((q j : ℕ) : ℤ) := Int.ofNat_lt.mpr (hq j)
  rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith

private lemma rho_nat_pow_period_eq_one_coord {hq : ∀ j, 0 < q j} (j : Fin d) (n : FundDom q) :
    (rho q j (n j : ℕ)) ^ q j = 1 := by
  have hq0 : ((q j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq j).ne'
  rw [rho_def, ← Complex.exp_nat_mul]
  have hmul : ((q j : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((n j : ℕ) : ℤ) / ↑(q j)) =
      ((n j : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp [hq0]
  rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma norm_rho_nat (q : Fin d → ℕ) (j : Fin d) (k : ℕ) : ‖rho q j k‖ = 1 := by
  rw [rho_def]
  have heq : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) / (q j : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (q j : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

private lemma eq_one_of_norm_eq_one_of_re_eq_one {w : ℂ} (hnorm : ‖w‖ = 1) (hre : w.re = 1) :
    w = 1 := by
  have hnsq : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hnorm]; norm_num
  rw [Complex.normSq_apply, hre] at hnsq
  have him : w.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma sum_rho_sub_ne_zero_of_exists_ne_zero {hq : ∀ j, 0 < q j}
    (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {Bc : Finset (Fin d)} (hBc : 2 ≤ Bc.card) {s₀ : Fin d} (hs₀ : s₀ ∈ Bc)
    {n : FundDom q} (hn : ∃ j ∈ Bc, (n j : ℕ) ≠ 0) :
    (∑ j ∈ Bc.erase s₀, (rho q j (n j : ℕ) - rho q s₀ (n s₀ : ℕ))) ≠ 0 := by
  intro hsum0
  let Ifree := Bc.erase s₀
  have hIfree_ne : Ifree.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hs₀]; omega
  have hsum_eq : (∑ j ∈ Ifree, rho q j (n j : ℕ)) =
      (Ifree.card : ℂ) * rho q s₀ (n s₀ : ℕ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum0
    exact sub_eq_zero.mp hsum0
  let u : Fin d → ℂ := fun j ↦ rho q j (n j : ℕ) * (rho q s₀ (n s₀ : ℕ))⁻¹
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    dsimp [u]; rw [norm_mul, norm_inv, norm_rho_nat, norm_rho_nat, inv_one, mul_one]
  have hu_sum : (∑ j ∈ Ifree, (u j).re) = (Ifree.card : ℝ) := by
    have hmul : (∑ j ∈ Ifree, u j) = (Ifree.card : ℂ) := by
      simp only [u, ← Finset.sum_mul, hsum_eq]
      rw [mul_assoc, mul_inv_cancel₀ (rho_ne_zero q s₀ _), mul_one]
    have hre := congrArg Complex.re hmul
    simpa [Complex.re_sum] using hre
  have hu_re_eq_one : ∀ j ∈ Ifree, (u j).re = 1 := by
    have hdiff_zero : (∑ j ∈ Ifree, (1 - (u j).re)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hu_sum, sub_self]
    intro j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      linarith [Complex.re_le_norm (u i), hu_norm i]).mp hdiff_zero j hj
    linarith
  have hrho_eq : ∀ j ∈ Ifree, rho q j (n j : ℕ) = rho q s₀ (n s₀ : ℕ) := by
    intro j hj
    have hu1 : u j = 1 := eq_one_of_norm_eq_one_of_re_eq_one (hu_norm j) (hu_re_eq_one j hj)
    have h := congrArg (· * rho q s₀ (n s₀ : ℕ)) hu1
    dsimp [u] at h
    rwa [mul_assoc, inv_mul_cancel₀ (rho_ne_zero q s₀ _), mul_one, one_mul] at h
  obtain ⟨j₀, hj₀⟩ := hIfree_ne
  have hj₀_ne : j₀ ≠ s₀ := (Finset.mem_erase.mp hj₀).1
  have heq₀ : rho q j₀ (n j₀ : ℕ) = rho q s₀ (n s₀ : ℕ) := hrho_eq j₀ hj₀
  have h1 : rho q j₀ (n j₀ : ℕ) = 1 :=
    rootsOfUnity.eq_one_of_pow_eq_one_of_coprime
      (rho_nat_pow_period_eq_one_coord (hq := hq) j₀ n)
      (heq₀ ▸ rho_nat_pow_period_eq_one_coord (hq := hq) s₀ n)
      (hq_cop hj₀_ne)
  have hs₀_1 : rho q s₀ (n s₀ : ℕ) = 1 := heq₀.symm.trans h1
  obtain ⟨j, hjBc, hnj⟩ := hn
  by_cases hjs : j = s₀
  · subst hjs; exact hnj ((rho_nat_eq_one_iff_zero_coord (hq := hq) j n).mp hs₀_1)
  · have hjIf : j ∈ Ifree := Finset.mem_erase.mpr ⟨hjs, hjBc⟩
    exact hnj ((rho_nat_eq_one_iff_zero_coord (hq := hq) j n).mp ((hrho_eq j hjIf).trans hs₀_1))

/-! ### 2. Subblock Floquet Isospectrality via Asymptotic Determinant Extraction -/

private noncomputable def zOfKSub {m : ℕ} (qm : Fin m → ℕ) (km : Fin m → ℝ) : Fin m → ℂ :=
  fun a ↦ Complex.exp (2 * Real.pi * Complex.I * (km a : ℂ) / (qm a : ℂ))

private lemma floquetCharPoly_sub_eq_det {m : ℕ} {qm : Fin m → ℕ}
    (hqm : ∀ a, 0 < qm a) (Vm : (Fin m → ℤ) → ℂ) (km : Fin m → ℝ) (lam : ℂ) :
    floquetCharPoly hqm Vm (fun a ↦ (km a : ℂ)) lam =
      (diagLaplacianMatrix qm (zOfKSub qm km) + fourierPotentialMatrix qm Vm -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det := by
  have hz_pow : (fun a : Fin m ↦ Complex.exp (2 * Real.pi * Complex.I * (km a : ℂ))) =
      fun a : Fin m ↦ zOfKSub qm km a ^ qm a := by
    ext a; have hq0 : (qm a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hqm a).ne'
    rw [zOfKSub, ← Complex.exp_nat_mul]; congr 1; field_simp [hq0]
  rw [floquetCharPoly_def, hz_pow, ← rescaledBlochCharPoly_eq_blochCharPoly,
    rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hqm Vm
      (fun _ ↦ by dsimp [zOfKSub]; exact Complex.exp_ne_zero _)]

/-- Restriction of a `d`-dimensional fundamental-domain multi-index along `idx : Fin m → Fin d`. -/
def restrictSubFundDom {m : ℕ} (idx : Fin m → Fin d) (n : FundDom q) :
    FundDom (fun a ↦ q (idx a)) :=
  fun a ↦ n (idx a)

@[simp] lemma restrictSubFundDom_apply {m : ℕ} (idx : Fin m → Fin d) (n : FundDom q)
    (a : Fin m) : restrictSubFundDom idx n a = n (idx a) := by
  unfold restrictSubFundDom; rfl

private def fundDomZeroOutsideSub {m : ℕ} (idx : Fin m → Fin d) : Finset (FundDom q) :=
  Finset.univ.filter (fun n : FundDom q ↦ ∀ j ∉ Finset.univ.image idx, (n j : ℕ) = 0)

private noncomputable def fundDomZeroOutsideSubEquiv {hq : ∀ j, 0 < q j} {m : ℕ}
    {idx : Fin m → Fin d} (hidx : Function.Injective idx) :
    fundDomZeroOutsideSub (q := q) idx ≃ FundDom (fun a ↦ q (idx a)) :=
  Equiv.ofBijective
    (fun n ↦ restrictSubFundDom idx n.1)
    ⟨fun n₁ n₂ heq ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j ∈ Finset.univ.image idx
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
          exact congrArg (fun f : FundDom (fun a ↦ q (idx a)) ↦ f a) heq
        · have h1 := (Finset.mem_filter.mp n₁.2).2 j hj
          have h2 := (Finset.mem_filter.mp n₂.2).2 j hj
          exact Fin.ext (h1.trans h2.symm)),
     fun u ↦ by
      classical
      let n : FundDom q := fun j ↦
        if hj : ∃ a : Fin m, idx a = j then
          Fin.cast (congrArg q (Classical.choose_spec hj)) (u (Classical.choose hj))
        else ⟨0, hq j⟩
      refine ⟨⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩⟩, ?_⟩
      · have hno : ¬ ∃ a : Fin m, idx a = j :=
          fun ⟨a, ha⟩ ↦ hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
        simp [n, hno]
      · ext a; have hex : ∃ a' : Fin m, idx a' = idx a := ⟨a, rfl⟩
        have hch : Classical.choose hex = a := hidx (Classical.choose_spec hex)
        dsimp [restrictSubFundDom, n]
        rw [dite_eq_left hex, Fin.val_cast, hch]⟩

private def permSupportedOn {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x, x ∉ S → σ x = x)

private def permRestrictEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Equiv.Perm S ≃ permSupportedOn S where
  toFun τ := ⟨Equiv.Perm.extendDomain τ (Equiv.refl S),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦
      Equiv.Perm.extendDomain_apply_not_subtype _ _ hx⟩⟩
  invFun σ :=
    { toFun := fun x ↦ ⟨σ.1 x.1, by
        by_contra hnot
        have hfix := (Finset.mem_filter.mp σ.2).2 (σ.1 x.1) hnot
        exact hnot ((σ.1.injective hfix).symm ▸ x.2)⟩
      invFun := fun x ↦ ⟨σ.1.symm x.1, by
        by_contra hnot
        have hfix := (Finset.mem_filter.mp σ.2).2 (σ.1.symm x.1) hnot
        have happly : x.1 = σ.1 (σ.1.symm x.1) := (σ.1.apply_symm_apply x.1).symm
        rw [hfix] at happly; exact hnot (happly ▸ x.2)⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1) }
  left_inv τ := by
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl S) x.2
  right_inv σ := by
    ext x; by_cases hx : x ∈ S
    · exact Equiv.Perm.extendDomain_apply_subtype _ _ hx
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx,
        (Finset.mem_filter.mp σ.2).2 x hx]

private lemma sign_permRestrictEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (τ : Equiv.Perm S) :
    Equiv.Perm.sign (permRestrictEquiv S τ).1 = Equiv.Perm.sign τ := by
  dsimp [permRestrictEquiv]; exact Equiv.Perm.sign_extendDomain τ (Equiv.refl S)

private lemma norm_prod_sub_prod_le {α : Type*} (S : Finset α) (f g : α → ℂ)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ A) (hg : ∀ x ∈ S, ‖g x‖ ≤ A)
    (hdiff : ∀ x ∈ S, ‖f x - g x‖ ≤ δ) :
    ‖∏ x ∈ S, f x - ∏ x ∈ S, g x‖ ≤ (S.card : ℝ) * δ * A ^ (S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcard_ins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
      have hdecomp : f a * ∏ x ∈ S, f x - g a * ∏ x ∈ S, g x =
          (f a - g a) * ∏ x ∈ S, f x + g a * (∏ x ∈ S, f x - ∏ x ∈ S, g x) := by ring
      rw [hdecomp, hcard_ins]
      have hfa : ‖f a - g a‖ ≤ δ := hdiff a (Finset.mem_insert_self a S)
      have hga : ‖g a‖ ≤ A := hg a (Finset.mem_insert_self a S)
      have hpf : ‖∏ x ∈ S, f x‖ ≤ A ^ S.card :=
        (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))).trans (by simp))
      have hih := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hdiff x (Finset.mem_insert_of_mem hx))
      rcases hS : S.card with _ | k
      · rw [hS] at hih hpf
        simp only [pow_zero, Nat.cast_zero, zero_mul, Nat.zero_add,
          Nat.cast_one, one_mul, mul_one, tsub_self] at hih hpf ⊢
        calc ‖(f a - g a) * ∏ x ∈ S, f x + g a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)‖
            ≤ ‖f a - g a‖ * ‖∏ x ∈ S, f x‖ + ‖g a‖ * ‖∏ x ∈ S, f x - ∏ x ∈ S, g x‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ δ * 1 + A * 0 := add_le_add (mul_le_mul hfa hpf (norm_nonneg _) hδ)
              (mul_le_mul hga hih (norm_nonneg _) hA)
          _ = δ := by ring
      · have hS1 : k + 1 - 1 = k := by omega
        have hS2 : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hS] at hpf
        rw [hS, hS1] at hih
        rw [hS2]
        have hih' : ‖∏ x ∈ S, f x - ∏ x ∈ S, g x‖ ≤ ((k : ℝ) + 1) * δ * A ^ k := by
          simpa [Nat.cast_add, Nat.cast_one] using hih
        have hstep1 : ‖f a - g a‖ * ‖∏ x ∈ S, f x‖ ≤ δ * A ^ (k + 1) :=
          mul_le_mul hfa hpf (norm_nonneg _) hδ
        have hstep2 : ‖g a‖ * ‖∏ x ∈ S, f x - ∏ x ∈ S, g x‖ ≤
            A * (((k : ℝ) + 1) * δ * A ^ k) :=
          mul_le_mul hga hih' (norm_nonneg _) hA
        calc ‖(f a - g a) * ∏ x ∈ S, f x + g a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)‖
            ≤ ‖f a - g a‖ * ‖∏ x ∈ S, f x‖ + ‖g a‖ * ‖∏ x ∈ S, f x - ∏ x ∈ S, g x‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ δ * A ^ (k + 1) + A * (((k : ℝ) + 1) * δ * A ^ k) := add_le_add hstep1 hstep2
          _ = ((k + 1 + 1 : ℕ) : ℝ) * δ * A ^ (k + 1) := by
              push_cast; rw [pow_succ']; ring

private lemma dftCoeff_sub_eq_dftCoeff_mod {hq : ∀ j, 0 < q j}
    (W : (Fin d → ℤ) → ℂ) (n n' : FundDom q) :
    dftCoeff q W (fundDomToInt n - fundDomToInt n') =
      dftCoeff q W (fundDomToInt (intToFundDom hq (fundDomToInt n - fundDomToInt n'))) := by
  have hmod : fundDomToInt (intToFundDom hq (fundDomToInt n - fundDomToInt n')) =
      fun j ↦ (fundDomToInt n j - fundDomToInt n' j) % (q j : ℤ) := by
    ext j; simp only [fundDomToInt_apply, intToFundDom_apply, Pi.sub_apply]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (hq j).ne'))
  rw [hmod]; exact (isLatticePeriodic_mod (dftCoeff_periodic q W) _).symm

/-- Asymptotic determinant bound for diagonal dominance outside `ZB`. -/
private lemma det_subblock_asymp_bound {hq : ∀ j, 0 < q j} {m : ℕ}
    {idx : Fin m → Fin d} (hidx : Function.Injective idx)
    (W : (Fin d → ℤ) → ℂ) (M : ℕ → Matrix (FundDom q) (FundDom q) ℂ)
    (Mm : Matrix (FundDom (fun a ↦ q (idx a))) (FundDom (fun a ↦ q (idx a))) ℂ)
    (cDrop : FundDom q → ℂ) {Crem : ℝ} (hCrem : 0 ≤ Crem)
    (hdiag_in : ∀ (N : ℕ) (n : FundDom q), n ∈ fundDomZeroOutsideSub (q := q) idx →
      M N n n = Mm (restrictSubFundDom idx n) (restrictSubFundDom idx n))
    (hoff_in : ∀ (N : ℕ) {n n' : FundDom q},
      n ∈ fundDomZeroOutsideSub (q := q) idx → n' ∈ fundDomZeroOutsideSub (q := q) idx → n ≠ n' →
      M N n n' = Mm (restrictSubFundDom idx n) (restrictSubFundDom idx n'))
    (hdiag_out : ∀ (N : ℕ) (n : FundDom q),
      ‖M N n n - cDrop n * ((N + 1 : ℕ) : ℂ)‖ ≤ Crem)
    (hoff_all : ∀ (N : ℕ) {n n' : FundDom q}, n ≠ n' →
      M N n n' = dftCoeff q W (fundDomToInt n - fundDomToInt n')) :
    ∃ Ctot : ℝ, 0 ≤ Ctot ∧ ∀ N : ℕ,
      ‖(M N).det - Mm.det * (∏ n ∈ Finset.univ \ fundDomZeroOutsideSub (q := q) idx, cDrop n) *
        ((N + 1 : ℕ) : ℂ) ^ (Finset.univ \ fundDomZeroOutsideSub (q := q) idx).card‖ ≤
        Ctot * ((N + 1 : ℕ) : ℝ) ^
          ((Finset.univ \ fundDomZeroOutsideSub (q := q) idx).card - 1) := by
  classical
  let ZB := fundDomZeroOutsideSub (q := q) idx
  let Out := Finset.univ \ ZB
  let prodCDrop : ℂ := ∏ n ∈ Out, cDrop n
  let Cdiag : ℝ := (∑ n ∈ Out, ‖cDrop n‖) + Crem + 1
  have hCdiag : 0 ≤ Cdiag :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hCrem) zero_le_one
  have hdiag_norm : ∀ (N : ℕ) (n : FundDom q), n ∈ Out →
      ‖M N n n‖ ≤ Cdiag * ((N + 1 : ℕ) : ℝ) := by
    intro N n hn
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
    have hc_le : ‖cDrop n‖ ≤ ∑ u ∈ Out, ‖cDrop u‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hn
    calc ‖M N n n‖
        ≤ ‖M N n n - cDrop n * ((N + 1 : ℕ) : ℂ)‖ + ‖cDrop n * ((N + 1 : ℕ) : ℂ)‖ := by
            linarith [norm_sub_norm_le (M N n n) (cDrop n * ((N + 1 : ℕ) : ℂ))]
      _ ≤ Crem + ‖cDrop n‖ * ((N + 1 : ℕ) : ℝ) := by
            rw [norm_mul, Complex.norm_natCast]; linarith [hdiag_out N n]
      _ ≤ Crem * ((N + 1 : ℕ) : ℝ) + (∑ u ∈ Out, ‖cDrop u‖) * ((N + 1 : ℕ) : ℝ) := by
            nlinarith
      _ ≤ Cdiag * ((N + 1 : ℕ) : ℝ) := by dsimp [Cdiag]; nlinarith
  have hcdrop_norm : ∀ (N : ℕ) (n : FundDom q), n ∈ Out →
      ‖cDrop n * ((N + 1 : ℕ) : ℂ)‖ ≤ Cdiag * ((N + 1 : ℕ) : ℝ) := by
    intro N n hn
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
    have hc_le : ‖cDrop n‖ ≤ ∑ u ∈ Out, ‖cDrop u‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hn
    rw [norm_mul, Complex.norm_natCast]; dsimp [Cdiag]; nlinarith
  let Crest : ℝ := (∑ n : FundDom q, ∑ n' : FundDom q,
      ‖dftCoeff q W (fundDomToInt n - fundDomToInt n')‖) +
    (∑ u : FundDom (fun a ↦ q (idx a)), ‖Mm u u‖) + 1
  have hCrest : 0 ≤ Crest :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) zero_le_one
  have hrest_norm : ∀ (N : ℕ) (n n' : FundDom q), (n ∈ ZB ∨ n ≠ n') →
      ‖M N n n'‖ ≤ Crest := by
    intro N n n' hcond
    by_cases hnn : n = n'
    · subst hnn
      have hnZ : n ∈ ZB := hcond.resolve_right (fun h ↦ h rfl)
      rw [hdiag_in N n hnZ]
      have hle := Finset.single_le_sum (f := fun u ↦ ‖Mm u u‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ (restrictSubFundDom idx n))
      dsimp [Crest]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (a : FundDom q) _ ↦
        Finset.sum_nonneg (s := Finset.univ) fun (b : FundDom q) _ ↦
          norm_nonneg (dftCoeff q W (fundDomToInt a - fundDomToInt b))]
    · rw [hoff_all N hnn]
      have hle1 := Finset.single_le_sum
        (f := fun b ↦ ‖dftCoeff q W (fundDomToInt n - fundDomToInt b)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n')
      have hle2 := Finset.single_le_sum (f := fun a ↦ ∑ b : FundDom q,
        ‖dftCoeff q W (fundDomToInt a - fundDomToInt b)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n)
      dsimp [Crest]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (u : FundDom (fun a ↦ q (idx a))) _ ↦
        norm_nonneg (Mm u u)]
  have hsupp_eq : ∀ N : ℕ,
      (∑ σ ∈ permSupportedOn ZB,
        Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) =
      Mm.det * ∏ n ∈ Out, M N n n := by
    intro N
    let eZB := fundDomZeroOutsideSubEquiv (hq := hq) hidx
    rw [← Finset.sum_coe_sort (permSupportedOn ZB),
      ← Equiv.sum_comp (permRestrictEquiv ZB),
      ← Equiv.sum_comp (Equiv.permCongr eZB).symm,
      Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let σ₀ := (Equiv.permCongr eZB).symm τ
    let σ := (permRestrictEquiv ZB σ₀).1
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
      dsimp [σ, σ₀]; rw [sign_permRestrictEquiv, Equiv.Perm.sign_permCongr]
    rw [hsign, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
    congr 1
    rw [← Finset.prod_sdiff (Finset.subset_univ ZB)]
    have hOut_prod : (∏ n ∈ Finset.univ \ ZB, M N (σ n) n) = ∏ n ∈ Out, M N n n :=
      Finset.prod_congr rfl fun n hn ↦ by
        rw [(Finset.mem_filter.mp (permRestrictEquiv ZB σ₀).2).2 n (Finset.mem_sdiff.mp hn).2]
    have hZB_prod : (∏ n ∈ ZB, M N (σ n) n) =
        ∏ u : FundDom (fun a ↦ q (idx a)), Mm (τ u) u := by
      rw [← Finset.prod_coe_sort ZB, ← Equiv.prod_comp eZB]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hσ_app : σ n.1 = (eZB.symm (τ (eZB n))).1 := by
        dsimp [σ, σ₀, permRestrictEquiv]
        rw [Equiv.Perm.extendDomain_apply_subtype _ _ n.2]; rfl
      have hσ_in : σ n.1 ∈ ZB := by rw [hσ_app]; exact (eZB.symm _).2
      have hrestr : restrictSubFundDom idx (σ n.1) = τ (restrictSubFundDom idx n.1) := by
        have h1 : eZB ⟨σ n.1, hσ_in⟩ = τ (eZB n) := by
          have := congrArg eZB (Subtype.ext hσ_app : (⟨σ n.1, hσ_in⟩ : ZB) = eZB.symm (τ (eZB n)))
          rwa [eZB.apply_symm_apply] at this
        exact h1
      change M N (σ n.1) n.1 = Mm (τ (restrictSubFundDom idx n.1)) (restrictSubFundDom idx n.1)
      rw [← hrestr]
      by_cases heq : σ n.1 = n.1
      · rw [heq, hdiag_in N n.1 n.2]
      · exact hoff_in N hσ_in n.2 heq
    rw [hOut_prod, hZB_prod, mul_comm]
  let C₁ : ℝ := ‖Mm.det‖ * ((Out.card : ℝ) * Crem * Cdiag ^ (Out.card - 1))
  let C₂ : ℝ := ((Finset.univ \ permSupportedOn ZB).card : ℝ) *
    (Cdiag + 1) ^ Out.card * (Crest + 1) ^ (Fintype.card (FundDom q))
  refine ⟨C₁ + C₂, add_nonneg (mul_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCrem) (pow_nonneg hCdiag _)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg hCdiag zero_le_one) _))
      (pow_nonneg (add_nonneg hCrest zero_le_one) _)), fun N ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
  have hN0 : (0 : ℝ) ≤ (N + 1 : ℕ) := by positivity
  rw [Matrix.det_apply]
  have hsplit_det :
      (∑ σ : Equiv.Perm (FundDom q), Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) =
      (∑ σ ∈ Finset.univ \ permSupportedOn ZB,
        Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) +
      (∑ σ ∈ permSupportedOn ZB,
        Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (permSupportedOn ZB))]
  rw [hsplit_det, hsupp_eq N]
  have hpart1 : ‖Mm.det * (∏ n ∈ Out, M N n n) -
      Mm.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ ≤
      C₁ * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
    have hprod_c : prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card =
        ∏ n ∈ Out, (cDrop n * ((N + 1 : ℕ) : ℂ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [mul_assoc Mm.det, hprod_c, ← mul_sub, norm_mul]
    have hp := norm_prod_sub_prod_le Out (fun n ↦ M N n n) (fun n ↦ cDrop n * ((N + 1 : ℕ) : ℂ))
      (mul_nonneg hCdiag hN0) hCrem (hdiag_norm N) (hcdrop_norm N) (fun n _ ↦ hdiag_out N n)
    rw [mul_pow] at hp
    dsimp [C₁]
    have hmul_le : ‖Mm.det‖ * ‖∏ n ∈ Out, M N n n - ∏ n ∈ Out, cDrop n * ((N + 1 : ℕ) : ℂ)‖ ≤
        ‖Mm.det‖ * ((Out.card : ℝ) * Crem * (Cdiag ^ (Out.card - 1) *
          ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1))) :=
      mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    linarith [show ‖Mm.det‖ * ((Out.card : ℝ) * Crem * (Cdiag ^ (Out.card - 1) *
      ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1))) =
      ‖Mm.det‖ * ((Out.card : ℝ) * Crem * Cdiag ^ (Out.card - 1)) *
        ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) by ring]
  have hpart2 : ‖∑ σ ∈ Finset.univ \ permSupportedOn ZB,
      Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n‖ ≤
      C₂ * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ σ ∈ Finset.univ \ permSupportedOn ZB,
        ‖Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n‖ ≤
          (Cdiag + 1) ^ Out.card * (Crest + 1) ^ (Fintype.card (FundDom q)) *
            ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
      intro σ hσ
      rw [Units.smul_def, zsmul_eq_mul, norm_mul]
      have hsign1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign1, one_mul]
      let FixOut := Out.filter (fun n : FundDom q ↦ σ n = n)
      have hFix_lt : FixOut.card ≤ Out.card - 1 := by
        have hnot : ¬ ∀ x, x ∉ ZB → σ x = x := fun hall ↦
          (Finset.mem_sdiff.mp hσ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        push Not at hnot
        obtain ⟨n₀, hn₀Z, hn₀σ⟩ := hnot
        have hn₀Out : n₀ ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn₀Z⟩
        have hsub : FixOut ⊆ Out.erase n₀ := by
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxO, hxσ⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ hn₀σ (h ▸ hxσ), hxO⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hn₀Out] at hc
      rw [← Finset.prod_sdiff (Finset.subset_univ FixOut), norm_mul]
      have hFix_prod : ‖∏ n ∈ FixOut, M N (σ n) n‖ ≤
          (Cdiag + 1) ^ Out.card * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
        refine (Finset.norm_prod_le _ _).trans ?_
        have hle1 : (∏ n ∈ FixOut, ‖M N (σ n) n‖) ≤
            (Cdiag * ((N + 1 : ℕ) : ℝ)) ^ FixOut.card := by
          calc (∏ n ∈ FixOut, ‖M N (σ n) n‖)
              ≤ ∏ _n ∈ FixOut, (Cdiag * ((N + 1 : ℕ) : ℝ)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ by
                  rcases Finset.mem_filter.mp hn with ⟨hnO, hnσ⟩
                  rw [hnσ]; exact hdiag_norm N n hnO
            _ = (Cdiag * ((N + 1 : ℕ) : ℝ)) ^ FixOut.card := Finset.prod_const _
        rw [mul_pow] at hle1
        have hpowC : Cdiag ^ FixOut.card ≤ (Cdiag + 1) ^ Out.card :=
          (pow_le_pow_left₀ hCdiag (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (hFix_lt.trans (Nat.sub_le _ _)))
        have hpowN : ((N + 1 : ℕ) : ℝ) ^ FixOut.card ≤ ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) :=
          pow_le_pow_right₀ hN1 hFix_lt
        exact hle1.trans (mul_le_mul hpowC hpowN (by positivity) (by positivity))
      have hRest_prod : ‖∏ n ∈ Finset.univ \ FixOut, M N (σ n) n‖ ≤
          (Crest + 1) ^ (Fintype.card (FundDom q)) := by
        refine (Finset.norm_prod_le _ _).trans ?_
        have hle1 : (∏ n ∈ Finset.univ \ FixOut, ‖M N (σ n) n‖) ≤
            Crest ^ (Finset.univ \ FixOut).card := by
          calc (∏ n ∈ Finset.univ \ FixOut, ‖M N (σ n) n‖)
              ≤ ∏ _n ∈ Finset.univ \ FixOut, Crest :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ by
                  refine hrest_norm N (σ n) n ?_
                  by_cases heq : σ n = n
                  · by_cases hnZ : n ∈ ZB
                    · rw [heq]; exact Or.inl hnZ
                    · exact False.elim ((Finset.mem_sdiff.mp hn).2
                        (Finset.mem_filter.mpr
                          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnZ⟩, heq⟩))
                  · exact Or.inr heq
            _ = Crest ^ (Finset.univ \ FixOut).card := Finset.prod_const _
        exact hle1.trans ((pow_le_pow_left₀ hCrest (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Finset.card_le_univ _)))
      calc ‖∏ n ∈ Finset.univ \ FixOut, M N (σ n) n‖ * ‖∏ n ∈ FixOut, M N (σ n) n‖
          ≤ (Crest + 1) ^ (Fintype.card (FundDom q)) *
              ((Cdiag + 1) ^ Out.card * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1)) :=
            mul_le_mul hRest_prod hFix_prod (norm_nonneg _) (by positivity)
        _ = (Cdiag + 1) ^ Out.card * (Crest + 1) ^ (Fintype.card (FundDom q)) *
              ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; dsimp [C₂]; ring_nf; exact le_rfl
  calc ‖((∑ σ ∈ Finset.univ \ permSupportedOn ZB,
          Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) +
        Mm.det * ∏ n ∈ Out, M N n n) -
        Mm.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖
      = ‖(∑ σ ∈ Finset.univ \ permSupportedOn ZB,
          Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n) +
        (Mm.det * ∏ n ∈ Out, M N n n -
          Mm.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card)‖ := by ring_nf
    _ ≤ ‖∑ σ ∈ Finset.univ \ permSupportedOn ZB,
          Equiv.Perm.sign σ • ∏ n : FundDom q, M N (σ n) n‖ +
        ‖Mm.det * ∏ n ∈ Out, M N n n -
          Mm.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by linarith

/-- Core subblock Floquet isospectrality theorem via asymptotic determinant extraction. -/
theorem isFloquetIsospectral_subblock_of_isGenFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {m : ℕ} {idx : Fin m → Fin d} (hidx : Function.Injective idx)
    (hBc : 2 ≤ (Finset.univ \ Finset.univ.image idx).card)
    {V Y : (Fin d → ℤ) → ℂ} {lam1 lam2 : ℂ}
    (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2)
    {Vm Ym : (Fin m → ℤ) → ℂ}
    (hVm_avg : latticeAvg (fun a ↦ q (idx a)) Vm = 0)
    (hYm_avg : latticeAvg (fun a ↦ q (idx a)) Ym = 0)
    (hVm_dft : ∀ l : FundDom q, (∀ j ∉ Finset.univ.image idx, (l j : ℕ) = 0) →
      l ≠ zeroFundDom hq →
      dftCoeff q V (fundDomToInt l) =
        dftCoeff (fun a ↦ q (idx a)) Vm (fundDomToInt (restrictSubFundDom idx l)))
    (hYm_dft : ∀ l : FundDom q, (∀ j ∉ Finset.univ.image idx, (l j : ℕ) = 0) →
      l ≠ zeroFundDom hq →
      dftCoeff q Y (fundDomToInt l) =
        dftCoeff (fun a ↦ q (idx a)) Ym (fundDomToInt (restrictSubFundDom idx l))) :
    IsFloquetIsospectral (fun a ↦ hq (idx a)) Vm Ym := by
  classical
  let B := Finset.univ.image idx
  let qm : Fin m → ℕ := fun a ↦ q (idx a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx a)
  rw [isFloquetIsospectral_def]
  intro km lam
  rw [floquetCharPoly_sub_eq_det hqm Vm km lam, floquetCharPoly_sub_eq_det hqm Ym km lam]
  let zm := zOfKSub qm km
  have hzm : ∀ a, zm a ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hzm_norm : ∀ a, ‖zm a‖ = 1 := fun a ↦ by
    dsimp [zm, zOfKSub]
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (km a : ℂ) / (qm a : ℂ) =
        ((2 * Real.pi * km a / (qm a : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
  let Bc := Finset.univ \ B
  have hBc' : 2 ≤ Bc.card := hBc
  have hBc_ne : Bc.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hBc_ne
  have hs₀_notB : s₀ ∉ B := (Finset.mem_sdiff.mp hs₀).2
  let Ifree := Bc.erase s₀
  let K : ℕ := Ifree.card
  have hd_pos : 0 < d := by
    have hle := Finset.card_le_univ Bc
    simp only [Fintype.card_fin] at hle
    omega
  have hmean : latticeAvg q V - lam1 = latticeAvg q Y - lam2 := by
    have hcard_univ : 2 ≤ (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_univ Bc
      rw [Fintype.card_fin] at hle; omega
    have hsub := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop hcard_univ
      (hfermi.isGenPartialFermiIsospectral ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩)
    linear_combination hsub
  let c₀ : ℂ := latticeAvg q V - lam1
  let cDrop : FundDom q → ℂ := fun n ↦
    ∑ j ∈ Ifree, (rho q j (n j : ℕ) - rho q s₀ (n s₀ : ℕ))
  let ZB := fundDomZeroOutsideSub (q := q) idx
  let Out := Finset.univ \ ZB
  have hcDrop_ne : ∀ n ∈ Out, cDrop n ≠ 0 := by
    intro n hn
    have hnotZ : ¬ ∀ j ∉ B, (n j : ℕ) = 0 := fun hall ↦
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    push Not at hnotZ
    obtain ⟨j, hjB, hnj⟩ := hnotZ
    exact sum_rho_sub_ne_zero_of_exists_ne_zero (hq := hq) hq_cop hBc' hs₀
      ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjB⟩, hnj⟩
  let prodCDrop : ℂ := ∏ n ∈ Out, cDrop n
  have hprodCDrop_ne : prodCDrop ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n hn ↦ hcDrop_ne n hn
  let MmV := diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Vm -
    lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)
  let MmY := diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Ym -
    lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)
  suffices hdiff0 : MmV.det * prodCDrop - MmY.det * prodCDrop = 0 by
    exact mul_right_cancel₀ hprodCDrop_ne (sub_eq_zero.mp hdiff0)
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  choose z₀ hz₀_ne hz₀_norm hz₀_eq using fun N : ℕ ↦
    exists_inv_sum_eq_with_norm_ge_one
      (-(lam + c₀ + (K : ℂ) * (((N + 1 : ℕ) : ℂ) + (((N + 1 : ℕ) : ℂ))⁻¹)))
  let zN : ℕ → Fin d → ℂ := fun N j ↦
    if hj : ∃ a : Fin m, idx a = j then zm (Classical.choose hj)
    else if j = s₀ then z₀ N else ((N + 1 : ℕ) : ℂ)
  have hzN_idx : ∀ (N : ℕ) (a : Fin m), zN N (idx a) = zm a := by
    intro N a; have hex : ∃ a' : Fin m, idx a' = idx a := ⟨a, rfl⟩
    have hch : Classical.choose hex = a := hidx (Classical.choose_spec hex)
    simp [zN, hex, hch]
  have hzN_notB : ∀ (N : ℕ) {j : Fin d}, j ∉ B →
      zN N j = if j = s₀ then z₀ N else ((N + 1 : ℕ) : ℂ) := by
    intro N j hj
    have hno : ¬ ∃ a : Fin m, idx a = j := fun ⟨a, ha⟩ ↦
      hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    simp [zN, hno]
  have hzN_ne : ∀ (N : ℕ) (j : Fin d), zN N j ≠ 0 := by
    intro N j; by_cases hjB : j ∈ B
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hjB
      rw [hzN_idx]; exact hzm a
    · rw [hzN_notB N hjB]; split_ifs
      · exact hz₀_ne N
      · exact Nat.cast_ne_zero.mpr (by omega)
  let MV : ℕ → Matrix (FundDom q) (FundDom q) ℂ := fun N ↦
    diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q V -
      lam1 • (1 : Matrix (FundDom q) (FundDom q) ℂ)
  let MY : ℕ → Matrix (FundDom q) (FundDom q) ℂ := fun N ↦
    diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q Y -
      lam2 • (1 : Matrix (FundDom q) (FundDom q) ℂ)
  have hdet_eq : ∀ N : ℕ, (MV N).det = (MY N).det := by
    intro N
    obtain ⟨_, _, hdet⟩ :=
      det_diagLaplacian_add_fourierPotential_eq_of_isGenPartialFermiIsospectral
        (hfermi.isGenPartialFermiIsospectral ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩)
    exact hdet (zN N) (fun _ hj ↦ False.elim (hj (Finset.mem_univ _))) (fun j _ ↦ hzN_ne N j)
  have hdiag_in : ∀ (W : (Fin d → ℤ) → ℂ) (lamW : ℂ) (Wm : (Fin m → ℤ) → ℂ)
      (hmeanW : latticeAvg q W - lamW = c₀) (hWm0 : latticeAvg qm Wm = 0)
      (N : ℕ) (n : FundDom q), n ∈ ZB →
      (diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q W -
        lamW • (1 : Matrix (FundDom q) (FundDom q) ℂ)) n n =
      (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Wm -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ))
        (restrictSubFundDom idx n) (restrictSubFundDom idx n) := by
    intro W lamW Wm hmeanW hWm0 N n hnZ
    have hzeroOut : ∀ j ∉ B, (n j : ℕ) = 0 := (Finset.mem_filter.mp hnZ).2
    simp only [Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      sub_self, dftCoeff_zero, smul_eq_mul, mul_one, hWm0]
    have hsplit : (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j + (rho q j (n j : ℕ) * zN N j)⁻¹)) =
        (∑ a : Fin m, (rho qm a (restrictSubFundDom idx n a : ℕ) * zm a +
          (rho qm a (restrictSubFundDom idx n a : ℕ) * zm a)⁻¹)) +
        (z₀ N + (z₀ N)⁻¹) + (K : ℂ) * (((N + 1 : ℕ) : ℂ) + (((N + 1 : ℕ) : ℂ))⁻¹) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm (∑ j ∈ Finset.univ \ B, _)]
      have hB_sum : (∑ j ∈ B, (rho q j (n j : ℕ) * zN N j + (rho q j (n j : ℕ) * zN N j)⁻¹)) =
          ∑ a : Fin m, (rho qm a (restrictSubFundDom idx n a : ℕ) * zm a +
            (rho qm a (restrictSubFundDom idx n a : ℕ) * zm a)⁻¹) := by
        dsimp [B]; rw [Finset.sum_image (fun _ _ _ _ h ↦ hidx h)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hzN_idx, restrictSubFundDom_apply]
        simp only [rho_def, qm]
      have hBc_sum :
          (∑ j ∈ Bc, (rho q j (n j : ℕ) * zN N j + (rho q j (n j : ℕ) * zN N j)⁻¹)) =
          (z₀ N + (z₀ N)⁻¹) + (K : ℂ) * (((N + 1 : ℕ) : ℂ) + (((N + 1 : ℕ) : ℂ))⁻¹) := by
        rw [← Finset.add_sum_erase Bc _ hs₀]
        have hs₀_term : rho q s₀ (n s₀ : ℕ) * zN N s₀ + (rho q s₀ (n s₀ : ℕ) * zN N s₀)⁻¹ =
            z₀ N + (z₀ N)⁻¹ := by
          rw [hzN_notB N hs₀_notB]; simp [hzeroOut s₀ hs₀_notB]
        have hIf_term :
            (∑ j ∈ Ifree, (rho q j (n j : ℕ) * zN N j + (rho q j (n j : ℕ) * zN N j)⁻¹)) =
            (K : ℂ) * (((N + 1 : ℕ) : ℂ) + (((N + 1 : ℕ) : ℂ))⁻¹) := by
          have hconst : ∀ j ∈ Ifree,
              rho q j (n j : ℕ) * zN N j + (rho q j (n j : ℕ) * zN N j)⁻¹ =
              ((N + 1 : ℕ) : ℂ) + (((N + 1 : ℕ) : ℂ))⁻¹ := by
            intro j hj
            have hjs : j ≠ s₀ := (Finset.mem_erase.mp hj).1
            have hjB : j ∉ B := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
            rw [hzN_notB N hjB]; simp [hjs, hzeroOut j hjB]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hs₀_term, hIf_term]
      rw [hB_sum, hBc_sum]; ring
    rw [hsplit, hz₀_eq N]; linear_combination hmeanW
  have hoff_in : ∀ (W : (Fin d → ℤ) → ℂ) (lamW : ℂ) (Wm : (Fin m → ℤ) → ℂ)
      (hWdft : ∀ l : FundDom q, (∀ j ∉ B, (l j : ℕ) = 0) → l ≠ zeroFundDom hq →
        dftCoeff q W (fundDomToInt l) =
          dftCoeff qm Wm (fundDomToInt (restrictSubFundDom idx l)))
      (N : ℕ) {n n' : FundDom q}, n ∈ ZB → n' ∈ ZB → n ≠ n' →
      (diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q W -
        lamW • (1 : Matrix (FundDom q) (FundDom q) ℂ)) n n' =
      (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Wm -
        lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ))
        (restrictSubFundDom idx n) (restrictSubFundDom idx n') := by
    intro W lamW Wm hWdft N n n' hnZ hn'Z hne
    have hnem : restrictSubFundDom idx n ≠ restrictSubFundDom idx n' := by
      intro heq; apply hne; ext j
      by_cases hj : j ∈ B
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        simpa [restrictSubFundDom_apply] using congrArg (fun f ↦ (f a : ℕ)) heq
      · exact ((Finset.mem_filter.mp hnZ).2 j hj).trans
          ((Finset.mem_filter.mp hn'Z).2 j hj).symm
    simp only [Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, Matrix.one_apply, hne, hnem, ↓reduceIte,
      zero_add, smul_eq_mul, mul_zero, sub_zero]
    let lDiff := intToFundDom hq (fundDomToInt n - fundDomToInt n')
    have hlDiff_out : ∀ j ∉ B, (lDiff j : ℕ) = 0 := by
      intro j hj
      have hn0 := (Finset.mem_filter.mp hnZ).2 j hj
      have hn'0 := (Finset.mem_filter.mp hn'Z).2 j hj
      simp [lDiff, intToFundDom_apply, fundDomToInt_apply, hn0, hn'0]
    have hlDiff_ne : lDiff ≠ zeroFundDom hq := by
      intro hl0; apply hnem; ext a
      have hcoord := congrArg (fun f : FundDom q ↦ (f (idx a) : ℕ)) hl0
      simp only [lDiff, intToFundDom_apply, fundDomToInt_apply, Pi.sub_apply,
        zeroFundDom_apply] at hcoord
      have hmod :
          (((n (idx a) : ℕ) : ℤ) - ((n' (idx a) : ℕ) : ℤ)) % (q (idx a) : ℤ) = 0 := by
        have := Int.ofNat_eq_zero.mpr hcoord
        rwa [Int.toNat_of_nonneg
          (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (hq (idx a)).ne'))] at this
      obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hmod
      have hlt1 : ((n (idx a) : ℕ) : ℤ) < (q (idx a) : ℤ) := Int.ofNat_lt.mpr (n (idx a)).isLt
      have hlt2 : ((n' (idx a) : ℕ) : ℤ) < (q (idx a) : ℤ) := Int.ofNat_lt.mpr (n' (idx a)).isLt
      have hc0 : c = 0 := by
        rcases le_or_gt c (-1) with h1 | h1 <;> [nlinarith;
          rcases le_or_gt c 0 with h2 | h2 <;> nlinarith]
      subst hc0
      have hz : ((n (idx a) : ℕ) : ℤ) = ((n' (idx a) : ℕ) : ℤ) := by linarith
      simpa [restrictSubFundDom_apply] using Int.ofNat.inj hz
    have hrestrict_lDiff : restrictSubFundDom idx lDiff =
        intToFundDom hqm (fundDomToInt (restrictSubFundDom idx n) -
          fundDomToInt (restrictSubFundDom idx n')) := by
      ext a; simp [restrictSubFundDom, lDiff, intToFundDom_apply, fundDomToInt_apply, qm]
    rw [dftCoeff_sub_eq_dftCoeff_mod (hq := hq) W n n',
      dftCoeff_sub_eq_dftCoeff_mod (hq := hqm) Wm
        (restrictSubFundDom idx n) (restrictSubFundDom idx n'),
      hWdft lDiff hlDiff_out hlDiff_ne, hrestrict_lDiff]
  have hdiag_out_bound : ∀ (W : (Fin d → ℤ) → ℂ) (lamW : ℂ),
      ∃ Crem : ℝ, 0 ≤ Crem ∧ ∀ (N : ℕ) (n : FundDom q),
        ‖(diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q W -
          lamW • (1 : Matrix (FundDom q) (FundDom q) ℂ)) n n -
          cDrop n * ((N + 1 : ℕ) : ℂ)‖ ≤ Crem := by
    intro W lamW
    let C₀ : ℝ := ‖dftCoeff q W 0 - lamW‖ + (d : ℝ) + (d : ℝ) + (‖lam + c₀‖ + (K : ℝ) + 1) + 1
    refine ⟨C₀, by positivity, fun N n ↦ ?_⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      sub_self, smul_eq_mul, mul_one]
    have hz₀_err : ‖z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ)‖ ≤ ‖lam + c₀‖ + (K : ℝ) + 1 := by
      have heq : z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ) =
          -(lam + c₀) - (K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹ - (z₀ N)⁻¹ := by
        linear_combination hz₀_eq N
      rw [heq]
      have hinv1 : ‖(K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹‖ ≤ (K : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, norm_inv, Complex.norm_natCast]
        have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
        exact mul_le_of_le_one_right (Nat.cast_nonneg K) (inv_le_one_of_one_le₀ hN1)
      have hinv2 : ‖(z₀ N)⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (hz₀_norm N)
      calc ‖-(lam + c₀) - (K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹ - (z₀ N)⁻¹‖
          ≤ ‖-(lam + c₀) - (K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹‖ + ‖(z₀ N)⁻¹‖ := norm_sub_le _ _
        _ ≤ ‖-(lam + c₀)‖ + ‖(K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹‖ + ‖(z₀ N)⁻¹‖ := by
            linarith [norm_sub_le (-(lam + c₀)) ((K : ℂ) * (((N + 1 : ℕ) : ℂ))⁻¹)]
        _ ≤ ‖lam + c₀‖ + (K : ℝ) + 1 := by rw [norm_neg]; linarith
    have hsplit_main :
        ((∑ j : Fin d, (rho q j (n j : ℕ) * zN N j +
          (rho q j (n j : ℕ) * zN N j)⁻¹)) + dftCoeff q W 0 - lamW) -
          cDrop n * ((N + 1 : ℕ) : ℂ) =
        (dftCoeff q W 0 - lamW) +
          (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹) +
          (∑ j ∈ B, rho q j (n j : ℕ) * zN N j) +
          rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ)) := by
      have hsep_inv : (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j +
            (rho q j (n j : ℕ) * zN N j)⁻¹)) =
          (∑ j : Fin d, rho q j (n j : ℕ) * zN N j) +
            ∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹ := Finset.sum_add_distrib
      rw [hsep_inv]
      have hsplit_pos : (∑ j : Fin d, rho q j (n j : ℕ) * zN N j) =
          (∑ j ∈ Bc, rho q j (n j : ℕ) * zN N j) + ∑ j ∈ B, rho q j (n j : ℕ) * zN N j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ B)]
      rw [hsplit_pos, ← Finset.add_sum_erase Bc _ hs₀, hzN_notB N hs₀_notB]
      simp only [↓reduceIte]
      have hIf_eq : (∑ j ∈ Ifree, rho q j (n j : ℕ) * zN N j) =
          ∑ j ∈ Ifree, rho q j (n j : ℕ) * ((N + 1 : ℕ) : ℂ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjs : j ≠ s₀ := (Finset.mem_erase.mp hj).1
          have hjB : j ∉ B := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
          rw [hzN_notB N hjB]; simp [hjs]
      change (rho q s₀ (n s₀ : ℕ) * z₀ N + ∑ j ∈ Ifree, rho q j (n j : ℕ) * zN N j +
          ∑ j ∈ B, rho q j (n j : ℕ) * zN N j + ∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹ +
          dftCoeff q W 0 - lamW) - cDrop n * ((N + 1 : ℕ) : ℂ) = _
      rw [hIf_eq]
      have hsub_sum :
          (∑ j ∈ Ifree, rho q j (n j : ℕ) * ((N + 1 : ℕ) : ℂ)) -
            cDrop n * ((N + 1 : ℕ) : ℂ) =
          rho q s₀ (n s₀ : ℕ) * ((K : ℂ) * ((N + 1 : ℕ) : ℂ)) := by
        dsimp [cDrop]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ Ifree,
            rho q j (n j : ℕ) * ((N + 1 : ℕ) : ℂ) -
              (rho q j (n j : ℕ) - rho q s₀ (n s₀ : ℕ)) * ((N + 1 : ℕ) : ℂ) =
            rho q s₀ (n s₀ : ℕ) * ((N + 1 : ℕ) : ℂ) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      linear_combination hsub_sum
    have hinv_sum : ‖∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹‖ ≤ (d : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin d, ‖(rho q j (n j : ℕ) * zN N j)⁻¹‖ ≤ 1 := by
        intro j; rw [norm_inv, norm_mul, norm_rho_nat, one_mul]
        by_cases hjB : j ∈ B
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hjB
          rw [hzN_idx, hzm_norm]; norm_num
        · rw [hzN_notB N hjB]; split_ifs
          · exact inv_le_one_of_one_le₀ (hz₀_norm N)
          · rw [Complex.norm_natCast]
            have hN1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
            exact inv_le_one_of_one_le₀ hN1
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp)
    have hB_norm : ‖∑ j ∈ B, rho q j (n j : ℕ) * zN N j‖ ≤ (d : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ B, ‖rho q j (n j : ℕ) * zN N j‖ ≤ 1 := by
        intro j hjB; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hjB
        rw [norm_mul, norm_rho_nat, hzN_idx, hzm_norm]; norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have := Finset.card_le_univ B; simp only [Fintype.card_fin] at this
      exact_mod_cast this
    rw [hsplit_main]
    have h4 : ‖rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ))‖ ≤
        ‖lam + c₀‖ + (K : ℝ) + 1 := by
      rw [norm_mul, norm_rho_nat, one_mul]; exact hz₀_err
    calc ‖(dftCoeff q W 0 - lamW) +
          (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹) +
          (∑ j ∈ B, rho q j (n j : ℕ) * zN N j) +
          rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ))‖
        ≤ ‖(dftCoeff q W 0 - lamW) +
          (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹) +
          (∑ j ∈ B, rho q j (n j : ℕ) * zN N j)‖ +
          ‖rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ))‖ := norm_add_le _ _
      _ ≤ ‖(dftCoeff q W 0 - lamW) +
          (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹)‖ +
          ‖∑ j ∈ B, rho q j (n j : ℕ) * zN N j‖ +
          ‖rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ))‖ := by
          linarith [norm_add_le ((dftCoeff q W 0 - lamW) +
            (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹))
            (∑ j ∈ B, rho q j (n j : ℕ) * zN N j)]
      _ ≤ ‖dftCoeff q W 0 - lamW‖ +
          ‖∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹‖ +
          ‖∑ j ∈ B, rho q j (n j : ℕ) * zN N j‖ +
          ‖rho q s₀ (n s₀ : ℕ) * (z₀ N + (K : ℂ) * ((N + 1 : ℕ) : ℂ))‖ := by
          linarith [norm_add_le (dftCoeff q W 0 - lamW)
            (∑ j : Fin d, (rho q j (n j : ℕ) * zN N j)⁻¹)]
      _ ≤ C₀ := by dsimp [C₀]; linarith
  obtain ⟨CremV, hCremV, hboundV⟩ := hdiag_out_bound V lam1
  obtain ⟨CremY, hCremY, hboundY⟩ := hdiag_out_bound Y lam2
  have hoff_all : ∀ (W : (Fin d → ℤ) → ℂ) (lamW : ℂ) (N : ℕ) {n n' : FundDom q}, n ≠ n' →
      (diagLaplacianMatrix q (zN N) + fourierPotentialMatrix q W -
        lamW • (1 : Matrix (FundDom q) (FundDom q) ℂ)) n n' =
      dftCoeff q W (fundDomToInt n - fundDomToInt n') := by
    intro W lamW N n n' hne
    simp [Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, hne]
  have hmeanV : latticeAvg q V - lam1 = c₀ := rfl
  have hmeanY : latticeAvg q Y - lam2 = c₀ := hmean.symm
  obtain ⟨CtotV, _, hasympV⟩ := det_subblock_asymp_bound (hq := hq) hidx V MV MmV cDrop hCremV
    (hdiag_in V lam1 Vm hmeanV hVm_avg) (hoff_in V lam1 Vm hVm_dft) hboundV (hoff_all V lam1)
  obtain ⟨CtotY, _, hasympY⟩ := det_subblock_asymp_bound (hq := hq) hidx Y MY MmY cDrop hCremY
    (hdiag_in Y lam2 Ym hmeanY hYm_avg) (hoff_in Y lam2 Ym hYm_dft) hboundY (hoff_all Y lam2)
  by_cases hOut0 : Out.card = 0
  · have hOut_empty : Out = ∅ := Finset.card_eq_zero.mp hOut0
    have hZB_univ : ZB = Finset.univ := by
      ext n; refine ⟨fun _ ↦ Finset.mem_univ _, fun hn ↦ ?_⟩
      by_contra hnot; exact Finset.notMem_empty n (hOut_empty ▸ Finset.mem_sdiff.mpr ⟨hn, hnot⟩)
    let eZB := fundDomZeroOutsideSubEquiv (hq := hq) hidx
    let eAll : FundDom q ≃ FundDom qm :=
      { toFun := restrictSubFundDom idx
        invFun := fun u ↦ (eZB.symm u).1
        left_inv := fun n ↦ by
          have hnZ : n ∈ ZB := hZB_univ ▸ Finset.mem_univ n
          exact congrArg Subtype.val (eZB.symm_apply_apply ⟨n, hnZ⟩)
        right_inv := fun u ↦ eZB.apply_symm_apply u }
    have hMV0_eq : (MV 0).det = MmV.det := by
      rw [← Matrix.det_reindex_self eAll]
      congr 1; ext u u'
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hsymm_in : eAll.symm u ∈ ZB := by rw [hZB_univ]; exact Finset.mem_univ _
      have hsymm'_in : eAll.symm u' ∈ ZB := by rw [hZB_univ]; exact Finset.mem_univ _
      have hr : restrictSubFundDom idx (eAll.symm u) = u := eAll.apply_symm_apply u
      have hr' : restrictSubFundDom idx (eAll.symm u') = u' := eAll.apply_symm_apply u'
      by_cases huu' : u = u'
      · subst huu'
        simpa [MV, MmV, hr] using hdiag_in V lam1 Vm hmeanV hVm_avg 0 (eAll.symm u) hsymm_in
      · have hne_symm : eAll.symm u ≠ eAll.symm u' := fun h ↦ huu' (eAll.symm.injective h)
        simpa [MV, MmV, hr, hr'] using hoff_in V lam1 Vm hVm_dft 0 hsymm_in hsymm'_in hne_symm
    have hMY0_eq : (MY 0).det = MmY.det := by
      rw [← Matrix.det_reindex_self eAll]
      congr 1; ext u u'
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hsymm_in : eAll.symm u ∈ ZB := by rw [hZB_univ]; exact Finset.mem_univ _
      have hsymm'_in : eAll.symm u' ∈ ZB := by rw [hZB_univ]; exact Finset.mem_univ _
      have hr : restrictSubFundDom idx (eAll.symm u) = u := eAll.apply_symm_apply u
      have hr' : restrictSubFundDom idx (eAll.symm u') = u' := eAll.apply_symm_apply u'
      by_cases huu' : u = u'
      · subst huu'
        simpa [MY, MmY, hr] using hdiag_in Y lam2 Ym hmeanY hYm_avg 0 (eAll.symm u) hsymm_in
      · have hne_symm : eAll.symm u ≠ eAll.symm u' := fun h ↦ huu' (eAll.symm.injective h)
        simpa [MY, MmY, hr, hr'] using hoff_in Y lam2 Ym hYm_dft 0 hsymm_in hsymm'_in hne_symm
    have hdetB_eq : MmV.det = MmY.det := by rw [← hMV0_eq, ← hMY0_eq, hdet_eq 0]
    rw [hdetB_eq, sub_self, norm_zero]; exact hε.le
  · let N : ℕ := Nat.floor ((CtotV + CtotY) / ε) + 1
    have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast (by omega : 0 < N + 1)
    have hN_nonneg : (0 : ℝ) ≤ (N + 1 : ℕ) := hN_pos.le
    have hN_big : CtotV + CtotY < ε * ((N + 1 : ℕ) : ℝ) := by
      have hfl : (CtotV + CtotY) / ε < (Nat.floor ((CtotV + CtotY) / ε) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle : ((Nat.floor ((CtotV + CtotY) / ε) : ℝ) + 1) ≤ ((N + 1 : ℕ) : ℝ) := by
        dsimp [N]; push_cast; linarith
      rw [mul_comm]; exact (div_lt_iff₀ hε).mp (lt_of_lt_of_le hfl hle)
    have hscale : (MmV.det * prodCDrop - MmY.det * prodCDrop) * ((N + 1 : ℕ) : ℂ) ^ Out.card =
        ((MmV.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card - (MV N).det)) +
        ((MY N).det - MmY.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card) := by
      rw [hdet_eq N]; ring
    have hnorm_scale :
        ‖MmV.det * prodCDrop - MmY.det * prodCDrop‖ * ((N + 1 : ℕ) : ℝ) ^ Out.card ≤
          (CtotV + CtotY) * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
      have h1 : ‖(MmV.det * prodCDrop - MmY.det * prodCDrop) * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ =
          ‖MmV.det * prodCDrop - MmY.det * prodCDrop‖ * ((N + 1 : ℕ) : ℝ) ^ Out.card := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [← h1, hscale]
      calc ‖(MmV.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card - (MV N).det) +
            ((MY N).det - MmY.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card)‖
          ≤ ‖MmV.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card - (MV N).det‖ +
            ‖(MY N).det - MmY.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ := norm_add_le _ _
        _ = ‖(MV N).det - MmV.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ +
            ‖(MY N).det - MmY.det * prodCDrop * ((N + 1 : ℕ) : ℂ) ^ Out.card‖ := by
            rw [norm_sub_rev]
        _ ≤ CtotV * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) +
            CtotY * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := add_le_add (hasympV N) (hasympY N)
        _ = (CtotV + CtotY) * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by ring
    have hpow_split : ((N + 1 : ℕ) : ℝ) ^ Out.card =
        ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := by
      rcases hk : Out.card with _ | k
      · exact absurd hk hOut0
      · simp [pow_succ']
    have hpow_pred_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (Out.card - 1) := pow_pos hN_pos _
    rw [hpow_split, ← mul_assoc] at hnorm_scale
    have hmul_le : ‖MmV.det * prodCDrop - MmY.det * prodCDrop‖ * ((N + 1 : ℕ) : ℝ) ≤
        CtotV + CtotY :=
      le_of_mul_le_mul_right hnorm_scale hpow_pred_pos
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul_le hN_big) hN_nonneg).le

/-! ### 3. Partial Lattice-Averaging Transport -/

/-- Partial lattice average of `W : ℤ^d → ℂ` over complement coordinates indexed by `J`
with respect to a coordinate partition `eSplit : (Fin m ⊕ (j : J) × Fin (dimJ j)) ≃ Fin d`. -/
noncomputable def avgOverOther {J : Type*} [Fintype J] [DecidableEq J]
    {dimJ : J → ℕ} {m : ℕ} (q : Fin d → ℕ)
    (eSplit : (Fin m ⊕ (j : J) × Fin (dimJ j)) ≃ Fin d)
    (W : (Fin d → ℤ) → ℂ) (xm : Fin m → ℤ) : ℂ :=
  let qJ : ∀ j : J, Fin (dimJ j) → ℕ := fun j k ↦ q (eSplit (Sum.inr ⟨j, k⟩))
  ((∏ j : J, totalPeriod (qJ j) : ℂ))⁻¹ *
    ∑ α : ∀ j : J, FundDom (qJ j),
      W (fun coord ↦ match eSplit.symm coord with
        | Sum.inl a => xm a
        | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)

lemma avgOverOther_def {J : Type*} [Fintype J] [DecidableEq J]
    {dimJ : J → ℕ} {m : ℕ} (q : Fin d → ℕ)
    (eSplit : (Fin m ⊕ (j : J) × Fin (dimJ j)) ≃ Fin d)
    (W : (Fin d → ℤ) → ℂ) (xm : Fin m → ℤ) :
    avgOverOther q eSplit W xm =
      ((∏ j : J, totalPeriod (fun k ↦ q (eSplit (Sum.inr ⟨j, k⟩))) : ℂ))⁻¹ *
        ∑ α : ∀ j : J, FundDom (fun k ↦ q (eSplit (Sum.inr ⟨j, k⟩))),
          W (fun coord ↦
            Sum.elim xm (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) := by
  unfold avgOverOther; dsimp only
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ congrArg W (funext fun coord ↦ ?_)
  cases eSplit.symm coord <;> rfl

lemma avgOverOther_periodic_and_dft (hq : ∀ j, 0 < q j)
    {J : Type*} [Fintype J] [DecidableEq J] {dimJ : J → ℕ} {m : ℕ} (idx : Fin m → Fin d)
    (eSplit : (Fin m ⊕ (j : J) × Fin (dimJ j)) ≃ Fin d)
    (hSplit : ∀ a : Fin m, eSplit (Sum.inl a) = idx a)
    {W : (Fin d → ℤ) → ℂ} (hW : IsLatticePeriodic q W) :
    let qm : Fin m → ℕ := fun a ↦ q (idx a)
    let avgW := avgOverOther q eSplit W
    IsLatticePeriodic qm (fun x ↦ avgW x - latticeAvg qm avgW) ∧
    latticeAvg qm (fun x ↦ avgW x - latticeAvg qm avgW) = 0 ∧
    ∀ l : FundDom q, (∀ j ∉ Finset.univ.image idx, (l j : ℕ) = 0) → l ≠ zeroFundDom hq →
      dftCoeff q W (fundDomToInt l) =
        dftCoeff qm (fun x ↦ avgW x - latticeAvg qm avgW)
          (fundDomToInt (restrictSubFundDom idx l)) := by
  classical
  dsimp only
  let qm : Fin m → ℕ := fun a ↦ q (idx a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx a)
  let qJ : ∀ j : J, Fin (dimJ j) → ℕ := fun j k ↦ q (eSplit (Sum.inr ⟨j, k⟩))
  let hqJ : ∀ (j : J) (k : Fin (dimJ j)), 0 < qJ j k := fun _ _ ↦ hq _
  let avgW := avgOverOther q eSplit W
  have hper : IsLatticePeriodic qm avgW := by
    rw [isLatticePeriodic_def] at hW ⊢
    intro x a
    dsimp [avgW, avgOverOther]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hvec : (fun coord : Fin d ↦ match eSplit.symm coord with
          | Sum.inl b => (x + (Pi.single a (qm a : ℤ) : Fin m → ℤ)) b
          | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k) =
        (fun coord : Fin d ↦ match eSplit.symm coord with
          | Sum.inl b => x b
          | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k) +
          Pi.single (idx a) (q (idx a) : ℤ) := by
      ext coord
      rw [Pi.add_apply]
      cases hsp : eSplit.symm coord with
      | inl b =>
          have hcoord_eq : coord = idx b := by
            have h := congrArg eSplit hsp
            rw [eSplit.apply_symm_apply, hSplit b] at h
            exact h
          dsimp only
          rw [Pi.add_apply]
          by_cases hba : b = a
          · subst hba
            rw [Pi.single_eq_same, hcoord_eq, Pi.single_eq_same]
          · have hne : coord ≠ idx a := by
              rw [hcoord_eq]; intro heq
              have hinj : (Sum.inl b : Fin m ⊕ (j : J) × Fin (dimJ j)) = Sum.inl a :=
                eSplit.injective (by rw [hSplit b, hSplit a, heq])
              exact hba (Sum.inl.inj hinj)
            rw [Pi.single_eq_of_ne hba, add_zero, Pi.single_eq_of_ne hne, add_zero]
      | inr jk =>
          have hne : coord ≠ idx a := by
            intro heq
            have h1 := congrArg eSplit.symm heq
            rw [hsp, ← hSplit a, eSplit.symm_apply_apply] at h1
            cases h1
          dsimp only
          rw [Pi.single_eq_of_ne hne, add_zero]
    change W (fun coord : Fin d ↦ match eSplit.symm coord with
          | Sum.inl b => (x + (Pi.single a (qm a : ℤ) : Fin m → ℤ)) b
          | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k) =
      W (fun coord : Fin d ↦ match eSplit.symm coord with
          | Sum.inl b => x b
          | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)
    rw [hvec]; exact hW _ (idx a)
  refine ⟨hper.sub_const _, ?_, ?_⟩
  · rw [latticeAvg_sub, latticeAvg_const hqm, sub_self]
  · intro l hlOut hlNe
    have hres_ne : restrictSubFundDom idx l ≠ zeroFundDom hqm := by
      intro h0; apply hlNe; ext j
      simp only [zeroFundDom_apply]
      by_cases hj : j ∈ Finset.univ.image idx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        simpa [restrictSubFundDom_apply, zeroFundDom_apply] using
          congrArg (fun f : FundDom qm ↦ (f a : ℕ)) h0
      · exact hlOut j hj
    rw [dftCoeff_sub_const_eq_of_ne_zero hqm avgW _ hres_ne]
    let eFD_inv : FundDom qm × (∀ j : J, FundDom (qJ j)) → FundDom q := fun p coord ↦
      match hsp : eSplit.symm coord with
      | Sum.inl a => Fin.cast (congrArg q (by
          have h := congrArg eSplit hsp
          rw [eSplit.apply_symm_apply, hSplit a] at h
          exact h.symm)) (p.1 a)
      | Sum.inr ⟨j, k⟩ => Fin.cast (congrArg q (by
          have h := congrArg eSplit hsp
          rw [eSplit.apply_symm_apply] at h
          exact h.symm)) (p.2 j k)
    have heFD_inv_val_inl : ∀ p coord a, eSplit.symm coord = Sum.inl a →
        (eFD_inv p coord : ℕ) = (p.1 a : ℕ) := by
      intro p coord a hsp
      dsimp only [eFD_inv]
      split
      next a' hsp' =>
        have ha' : a' = a := Sum.inl.inj (hsp'.symm.trans hsp)
        subst ha'; exact Fin.val_cast _ _
      next j k hsp' => cases hsp'.symm.trans hsp
    have heFD_inv_val_inr : ∀ p coord j k, eSplit.symm coord = Sum.inr ⟨j, k⟩ →
        (eFD_inv p coord : ℕ) = (p.2 j k : ℕ) := by
      intro p coord j k hsp
      dsimp only [eFD_inv]
      split
      next a' hsp' => cases hsp'.symm.trans hsp
      next j' k' hsp' =>
        have hjk : (⟨j', k'⟩ : (j : J) × Fin (dimJ j)) = ⟨j, k⟩ :=
          Sum.inr.inj (hsp'.symm.trans hsp)
        cases hjk; exact Fin.val_cast _ _
    let eFD : FundDom q ≃ FundDom qm × (∀ j : J, FundDom (qJ j)) :=
      { toFun := fun n ↦ (restrictSubFundDom idx n, fun j k ↦ n (eSplit (Sum.inr ⟨j, k⟩)))
        invFun := eFD_inv
        left_inv := fun n ↦ funext fun coord ↦ Fin.ext <| by
          cases hsp : eSplit.symm coord with
          | inl a =>
              have hcoord : coord = idx a := by
                have h := congrArg eSplit hsp
                rw [eSplit.apply_symm_apply, hSplit a] at h
                exact h
              dsimp only
              rw [heFD_inv_val_inl _ _ a hsp]
              dsimp only
              rw [restrictSubFundDom_apply]
              subst hcoord; rfl
          | inr jk =>
              rcases jk with ⟨j, k⟩
              have hcoord : coord = eSplit (Sum.inr ⟨j, k⟩) := by
                have h := congrArg eSplit hsp
                rw [eSplit.apply_symm_apply] at h
                exact h
              dsimp only
              rw [heFD_inv_val_inr _ _ j k hsp]
              subst hcoord; rfl
        right_inv := fun p ↦ Prod.ext
          (funext fun a ↦ Fin.ext <| by
            have hsymm : eSplit.symm (idx a) = Sum.inl a :=
              eSplit.symm_apply_eq.mpr (hSplit a).symm
            dsimp only
            rw [restrictSubFundDom_apply, heFD_inv_val_inl p (idx a) a hsymm])
          (funext fun j ↦ funext fun k ↦ Fin.ext <| by
            have hsymm : eSplit.symm (eSplit (Sum.inr ⟨j, k⟩)) = Sum.inr ⟨j, k⟩ :=
              eSplit.symm_apply_apply _
            exact heFD_inv_val_inr p (eSplit (Sum.inr ⟨j, k⟩)) j k hsymm) }
    have hQ_eq : (totalPeriod q : ℂ) =
        (totalPeriod qm : ℂ) * ∏ j : J, (totalPeriod (qJ j) : ℂ) := by
      have hcard_eq : Fintype.card (FundDom q) =
          Fintype.card (FundDom qm × (∀ j : J, FundDom (qJ j))) := Fintype.card_congr eFD
      rw [card_fundDom, Fintype.card_prod, card_fundDom, Fintype.card_pi] at hcard_eq
      have hprod : (∏ j : J, Fintype.card (FundDom (qJ j))) = ∏ j : J, totalPeriod (qJ j) :=
        Finset.prod_congr rfl fun j _ ↦ card_fundDom (qJ j)
      rw [hprod] at hcard_eq
      exact_mod_cast hcard_eq
    have hrho_eq : ∀ (nm : FundDom qm) (α : ∀ j : J, FundDom (qJ j)),
        (∏ j : Fin d, rho q j (-(fundDomToInt l j * ((eFD.symm (nm, α) j : ℕ) : ℤ)))) =
        ∏ a : Fin m,
          rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ))) := by
      intro nm α
      have hinj : Function.Injective (fun a : Fin m ↦ eSplit (Sum.inl a)) :=
        fun a₁ a₂ h ↦ Sum.inl.inj (eSplit.injective h)
      have hsub : (Finset.univ : Finset (Fin d)) \ (Finset.univ.image idx) =
          Finset.univ.filter (fun j ↦ j ∉ Finset.univ.image idx) := by
        ext j; simp
      rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image idx))]
      have hOut_one :
          (∏ j ∈ Finset.univ \ Finset.univ.image idx,
            rho q j (-(fundDomToInt l j * ((eFD.symm (nm, α) j : ℕ) : ℤ)))) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hjB : j ∉ Finset.univ.image idx := (Finset.mem_sdiff.mp hj).2
          simp [hlOut j hjB]
      rw [hOut_one, one_mul]
      rw [show (Finset.univ.image idx) = Finset.univ.image (fun a : Fin m ↦ eSplit (Sum.inl a)) by
        ext j; simp [hSplit], Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [hSplit a]
      have hsymm : eSplit.symm (idx a) = Sum.inl a := eSplit.symm_apply_eq.mpr (hSplit a).symm
      have heval : (eFD.symm (nm, α) (idx a) : ℕ) = (nm a : ℕ) :=
        heFD_inv_val_inl (nm, α) (idx a) a hsymm
      rw [heval]
      simp only [qm, fundDomToInt_apply, restrictSubFundDom_apply, rho_def]
    rw [dftCoeff_def, dftCoeff_def]
    simp_rw [avgW, avgOverOther]
    simp only [Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp eFD.symm, Fintype.sum_prod_type]
    have hinner : ∀ nm : FundDom qm,
        (∑ α : ∀ j : J, FundDom (qJ j),
          W (fundDomToInt (eFD.symm (nm, α))) *
            ∏ j : Fin d, rho q j (-(fundDomToInt l j * ((eFD.symm (nm, α) j : ℕ) : ℤ)))) =
        (∑ α : ∀ j : J, FundDom (qJ j),
          W (fun coord ↦ match eSplit.symm coord with
            | Sum.inl a => fundDomToInt nm a
            | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
          ∏ a : Fin m,
            rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ))) := by
      intro nm
      simp_rw [hrho_eq nm, ← Finset.sum_mul]
      refine congrArg (· * _) (Finset.sum_congr rfl fun α _ ↦ congrArg W (funext fun coord ↦ ?_))
      rw [fundDomToInt_apply]
      cases hsp : eSplit.symm coord with
      | inl a =>
          dsimp only [eFD, Equiv.coe_fn_symm_mk]
          rw [heFD_inv_val_inl (nm, α) coord a hsp, fundDomToInt_apply]
      | inr jk =>
          rcases jk with ⟨j, k⟩
          dsimp only [eFD, Equiv.coe_fn_symm_mk]
          rw [heFD_inv_val_inr (nm, α) coord j k hsp, fundDomToInt_apply]
    have hinner' : ∀ nm : FundDom qm,
        (∑ α : ∀ j : J, FundDom (qJ j),
          (totalPeriod q : ℂ)⁻¹ *
            (W (fundDomToInt (eFD.symm (nm, α))) *
              ∏ j : Fin d, rho q j (-(fundDomToInt l j * ((eFD.symm (nm, α) j : ℕ) : ℤ))))) =
        (totalPeriod q : ℂ)⁻¹ *
          ((∑ α : ∀ j : J, FundDom (qJ j),
            W (fun coord ↦ match eSplit.symm coord with
              | Sum.inl a => fundDomToInt nm a
              | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
            ∏ a : Fin m,
              rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ)))) :=
      fun nm ↦ by rw [← Finset.mul_sum, hinner nm]
    simp_rw [hinner']
    have hfactor_inv :
        (∑ nm : FundDom qm, (totalPeriod q : ℂ)⁻¹ *
          ((∑ α : ∀ j : J, FundDom (qJ j),
            W (fun coord ↦ match eSplit.symm coord with
              | Sum.inl a => fundDomToInt nm a
              | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
            ∏ a : Fin m,
              rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ))))) =
        (totalPeriod q : ℂ)⁻¹ *
          ∑ nm : FundDom qm,
            ((∑ α : ∀ j : J, FundDom (qJ j),
              W (fun coord ↦ match eSplit.symm coord with
                | Sum.inl a => fundDomToInt nm a
                | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
              ∏ a : Fin m,
                rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ)))) :=
      (Finset.mul_sum _ _ _).symm
    rw [hfactor_inv, hQ_eq, mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nm _ ↦ ?_
    calc ((totalPeriod qm : ℂ))⁻¹ * (∏ j : J, (totalPeriod (qJ j) : ℂ))⁻¹ *
          ((∑ α : ∀ j : J, FundDom (qJ j),
              W (fun coord ↦ match eSplit.symm coord with
                | Sum.inl a => fundDomToInt nm a
                | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
            ∏ a : Fin m,
              rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ))))
        = ((totalPeriod qm : ℂ))⁻¹ *
            ((∏ j : J, (totalPeriod (qJ j) : ℂ))⁻¹ *
              (∑ α : ∀ j : J, FundDom (qJ j),
                W (fun coord ↦ match eSplit.symm coord with
                  | Sum.inl a => fundDomToInt nm a
                  | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
              ∏ a : Fin m,
                rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ)))) := by
            ring
      _ = ((totalPeriod qm : ℂ))⁻¹ *
            ((∑ α : ∀ j : J, FundDom (qJ j),
              (∏ j : J, (totalPeriod (qJ j) : ℂ))⁻¹ *
                W (fun coord ↦ match eSplit.symm coord with
                  | Sum.inl a => fundDomToInt nm a
                  | Sum.inr ⟨j, k⟩ => fundDomToInt (α j) k)) *
              ∏ a : Fin m,
                rho qm a (-(fundDomToInt (restrictSubFundDom idx l) a * ((nm a : ℕ) : ℤ)))) := by
            rw [Finset.mul_sum]

lemma avg_other_decomp_cancel {J : Type*} [Fintype J] [DecidableEq J]
    {dimJ : J → ℕ} (qJ : ∀ j : J, Fin (dimJ j) → ℕ)
    (hqJ : ∀ (j : J) (k : Fin (dimJ j)), 0 < qJ j k)
    (c0 : ℂ) (f : ∀ j : J, (Fin (dimJ j) → ℤ) → ℂ) :
    ((∏ j : J, totalPeriod (qJ j) : ℂ))⁻¹ *
        ∑ α : ∀ j : J, FundDom (qJ j), (c0 + ∑ j : J, f j (fundDomToInt (α j))) =
      c0 + ∑ j : J,
        ((totalPeriod (qJ j) : ℂ))⁻¹ * ∑ nj : FundDom (qJ j), f j (fundDomToInt nj) := by
  classical
  simp_rw [Finset.sum_add_distrib, mul_add]
  have hQne : (∏ j : J, (totalPeriod (qJ j) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ totalPeriod_ne_zero (hqJ j)
  have hconst : ((∏ j : J, totalPeriod (qJ j) : ℂ))⁻¹ *
      (∑ _ : ∀ j : J, FundDom (qJ j), c0) = c0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    have hcard : (∏ j : J, Fintype.card (FundDom (qJ j))) = ∏ j : J, totalPeriod (qJ j) :=
      Finset.prod_congr rfl fun j _ ↦ card_fundDom (qJ j)
    rw [hcard, nsmul_eq_mul, Nat.cast_prod, ← mul_assoc, inv_mul_cancel₀ hQne, one_mul]
  rw [hconst]; congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let eSplitJ : (∀ i : J, FundDom (qJ i)) ≃
      FundDom (qJ j) × (∀ i : {i : J // i ≠ j}, FundDom (qJ i.1)) :=
    { toFun := fun α ↦ (α j, fun i ↦ α i.1)
      invFun := fun p i ↦ if h : i = j then h ▸ p.1 else p.2 ⟨i, h⟩
      left_inv := fun α ↦ funext fun i ↦ by dsimp; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
  let eEraseJ : {i : J // i ∈ Finset.univ.erase j} ≃ {i : J // i ≠ j} :=
    Equiv.subtypeEquivRight fun i ↦ by simp [Finset.mem_erase]
  rw [← Equiv.sum_comp eSplitJ.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [eSplitJ, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]
  have hcard_rest :
      ((∏ i : {i : J // i ≠ j}, ∏ k : Fin (dimJ i.1), qJ i.1 k : ℕ) : ℂ) =
      ∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ) := by
    rw [Nat.cast_prod, ← Finset.prod_coe_sort (Finset.univ.erase j), ← Equiv.prod_comp eEraseJ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [totalPeriod_def]; rfl
  have hprod_erase_ne : (∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ totalPeriod_ne_zero (hqJ i)
  rw [hcard_rest, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_inv]
  have hmul :
      ((totalPeriod (qJ j) : ℂ))⁻¹ * (∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ))⁻¹ *
        ((∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ)) *
          ∑ nj : FundDom (qJ j), f j (fundDomToInt nj)) =
      ((∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ))⁻¹ *
          ∏ i ∈ Finset.univ.erase j, (totalPeriod (qJ i) : ℂ)) *
        (((totalPeriod (qJ j) : ℂ))⁻¹ * ∑ nj : FundDom (qJ j), f j (fundDomToInt nj)) := by
    ring
  rw [hmul, inv_mul_cancel₀ hprod_erase_ne, one_mul]

end Papers.arxiv_2511_03940
