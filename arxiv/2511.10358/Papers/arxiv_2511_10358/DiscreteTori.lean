module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.DiscreteToriProduct
public import Papers.arxiv_2511_10358.FiniteGraphs
public import Papers.arxiv_2511_10358.LatticesAndDensity

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card

/-!
# Arithmetic Characterization and Optimality on Discrete Tori (`arXiv:2511.10358`, §3.2)

This module completes Section 3.2 of Zhiqiang Wan and Heng Zhang,
*Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`),
building on `DiscreteToriProduct`:

* `torus_oneDim_observable_iff`, `torus_highDensity_unobservable`: `thm:tori`
  (`WZlatex.tex:429-448, 2100-2161`), giving the arithmetic gcd characterization on `T_N^1` and
  positive-density unobservable sets on `T_{N_m}^d` along `N_m = 4(m + 1)`.
* `oddPrimeMin_eq_self`, `primeTorus_productConstruct_unobservable_and_card`,
  `primeTorus_productConstruct_vanishingDensity`: remark following `thm:tori`
  (`WZlatex.tex:2164-2166`), proving that over odd primes `N`, the product construction uses
  `r_j = N / p_min = 1`, yields `|E_prod| = N^d - (N - 1)^d`, and has vanishing density
  `|E_prod| / N^d → 0` as `N → ∞` for `d ≥ 1`.
* `Vr`, `productEigenfunc_mem_Vr`, `support_card_ge_of_mem_Vr`,
  `productEigenfunc_quarter_ne_zero`, `productEigenfunc_max_zeroSet_Vr`: `prop:Vr-optimal`
  (`WZlatex.tex:2169-2198`), proving the Donoho–Stark support lower bound on `V_r` and zero-set
  optimality of `Ψ_r` when `4 ∣ N`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Full 1D arithmetic characterization and high-density non-observability (`thm:tori`) -/

section TorusCharacterization

private lemma eigval_finOne_eq_iff {N : ℕ} [NeZero N] (k₁ k₂ : Fin 1 → ZMod N) :
    torusEigval N 1 k₁ = torusEigval N 1 k₂ ↔ k₂ = k₁ ∨ k₂ = -k₁ := by
  constructor
  · intro h
    rw [torusEigval_def, torusEigval_def, Fin.sum_univ_one, Fin.sum_univ_one] at h
    have hcos : Real.cos (2 * Real.pi * ((k₁ 0).val : ℝ) / N) =
        Real.cos (2 * Real.pi * ((k₂ 0).val : ℝ) / N) := by linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hcos
    · left; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      have hR : ((k₂ 0).val : ℝ) = (m : ℝ) * (N : ℝ) + ((k₁ 0).val : ℝ) := by
        have h1 := congrArg (· * (N : ℝ) / (2 * Real.pi)) hm
        field_simp [hpi, hN0] at h1; linarith
      have hZ : ((k₂ 0).val : ℤ) = m * (N : ℤ) + ((k₁ 0).val : ℤ) := by exact_mod_cast hR
      simpa [ZMod.natCast_self] using congrArg (fun z : ℤ ↦ (z : ZMod N)) hZ
    · right; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
      have hR : ((k₂ 0).val : ℝ) = (m : ℝ) * (N : ℝ) - ((k₁ 0).val : ℝ) := by
        have h1 := congrArg (· * (N : ℝ) / (2 * Real.pi)) hm
        field_simp [hpi, hN0] at h1; linarith
      have hZ : ((k₂ 0).val : ℤ) = m * (N : ℤ) - ((k₁ 0).val : ℤ) := by exact_mod_cast hR
      simpa [ZMod.natCast_self] using congrArg (fun z : ℤ ↦ (z : ZMod N)) hZ
  · rintro (rfl | rfl)
    · rfl
    · exact (torusEigval_neg k₁).symm

private lemma dvd_mul_iff_div_gcd_dvd {N u a : ℕ} [NeZero N] :
    N ∣ u * a ↔ (N / Nat.gcd N u) ∣ a := by
  let g := Nat.gcd N u
  have hgN : g ∣ N := Nat.gcd_dvd_left N u
  have hgu : g ∣ u := Nat.gcd_dvd_right N u
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgN (NeZero.pos N)
  have hcop : Nat.Coprime (N / g) (u / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro h
    have h1 : (N / g) * g ∣ ((u / g) * a) * g := by
      calc (N / g) * g = N := Nat.div_mul_cancel hgN
        _ ∣ u * a := h
        _ = (u / g) * g * a := by rw [Nat.div_mul_cancel hgu]
        _ = ((u / g) * a) * g := by ring
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg_pos h1)
  · intro h
    rw [← Nat.div_mul_cancel hgN, ← Nat.div_mul_cancel hgu]
    calc (N / g) * g ∣ a * g := Nat.mul_dvd_mul_right h g
      _ ∣ (u / g) * (a * g) := dvd_mul_left _ _
      _ = (u / g) * g * a := by ring

private lemma piAddChar_two_mul_eq_one_iff {N : ℕ} [NeZero N] (k₀ z : Fin 1 → ZMod N) :
    ZMod.piAddChar N ((2 : ℕ) • k₀) z = 1 ↔
      (N / Nat.gcd N (2 * (k₀ 0).val) : ℤ) ∣ ((z 0).val : ℤ) := by
  rw [ZMod.piAddChar_apply, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff, dotProduct, Fin.sum_univ_one, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_two]
  have hcast : (2 * k₀ 0) * z 0 = (((2 * (k₀ 0).val) * (z 0).val : ℕ) : ZMod N) := by
    simp only [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff, dvd_mul_iff_div_gcd_dvd]
  exact Int.ofNat_dvd.symm

private lemma zmod_gcd_two_mul_div {N a : ℕ} [NeZero N] :
    N / Nat.gcd N (2 * a) = (N / Nat.gcd N 2) / Nat.gcd (N / Nat.gcd N 2) a := by
  let g₂ := Nat.gcd N 2
  let M := N / g₂
  have hg₂_pos : 0 < g₂ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left N 2) (NeZero.pos N)
  have hM_mul : M * g₂ = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N 2)
  have h2_mul : (2 / g₂) * g₂ = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right N 2)
  have hcop : Nat.Coprime M (2 / g₂) := Nat.coprime_div_gcd_div_gcd hg₂_pos
  have hcop_gcd : Nat.gcd M ((2 / g₂) * a) = Nat.gcd M a := by
    refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)))
    exact (hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have hgcd : Nat.gcd N (2 * a) = g₂ * Nat.gcd M a := by
    calc Nat.gcd N (2 * a)
        = Nat.gcd (g₂ * M) (g₂ * ((2 / g₂) * a)) := by
            rw [mul_comm g₂ M, hM_mul, ← mul_assoc, mul_comm g₂ (2 / g₂), h2_mul]
      _ = g₂ * Nat.gcd M ((2 / g₂) * a) := Nat.gcd_mul_left g₂ M _
      _ = g₂ * Nat.gcd M a := by rw [hcop_gcd]
  conv_lhs => rw [hgcd, ← hM_mul, mul_comm M g₂, Nat.mul_div_mul_left _ _ hg₂_pos]

private lemma zmod_two_mul_eq_zero_iff {N : ℕ} [NeZero N] (k : ZMod N) :
    2 * k = 0 ↔ (N / Nat.gcd N 2) ∣ k.val := by
  have hcast : 2 * k = ((2 * k.val : ℕ) : ZMod N) := by
    simp only [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff, dvd_mul_iff_div_gcd_dvd]

private lemma piAddChar_mul_neg_eq_one {N d : ℕ} [NeZero N] (k x : Fin d → ZMod N) :
    ZMod.piAddChar N k x * ZMod.piAddChar N (-k) x = 1 := by
  have hadd := congrArg (fun χ : AddChar (Fin d → ZMod N) ℂ ↦ χ x)
    (ZMod.piAddChar_add_left N k (-k))
  rw [add_neg_cancel, ZMod.piAddChar_zero_left] at hadd
  simpa [AddChar.add_apply] using hadd.symm

private lemma dft_piAddChar_eq_ite {N d : ℕ} [NeZero N] (k : Fin d → ZMod N)
    (χ : AddChar (Fin d → ZMod N) ℂ) [Decidable (χ = ZMod.piAddChar N k)] :
    AddChar.dft (ZMod.piAddChar N k : (Fin d → ZMod N) → ℂ) χ =
      if χ = ZMod.piAddChar N k then ((N : ℂ) ^ d) else 0 := by
  rw [AddChar.dft_apply]
  have hsum : (∑ x : Fin d → ZMod N, χ (-x) • (ZMod.piAddChar N k x)) =
      ∑ x : Fin d → ZMod N, star (χ x) * (ZMod.piAddChar N k x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [smul_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
  rw [hsum, AddChar.sum_star_mul_eq_ite]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

/-- **1D discrete torus arithmetic observability criterion**: for `N ≥ 3`, a nonempty subset
`E ⊆ ℤ/Nℤ` is observable at every positive time for the free Schrödinger equation on `T_N^1`
if and only if `N / gcd(N, 2)` is coprime to the greatest common divisor of pairwise differences
in `E`. -/
theorem torus_oneDim_observable_iff {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {E : Set (Fin 1 → ZMod N)} (hE : E.Nonempty) :
    ObservableAtAnyTime (torusGraph N 1) (boundedDegree_torusGraph N 1)
        0 bounded_zero_potential E ↔
      Nat.gcd (N / Nat.gcd N 2)
        (by classical exact
          ((E.toFinset ×ˢ E.toFinset).gcd fun p ↦
            (((p.1 0).val : ℤ) - ((p.2 0).val : ℤ)).natAbs)) = 1 := by
  classical
  let M : ℕ := N / Nat.gcd N 2
  let gE : ℕ := (E.toFinset ×ˢ E.toFinset).gcd fun p ↦
    (((p.1 0).val : ℤ) - ((p.2 0).val : ℤ)).natAbs
  have hM_dvd : M ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N 2)
  have hM2 : 2 ≤ M := by
    by_cases h2 : 2 ∣ N
    · have : 4 ≤ N := by obtain ⟨t, rfl⟩ := h2; omega
      simp only [M, Nat.gcd_eq_right h2]; omega
    · have hcop : Nat.Coprime N 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
      simp only [M, hcop.gcd_eq_one, Nat.div_one]; omega
  rw [observableAtAnyTime_iff_no_hidden_eigenfunction]
  constructor
  · intro hno
    by_contra hgcd
    let d := Nat.gcd M gE
    have hne1 : d ≠ 1 := hgcd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M gE) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hdM : d ∣ M := Nat.gcd_dvd_left M gE
    have hdgE : d ∣ gE := Nat.gcd_dvd_right M gE
    obtain ⟨x₀, hx₀⟩ := hE
    let k₀ : Fin 1 → ZMod N := fun _ ↦ ((M / d : ℕ) : ZMod N)
    have hq_pos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdM) hd_pos
    have hq_lt_M : M / d < M := Nat.div_lt_self (by omega) hd2
    have hk0_val : (k₀ 0).val = M / d := by
      have hlt : M / d < N := hq_lt_M.trans_le (Nat.le_of_dvd (NeZero.pos N) hM_dvd)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hk0_ne : k₀ ≠ -k₀ := fun heq ↦ by
      have h0 : k₀ 0 = -k₀ 0 := congr_fun heq 0
      have h2 : 2 * k₀ 0 = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h0
      rw [zmod_two_mul_eq_zero_iff, hk0_val] at h2
      exact Nat.not_dvd_of_pos_of_lt hq_pos hq_lt_M h2
    let b : ℂ := -ZMod.piAddChar N ((2 : ℕ) • k₀) x₀
    let f : lp (fun _ : Fin 1 → ZMod N ↦ ℂ) 2 :=
      torusEigenfuncLp N 1 k₀ + b • torusEigenfuncLp N 1 (-k₀)
    have hf_eig : graphLaplacianCLM (torusGraph N 1) (boundedDegree_torusGraph N 1) f =
        (torusEigval N 1 k₀ : ℂ) • f := by
      simp only [f, map_add, map_smul, graphLaplacianCLM_torusEigenfuncLp hN, torusEigval_neg,
        smul_add]
      rw [smul_comm b]
    have hf_obs : obsProj E f = 0 := by
      rw [obsProj_eq_zero_iff]
      intro x hx
      have hd_sub : (d : ℤ) ∣ ((x 0).val : ℤ) - ((x₀ 0).val : ℤ) := by
        have hp : (x, x₀) ∈ E.toFinset ×ˢ E.toFinset :=
          Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hx₀⟩
        exact Int.natCast_dvd.mpr (hdgE.trans (Finset.gcd_dvd hp))
      have hchar_eq : ZMod.piAddChar N ((2 : ℕ) • k₀) x =
          ZMod.piAddChar N ((2 : ℕ) • k₀) x₀ := by
        have hdiff : ZMod.piAddChar N ((2 : ℕ) • k₀) (x - x₀) = 1 := by
          rw [ZMod.piAddChar_apply, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
            ZMod.injective_stdAddChar.eq_iff, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
            nsmul_eq_mul, Nat.cast_two, Pi.sub_apply]
          have hprod_cast : ((2 : ZMod N) * k₀ 0) * (x 0 - x₀ 0) =
              ((2 * ((M / d : ℕ) : ℤ) * (((x 0).val : ℤ) - ((x₀ 0).val : ℤ)) : ℤ) : ZMod N) := by
            simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, ← hk0_val,
              ZMod.natCast_zmod_val]
          rw [hprod_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
          obtain ⟨t, ht⟩ := hd_sub
          obtain ⟨q₂, hq₂⟩ := Nat.gcd_dvd_right N 2
          have hN_mul : (N : ℤ) = (Nat.gcd N 2 : ℤ) * ((M / d : ℕ) : ℤ) * (d : ℤ) := by
            exact_mod_cast (by
              rw [mul_assoc, Nat.div_mul_cancel hdM, mul_comm,
                Nat.div_mul_cancel (Nat.gcd_dvd_left N 2)] :
              N = Nat.gcd N 2 * (M / d) * d)
          have h2_eq : (2 : ℤ) = (Nat.gcd N 2 : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq₂
          refine ⟨(q₂ : ℤ) * t, ?_⟩
          calc 2 * ((M / d : ℕ) : ℤ) * (((x 0).val : ℤ) - ((x₀ 0).val : ℤ))
              = ((Nat.gcd N 2 : ℤ) * (q₂ : ℤ)) * ((M / d : ℕ) : ℤ) * ((d : ℤ) * t) := by
                  rw [← h2_eq, ht]
            _ = (N : ℤ) * ((q₂ : ℤ) * t) := by rw [hN_mul]; ring
        have hadd := (ZMod.piAddChar N ((2 : ℕ) • k₀)).map_add_eq_mul (x - x₀) x₀
        rwa [sub_add_cancel, hdiff, one_mul] at hadd
      have hmul : ZMod.piAddChar N k₀ x * f x = 0 := by
        have hfx : f x = ZMod.piAddChar N k₀ x + b * ZMod.piAddChar N (-k₀) x := by
          simp only [f, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            torusEigenfuncLp_apply]
        have h2p : ZMod.piAddChar N k₀ x * ZMod.piAddChar N k₀ x =
            ZMod.piAddChar N ((2 : ℕ) • k₀) x := by
          rw [two_smul, ZMod.piAddChar_add_left, AddChar.add_apply]
        rw [hfx, mul_add, h2p, mul_left_comm, piAddChar_mul_neg_eq_one, mul_one, hchar_eq]
        dsimp [b]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (piAddChar_ne_zero k₀ x)
    have hf0 := hno (torusEigval N 1 k₀) f hf_eig hf_obs
    have hdft0 : ZMod.piDFT (⇑f) k₀ = 0 := by
      have : (⇑f : (Fin 1 → ZMod N) → ℂ) = 0 := by ext x; rw [hf0]; rfl
      rw [this, ZMod.piDFT_zero]; rfl
    have hdft_val : ZMod.piDFT (⇑f) k₀ = (N : ℂ) ^ 1 := by
      have hfun : (⇑f : (Fin 1 → ZMod N) → ℂ) =
          (ZMod.piAddChar N k₀ : (Fin 1 → ZMod N) → ℂ) +
            b • (ZMod.piAddChar N (-k₀) : (Fin 1 → ZMod N) → ℂ) := by
        ext x
        simp only [f, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          torusEigenfuncLp_apply]
      rw [ZMod.piDFT_def, hfun, AddChar.dft_add, AddChar.dft_smul]
      dsimp only
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dft_piAddChar_eq_ite, dft_piAddChar_eq_ite,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (ZMod.piAddChar_injective N h) hk0_ne),
        mul_zero, add_zero]
    rw [hdft_val] at hdft0
    exact pow_ne_zero 1 (Nat.cast_ne_zero.mpr (NeZero.ne N)) hdft0
  · intro hgcd lam f heig hobs
    rw [obsProj_eq_zero_iff] at hobs
    by_contra hf0
    let c : (Fin 1 → ZMod N) → ℂ := fun k ↦ ((N : ℂ) ^ 1)⁻¹ * ZMod.piDFT (⇑f) k
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 1 → ZMod N, c k₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hf0; ext x
      change f x = 0
      rw [torus_fourier_expansion (⇑f) x]
      exact Finset.sum_eq_zero fun k _ ↦ by dsimp [c] at hall; rw [hall k, zero_mul]
    have hclap : ∀ x : Fin 1 → ZMod N,
        graphLaplacianFun (torusGraph N 1) (⇑f) x = (lam : ℂ) * f x := fun x ↦ by
      have hx := congrArg (fun g : lp (fun _ : Fin 1 → ZMod N ↦ ℂ) 2 ↦ g x) heig
      rwa [graphLaplacianCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    have hlam : torusEigval N 1 k₀ = lam := torus_fourier_coeff_eigval hN hclap k₀ hk₀
    have hsupp : ∀ k : Fin 1 → ZMod N, c k ≠ 0 → k = k₀ ∨ k = -k₀ := fun k hk ↦
      (eigval_finOne_eq_iff k₀ k).mp (hlam.trans (torus_fourier_coeff_eigval hN hclap k hk).symm)
    by_cases hk_eq : k₀ = -k₀
    · obtain ⟨x₀, hx₀⟩ := hE
      have hf_eq : f x₀ = c k₀ * ZMod.piAddChar N k₀ x₀ := by
        rw [torus_fourier_expansion (⇑f) x₀, Finset.sum_eq_single k₀]
        · intro k _ hk_ne
          by_contra hnz
          rcases hsupp k (fun hc0 ↦ hnz (by dsimp [c] at hc0; rw [hc0, zero_mul])) with rfl | rfl
          · exact hk_ne rfl
          · exact hk_ne hk_eq.symm
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hobs x₀ hx₀] at hf_eq
      exact hk₀ ((mul_eq_zero.mp hf_eq.symm).resolve_right (piAddChar_ne_zero k₀ x₀))
    · have hf_eq : ∀ x : Fin 1 → ZMod N,
          f x = c k₀ * ZMod.piAddChar N k₀ x + c (-k₀) * ZMod.piAddChar N (-k₀) x := fun x ↦ by
        rw [torus_fourier_expansion (⇑f) x, ← Finset.sum_subset (Finset.subset_univ {k₀, -k₀}),
          Finset.sum_pair hk_eq]
        intro k _ hk_not
        have hnz : c k = 0 := by
          by_contra hck
          rcases hsupp k hck with rfl | rfl <;> simp at hk_not
        rw [show ((N : ℂ) ^ 1)⁻¹ * ZMod.piDFT (⇑f) k = c k from rfl, hnz, zero_mul]
      have hvan : ∀ x ∈ E, c k₀ * ZMod.piAddChar N ((2 : ℕ) • k₀) x + c (-k₀) = 0 := by
        intro x hx
        have hfx0 : ZMod.piAddChar N k₀ x * f x = 0 := by rw [hobs x hx, mul_zero]
        have h2p : ZMod.piAddChar N k₀ x * (c k₀ * ZMod.piAddChar N k₀ x) =
            c k₀ * ZMod.piAddChar N ((2 : ℕ) • k₀) x := by
          rw [mul_left_comm, two_smul, ZMod.piAddChar_add_left, AddChar.add_apply]
        have hinvp : ZMod.piAddChar N k₀ x * (c (-k₀) * ZMod.piAddChar N (-k₀) x) = c (-k₀) := by
          rw [mul_left_comm, piAddChar_mul_neg_eq_one, mul_one]
        rwa [hf_eq x, mul_add, h2p, hinvp] at hfx0
      let u := 2 * (k₀ 0).val
      let d := N / Nat.gcd N u
      have hd_dvd_M : d ∣ M := by
        dsimp [d, u, M]; rw [zmod_gcd_two_mul_div]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have hd_gt1 : 1 < d := by
        have h2k0 : 2 * k₀ 0 ≠ 0 := fun h0 ↦ hk_eq (by
          ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
          exact eq_neg_of_add_eq_zero_left (by linear_combination h0))
        have hndvd : ¬ N ∣ u := fun h ↦ h2k0 (by
          have hcast : 2 * k₀ 0 = ((u : ℕ) : ZMod N) := by
            simp only [u, Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
          rwa [hcast, ZMod.natCast_eq_zero_iff])
        have hlt : Nat.gcd N u < N :=
          lt_of_le_of_ne (Nat.gcd_le_left _ (NeZero.pos N)) fun h ↦
            hndvd (h ▸ Nat.gcd_dvd_right N u)
        have hd_mul : d * Nat.gcd N u = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N u)
        nlinarith
      have hd_dvd_gE : d ∣ gE := by
        dsimp [gE]; rw [Finset.dvd_gcd_iff]
        rintro ⟨x, y⟩ hp
        rw [Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp
        have heq_char : ZMod.piAddChar N ((2 : ℕ) • k₀) x = ZMod.piAddChar N ((2 : ℕ) • k₀) y :=
          mul_left_cancel₀ hk₀ (by linear_combination hvan x hp.1 - hvan y hp.2)
        have hdiff_one : ZMod.piAddChar N ((2 : ℕ) • k₀) (x - y) = 1 := by
          have hmul := (ZMod.piAddChar N ((2 : ℕ) • k₀)).map_add_eq_mul (x - y) y
          rw [sub_add_cancel, heq_char] at hmul
          exact mul_right_cancel₀ (piAddChar_ne_zero ((2 : ℕ) • k₀) y) (by simpa using hmul.symm)
        rw [piAddChar_two_mul_eq_one_iff] at hdiff_one
        have hzval :
            (((x - y) 0).val : ℤ) ≡ ((x 0).val : ℤ) - ((y 0).val : ℤ) [ZMOD (N : ℤ)] := by
          rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [Pi.sub_apply]
        have hdN : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd.mpr (hd_dvd_M.trans hM_dvd)
        exact Int.natCast_dvd.mp (by
          have := dvd_add (hdN.trans hzval.dvd) hdiff_one
          simpa using this)
      have hd1 : d = 1 := Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hd_dvd_M hd_dvd_gE)
      omega

/-- **High-density unobservable sets on `T_N^d`**: for every `d ≥ 1`, there exist a constant
`c > 0` and a sequence `N_seq m → ∞` with `N_seq m ≥ 3` such that each discrete torus
`T_{N_seq m}^d` admits a subset `E` of size `|E| ≥ c N_seq m ^ d` that is not observable at any
positive time for the free Schrödinger equation. -/
theorem torus_highDensity_unobservable {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N_seq : ℕ → ℕ, Tendsto N_seq atTop atTop ∧
      ∀ m : ℕ, 3 ≤ N_seq m ∧ ∀ [NeZero (N_seq m)],
        ∃ E : Set (Fin d → ZMod (N_seq m)),
          c * ((N_seq m : ℝ) ^ d) ≤ (E.ncard : ℝ) ∧
            ¬ ObservableAtAnyTime (torusGraph (N_seq m) d)
                (boundedDegree_torusGraph (N_seq m) d)
                0 bounded_zero_potential E := by
  let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ d
  have hc : 0 < c := by
    have hpow : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hd
    dsimp [c]; linarith [show (2 : ℝ)⁻¹ ^ 1 < 1 by norm_num]
  refine ⟨c, hc, fun m ↦ 4 * (m + 1), ?_, fun m ↦ ⟨by dsimp only; omega, ?_⟩⟩
  · rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  · intro _
    let N : ℕ := 4 * (m + 1)
    have hN3 : 3 ≤ N := by omega
    have h4 : 4 ∣ N := ⟨m + 1, rfl⟩
    let r₀ : Fin d → ZMod N :=
      fun _ ↦ if 4 ∣ N then ((N / 4 : ℕ) : ZMod N) else ((N / oddPrimeMin N : ℕ) : ZMod N)
    obtain ⟨hunobs, hcard⟩ := productConstruct_unobservable_and_card (d := d) hN3
    have hr0_eq : r₀ = fun _ ↦ ((N / 4 : ℕ) : ZMod N) := funext fun _ ↦ by simp [r₀, h4]
    have hcard_eq : (E_prod N d r₀).ncard = N ^ d - (N / 2) ^ d := by
      rw [hr0_eq]
      simpa [h4] using hcard
    refine ⟨E_prod N d r₀, ?_, hunobs⟩
    have hle : (N / 2) ^ d ≤ N ^ d := Nat.pow_le_pow_left (Nat.div_le_self N 2) d
    have hcardR : ((E_prod N d r₀).ncard : ℝ) = (N : ℝ) ^ d - ((N / 2 : ℕ) : ℝ) ^ d := by
      rw [hcard_eq, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    have hhalf : ((N / 2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ * (N : ℝ) := by
      have hmul : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel ((by norm_num : 2 ∣ 4).trans h4)
      linarith
    rw [hcardR, hhalf, mul_pow]
    dsimp [c]; linarith

/-- For any odd prime `N`, the smallest odd prime divisor `oddPrimeMin N` equals `N`. -/
theorem oddPrimeMin_eq_self {N : ℕ} (hprime : Nat.Prime N) (hN : 3 ≤ N) :
    oddPrimeMin N = N := by
  have h4 : ¬ 4 ∣ N := fun h ↦ by
    have h2 : 2 ∣ N := (by norm_num : 2 ∣ 4).trans h
    rcases hprime.eq_one_or_self_of_dvd 2 h2 with h1 | hself <;> omega
  obtain ⟨hp, _, hpN⟩ := oddPrimeMin_spec hN h4
  exact (hprime.eq_one_or_self_of_dvd (oddPrimeMin N) hpN).resolve_left hp.ne_one

/-- For any odd prime `N`, the product construction chooses frequency `r_j = N / p_min = 1`, giving
an unobservable subset `E_prod N d (fun _ ↦ 1)` on `T_N^d` of cardinality `N^d - (N - 1)^d`. -/
theorem primeTorus_productConstruct_unobservable_and_card {N d : ℕ} [NeZero N]
    (hprime : Nat.Prime N) (hN : 3 ≤ N) :
    ¬ ObservableAtAnyTime (torusGraph N d) (boundedDegree_torusGraph N d)
        0 bounded_zero_potential (E_prod N d (fun _ ↦ 1)) ∧
      (E_prod N d (fun _ ↦ 1)).ncard = N ^ d - (N - 1) ^ d := by
  have h4 : ¬ 4 ∣ N := fun h ↦ by
    have h2 : 2 ∣ N := (by norm_num : 2 ∣ 4).trans h
    rcases hprime.eq_one_or_self_of_dvd 2 h2 with h1 | hself <;> omega
  have hp_eq : oddPrimeMin N = N := oddPrimeMin_eq_self hprime hN
  have hdiv : N / oddPrimeMin N = 1 := by rw [hp_eq, Nat.div_self (by omega)]
  obtain ⟨hunobs, hcard⟩ := productConstruct_unobservable_and_card (N := N) (d := d) hN
  have hr0 : (fun _ : Fin d ↦ if 4 ∣ N then ((N / 4 : ℕ) : ZMod N)
      else ((N / oddPrimeMin N : ℕ) : ZMod N)) = (fun _ ↦ (1 : ZMod N)) :=
    funext fun _ ↦ by simp [h4, hdiv]
  rw [hr0] at hunobs hcard
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4, hdiv] at hcard
  exact ⟨hunobs, hcard⟩

/-- Over any sequence of odd primes `p m → ∞`, the product unobservable sets
`E_prod (p m) d (fun _ ↦ 1)` have vanishing density `|E_prod| / (p m)^d → 0`. -/
theorem primeTorus_productConstruct_vanishingDensity {d : ℕ} {p : ℕ → ℕ}
    (hp_tend : Tendsto p atTop atTop) (hp : ∀ m : ℕ, Nat.Prime (p m) ∧ 3 ≤ p m)
    [∀ m : ℕ, NeZero (p m)] :
    Tendsto (fun m : ℕ ↦ ((E_prod (p m) d (fun _ ↦ 1)).ncard : ℝ) / ((p m : ℝ) ^ d))
      atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ ((E_prod (p m) d (fun _ ↦ 1)).ncard : ℝ) / ((p m : ℝ) ^ d)) =
      (fun m : ℕ ↦ (1 : ℝ) - (1 - ((p m : ℝ))⁻¹) ^ d) := by
    ext m
    obtain ⟨hpm, hm3⟩ := hp m
    rw [(primeTorus_productConstruct_unobservable_and_card (d := d) hpm hm3).2]
    have hle : (p m - 1) ^ d ≤ p m ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) d
    have hpm1 : 1 ≤ p m := by omega
    have hpm0 : (p m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hpm1, Nat.cast_one]
    have h1 : (p m : ℝ) - 1 = (p m : ℝ) * (1 - (p m : ℝ)⁻¹) := by field_simp [hpm0]
    rw [h1, mul_pow]
    field_simp [hpm0]
  rw [heq]
  have hinv : Tendsto (fun m : ℕ ↦ ((p m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_tend)
  have hbase : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((p m : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hpow : Tendsto (fun m : ℕ ↦ ((1 : ℝ) - ((p m : ℝ))⁻¹) ^ d) atTop (𝓝 1) := by
    simpa using hbase.pow d
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow

end TorusCharacterization

/-! ### 2. Uncertainty bound and optimality in `V_r` (`prop:Vr-optimal`) -/

section VrOptimal

/-- Frequency subspace `V_r = span { φ_{s ∘ r} : s ∈ {±1}^d }` on `T_N^d`. -/
@[expose]
def Vr (N d : ℕ) [NeZero N] (r : Fin d → ZMod N) : Submodule ℂ ((Fin d → ZMod N) → ℂ) :=
  Submodule.span ℂ
    (Set.range fun s : Fin d → Bool ↦
      (ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) : (Fin d → ZMod N) → ℂ))

/-- Every product eigenfunction `productEigenfunc N d r` lies in the frequency subspace
`Vr N d r`. -/
theorem productEigenfunc_mem_Vr {N d : ℕ} [NeZero N] (r : Fin d → ZMod N) :
    productEigenfunc N d r ∈ Vr N d r := by
  have hfun : productEigenfunc N d r =
      ∑ s : Fin d → Bool,
        (∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) •
          (ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) : (Fin d → ZMod N) → ℂ) := by
    ext x
    rw [Finset.sum_apply, productEigenfunc_eq_sum_piAddChar]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- **Donoho–Stark support lower bound in `V_r`**: every nonzero function `ψ ∈ Vr N d r` on
`T_N^d` has support of size at least `N^d / 2^d`. -/
theorem support_card_ge_of_mem_Vr {N d : ℕ} [NeZero N] {r : Fin d → ZMod N}
    {ψ : (Fin d → ZMod N) → ℂ} (hψ0 : ψ ≠ 0) (hψ : ψ ∈ Vr N d r) :
    ((N : ℝ) ^ d) / (2 : ℝ) ^ d ≤ ((Function.support ψ).ncard : ℝ) := by
  classical
  let g : (Fin d → Bool) → AddChar (Fin d → ZMod N) ℂ :=
    fun s ↦ ZMod.piAddChar N (fun j ↦ if s j then r j else -r j)
  let S : Set (AddChar (Fin d → ZMod N) ℂ) := Set.range g
  let M_sub : Submodule ℂ ((Fin d → ZMod N) → ℂ) :=
    { carrier := {f | Function.support (AddChar.dft f) ⊆ S}
      add_mem' := fun {f h_g} hf hg χ hχ ↦ by
        rw [Function.mem_support, AddChar.dft_add, Pi.add_apply] at hχ
        by_contra hnot
        have hf0 : AddChar.dft f χ = 0 := by by_contra hfnz; exact hnot (hf hfnz)
        have hg0 : AddChar.dft h_g χ = 0 := by by_contra hgnz; exact hnot (hg hgnz)
        exact hχ (by rw [hf0, hg0, add_zero])
      zero_mem' := by simp
      smul_mem' := fun c {f} hf χ hχ ↦ by
        rw [Function.mem_support, AddChar.dft_smul, Pi.smul_apply] at hχ
        exact hf fun hf0 ↦ hχ (by rw [hf0, smul_zero]) }
  have hVr_sub : Vr N d r ≤ M_sub := by
    rw [Vr, Submodule.span_le]
    rintro _ ⟨s, rfl⟩ χ hχ
    change χ ∈ Function.support (AddChar.dft _) at hχ
    rw [Function.mem_support, dft_piAddChar_eq_ite] at hχ
    split_ifs at hχ with heq
    · exact ⟨s, heq.symm⟩
    · exact absurd rfl hχ
  have hS_fin : S = (Finset.univ.image g : Set (AddChar (Fin d → ZMod N) ℂ)) := by
    ext χ; simp [S]
  have hdft_le : (Function.support (AddChar.dft ψ)).ncard ≤ 2 ^ d := by
    calc (Function.support (AddChar.dft ψ)).ncard
        ≤ S.ncard := Set.ncard_le_ncard (hVr_sub hψ)
      _ = (Finset.univ.image g).card := by rw [hS_fin, Set.ncard_coe_finset]
      _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
      _ = 2 ^ d := by simp
  have hds := (AddChar.donoho_stark (G := Fin d → ZMod N) hψ0).1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hds
  have hreal : (N : ℝ) ^ d ≤ ((Function.support ψ).ncard : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast hds.trans (Nat.mul_le_mul_left _ hdft_le)
  exact (div_le_iff₀ (by positivity)).mpr hreal

/-- When `4 ∣ N`, the quarter-frequency product eigenfunction `productEigenfunc N d (N/4)` is
nonzero. -/
theorem productEigenfunc_quarter_ne_zero {N d : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    productEigenfunc N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N)) ≠ 0 := by
  intro h0
  have heval : productEigenfunc N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N)) (fun _ ↦ 1) = 0 := by
    rw [h0]; rfl
  rw [productEigenfunc_apply] at heval
  have h1 : ∀ j : Fin d,
      (Real.sin (2 * Real.pi * ((((N / 4 : ℕ) : ZMod N) * 1).val : ℝ) / N) : ℂ) = 1 :=
    fun _ ↦ by
      rw [mul_one]
      have harg : 2 * Real.pi * ((((N / 4 : ℕ) : ZMod N).val : ℝ)) / N = Real.pi / 2 := by
        have h := zmod_div_angle_eq (N := N) (by norm_num) h4 1
        simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at h
        linarith
      rw [harg, Real.sin_pi_div_two, Complex.ofReal_one]
  have hprod :
      (∏ j : Fin d,
        (Real.sin (2 * Real.pi * ((((N / 4 : ℕ) : ZMod N) * 1).val : ℝ) / N) : ℂ)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ h1 j
  rw [hprod] at heval
  exact one_ne_zero heval

/-- **Zero-set optimality of `Ψ_r` in `V_r` when `4 ∣ N`**: for `r_j = N/4`, the product
eigenfunction `productEigenfunc N d r` achieves the maximum zero-set cardinality among all nonzero
functions in `Vr N d r`. -/
theorem productEigenfunc_max_zeroSet_Vr {N d : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {ψ : (Fin d → ZMod N) → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : ψ ∈ Vr N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N))) :
    {x | ψ x = 0}.ncard ≤
      {x | productEigenfunc N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N)) x = 0}.ncard := by
  have h2N : 2 ∣ N := (by norm_num : 2 ∣ 4).trans h4
  have hsupp_psi : (N / 2) ^ d ≤ (Function.support ψ).ncard := by
    have hR := support_card_ge_of_mem_Vr hψ0 hψ
    have hhalf : ((N / 2 : ℕ) : ℝ) ^ d = ((N : ℝ) ^ d) / (2 : ℝ) ^ d := by
      have hmul : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel h2N
      rw [← hmul, mul_pow]; field_simp
    rw [← hhalf] at hR
    exact_mod_cast hR
  have hzero_psi : {x | ψ x = 0}.ncard = N ^ d - (Function.support ψ).ncard := by
    have hcompl : {x | ψ x = 0} = (Function.support ψ)ᶜ := by ext x; simp
    have hadd := Set.ncard_add_ncard_compl (Function.support ψ)
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hadd
    rw [hcompl]; omega
  have hzero_prod :
      {x | productEigenfunc N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N)) x = 0} =
        E_prod N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N)) := by
    ext x
    rw [Set.mem_ofPred_eq, productEigenfunc_apply, Finset.prod_eq_zero_iff, E_prod_def]
    simp only [Finset.mem_univ, true_and, Complex.ofReal_eq_zero, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact exists_congr fun j ↦ by rw [← sin_zmod_mul_eq_sin_nat]
  have hcard_prod :
      (E_prod N d (fun _ ↦ ((N / 4 : ℕ) : ZMod N))).ncard = N ^ d - (N / 2) ^ d := by
    rw [ncard_E_prod_const ((N / 4 : ℕ) : ZMod N) {a : ZMod N | 2 ∣ a.val}
        (fun a ↦ zmod_sin_quarter_zero_iff_even h4 a),
      ncard_zmod_dvd (by norm_num) h2N, show N - N / 2 = N / 2 by omega]
  rw [hzero_psi, hzero_prod, hcard_prod]
  exact Nat.sub_le_sub_left hsupp_psi (N ^ d)

end VrOptimal

end Papers.arxiv_2511_10358

end
