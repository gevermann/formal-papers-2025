module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov, "Multidimensional moment
   problem and diagonal Schur algorithm", arXiv:2501.05853, https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05853.OneDimFullStieltjes

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Inverse Spectral / Atom Realization for 1D Stieltjes S-Fractions

Given any positive scalar atom sequences `mConst lConst : ℕ → ℝ` (`0 < mConst j ∧ 0 < lConst j`
for `j ≥ 1`), this module constructs a positive-definite Stieltjes moment sequence
`inverseMomentSeq mConst lConst : ℕ → ℝ` (`IsPosDefStieltjesSeq`) whose 1D S-fraction atoms match
`mConst` and `lConst` at every index `j ≥ 1`. This underpins counterexamples separating Hamburger
and Stieltjes indeterminacy and non-uniqueness in the full multidimensional problem.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `inverseMomentSeq`: reconstructed 1D Stieltjes moment sequence from positive atoms `(m_j, l_j)`.
* `hasInvPowerAsymptotic_inverseMomentSeq`: each even S-fraction convergent `Q_{2N}/P_{2N}`
  realizes `inverseMomentSeq` up to order `2 * N - 1`.
* `isPosDefStieltjesSeq_inverseMomentSeq`: `IsPosDefStieltjesSeq (inverseMomentSeq mConst lConst)`.
* `posDefAtom_inverseMomentSeq`: `posDefAtomM s j = mConst j` and `posDefAtomL s j = lConst j`
  for all `j ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal NNReal OnePoint

/-! ### 1. Laurent Expansion of Proper Rational Functions `Q / P` -/

section RationalExpansion

private noncomputable def polyRevCoeff (P : ℝ[X]) (d k : ℕ) : ℝ :=
  if k ≤ d then P.coeff (d - k) else 0

private noncomputable def rationalLaurentCoeff (P Q : ℝ[X]) (m : ℕ) : ℝ :=
  let d := P.natDegree
  let qInv := cauchyInv (polyRevCoeff P d)
  ∑ r ∈ Finset.range (m + 1), (if r < d then Q.coeff (d - 1 - r) else 0) * qInv (m - r)

private lemma aeval_poly_eq_pow_mul_invSum {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) {w : ℂ}
    (hw : w ≠ 0) :
    Polynomial.aeval w P =
      w ^ d * ∑ k ∈ Finset.range (d + 1), (polyRevCoeff P d k : ℂ) / w ^ k := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum,
    ← Finset.sum_range_reflect (fun k ↦ w ^ d * ((polyRevCoeff P d k : ℂ) / w ^ k)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrev : polyRevCoeff P d (d - k) = P.coeff k := by
    simp [polyRevCoeff, show d - k ≤ d by omega, show d - (d - k) = k by omega]
  rw [Algebra.smul_def, Complex.coe_algebraMap, Nat.add_sub_cancel, hrev, mul_div_assoc',
    eq_div_iff (pow_ne_zero _ hw), mul_assoc, ← pow_add, show k + (d - k) = d by omega, mul_comm]

private lemma inv_sum_isBigO_one {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (c : ℕ → ℝ) (K : ℕ) :
    (fun x ↦ ∑ r ∈ Finset.range K, (c r : ℂ) / w x ^ r) =O[ℱ] (fun _ : α ↦ (1 : ℂ)) := by
  refine IsBigO.of_bound (∑ r ∈ Finset.range K, |c r|) ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx1
  rw [norm_one, mul_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hx1)

private lemma poly_aeval_eventually_ne_zero {ℱ : Filter ℂ}
    (hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop) {P : ℝ[X]} (hP : P ≠ 0) :
    ∀ᶠ z in ℱ, Polynomial.aeval z P ≠ 0 := by
  let d := P.natDegree
  have hlc : (P.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hrest : (fun z : ℂ ↦ ∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k) =o[ℱ]
      (fun z ↦ z ^ d) := by
    rcases d with _ | d'
    · simpa using (isLittleO_const_left.mpr (Or.inl rfl) :
        (fun _ : ℂ ↦ (0 : ℂ)) =o[ℱ] (fun z ↦ z ^ 0))
    · refine IsLittleO.fun_sum fun k hk ↦ ?_
      have hklt : k < d' + 1 := Finset.mem_range.mp hk
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ((|P.coeff k| + 1) / ε)))]
        with z hz
      have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have hzb : (|P.coeff k| + 1) / ε ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      have h1 : |P.coeff k| ≤ ε * ‖z‖ := by have := (div_le_iff₀ hε).mp hzb; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
      calc
        |P.coeff k| * ‖z‖ ^ k ≤ (ε * ‖z‖) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
        _ = ε * ‖z‖ ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ ε * ‖z‖ ^ (d' + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hklt) hε.le
  filter_upwards [hrest.bound (half_pos (norm_pos_iff.mpr hlc)),
    hw.eventually (eventually_ge_atTop (1 : ℝ))] with z hzr hz1 h0
  have hsplit : Polynomial.aeval z P =
      (P.leadingCoeff : ℂ) * z ^ d + ∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
  have hlead : (P.leadingCoeff : ℂ) * z ^ d =
      -(∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k) :=
    eq_neg_of_add_eq_zero_left (hsplit.symm.trans h0)
  have hnorm : ‖(P.leadingCoeff : ℂ)‖ * ‖z‖ ^ d =
      ‖∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k‖ := by
    rw [← norm_pow, ← norm_mul, hlead, norm_neg]
  have hzr' : ‖∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k‖ ≤
      (‖(P.leadingCoeff : ℂ)‖ / 2) * ‖z‖ ^ d := by simpa [norm_pow] using hzr
  have hpow : 0 < ‖z‖ ^ d := pow_pos (by linarith) d
  have hlc_pos : 0 < ‖(P.leadingCoeff : ℂ)‖ := norm_pos_iff.mpr hlc
  nlinarith

private lemma hasInvPowerAsymptotic_aeval_div {P Q : ℝ[X]} (hP1 : 1 ≤ P.natDegree)
    (hQP : Q.natDegree < P.natDegree) (M : ℕ) :
    HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id
      (fun m ↦ -rationalLaurentCoeff P Q m) M
      (fun w ↦ Polynomial.aeval w Q / Polynomial.aeval w P) := by
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
  set d := P.natDegree
  have hPne : P ≠ 0 := fun h0 ↦ by simp [d, h0] at hP1
  have ht0 : polyRevCoeff P d 0 ≠ 0 := by
    simpa [polyRevCoeff, d, Polynomial.coeff_natDegree] using
      Polynomial.leadingCoeff_ne_zero.mpr hPne
  let qInv := cauchyInv (polyRevCoeff P d)
  let t := polyRevCoeff P d
  let qCoeff : ℕ → ℝ := fun r ↦ if r < d then Q.coeff (d - 1 - r) else 0
  let c : ℕ → ℝ := fun m ↦ -rationalLaurentCoeff P Q m
  let K : ℕ := max d M
  let A : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (K + 1), (t k : ℂ) / w ^ k
  let B : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (M + 1), (qInv k : ℂ) / w ^ k
  let Cfull : ℂ → ℂ := fun w ↦ ∑ r ∈ Finset.range (K + 1), (qCoeff r : ℂ) / w ^ r
  have hA_poly : ∀ w : ℂ, w ≠ 0 → Polynomial.aeval w P = w ^ d * A w := fun w hw0 ↦ by
    rw [aeval_poly_eq_pow_mul_invSum (le_refl d) hw0]
    congr 1; dsimp only [A]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ K + 1)]
    have h0 : ∑ k ∈ Finset.Ico (d + 1) (K + 1), (t k : ℂ) / w ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkd : d < k := (Finset.mem_Ico.mp hk).1
        simp [t, polyRevCoeff, show ¬ k ≤ d by omega]
    rw [h0, add_zero]
  have hCfull_poly : ∀ w : ℂ, w ≠ 0 →
      Polynomial.aeval w Q = w ^ (d - 1) * Cfull w := fun w hw0 ↦ by
    have hq_le : Q.natDegree ≤ d - 1 := by omega
    rw [aeval_poly_eq_pow_mul_invSum hq_le hw0, show d - 1 + 1 = d by omega]
    congr 1; dsimp only [Cfull]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d ≤ K + 1)]
    have h0 : ∑ r ∈ Finset.Ico d (K + 1), (qCoeff r : ℂ) / w ^ r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hrd : d ≤ r := (Finset.mem_Ico.mp hr).1
        simp [qCoeff, show ¬ r < d by omega]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr
    simp [qCoeff, polyRevCoeff, hrd, show r ≤ d - 1 by omega]
  have hA_lim : Tendsto A ℱ (𝓝 (t 0 : ℂ)) := by
    have hsplit : A = fun w ↦ (t 0 : ℂ) + ∑ k ∈ Finset.Ico 1 (K + 1), (t k : ℂ) / w ^ k := by
      ext w; dsimp only [A]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le K)),
        Finset.sum_range_one, pow_zero, div_one]
    rw [hsplit]
    have h0 : Tendsto (fun w : ℂ ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (t k : ℂ) / w ^ k) ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 (K + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : Tendsto (fun w : ℂ ↦ w⁻¹ ^ k) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹ ^ k) ℱ (𝓝 (0 ^ k)) :=
          (tendsto_inv_atTop_zero.comp hw).pow k
        rw [zero_pow (by omega)] at h2
        exact h2.congr fun _ ↦ by simp
      simpa [div_eq_mul_inv] using hpow.const_mul (t k : ℂ)
    simpa using tendsto_const_nhds.add h0
  have hA_ne : ∀ᶠ w in ℱ, A w ≠ 0 := hA_lim.eventually_ne (Complex.ofReal_ne_zero.mpr ht0)
  have hA_inv_O : (fun w ↦ (A w)⁻¹) =O[ℱ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    have hnorm_lim : Tendsto (fun w ↦ ‖A w‖) ℱ (𝓝 |t 0|) := by
      simpa [Complex.norm_real] using hA_lim.norm
    have hhalf_pos : (0 : ℝ) < |t 0| / 2 := half_pos (abs_pos.mpr ht0)
    refine IsBigO.of_bound (2 / |t 0|) ?_
    filter_upwards [(tendsto_order.mp hnorm_lim).1 (|t 0| / 2)
      (half_lt_self (abs_pos.mpr ht0))] with w hwA
    rw [norm_one, mul_one, norm_inv]
    have h1 := inv_anti₀ hhalf_pos hwA.le
    rwa [inv_div] at h1
  have hCfull_O : Cfull =O[ℱ] (fun _ : ℂ ↦ (1 : ℂ)) := inv_sum_isBigO_one hw qCoeff (K + 1)
  have hAB_err : (fun w ↦ A w * B w - 1) =o[ℱ] (fun w ↦ 1 / w ^ M) := by
    let S := Finset.range (K + 1) ×ˢ Finset.range (M + 1)
    let Slow := S.filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M
    let Shigh := S.filter fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 ≤ M
    have hAB_id : ∀ w : ℂ, A w * B w - 1 =
        ∑ p ∈ Shigh, ((t p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2) := fun w ↦ by
      dsimp only [A, B]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      simp_rw [show ∀ p : ℕ × ℕ, ((t p.1 : ℂ) / w ^ p.1) * ((qInv p.2 : ℂ) / w ^ p.2) =
        ((t p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2) from fun p ↦ by
        rw [ofReal_mul, pow_add]; ring]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M)]
      suffices hlow : (∑ p ∈ Slow, ((t p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2)) = 1 by
        change (∑ p ∈ Slow, _) + (∑ p ∈ Shigh, _) - 1 = _; rw [hlow]; ring
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
        (g := fun p : ℕ × ℕ ↦ p.1 + p.2) fun p hp ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)]
      have hfib : ∀ m ∈ Finset.range (M + 1),
          (∑ p ∈ Slow with p.1 + p.2 = m,
            ((t p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2)) =
            if m = 0 then (1 : ℂ) else 0 := fun m hm ↦ by
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hbij : (∑ p ∈ Slow with p.1 + p.2 = m,
              ((t p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2)) =
            (∑ k ∈ Finset.range (m + 1), ((qInv k * t (m - k) : ℝ) : ℂ)) / w ^ m := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
          · intro p hp; have := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
            ext <;> omega
          · intro k hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact ⟨(m - k, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩, rfl⟩
          · intro p hp
            have hsum := (Finset.mem_filter.mp hp).2
            rw [hsum, show p.1 = m - p.2 by omega, mul_comm]
        rw [hbij, ← ofReal_sum, cauchyInv_conv ht0 m]; split_ifs with hm0 <;> simp [hm0]
      rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq' (Finset.range (M + 1)) 0]; simp
    simp_rw [hAB_id]
    refine IsLittleO.fun_sum fun p hp ↦ ?_
    have hd : 1 ≤ p.1 + p.2 - M := by have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
    have hpow0 : Tendsto (fun w : ℂ ↦ w⁻¹ ^ (p.1 + p.2 - M)) ℱ (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹ ^ (p.1 + p.2 - M)) ℱ (𝓝 (0 ^ (p.1 + p.2 - M))) :=
        (tendsto_inv_atTop_zero.comp hw).pow _
      rw [zero_pow (by omega)] at h2
      exact h2.congr fun _ ↦ by simp
    have ht0' : (fun w : ℂ ↦ ((t p.1 * qInv p.2 : ℝ) : ℂ) * w⁻¹ ^ (p.1 + p.2 - M)) =o[ℱ]
        (fun _ ↦ (1 : ℂ)) :=
      (isLittleO_one_iff ℂ).mpr (by simpa using hpow0.const_mul _)
    refine (ht0'.mul_isBigO (isBigO_refl (fun w ↦ 1 / w ^ M) ℱ)).congr' ?_
      (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with w hw1
    have hwx : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
    have hpow : w ^ (p.1 + p.2) = w ^ (p.1 + p.2 - M) * w ^ M := by
      rw [← pow_add]; congr 1; have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
    rw [hpow, inv_pow]; field_simp [hwx]
  have hBC_err : (fun w ↦ Cfull w * B w -
      ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m) =o[ℱ]
      (fun w ↦ 1 / w ^ M) := by
    let S := Finset.range (K + 1) ×ˢ Finset.range (M + 1)
    let Slow := S.filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M
    let Shigh := S.filter fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 ≤ M
    have hBC_id : ∀ w : ℂ, Cfull w * B w -
        ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m =
        ∑ p ∈ Shigh, ((qCoeff p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2) := fun w ↦ by
      dsimp only [Cfull, B]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      simp_rw [show ∀ p : ℕ × ℕ, ((qCoeff p.1 : ℂ) / w ^ p.1) * ((qInv p.2 : ℂ) / w ^ p.2) =
        ((qCoeff p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2) from fun p ↦ by
        rw [ofReal_mul, pow_add]; ring]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ M)]
      suffices hlow : (∑ p ∈ Slow, ((qCoeff p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2)) =
          ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m by
        change (∑ p ∈ Slow, _) + (∑ p ∈ Shigh, _) - _ = _; rw [hlow]; ring
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
        (g := fun p : ℕ × ℕ ↦ p.1 + p.2) fun p hp ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      change (∑ p ∈ Slow with p.1 + p.2 = m,
            ((qCoeff p.1 * qInv p.2 : ℝ) : ℂ) / w ^ (p.1 + p.2)) =
          ((∑ r ∈ Finset.range (m + 1), qCoeff r * qInv (m - r) : ℝ) : ℂ) / w ^ m
      rw [ofReal_sum, Finset.sum_div]
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp; have := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> omega
      · intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ⟨(r, m - r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩, rfl⟩
      · intro p hp
        have hsum := (Finset.mem_filter.mp hp).2
        rw [hsum, show p.2 = m - p.1 by omega, ofReal_mul]
    simp_rw [hBC_id]
    refine IsLittleO.fun_sum fun p hp ↦ ?_
    have hd : 1 ≤ p.1 + p.2 - M := by have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
    have hpow0 : Tendsto (fun w : ℂ ↦ w⁻¹ ^ (p.1 + p.2 - M)) ℱ (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹ ^ (p.1 + p.2 - M)) ℱ (𝓝 (0 ^ (p.1 + p.2 - M))) :=
        (tendsto_inv_atTop_zero.comp hw).pow _
      rw [zero_pow (by omega)] at h2
      exact h2.congr fun _ ↦ by simp
    have ht0' : (fun w : ℂ ↦ ((qCoeff p.1 * qInv p.2 : ℝ) : ℂ) * w⁻¹ ^ (p.1 + p.2 - M)) =o[ℱ]
        (fun _ ↦ (1 : ℂ)) :=
      (isLittleO_one_iff ℂ).mpr (by simpa using hpow0.const_mul _)
    refine (ht0'.mul_isBigO (isBigO_refl (fun w ↦ 1 / w ^ M) ℱ)).congr' ?_
      (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with w hw1
    have hwx : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
    have hpow : w ^ (p.1 + p.2) = w ^ (p.1 + p.2 - M) * w ^ M := by
      rw [← pow_add]; congr 1; have := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2; omega
    rw [hpow, inv_pow]; field_simp [hwx]
  have hquo_err : (fun w ↦ Cfull w / A w -
      ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m) =o[ℱ]
      (fun w ↦ 1 / w ^ M) := by
    have hAC_O : (fun w ↦ (A w)⁻¹ * Cfull w) =O[ℱ] (fun _ : ℂ ↦ (1 : ℂ)) :=
      (hA_inv_O.mul hCfull_O).congr_right fun _ ↦ mul_one _
    have ht1 : (fun w ↦ -((A w)⁻¹ * Cfull w * (A w * B w - 1))) =o[ℱ] (fun w ↦ 1 / w ^ M) :=
      ((hAC_O.mul_isLittleO hAB_err).neg_left).congr_right fun _ ↦ one_mul _
    have ht : (fun w ↦ -((A w)⁻¹ * Cfull w * (A w * B w - 1)) +
        (Cfull w * B w -
          ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m)) =o[ℱ]
        (fun w ↦ 1 / w ^ M) := ht1.add hBC_err
    refine ht.congr' ?_ EventuallyEq.rfl
    filter_upwards [hA_ne] with w hwA
    rw [div_eq_mul_inv]
    have h1 : (A w)⁻¹ * A w = 1 := inv_mul_cancel₀ hwA
    calc
      -((A w)⁻¹ * Cfull w * (A w * B w - 1)) +
          (Cfull w * B w - ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m)
        = (A w)⁻¹ * Cfull w - ((A w)⁻¹ * A w) * Cfull w * B w +
            Cfull w * B w -
            ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m := by ring
      _ = Cfull w * (A w)⁻¹ -
            ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m := by
          rw [h1]; ring
  rw [hasInvPowerAsymptotic_iff]
  refine ((isBigO_refl (fun w : ℂ ↦ 1 / w) ℱ).mul_isLittleO hquo_err).congr' ?_ ?_
  · filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ)), hA_ne] with w hw1 hwA
    have hwx : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
    have hpow_d : w ^ d = w ^ (d - 1) * w := by rw [← pow_succ]; congr 1; omega
    have hdiv : Polynomial.aeval w Q / Polynomial.aeval w P = (1 / w) * (Cfull w / A w) := by
      rw [hCfull_poly w hwx, hA_poly w hwx, hpow_d]
      field_simp [hwx, pow_ne_zero (d - 1) hwx, hwA]
    have hpart : invPowerPartialSum c M w =
        (1 / w) * ∑ m ∈ Finset.range (M + 1), (rationalLaurentCoeff P Q m : ℂ) / w ^ m := by
      rw [invPowerPartialSum_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c]; rw [ofReal_neg, pow_succ']; field_simp [hwx, pow_ne_zero m hwx]
    dsimp only [id_eq]
    rw [hdiv, hpart, ← mul_sub]
  · filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with w hw1
    have hwx : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
    dsimp only [id_eq]
    rw [one_div_mul_one_div, ← pow_succ']

end RationalExpansion

/-! ### 2. Stabilizing Rational Laurent Coefficients and `inverseMomentSeq` -/

section InverseMomentSequence

private noncomputable def convergentMoments (mConst lConst : ℕ → ℝ) (N k : ℕ) : ℝ :=
  -rationalLaurentCoeff
    (stieltjesPPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) (2 * N))
    (stieltjesQPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) (2 * N))
    k

/-- Reconstructed 1D Stieltjes moment sequence associated with positive atom sequences
`mConst, lConst : ℕ → ℝ` (`0 < mConst j ∧ 0 < lConst j` for `j ≥ 1`). -/
def inverseMomentSeq (mConst lConst : ℕ → ℝ) (k : ℕ) : ℝ :=
  convergentMoments mConst lConst (k + 1) k

private lemma stieltjes_even_diff_poly (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) :
    stieltjesQPlus m l (2 * (N + 1)) * stieltjesPPlus m l (2 * N) -
      stieltjesQPlus m l (2 * N) * stieltjesPPlus m l (2 * (N + 1)) = l (N + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hwr := stieltjes_wronskian_even_poly m l (by omega : 1 ≤ k + 1)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hwr
  have h2N : 2 * (k + 1) = 2 * k + 2 := by omega
  have h2N2 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
  rw [h2N2, stieltjesQPlus_even_succ, stieltjesPPlus_even_succ,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, h2N, stieltjesQPlus_odd_succ,
    stieltjesPPlus_odd_succ, show k + 1 + 1 = k + 2 by omega]
  linear_combination l (k + 2) * hwr

private lemma one_div_aeval_poly_isBigO {ℱ : Filter ℂ}
    (hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop) {P : ℝ[X]} (hP : P ≠ 0) :
    (fun z : ℂ ↦ 1 / Polynomial.aeval z P) =O[ℱ] (fun z ↦ 1 / z ^ P.natDegree) := by
  set d := P.natDegree
  have ht0 : polyRevCoeff P d 0 ≠ 0 := by
    simpa [polyRevCoeff, d, Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hP
  let A : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (d + 1), (polyRevCoeff P d k : ℂ) / w ^ k
  have hA_lim : Tendsto A ℱ (𝓝 (polyRevCoeff P d 0 : ℂ)) := by
    have hsplit : A = fun w ↦ (polyRevCoeff P d 0 : ℂ) +
        ∑ k ∈ Finset.Ico 1 (d + 1), (polyRevCoeff P d k : ℂ) / w ^ k := by
      ext w; dsimp only [A]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le d)),
        Finset.sum_range_one, pow_zero, div_one]
    rw [hsplit]
    have h0 : Tendsto (fun w : ℂ ↦ ∑ k ∈ Finset.Ico 1 (d + 1), (polyRevCoeff P d k : ℂ) / w ^ k)
        ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 (d + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : Tendsto (fun w : ℂ ↦ w⁻¹ ^ k) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹ ^ k) ℱ (𝓝 (0 ^ k)) :=
          (tendsto_inv_atTop_zero.comp hw).pow k
        rw [zero_pow (by omega)] at h2
        exact h2.congr fun _ ↦ by simp
      simpa [div_eq_mul_inv] using hpow.const_mul (polyRevCoeff P d k : ℂ)
    simpa using tendsto_const_nhds.add h0
  have hnorm_lim : Tendsto (fun w ↦ ‖A w‖) ℱ (𝓝 |polyRevCoeff P d 0|) := by
    simpa [Complex.norm_real] using hA_lim.norm
  have hhalf : (0 : ℝ) < |polyRevCoeff P d 0| / 2 := half_pos (abs_pos.mpr ht0)
  refine IsBigO.of_bound (2 / |polyRevCoeff P d 0|) ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_order.mp hnorm_lim).1 (|polyRevCoeff P d 0| / 2)
      (half_lt_self (abs_pos.mpr ht0))] with z hz1 hzA
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; linarith
  rw [aeval_poly_eq_pow_mul_invSum (le_refl d) hz0, norm_div, norm_one, norm_mul,
    one_div, one_div, mul_inv, norm_inv, mul_comm (‖z ^ d‖)⁻¹ _, ← norm_inv (z ^ d)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := inv_anti₀ hhalf hzA.le
  rwa [inv_div] at h1

private lemma nontangential_pi_four_spec :
    (nontangentialFilter (Real.pi / 4)).NeBot ∧
      Tendsto (fun z : ℂ ↦ ‖z‖) (nontangentialFilter (Real.pi / 4)) atTop :=
  ⟨nontangentialFilter_neBot (by positivity) (by linarith [Real.pi_pos]),
    tendsto_norm_nontangentialFilter (Real.pi / 4)⟩

private lemma convergentMoments_succ_eq {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {N : ℕ} (hN : 1 ≤ N) :
    ∀ k < 2 * N,
      convergentMoments mConst lConst (N + 1) k = convergentMoments mConst lConst N k := by
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hnb : ℱ.NeBot := nontangential_pi_four_spec.1
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := nontangential_pi_four_spec.2
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  let PN := stieltjesPPlus m l (2 * N)
  let QN := stieltjesQPlus m l (2 * N)
  let PN1 := stieltjesPPlus m l (2 * (N + 1))
  let QN1 := stieltjesQPlus m l (2 * (N + 1))
  have hdeg := stieltjesPlus_const_natDegree hml
  have hPN_deg : PN.natDegree = N := (hdeg.1 N).1
  have hPN_ne : PN ≠ 0 := (hdeg.1 N).2.1
  have hQN_deg : QN.natDegree < PN.natDegree := by rw [hPN_deg]; exact (hdeg.1 N).2.2 hN
  have hPN1_deg : PN1.natDegree = N + 1 := (hdeg.1 (N + 1)).1
  have hPN1_ne : PN1 ≠ 0 := (hdeg.1 (N + 1)).2.1
  have hQN1_deg : QN1.natDegree < PN1.natDegree := by
    rw [hPN1_deg]; exact (hdeg.1 (N + 1)).2.2 (Nat.succ_pos N)
  have hprod_ne : PN * PN1 ≠ 0 := mul_ne_zero hPN_ne hPN1_ne
  have hprod_deg : (PN * PN1).natDegree = 2 * N + 1 := by
    rw [Polynomial.natDegree_mul hPN_ne hPN1_ne, hPN_deg, hPN1_deg]; ring
  have hdiff_eq : ∀ᶠ w in ℱ,
      Polynomial.aeval w QN1 / Polynomial.aeval w PN1 -
        Polynomial.aeval w QN / Polynomial.aeval w PN =
        (lConst (N + 1) : ℂ) * (1 / Polynomial.aeval w (PN * PN1)) := by
    filter_upwards [poly_aeval_eventually_ne_zero hw hPN_ne,
      poly_aeval_eventually_ne_zero hw hPN1_ne] with w hP0 hP10
    have hwr := congrArg (Polynomial.aeval w) (stieltjes_even_diff_poly m l hN)
    simp only [map_sub, map_mul] at hwr
    have hwr' : Polynomial.aeval w QN1 * Polynomial.aeval w PN -
        Polynomial.aeval w QN * Polynomial.aeval w PN1 = (lConst (N + 1) : ℂ) := by
      simpa [PN, QN, PN1, QN1, l] using hwr
    rw [map_mul, div_sub_div _ _ hP10 hP0, mul_one_div]
    calc
      (Polynomial.aeval w QN1 * Polynomial.aeval w PN -
          Polynomial.aeval w PN1 * Polynomial.aeval w QN) /
          (Polynomial.aeval w PN1 * Polynomial.aeval w PN)
        = (Polynomial.aeval w QN1 * Polynomial.aeval w PN -
            Polynomial.aeval w QN * Polynomial.aeval w PN1) /
            (Polynomial.aeval w PN * Polynomial.aeval w PN1) := by ring
      _ = (lConst (N + 1) : ℂ) / (Polynomial.aeval w PN * Polynomial.aeval w PN1) := by rw [hwr']
  have hinv_O : (fun w ↦ 1 / Polynomial.aeval w (PN * PN1)) =O[ℱ]
      (fun w ↦ 1 / w ^ (2 * N + 1)) := by
    simpa [hprod_deg] using one_div_aeval_poly_isBigO hw hprod_ne
  have hpow_o : (fun w : ℂ ↦ 1 / w ^ (2 * N + 1)) =o[ℱ] (fun w ↦ 1 / w ^ (2 * N)) := by
    rw [isLittleO_iff]; intro ε hε
    filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ε⁻¹))] with w hw1
    have h1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw1
    have h2 : ε⁻¹ ≤ ‖w‖ := le_trans (le_max_right _ _) hw1
    have hwpos : 0 < ‖w‖ := by linarith
    simp only [norm_div, norm_one, pow_succ, norm_mul, norm_pow]
    rw [one_div, one_div, mul_inv, mul_comm (‖w‖ ^ (2 * N))⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε h2)
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg w) (2 * N)))
  have hdiff_o : (fun w ↦ Polynomial.aeval w QN1 / Polynomial.aeval w PN1 -
      Polynomial.aeval w QN / Polynomial.aeval w PN) =o[ℱ] (fun w ↦ 1 / w ^ (2 * N)) := by
    exact ((hinv_O.const_mul_left (lConst (N + 1) : ℂ)).trans_isLittleO hpow_o).congr'
      (hdiff_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  have hN_asymp := hasInvPowerAsymptotic_aeval_div (by rw [hPN_deg]; exact hN) hQN_deg (2 * N - 1)
  have hN1_asymp := hasInvPowerAsymptotic_aeval_div (by rw [hPN1_deg]; omega) hQN1_deg (2 * N - 1)
  have hN1_from_N : HasInvPowerAsymptotic ℱ id (convergentMoments mConst lConst N) (2 * N - 1)
      (fun w ↦ Polynomial.aeval w QN1 / Polynomial.aeval w PN1) := by
    rw [hasInvPowerAsymptotic_iff]
    have hN' := hasInvPowerAsymptotic_iff.mp hN_asymp
    rw [show 2 * N - 1 + 1 = 2 * N by omega] at hN' ⊢
    have hcm : (fun m_1 ↦ -rationalLaurentCoeff PN QN m_1) = convergentMoments mConst lConst N :=
      rfl
    rw [hcm] at hN'
    exact (hdiff_o.add hN').congr_left fun w ↦ by ring
  intro k hk
  change -rationalLaurentCoeff PN1 QN1 k = convergentMoments mConst lConst N k
  exact hN1_asymp.unique_moments hN1_from_N hw k (by omega)

private lemma convergentMoments_eq_inverseMomentSeq {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {N : ℕ} (hN : 1 ≤ N) :
    ∀ k < 2 * N, convergentMoments mConst lConst N k = inverseMomentSeq mConst lConst k := by
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → ∀ k < 2 * a,
      convergentMoments mConst lConst b k = convergentMoments mConst lConst a k := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => intro k hk; simp
    | succ d ih =>
      intro k hk
      rw [← add_assoc, convergentMoments_succ_eq hpos (by omega) k (by omega)]
      exact ih (by omega) k hk
  intro k hk
  rcases le_or_gt N (k + 1) with hle | hlt
  · exact (hmono N (k + 1) hN hle k hk).symm
  · exact hmono (k + 1) N (Nat.succ_pos k) hlt.le k (by omega)

/-- For every `N ≥ 1`, the even S-fraction convergent `Q_{2N} / P_{2N}` realizes the moment
expansion `HasInvPowerAsymptotic` of order `2 * N - 1` for `inverseMomentSeq mConst lConst`. -/
theorem hasInvPowerAsymptotic_inverseMomentSeq {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {N : ℕ} (hN : 1 ≤ N) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id
      (inverseMomentSeq mConst lConst) (2 * N - 1)
      (fun w ↦ Polynomial.aeval w (stieltjesQPlus m l (2 * N)) /
        Polynomial.aeval w (stieltjesPPlus m l (2 * N))) := by
  intro m l
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hdeg := stieltjesPlus_const_natDegree hml
  have hP1 : 1 ≤ (stieltjesPPlus m l (2 * N)).natDegree := by rw [(hdeg.1 N).1]; exact hN
  have hQP : (stieltjesQPlus m l (2 * N)).natDegree < (stieltjesPPlus m l (2 * N)).natDegree := by
    rw [(hdeg.1 N).1]; exact (hdeg.1 N).2.2 hN
  exact (hasInvPowerAsymptotic_aeval_div hP1 hQP (2 * N - 1)).congr_moments
    fun k hk ↦ convergentMoments_eq_inverseMomentSeq hpos hN k (by omega)

end InverseMomentSequence

/-! ### 3. Positive-Definiteness of `inverseMomentSeq` -/

section PosDefVerification

private lemma polyDivDiff_cross_id (P R : ℝ[X]) (y : ℝ) :
    polyDivDiff P y * Polynomial.C (R.eval y) - polyDivDiff P y * R =
      (Polynomial.C (P.eval y) - P) * polyDivDiff R y := by
  refine mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero y) ?_
  calc
    (Polynomial.X - Polynomial.C y) *
        (polyDivDiff P y * Polynomial.C (R.eval y) - polyDivDiff P y * R)
      = ((Polynomial.X - Polynomial.C y) * polyDivDiff P y) * (Polynomial.C (R.eval y) - R) := by
          ring
    _ = (P - Polynomial.C (P.eval y)) * (Polynomial.C (R.eval y) - R) := by
          rw [X_sub_C_mul_polyDivDiff]
    _ = (Polynomial.C (P.eval y) - P) * ((Polynomial.X - Polynomial.C y) * polyDivDiff R y) := by
          rw [X_sub_C_mul_polyDivDiff]; ring
    _ = (Polynomial.X - Polynomial.C y) * ((Polynomial.C (P.eval y) - P) * polyDivDiff R y) := by
          ring

private lemma poly_dvd_of_ae_eval_zero {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {N : ℕ} (hN : 1 ≤ N)
    {ν : Measure ℝ≥0} [IsFiniteMeasure ν] {s : ℕ → ℝ}
    (hmom : HasMomentsUpTo1D ν s (2 * N - 1))
    (hs_asymp : HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s (2 * N - 1)
      (fun w ↦ Polynomial.aeval w (stieltjesQPlus (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N)) /
        Polynomial.aeval w (stieltjesPPlus (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N))))
    {R : ℝ[X]} (hR_deg : R.natDegree ≤ N) (hR_ae : ∀ᵐ t : ℝ≥0 ∂ν, R.eval (t : ℝ) = 0) :
    stieltjesPPlus (fun j ↦ Polynomial.C (mConst j)) (fun j ↦ Polynomial.C (lConst j)) (2 * N) ∣
      R := by
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  let P := stieltjesPPlus m l (2 * N)
  let Q := stieltjesQPlus m l (2 * N)
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hP_deg : P.natDegree = N := ((stieltjesPlus_const_natDegree hml).1 N).1
  have hP1 : 1 ≤ P.natDegree := by rw [hP_deg]; exact hN
  obtain ⟨hQ_eq, horth⟩ :=
    rational_invPowerAsymptotic_identities hP1 (by rw [hP_deg]; omega) hs_asymp
  have horth' : ∀ k ≤ (2 * N - 1) - P.natDegree,
      ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * s (k + r) = 0 :=
    horth (by rw [hP_deg]; omega)
  let U : ℝ[X] := ∑ r ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff r) * ∑ j ∈ Finset.range r,
      Polynomial.C (∫ t : ℝ≥0, (t : ℝ) ^ (r - 1 - j) ∂ν) * Polynomial.X ^ j
  have hm := hasMomentsUpTo1D_iff.mp hmom
  have hU_eq : ∀ y : ℝ, U.eval y = ∫ t : ℝ≥0, (polyDivDiff R y).eval (t : ℝ) ∂ν := by
    intro y
    have hpoly_int : Integrable (fun t : ℝ≥0 ↦ (polyDivDiff R y).eval (t : ℝ)) ν :=
      (integrable_poly_eval (polyDivDiff R y)
        (hmom.mono ((natDegree_polyDivDiff_le R y).trans (by omega)))).1
    have hint_r : ∀ r ∈ Finset.range (R.natDegree + 1),
        Integrable (fun t : ℝ≥0 ↦ (Polynomial.C (R.coeff r) * ∑ j ∈ Finset.range r,
          Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ)) ν ∧
        ∫ t : ℝ≥0, (Polynomial.C (R.coeff r) * ∑ j ∈ Finset.range r,
          Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ) ∂ν =
          R.coeff r * ∑ j ∈ Finset.range r,
            (∫ t : ℝ≥0, (t : ℝ) ^ (r - 1 - j) ∂ν) * y ^ j := fun r hr ↦ by
      have hrle : r ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hint_j : ∀ j ∈ Finset.range r,
          Integrable (fun t : ℝ≥0 ↦ y ^ j * (t : ℝ) ^ (r - 1 - j)) ν ∧
          ∫ t : ℝ≥0, y ^ j * (t : ℝ) ^ (r - 1 - j) ∂ν =
            (∫ t : ℝ≥0, (t : ℝ) ^ (r - 1 - j) ∂ν) * y ^ j := fun j hj ↦ by
        have hjr : j < r := Finset.mem_range.mp hj
        refine ⟨(hm (r - 1 - j) (by omega)).1.const_mul _, ?_⟩
        rw [integral_const_mul, mul_comm]
      have hev_t : ∀ t : ℝ≥0,
          (Polynomial.C (R.coeff r) * ∑ j ∈ Finset.range r,
            Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ) =
          R.coeff r * ∑ j ∈ Finset.range r, y ^ j * (t : ℝ) ^ (r - 1 - j) := fun t ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, show ∀ (s' : Finset ℕ) (f : ℕ → ℝ[X]),
          (∑ i ∈ s', f i).eval (t : ℝ) = ∑ i ∈ s', (f i).eval (t : ℝ) from
          fun s' f ↦ map_sum (Polynomial.evalRingHom (t : ℝ)) f s']
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp
      have hint_sum : Integrable (fun t : ℝ≥0 ↦
          R.coeff r * ∑ j ∈ Finset.range r, y ^ j * (t : ℝ) ^ (r - 1 - j)) ν :=
        (integrable_finsetSum _ fun j hj ↦ (hint_j j hj).1).const_mul _
      refine ⟨hint_sum.congr (Eventually.of_forall fun t ↦ (hev_t t).symm), ?_⟩
      simp_rw [hev_t]
      rw [integral_const_mul, integral_finsetSum _ fun j hj ↦ (hint_j j hj).1]
      exact congrArg (R.coeff r * ·) (Finset.sum_congr rfl fun j hj ↦ (hint_j j hj).2)
    have hsum_eval : ∀ t : ℝ≥0, (polyDivDiff R y).eval (t : ℝ) =
        ∑ r ∈ Finset.range (R.natDegree + 1),
          (Polynomial.C (R.coeff r) * ∑ j ∈ Finset.range r,
            Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ) := fun t ↦ by
      rw [polyDivDiff_def]; exact map_sum (Polynomial.evalRingHom (t : ℝ)) _ _
    rw [show (fun t : ℝ≥0 ↦ (polyDivDiff R y).eval (t : ℝ)) = _ from funext hsum_eval,
      integral_finsetSum _ fun r hr ↦ (hint_r r hr).1]
    rw [show U.eval y = ∑ r ∈ Finset.range (R.natDegree + 1), R.coeff r *
        ∑ j ∈ Finset.range r, (∫ t : ℝ≥0, (t : ℝ) ^ (r - 1 - j) ∂ν) * y ^ j by
      dsimp only [U]
      rw [show ∀ (s' : Finset ℕ) (f : ℕ → ℝ[X]), (∑ i ∈ s', f i).eval y =
        ∑ i ∈ s', (f i).eval y from fun s' f ↦ map_sum (Polynomial.evalRingHom y) f s']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        show ∀ (s' : Finset ℕ) (f : ℕ → ℝ[X]), (∑ i ∈ s', f i).eval y =
          ∑ i ∈ s', (f i).eval y from fun s' f ↦ map_sum (Polynomial.evalRingHom y) f s']
      exact congrArg (R.coeff r * ·) (Finset.sum_congr rfl fun j _ ↦ by simp)]
    exact (Finset.sum_congr rfl fun r hr ↦ (hint_r r hr).2).symm
  have hy0 : ∀ y : ℝ, (Q * R + P * U).eval y = 0 := fun y ↦ by
    have hP_dd_int : Integrable (fun t : ℝ≥0 ↦ (polyDivDiff P y).eval (t : ℝ)) ν :=
      (integrable_poly_eval (polyDivDiff P y)
        (hmom.mono ((natDegree_polyDivDiff_le P y).trans (by rw [hP_deg]; omega)))).1
    have hR_dd_int : Integrable (fun t : ℝ≥0 ↦ (polyDivDiff R y).eval (t : ℝ)) ν :=
      (integrable_poly_eval (polyDivDiff R y)
        (hmom.mono ((natDegree_polyDivDiff_le R y).trans (by omega)))).1
    have hLHS1 : Integrable (fun t : ℝ≥0 ↦
        (polyDivDiff P y * Polynomial.C (R.eval y)).eval (t : ℝ)) ν := by
      simpa using hP_dd_int.mul_const (R.eval y)
    have hLHS2 : Integrable (fun t : ℝ≥0 ↦ (polyDivDiff P y * R).eval (t : ℝ)) ν :=
      (integrable_poly_eval (polyDivDiff P y * R)
        (hmom.mono (Polynomial.natDegree_mul_le.trans
          (by have := natDegree_polyDivDiff_le P y; rw [hP_deg] at this; omega)))).1
    have hRHS1 : Integrable (fun t : ℝ≥0 ↦
        (Polynomial.C (P.eval y) * polyDivDiff R y).eval (t : ℝ)) ν := by
      simpa using hR_dd_int.const_mul (P.eval y)
    have hRHS2 : Integrable (fun t : ℝ≥0 ↦ (P * polyDivDiff R y).eval (t : ℝ)) ν :=
      (integrable_poly_eval (P * polyDivDiff R y)
        (hmom.mono (Polynomial.natDegree_mul_le.trans
          (by have := natDegree_polyDivDiff_le R y; rw [hP_deg]; omega)))).1
    have hid_int : ∫ t : ℝ≥0,
        (polyDivDiff P y * Polynomial.C (R.eval y) - polyDivDiff P y * R).eval (t : ℝ) ∂ν =
        ∫ t : ℝ≥0, ((Polynomial.C (P.eval y) - P) * polyDivDiff R y).eval (t : ℝ) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun t ↦
        congrArg (Polynomial.eval (t : ℝ)) (polyDivDiff_cross_id P R y))
    have hLHS_int : ∫ t : ℝ≥0,
        (polyDivDiff P y * Polynomial.C (R.eval y) - polyDivDiff P y * R).eval (t : ℝ) ∂ν =
        -Q.eval y * R.eval y := by
      simp_rw [Polynomial.eval_sub]
      rw [integral_sub hLHS1 hLHS2]
      have h1 : ∫ t : ℝ≥0, (polyDivDiff P y * Polynomial.C (R.eval y)).eval (t : ℝ) ∂ν =
          -Q.eval y * R.eval y := by
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
        rw [integral_mul_const, hQ_eq ν (hmom.mono (by rw [hP_deg]; omega)) y]; ring
      have h2 : ∫ t : ℝ≥0, (polyDivDiff P y * R).eval (t : ℝ) ∂ν = 0 := by
        refine integral_eq_zero_of_ae ?_
        exact hR_ae.mono fun t ht ↦ by simp [ht]
      rw [h1, h2, sub_zero]
    have hRHS_int : ∫ t : ℝ≥0,
        ((Polynomial.C (P.eval y) - P) * polyDivDiff R y).eval (t : ℝ) ∂ν =
        P.eval y * U.eval y := by
      have hsub : ((Polynomial.C (P.eval y) - P) * polyDivDiff R y) =
          Polynomial.C (P.eval y) * polyDivDiff R y - P * polyDivDiff R y := by ring
      rw [hsub]
      simp_rw [Polynomial.eval_sub]
      rw [integral_sub hRHS1 hRHS2]
      have h1 : ∫ t : ℝ≥0, (Polynomial.C (P.eval y) * polyDivDiff R y).eval (t : ℝ) ∂ν =
          P.eval y * U.eval y := by
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
        rw [integral_const_mul, hU_eq y]
      have h2 : ∫ t : ℝ≥0, (P * polyDivDiff R y).eval (t : ℝ) ∂ν = 0 := by
        have hPR : (polyDivDiff R y).natDegree + P.natDegree ≤ 2 * N - 1 := by
          have := natDegree_polyDivDiff_le R y; rw [hP_deg]; omega
        simpa [mul_comm] using integral_mul_eq_zero_of_orthog hmom hPR horth'
      rw [h1, h2, sub_zero]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    linarith
  have hpoly0 : Q * R + P * U = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Q * R + P * U).roots.toFinset
    exact hy (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hy0 y)))
  have hdvd_QR : P ∣ Q * R := ⟨-U, by linear_combination hpoly0⟩
  have hcop : IsCoprime P Q := by
    refine ⟨stieltjesQPlus m l (2 * N - 1), -stieltjesPPlus m l (2 * N - 1), ?_⟩
    linear_combination stieltjes_wronskian_even_poly m l hN
  exact hcop.dvd_of_dvd_mul_left hdvd_QR

/-- The reconstructed moment sequence `inverseMomentSeq mConst lConst` is a positive-definite
Stieltjes sequence (`IsPosDefStieltjesSeq`) whenever `0 < mConst j ∧ 0 < lConst j` for `j ≥ 1`. -/
theorem isPosDefStieltjesSeq_inverseMomentSeq {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) :
    IsPosDefStieltjesSeq (inverseMomentSeq mConst lConst) := by
  let s := inverseMomentSeq mConst lConst
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  rw [isPosDefStieltjesSeq_iff]
  intro N hN
  obtain ⟨ν, hfin, hrep⟩ := (stieltjesPlus_const_extNonnegReals hpos hN).2.2.2.2.2.2.2.2.1
  have hs_asymp := hasInvPowerAsymptotic_inverseMomentSeq hpos hN
  have hmom := (hasMomentsUpTo1D_of_representsKacKreinStieltjes_of_hasInvPowerAsymptotic
    hrep hs_asymp).2
  have hm := hasMomentsUpTo1D_iff.mp hmom
  let P := stieltjesPPlus m l (2 * N)
  have hP_deg : P.natDegree = N := ((stieltjesPlus_const_natDegree hml).1 N).1
  have hP_ne : P ≠ 0 := ((stieltjesPlus_const_natDegree hml).1 N).2.1
  have hquad_H : ∀ x : Fin N → ℝ,
      let R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
      Integrable (fun t : ℝ≥0 ↦ R.eval (t : ℝ) ^ 2) ν ∧
        star x ⬝ᵥ (hankelMatrix s N *ᵥ x) = ∫ t : ℝ≥0, R.eval (t : ℝ) ^ 2 ∂ν := fun x ↦ by
    let R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
    have hR_deg : (R ^ 2).natDegree ≤ 2 * N - 1 := by
      have hdeg1 : R.natDegree ≤ N - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_X_pow_le _).trans (by omega))
      rw [sq]; exact Polynomial.natDegree_mul_le.trans (by omega)
    have hint_R2 : Integrable (fun t : ℝ≥0 ↦ R.eval (t : ℝ) ^ 2) ν := by
      simpa only [Polynomial.eval_pow] using (integrable_poly_eval (R ^ 2) (hmom.mono hR_deg)).1
    refine ⟨hint_R2, ?_⟩
    have hR_sq : (fun t : ℝ≥0 ↦ R.eval (t : ℝ) ^ 2) = fun t : ℝ≥0 ↦
        ∑ i : Fin N, ∑ j : Fin N, (x i * x j) * (t : ℝ) ^ (i.1 + j.1) := by
      ext t
      have hRev : R.eval (t : ℝ) = ∑ i : Fin N, x i * (t : ℝ) ^ i.1 := by
        dsimp only [R]
        rw [show ∀ (s' : Finset (Fin N)) (f : Fin N → ℝ[X]), (∑ i ∈ s', f i).eval (t : ℝ) =
            ∑ i ∈ s', (f i).eval (t : ℝ) from
          fun s' f ↦ map_sum (Polynomial.evalRingHom (t : ℝ)) f s']
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [sq, hRev, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    have hint_ij : ∀ i j : Fin N, Integrable (fun t : ℝ≥0 ↦ (x i * x j) * (t : ℝ) ^ (i.1 + j.1)) ν ∧
        ∫ t : ℝ≥0, (x i * x j) * (t : ℝ) ^ (i.1 + j.1) ∂ν = x i * x j * s (i.1 + j.1) := by
      intro i j
      refine ⟨(hm (i.1 + j.1) (by omega)).1.const_mul _, ?_⟩
      rw [integral_const_mul, (hm (i.1 + j.1) (by omega)).2]
    rw [hR_sq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_ij i j).1]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hint_ij _ j).1]
    have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, ∫ t : ℝ≥0, (x i * x j) * (t : ℝ) ^ (i.1 + j.1) ∂ν =
        ∑ i : Fin N, ∑ j : Fin N, x i * (s (i.1 + j.1) * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hint_ij i j).2]; ring
    rw [hsum_eq]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hquad_S : ∀ x : Fin N → ℝ,
      let R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
      Integrable (fun t : ℝ≥0 ↦ (t : ℝ) * R.eval (t : ℝ) ^ 2) ν ∧
        star x ⬝ᵥ (shiftedHankelMatrix s N *ᵥ x) =
          ∫ t : ℝ≥0, (t : ℝ) * R.eval (t : ℝ) ^ 2 ∂ν := fun x ↦ by
    let R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
    have hXR_deg : (Polynomial.X * R ^ 2).natDegree ≤ 2 * N - 1 := by
      have hdeg1 : R.natDegree ≤ N - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_X_pow_le _).trans (by omega))
      rw [sq]; refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_mul_le (p := R) (q := R)
      simp only [Polynomial.natDegree_X]; omega
    have hint_XR2 : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) * R.eval (t : ℝ) ^ 2) ν := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] using
        (integrable_poly_eval (Polynomial.X * R ^ 2) (hmom.mono hXR_deg)).1
    refine ⟨hint_XR2, ?_⟩
    have hR_sq : (fun t : ℝ≥0 ↦ (t : ℝ) * R.eval (t : ℝ) ^ 2) = fun t : ℝ≥0 ↦
        ∑ i : Fin N, ∑ j : Fin N, (x i * x j) * (t : ℝ) ^ (i.1 + j.1 + 1) := by
      ext t
      have hRev : R.eval (t : ℝ) = ∑ i : Fin N, x i * (t : ℝ) ^ i.1 := by
        dsimp only [R]
        rw [show ∀ (s' : Finset (Fin N)) (f : Fin N → ℝ[X]), (∑ i ∈ s', f i).eval (t : ℝ) =
            ∑ i ∈ s', (f i).eval (t : ℝ) from
          fun s' f ↦ map_sum (Polynomial.evalRingHom (t : ℝ)) f s']
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [sq, hRev, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, pow_add]; ring
    have hint_ij : ∀ i j : Fin N,
        Integrable (fun t : ℝ≥0 ↦ (x i * x j) * (t : ℝ) ^ (i.1 + j.1 + 1)) ν ∧
        ∫ t : ℝ≥0, (x i * x j) * (t : ℝ) ^ (i.1 + j.1 + 1) ∂ν =
          x i * x j * s (i.1 + j.1 + 1) := fun i j ↦ by
      refine ⟨(hm (i.1 + j.1 + 1) (by omega)).1.const_mul _, ?_⟩
      rw [integral_const_mul, (hm (i.1 + j.1 + 1) (by omega)).2]
    rw [hR_sq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_ij i j).1]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hint_ij _ j).1]
    have hsum_eq : ∑ i : Fin N, ∑ j : Fin N,
          ∫ t : ℝ≥0, (x i * x j) * (t : ℝ) ^ (i.1 + j.1 + 1) ∂ν =
        ∑ i : Fin N, ∑ j : Fin N, x i * (s (i.1 + j.1 + 1) * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hint_ij i j).2]; ring
    rw [hsum_eq]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hR_ne : ∀ x : Fin N → ℝ, x ≠ 0 →
      (∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1) ≠ 0 := by
    intro x hx hR0
    apply hx; ext i
    have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff i.1) hR0
    simpa [Fin.val_inj] using hcoeff
  have hH_pd : (hankelMatrix s N).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_hankelMatrix s N, fun x hx ↦ ?_⟩
    obtain ⟨hint_R2, heq_quad⟩ := hquad_H x
    set R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
    have hnn : 0 ≤ star x ⬝ᵥ (hankelMatrix s N *ᵥ x) := by
      rw [heq_quad]; exact integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [heq_quad] at h0
    have hae_sq : ∀ᵐ t : ℝ≥0 ∂ν, R.eval (t : ℝ) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_R2).mp h0.symm
    have hae : ∀ᵐ t : ℝ≥0 ∂ν, R.eval (t : ℝ) = 0 := hae_sq.mono fun t ht ↦ sq_eq_zero_iff.mp ht
    have hR_deg : R.natDegree ≤ N - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))
    have hdvd := poly_dvd_of_ae_eval_zero hpos hN hmom hs_asymp (by omega) hae
    have hle := Polynomial.natDegree_le_of_dvd hdvd (hR_ne x hx)
    rw [hP_deg] at hle; omega
  have hS_pd : (shiftedHankelMatrix s N).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_shiftedHankelMatrix s N, fun x hx ↦ ?_⟩
    obtain ⟨hint_XR2, heq_quad⟩ := hquad_S x
    set R : ℝ[X] := ∑ i : Fin N, Polynomial.C (x i) * Polynomial.X ^ i.1
    have hnn : 0 ≤ star x ⬝ᵥ (shiftedHankelMatrix s N *ᵥ x) := by
      rw [heq_quad]; exact integral_nonneg fun t ↦ mul_nonneg t.coe_nonneg (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [heq_quad] at h0
    have hae_sq : ∀ᵐ t : ℝ≥0 ∂ν, (t : ℝ) * R.eval (t : ℝ) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ mul_nonneg t.coe_nonneg (sq_nonneg _)) hint_XR2).mp
        h0.symm
    have hae : ∀ᵐ t : ℝ≥0 ∂ν, (Polynomial.X * R).eval (t : ℝ) = 0 :=
      hae_sq.mono fun t ht ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_X, ← sq_eq_zero_iff, mul_pow,
          show (t : ℝ) ^ 2 * R.eval (t : ℝ) ^ 2 = (t : ℝ) * ((t : ℝ) * R.eval (t : ℝ) ^ 2) by ring,
          ht, mul_zero]
    have hR_deg : R.natDegree ≤ N - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))
    have hdvd := poly_dvd_of_ae_eval_zero hpos hN hmom hs_asymp
      (Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_X]; omega)) hae
    have hcopX : IsCoprime P Polynomial.X := by
      refine ⟨1, -polyDivDiff P 0, ?_⟩
      have hsub := X_sub_C_mul_polyDivDiff P 0
      have hP0 : P.eval 0 = 1 := stieltjesPPlus_even_eval_zero m l N
      simp only [Polynomial.C_0, sub_zero, hP0, Polynomial.C_1] at hsub
      calc
        1 * P + -polyDivDiff P 0 * Polynomial.X = P - Polynomial.X * polyDivDiff P 0 := by ring
        _ = 1 := by rw [hsub]; ring
    have hdvdR := hcopX.dvd_of_dvd_mul_left hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvdR (hR_ne x hx)
    rw [hP_deg] at hle; omega
  exact ⟨by rw [hankelDet_def]; exact hH_pd.det_pos,
    by rw [shiftedHankelDet_def]; exact hS_pd.det_pos⟩

end PosDefVerification

/-! ### 4. Inverse Atom Matching for `inverseMomentSeq` -/

section AtomMatch

private lemma posDefSeq_add (s : ℕ → ℝ) (j k : ℕ) :
    posDefSeq (posDefSeq s j) k = posDefSeq s (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [posDefSeq_succ, ih, ← Nat.add_assoc, posDefSeq_succ]

private lemma resolventMatrix_two_eq (m l : ℕ → Polynomial ℝ) (w : ℂ) :
    resolventMatrix m l 2 w = stepMatrixM (m 1) w * stepMatrixL (l 1) w := by
  rw [resolventMatrix_two_mul_add_two m l 0 w, resolventMatrix_two_mul_add_one m l 0 w,
    resolventMatrix_zero, Matrix.one_mul]

private lemma mobiusAct_stepM_stepL_coe' {p q : Polynomial ℝ} {w z : ℂ}
    (hz2 : Polynomial.aeval w q + z ≠ 0)
    (hz1 : -w * Polynomial.aeval w p + (Polynomial.aeval w q + z)⁻¹ ≠ 0) :
    mobiusAct (stepMatrixM p w * stepMatrixL q w) (z : OnePoint ℂ) =
      (((-w * Polynomial.aeval w p + (Polynomial.aeval w q + z)⁻¹)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [mobiusAct_mul (by simp), mobiusAct_stepMatrixL, onePointAdd_coe, mobiusAct_stepMatrixM,
    onePointInv_coe_of_ne_zero hz2, onePointAdd_coe, onePointInv_coe_of_ne_zero hz1]

private lemma posDefAtom_inverse_one {mConst lConst : ℕ → ℝ}
    (hpos : ∀ r ≥ 1, 0 < mConst r ∧ 0 < lConst r) {s : ℕ → ℝ}
    (hF1 :
      let m := fun r ↦ Polynomial.C (mConst r)
      let l := fun r ↦ Polynomial.C (lConst r)
      HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s 1
        (fun w ↦ Polynomial.aeval w (stieltjesQPlus m l 2) /
          Polynomial.aeval w (stieltjesPPlus m l 2))) :
    posDefAtomM s 1 = mConst 1 ∧ posDefAtomL s 1 = lConst 1 := by
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hnb : ℱ.NeBot := nontangential_pi_four_spec.1
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := nontangential_pi_four_spec.2
  have hm1_pos : 0 < mConst 1 := (hpos 1 le_rfl).1
  have hl1_pos : 0 < lConst 1 := (hpos 1 le_rfl).2
  let m := fun r ↦ Polynomial.C (mConst r)
  let l := fun r ↦ Polynomial.C (lConst r)
  let c0 : ℝ := (mConst 1)⁻¹
  let c1 : ℝ := (mConst 1 ^ 2 * lConst 1)⁻¹
  let sAux : ℕ → ℝ := fun k ↦ if k = 0 then c0 else c1
  have hP2_eq :
      stieltjesPPlus m l 2 = 1 - Polynomial.X * Polynomial.C (mConst 1 * lConst 1) := by
    rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, stieltjesPPlus_even_succ, stieltjesPPlus_zero,
      stieltjesPPlus_one]
    simp only [zero_add, m, l, map_mul]
    ring
  have hQ2_eq : stieltjesQPlus m l 2 = Polynomial.C (lConst 1) := by
    rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, stieltjesQPlus_even_succ, stieltjesQPlus_zero,
      stieltjesQPlus_one]
    simp [l]
  let F1 : ℂ → ℂ := fun w ↦
    Polynomial.aeval w (stieltjesQPlus m l 2) / Polynomial.aeval w (stieltjesPPlus m l 2)
  have hF1_asymp : HasInvPowerAsymptotic ℱ id sAux 1 F1 := by
    rw [hasInvPowerAsymptotic_iff, show (1 : ℕ) + 1 = 2 by rfl]
    have hml_nz : (mConst 1 * lConst 1 : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hm1_pos hl1_pos).ne'
    have hden_lb : ∀ᶠ w : ℂ in ℱ, 1 ≤ ‖w‖ ∧ 2 ≤ ‖w * (mConst 1 * lConst 1 : ℂ)‖ := by
      have hm0 : 0 < ‖(mConst 1 * lConst 1 : ℂ)‖ := norm_pos_iff.mpr hml_nz
      filter_upwards
        [hw.eventually (eventually_ge_atTop (max 1 (2 / ‖(mConst 1 * lConst 1 : ℂ)‖)))]
        with w hw1
      refine ⟨le_trans (le_max_left _ _) hw1, ?_⟩
      rw [norm_mul]
      exact (div_le_iff₀ hm0).mp (le_trans (le_max_right _ _) hw1)
    have hO : (fun w : ℂ ↦ F1 w - invPowerPartialSum sAux 1 w) =O[ℱ] (fun w ↦ 1 / w ^ 3) := by
      refine IsBigO.of_bound (2 * lConst 1 / (mConst 1 * lConst 1) ^ 3) ?_
      filter_upwards [hden_lb] with w ⟨hw1, hwu⟩
      set u : ℂ := w * (mConst 1 * lConst 1 : ℂ)
      have hwx0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
      have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwu; linarith
      have htri : ‖u‖ - 1 ≤ ‖1 - u‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le u 1
      have h1u_lb : 1 ≤ ‖1 - u‖ := by linarith
      have h1u0 : 1 - u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1u_lb; linarith
      have hF1_eq : F1 w = (lConst 1 : ℂ) / (1 - u) := by
        dsimp only [F1]
        rw [hQ2_eq, hP2_eq, Polynomial.aeval_C, map_sub, Polynomial.aeval_one, map_mul,
          Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap]
        congr 1; dsimp only [u]; push_cast; ring
      have hps_eq : invPowerPartialSum sAux 1 w =
          -((lConst 1 : ℂ) / u + (lConst 1 : ℂ) / u ^ 2) := by
        rw [invPowerPartialSum_def, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [sAux, ↓reduceIte, Nat.one_ne_zero, c0, c1, pow_two]
        dsimp only [u]
        push_cast
        field_simp [hwx0, hm1_pos.ne', hl1_pos.ne']
      have hdiff : F1 w - invPowerPartialSum sAux 1 w = (lConst 1 : ℂ) / (u ^ 2 * (1 - u)) := by
        rw [hF1_eq, hps_eq]
        field_simp [hu0, h1u0]
        ring
      rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl1_pos,
        norm_mul, norm_pow]
      have hu_norm : ‖u‖ = ‖w‖ * (mConst 1 * lConst 1) := by
        dsimp only [u]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hm1_pos, abs_of_pos hl1_pos]
      have hpow_prod :
          (‖w‖ * (mConst 1 * lConst 1)) ^ 2 * (1 / 2 * (‖w‖ * (mConst 1 * lConst 1))) ≤
            ‖u‖ ^ 2 * ‖1 - u‖ := by
        have h1u' : 1 / 2 * ‖u‖ ≤ ‖1 - u‖ := by linarith
        rw [← hu_norm]
        exact mul_le_mul_of_nonneg_left h1u' (sq_nonneg _)
      have hden_pos : 0 < (‖w‖ * (mConst 1 * lConst 1)) ^ 2 *
          (1 / 2 * (‖w‖ * (mConst 1 * lConst 1))) := by positivity
      calc
        lConst 1 / (‖u‖ ^ 2 * ‖1 - u‖)
          ≤ lConst 1 / ((‖w‖ * (mConst 1 * lConst 1)) ^ 2 *
              (1 / 2 * (‖w‖ * (mConst 1 * lConst 1)))) :=
            div_le_div_of_nonneg_left hl1_pos.le hden_pos hpow_prod
        _ = (2 * lConst 1 / (mConst 1 * lConst 1) ^ 3) * ‖1 / w ^ 3‖ := by
            rw [norm_div, norm_one, norm_pow]
            field_simp [hm1_pos.ne', hl1_pos.ne', (show 0 < ‖w‖ by linarith).ne']
    have hpow_o : (fun w : ℂ ↦ 1 / w ^ 3) =o[ℱ] (fun w ↦ 1 / w ^ 2) := by
      rw [isLittleO_iff]; intro ε hε
      filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ε⁻¹))] with w hw1
      have h1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw1
      have h2 : ε⁻¹ ≤ ‖w‖ := le_trans (le_max_right _ _) hw1
      have hwpos : 0 < ‖w‖ := by linarith
      simp only [norm_div, norm_one, norm_pow]
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, one_div, one_div, mul_inv,
        mul_comm (‖w‖ ^ 2)⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε h2)
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg w) 2))
    exact hO.trans_isLittleO hpow_o
  have hs0 : s 0 = sAux 0 := hF1.unique_moments hF1_asymp hw 0 (by omega)
  have hs1 : s 1 = sAux 1 := hF1.unique_moments hF1_asymp hw 1 (by omega)
  simp only [sAux, ↓reduceIte, Nat.one_ne_zero, c0, c1] at hs0 hs1
  rw [posDefAtomM_succ, posDefAtomL_succ, posDefSeq_zero, hs0, hs1, inv_inv]
  refine ⟨rfl, ?_⟩
  field_simp [hm1_pos.ne', hl1_pos.ne']

private lemma posDefAtom_inverse_step :
    ∀ j : ℕ, ∀ (mConst lConst : ℕ → ℝ),
      (∀ r ≥ 1, 0 < mConst r ∧ 0 < lConst r) →
      ∀ (s : ℕ → ℝ), IsPosDefStieltjesSeq s →
        (∀ N ≥ 1,
          let m := fun r ↦ Polynomial.C (mConst r)
          let l := fun r ↦ Polynomial.C (lConst r)
          HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s (2 * N - 1)
            (fun w ↦ Polynomial.aeval w (stieltjesQPlus m l (2 * N)) /
              Polynomial.aeval w (stieltjesPPlus m l (2 * N)))) →
        posDefAtomM s (j + 1) = mConst (j + 1) ∧ posDefAtomL s (j + 1) = lConst (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro mConst lConst hpos s _ hF
    exact posDefAtom_inverse_one hpos (by simpa using hF 1 le_rfl)
  | succ j ih =>
    intro mConst lConst hpos s hs hF
    let ℱ := nontangentialFilter (Real.pi / 4)
    have hnb : ℱ.NeBot := nontangential_pi_four_spec.1
    have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := nontangential_pi_four_spec.2
    have h1 := posDefAtom_inverse_one hpos (by simpa using hF 1 le_rfl)
    let m : ℕ → Polynomial ℝ := fun r ↦ Polynomial.C (mConst r)
    let l : ℕ → Polynomial ℝ := fun r ↦ Polynomial.C (lConst r)
    let mConst' : ℕ → ℝ := fun r ↦ mConst (1 + r)
    let lConst' : ℕ → ℝ := fun r ↦ lConst (1 + r)
    let m' : ℕ → Polynomial ℝ := fun r ↦ Polynomial.C (mConst' r)
    let l' : ℕ → Polynomial ℝ := fun r ↦ Polynomial.C (lConst' r)
    have hpos' : ∀ r ≥ 1, 0 < mConst' r ∧ 0 < lConst' r := fun r hr ↦ hpos (1 + r) (by omega)
    have hml : ∀ r ≥ 1, mConst r ≠ 0 ∧ lConst r ≠ 0 := fun r hr ↦
      ⟨(hpos r hr).1.ne', (hpos r hr).2.ne'⟩
    have hml' : ∀ r ≥ 1, mConst' r ≠ 0 ∧ lConst' r ≠ 0 := fun r hr ↦
      ⟨(hpos' r hr).1.ne', (hpos' r hr).2.ne'⟩
    have hspec := posDef_sFrac_stepSpecs hs 1
    have hν0 := hspec.1 0 Nat.one_pos
    have hμ0 := hspec.2 0 Nat.one_pos
    simp only [sFracSeqBy_zero] at hν0 hμ0
    have hm1_eq : sFracAtomM s 1 = m 1 := by
      have hM := sFracAtomMOf_posDef s 1
      rw [sFracAtomMOf_succ, sFracSeqBy_zero] at hM
      rw [hM, h1.1]
    have hl1_eq : sFracAtomL s 1 0 = l 1 := by
      have hL := sFracAtomLOf_posDef hs 1
      rw [sFracAtomLOf_succ, sFracSeqBy_zero] at hL
      rw [hL, h1.2]
    have hF' : ∀ k ≥ 1,
        HasInvPowerAsymptotic ℱ id (posDefSeq s 1) (2 * k - 1)
          (fun w ↦ Polynomial.aeval w (stieltjesQPlus m' l' (2 * k)) /
            Polynomial.aeval w (stieltjesPPlus m' l' (2 * k))) := by
      intro k hk
      let Fk1 : ℂ → ℂ := fun w ↦
        Polynomial.aeval w (stieltjesQPlus m l (2 * (k + 1))) /
          Polynomial.aeval w (stieltjesPPlus m l (2 * (k + 1)))
      let Fk' : ℂ → ℂ := fun w ↦
        Polynomial.aeval w (stieltjesQPlus m' l' (2 * k)) /
          Polynomial.aeval w (stieltjesPPlus m' l' (2 * k))
      obtain ⟨f₃, hf₃_asymp, hf₃_eq⟩ :=
        (hasInvPowerAsymptotic_sStep_succ_iff hw hν0.1 (by omega : 2 * (1 + 0) ≤ 2 * (k + 1) - 1)
          hν0.2.1 hν0.2.2 hμ0.1 hμ0.2).mp (hF (k + 1) (by omega))
      rw [show 2 * (k + 1) - 1 - 2 * (1 + 0) = 2 * k - 1 by omega, ← posDefSeq_zero s,
        ← posDefSeq_succ] at hf₃_asymp
      have hdeg := stieltjesPlus_const_natDegree hml
      have hdeg' := stieltjesPlus_const_natDegree hml'
      have hPk1_ne : stieltjesPPlus m l (2 * (k + 1)) ≠ 0 := (hdeg.1 (k + 1)).2.1
      have hPk'_ne : stieltjesPPlus m' l' (2 * k) ≠ 0 := (hdeg'.1 k).2.1
      have hPk'_deg : 1 ≤ (stieltjesPPlus m' l' (2 * k)).natDegree := by
        rw [(hdeg'.1 k).1]; exact hk
      have hQk'_deg :
          (stieltjesQPlus m' l' (2 * k)).natDegree < (stieltjesPPlus m' l' (2 * k)).natDegree := by
        rw [(hdeg'.1 k).1]; exact (hdeg'.1 k).2.2 hk
      have hFk'_o1 : Fk' =o[ℱ] (fun _ : ℂ ↦ (1 : ℂ)) :=
        tendsto_zero_of_hasInvPowerAsymptotic hw
          (hasInvPowerAsymptotic_aeval_div hPk'_deg hQk'_deg (2 * k - 1))
      have hFk'_tendsto : Tendsto Fk' ℱ (𝓝 0) := (isLittleO_one_iff ℂ).mp hFk'_o1
      have hl1_pos : 0 < lConst 1 := (hpos 1 le_rfl).2
      have hm1_pos : 0 < mConst 1 := (hpos 1 le_rfl).1
      have hl_add_lim : Tendsto (fun w ↦ (lConst 1 : ℂ) + Fk' w) ℱ (𝓝 (lConst 1 : ℂ)) := by
        simpa using (tendsto_const_nhds (x := (lConst 1 : ℂ))).add hFk'_tendsto
      have hl_add_ne : ∀ᶠ w in ℱ, Polynomial.aeval w (l 1) + Fk' w ≠ 0 := by
        filter_upwards [hl_add_lim.eventually_ne (Complex.ofReal_ne_zero.mpr hl1_pos.ne')]
          with w hw0
        simpa [l] using hw0
      have hinv_norm_lim :
          Tendsto (fun w ↦ ‖((lConst 1 : ℂ) + Fk' w)⁻¹‖) ℱ (𝓝 ‖((lConst 1 : ℂ)⁻¹)‖) :=
        (hl_add_lim.inv₀ (Complex.ofReal_ne_zero.mpr hl1_pos.ne')).norm
      have hm_add_ne : ∀ᶠ w in ℱ,
          -w * Polynomial.aeval w (m 1) + (Polynomial.aeval w (l 1) + Fk' w)⁻¹ ≠ 0 := by
        let B : ℝ := ‖((lConst 1 : ℂ)⁻¹)‖ + 1
        filter_upwards [(tendsto_order.mp hinv_norm_lim).2 B (by linarith),
          hw.eventually (eventually_gt_atTop (B / mConst 1))] with w hwB hwm h0
        have h1 : ‖w * (mConst 1 : ℂ)‖ =
            ‖((lConst 1 : ℂ) + Fk' w)⁻¹‖ := by
          have h0' : w * (mConst 1 : ℂ) = ((lConst 1 : ℂ) + Fk' w)⁻¹ := by
            simp only [m, l, Polynomial.aeval_C, Complex.coe_algebraMap] at h0
            linear_combination -h0
          rw [h0']
        have h2 : B < ‖w * (mConst 1 : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm1_pos]
          exact (div_lt_iff₀ hm1_pos).mp hwm
        linarith
      have hev : f₃ =ᶠ[ℱ] Fk' := by
        filter_upwards [hf₃_eq, poly_aeval_eventually_ne_zero hw hPk1_ne,
          poly_aeval_eventually_ne_zero hw hPk'_ne, hl_add_ne, hm_add_ne]
          with w ⟨_, _, hw_f3⟩ hP1 hP' hd2 hd1
        have hFk1_mob : (Fk1 w : OnePoint ℂ) =
            mobiusAct (resolventMatrix m l (2 * (1 + k)) w) ((0 : ℂ) : OnePoint ℂ) := by
          rw [show (1 + k : ℕ) = k + 1 by omega, resolventMatrix_even m l (by omega : 1 ≤ k + 1),
            mobiusAct_coe_eq_div (by simpa using hP1)]
          simp [Fk1]
        have hFk'_mob : (Fk' w : OnePoint ℂ) =
            mobiusAct (resolventMatrix m' l' (2 * k) w) ((0 : ℂ) : OnePoint ℂ) := by
          rw [resolventMatrix_even m' l' hk, mobiusAct_coe_eq_div (by simpa using hP')]
          simp [Fk']
        have hprod :
            (Fk1 w : OnePoint ℂ) =
              mobiusAct (stepMatrixM (m 1) w * stepMatrixL (l 1) w) (Fk' w : OnePoint ℂ) := by
          rw [hFk1_mob, resolventMatrix_even_add m l 1 k w, resolventMatrix_two_eq,
            mobiusAct_mul (by simp), ← hFk'_mob]
        rw [mobiusAct_stepM_stepL_coe' hd2 hd1, OnePoint.coe_eq_coe] at hprod
        have hprod' :
            Polynomial.aeval w (stieltjesQPlus m l (2 * (k + 1))) /
                Polynomial.aeval w (stieltjesPPlus m l (2 * (k + 1))) =
              (-w * Polynomial.aeval w (m 1) + (Polynomial.aeval w (l 1) + Fk' w)⁻¹)⁻¹ :=
          hprod
        rw [hw_f3, hm1_eq, hl1_eq]
        change (w * Polynomial.aeval w (m 1) +
            (Polynomial.aeval w (stieltjesQPlus m l (2 * (k + 1))) /
              Polynomial.aeval w (stieltjesPPlus m l (2 * (k + 1))))⁻¹)⁻¹ -
          Polynomial.aeval w (l 1) = Fk' w
        rw [hprod', inv_inv]
        have hsolve : (-w * Polynomial.aeval w (m 1) + (Polynomial.aeval w (l 1) + Fk' w)⁻¹ +
            w * Polynomial.aeval w (m 1))⁻¹ - Polynomial.aeval w (l 1) = Fk' w := by
          have hsimp : -w * Polynomial.aeval w (m 1) + (Polynomial.aeval w (l 1) + Fk' w)⁻¹ +
              w * Polynomial.aeval w (m 1) = (Polynomial.aeval w (l 1) + Fk' w)⁻¹ := by ring
          rw [hsimp, inv_inv]
          ring
        rw [add_comm (w * Polynomial.aeval w (m 1))]
        exact hsolve
      exact hf₃_asymp.eventuallyEq hev
    have hrec := ih mConst' lConst' hpos' (posDefSeq s 1) (isPosDefStieltjesSeq_posDefSeq hs 1) hF'
    have hM_eq : posDefAtomM s (j + 2) = posDefAtomM (posDefSeq s 1) (j + 1) := by
      rw [posDefAtomM_succ, posDefAtomM_succ, posDefSeq_add, show 1 + j = j + 1 by omega]
    have hL_eq : posDefAtomL s (j + 2) = posDefAtomL (posDefSeq s 1) (j + 1) := by
      rw [posDefAtomL_succ, posDefAtomL_succ, posDefSeq_add, show 1 + j = j + 1 by omega]
    rw [hM_eq, hL_eq]
    simpa [mConst', lConst', show 1 + (j + 1) = j + 2 by omega] using hrec

/-- Every `j ≥ 1` recovers `posDefAtomM (inverseMomentSeq mConst lConst) j = mConst j` and
`posDefAtomL (inverseMomentSeq mConst lConst) j = lConst j` from positive atom sequences
`0 < mConst r ∧ 0 < lConst r`. -/
theorem posDefAtom_inverseMomentSeq {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {j : ℕ} (hj : 1 ≤ j) :
    posDefAtomM (inverseMomentSeq mConst lConst) j = mConst j ∧
      posDefAtomL (inverseMomentSeq mConst lConst) j = lConst j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact posDefAtom_inverse_step k mConst lConst hpos (inverseMomentSeq mConst lConst)
    (isPosDefStieltjesSeq_inverseMomentSeq hpos)
    fun N hN ↦ hasInvPowerAsymptotic_inverseMomentSeq hpos hN

end AtomMatch

end Papers.arxiv_2501_05853

end
end

