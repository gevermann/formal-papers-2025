module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs
public import Papers.arxiv_2511_14127.Prelim

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Modular Anticoncentration (Section 3.3 & Appendix C.2)

This module proves Lemma 3.7 (`lem:anticoncentration_after_coupling_all`, Appendix C.2),
unconditionally under standard Lean axioms.

## Main results

- `anticoncentration_after_coupling_all`: Lemma 3.7 (`lem:anticoncentration_after_coupling_all`,
  Appendix C.2).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-- Helper: Fourier lower bound on `dist D0 D1` where `D0 = |V| mod q` and `D1 = (1 + |V|) mod q`
for `V ~ biasedProduct m γ` (`app.tex:234-273`). -/
private theorem dist_weightMod_shift_pos {m q : ℕ} (hq2 : 2 ≤ q) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq_cond : 3 ≤ q ∨ γ ≠ 1 / 2) :
    0 < dist ((biasedProduct m γ hγ0.le hγ1.le).map
          (fun v : BitString m => (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q)))
        ((biasedProduct m γ hγ0.le hγ1.le).map
          (fun v : BitString m => (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))) := by
  let D0 := (biasedProduct m γ hγ0.le hγ1.le).map
    (fun v : BitString m => (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
  let D1 := (biasedProduct m γ hγ0.le hγ1.le).map
    (fun v : BitString m => (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
  let ωq : ℂ := Complex.exp ((2 * Real.pi / (q : ℝ) : ℝ) * Complex.I)
  have hω_pow : ωq ^ q = 1 := by
    simp only [ωq, ← Complex.exp_nat_mul]
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hqne
    have harg : (q : ℂ) * ((2 * Real.pi / (q : ℝ) : ℝ) * Complex.I) =
        (2 * Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_mod : ∀ k : ℕ, ωq ^ (k % q) = ωq ^ k := by
    intro k
    have hdiv := Nat.div_add_mod k q
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hω_pow, one_pow, one_mul]
  let E0 : ℂ := ∑ c : Fin q, ((D0 c).toReal : ℂ) * ωq ^ c.1
  let E1 : ℂ := ∑ c : Fin q, ((D1 c).toReal : ℂ) * ωq ^ c.1
  -- Upper bound `‖E0 - E1‖ ≤ 2 * dist D0 D1`.
  have hQ_ub : ‖E0 - E1‖ ≤ 2 * dist D0 D1 := by
    have hsub : E0 - E1 = ∑ c : Fin q, (((D0 c).toReal - (D1 c).toReal : ℝ) : ℂ) * ωq ^ c.1 := by
      simp only [E0, E1, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
    rw [hsub, dist_eq]
    have htri := norm_sum_le (Finset.univ : Finset (Fin q))
      (fun c => (((D0 c).toReal - (D1 c).toReal : ℝ) : ℂ) * ωq ^ c.1)
    have hnorm_ω : ‖ωq‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hterm : ∀ c : Fin q,
        ‖(((D0 c).toReal - (D1 c).toReal : ℝ) : ℂ) * ωq ^ c.1‖ =
          |(D0 c).toReal - (D1 c).toReal| := fun c => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm_ω, one_pow, mul_one]
    simp_rw [hterm] at htri
    linarith
  -- Compute `E0 = (1 - γ + γ ωq)^m` and `E1 = ωq * (1 - γ + γ ωq)^m`.
  have hpush0 : E0 = ∑ v : BitString m, ((biasedProduct m γ hγ0.le hγ1.le v).toReal : ℂ) *
      ωq ^ weight v := by
    simp only [E0, D0]
    have hmap : ∀ c : Fin q, ((((biasedProduct m γ hγ0.le hγ1.le).map
          (fun v : BitString m => (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q))) c).toReal :
            ℂ) =
        ∑ v ∈ Finset.univ.filter (fun v : BitString m =>
            (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = c),
          ((biasedProduct m γ hγ0.le hγ1.le v).toReal : ℂ) := by
      intro c
      rw [_root_.PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · simp
    simp_rw [hmap, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun v : BitString m => (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun v hv => ?_))
    have hvc : weight v % q = c.1 := congrArg Fin.val (Finset.mem_filter.mp hv).2
    rw [← hvc, hω_mod]
  have hE0 : E0 = ((1 - γ : ℝ) + (γ : ℂ) * ωq) ^ m := by
    rw [hpush0]
    have hfac : ∀ v : BitString m,
        ((biasedProduct m γ hγ0.le hγ1.le v).toReal : ℂ) * ωq ^ weight v =
        ∏ i : Fin m, ((biasedBit γ hγ0.le hγ1.le (v i)).toReal : ℂ) * ωq ^ (v i).toNat := by
      intro v
      rw [biasedProduct_apply_prod, ENNReal.toReal_prod, Complex.ofReal_prod, weight_eq_sum_toNat,
        ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
      ((biasedBit γ hγ0.le hγ1.le b).toReal : ℂ) * ωq ^ b.toNat)]
    have hcoord : ∀ _i : Fin m,
        ∑ b : Bool, ((biasedBit γ hγ0.le hγ1.le b).toReal : ℂ) * ωq ^ b.toNat =
          ((1 - γ : ℝ) : ℂ) + (γ : ℂ) * ωq := fun _ => by
      rw [Fintype.sum_bool]
      simp [biasedBit_apply_toReal, add_comm]
    rw [Finset.prod_congr rfl (fun i _ => hcoord i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hE1 : E1 = ωq * E0 := by
    have hpush : E1 = ∑ v : BitString m, ((biasedProduct m γ hγ0.le hγ1.le v).toReal : ℂ) *
        (ωq * ωq ^ weight v) := by
      simp only [E1, D1]
      have hmap : ∀ c : Fin q, ((((biasedProduct m γ hγ0.le hγ1.le).map
            (fun v : BitString m =>
              (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))) c).toReal : ℂ) =
          ∑ v ∈ Finset.univ.filter (fun v : BitString m =>
              (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = c),
            ((biasedProduct m γ hγ0.le hγ1.le v).toReal : ℂ) := by
        intro c
        rw [_root_.PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
          Complex.ofReal_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h3.symm h1
        · simp
      simp_rw [hmap, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun v : BitString m => (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun v hv => ?_))
      have hvc : (1 + weight v) % q = c.1 := congrArg Fin.val (Finset.mem_filter.mp hv).2
      rw [← hvc, hω_mod, pow_add, pow_one]
    rw [hpush, hpush0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  -- Show `‖E0 - E1‖ = ‖1 - ωq‖ * ‖(1 - γ) + γ ωq‖^m > 0`.
  have hQ_pos : 0 < ‖E0 - E1‖ := by
    have hfac : E0 - E1 = (1 - ωq) * ((1 - γ : ℝ) + (γ : ℂ) * ωq) ^ m := by
      rw [hE1, hE0]; ring
    rw [hfac, norm_mul, norm_pow]
    have h1 : 0 < ‖1 - ωq‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro hEq
      have hre := congrArg Complex.re hEq
      simp only [Complex.one_re, ωq, Complex.exp_ofReal_mul_I_re] at hre
      have hcos_lt : Real.cos (2 * Real.pi / (q : ℝ)) < 1 := by
        have hsin_sq : 0 < Real.sin (Real.pi / (q : ℝ)) ^ 2 := by
          refine sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
          exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < q by omega))
        have h2 := Real.cos_two_mul' (Real.pi / (q : ℝ))
        have hcs := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
        have harg : 2 * (Real.pi / (q : ℝ)) = 2 * Real.pi / (q : ℝ) := by ring
        rw [harg] at h2
        linarith
      linarith
    have h2 : 0 < ‖((1 - γ : ℝ) : ℂ) + (γ : ℂ) * ωq‖ := by
      rw [norm_pos_iff]
      intro hEq
      have hns := congrArg Complex.normSq hEq
      rw [Complex.normSq_zero, Complex.normSq_apply] at hns
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im, zero_add, add_zero, ωq] at hns
      have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi / (q : ℝ))
      have h2m := Real.cos_two_mul' (Real.pi / (q : ℝ))
      have hcs2 := Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ))
      have harg : 2 * (Real.pi / (q : ℝ)) = 2 * Real.pi / (q : ℝ) := by ring
      rw [harg] at h2m
      have hcos_eq : Real.cos (2 * Real.pi / (q : ℝ)) =
          1 - 2 * Real.sin (Real.pi / (q : ℝ)) ^ 2 := by linarith
      have hsq_eq :
          (1 - γ + γ * Real.cos (2 * Real.pi / (q : ℝ))) *
            (1 - γ + γ * Real.cos (2 * Real.pi / (q : ℝ))) +
          (γ * Real.sin (2 * Real.pi / (q : ℝ))) *
            (γ * Real.sin (2 * Real.pi / (q : ℝ))) =
          (1 - γ) ^ 2 + 2 * γ * (1 - γ) * Real.cos (2 * Real.pi / (q : ℝ)) +
          γ ^ 2 * (Real.sin (2 * Real.pi / (q : ℝ)) ^ 2 +
            Real.cos (2 * Real.pi / (q : ℝ)) ^ 2) := by ring
      rw [hsq_eq, hcs, mul_one, hcos_eq] at hns
      have hval : 1 - 4 * γ * (1 - γ) * Real.sin (Real.pi / (q : ℝ)) ^ 2 = 0 := by linarith
      rcases hq_cond with hq3 | hγ_ne
      · have hsin_lt : Real.sin (Real.pi / (q : ℝ)) ^ 2 < 1 := by
          have hlt : Real.pi / (q : ℝ) < Real.pi / 2 :=
            div_lt_div_of_pos_left Real.pi_pos (by norm_num)
              (by exact_mod_cast (show 2 < q by omega))
          have hcos_pos : 0 < Real.cos (Real.pi / (q : ℝ)) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
              show 0 < Real.pi / (q : ℝ) by positivity], hlt⟩
          nlinarith [sq_pos_of_pos hcos_pos]
        have h4γ : 4 * γ * (1 - γ) ≤ 1 := by nlinarith [sq_nonneg (2 * γ - 1)]
        nlinarith [sq_nonneg (Real.sin (Real.pi / (q : ℝ)))]
      · have h4γ : 4 * γ * (1 - γ) < 1 := by
          have hne : 2 * γ - 1 ≠ 0 := fun h => hγ_ne (by linarith)
          nlinarith [sq_pos_of_ne_zero hne]
        have hsin_le : Real.sin (Real.pi / (q : ℝ)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (q : ℝ)),
            sq_nonneg (Real.cos (Real.pi / (q : ℝ)))]
        nlinarith [mul_pos hγ0 (sub_pos.mpr hγ1), sq_nonneg (Real.sin (Real.pi / (q : ℝ)))]
    exact mul_pos h1 (pow_pos h2 m)
  linarith

/-- Lemma 3.7 (`lem:anticoncentration_after_coupling_all`, Appendix C.2):
for `(X, Y, Z, W)` with `X, Z ∈ Bool`, `Y, W ∈ BitString (t - 1)` (`t ≥ 1`), if `(X, Y)` and
`(Z, W)` each have distribution `U_γ^t` (`γ ∈ (0, 1)`), `X` is independent of `(Z, W)`, and `Z`
is independent of `(X, Y)`, then `Pr[X + |Y| ≡ Z + |W| (mod q)] < 1` whenever `q ≥ min(3, t + 1)`
(and also for `q ≥ 2` when `γ ≠ 1/2`). -/
theorem anticoncentration_after_coupling_all {t q : ℕ} (ht : 1 ≤ t)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hq : min 3 (t + 1) ≤ q ∨ (2 ≤ q ∧ γ ≠ 1 / 2))
    (P : PMF ((Bool × BitString (t - 1)) × (Bool × BitString (t - 1))))
    (hXY : P.map Prod.fst =
      (biasedBit γ hγ0.le hγ1.le).bind (fun x =>
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun y => (x, y))))
    (hZW : P.map Prod.snd =
      (biasedBit γ hγ0.le hγ1.le).bind (fun z =>
        (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun w => (z, w))))
    (hX_indep : ∀ (x : Bool) (zw : Bool × BitString (t - 1)),
      (P.map (fun p => (p.1.1, p.2)) (x, zw)).toReal =
        (biasedBit γ hγ0.le hγ1.le x).toReal * (P.map Prod.snd zw).toReal)
    (hZ_indep : ∀ (z : Bool) (xy : Bool × BitString (t - 1)),
      (P.map (fun p => (p.2.1, p.1)) (z, xy)).toReal =
        (biasedBit γ hγ0.le hγ1.le z).toReal * (P.map Prod.fst xy).toReal) :
    (P.toOuterMeasure {p | (p.1.1.toNat + weight p.1.2) % q =
      (p.2.1.toNat + weight p.2.2) % q}).toReal < 1 := by
  classical
  have hq2 : 2 ≤ q := by rcases hq with h | ⟨h, _⟩ <;> omega
  -- Helper: joint distribution of `(X, Z)` is independent `biasedBit γ × biasedBit γ`.
  have hXZ : ∀ x z : Bool,
      (P.map (fun p => (p.1.1, p.2.1)) (x, z)).toReal =
        (biasedBit γ hγ0.le hγ1.le x).toReal * (biasedBit γ hγ0.le hγ1.le z).toReal := by
    intro x z
    have hmap : P.map (fun p => (p.1.1, p.2.1)) =
        (P.map (fun p => (p.1.1, p.2))).map (fun r => (r.1, r.2.1)) := by
      rw [_root_.PMF.map_comp]; rfl
    rw [hmap, _root_.PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact _root_.PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    have hsum_eq : (∑ r : Bool × (Bool × BitString (t - 1)),
          (@ite ℝ≥0∞ ((x, z) = (r.1, r.2.1)) (Classical.propDecidable _)
            (P.map (fun p => (p.1.1, p.2)) r) 0).toReal) =
        ∑ w : BitString (t - 1), (P.map (fun p => (p.1.1, p.2)) (x, (z, w))).toReal := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
        · refine Finset.sum_congr rfl (fun w _ => by simp)
        · intro z' _ hz'; refine Finset.sum_eq_zero (fun w _ => ?_)
          have hne : (x, z) ≠ (x, z') := fun h => hz' (congrArg Prod.snd h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun zw _ => ?_)
        have hne : (x, z) ≠ (x', zw.1) := fun h => hx' (congrArg Prod.fst h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    simp_rw [hX_indep, ← Finset.mul_sum, hZW]
    congr 1
    have hzw_sum : ∑ w : BitString (t - 1),
        (((biasedBit γ hγ0.le hγ1.le).bind (fun z' =>
          (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun w' => (z', w')))) (z, w)).toReal =
        (biasedBit γ hγ0.le hγ1.le z).toReal := by
      have hpt : ∀ w : BitString (t - 1),
          (((biasedBit γ hγ0.le hγ1.le).bind (fun z' =>
            (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun w' => (z', w')))) (z, w)).toReal =
          (biasedBit γ hγ0.le hγ1.le z).toReal *
            (biasedProduct (t - 1) γ hγ0.le hγ1.le w).toReal := by
        intro w
        rw [_root_.PMF.bind_apply, tsum_fintype, Finset.sum_eq_single z]
        · rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single w]
          · simp [ENNReal.toReal_mul]
          · intro w' _ hw'; simp [Ne.symm hw']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z' _ hz'
          rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_zero (fun w' _ => by
            have : (z, w) ≠ (z', w') := fun h => hz' (congrArg Prod.fst h).symm
            simp [this]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpt, ← Finset.mul_sum]
      have h1 := _root_.PMF.tsum_coe (biasedProduct (t - 1) γ hγ0.le hγ1.le)
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
      rw [h2, mul_one]
    exact hzw_sum
  have h10_pos : 0 < (P.map (fun p => (p.1.1, p.2.1)) (false, true)).toReal := by
    rw [hXZ, biasedBit_apply_toReal, biasedBit_apply_toReal]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mul_pos (sub_pos.mpr hγ1) hγ0
  -- Case `t = 1`: `Y, W` have weight `0`, so event is `X = Z`, which misses `(false, true)`.
  by_cases ht1 : t = 1
  · subst ht1
    have hw0 : ∀ y : BitString 0, weight y = 0 := fun y => by simp [weight_eq_sum_toNat]
    have hdisj : (P.toOuterMeasure {p | (p.1.1.toNat + weight p.1.2) % q =
          (p.2.1.toNat + weight p.2.2) % q}).toReal +
        (P.map (fun p => (p.1.1, p.2.1)) (false, true)).toReal ≤ 1 := by
      have hsum1 : ∑ p, (P p).toReal = 1 := by
        have h1 := _root_.PMF.tsum_coe P
        rw [tsum_fintype] at h1
        have h2 := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
      rw [toOuterMeasure_apply_toReal, _root_.PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        ← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases hft : (false, true) = (p.1.1, p.2.1)
      · have hp1 : p.1.1 = false := (congrArg Prod.fst hft).symm
        have hp2 : p.2.1 = true := (congrArg Prod.snd hft).symm
        have hne : (p.1.1.toNat + weight p.1.2) % q ≠ (p.2.1.toNat + weight p.2.2) % q := by
          simp only [hp1, hp2, hw0, Bool.toNat_false, Bool.toNat_true, add_zero, Nat.zero_mod,
            Nat.mod_eq_of_lt (show 1 < q by omega)]
          omega
        simp [Set.mem_ofPred_eq, hne, hft]
      · simp only [hft, ↓reduceIte, ENNReal.toReal_zero, add_zero]
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    linarith
  -- Case `t ≥ 2`: `min 3 (t + 1) = 3`, so `3 ≤ q ∨ γ ≠ 1/2`.
  have hq_cond : 3 ≤ q ∨ γ ≠ 1 / 2 := by
    rcases hq with h | ⟨_, h⟩
    · left; omega
    · right; exact h
  let D0 := (biasedProduct (t - 1) γ hγ0.le hγ1.le).map
    (fun v : BitString (t - 1) => (⟨weight v % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
  let D1 := (biasedProduct (t - 1) γ hγ0.le hγ1.le).map
    (fun v : BitString (t - 1) => (⟨(1 + weight v) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))
  have hdist_pos : 0 < dist D0 D1 := dist_weightMod_shift_pos hq2 hγ0 hγ1 hq_cond
  obtain ⟨_, E, hE⟩ := tvdist_eq_max_event D0 D1
  let p01 : ℝ := (biasedBit γ hγ0.le hγ1.le false).toReal * (biasedBit γ hγ0.le hγ1.le true).toReal
  have hp01_pos : 0 < p01 := by
    simp only [p01, biasedBit_apply_toReal, Bool.false_eq_true, ↓reduceIte]
    exact mul_pos (sub_pos.mpr hγ1) hγ0
  -- Compute `Pr[X = false ∧ Z = true ∧ |Y| % q ∈ E] = p01 * D0(E)`.
  have hmargY : (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
        (⟨weight p.1.2 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal =
      p01 * (D0.toOuterMeasure E).toReal := by
    have h1 : (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
          (⟨weight p.1.2 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal =
        ∑ y : BitString (t - 1),
          if (⟨weight y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
            (P.map (fun p => (p.2.1, p.1)) (true, (false, y))).toReal else 0 := by
      rw [toOuterMeasure_apply_toReal]
      have hmap_pt : ∀ y : BitString (t - 1),
          (P.map (fun p => (p.2.1, p.1)) (true, (false, y))).toReal =
          ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
            if p.1.1 = false ∧ p.2.1 = true ∧ p.1.2 = y then (P p).toReal else 0 := by
        intro y
        rw [_root_.PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have hiff : ((true, (false, y)) = (p.2.1, p.1)) ↔
            (p.1.1 = false ∧ p.2.1 = true ∧ p.1.2 = y) := by
          rcases p with ⟨⟨x, y'⟩, ⟨z, w⟩⟩; simp [eq_comm, and_left_comm]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · simp
      simp_rw [hmap_pt]
      have hrew : ∀ y : BitString (t - 1),
          (if (⟨weight y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
            ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
              if p.1.1 = false ∧ p.2.1 = true ∧ p.1.2 = y then (P p).toReal else 0 else 0) =
          ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
            if p.1.1 = false ∧ p.2.1 = true ∧ p.1.2 = y ∧
              (⟨weight y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
              (P p).toReal else 0 := by
        intro y
        by_cases hy : (⟨weight y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E <;> simp [hy]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_eq_single p.1.2]
      · split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨h1.1, h1.2.1, rfl, h1.2.2⟩ h2
        · exact absurd ⟨h3.1, h3.2.1, h3.2.2.2⟩ h1
        · rfl
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hterm : ∀ y : BitString (t - 1),
        (P.map (fun p => (p.2.1, p.1)) (true, (false, y))).toReal =
        p01 * (biasedProduct (t - 1) γ hγ0.le hγ1.le y).toReal := by
      intro y
      rw [hZ_indep, hXY]
      have hxy : (((biasedBit γ hγ0.le hγ1.le).bind (fun x =>
            (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun y' => (x, y'))))
              (false, y)).toReal =
          (biasedBit γ hγ0.le hγ1.le false).toReal *
            (biasedProduct (t - 1) γ hγ0.le hγ1.le y).toReal := by
        rw [_root_.PMF.bind_apply, tsum_fintype, Finset.sum_eq_single false]
        · rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
          · simp [ENNReal.toReal_mul]
          · intro y' _ hy'; simp [Ne.symm hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'
          rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_zero (fun y' _ => by
            have : (false, y) ≠ (x', y') := fun h => hx' (congrArg Prod.fst h).symm
            simp [this]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hxy]; simp only [p01]; ring
    simp_rw [hterm]
    rw [show (D0.toOuterMeasure E).toReal =
      ∑ y : BitString (t - 1),
        if (⟨weight y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
          (biasedProduct (t - 1) γ hγ0.le hγ1.le y).toReal else 0 by
      simp only [D0, _root_.PMF.toOuterMeasure_map_apply, toOuterMeasure_apply_toReal,
        Set.mem_preimage]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  -- Symmetrically, `Pr[X = false ∧ Z = true ∧ (1 + |W|) % q ∈ E] = p01 * D1(E)`.
  have hmargW : (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
        (⟨(1 + weight p.2.2) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal =
      p01 * (D1.toOuterMeasure E).toReal := by
    have h1 : (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
          (⟨(1 + weight p.2.2) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal =
        ∑ w : BitString (t - 1),
          if (⟨(1 + weight w) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
            (P.map (fun p => (p.1.1, p.2)) (false, (true, w))).toReal else 0 := by
      rw [toOuterMeasure_apply_toReal]
      have hmap_pt : ∀ w : BitString (t - 1),
          (P.map (fun p => (p.1.1, p.2)) (false, (true, w))).toReal =
          ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
            if p.1.1 = false ∧ p.2.1 = true ∧ p.2.2 = w then (P p).toReal else 0 := by
        intro w
        rw [_root_.PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have hiff : ((false, (true, w)) = (p.1.1, p.2)) ↔
            (p.1.1 = false ∧ p.2.1 = true ∧ p.2.2 = w) := by
          rcases p with ⟨⟨x, y⟩, ⟨z, w'⟩⟩; simp [eq_comm]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · simp
      simp_rw [hmap_pt]
      have hrew : ∀ w : BitString (t - 1),
          (if (⟨(1 + weight w) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
            ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
              if p.1.1 = false ∧ p.2.1 = true ∧ p.2.2 = w then (P p).toReal else 0 else 0) =
          ∑ p : (Bool × BitString (t - 1)) × (Bool × BitString (t - 1)),
            if p.1.1 = false ∧ p.2.1 = true ∧ p.2.2 = w ∧
              (⟨(1 + weight w) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
              (P p).toReal else 0 := by
        intro w
        by_cases hw : (⟨(1 + weight w) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E <;> simp [hw]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_eq_single p.2.2]
      · split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨h1.1, h1.2.1, rfl, h1.2.2⟩ h2
        · exact absurd ⟨h3.1, h3.2.1, h3.2.2.2⟩ h1
        · rfl
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hterm : ∀ w : BitString (t - 1),
        (P.map (fun p => (p.1.1, p.2)) (false, (true, w))).toReal =
        p01 * (biasedProduct (t - 1) γ hγ0.le hγ1.le w).toReal := by
      intro w
      rw [hX_indep, hZW]
      have hzw : (((biasedBit γ hγ0.le hγ1.le).bind (fun z =>
            (biasedProduct (t - 1) γ hγ0.le hγ1.le).map (fun w' => (z, w'))))
              (true, w)).toReal =
          (biasedBit γ hγ0.le hγ1.le true).toReal *
            (biasedProduct (t - 1) γ hγ0.le hγ1.le w).toReal := by
        rw [_root_.PMF.bind_apply, tsum_fintype, Finset.sum_eq_single true]
        · rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single w]
          · simp [ENNReal.toReal_mul]
          · intro w' _ hw'; simp [Ne.symm hw']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z' _ hz'
          rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_zero (fun w' _ => by
            have : (true, w) ≠ (z', w') := fun h => hz' (congrArg Prod.fst h).symm
            simp [this]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hzw]; simp only [p01]; ring
    simp_rw [hterm]
    rw [show (D1.toOuterMeasure E).toReal =
      ∑ w : BitString (t - 1),
        if (⟨(1 + weight w) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E then
          (biasedProduct (t - 1) γ hγ0.le hγ1.le w).toReal else 0 by
      simp only [D1, _root_.PMF.toOuterMeasure_map_apply, toOuterMeasure_apply_toReal,
        Set.mem_preimage]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring)
  -- Finally, `Pr[congruent] + (Pr[X=0, Z=1, |Y|%q ∈ E] - Pr[X=0, Z=1, (1+|W|)%q ∈ E]) ≤ 1`!
  have hfinal : (P.toOuterMeasure {p | (p.1.1.toNat + weight p.1.2) % q =
        (p.2.1.toNat + weight p.2.2) % q}).toReal +
      (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
        (⟨weight p.1.2 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal -
      (P.toOuterMeasure {p | p.1.1 = false ∧ p.2.1 = true ∧
        (⟨(1 + weight p.2.2) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E}).toReal ≤ 1 := by
    have hsum1 : ∑ p, (P p).toReal = 1 := by
      have h1 := _root_.PMF.tsum_coe P
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← hsum1]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have hnn : 0 ≤ (P p).toReal := ENNReal.toReal_nonneg
    by_cases hcong : (p.1.1.toNat + weight p.1.2) % q = (p.2.1.toNat + weight p.2.2) % q
    · by_cases hft : p.1.1 = false ∧ p.2.1 = true
      · have hmod_eq : weight p.1.2 % q = (1 + weight p.2.2) % q := by
          simpa [hft.1, hft.2] using hcong
        have hfin_eq : (⟨weight p.1.2 % q, Nat.mod_lt _ (by omega)⟩ : Fin q) =
            ⟨(1 + weight p.2.2) % q, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod_eq
        by_cases hE_mem : (⟨(1 + weight p.2.2) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ∈ E
        · simp only [Set.mem_ofPred_eq, hcong, ↓reduceIte]
          simp only [hfin_eq, hft.1, hft.2, hE_mem, and_self, ↓reduceIte]
          linarith
        · simp only [Set.mem_ofPred_eq, hcong, ↓reduceIte]
          simp only [hfin_eq, hft.1, hft.2, hE_mem, and_false, ↓reduceIte]
          linarith
      · simp only [Set.mem_ofPred_eq, hcong, ↓reduceIte]
        have hnot : ∀ P' : Prop, ¬(p.1.1 = false ∧ p.2.1 = true ∧ P') := fun _ h => hft ⟨h.1, h.2.1⟩
        simp only [hnot, ↓reduceIte]
        linarith
    · simp only [Set.mem_ofPred_eq, hcong, ↓reduceIte, zero_add]
      split_ifs <;> linarith
  rw [hmargY, hmargW] at hfinal
  nlinarith

end

end Papers.arxiv_2511_14127
