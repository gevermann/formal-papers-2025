module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.MixingGroupsCore
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.KWiseIndependent
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudorandom generators for finite mixing groups

This module proves `thm_fooling_mixing_groups` (`thm:fooling-mixing-groups`, Sections 2 & 5): for
any finite mixing group `G`, there is an explicit any-order PRG for length-`n` group programs over
`G` with seed length `O_G(log(n / ε) * log(1 / ε))`, combining `claim_closeness`,
`claim_irreps_mixing`, `exists_almostKWiseIndep_generator`, `exists_kWiseIndependentHash`,
`lem_k_wise_tail`, and the isolated-bucket collision bounds from `MixingGroupsCore`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Moment-method selector concentration helper -/

private lemma mixing_bad_sel_le {n sSel L_n ℓ m_mom : ℕ}
    (hℓ_pos : 0 < ℓ) (hm_mom_pos : 1 ≤ m_mom) (h64 : 64 * m_mom = ℓ)
    (genSel : BitString sSel → Fin n → Fin (2 ^ L_n))
    (hgenSel : IsKWiseIndependentHash (2 * m_mom) genSel)
    (S : Finset (Fin n)) (iStar : Fin L_n)
    (hiLo : 2 ^ iStar.1 * ℓ ≤ S.card) (hiHi : S.card < 2 ^ (iStar.1 + 1) * ℓ) :
    (∑ uSel : BitString sSel with
        ¬ (ℓ / 2 ≤ (S.filter fun j =>
            decide ((genSel uSel j).1 < 2 ^ (L_n - iStar.1)) = true).card ∧
          (S.filter fun j =>
            decide ((genSel uSel j).1 < 2 ^ (L_n - iStar.1)) = true).card ≤ 3 * ℓ),
      ((uniformBits sSel) uSel).toReal) ≤ (4 / 5 : ℝ) ^ m_mom := by
  classical
  set t := S.card
  let sel (uSel : BitString sSel) (j : Fin n) : Bool :=
    decide ((genSel uSel j).1 < 2 ^ (L_n - iStar.1))
  let J (uSel : BitString sSel) : Finset (Fin n) := S.filter fun j => sel uSel j = true
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let X (r : Fin t) (uSel : BitString sSel) : ℝ := if sel uSel (eS r).1 = true then 1 else 0
  have hp_val : ∀ r : Fin t,
      ∑ uSel : BitString sSel, ((uniformBits sSel) uSel).toReal * X r uSel =
        (2 : ℝ) ^ (-(iStar.1 : ℤ)) := by
    intro r
    have hprob :
        ((uniformBits sSel).map fun uSel => genSel uSel (eS r).1) =
          PMF.uniformOfFintype (Fin (2 ^ L_n)) := by
      have hT := isKWiseIndependentHash_uniform_sub hgenSel (by omega : 1 ≤ 2 * m_mom)
        (fun _ : Fin 1 => (eS r).1) (fun a b _ => Subsingleton.elim a b)
      ext y
      have h1 := congrArg (fun (P : PMF (Fin 1 → Fin (2 ^ L_n))) => P (fun _ => y)) hT
      simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
        tsum_fintype,
        Fintype.card_fun, Fintype.card_fin, pow_one] at h1 ⊢
      convert h1 using 1
      refine Finset.sum_congr rfl fun uSel _ => ?_
      have hiff : y = genSel uSel (eS r).1 ↔
          (fun _ : Fin 1 => y) = fun _ => genSel uSel (eS r).1 :=
        ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩
      by_cases h : y = genSel uSel (eS r).1
      · simp [h]
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    have hsum_map :
        ∑ uSel : BitString sSel, ((uniformBits sSel) uSel).toReal * X r uSel =
        ∑ y : Fin (2 ^ L_n),
          (((uniformBits sSel).map fun uSel => genSel uSel (eS r).1) y).toReal *
            (if y.1 < 2 ^ (L_n - iStar.1) then 1 else 0) := by
      simp only [PMF.map_apply, tsum_fintype]
      symm
      trans ∑ y : Fin (2 ^ L_n), ∑ uSel : BitString sSel,
          ((uniformBits sSel) uSel).toReal *
            (if y = genSel uSel (eS r).1 then
              (if y.1 < 2 ^ (L_n - iStar.1) then (1 : ℝ) else 0) else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.sum_mul]
        refine Finset.sum_congr rfl fun uSel _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uSel _ => ?_
      rw [Finset.sum_eq_single (genSel uSel (eS r).1)]
      · simp [X, sel]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_map, hprob]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcnt : (Finset.univ.filter fun y : Fin (2 ^ L_n) => y.1 < 2 ^ (L_n - iStar.1)).card =
        2 ^ (L_n - iStar.1) := by
      have hle : 2 ^ (L_n - iStar.1) ≤ 2 ^ L_n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      conv_rhs => rw [← Fintype.card_fin (2 ^ (L_n - iStar.1)), ← Finset.card_univ]
      refine Finset.card_bij
        (fun y hy => (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : Fin (2 ^ (L_n - iStar.1))))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 2 ^ (L_n - iStar.1))) h)) ?_
      · intro z _
        exact ⟨⟨z.1, lt_of_lt_of_le z.2 hle⟩, by simp [z.2], rfl⟩
    rw [hcnt, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ L_n = (2 : ℝ) ^ iStar.1 * (2 : ℝ) ^ (L_n - iStar.1) := by
      rw [← pow_add, Nat.add_sub_of_le iStar.2.le]
    rw [hpow, zpow_neg, zpow_natCast]
    field_simp
  have happrox : ∀ f : Fin (2 * m_mom) → Fin t,
      let p (r : Fin t) := ∑ uSel, ((uniformBits sSel) uSel).toReal * X r uSel
      |(∑ uSel, ((uniformBits sSel) uSel).toReal *
          ∏ j : Fin (2 * m_mom), (X (f j) uSel - p (f j))) -
        ∏ r ∈ Finset.univ.image f,
          ∑ uSel, ((uniformBits sSel) uSel).toReal *
            (X r uSel - p r) ^ ((Finset.univ.filter fun j => f j = r).card)| ≤ 2 * (0 : ℝ) := by
    intro f p
    let img : Finset (Fin t) := Finset.univ.image f
    have himg_le : img.card ≤ 2 * m_mom := Finset.card_image_le.trans (by simp)
    let eImg : Fin img.card ≃ img := (Fintype.equivFinOfCardEq (Fintype.card_coe img)).symm
    let pts : Fin img.card → Fin n := fun a => (eS (eImg a).1).1
    have hpts_inj : Function.Injective pts := fun a₁ a₂ heq =>
      eImg.injective (Subtype.ext (eS.injective (Subtype.ext heq)))
    have hunif_img :
        (uniformBits sSel).map (fun uSel a => genSel uSel (pts a)) =
        PMF.uniformOfFintype (Fin img.card → Fin (2 ^ L_n)) :=
      isKWiseIndependentHash_uniform_sub hgenSel himg_le pts hpts_inj
    have hfact_eq :
        (∑ uSel, ((uniformBits sSel) uSel).toReal *
          ∏ j : Fin (2 * m_mom), (X (f j) uSel - p (f j))) =
        ∏ r ∈ img, ∑ uSel, ((uniformBits sSel) uSel).toReal *
          (X r uSel - p r) ^ ((Finset.univ.filter fun j => f j = r).card) := by
      let mult (r : Fin t) : ℕ := (Finset.univ.filter fun j : Fin (2 * m_mom) => f j = r).card
      let gVal (y : Fin (2 ^ L_n)) : ℝ :=
        (if y.1 < 2 ^ (L_n - iStar.1) then (1 : ℝ) else 0) - (2 : ℝ) ^ (-(iStar.1 : ℤ))
      have hprod_grp : ∀ uSel : BitString sSel,
          ∏ j : Fin (2 * m_mom), (X (f j) uSel - p (f j)) =
          ∏ a : Fin img.card, gVal (genSel uSel (pts a)) ^ mult (eImg a).1 := by
        intro uSel
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := img)
          (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))]
        rw [← Finset.prod_coe_sort img]
        symm
        refine Fintype.prod_equiv eImg _ _ fun a => ?_
        have hterm : ∀ j ∈ Finset.univ.filter fun j : Fin (2 * m_mom) => f j = (eImg a).1,
            X (f j) uSel - p (f j) = gVal (genSel uSel (pts a)) := by
          intro j hj
          have hfj := (Finset.mem_filter.mp hj).2
          rw [hfj]
          dsimp only [p]
          rw [hp_val]
          simp [X, sel, gVal, pts]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      have hLHS :
          ∑ uSel, ((uniformBits sSel) uSel).toReal *
            ∏ j : Fin (2 * m_mom), (X (f j) uSel - p (f j)) =
          ∏ a : Fin img.card,
            (((2 ^ L_n : ℕ) : ℝ)⁻¹ * ∑ y : Fin (2 ^ L_n), gVal y ^ mult (eImg a).1) := by
        simp_rw [hprod_grp]
        have hpush :
            ∑ uSel : BitString sSel, ((uniformBits sSel) uSel).toReal *
              ∏ a : Fin img.card, gVal (genSel uSel (pts a)) ^ mult (eImg a).1 =
            ∑ v : Fin img.card → Fin (2 ^ L_n),
              (((uniformBits sSel).map fun uSel a => genSel uSel (pts a)) v).toReal *
                ∏ a : Fin img.card, gVal (v a) ^ mult (eImg a).1 := by
          simp only [PMF.map_apply, tsum_fintype]
          symm
          trans ∑ v : Fin img.card → Fin (2 ^ L_n), ∑ uSel : BitString sSel,
              ((uniformBits sSel) uSel).toReal *
                if v = (fun a => genSel uSel (pts a)) then
                  ∏ a : Fin img.card, gVal (v a) ^ mult (eImg a).1 else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            rw [ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun uSel _ => ?_
            split_ifs <;> simp
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun uSel _ => ?_
          rw [Finset.sum_eq_single (fun a => genSel uSel (pts a))]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpush, hunif_img]
        simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow]
        rw [← Finset.mul_sum, Finset.prod_mul_distrib, Fintype.prod_sum]
        simp [Finset.prod_const]
      have hRHS_fac : ∀ a : Fin img.card,
          ∑ uSel : BitString sSel, ((uniformBits sSel) uSel).toReal *
            (X (eImg a).1 uSel - p (eImg a).1) ^ mult (eImg a).1 =
          ((2 ^ L_n : ℕ) : ℝ)⁻¹ * ∑ y : Fin (2 ^ L_n), gVal y ^ mult (eImg a).1 := by
        intro a
        have h1unif : (uniformBits sSel).map (fun uSel => genSel uSel (pts a)) =
            PMF.uniformOfFintype (Fin (2 ^ L_n)) := by
          have hcomp : (fun uSel => genSel uSel (pts a)) =
              (fun v : Fin img.card → Fin (2 ^ L_n) => v a) ∘
                (fun uSel b => genSel uSel (pts b)) := rfl
          rw [hcomp, ← PMF.map_comp, hunif_img]
          ext y
          simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
          have hcnt : (Finset.univ.filter fun v : Fin img.card → Fin (2 ^ L_n) => y = v a).card *
              (2 ^ L_n) = (2 ^ L_n) ^ img.card := by
            let eSplit : (Fin img.card → Fin (2 ^ L_n)) ≃
                Fin (2 ^ L_n) × ({b : Fin img.card // b ≠ a} → Fin (2 ^ L_n)) :=
              { toFun := fun v => (v a, fun b => v b.1)
                invFun := fun q b => if h : b = a then q.1 else q.2 ⟨b, h⟩
                left_inv := fun v => by funext b; by_cases h : b = a <;> simp [h]
                right_inv := fun ⟨y0, r⟩ => by
                  apply Prod.ext
                  · simp
                  · funext ⟨b, hb⟩; simp [hb] }
            have hbij : (Finset.univ.filter fun v : Fin img.card → Fin (2 ^ L_n) => y = v a).card =
                Fintype.card ({b : Fin img.card // b ≠ a} → Fin (2 ^ L_n)) := by
              refine Finset.card_bij (fun v _ b => v b.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro v₁ hv₁ v₂ hv₂ heq
                funext b
                by_cases hb : b = a
                · subst hb; rw [← (Finset.mem_filter.mp hv₁).2, ← (Finset.mem_filter.mp hv₂).2]
                · exact congrFun heq ⟨b, hb⟩
              · intro r _
                exact ⟨fun b => if h : b = a then y else r ⟨b, h⟩, by simp,
                  by funext ⟨b, hb⟩; simp [hb]⟩
            rw [hbij]
            have hc := Fintype.card_congr eSplit
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
            linarith
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_fin]
          let cFib :=
            (Finset.univ.filter fun v : Fin img.card → Fin (2 ^ L_n) => y = v a).card
          have hcast : (cFib : ENNReal) *
              ((2 ^ L_n : ℕ) : ENNReal) = (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal) := by
            exact_mod_cast hcnt
          have hne1 : (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal) ≠ 0 := by positivity
          have htop1 : (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal) ≠ ⊤ := by simp
          have hne2 : ((2 ^ L_n : ℕ) : ENNReal) ≠ 0 := by positivity
          have htop2 : ((2 ^ L_n : ℕ) : ENNReal) ≠ ⊤ := by simp
          calc (cFib : ENNReal) * (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal)⁻¹
              = (cFib : ENNReal) * ((2 ^ L_n : ℕ) : ENNReal) *
                ((2 ^ L_n : ℕ) : ENNReal)⁻¹ *
                (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal)⁻¹ := by
                  rw [mul_assoc _ ((2 ^ L_n : ℕ) : ENNReal),
                    ENNReal.mul_inv_cancel hne2 htop2, mul_one]
            _ = (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal) *
                (((2 ^ L_n : ℕ) ^ img.card : ℕ) : ENNReal)⁻¹ * ((2 ^ L_n : ℕ) : ENNReal)⁻¹ := by
                  rw [hcast]; ring
            _ = ((2 ^ L_n : ℕ) : ENNReal)⁻¹ := by
                  rw [ENNReal.mul_inv_cancel hne1 htop1, one_mul]
        have hpush1 :
            ∑ uSel : BitString sSel, ((uniformBits sSel) uSel).toReal *
              (X (eImg a).1 uSel - p (eImg a).1) ^ mult (eImg a).1 =
            ∑ y : Fin (2 ^ L_n),
              (((uniformBits sSel).map fun uSel => genSel uSel (pts a)) y).toReal *
                gVal y ^ mult (eImg a).1 := by
          simp only [PMF.map_apply, tsum_fintype]
          symm
          trans ∑ y : Fin (2 ^ L_n), ∑ uSel : BitString sSel,
              ((uniformBits sSel) uSel).toReal *
                if y = genSel uSel (pts a) then gVal y ^ mult (eImg a).1 else 0
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun uSel _ => ?_
            split_ifs <;> simp
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun uSel _ => ?_
          rw [Finset.sum_eq_single (genSel uSel (pts a))]
          · dsimp only [p]; rw [hp_val]; simp [X, sel, gVal, pts]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpush1, h1unif]
        simp [PMF.uniformOfFintype_apply, Finset.mul_sum]
      rw [hLHS, ← Finset.prod_coe_sort img]
      exact Fintype.prod_equiv eImg _ _ fun a => (hRHS_fac a).symm
    rw [hfact_eq, sub_self, abs_zero]; norm_num
  have htail := lem_k_wise_tail (uniformBits sSel) hm_mom_pos X
    (fun r uSel => by dsimp [X]; split_ifs <;> norm_num)
    (fun r uSel => by dsimp [X]; split_ifs <;> norm_num)
    (γ := 0) le_rfl (a := (ℓ : ℝ) / 2) (by positivity) happrox
  have hμ_eq : (∑ r : Fin t, ∑ uSel, ((uniformBits sSel) uSel).toReal * X r uSel) =
      (t : ℝ) * (2 : ℝ) ^ (-(iStar.1 : ℤ)) := by simp [hp_val]
  have hμ_lo : (ℓ : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (-(iStar.1 : ℤ)) := by
    have h1 : (2 : ℝ) ^ iStar.1 * (ℓ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hiLo
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hμ_hi : (t : ℝ) * (2 : ℝ) ^ (-(iStar.1 : ℤ)) ≤ 2 * (ℓ : ℝ) := by
    have h1 : (t : ℝ) ≤ (2 : ℝ) ^ (iStar.1 + 1) * (ℓ : ℝ) := by exact_mod_cast hiHi.le
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [pow_succ'] at h1
    linarith
  have hsum_X : ∀ uSel : BitString sSel, ∑ r : Fin t, X r uSel = ((J uSel).card : ℝ) := by
    intro uSel
    dsimp [X, J]
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun r _ => (eS r).1) (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_)
      (fun j hj => ?_)
    · exact Finset.mem_filter.mpr ⟨(eS r).2, (Finset.mem_filter.mp hr).2⟩
    · exact eS.injective (Subtype.ext h)
    · have hjm := Finset.mem_filter.mp hj
      refine ⟨eS.symm ⟨j, hjm.1⟩, ?_, by simp⟩
      simp [hjm.2]
  have hsub_bad :
      (Finset.univ.filter fun uSel : BitString sSel =>
        ¬ (ℓ / 2 ≤ (J uSel).card ∧ (J uSel).card ≤ 3 * ℓ)) ⊆
      (Finset.univ.filter fun uSel : BitString sSel =>
        (ℓ : ℝ) / 2 ≤ |∑ r : Fin t, X r uSel -
          ∑ r : Fin t, ∑ u, ((uniformBits sSel) u).toReal * X r u|) := by
    intro uSel hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [hsum_X, hμ_eq]
    by_cases hlo : (J uSel).card < ℓ / 2
    · have hlt_r : ((J uSel).card : ℝ) < (ℓ : ℝ) / 2 := by
        have h1 : 2 * (J uSel).card + 1 ≤ ℓ := by omega
        have h2 : (2 : ℝ) * ((J uSel).card : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast h1
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hhi : 3 * ℓ < (J uSel).card := by omega
      have hgt_r : 3 * (ℓ : ℝ) < ((J uSel).card : ℝ) := by exact_mod_cast hhi
      rw [abs_of_nonneg (by linarith)]
      linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_bad
    (fun _ _ _ => ENNReal.toReal_nonneg)).trans ?_
  refine htail.trans ?_
  rw [hμ_eq, mul_zero, add_zero]
  have hbase_le :
      6 * (m_mom : ℝ) * ((t : ℝ) * (2 : ℝ) ^ (-(iStar.1 : ℤ)) + (m_mom : ℝ)) / ((ℓ : ℝ) / 2) ^ 2 ≤
        4 / 5 := by
    have hm_r : (m_mom : ℝ) = (ℓ : ℝ) / 64 := by
      have h2 : (64 : ℝ) * (m_mom : ℝ) = (ℓ : ℝ) := by exact_mod_cast h64
      linarith
    have hℓ_r_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
    rw [hm_r, div_le_iff₀ (by positivity)]
    have hsq : ((ℓ : ℝ) / 2) ^ 2 = (ℓ : ℝ) ^ 2 / 4 := by ring
    rw [hsq]
    nlinarith [hμ_hi, sq_nonneg (ℓ : ℝ)]
  exact pow_le_pow_left₀ (by positivity) hbase_le _

/-! ### Bucket-isolation concentration helper -/

private lemma mixing_bad_bkt_le {n sBkt B_cnt k_bkt ℓ : ℕ}
    (hB_pos : 0 < B_cnt) (hB_ge : 2 ^ 30 * ℓ ≤ B_cnt) (hℓ8 : ℓ = 8 * (ℓ / 8))
    (genBkt : BitString sBkt → Fin n → Fin B_cnt)
    (hgenBkt : IsKWiseIndependentHash k_bkt genBkt)
    (J : Finset (Fin n)) (hJlo : ℓ / 2 ≤ J.card) (hJhi : J.card ≤ 3 * ℓ)
    (hJ_le_k : J.card ≤ k_bkt) :
    (∑ uBkt : BitString sBkt with
        (Finset.univ.filter fun b : Fin B_cnt =>
          (J.filter fun j => genBkt uBkt j = b).card = 1).card < ℓ / 4,
      ((uniformBits sBkt) uBkt).toReal) ≤ (1 / 2 : ℝ) ^ (ℓ / 8) := by
  classical
  have : NeZero B_cnt := ⟨hB_pos.ne'⟩
  set sJ := J.card
  let eJ : Fin sJ ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let ptsJ : Fin sJ → Fin n := fun r => (eJ r).1
  have hptsJ_inj : Function.Injective ptsJ := fun a b h => eJ.injective (Subtype.ext h)
  have hunif_J :
      (uniformBits sBkt).map (fun uBkt r => genBkt uBkt (ptsJ r)) =
      PMF.uniformOfFintype (Fin sJ → Fin B_cnt) :=
    isKWiseIndependentHash_uniform_sub hgenBkt hJ_le_k ptsJ hptsJ_inj
  have hiso_eq : ∀ uBkt : BitString sBkt,
      (Finset.univ.filter fun b : Fin B_cnt =>
        (J.filter fun j => genBkt uBkt j = b).card = 1).card =
      (Finset.univ.filter fun b : Fin B_cnt =>
        (Finset.univ.filter fun r : Fin sJ => genBkt uBkt (ptsJ r) = b).card = 1).card := by
    intro uBkt
    refine congrArg Finset.card ?_
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfib : (J.filter fun j => genBkt uBkt j = b).card =
        (Finset.univ.filter fun r : Fin sJ => genBkt uBkt (ptsJ r) = b).card := by
      refine Finset.card_bij (fun j hj => eJ.symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
        (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun r hr => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ptsJ, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2
      · exact congrArg Subtype.val (eJ.symm.injective heq)
      · refine ⟨(eJ r).1, Finset.mem_filter.mpr ⟨(eJ r).2, (Finset.mem_filter.mp hr).2⟩, ?_⟩
        simp
    rw [hfib]
  let badH : Finset (Fin sJ → Fin B_cnt) :=
    Finset.univ.filter fun h : Fin sJ → Fin B_cnt =>
      ℓ / 8 ≤ (Finset.univ.filter fun r : Fin sJ => ∃ j : Fin sJ, j.1 < r.1 ∧ h j = h r).card
  have hsub_badH : ∀ uBkt : BitString sBkt,
      (Finset.univ.filter fun b : Fin B_cnt =>
        (J.filter fun j => genBkt uBkt j = b).card = 1).card < ℓ / 4 →
      (fun r => genBkt uBkt (ptsJ r)) ∈ badH := by
    intro uBkt hlt
    simp only [badH, Finset.mem_filter, Finset.mem_univ, true_and]
    have hge := card_isolated_buckets_ge (fun r : Fin sJ => genBkt uBkt (ptsJ r))
    rw [← hiso_eq uBkt] at hge
    omega
  have hsum_push :
      (∑ uBkt : BitString sBkt with
          (Finset.univ.filter fun b : Fin B_cnt =>
            (J.filter fun j => genBkt uBkt j = b).card = 1).card < ℓ / 4,
        ((uniformBits sBkt) uBkt).toReal) ≤
      ∑ h ∈ badH, (((uniformBits sBkt).map fun uBkt r => genBkt uBkt (ptsJ r)) h).toReal := by
    have h1 : ∀ h ∈ badH,
        (((uniformBits sBkt).map fun uBkt r => genBkt uBkt (ptsJ r)) h).toReal =
        ∑ uBkt : BitString sBkt,
          if h = (fun r => genBkt uBkt (ptsJ r)) then ((uniformBits sBkt) uBkt).toReal else 0 := by
      intro h _
      simp only [PMF.map_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      refine Finset.sum_congr rfl fun uBkt _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun uBkt _ => ?_
    by_cases hlt :
        (Finset.univ.filter fun b : Fin B_cnt =>
          (J.filter fun j => genBkt uBkt j = b).card = 1).card < ℓ / 4
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single (fun r => genBkt uBkt (ptsJ r))]
      · simp
      · intro h _ hne; simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd (hsub_badH uBkt hlt) hnot
    · simp only [hlt, ↓reduceIte]
      exact Finset.sum_nonneg fun h _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  refine hsum_push.trans ?_
  rw [hunif_J]
  have hbadH_prob :
      (∑ h ∈ badH, ((PMF.uniformOfFintype (Fin sJ → Fin B_cnt)) h).toReal) =
      (badH.card : ℝ) / (B_cnt : ℝ) ^ sJ := by
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      ENNReal.toReal_inv, Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hbadH_prob]
  refine (prob_repeats_ge_le (s := sJ) (B := B_cnt) (t := ℓ / 8) hB_pos).trans ?_
  have hratio : (sJ : ℝ) / (B_cnt : ℝ) ≤ 1 / (2 : ℝ) ^ 28 := by
    have hB_ge_r : (2 : ℝ) ^ 30 * (ℓ : ℝ) ≤ (B_cnt : ℝ) := by exact_mod_cast hB_ge
    have hsJ_r : (sJ : ℝ) ≤ 3 * (ℓ : ℝ) := by exact_mod_cast hJhi
    rw [div_le_div_iff₀ (by exact_mod_cast hB_pos) (by positivity)]
    have hℓ_r : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2sJ : (2 : ℝ) ^ sJ ≤ (2 : ℝ) ^ (3 * ℓ) := pow_le_pow_right₀ (by norm_num) hJhi
  have h3ℓ : 3 * ℓ = 24 * (ℓ / 8) := by omega
  have hdiv_nn : (0 : ℝ) ≤ (sJ : ℝ) / (B_cnt : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow_nn : (0 : ℝ) ≤ ((sJ : ℝ) / (B_cnt : ℝ)) ^ (ℓ / 8) := pow_nonneg hdiv_nn _
  have h2pow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * ℓ) := pow_nonneg (by norm_num) _
  calc (2 : ℝ) ^ sJ * ((sJ : ℝ) / (B_cnt : ℝ)) ^ (ℓ / 8)
      ≤ (2 : ℝ) ^ (3 * ℓ) * (1 / (2 : ℝ) ^ 28) ^ (ℓ / 8) :=
        mul_le_mul h2sJ (pow_le_pow_left₀ hdiv_nn hratio _) hpow_nn h2pow_nn
    _ = ((2 : ℝ) ^ 24 * (1 / (2 : ℝ) ^ 28)) ^ (ℓ / 8) := by rw [h3ℓ, pow_mul, ← mul_pow]
    _ = (1 / 16 : ℝ) ^ (ℓ / 8) := by congr 1; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (ℓ / 8) := pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Inner matrix expectation bound for `thm_fooling_mixing_groups` with `B_cnt` abstract so the
kernel never unfolds `2 ^ (clog 2 (ℓ + 2) + 30)`. -/
private lemma mixing_good_inner {G : Type*} [Group G] [Finite G]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (hθG : IsThetaMixing θ G) :
    let _ : TopologicalSpace G := ⊥
    ∀ (c : TauCeti.IrrepClass ℂ G) {n L_n B_cnt ℓ : ℕ} (prog : GroupProgram n G)
      (σ : Equiv.Perm (Fin n)) (iStar : Fin L_n) (baseBit : Fin n → Bool)
      (selBit : Fin L_n → Fin n → Bool) (bkt : Fin n → Fin B_cnt) (ε_bound : ℝ),
      (1 - θ ^ 2 / 8) ^ (ℓ / 4) ≤ ε_bound →
      ℓ / 4 ≤
        (Finset.univ.filter fun b : Fin B_cnt =>
          ((Finset.univ.filter fun j : Fin n =>
              irrepMatrix c.model (prog.elems j) ≠ 1 ∧ selBit iStar j = true).filter
            fun j => bkt j = b).card = 1).card →
      ‖∑ mat : Fin L_n → Fin B_cnt → Bool,
          (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
            irrepMatrix c.model (prog.evalOrder σ fun x =>
              xor (baseBit x) (List.foldl xor false ((List.finRange L_n).map fun i =>
                selBit i x && mat i (bkt x))))‖ ≤ ε_bound := by
  classical
  intro _ c n L_n B_cnt ℓ prog σ iStar baseBit selBit bkt ε_bound hdecay hiso_ge
  have _ : Fintype G := Fintype.ofFinite G
  let J : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n =>
      irrepMatrix c.model (prog.elems j) ≠ 1 ∧ selBit iStar j = true
  let Iso : Finset (Fin B_cnt) :=
    Finset.univ.filter fun b : Fin B_cnt => (J.filter fun j => bkt j = b).card = 1
  let Rest := {p : Fin L_n × Fin B_cnt // ¬ (p.1 = iStar ∧ p.2 ∈ Iso)}
  let combineM (vRest : Rest → Bool) (vIso : Iso → Bool) (i : Fin L_n) (b : Fin B_cnt) : Bool :=
    if h : i = iStar ∧ b ∈ Iso then vIso ⟨b, h.2⟩ else vRest ⟨(i, b), h⟩
  let eM : (Fin L_n → Fin B_cnt → Bool) ≃ (Rest → Bool) × (Iso → Bool) :=
    { toFun := fun mat => (fun p => mat p.1.1 p.1.2, fun b => mat iStar b.1)
      invFun := fun ⟨vRest, vIso⟩ => combineM vRest vIso
      left_inv := fun mat => by
        funext i b; dsimp [combineM]
        split_ifs with h
        · rw [h.1]
        · rfl
      right_inv := fun ⟨vRest, vIso⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨⟨i, b⟩, hp⟩; simp [combineM, hp]
        · funext ⟨b, hb⟩; simp [combineM, hb] }
  let evalM (mat : Fin L_n → Fin B_cnt → Bool) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
    irrepMatrix c.model (prog.evalOrder σ fun x =>
      xor (baseBit x) (List.foldl xor false ((List.finRange L_n).map fun i =>
        selBit i x && mat i (bkt x))))
  change ‖∑ mat, (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal • evalM mat‖ ≤ _
  have hsum_split :
      (∑ mat : Fin L_n → Fin B_cnt → Bool,
        (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal • evalM mat) =
      ∑ vRest : Rest → Bool, (PMF.uniformOfFintype (Rest → Bool) vRest).toReal •
        (∑ vIso : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) vIso).toReal •
          evalM (combineM vRest vIso)) := by
    rw [← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun vRest _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun vIso _ => ?_
    rw [smul_smul]
    refine congrArg (· • evalM (combineM vRest vIso)) ?_
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_inv]
    refine congrArg Inv.inv ?_
    have hcard : Fintype.card (Fin L_n → Fin B_cnt → Bool) =
        Fintype.card (Rest → Bool) * Fintype.card (Iso → Bool) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr eM
    exact_mod_cast hcard
  rw [hsum_split]
  have hinner_bound : ∀ vRest : Rest → Bool,
      ‖∑ vIso : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) vIso).toReal •
        evalM (combineM vRest vIso)‖ ≤ ε_bound := by
    intro vRest
    let readIdx (j : Fin n) : Option Iso :=
      if h : σ j ∈ J ∧ bkt (σ j) ∈ Iso then some ⟨bkt (σ j), h.2⟩ else none
    let zeroIso : Iso → Bool := fun _ => false
    let bitOf (vIso : Iso → Bool) (x : Fin n) : Bool :=
      xor (baseBit x) (List.foldl xor false ((List.finRange L_n).map fun i =>
        selBit i x && combineM vRest vIso i (bkt x)))
    let c0 (j : Fin n) : Bool := bitOf zeroIso (σ j)
    let Mfac (j : Fin n) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
      irrepMatrix c.model (prog.elems (σ j))
    let Cfac (j : Fin n) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
      if bitOf zeroIso (σ j) then irrepMatrix c.model (prog.elems (σ j)) else 1
    have hbit_eval : ∀ vIso (j : Fin n),
        (if bitOf vIso (σ j) then Mfac j else 1) =
        match readIdx j with
        | some b => if xor (vIso b) (c0 j) then Mfac j else 1
        | none => Cfac j := by
      intro vIso j
      by_cases hj : σ j ∈ J ∧ bkt (σ j) ∈ Iso
      · have hread : readIdx j = some ⟨bkt (σ j), hj.2⟩ := by simp [readIdx, hj]
        rw [hread]
        dsimp only
        have hsel : selBit iStar (σ j) = true := (Finset.mem_filter.mp hj.1).2.2
        have hxor : bitOf vIso (σ j) = xor (vIso ⟨bkt (σ j), hj.2⟩) (c0 j) := by
          cases hv : vIso ⟨bkt (σ j), hj.2⟩
          · have hmap :
                ((List.finRange L_n).map fun i =>
                  selBit i (σ j) && combineM vRest vIso i (bkt (σ j))) =
                ((List.finRange L_n).map fun i =>
                  selBit i (σ j) && combineM vRest zeroIso i (bkt (σ j))) := by
              refine List.map_congr_left fun i _ => ?_
              dsimp [combineM]
              by_cases hi : i = iStar ∧ bkt (σ j) ∈ Iso
              · simp [hi, hv, zeroIso]
              · simp [hi]
            simp only [bitOf, c0, hmap, Bool.false_xor]
          · have hflip := foldl_xor_map_flip (List.finRange L_n) (List.nodup_finRange L_n)
              (fun i => selBit i (σ j) && combineM vRest zeroIso i (bkt (σ j)))
              (fun i => selBit i (σ j) && combineM vRest vIso i (bkt (σ j)))
              iStar (List.mem_finRange iStar)
              (fun i _ hne => by
                have hnot : ¬ (i = iStar ∧ bkt (σ j) ∈ Iso) := fun h => hne h.1
                simp [combineM, hnot])
              (by
                have hcond : iStar = iStar ∧ bkt (σ j) ∈ Iso := ⟨rfl, hj.2⟩
                simp [combineM, hcond, hsel, hv, zeroIso])
            simp only [bitOf, c0, hflip, Bool.true_xor]
            cases baseBit (σ j) <;> cases (List.foldl xor false _) <;> rfl
        rw [hxor]
      · have hread : readIdx j = none := by simp [readIdx, hj]
        rw [hread]
        dsimp only [Cfac]
        by_cases hS : irrepMatrix c.model (prog.elems (σ j)) ≠ 1
        · have hmap :
              ((List.finRange L_n).map fun i =>
                selBit i (σ j) && combineM vRest vIso i (bkt (σ j))) =
              ((List.finRange L_n).map fun i =>
                selBit i (σ j) && combineM vRest zeroIso i (bkt (σ j))) := by
            refine List.map_congr_left fun i _ => ?_
            by_cases hi : i = iStar ∧ bkt (σ j) ∈ Iso
            · have hsel_false : selBit iStar (σ j) = false := by
                by_contra htrue
                have ht_eq : selBit iStar (σ j) = true := by
                  cases h : selBit iStar (σ j) <;> simp_all
                exact hj ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, ht_eq⟩, hi.2⟩
              rw [hi.1, hsel_false]; rfl
            · simp [combineM, hi]
          have hbeq : bitOf vIso (σ j) = bitOf zeroIso (σ j) := by
            simp only [bitOf, hmap]
          rw [hbeq]
        · push Not at hS
          simp [Mfac, hS]
    have heval_eq : ∀ vIso : Iso → Bool,
        evalM (combineM vRest vIso) =
        ((List.finRange n).map fun j => match readIdx j with
          | some b => if xor (vIso b) (c0 j) then Mfac j else 1
          | none => Cfac j).prod := by
      intro vIso
      dsimp only [evalM]
      simp only [GroupProgram.evalOrder_eq_prod, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
      have hite :
          irrepMatrix c.model (if bitOf vIso (σ j) = true then prog.elems (σ j) else 1) =
          if bitOf vIso (σ j) = true then Mfac j else 1 := by
        split_ifs <;> simp [Mfac]
      exact hite.trans (hbit_eval vIso j)
    simp_rw [heval_eq]
    have hsep : ∀ j : Fin n, (readIdx j).isSome → UnitarySeparated θ c.model.dim (Mfac j) := by
      intro j hj
      have hcond : σ j ∈ J ∧ bkt (σ j) ∈ Iso := by
        by_contra hnot; simp [readIdx, hnot] at hj
      exact hθG c (prog.elems (σ j)) (Finset.mem_filter.mp hcond.1).2.1
    have hCnorm : ∀ j : Fin n, readIdx j = none → ‖Cfac j‖ ≤ 1 := by
      intro j _; dsimp [Cfac]; split_ifs
      · exact opNorm_irrepMatrix_le_one c.model _
      · exact Matrix.l2_opNorm_one_le
    have hinj : ∀ j₁ ∈ List.finRange n, ∀ j₂ ∈ List.finRange n, ∀ b : Iso,
        readIdx j₁ = some b → readIdx j₂ = some b → j₁ = j₂ := by
      intro j₁ _ j₂ _ b h1 h2
      have hc1 : σ j₁ ∈ J ∧ bkt (σ j₁) = b.1 := by
        dsimp only [readIdx] at h1
        split_ifs at h1 with h
        exact ⟨h.1, congrArg Subtype.val (Option.some.inj h1)⟩
      have hc2 : σ j₂ ∈ J ∧ bkt (σ j₂) = b.1 := by
        dsimp only [readIdx] at h2
        split_ifs at h2 with h
        exact ⟨h.1, congrArg Subtype.val (Option.some.inj h2)⟩
      have hcard1 : (J.filter fun x => bkt x = b.1).card = 1 := (Finset.mem_filter.mp b.2).2
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard1
      have hm1 : σ j₁ ∈ ({x0} : Finset (Fin n)) := hx0 ▸ Finset.mem_filter.mpr hc1
      have hm2 : σ j₂ ∈ ({x0} : Finset (Fin n)) := hx0 ▸ Finset.mem_filter.mpr hc2
      exact σ.injective ((Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm)
    have hnb :
        ‖∑ vIso : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) vIso).toReal •
          ((List.finRange n).map fun j => match readIdx j with
            | some b => if xor (vIso b) (c0 j) then Mfac j else 1
            | none => Cfac j).prod‖ ≤
        (1 - θ ^ 2 / 8) ^ ((List.finRange n).countP fun j => (readIdx j).isSome) := by
      let instDec : DecidableEq Iso := inferInstance
      let instFin : Fintype Iso := inferInstance
      have hraw := @norm_avg_list_prod_indep_bits_le (Fin n) Iso instFin instDec c.model.dim
        θ hθ0 hθhalf readIdx c0 Mfac Cfac hsep hCnorm (List.finRange n)
        (List.nodup_finRange n) hinj
      convert hraw
      cases readIdx _ <;> simp
    refine hnb.trans ?_
    have hcnt_ge : Iso.card ≤ (List.finRange n).countP fun j => (readIdx j).isSome := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      have hset_eq : ((List.finRange n).filter fun j => (readIdx j).isSome).toFinset =
          Finset.univ.filter fun j : Fin n => (readIdx j).isSome := by
        ext j; simp
      rw [hset_eq]
      have hex : ∀ b : Iso, ∃ j : Fin n, σ j ∈ J ∧ bkt (σ j) = b.1 := by
        intro b
        have hcard1 : (J.filter fun x => bkt x = b.1).card = 1 := (Finset.mem_filter.mp b.2).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp
          (by omega : 0 < (J.filter fun x => bkt x = b.1).card)
        have hxm := Finset.mem_filter.mp hx
        exact ⟨σ.symm x, by simpa using hxm.1, by simpa using hxm.2⟩
      choose fIso hfIso using hex
      have hf_inj : Function.Injective fIso := fun b₁ b₂ heq =>
        Subtype.ext (by rw [← (hfIso b₁).2, heq, (hfIso b₂).2])
      have hcard_img : (Finset.univ.image fIso).card = Iso.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard_img]
      refine Finset.card_le_card fun j hj => ?_
      rcases Finset.mem_image.mp hj with ⟨b, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, readIdx]
      have hcond : σ (fIso b) ∈ J ∧ bkt (σ (fIso b)) ∈ Iso :=
        ⟨(hfIso b).1, (hfIso b).2.symm ▸ b.2⟩
      simp [hcond]
    have hpow_le :
        (1 - θ ^ 2 / 8) ^ ((List.finRange n).countP fun j => (readIdx j).isSome) ≤
        (1 - θ ^ 2 / 8) ^ (ℓ / 4) :=
      pow_le_pow_of_le_one (by nlinarith [hθ0, hθhalf]) (by nlinarith [hθ0])
        (hiso_ge.trans hcnt_ge)
    exact hpow_le.trans hdecay
  calc ‖∑ vRest : Rest → Bool, (PMF.uniformOfFintype (Rest → Bool) vRest).toReal •
          ∑ vIso : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) vIso).toReal •
            evalM (combineM vRest vIso)‖
      ≤ ∑ vRest : Rest → Bool,
          ‖(PMF.uniformOfFintype (Rest → Bool) vRest).toReal •
            ∑ vIso : Iso → Bool, (PMF.uniformOfFintype (Iso → Bool) vIso).toReal •
              evalM (combineM vRest vIso)‖ := norm_sum_le _ _
    _ ≤ ∑ vRest : Rest → Bool, (PMF.uniformOfFintype (Rest → Bool) vRest).toReal * ε_bound := by
        refine Finset.sum_le_sum fun vRest _ => ?_
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hinner_bound vRest) ENNReal.toReal_nonneg
    _ = (∑ vRest : Rest → Bool, (PMF.uniformOfFintype (Rest → Bool) vRest).toReal) * ε_bound :=
        (Finset.sum_mul ..).symm
    _ = ε_bound := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Outer averaging step for `thm_fooling_mixing_groups` with seed dimensions abstract so the
kernel never unfolds `B_cnt`. -/
private lemma mixing_gen_small_le {d n s sSmall sSel sBkt L_n B_cnt : ℕ}
    (P : BitString s → BitString n)
    (eSeed : BitString s ≃ BitString sSmall × BitString sSel × BitString sBkt ×
      (Fin L_n → Fin B_cnt → Bool))
    (f : BitString n → Matrix (Fin d) (Fin d) ℂ)
    (hf_norm : ∀ x, ‖f x‖ ≤ 1)
    (goodSel : BitString sSel → Prop) [DecidablePred goodSel]
    (goodBkt : BitString sSel → BitString sBkt → Prop)
    [∀ uSe, DecidablePred (goodBkt uSe)]
    (ε4 : ℝ) (hε4 : 0 ≤ ε4)
    (hbad_sel : ∑ uSe : BitString sSel with ¬ goodSel uSe, ((uniformBits sSel) uSe).toReal ≤ ε4)
    (hbad_bkt : ∀ uSe, goodSel uSe →
      ∑ uBk : BitString sBkt with ¬ goodBkt uSe uBk, ((uniformBits sBkt) uBk).toReal ≤ ε4)
    (hgood_inner : ∀ uSm uSe uBk, goodBkt uSe uBk →
      ‖∑ mat : Fin L_n → Fin B_cnt → Bool,
          (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
            f (P (eSeed.symm (uSm, uSe, uBk, mat)))‖ ≤ ε4) :
    ‖matrixExpect (genDist P) f‖ ≤ 3 * ε4 := by
  classical
  let evalMat uSm uSe uBk mat := f (P (eSeed.symm (uSm, uSe, uBk, mat)))
  have hrew : matrixExpect (genDist P) f =
      ∑ uSe : BitString sSel, ((uniformBits sSel) uSe).toReal •
        ∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal •
          ∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal •
            ∑ mat : Fin L_n → Fin B_cnt → Bool,
              (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
                evalMat uSm uSe uBk mat := by
    simp only [matrixExpect_eq_sum, genDist_eq_map]
    trans ∑ u : BitString s, ((uniformBits s) u).toReal • f (P u)
    · trans ∑ x : BitString n, ∑ u : BitString s,
          ((uniformBits s) u).toReal • if x = P u then f x else 0
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.sum_smul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (P u)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Equiv.sum_comp eSeed.symm]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uSe _ => ?_
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun uBk _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun uSm _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun mat _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    refine congrArg (· • evalMat uSm uSe uBk mat) ?_
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← mul_inv]
    refine congrArg Inv.inv ?_
    have hcard : Fintype.card (BitString s) =
        Fintype.card (BitString sSel) * Fintype.card (BitString sBkt) *
          Fintype.card (BitString sSmall) * Fintype.card (Fin L_n → Fin B_cnt → Bool) := by
      have h1 := Fintype.card_congr eSeed
      simp only [Fintype.card_prod] at h1
      rw [h1]; ring
    exact_mod_cast hcard
  rw [hrew]
  have htriv_uBk : ∀ uSe uBk,
      ‖∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal •
        ∑ mat : Fin L_n → Fin B_cnt → Bool,
          (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
            evalMat uSm uSe uBk mat‖ ≤ 1 := by
    intro uSe uBk
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal * 1 := by
          refine Finset.sum_le_sum fun uSm _ => ?_
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ENNReal.toReal_nonneg
          calc _ ≤ ∑ mat : Fin L_n → Fin B_cnt → Bool,
                    (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal * 1 := by
                refine Finset.sum_le_sum fun mat _ => ?_
                rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (hf_norm _) ENNReal.toReal_nonneg
            _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]
      _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]
  have hgood_uBk : ∀ uSe uBk, goodBkt uSe uBk →
      ‖∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal •
        ∑ mat : Fin L_n → Fin B_cnt → Bool,
          (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
            evalMat uSm uSe uBk mat‖ ≤ ε4 := by
    intro uSe uBk hgb
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal * ε4 := by
          refine Finset.sum_le_sum fun uSm _ => ?_
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hgood_inner uSm uSe uBk hgb) ENNReal.toReal_nonneg
      _ = (∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal) * ε4 :=
          (Finset.sum_mul ..).symm
      _ = ε4 := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]
  have hgood_uSe : ∀ uSe, goodSel uSe →
      ‖∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal •
        ∑ uSm : BitString sSmall, ((uniformBits sSmall) uSm).toReal •
          ∑ mat : Fin L_n → Fin B_cnt → Bool,
            (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
              evalMat uSm uSe uBk mat‖ ≤ 2 * ε4 := by
    intro uSe hgs
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal *
              (if goodBkt uSe uBk then ε4 else 1) := by
          refine Finset.sum_le_sum fun uBk _ => ?_
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hgb : goodBkt uSe uBk
          · simp only [hgb, ↓reduceIte]; exact hgood_uBk uSe uBk hgb
          · simp only [hgb, ↓reduceIte]; exact htriv_uBk uSe uBk
      _ ≤ (∑ uBk : BitString sBkt with ¬ goodBkt uSe uBk, ((uniformBits sBkt) uBk).toReal) +
          (∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal * ε4) := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun uBk _ => ?_
          by_cases hgb : goodBkt uSe uBk
          · simp only [hgb, not_true_eq_false, ↓reduceIte, zero_add, le_refl]
          · simp only [hgb, not_false_eq_true, ↓reduceIte, mul_one]
            have : 0 ≤ ((uniformBits sBkt) uBk).toReal * ε4 := mul_nonneg ENNReal.toReal_nonneg hε4
            linarith
      _ ≤ ε4 + ε4 := by
          have h2 : ∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal * ε4 = ε4 := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          linarith [hbad_bkt uSe hgs]
      _ = 2 * ε4 := by ring
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ uSe : BitString sSel, ((uniformBits sSel) uSe).toReal *
            (if goodSel uSe then 2 * ε4 else 1) := by
        refine Finset.sum_le_sum fun uSe _ => ?_
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hgs : goodSel uSe
        · simp only [hgs, ↓reduceIte]; exact hgood_uSe uSe hgs
        · simp only [hgs, ↓reduceIte]
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ uBk : BitString sBkt, ((uniformBits sBkt) uBk).toReal * 1 := by
                refine Finset.sum_le_sum fun uBk _ => ?_
                rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (htriv_uBk uSe uBk) ENNReal.toReal_nonneg
            _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]
    _ ≤ (∑ uSe : BitString sSel with ¬ goodSel uSe, ((uniformBits sSel) uSe).toReal) +
        (∑ uSe : BitString sSel, ((uniformBits sSel) uSe).toReal * (2 * ε4)) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun uSe _ => ?_
        by_cases hgs : goodSel uSe
        · simp only [hgs, not_true_eq_false, ↓reduceIte, zero_add, le_refl]
        · simp only [hgs, not_false_eq_true, ↓reduceIte, mul_one]
          have : 0 ≤ ((uniformBits sSel) uSe).toReal * (2 * ε4) :=
            mul_nonneg ENNReal.toReal_nonneg (by linarith)
          linarith
    _ ≤ ε4 + 2 * ε4 := by
        have h2 : ∑ uSe : BitString sSel, ((uniformBits sSel) uSe).toReal * (2 * ε4) = 2 * ε4 := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        linarith [hbad_sel]
    _ = 3 * ε4 := by ring

/-- Decay and dyadic tail bounds used in `thm_fooling_mixing_groups`. -/
private lemma mixing_decay_and_pow_bounds {m : ℕ} (hm2 : 2 ≤ m) {ε' : ℝ} (hε' : 0 < ε') :
    let θ : ℝ := 1 / (m : ℝ)
    let logM : ℕ := Nat.clog 2 (m + 2) + 1
    let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
    let ε_rep : ℝ := ε' / (4 * Real.sqrt (m : ℝ))
    let baseL : ℕ := L_ε + logM + 10
    let ℓ : ℕ := 64 * (8 * m ^ 2) * baseL
    (1 - θ ^ 2 / 8) ^ (ℓ / 4) ≤ ε_rep / 4 ∧
      (1 / 2 : ℝ) ^ (2 * L_ε + logM + 4) ≤ ε_rep / 4 := by
  intro θ logM L_ε ε_rep baseL ℓ
  have hm_pos : 0 < m := by omega
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hθ0 : 0 ≤ θ := by positivity
  have hθhalf : θ ≤ 1 / 2 := by
    dsimp [θ]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
  have hεr_pos : 0 < ε_rep := by positivity
  have hsqrt_m : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ logM := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have h1 := Nat.le_pow_clog (by decide : 1 < 2) (m + 2)
      have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ logM :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [sq]; exact le_mul_of_one_le_left (by positivity) hm1_r⟩
    exact hsqrt_le.trans hm_le
  have hrew : 1 / (ε_rep / 4) = 16 * Real.sqrt (m : ℝ) * (1 / ε') := by
    dsimp [ε_rep]; field_simp; ring
  constructor
  · have h1 : 1 - θ ^ 2 / 8 ≤ Real.exp (-(θ ^ 2 / 8)) := by
      linarith [Real.add_one_le_exp (-(θ ^ 2 / 8))]
    have hnn : 0 ≤ 1 - θ ^ 2 / 8 := by nlinarith [hθ0, hθhalf]
    have hpow : (1 - θ ^ 2 / 8) ^ (ℓ / 4) ≤ Real.exp (-((ℓ / 4 : ℕ) : ℝ) * (θ ^ 2 / 8)) := by
      calc (1 - θ ^ 2 / 8) ^ (ℓ / 4) ≤ (Real.exp (-(θ ^ 2 / 8))) ^ (ℓ / 4) :=
            pow_le_pow_left₀ hnn h1 _
        _ = Real.exp (((ℓ / 4 : ℕ) : ℝ) * (-(θ ^ 2 / 8))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((ℓ / 4 : ℕ) : ℝ) * (θ ^ 2 / 8)) := by ring_nf
    refine hpow.trans ?_
    rw [← Real.exp_log (by positivity : 0 < ε_rep / 4)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : -Real.log (ε_rep / 4) = Real.log (1 / (ε_rep / 4)) := by
      rw [one_div, Real.log_inv]
    have hlog_bound : Real.log (1 / (ε_rep / 4)) ≤ (baseL : ℝ) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          _ = 1 := Real.log_exp 1
      have hle_arg : 1 / (ε_rep / 4) ≤ (2 : ℝ) ^ (logM + 4) * (1 / ε') := by
        rw [hrew, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm ((2 : ℝ) ^ logM) 16]
        gcongr
      calc Real.log (1 / (ε_rep / 4))
          ≤ Real.log ((2 : ℝ) ^ (logM + 4) * (1 / ε')) :=
            Real.log_le_log (by positivity) hle_arg
        _ = ((logM + 4 : ℕ) : ℝ) * Real.log 2 + Real.log (1 / ε') := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ ((logM + 4 : ℕ) : ℝ) * 1 + (L_ε : ℝ) := by
            gcongr; exact Nat.le_ceil _
        _ ≤ (baseL : ℝ) := by dsimp [baseL]; push_cast; linarith
    have hℓ4_ge : ((ℓ / 4 : ℕ) : ℝ) * (θ ^ 2 / 8) ≥ (baseL : ℝ) := by
      have hℓ4 : ℓ / 4 = 16 * (8 * m ^ 2) * baseL := by
        dsimp [ℓ]
        rw [show 64 * (8 * m ^ 2) * baseL = 4 * (16 * (8 * m ^ 2) * baseL) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rw [hℓ4]
      push_cast
      dsimp only [θ]
      have h16 : (16 * (8 * (m : ℝ) ^ 2) * (baseL : ℝ)) * ((1 / (m : ℝ)) ^ 2 / 8) =
          16 * (baseL : ℝ) := by field_simp [hm_r_pos.ne']
      rw [h16]
      linarith [Nat.cast_nonneg (α := ℝ) baseL]
    linarith [hlog_inv, hlog_bound, hℓ4_ge]
  · have h2pow : 1 / (ε_rep / 4) ≤ (2 : ℝ) ^ (2 * L_ε + logM + 4) := by
      have hinv_ε : 1 / ε' ≤ (2 : ℝ) ^ (2 * L_ε) := by
        have hexp4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
          have := Real.exp_one_lt_d9
          norm_num at this ⊢; linarith
        calc 1 / ε' = Real.exp (Real.log (1 / ε')) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (L_ε : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
          _ = (Real.exp 1) ^ L_ε := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ ((2 : ℝ) ^ 2) ^ L_ε := pow_le_pow_left₀ (by positivity) hexp4 _
          _ = (2 : ℝ) ^ (2 * L_ε) := by rw [← pow_mul]
      calc 1 / (ε_rep / 4) = 16 * Real.sqrt (m : ℝ) * (1 / ε') := hrew
        _ ≤ 16 * (2 : ℝ) ^ logM * (2 : ℝ) ^ (2 * L_ε) := by gcongr
        _ = (2 : ℝ) ^ (2 * L_ε + logM + 4) := by rw [pow_add, pow_add]; norm_num; ring
    rw [one_div_pow, one_div_le (by positivity) (by positivity)]
    exact h2pow

/-! ### Theorem `thm:fooling-mixing-groups` (Sections 2 & 5) -/

/-- **Theorem `thm:fooling-mixing-groups`** (Sections 2 & 5): for every finite mixing group `G`,
there is a constant `c_G : ℕ` (depending only on `G`) such that for every length `n : ℕ` and every
error `ε > 0`, there is an explicit pseudorandom generator `P : BitString s → BitString n` with
seed length
`s ≤ c_G * (Nat.clog 2 (n + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1) *`
`(Nat.ceil (Real.log (1 / min ε 1)) + 1)`
that `ε`-fools every length-`n` group program over `G` in any order. -/
theorem thm_fooling_mixing_groups {G : Type*} [Group G] [Fintype G]
    (hG : IsMixing G) :
    ∃ c_G : ℕ, ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ c_G * (Nat.clog 2 (n + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1) *
          (Nat.ceil (Real.log (1 / min ε 1)) + 1) ∧
        FoolsAnyOrderGroupPrograms G (genDist P) ε := by
  classical
  let : TopologicalSpace G := ⊥
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hθG : IsThetaMixing (1 / (m : ℝ)) G := hG.isThetaMixing_inv_card
  by_cases hm1 : m = 1
  · refine ⟨1, fun n ε hε => ⟨0, fun _ _ => false, by simp, fun prog σ => ?_⟩⟩
    simp only [foolsFn_iff]
    have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have heq : (genDist (fun (_ : BitString 0) (_ : Fin n) => false)).map (prog.evalOrder σ) =
        (uniformBits n).map (prog.evalOrder σ) := by
      ext g
      have h1 : ∀ P : PMF G, P g = 1 := fun P => by
        have hs := P.tsum_coe; rw [tsum_fintype, Finset.sum_eq_single g] at hs
        · exact hs
        · intro b _ hb; exact absurd (Subsingleton.elim b g) hb
        · intro h; exact absurd (Finset.mem_univ g) h
      rw [h1, h1]
    rw [heq, dist_self]; exact hε.le
  have hm2 : 2 ≤ m := by omega
  let θ : ℝ := 1 / (m : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθhalf : θ ≤ 1 / 2 := by
    dsimp [θ]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
  have hθ_pos : 0 < θ := by positivity
  let decConst : ℕ := 8 * m ^ 2
  have hdec_pos : 0 < decConst := by positivity
  let logM : ℕ := Nat.clog 2 (m + 2) + 1
  refine ⟨2 ^ 38 * decConst * (logM + 20) ^ 2, fun n ε hε => ?_⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let L_n : ℕ := Nat.clog 2 (n + 2)
  let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
  let ε_rep : ℝ := ε' / (4 * Real.sqrt (m : ℝ))
  have hεr_pos : 0 < ε_rep := by positivity
  let baseL : ℕ := L_ε + logM + 10
  let ℓ : ℕ := 64 * decConst * baseL
  have hℓ_pos : 0 < ℓ := by positivity
  let d_sm : ℕ := max 1 (Nat.clog 2 (n + 1))
  let r_sm : ℕ := max 1 ((ℓ + 1) / 2 + Nat.clog 2 (ℓ * d_sm + 1) +
      Nat.clog 2 (Nat.ceil (1 / (ε_rep / 4)) + 1) + 1)
  obtain ⟨genSmall, hgenSmall⟩ :=
    exists_almostKWiseIndep_generator n ℓ (by positivity : 0 < ε_rep / 4)
  let m_mom : ℕ := ℓ / 64
  have hm_mom_pos : 1 ≤ m_mom := by
    have hm_eq : m_mom = decConst * baseL := by
      dsimp [m_mom, ℓ]
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
    rw [hm_eq]
    exact Nat.mul_pos hdec_pos (by positivity)
  let k_sel : ℕ := 2 * m_mom
  let d_sel : ℕ := max L_n (max 1 (Nat.clog 2 (n + 1)))
  obtain ⟨genSelBits, hgenSelBits⟩ := exists_kWiseIndependentHash n L_n k_sel
  let eSel : BitString L_n ≃ Fin (2 ^ L_n) :=
    Fintype.equivFinOfCardEq (by simp : Fintype.card (BitString L_n) = 2 ^ L_n)
  let genSel : BitString (k_sel * d_sel) → Fin n → Fin (2 ^ L_n) :=
    fun u j => eSel (genSelBits u j)
  have hgenSel : IsKWiseIndependentHash k_sel genSel :=
    hgenSelBits.map_equiv eSel
  let b_bkt : ℕ := Nat.clog 2 (ℓ + 2) + 30
  obtain ⟨B_cnt, hB_cnt⟩ : ∃ B_cnt : ℕ, B_cnt = 2 ^ b_bkt := ⟨2 ^ b_bkt, rfl⟩
  let k_bkt : ℕ := min (3 * ℓ) n
  let d_bkt : ℕ := max b_bkt (max 1 (Nat.clog 2 (n + 1)))
  obtain ⟨genBktBits, hgenBktBits⟩ := exists_kWiseIndependentHash n b_bkt k_bkt
  let eBkt : BitString b_bkt ≃ Fin B_cnt :=
    Fintype.equivFinOfCardEq (by simp [hB_cnt] : Fintype.card (BitString b_bkt) = B_cnt)
  let genBkt : BitString (k_bkt * d_bkt) → Fin n → Fin B_cnt :=
    fun u j => eBkt (genBktBits u j)
  have hgenBkt : IsKWiseIndependentHash k_bkt genBkt :=
    hgenBktBits.map_equiv eBkt
  let sSmall : ℕ := 2 * r_sm
  let sSel : ℕ := k_sel * d_sel
  let sBkt : ℕ := k_bkt * d_bkt
  let sM : ℕ := L_n * B_cnt
  let s : ℕ := sSmall + sSel + sBkt + sM
  let getSmall (u : BitString s) : BitString sSmall := fun j => u ⟨j.1, by omega⟩
  let getSel (u : BitString s) : BitString sSel := fun j => u ⟨sSmall + j.1, by omega⟩
  let getBkt (u : BitString s) : BitString sBkt := fun j => u ⟨sSmall + sSel + j.1, by omega⟩
  let getM (u : BitString s) (i : Fin L_n) (b : Fin B_cnt) : Bool :=
    u ⟨sSmall + sSel + sBkt + i.1 * B_cnt + b.1, by
      have h1 : i.1 * B_cnt + b.1 < (i.1 + 1) * B_cnt := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left b.2 _
      have h2 : (i.1 + 1) * B_cnt ≤ L_n * B_cnt :=
        Nat.mul_le_mul_right B_cnt (Nat.succ_le_of_lt i.2)
      omega⟩
  let selBit (uSel : BitString sSel) (i : Fin L_n) (j : Fin n) : Bool :=
    decide ((genSel uSel j).1 < 2 ^ (L_n - i.1))
  let xorList (bs : List Bool) : Bool := bs.foldl xor false
  let P : BitString s → BitString n := fun u j =>
    xor (genSmall (getSmall u) j)
      (xorList ((List.finRange L_n).map fun i =>
        selBit (getSel u) i j && getM u i (genBkt (getBkt u) j)))
  have hs_le : s ≤ 2 ^ 38 * decConst * (logM + 20) ^ 2 * (L_n + L_ε + 1) * (L_ε + 1) := by
    have hs_eq : s = sSmall + sSel + sBkt + L_n * 2 ^ b_bkt := by dsimp [s, sM]; rw [hB_cnt]
    rw [hs_eq]
    exact mixing_prg_seed_bound (n := n) hm_pos hε'_pos hε'_le1
  refine ⟨s, P, hs_le, fun prog σ => ?_⟩
  clear hs_le
  simp only [foolsFn_iff]
  refine (claim_closeness ((genDist P).map (prog.evalOrder σ))
      ((uniformBits n).map (prog.evalOrder σ)) (ε := 2 * ε_rep) (by positivity) ?_).trans ?_
  · intro c
    have hmap_exp : ∀ D : PMF (BitString n),
        ∑ g : G, ((D.map (prog.evalOrder σ)) g).toReal • irrepMatrix c.model g =
        matrixExpect D (fun x => irrepMatrix c.model (prog.evalOrder σ x)) := by
      intro D
      simp only [matrixExpect_eq_sum]
      simp only [PMF.map_apply, tsum_fintype]
      trans ∑ g : G, ∑ x : BitString n, (D x).toReal •
          if g = prog.evalOrder σ x then irrepMatrix c.model g else 0
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [ENNReal.toReal_sum (fun x _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (prog.evalOrder σ x)]
      · simp
      · intro g _ hg; simp [hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap_exp (genDist P), hmap_exp (uniformBits n)]
    let S : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n => irrepMatrix c.model (prog.elems j) ≠ 1
    let t : ℕ := S.card
    have hdep_S : ∀ x₁ x₂ : BitString n, S.restrict x₁ = S.restrict x₂ →
        irrepMatrix c.model (prog.evalOrder σ x₁) = irrepMatrix c.model (prog.evalOrder σ x₂) := by
      intro x₁ x₂ hagree
      simp only [GroupProgram.evalOrder_eq_prod]
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      by_cases hmem : σ i ∈ S
      · have hx : x₁ (σ i) = x₂ (σ i) := by
          simpa [Finset.restrict] using congrFun hagree ⟨σ i, hmem⟩
        rw [hx]
      · have h1 : irrepMatrix c.model (prog.elems (σ i)) = 1 := by
          simpa [S] using hmem
        cases x₁ (σ i) <;> cases x₂ (σ i) <;> simp [h1, map_one]
    let sRest : ℕ := sSel + sBkt + sM
    let eTop : BitString s ≃ BitString sSmall × BitString sRest :=
      { toFun := fun u => (getSmall u, fun j => u ⟨sSmall + j.1, by omega⟩)
        invFun := fun p idx =>
          if h : idx.1 < sSmall then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - sSmall, by omega⟩
        left_inv := fun u => by
          funext idx; by_cases h : idx.1 < sSmall
          · simp [getSmall, h]
          · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨u1, u2⟩ => by
          apply Prod.ext
          · funext j; simp [getSmall, j.2]
          · funext j
            have hnot : ¬ (sSmall + j.1 < sSmall) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    let P_rest (uRest : BitString sRest) : BitString n := fun j =>
      let uSel : BitString sSel := fun r => uRest ⟨r.1, by omega⟩
      let uBkt : BitString sBkt := fun r => uRest ⟨sSel + r.1, by omega⟩
      let uM (i : Fin L_n) (b : Fin B_cnt) : Bool :=
        uRest ⟨sSel + sBkt + i.1 * B_cnt + b.1, by
          have h1 : i.1 * B_cnt + b.1 < (i.1 + 1) * B_cnt := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left b.2 _
          have h2 : (i.1 + 1) * B_cnt ≤ L_n * B_cnt :=
            Nat.mul_le_mul_right B_cnt (Nat.succ_le_of_lt i.2)
          omega⟩
      xorList ((List.finRange L_n).map fun i => selBit uSel i j && uM i (genBkt uBkt j))
    have hP_xor : genDist P = pmfXor (genDist genSmall) (genDist P_rest) := by
      rw [pmfXor_eq_bind, genDist_eq_map, genDist_eq_map, PMF.bind_map]
      ext z
      simp only [genDist_eq_map, PMF.bind_apply, PMF.map_comp, PMF.map_apply,
        uniformBits_eq_uniformOfFintype,
        PMF.uniformOfFintype_apply, tsum_fintype, Function.comp_apply]
      have hcard_s : (Fintype.card (BitString s) : ENNReal) =
          (Fintype.card (BitString sSmall) : ENNReal) *
            (Fintype.card (BitString sRest) : ENNReal) := by
        have := Fintype.card_congr eTop; rw [Fintype.card_prod] at this; exact_mod_cast this
      rw [hcard_s, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eTop _ _ fun u => ?_
      have heq : P u = bitXor (genSmall (eTop u).1) (P_rest (eTop u).2) := by
        funext j
        dsimp only [P, bitXor_apply, P_rest, eTop, Equiv.coe_fn_mk]
        refine congrArg (xor (genSmall (getSmall u) j)) (congrArg xorList ?_)
        refine List.map_congr_left fun i _ => ?_
        have hBktEq : getBkt u = fun r : Fin sBkt => u ⟨sSmall + (sSel + r.1), by omega⟩ := by
          funext r; dsimp only [getBkt]; exact congrArg u (Fin.ext (by dsimp only; omega))
        rw [hBktEq]
        refine congrArg (and (selBit (getSel u) i j)) ?_
        dsimp only [getM]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      rw [heq]
      simp only [mul_ite, mul_zero]
      rfl
    by_cases ht : t ≤ ℓ
    · have hunif_S : (uniformBits n).map S.restrict = PMF.uniformOfFintype (S → Bool) := by
        ext v
        simp only [uniformBits_eq_uniformOfFintype, PMF.map_apply, PMF.uniformOfFintype_apply,
          tsum_fintype]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun x : BitString n => v = S.restrict x).card =
            2 ^ (n - S.card) := by
          have hbij : (Finset.univ.filter fun x : BitString n => v = S.restrict x).card =
              Fintype.card ({i : Fin n // i ∉ S} → Bool) := by
            refine Finset.card_bij (fun x _ i => x i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              funext i
              by_cases hi : i ∈ S
              · have h1 := congrFun (Finset.mem_filter.mp hx₁).2 ⟨i, hi⟩
                have h2 := congrFun (Finset.mem_filter.mp hx₂).2 ⟨i, hi⟩
                simp only [Finset.restrict] at h1 h2; rw [← h1, ← h2]
              · exact congrFun heq ⟨i, hi⟩
            · intro b _
              refine ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else b ⟨i, hi⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                funext ⟨i, hi⟩; simp [Finset.restrict, hi]
              · funext ⟨i, hi⟩; simp [hi]
          rw [hbij]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_coe]
        rw [hcard]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        have h2n : (2 : ENNReal) ^ n = (2 : ENNReal) ^ (n - S.card) * (2 : ENNReal) ^ S.card := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        push_cast
        rw [h2n, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
      have hdist_S :
          dist ((genDist P).map S.restrict) ((uniformBits n).map S.restrict) ≤ ε_rep / 4 := by
        rw [hP_xor]
        refine (dist_pmfXor_restrict_le (genDist genSmall) (genDist P_rest) S).trans ?_
        rw [hunif_S]
        exact hgenSmall S ht
      let M_S (v : S → Bool) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
        irrepMatrix c.model (prog.evalOrder σ fun i => if hi : i ∈ S then v ⟨i, hi⟩ else false)
      have hfac : ∀ x : BitString n,
          irrepMatrix c.model (prog.evalOrder σ x) = M_S (S.restrict x) := fun x =>
        hdep_S x _ (by funext ⟨i, hi⟩; simp [hi])
      have hexp_S : ∀ D : PMF (BitString n),
          matrixExpect D (fun x => irrepMatrix c.model (prog.evalOrder σ x)) =
          ∑ v : S → Bool, ((D.map S.restrict) v).toReal • M_S v := by
        intro D; simp only [matrixExpect_eq_sum]; simp_rw [hfac]; simp only [PMF.map_apply,
          tsum_fintype]; symm
        trans ∑ v : S →
          Bool, ∑ x : BitString n, (D x).toReal • if v = S.restrict x then M_S v else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [ENNReal.toReal_sum (fun x _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.sum_smul]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_eq_single (S.restrict x)]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hexp_S (genDist P), hexp_S (uniformBits n), ← Finset.sum_sub_distrib]
      calc ‖∑ v : S → Bool, (((genDist P).map S.restrict v).toReal • M_S v -
              (((uniformBits n).map S.restrict v).toReal • M_S v))‖
          ≤ ∑ v : S → Bool, ‖(((genDist P).map S.restrict v).toReal -
              (((uniformBits n).map S.restrict v).toReal)) • M_S v‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => by rw [sub_smul])
        _ ≤ ∑ v : S → Bool, |((genDist P).map S.restrict v).toReal -
              (((uniformBits n).map S.restrict v).toReal)| :=
              Finset.sum_le_sum fun v _ => by
                rw [norm_smul, Real.norm_eq_abs]
                simpa [mul_one] using
                  mul_le_mul_of_nonneg_left (opNorm_irrepMatrix_le_one c.model _) (abs_nonneg _)
        _ = 2 * dist ((genDist P).map S.restrict) ((uniformBits n).map S.restrict) := by
              rw [Cslib.Probability.PMF.dist_eq]; ring
        _ ≤ 2 * ε_rep := by linarith
    · -- Case 2: `t > ℓ`!
      push Not at ht
      obtain ⟨hdecay, h2pow_le⟩ := mixing_decay_and_pow_bounds hm2 hε'_pos
      have hunif_small :
          ‖matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (prog.evalOrder σ x))‖ ≤
            ε_rep / 4 := by
        have hirr := claim_irreps_mixing_pow hθ0 hθhalf hθG prog σ c
        refine hirr.trans ?_
        have hθsq : θ ^ 2 ≤ 1 / 4 := by
          rw [sq]; exact (mul_le_mul hθhalf hθhalf hθ0 (by norm_num)).trans (by norm_num)
        have hbase0 : 0 ≤ 1 - θ ^ 2 / 8 :=
          sub_nonneg.mpr ((div_le_div_of_nonneg_right hθsq (by norm_num)).trans (by norm_num))
        have hbase1 : 1 - θ ^ 2 / 8 ≤ 1 := sub_le_self 1 (by positivity)
        have hle : (1 - θ ^ 2 / 8) ^ t ≤ (1 - θ ^ 2 / 8) ^ (ℓ / 4) :=
          pow_le_pow_of_le_one hbase0 hbase1 ((Nat.div_le_self ℓ 4).trans ht.le)
        exact hle.trans hdecay
      have ht_le_n : t ≤ n := Finset.card_le_univ S |>.trans (by simp)
      have hex_i : ∃ i : Fin L_n, 2 ^ i.1 * ℓ ≤ t ∧ t < 2 ^ (i.1 + 1) * ℓ := by
        let i0 : ℕ := Nat.log 2 (t / ℓ)
        have htℓ_pos : 1 ≤ t / ℓ := Nat.div_pos ht.le hℓ_pos
        have hlo : 2 ^ i0 ≤ t / ℓ := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp htℓ_pos)
        have hhi : t / ℓ < 2 ^ (i0 + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hi0_lt : i0 < L_n := by
          have hpow_le : 2 ^ i0 < n + 2 := by
            have h1 : 2 ^ i0 * ℓ ≤ t :=
              (Nat.mul_le_mul_right ℓ hlo).trans (Nat.div_mul_le_self t ℓ)
            have h2 : 2 ^ i0 ≤ t := (Nat.le_mul_of_pos_right _ hℓ_pos).trans h1
            exact Nat.lt_of_le_of_lt (h2.trans ht_le_n) (Nat.lt_add_of_pos_right (by decide))
          by_contra hge; push Not at hge
          have h1 : n + 2 ≤ 2 ^ L_n := Nat.le_pow_clog (by decide) (n + 2)
          have h2 : 2 ^ L_n ≤ 2 ^ i0 := Nat.pow_le_pow_right (by decide) hge
          exact not_lt_of_ge (h1.trans h2) hpow_le
        refine ⟨⟨i0, hi0_lt⟩, (Nat.mul_le_mul_right ℓ hlo).trans (Nat.div_mul_le_self t ℓ), ?_⟩
        have hdiv : t < (t / ℓ + 1) * ℓ := by
          rw [Nat.add_mul, one_mul, mul_comm (t / ℓ) ℓ]
          calc t = ℓ * (t / ℓ) + t % ℓ := (Nat.div_add_mod t ℓ).symm
            _ < ℓ * (t / ℓ) + ℓ := Nat.add_lt_add_left (Nat.mod_lt t hℓ_pos) _
        exact hdiv.trans_le (Nat.mul_le_mul_right ℓ hhi)
      obtain ⟨iStar, hiLo, hiHi⟩ := hex_i
      let J (uSel : BitString sSel) : Finset (Fin n) :=
        S.filter fun j => selBit uSel iStar j = true
      have hm_ge4 : 4 * (2 * L_ε + logM + 4) ≤ m_mom := by
        have hm_eq : m_mom = decConst * baseL := by
          dsimp [m_mom, ℓ]
          rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
        have hdec_ge : 8 ≤ decConst := by
          dsimp [decConst]; have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos; omega
        rw [hm_eq]
        calc 4 * (2 * L_ε + logM + 4) ≤ 8 * baseL := by dsimp [baseL]; omega
          _ ≤ decConst * baseL := Nat.mul_le_mul_right baseL hdec_ge
      have hbad_sel :
          (∑ uSel : BitString sSel with ¬ (ℓ / 2 ≤ (J uSel).card ∧ (J uSel).card ≤ 3 * ℓ),
            ((uniformBits sSel) uSel).toReal) ≤ ε_rep / 4 := by
        have h64 : 64 * m_mom = ℓ := by
          have hm_eq : m_mom = decConst * baseL := by
            dsimp [m_mom, ℓ]
            rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
          rw [hm_eq]; dsimp [ℓ]; ring
        have h45 := mixing_bad_sel_le hℓ_pos hm_mom_pos h64 genSel hgenSel S iStar hiLo hiHi
        have hpow4 : ((4 / 5 : ℝ) ^ 4) ≤ 1 / 2 := by norm_num
        refine h45.trans ?_
        calc (4 / 5 : ℝ) ^ m_mom ≤ (4 / 5 : ℝ) ^ (4 * (2 * L_ε + logM + 4)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge4
          _ = ((4 / 5 : ℝ) ^ 4) ^ (2 * L_ε + logM + 4) := by rw [pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ (2 * L_ε + logM + 4) := pow_le_pow_left₀ (by norm_num) hpow4 _
          _ ≤ ε_rep / 4 := h2pow_le
      have hhalf_m_le : (1 / 2 : ℝ) ^ m_mom ≤ ε_rep / 4 := by
        calc (1 / 2 : ℝ) ^ m_mom ≤ (1 / 2 : ℝ) ^ (2 * L_ε + logM + 4) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ ε_rep / 4 := h2pow_le
      -- Step 2b: Conditioned on a good `uSel` (`ℓ / 2 ≤ |J uSel| ≤ 3 * ℓ`), since `genBkt` is
      -- `min (3 * ℓ) n`-wise independent, `genBkt uBkt` on `J uSel` is uniform on
      -- `J uSel → Fin B_cnt`, so by `card_isolated_buckets_ge` + `prob_repeats_ge_le`,
      -- `Pr_{uBkt}[#{isolated buckets of J uSel} < ℓ / 4] ≤ ε_rep / 4`.
      let isoCount (uSel : BitString sSel) (uBkt : BitString sBkt) : ℕ :=
        (Finset.univ.filter fun b : Fin B_cnt =>
          ((J uSel).filter fun j => genBkt uBkt j = b).card = 1).card
      have hbad_bkt : ∀ uSel : BitString sSel,
          ℓ / 2 ≤ (J uSel).card → (J uSel).card ≤ 3 * ℓ →
          (∑ uBkt : BitString sBkt with isoCount uSel uBkt < ℓ / 4,
            ((uniformBits sBkt) uBkt).toReal) ≤ ε_rep / 4 := by
        intro uSel hJlo hJhi
        have hB_pos : 0 < B_cnt := by rw [hB_cnt]; positivity
        have hB_ge : 2 ^ 30 * ℓ ≤ B_cnt := by
          have h1 : ℓ ≤ 2 ^ Nat.clog 2 (ℓ + 2) :=
            (Nat.le_add_right ℓ 2).trans (Nat.le_pow_clog (b := 2) (by decide) (ℓ + 2))
          have h2 : 2 ^ 30 * ℓ ≤ 2 ^ 30 * 2 ^ Nat.clog 2 (ℓ + 2) := Nat.mul_le_mul_left _ h1
          have h3 : 2 ^ 30 * 2 ^ Nat.clog 2 (ℓ + 2) = B_cnt := by
            rw [hB_cnt]; dsimp [b_bkt]; rw [pow_add, mul_comm]; ring
          exact h3 ▸ h2
        have hℓ8 : ℓ = 8 * (ℓ / 8) := by
          have hdiv : ℓ / 8 = 8 * decConst * baseL := by
            dsimp [ℓ]; rw [show 64 * decConst * baseL = 8 * (8 * decConst * baseL) by ring]
            exact Nat.mul_div_right _ (by decide)
          rw [hdiv]; dsimp [ℓ]; ring
        have hJ_le_k : (J uSel).card ≤ k_bkt :=
          le_min hJhi ((Finset.card_le_univ (J uSel)).trans (by simp))
        have hstep := mixing_bad_bkt_le hB_pos hB_ge hℓ8 genBkt hgenBkt (J uSel) hJlo hJhi hJ_le_k
        have hm_le_ℓ8 : m_mom ≤ ℓ / 8 := by
          have h1 : m_mom = decConst * baseL := by
            dsimp [m_mom, ℓ]; rw [show 64 * decConst * baseL = 64 * (decConst * baseL) by ring]
            exact Nat.mul_div_right _ (by decide)
          have h2 : ℓ / 8 = 8 * (decConst * baseL) := by
            dsimp [ℓ]; rw [show 64 * decConst * baseL = 8 * (8 * (decConst * baseL)) by ring]
            exact Nat.mul_div_right _ (by decide)
          omega
        exact hstep.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le_ℓ8).trans
          hhalf_m_le)
      -- Step 2c: Average over isolated-bucket bits via `mixing_good_inner` and
      -- `mixing_gen_small_le`.
      let makeSeed :
          BitString sSmall × BitString sSel × BitString sBkt × (Fin L_n → Fin B_cnt → Bool) →
          BitString s := fun ⟨uSm, uSe, uBk, mat⟩ k =>
        if h1 : k.1 < sSmall then uSm ⟨k.1, h1⟩
        else if h2 : k.1 < sSmall + sSel then uSe ⟨k.1 - sSmall, by omega⟩
        else if h3 : k.1 < sSmall + sSel + sBkt then uBk ⟨k.1 - (sSmall + sSel), by omega⟩
        else
          let rem := k.1 - (sSmall + sSel + sBkt)
          have hB_pos : 0 < B_cnt := by rw [hB_cnt]; positivity
          have hrem_lt : rem < L_n * B_cnt := by dsimp [rem, s]; omega
          mat ⟨rem / B_cnt, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨rem % B_cnt,
            Nat.mod_lt _ hB_pos⟩
      let eSeed :
          BitString s ≃
          BitString sSmall × BitString sSel × BitString sBkt × (Fin L_n → Fin B_cnt → Bool) :=
        { toFun := fun u => (getSmall u, getSel u, getBkt u, getM u)
          invFun := makeSeed
          left_inv := fun u => by
            funext k
            dsimp only [makeSeed, getSmall, getSel, getBkt, getM]
            split_ifs with h1 h2 h3
            · rfl
            · exact congrArg u (Fin.ext (by change sSmall + (k.1 - sSmall) = k.1; omega))
            · exact congrArg u (Fin.ext (by
                change sSmall + sSel + (k.1 - (sSmall + sSel)) = k.1; omega))
            · exact congrArg u (Fin.ext (by
                let rem := k.1 - (sSmall + sSel + sBkt)
                have hmul : (rem / B_cnt) * B_cnt + rem % B_cnt = rem := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod rem B_cnt
                change sSmall + sSel + sBkt + (rem / B_cnt) * B_cnt + rem % B_cnt = k.1
                rw [Nat.add_assoc (sSmall + sSel + sBkt), hmul]
                exact Nat.add_sub_of_le (by omega)))
          right_inv := fun ⟨uSm, uSe, uBk, mat⟩ => by
            refine Prod.ext (by funext j; simp [getSmall, makeSeed, j.2])
              (Prod.ext (by funext j; simp [getSel, makeSeed, show ¬ (sSmall +
                j.1 < sSmall) by omega,
                show sSmall + j.1 < sSmall + sSel by omega])
              (Prod.ext (by funext j; simp [getBkt, makeSeed,
                show ¬ (sSmall + sSel + j.1 < sSmall) by omega,
                show ¬ (sSmall + sSel + j.1 < sSmall + sSel) by omega,
                show sSmall + sSel + j.1 < sSmall + sSel + sBkt by omega]) (by
              funext i b
              have h1 : ¬ (sSmall + sSel + sBkt + i.1 * B_cnt + b.1 < sSmall) := by omega
              have h2 : ¬ (sSmall + sSel + sBkt + i.1 * B_cnt + b.1 < sSmall + sSel) := by omega
              have h3 : ¬ (sSmall + sSel + sBkt + i.1 * B_cnt + b.1 < sSmall + sSel + sBkt) := by
                omega
              simp only [getM, makeSeed, h1, h2, h3, ↓reduceDIte]
              have hsub : sSmall + sSel + sBkt + i.1 * B_cnt + b.1 - (sSmall + sSel + sBkt) =
                  b.1 + B_cnt * i.1 := by ring_nf; omega
              have hB_pos : 0 < B_cnt := by rw [hB_cnt]; positivity
              exact congrArg₂ (mat · ·)
                (Fin.ext (by simp only [hsub, Nat.add_mul_div_left _ _ hB_pos,
                  Nat.div_eq_of_lt b.2, zero_add]))
                (Fin.ext (by simp only [hsub, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt b.2]))))) }
      have hP_make : ∀ uSm uSe uBk mat,
          P (makeSeed (uSm, uSe, uBk, mat)) = fun j =>
            xor (genSmall uSm j)
              (xorList ((List.finRange L_n).map fun i => selBit uSe i j && mat i (genBkt uBk j)))
                := by
        intro uSm uSe uBk mat
        have he := eSeed.right_inv (uSm, uSe, uBk, mat)
        have hSm : getSmall (makeSeed (uSm, uSe, uBk, mat)) = uSm := congrArg Prod.fst he
        have hSe : getSel (makeSeed (uSm, uSe, uBk, mat)) = uSe := congrArg (fun x => x.2.1) he
        have hBk : getBkt (makeSeed (uSm, uSe, uBk, mat)) = uBk := congrArg (fun x => x.2.2.1) he
        have hMat : getM (makeSeed (uSm, uSe, uBk, mat)) = mat := congrArg (fun x => x.2.2.2) he
        funext j; simp only [P, hSm, hSe, hBk, hMat]
      let evalMat (uSm : BitString sSmall) (uSe : BitString sSel) (uBk : BitString sBkt)
          (mat : Fin L_n → Fin B_cnt → Bool) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
        irrepMatrix c.model (prog.evalOrder σ (P (makeSeed (uSm, uSe, uBk, mat))))
      have hgood_inner : ∀ (uSm : BitString sSmall) (uSe : BitString sSel) (uBk : BitString sBkt),
          ℓ / 4 ≤ isoCount uSe uBk →
          ‖∑ mat : Fin L_n → Fin B_cnt → Bool,
              (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
                evalMat uSm uSe uBk mat‖ ≤ ε_rep / 4 := by
        intro uSm uSe uBk hiso_ge
        have heq_sum :
            (∑ mat : Fin L_n → Fin B_cnt → Bool,
              (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
                evalMat uSm uSe uBk mat) =
            ∑ mat : Fin L_n → Fin B_cnt → Bool,
              (PMF.uniformOfFintype (Fin L_n → Fin B_cnt → Bool) mat).toReal •
                irrepMatrix c.model (prog.evalOrder σ fun x =>
                  xor (genSmall uSm x) (List.foldl xor false ((List.finRange L_n).map fun i =>
                    selBit uSe i x && mat i (genBkt uBk x)))) :=
          Finset.sum_congr rfl fun mat _ => by dsimp only [evalMat]; rw [hP_make uSm uSe uBk mat]
        rw [heq_sum]
        have hJeq : J uSe = Finset.univ.filter fun j : Fin n =>
            irrepMatrix c.model (prog.elems j) ≠ 1 ∧ selBit uSe iStar j = true := by
          ext j; simp [J, S]
        exact mixing_good_inner hθ0 hθhalf hθG c prog σ iStar (genSmall uSm) (selBit uSe)
          (genBkt uBk) (ε_rep / 4) hdecay (by rwa [← hJeq])
      have hgen_small :
          ‖matrixExpect (genDist P) (fun x => irrepMatrix c.model (prog.evalOrder σ x))‖ ≤
            3 * (ε_rep / 4) := by
        refine mixing_gen_small_le P eSeed (fun x => irrepMatrix c.model (prog.evalOrder σ x))
          (fun x => opNorm_irrepMatrix_le_one c.model _)
          (fun uSe => ℓ / 2 ≤ (J uSe).card ∧ (J uSe).card ≤ 3 * ℓ)
          (fun uSe uBk => ℓ / 4 ≤ isoCount uSe uBk)
          (ε_rep / 4) (by positivity) hbad_sel ?_ hgood_inner
        intro uSe ⟨hlo, hhi⟩
        have hfilt_eq :
            (Finset.univ.filter fun uBk : BitString sBkt => ¬ ℓ / 4 ≤ isoCount uSe uBk) =
            Finset.univ.filter fun uBk : BitString sBkt => isoCount uSe uBk < ℓ / 4 := by
          ext uBk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        rw [hfilt_eq]; exact hbad_bkt uSe hlo hhi
      exact (norm_sub_le _ _).trans (by linarith [hgen_small, hunif_small])
  · dsimp [ε_rep]
    have hsq : Real.sqrt (m : ℝ) ≠ 0 := by positivity
    have h1 : Real.sqrt (m : ℝ) * (2 * (ε' / (4 * Real.sqrt (m : ℝ)))) / 2 = ε' / 4 := by
      field_simp
    rw [h1]; linarith

end Papers.arxiv_2506_01832
