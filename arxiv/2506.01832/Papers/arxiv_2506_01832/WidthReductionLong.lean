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
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionLongHelpers
public import Papers.arxiv_2506_01832.WidthReductionShort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width reduction for long block products (Section 6)

This module proves Lemma `lem:1bit-product` and Theorem `thm:width-reduction` of Chin Ho Lee and
Emanuele Viola, *Pseudorandom bits for non-commutative programs* (`arXiv:2506.01832`), building on
`WidthReductionLongHelpers.lean`:

* `lem_1bit_product` (`lem:1bit-product`): random restriction reduces long `(ℓ, 3 * w, 2 * L)`
  block products to `(ℓ', 1, 3 * L)` block products retaining `≥ 2^(2 * w - 7) * θ⁻¹^2`
  non-constant blocks under any map `φ`.
* `thm_width_reduction` (`thm:width-reduction`): lifts any PRG `P₁` fooling `(ℓ', 1, 3 * L)`
  block products over a `θ`-mixing group `G` to a PRG `P = D + T ∧ P₁` fooling every irreducible
  representation `ρ_c` of `G` on long `(ℓ, 3 * w, 2 * L)` block products.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

private lemma lem_1bit_part1 {n ℓ w L k : ℕ} {G α : Type*} [Group G]
    (φ : G → α) {θ p δ : ℝ}
    (hw : 12 ≤ w) (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hℓ_hi : (ℓ : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5)
    (hp_lo : (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27 ≤ p)
    (hp_hi : p ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3)
    (hk : 6 * (L / w + 2) * w ≤ k)
    (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ (2 : ℝ) ^ (-(92 * w * (L / w + 2) + L + 4 : ℤ)) * θ ^ (6 * (L / w + 2) + 3))
    {D T : PMF (BitString n)}
    (hD : IsAlmostKWiseIndep k δ D)
    (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ (3 * w) (2 * L) G)
    (hNC_lo : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 ≤
      ((@Finset.filter _ (fun i : Fin ℓ =>
        ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b))
        (Classical.decPred _) Finset.univ).card : ℝ)) :
    let NC : Finset (Fin ℓ) := @Finset.filter _ (fun i : Fin ℓ =>
      ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b))
      (Classical.decPred _) Finset.univ
    let J₁ (d t : BitString n) : Finset (Fin ℓ) := @Finset.filter _ (fun i =>
      ((B.blocks i).filter fun j => t j = true).card = 1 ∧
      ∃ x₁ x₂ : BitString n,
        φ (B.blockFn i ((B.blocks i).restrict (restrictAssign d t x₁))) ≠
        φ (B.blockFn i ((B.blocks i).restrict (restrictAssign d t x₂))))
      (Classical.decPred _) NC
    (∑ q : BitString n × BitString n with
        ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2,
      ((pmfPair D T) q).toReal) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
  classical
  intro NC J₁
  have hw1 : 1 ≤ w := by omega
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hθinv_ge : (2 : ℝ) ≤ θ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hθ0]; exact (show θ ≤ 2⁻¹ by linarith)
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
  have hp1 : p ≤ 1 := by
    refine hp_hi.trans ?_
    have h2 : (2 : ℝ) ^ (-(25 * w : ℤ)) ≤ 1 := by
      rw [zpow_neg, show (25 * w : ℤ) = ((25 * w : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h3 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ0.le hθ1
    calc (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 ≤ 1 * 1 := mul_le_mul h2 h3 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set m : ℕ := L / w + 2
  have hm_ge2 : 2 ≤ m := Nat.le_add_left 2 (L / w)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (w - 11) := by
    have hL1 : L + 1 ≤ 2 ^ (w - 12) := by
      calc L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) _
        _ ≤ 2 ^ (w - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm_le : m ≤ 2 ^ (w - 11) := by
      have hdiv : L / w ≤ L := Nat.div_le_self L w
      have h1 : 1 ≤ 2 ^ (w - 12) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (w - 11) = 2 * 2 ^ (w - 12) := by
        rw [show w - 11 = (w - 12) + 1 by omega, pow_succ']
      omega
    exact_mod_cast hm_le
  suffices _ : True by
    let eNC : Fin NC.card ≃ NC := (Fintype.equivFinOfCardEq (Fintype.card_coe NC)).symm
    let X (idx : Fin NC.card) (q : BitString n × BitString n) : ℝ :=
      if (eNC idx).1 ∈ J₁ q.1 q.2 then 1 else 0
    have hX0 : ∀ idx q, 0 ≤ X idx q := fun idx q => by dsimp [X]; split_ifs <;> norm_num
    have hX1 : ∀ idx q, X idx q ≤ 1 := fun idx q => by dsimp [X]; split_ifs <;> norm_num
    let pi_D (idx : Fin NC.card) : ℝ :=
      ∑ q : BitString n × BitString n, ((pmfPair D T) q).toReal * X idx q
    let μ : ℝ := ∑ idx : Fin NC.card, pi_D idx
    have hsumX : ∀ q : BitString n × BitString n,
        ∑ idx : Fin NC.card, X idx q = ((J₁ q.1 q.2).card : ℝ) := by
      intro q
      dsimp only [X]
      rw [Equiv.sum_comp eNC (fun i : NC => if i.1 ∈ J₁ q.1 q.2 then (1 : ℝ) else 0),
        Finset.sum_coe_sort NC (fun i => if i ∈ J₁ q.1 q.2 then (1 : ℝ) else 0),
        ← Finset.sum_filter]
      have hfilt : NC.filter (fun i => i ∈ J₁ q.1 q.2) = J₁ q.1 q.2 := by
        ext i; simp [J₁]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Lower bound each `pi_D idx`.
    have hpi_ge : ∀ idx : Fin NC.card, (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54 ≤ pi_D idx := by
      intro idx
      let i : Fin ℓ := (eNC idx).1
      have hi_nc : ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b) :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (eNC idx).2 |>.2
      have hexact := single_block_restrict_prob_ge hw1 hp0 hp1 (B.blocks i) (B.card_blocks i)
        (fun a => φ (B.blockFn i a)) hi_nc
      -- `(1 - p) ^ (3 * w - 1) ≥ 1 / 2`, so `((1 - p) / 2) ^ (3 * w - 1) ≥ 2 ^ (-(3 * w))`.
      have h1mp_pow : (1 / 2 : ℝ) ≤ (1 - p) ^ (3 * w - 1) := by
        have hbern : 1 - ((3 * w - 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (3 * w - 1) := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (3 * w - 1)
          simpa [sub_eq_add_neg, mul_neg] using this
        have h3wp : ((3 * w - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
          have h6w : (6 * w : ℝ) ≤ (2 : ℝ) ^ (25 * w) := by
            exact_mod_cast six_mul_le_two_pow_25 w hw1
          have hp_le : p ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) := by
            refine hp_hi.trans ?_
            have hth : θ ^ 3 ≤ 1 := pow_le_one₀ hθ0.le hθ1
            nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(25 * w : ℤ))]
          have h3w_le : ((3 * w - 1 : ℕ) : ℝ) ≤ 3 * (w : ℝ) := by
            have : 3 * w - 1 ≤ 3 * w := Nat.sub_le _ _
            exact_mod_cast this
          calc ((3 * w - 1 : ℕ) : ℝ) * p ≤ (3 * (w : ℝ)) * (2 : ℝ) ^ (-(25 * w : ℤ)) :=
                mul_le_mul h3w_le hp_le hp0 (by positivity)
            _ = (3 * (w : ℝ)) / (2 : ℝ) ^ (25 * w) := by
                rw [zpow_neg, show (25 * w : ℤ) = ((25 * w : ℕ) : ℤ) by push_cast; rfl,
                  zpow_natCast, div_eq_mul_inv]
            _ ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
        linarith
      have hexact_ge : (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 27 ≤
          ∑ q : BitString n × BitString n,
            ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal * X idx q := by
        have hX_eq : ∀ q : BitString n × BitString n,
            X idx q =
            @ite _ ((B.blocks i |>.filter fun j => q.2 j = true).card = 1 ∧
               ∃ x₁ x₂ : BitString n,
                 φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
                 φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂))))
              (Classical.propDecidable _) 1 0 := fun q => by
          dsimp only [X]
          by_cases h : ((B.blocks i).filter fun j => q.2 j = true).card = 1 ∧
              ∃ x₁ x₂ : BitString n,
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂)))
          · rw [ite_eq_left
                ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨(eNC idx).2, h⟩),
              ite_eq_left h]
          · have hnot : (eNC idx).1 ∉ J₁ q.1 q.2 :=
              fun hm => h ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hm).2
            rw [ite_eq_right hnot, ite_eq_right h]
        simp_rw [hX_eq]
        refine le_trans ?_ hexact
        have hpow_fac : (2 : ℝ) ^ (-(3 * w : ℤ)) ≤ ((1 - p) / 2) ^ (3 * w - 1) := by
          rw [div_pow]
          have h2eq : (2 : ℝ) ^ (-(3 * w : ℤ)) = (1 / 2 : ℝ) / (2 : ℝ) ^ (3 * w - 1) := by
            rw [zpow_neg, show (3 * w : ℤ) = ((3 * w : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
            conv_lhs => rw [show 3 * w = 1 + (3 * w - 1) by omega]
            rw [pow_add, pow_one, mul_inv, one_div, div_eq_mul_inv]
          rw [h2eq]
          exact div_le_div_of_nonneg_right h1mp_pow (by positivity)
        calc (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 27
            = ((2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27) * (2 : ℝ) ^ (-(3 * w : ℤ)) := by
              rw [show (-(28 * w : ℤ)) = -(25 * w : ℤ) + -(3 * w : ℤ) by omega,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              ring
          _ ≤ p * ((1 - p) / 2) ^ (3 * w - 1) :=
              mul_le_mul hp_lo hpow_fac (by positivity) hp0
      -- Compare `pi_D idx` to the exact expectation using `expect_pmfPair_restrict_sub_le`.
      let fBlk (a b : B.blocks i → Bool) : ℝ :=
        if (Finset.univ.filter fun j : B.blocks i => b j = true).card = 1 ∧
           ∃ u₁ u₂ : B.blocks i → Bool,
             φ (B.blockFn i fun j => xor (a j) (b j && u₁ j)) ≠
             φ (B.blockFn i fun j => xor (a j) (b j && u₂ j))
        then 1 else 0
      have hXf : ∀ q : BitString n × BitString n,
          X idx q = fBlk ((B.blocks i).restrict q.1) ((B.blocks i).restrict q.2) := by
        intro q
        dsimp only [X, fBlk, J₁]
        simp only [Finset.mem_filter, (eNC idx).2, true_and, i]
        have hcard_eq : ((B.blocks i).filter fun j => q.2 j = true).card =
            (Finset.univ.filter fun j : B.blocks i => (B.blocks i).restrict q.2 j = true).card := by
          refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro j hj
            exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        have hiff :
            (((B.blocks i).filter fun j => q.2 j = true).card = 1 ∧
              ∃ x₁ x₂ : BitString n,
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂)))) ↔
            ((Finset.univ.filter fun j : B.blocks i => (B.blocks i).restrict q.2 j = true).card =
              1 ∧
              ∃ u₁ u₂ : B.blocks i → Bool,
                φ (B.blockFn i fun j => xor ((B.blocks i).restrict q.1 j)
                    ((B.blocks i).restrict q.2 j && u₁ j)) ≠
                φ (B.blockFn i fun j => xor ((B.blocks i).restrict q.1 j)
                    ((B.blocks i).restrict q.2 j && u₂ j))) := by
          rw [hcard_eq]
          refine and_congr Iff.rfl ⟨fun ⟨x₁, x₂, hx⟩ => ⟨(B.blocks i).restrict x₁,
            (B.blocks i).restrict x₂, hx⟩, fun ⟨u₁, u₂, hu⟩ => ?_⟩
          let ext (u : B.blocks i → Bool) : BitString n :=
            fun j => if hj : j ∈ B.blocks i then u ⟨j, hj⟩ else false
          refine ⟨ext u₁, ext u₂, ?_⟩
          have h1 : (B.blocks i).restrict (restrictAssign q.1 q.2 (ext u₁)) =
              fun j => xor ((B.blocks i).restrict q.1 j) ((B.blocks i).restrict q.2 j && u₁ j) := by
            funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
          have h2 : (B.blocks i).restrict (restrictAssign q.1 q.2 (ext u₂)) =
              fun j => xor ((B.blocks i).restrict q.1 j) ((B.blocks i).restrict q.2 j && u₂ j) := by
            funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
          rw [h1, h2]; exact hu
        by_cases h : ((B.blocks i).filter fun j => q.2 j = true).card = 1 ∧
            ∃ x₁ x₂ : BitString n,
              φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
              φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂)))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
      have hcard_le_k : (B.blocks i).card ≤ k := (B.card_blocks i).trans (by
        have : 3 * w ≤ 6 * m * w := by nlinarith
        omega)
      have hD_i : dist (D.map (B.blocks i).restrict)
          ((uniformBits n).map (B.blocks i).restrict) ≤ δ := by
        have hunif_map : (uniformBits n).map (B.blocks i).restrict =
            PMF.uniformOfFintype (B.blocks i → Bool) := by
          ext a
          rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          have htoReal : (((uniformBits n).map (B.blocks i).restrict) a).toReal =
              ((2 : ℝ) ^ (B.blocks i).card)⁻¹ := by
            have hhalf : uniformBits n = bernoulliBits n (1 / 2) := (bernoulliBits_half n).symm
            rw [hhalf, bernoulliBits_map_restrict_eq (by norm_num) (by norm_num) (B.blocks i) a]
            have hc : ∀ j : B.blocks i, (if a j = true then (1 / 2 : ℝ) else 1 - 1 / 2) =
                (2 : ℝ)⁻¹ := fun j => by cases a j <;> norm_num
            simp_rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]
          have hne : ((uniformBits n).map (B.blocks i).restrict) a ≠ ⊤ := PMF.apply_ne_top _ _
          have hne2 : ((2 : ENNReal) ^ (B.blocks i).card)⁻¹ ≠ ⊤ := by
            rw [ne_eq, ENNReal.inv_eq_top]; exact pow_ne_zero _ (by norm_num)
          push_cast
          rw [← ENNReal.toReal_eq_toReal_iff' hne hne2, htoReal]
          simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
        rw [hunif_map]; exact hD (B.blocks i) hcard_le_k
      have hdiff := expect_pmfPair_restrict_sub_le D T (uniformBits n) (bernoulliBits n p)
        (B.blocks i) fBlk zero_le_one
        (fun a b => by dsimp only [fBlk]; split_ifs <;> norm_num)
        hD_i (hT (B.blocks i) hcard_le_k)
      simp_rw [← hXf] at hdiff
      have h4δ : 4 * δ ≤ (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54 := by
        have hδ_small : δ ≤ (2 : ℝ) ^ (-(28 * w + 8 : ℤ)) * θ ^ 3 := by
          refine hδ_hi.trans ?_
          have h1 : (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) ≤ (2 : ℝ) ^ (-(28 * w + 8 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by
              have hwm : (28 * w + 8 : ℤ) ≤ 92 * (w : ℤ) * (m : ℤ) + (L : ℤ) + 4 := by
                have h2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge2
                have h12 : (12 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw
                have hL0 : (0 : ℤ) ≤ (L : ℤ) := by exact_mod_cast (Nat.zero_le L)
                nlinarith
              linarith)
          have h2 : θ ^ (6 * m + 3) ≤ θ ^ 3 :=
            pow_le_pow_of_le_one hθ0.le hθ1 (by omega)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hpow8 : 4 * ((2 : ℝ) ^ (-(28 * w + 8 : ℤ)) * θ ^ 3) =
            (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 64 := by
          rw [show (-(28 * w + 8 : ℤ)) = -(28 * w : ℤ) + (-8 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num; ring
        have hle64 : (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 64 ≤
            (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        linarith
      have hsub := (abs_le.mp hdiff).1
      dsimp only [pi_D]
      linarith
    -- Lower bound `μ`.
    have hμ_ge : (2 : ℝ) ^ (2 * w - 6) * θ⁻¹ ^ 2 ≤ μ := by
      have hsum_ge : (NC.card : ℝ) * ((2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54) ≤ μ := by
        calc (NC.card : ℝ) * ((2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54)
            = ∑ _idx : Fin NC.card, ((2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ idx : Fin NC.card, pi_D idx := Finset.sum_le_sum fun idx _ => hpi_ge idx
      refine le_trans ?_ hsum_ge
      have hmul := mul_le_mul_of_nonneg_right hNC_lo
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54)
      refine le_trans ?_ hmul
      have hsimp : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 * ((2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54) =
          (2 : ℝ) ^ (2 * w) * θ⁻¹ ^ 2 / 54 := by
        have h2eq : (2 : ℝ) ^ (30 * w) * (2 : ℝ) ^ (-(28 * w : ℤ)) = (2 : ℝ) ^ (2 * w) := by
          rw [← zpow_natCast (2 : ℝ) (30 * w), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show ((30 * w : ℕ) : ℤ) + -(28 * w : ℤ) = ((2 * w : ℕ) : ℤ) by omega, zpow_natCast]
        have hθeq : θ⁻¹ ^ 5 * θ ^ 3 = θ⁻¹ ^ 2 := by
          have hne : θ ≠ 0 := hθ0.ne'
          field_simp [hne]
        calc (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 * ((2 : ℝ) ^ (-(28 * w : ℤ)) * θ ^ 3 / 54)
            = ((2 : ℝ) ^ (30 * w) * (2 : ℝ) ^ (-(28 * w : ℤ))) * (θ⁻¹ ^ 5 * θ ^ 3) / 54 := by ring
          _ = (2 : ℝ) ^ (2 * w) * θ⁻¹ ^ 2 / 54 := by rw [h2eq, hθeq]
      rw [hsimp]
      have h64 : (2 : ℝ) ^ (2 * w - 6) = (2 : ℝ) ^ (2 * w) / 64 := by
        have h2w : (2 : ℝ) ^ (2 * w) = (2 : ℝ) ^ (2 * w - 6) * 64 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add, show 2 * w - 6 + 6 =
            2 * w by omega]
        rw [h2w]; ring
      rw [h64, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
    -- Check `happrox` for `lem_k_wise_tail` with `γ = 6 * m * δ`.
    have happrox : ∀ f : Fin (2 * m) → Fin NC.card,
        |(∑ q : BitString n × BitString n,
            ((pmfPair D T) q).toReal * ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) -
          ∏ idx ∈ Finset.univ.image f,
            ∑ q : BitString n × BitString n,
              ((pmfPair D T) q).toReal *
                (X idx q - pi_D idx) ^ ((Finset.univ.filter fun j => f j = idx).card)| ≤
          2 * (6 * (m : ℝ) * δ) := by
      intro f
      let S : Finset (Fin NC.card) := Finset.univ.image f
      let mult (idx : Fin NC.card) : ℕ := (Finset.univ.filter fun j => f j = idx).card
      have hS_card : S.card ≤ 2 * m := by
        calc S.card ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_image_le
          _ = 2 * m := by simp
      let A_S : Finset (Fin n) := S.biUnion fun idx => B.blocks (eNC idx).1
      have hAS_card : A_S.card ≤ k := by
        calc A_S.card ≤ ∑ idx ∈ S, (B.blocks (eNC idx).1).card := Finset.card_biUnion_le
          _ ≤ ∑ _idx ∈ S, 3 * w := Finset.sum_le_sum fun idx _ => B.card_blocks _
          _ = S.card * (3 * w) := by simp
          _ ≤ (2 * m) * (3 * w) := Nat.mul_le_mul_right _ hS_card
          _ ≤ k := by linarith
      have hpi_bounds : ∀ idx, 0 ≤ pi_D idx ∧ pi_D idx ≤ 1 := fun idx => by
        constructor
        · exact Finset.sum_nonneg fun q _ => mul_nonneg ENNReal.toReal_nonneg (hX0 idx q)
        · calc pi_D idx ≤ ∑ q, ((pmfPair D T) q).toReal * 1 :=
                Finset.sum_le_sum fun q _ =>
                  mul_le_mul_of_nonneg_left (hX1 idx q) ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
      have hcent_abs : ∀ idx q, |X idx q - pi_D idx| ≤ 1 := fun idx q => by
        rw [abs_le]; constructor <;> linarith [hX0 idx q, hX1 idx q, (hpi_bounds idx).1,
          (hpi_bounds idx).2]
      -- Each `X idx q` depends only on `B.blocks (eNC idx).1`.
      let gBlk (idx : Fin NC.card) (a b : B.blocks (eNC idx).1 → Bool) : ℝ :=
        if (Finset.univ.filter fun j : B.blocks (eNC idx).1 => b j = true).card = 1 ∧
           ∃ u₁ u₂ : B.blocks (eNC idx).1 → Bool,
             φ (B.blockFn (eNC idx).1 fun j => xor (a j) (b j && u₁ j)) ≠
             φ (B.blockFn (eNC idx).1 fun j => xor (a j) (b j && u₂ j))
        then 1 else 0
      have hXg : ∀ idx q, X idx q =
          gBlk idx ((B.blocks (eNC idx).1).restrict q.1) ((B.blocks (eNC idx).1).restrict q.2) := by
        intro idx q
        let i := (eNC idx).1
        dsimp only [X, gBlk, J₁]
        simp only [Finset.mem_filter, (eNC idx).2, true_and]
        have hcard_eq : ((B.blocks i).filter fun j => q.2 j = true).card =
            (Finset.univ.filter fun j : B.blocks i => (B.blocks i).restrict q.2 j = true).card := by
          refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro j hj; exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        have hiff :
            (((B.blocks i).filter fun j => q.2 j = true).card = 1 ∧
              ∃ x₁ x₂ : BitString n,
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
                φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂)))) ↔
            ((Finset.univ.filter fun j : B.blocks i => (B.blocks i).restrict q.2 j = true).card =
              1 ∧
              ∃ u₁ u₂ : B.blocks i → Bool,
                φ (B.blockFn i fun j => xor ((B.blocks i).restrict q.1 j)
                    ((B.blocks i).restrict q.2 j && u₁ j)) ≠
                φ (B.blockFn i fun j => xor ((B.blocks i).restrict q.1 j)
                    ((B.blocks i).restrict q.2 j && u₂ j))) := by
          rw [hcard_eq]
          refine and_congr Iff.rfl ⟨fun ⟨x₁, x₂, hx⟩ => ⟨(B.blocks i).restrict x₁,
            (B.blocks i).restrict x₂, hx⟩, fun ⟨u₁, u₂, hu⟩ => ?_⟩
          let ext (u : B.blocks i → Bool) : BitString n :=
            fun j => if hj : j ∈ B.blocks i then u ⟨j, hj⟩ else false
          refine ⟨ext u₁, ext u₂, ?_⟩
          have h1 : (B.blocks i).restrict (restrictAssign q.1 q.2 (ext u₁)) =
              fun j => xor ((B.blocks i).restrict q.1 j) ((B.blocks i).restrict q.2 j && u₁ j) := by
            funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
          have h2 : (B.blocks i).restrict (restrictAssign q.1 q.2 (ext u₂)) =
              fun j => xor ((B.blocks i).restrict q.1 j) ((B.blocks i).restrict q.2 j && u₂ j) := by
            funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
          rw [h1, h2]; exact hu
        by_cases h : ((B.blocks i).filter fun j => q.2 j = true).card = 1 ∧
            ∃ x₁ x₂ : BitString n,
              φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₁))) ≠
              φ (B.blockFn i ((B.blocks i).restrict (restrictAssign q.1 q.2 x₂)))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
      have hD_map : ∀ (A : Finset (Fin n)), A.card ≤ k →
          dist (D.map A.restrict) ((uniformBits n).map A.restrict) ≤ δ := by
        intro A hAk
        have hunif_map : (uniformBits n).map A.restrict = PMF.uniformOfFintype (A → Bool) := by
          ext a
          rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          have htoReal : (((uniformBits n).map A.restrict) a).toReal = ((2 : ℝ) ^ A.card)⁻¹ := by
            have hhalf : uniformBits n = bernoulliBits n (1 / 2) := (bernoulliBits_half n).symm
            rw [hhalf, bernoulliBits_map_restrict_eq (by norm_num) (by norm_num) A a]
            have hc : ∀ j : A, (if a j = true then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ :=
              fun j => by cases a j <;> norm_num
            simp_rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]
          have hne : ((uniformBits n).map A.restrict) a ≠ ⊤ := PMF.apply_ne_top _ _
          have hne2 : ((2 : ENNReal) ^ A.card)⁻¹ ≠ ⊤ := by
            rw [ne_eq, ENNReal.inv_eq_top]; exact pow_ne_zero _ (by norm_num)
          push_cast
          rw [← ENNReal.toReal_eq_toReal_iff' hne hne2, htoReal]
          simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
        rw [hunif_map]; exact hD A hAk
      -- Group `∏ j, (X (f j) q - pi_D (f j)) = ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx`.
      have hgroup : ∀ q : BitString n × BitString n,
          (∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) =
          ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx := by
        intro q
        rw [← Finset.prod_fiberwise_of_maps_to (g := f)
          (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))]
        refine Finset.prod_congr rfl fun idx _ => ?_
        have hcongr : ∀ j ∈ Finset.univ.filter fun j => f j = idx,
            X (f j) q - pi_D (f j) = X idx q - pi_D idx := fun j hj => by
          rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      -- Step A: Replace `pmfPair D T` with `pmfPair (uniformBits n) (bernoulliBits n p)` on `A_S`.
      let fAll (a b : A_S → Bool) : ℝ :=
        ∏ idx ∈ S.attach,
          (gBlk idx.1 (fun j => a ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩)
            (fun j => b ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩) - pi_D idx.1) ^
            mult idx.1
      have hfAll_eq : ∀ q : BitString n × BitString n,
          (∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) =
          fAll (A_S.restrict q.1) (A_S.restrict q.2) := by
        intro q
        rw [hgroup q, ← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [hXg idx.1 q]; rfl
      have hfAll_le : ∀ a b, |fAll a b| ≤ 1 := by
        intro a b
        dsimp only [fAll]
        rw [Finset.abs_prod]
        have hfactor_le : ∀ idx : {x // x ∈ S},
            |(gBlk idx.1 (fun j => a ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩)
              (fun j => b ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩) - pi_D idx.1) ^
              mult idx.1| ≤ 1 := by
          intro idx
          rw [abs_pow]
          refine pow_le_one₀ (abs_nonneg _) ?_
          let a_i : B.blocks (eNC idx.1).1 → Bool :=
            fun j => a ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩
          let b_i : B.blocks (eNC idx.1).1 → Bool :=
            fun j => b ⟨j.1, Finset.mem_biUnion.mpr ⟨idx.1, idx.2, j.2⟩⟩
          have hg0 : 0 ≤ gBlk idx.1 a_i b_i := by dsimp only [gBlk]; split_ifs <;> norm_num
          have hg1 : gBlk idx.1 a_i b_i ≤ 1 := by dsimp only [gBlk]; split_ifs <;> norm_num
          rw [abs_le]; constructor <;> linarith [(hpi_bounds idx.1).1, (hpi_bounds idx.1).2]
        refine Finset.induction_on S.attach (by simp) fun idx T hnot ih => ?_
        rw [Finset.prod_insert hnot]
        calc _ ≤ 1 * 1 := mul_le_mul (hfactor_le idx) ih
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hstepA :
          |(∑ q, ((pmfPair D T) q).toReal * ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) -
            (∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
              ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx)| ≤ 4 * δ := by
        have h1 := expect_pmfPair_restrict_sub_le D T (uniformBits n) (bernoulliBits n p)
          A_S fAll zero_le_one hfAll_le (hD_map A_S hAS_card) (hT A_S hAS_card)
        simp_rw [← hfAll_eq] at h1
        have h2 : (∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
              ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) =
            ∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
              ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx :=
          Finset.sum_congr rfl fun q _ => by rw [hgroup q]
        rw [h2] at h1
        have h4 : 2 * (1 : ℝ) * (δ + δ) = 4 * δ := by ring
        rw [h4] at h1
        exact h1
      -- Step B: Factor the exact expectation across disjoint blocks in `S`.
      have hstepB :
          (∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
            ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx) =
          ∏ idx ∈ S, ∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
            (X idx q - pi_D idx) ^ mult idx := by
        have hfac := expect_prod_disjoint_blocks_exact hp0 hp1 S
          (fun idx => B.blocks (eNC idx).1)
          (fun i₁ _ i₂ _ hne => B.pairwise_disjoint (fun h => hne (eNC.injective (Subtype.ext h))))
          (fun idx a b => (gBlk idx a b - pi_D idx) ^ mult idx)
        simpa only [← hXg] using hfac
      -- Step C: Compare each factor back to `pmfPair D T`.
      have hstepC_each : ∀ idx ∈ S,
          |(∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
              (X idx q - pi_D idx) ^ mult idx) -
            (∑ q, ((pmfPair D T) q).toReal * (X idx q - pi_D idx) ^ mult idx)| ≤ 4 * δ := by
        intro idx _
        have hcard_i : (B.blocks (eNC idx).1).card ≤ k := (B.card_blocks _).trans (by nlinarith)
        have h1 := expect_pmfPair_restrict_sub_le D T (uniformBits n) (bernoulliBits n p)
          (B.blocks (eNC idx).1) (fun a b => (gBlk idx a b - pi_D idx) ^ mult idx) zero_le_one
          (fun a b => by
            rw [abs_pow]
            refine pow_le_one₀ (abs_nonneg _) ?_
            have hg0 : 0 ≤ gBlk idx a b := by dsimp only [gBlk]; split_ifs <;> norm_num
            have hg1 : gBlk idx a b ≤ 1 := by dsimp only [gBlk]; split_ifs <;> norm_num
            rw [abs_le]; constructor <;> linarith [(hpi_bounds idx).1, (hpi_bounds idx).2])
          (hD_map _ hcard_i) (hT _ hcard_i)
        simp_rw [← hXg] at h1
        rw [abs_sub_comm]; linarith
      have hfac_abs : ∀ (P : PMF (BitString n × BitString n)) (idx : Fin NC.card),
          |∑ q, (P q).toReal * (X idx q - pi_D idx) ^ mult idx| ≤ 1 := by
        intro P idx
        calc |∑ q, (P q).toReal * (X idx q - pi_D idx) ^ mult idx|
            ≤ ∑ q, |(P q).toReal * (X idx q - pi_D idx) ^ mult idx| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q, (P q).toReal * 1 := Finset.sum_le_sum fun q _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_one₀ (abs_nonneg _) (hcent_abs idx q)) ENNReal.toReal_nonneg
          _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
      have hstepC :
          |(∏ idx ∈ S, ∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
              (X idx q - pi_D idx) ^ mult idx) -
            (∏ idx ∈ S, ∑ q, ((pmfPair D T) q).toReal * (X idx q - pi_D idx) ^ mult idx)| ≤
          (S.card : ℝ) * (4 * δ) := by
        refine (abs_prod_sub_prod_le S _ _
          (fun idx _ => hfac_abs _ idx) (fun idx _ => hfac_abs _ idx)).trans ?_
        calc ∑ idx ∈ S, _ ≤ ∑ _idx ∈ S, (4 * δ) := Finset.sum_le_sum hstepC_each
          _ = (S.card : ℝ) * (4 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSc_real : (S.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hS_card
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      calc |(∑ q, ((pmfPair D T) q).toReal * ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) -
              (∏ idx ∈ S, ∑ q, ((pmfPair D T) q).toReal * (X idx q - pi_D idx) ^ mult idx)|
          ≤ |(∑ q, ((pmfPair D T) q).toReal * ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) -
              (∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
                ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx)| +
            |(∏ idx ∈ S, ∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
                (X idx q - pi_D idx) ^ mult idx) -
              (∏ idx ∈ S, ∑ q, ((pmfPair D T) q).toReal * (X idx q - pi_D idx) ^ mult idx)| := by
            rw [← hstepB]
            simpa only [sub_add_sub_cancel] using abs_add_le
              ((∑ q, ((pmfPair D T) q).toReal * ∏ j : Fin (2 * m), (X (f j) q - pi_D (f j))) -
                (∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
                  ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx))
              ((∑ q, ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
                  ∏ idx ∈ S, (X idx q - pi_D idx) ^ mult idx) -
                (∏ idx ∈ S, ∑ q, ((pmfPair D T) q).toReal * (X idx q - pi_D idx) ^ mult idx))
        _ ≤ 4 * δ + (S.card : ℝ) * (4 * δ) := add_le_add hstepA hstepC
        _ ≤ 4 * δ + (2 * (m : ℝ)) * (4 * δ) := by nlinarith
        _ ≤ 2 * (6 * (m : ℝ) * δ) := by nlinarith
    -- Apply `lem_k_wise_tail` with `a = μ / 2`, `γ = 6 * m * δ`.
    have htail := lem_k_wise_tail (pmfPair D T) hm_ge1 X hX0 hX1
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hδ0)
      (half_pos hμ_pos) happrox
    dsimp only at htail
    have hsub_ev :
        (∑ q : BitString n × BitString n with
            ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2,
          ((pmfPair D T) q).toReal) ≤
        ∑ q : BitString n × BitString n with μ / 2 ≤ |∑ idx : Fin NC.card, X idx q - μ|,
          ((pmfPair D T) q).toReal := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
      intro q hq
      have hlt := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsumX q]
      have hhalf : (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 ≤ μ / 2 := by
        have h2 : (2 : ℝ) ^ (2 * w - 6) = 2 * (2 : ℝ) ^ (2 * w - 7) := by
          rw [show 2 * w - 6 = (2 * w - 7) + 1 by omega, pow_succ']
        have hμ' := hμ_ge
        rw [h2] at hμ'
        linarith
      have hneg : μ - ((J₁ q.1 q.2).card : ℝ) ≥ μ / 2 := by linarith
      exact le_trans hneg (by rw [abs_sub_comm]; exact le_abs_self _)
    refine hsub_ev.trans (htail.trans ?_)
    have hNC_le_ℓ : (NC.card : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (Finset.card_le_univ NC).trans (by simp)
    exact part1_tail_arith hw hm_ge1 rfl hm_le_pow hθ0 hθ1 hθinv_ge hδ0 hδ_hi hℓ_hi
      (Nat.cast_nonneg _) hNC_le_ℓ hμ_pos hμ_ge
  exact trivial

/-- **Lemma `lem:1bit-product`** (Section 6.2):
Under `δ`-almost `k`-wise independent `D ~ U_n` and `T ~ Ber(p)` with
`p ∈ [2^(-25 * w) * θ^3 / 27, 2^(-25 * w) * θ^3]`, `k ≥ 6 * (L / w + 2) * w`, and
`δ ≤ 2^(-(92 * w * (L / w + 2) + L + 4)) * θ^(6 * (L / w + 2) + 3)`, any `(ℓ, 3 * w, 2 * L)`-block
product `B` with `ℓ ≤ 2^(45 * w) * θ⁻¹^5` having at least `2^(30 * w) * θ⁻¹^5` blocks non-constant
under a map `φ : G → α` restricts with probability at least `1 - (1 / 2) ^ L` over `(D, T)` to a
`(keep.card, 1, 3 * L)`-block product `B'` (`keep.card ≤ ℓ`) having at least
`2^(2 * w - 7) * θ⁻¹^2` non-constant blocks under `φ`. -/
theorem lem_1bit_product {n ℓ w L k : ℕ} {G α : Type*} [Group G]
    (φ : G → α) {θ p δ : ℝ}
    (_hL : 1 ≤ L) (hw : 12 ≤ w) (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hℓ_hi : (ℓ : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5)
    (hp_lo : (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27 ≤ p)
    (hp_hi : p ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3)
    (hk : 6 * (L / w + 2) * w ≤ k)
    (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ (2 : ℝ) ^ (-(92 * w * (L / w + 2) + L + 4 : ℤ)) * θ ^ (6 * (L / w + 2) + 3))
    {D T : PMF (BitString n)}
    (hD : IsAlmostKWiseIndep k δ D)
    (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ (3 * w) (2 * L) G)
    (hNC_lo : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 ≤
      ((@Finset.filter _ (fun i : Fin ℓ =>
        ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b))
        (Classical.decPred _) Finset.univ).card : ℝ)) :
    ∃ good : BitString n × BitString n → Prop,
      (∑ q ∈ @Finset.filter _ (fun q : BitString n × BitString n => ¬ good q)
          (Classical.decPred _) Finset.univ, ((pmfPair D T) q).toReal) ≤
        (1 / 2 : ℝ) ^ L ∧
      ∀ (q : BitString n × BitString n), good q →
        ∃ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
          ℓ' ≤ ℓ ∧
          (∀ x : BitString n, B'.eval x = B.eval (restrictAssign q.1 q.2 x)) ∧
          (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 ≤
            ((@Finset.filter _ (fun r : Fin ℓ' =>
              ∃ a b : B'.blocks r → Bool, φ (B'.blockFn r a) ≠ φ (B'.blockFn r b))
              (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let NC : Finset (Fin ℓ) := @Finset.filter _ (fun i : Fin ℓ =>
    ∃ a b : B.blocks i → Bool, φ (B.blockFn i a) ≠ φ (B.blockFn i b))
    (Classical.decPred _) Finset.univ
  let J₁ (d t : BitString n) : Finset (Fin ℓ) := @Finset.filter _ (fun i =>
    ((B.blocks i).filter fun j => t j = true).card = 1 ∧
    ∃ x₁ x₂ : BitString n,
      φ (B.blockFn i ((B.blocks i).restrict (restrictAssign d t x₁))) ≠
      φ (B.blockFn i ((B.blocks i).restrict (restrictAssign d t x₂))))
    (Classical.decPred _) NC
  let J₂ (t : BitString n) : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ =>
    2 ≤ ((B.blocks i).filter fun j => t j = true).card
  let good (d t : BitString n) : Prop :=
    (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 ≤ ((J₁ d t).card : ℝ) ∧
    ((J₂ t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card ≤ L
  refine ⟨fun q => good q.1 q.2, ?_⟩
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
  have hp1 : p ≤ 1 := by
    refine hp_hi.trans ?_
    have h2 : (2 : ℝ) ^ (-(25 * w : ℤ)) ≤ 1 := by
      rw [zpow_neg, show (25 * w : ℤ) = ((25 * w : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 ≤ 1 * 1 :=
          mul_le_mul h2 (pow_le_one₀ hθ0.le hθ1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set m : ℕ := L / w + 2
  have hpart1 :
      (∑ q : BitString n × BitString n with
          ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2,
        ((pmfPair D T) q).toReal) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L :=
    lem_1bit_part1 φ hw hLw hθ0 hθhalf hℓ_hi hp_lo hp_hi hk hδ0 hδ_hi hD hT B hNC_lo
  -- Part 2: Bound `Pr[L < |Q t|] ≤ (1 / 2) * (1 / 2)^L` via `prob_many_heavy_blocks_le`.
  have hpart2 :
      (∑ q : BitString n × BitString n with
          L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card,
        ((pmfPair D T) q).toReal) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
    have hmarg :
        (∑ q : BitString n × BitString n with
            L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card,
          ((pmfPair D T) q).toReal) =
        ∑ t : BitString n with
            L < ((J₂ t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card,
          (T t).toReal := by
      simp only [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : L < ((J₂ t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card
      · simp only [ht, ↓reduceIte, pmfPair_apply, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      · simp [ht]
    rw [hmarg]
    set u : ℕ := L / (3 * w) + 1
    have hu_pos : 1 ≤ u := Nat.le_add_left 1 _
    have hu_le_m : u ≤ m := by
      have : L / (3 * w) ≤ L / w := Nat.div_le_div_left (by omega) (by omega)
      dsimp [u, m]; omega
    have h2u_k : 2 * u ≤ k := by nlinarith
    have hsub_u :
        (∑ t : BitString n with
            L < ((J₂ t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card,
          (T t).toReal) ≤
        ∑ t : BitString n with
            3 * w * (u - 1) < ((J₂ t).biUnion fun i => (B.blocks i).filter fun j => t j =
              true).card,
          (T t).toReal := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : 3 * w * (u - 1) ≤ L := Nat.mul_div_le L (3 * w)
      exact lt_of_le_of_lt h1 (Finset.mem_filter.mp ht).2
    have h3wu : L < 3 * w * u := by
      have := Nat.div_add_mod L (3 * w)
      have hmod : L % (3 * w) < 3 * w := Nat.mod_lt L (by omega)
      dsimp [u]; nlinarith
    exact hsub_u.trans ((prob_many_heavy_blocks_le hp0 hp1 hT B h2u_k).trans
      (part2_tail_arith hw hu_pos hu_le_m h3wu hθ0 hθ1 hℓ_hi hp0 hp_lo hp_hi hδ0 hδ_hi))
  -- Combine Part 1 + Part 2 and construct `B'` on `good d t`.
  constructor
  · have hunion :
        (∑ q : BitString n × BitString n with ¬ good q.1 q.2, ((pmfPair D T) q).toReal) ≤
        (∑ q : BitString n × BitString n with
            ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2,
          ((pmfPair D T) q).toReal) +
        (∑ q : BitString n × BitString n with
            L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card,
          ((pmfPair D T) q).toReal) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases h1 : (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 ≤ ((J₁ q.1 q.2).card : ℝ)
      · by_cases h2 :
            ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card ≤ L
        · have hg : good q.1 q.2 := ⟨h1, h2⟩
          simp only [hg, not_true_eq_false, ↓reduceIte]
          apply add_nonneg <;> (split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        · have hng : ¬ good q.1 q.2 := fun hg => h2 hg.2
          have h2' : L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j =
            true).card :=
            not_le.mp h2
          simp only [hng, not_false_eq_true, h2', ↓reduceIte]
          have : 0 ≤ if ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2
              then ((pmfPair D T) q).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
      · have hng : ¬ good q.1 q.2 := fun hg => h1 hg.1
        have h1' : ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 := not_le.mp h1
        simp only [hng, not_false_eq_true, h1', ↓reduceIte]
        have : 0 ≤ if L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card
            then ((pmfPair D T) q).toReal else 0 := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        linarith
    have hp1_eq :
        (∑ q : BitString n × BitString n with
            ((J₁ q.1 q.2).card : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2,
          ((pmfPair D T) q).toReal) ≤ 1 / 2 * (1 / 2 : ℝ) ^ L :=
      (Finset.sum_congr (by ext q; simp) fun _ _ => rfl).trans_le hpart1
    have hp2_eq :
        (∑ q : BitString n × BitString n with
            L < ((J₂ q.2).biUnion fun i => (B.blocks i).filter fun j => q.2 j = true).card,
          ((pmfPair D T) q).toReal) ≤ 1 / 2 * (1 / 2 : ℝ) ^ L :=
      (Finset.sum_congr (by ext q; simp) fun _ _ => rfl).trans_le hpart2
    refine (Finset.sum_congr (by ext q; simp) fun _ _ => rfl).trans_le (hunion.trans ?_)
    linarith [hp1_eq, hp2_eq]
  · rintro ⟨d, t⟩ ⟨hJ1, hQ⟩
    dsimp only at hJ1 hQ
    let keep : Finset (Fin ℓ) := Finset.univ \ J₂ t
    have hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ 1 := by
      intro i hi
      have hnot : i ∉ J₂ t := (Finset.mem_sdiff.mp hi).2
      have hlt : ((B.blocks i).filter fun j => t j = true).card < 2 := by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      omega
    have hsdiff_eq : Finset.univ \ keep = J₂ t := by ext i; simp [keep]
    have hspill_q :
        (((B.spill.filter fun j => t j = true) ∪
          (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤
        3 * L := by
      rw [hsdiff_eq]
      have hsp1 : (B.spill.filter fun j => t j = true).card ≤ 2 * L :=
        (Finset.card_filter_le _ _).trans B.card_spill
      exact (Finset.card_union_le _ _).trans (by omega)
    let B' := B.restrictWithSpill d t keep hkeep_w hspill_q
    refine ⟨keep.card, B', (Finset.card_le_univ keep).trans (by simp),
      fun x => B.eval_restrictWithSpill d t keep hkeep_w hspill_q x, ?_⟩
    refine hJ1.trans ?_
    have hcard_le : (J₁ d t).card ≤
        (Finset.univ.filter fun r : Fin keep.card =>
          ∃ a b : B'.blocks r → Bool, φ (B'.blockFn r a) ≠ φ (B'.blockFn r b)).card := by
      let keepList : List (Fin ℓ) := (List.finRange ℓ).filter (· ∈ keep)
      have hkeepList_len : keepList.length = keep.card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange ℓ).filter _)]
        congr 1; ext i; simp
      have hJ1_sub : J₁ d t ⊆ keep := by
        intro i hi
        have h1 : ((B.blocks i).filter fun j => t j = true).card = 1 :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2.1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 => ?_⟩
        have hge2 := (Finset.mem_filter.mp h2).2
        omega
      have hex_r : ∀ i ∈ J₁ d t, ∃ r : Fin keep.card, keepList[r.1]'(by omega) = i := by
        intro i hi
        have hmem : i ∈ keepList :=
          List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (hJ1_sub hi)⟩
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, by omega⟩, hget⟩
      refine Finset.card_le_card_of_injOn
        (fun i => if hi : i ∈ J₁ d t then (hex_r i hi).choose else ⟨0, by
          by_contra h0
          have hkc : keep.card = 0 := by omega
          have hJ0 : (J₁ d t).card = 0 := by
            have := Finset.card_le_card hJ1_sub; omega
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 := by positivity
          have : ((J₁ d t).card : ℝ) = 0 := by exact_mod_cast hJ0
          linarith⟩) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe] at hi ⊢
        simp only [hi, ↓reduceDIte]
        set r := (hex_r i hi).choose
        have hr_lt : r.1 < ((List.finRange ℓ).filter (· ∈ keep)).length := by
          rw [show ((List.finRange ℓ).filter (· ∈ keep)).length = keepList.length from rfl,
            hkeepList_len]
          exact r.2
        have hr_eq : keepList[r.1]'hr_lt = i := (hex_r i hi).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨x₁, x₂, hx⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2.2
        refine ⟨(B'.blocks r).restrict x₁, (B'.blocks r).restrict x₂, ?_⟩
        have heq_fn : ∀ x : BitString n,
            B'.blockFn r ((B'.blocks r).restrict x) =
            B.blockFn i ((B.blocks i).restrict (restrictAssign d t x)) := fun x =>
          B.blockFn_restrictWithSpill_restrict d t keep hkeep_w hspill_q r i (fun _ => hr_eq) x
        rw [heq_fn x₁, heq_fn x₂]
        exact hx
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe] at hi₁ hi₂
        simp only [hi₁, hi₂, ↓reduceDIte] at heq
        have h1 := (hex_r i₁ hi₁).choose_spec
        have h2 := (hex_r i₂ hi₂).choose_spec
        rw [← h1, ← h2, heq]
    refine (Nat.cast_le.mpr hcard_le).trans (le_of_eq ?_)
    congr 1; congr 1
    ext r; simp

/-! ### Theorem `thm:width-reduction` (Section 6) -/

private lemma norm_matrixExpect_sub_le_two_mul_dist {G : Type*} [Group G] [Fintype G]
    (c : let _ : TopologicalSpace G := ⊥; TauCeti.IrrepClass ℂ G)
    {n : ℕ} (P Q : PMF (BitString n)) (f : BitString n → G) :
    let _ : TopologicalSpace G := ⊥
    ‖matrixExpect P (fun x => irrepMatrix c.model (f x)) -
      matrixExpect Q (fun x => irrepMatrix c.model (f x))‖ ≤
      2 * dist (P.map f) (Q.map f) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have hexp : ∀ (D : PMF (BitString n)),
      matrixExpect D (fun x => irrepMatrix c.model (f x)) =
      ∑ g : G, ((D.map f) g).toReal • irrepMatrix c.model g := by
    intro D
    rw [matrixExpect_eq_sum]
    have hterm : ∀ g : G,
        ((D.map f) g).toReal • irrepMatrix c.model g =
        ∑ x : BitString n, if g = f x then (D x).toReal • irrepMatrix c.model (f x) else 0 := by
      intro g
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : g = f x
      · subst h; simp
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexp P, hexp Q, ← Finset.sum_sub_distrib, Cslib.Probability.PMF.dist_eq]
  calc ‖∑ g : G, (((P.map f) g).toReal • irrepMatrix c.model g -
          ((Q.map f) g).toReal • irrepMatrix c.model g)‖
      ≤ ∑ g : G, ‖(((P.map f) g).toReal - ((Q.map f) g).toReal) • irrepMatrix c.model g‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun g _ => by rw [sub_smul]
    _ ≤ ∑ g : G, |((P.map f) g).toReal - ((Q.map f) g).toReal| := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_irrepMatrix_le_one c.model g)
    _ = 2 * ((∑ g : G, |((P.map f) g).toReal - ((Q.map f) g).toReal|) / 2) := by ring

private lemma genDist_restrict_matrixExpect {n sD sT s₁ d : ℕ}
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (P₁ : BitString s₁ → BitString n)
    (eSeed : BitString (sD + sT + s₁) ≃ (BitString sD × BitString sT) × BitString s₁)
    (hseed : ∀ uD uT u1, eSeed (eSeed.symm ((uD, uT), u1)) = ((uD, uT), u1))
    (M : BitString n → Matrix (Fin d) (Fin d) ℂ) :
    let P : BitString (sD + sT + s₁) → BitString n := fun u =>
      let ((uD, uT), u1) := eSeed u
      restrictAssign (gD uD) (gT uT) (P₁ u1)
    matrixExpect (genDist P) M =
      ∑ q : BitString n × BitString n, ((pmfPair (genDist gD) (genDist gT)) q).toReal •
        matrixExpect (genDist P₁) (fun x => M (restrictAssign q.1 q.2 x)) := by
  intro P
  have hmap_gen : ∀ {s : ℕ} (g : BitString s → BitString n)
      (F : BitString n → Matrix (Fin d) (Fin d) ℂ),
      ∑ x : BitString n, (((uniformBits s).map g) x).toReal • F x =
      ∑ u : BitString s, ((uniformBits s) u).toReal • F (g u) := by
    intro s g F
    have hterm : ∀ x : BitString n,
        (((uniformBits s).map g) x).toReal • F x =
        ∑ u : BitString s, if x = g u then ((uniformBits s) u).toReal • F (g u) else 0 := by
      intro x
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : x = g u
      · rw [h]; simp
      · simp [h]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (g u)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_outer :
      matrixExpect (genDist P) M =
      ∑ uD : BitString sD, ∑ uT : BitString sT,
        (((uniformBits sD) uD).toReal * ((uniformBits sT) uT).toReal) •
          matrixExpect (genDist P₁) (fun x => M (restrictAssign (gD uD) (gT uT) x)) := by
    simp only [matrixExpect_eq_sum, genDist_eq_map]
    rw [hmap_gen P]; simp_rw [hmap_gen P₁]
    rw [← Equiv.sum_comp eSeed.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun uD _ => Finset.sum_congr rfl fun uT _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [smul_smul]
    have hP_val : P (eSeed.symm ((uD, uT), u1)) = restrictAssign (gD uD) (gT uT) (P₁ u1) := by
      dsimp only [P]; rw [hseed uD uT u1]
    rw [hP_val]; congr 1
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, ENNReal.toReal_inv, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.toReal_mul, mul_inv]
  have hpair_push :
      ∑ q : BitString n × BitString n,
        ((pmfPair (genDist gD) (genDist gT)) q).toReal •
          matrixExpect (genDist P₁) (fun x => M (restrictAssign q.1 q.2 x)) =
      ∑ uD : BitString sD, ∑ uT : BitString sT,
        (((uniformBits sD) uD).toReal * ((uniformBits sT) uT).toReal) •
          matrixExpect (genDist P₁) (fun x => M (restrictAssign (gD uD) (gT uT) x)) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ xD : BitString n,
        ∑ t : BitString n, ((pmfPair (genDist gD) (genDist gT)) (xD, t)).toReal •
          matrixExpect (genDist P₁) (fun x => M (restrictAssign xD t x)) =
        ((genDist gD) xD).toReal • ∑ uT : BitString sT,
          ((uniformBits sT) uT).toReal •
            matrixExpect (genDist P₁) (fun x => M (restrictAssign xD (gT uT) x)) := by
      intro xD
      simp_rw [pmfPair_apply, ← smul_smul, ← Finset.smul_sum]; congr 1
      have hterm : ∀ t : BitString n,
          ((genDist gT) t).toReal •
            matrixExpect (genDist P₁) (fun x => M (restrictAssign xD t x)) =
          ∑ uT : BitString sT, if t = gT uT then ((uniformBits sT) uT).toReal •
            matrixExpect (genDist P₁) (fun x => M (restrictAssign xD (gT uT) x)) else 0 := by
        intro t; rw [genDist_eq_map, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
          Finset.sum_smul]
        refine Finset.sum_congr rfl fun uT _ => ?_
        by_cases h : t = gT uT
        · rw [h]; simp
        · simp [h]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uT _ => ?_
      rw [Finset.sum_eq_single (gT uT)]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    have hterm2 : ∀ xD : BitString n,
        ((genDist gD) xD).toReal • (∑ uT : BitString sT, ((uniformBits sT) uT).toReal •
          matrixExpect (genDist P₁) (fun x => M (restrictAssign xD (gT uT) x))) =
        ∑ uD : BitString sD, if xD = gD uD then ((uniformBits sD) uD).toReal •
          (∑ uT : BitString sT, ((uniformBits sT) uT).toReal •
            matrixExpect (genDist P₁) (fun x => M (restrictAssign (gD uD) (gT uT) x))) else 0 := by
      intro xD; rw [genDist_eq_map, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun uD _ => ?_
      by_cases h : xD = gD uD
      · rw [h]; simp
      · simp [h]
    simp_rw [hterm2]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uD _ => ?_
    rw [Finset.sum_eq_single (gD uD)]
    · simp [Finset.smul_sum, smul_smul]
    · intro xD _ hxD; simp [hxD]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hP_outer, ← hpair_push]

private lemma norm_sum_pmf_good_bad {α : Type*} {d : ℕ} [Fintype α]
    (μ : PMF α) (f : α → Matrix (Fin d) (Fin d) ℂ) (good : α → Prop) [DecidablePred good]
    {b pBad : ℝ} (hb0 : 0 ≤ b)
    (hgood : ∀ a, good a → ‖f a‖ ≤ b) (hany : ∀ a, ‖f a‖ ≤ 1)
    (hbad : (∑ a with ¬ good a, (μ a).toReal) ≤ pBad) :
    ‖∑ a : α, (μ a).toReal • f a‖ ≤ b + pBad := by
  calc ‖∑ a : α, (μ a).toReal • f a‖
      ≤ ∑ a : α, (μ a).toReal * ‖f a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun a _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, ((μ a).toReal * b + if ¬ good a then (μ a).toReal else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hg : good a
        · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left (hgood a hg) ENNReal.toReal_nonneg
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have h1 : (μ a).toReal * ‖f a‖ ≤ (μ a).toReal * 1 :=
            mul_le_mul_of_nonneg_left (hany a) ENNReal.toReal_nonneg
          have h2 : 0 ≤ (μ a).toReal * b := mul_nonneg ENNReal.toReal_nonneg hb0
          linarith
    _ = b + ∑ a with ¬ good a, (μ a).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
          Finset.sum_filter]
    _ ≤ b + pBad := add_le_add (le_refl b) hbad

private lemma thm_width_reduction_body {G : Type*} [Group G] [Fintype G]
    {θ ε p δ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hG : IsThetaMixing θ G)
    (hε0 : 0 < ε) {n w L k ℓ_cap sD sT s₁ : ℕ}
    (hL1 : 1 ≤ L) (hw : 12 ≤ w) (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (hk : 6 * (L / w + 2) * w ≤ k)
    (hp_lo : (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27 ≤ p)
    (hp_hi : p ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3)
    (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ (2 : ℝ) ^ (-(92 * w * (L / w + 2) + L + 4 : ℤ)) * θ ^ (6 * (L / w + 2) + 3))
    (h2L_le : (1 / 2 : ℝ) ^ L ≤ ε) (hlog_le_L : Real.log (1 / ε) ≤ (L : ℝ))
    (gD : BitString sD → BitString n) (gT : BitString sT → BitString n)
    (P₁ : BitString s₁ → BitString n)
    (eSeed : BitString (sD + sT + s₁) ≃ (BitString sD × BitString sT) × BitString s₁)
    (hgD : IsAlmostKWiseIndep k δ (genDist gD))
    (hgT : IsAlmostKWiseBernoulli k p δ (genDist gT))
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval)
    (c : @TauCeti.IrrepClass ℂ G _ _ ⊥)
    {ℓ : ℕ} (B : BlockProduct n ℓ (3 * w) (2 * L) G)
    (hℓ_cap : ℓ ≤ ℓ_cap)
    (hℓ_hi : (ℓ : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5)
    (hNC_lo : (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 ≤
      ((@Finset.filter _ (fun i : Fin ℓ =>
        ∃ a b : B.blocks i → Bool,
          @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i a) ≠
            @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i b))
        (Classical.decPred _) Finset.univ).card : ℝ)) :
    let P : BitString (sD + sT + s₁) → BitString n := fun u =>
      let ((uD, uT), u1) := eSeed u
      restrictAssign (gD uD) (gT uT) (P₁ u1)
    ‖matrixExpect (genDist P)
        (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x)) -
      matrixExpect (uniformBits n)
        (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x))‖ ≤
      5 * ε := by
  classical
  let _ : TopologicalSpace G := ⊥
  intro P
  have hθinv_nn : (0 : ℝ) ≤ θ⁻¹ := inv_nonneg.mpr hθ0.le
  have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ (w - 12) := by
    have h1 : L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h2 : 2 ^ Nat.clog 2 (L + 1) ≤ 2 ^ (w - 12) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show L ≤ 2 ^ (w - 12) by omega)
  have hunif_small :
      ‖matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x))‖ ≤ ε := by
    refine claim_long_prod_small_bias_eps hθ0 hθhalf hε0 hG B c ?_
    refine le_trans ?_ hNC_lo
    have hth3 : (1 : ℝ) ≤ θ⁻¹ ^ 3 := one_le_pow₀ (by
      rw [one_le_inv₀ hθ0]; exact hθhalf.trans (by norm_num))
    calc (2 : ℝ) ^ (2 * (3 * w) + 2) * θ⁻¹ ^ 2 * Real.log (1 / ε)
        ≤ (2 : ℝ) ^ (6 * w + 2) * θ⁻¹ ^ 2 * (2 : ℝ) ^ (w - 12) := by
          have h1 : Real.log (1 / ε) ≤ (2 : ℝ) ^ (w - 12) := hlog_le_L.trans hL_pow
          have h2 : 2 * (3 * w) + 2 = 6 * w + 2 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1
            (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hθinv_nn 2))
      _ = (2 : ℝ) ^ (7 * w - 10) * θ⁻¹ ^ 2 := by
          have : (2 : ℝ) ^ (6 * w + 2) * (2 : ℝ) ^ (w - 12) = (2 : ℝ) ^ (7 * w - 10) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_right_comm, this]
      _ ≤ (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 := by
          have h1 : (2 : ℝ) ^ (7 * w - 10) ≤ (2 : ℝ) ^ (30 * w) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : θ⁻¹ ^ 2 ≤ θ⁻¹ ^ 5 := by
            calc θ⁻¹ ^ 2 = θ⁻¹ ^ 2 * 1 := (mul_one _).symm
              _ ≤ θ⁻¹ ^ 2 * θ⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hth3 (pow_nonneg hθinv_nn 2)
              _ = θ⁻¹ ^ 5 := by ring
          exact mul_le_mul h1 h2 (pow_nonneg hθinv_nn 2) (pow_nonneg zero_le_two _)
  have h1bit := lem_1bit_product (irrepMatrix c.model) hL1 hw hLw hθ0 hθhalf hℓ_hi hp_lo hp_hi
    hk hδ0 hδ_hi hgD hgT B
    (hNC_lo.trans (le_of_eq (congrArg (fun s : Finset (Fin ℓ) => (s.card : ℝ))
      (Finset.ext fun i => by simp))))
  rcases h1bit with ⟨good, hbad_prob, hgood_restr⟩
  have hP_decomp := genDist_restrict_matrixExpect gD gT P₁ eSeed
    (fun uD uT u1 => eSeed.right_inv ((uD, uT), u1))
    (fun x => irrepMatrix c.model (B.eval x))
  have hany_le1 : ∀ q : BitString n × BitString n,
      ‖matrixExpect (genDist P₁)
        (fun x => irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x)))‖ ≤ 1 := by
    intro q; simp only [matrixExpect_eq_sum]
    calc ‖∑ x : BitString n, ((genDist P₁) x).toReal •
            irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x))‖
        ≤ ∑ x : BitString n, ‖((genDist P₁) x).toReal •
            irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x))‖ := norm_sum_le _ _
      _ ≤ ∑ x : BitString n, ((genDist P₁) x).toReal * 1 := Finset.sum_le_sum fun x _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (opNorm_irrepMatrix_le_one c.model _)
            ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  have hgood_bound : ∀ q : BitString n × BitString n, good q →
      ‖matrixExpect (genDist P₁)
        (fun x => irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x)))‖ ≤ 3 * ε := by
    intro q hgt
    rcases hgood_restr q hgt with ⟨ℓ', B', hℓ'_le, hB'_eval, hB'_nc⟩
    have heq_P1 :
        matrixExpect (genDist P₁)
          (fun x => irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x))) =
        matrixExpect (genDist P₁) (fun x => irrepMatrix c.model (B'.eval x)) := by
      simp only [matrixExpect_eq_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hB'_eval x]
    rw [heq_P1]
    have hU_B' : ‖matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B'.eval x))‖ ≤
        ε := by
      refine claim_long_prod_small_bias_eps hθ0 hθhalf hε0 hG B' c ?_
      refine le_trans ?_
        (hB'_nc.trans (le_of_eq (congrArg (fun s : Finset (Fin ℓ') => (s.card : ℝ))
          (Finset.ext fun r => by simp))))
      calc (2 : ℝ) ^ (2 * 1 + 2) * θ⁻¹ ^ 2 * Real.log (1 / ε)
          ≤ (2 : ℝ) ^ 4 * θ⁻¹ ^ 2 * (2 : ℝ) ^ (w - 12) :=
            mul_le_mul_of_nonneg_left (hlog_le_L.trans hL_pow)
              (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hθinv_nn 2))
        _ = (2 : ℝ) ^ (w - 8) * θ⁻¹ ^ 2 := by
            have : (2 : ℝ) ^ 4 * (2 : ℝ) ^ (w - 12) = (2 : ℝ) ^ (w - 8) := by
              rw [← pow_add]; congr 1; omega
            rw [mul_right_comm, this]
        _ ≤ (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hθinv_nn 2)
    have hdiff_P1 :
        ‖matrixExpect (genDist P₁) (fun x => irrepMatrix c.model (B'.eval x)) -
          matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B'.eval x))‖ ≤ 2 * ε := by
      have hp1 := hP₁ ℓ' B' (hℓ'_le.trans hℓ_cap)
      simp only [foolsFn_iff] at hp1
      exact (norm_matrixExpect_sub_le_two_mul_dist c (genDist P₁) (uniformBits n) B'.eval).trans
        (by linarith)
    have htri := norm_add_le
      (matrixExpect (genDist P₁) (fun x => irrepMatrix c.model (B'.eval x)) -
        matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B'.eval x)))
      (matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B'.eval x)))
    rw [sub_add_cancel] at htri
    linarith
  have hP_small :
      ‖matrixExpect (genDist P) (fun x => irrepMatrix c.model (B.eval x))‖ ≤ 4 * ε := by
    rw [hP_decomp]
    have hbad_prob' :
        (∑ q : BitString n × BitString n with ¬ good q,
          ((pmfPair (genDist gD) (genDist gT)) q).toReal) ≤ (1 / 2 : ℝ) ^ L :=
      (Finset.sum_congr (by ext q; simp) fun _ _ => rfl).trans_le hbad_prob
    have hcomb := norm_sum_pmf_good_bad (pmfPair (genDist gD) (genDist gT))
      (fun q => matrixExpect (genDist P₁)
        (fun x => irrepMatrix c.model (B.eval (restrictAssign q.1 q.2 x))))
      good (mul_nonneg (by norm_num) hε0.le) hgood_bound hany_le1 hbad_prob'
    linarith [hcomb, h2L_le]
  exact (norm_sub_le _ _).trans (by linarith [hP_small, hunif_small])

/-- **Theorem `thm:width-reduction`** (Section 6, long block products over `θ`-mixing groups):
Given a finite `θ`-mixing group `G` (`0 < θ ≤ 1 / 2`), `ε ∈ (0, 1 / 2]`,
`L := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)`, `w ≥ max 12 (Nat.clog 2 (L + 1) + 12)`,
and any PRG `P₁ : BitString s₁ → BitString n` that `ε`-fools every `(ℓ', 1, 3 * L)`-block product
over `G` with `ℓ' ≤ ℓ_cap`, there is an explicit PRG
`P : BitString (2 * rD + 2 * rT + s₁) → BitString n` with seed overhead `2 * rD + 2 * rT`
explicitly bounded by `exists_almostKWiseIndep_generator` and `exists_almostKWiseBernoulli_sharp`
such that for EVERY irreducible unitary representation `c : IrrepClass ℂ G` and EVERY
`(ℓ, 3 * w, 2 * L)`-block product `B` with `ℓ ≤ ℓ_cap` and `ℓ ≤ 2^(45 * w) * θ⁻¹^5` having at
least `2^(30 * w) * θ⁻¹^5` blocks non-constant under `irrepMatrix c.model`:
`‖𝔼[ρ_c(B.eval (P U))] - 𝔼[ρ_c(B.eval U_n)]‖_op ≤ 5 * ε`. -/
theorem thm_width_reduction {G : Type*} [Group G] [Fintype G]
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hG : IsThetaMixing θ G)
    (hε0 : 0 < ε) (_hεhalf : ε ≤ 1 / 2)
    {n w ℓ_cap s₁ : ℕ}
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (hw : 12 ≤ w) (hLw : Nat.clog 2 (L + 1) + 12 ≤ w)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) :
    let m : ℕ := L / w + 2
    let k : ℕ := 6 * m * w
    let cθ : ℕ := Nat.clog 2 (Nat.ceil (1 / θ) + 1)
    let b : ℕ := 25 * w + 3 * cθ
    let δ : ℝ := (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3)
    let dD : ℕ := max 1 (Nat.clog 2 (n + 1))
    let rD : ℕ := max 1 ((k + 1) / 2 + Nat.clog 2 (k * dD + 1) +
      Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    let dT : ℕ := max 1 (Nat.clog 2 (n * b + 1))
    let rT : ℕ := max 1 (2 * k + Nat.clog 2 (k * b * dT + 1) +
      Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    ∃ P : BitString (2 * rD + 2 * rT + s₁) → BitString n,
      ∀ (c : @TauCeti.IrrepClass ℂ G _ _ ⊥)
        {ℓ : ℕ} (B : BlockProduct n ℓ (3 * w) (2 * L) G),
        ℓ ≤ ℓ_cap →
        (ℓ : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5 →
        (2 : ℝ) ^ (30 * w) * θ⁻¹ ^ 5 ≤
          ((@Finset.filter _ (fun i : Fin ℓ =>
            ∃ a b : B.blocks i → Bool,
              @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i a) ≠
                @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i b))
            (Classical.decPred _) Finset.univ).card : ℝ) →
        ‖matrixExpect (genDist P)
            (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x)) -
          matrixExpect (uniformBits n)
            (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x))‖ ≤
            5 * ε := by
  classical
  intro m k cθ b δ dD rD dT rT
  have hL1 : 1 ≤ L := hL_def ▸ le_max_left _ _
  have hδ_pos : 0 < δ := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) := zpow_pos (by norm_num) _
    have h2 : (0 : ℝ) < θ ^ (6 * m + 3) := pow_pos hθ0 _
    exact mul_pos h1 h2
  obtain ⟨gD, hgD⟩ := exists_almostKWiseIndep_generator n k hδ_pos
  obtain ⟨gT, hgT⟩ := exists_almostKWiseBernoulli_sharp n k b hδ_pos
  let eSeed : BitString (2 * rD + 2 * rT + s₁) ≃
      (BitString (2 * rD) × BitString (2 * rT)) × BitString s₁ :=
    { toFun := fun u =>
        ((fun i => u ⟨i.1, by omega⟩, fun i => u ⟨2 * rD + i.1, by omega⟩),
         fun i => u ⟨2 * rD + 2 * rT + i.1, by omega⟩)
      invFun := fun ⟨⟨uD, uT⟩, u1⟩ i =>
        if h1 : i.1 < 2 * rD then uD ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * rD + 2 * rT then uT ⟨i.1 - 2 * rD, by omega⟩
        else u1 ⟨i.1 - (2 * rD + 2 * rT), by omega⟩
      left_inv := fun u => by
        funext ⟨i, hi⟩
        by_cases h1 : i < 2 * rD
        · simp [h1]
        · by_cases h2 : i < 2 * rD + 2 * rT
          · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp; omega
          · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨⟨uD, uT⟩, u1⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; simp [i.2]
        · funext i
          have h1 : ¬ (2 * rD + i.1 < 2 * rD) := by omega
          have h2 : 2 * rD + i.1 < 2 * rD + 2 * rT := by omega
          simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp; omega
        · funext i
          have h1 : ¬ (2 * rD + 2 * rT + i.1 < 2 * rD) := by omega
          have h2 : ¬ (2 * rD + 2 * rT + i.1 < 2 * rD + 2 * rT) := by omega
          simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp; omega }
  let P : BitString (2 * rD + 2 * rT + s₁) → BitString n := fun u =>
    let ((uD, uT), u1) := eSeed u
    restrictAssign (gD uD) (gT uT) (P₁ u1)
  have hcθ_hi : 1 / θ ≤ (2 : ℝ) ^ cθ := by
    have h1 : 1 / θ ≤ (Nat.ceil (1 / θ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / θ) ≤ 2 ^ cθ := by
      dsimp only [cθ]
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / θ) + 1); omega
    exact h1.trans (by exact_mod_cast h2)
  have hcθ_lo : (2 : ℝ) ^ cθ ≤ 3 / θ := by
    have hinv_ge : (2 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
    have hcθ_pos : 1 ≤ cθ := Nat.clog_pos (by norm_num) (by
      have : (2 : ℝ) ≤ (Nat.ceil (1 / θ) : ℝ) := hinv_ge.trans (Nat.le_ceil _)
      have : 2 ≤ Nat.ceil (1 / θ) := by exact_mod_cast this
      omega)
    have hlt : 2 ^ (cθ - 1) < Nat.ceil (1 / θ) + 1 :=
      Nat.pow_pred_clog_lt_self 2 (by
        have : (2 : ℝ) ≤ (Nat.ceil (1 / θ) : ℝ) := hinv_ge.trans (Nat.le_ceil _)
        have : 2 ≤ Nat.ceil (1 / θ) := by exact_mod_cast this
        omega)
    have hle_ceil : (2 : ℝ) ^ (cθ - 1) ≤ (Nat.ceil (1 / θ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ hlt
    have hceil_lt : (Nat.ceil (1 / θ) : ℝ) < 1 / θ + 1 :=
      Nat.ceil_lt_add_one (one_div_nonneg.mpr hθ0.le)
    have hpow2 : (2 : ℝ) ^ cθ = 2 * (2 : ℝ) ^ (cθ - 1) := by
      conv_lhs => rw [show cθ = (cθ - 1) + 1 by omega]
      rw [pow_succ']
    calc (2 : ℝ) ^ cθ = 2 * (2 : ℝ) ^ (cθ - 1) := hpow2
      _ ≤ 2 * (Nat.ceil (1 / θ) : ℝ) := mul_le_mul_of_nonneg_left hle_ceil (by norm_num)
      _ ≤ 2 * (1 / θ + 1) := mul_le_mul_of_nonneg_left hceil_lt.le (by norm_num)
      _ = 2 * (1 / θ) + 2 := by ring
      _ ≤ 2 * (1 / θ) + 1 / θ := add_le_add (le_refl _) hinv_ge
      _ = 3 / θ := by ring
  have hp_hi : (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 := by
    rw [show (-(b : ℤ)) = -(25 * w : ℤ) + -(3 * cθ : ℤ) by dsimp [b]; omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_two _)
    rw [zpow_neg, show (3 * cθ : ℤ) = ((cθ * 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul, ← inv_pow]
    have h1 : ((2 : ℝ) ^ cθ)⁻¹ ≤ θ := by
      rw [inv_le_comm₀ (pow_pos zero_lt_two _) hθ0]; simpa [one_div] using hcθ_hi
    exact pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg zero_le_two _)) h1 3
  have hp_lo : (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27 ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [show (-(b : ℤ)) = -(25 * w : ℤ) + -(3 * cθ : ℤ) by dsimp [b]; omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_two _)
    rw [zpow_neg, show (3 * cθ : ℤ) = ((cθ * 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul, ← inv_pow]
    have h1 : θ / 3 ≤ ((2 : ℝ) ^ cθ)⁻¹ := by
      rw [le_inv_comm₀ (div_pos hθ0 (by norm_num)) (pow_pos zero_lt_two _), inv_div]
      exact hcθ_lo
    calc θ ^ 3 / 27 = (θ / 3) ^ 3 := by rw [div_pow]; norm_num
      _ ≤ (((2 : ℝ) ^ cθ)⁻¹) ^ 3 := pow_le_pow_left₀ (div_nonneg hθ0.le (by norm_num)) h1 3
  have h2L_le : (1 / 2 : ℝ) ^ L ≤ ε := by
    have hinv : 1 / ε ≤ (2 : ℝ) ^ L := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / ε) ≤ 2 ^ L := by
        have hclog : Nat.ceil (1 / ε) + 1 ≤ 2 ^ Nat.clog 2 (Nat.ceil (1 / ε) + 1) :=
          Nat.le_pow_clog (by norm_num : 1 < 2) _
        have hpow : 2 ^ Nat.clog 2 (Nat.ceil (1 / ε) + 1) ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact h1.trans (by exact_mod_cast h2)
    rw [one_div, inv_pow, inv_le_comm₀ (pow_pos zero_lt_two _) hε0]
    simpa [one_div] using hinv
  have hlog_le_L : Real.log (1 / ε) ≤ (L : ℝ) := by
    have hinv : 1 / ε ≤ (2 : ℝ) ^ L := by
      rw [one_div, inv_pow, inv_le_comm₀ (pow_pos zero_lt_two _) hε0] at h2L_le
      simpa [one_div] using h2L_le
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexp : 1 / ε ≤ Real.exp (L : ℝ) := by
      calc 1 / ε ≤ (2 : ℝ) ^ L := hinv
        _ ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2e L
        _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    exact (Real.log_le_log (one_div_pos.mpr hε0) hexp).trans (by rw [Real.log_exp])
  exact ⟨P, fun c ℓ B hℓ_cap hℓ_hi hNC_lo =>
    thm_width_reduction_body hθ0 hθhalf hG hε0 hL1 hw hLw (le_refl k) hp_lo hp_hi hδ_pos.le
      (le_refl δ) h2L_le hlog_le_L gD gT P₁ eSeed hgD hgT hP₁ c B hℓ_cap hℓ_hi hNC_lo⟩

end Papers.arxiv_2506_01832
