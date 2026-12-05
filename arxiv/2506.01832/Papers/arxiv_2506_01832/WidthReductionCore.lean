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
public import Papers.arxiv_2506_01832.ForbesKelley
import Cslib.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core restriction, bias decay, and short-product width reduction (Sections 6.2 & 7)

This module proves the core technical components of the iterative width-reduction framework in
Sections 6.2 and 7 of Lee–Viola (arXiv:2506.01832):
- `counterexample_literal_long_prod_small_bias`: compiling witness that the literal `θ ^ 2` factor
  in `claim:long-prod-small-bias` (instead of the intended `θ⁻¹ ^ 2` used in the proof of
  `thm:width-reduction`) fails for small `θ`.
- `claim_restrict`: probability lower bound `p * ((1 - p) / 2) ^ (w - 1)` for a non-constant
  `w`-bit function to remain a non-constant 1-bit function under a `Ber(p)` random restriction.
- `claim_bounded_bias`: `‖𝔼[g(U)]‖_op ≤ 1 - θ ^ 2 / 2 ^ (2 * w + 2)` for any non-constant `w`-bit
  function into a `θ`-separated unitary matrix group.
- `claim_long_prod_small_bias`: operator-norm decay `(1 - θ ^ 2 / 2 ^ (2 * w + 2)) ^ ℓ_nc` and
  repaired `θ⁻¹ ^ 2` threshold for `(ℓ, w, q)`-block products over `θ`-mixing groups.
- `BlockProduct.restrictWithSpill` and `BlockProduct.eval_restrictWithSpill`: general random
  restriction of a block product folding a chosen subset of blocks into the spill.
- `claim_reduce_junta_size`, `claim_reduce_input_length`, and `lem_reduce_short_prod`
  (`lem:reduce-short-prod`, Section 7): width reduction for short block products under almost
  `k`-wise independent `Ber(p)` restrictions.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF Matrix Matrix.Norms.L2Operator

/-! ### Counterexample to literal `θ ^ 2` in `claim:long-prod-small-bias` -/

/-- Compiling witness that the literal threshold `ℓ ≥ 2 ^ (2 * w + 2) * θ ^ 2 * log(1 / ε)`
printed in `claim:long-prod-small-bias` fails for small `θ` (the intended threshold used in the
proof of `thm:width-reduction` is `θ⁻¹ ^ 2`). For `θ = 1 / 64`, `w = 1`, `ε = 1 / 4`, and `ℓ = 1`,
the literal bound `1 ≥ 16 * (1 / 64) ^ 2 * log 4` holds, yet the 1-bit non-constant function
`x ↦ if x 0 then exp(2πi / 64) else 1` into `𝒰_{1/64}(1)` has operator norm `> 1 / 4`. -/
theorem counterexample_literal_long_prod_small_bias :
    let θ : ℝ := 1 / 64
    let ε : ℝ := 1 / 4
    let w : ℕ := 1
    let ℓ : ℕ := 1
    (ℓ : ℝ) ≥ (2 : ℝ) ^ (2 * w + 2) * θ ^ 2 * Real.log (1 / ε) ∧
    ∃ M : Matrix (Fin 1) (Fin 1) ℂ,
      UnitarySeparated θ 1 M ∧ M ≠ 1 ∧
      ε < ‖matrixExpect (uniformBits 1)
        (fun x => if x 0 then M else (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ := by
  intro θ ε w ℓ
  refine ⟨?_, ?_⟩
  · -- Show `16 * (1 / 64)^2 * log 4 ≤ 1`.
    have hlog4 : Real.log (1 / ε) ≤ 4 := by
      have h1 : (1 / ε : ℝ) = 4 := by norm_num [ε]
      rw [h1]
      have h4_le : (4 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith
      calc Real.log 4 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h4_le
        _ = 4 := Real.log_exp 4
    have hcoeff : (2 : ℝ) ^ (2 * w + 2) * θ ^ 2 = 1 / 256 := by norm_num [w, θ]
    rw [hcoeff]
    dsimp [ℓ]
    push_cast
    linarith
  · let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 / 64 : ℝ) : ℂ))
    let M : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => z
    have hz_norm : ‖z‖ = 1 := by
      dsimp [z]
      have hrew : 2 * Real.pi * Complex.I * ((1 / 64 : ℝ) : ℂ) =
          ((2 * Real.pi * (1 / 64) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    have hz_unit : star z * z = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', hz_norm]; norm_num
    have hM_unit : M ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i; fin_cases j
      change (Mᴴ * M) 0 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
      exact hz_unit
    have hM_sep : UnitarySeparated θ 1 M := by
      refine ⟨hM_unit, fun lam v hv hmul => ?_⟩
      have hv0 : v 0 ≠ 0 := by
        intro h0; apply hv; funext i; fin_cases i; exact h0
      have h0 := congrFun hmul 0
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h0
      have hlam : lam = z := mul_right_cancel₀ hv0 h0.symm
      refine ⟨1 / 64, by norm_num, by norm_num [θ], ?_⟩
      simpa [z] using hlam
    have hM_ne : M ≠ 1 := by
      intro h1
      have hz1 : z = 1 := by
        have := congrFun (congrFun h1 0) 0
        simpa [M] using this
      rw [show z = Complex.exp (2 * Real.pi * Complex.I * ((1 / 64 : ℝ) : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hk_eq : ((1 / 64 : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        calc (2 * Real.pi * Complex.I) * ((1 / 64 : ℝ) : ℂ)
            = 2 * Real.pi * Complex.I * ((1 / 64 : ℝ) : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hk_real : (1 / 64 : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hk_eq
        simpa using this
      have hk_mul : (64 : ℝ) * (k : ℝ) = 1 := by linarith
      have hk_int : (64 : ℤ) * k = 1 := by exact_mod_cast hk_mul
      omega
    refine ⟨M, hM_sep, hM_ne, ?_⟩
    -- Evaluate `matrixExpect (uniformBits 1) ... = ((1 + z) / 2) • 1`.
    let A : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (1 + z) / 2
    have hexp :
        matrixExpect (uniformBits 1)
          (fun x => if x 0 then M else (1 : Matrix (Fin 1) (Fin 1) ℂ)) = A := by
      ext i j; fin_cases i; fin_cases j
      simp only [matrixExpect_eq_sum]
      have hcard : (Fintype.card (BitString 1) : ENNReal) = 2 := by simp
      simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, hcard,
        Matrix.sum_apply,
        Matrix.smul_apply]
      let f0 : BitString 1 := fun _ => false
      let f1 : BitString 1 := fun _ => true
      have huniv : (Finset.univ : Finset (BitString 1)) = {f0, f1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; funext k; fin_cases k; exact hx
        · right; funext k; fin_cases k; exact hx
      have hne01 : f0 ≠ f1 := fun h => by
        have := congrFun h 0; simp [f0, f1] at this
      rw [huniv, Finset.sum_pair hne01]
      have hinv : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
      simp only [f0, f1, hinv, Bool.false_eq_true, ↓reduceIte, M, A, Matrix.one_apply_eq,
        Complex.real_smul]
      push_cast; ring
    rw [hexp]
    have hnorm_ge : ‖(1 + z) / 2‖ ≤ ‖A‖ := by
      let v : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
      have hv : ‖v‖ = 1 := by simp [v]
      have hle := Matrix.l2_opNorm_mulVec A v
      rw [hv, mul_one] at hle
      have hAv : ‖(EuclideanSpace.equiv (Fin 1) ℂ).symm (A.mulVec v.ofLp)‖ = ‖(1 + z) / 2‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        have h0 : ((EuclideanSpace.equiv (Fin 1) ℂ).symm (A.mulVec v.ofLp)) 0 = (1 + z) / 2 := by
          change (A.mulVec v.ofLp) 0 = (1 + z) / 2
          simp [Matrix.mulVec, dotProduct, A, v]
        rw [h0, Real.sqrt_sq (norm_nonneg _)]
      exact hAv ▸ hle
    have hre : ((1 + z) / 2).re = (1 + Real.cos (2 * Real.pi / 64)) / 2 := by
      dsimp [z]
      have hrew : 2 * Real.pi * Complex.I * ((1 / 64 : ℝ) : ℂ) =
          ((2 * Real.pi / 64 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have hcos_ge : (1 / 2 : ℝ) < Real.cos (2 * Real.pi / 64) := by
      have hle : 2 * Real.pi / 64 < Real.pi / 3 := by linarith [Real.pi_pos]
      have h0 : 0 ≤ 2 * Real.pi / 64 := by positivity
      calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ < Real.cos (2 * Real.pi / 64) :=
            Real.strictAntiOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    have hre_gt : ε < ((1 + z) / 2).re := by
      rw [hre]; dsimp [ε]; linarith
    have hre_le : ((1 + z) / 2).re ≤ ‖(1 + z) / 2‖ := Complex.re_le_norm _
    exact hre_gt.trans_le (hre_le.trans hnorm_ge)

/-! ### Claim `claim:restrict`: Random restriction of a non-constant `w`-bit function -/

/-- Every non-constant function `g : BitString w → α` has a sensitive edge: there exist
`x : BitString w` and `j : Fin w` such that flipping bit `j` changes `g(x)`. -/
private lemma exists_sensitive_coord {w : ℕ} {α : Type*} {g : BitString w → α}
    (hnc : ∃ a b : BitString w, g a ≠ g b) :
    ∃ (x : BitString w) (j : Fin w), g (Function.update x j (!x j)) ≠ g x := by
  classical
  -- Induct on the Hamming distance `|{i | a i ≠ b i}|`.
  have haux : ∀ d (a b : BitString w),
      (Finset.univ.filter fun i : Fin w => a i ≠ b i).card = d → g a ≠ g b →
      ∃ (x : BitString w) (j : Fin w), g (Function.update x j (!x j)) ≠ g x := by
    intro d
    induction d with
    | zero =>
      intro a b hcard hne
      have heq : a = b := by
        funext i
        by_contra h
        have hmem : i ∈ Finset.univ.filter (fun i : Fin w => a i ≠ b i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hpos : 0 < (Finset.univ.filter fun i : Fin w => a i ≠ b i).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact absurd (congrArg g heq) hne
    | succ d ih =>
      intro a b hcard hne
      have hne_set : (Finset.univ.filter fun i : Fin w => a i ≠ b i).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_set
      have hj_ne : a j ≠ b j := (Finset.mem_filter.mp hj).2
      let a' : BitString w := Function.update a j (!a j)
      by_cases hstep : g a' ≠ g a
      · exact ⟨a, j, hstep⟩
      · push Not at hstep
        have ha'j : a' j = b j := by
          dsimp [a']; rw [Function.update_self]
          cases ha : a j <;> cases hb : b j <;> simp_all
        have hfilt : (Finset.univ.filter fun i : Fin w => a' i ≠ b i) =
            (Finset.univ.filter fun i : Fin w => a i ≠ b i).erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hij : i = j
          · subst hij; simp [ha'j]
          · simp [a', hij]
        have hcard' : (Finset.univ.filter fun i : Fin w => a' i ≠ b i).card = d := by
          rw [hfilt, Finset.card_erase_of_mem hj, hcard]; omega
        exact ih a' b hcard' (by rwa [hstep])
  obtain ⟨a, b, hne⟩ := hnc
  exact haux _ a b rfl hne

/-- **Claim `claim:restrict`** (Section 6.2):
For any non-constant function `g : BitString w → α` (`1 ≤ w`) and `p ∈ [0, 1]`, under independent
`U ~ uniformBits w` and `T ~ bernoulliBits w p`, with probability at least
`p * ((1 - p) / 2) ^ (w - 1)`, `T` has Hamming weight `1` and the restricted function
`z ↦ g (restrictAssign U T z)` is non-constant. -/
theorem claim_restrict {w : ℕ} {α : Type*} (hw : 1 ≤ w) {g : BitString w → α}
    (hnc : ∃ a b : BitString w, g a ≠ g b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * ((1 - p) / 2) ^ (w - 1) ≤
      ∑ u : BitString w, ∑ t : BitString w,
        @ite _ ((Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
           ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂))
          (Classical.propDecidable _)
          (((uniformBits w) u).toReal * ((bernoulliBits w p) t).toReal) 0 := by
  classical
  obtain ⟨x, j, hsens⟩ := exists_sensitive_coord hnc
  let t₀ : BitString w := fun i => decide (i = j)
  let x' : BitString w := Function.update x j (!x j)
  have hx_ne : x ≠ x' := fun h => by
    have := congrFun h j; simp [x'] at this
  have ht₀_card : (Finset.univ.filter fun i : Fin w => t₀ i = true).card = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin w => t₀ i = true) = {j} := by
      ext i; simp [t₀]
    rw [hfilt, Finset.card_singleton]
  have hgood_x :
      ∃ x₁ x₂ : BitString w, g (restrictAssign x t₀ x₁) ≠ g (restrictAssign x t₀ x₂) := by
    refine ⟨fun _ => true, fun _ => false, ?_⟩
    have h1 : restrictAssign x t₀ (fun _ => true) = x' := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [restrictAssign_apply, t₀, x']
      · simp [restrictAssign_apply, t₀, x', hi]
    have h2 : restrictAssign x t₀ (fun _ => false) = x := by
      funext i; simp [restrictAssign_apply]
    rw [h1, h2]; exact hsens
  have hgood_x' :
      ∃ x₁ x₂ : BitString w, g (restrictAssign x' t₀ x₁) ≠ g (restrictAssign x' t₀ x₂) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have h1 : restrictAssign x' t₀ (fun _ => false) = x' := by
      funext i; simp [restrictAssign_apply]
    have h2 : restrictAssign x' t₀ (fun _ => true) = x := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [restrictAssign_apply, t₀, x']
      · simp [restrictAssign_apply, t₀, x', hi]
    rw [h1, h2]; exact hsens
  -- Compute `(bernoulliBits w p t₀).toReal = p * (1 - p) ^ (w - 1)`.
  have ht₀_prob : ((bernoulliBits w p) t₀).toReal = p * (1 - p) ^ (w - 1) := by
    rw [bernoulliBits_apply, ENNReal.toReal_prod]
    let q : NNReal := ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩
    have hclamp : (q : ℝ) = p := by
      change min 1 (max 0 p) = p
      simp [max_eq_right hp0, min_eq_right hp1]
    have hq_le1 : q ≤ 1 := by
      change min 1 (max 0 p) ≤ 1
      exact min_le_left _ _
    have h1m : ((1 - q : NNReal) : ℝ) = 1 - p := by
      rw [NNReal.coe_sub hq_le1, NNReal.coe_one, hclamp]
    change (∏ i : Fin w, (if t₀ i then (q : ENNReal) else ((1 - q : NNReal) : ENNReal)).toReal) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_term :
        (if t₀ j then (q : ENNReal) else ((1 - q : NNReal) : ENNReal)).toReal = p := by
      simp [t₀, hclamp]
    rw [hj_term]
    congr 1
    have hrest : ∀ i ∈ Finset.univ.erase j,
        (if t₀ i then (q : ENNReal) else ((1 - q : NNReal) : ENNReal)).toReal = 1 - p := by
      intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp only [t₀, decide_eq_true_eq, hne, ↓reduceIte, ENNReal.coe_toReal]
      exact h1m
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  -- Lower bound the double sum by restricting to `u ∈ {x, x'}` and `t = t₀`.
  have hterm_nn : ∀ u t : BitString w,
      0 ≤ (if (Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
             ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂)
           then ((uniformBits w) u).toReal * ((bernoulliBits w p) t).toReal else 0) := by
    intro u t; split_ifs <;> positivity
  have hle_outer :
      ∑ u ∈ ({x, x'} : Finset (BitString w)),
        ((uniformBits w) u).toReal * ((bernoulliBits w p) t₀).toReal ≤
      ∑ u : BitString w, ∑ t : BitString w,
        if (Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
           ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂)
        then ((uniformBits w) u).toReal * ((bernoulliBits w p) t).toReal
        else 0 := by
    calc ∑ u ∈ ({x, x'} : Finset (BitString w)),
            ((uniformBits w) u).toReal * ((bernoulliBits w p) t₀).toReal
        ≤ ∑ u ∈ ({x, x'} : Finset (BitString w)), ∑ t : BitString w,
            if (Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
               ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂)
            then ((uniformBits w) u).toReal * ((bernoulliBits w p) t).toReal else 0 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hgood : (Finset.univ.filter fun i : Fin w => t₀ i = true).card = 1 ∧
              ∃ x₁ x₂ : BitString w, g (restrictAssign u t₀ x₁) ≠ g (restrictAssign u t₀ x₂) := by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact ⟨ht₀_card, hgood_x⟩
            · rw [Finset.mem_singleton.mp hu']; exact ⟨ht₀_card, hgood_x'⟩
          have hsingle := Finset.single_le_sum (f := fun t : BitString w =>
            if (Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
               ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂)
            then ((uniformBits w) u).toReal * ((bernoulliBits w p) t).toReal else 0)
            (fun t _ => hterm_nn u t) (Finset.mem_univ t₀)
          simpa [hgood] using hsingle
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun u =>
            Finset.sum_nonneg fun t _ => hterm_nn u t
  refine le_trans ?_ (hle_outer.trans_eq (Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl))
  rw [Finset.sum_pair hx_ne]
  have hunif : ∀ u : BitString w, ((uniformBits w) u).toReal = ((2 : ℝ) ^ w)⁻¹ := fun u => by
    simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply]
  rw [hunif x, hunif x', ht₀_prob]
  have hw_eq : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hw_eq, div_pow]
  have h2pos : (2 : ℝ) ^ (w - 1) ≠ 0 := by positivity
  apply le_of_eq
  field_simp [h2pos]
  ring

/-! ### Claims `claim:bounded-bias` and `claim:long-prod-small-bias` -/

/-- **Claim `claim:bounded-bias`** (Section 6.2.1):
For any `θ ∈ [0, 1 / 2]` and any non-constant function `g : BitString w → M_d(ℂ)` taking values in
unitary matrices whose distinct ratios `g(a)ᴴ * g(b)` lie in `𝒰_θ(d)`,
`‖𝔼_{x ~ U_w}[g(x)]‖_op ≤ 1 - θ ^ 2 / 2 ^ (2 * w + 2)`. -/
theorem claim_bounded_bias {d w : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2)
    (g : BitString w → Matrix (Fin d) (Fin d) ℂ)
    (hunit : ∀ x, g x ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hsep : ∀ a b, g a ≠ g b → UnitarySeparated θ d ((g a)ᴴ * g b))
    (hnc : ∃ a b : BitString w, g a ≠ g b) :
    ‖matrixExpect (uniformBits w) g‖ ≤ 1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) := by
  classical
  have hw : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (congrArg g (funext fun i => Fin.elim0 i))
  -- Rewrite `𝔼[g(U)] = 𝔼_{u,t}[𝔼_z[g(u ⊕ (t ∧ z))]]`.
  have hrew : matrixExpect (uniformBits w) g =
      ∑ u : BitString w, ∑ t : BitString w,
        (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) •
          matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z)) := by
    have hinner : ∀ t : BitString w,
        ∑ u : BitString w, ((uniformBits w) u).toReal •
          matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z)) =
        matrixExpect (uniformBits w) g := by
      intro t
      simp only [matrixExpect_eq_sum]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hshift : ∀ z : BitString w,
          ∑ u : BitString w, (((uniformBits w) u).toReal * ((uniformBits w) z).toReal) •
            g (restrictAssign u t z) =
          ((uniformBits w) z).toReal • ∑ y : BitString w, ((uniformBits w) y).toReal • g y := by
        intro z
        rw [Finset.smul_sum]
        let e : BitString w ≃ BitString w :=
          { toFun := fun u => restrictAssign u t z
            invFun := fun y => restrictAssign y t z
            left_inv := fun u => by funext i; simp [restrictAssign_apply]
            right_inv := fun y => by funext i; simp [restrictAssign_apply] }
        refine Fintype.sum_equiv e _ _ fun u => ?_
        have hu_eq : ((uniformBits w) u).toReal = ((uniformBits w) (e u)).toReal := by
          simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply]
        rw [hu_eq, smul_smul, mul_comm]; rfl
      simp_rw [hshift, ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
    symm
    rw [Finset.sum_comm]
    have hpull : ∀ t : BitString w,
        ∑ u : BitString w,
          (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) •
            matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z)) =
        ((uniformBits w) t).toReal •
          ∑ u : BitString w, ((uniformBits w) u).toReal •
            matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z)) := by
      intro t; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [smul_smul, mul_comm]
    simp_rw [hpull, hinner, ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
  -- Bound inner expectation: `≤ 1` always, and `≤ 1 - θ^2/8` on good `(u, t)`.
  have hnorm_le_one : ∀ u t : BitString w,
      ‖matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z))‖ ≤ 1 := by
    intro u t
    simp only [matrixExpect_eq_sum]
    calc ‖∑ z : BitString w, ((uniformBits w) z).toReal • g (restrictAssign u t z)‖
        ≤ ∑ z : BitString w, ‖((uniformBits w) z).toReal • g (restrictAssign u t z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ z : BitString w, ((uniformBits w) z).toReal := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          calc _ ≤ ((uniformBits w) z).toReal * 1 :=
                mul_le_mul_of_nonneg_left (opNorm_unitary_le_one (hunit _)) ENNReal.toReal_nonneg
            _ = _ := mul_one _
      _ = 1 := Cslib.Probability.PMF.sum_toReal _
  let isGood (u t : BitString w) : Prop :=
    (Finset.univ.filter fun i : Fin w => t i = true).card = 1 ∧
      ∃ x₁ x₂ : BitString w, g (restrictAssign u t x₁) ≠ g (restrictAssign u t x₂)
  have hnorm_good : ∀ u t : BitString w, isGood u t →
      ‖matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z))‖ ≤ 1 - θ ^ 2 / 8 := by
    intro u t ⟨hcard1, x₁, x₂, hne⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    have ht_eq : ∀ i : Fin w, t i = true ↔ i = j := fun i => by
      have : i ∈ Finset.univ.filter (fun i : Fin w => t i = true) ↔ i ∈ ({j} : Finset (Fin w)) := by
        rw [hj]
      simpa using this
    let a0 : BitString w := restrictAssign u t (fun _ => false)
    let a1 : BitString w := restrictAssign u t (fun _ => true)
    have hdep : ∀ z : BitString w,
        restrictAssign u t z = if z j then a1 else a0 := by
      intro z; funext i
      by_cases hij : i = j
      · subst hij; have hti : t i = true := (ht_eq i).mpr rfl
        cases hz : z i <;> simp [a0, a1, restrictAssign_apply, hti, hz]
      · have hti : t i = false := Bool.eq_false_iff.mpr fun h => hij ((ht_eq i).mp h)
        cases z j <;> simp [a0, a1, restrictAssign_apply, hti]
    have hM_ne : g a0 ≠ g a1 := by
      intro heq
      apply hne
      rw [hdep x₁, hdep x₂]
      cases x₁ j <;> cases x₂ j <;> simp [heq]
    -- Show `matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z))` equals
    -- `(1/2) • (g a0 + g a1)`.
    have havg : matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z)) =
        ((1 / 2 : ℝ) : ℂ) • (g a0 + g a1) := by
      simp only [matrixExpect_eq_sum]
      simp_rw [hdep]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : BitString w => z j = true)]
      have hcnt : ∀ b : Bool,
          (Finset.univ.filter fun z : BitString w => z j = b).card = 2 ^ (w - 1) := by
        intro b
        let e : {z : BitString w // z j = b} ≃ ({i : Fin w // i ≠ j} → Bool) :=
          { toFun := fun z i => z.1 i.1
            invFun := fun f => ⟨fun i => if h : i = j then b else f ⟨i, h⟩, by simp⟩
            left_inv := fun ⟨z, hz⟩ => Subtype.ext <| funext fun i => by
              by_cases h : i = j <;> simp [h, hz]
            right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
        have hc := Fintype.card_congr e
        have hneq : (Finset.univ.filter fun i : Fin w => ¬ i = j).card = w - 1 := by
          have : (Finset.univ.filter fun i : Fin w => ¬ i = j) = Finset.univ.erase j := by
            ext i; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin]
        simpa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, hneq] using hc
      have hsum_t : ∑ z ∈ Finset.univ.filter (fun z : BitString w => z j = true),
            ((uniformBits w) z).toReal • g (if z j = true then a1 else a0) =
          (1 / 2 : ℝ) • g a1 := by
        trans ∑ z ∈ Finset.univ.filter (fun z : BitString w => z j = true),
            (((2 : ℝ) ^ w)⁻¹) • g a1
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hzj : z j = true := (Finset.mem_filter.mp hz).2
          simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, hzj]
        · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcnt true]
          congr 1
          have hw_eq : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
            have : w = (w - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          push_cast; rw [hw_eq]
          have h2pos : (2 : ℝ) ^ (w - 1) ≠ 0 := by positivity
          field_simp [h2pos]
      have hsum_f : ∑ z ∈ Finset.univ.filter (fun z : BitString w => ¬ z j = true),
            ((uniformBits w) z).toReal • g (if z j = true then a1 else a0) =
          (1 / 2 : ℝ) • g a0 := by
        have hfilt_eq : Finset.univ.filter (fun z : BitString w => ¬ z j = true) =
            Finset.univ.filter (fun z : BitString w => z j = false) := by
          ext z; simp
        rw [hfilt_eq]
        trans ∑ z ∈ Finset.univ.filter (fun z : BitString w => z j = false),
            (((2 : ℝ) ^ w)⁻¹) • g a0
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hzj : z j = false := (Finset.mem_filter.mp hz).2
          simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, hzj]
        · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcnt false]
          congr 1
          have hw_eq : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
            have : w = (w - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          push_cast; rw [hw_eq]
          have h2pos : (2 : ℝ) ^ (w - 1) ≠ 0 := by positivity
          field_simp [h2pos]
      rw [hsum_t, hsum_f, add_comm, ← smul_add]
      rfl
    rw [havg]
    have hfac : ((1 / 2 : ℝ) : ℂ) • (g a0 + g a1) =
        g a0 * (((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1)) := by
      rw [Matrix.mul_smul, mul_add, mul_one, ← Matrix.mul_assoc]
      have hu0 : g a0 * (g a0)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp (hunit a0))
      rw [hu0, one_mul]
    rw [hfac]
    have hmul_le : ‖g a0 * (((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1))‖ ≤
        ‖g a0‖ * ‖((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1)‖ := Matrix.l2_opNorm_mul _ _
    have hnorm_ga0 : ‖g a0‖ ≤ 1 := opNorm_unitary_le_one (hunit a0)
    have havg_bound : ‖((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1)‖ ≤ 1 - θ ^ 2 / 8 := by
      have hsep_b := opNorm_one_add_unitarySeparated_div_two_le hθ0 hθhalf (hsep a0 a1 hM_ne)
      convert hsep_b using 2
      ext i j; simp
    calc ‖g a0 * (((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1))‖
        ≤ ‖g a0‖ * ‖((1 / 2 : ℝ) : ℂ) • (1 + (g a0)ᴴ * g a1)‖ := hmul_le
      _ ≤ 1 * (1 - θ ^ 2 / 8) :=
          mul_le_mul hnorm_ga0 havg_bound (norm_nonneg _) zero_le_one
      _ = 1 - θ ^ 2 / 8 := one_mul _
  -- Combine the good and non-good pairs via triangle inequality and `claim_restrict` (`p = 1/2`)!
  rw [hrew]
  let q_good : ℝ :=
    ∑ u : BitString w, ∑ t : BitString w,
      if isGood u t then ((uniformBits w) u).toReal * ((uniformBits w) t).toReal else 0
  have hq_ge : (1 / 2 : ℝ) * ((1 - 1 / 2) / 2) ^ (w - 1) ≤ q_good := by
    have hcr := claim_restrict hw hnc (p := 1 / 2) (by norm_num) (by norm_num)
    refine hcr.trans_eq ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    rw [bernoulliBits_half]
    dsimp only [isGood]
    split_ifs <;> rfl
  have hsum_one :
      ∑ u : BitString w, ∑ t : BitString w,
        ((uniformBits w) u).toReal * ((uniformBits w) t).toReal = 1 := by
    simp_rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one,
      Cslib.Probability.PMF.sum_toReal]
  have htri :
      ‖∑ u : BitString w, ∑ t : BitString w,
        (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) •
          matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z))‖ ≤
      1 - q_good * (θ ^ 2 / 8) := by
    calc _ ≤ ∑ u : BitString w, ∑ t : BitString w,
            (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) *
              ‖matrixExpect (uniformBits w) (fun z => g (restrictAssign u t z))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      _ ≤ ∑ u : BitString w, ∑ t : BitString w,
            (((uniformBits w) u).toReal * ((uniformBits w) t).toReal -
              if isGood u t then
                (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) * (θ ^ 2 / 8)
              else 0) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
          have hw_nn : 0 ≤ ((uniformBits w) u).toReal * ((uniformBits w) t).toReal :=
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          by_cases hg : isGood u t
          · simp only [hg, ↓reduceIte]
            have := mul_le_mul_of_nonneg_left (hnorm_good u t hg) hw_nn
            linarith
          · simp only [hg, ↓reduceIte, sub_zero]
            have := mul_le_mul_of_nonneg_left (hnorm_le_one u t) hw_nn
            linarith
      _ = (∑ u : BitString w, ∑ t : BitString w,
            ((uniformBits w) u).toReal * ((uniformBits w) t).toReal) -
          (∑ u : BitString w, ∑ t : BitString w,
            if isGood u t then
              (((uniformBits w) u).toReal * ((uniformBits w) t).toReal) * (θ ^ 2 / 8)
            else 0) := by
          simp_rw [Finset.sum_sub_distrib]
      _ = 1 - q_good * (θ ^ 2 / 8) := by
          rw [hsum_one]
          congr 1
          dsimp [q_good]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> ring
  refine htri.trans ?_
  have hpow_eq : (1 / 2 : ℝ) * ((1 - 1 / 2) / 2) ^ (w - 1) * (θ ^ 2 / 8) =
      θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) := by
    have hw2 : 2 * w + 2 = 2 * (w - 1) + 4 := by omega
    rw [hw2, pow_add, pow_mul]
    have h4 : ((1 - 1 / 2 : ℝ) / 2) ^ (w - 1) * ((2 : ℝ) ^ 2) ^ (w - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hne : ((2 : ℝ) ^ 2) ^ (w - 1) ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h4]
  have hmul_ge : (1 / 2 : ℝ) * ((1 - 1 / 2) / 2) ^ (w - 1) * (θ ^ 2 / 8) ≤
      q_good * (θ ^ 2 / 8) := mul_le_mul_of_nonneg_right hq_ge (by positivity)
  linarith

/-- **Claim `claim:long-prod-small-bias`** (product-decay form, Section 6.2.1):
For a `θ`-mixing group `G` (`0 ≤ θ ≤ 1 / 2`), any irrep `c`, and any `(ℓ, w, q)`-block product
`B` over `G`, if `NC` is the set of blocks `i : Fin ℓ` on which `irrepMatrix c.model ∘ B.blockFn i`
is non-constant, then
`‖𝔼_{x ~ U_n}[ρ(B.eval x)]‖_op ≤ (1 - θ ^ 2 / 2 ^ (2 * w + 2)) ^ NC.card`. -/
theorem claim_long_prod_small_bias {G : Type*} [Group G] [Finite G]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hG : IsThetaMixing θ G)
    {n ℓ w q : ℕ} (B : BlockProduct n ℓ w q G)
    (c : @TauCeti.IrrepClass ℂ G _ _ ⊥) :
    let NC : Finset (Fin ℓ) := @Finset.filter _ (fun i : Fin ℓ =>
      ∃ a b : B.blocks i → Bool,
        @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i a) ≠
          @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i b))
      (Classical.decPred _) Finset.univ
    ‖matrixExpect (uniformBits n)
        (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x))‖ ≤
      (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : TopologicalSpace G := ⊥
  intro NC
  -- Partition `uniformBits n` by conditioning on `B.spill.restrict x = a0`.
  -- For fixed `a0`, the blocks `B.blocks i` are pairwise disjoint and disjoint from `B.spill`,
  -- so the expectation factors as a product of block expectations!
  let M_i (i : Fin ℓ) : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
    ∑ u : B.blocks i → Bool, ((PMF.uniformOfFintype (B.blocks i → Bool)) u).toReal •
      irrepMatrix c.model (B.blockFn i u)
  have hM_le_one : ∀ i : Fin ℓ, ‖M_i i‖ ≤ 1 := fun i => by
    calc ‖M_i i‖ ≤ ∑ u : B.blocks i → Bool,
            ((PMF.uniformOfFintype (B.blocks i → Bool)) u).toReal *
              ‖irrepMatrix c.model (B.blockFn i u)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ u : B.blocks i → Bool, ((PMF.uniformOfFintype (B.blocks i → Bool)) u).toReal :=
          Finset.sum_le_sum fun u _ => by
            calc _ ≤ ((PMF.uniformOfFintype (B.blocks i → Bool)) u).toReal * 1 :=
                  mul_le_mul_of_nonneg_left (opNorm_irrepMatrix_le_one c.model _)
                    ENNReal.toReal_nonneg
              _ = _ := mul_one _
      _ = 1 := Cslib.Probability.PMF.sum_toReal _
  have hM_nc : ∀ i ∈ NC, ‖M_i i‖ ≤ 1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) := by
    intro i hi
    have hnc_i : ∃ a b : B.blocks i → Bool,
        irrepMatrix c.model (B.blockFn i a) ≠ irrepMatrix c.model (B.blockFn i b) :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi |>.2
    let k_i : ℕ := (B.blocks i).card
    have hk_le : k_i ≤ w := B.card_blocks i
    let e_i : BitString k_i ≃ (B.blocks i → Bool) :=
      Equiv.arrowCongr
        (Fintype.equivFinOfCardEq (Fintype.card_coe (B.blocks i))).symm (Equiv.refl Bool)
    let g_i : BitString k_i → Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
      fun x => irrepMatrix c.model (B.blockFn i (e_i x))
    have hM_eq : M_i i = matrixExpect (uniformBits k_i) g_i := by
      dsimp [M_i, matrixExpect_eq_sum, g_i]
      symm
      refine Fintype.sum_equiv e_i _ _ fun x => ?_
      have hcard : Fintype.card (BitString k_i) = Fintype.card (B.blocks i → Bool) :=
        Fintype.card_congr e_i
      simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, hcard]
    rw [hM_eq]
    have hbb := claim_bounded_bias hθ0 hθhalf g_i
      (fun x => irrepMatrix_mem_unitaryGroup c.model _)
      (fun a b hab => by
        have hrew : (g_i a)ᴴ * g_i b =
            irrepMatrix c.model ((B.blockFn i (e_i a))⁻¹ * B.blockFn i (e_i b)) := by
          rw [map_mul]
          congr 1
          have hprod : g_i a * irrepMatrix c.model (B.blockFn i (e_i a))⁻¹ = 1 := by
            dsimp [g_i]; rw [← map_mul, mul_inv_cancel, map_one]
          have hu : (g_i a)ᴴ * g_i a = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp (irrepMatrix_mem_unitaryGroup c.model _)
          calc (g_i a)ᴴ = (g_i a)ᴴ * 1 := (mul_one _).symm
            _ = (g_i a)ᴴ * (g_i a * irrepMatrix c.model (B.blockFn i (e_i a))⁻¹) := by rw [hprod]
            _ = ((g_i a)ᴴ * g_i a) * irrepMatrix c.model (B.blockFn i (e_i a))⁻¹ := by
                rw [Matrix.mul_assoc]
            _ = irrepMatrix c.model (B.blockFn i (e_i a))⁻¹ := by rw [hu, one_mul]
        rw [hrew]
        refine hG c _ ?_
        intro h1
        apply hab
        have h2 : (g_i a)ᴴ * g_i b = 1 := hrew.trans h1
        have hu : g_i a * (g_i a)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (irrepMatrix_mem_unitaryGroup c.model _)
        have hmul := congrArg (g_i a * ·) h2
        rw [← Matrix.mul_assoc, hu, one_mul, mul_one] at hmul
        exact hmul.symm)
      (by
        obtain ⟨a, b, hab⟩ := hnc_i
        exact ⟨e_i.symm a, e_i.symm b, by simpa [g_i] using hab⟩)
    refine hbb.trans ?_
    have hpow : (2 : ℝ) ^ (2 * k_i + 2) ≤ (2 : ℝ) ^ (2 * w + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) ≤ θ ^ 2 / (2 : ℝ) ^ (2 * k_i + 2) :=
      div_le_div_of_nonneg_left (sq_nonneg θ) (by positivity) hpow
    linarith
  -- Decompose `Fin n` into `B.spill`, `B.blocks i` (`i : Fin ℓ`), and unused bits `Rest`.
  let Rest : Finset (Fin n) := Finset.univ \ (B.spill ∪ Finset.univ.biUnion B.blocks)
  let Dom := (B.spill → Bool) × (∀ i : Fin ℓ, B.blocks i → Bool) × (Rest → Bool)
  let splitX (x : BitString n) : Dom :=
    (B.spill.restrict x, fun i => (B.blocks i).restrict x, Rest.restrict x)
  have hsplit_bij : Function.Bijective splitX := by
    constructor
    · intro x₁ x₂ heq
      funext j
      by_cases hsp : j ∈ B.spill
      · exact congrFun (congrArg Prod.fst heq) ⟨j, hsp⟩
      · by_cases hbl : ∃ i : Fin ℓ, j ∈ B.blocks i
        · obtain ⟨i, hi⟩ := hbl
          exact congrFun (congrFun (congrArg (fun p => p.2.1) heq) i) ⟨j, hi⟩
        · push Not at hbl
          have hmem : j ∈ Rest := by
            simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_biUnion, not_or, not_exists]
            exact ⟨hsp, hbl⟩
          exact congrFun (congrArg (fun p => p.2.2) heq) ⟨j, hmem⟩
    · rintro ⟨a0, bs, r⟩
      refine ⟨fun j =>
        if hsp : j ∈ B.spill then a0 ⟨j, hsp⟩
        else if hbl : ∃ i : Fin ℓ, j ∈ B.blocks i then bs hbl.choose ⟨j, hbl.choose_spec⟩
        else r ⟨j, by
          simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_biUnion, not_or, not_exists]
          exact ⟨hsp, fun i hi => hbl ⟨i, hi⟩⟩⟩, ?_⟩
      refine Prod.ext (funext fun ⟨j, hj⟩ => by simp [splitX, Finset.restrict, hj])
        (Prod.ext (funext fun i => funext fun ⟨j, hj⟩ => ?_)
          (funext fun ⟨j, hj⟩ => ?_))
      · have hnotsp : j ∉ B.spill := Finset.disjoint_right.mp (B.disjoint_spill i) hj
        have hex : ∃ i' : Fin ℓ, j ∈ B.blocks i' := ⟨i, hj⟩
        have hch : hex.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (B.pairwise_disjoint hne) hex.choose_spec hj
        simp only [splitX, Finset.restrict, hnotsp, hex, ↓reduceDIte]
        cases hch; rfl
      · have hj' := Finset.mem_sdiff.mp hj
        have hnotsp : j ∉ B.spill := fun h => hj'.2 (Finset.mem_union_left _ h)
        have hnotbl : ¬ ∃ i : Fin ℓ, j ∈ B.blocks i := fun ⟨i, hi⟩ =>
          hj'.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))
        simp [splitX, Finset.restrict, hnotsp, hnotbl]
  let eDom : BitString n ≃ Dom := Equiv.ofBijective splitX hsplit_bij
  -- Reindex `matrixExpect (uniformBits n)` over `Dom`, factor out the product over `i : Fin ℓ`!
  have hfact : matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (B.eval x)) =
      ∑ a0 : B.spill → Bool, ((PMF.uniformOfFintype (B.spill → Bool)) a0).toReal •
        (irrepMatrix c.model (B.spillPrefix a0) *
          ((List.finRange ℓ).map fun i =>
            M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod) := by
    simp only [matrixExpect_eq_sum]
    have hcard_dom : Fintype.card (BitString n) =
        Fintype.card (B.spill → Bool) *
          (∏ i : Fin ℓ, Fintype.card (B.blocks i → Bool)) * Fintype.card (Rest → Bool) := by
      have hc := Fintype.card_congr eDom
      dsimp only [Dom] at hc
      rw [Fintype.card_prod, Fintype.card_prod] at hc
      have hpi : Fintype.card (∀ i : Fin ℓ, B.blocks i → Bool) =
          ∏ i : Fin ℓ, Fintype.card (B.blocks i → Bool) := Fintype.card_pi
      rw [hpi, ← mul_assoc] at hc
      exact hc
    rw [← Fintype.sum_equiv eDom.symm _ _ fun _ => rfl]
    simp only [Dom, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    -- For fixed `a0`, every `r : Rest → Bool` gives the same `B.eval`.
    have heval_dom : ∀ bs r,
        irrepMatrix c.model (B.eval (eDom.symm (a0, bs, r))) =
        irrepMatrix c.model (B.spillPrefix a0) *
          ((List.finRange ℓ).map fun i =>
            irrepMatrix c.model (B.blockFn i (bs i)) *
              irrepMatrix c.model (B.spillAfter i a0)).prod := by
      intro bs r
      have hsp_eq : B.spill.restrict (eDom.symm (a0, bs, r)) = a0 :=
        congrArg Prod.fst (eDom.apply_symm_apply (a0, bs, r))
      have hbl_eq : ∀ i, (B.blocks i).restrict (eDom.symm (a0, bs, r)) = bs i := fun i =>
        congrFun (congrArg (fun p => p.2.1) (eDom.apply_symm_apply (a0, bs, r))) i
      simp only [BlockProduct.eval_eq_prod]
      rw [hsp_eq, map_mul, map_list_prod, List.map_map]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, hbl_eq i, map_mul]
    have hsum_r : ∀ bs : ∀ i : Fin ℓ, B.blocks i → Bool,
        ∑ r : Rest → Bool, ((uniformBits n) (eDom.symm (a0, bs, r))).toReal •
          irrepMatrix c.model (B.eval (eDom.symm (a0, bs, r))) =
        (((PMF.uniformOfFintype (B.spill → Bool)) a0).toReal *
          ∏ i : Fin ℓ, ((PMF.uniformOfFintype (B.blocks i → Bool)) (bs i)).toReal) •
          (irrepMatrix c.model (B.spillPrefix a0) *
            ((List.finRange ℓ).map fun i =>
              irrepMatrix c.model (B.blockFn i (bs i)) *
                irrepMatrix c.model (B.spillAfter i a0)).prod) := by
      intro bs
      simp_rw [heval_dom bs, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
        Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_dom]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Finset.prod_inv_distrib, Nat.cast_mul, Nat.cast_prod]
      have hR_ne : (Fintype.card (Rest → Bool) : ℝ) ≠ 0 := by positivity
      field_simp [hR_ne]
    simp_rw [hsum_r, ← smul_smul, ← Finset.smul_sum]
    congr 1
    simp_rw [← Matrix.mul_smul, ← Finset.mul_sum]
    congr 1
    -- Factor expectation of ordered product of independent blocks.
    have hprod_factor :
        ∀ (L : List (Fin ℓ)) (hnd : L.Nodup),
          ∑ bs : ∀ i : Fin ℓ, B.blocks i → Bool,
            (∏ i : Fin ℓ, ((PMF.uniformOfFintype (B.blocks i → Bool)) (bs i)).toReal) •
              (L.map fun i => irrepMatrix c.model (B.blockFn i (bs i)) *
                irrepMatrix c.model (B.spillAfter i a0)).prod =
          (L.map fun i => M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod := by
      intro L
      induction L with
      | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, ← Finset.sum_smul]
        have htot : ∑ bs : ∀ i : Fin ℓ, B.blocks i → Bool,
            ∏ i : Fin ℓ, ((PMF.uniformOfFintype (B.blocks i → Bool)) (bs i)).toReal = 1 := by
          have hps := Fintype.prod_sum (fun (i : Fin ℓ) (u : B.blocks i → Bool) =>
            ((PMF.uniformOfFintype (B.blocks i → Bool)) u).toReal)
          rw [← hps]
          exact Finset.prod_eq_one fun i _ => Cslib.Probability.PMF.sum_toReal _
        rw [htot, one_smul]
      | cons hd tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hnotmem, hnd_tl⟩
        simp only [List.map_cons, List.prod_cons]
        let eSplit : (∀ i : Fin ℓ, B.blocks i → Bool) ≃
            (B.blocks hd → Bool) × (∀ i : {i : Fin ℓ // i ≠ hd}, B.blocks i.1 → Bool) :=
          { toFun := fun bs => (bs hd, fun i => bs i.1)
            invFun := fun ⟨u, rest⟩ i => if h : i = hd then h ▸ u else rest ⟨i, h⟩
            left_inv := fun bs => funext fun i => (by
              by_cases h : i = hd
              · subst h; simp
              · simp [h])
            right_inv := fun ⟨u, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
        have hprod_eq : ∀ (u : B.blocks hd → Bool)
            (rest : ∀ i : {i : Fin ℓ // i ≠ hd}, B.blocks i.1 → Bool),
            (∏ i : Fin ℓ,
              ((PMF.uniformOfFintype (B.blocks i → Bool)) (eSplit.symm (u, rest) i)).toReal) =
            ((PMF.uniformOfFintype (B.blocks hd → Bool)) u).toReal *
              ∏ i : {i : Fin ℓ // i ≠ hd},
                ((PMF.uniformOfFintype (B.blocks i.1 → Bool)) (rest i)).toReal := by
          intro u rest
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hd)]
          congr 1
          · simp [eSplit]
          · rw [Finset.prod_subtype (Finset.univ.erase hd) (p := fun i => i ≠ hd)
              (fun i => by simp)]
            exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [eSplit, hi]
        rw [← Fintype.sum_equiv eSplit.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
        have hsplit_term : ∀ u rest,
            (∏ i : Fin ℓ,
              ((PMF.uniformOfFintype (B.blocks i → Bool)) (eSplit.symm (u, rest) i)).toReal) •
              ((irrepMatrix c.model (B.blockFn hd (eSplit.symm (u, rest) hd)) *
                irrepMatrix c.model (B.spillAfter hd a0)) *
               (tl.map fun i => irrepMatrix c.model (B.blockFn i (eSplit.symm (u, rest) i)) *
                irrepMatrix c.model (B.spillAfter i a0)).prod) =
            (((PMF.uniformOfFintype (B.blocks hd → Bool)) u).toReal •
              (irrepMatrix c.model (B.blockFn hd u) * irrepMatrix c.model (B.spillAfter hd a0))) *
            ((∏ i : {i : Fin ℓ // i ≠ hd},
                ((PMF.uniformOfFintype (B.blocks i.1 → Bool)) (rest i)).toReal) •
              (tl.map fun i =>
                irrepMatrix c.model (B.blockFn i (if h : i = hd then h ▸ u else rest ⟨i, h⟩)) *
                irrepMatrix c.model (B.spillAfter i a0)).prod) := by
          intro u rest
          have hhd : eSplit.symm (u, rest) hd = u := by simp [eSplit]
          rw [hprod_eq u rest, hhd, smul_mul_smul_comm]
          rfl
        simp_rw [hsplit_term]
        have htl_indep : ∀ (u : B.blocks hd → Bool)
            (rest : ∀ i : {i : Fin ℓ // i ≠ hd}, B.blocks i.1 → Bool),
            (tl.map fun i =>
              irrepMatrix c.model (B.blockFn i (if h : i = hd then h ▸ u else rest ⟨i, h⟩)) *
              irrepMatrix c.model (B.spillAfter i a0)) =
            (tl.map fun i =>
              irrepMatrix c.model
                (B.blockFn i (if h : i = hd then h ▸ (fun _ => false) else rest ⟨i, h⟩)) *
              irrepMatrix c.model (B.spillAfter i a0)) := by
          intro u rest
          refine List.map_congr_left fun i hi => ?_
          have hne : i ≠ hd := fun h => hnotmem (h ▸ hi)
          simp [hne]
        simp_rw [htl_indep, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        · dsimp [M_i]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by rw [Matrix.smul_mul]
        · rw [← ih hnd_tl, ← Fintype.sum_equiv eSplit.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
          have hfactor_u : ∀ u rest,
              (∏ i : Fin ℓ,
                ((PMF.uniformOfFintype (B.blocks i → Bool)) (eSplit.symm (u, rest) i)).toReal) •
                (tl.map fun i => irrepMatrix c.model (B.blockFn i (eSplit.symm (u, rest) i)) *
                  irrepMatrix c.model (B.spillAfter i a0)).prod =
              ((PMF.uniformOfFintype (B.blocks hd → Bool)) u).toReal •
                ((∏ i : {i : Fin ℓ // i ≠ hd},
                    ((PMF.uniformOfFintype (B.blocks i.1 → Bool)) (rest i)).toReal) •
                  (tl.map fun i =>
                    irrepMatrix c.model
                      (B.blockFn i (if h : i = hd then h ▸ (fun _ => false) else rest ⟨i, h⟩)) *
                    irrepMatrix c.model (B.spillAfter i a0)).prod) := by
            intro u rest
            rw [hprod_eq u rest, ← smul_smul]
            congr 2; congr 1
            refine List.map_congr_left fun i hi => ?_
            have hne : i ≠ hd := fun h => hnotmem (h ▸ hi)
            simp [eSplit, hne]
          simp_rw [hfactor_u, ← Finset.smul_sum, ← Finset.sum_smul,
            Cslib.Probability.PMF.sum_toReal, one_smul]
    exact hprod_factor (List.finRange ℓ) (List.nodup_finRange ℓ)
  rw [hfact]
  -- Bound the norm of each `a0` term by `(1 - θ^2 / 2^(2w+2)) ^ NC.card`!
  have ha0_bound : ∀ a0 : B.spill → Bool,
      ‖irrepMatrix c.model (B.spillPrefix a0) *
        ((List.finRange ℓ).map fun i => M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod‖ ≤
      (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
    intro a0
    have hlist_norm : ∀ L : List (Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ),
        ‖L.prod‖ ≤ (L.map fun A => ‖A‖).prod := fun L => by
      induction L with
      | nil => simp [Matrix.l2_opNorm_one_le]
      | cons A t ih =>
        simp only [List.prod_cons, List.map_cons]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    have hmul_sp :
        ‖irrepMatrix c.model (B.spillPrefix a0) *
          ((List.finRange ℓ).map fun i => M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod‖ ≤
        ∏ i : Fin ℓ, ‖M_i i‖ := by
      calc _ ≤ ‖irrepMatrix c.model (B.spillPrefix a0)‖ *
              ‖((List.finRange ℓ).map fun i =>
                M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * (((List.finRange ℓ).map fun i =>
              M_i i * irrepMatrix c.model (B.spillAfter i a0)).map fun A => ‖A‖).prod :=
            mul_le_mul (opNorm_irrepMatrix_le_one c.model _)
              (hlist_norm _) (norm_nonneg _) zero_le_one
        _ = ((List.finRange ℓ).map fun i =>
              ‖M_i i * irrepMatrix c.model (B.spillAfter i a0)‖).prod := by
            rw [one_mul, List.map_map]; rfl
        _ = ∏ i : Fin ℓ, ‖M_i i * irrepMatrix c.model (B.spillAfter i a0)‖ := by
            rw [← List.prod_toFinset _ (List.nodup_finRange ℓ), List.toFinset_finRange]
        _ ≤ ∏ i : Fin ℓ, ‖M_i i‖ := by
            gcongr with i _
            calc ‖M_i i * irrepMatrix c.model (B.spillAfter i a0)‖
                ≤ ‖M_i i‖ * ‖irrepMatrix c.model (B.spillAfter i a0)‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ ‖M_i i‖ * 1 :=
                mul_le_mul_of_nonneg_left (opNorm_irrepMatrix_le_one c.model _) (norm_nonneg _)
              _ = ‖M_i i‖ := mul_one _
    refine hmul_sp.trans ?_
    have hsplit_prod : (∏ i : Fin ℓ, ‖M_i i‖) =
        (∏ i ∈ NC, ‖M_i i‖) * (∏ i ∈ Finset.univ \ NC, ‖M_i i‖) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ NC)]
    rw [hsplit_prod]
    have h1 : ∏ i ∈ NC, ‖M_i i‖ ≤ (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
      calc ∏ i ∈ NC, ‖M_i i‖ ≤ ∏ _i ∈ NC, (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) := by
            gcongr with i hi; exact hM_nc i hi
        _ = (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := Finset.prod_const _
    have h2 : ∏ i ∈ Finset.univ \ NC, ‖M_i i‖ ≤ 1 := by
      calc ∏ i ∈ Finset.univ \ NC, ‖M_i i‖ ≤ ∏ _i ∈ Finset.univ \ NC, (1 : ℝ) := by
            gcongr with i _; exact hM_le_one i
        _ = 1 := Finset.prod_const_one
    have hnn_rhs : 0 ≤ (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
      refine pow_nonneg ?_ _
      have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * w + 2) := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * w + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hth : θ ^ 2 ≤ 1 / 4 := by nlinarith
      have hdiv : θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    calc (∏ i ∈ NC, ‖M_i i‖) * (∏ i ∈ Finset.univ \ NC, ‖M_i i‖)
        ≤ (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card * 1 :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hnn_rhs
      _ = _ := mul_one _
  calc ‖∑ a0 : B.spill → Bool, ((PMF.uniformOfFintype (B.spill → Bool)) a0).toReal •
          (irrepMatrix c.model (B.spillPrefix a0) *
            ((List.finRange ℓ).map fun i => M_i i * irrepMatrix c.model (B.spillAfter i a0)).prod)‖
      ≤ ∑ a0 : B.spill → Bool, ((PMF.uniformOfFintype (B.spill → Bool)) a0).toReal *
          (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (ha0_bound a0) ENNReal.toReal_nonneg
    _ = (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ NC.card := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Repaired Claim `claim:long-prod-small-bias`** (threshold form with `θ⁻¹ ^ 2`):
If `0 < θ ≤ 1 / 2`, `0 < ε`, and the number `NC.card` of non-constant blocks satisfies
`(NC.card : ℝ) ≥ (2 : ℝ) ^ (2 * w + 2) * θ⁻¹ ^ 2 * Real.log (1 / ε)`, then
`‖𝔼_{x ~ U_n}[ρ(B.eval x)]‖_op ≤ ε`. -/
theorem claim_long_prod_small_bias_eps {G : Type*} [Group G] [Finite G]
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hε : 0 < ε) (hG : IsThetaMixing θ G)
    {n ℓ w q : ℕ} (B : BlockProduct n ℓ w q G)
    (c : @TauCeti.IrrepClass ℂ G _ _ ⊥)
    (hlong : (2 : ℝ) ^ (2 * w + 2) * θ⁻¹ ^ 2 * Real.log (1 / ε) ≤
      ((@Finset.filter _ (fun i : Fin ℓ =>
        ∃ a b : B.blocks i → Bool,
          @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i a) ≠
            @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.blockFn i b))
        (Classical.decPred _) Finset.univ).card : ℝ)) :
    ‖matrixExpect (uniformBits n)
        (fun x => @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) (B.eval x))‖ ≤
      ε := by
  classical
  let : TopologicalSpace G := ⊥
  refine (claim_long_prod_small_bias hθ0.le hθhalf hG B c).trans ?_
  set k := (@Finset.filter _ (fun i : Fin ℓ =>
    ∃ a b : B.blocks i → Bool,
      irrepMatrix c.model (B.blockFn i a) ≠ irrepMatrix c.model (B.blockFn i b))
    (Classical.decPred _) Finset.univ).card
  have h1 : 1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) ≤ Real.exp (-(θ ^ 2 / (2 : ℝ) ^ (2 * w + 2))) := by
    linarith [Real.add_one_le_exp (-(θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)))]
  have hnn : 0 ≤ 1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) := by
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * w + 2) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * w + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hth : θ ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiv : θ ^ 2 / (2 : ℝ) ^ (2 * w + 2) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  calc (1 - θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) ^ k
      ≤ (Real.exp (-(θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)))) ^ k := pow_le_pow_left₀ hnn h1 k
    _ = Real.exp (-(k : ℝ) * (θ ^ 2 / (2 : ℝ) ^ (2 * w + 2))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log ε) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
        rw [hlog] at hlong
        have hmul := mul_le_mul_of_nonneg_right hlong
          (by positivity : 0 ≤ θ ^ 2 / (2 : ℝ) ^ (2 * w + 2))
        have hcancel : (2 : ℝ) ^ (2 * w + 2) * θ⁻¹ ^ 2 * (-Real.log ε) *
            (θ ^ 2 / (2 : ℝ) ^ (2 * w + 2)) = -Real.log ε := by
          have h2ne : (2 : ℝ) ^ (2 * w + 2) ≠ 0 := by positivity
          have hθne : θ ≠ 0 := hθ0.ne'
          field_simp [h2ne, hθne]
        linarith
    _ = ε := Real.exp_log hε

/-! ### Restricting a block product while folding chosen blocks into the spill -/

/-- Given a block product `B : BlockProduct n ℓ w q G`, a restriction `(d, t : BitString n)`, and
a subset `keep : Finset (Fin ℓ)` of blocks to retain as blocks (folding all blocks outside `keep`
into the spill), construct the restricted `BlockProduct n keep.card w' q' G` whenever the retained
free blocks have size `≤ w'` and the new spill has size `≤ q'`. -/
noncomputable def BlockProduct.restrictWithSpill {n ℓ w q w' q' : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (d t : BitString n) (keep : Finset (Fin ℓ))
    (hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ w')
    (hspill_q : (((B.spill.filter fun j => t j = true) ∪
      (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤ q') :
    BlockProduct n keep.card w' q' G := by
  classical
  let free (S : Finset (Fin n)) : Finset (Fin n) := S.filter fun j => t j = true
  let spill' : Finset (Fin n) :=
    free B.spill ∪ (Finset.univ \ keep).biUnion fun i => free (B.blocks i)
  let keepList : List (Fin ℓ) := (List.finRange ℓ).filter (· ∈ keep)
  have hkeepList_len : keepList.length = keep.card := by
    have hnd : keepList.Nodup := (List.nodup_finRange ℓ).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i; simp [keepList]
  let idxOf (r : Fin keep.card) : Fin ℓ := keepList[r.1]'(by omega)
  have hidx_mem : ∀ r : Fin keep.card, idxOf r ∈ keep := fun r => by
    have hmem : keepList[r.1]'(by omega) ∈ keepList := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hidx_strict : StrictMono idxOf := by
    intro r₁ r₂ hlt
    have hsorted : keepList.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange ℓ).filter _
    exact List.pairwise_iff_getElem.mp hsorted r₁.1 r₂.1 (by omega) (by omega) hlt
  -- Helper: evaluate a block `i ∉ keep` from `spill'` assignment `a`.
  let evalBadBlock (i : Fin ℓ) (hi : i ∉ keep) (a : spill' → Bool) : G :=
    B.blockFn i fun ⟨j, hj⟩ =>
      if htj : t j = true then
        xor (d j) (a ⟨j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩,
            Finset.mem_filter.mpr ⟨hj, htj⟩⟩)⟩)
      else d j
  let evalSpillRestr (a : spill' → Bool) : B.spill → Bool := fun ⟨j, hj⟩ =>
    if htj : t j = true then
      xor (d j) (a ⟨j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, htj⟩)⟩)
    else d j
  -- Product of all non-`keep` blocks + spill factors lying in an index interval.
  let badSeg (P : Fin ℓ → Prop) [DecidablePred P] (a : spill' → Bool) : G :=
    (((List.finRange ℓ).filter (fun i => decide (P i))).map fun i =>
      (if hi : i ∈ keep then 1 else evalBadBlock i hi a) *
        B.spillAfter i (evalSpillRestr a)).prod
  refine
    { spill := spill'
      blocks := fun r => free (B.blocks (idxOf r))
      card_spill := hspill_q
      card_blocks := fun r => hkeep_w (idxOf r) (hidx_mem r)
      disjoint_spill := fun r => by
        rw [Finset.disjoint_left]
        intro j hj_sp hj_bl
        have hj_in_r : j ∈ B.blocks (idxOf r) := (Finset.mem_filter.mp hj_bl).1
        rcases Finset.mem_union.mp hj_sp with hj_s | hj_u
        · exact Finset.disjoint_left.mp (B.disjoint_spill (idxOf r))
            (Finset.mem_filter.mp hj_s).1 hj_in_r
        · rcases Finset.mem_biUnion.mp hj_u with ⟨i, hi_sdiff, hj_i⟩
          have hne : i ≠ idxOf r := fun h => (Finset.mem_sdiff.mp hi_sdiff).2 (h ▸ hidx_mem r)
          exact Finset.disjoint_left.mp (B.pairwise_disjoint hne)
            (Finset.mem_filter.mp hj_i).1 hj_in_r
      pairwise_disjoint := fun r₁ r₂ hne => by
        have hne' : idxOf r₁ ≠ idxOf r₂ := fun h => hne (hidx_strict.injective h)
        exact (B.pairwise_disjoint hne').mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      spillPrefix := fun a =>
        B.spillPrefix (evalSpillRestr a) *
          badSeg (fun i => ∀ r : Fin keep.card, i < idxOf r) a
      blockFn := fun r u =>
        B.blockFn (idxOf r) fun ⟨j, hj⟩ =>
          if htj : t j = true then
            xor (d j) (u ⟨j, Finset.mem_filter.mpr ⟨hj, htj⟩⟩)
          else d j
      spillAfter := fun r a =>
        B.spillAfter (idxOf r) (evalSpillRestr a) *
          badSeg (fun i => idxOf r < i ∧
            ∀ hr : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr⟩) a }

private lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have : b ∈ ([] : List α) := (hmem b).mpr (by simp)
      simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List α) := (hmem a).mp (by simp)
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (by simp)) with rfl | ha2
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with rfl | hb1
          · rfl
          · exact absurd (h₂.1 a ha2) (not_lt.mpr (le_of_lt (h₁.1 b hb1)))
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := (ne_of_lt (h₁.1 x hx)).symm
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
        · exact absurd rfl hne
        · exact hx2
      · intro hx
        have hne : x ≠ a := (ne_of_lt (h₂.1 x hx)).symm
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
        · exact absurd rfl hne
        · exact hx1

/-- Evaluation of `B.restrictWithSpill d t keep` on `x` equals `B.eval (restrictAssign d t x)`. -/
theorem BlockProduct.eval_restrictWithSpill {n ℓ w q w' q' : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (d t : BitString n) (keep : Finset (Fin ℓ))
    (hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ w')
    (hspill_q : (((B.spill.filter fun j => t j = true) ∪
      (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤ q')
    (x : BitString n) :
    (B.restrictWithSpill d t keep hkeep_w hspill_q).eval x =
      B.eval (restrictAssign d t x) := by
  classical
  let keepList : List (Fin ℓ) := (List.finRange ℓ).filter (· ∈ keep)
  have hkeepList_len : keepList.length = keep.card := by
    have hnd : keepList.Nodup := (List.nodup_finRange ℓ).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp [keepList]
  let idxOf (r : Fin keep.card) : Fin ℓ := keepList[r.1]'(by omega)
  have hidx_mem : ∀ r : Fin keep.card, idxOf r ∈ keep := fun r => by
    have hmem : keepList[r.1]'(by omega) ∈ keepList := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hidx_strict : StrictMono idxOf := by
    intro r₁ r₂ hlt
    have hsorted : keepList.Pairwise (· < ·) := (List.pairwise_lt_finRange ℓ).filter _
    exact List.pairwise_iff_getElem.mp hsorted r₁.1 r₂.1 (by omega) (by omega) hlt
  have hidx_surj : ∀ i ∈ keep, ∃ r : Fin keep.card, idxOf r = i := by
    intro i hi
    have hmem : i ∈ keepList := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, by omega⟩, hget⟩
  let segBefore : List (Fin ℓ) :=
    (List.finRange ℓ).filter fun i => decide (∀ r : Fin keep.card, i < idxOf r)
  let segAfter (r : Fin keep.card) : List (Fin ℓ) :=
    (List.finRange ℓ).filter fun i =>
      decide (idxOf r < i ∧ ∀ hr : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr⟩)
  let rhsList : List (Fin ℓ) :=
    segBefore ++ ((List.finRange keep.card).map fun r => idxOf r :: segAfter r).flatten
  have hmem_segBefore : ∀ i, i ∈ segBefore ↔ ∀ r : Fin keep.card, i < idxOf r := by
    intro i; simp [segBefore]
  have hmem_segAfter : ∀ r i, i ∈ segAfter r ↔
      (idxOf r < i ∧ ∀ hr : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr⟩) := by
    intro r i; simp [segAfter]
  have hsegBefore_pw : segBefore.Pairwise (· < ·) := (List.pairwise_lt_finRange ℓ).filter _
  have hsegAfter_pw : ∀ r, (segAfter r).Pairwise (· < ·) := fun r =>
    (List.pairwise_lt_finRange ℓ).filter _
  have hblock_pw : ∀ r, (idxOf r :: segAfter r).Pairwise (· < ·) := fun r =>
    List.pairwise_cons.mpr ⟨fun i hi => ((hmem_segAfter r i).mp hi).1, hsegAfter_pw r⟩
  have hflat_pw :
      (((List.finRange keep.card).map
        fun r => idxOf r :: segAfter r).flatten).Pairwise (· < ·) := by
    rw [List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
      exact hblock_pw r
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange keep.card).imp_of_mem fun {r₁ r₂} _ _ hlt => ?_
      intro a ha b hb
      have ha_lt : a < idxOf r₂ := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hidx_strict hlt
        · have hsucc : r₁.1 + 1 < keep.card := by omega
          have h1 : a < idxOf ⟨r₁.1 + 1, hsucc⟩ := ((hmem_segAfter r₁ a).mp ha').2 hsucc
          have h2 : idxOf ⟨r₁.1 + 1, hsucc⟩ ≤ idxOf r₂ := by
            by_cases heq : r₁.1 + 1 = r₂.1
            · have : (⟨r₁.1 + 1, hsucc⟩ : Fin keep.card) = r₂ := Fin.ext heq
              rw [this]
            · exact le_of_lt (hidx_strict (show (⟨r₁.1 + 1, hsucc⟩ : Fin keep.card) < r₂ by
                exact Fin.mk_lt_mk.mpr (by omega)))
          exact lt_of_lt_of_le h1 h2
      have hb_ge : idxOf r₂ ≤ b := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_refl _
        · exact le_of_lt ((hmem_segAfter r₂ b).mp hb').1
      exact lt_of_lt_of_le ha_lt hb_ge
  have hrhs_pw : rhsList.Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hsegBefore_pw, hflat_pw, fun a ha b hb => ?_⟩
    have ha_lt : ∀ r : Fin keep.card, a < idxOf r := (hmem_segBefore a).mp ha
    rcases List.mem_flatten.mp hb with ⟨l, hl, hbl⟩
    rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
    rcases List.mem_cons.mp hbl with rfl | hb'
    · exact ha_lt r
    · exact lt_trans (ha_lt r) ((hmem_segAfter r b).mp hb').1
  have hlist_eq : List.finRange ℓ = rhsList := by
    refine list_eq_of_pairwise_lt_of_mem_iff (List.pairwise_lt_finRange ℓ) hrhs_pw fun i => ?_
    simp only [List.mem_finRange, true_iff]
    by_cases hlt : ∀ r : Fin keep.card, i < idxOf r
    · exact List.mem_append_left _ ((hmem_segBefore i).mpr hlt)
    · push Not at hlt
      let S : Finset (Fin keep.card) := Finset.univ.filter fun r => idxOf r ≤ i
      have hS_ne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hlt
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      let r := S.max' hS_ne
      have hr_le : idxOf r ≤ i := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      refine List.mem_append_right _ (List.mem_flatten.mpr ⟨idxOf r :: segAfter r,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, ?_⟩)
      rcases eq_or_lt_of_le hr_le with heq | hgt
      · exact List.mem_cons.mpr (Or.inl heq.symm)
      · refine List.mem_cons.mpr (Or.inr ((hmem_segAfter r i).mpr ⟨hgt, fun hr1 => ?_⟩))
        by_contra hnot
        have hle1 : idxOf ⟨r.1 + 1, hr1⟩ ≤ i := not_lt.mp hnot
        have hmem1 : (⟨r.1 + 1, hr1⟩ : Fin keep.card) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩
        have hle_max : (⟨r.1 + 1, hr1⟩ : Fin keep.card) ≤ r := Finset.le_max' S _ hmem1
        exact absurd hle_max (not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1)))
  -- Now compare the two products term-by-term!
  let f (i : Fin ℓ) : G :=
    B.blockFn i ((B.blocks i).restrict (restrictAssign d t x)) *
      B.spillAfter i (B.spill.restrict (restrictAssign d t x))
  have hbit_eq : ∀ j : Fin n,
      (if t j = true then xor (d j) (x j) else d j) = restrictAssign d t x j := fun j => by
    simp only [restrictAssign_apply]
    cases h : t j <;> simp
  have hsp_eq :
      (fun j : B.spill => if t j.1 = true then xor (d j.1) (x j.1) else d j.1) =
      B.spill.restrict (restrictAssign d t x) := by
    funext ⟨j, hj⟩
    exact hbit_eq j
  have hbl_eq : ∀ i : Fin ℓ,
      (fun j : B.blocks i => if t j.1 = true then xor (d j.1) (x j.1) else d j.1) =
      (B.blocks i).restrict (restrictAssign d t x) := fun i => by
    funext ⟨j, hj⟩
    exact hbit_eq j
  have hbad_seg : ∀ (P : Fin ℓ → Prop) [DecidablePred P],
      (∀ i, P i → i ∉ keep) →
      (((List.finRange ℓ).filter (fun i => decide (P i))).map fun i =>
        (if i ∈ keep then 1 else
          B.blockFn i fun j : B.blocks i =>
            if t j.1 = true then xor (d j.1) (x j.1) else d j.1) *
        B.spillAfter i (B.spill.restrict (restrictAssign d t x))).prod =
      (((List.finRange ℓ).filter (fun i => decide (P i))).map f).prod := by
    intro P _ hP
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hPi : P i := of_decide_eq_true (List.mem_filter.mp hi).2
    have hnot : i ∉ keep := hP i hPi
    simp only [hnot, ↓reduceIte, hbl_eq i]
    rfl
  have hnot_before : ∀ i, (∀ r : Fin keep.card, i < idxOf r) → i ∉ keep := by
    intro i hi hik
    obtain ⟨r, rfl⟩ := hidx_surj i hik
    exact lt_irrefl _ (hi r)
  have hnot_after : ∀ r i, (idxOf r < i ∧ ∀ hr : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr⟩) →
      i ∉ keep := by
    intro r i ⟨hgt, hlt⟩ hik
    obtain ⟨r', rfl⟩ := hidx_surj i hik
    have hr_lt : r < r' := hidx_strict.lt_iff_lt.mp hgt
    have hr1 : r.1 + 1 < keep.card := by omega
    have hle : idxOf ⟨r.1 + 1, hr1⟩ ≤ idxOf r' := by
      by_cases heq : r.1 + 1 = r'.1
      · have : (⟨r.1 + 1, hr1⟩ : Fin keep.card) = r' := Fin.ext heq
        rw [this]
      · exact le_of_lt (hidx_strict (Fin.mk_lt_mk.mpr (by omega)))
    exact not_lt_of_ge hle (hlt hr1)
  simp only [BlockProduct.eval_eq_prod]
  conv_rhs => rw [hlist_eq]
  rw [List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
    List.map_map, List.map_map]
  rw [← mul_assoc]
  congr 1
  · dsimp only [BlockProduct.restrictWithSpill, Finset.restrict]
    simp only [dite_eq_ite]
    rw [hsp_eq]
    congr 1
    exact hbad_seg _ hnot_before
  · congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.prod_cons]
    dsimp only [BlockProduct.restrictWithSpill, Finset.restrict]
    simp only [dite_eq_ite]
    rw [hbl_eq (idxOf r), hsp_eq, ← mul_assoc]
    congr 1
    exact hbad_seg _ (hnot_after r)

/-- Block function `r` of `B.restrictWithSpill d t keep` evaluated on the restriction of `x`
equals `B.blockFn i ((B.blocks i).restrict (restrictAssign d t x))` where `i` is the `r`-th
retained block index in `(List.finRange ℓ).filter (· ∈ keep)`. -/
theorem BlockProduct.blockFn_restrictWithSpill_restrict {n ℓ w q w' q' : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (d t : BitString n) (keep : Finset (Fin ℓ))
    (hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ w')
    (hspill_q : (((B.spill.filter fun j => t j = true) ∪
      (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤ q')
    (r : Fin keep.card) (i : Fin ℓ)
    (hidx : ∀ (h : r.1 < ((List.finRange ℓ).filter (· ∈ keep)).length),
      ((List.finRange ℓ).filter (· ∈ keep))[r.1]'h = i)
    (x : BitString n) :
    let B' := B.restrictWithSpill d t keep hkeep_w hspill_q
    B'.blockFn r ((B'.blocks r).restrict x) =
      B.blockFn i ((B.blocks i).restrict (restrictAssign d t x)) := by
  classical
  dsimp only [BlockProduct.restrictWithSpill, Finset.restrict]
  generalize_proofs hlt
  have hi : ((List.finRange ℓ).filter (· ∈ keep))[r.1]'hlt = i := hidx hlt
  have hfn :
      (fun j : B.blocks (((List.finRange ℓ).filter (· ∈ keep))[r.1]'hlt) =>
        if htj : t j.1 = true then xor (d j.1) (x j.1) else d j.1) =
      fun j => restrictAssign d t x j.1 := by
    funext ⟨j, hj⟩
    simp only [restrictAssign_apply]
    cases t j <;> simp
  rw [hfn]
  cases hi
  rfl

/-! ### Tracking non-constant interleaved spill factors (`spillDepCount`) -/

/-- The number of block positions `i : Fin ℓ` whose trailing spill factor `B.spillAfter i` is
non-constant as a function of the spill assignment `B.spill → Bool`. A block product with only
leading spill (`∀ i a b, B.spillAfter i a = B.spillAfter i b`) has `B.spillDepCount = 0`. -/
@[expose] noncomputable def BlockProduct.spillDepCount {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) : ℕ :=
  (@Finset.filter _ (fun i : Fin ℓ =>
    ∃ a b : B.spill → Bool, B.spillAfter i a ≠ B.spillAfter i b)
    (Classical.decPred _) Finset.univ).card

/-- Cardinality characterization of `BlockProduct.spillDepCount`. -/
theorem BlockProduct.spillDepCount_eq_card {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) :
    B.spillDepCount = (@Finset.filter _ (fun i : Fin ℓ =>
      ∃ a b : B.spill → Bool, B.spillAfter i a ≠ B.spillAfter i b)
      (Classical.decPred _) Finset.univ).card := rfl

/-- `B.spillDepCount` is always bounded by the number of blocks `ℓ`. -/
theorem BlockProduct.spillDepCount_le_len {n ℓ w q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) : B.spillDepCount ≤ ℓ :=
  (Finset.card_le_univ _).trans (by simp)

/-- Weakening width and spill bounds preserves `spillDepCount`. -/
theorem BlockProduct.spillDepCount_weaken {n ℓ w q w' q' : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (hw : w ≤ w') (hq : q ≤ q') :
    (B.weaken hw hq).spillDepCount = B.spillDepCount :=
  congrArg Finset.card (Finset.ext fun _ => by simp only [Finset.mem_filter]; rfl)

/-- Restricting a block product via `BlockProduct.restrictWithSpill` increases `spillDepCount` by at
most the number of dropped blocks `i ∉ keep` that retain at least one free (`t j = true`) bit. -/
theorem BlockProduct.spillDepCount_restrictWithSpill_le {n ℓ w q w' q' : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w q G) (d t : BitString n) (keep : Finset (Fin ℓ))
    (hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ w')
    (hspill_q : (((B.spill.filter fun j => t j = true) ∪
      (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤ q') :
    (B.restrictWithSpill d t keep hkeep_w hspill_q).spillDepCount ≤
      B.spillDepCount +
        ((Finset.univ \ keep).filter fun i =>
          ((B.blocks i).filter fun j => t j = true).Nonempty).card := by
  classical
  let B' := B.restrictWithSpill d t keep hkeep_w hspill_q
  let keepList : List (Fin ℓ) := (List.finRange ℓ).filter (· ∈ keep)
  have hkeepList_len : keepList.length = keep.card := by
    have hnd : keepList.Nodup := (List.nodup_finRange ℓ).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    exact congrArg Finset.card (Finset.ext fun i => by simp [keepList])
  let idxOf (r : Fin keep.card) : Fin ℓ := keepList[r.1]'(by omega)
  have hidx_strict : StrictMono idxOf := by
    intro r₁ r₂ hlt
    have hsorted : keepList.Pairwise (· < ·) := (List.pairwise_lt_finRange ℓ).filter _
    exact List.pairwise_iff_getElem.mp hsorted r₁.1 r₂.1 (by omega) (by omega) hlt
  let S' : Finset (Fin keep.card) := Finset.univ.filter fun r : Fin keep.card =>
    ∃ a b : B'.spill → Bool, B'.spillAfter r a ≠ B'.spillAfter r b
  let S_sp : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ =>
    ∃ a b : B.spill → Bool, B.spillAfter i a ≠ B.spillAfter i b
  let S_dr : Finset (Fin ℓ) := (Finset.univ \ keep).filter fun i =>
    ((B.blocks i).filter fun j => t j = true).Nonempty
  have hS'_card : B'.spillDepCount = S'.card := by
    unfold BlockProduct.spillDepCount; exact congrArg Finset.card (Finset.ext fun r => by simp [S'])
  have hS_sp_card : B.spillDepCount = S_sp.card := by
    unfold BlockProduct.spillDepCount
    exact congrArg Finset.card (Finset.ext fun i => by simp [S_sp])
  rw [hS'_card, hS_sp_card]
  -- For each `r ∈ S'`, find a witness `i ∈ S_sp ∪ S_dr` in the disjoint half-open interval `I(r)`.
  have hex : ∀ r ∈ S', ∃ i ∈ S_sp ∪ S_dr,
      idxOf r ≤ i ∧ ∀ hr : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr⟩ := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨a, b, hne⟩
    by_contra hnone
    push Not at hnone
    -- If no `i` in `I(r)` lies in `S_sp ∪ S_dr`, then `B'.spillAfter r a = B'.spillAfter r b`.
    have h_const_sp : ∀ i : Fin ℓ, idxOf r ≤ i →
        (∀ hr' : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr'⟩) →
        ∀ u v : B.spill → Bool, B.spillAfter i u = B.spillAfter i v := by
      intro i hge hlt u v
      by_contra hne_sp
      have hi_mem : i ∈ S_sp ∪ S_dr :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, v, hne_sp⟩⟩)
      exact absurd (hnone i hi_mem hge) (by push Not; exact hlt)
    have h_no_free : ∀ i : Fin ℓ, idxOf r ≤ i →
        (∀ hr' : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr'⟩) →
        i ∉ keep → ∀ j ∈ B.blocks i, t j ≠ true := by
      intro i hge hlt hni j hj htj
      have hi_mem : i ∈ S_sp ∪ S_dr := Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩,
          ⟨j, Finset.mem_filter.mpr ⟨hj, htj⟩⟩⟩)
      exact absurd (hnone i hi_mem hge) (by push Not; exact hlt)
    apply hne
    dsimp only [B', BlockProduct.restrictWithSpill]
    congr 1
    · exact h_const_sp (idxOf r) le_rfl (fun hr' => hidx_strict (Nat.lt_succ_self r.1)) _ _
    · congr 1; refine List.map_congr_left fun i hi => ?_
      have hi_P : idxOf r < i ∧ ∀ hr' : r.1 + 1 < keep.card, i < idxOf ⟨r.1 + 1, hr'⟩ :=
        of_decide_eq_true (List.mem_filter.mp hi).2
      congr 1
      · split_ifs with hik
        · rfl
        · congr 1; funext ⟨j, hj⟩; simp [h_no_free i hi_P.1.le hi_P.2 hik j hj]
      · exact h_const_sp i hi_P.1.le hi_P.2 _ _
  let f (r : Fin keep.card) : Fin ℓ := if hr : r ∈ S' then (hex r hr).choose else idxOf r
  have hf_mem : ∀ r ∈ S', f r ∈ S_sp ∪ S_dr := fun r hr => by
    simp only [f, hr, ↓reduceDIte]; exact (hex r hr).choose_spec.1
  have hf_lt : ∀ {r₁ r₂ : Fin keep.card}, r₁ ∈ S' → r₂ ∈ S' → r₁ < r₂ → f r₁ < f r₂ := by
    intro r₁ r₂ hr₁ hr₂ hlt
    have hr1' : r₁.1 + 1 < keep.card := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) r₂.2
    have hlt1 : f r₁ < idxOf ⟨r₁.1 + 1, hr1'⟩ := by
      simp only [f, hr₁, ↓reduceDIte]; exact (hex r₁ hr₁).choose_spec.2.2 hr1'
    have hle2 : idxOf ⟨r₁.1 + 1, hr1'⟩ ≤ idxOf r₂ :=
      hidx_strict.monotone (show (⟨r₁.1 + 1, hr1'⟩ : Fin keep.card) ≤ r₂ from Nat.succ_le_of_lt hlt)
    have hle3 : idxOf r₂ ≤ f r₂ := by
      simp only [f, hr₂, ↓reduceDIte]; exact (hex r₂ hr₂).choose_spec.2.1
    exact lt_of_lt_of_le hlt1 (hle2.trans hle3)
  have hf_inj : Set.InjOn f (S' : Set (Fin keep.card)) := fun r₁ hr₁ r₂ hr₂ heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hf_lt hr₁ hr₂ hlt) heq
    · exact ne_of_gt (hf_lt hr₂ hr₁ hgt) heq
  exact (Finset.card_le_card_of_injOn f hf_mem hf_inj).trans (Finset.card_union_le S_sp S_dr)

end Papers.arxiv_2506_01832
