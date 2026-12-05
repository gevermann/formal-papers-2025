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

public import Papers.arxiv_2506_01832.ForbesKelleyCore
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forbes–Kelley restriction lemma, Lemma `lem:sbpnfp`, and Lemma `lem:FK`

Using the LPV22/RSV13 level-`k` Fourier `L₁` bound from `FourierGrowthFK.lean` and the matrix
telescoping identity from `ForbesKelleyCore.lean`, this module proves Forbes–Kelley's Lemma 7.2 for
arbitrary spill-free `(ℓ, w, 0)`-block products over any finite group `G`, and derives the two key
pseudorandomness lemmas of Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for non-commutative
programs* (`arXiv:2506.01832`):

* `forbes_kelley_block_product`: master Forbes–Kelley bound for `D ⊕ (T ∧ U)` on any spill-free
  `(ℓ, w, 0)`-block product over `G` (repairing the displayed typos in Section 5, where
  `(1 - 2p)^{k/2}` appeared in place of `(1 - p)^{k/2}` together with an unbound `√γ`).
* `pmfXor_biasedNoise_eq_pmfRestrict` and `lem_FK` (`lem:FK`, Section 2): for `p ≥ 2`,
  `D ⊕ N_p = D ⊕ (B_{2/p} ∧ U)`, so any `(ε / n)^{c_{G, p}}`-biased `D` plus `N_p` `ε`-fools
  every spill-free `(ℓ, 1, 0)`-product over `G`.
* `lem_sbpnfp` (`lem:sbpnfp`, Section 5): explicit distributions `(D, T)` with marginal `1 / 4`
  and seed length `O_m((log(ℓ / ε) + w) * log(w + 2) + log log n)` such that `D ⊕ (T ∧ U)`
  `ε`-fools every spill-free `(ℓ, w, 0)`-block product over `G`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset Matrix
open scoped BigOperators Matrix Cslib.Probability.PMF

/-! ### Master Forbes–Kelley Bound for Spill-Free `(ℓ, w, 0)`-Block Products -/

/-- **Forbes–Kelley Lemma 7.2 for `(ℓ, w, 0)`-block products over any finite group `G`**:
let `B` be a spill-free `(ℓ, w, 0)`-block product over `G` (`m = |G|`), `p ∈ [0, 1]`, `k : ℕ`,
`D` a `(2 * (k + w))`-wise `γD`-biased distribution on `BitString n`, and `T` a `δT`-almost
`(2 * (k + w))`-wise `p`-biased distribution on `BitString n`. Then
`dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval)` is at most
`m * (2 m γD (4 m² max 1 w)^k + ℓ * ((1 - p)^(k / 2) + 4 m² 2^w (2 m² max 1 w)^k √(γD + δT)))`. -/
theorem forbes_kelley_block_product {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G]
    (B : BlockProduct n ℓ w 0 G)
    (hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1)
    (k : ℕ) {p γD δT : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγD : 0 ≤ γD) (hδT : 0 ≤ δT)
    {D T : PMF (BitString n)}
    (hD : IsKWiseSmallBias (2 * (k + w)) γD D)
    (hT : IsAlmostKWiseBernoulli (2 * (k + w)) p δT T) :
    let m : ℝ := (Fintype.card G : ℝ)
    let C : ℝ := 2 * m ^ 2 * (max 1 w : ℝ)
    dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval) ≤
      m * (2 * m * γD * (2 * C) ^ k +
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT))) := by
  classical
  intro m C
  have hm1 : 1 ≤ m := by
    dsimp [m]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G))
  have hw1 : (1 : ℝ) ≤ (max 1 w : ℝ) := by exact_mod_cast le_max_left 1 w
  have hC2 : 2 ≤ C := by dsimp [C]; nlinarith
  have hC_pos : 0 < C := by linarith
  have hBeval : ∀ x : BitString n,
      B.eval x = ((List.finRange ℓ).map fun i => B.blockFn i ((B.blocks i).restrict x)).prod := by
    intro x
    have hsp := hconst (B.spill.restrict x)
    simp only [BlockProduct.eval_eq_prod, hsp.1, one_mul]
    congr 1
    refine List.map_congr_left fun i _ => by simp [hsp.2 i]
  have hprob_DT : ∀ g₀ : G,
      (((pmfRestrict D T (uniformBits n)).map B.eval) g₀).toReal =
        ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
          prefixMat B ℓ le_rfl d t 1 g₀ := by
    intro g₀
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    simp only [pmfRestrict_eq_bind, PMF.bind_apply, PMF.map_apply]
    have hstep : ∀ x : BitString n,
        (if g₀ = B.eval x then
          (∑' d : BitString n, D d * ∑' t : BitString n, T t *
            ∑' u : BitString n,
              @ite ENNReal (x = restrictAssign d t u) (Classical.propDecidable _)
                (uniformBits n u) 0)
         else 0).toReal =
        ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
          (((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n,
            if x = restrictAssign d t u ∧ g₀ = B.eval x then (1 : ℝ) else 0) := by
      intro x
      split_ifs with hgx
      · rw [tsum_fintype, ENNReal.toReal_sum (fun d _ => by
          refine ENNReal.mul_ne_top (PMF.apply_ne_top D d) ?_
          rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun t _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top T t) (by
              rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun u _ => by
                split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]))]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum (fun t _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top T t) (by
            rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun u _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ENNReal.toReal_mul, ← mul_assoc, tsum_fintype, ENNReal.toReal_sum (fun u _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [hgx, and_true, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
          Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        split_ifs
        · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_one]
        · simp
      · simp [hgx]
    trans (∑ x : BitString n, ∑ d : BitString n, ∑ t : BitString n,
        (D d).toReal * (T t).toReal *
          (((2 : ℝ) ^ n)⁻¹ * ∑ u : BitString n,
            if x = restrictAssign d t u ∧ g₀ = B.eval x then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun x _ => ?_
      simpa using hstep x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [prefixMat_apply, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (restrictAssign d t u)]
    · rw [hBeval]; simp [eq_comm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprob_U : ∀ g₀ : G,
      (((uniformBits n).map B.eval) g₀).toReal = prefixBlockFourier B ℓ le_rfl ∅ (indVec g₀) 1 := by
    intro g₀
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    simp only [prefixBlockFourier_apply, one_mul, indVec_apply, chi_empty, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hBeval x]
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, eq_comm (a := g₀)]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    · simp
  have hsurv_T : ∀ S : Finset (Fin n), S.card ≤ 2 * (k + w) →
      |(∑ t : BitString n, (T t).toReal * survInd S t) - (1 - p) ^ S.card| ≤ δT := by
    intro S hS
    let test : (S → Bool) → ℝ := fun u => if ∀ i : S, u i = false then 1 else 0
    have htest0 : ∀ u, 0 ≤ test u := fun u => by dsimp [test]; split_ifs <;> norm_num
    have htest1 : ∀ u, test u ≤ 1 := fun u => by dsimp [test]; split_ifs <;> norm_num
    have hmapT : ∑ t : BitString n, (T t).toReal * survInd S t =
        ∑ u : S → Bool, ((T.map S.restrict) u).toReal * test u := by
      rw [sum_pmf_map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      simp only [survInd_apply, test, Finset.restrict]
      exact if_congr ⟨fun h ⟨i, hi⟩ => h i hi, fun h i hi => h ⟨i, hi⟩⟩ rfl rfl
    have hmapB : ∑ u : S → Bool, (((bernoulliBits n p).map S.restrict) u).toReal * test u =
        (1 - p) ^ S.card := by
      rw [sum_pmf_map_mul]
      have hprod : ∑ t : BitString n, ((bernoulliBits n p) t).toReal * test (S.restrict t) =
          ∏ i : Fin n, (if i ∈ S then 1 - p else 1) := by
        let q : NNReal := ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩
        have hq : (q : ℝ) = p := by
          change min 1 (max 0 p) = p
          rw [max_eq_right hp0, min_eq_right hp1]
        have h1q : ((1 - q : NNReal) : ℝ) = 1 - p := by
          have hq1 : q ≤ 1 := min_le_left _ _
          rw [NNReal.coe_sub hq1, NNReal.coe_one, hq]
        have hterm : ∀ t : BitString n,
            ((bernoulliBits n p) t).toReal * test (S.restrict t) =
              ∏ i : Fin n,
                (if t i then (if i ∈ S then 0 else p) else 1 - p) := by
          intro t
          have hpmf : ((bernoulliBits n p) t).toReal =
              ∏ i : Fin n, (if t i then p else 1 - p) := by
            rw [bernoulliBits_apply, ENNReal.toReal_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            cases t i
            · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal]
              convert h1q
            · simp only [↓reduceIte]
              exact hq
          rw [hpmf]
          by_cases ht : ∀ i : S, S.restrict t i = false
          · have htest_eq : test (S.restrict t) = 1 :=
              ite_eq_left_iff.mpr fun hn => absurd ht hn
            rw [htest_eq, mul_one]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S
            · have hti : t i = false := ht ⟨i, hi⟩
              simp [hti]
            · simp [hi]
          · have htest_eq : test (S.restrict t) = 0 :=
              ite_eq_right_iff.mpr fun h => absurd h ht
            rw [htest_eq, mul_zero]
            push Not at ht
            obtain ⟨⟨i, hi⟩, hti⟩ := ht
            have hti_true : t i = true := Bool.eq_true_of_not_eq_false hti
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hti_true, hi])
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
          if b then (if i ∈ S then (0 : ℝ) else p) else 1 - p)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hfilt]
    rw [hmapT, ← hmapB]
    exact (Cslib.Probability.PMF.abs_sum_mul_sub_le_dist _ _ test htest0 htest1).trans (hT S hS)
  have hpointwise : ∀ g₀ : G,
      |(((pmfRestrict D T (uniformBits n)).map B.eval) g₀).toReal -
        (((uniformBits n).map B.eval) g₀).toReal| ≤
      2 * (2 * m * γD * (2 * C) ^ k +
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT))) := by
    intro g₀
    rw [hprob_DT g₀, hprob_U g₀]
    have hsplit_exp :
        (∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            prefixMat B ℓ le_rfl d t 1 g₀) - prefixBlockFourier B ℓ le_rfl ∅ (indVec g₀) 1 =
        ((∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            truncPrefixMat B ℓ le_rfl k d t 1 g₀) -
            prefixBlockFourier B ℓ le_rfl ∅ (indVec g₀) 1) +
        ∑ j : Fin ℓ,
          ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀ := by
      have hpt : ∀ d t : BitString n,
          (D d).toReal * (T t).toReal * prefixMat B ℓ le_rfl d t 1 g₀ =
          (D d).toReal * (T t).toReal * truncPrefixMat B ℓ le_rfl k d t 1 g₀ +
          ∑ j : Fin ℓ, (D d).toReal * (T t).toReal *
            (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀ := by
        intro d t
        rw [prefixMat_telescoping B k d t, Matrix.add_apply, Matrix.sum_apply, mul_add,
          Finset.mul_sum]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hcomm :
          ∑ d : BitString n, ∑ t : BitString n, ∑ j : Fin ℓ,
            (D d).toReal * (T t).toReal *
              (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀ =
          ∑ j : Fin ℓ, ∑ d : BitString n, ∑ t : BitString n,
            (D d).toReal * (T t).toReal *
              (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀ := by
        conv_lhs =>
          arg 2; ext d; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hcomm]; ring
    rw [hsplit_exp]
    have hlow :
        |(∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            truncPrefixMat B ℓ le_rfl k d t 1 g₀) -
            prefixBlockFourier B ℓ le_rfl ∅ (indVec g₀) 1| ≤
        2 * m * γD * (2 * C) ^ k := by
      have hrew :
          (∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              truncPrefixMat B ℓ le_rfl k d t 1 g₀) -
              prefixBlockFourier B ℓ le_rfl ∅ (indVec g₀) 1 =
          ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).erase ∅,
            prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1 *
              bias D S * (∑ t : BitString n, (T t).toReal * survInd S t) := by
        have hexp_trunc :
            ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
                truncPrefixMat B ℓ le_rfl k d t 1 g₀ =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k),
              prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1 *
                bias D S * (∑ t : BitString n, (T t).toReal * survInd S t) := by
          simp only [truncPrefixMat_apply, Finset.mul_sum]
          conv_lhs =>
            arg 2; ext d; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [bias, Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by ring
        have hmem0 : (∅ : Finset (Fin n)) ∈
            (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩
        rw [hexp_trunc, ← Finset.add_sum_erase _ _ hmem0]
        have hempty_T : ∑ t : BitString n, (T t).toReal * survInd ∅ t = 1 := by
          simp [survInd_apply, Cslib.Probability.PMF.sum_toReal]
        rw [bias_empty, hempty_T, mul_one, mul_one, add_sub_cancel_left]
      rw [hrew]
      have hterm_le :
          ∀ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).erase ∅,
            |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1 *
              bias D S * (∑ t : BitString n, (T t).toReal * survInd S t)| ≤
            |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1| * γD := by
        intro S hS
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
        have hSk : S.card ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        have hbias : |bias D S| ≤ γD := hD S hSne (by omega)
        have hsurv_le : |∑ t : BitString n, (T t).toReal * survInd S t| ≤ 1 := by
          have hnn : 0 ≤ ∑ t : BitString n, (T t).toReal * survInd S t :=
            Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg
              (by dsimp [survInd_apply]; split_ifs <;> norm_num)
          rw [abs_of_nonneg hnn]
          calc ∑ t : BitString n, (T t).toReal * survInd S t
              ≤ ∑ t : BitString n, (T t).toReal * 1 := Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (by dsimp [survInd_apply]; split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
        rw [abs_mul, abs_mul]
        calc |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1| * |bias D S| *
              |∑ t : BitString n, (T t).toReal * survInd S t|
            ≤ |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1| * γD * 1 := by gcongr
          _ = |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1| * γD := mul_one _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
      rw [← Finset.sum_mul]
      have hl1_sum :
          ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).erase ∅,
            |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1| ≤
          2 * m * (2 * C) ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 k)
          (fun S hS => Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
            (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1),
            (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2⟩)]
        calc ∑ r ∈ Finset.Icc 1 k,
              ∑ S ∈ (((Finset.univ : Finset (Finset (Fin n))).filter
                    (fun S => S.card ≤ k)).erase ∅).filter (fun S => S.card = r),
                |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1|
            ≤ ∑ r ∈ Finset.Icc 1 k, C ^ r * (2 * m) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hsub : (((Finset.univ : Finset (Finset (Fin n))).filter
                    (fun S => S.card ≤ k)).erase ∅).filter (fun S => S.card = r) ⊆
                  Finset.powersetCard r Finset.univ := fun S hS =>
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => abs_nonneg _)).trans ?_
              calc ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
                    |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1|
                  ≤ ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
                      ∑ a : G, |prefixBlockFourier B ℓ le_rfl S (indVec g₀) a| :=
                    Finset.sum_le_sum fun S _ => Finset.single_le_sum
                      (f := fun a : G => |prefixBlockFourier B ℓ le_rfl S (indVec g₀) a|)
                      (fun _ _ => abs_nonneg _) (Finset.mem_univ (1 : G))
                _ ≤ C ^ r * potentialPhi (indVec g₀) :=
                    lpv_fourier_l1_bound B r hr1 ℓ le_rfl (indVec g₀)
                _ ≤ C ^ r * (2 * m) :=
                    mul_le_mul_of_nonneg_left (potentialPhi_indVec_le g₀) (by positivity)
          _ ≤ 2 * m * (2 * C) ^ k := by
              rw [← Finset.sum_mul, mul_comm _ (2 * m)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.Icc 1 r, C ^ i ≤ (2 * C) ^ r := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.sum_insert (by simp)]
                  have h1 : C ^ (r + 1) ≤ C * (2 * C) ^ r := by
                    rw [pow_succ']
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ hC_pos.le (by linarith) r) hC_pos.le
                  have h2 : (2 * C) ^ (r + 1) = 2 * C * (2 * C) ^ r := pow_succ' _ _
                  have h3 : (2 * C) ^ r ≤ C * (2 * C) ^ r :=
                    le_mul_of_one_le_left (by positivity) (by linarith)
                  linarith
              exact hgeom k
      calc (∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun S => S.card ≤ k)).erase ∅,
              |prefixBlockFourier B ℓ le_rfl S (indVec g₀) 1|) * γD
          ≤ (2 * m * (2 * C) ^ k) * γD := mul_le_mul_of_nonneg_right hl1_sum hγD
        _ = 2 * m * γD * (2 * C) ^ k := by ring
    have hcross : ∀ j : Fin ℓ,
        |∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀| ≤
        (1 - p) ^ ((k : ℝ) / 2) + 4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT) := by
      intro j
      have hsuff_sq : ∀ d t : BitString n, ∑ a : G, (suffixMat B j.1 d t a g₀) ^ 2 ≤ 1 := by
        intro d t
        have hst := list_prod_col_stochastic
          (((List.finRange ℓ).drop (j.1 + 1)).map fun i => singleBlockMat B i d t)
          (fun M hM => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM
            exact singleBlockMat_nonneg B i d t)
          (fun M hM => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM
            exact singleBlockMat_col_sum B i d t)
        exact sum_sq_col_le_one _ hst.1 hst.2 g₀
      have hcs_pt : ∀ d t : BitString n,
          |(crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀| ≤
            Real.sqrt (∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2) := by
        intro d t
        rw [Matrix.mul_apply]
        have h1 : (∑ a : G, crossingMat B j.1 j.2 k d t 1 a * suffixMat B j.1 d t a g₀) ^ 2 ≤
            (∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2) *
              (∑ a : G, (suffixMat B j.1 d t a g₀) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have h2 : (∑ a : G, crossingMat B j.1 j.2 k d t 1 a * suffixMat B j.1 d t a g₀) ^ 2 ≤
            ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2 := by
          refine h1.trans ?_
          simpa using mul_le_mul_of_nonneg_left (hsuff_sq d t)
            (Finset.sum_nonneg fun a _ => sq_nonneg _)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h2
      have hcs_exp :
          |∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀| ≤
          Real.sqrt (∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2) := by
        have h1 :
            |∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
                (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀| ≤
            ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
                Real.sqrt (∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          exact mul_le_mul_of_nonneg_left (hcs_pt d t)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        refine h1.trans ?_
        let W (q : BitString n × BitString n) : ℝ := (D q.1).toReal * (T q.2).toReal
        let V (q : BitString n × BitString n) : ℝ :=
          ∑ a : G, (crossingMat B j.1 j.2 k q.1 q.2 1 a) ^ 2
        have hW0 : ∀ q, 0 ≤ W q := fun q => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have hV0 : ∀ q, 0 ≤ V q := fun q => Finset.sum_nonneg fun a _ => sq_nonneg _
        have hsumW : ∑ q : BitString n × BitString n, W q = 1 := by
          rw [Fintype.sum_prod_type]
          simp_rw [W, ← Finset.mul_sum]
          simp [Cslib.Probability.PMF.sum_toReal]
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (BitString n × BitString n))
          (fun q => Real.sqrt (W q)) (fun q => Real.sqrt (W q) * Real.sqrt (V q))
        have hlhs_eq : ∑ q : BitString n × BitString n,
            Real.sqrt (W q) * (Real.sqrt (W q) * Real.sqrt (V q)) =
            ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              Real.sqrt (∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (hW0 (d, t))]
        have hrhs1 : ∑ q : BitString n × BitString n, (Real.sqrt (W q)) ^ 2 = 1 := by
          rw [← hsumW]
          exact Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hW0 q)
        have hrhs2 : ∑ q : BitString n × BitString n, (Real.sqrt (W q) * Real.sqrt (V q)) ^ 2 =
            ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
          rw [mul_pow, Real.sq_sqrt (hW0 (d, t)), Real.sq_sqrt (hV0 (d, t))]
        rw [hlhs_eq, hrhs1, one_mul, hrhs2] at hsq
        exact Real.le_sqrt_of_sq_le hsq
      refine hcs_exp.trans ?_
      let Ij := B.blocks j
      let Cj : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => (S \ Ij).card ≤ k ∧ k < S.card)
      let coeff (S : Finset (Fin n)) (a : G) : ℝ :=
        prefixBlockFourier B (j.1 + 1) j.2 S (indVec a) 1
      have hcard_Cj : ∀ S ∈ Cj, S.card ≤ k + w := by
        intro S hS
        have h1 : (S \ Ij).card ≤ k := (Finset.mem_filter.mp hS).2.1
        have h2 : S ⊆ (S \ Ij) ∪ Ij := fun x hx => by
          by_cases hxi : x ∈ Ij
          · exact Finset.mem_union_right _ hxi
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
        have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le (S \ Ij) Ij)
        have h4 : Ij.card ≤ w := B.card_blocks j
        omega
      have hexpand_sq :
          ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2 =
          ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
            (∑ a : G, coeff S₁ a * coeff S₂ a) *
              bias D (symmDiff S₁ S₂) *
              (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t) := by
        have hpt_sq : ∀ d t : BitString n,
            ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2 =
              ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj, (∑ a : G, coeff S₁ a * coeff S₂ a) *
                chi ℝ (symmDiff S₁ S₂) d * survInd (S₁ ∪ S₂) t := by
          intro d t
          simp only [crossingMat_apply, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S₂ _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          have hchi_mul : chi ℝ S₁ d * chi ℝ S₂ d = chi ℝ (symmDiff S₁ S₂) d := by
            simp only [chi]
            have hxor : ∀ i ∈ S₁ ∩ S₂,
                ((-1 : ℝ) ^ (d i).toNat) * ((-1 : ℝ) ^ (d i).toNat) = 1 :=
              fun i _ => by cases d i <;> norm_num
            have h1 : S₁ = (S₁ \ S₂) ∪ (S₁ ∩ S₂) := (Finset.sdiff_union_inter S₁ S₂).symm
            have h2 : S₂ = (S₂ \ S₁) ∪ (S₁ ∩ S₂) := by
              rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S₂ S₁).symm
            have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := Finset.disjoint_sdiff_inter S₁ S₂
            have hd2 : Disjoint (S₂ \ S₁) (S₁ ∩ S₂) := by
              rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S₂ S₁
            have hsd : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := Finset.symmDiff_def S₁ S₂
            have hdsd : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
            have hp1 : ∏ i ∈ S₁, (-1 : ℝ) ^ (d i).toNat =
                (∏ i ∈ S₁ \ S₂, (-1 : ℝ) ^ (d i).toNat) *
                  (∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat) := by
              conv_lhs => rw [h1]
              exact Finset.prod_union hd1
            have hp2 : ∏ i ∈ S₂, (-1 : ℝ) ^ (d i).toNat =
                (∏ i ∈ S₂ \ S₁, (-1 : ℝ) ^ (d i).toNat) *
                  (∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat) := by
              conv_lhs => rw [h2]
              exact Finset.prod_union hd2
            rw [hp1, hp2, hsd, Finset.prod_union hdsd]
            have hsq : (∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat) *
                (∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat) = 1 := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_eq_one hxor
            calc _ = ((∏ i ∈ S₁ \ S₂, (-1 : ℝ) ^ (d i).toNat) *
                      (∏ i ∈ S₂ \ S₁, (-1 : ℝ) ^ (d i).toNat)) *
                    ((∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat) *
                      (∏ i ∈ S₁ ∩ S₂, (-1 : ℝ) ^ (d i).toNat)) := by ring
              _ = _ := by rw [hsq, mul_one]
          rw [← survInd_union S₁ S₂ t, ← hchi_mul]
          dsimp [coeff]; ring
        simp_rw [hpt_sq, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext d; rw [Finset.sum_comm]
          arg 2; ext S₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        simp only [bias, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun a _ => by ring
      have hL1_Cj : ∑ S ∈ Cj, ∑ a : G, |coeff S a| ≤ 4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k := by
        have hstep_S : ∀ S ∈ Cj,
            ∑ a : G, |coeff S a| ≤
              ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| := by
          intro S _
          let Tsub : Finset Ij := Finset.univ.filter fun u : Ij => u.1 ∈ S
          have hcoeff_eq : ∀ a : G, coeff S a =
              ∑ c : G, prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1 *
                blockFourier (B.blockFn j) Tsub (indVec a) c := by
            intro a
            dsimp [coeff]
            rw [prefixBlockFourier_succ B j.1 j.2 S (indVec a)]
            let v := blockFourier (B.blockFn j) Tsub (indVec a)
            have hv : ∀ g : G, v g = ∑ c : G, indVec c g * v c := by
              intro g
              rw [Finset.sum_eq_single g]
              · simp [indVec_apply]
              · intro c _ hc; simp [indVec_apply, hc.symm]
              · intro hg; exact absurd (Finset.mem_univ g) hg
            simp only [prefixBlockFourier_apply]
            have hconv :
                ∑ x : BitString n,
                  v (1 * ((List.finRange j.1).map fun i =>
                    B.blockFn ⟨i.1, Nat.lt_trans i.2 j.2⟩
                      ((B.blocks ⟨i.1, Nat.lt_trans i.2 j.2⟩).restrict x)).prod) *
                    chi ℝ (S \ Ij) x =
                ∑ x : BitString n,
                  (∑ c : G, indVec c (1 * ((List.finRange j.1).map fun i =>
                    B.blockFn ⟨i.1, Nat.lt_trans i.2 j.2⟩
                      ((B.blocks ⟨i.1, Nat.lt_trans i.2 j.2⟩).restrict x)).prod) * v c) *
                    chi ℝ (S \ Ij) x :=
              Finset.sum_congr rfl fun x _ => by rw [hv]
            rw [hconv]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp [v]; ring
          have hcol_bf : ∀ c : G, ∑ a : G, |blockFourier (B.blockFn j) Tsub (indVec a) c| ≤ 1 := by
            intro c
            calc ∑ a : G, |blockFourier (B.blockFn j) Tsub (indVec a) c|
                ≤ ∑ a : G, ((2 : ℝ) ^ Ij.card)⁻¹ *
                    ∑ u : Ij → Bool, |indVec a (c * B.blockFn j u) * chi ℝ Tsub u| := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  simp only [blockFourier_apply]
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ = ((2 : ℝ) ^ Ij.card)⁻¹ *
                    ∑ u : Ij → Bool, ∑ a : G, indVec a (c * B.blockFn j u) := by
                  rw [← Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
                  rw [abs_mul, abs_chi, mul_one,
                    abs_of_nonneg (by dsimp [indVec_apply]; split_ifs <;> norm_num)]
              _ = 1 := by
                  have h1 : ∀ u : Ij → Bool,
                      ∑ a : G, indVec a (c * B.blockFn j u) = 1 := fun u => by
                    rw [Finset.sum_eq_single (c * B.blockFn j u)]
                    · simp [indVec_apply]
                    · intro a _ ha; simp [indVec_apply, ha.symm]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  simp_rw [h1]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                    Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
                    inv_mul_cancel₀ (by positivity)]
          calc ∑ a : G, |coeff S a|
              ≤ ∑ a : G, ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| *
                  |blockFourier (B.blockFn j) Tsub (indVec a) c| := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [hcoeff_eq a]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
                rw [abs_mul]
            _ = ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| *
                  ∑ a : G, |blockFourier (B.blockFn j) Tsub (indVec a) c| := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| * 1 :=
                Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcol_bf c) (abs_nonneg _)
            _ = ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| := by simp
        refine (Finset.sum_le_sum hstep_S).trans ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => S \ Ij)
          (t := (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k))
          (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩)]
        have hfib_card : ∀ S' : Finset (Fin n),
            ((Cj.filter fun S => S \ Ij = S').card : ℝ) ≤ (2 : ℝ) ^ w := by
          intro S'
          have hinj : Set.InjOn (fun S : Finset (Fin n) => S ∩ Ij)
              ((Cj.filter fun S => S \ Ij = S') : Set _) := by
            intro S₁ h1 S₂ h2 heq
            dsimp only at heq
            have hs1 : S₁ \ Ij = S' := (Finset.mem_filter.mp h1).2
            have hs2 : S₂ \ Ij = S' := (Finset.mem_filter.mp h2).2
            ext i
            by_cases hi : i ∈ Ij
            · have h1' : i ∈ S₁ ↔ i ∈ S₁ ∩ Ij := by simp [hi]
              have h2' : i ∈ S₂ ↔ i ∈ S₂ ∩ Ij := by simp [hi]
              rw [h1', h2', heq]
            · have h1' : i ∈ S₁ ↔ i ∈ S₁ \ Ij := by simp [hi]
              have h2' : i ∈ S₂ ↔ i ∈ S₂ \ Ij := by simp [hi]
              rw [h1', h2', hs1, hs2]
          have hsub : (Cj.filter fun S => S \ Ij = S').image (fun S => S ∩ Ij) ⊆ Ij.powerset := by
            intro T hT
            obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
            exact Finset.mem_powerset.mpr Finset.inter_subset_right
          have hle : (Cj.filter fun S => S \ Ij = S').card ≤ 2 ^ w := by
            calc (Cj.filter fun S => S \ Ij = S').card
                = ((Cj.filter fun S => S \ Ij = S').image (fun S => S ∩ Ij)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ Ij.powerset.card := Finset.card_le_card hsub
              _ = 2 ^ Ij.card := Finset.card_powerset Ij
              _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (B.card_blocks j)
          exact_mod_cast hle
        calc ∑ S' ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k),
              ∑ S ∈ Cj.filter (fun S => S \ Ij = S'),
                ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1|
            ≤ ∑ S' ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k),
                (2 : ℝ) ^ w * ∑ c : G, |prefixBlockFourier B j.1 j.2.le S' (indVec c) 1| := by
              refine Finset.sum_le_sum fun S' _ => ?_
              have hc : ∀ S ∈ Cj.filter (fun S => S \ Ij = S'),
                  ∑ c : G, |prefixBlockFourier B j.1 j.2.le (S \ Ij) (indVec c) 1| =
                  ∑ c : G, |prefixBlockFourier B j.1 j.2.le S' (indVec c) 1| :=
                fun S hS => by rw [(Finset.mem_filter.mp hS).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hfib_card S')
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ = (2 : ℝ) ^ w * ∑ c : G,
                ∑ S' ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k),
                  |prefixBlockFourier B j.1 j.2.le S' (indVec c) 1| := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (2 : ℝ) ^ w * ∑ c : G, (1 + ∑ r ∈ Finset.Icc 1 k, C ^ r * (2 * m)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
              have hmem0 : (∅ : Finset (Fin n)) ∈
                  (Finset.univ : Finset (Finset (Fin n))).filter (fun S' => S'.card ≤ k) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩
              rw [← Finset.add_sum_erase _ _ hmem0]
              have h0 : |prefixBlockFourier B j.1 j.2.le ∅ (indVec c) 1| ≤ 1 := by
                simp only [prefixBlockFourier_apply, chi_empty, mul_one, abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
                calc ((2 : ℝ) ^ n)⁻¹ * |∑ x : BitString n, indVec c
                        (1 * ((List.finRange j.1).map fun i =>
                          B.blockFn ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2.le⟩
                            ((B.blocks ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2.le⟩).restrict x)).prod)|
                    ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, |indVec c
                        (1 * ((List.finRange j.1).map fun i =>
                          B.blockFn ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2.le⟩
                            ((B.blocks ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2.le⟩).restrict x)).prod)| :=
                      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                  _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _x : BitString n, (1 : ℝ) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum fun x _ => by
                          simp only [indVec_apply]; split_ifs <;> norm_num)
                        (by positivity)
                  _ = 1 := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
                        Nat.cast_ofNat]
                      have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
                      field_simp [h2n]
              refine add_le_add h0 ?_
              rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 k)
                (fun S' hS' => Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
                  (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS').1),
                  (Finset.mem_filter.mp (Finset.mem_erase.mp hS').2).2⟩)]
              refine Finset.sum_le_sum fun r hr => ?_
              have hsub : (((Finset.univ : Finset (Finset (Fin n))).filter
                    (fun S' => S'.card ≤ k)).erase ∅).filter (fun S' => S'.card = r) ⊆
                  Finset.powersetCard r Finset.univ := fun S' hS' =>
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS').2⟩
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => abs_nonneg _)).trans ?_
              calc ∑ S' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
                    |prefixBlockFourier B j.1 j.2.le S' (indVec c) 1|
                  ≤ ∑ S' ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
                      ∑ a : G, |prefixBlockFourier B j.1 j.2.le S' (indVec c) a| :=
                    Finset.sum_le_sum fun S' _ => Finset.single_le_sum
                      (f := fun a : G => |prefixBlockFourier B j.1 j.2.le S' (indVec c) a|)
                      (fun _ _ => abs_nonneg _) (Finset.mem_univ (1 : G))
                _ ≤ C ^ r * potentialPhi (indVec c) :=
                    lpv_fourier_l1_bound B r (Finset.mem_Icc.mp hr).1 j.1 j.2.le (indVec c)
                _ ≤ C ^ r * (2 * m) :=
                    mul_le_mul_of_nonneg_left (potentialPhi_indVec_le c) (by positivity)
          _ ≤ 4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hgeom : ∑ r ∈ Finset.Icc 1 k, C ^ r ≤ 2 * C ^ k - 1 := by
                have hind : ∀ t : ℕ, ∑ r ∈ Finset.Icc 1 t, C ^ r ≤ 2 * C ^ t - 1 := by
                  intro t
                  induction t with
                  | zero => simp
                  | succ t iht =>
                    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
                      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hIcc, Finset.sum_insert (by simp), pow_succ']
                    nlinarith [pow_pos hC_pos t]
                exact hind k
              rw [← Finset.sum_mul]
              have hinner : 1 + (∑ r ∈ Finset.Icc 1 k, C ^ r) * (2 * m) ≤ 4 * m * C ^ k := by
                have h1 : (∑ r ∈ Finset.Icc 1 k, C ^ r) * (2 * m) ≤ (2 * C ^ k - 1) * (2 * m) :=
                  mul_le_mul_of_nonneg_right hgeom (by positivity)
                nlinarith
              have hprod : (2 : ℝ) ^ w * (m * (1 + (∑ r ∈ Finset.Icc 1 k, C ^ r) * (2 * m))) ≤
                  (2 : ℝ) ^ w * (m * (4 * m * C ^ k)) := by gcongr
              linarith
      have hsq_bound :
          ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              ∑ a : G, (crossingMat B j.1 j.2 k d t 1 a) ^ 2 ≤
          (1 - p) ^ k + (4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k) ^ 2 * (γD + δT) := by
        rw [hexpand_sq]
        have hdiff_pair : ∀ S₁ ∈ Cj, ∀ S₂ ∈ Cj,
            bias D (symmDiff S₁ S₂) *
              (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t) -
              (if S₁ = S₂ then (1 - p) ^ S₁.card else 0) ≤ γD + δT ∧
            |(bias D (symmDiff S₁ S₂) *
              (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t)) -
              (if S₁ = S₂ then (1 - p) ^ S₁.card else 0)| ≤ γD + δT := by
          intro S₁ hS₁ S₂ hS₂
          have hcard_u : (S₁ ∪ S₂).card ≤ 2 * (k + w) := by
            have h1 := Finset.card_union_le S₁ S₂
            have h2 := hcard_Cj S₁ hS₁
            have h3 := hcard_Cj S₂ hS₂
            omega
          suffices habs :
              |(bias D (symmDiff S₁ S₂) *
                (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t)) -
                (if S₁ = S₂ then (1 - p) ^ S₁.card else 0)| ≤ γD + δT from
            ⟨(abs_le.mp habs).2, habs⟩
          by_cases heq : S₁ = S₂
          · subst heq
            simp only [symmDiff_self, Finset.bot_eq_empty, bias_empty, one_mul,
              Finset.union_idempotent, ↓reduceIte]
            exact (hsurv_T S₁ (by have := hcard_Cj S₁ hS₁; omega)).trans (by linarith)
          · simp only [heq, ↓reduceIte, sub_zero, abs_mul]
            have hne : (symmDiff S₁ S₂).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h0
              exact heq (symmDiff_eq_bot.mp h0)
            have hsd_card : (symmDiff S₁ S₂).card ≤ 2 * (k + w) :=
              (Finset.card_le_card (symmDiff_le_sup (a := S₁) (b := S₂))).trans hcard_u
            have hb : |bias D (symmDiff S₁ S₂)| ≤ γD := hD _ hne hsd_card
            have hs : |∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t| ≤ 1 := by
              have hnn : 0 ≤ ∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t :=
                Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg
                  (by dsimp [survInd_apply]; split_ifs <;> norm_num)
              rw [abs_of_nonneg hnn]
              calc ∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t
                  ≤ ∑ t : BitString n, (T t).toReal * 1 := Finset.sum_le_sum fun t _ =>
                    mul_le_mul_of_nonneg_left (by dsimp [survInd_apply]; split_ifs <;> norm_num)
                      ENNReal.toReal_nonneg
                _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
            calc |bias D (symmDiff S₁ S₂)| *
                  |∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t|
                ≤ γD * 1 := by gcongr
              _ ≤ γD + δT := by linarith
        have hdecomp :
            ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
              (∑ a : G, coeff S₁ a * coeff S₂ a) *
                bias D (symmDiff S₁ S₂) *
                (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t) =
            (∑ S ∈ Cj, (∑ a : G, (coeff S a) ^ 2) * (1 - p) ^ S.card) +
            ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
              (∑ a : G, coeff S₁ a * coeff S₂ a) *
                ((bias D (symmDiff S₁ S₂) *
                  (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t)) -
                  (if S₁ = S₂ then (1 - p) ^ S₁.card else 0)) := by
          have hdiag :
              ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
                (∑ a : G, coeff S₁ a * coeff S₂ a) * (if S₁ = S₂ then (1 - p) ^ S₁.card else 0) =
              ∑ S ∈ Cj, (∑ a : G, (coeff S a) ^ 2) * (1 - p) ^ S.card := by
            refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
            rw [Finset.sum_eq_single S₁]
            · simp [sq]
            · intro S₂ _ hne; simp [hne.symm]
            · intro h; exact absurd hS₁ h
          rw [← hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S₂ _ => by ring
        rw [hdecomp]
        have hdiag_le : ∑ S ∈ Cj, (∑ a : G, (coeff S a) ^ 2) * (1 - p) ^ S.card ≤ (1 - p) ^ k := by
          have h1 : ∑ S ∈ Cj, (∑ a : G, (coeff S a) ^ 2) * (1 - p) ^ S.card ≤
              (∑ S ∈ Cj, ∑ a : G, (coeff S a) ^ 2) * (1 - p) ^ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun S hS => ?_
            have hSk : k ≤ S.card := Nat.le_of_lt (Finset.mem_filter.mp hS).2.2
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by linarith) (by linarith) hSk)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hparseval : ∑ S : Finset (Fin n), ∑ a : G, (coeff S a) ^ 2 = 1 := by
            rw [Finset.sum_comm]
            have hpar_a : ∀ a : G,
                ∑ S : Finset (Fin n), (coeff S a) ^ 2 =
                  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n,
                    (indVec a (((List.finRange (j.1 + 1)).map fun i =>
                      B.blockFn ⟨i.1, lt_of_lt_of_le i.2 j.2⟩
                        ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 j.2⟩).restrict x)).prod)) ^ 2 := by
              intro a
              let f : BitString n → ℝ := fun x =>
                indVec a (((List.finRange (j.1 + 1)).map fun i =>
                  B.blockFn ⟨i.1, lt_of_lt_of_le i.2 j.2⟩
                    ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 j.2⟩).restrict x)).prod)
              have hsq_c : ∀ S : Finset (Fin n),
                  (coeff S a) ^ 2 =
                    ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
                      ∑ x : BitString n, ∑ y : BitString n,
                        f x * f y * (chi ℝ S x * chi ℝ S y) := by
                intro S
                have hc_eq : coeff S a =
                    ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, f x * chi ℝ S x := by
                  simp only [coeff, prefixBlockFourier_apply, one_mul, f]
                rw [hc_eq, sq]
                calc (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, f x * chi ℝ S x) *
                      (((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n, f y * chi ℝ S y)
                    = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
                        ((∑ x : BitString n, f x * chi ℝ S x) *
                          (∑ y : BitString n, f y * chi ℝ S y)) := by ring
                  _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
                        ∑ x : BitString n, ∑ y : BitString n,
                          f x * f y * (chi ℝ S x * chi ℝ S y) := by
                      congr 1
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun y _ => by ring
              simp_rw [hsq_c, ← Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; arg 2; ext x; rw [Finset.sum_comm]
              have hinner : ∀ x y : BitString n,
                  ∑ S : Finset (Fin n), f x * f y * (chi ℝ S x * chi ℝ S y) =
                    f x * f y * (if x = y then (2 : ℝ) ^ n else 0) := by
                intro x y
                rw [← Finset.mul_sum, sum_chi_mul_chi]
                simp [Fintype.card_fin]
              simp_rw [hinner]
              have hdiag_x : ∀ x : BitString n,
                  ∑ y : BitString n, f x * f y * (if x = y then (2 : ℝ) ^ n else 0) =
                    (f x) ^ 2 * (2 : ℝ) ^ n := by
                intro x
                rw [Finset.sum_eq_single x]
                · simp [sq]
                · intro y _ hy; simp [hy.symm]
                · intro hx; exact absurd (Finset.mem_univ x) hx
              simp_rw [hdiag_x, ← Finset.sum_mul]
              dsimp only [f]
              field_simp
            simp_rw [hpar_a, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            have hsum_a : ∀ x : BitString n,
                ∑ a : G, (indVec a (((List.finRange (j.1 + 1)).map fun i =>
                  B.blockFn ⟨i.1, lt_of_lt_of_le i.2 j.2⟩
                    ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 j.2⟩).restrict x)).prod)) ^ 2 = 1 := by
              intro x
              set g := ((List.finRange (j.1 + 1)).map fun i =>
                B.blockFn ⟨i.1, lt_of_lt_of_le i.2 j.2⟩
                  ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 j.2⟩).restrict x)).prod
              rw [Finset.sum_eq_single g]
              · simp [indVec_apply]
              · intro a _ ha; simp [indVec_apply, ha.symm]
              · intro hg; exact absurd (Finset.mem_univ g) hg
            simp_rw [hsum_a]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
              inv_mul_cancel₀ (by positivity)]
          have hsub_le : ∑ S ∈ Cj, ∑ a : G, (coeff S a) ^ 2 ≤ 1 := by
            rw [← hparseval]
            exact Finset.sum_le_univ_sum_of_nonneg fun S =>
              Finset.sum_nonneg fun a _ => sq_nonneg _
          exact h1.trans (by
            simpa using mul_le_mul_of_nonneg_right hsub_le (pow_nonneg (by linarith) k))
        have herr_le :
            ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
              (∑ a : G, coeff S₁ a * coeff S₂ a) *
                ((bias D (symmDiff S₁ S₂) *
                  (∑ t : BitString n, (T t).toReal * survInd (S₁ ∪ S₂) t)) -
                  (if S₁ = S₂ then (1 - p) ^ S₁.card else 0)) ≤
            (4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k) ^ 2 * (γD + δT) := by
          calc _ ≤ ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
                |(∑ a : G, coeff S₁ a * coeff S₂ a)| * (γD + δT) := by
                refine Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => ?_
                refine (le_abs_self _).trans ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hdiff_pair S₁ hS₁ S₂ hS₂).2 (abs_nonneg _)
            _ ≤ ∑ S₁ ∈ Cj, ∑ S₂ ∈ Cj,
                ((∑ a : G, |coeff S₁ a|) * (∑ a : G, |coeff S₂ a|)) * (γD + δT) := by
                refine Finset.sum_le_sum fun S₁ _ => Finset.sum_le_sum fun S₂ _ => ?_
                refine mul_le_mul_of_nonneg_right ?_ (by linarith)
                calc |∑ a : G, coeff S₁ a * coeff S₂ a|
                    ≤ ∑ a : G, |coeff S₁ a| * |coeff S₂ a| := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun a _ => by rw [abs_mul])
                  _ ≤ (∑ a : G, |coeff S₁ a|) * (∑ a : G, |coeff S₂ a|) := by
                      rw [Finset.sum_mul_sum]
                      refine Finset.sum_le_sum fun a _ => ?_
                      exact Finset.single_le_sum
                        (f := fun b : G => |coeff S₁ a| * |coeff S₂ b|)
                        (fun b _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
                        (Finset.mem_univ a)
            _ = (∑ S ∈ Cj, ∑ a : G, |coeff S a|) ^ 2 * (γD + δT) := by
                simp_rw [← Finset.sum_mul]
                rw [sq, Finset.sum_mul_sum]
            _ ≤ (4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k) ^ 2 * (γD + δT) := by
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                    hL1_Cj 2) (by linarith)
        linarith
      refine (Real.sqrt_le_sqrt hsq_bound).trans ?_
      have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
        intro a b ha hb
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
      refine (hsqrt_add _ _ (pow_nonneg (by linarith) k) (by positivity)).trans ?_
      have hsqrt1 : Real.sqrt ((1 - p) ^ k) = (1 - p) ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; ring
      have hsqrt2 : Real.sqrt ((4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k) ^ 2 * (γD + δT)) =
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hsqrt1, hsqrt2]
    have hsum_cross :
        |∑ j : Fin ℓ, ∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
            (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀| ≤
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin ℓ, |∑ d : BitString n, ∑ t : BitString n, (D d).toReal * (T t).toReal *
              (crossingMat B j.1 j.2 k d t * suffixMat B j.1 d t) 1 g₀|
          ≤ ∑ _j : Fin ℓ, ((1 - p) ^ ((k : ℝ) / 2) +
              4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT)) :=
            Finset.sum_le_sum fun j _ => hcross j
        _ = (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
              4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htot := (abs_add_le _ _).trans (add_le_add hlow hsum_cross)
    have hnn : 0 ≤ 2 * m * γD * (2 * C) ^ k +
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT)) := by
      have h1 : 0 ≤ (1 - p) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
      positivity
    linarith
  rw [Cslib.Probability.PMF.dist_eq]
  have hsum_all :
      ∑ g₀ : G, |(((pmfRestrict D T (uniformBits n)).map B.eval) g₀).toReal -
          (((uniformBits n).map B.eval) g₀).toReal| ≤
      2 * m * (2 * m * γD * (2 * C) ^ k +
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT))) := by
    calc ∑ g₀ : G, |(((pmfRestrict D T (uniformBits n)).map B.eval) g₀).toReal -
            (((uniformBits n).map B.eval) g₀).toReal|
        ≤ ∑ _g₀ : G, 2 * (2 * m * γD * (2 * C) ^ k +
            (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
              4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT))) :=
          Finset.sum_le_sum fun g₀ _ => hpointwise g₀
      _ = 2 * m * (2 * m * γD * (2 * C) ^ k +
            (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
              4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (γD + δT))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

/-! ### Lemma `lem:FK` (Section 2) and Lemma `lem:sbpnfp` (Section 5) -/

/-- Exact distributional identity: for `p ≥ 2`, XORing any distribution `D` with `biasedNoise n p`
(`N_p`) equals `pmfRestrict D (bernoulliBits n (2 / p)) (uniformBits n)`. -/
theorem pmfXor_biasedNoise_eq_pmfRestrict {n p : ℕ} (hp : 2 ≤ p) (D : PMF (BitString n)) :
    pmfXor D (biasedNoise n p) =
      pmfRestrict D (bernoulliBits n (2 / (p : ℝ))) (uniformBits n) := by
  suffices hnoise :
      biasedNoise n p =
        (bernoulliBits n (2 / (p : ℝ))).bind fun t =>
          (uniformBits n).map fun u => bitAnd t u by
    ext z
    simp only [pmfXor_eq_bind, pmfRestrict_eq_bind]
    conv_lhs => rw [hnoise]
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  ext x
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2p_le1 : 2 / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]; exact_mod_cast hp
  have h1p_le1 : (p : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ p)
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, uniformBits_eq_uniformOfFintype,
    PMF.uniformOfFintype_apply,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let q2 : NNReal := ⟨min 1 (max 0 (2 / (p : ℝ))), le_min zero_le_one (le_max_left 0 _)⟩
  let q1 : NNReal := ⟨min 1 (max 0 (p : ℝ)⁻¹), le_min zero_le_one (le_max_left 0 _)⟩
  have hq2 : (q2 : ℝ) = 2 / (p : ℝ) := by
    change min 1 (max 0 (2 / (p : ℝ))) = 2 / (p : ℝ)
    rw [max_eq_right (by positivity), min_eq_right h2p_le1]
  have hq1 : (q1 : ℝ) = (p : ℝ)⁻¹ := by
    change min 1 (max 0 (p : ℝ)⁻¹) = (p : ℝ)⁻¹
    rw [max_eq_right (by positivity), min_eq_right h1p_le1]
  have hinner : ∀ t : BitString n,
      (∑ u : BitString n, if x = bitAnd t u then ((2 : ENNReal) ^ n)⁻¹ else 0) =
        ∏ i : Fin n, if x i then (if t i then (2 : ENNReal)⁻¹ else 0)
          else (if t i then (2 : ENNReal)⁻¹ else 1) := by
    intro t
    have hprod_sum :
        (∏ i : Fin n, (if x i then (if t i then (2 : ENNReal)⁻¹ else 0)
            else (if t i then (2 : ENNReal)⁻¹ else 1))) =
        ∑ u : BitString n, ∏ i : Fin n,
          (if x i = (t i && u i) then (2 : ENNReal)⁻¹ else 0) := by
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        if x i = (t i && b) then (2 : ENNReal)⁻¹ else 0)]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases x i <;> cases t i <;> simp [ENNReal.mul_inv_cancel]
    rw [hprod_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : x = bitAnd t u
    · simp only [h, ↓reduceIte]
      have hall : ∀ i : Fin n, bitAnd t u i = (t i && u i) := fun _ => rfl
      simp only [hall, ↓reduceIte]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, x i ≠ (t i && u i) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hcast2 : ((2 ^ n : ℕ) : ENNReal) = (2 : ENNReal) ^ n := by norm_cast
  simp_rw [hcast2, hinner, bernoulliBits_apply n (2 / (p : ℝ))]
  have hcomb :
      ∑ t : BitString n,
        (∏ i : Fin n, if t i then (q2 : ENNReal) else ((1 - q2 : NNReal) : ENNReal)) *
        (∏ i : Fin n, if x i then (if t i then (2 : ENNReal)⁻¹ else 0)
          else (if t i then (2 : ENNReal)⁻¹ else 1)) =
      ∏ i : Fin n, if x i then (q1 : ENNReal) else ((1 - q1 : NNReal) : ENNReal) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      (if b then (q2 : ENNReal) else ((1 - q2 : NNReal) : ENNReal)) *
      (if x i then (if b then (2 : ENNReal)⁻¹ else 0)
        else (if b then (2 : ENNReal)⁻¹ else 1)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hq2_half : (q2 : ENNReal) * (2 : ENNReal)⁻¹ = (q1 : ENNReal) := by
      have hnn : q2 * (2 : NNReal)⁻¹ = q1 := by
        ext; simp [hq2, hq1]; ring
      rw [← hnn, ENNReal.coe_mul, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    have hq2_other : (q2 : ENNReal) * (2 : ENNReal)⁻¹ + ((1 - q2 : NNReal) : ENNReal) =
        ((1 - q1 : NNReal) : ENNReal) := by
      rw [hq2_half, ← ENNReal.coe_add]
      congr 1
      ext
      have h1 : (q2 : NNReal) ≤ 1 := min_le_left _ _
      have h2 : (q1 : NNReal) ≤ 1 := min_le_left _ _
      simp [NNReal.coe_sub h1, NNReal.coe_sub h2, hq1, hq2]
      ring
    cases x i
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, mul_one]
      exact hq2_other
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, mul_zero, add_zero]
      exact hq2_half
  rw [biasedNoise_eq_bernoulliBits, bernoulliBits_apply n (p : ℝ)⁻¹ x]
  exact hcomb.symm

/-- **Lemma `lem:FK`** (Section 2, repaired parameter `(ε / n)^{c_{G, p}}` as used in
Sections 5 & 8): for any finite group `G` (`m = |G|`), any integer `p ≥ 2`, any `ℓ, n : ℕ`,
and any `ε > 0`, there exist explicit parameters `k` and `γ > 0`
(with `log(1 / γ) = O_{G, p}(log((ℓ + 1) / ε))`) such that for EVERY `γ`-biased distribution `D`
on `BitString n`, `D ⊕ N_p` `ε`-fools every spill-free `(ℓ, 1, 0)`-block product over `G`
(and in particular every any-order length-`n` group program over `G`). -/
theorem lem_FK {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) (n ℓ : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    let m : ℝ := (Fintype.card G : ℝ)
    let k : ℕ := p * Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1)
    let C : ℝ := 2 * m ^ 2
    let γ : ℝ := (ε / (16 * m ^ 3 * ((ℓ : ℝ) + 1) * (2 * C) ^ k)) ^ 2
    0 < γ ∧
      ∀ D : PMF (BitString n), IsSmallBias γ D →
        ∀ (B : BlockProduct n ℓ 1 0 G),
          (∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) →
          FoolsFn (pmfXor D (biasedNoise n p)) ε B.eval := by
  classical
  intro m k C γ
  have hm1 : 1 ≤ m := by
    dsimp [m]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G))
  have hC2 : 2 ≤ C := by dsimp [C]; nlinarith
  have hC_pos : 0 < C := by linarith
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hγ_pos : 0 < γ := by positivity
  refine ⟨hγ_pos, fun D hD B hconst => ?_⟩
  simp only [foolsFn_iff]
  by_cases hε1 : 1 ≤ ε
  · refine le_trans ?_ hε1
    rw [Cslib.Probability.PMF.dist_eq]
    have hsum : ∑ a : G, |(((pmfXor D (biasedNoise n p)).map B.eval) a).toReal -
        (((uniformBits n).map B.eval) a).toReal| ≤ 2 := by
      calc ∑ a : G, |(((pmfXor D (biasedNoise n p)).map B.eval) a).toReal -
              (((uniformBits n).map B.eval) a).toReal|
          ≤ ∑ a : G, ((((pmfXor D (biasedNoise n p)).map B.eval) a).toReal +
              (((uniformBits n).map B.eval) a).toReal) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h1 : 0 ≤ (((pmfXor D (biasedNoise n p)).map B.eval) a).toReal :=
              ENNReal.toReal_nonneg
            have h2 : 0 ≤ (((uniformBits n).map B.eval) a).toReal := ENNReal.toReal_nonneg
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
        _ = 1 + 1 := by
            rw [Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal,
              Cslib.Probability.PMF.sum_toReal]
        _ = 2 := by norm_num
    linarith
  · push Not at hε1
    rw [pmfXor_biasedNoise_eq_pmfRestrict hp D]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h2p0 : 0 ≤ 2 / (p : ℝ) := by positivity
    have h2p1 : 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp)
    have hDK : IsKWiseSmallBias (2 * (k + 1)) γ D := fun S hS _ => hD S hS
    have hTB : IsAlmostKWiseBernoulli (2 * (k + 1)) (2 / (p : ℝ)) 0
        (bernoulliBits n (2 / (p : ℝ))) := fun S _ => by simp
    have hfk := forbes_kelley_block_product B hconst k h2p0 h2p1 hγ_pos.le le_rfl hDK hTB
    dsimp only at hfk
    simp only [Nat.cast_one, max_self, mul_one, add_zero] at hfk
    refine hfk.trans ?_
    set A : ℝ := 16 * m ^ 3 * ((ℓ : ℝ) + 1) * (2 * C) ^ k
    have hA_pos : 0 < A := by positivity
    have hsqrtγ : Real.sqrt γ = ε / A := by
      dsimp [γ, A]
      rw [Real.sqrt_sq (by positivity)]
    have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
    have h1 : m * (2 * m * γ * (2 * C) ^ k) ≤ ε / 4 := by
      have hA_ge : 1 ≤ A := by
        have h2Ck : 1 ≤ (2 * C) ^ k := one_le_pow₀ (by linarith)
        have h16 : (16 : ℝ) ≤ 16 * m ^ 3 * ((ℓ : ℝ) + 1) := by nlinarith
        dsimp [A]; nlinarith
      have hγ_le : γ ≤ ε / A := by
        dsimp [γ]
        have hle1 : ε / A ≤ 1 := (div_le_one hA_pos).mpr (by linarith)
        nlinarith [div_nonneg hε0.le hA_pos.le]
      have hmul : m * (2 * m * γ * (2 * C) ^ k) ≤ m * (2 * m * (ε / A) * (2 * C) ^ k) := by
        gcongr
      refine hmul.trans ?_
      have hsimp : m * (2 * m * (ε / A) * (2 * C) ^ k) = ε / (8 * m * ((ℓ : ℝ) + 1)) := by
        dsimp [A]; field_simp; ring
      rw [hsimp]
      exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by nlinarith)
    have h2 : m * ((ℓ : ℝ) * (1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2)) ≤ ε / 4 := by
      by_cases hp2 : p = 2
      · have hzero : 1 - 2 / (p : ℝ) = 0 := by rw [hp2]; norm_num
        rw [hzero]
        have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
          have hlog : 0 < Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1 := by
            have harg : 1 ≤ 4 * m * ((ℓ : ℝ) + 1) / ε :=
              (one_le_div hε0).mpr (by nlinarith)
            linarith [Real.log_nonneg harg]
          have hceil : 1 ≤ Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog).ne'
          have hk1 : 1 ≤ k := by dsimp [k]; nlinarith
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        rw [Real.zero_rpow hk_pos.ne', mul_zero, mul_zero]; positivity
      · have h12p_pos : 0 < 1 - 2 / (p : ℝ) := by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          have hlt : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
          linarith
        have hexp_le : (1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2) ≤ Real.exp (-(k : ℝ) / (p : ℝ)) := by
          have h1 : 1 - 2 / (p : ℝ) ≤ Real.exp (-(2 / (p : ℝ))) := by
            linarith [Real.add_one_le_exp (-(2 / (p : ℝ)))]
          calc (1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2)
              ≤ (Real.exp (-(2 / (p : ℝ)))) ^ ((k : ℝ) / 2) :=
                Real.rpow_le_rpow h12p_pos.le h1 (by positivity)
            _ = Real.exp (-(2 / (p : ℝ)) * ((k : ℝ) / 2)) := (Real.exp_mul _ _).symm
            _ = Real.exp (-(k : ℝ) / (p : ℝ)) := by congr 1; ring
        have hk_ge : Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) ≤ (k : ℝ) / (p : ℝ) := by
          have hceil : Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1 ≤
              (Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1) : ℝ) := Nat.le_ceil _
          have hk_eq : (k : ℝ) / (p : ℝ) =
              (Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1) : ℝ) := by
            dsimp [k]; push_cast; field_simp [hp_pos.ne']
          linarith
        have hexp_bound : Real.exp (-(k : ℝ) / (p : ℝ)) ≤ ε / (4 * m * ((ℓ : ℝ) + 1)) := by
          have hneg : -(k : ℝ) / (p : ℝ) ≤ -Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) := by
            rw [neg_div]; exact neg_le_neg hk_ge
          have h1 : Real.exp (-(k : ℝ) / (p : ℝ)) ≤
              Real.exp (-Real.log (4 * m * ((ℓ : ℝ) + 1) / ε)) :=
            Real.exp_le_exp.mpr hneg
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
          exact h1
        have hmul : m * ((ℓ : ℝ) * (1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2)) ≤
            m * (((ℓ : ℝ) + 1) * (ε / (4 * m * ((ℓ : ℝ) + 1)))) := by
          have hle1 : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
          have hle2 : (1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2) ≤ ε / (4 * m * ((ℓ : ℝ) + 1)) :=
            hexp_le.trans hexp_bound
          gcongr
        refine hmul.trans_eq ?_
        field_simp
    have h3 : m * ((ℓ : ℝ) * (4 * m ^ 2 * (2 : ℝ) ^ 1 * C ^ k * Real.sqrt γ)) ≤ ε / 2 := by
      rw [hsqrtγ]
      have hCk : C ^ k ≤ (2 * C) ^ k := pow_le_pow_left₀ hC_pos.le (by linarith) k
      have hle : m * ((ℓ : ℝ) * (4 * m ^ 2 * (2 : ℝ) ^ 1 * C ^ k * (ε / A))) ≤
          m * (((ℓ : ℝ) + 1) * (8 * m ^ 2 * (2 * C) ^ k * (ε / A))) := by
        have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
        have h2 : 4 * m ^ 2 * (2 : ℝ) ^ 1 * C ^ k ≤ 8 * m ^ 2 * (2 * C) ^ k := by
          have : 4 * m ^ 2 * (2 : ℝ) ^ 1 = 8 * m ^ 2 := by ring
          rw [this]; gcongr
        gcongr
      refine hle.trans_eq ?_
      dsimp [A]; field_simp; ring
    change m * (2 * m * γ * (2 * C) ^ k +
      (ℓ : ℝ) * ((1 - 2 / (p : ℝ)) ^ ((k : ℝ) / 2) +
        4 * m ^ 2 * (2 : ℝ) ^ 1 * C ^ k * Real.sqrt γ)) ≤ ε
    linarith

/-- **Lemma `lem:sbpnfp`** (Section 5): for any finite group `G` (`m = |G|`), any `n, ℓ, w : ℕ`,
and any `ε ∈ (0, 1]`, there exist explicit generators `gD : BitString sD → BitString n` and
`gT : BitString sT → BitString n` (where `genDist gT` is `δ`-almost `2(k + w)`-wise
`(1 / 4)`-biased and `genDist gD` is `2(k + w)`-wise `δ`-biased) with total seed length
`sD + sT = O_m((log((ℓ + 1) / ε) + w) * log(w + 2) + log log(n + 2))` such that
`pmfRestrict (genDist gD) (genDist gT) (uniformBits n)` `ε`-fools every spill-free
`(ℓ, w, 0)`-block product over `G`. -/
theorem lem_sbpnfp {G : Type*} [Group G] [Fintype G]
    (n ℓ w : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let m : ℝ := (Fintype.card G : ℝ)
    let k : ℕ := 8 * Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1)
    let C : ℝ := 2 * m ^ 2 * (max 1 w : ℝ)
    let δ : ℝ := (ε / (32 * m ^ 3 * ((ℓ : ℝ) + 1) * (2 : ℝ) ^ w * (2 * C) ^ k)) ^ 2
    let K : ℕ := 2 * (k + w)
    let dD : ℕ := max 1 (Nat.clog 2 (n + 1))
    let rD : ℕ := max 1 (Nat.clog 2 (K * dD + 1) + Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    let dT : ℕ := max 1 (Nat.clog 2 (n * 2 + 1))
    let rT : ℕ := max 1 ((K * 2 + 1) / 2 + Nat.clog 2 (K * 2 * dT + 1) +
      Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    ∃ (gD : BitString (2 * rD) → BitString n) (gT : BitString (2 * rT) → BitString n),
      IsKWiseSmallBias K δ (genDist gD) ∧
      IsAlmostKWiseBernoulli K (1 / 4) δ (genDist gT) ∧
      ∀ (B : BlockProduct n ℓ w 0 G),
        (∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) →
        FoolsFn (pmfRestrict (genDist gD) (genDist gT) (uniformBits n)) ε B.eval := by
  classical
  intro m k C δ K dD rD dT rT
  have hm1 : 1 ≤ m := by
    dsimp [m]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G))
  have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
  have hw1 : (1 : ℝ) ≤ (max 1 w : ℝ) := by exact_mod_cast le_max_left 1 w
  have hC2 : 2 ≤ C := by dsimp [C]; nlinarith
  have hC_pos : 0 < C := by linarith
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨gD, hgD⟩ := exists_kWiseSmallBias_generator n K rD (le_max_left _ _)
  have hgD_δ : IsKWiseSmallBias K δ (genDist gD) := by
    intro S hS hSK
    refine (hgD S hS hSK).trans ?_
    have hKd : ((K * dD - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) := by
      have h1 : K * dD - 1 ≤ K * dD + 1 := by omega
      have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (K * dD + 1)
      exact_mod_cast h1.trans h2
    have hinv : 1 / δ ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by
      have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / δ) ≤ 2 ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by
        have := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / δ) + 1); omega
      exact h1.trans (by exact_mod_cast h2)
    have hpow : (2 : ℝ) ^ Nat.clog 2 (K * dD + 1) * (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) ≤
        (2 : ℝ) ^ rD := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp [rD]; omega)
    rw [div_le_iff₀ (by positivity)]
    have hmul : ((K * dD - 1 : ℕ) : ℝ) * (1 / δ) ≤ (2 : ℝ) ^ rD :=
      (mul_le_mul hKd hinv (by positivity) (by positivity)).trans hpow
    have := mul_le_mul_of_nonneg_left hmul hδ_pos.le
    have hcancel : δ * (((K * dD - 1 : ℕ) : ℝ) * (1 / δ)) = ((K * dD - 1 : ℕ) : ℝ) := by
      field_simp [hδ_pos.ne']
    linarith
  obtain ⟨gT, hgT⟩ := claim_almost_indept_w_marginals n K 2 hδ_pos
  have hgT' : IsAlmostKWiseBernoulli K (1 / 4) δ (genDist gT) := by
    have h2 : ((2 : ℝ) ^ (-(2 : ℤ))) = 1 / 4 := by norm_num
    simpa [h2] using hgT
  refine ⟨gD, gT, hgD_δ, hgT', fun B hconst => ?_⟩
  simp only [foolsFn_iff]
  have hfk := forbes_kelley_block_product B hconst k (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) hδ_pos.le hδ_pos.le hgD_δ hgT'
  dsimp only at hfk
  refine hfk.trans ?_
  set A : ℝ := 32 * m ^ 3 * ((ℓ : ℝ) + 1) * (2 : ℝ) ^ w * (2 * C) ^ k
  have hA_pos : 0 < A := by positivity
  have hA_ge : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * C) ^ k := one_le_pow₀ (by linarith)
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ w * (2 * C) ^ k := by nlinarith
    have h3 : (32 : ℝ) ≤ 32 * m ^ 3 * ((ℓ : ℝ) + 1) := by nlinarith
    dsimp [A]; nlinarith
  have hsqrt2δ : Real.sqrt (δ + δ) ≤ 2 * (ε / A) := by
    have hle : δ + δ ≤ (2 * (ε / A)) ^ 2 := by
      dsimp [δ, A]; ring_nf; nlinarith [sq_nonneg (ε / A)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
  have h1 : m * (2 * m * δ * (2 * C) ^ k) ≤ ε / 4 := by
    have hδ_le : δ ≤ ε / A := by
      dsimp [δ]
      have hle1 : ε / A ≤ 1 := (div_le_one hA_pos).mpr (by linarith)
      nlinarith [div_nonneg hε0.le hA_pos.le]
    have hmul : m * (2 * m * δ * (2 * C) ^ k) ≤ m * (2 * m * (ε / A) * (2 * C) ^ k) := by gcongr
    refine hmul.trans ?_
    have hsimp : m * (2 * m * (ε / A) * (2 * C) ^ k) =
        ε / (16 * m * ((ℓ : ℝ) + 1) * (2 : ℝ) ^ w) := by
      dsimp [A]; field_simp; ring
    rw [hsimp]
    have h2w : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
    have hml : (1 : ℝ) ≤ m * ((ℓ : ℝ) + 1) := by nlinarith
    exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by nlinarith)
  have h2 : m * ((ℓ : ℝ) * (1 - (1 / 4 : ℝ)) ^ ((k : ℝ) / 2)) ≤ ε / 4 := by
    have hexp_le : (1 - (1 / 4 : ℝ)) ^ ((k : ℝ) / 2) ≤ Real.exp (-(k : ℝ) / 8) := by
      have hle : (1 - (1 / 4 : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      calc (1 - (1 / 4 : ℝ)) ^ ((k : ℝ) / 2)
          ≤ (Real.exp (-(1 / 4 : ℝ))) ^ ((k : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) hle (by positivity)
        _ = Real.exp (-(1 / 4 : ℝ) * ((k : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(k : ℝ) / 8) := by congr 1; ring
    have hk_ge : Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) ≤ (k : ℝ) / 8 := by
      have hceil : Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1 ≤
          (Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1) : ℝ) := Nat.le_ceil _
      have hk_eq : (k : ℝ) / 8 = (Nat.ceil (Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) + 1) : ℝ) := by
        dsimp [k]; push_cast; ring
      linarith
    have hexp_b : Real.exp (-(k : ℝ) / 8) ≤ ε / (4 * m * ((ℓ : ℝ) + 1)) := by
      have h := Real.exp_le_exp.mpr
        (show -(k : ℝ) / 8 ≤ -Real.log (4 * m * ((ℓ : ℝ) + 1) / ε) by linarith)
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h
    have hmul : m * ((ℓ : ℝ) * (1 - (1 / 4 : ℝ)) ^ ((k : ℝ) / 2)) ≤
        m * (((ℓ : ℝ) + 1) * (ε / (4 * m * ((ℓ : ℝ) + 1)))) := by
      have hle1 : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
      have hle2 := hexp_le.trans hexp_b
      gcongr
    refine hmul.trans_eq ?_
    field_simp
  have h3 : m * ((ℓ : ℝ) * (4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (δ + δ))) ≤ ε / 2 := by
    have hCk : C ^ k ≤ (2 * C) ^ k := pow_le_pow_left₀ hC_pos.le (by linarith) k
    have hle : m * ((ℓ : ℝ) * (4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k * Real.sqrt (δ + δ))) ≤
        m * (((ℓ : ℝ) + 1) * (4 * m ^ 2 * (2 : ℝ) ^ w * (2 * C) ^ k * (2 * (ε / A)))) := by
      have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
      gcongr
    refine hle.trans ?_
    have hsimp : m * (((ℓ : ℝ) + 1) * (4 * m ^ 2 * (2 : ℝ) ^ w * (2 * C) ^ k * (2 * (ε / A)))) =
        ε / 4 := by
      dsimp [A]; field_simp; ring
    linarith
  linarith

end Papers.arxiv_2506_01832
