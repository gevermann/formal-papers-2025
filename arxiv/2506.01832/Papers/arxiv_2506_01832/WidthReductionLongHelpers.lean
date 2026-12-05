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

This module completes Section 6 of Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for
non-commutative programs* (`arXiv:2506.01832`):

* `exists_almostKWiseBernoulli_sharp`: sharp MRT19 Claim 3.7 (`claim:almost-indept-w-marginals`),
  producing a `δ`-almost `k`-wise independent `Ber(2^(-r))` distribution on `BitString n` with seed
  length `O(k + log(1 / δ) + log(k * r) + log log(n * r))` (avoiding the `k * r` term via the
  bounded `L₁` Fourier norm of `AND_r`).
* `lem_1bit_product` (`lem:1bit-product`): under `δ`-almost `k`-wise independent `D ~ U_n` and
  `T ~ Ber(p)` with `p ≈ 2^(-25 * w) * θ^3`, any `(ℓ, 3 * w, 2 * L)`-block product with
  `ℓ ≤ 2^(45 * w) * θ⁻¹^5` and at least `2^(30 * w) * θ⁻¹^5` blocks non-constant under a map `φ`
  restricts with probability at least `1 - (1 / 2) ^ L` to a `(keep.card, 1, 3 * L)`-block product
  having at least `2^(2 * w - 7) * θ⁻¹^2` non-constant blocks under `φ`.
* `thm_width_reduction` (`thm:width-reduction`): combining `lem_1bit_product`,
  `claim_long_prod_small_bias_eps`, `exists_almostKWiseIndep_generator`, and
  `exists_almostKWiseBernoulli_sharp`, any PRG `P₁` that `ε`-fools `(ℓ', 1, 3 * L)`-block products
  over a `θ`-mixing group `G` lifts to a PRG `P_long = D + T ∧ P₁` with seed overhead
  `O(L + w + log(1 / θ) + log log n)` (when `w ≥ log₂(1 / θ)`) that fools every irreducible
  representation `ρ_c` of `G` on long `(ℓ, 3 * w, 2 * L)`-block products.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Sharp MRT19 Claim 3.7: `δ`-almost `k`-wise `Ber(2^(-r))` without `k * r` seed factor -/

private lemma bernoulliBits_eq_map_andMap (n r : ℕ) :
    (uniformBits (n * r)).map
        (fun u : BitString (n * r) => fun i : Fin n =>
          decide (∀ j : Fin r, u (finProdFinEquiv (i, j)) = true)) =
      bernoulliBits n ((2 : ℝ) ^ (-(r : ℤ))) := by
  classical
  let e : Fin n × Fin r ≃ Fin (n * r) := finProdFinEquiv
  let andMap (u : BitString (n * r)) : BitString n :=
    fun i => decide (∀ j : Fin r, u (e (i, j)) = true)
  ext y
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ u : BitString (n * r),
        if y = andMap u then (uniformBits (n * r)) u else 0) =
      ((Finset.univ.filter fun u : BitString (n * r) => andMap u = y).card : ENNReal) /
        (2 : ENNReal) ^ (n * r) := by
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hfilt : (∑ u : BitString (n * r),
        if y = andMap u then ((2 : ENNReal) ^ (n * r))⁻¹ else 0) =
      ∑ u ∈ Finset.univ.filter fun u : BitString (n * r) => andMap u = y,
        ((2 : ENNReal) ^ (n * r))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by
        simp only [eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  trans ((Finset.univ.filter fun u : BitString (n * r) => andMap u = y).card : ENNReal) /
      (2 : ENNReal) ^ (n * r)
  · rw [← hsum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> rfl
  let eMat : BitString (n * r) ≃ (Fin n → BitString r) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry (Fin n) (Fin r) Bool)
  let S (i : Fin n) : Finset (BitString r) :=
    Finset.univ.filter fun v : BitString r => decide (∀ j : Fin r, v j = true) = y i
  have hcard : (Finset.univ.filter fun u : BitString (n * r) => andMap u = y).card =
      ∏ i : Fin n, if y i then 1 else 2 ^ r - 1 := by
    have hbij : (Finset.univ.filter fun u : BitString (n * r) => andMap u = y).card =
        (Finset.univ.filter fun M : Fin n → BitString r =>
          ∀ i : Fin n, M i ∈ S i).card := by
      refine Finset.card_bij (fun u _ => eMat u) ?_ ?_ ?_
      · intro u hu
        have huy : andMap u = y := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [eMat, andMap] using congrFun huy i
      · intro u₁ _ u₂ _ h; exact eMat.injective h
      · intro M hM
        refine ⟨eMat.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eMat.apply_symm_apply M⟩
        funext i
        have hi := (Finset.mem_filter.mp ((Finset.mem_filter.mp hM).2 i)).2
        simpa [eMat, andMap] using hi
    rw [hbij]
    have hpi : (Finset.univ.filter fun M : Fin n → BitString r => ∀ i, M i ∈ S i) =
        Fintype.piFinset S := by
      ext M; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hy : y i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString r))) (p := fun v => ∀ j : Fin r, v j = true)
      have h1 : (Finset.univ.filter fun v : BitString r => ∀ j : Fin r, v j = true).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨fun _ => true, by ext v; simp [funext_iff]⟩
      have h2 : (Finset.univ.filter fun v : BitString r => ¬ ∀ j : Fin r, v j = true) = S i := by
        ext v; simp [S, hy]
      rw [h1, h2] at htot
      have hcard_u : (Finset.univ : Finset (BitString r)).card = 2 ^ r := by simp
      omega
    · simp only [↓reduceIte]
      rw [Finset.card_eq_one]
      exact ⟨fun _ => true, by ext v; simp [S, hy, funext_iff]⟩
  rw [hcard, bernoulliBits_apply n ((2 : ℝ) ^ (-(r : ℤ))) y]
  let p : NNReal := ⟨min 1 (max 0 ((2 : ℝ) ^ (-(r : ℤ)))), le_min zero_le_one (le_max_left 0 _)⟩
  have hp_eq : p = ((2 : NNReal) ^ r)⁻¹ := by
    ext
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
    have h1 : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    change min 1 (max 0 ((2 : ℝ) ^ (-(r : ℤ)))) = ((((2 : NNReal) ^ r)⁻¹ : NNReal) : ℝ)
    rw [max_eq_right h0, min_eq_right h1, zpow_neg, zpow_natCast]
    push_cast; rfl
  change ((∏ i : Fin n, if y i then 1 else 2 ^ r - 1 : ℕ) : ENNReal) / (2 : ENNReal) ^ (n * r) =
    ∏ i : Fin n, if y i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)
  rw [hp_eq]
  have hden : (2 : ENNReal) ^ (n * r) = ∏ _i : Fin n, (2 : ENNReal) ^ r := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hden, Nat.cast_prod, div_eq_mul_inv, ENNReal.prod_inv_distrib
    (fun _ _ _ _ _ => Or.inl (pow_ne_zero r (by norm_num))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2r_ne : ((2 : NNReal) ^ r : NNReal) ≠ 0 := pow_ne_zero r (by norm_num)
  cases y i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : (1 - ((2 : NNReal) ^ r)⁻¹ : NNReal) =
        ((2 ^ r - 1 : ℕ) : NNReal) / ((2 : NNReal) ^ r) := by
      rw [eq_div_iff h2r_ne, tsub_mul, one_mul, inv_mul_cancel₀ h2r_ne]
      apply NNReal.eq
      simp [NNReal.coe_sub (one_le_pow₀ (by norm_num : (1 : NNReal) ≤ 2))]
    rw [hnn, ENNReal.coe_div h2r_ne, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat,
      div_eq_mul_inv]
  · simp only [↓reduceIte, Nat.cast_one, one_mul]
    rw [ENNReal.coe_inv h2r_ne, ENNReal.coe_pow, ENNReal.coe_ofNat]

private lemma indicator_andMap_eq {n r : ℕ} (i : Fin n) (b : Bool) (u : BitString (n * r)) :
    let e : Fin n × Fin r ≃ Fin (n * r) := finProdFinEquiv
    let coeff (b : Bool) (A : Finset (Fin r)) : ℝ :=
      if b = true then ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card
      else (if A = ∅ then 1 else 0) - ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card
    (if decide (∀ j : Fin r, u (e (i, j)) = true) = b then (1 : ℝ) else 0) =
      ∑ A : Finset (Fin r), coeff b A * chi ℝ (A.image fun j => e (i, j)) u := by
  classical
  intro e coeff
  have htrue :
      (if ∀ j : Fin r, u (e (i, j)) = true then (1 : ℝ) else 0) =
      ∑ A : Finset (Fin r), (((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card) *
        chi ℝ (A.image fun j => e (i, j)) u := by
    have hprod :
        (if ∀ j : Fin r, u (e (i, j)) = true then (1 : ℝ) else 0) =
        ∏ j : Fin r, ((1 : ℝ) + (-1 : ℝ) * signVal (u (e (i, j)))) / 2 := by
      by_cases hall : ∀ j : Fin r, u (e (i, j)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        symm
        refine Finset.prod_eq_one fun j _ => ?_
        simp [hall j, signVal]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        push Not at hall
        rcases hall with ⟨j, hj⟩
        have hfalse : u (e (i, j)) = false := by cases h : u (e (i, j)) <;> simp_all
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hfalse, signVal]
    rw [hprod]
    have hpull : (∏ j : Fin r, ((1 : ℝ) + (-1 : ℝ) * signVal (u (e (i, j)))) / 2) =
        ((2 : ℝ) ^ r)⁻¹ * ∏ j : Fin r, ((1 : ℝ) + (-1 : ℝ) * signVal (u (e (i, j)))) := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← inv_pow, mul_comm]
    rw [hpull, Finset.prod_one_add, Finset.mul_sum]
    have hpow_univ : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by
      ext A; simp
    rw [hpow_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, chi_eq_prod_signVal]
    have hinj : Function.Injective (fun j : Fin r => e (i, j)) := fun j₁ j₂ h =>
      congrArg Prod.snd (e.injective h)
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    ring
  cases b
  · have hfalse_eq :
        (if decide (∀ j : Fin r, u (e (i, j)) = true) = false then (1 : ℝ) else 0) =
        1 - (if ∀ j : Fin r, u (e (i, j)) = true then (1 : ℝ) else 0) := by
      by_cases hall : ∀ j : Fin r, u (e (i, j)) = true <;> simp [hall]
    rw [hfalse_eq, htrue]
    simp only [coeff, Bool.false_eq_true, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hdelta : ∑ A : Finset (Fin r),
        (if A = ∅ then (1 : ℝ) else 0) * chi ℝ (A.image fun j => e (i, j)) u = 1 := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
      · simp [chi]
      · intro A _ hA; simp [hA]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hdelta.symm
  · simpa [coeff] using htrue

private lemma dist_map_andMap_restrict_le {n k r : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {D : PMF (BitString (n * r))} (hD : IsKWiseSmallBias (k * r) γ D)
    {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    let andMap (u : BitString (n * r)) : BitString n :=
      fun i => decide (∀ j : Fin r, u (finProdFinEquiv (i, j)) = true)
    dist ((D.map andMap).map S.restrict)
      ((bernoulliBits n ((2 : ℝ) ^ (-(r : ℤ)))).map S.restrict) ≤
      (2 : ℝ) ^ (2 * k) * γ / 2 := by
  classical
  intro andMap
  let e : Fin n × Fin r ≃ Fin (n * r) := finProdFinEquiv
  let coeff (b : Bool) (A : Finset (Fin r)) : ℝ :=
    if b = true then ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card
    else (if A = ∅ then 1 else 0) - ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card
  have hsum_coeff : ∀ b : Bool, ∑ A : Finset (Fin r), |coeff b A| ≤ 2 := by
    intro b
    have hpow_card : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hsum_inv : ∑ _A : Finset (Fin r), ((2 : ℝ) ^ r)⁻¹ = 1 := by
      rw [Finset.sum_const, hpow_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hne]
    cases b
    · calc ∑ A : Finset (Fin r), |coeff false A|
          ≤ ∑ A : Finset (Fin r), ((if A = ∅ then (1 : ℝ) else 0) + ((2 : ℝ) ^ r)⁻¹) := by
            refine Finset.sum_le_sum fun A _ => ?_
            simp only [coeff, Bool.false_eq_true, ↓reduceIte]
            calc |(if A = ∅ then (1 : ℝ) else 0) - ((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card|
                ≤ |(if A = ∅ then (1 : ℝ) else 0)| + |((2 : ℝ) ^ r)⁻¹ * (-1 : ℝ) ^ A.card| :=
                  abs_sub _ _
              _ = (if A = ∅ then (1 : ℝ) else 0) + ((2 : ℝ) ^ r)⁻¹ := by
                  rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_mul,
                    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹), abs_pow,
                    abs_neg, abs_one, one_pow, mul_one]
        _ = (∑ A : Finset (Fin r), if A = ∅ then (1 : ℝ) else 0) +
              ∑ _A : Finset (Fin r), ((2 : ℝ) ^ r)⁻¹ := Finset.sum_add_distrib
        _ = 1 + 1 := by simp [hsum_inv]
        _ = 2 := by norm_num
    · have heq : ∑ A : Finset (Fin r), |coeff true A| = 1 := by
        calc ∑ A : Finset (Fin r), |coeff true A|
            = ∑ _A : Finset (Fin r), ((2 : ℝ) ^ r)⁻¹ := by
              refine Finset.sum_congr rfl fun A _ => ?_
              simp only [coeff, ↓reduceIte, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹), abs_pow,
                abs_neg, abs_one, one_pow, mul_one]
          _ = 1 := hsum_inv
      linarith
  have hpt : ∀ v : S → Bool,
      |(((D.map andMap).map S.restrict) v).toReal -
        (((uniformBits (n * r)).map andMap).map S.restrict v).toReal| ≤
        (2 : ℝ) ^ S.card * γ := by
    intro v
    have hprob : ∀ (P : PMF (BitString (n * r))),
        (((P.map andMap).map S.restrict) v).toReal =
        ∑ F : S → Finset (Fin r),
          (∏ i : S, coeff (v i) (F i)) *
            bias P (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) := by
      intro P
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      have hterm : ∀ u : BitString (n * r),
          (if v = (S.restrict ∘ andMap) u then P u else 0).toReal =
          (P u).toReal * ∑ F : S → Finset (Fin r),
            (∏ i : S, coeff (v i) (F i)) *
              chi ℝ (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) u := by
        intro u
        have hind_prod :
            (if v = (S.restrict ∘ andMap) u then (1 : ℝ) else 0) =
            ∏ i : S, if andMap u i.1 = v i then (1 : ℝ) else 0 := by
          by_cases hv : v = (S.restrict ∘ andMap) u
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
            symm
            refine Finset.prod_eq_one fun i _ => ?_
            have hi : andMap u i.1 = v i := (congrFun hv i).symm
            simp [hi]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
            have hex : ∃ i : S, andMap u i.1 ≠ v i := by
              by_contra hall; push Not at hall
              exact hv (funext fun i => (hall i).symm)
            rcases hex with ⟨i, hi⟩
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hi]
        have hstep : (if v = (S.restrict ∘ andMap) u then P u else 0).toReal =
            (P u).toReal * (if v = (S.restrict ∘ andMap) u then (1 : ℝ) else 0) := by
          split_ifs <;> simp
        rw [hstep, hind_prod]
        congr 1
        have hfac : ∀ i : S,
            (if andMap u i.1 = v i then (1 : ℝ) else 0) =
            ∑ A : Finset (Fin r), coeff (v i) A * chi ℝ (A.image fun j => e (i.1, j)) u :=
          fun i => indicator_andMap_eq i.1 (v i) u
        simp_rw [hfac]
        rw [Fintype.prod_sum (fun (i : S) (A : Finset (Fin r)) =>
          coeff (v i) A * chi ℝ (A.image fun j => e (i.1, j)) u)]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        simp_rw [chi_eq_prod_signVal]
        symm
        refine Finset.prod_biUnion fun i₁ _ i₂ _ hne => ?_
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨j₂, _, h2⟩
        exact hne (Subtype.ext (congrArg Prod.fst (e.injective h2.symm)))
      trans ∑ u : BitString (n * r), ∑ F : S → Finset (Fin r),
          (P u).toReal * ((∏ i : S, coeff (v i) (F i)) *
            chi ℝ (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) u)
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum]
        refine Eq.trans ?_ (hterm u)
        by_cases h : v = (S.restrict ∘ andMap) u <;> simp only [h, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ => ?_
      have hpull : ∑ u : BitString (n * r),
          (P u).toReal * ((∏ i : S, coeff (v i) (F i)) *
            chi ℝ (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) u) =
          (∏ i : S, coeff (v i) (F i)) *
            ∑ u : BitString (n * r), (P u).toReal *
              chi ℝ (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hpull]
      rfl
    rw [hprob D, hprob (uniformBits (n * r)), ← Finset.sum_sub_distrib]
    calc |∑ F : S → Finset (Fin r),
            ((∏ i : S, coeff (v i) (F i)) *
              bias D (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) -
             (∏ i : S, coeff (v i) (F i)) *
              bias (uniformBits (n * r))
                (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)))|
        ≤ ∑ F : S → Finset (Fin r),
            |(∏ i : S, coeff (v i) (F i)) *
              (bias D (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)) -
               bias (uniformBits (n * r))
                 (Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun F _ => by ring_nf
      _ ≤ ∑ F : S → Finset (Fin r), (∏ i : S, |coeff (v i) (F i)|) * γ := by
          refine Finset.sum_le_sum fun F _ => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          set T : Finset (Fin (n * r)) :=
            Finset.univ.biUnion fun i : S => (F i).image fun j => e (i.1, j)
          by_cases hT : T = ∅
          · rw [hT]
            have hb1 : bias D ∅ = 1 := by
              simp [bias, chi, Cslib.Probability.PMF.sum_toReal]
            have hb2 : bias (uniformBits (n * r)) ∅ = 1 := by
              simp [bias, chi, Cslib.Probability.PMF.sum_toReal]
            rw [hb1, hb2, sub_self, abs_zero]
            exact hγ
          · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
            have hTcard : T.card ≤ k * r := by
              calc T.card ≤ ∑ i : S, ((F i).image fun j => e (i.1, j)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _i : S, r := Finset.sum_le_sum fun i _ =>
                    (Finset.card_image_le).trans (by
                      have := Finset.card_le_univ (F i); simpa using this)
                _ = S.card * r := by simp
                _ ≤ k * r := Nat.mul_le_mul_right r hSk
            have hbU : bias (uniformBits (n * r)) T = 0 := by
              have h := Cslib.BitString.expect_chi (ι := Fin (n * r)) T
              simp only [hT, ↓reduceIte] at h
              rw [Fintype.expect_eq_sum_div_card] at h
              change ∑ x : BitString (n * r),
                ((PMF.uniformOfFintype (BitString (n * r))) x).toReal * chi ℝ T x = 0
              have hcast : ∑ x : BitString (n * r),
                  ((PMF.uniformOfFintype (BitString (n * r))) x).toReal * chi ℝ T x =
                  (∑ x : BitString (n * r),
                    chi ℝ T x) / (Fintype.card (BitString (n * r)) : ℝ) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun x _ => by
                  simp [PMF.uniformOfFintype_apply, div_eq_inv_mul]
              rw [hcast, h]
            rw [hbU, sub_zero]
            exact hD T hTne hTcard
      _ = (∏ i : S, ∑ A : Finset (Fin r), |coeff (v i) A|) * γ := by
          rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (i : S) (A : Finset (Fin r)) =>
            |coeff (v i) A|)]
      _ ≤ (∏ _i : S, (2 : ℝ)) * γ := by
          refine mul_le_mul_of_nonneg_right ?_ hγ
          have hple : ∀ (s : Finset S),
              (∏ i ∈ s, ∑ A : Finset (Fin r), |coeff (v i) A|) ≤ ∏ _i ∈ s, (2 : ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert x t hx ih =>
              rw [Finset.prod_insert hx, Finset.prod_insert hx]
              exact mul_le_mul (hsum_coeff (v x)) ih
                (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (by norm_num)
          exact hple Finset.univ
      _ = (2 : ℝ) ^ S.card * γ := by simp
  rw [← bernoulliBits_eq_map_andMap n r, Cslib.Probability.PMF.dist_eq]
  have hsum :
      ∑ v : S → Bool, |(((D.map andMap).map S.restrict) v).toReal -
        ((((uniformBits (n * r)).map andMap).map S.restrict) v).toReal| ≤
      (2 : ℝ) ^ (2 * k) * γ := by
    calc _ ≤ ∑ _v : S → Bool, (2 : ℝ) ^ S.card * γ :=
          Finset.sum_le_sum fun v _ => hpt v
      _ = ((2 : ℝ) ^ S.card) * ((2 : ℝ) ^ S.card * γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ (2 * S.card) * γ := by rw [two_mul, pow_add]; ring
      _ ≤ (2 : ℝ) ^ (2 * k) * γ := by
          refine mul_le_mul_of_nonneg_right ?_ hγ
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **Sharp Claim `claim:almost-indept-w-marginals`** (MRT19 Claim 3.7): for any `n, k, r` and
`δ > 0`, there is an explicit generator `g : BitString (2 * s) → BitString n` with seed length
`2 * s = O(k + log(1 / δ) + log(k * r) + log log(n * r))` (independent of `k * r` linearly!)
whose output distribution is `δ`-almost `k`-wise independent with marginal `2 ^ (-r)`. -/
theorem exists_almostKWiseBernoulli_sharp (n k r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let d := max 1 (Nat.clog 2 (n * r + 1))
    let s := max 1 (2 * k + Nat.clog 2 (k * r * d + 1) + Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    ∃ g : BitString (2 * s) → BitString n,
      IsAlmostKWiseBernoulli k ((2 : ℝ) ^ (-(r : ℤ))) δ (genDist g) := by
  classical
  intro d s
  have hs : 1 ≤ s := le_max_left _ _
  obtain ⟨g₀, hg₀⟩ := exists_kWiseSmallBias_generator (n * r) (k * r) s hs
  let andMap (u : BitString (n * r)) : BitString n :=
    fun i => decide (∀ j : Fin r, u (finProdFinEquiv (i, j)) = true)
  refine ⟨andMap ∘ g₀, fun S hSk => ?_⟩
  have hgen : genDist (andMap ∘ g₀) = (genDist g₀).map andMap := by
    simp [genDist_eq_map, PMF.map_comp]
  rw [hgen]
  have hγ0 : (0 : ℝ) ≤ ((k * r * d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ s := by positivity
  refine (dist_map_andMap_restrict_le hγ0 hg₀ hSk).trans ?_
  have hkrd : ((k * r * d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k * r * d + 1) := by
    have h1 : k * r * d - 1 ≤ k * r * d + 1 := by omega
    have h2 : k * r * d + 1 ≤ 2 ^ Nat.clog 2 (k * r * d + 1) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    exact_mod_cast h1.trans h2
  have hinv : 1 / δ ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / δ) ≤ 2 ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / δ) + 1); omega
    exact h1.trans (by exact_mod_cast h2)
  have h2s : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ Nat.clog 2 (k * r * d + 1) *
      (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) ≤ (2 : ℝ) ^ s := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [s]; omega)
  have hnum : (2 : ℝ) ^ (2 * k) * ((k * r * d - 1 : ℕ) : ℝ) * (1 / δ) ≤ (2 : ℝ) ^ s := by
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ Nat.clog 2 (k * r * d + 1) *
            (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by gcongr
      _ ≤ (2 : ℝ) ^ s := h2s
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_le_iff₀ hpow_pos]
  have hmul := mul_le_mul_of_nonneg_left hnum hδ.le
  have hcancel : δ * ((2 : ℝ) ^ (2 * k) * ((k * r * d - 1 : ℕ) : ℝ) * (1 / δ)) =
      (2 : ℝ) ^ (2 * k) * ((k * r * d - 1 : ℕ) : ℝ) := by
    field_simp [hδ.ne']
  nlinarith [mul_nonneg hδ.le hpow_pos.le]

/-! ### Independent pair distribution and expectation approximation helpers -/

/-- Independent product distribution `(D, T)` on `BitString n × BitString n`. -/
@[expose] noncomputable def pmfPair {α β : Type*} (D : PMF α) (T : PMF β) : PMF (α × β) :=
  D.bind fun d => T.map fun t => (d, t)

/-- Pointwise mass of `pmfPair D T`. -/
theorem pmfPair_apply {α β : Type*} (D : PMF α) (T : PMF β) (d : α) (t : β) :
    ((pmfPair D T) (d, t)).toReal = (D d).toReal * (T t).toReal := by
  classical
  simp only [pmfPair, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single d]
  · rw [tsum_eq_single t]
    · simp [ENNReal.toReal_mul]
    · intro t' ht'
      have hne : (d, t) ≠ (d, t') := fun h => ht' (congrArg Prod.snd h).symm
      simp [hne]
  · intro d' hd'
    convert mul_zero (D d')
    refine tsum_eq_zero_iff.mpr fun t' => ?_
    have hne : (d, t) ≠ (d', t') := fun h => hd' (congrArg Prod.fst h).symm
    simp [hne]

private lemma expect_pmf_map_restrict {n : ℕ} (P : PMF (BitString n))
    (A : Finset (Fin n)) (f : (A → Bool) → ℝ) :
    ∑ x : BitString n, (P x).toReal * f (A.restrict x) =
      ∑ a : A → Bool, ((P.map A.restrict) a).toReal * f a := by
  classical
  have hterm : ∀ a : A → Bool,
      ((P.map A.restrict) a).toReal * f a =
      ∑ x : BitString n, if a = A.restrict x then (P x).toReal * f (A.restrict x) else 0 := by
    intro a
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : a = A.restrict x
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (A.restrict x)]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Difference of expectations of a bounded function depending on `A` under two independent pairs
`pmfPair D T` and `pmfPair U B`. -/
theorem expect_pmfPair_restrict_sub_le {n : ℕ}
    (D T U B : PMF (BitString n)) (A : Finset (Fin n))
    (f : (A → Bool) → (A → Bool) → ℝ) {M δD δT : ℝ}
    (hM : 0 ≤ M) (hf : ∀ a b, |f a b| ≤ M)
    (hD : dist (D.map A.restrict) (U.map A.restrict) ≤ δD)
    (hT : dist (T.map A.restrict) (B.map A.restrict) ≤ δT) :
    |(∑ p : BitString n × BitString n,
      ((pmfPair D T) p).toReal * f (A.restrict p.1) (A.restrict p.2)) -
      (∑ p : BitString n × BitString n,
        ((pmfPair U B) p).toReal * f (A.restrict p.1) (A.restrict p.2))| ≤
      2 * M * (δD + δT) := by
  have hexp : ∀ (P Q : PMF (BitString n)),
      (∑ p : BitString n × BitString n,
        ((pmfPair P Q) p).toReal * f (A.restrict p.1) (A.restrict p.2)) =
      ∑ a : A → Bool, ∑ b : A → Bool,
        ((P.map A.restrict) a).toReal * ((Q.map A.restrict) b).toReal * f a b := by
    intro P Q
    rw [Fintype.sum_prod_type]
    have h1 : ∀ d : BitString n,
        ∑ t : BitString n, ((pmfPair P Q) (d, t)).toReal * f (A.restrict d) (A.restrict t) =
        (P d).toReal * ∑ b : A → Bool, ((Q.map A.restrict) b).toReal * f (A.restrict d) b := by
      intro d
      simp_rw [pmfPair_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      exact expect_pmf_map_restrict Q A (f (A.restrict d))
    simp_rw [h1]
    rw [expect_pmf_map_restrict P A (fun a => ∑ b : A →
      Bool, ((Q.map A.restrict) b).toReal * f a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hexp D T, hexp U B]
  let mid : ℝ := ∑ a : A → Bool, ∑ b : A → Bool,
    ((U.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b
  have h1 : |(∑ a, ∑ b, ((D.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b) -
      mid| ≤ 2 * M * δD := by
    let gD (a : A → Bool) : ℝ := ∑ b : A → Bool, ((T.map A.restrict) b).toReal * f a b
    have hfb : ∀ a : A → Bool, |gD a| ≤ M := by
      intro a
      calc |gD a| ≤ ∑ b, |((T.map A.restrict) b).toReal * f a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b, ((T.map A.restrict) b).toReal * M := Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hf a b) ENNReal.toReal_nonneg
        _ = M := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hrew : ∀ (P : PMF (BitString n)),
        (∑ a : A → Bool, ∑ b : A → Bool,
          ((P.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b) =
        ∑ a : A → Bool, ((P.map A.restrict) a).toReal * gD a := fun P => by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [gD]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    dsimp only [mid]
    rw [hrew D, hrew U, ← Finset.sum_sub_distrib]
    calc |∑ a : A → Bool,
            (((D.map A.restrict) a).toReal * gD a - ((U.map A.restrict) a).toReal * gD a)|
        ≤ ∑ a : A → Bool, |(((D.map A.restrict) a).toReal -
          ((U.map A.restrict) a).toReal) * gD a| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun a _ => by ring_nf
      _ ≤ ∑ a : A → Bool, |((D.map A.restrict) a).toReal - ((U.map A.restrict) a).toReal| * M := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hfb a) (abs_nonneg _)
      _ = 2 * M * dist (D.map A.restrict) (U.map A.restrict) := by
          rw [Cslib.Probability.PMF.dist_eq, ← Finset.sum_mul]; ring
      _ ≤ 2 * M * δD := mul_le_mul_of_nonneg_left hD (by positivity)
  have h2 : |mid -
      (∑ a, ∑ b, ((U.map A.restrict) a).toReal * ((B.map A.restrict) b).toReal * f a b)| ≤
      2 * M * δT := by
    let gT (b : A → Bool) : ℝ := ∑ a : A → Bool, ((U.map A.restrict) a).toReal * f a b
    have hfa : ∀ b : A → Bool, |gT b| ≤ M := by
      intro b
      calc |gT b| ≤ ∑ a, |((U.map A.restrict) a).toReal * f a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ((U.map A.restrict) a).toReal * M := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hf a b) ENNReal.toReal_nonneg
        _ = M := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hrew : ∀ (Q : PMF (BitString n)),
        (∑ a : A → Bool, ∑ b : A → Bool,
          ((U.map A.restrict) a).toReal * ((Q.map A.restrict) b).toReal * f a b) =
        ∑ b : A → Bool, ((Q.map A.restrict) b).toReal * gT b := fun Q => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [gT]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    dsimp only [mid]
    rw [hrew T, hrew B, ← Finset.sum_sub_distrib]
    calc |∑ b : A → Bool,
            (((T.map A.restrict) b).toReal * gT b - ((B.map A.restrict) b).toReal * gT b)|
        ≤ ∑ b : A → Bool, |(((T.map A.restrict) b).toReal -
          ((B.map A.restrict) b).toReal) * gT b| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun b _ => by ring_nf
      _ ≤ ∑ b : A → Bool, |((T.map A.restrict) b).toReal - ((B.map A.restrict) b).toReal| * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hfa b) (abs_nonneg _)
      _ = 2 * M * dist (T.map A.restrict) (B.map A.restrict) := by
          rw [Cslib.Probability.PMF.dist_eq, ← Finset.sum_mul]; ring
      _ ≤ 2 * M * δT := mul_le_mul_of_nonneg_left hT (by positivity)
  calc |(∑ a, ∑ b, ((D.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b) -
          (∑ a, ∑ b, ((U.map A.restrict) a).toReal * ((B.map A.restrict) b).toReal * f a b)|
      = |((∑ a, ∑ b, ((D.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b) - mid) +
          (mid - (∑ a, ∑ b,
            ((U.map A.restrict) a).toReal * ((B.map A.restrict) b).toReal * f a b))| := by
        ring_nf
    _ ≤ |(∑ a, ∑ b, ((D.map A.restrict) a).toReal * ((T.map A.restrict) b).toReal * f a b) - mid| +
        |mid - (∑ a, ∑ b, ((U.map A.restrict) a).toReal * ((B.map A.restrict) b).toReal * f a b)| :=
        abs_add_le _ _
    _ ≤ 2 * M * δD + 2 * M * δT := add_le_add h1 h2
    _ = 2 * M * (δD + δT) := by ring

private lemma bernoulliBits_toReal_prod {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : BitString n) :
    ((bernoulliBits n p) x).toReal = ∏ j : Fin n, if x j = true then p else 1 - p := by
  rw [bernoulliBits_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp' : min 1 (max 0 p) = p := by rw [max_eq_right hp0, min_eq_right hp1]
  cases x j
  · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal]
    let q : NNReal := ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩
    have hq1 : q ≤ 1 := NNReal.coe_le_coe.mp (min_le_left 1 (max 0 p))
    change (((1 : NNReal) - q : NNReal) : ℝ) = 1 - p
    rw [NNReal.coe_sub hq1, NNReal.coe_one]
    exact congrArg (1 - ·) hp'
  · simp only [↓reduceIte]
    change ((⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩ : NNReal) : ℝ) = p
    exact hp'

/-- Pointwise probability of `bernoulliBits n p` restricted to a coordinate subset `A`. -/
theorem bernoulliBits_map_restrict_eq {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n)) (a : A → Bool) :
    (((bernoulliBits n p).map A.restrict) a).toReal =
      ∏ j : A, if a j = true then p else 1 - p := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  trans ∑ x : BitString n, ∏ j : Fin n,
      if hj : j ∈ A then (if x j = a ⟨j, hj⟩ then (if a ⟨j, hj⟩ = true then p else 1 - p) else 0)
      else (if x j = true then p else 1 - p)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : a = A.restrict x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), bernoulliBits_toReal_prod hp0 hp1 x]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A
      · have hxj : x j = a ⟨j, hj⟩ := (congrFun h ⟨j, hj⟩).symm
        simp [hj, hxj]
      · simp [hj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ENNReal.toReal_zero]
      have hex : ∃ j : A, x j.1 ≠ a j := by
        by_contra hall; push Not at hall
        exact h (funext fun j => (hall j).symm)
      rcases hex with ⟨⟨j, hj⟩, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hj, hne]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if hj : j ∈ A then (if b = a ⟨j, hj⟩ then (if a ⟨j, hj⟩ = true then p else 1 - p) else 0)
    else (if b = true then p else 1 - p))]
  have hterm : ∀ j : Fin n,
      (∑ b : Bool,
        if hj : j ∈ A then (if b = a ⟨j, hj⟩ then (if a ⟨j, hj⟩ = true then p else 1 - p) else 0)
        else (if b = true then p else 1 - p)) =
      if hj : j ∈ A then (if a ⟨j, hj⟩ = true then p else 1 - p) else 1 := by
    intro j
    by_cases hj : j ∈ A
    · simp only [hj, ↓reduceDIte, Fintype.sum_bool]
      cases a ⟨j, hj⟩ <;> simp
    · simp only [hj, ↓reduceDIte, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      ring
  simp_rw [hterm]
  rw [← Finset.prod_subset (Finset.subset_univ A) (fun j _ hj => by simp [hj])]
  rw [← Finset.prod_attach A]
  refine Finset.prod_congr rfl fun j _ => by simp [j.2]

/-- Independence of `pmfPair (uniformBits n) (bernoulliBits n p)` across pairwise disjoint
blocks. -/
theorem expect_prod_disjoint_blocks_exact {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type*} (S : Finset ι) (blocks : ι → Finset (Fin n))
    (hdisj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ → Disjoint (blocks i₁) (blocks i₂))
    (g : ∀ i : ι, (blocks i → Bool) → (blocks i → Bool) → ℝ) :
    (∑ q : BitString n × BitString n,
        ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
          ∏ i ∈ S, g i ((blocks i).restrict q.1) ((blocks i).restrict q.2)) =
      ∏ i ∈ S, ∑ q : BitString n × BitString n,
        ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
          g i ((blocks i).restrict q.1) ((blocks i).restrict q.2) := by
  classical
  have hsingle : ∀ (A : Finset (Fin n)) (h : (A → Bool) → (A → Bool) → ℝ),
      (∑ q : BitString n × BitString n,
          ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
            h (A.restrict q.1) (A.restrict q.2)) =
      ∑ a : A → Bool, ∑ b : A → Bool,
        (((2 : ℝ) ^ A.card)⁻¹ * ∏ j : A, if b j = true then p else 1 - p) * h a b := by
    intro A h
    rw [Fintype.sum_prod_type]
    have h1 : ∀ d : BitString n,
        (∑ t : BitString n, ((pmfPair (uniformBits n) (bernoulliBits n p)) (d, t)).toReal *
          h (A.restrict d) (A.restrict t)) =
        ((uniformBits n) d).toReal *
          ∑ b : A → Bool, (((bernoulliBits n p).map A.restrict) b).toReal * h (A.restrict d) b := by
      intro d
      simp_rw [pmfPair_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      exact expect_pmf_map_restrict (bernoulliBits n p) A (h (A.restrict d))
    simp_rw [h1]
    rw [expect_pmf_map_restrict (uniformBits n) A
      (fun a => ∑ b : A → Bool, (((bernoulliBits n p).map A.restrict) b).toReal * h a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hunif : (((uniformBits n).map A.restrict) a).toReal = ((2 : ℝ) ^ A.card)⁻¹ := by
      have hhalf : uniformBits n = bernoulliBits n (1 / 2) := (bernoulliBits_half n).symm
      rw [hhalf, bernoulliBits_map_restrict_eq (by norm_num) (by norm_num) A a]
      have hconst : ∀ j : A, (if a j = true then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
        intro j; cases a j <;> norm_num
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]
    rw [hunif, bernoulliBits_map_restrict_eq hp0 hp1 A b]
    ring
  let U : Finset (Fin n) := S.biUnion blocks
  have hF_congr : ∀ (F : ∀ i : S, blocks i.1 → Bool) (p₁ p₂ : S) (_ : p₁ = p₂)
      (x : Fin n) (hx₁ : x ∈ blocks p₁.1) (hx₂ : x ∈ blocks p₂.1),
      F p₁ ⟨x, hx₁⟩ = F p₂ ⟨x, hx₂⟩ := by
    rintro F p₁ _ rfl x _ _; rfl
  let eU : (U → Bool) ≃ ∀ i : S, (blocks i.1 → Bool) :=
    { toFun := fun f i j => f ⟨j.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, j.2⟩⟩
      invFun := fun F ⟨x, hx⟩ =>
        let h := Finset.mem_biUnion.mp hx
        F ⟨h.choose, h.choose_spec.1⟩ ⟨x, h.choose_spec.2⟩
      left_inv := fun f => by
        funext ⟨x, hx⟩; dsimp
      right_inv := fun F => by
        funext ⟨i, hi⟩ ⟨x, hx⟩
        dsimp
        set h := Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
        have heq : h.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj h.choose h.choose_spec.1 i hi hne)
            h.choose_spec.2 hx
        exact hF_congr F ⟨h.choose, h.choose_spec.1⟩ ⟨i,
          hi⟩ (Subtype.ext heq) x h.choose_spec.2 hx }
  have hrestrict : ∀ (x : BitString n) (i : S),
      eU (U.restrict x) i = (blocks i.1).restrict x := fun x i => rfl
  have hLHS :
      (∑ q : BitString n × BitString n,
        ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
          ∏ i ∈ S, g i ((blocks i).restrict q.1) ((blocks i).restrict q.2)) =
      ∑ a : U → Bool, ∑ b : U → Bool,
        (((2 : ℝ) ^ U.card)⁻¹ * ∏ j : U, if b j = true then p else 1 - p) *
          ∏ i : S, g i.1 (eU a i) (eU b i) := by
    have hrewrite := hsingle U (fun a b => ∏ i : S, g i.1 (eU a i) (eU b i))
    refine (Eq.trans ?_ hrewrite)
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun i _ => by rw [hrestrict, hrestrict]
  rw [hLHS]
  rw [← Equiv.sum_comp eU.symm]
  simp_rw [← Equiv.sum_comp eU.symm]
  have hcardU : U.card = ∑ i : S, (blocks i.1).card := by
    rw [Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj i₁ hi₁ i₂ hi₂ hne),
      Finset.sum_coe_sort S (fun i => (blocks i).card)]
  have hprod_weight : ∀ (A : ∀ i : S, blocks i.1 → Bool) (B : ∀ i : S, blocks i.1 → Bool),
      (((2 : ℝ) ^ U.card)⁻¹ * ∏ j : U, if eU.symm B j = true then p else 1 - p) *
        ∏ i : S, g i.1 (eU (eU.symm A) i) (eU (eU.symm B) i) =
      ∏ i : S, ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
          ∏ j : blocks i.1, if B i j = true then p else 1 - p) * g i.1 (A i) (B i)) := by
    intro A B
    rw [eU.apply_symm_apply, eU.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    congr 1
    · rw [hcardU, Finset.prod_inv_distrib, ← Finset.prod_pow_eq_pow_sum]
    · have hprod_b :
          (∏ j : U, if eU.symm B j = true then p else 1 - p) =
          ∏ j ∈ U, if (if hj : j ∈ U then eU.symm B ⟨j, hj⟩ else false) = true
            then p else 1 - p := by
        rw [← Finset.prod_attach U]
        refine Finset.prod_congr rfl fun j _ => by simp [j.2]
      rw [hprod_b, Finset.prod_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj i₁ hi₁ i₂ hi₂ hne),
        ← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_attach (blocks i.1)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjU : j.1 ∈ U := Finset.mem_biUnion.mpr ⟨i.1, i.2, j.2⟩
      have hval : eU.symm B ⟨j.1, hjU⟩ = B i j := by
        have := congrFun (congrFun (eU.apply_symm_apply B) i) j
        simpa [eU] using this
      simp [hjU, hval]
  simp_rw [hprod_weight]
  have hswap :
      (∑ A : ∀ i : S, blocks i.1 → Bool, ∑ B : ∀ i : S, blocks i.1 → Bool,
        ∏ i : S, ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
          ∏ j : blocks i.1, if B i j = true then p else 1 - p) * g i.1 (A i) (B i))) =
      ∏ i : S, ∑ a : blocks i.1 → Bool, ∑ b : blocks i.1 → Bool,
        ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
          ∏ j : blocks i.1, if b j = true then p else 1 - p) * g i.1 a b) := by
    have hinner : ∀ A : ∀ i : S, blocks i.1 → Bool,
        (∑ B : ∀ i : S, blocks i.1 → Bool,
          ∏ i : S, ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
            ∏ j : blocks i.1, if B i j = true then p else 1 - p) * g i.1 (A i) (B i))) =
        ∏ i : S, ∑ b : blocks i.1 → Bool,
          ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
            ∏ j : blocks i.1, if b j = true then p else 1 - p) * g i.1 (A i) b) := fun A =>
      (Fintype.prod_sum (fun (i : S) (b : blocks i.1 → Bool) =>
        ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
          ∏ j : blocks i.1, if b j = true then p else 1 - p) * g i.1 (A i) b))).symm
    simp_rw [hinner]
    rw [← Fintype.prod_sum (fun (i : S) (a : blocks i.1 → Bool) =>
      ∑ b : blocks i.1 → Bool, ((((2 : ℝ) ^ (blocks i.1).card)⁻¹ *
        ∏ j : blocks i.1, if b j = true then p else 1 - p) * g i.1 a b))]
  rw [hswap, ← Finset.prod_attach S]
  refine Finset.prod_congr rfl fun i _ => (hsingle (blocks i.1) (g i.1)).symm

/-- Telescoping bound on the difference of two products of numbers in `[-1, 1]`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, |a i| ≤ 1) (hb : ∀ i ∈ S, |b i| ≤ 1) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ ∑ i ∈ S, |a i - b i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hax : |a x| ≤ 1 := ha x (Finset.mem_insert_self _ _)
    have hprod_b : |∏ i ∈ s, b i| ≤ 1 := by
      have haux : ∀ (t : Finset ι), (∀ i ∈ t, |b i| ≤ 1) → |∏ i ∈ t, b i| ≤ 1 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert y u hy ihu =>
          rw [Finset.prod_insert hy, abs_mul]
          have h1 : |b y| ≤ 1 := ht y (Finset.mem_insert_self _ _)
          have h2 : |∏ i ∈ u, b i| ≤ 1 := ihu fun i hi => ht i (Finset.mem_insert_of_mem hi)
          calc |b y| * |∏ i ∈ u, b i| ≤ 1 * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact haux s fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, b i| + |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, b i| + |a x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * (∑ i ∈ s, |a i - b i|) := by
          have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
            (fun i hi => hb i (Finset.mem_insert_of_mem hi))
          exact add_le_add
            (mul_le_mul_of_nonneg_left hprod_b (abs_nonneg _))
            (mul_le_mul hax ih' (abs_nonneg _) zero_le_one)
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

/-! ### Lemma `lem:1bit-product` (Section 6.2) -/

/-- Elementary growth bound `9 * w ^ 2 ≤ 2 ^ w` for `w ≥ 12`. -/
theorem nine_mul_sq_le_two_pow (w : ℕ) (hw : 12 ≤ w) : 9 * w ^ 2 ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 9 * (k + 1) ^ 2 ≤ 2 * (9 * k ^ 2) := by nlinarith
    calc 9 * (k + 1) ^ 2 ≤ 2 * (9 * k ^ 2) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Elementary growth bound `6 * w ≤ 2 ^ (25 * w)` for `w ≥ 1`. -/
theorem six_mul_le_two_pow_25 (w : ℕ) (hw : 1 ≤ w) : 6 * w ≤ 2 ^ (25 * w) := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 6 * (k + 1) ≤ 2 * (6 * k) := by omega
    have h2 : 2 ^ (25 * k + 1) ≤ 2 ^ (25 * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 6 * (k + 1) ≤ 2 * (6 * k) := h1
      _ ≤ 2 * 2 ^ (25 * k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (25 * k + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (25 * (k + 1)) := h2

/-- Lower bound on the probability that a single non-constant block of size `≤ 3 * w` restricts
to a non-constant 1-bit block under `pmfPair (uniformBits n) (bernoulliBits n p)`. -/
theorem single_block_restrict_prob_ge {n w : ℕ} {α : Type*} {p : ℝ}
    (hw : 1 ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n)) (hAw : A.card ≤ 3 * w)
    (g : (A → Bool) → α) (hnc : ∃ a b : A → Bool, g a ≠ g b) :
    p * ((1 - p) / 2) ^ (3 * w - 1) ≤
      ∑ q : BitString n × BitString n,
        ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
          @ite _ ((A.filter fun j => q.2 j = true).card = 1 ∧
             ∃ x₁ x₂ : BitString n,
               g (A.restrict (restrictAssign q.1 q.2 x₁)) ≠
               g (A.restrict (restrictAssign q.1 q.2 x₂)))
            (Classical.propDecidable _) 1 0 := by
  classical
  have hA_pos : 1 ≤ A.card := by
    rcases hnc with ⟨a, b, hab⟩
    by_contra h0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hab
    congr 1
    funext ⟨j, hj⟩; rw [hA0] at hj; simp at hj
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let gFin : BitString A.card → α := fun u => g (fun j => u (eA.symm j))
  have hgFin_nc : ∃ a b : BitString A.card, gFin a ≠ gFin b := by
    rcases hnc with ⟨a, b, hab⟩
    refine ⟨fun i => a (eA i), fun i => b (eA i), ?_⟩
    simpa [gFin, Equiv.apply_symm_apply] using hab
  have hcr := claim_restrict hA_pos hgFin_nc hp0 hp1
  have hpow_mono : p * ((1 - p) / 2) ^ (3 * w - 1) ≤ p * ((1 - p) / 2) ^ (A.card - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hp0
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  refine hpow_mono.trans (hcr.trans ?_)
  let predA (a b : A → Bool) : Prop :=
    (Finset.univ.filter fun j : A => b j = true).card = 1 ∧
    ∃ u₁ u₂ : A → Bool,
      g (fun j => xor (a j) (b j && u₁ j)) ≠ g (fun j => xor (a j) (b j && u₂ j))
  have hpred_iff : ∀ (d t : BitString n),
      ((A.filter fun j => t j = true).card = 1 ∧
        ∃ x₁ x₂ : BitString n,
          g (A.restrict (restrictAssign d t x₁)) ≠ g (A.restrict (restrictAssign d t x₂))) ↔
      predA (A.restrict d) (A.restrict t) := by
    intro d t
    have hcard_eq : (A.filter fun j => t j = true).card =
        (Finset.univ.filter fun j : A => (A.restrict t) j = true).card := by
      refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
      · intro j hj
        exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    rw [hcard_eq]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨x₁, x₂, hx⟩
      exact ⟨A.restrict x₁, A.restrict x₂, hx⟩
    · rintro ⟨u₁, u₂, hu⟩
      let ext (u : A → Bool) : BitString n := fun j => if hj : j ∈ A then u ⟨j, hj⟩ else false
      refine ⟨ext u₁, ext u₂, ?_⟩
      have heq1 : A.restrict (restrictAssign d t (ext u₁)) =
          fun j => xor (A.restrict d j) (A.restrict t j && u₁ j) := by
        funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
      have heq2 : A.restrict (restrictAssign d t (ext u₂)) =
          fun j => xor (A.restrict d j) (A.restrict t j && u₂ j) := by
        funext ⟨j, hj⟩; simp [Finset.restrict, restrictAssign_apply, ext, hj]
      rw [heq1, heq2]; exact hu
  have hRHS_eq :
      (∑ q : BitString n × BitString n,
        ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
          @ite _ ((A.filter fun j => q.2 j = true).card = 1 ∧
             ∃ x₁ x₂ : BitString n,
               g (A.restrict (restrictAssign q.1 q.2 x₁)) ≠
               g (A.restrict (restrictAssign q.1 q.2 x₂)))
            (Classical.propDecidable _) 1 0) =
      ∑ u : BitString A.card, ∑ t : BitString A.card,
        @ite _ ((Finset.univ.filter fun i : Fin A.card => t i = true).card = 1 ∧
           ∃ x₁ x₂ : BitString A.card,
             gFin (restrictAssign u t x₁) ≠ gFin (restrictAssign u t x₂))
          (Classical.propDecidable _)
          (((uniformBits A.card) u).toReal * ((bernoulliBits A.card p) t).toReal) 0 := by
    have hstep1 :
        (∑ q : BitString n × BitString n,
          ((pmfPair (uniformBits n) (bernoulliBits n p)) q).toReal *
            @ite _ ((A.filter fun j => q.2 j = true).card = 1 ∧
               ∃ x₁ x₂ : BitString n,
                 g (A.restrict (restrictAssign q.1 q.2 x₁)) ≠
                 g (A.restrict (restrictAssign q.1 q.2 x₂)))
              (Classical.propDecidable _) 1 0) =
        ∑ a : A → Bool, ∑ b : A → Bool,
          if predA a b then
            (((2 : ℝ) ^ A.card)⁻¹ * ∏ j : A, if b j = true then p else 1 - p)
          else 0 := by
      have hcongr : ∀ q : BitString n × BitString n,
          @ite _ ((A.filter fun j => q.2 j = true).card = 1 ∧
              ∃ x₁ x₂ : BitString n,
                g (A.restrict (restrictAssign q.1 q.2 x₁)) ≠
                g (A.restrict (restrictAssign q.1 q.2 x₂)))
            (Classical.propDecidable _) (1 : ℝ) 0 =
          if predA (A.restrict q.1) (A.restrict q.2) then 1 else 0 := fun q => by
        by_cases h : predA (A.restrict q.1) (A.restrict q.2)
        · rw [ite_eq_left ((hpred_iff q.1 q.2).mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt (hpred_iff q.1 q.2).mp h), ite_eq_right h]
      simp_rw [hcongr]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ d : BitString n,
          (∑ t : BitString n, ((pmfPair (uniformBits n) (bernoulliBits n p)) (d, t)).toReal *
            if predA (A.restrict d) (A.restrict t) then 1 else 0) =
          ((uniformBits n) d).toReal *
            ∑ b : A → Bool, (((bernoulliBits n p).map A.restrict) b).toReal *
              if predA (A.restrict d) b then 1 else 0 := by
        intro d
        simp_rw [pmfPair_apply, mul_assoc, ← Finset.mul_sum]
        congr 1
        exact expect_pmf_map_restrict (bernoulliBits n p) A
          (fun b => if predA (A.restrict d) b then 1 else 0)
      simp_rw [h1]
      rw [expect_pmf_map_restrict (uniformBits n) A
        (fun a => ∑ b : A → Bool, (((bernoulliBits n p).map A.restrict) b).toReal *
          if predA a b then 1 else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hunif : (((uniformBits n).map A.restrict) a).toReal = ((2 : ℝ) ^ A.card)⁻¹ := by
        have hhalf : uniformBits n = bernoulliBits n (1 / 2) := (bernoulliBits_half n).symm
        rw [hhalf, bernoulliBits_map_restrict_eq (by norm_num) (by norm_num) A a]
        have hconst : ∀ j : A, (if a j = true then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
          intro j; cases a j <;> norm_num
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]
      rw [hunif, bernoulliBits_map_restrict_eq hp0 hp1 A b]
      split_ifs <;> ring
    rw [hstep1]
    let eBit : (A → Bool) ≃ BitString A.card := Equiv.arrowCongr eA.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp eBit.symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp eBit.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : predA (eBit.symm u) (eBit.symm t) ↔
        ((Finset.univ.filter fun i : Fin A.card => t i = true).card = 1 ∧
         ∃ x₁ x₂ : BitString A.card,
           gFin (restrictAssign u t x₁) ≠ gFin (restrictAssign u t x₂)) := by
      have hc : (Finset.univ.filter fun j : A => eBit.symm t j = true).card =
          (Finset.univ.filter fun i : Fin A.card => t i = true).card := by
        refine Finset.card_bij (fun j _ => eA.symm j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact eA.symm.injective h
        · intro i hi
          refine ⟨eA i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eA.symm_apply_apply i⟩
          simpa [eBit] using (Finset.mem_filter.mp hi).2
      dsimp only [predA]
      rw [hc]
      refine and_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨u₁, u₂, hu⟩
        refine ⟨eBit u₁, eBit u₂, ?_⟩
        simpa [gFin, eBit, restrictAssign_apply, bitXor_apply, bitAnd_apply] using hu
      · rintro ⟨x₁, x₂, hx⟩
        refine ⟨eBit.symm x₁, eBit.symm x₂, ?_⟩
        simpa [gFin, eBit, restrictAssign_apply, bitXor_apply, bitAnd_apply] using hx
    have hwt : (((2 : ℝ) ^ A.card)⁻¹ * ∏ j : A, if eBit.symm t j = true then p else 1 - p) =
        ((uniformBits A.card) u).toReal * ((bernoulliBits A.card p) t).toReal := by
      have hu_eq : ((uniformBits A.card) u).toReal = ((2 : ℝ) ^ A.card)⁻¹ := by
        simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply]
      rw [hu_eq, bernoulliBits_toReal_prod hp0 hp1 t]
      congr 1
      exact Fintype.prod_equiv eA.symm _ _ fun j => rfl
    by_cases h : predA (eBit.symm u) (eBit.symm t)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hwt]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hRHS_eq]

/-- Pure real-arithmetic tail bound for Part 1 of `lem_1bit_product`. -/
theorem part1_tail_arith {w L m : ℕ} {θ δ μ nc ℓR : ℝ}
    (hw : 12 ≤ w) (hm_ge1 : 1 ≤ m) (hm_def : m = L / w + 2)
    (hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (w - 11))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθinv_ge : (2 : ℝ) ≤ θ⁻¹)
    (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3))
    (hℓ_hi : ℓR ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5)
    (hnc0 : 0 ≤ nc) (hnc_le : nc ≤ ℓR)
    (hμ_pos : 0 < μ) (hμ_ge : (2 : ℝ) ^ (2 * w - 6) * θ⁻¹ ^ 2 ≤ μ) :
    (6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2) ^ m +
      2 * (nc / (μ / 2)) ^ (2 * m) * (6 * (m : ℝ) * δ) ≤
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
  have hμ_ge_pow : (2 : ℝ) ^ (2 * w - 4) ≤ μ := by
    have hth2 : (4 : ℝ) ≤ θ⁻¹ ^ 2 := by nlinarith
    have h2eq : (2 : ℝ) ^ (2 * w - 4) = (2 : ℝ) ^ (2 * w - 6) * 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 * w - 6 + 2 =
        2 * w - 4 by omega]
    rw [h2eq]
    exact (mul_le_mul_of_nonneg_left hth2 (pow_nonneg zero_le_two _)).trans hμ_ge
  have hm_div_μ : (m : ℝ) / μ ≤ (2 : ℝ) ^ (-(w + 7 : ℤ)) := by
    have h1 : (m : ℝ) / μ ≤ (2 : ℝ) ^ (w - 11) / (2 : ℝ) ^ (2 * w - 4) :=
      div_le_div₀ (pow_nonneg zero_le_two _) hm_le_pow (pow_pos zero_lt_two _) hμ_ge_pow
    refine h1.trans_eq ?_
    rw [← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ), ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hbase1 : 6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ (w + 1) := by
    have hrew : 6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2 =
        24 * ((m : ℝ) / μ) + 24 * ((m : ℝ) / μ) ^ 2 := by
      have hμne : μ ≠ 0 := hμ_pos.ne'
      field_simp [hμne]; ring
    rw [hrew]
    have hsq : ((m : ℝ) / μ) ^ 2 ≤ (2 : ℝ) ^ (-(w + 7 : ℤ)) := by
      have hle1 : (m : ℝ) / μ ≤ 1 := hm_div_μ.trans (by
        rw [zpow_neg, show (w + 7 : ℤ) = ((w + 7 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have hnn : 0 ≤ (m : ℝ) / μ := div_nonneg (Nat.cast_nonneg m) hμ_pos.le
      calc ((m : ℝ) / μ) ^ 2 = ((m : ℝ) / μ) * ((m : ℝ) / μ) := sq _
        _ ≤ 1 * ((m : ℝ) / μ) := mul_le_mul_of_nonneg_right hle1 hnn
        _ = (m : ℝ) / μ := one_mul _
        _ ≤ (2 : ℝ) ^ (-(w + 7 : ℤ)) := hm_div_μ
    have h48 : 48 * (2 : ℝ) ^ (-(w + 7 : ℤ)) ≤ (1 / 2 : ℝ) ^ (w + 1) := by
      have heq : (2 : ℝ) ^ (-(w + 7 : ℤ)) = (1 / 2 : ℝ) ^ (w + 1) / 64 := by
        rw [zpow_neg, show (w + 7 : ℤ) = ((w + 7 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          one_div, inv_pow, show w + 7 = (w + 1) + 6 by omega, pow_add, mul_inv, div_eq_mul_inv]
        norm_num
      rw [heq]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (w + 1) := pow_nonneg (by norm_num) _
      calc 48 * ((1 / 2 : ℝ) ^ (w + 1) / 64)
          = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (w + 1) := by ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ (w + 1) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = (1 / 2 : ℝ) ^ (w + 1) := one_mul _
    calc 24 * ((m : ℝ) / μ) + 24 * ((m : ℝ) / μ) ^ 2
        ≤ 24 * (2 : ℝ) ^ (-(w + 7 : ℤ)) + 24 * (2 : ℝ) ^ (-(w + 7 : ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hm_div_μ (by norm_num))
            (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ = 48 * (2 : ℝ) ^ (-(w + 7 : ℤ)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (w + 1) := h48
  have hterm1 : (6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2) ^ m ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by
    have hbase1_nn : 0 ≤ 6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m))
        (add_nonneg hμ_pos.le (Nat.cast_nonneg m))) (sq_nonneg _)
    calc (6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2) ^ m
        ≤ ((1 / 2 : ℝ) ^ (w + 1)) ^ m := pow_le_pow_left₀ hbase1_nn hbase1 m
      _ = (1 / 2 : ℝ) ^ ((w + 1) * m) := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ (L + 2) := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          have hdiv : L < w * (L / w + 1) := by
            have hdm : w * (L / w) + L % w = L := Nat.div_add_mod L w
            have hmod : L % w < w := Nat.mod_lt L (by omega)
            rw [Nat.mul_add, mul_one]; omega
          have hwm : w * m = w * (L / w + 1) + w := by rw [hm_def]; ring
          have hwm_le : w * m ≤ (w + 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by rw [pow_add]; norm_num; ring
  have hterm2 : 2 * (nc / (μ / 2)) ^ (2 * m) * (6 * (m : ℝ) * δ) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by
    have hratio : nc / (μ / 2) ≤ (2 : ℝ) ^ (44 * w) * θ⁻¹ ^ 3 := by
      have hnum : nc ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5 := hnc_le.trans hℓ_hi
      have hden : (2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2 ≤ μ / 2 := by
        have h2 : (2 : ℝ) ^ (2 * w - 6) = 2 * (2 : ℝ) ^ (2 * w - 7) := by
          rw [show 2 * w - 6 = (2 * w - 7) + 1 by omega, pow_succ']
        have hμ' := hμ_ge; rw [h2] at hμ'; linarith
      have hdiv : nc / (μ / 2) ≤
          ((2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5) / ((2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      refine hdiv.trans ?_
      have hsimp : ((2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5) / ((2 : ℝ) ^ (2 * w - 7) * θ⁻¹ ^ 2) =
          (2 : ℝ) ^ (43 * w + 7) * θ⁻¹ ^ 3 := by
        have h2 : (2 : ℝ) ^ (45 * w) = (2 : ℝ) ^ (2 * w - 7) * (2 : ℝ) ^ (43 * w + 7) := by
          rw [← pow_add]; congr 1; omega
        have hth : θ⁻¹ ^ 5 = θ⁻¹ ^ 2 * θ⁻¹ ^ 3 := by ring
        rw [h2, hth]
        have hne1 : (2 : ℝ) ^ (2 * w - 7) ≠ 0 := by positivity
        have hne2 : θ⁻¹ ^ 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have h12m : 12 * (m : ℝ) ≤ (2 : ℝ) ^ (w * m) := by
      calc 12 * (m : ℝ) ≤ 16 * (2 : ℝ) ^ (w - 11) := by linarith [hm_le_pow]
        _ = (2 : ℝ) ^ (w - 7) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, show 4 + (w - 11) =
              w - 7 by omega]
        _ ≤ (2 : ℝ) ^ (w * m) := pow_le_pow_right₀ (by norm_num) (by
            have : w ≤ w * m := Nat.le_mul_of_pos_right w hm_ge1; omega)
    have hrew : 2 * (nc / (μ / 2)) ^ (2 * m) * (6 * (m : ℝ) * δ) =
        (12 * (m : ℝ)) * (nc / (μ / 2)) ^ (2 * m) * δ := by ring
    rw [hrew]
    have hpow_r : (nc / (μ / 2)) ^ (2 * m) ≤ (2 : ℝ) ^ (88 * w * m) * θ⁻¹ ^ (6 * m) := by
      have hbase_nn : 0 ≤ nc / (μ / 2) := div_nonneg hnc0 (by linarith)
      have h1 : (nc / (μ / 2)) ^ (2 * m) ≤ ((2 : ℝ) ^ (44 * w) * θ⁻¹ ^ 3) ^ (2 * m) :=
        pow_le_pow_left₀ hbase_nn hratio _
      refine h1.trans_eq ?_
      rw [mul_pow, ← pow_mul, ← pow_mul,
        show 44 * w * (2 * m) = 88 * w * m by ring, show 3 * (2 * m) = 6 * m by ring]
    have hθinv_nn : (0 : ℝ) ≤ θ⁻¹ := inv_nonneg.mpr hθ0.le
    calc (12 * (m : ℝ)) * (nc / (μ / 2)) ^ (2 * m) * δ
        ≤ (2 : ℝ) ^ (w * m) * ((2 : ℝ) ^ (88 * w * m) * θ⁻¹ ^ (6 * m)) *
            ((2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3)) := by
          have hnn1 : 0 ≤ (nc / (μ / 2)) ^ (2 * m) := pow_nonneg (div_nonneg hnc0 (by linarith)) _
          have h1 := mul_le_mul h12m hpow_r hnn1 (pow_nonneg zero_le_two _)
          exact mul_le_mul h1 hδ_hi hδ0
            (mul_nonneg (pow_nonneg zero_le_two _)
              (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hθinv_nn _)))
      _ = (2 : ℝ) ^ (-(3 * w * m + L + 4 : ℤ)) * θ ^ 3 := by
          have h2eq : (2 : ℝ) ^ (w * m) * (2 : ℝ) ^ (88 * w * m) *
              (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) = (2 : ℝ) ^ (-(3 * w * m + L + 4 : ℤ)) := by
            rw [← pow_add, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; push_cast; ring
          have htheq : θ⁻¹ ^ (6 * m) * θ ^ (6 * m + 3) = θ ^ 3 := by
            rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ0.ne', one_pow, one_mul]
          calc (2 : ℝ) ^ (w * m) * ((2 : ℝ) ^ (88 * w * m) * θ⁻¹ ^ (6 * m)) *
                ((2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3))
              = ((2 : ℝ) ^ (w * m) * (2 : ℝ) ^ (88 * w * m) *
                  (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ))) *
                (θ⁻¹ ^ (6 * m) * θ ^ (6 * m + 3)) := by ring
            _ = (2 : ℝ) ^ (-(3 * w * m + L + 4 : ℤ)) * θ ^ 3 := by rw [h2eq, htheq]
      _ ≤ (2 : ℝ) ^ (-(L + 2 : ℤ)) * 1 := by
          refine mul_le_mul ?_ (pow_le_one₀ hθ0.le hθ1) (pow_nonneg hθ0.le _)
            (zpow_nonneg zero_le_two _)
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          have h0 : (0 : ℤ) ≤ 3 * (w : ℤ) * (m : ℤ) := by positivity
          linarith
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by
          rw [mul_one, zpow_neg, show (L + 2 : ℤ) = ((L + 2 : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast, pow_add, mul_inv]
          simp only [one_div, inv_pow]; norm_num; ring
  calc (6 * (m : ℝ) * (μ + (m : ℝ)) / (μ / 2) ^ 2) ^ m +
        2 * (nc / (μ / 2)) ^ (2 * m) * (6 * (m : ℝ) * δ)
      ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := add_le_add hterm1 hterm2
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by ring

/-- Pure real-arithmetic tail bound for Part 2 of `lem_1bit_product`. -/
theorem part2_tail_arith {ℓ w L m u : ℕ} {θ p δ : ℝ}
    (hw : 12 ≤ w) (hu_pos : 1 ≤ u) (hu_le_m : u ≤ m) (h3wu : L < 3 * w * u)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hℓ_hi : (ℓ : ℝ) ≤ (2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5)
    (hp0 : 0 ≤ p)
    (hp_lo : (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3 / 27 ≤ p)
    (hp_hi : p ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3)
    (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3)) :
    (Nat.choose ℓ u : ℝ) * ((Nat.choose (3 * w) 2 : ℝ) ^ u) * (p ^ (2 * u) + δ) ≤
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
  have hδ_le_p2u : δ ≤ p ^ (2 * u) := by
    have hp_ge2 : (2 : ℝ) ^ (-(26 * w : ℤ)) * θ ^ 3 ≤ p := by
      refine le_trans ?_ hp_lo
      have h27 : (2 : ℝ) ^ (-(26 * w : ℤ)) ≤ (2 : ℝ) ^ (-(25 * w : ℤ)) / 27 := by
        have h2w : (27 : ℝ) ≤ (2 : ℝ) ^ w := by
          have : 27 ≤ 2 ^ w := (by norm_num : 27 ≤ 2 ^ 12).trans
            (Nat.pow_le_pow_right (by norm_num) hw)
          exact_mod_cast this
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 27)]
        have heq : (2 : ℝ) ^ (-(25 * w : ℤ)) = (2 : ℝ) ^ (-(26 * w : ℤ)) * (2 : ℝ) ^ w := by
          rw [← zpow_natCast (2 : ℝ) w, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [heq]
        exact mul_le_mul_of_nonneg_left h2w (zpow_nonneg zero_le_two _)
      have hmul := mul_le_mul_of_nonneg_right h27 (by positivity : (0 : ℝ) ≤ θ ^ 3)
      simpa only [div_mul_eq_mul_div] using hmul
    calc δ ≤ (2 : ℝ) ^ (-(92 * w * m + L + 4 : ℤ)) * θ ^ (6 * m + 3) := hδ_hi
      _ ≤ (2 : ℝ) ^ (-(52 * w * u : ℤ)) * θ ^ (6 * u) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · refine zpow_le_zpow_right₀ (by norm_num) ?_
            have : 52 * w * u ≤ 92 * w * m + L + 4 := by nlinarith
            have hcast : (52 * (w : ℤ) * (u : ℤ)) ≤ 92 * (w : ℤ) * (m : ℤ) + (L : ℤ) + 4 := by
              exact_mod_cast this
            linarith
          · exact pow_le_pow_of_le_one hθ0.le hθ1 (by omega)
      _ = ((2 : ℝ) ^ (-(26 * w : ℤ)) * θ ^ 3) ^ (2 * u) := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(26 * w : ℤ))), ← zpow_mul, ← pow_mul]
          congr 2
          · push_cast; ring
          · ring
      _ ≤ p ^ (2 * u) := pow_le_pow_left₀ (by positivity) hp_ge2 _
  have hchoose_ℓ : (Nat.choose ℓ u : ℝ) ≤ ((2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5) ^ u := by
    have hc : (Nat.choose ℓ u : ℝ) ≤ (ℓ : ℝ) ^ u := by
      have h1 : (Nat.choose ℓ u : ℝ) ≤ (ℓ : ℝ) ^ u / (u.factorial : ℝ) :=
        Nat.choose_le_pow_div u ℓ
      exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos u))
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_hi u)
  have hchoose_w : (Nat.choose (3 * w) 2 : ℝ) ^ u ≤ ((2 : ℝ) ^ w) ^ u := by
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ u
    have h1 : Nat.choose (3 * w) 2 ≤ (3 * w) ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : (3 * w) ^ 2 = 9 * w ^ 2 := by ring
    have h3 : 9 * w ^ 2 ≤ 2 ^ w := nine_mul_sq_le_two_pow w hw
    exact_mod_cast h1.trans (h2 ▸ h3)
  have hp2u_hi : p ^ (2 * u) + δ ≤ 2 * ((2 : ℝ) ^ (-(50 * w * u : ℤ)) * θ ^ (6 * u)) := by
    have hp2u : p ^ (2 * u) ≤ (2 : ℝ) ^ (-(50 * w * u : ℤ)) * θ ^ (6 * u) := by
      calc p ^ (2 * u) ≤ ((2 : ℝ) ^ (-(25 * w : ℤ)) * θ ^ 3) ^ (2 * u) :=
            pow_le_pow_left₀ hp0 hp_hi _
        _ = (2 : ℝ) ^ (-(50 * w * u : ℤ)) * θ ^ (6 * u) := by
            rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(25 * w : ℤ))), ← zpow_mul, ← pow_mul]
            congr 2
            · push_cast; ring
            · ring
    linarith
  calc (Nat.choose ℓ u : ℝ) * ((Nat.choose (3 * w) 2 : ℝ) ^ u) * (p ^ (2 * u) + δ)
      ≤ ((2 : ℝ) ^ (45 * w) * θ⁻¹ ^ 5) ^ u * ((2 : ℝ) ^ w) ^ u *
          (2 * ((2 : ℝ) ^ (-(50 * w * u : ℤ)) * θ ^ (6 * u))) := by
        have h1 := mul_le_mul hchoose_ℓ hchoose_w (by positivity) (by positivity)
        exact mul_le_mul h1 hp2u_hi (by positivity) (by positivity)
    _ = 2 * ((2 : ℝ) ^ (-(4 * w * u : ℤ)) * θ ^ u) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h2eq : (2 : ℝ) ^ (45 * w * u) * (2 : ℝ) ^ (w * u) *
            (2 : ℝ) ^ (-(50 * w * u : ℤ)) = (2 : ℝ) ^ (-(4 * w * u : ℤ)) := by
          rw [← pow_add, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
        have htheq : θ⁻¹ ^ (5 * u) * θ ^ (6 * u) = θ ^ u := by
          rw [show 6 * u = 5 * u + u by omega, pow_add, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hθ0.ne', one_pow, one_mul]
        calc (2 : ℝ) ^ (45 * w * u) * θ⁻¹ ^ (5 * u) * (2 : ℝ) ^ (w * u) *
              (2 * ((2 : ℝ) ^ (-(50 * w * u : ℤ)) * θ ^ (6 * u)))
            = 2 * (((2 : ℝ) ^ (45 * w * u) * (2 : ℝ) ^ (w * u) *
                (2 : ℝ) ^ (-(50 * w * u : ℤ))) * (θ⁻¹ ^ (5 * u) * θ ^ (6 * u))) := by ring
          _ = 2 * ((2 : ℝ) ^ (-(4 * w * u : ℤ)) * θ ^ u) := by rw [h2eq, htheq]
    _ ≤ 2 * ((2 : ℝ) ^ (-(L + 2 : ℤ)) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (pow_le_one₀ hθ0.le hθ1)
          (by positivity) (by positivity)) (by norm_num)
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have hwu : 12 ≤ w * u := by nlinarith
        have h4 : L + 2 ≤ 4 * w * u := by nlinarith
        have hcast : (L : ℤ) + 2 ≤ 4 * (w : ℤ) * (u : ℤ) := by exact_mod_cast h4
        linarith
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
        rw [mul_one, zpow_neg, show (L + 2 : ℤ) = ((L + 2 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, pow_add, mul_inv]
        simp only [one_div, inv_pow]; norm_num; ring

end Papers.arxiv_2506_01832
