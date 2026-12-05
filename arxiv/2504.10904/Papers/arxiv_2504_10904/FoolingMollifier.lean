module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.MollifierTaylor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Fooling the Derivative-Ratio Mollifier (`lem:molli`)

Proves **Lemma 3.2** (`lem_molli`, `fool.tex:171-195`): at any well-behaved point `x`, any
`2dR`-moment-matching (`2dR`-wise independent) standard Gaussian vector `Y` fools the shifted
mollifier `y ↦ G(x + √λ y)` to within `28 k d · 2^{-R / 4}` whenever
`λ ≤ (3 · 10^9)⁻¹ · ε² / (k² d³ R^{15})`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 5. Proof of Lemma 3.2 (`lem:molli`) -/

private theorem totalDegree_sum_le_of_forall {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (h : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))

private theorem totalDegree_prod_le_sum {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

private theorem lem_molli_l2_bound {n k d R m : ℕ} (hd : 1 ≤ d) (hk_pos : 0 < k)
    (hR_ge4 : 4 ≤ R) (h2m_le : 2 * m ≤ R) {ε lam : ℝ}
    (hε0 : 0 < ε) (hlam0 : 0 ≤ lam)
    (hlam_bound9 : lam ≤ (1 / 3000000000 : ℝ) * ε ^ 2 /
      ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 9))
    (hlam_dR : lam * (d : ℝ) * (R : ℝ) / ε ^ 2 ≤ 1 / 4)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (x : Fin n → ℝ) (hgood : IsGoodPoint d ε lam p x)
    (A : Finset (Fin k × Fin d)) (hA_card : A.card ≤ k * d)
    (hA_pos : ∀ j ∈ A, 0 < polyGradSq j.2.1 (smoothedPoly lam (p j.1)) x ∧
      0 < polyGradSq (j.2.1 + 1) (smoothedPoly lam (p j.1)) x)
    (lPoly : MvPolynomial (Fin n) ℝ)
    (hlPoly_eval : ∀ y : Fin n → ℝ,
      MvPolynomial.eval y lPoly =
        ∑ q ∈ Finset.range m, ∑ γ ∈ suppMultiEq (A.disjSum A) q,
          (∏ j ∈ A,
            (mixedDerivLogRatio (-Real.log (16 * ε ^ 2)) (γ (Sum.inl j)) (γ (Sum.inr j))
              (polyGradSq j.2.1 (smoothedPoly lam (p j.1)) x)
              (polyGradSq (j.2.1 + 1) (smoothedPoly lam (p j.1)) x) /
              (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)))) *
          ∏ j ∈ A,
            ((polyGradSq j.2.1 (p j.1) (fun r ↦ x r + Real.sqrt lam * y r) -
                polyGradSq j.2.1 (smoothedPoly lam (p j.1)) x) ^ (γ (Sum.inl j)) *
             (polyGradSq (j.2.1 + 1) (p j.1) (fun r ↦ x r + Real.sqrt lam * y r) -
                polyGradSq (j.2.1 + 1) (smoothedPoly lam (p j.1)) x) ^ (γ (Sum.inr j)))) :
    ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂stdGaussPi n ≤ 4 := by
  classical
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have h2kd : A.card + A.card ≤ 2 * k * d := by
    calc A.card + A.card = 2 * A.card := by ring
      _ ≤ 2 * (k * d) := Nat.mul_le_mul_left 2 hA_card
      _ = 2 * k * d := by ring
  let ι := Fin k × Fin d
  let phi : Fin k → MvPolynomial (Fin n) ℝ := fun i ↦ smoothedPoly lam (p i)
  let a : ι → ℝ := fun j ↦ polyGradSq j.2.1 (phi j.1) x
  let b : ι → ℝ := fun j ↦ polyGradSq (j.2.1 + 1) (phi j.1) x
  let s : ι → (Fin n → ℝ) → ℝ := fun j y ↦
    polyGradSq j.2.1 (p j.1) (fun r ↦ x r + Real.sqrt lam * y r)
  let r_fn : ι → (Fin n → ℝ) → ℝ := fun j y ↦
    polyGradSq (j.2.1 + 1) (p j.1) (fun r ↦ x r + Real.sqrt lam * y r)
  let c : ℝ := -Real.log (16 * ε ^ 2)
  let sPoly : ι → MvPolynomial (Fin n) ℝ := fun j ↦ gradSqShiftPoly j.2.1 (p j.1) x lam
  let rPoly : ι → MvPolynomial (Fin n) ℝ := fun j ↦ gradSqShiftPoly (j.2.1 + 1) (p j.1) x lam
  let coeffC : (ι ⊕ ι → ℕ) → ℝ := fun γ ↦
    ∏ j ∈ A,
      (mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (a j) (b j) /
        (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)))
  let X : ι ⊕ ι → (Fin n → ℝ) → ℝ := fun u y ↦ match u with
    | Sum.inl j => |s j y - a j| / a j
    | Sum.inr j => |r_fn j y - b j| / b j
  have hX_nn : ∀ u y, 0 ≤ X u y := fun u y ↦ by
    cases u with
    | inl j => exact div_nonneg (abs_nonneg _) (polyGradSq_nonneg _ _ _)
    | inr j => exact div_nonneg (abs_nonneg _) (polyGradSq_nonneg _ _ _)
  have hX_mom : ∀ u ∈ A.disjSum A, ∀ q : ℕ, 1 ≤ q → q ≤ R →
      Integrable (fun y ↦ X u y ^ q) (stdGaussPi n) ∧
      ∫ y, X u y ^ q ∂stdGaussPi n ≤
        (16 * Real.sqrt (lam * (d : ℝ) * (R : ℝ) / ε ^ 2)) ^ q := by
    have h_single : ∀ (i : Fin k) (t : ℕ), t ≤ d →
        0 < polyGradSq t (phi i) x → ∀ q : ℕ, 1 ≤ q → q ≤ R →
        Integrable (fun y ↦
          (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
            polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q) (stdGaussPi n) ∧
        ∫ y, (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
          polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q ∂stdGaussPi n ≤
          (16 * Real.sqrt (lam * (d : ℝ) * (R : ℝ) / ε ^ 2)) ^ q := by
      intro i t ht ha_pos q hq1 hqR
      set v0 := polyGradNorm t (phi i) x
      have hv0_pos : 0 < v0 := Real.sqrt_pos.mpr ha_pos
      have hv0_sq : v0 ^ 2 = polyGradSq t (phi i) x := polyGradNorm_sq t (phi i) x
      let Pdiff : MvPolynomial (Fin n) ℝ :=
        gradSqShiftPoly t (p i) x lam - MvPolynomial.C (v0 ^ 2)
      have hX_int : Integrable (fun y ↦
          (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
            polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q) (stdGaussPi n) := by
        have hrew : (fun y ↦
            (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
              polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q) =
            fun y ↦ (v0 ^ 2)⁻¹ ^ q * |MvPolynomial.eval y Pdiff| ^ q := by
          ext y
          simp only [Pdiff, map_sub, eval_gradSqShiftPoly, MvPolynomial.eval_C, hv0_sq,
            div_eq_inv_mul, mul_pow]
        rw [hrew]
        exact (integrable_abs_eval_pow_stdGaussPi Pdiff q).const_mul _
      refine ⟨hX_int, ?_⟩
      let D : (Fin n → ℝ) → ℝ := fun y ↦ polyGradDiffNorm t (p i) x lam y
      have hpt : ∀ y,
          (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
            polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q ≤
          4 ^ q * (v0 ^ q)⁻¹ * (D y) ^ q + 2 ^ q * (v0 ^ (2 * q))⁻¹ * (D y) ^ (2 * q) := by
        intro y
        have hbase : |polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
            polyGradSq t (phi i) x| / polyGradSq t (phi i) x ≤
            2 * (D y / v0) + (D y / v0) ^ 2 := by
          set u1 := polyGradNorm t (p i) (fun r ↦ x r + Real.sqrt lam * y r)
          have hdiff : |u1 - v0| ≤ D y := abs_polyGradNorm_sub_le_polyGradDiffNorm t (p i) x lam y
          have hu1_le : u1 + v0 ≤ 2 * v0 + D y := by
            have : u1 - v0 ≤ D y := (abs_le.mp hdiff).2
            linarith
          have hsq_diff : |polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
              polyGradSq t (phi i) x| ≤ 2 * v0 * D y + D y ^ 2 := by
            rw [← polyGradNorm_sq, ← polyGradNorm_sq, show u1 ^ 2 - v0 ^ 2 =
              (u1 - v0) * (u1 + v0) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (polyGradNorm_nonneg _ _ _) hv0_pos.le)]
            calc |u1 - v0| * (u1 + v0) ≤ D y * (2 * v0 + D y) :=
                  mul_le_mul hdiff hu1_le (add_nonneg (polyGradNorm_nonneg _ _ _) hv0_pos.le)
                    (polyGradDiffNorm_nonneg _ _ _ _ _)
              _ = 2 * v0 * D y + D y ^ 2 := by ring
          have hdiv : |polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
              polyGradSq t (phi i) x| / v0 ^ 2 ≤ 2 * (D y / v0) + (D y / v0) ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hv0_pos)]
            calc |polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
                    polyGradSq t (phi i) x|
                ≤ 2 * v0 * D y + D y ^ 2 := hsq_diff
              _ = (2 * (D y / v0) + (D y / v0) ^ 2) * v0 ^ 2 := by
                  field_simp [hv0_pos.ne']
          rwa [hv0_sq] at hdiv
        have hpow_add : ∀ {α' β' : ℝ}, 0 ≤ α' → 0 ≤ β' →
            (α' + β') ^ q ≤ 2 ^ q * (α' ^ q + β' ^ q) := fun {α' β'} hα' hβ' ↦ by
          have hmax : α' + β' ≤ 2 * max α' β' := by
            linarith [le_max_left α' β', le_max_right α' β']
          calc (α' + β') ^ q ≤ (2 * max α' β') ^ q :=
                pow_le_pow_left₀ (add_nonneg hα' hβ') hmax q
            _ = 2 ^ q * (max α' β') ^ q := mul_pow _ _ _
            _ ≤ 2 ^ q * (α' ^ q + β' ^ q) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total α' β' with h | h
                · rw [max_eq_right h]; linarith [pow_nonneg hα' q]
                · rw [max_eq_left h]; linarith [pow_nonneg hβ' q]
        have hDnn : 0 ≤ D y / v0 := div_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) hv0_pos.le
        calc (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
                polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q
            ≤ (2 * (D y / v0) + (D y / v0) ^ 2) ^ q :=
              pow_le_pow_left₀ (div_nonneg (abs_nonneg _) ha_pos.le) hbase q
          _ ≤ 2 ^ q * ((2 * (D y / v0)) ^ q + ((D y / v0) ^ 2) ^ q) :=
              hpow_add (by positivity) (sq_nonneg _)
          _ = 4 ^ q * (v0 ^ q)⁻¹ * (D y) ^ q + 2 ^ q * (v0 ^ (2 * q))⁻¹ * (D y) ^ (2 * q) := by
              rw [mul_pow, div_pow, ← pow_mul, div_pow, show (4 : ℝ) ^ q = 2 ^ q * 2 ^ q by
                rw [← mul_pow]; norm_num]
              field_simp [hv0_pos.ne']
      have hint_D : ∀ r : ℕ, Integrable (fun y ↦ D y ^ r) (stdGaussPi n) := fun r ↦ by
        have hcont : Continuous (fun y ↦ D y ^ r) := by
          have hfn : (fun y ↦ D y ^ r) =
              fun y ↦ Real.sqrt (MvPolynomial.eval y (gradDiffSqPoly t (p i) x lam)) ^ r := by
            ext y; simp only [D, polyGradDiffNorm_eq_sqrt, eval_gradDiffSqPoly]
          rw [hfn]
          exact (Real.continuous_sqrt.comp (MvPolynomial.continuous_eval _)).pow r
        have hpol2 : Integrable (fun y ↦ (MvPolynomial.eval y (gradDiffSqPoly t (p i) x lam)) ^ r)
            (stdGaussPi n) := by
          simpa only [map_pow] using
            integrable_eval_stdGaussPi ((gradDiffSqPoly t (p i) x lam) ^ r)
        refine (hpol2.add (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) r)]
        dsimp only [Pi.add_apply]
        rw [eval_gradDiffSqPoly]
        have hsq : D y ^ (2 * r) = polyGradDiffSq t (p i) x lam y ^ r := by
          dsimp only [D]; rw [polyGradDiffNorm_eq_sqrt]
          rw [pow_mul, Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)]
        have hge : 0 ≤ D y ^ r := pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) r
        have hsq2 : (D y ^ r) ^ 2 = polyGradDiffSq t (p i) x lam y ^ r := by
          rw [← pow_mul, mul_comm r 2, hsq]
        nlinarith only [hge, hsq2]
      have hint_rhs : Integrable (fun y ↦
          4 ^ q * (v0 ^ q)⁻¹ * (D y) ^ q + 2 ^ q * (v0 ^ (2 * q))⁻¹ * (D y) ^ (2 * q))
          (stdGaussPi n) :=
        ((hint_D q).const_mul _).add ((hint_D (2 * q)).const_mul _)
      have hq_small : lam * (d : ℝ) * (q : ℝ) / ε ^ 2 ≤ 1 / 2 := by
        have hqR' : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
        calc lam * (d : ℝ) * (q : ℝ) / ε ^ 2 ≤ lam * (d : ℝ) * (R : ℝ) / ε ^ 2 := by gcongr
          _ ≤ 1 / 4 := hlam_dR
          _ ≤ 1 / 2 := by norm_num
      have h2q_small : lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2 ≤ 1 / 2 := by
        have hqR' : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
        calc lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2
            = 2 * (lam * (d : ℝ) * (q : ℝ) / ε ^ 2) := by push_cast; ring
          _ ≤ 2 * (lam * (d : ℝ) * (R : ℝ) / ε ^ 2) := by gcongr
          _ ≤ 2 * (1 / 4) := by linarith [hlam_dR]
          _ = 1 / 2 := by norm_num
      have hm1 := good_diffNorm_moment_le hε0 hlam0 hp hgood i ht hq1 hq_small
      have hm2 := good_diffNorm_moment_le hε0 hlam0 hp hgood i ht (by omega : 1 ≤ 2 * q) h2q_small
      set U : ℝ := lam * (d : ℝ) * (R : ℝ) / ε ^ 2
      have hU0 : 0 ≤ U := by positivity
      have hm1' : (v0 ^ q)⁻¹ * ∫ y, D y ^ q ∂stdGaussPi n ≤ (2 * U) ^ ((q : ℝ) / 2) := by
        have hqR' : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
        have hle1 : (2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2) ^ ((q : ℝ) / 2) ≤
            (2 * U) ^ ((q : ℝ) / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          dsimp only [U]
          rw [show 2 * (lam * (d : ℝ) * (R : ℝ) / ε ^ 2) =
            2 * lam * (d : ℝ) * (R : ℝ) / ε ^ 2 by ring]
          gcongr
        calc (v0 ^ q)⁻¹ * ∫ y, D y ^ q ∂stdGaussPi n
            ≤ (v0 ^ q)⁻¹ * ((2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2) ^ ((q : ℝ) / 2) * v0 ^ q) :=
              mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = (2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2) ^ ((q : ℝ) / 2) := by
              field_simp [hv0_pos.ne']
          _ ≤ (2 * U) ^ ((q : ℝ) / 2) := hle1
      have hm2' : (v0 ^ (2 * q))⁻¹ * ∫ y, D y ^ (2 * q) ∂stdGaussPi n ≤
          (4 * U) ^ ((q : ℝ) / 2) := by
        have hqR' : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
        have h4U_le1 : 4 * U ≤ 1 := by dsimp only [U]; linarith [hlam_dR]
        have hpow1 : (2 * lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2) ^
            (((2 * q : ℕ) : ℝ) / 2) ≤ (4 * U) ^ q := by
          rw [show (((2 * q : ℕ) : ℝ) / 2) = (q : ℝ) by push_cast; ring, Real.rpow_natCast]
          refine pow_le_pow_left₀ (by positivity) ?_ q
          calc 2 * lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2
              = 4 * (lam * (d : ℝ) * (q : ℝ) / ε ^ 2) := by push_cast; ring
            _ ≤ 4 * U := by dsimp only [U]; gcongr
        have hpow2 : (4 * U) ^ q ≤ (4 * U) ^ ((q : ℝ) / 2) := by
          by_cases hUzero : 4 * U = 0
          · rw [hUzero, zero_pow (by omega), Real.zero_rpow (by positivity)]
          · have hpos4 : 0 < 4 * U := lt_of_le_of_ne (by positivity) (Ne.symm hUzero)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hpos4 h4U_le1 (by linarith)
        calc (v0 ^ (2 * q))⁻¹ * ∫ y, D y ^ (2 * q) ∂stdGaussPi n
            ≤ (v0 ^ (2 * q))⁻¹ * ((2 * lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2) ^
                (((2 * q : ℕ) : ℝ) / 2) * v0 ^ (2 * q)) :=
              mul_le_mul_of_nonneg_left hm2 (by positivity)
          _ = (2 * lam * (d : ℝ) * ((2 * q : ℕ) : ℝ) / ε ^ 2) ^
                (((2 * q : ℕ) : ℝ) / 2) := by field_simp [hv0_pos.ne']
          _ ≤ (4 * U) ^ ((q : ℝ) / 2) := hpow1.trans hpow2
      have hsqrtU : (2 * U) ^ ((q : ℝ) / 2) ≤ (2 * Real.sqrt U) ^ q ∧
          (4 * U) ^ ((q : ℝ) / 2) ≤ (2 * Real.sqrt U) ^ q := by
        have h4eq : (4 * U) ^ ((q : ℝ) / 2) = (2 * Real.sqrt U) ^ q := by
          rw [Real.mul_rpow (by norm_num) hU0,
            show (4 : ℝ) ^ ((q : ℝ) / 2) = (2 : ℝ) ^ q by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((q : ℝ) / 2) = (q : ℝ) by ring,
                Real.rpow_natCast],
            Real.sqrt_eq_rpow, mul_pow]
          congr 1
          rw [← Real.rpow_natCast (U ^ (1 / 2 : ℝ)) q, ← Real.rpow_mul hU0,
            show (1 / 2 : ℝ) * (q : ℝ) = (q : ℝ) / 2 by ring]
        exact ⟨(Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans_eq h4eq,
          le_of_eq h4eq⟩
      calc ∫ y, (|polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
              polyGradSq t (phi i) x| / polyGradSq t (phi i) x) ^ q ∂stdGaussPi n
          ≤ ∫ y, (4 ^ q * (v0 ^ q)⁻¹ * (D y) ^ q +
              2 ^ q * (v0 ^ (2 * q))⁻¹ * (D y) ^ (2 * q)) ∂stdGaussPi n :=
            integral_mono hX_int hint_rhs hpt
        _ = 4 ^ q * ((v0 ^ q)⁻¹ * ∫ y, D y ^ q ∂stdGaussPi n) +
              2 ^ q * ((v0 ^ (2 * q))⁻¹ * ∫ y, D y ^ (2 * q) ∂stdGaussPi n) := by
            rw [integral_add ((hint_D q).const_mul _) ((hint_D (2 * q)).const_mul _),
              integral_const_mul, integral_const_mul]; ring
        _ ≤ 4 ^ q * (2 * Real.sqrt U) ^ q + 2 ^ q * (2 * Real.sqrt U) ^ q := by
            gcongr
            · exact hm1'.trans hsqrtU.1
            · exact hm2'.trans hsqrtU.2
        _ ≤ 2 * (4 ^ q * (2 * Real.sqrt U) ^ q) := by
            have h24 : (2 : ℝ) ^ q ≤ 4 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
            nlinarith only [h24, pow_nonneg (by positivity : 0 ≤ 2 * Real.sqrt U) q]
        _ ≤ 2 ^ q * (4 ^ q * (2 * Real.sqrt U) ^ q) := by
            have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
                _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq1
            exact mul_le_mul_of_nonneg_right h2q (by positivity)
        _ = (16 * Real.sqrt U) ^ q := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
    intro u hu q hq1 hqR
    rcases Finset.mem_disjSum.mp hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact h_single j.1 j.2.1 (by omega) (hA_pos j hj).1 q hq1 hqR
    · exact h_single j.1 (j.2.1 + 1) (by omega) (hA_pos j hj).2 q hq1 hqR
  let B_val : ℝ := 16 * Real.sqrt (lam * (d : ℝ) * (R : ℝ) / ε ^ 2)
  have hB_nn : 0 ≤ B_val := by positivity
  let TermFn : (ι ⊕ ι → ℕ) → (Fin n → ℝ) → ℝ := fun γ y ↦
    coeffC γ * ∏ j ∈ A,
      ((s j y - a j) ^ (γ (Sum.inl j)) * (r_fn j y - b j) ^ (γ (Sum.inr j)))
  have hTermFn_abs : ∀ q, q ≤ R → ∀ γ ∈ suppMultiEq (A.disjSum A) q, ∀ y,
      |TermFn γ y| ≤ (160 * (R : ℝ) ^ 4) ^ q * ∏ u ∈ A.disjSum A, X u y ^ (γ u) := by
    intro q hqR γ hγ y
    have hprod_eq : ∏ u ∈ A.disjSum A, X u y ^ (γ u) =
        (∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j)))) /
        (∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j)))) := by
      rw [Finset.prod_disjSum, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [X]; rw [div_pow, div_pow, mul_div_mul_comm]
    dsimp only [TermFn, coeffC]
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    have hder := prod_mixedDerivLogRatio_le A c a b
      (fun j hj ↦ (hA_pos j hj).1) (fun j hj ↦ (hA_pos j hj).2) hγ
    have hcoef : ∏ j ∈ A, |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (a j) (b j) /
          (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))| ≤
        (160 * (q : ℝ) ^ 4) ^ q / ∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j))) := by
      refine (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)).trans hder
      rw [abs_div, abs_of_pos (by positivity :
        (0 : ℝ) < ((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))]
    have hprod_abs : ∏ j ∈ A, |(s j y - a j) ^ (γ (Sum.inl j)) *
          (r_fn j y - b j) ^ (γ (Sum.inr j))| =
        ∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j))) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow, abs_pow]
    rw [hprod_abs, hprod_eq]
    calc (∏ j ∈ A, |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (a j) (b j) /
            (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))|) *
          (∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j))))
        ≤ ((160 * (q : ℝ) ^ 4) ^ q /
            ∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j)))) *
          (∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j)))) :=
          mul_le_mul_of_nonneg_right hcoef (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (160 * (q : ℝ) ^ 4) ^ q *
          ((∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j)))) /
            ∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j)))) := by ring
      _ ≤ (160 * (R : ℝ) ^ 4) ^ q *
          ((∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) * |r_fn j y - b j| ^ (γ (Sum.inr j)))) /
            ∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j)))) := by
          have hqR_le : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
          have hdiv_nn : 0 ≤ (∏ j ∈ A, (|s j y - a j| ^ (γ (Sum.inl j)) *
              |r_fn j y - b j| ^ (γ (Sum.inr j)))) /
            ∏ j ∈ A, (a j ^ (γ (Sum.inl j)) * b j ^ (γ (Sum.inr j))) :=
            div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (Finset.prod_nonneg fun j hj ↦ mul_nonneg (pow_nonneg (hA_pos j hj).1.le _)
                (pow_nonneg (hA_pos j hj).2.le _))
          gcongr
  have hcross_bound : ∀ q₁ ∈ Finset.range m, ∀ q₂ ∈ Finset.range m,
      ∀ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∀ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
      Integrable (fun y ↦ ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) (stdGaussPi n) ∧
      ∫ y, (∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) ∂stdGaussPi n ≤ B_val ^ (q₁ + q₂) := by
    intro q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂
    have hq1_lt : q₁ < m := Finset.mem_range.mp hq₁
    have hq2_lt : q₂ < m := Finset.mem_range.mp hq₂
    have hsum_q : ∑ u ∈ A.disjSum A, (γ₁ u + γ₂ u) = q₁ + q₂ := by
      rw [Finset.sum_add_distrib, (mem_suppMultiEq.mp hγ₁).2, (mem_suppMultiEq.mp hγ₂).2]
    by_cases hq0 : q₁ + q₂ = 0
    · have h0 : ∀ u ∈ A.disjSum A, γ₁ u + γ₂ u = 0 :=
        (Finset.sum_eq_zero_iff.mp (hsum_q.trans hq0))
      have hfn : (fun y ↦ ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) = fun _ ↦ (1 : ℝ) := by
        ext y
        exact Finset.prod_eq_one fun u hu ↦ by rw [h0 u hu, pow_zero]
      rw [hfn, hq0, pow_zero]
      exact ⟨integrable_const _, by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]⟩
    · have hqpos : 0 < q₁ + q₂ := Nat.pos_of_ne_zero hq0
      have hqleR : q₁ + q₂ ≤ R := by omega
      have hamgm_pt : ∀ y, ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u) ≤
          ∑ u ∈ A.disjSum A, (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ)) *
            X u y ^ (q₁ + q₂) := fun y ↦
        prod_pow_le_weighted_sum_pow (A.disjSum A) (fun u ↦ X u y) (fun u _ ↦ hX_nn u y)
          (fun u ↦ γ₁ u + γ₂ u) hqpos hsum_q
      have hint_sum : Integrable (fun y ↦ ∑ u ∈ A.disjSum A,
          (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ)) * X u y ^ (q₁ + q₂))
          (stdGaussPi n) :=
        MeasureTheory.integrable_finsetSum _ fun u hu ↦
          (hX_mom u hu (q₁ + q₂) hqpos hqleR).1.const_mul _
      have hmeas_prod : Measurable (fun y ↦ ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) := by
        refine Finset.measurable_prod _ fun u _ ↦ ?_
        refine Measurable.pow_const ?_ _
        cases u with
        | inl j =>
          have hpol : ∀ y, s j y - a j = MvPolynomial.eval y (sPoly j - MvPolynomial.C (a j)) :=
            fun y ↦ by simp [sPoly, s, eval_gradSqShiftPoly]
          dsimp only [X]; simp_rw [hpol]
          exact (MvPolynomial.continuous_eval _).abs.measurable.div_const _
        | inr j =>
          have hpol : ∀ y, r_fn j y - b j = MvPolynomial.eval y (rPoly j - MvPolynomial.C (b j)) :=
            fun y ↦ by simp [rPoly, r_fn, eval_gradSqShiftPoly]
          dsimp only [X]; simp_rw [hpol]
          exact (MvPolynomial.continuous_eval _).abs.measurable.div_const _
      have hint_prod : Integrable (fun y ↦ ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u))
          (stdGaussPi n) :=
        hint_sum.mono' hmeas_prod.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun u _ ↦
            pow_nonneg (hX_nn u y) _)]
          exact hamgm_pt y)
      refine ⟨hint_prod, ?_⟩
      calc ∫ y, (∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) ∂stdGaussPi n
          ≤ ∫ y, (∑ u ∈ A.disjSum A,
              (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ)) * X u y ^ (q₁ + q₂))
              ∂stdGaussPi n :=
            integral_mono hint_prod hint_sum hamgm_pt
        _ = ∑ u ∈ A.disjSum A, (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ)) *
              ∫ y, X u y ^ (q₁ + q₂) ∂stdGaussPi n := by
            rw [MeasureTheory.integral_finsetSum _ fun u hu ↦
              (hX_mom u hu (q₁ + q₂) hqpos hqleR).1.const_mul _]
            refine Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _
        _ ≤ ∑ u ∈ A.disjSum A, (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ)) *
              B_val ^ (q₁ + q₂) :=
            Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
              (hX_mom u hu (q₁ + q₂) hqpos hqleR).2 (by positivity)
        _ = (∑ u ∈ A.disjSum A, (((γ₁ u + γ₂ u : ℕ) : ℝ) / ((q₁ + q₂ : ℕ) : ℝ))) *
              B_val ^ (q₁ + q₂) := by rw [← Finset.sum_mul]
        _ = B_val ^ (q₁ + q₂) := by
            rw [← Finset.sum_div, ← Nat.cast_sum, hsum_q,
              div_self (by exact_mod_cast hqpos.ne'), one_mul]
  have hl2_pt : ∀ y, (MvPolynomial.eval y lPoly) ^ 2 ≤
      ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
        ∑ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
          (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u) := by
    intro y
    have hl_abs : |MvPolynomial.eval y lPoly| ≤
        ∑ q ∈ Finset.range m, ∑ γ ∈ suppMultiEq (A.disjSum A) q,
          (160 * (R : ℝ) ^ 4) ^ q * ∏ u ∈ A.disjSum A, X u y ^ (γ u) := by
      rw [hlPoly_eval y]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
      exact hTermFn_abs q (by have := Finset.mem_range.mp hq; omega) γ hγ y
    calc (MvPolynomial.eval y lPoly) ^ 2 = |MvPolynomial.eval y lPoly| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ q ∈ Finset.range m, ∑ γ ∈ suppMultiEq (A.disjSum A) q,
            (160 * (R : ℝ) ^ 4) ^ q * ∏ u ∈ A.disjSum A, X u y ^ (γ u)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hl_abs 2
      _ = ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
            ∑ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
              (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u) := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
          rw [pow_add, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_congr rfl fun u _ ↦ (pow_add _ _ _).symm
  have hint_l2 : Integrable (fun y ↦ (MvPolynomial.eval y lPoly) ^ 2) (stdGaussPi n) := by
    have hfn : (fun y ↦ (MvPolynomial.eval y lPoly) ^ 2) =
        fun y ↦ MvPolynomial.eval y (lPoly ^ 2) := by
      ext y; exact (map_pow (MvPolynomial.eval y) lPoly 2).symm
    rw [hfn]; exact integrable_eval_stdGaussPi (lPoly ^ 2)
  have hint_ub : Integrable (fun y ↦ ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
      ∑ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
        (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u))
      (stdGaussPi n) :=
    MeasureTheory.integrable_finsetSum _ fun q₁ hq₁ ↦
      MeasureTheory.integrable_finsetSum _ fun q₂ hq₂ ↦
        MeasureTheory.integrable_finsetSum _ fun γ₁ hγ₁ ↦
          MeasureTheory.integrable_finsetSum _ fun γ₂ hγ₂ ↦
            (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).1.const_mul _
  set ρ_ratio : ℝ := 2 * (k : ℝ) * (d : ℝ) * (160 * (R : ℝ) ^ 4) * B_val
  have hρ_nn : 0 ≤ ρ_ratio := by positivity
  have hρ_le : ρ_ratio ≤ 1 / 2 := by
    have hsq : ρ_ratio ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      dsimp only [ρ_ratio, B_val]
      rw [show 2 * (k : ℝ) * (d : ℝ) * (160 * (R : ℝ) ^ 4) *
          (16 * Real.sqrt (lam * (d : ℝ) * (R : ℝ) / ε ^ 2)) =
          5120 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4 *
            Real.sqrt (lam * (d : ℝ) * (R : ℝ) / ε ^ 2) by ring,
        mul_pow, Real.sq_sqrt (by positivity)]
      calc (5120 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4) ^ 2 * (lam * (d : ℝ) * (R : ℝ) / ε ^ 2)
          ≤ (5120 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4) ^ 2 *
              (((1 / 3000000000 : ℝ) * ε ^ 2 / ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 9)) *
                (d : ℝ) * (R : ℝ) / ε ^ 2) := by gcongr
        _ = 5120 ^ 2 / 3000000000 := by
            field_simp [hε0.ne', hk_pos_r.ne', hd_pos_r.ne', hR_pos_r.ne']
        _ ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith only [hsq, hρ_nn]
  calc ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂stdGaussPi n
      ≤ ∫ y, (∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          ∑ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
            (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * ∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u))
          ∂stdGaussPi n := integral_mono hint_l2 hint_ub hl2_pt
    _ = ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          ∑ γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
            (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) *
              ∫ y, (∏ u ∈ A.disjSum A, X u y ^ (γ₁ u + γ₂ u)) ∂stdGaussPi n := by
        rw [MeasureTheory.integral_finsetSum _ fun q₁ hq₁ ↦
          MeasureTheory.integrable_finsetSum _ fun q₂ hq₂ ↦
            MeasureTheory.integrable_finsetSum _ fun γ₁ hγ₁ ↦
              MeasureTheory.integrable_finsetSum _ fun γ₂ hγ₂ ↦
                (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).1.const_mul _]
        refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun q₂ hq₂ ↦
          MeasureTheory.integrable_finsetSum _ fun γ₁ hγ₁ ↦
            MeasureTheory.integrable_finsetSum _ fun γ₂ hγ₂ ↦
              (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).1.const_mul _]
        refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun γ₁ hγ₁ ↦
          MeasureTheory.integrable_finsetSum _ fun γ₂ hγ₂ ↦
            (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).1.const_mul _]
        refine Finset.sum_congr rfl fun γ₁ hγ₁ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun γ₂ hγ₂ ↦
          (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).1.const_mul _]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ integral_const_mul _ _
    _ ≤ ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m,
          ∑ _γ₁ ∈ suppMultiEq (A.disjSum A) q₁, ∑ _γ₂ ∈ suppMultiEq (A.disjSum A) q₂,
            (160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * B_val ^ (q₁ + q₂) :=
        Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦
          Finset.sum_le_sum fun γ₁ hγ₁ ↦ Finset.sum_le_sum fun γ₂ hγ₂ ↦
            mul_le_mul_of_nonneg_left (hcross_bound q₁ hq₁ q₂ hq₂ γ₁ hγ₁ γ₂ hγ₂).2 (by positivity)
    _ ≤ ∑ q₁ ∈ Finset.range m, ∑ q₂ ∈ Finset.range m, ρ_ratio ^ (q₁ + q₂) := by
        refine Finset.sum_le_sum fun q₁ _ ↦ Finset.sum_le_sum fun q₂ _ ↦ ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc1 : ((suppMultiEq (A.disjSum A) q₁).card : ℝ) ≤ (2 * (k : ℝ) * (d : ℝ)) ^ q₁ := by
          have hc := card_suppMultiEq_le (A.disjSum A) q₁
          rw [Finset.card_disjSum] at hc
          exact_mod_cast hc.trans (Nat.pow_le_pow_left h2kd q₁)
        have hc2 : ((suppMultiEq (A.disjSum A) q₂).card : ℝ) ≤ (2 * (k : ℝ) * (d : ℝ)) ^ q₂ := by
          have hc := card_suppMultiEq_le (A.disjSum A) q₂
          rw [Finset.card_disjSum] at hc
          exact_mod_cast hc.trans (Nat.pow_le_pow_left h2kd q₂)
        calc ((suppMultiEq (A.disjSum A) q₁).card : ℝ) *
              (((suppMultiEq (A.disjSum A) q₂).card : ℝ) *
                ((160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * B_val ^ (q₁ + q₂)))
            ≤ (2 * (k : ℝ) * (d : ℝ)) ^ q₁ * ((2 * (k : ℝ) * (d : ℝ)) ^ q₂ *
                ((160 * (R : ℝ) ^ 4) ^ (q₁ + q₂) * B_val ^ (q₁ + q₂))) := by gcongr
          _ = ρ_ratio ^ (q₁ + q₂) := by
              dsimp only [ρ_ratio]
              rw [← mul_assoc, ← pow_add, ← mul_pow, ← mul_pow]; congr 1; ring
    _ = (∑ q ∈ Finset.range m, ρ_ratio ^ q) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
          pow_add _ _ _
    _ ≤ 2 ^ 2 := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ_nn _) ?_ 2
        calc ∑ q ∈ Finset.range m, ρ_ratio ^ q
            ≤ ∑ q ∈ Finset.range m, (1 / 2 : ℝ) ^ q :=
              Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ hρ_nn hρ_le q
          _ ≤ 2 := by
              have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m
              rw [hg, show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
              linarith only [hnn]
    _ = 4 := by norm_num

/-- **Lemma 3.2** (`lem:molli`, `fool.tex:171-195`): at any well-behaved point `x`, any
`2dR`-moment-matching (`2dR`-wise independent) standard Gaussian vector `Y` fools the shifted
mollifier `y ↦ G(x + √λ y)` to within `28 k d · 2^{-R/4}` whenever
`λ ≤ (3 · 10^9)⁻¹ ε² / (k² d³ R^{15})`. -/
theorem lem_molli {n k d R : ℕ} (hd : 1 ≤ d) {ε lam : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ (1 / 3000000000 : ℝ) * ε ^ 2 /
      ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 15))
    (p : Fin k → MvPolynomial (Fin n) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (x : Fin n → ℝ) (hgood : IsGoodPoint d ε lam p x)
    {μ : Measure (Fin n → ℝ)} (hμ : IsMomentMatchingGaussian n (2 * d * R) μ) :
    |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
      ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤
      28 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProb
  -- Degenerate case `k = 0`: `mollifierG = 1` identically.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1 : ∀ z, mollifierG d ε p z = 1 := fun z ↦ by
      rw [mollifierG_eq_prod]; simp
    simp_rw [h1]
    rw [integral_const, integral_const, probReal_univ, probReal_univ, smul_eq_mul,
      sub_self, abs_zero]
    simp
  -- Small `R < 4`: trivial since `0 ≤ G ≤ 1` gives LHS `≤ 1 ≤ 14 ≤ 28 k d · 2^{-R/4}`.
  by_cases hR4 : R < 4
  · have hle1 : |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤ 1 := by
      have hμ0 : 0 ≤ ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ :=
        integral_nonneg fun _ ↦ mollifierG_nonneg _ _ _ _
      have hμ1 : ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ ≤ 1 := by
        calc ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ
            ≤ ∫ _y, (1 : ℝ) ∂μ := integral_mono (integrable_mollifierG_shift _ _ _ _ _ _)
              (integrable_const _) fun _ ↦ mollifierG_le_one _ _ _ _
          _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hg0 : 0 ≤ ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n :=
        integral_nonneg fun _ ↦ mollifierG_nonneg _ _ _ _
      have hg1 : ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n ≤ 1 := by
        calc ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n
            ≤ ∫ _y, (1 : ℝ) ∂stdGaussPi n := integral_mono
              (integrable_mollifierG_shift _ _ _ _ _ _)
              (integrable_const _) fun _ ↦ mollifierG_le_one _ _ _ _
          _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [abs_le]; constructor <;> linarith
    refine hle1.trans ?_
    have hpow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (R : ℝ) ≤ 4 := by exact_mod_cast hR4.le
            linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith
    nlinarith
  -- Main case: `k ≥ 1`, `d ≥ 1`, `R ≥ 4`. Set `m := R / 2 ≥ 2`.
  have hR_ge4 : 4 ≤ R := not_lt.mp hR4
  set m : ℕ := R / 2
  have hm2 : 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ R := by omega
  have hR_le : R ≤ 2 * m + 1 := by omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  -- Active index set `A ⊆ Fin k × Fin d` where `b_j = ‖∇^{t+1} φ_i(x)‖² > 0`.
  let ι := Fin k × Fin d
  let phi : Fin k → MvPolynomial (Fin n) ℝ := fun i ↦ smoothedPoly lam (p i)
  let a : ι → ℝ := fun j ↦ polyGradSq j.2.1 (phi j.1) x
  let b : ι → ℝ := fun j ↦ polyGradSq (j.2.1 + 1) (phi j.1) x
  let s : ι → (Fin n → ℝ) → ℝ := fun j y ↦
    polyGradSq j.2.1 (p j.1) (fun r ↦ x r + Real.sqrt lam * y r)
  let r_fn : ι → (Fin n → ℝ) → ℝ := fun j y ↦
    polyGradSq (j.2.1 + 1) (p j.1) (fun r ↦ x r + Real.sqrt lam * y r)
  let A : Finset ι := Finset.univ.filter fun j ↦ 0 < b j
  have hA_card : A.card ≤ k * d := by
    calc A.card ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = k * d := by simp [ι]
  have hA_pos : ∀ j ∈ A, 0 < a j ∧ 0 < b j := fun j hj ↦ by
    have hb_pos : 0 < b j := (Finset.mem_filter.mp hj).2
    refine ⟨?_, hb_pos⟩
    have hstep := hgood j.1 j.2.1 j.2.2
    have hbn : 0 < polyGradNorm (j.2.1 + 1) (phi j.1) x := Real.sqrt_pos.mpr hb_pos
    have han : 0 < polyGradNorm j.2.1 (phi j.1) x := by
      by_contra hle
      have h0 : polyGradNorm j.2.1 (phi j.1) x = 0 :=
        le_antisymm (not_lt.mp hle) (polyGradNorm_nonneg _ _ _)
      rw [h0, mul_zero] at hstep; linarith
    have : 0 < polyGradNorm j.2.1 (phi j.1) x ^ 2 := sq_pos_of_pos han
    rwa [polyGradNorm_sq] at this
  -- `mollifierG` restricts to the active set `A`!
  have hG_eq_A : ∀ y : Fin n → ℝ,
      mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) =
        ∏ j ∈ A, mollifierFactor ε (s j y) (r_fn j y) := by
    intro y
    have hfull : mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) =
        ∏ j : ι, mollifierFactor ε (s j y) (r_fn j y) := by
      rw [mollifierG_eq_prod]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.prod_univ_eq_prod_range (fun t ↦
        mollifierFactor ε (polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r))
          (polyGradSq (t + 1) (p i) (fun r ↦ x r + Real.sqrt lam * y r))) d]
    rw [hfull]
    refine (Finset.prod_subset (Finset.subset_univ A) fun j _ hjA ↦ ?_).symm
    have hb0 : b j = 0 := le_antisymm (not_lt.mp fun h ↦ hjA (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, h⟩)) (polyGradSq_nonneg _ _ _)
    have hr0 : r_fn j y = 0 := (good_zero_propagates hlam0 hp hgood j.1
      (by omega : j.2.1 + 1 ≤ d) hb0 y).1
    simp [mollifierFactor_eq_ite, hr0]
  -- Define Taylor polynomial `lPoly : MvPolynomial (Fin n) ℝ` of order `< m` on `A`.
  let c : ℝ := -Real.log (16 * ε ^ 2)
  let sPoly : ι → MvPolynomial (Fin n) ℝ := fun j ↦ gradSqShiftPoly j.2.1 (p j.1) x lam
  let rPoly : ι → MvPolynomial (Fin n) ℝ := fun j ↦ gradSqShiftPoly (j.2.1 + 1) (p j.1) x lam
  let coeffC : (ι ⊕ ι → ℕ) → ℝ := fun γ ↦
    ∏ j ∈ A,
      (mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (a j) (b j) /
        (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)))
  let lPoly : MvPolynomial (Fin n) ℝ :=
    ∑ q ∈ Finset.range m, ∑ γ ∈ suppMultiEq (A.disjSum A) q,
      MvPolynomial.C (coeffC γ) *
        ∏ j ∈ A,
          ((sPoly j - MvPolynomial.C (a j)) ^ (γ (Sum.inl j)) *
            (rPoly j - MvPolynomial.C (b j)) ^ (γ (Sum.inr j)))
  have hlPoly_eval : ∀ y : Fin n → ℝ,
      MvPolynomial.eval y lPoly =
        ∑ q ∈ Finset.range m, ∑ γ ∈ suppMultiEq (A.disjSum A) q,
          coeffC γ * ∏ j ∈ A,
            ((s j y - a j) ^ (γ (Sum.inl j)) * (r_fn j y - b j) ^ (γ (Sum.inr j))) := by
    intro y
    simp only [lPoly, map_sum, map_mul, map_prod, map_pow, map_sub, MvPolynomial.eval_C,
      sPoly, rPoly, eval_gradSqShiftPoly, s, r_fn]
  have hlPoly_deg : lPoly.totalDegree ≤ 2 * d * (m - 1) := by
    refine totalDegree_sum_le_of_forall _ _ fun q hq ↦ ?_
    have hqm : q ≤ m - 1 := by have := Finset.mem_range.mp hq; omega
    refine totalDegree_sum_le_of_forall _ _ fun γ hγ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_prod_le_sum _ _).trans ?_
    calc ∑ j ∈ A, ((sPoly j - MvPolynomial.C (a j)) ^ (γ (Sum.inl j)) *
            (rPoly j - MvPolynomial.C (b j)) ^ (γ (Sum.inr j))).totalDegree
        ≤ ∑ j ∈ A, (2 * d) * (γ (Sum.inl j) + γ (Sum.inr j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hs : ((sPoly j - MvPolynomial.C (a j)) ^ (γ (Sum.inl j))).totalDegree ≤
              γ (Sum.inl j) * (2 * d) := by
            refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
            exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
              (totalDegree_gradSqShiftPoly_le _ _ (hp _) _ _) (by simp))
          have hr : ((rPoly j - MvPolynomial.C (b j)) ^ (γ (Sum.inr j))).totalDegree ≤
              γ (Sum.inr j) * (2 * d) := by
            refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
            exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
              (totalDegree_gradSqShiftPoly_le _ _ (hp _) _ _) (by simp))
          calc _ ≤ γ (Sum.inl j) * (2 * d) + γ (Sum.inr j) * (2 * d) := add_le_add hs hr
            _ = (2 * d) * (γ (Sum.inl j) + γ (Sum.inr j)) := by ring
      _ = (2 * d) * ∑ j ∈ A, (γ (Sum.inl j) + γ (Sum.inr j)) := by rw [← Finset.mul_sum]
      _ = (2 * d) * q := by
          have h1 := (mem_suppMultiEq.mp hγ).2
          rw [Finset.sum_disjSum, ← Finset.sum_add_distrib] at h1
          rw [h1]
      _ ≤ 2 * d * (m - 1) := Nat.mul_le_mul_left _ hqm
  have hlPoly_deg_le : lPoly.totalDegree ≤ 2 * d * R :=
    hlPoly_deg.trans (Nat.mul_le_mul_left _ (by omega))
  have hlPoly_sq_deg_le : (lPoly ^ 2).totalDegree ≤ 2 * d * R := by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have : 2 * (2 * d * (m - 1)) ≤ 2 * d * R := by
      have h4 : 2 * (m - 1) ≤ R := by omega
      calc 2 * (2 * d * (m - 1)) = 2 * d * (2 * (m - 1)) := by ring
        _ ≤ 2 * d * R := Nat.mul_le_mul_left _ h4
    exact (Nat.mul_le_mul_left 2 hlPoly_deg).trans this
  -- Define concentration event `E` with `δ = 1 / (25600 k d R^4)`.
  set δ : ℝ := (1 : ℝ) / (25600 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have hR4' : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ hR1
    have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
    have hkdR : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4 := by nlinarith only [hkd, hR4']
    linarith only [hkdR]
  let E_it : Fin k → ℕ → Set (Fin n → ℝ) := fun i t ↦
    {y : Fin n → ℝ | polyGradDiffNorm t (p i) x lam y ≤ δ * polyGradNorm t (phi i) x}
  have hEit_meas : ∀ i t, MeasurableSet (E_it i t) := fun i t ↦ by
    have hcont : Continuous (fun y : Fin n → ℝ ↦ polyGradDiffNorm t (p i) x lam y) := by
      have hpol : ∀ y : Fin n → ℝ, polyGradDiffSq t (p i) x lam y =
          MvPolynomial.eval y (gradDiffSqPoly t (p i) x lam) := fun y ↦
        (eval_gradDiffSqPoly t (p i) x y lam).symm
      simp_rw [polyGradDiffNorm_eq_sqrt, hpol]
      exact Real.continuous_sqrt.comp (MvPolynomial.continuous_eval _)
    exact (isClosed_le hcont continuous_const).measurableSet
  let E : Set (Fin n → ℝ) := ⋂ i : Fin k, ⋂ t ∈ Finset.range (d + 1), E_it i t
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      hEit_meas i t
  -- Key numerical bounds from `hlam`:
  have hR_pow_ge : (R : ℝ) ^ 9 ≤ (R : ℝ) ^ 15 :=
    pow_le_pow_right₀ hR1 (by norm_num)
  have hlam_bound9 : lam ≤ (1 / 3000000000 : ℝ) * ε ^ 2 /
      ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 9) := by
    refine hlam.trans ?_
    gcongr
  have hlam_dR : lam * (d : ℝ) * (R : ℝ) / ε ^ 2 ≤ 1 / 4 := by
    have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 8 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
      have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 8 := one_le_pow₀ hR1
      have h12 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith only [h1, h2]
      nlinarith only [h12, h3]
    have h1 : lam * (d : ℝ) * (R : ℝ) / ε ^ 2 ≤
        (1 / 3000000000 : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 8) := by
      calc lam * (d : ℝ) * (R : ℝ) / ε ^ 2
          ≤ ((1 / 3000000000 : ℝ) * ε ^ 2 / ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 9)) *
              (d : ℝ) * (R : ℝ) / ε ^ 2 := by gcongr
        _ = (1 / 3000000000 : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2 * (R : ℝ) ^ 8) := by
            field_simp [hε0.ne', hk_pos_r.ne', hd_pos_r.ne', hR_pos_r.ne']
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [hden]
  -- **Term 1**: Pointwise remainder bound `|G(x + √λ y) - l(y)| ≤ (1/2)^m` for all `y ∈ E`.
  have hTerm1 : ∀ y ∈ E,
      |mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) - MvPolynomial.eval y lPoly| ≤
        (1 / 2 : ℝ) ^ m := by
    intro y hyE
    have hE_coord : ∀ (i : Fin k) (t : ℕ), t ≤ d →
        |polyGradNorm t (p i) (fun r ↦ x r + Real.sqrt lam * y r) -
          polyGradNorm t (phi i) x| ≤ δ * polyGradNorm t (phi i) x := by
      intro i t ht
      have hmem : y ∈ E_it i t :=
        Set.mem_iInter₂.mp (Set.mem_iInter.mp hyE i) t (Finset.mem_range.mpr (by omega))
      exact (abs_polyGradNorm_sub_le_polyGradDiffNorm t (p i) x lam y).trans hmem
    -- On `E`, for every `j ∈ A`, `s j y` and `r_fn j y` stay within `[(1-δ)², (1+δ)²]` of `a j, b
    -- j`.
    have hsr_close : ∀ j ∈ A,
        (1 / 2 : ℝ) * a j ≤ s j y ∧ |s j y - a j| ≤ 3 * δ * a j ∧
        (1 / 2 : ℝ) * b j ≤ r_fn j y ∧ |r_fn j y - b j| ≤ 3 * δ * b j := by
      intro j hj
      have h_aux : ∀ (t : ℕ), t ≤ d →
          (1 / 2 : ℝ) * polyGradSq t (phi j.1) x ≤
            polyGradSq t (p j.1) (fun r ↦ x r + Real.sqrt lam * y r) ∧
          |polyGradSq t (p j.1) (fun r ↦ x r + Real.sqrt lam * y r) -
            polyGradSq t (phi j.1) x| ≤ 3 * δ * polyGradSq t (phi j.1) x := by
        intro t ht
        set u₀ := polyGradNorm t (phi j.1) x
        set u₁ := polyGradNorm t (p j.1) (fun r ↦ x r + Real.sqrt lam * y r)
        have hu0 : 0 ≤ u₀ := polyGradNorm_nonneg _ _ _
        have hu1 : 0 ≤ u₁ := polyGradNorm_nonneg _ _ _
        have hdiff : |u₁ - u₀| ≤ δ * u₀ := hE_coord j.1 t ht
        have hlo : (1 - δ) * u₀ ≤ u₁ := by linarith [(abs_le.mp hdiff).1]
        have hhi : u₁ ≤ (1 + δ) * u₀ := by linarith [(abs_le.mp hdiff).2]
        rw [← polyGradNorm_sq, ← polyGradNorm_sq]
        constructor
        · have h12 : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith only [hδ_pos, hδ_le_quarter]
          have hsq : ((1 - δ) * u₀) ^ 2 ≤ u₁ ^ 2 :=
            pow_le_pow_left₀ (by nlinarith only [hδ_le_quarter, hu0]) hlo 2
          nlinarith only [h12, hsq, sq_nonneg u₀]
        · have hfac : u₁ ^ 2 - u₀ ^ 2 = (u₁ - u₀) * (u₁ + u₀) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hu1 hu0)]
          have hsum_le : u₁ + u₀ ≤ (2 + δ) * u₀ := by linarith only [hhi]
          have hprod : |u₁ - u₀| * (u₁ + u₀) ≤ (δ * u₀) * ((2 + δ) * u₀) :=
            mul_le_mul hdiff hsum_le (add_nonneg hu1 hu0) (mul_nonneg hδ_pos.le hu0)
          have h3 : δ * (2 + δ) ≤ 3 * δ := by nlinarith only [hδ_pos, hδ_le_quarter]
          nlinarith only [hprod, sq_nonneg u₀, h3]
      exact ⟨(h_aux j.2.1 (by omega)).1, (h_aux j.2.1 (by omega)).2,
        (h_aux (j.2.1 + 1) (by omega)).1, (h_aux (j.2.1 + 1) (by omega)).2⟩
    let da : ι → ℝ := fun j ↦ s j y - a j
    let db : ι → ℝ := fun j ↦ r_fn j y - b j
    let fθ : ℝ → ℝ := fun θ ↦
      ∏ j ∈ A, smoothLogRatio c (a j + θ * da j) (b j + θ * db j)
    have hpos_seg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ A,
        (1 / 2 : ℝ) * a j ≤ a j + θ * da j ∧ (1 / 2 : ℝ) * b j ≤ b j + θ * db j := by
      intro θ hθ j hj
      have hcl := hsr_close j hj
      have ha_pos := (hA_pos j hj).1
      have hb_pos := (hA_pos j hj).2
      constructor
      · have h1 : a j + θ * da j = (1 - θ) * a j + θ * s j y := by dsimp only [da]; ring
        rw [h1]
        calc (1 / 2 : ℝ) * a j = (1 - θ) * ((1 / 2) * a j) + θ * ((1 / 2) * a j) := by ring
          _ ≤ (1 - θ) * a j + θ * s j y := add_le_add
              (mul_le_mul_of_nonneg_left (by linarith only [ha_pos]) (by linarith only [hθ.2]))
              (mul_le_mul_of_nonneg_left hcl.1 hθ.1)
      · have h1 : b j + θ * db j = (1 - θ) * b j + θ * r_fn j y := by dsimp only [db]; ring
        rw [h1]
        calc (1 / 2 : ℝ) * b j = (1 - θ) * ((1 / 2) * b j) + θ * ((1 / 2) * b j) := by ring
          _ ≤ (1 - θ) * b j + θ * r_fn j y := add_le_add
              (mul_le_mul_of_nonneg_left (by linarith only [hb_pos]) (by linarith only [hθ.2]))
              (mul_le_mul_of_nonneg_left hcl.2.2.1 hθ.1)
    have hfθ_cd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fθ θ := fun θ hθ ↦
      contDiffAt_prod fun j hj ↦
        contDiffAt_smoothLogRatio_line c
          (lt_of_lt_of_le (by linarith only [(hA_pos j hj).1]) (hpos_seg θ hθ j hj).1)
          (lt_of_lt_of_le (by linarith only [(hA_pos j hj).2]) (hpos_seg θ hθ j hj).2)
    have hfθ_1 : fθ 1 = mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) := by
      rw [hG_eq_A y]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hs_pos : 0 < s j y := lt_of_lt_of_le (by linarith [(hA_pos j hj).1]) (hsr_close j hj).1
      have hr_pos : 0 < r_fn j y :=
        lt_of_lt_of_le (by linarith [(hA_pos j hj).2]) (hsr_close j hj).2.2.1
      simp only [one_mul, da, db, add_sub_cancel, mollifierFactor_eq_ite,
        not_le.mpr hr_pos, not_le.mpr hs_pos, ↓reduceIte, c]
    have hl_eq_taylor : MvPolynomial.eval y lPoly =
        ∑ q ∈ Finset.range m, iteratedDeriv q fθ 0 / (q ! : ℝ) := by
      rw [hlPoly_eval y]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [iteratedDeriv_prod_smoothLogRatio_line A c a b da db
        (fun j hj ↦ by simpa using (hA_pos j hj).1)
        (fun j hj ↦ by simpa using (hA_pos j hj).2) q]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp only [coeffC]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by
        simp only [zero_mul, add_zero, da, db]; ring
    obtain ⟨θ, hθ, hrem⟩ := taylor_lagrange_unit_interval (by omega : 1 ≤ m) hfθ_cd
    rw [← hfθ_1, hl_eq_taylor, hrem]
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
    have huθ : ∀ j ∈ A, 0 < a j + θ * da j := fun j hj ↦
      lt_of_lt_of_le (by linarith [(hA_pos j hj).1]) (hpos_seg θ hθ_icc j hj).1
    have hvθ : ∀ j ∈ A, 0 < b j + θ * db j := fun j hj ↦
      lt_of_lt_of_le (by linarith [(hA_pos j hj).2]) (hpos_seg θ hθ_icc j hj).2
    rw [iteratedDeriv_prod_smoothLogRatio_line A c a b da db huθ hvθ m]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_bd : ∀ γ ∈ suppMultiEq (A.disjSum A) m,
        |∏ j ∈ A,
          (mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
              (a j + θ * da j) (b j + θ * db j) /
            (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
          da j ^ (γ (Sum.inl j)) * db j ^ (γ (Sum.inr j))| ≤
        (160 * (m : ℝ) ^ 4 * (6 * δ)) ^ m := by
      intro γ hγ
      have hsum_m : ∑ j ∈ A, (γ (Sum.inl j) + γ (Sum.inr j)) = m := by
        have h1 := (mem_suppMultiEq.mp hγ).2
        rwa [Finset.sum_disjSum, ← Finset.sum_add_distrib] at h1
      rw [Finset.abs_prod]
      have hfact : ∏ j ∈ A, |(mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
            (a j + θ * da j) (b j + θ * db j) /
          (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
          da j ^ (γ (Sum.inl j)) * db j ^ (γ (Sum.inr j))| =
        (∏ j ∈ A, |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
            (a j + θ * da j) (b j + θ * db j)| /
          (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
        (∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j)))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity :
          (0 : ℝ) < ((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)), abs_pow, abs_pow]
        ring
      rw [hfact]
      have hder := prod_mixedDerivLogRatio_le A c (fun j ↦ a j + θ * da j)
        (fun j ↦ b j + θ * db j) huθ hvθ hγ
      have hrat_prod : (∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j)))) /
          (∏ j ∈ A, ((a j + θ * da j) ^ (γ (Sum.inl j)) * (b j + θ * db j) ^ (γ (Sum.inr j)))) ≤
          (6 * δ) ^ m := by
        rw [← Finset.prod_div_distrib]
        calc ∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j)) /
                ((a j + θ * da j) ^ (γ (Sum.inl j)) * (b j + θ * db j) ^ (γ (Sum.inr j))))
            ≤ ∏ j ∈ A, (6 * δ) ^ (γ (Sum.inl j) + γ (Sum.inr j)) := by
              refine Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg (by positivity)
                (mul_nonneg (pow_nonneg (huθ j hj).le _) (pow_nonneg (hvθ j hj).le _)))
                fun j hj ↦ ?_
              have hra : |da j| / (a j + θ * da j) ≤ 6 * δ := by
                rw [div_le_iff₀ (huθ j hj)]
                have h1 := (hsr_close j hj).2.1
                have h2 := (hpos_seg θ hθ_icc j hj).1
                dsimp only [da]; nlinarith only [h1, h2, hδ_pos]
              have hrb : |db j| / (b j + θ * db j) ≤ 6 * δ := by
                rw [div_le_iff₀ (hvθ j hj)]
                have h1 := (hsr_close j hj).2.2.2
                have h2 := (hpos_seg θ hθ_icc j hj).2
                dsimp only [db]; nlinarith only [h1, h2, hδ_pos]
              rw [mul_div_mul_comm, ← div_pow, ← div_pow, pow_add]
              exact mul_le_mul
                (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (huθ j hj).le) hra _)
                (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hvθ j hj).le) hrb _)
                (pow_nonneg (div_nonneg (abs_nonneg _) (hvθ j hj).le) _)
                (pow_nonneg (by positivity : (0 : ℝ) ≤ 6 * δ) _)
          _ = (6 * δ) ^ m := by rw [Finset.prod_pow_eq_pow_sum, hsum_m]
      calc (∏ j ∈ A, |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
              (a j + θ * da j) (b j + θ * db j)| /
            (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
          (∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j))))
          ≤ ((160 * (m : ℝ) ^ 4) ^ m /
              ∏ j ∈ A, ((a j + θ * da j) ^ (γ (Sum.inl j)) * (b j + θ * db j) ^ (γ (Sum.inr j)))) *
            (∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j)))) :=
            mul_le_mul_of_nonneg_right hder (Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = (160 * (m : ℝ) ^ 4) ^ m *
            ((∏ j ∈ A, (|da j| ^ (γ (Sum.inl j)) * |db j| ^ (γ (Sum.inr j)))) /
              ∏ j ∈ A, ((a j + θ * da j) ^ (γ (Sum.inl j)) * (b j +
                θ * db j) ^ (γ (Sum.inr j)))) := by
            ring
        _ ≤ (160 * (m : ℝ) ^ 4) ^ m * (6 * δ) ^ m :=
            mul_le_mul_of_nonneg_left hrat_prod (by positivity)
        _ = (160 * (m : ℝ) ^ 4 * (6 * δ)) ^ m := by rw [← mul_pow]
    calc ∑ γ ∈ suppMultiEq (A.disjSum A) m,
            |∏ j ∈ A, (mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
                (a j + θ * da j) (b j + θ * db j) /
              (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
              da j ^ (γ (Sum.inl j)) * db j ^ (γ (Sum.inr j))|
        ≤ ∑ _γ ∈ suppMultiEq (A.disjSum A) m, (160 * (m : ℝ) ^ 4 * (6 * δ)) ^ m :=
          Finset.sum_le_sum hterm_bd
      _ = ((suppMultiEq (A.disjSum A) m).card : ℝ) * (160 * (m : ℝ) ^ 4 * (6 * δ)) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (k : ℝ) * (d : ℝ)) ^ m * (160 * (R : ℝ) ^ 4 * (6 * δ)) ^ m := by
          have hcard1 : ((suppMultiEq (A.disjSum A) m).card : ℝ) ≤
              (2 * (k : ℝ) * (d : ℝ)) ^ m := by
            have hc := card_suppMultiEq_le (A.disjSum A) m
            rw [Finset.card_disjSum] at hc
            have h2kd : A.card + A.card ≤ 2 * k * d := by
              calc A.card + A.card = 2 * A.card := by ring
                _ ≤ 2 * (k * d) := Nat.mul_le_mul_left 2 hA_card
                _ = 2 * k * d := by ring
            exact_mod_cast hc.trans (Nat.pow_le_pow_left h2kd m)
          have hmR : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : m ≤ R)
          have hpowR : (160 * (m : ℝ) ^ 4 * (6 * δ)) ^ m ≤ (160 * (R : ℝ) ^ 4 * (6 * δ)) ^ m := by
            gcongr
          exact mul_le_mul hcard1 hpowR (by positivity) (by positivity)
      _ = (1920 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4 * δ) ^ m := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          dsimp only [δ]
          have hsimp : 1920 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4 *
              (1 / (25600 * (k : ℝ) * (d : ℝ) * (R : ℝ) ^ 4)) = 1920 / 25600 := by
            field_simp [hk_pos_r.ne', hd_pos_r.ne', hR_pos_r.ne']
          rw [hsimp]; norm_num
  -- **Term 2**: For any `2dR`-moment-matching measure `ν`, `ν.real Eᶜ ≤ 2 k d · (1/2)^m`.
  have hTerm2 : ∀ (ν : Measure (Fin n → ℝ)), IsMomentMatchingGaussian n (2 * d * R) ν →
      ν.real Eᶜ ≤ 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro ν hν
    have : IsProbabilityMeasure ν := hν.isProb
    have hEc : Eᶜ = ⋃ i : Fin k, ⋃ t ∈ Finset.range (d + 1), (E_it i t)ᶜ := by
      simp only [E, Set.compl_iInter]
    rw [hEc]
    have heach : ∀ (i : Fin k) (t : ℕ), t ≤ d → ν.real (E_it i t)ᶜ ≤ (1 / 2 : ℝ) ^ m := by
      intro i t ht
      by_cases h0 : polyGradSq t (phi i) x = 0
      · have hempty : (E_it i t)ᶜ = ∅ := by
          ext y
          simp only [Set.mem_compl_iff, E_it, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_not]
          rw [(good_zero_propagates hlam0 hp hgood i ht h0 y).2, polyGradNorm_eq_sqrt, h0,
            Real.sqrt_zero, mul_zero]
        rw [hempty, measureReal_empty]; positivity
      · have hpos_sq : 0 < polyGradSq t (phi i) x :=
          lt_of_le_of_ne (polyGradSq_nonneg _ _ _) (Ne.symm h0)
        have hpos_norm : 0 < polyGradNorm t (phi i) x := Real.sqrt_pos.mpr hpos_sq
        set thr : ℝ := δ * polyGradNorm t (phi i) x
        have hthr_pos : 0 < thr := mul_pos hδ_pos hpos_norm
        let Qpoly : MvPolynomial (Fin n) ℝ := (gradDiffSqPoly t (p i) x lam) ^ m
        have hQ_eval : ∀ y, MvPolynomial.eval y Qpoly =
            (polyGradDiffNorm t (p i) x lam y) ^ (2 * m) := fun y ↦ by
          simp only [Qpoly, map_pow, eval_gradDiffSqPoly, polyGradDiffNorm_eq_sqrt]
          rw [pow_mul, Real.sq_sqrt (polyGradDiffSq_nonneg _ _ _ _ _)]
        have hQ_deg : Qpoly.totalDegree ≤ 2 * d * R := by
          refine (MvPolynomial.totalDegree_pow _ m).trans ?_
          have h1 := totalDegree_gradDiffSqPoly_le t (p i) (hp i) x lam
          calc m * (gradDiffSqPoly t (p i) x lam).totalDegree
              ≤ m * (2 * d) := Nat.mul_le_mul_left m h1
            _ = 2 * d * m := by ring
            _ ≤ 2 * d * R := Nat.mul_le_mul_left (2 * d) (by omega)
        have hQ_int : Integrable (fun y ↦ (polyGradDiffNorm t (p i) x lam y) ^ (2 * m)) ν := by
          simpa only [← hQ_eval] using hν.integrable_poly Qpoly hQ_deg
        have hQ_eq : ∫ y, (polyGradDiffNorm t (p i) x lam y) ^ (2 * m) ∂ν =
            ∫ y, (polyGradDiffNorm t (p i) x lam y) ^ (2 * m) ∂stdGaussPi n := by
          simpa only [← hQ_eval] using hν.expect_eq Qpoly hQ_deg
        -- Markov inequality on `(E_it i t)ᶜ = {y | thr < polyGradDiffNorm ...}`
        have hmarkov : thr ^ (2 * m) * ν.real (E_it i t)ᶜ ≤
            ∫ y, (polyGradDiffNorm t (p i) x lam y) ^ (2 * m) ∂ν := by
          have hpt : ∀ y, (E_it i t)ᶜ.indicator (fun _ ↦ thr ^ (2 * m)) y ≤
              (polyGradDiffNorm t (p i) x lam y) ^ (2 * m) := fun y ↦ by
            by_cases hy : y ∈ (E_it i t)ᶜ
            · rw [Set.indicator_of_mem hy]
              have hlt : thr < polyGradDiffNorm t (p i) x lam y := not_le.mp hy
              exact pow_le_pow_left₀ hthr_pos.le hlt.le (2 * m)
            · rw [Set.indicator_of_notMem hy]
              exact pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) _
          have h1 := integral_mono ((integrable_const _).indicator (hEit_meas i t).compl) hQ_int hpt
          rwa [integral_indicator_const _ (hEit_meas i t).compl, smul_eq_mul, mul_comm] at h1
        have h2m_small : lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2 ≤ 1 / 2 := by
          have h2mR : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2m_le
          calc lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2
              ≤ lam * (d : ℝ) * (R : ℝ) / ε ^ 2 := by gcongr
            _ ≤ 1 / 4 := hlam_dR
            _ ≤ 1 / 2 := by norm_num
        have hmom := good_diffNorm_moment_le hε0 hlam0 hp hgood i ht (by omega : 1 ≤ 2 * m)
          h2m_small
        rw [hQ_eq] at hmarkov
        have hcomb := hmarkov.trans hmom
        have hpow_eq : (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^
            (((2 * m : ℕ) : ℝ) / 2) =
            (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ m := by
          rw [show (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [hpow_eq] at hcomb
        have hdiv : ν.real (E_it i t)ᶜ ≤
            (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2)) ^ m := by
          rw [← mul_le_mul_iff_left₀ (pow_pos hthr_pos (2 * m))]
          calc ν.real (E_it i t)ᶜ * thr ^ (2 * m)
              = thr ^ (2 * m) * ν.real (E_it i t)ᶜ := mul_comm _ _
            _ ≤ (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / ε ^ 2) ^ m *
                  polyGradNorm t (phi i) x ^ (2 * m) := hcomb
            _ = (2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2)) ^ m *
                  thr ^ (2 * m) := by
                dsimp only [thr]
                rw [mul_pow, pow_mul δ 2 m, ← mul_assoc, ← mul_pow]
                congr 2; field_simp [hε0.ne', hδ_pos.ne']
        refine hdiv.trans (pow_le_pow_left₀ (by positivity) ?_ m)
        have h2mR : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2m_le
        calc 2 * lam * (d : ℝ) * ((2 * m : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2)
            ≤ 2 * ((1 / 3000000000 : ℝ) * ε ^ 2 / ((k : ℝ) ^ 2 * (d : ℝ) ^ 3 * (R : ℝ) ^ 9)) *
                (d : ℝ) * (R : ℝ) / (ε ^ 2 * δ ^ 2) := by gcongr
          _ = (2 * 25600 ^ 2 / 3000000000 : ℝ) := by
              dsimp only [δ]
              field_simp [hε0.ne', hk_pos_r.ne', hd_pos_r.ne', hR_pos_r.ne']
          _ ≤ 1 / 2 := by norm_num
    calc ν.real (⋃ i : Fin k, ⋃ t ∈ Finset.range (d + 1), (E_it i t)ᶜ)
        ≤ ∑ i : Fin k, ν.real (⋃ t ∈ Finset.range (d + 1), (E_it i t)ᶜ) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin k, ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ν.real (⋃ t ∈ Finset.range (d + 1), (E_it i t)ᶜ)
              ≤ ∑ t ∈ Finset.range (d + 1), ν.real (E_it i t)ᶜ := measureReal_biUnion_finset_le _ _
            _ ≤ ∑ _t ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ m :=
                Finset.sum_le_sum fun t ht ↦ heach i t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
            _ = ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (k : ℝ) * ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m := by
          have hd2 : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
            push_cast; linarith only [hd1]
          calc (k : ℝ) * ((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m
              ≤ (k : ℝ) * (2 * (d : ℝ)) * (1 / 2 : ℝ) ^ m := by gcongr
            _ = 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m := by ring
  -- **Term 3**: Bound `∫ y, (eval y lPoly)^2 ∂stdGaussPi n ≤ 4`.
  have hTerm3_gauss : ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂stdGaussPi n ≤ 4 :=
    lem_molli_l2_bound hd hk_pos hR_ge4 h2m_le hε0 hlam0 hlam_bound9 hlam_dR p hp x hgood
      A hA_card hA_pos lPoly hlPoly_eval
  -- Combine Terms 1, 2, 3 for ANY `2dR`-moment-matching measure `ν`!
  have happrox : ∀ (ν : Measure (Fin n → ℝ)), IsMomentMatchingGaussian n (2 * d * R) ν →
      |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν -
        ∫ y, MvPolynomial.eval y lPoly ∂ν| ≤
        14 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
    intro ν hν
    have : IsProbabilityMeasure ν := hν.isProb
    have hG_int : Integrable (fun y ↦ mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)) ν :=
      integrable_mollifierG_shift _ _ _ _ _ _
    have hl_int : Integrable (fun y ↦ MvPolynomial.eval y lPoly) ν :=
      hν.integrable_poly lPoly hlPoly_deg_le
    have hl2_int : Integrable (fun y ↦ (MvPolynomial.eval y lPoly) ^ 2) ν := by
      simpa only [map_pow] using hν.integrable_poly (lPoly ^ 2) hlPoly_sq_deg_le
    have hl2_le : ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂ν ≤ 4 := by
      have heq : ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂ν =
          ∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂stdGaussPi n := by
        simpa only [map_pow] using hν.expect_eq (lPoly ^ 2) hlPoly_sq_deg_le
      rw [heq]; exact hTerm3_gauss
    have hEc_le : ν.real Eᶜ ≤ 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m := hTerm2 ν hν
    have hpt_abs : ∀ y,
        |mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) - MvPolynomial.eval y lPoly| ≤
        (1 / 2 : ℝ) ^ m + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y +
          |MvPolynomial.eval y lPoly| * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ E
      · have hnot : y ∉ Eᶜ := not_not.mpr hy
        rw [Set.indicator_of_notMem hnot, add_zero, mul_zero, add_zero]
        exact hTerm1 y hy
      · have hmem : y ∈ Eᶜ := hy
        rw [Set.indicator_of_mem hmem, mul_one]
        have htri := abs_sub (mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r))
          (MvPolynomial.eval y lPoly)
        have hG1 : |mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)| ≤ 1 := by
          rw [abs_of_nonneg (mollifierG_nonneg _ _ _ _)]; exact mollifierG_le_one _ _ _ _
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith
    have hint_l_ind : Integrable (fun y ↦
        |MvPolynomial.eval y lPoly| * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ν := by
      refine (hl2_int.add (integrable_const (1 : ℝ))).mono'
        (hl_int.aestronglyMeasurable.norm.mul (aestronglyMeasurable_const.indicator hE_meas.compl))
        (Eventually.of_forall fun y ↦ ?_)
      have hind1 : Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
        by_cases hy : y ∈ Eᶜ <;> simp [hy]
      have hind0 : 0 ≤ Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hind0)]
      dsimp only [Pi.add_apply]
      nlinarith only [hind1, hind0, abs_nonneg (MvPolynomial.eval y lPoly),
        sq_abs (MvPolynomial.eval y lPoly)]
    have hint_rhs : Integrable (fun y ↦ (1 / 2 : ℝ) ^ m + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y +
        |MvPolynomial.eval y lPoly| * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ν :=
      ((integrable_const _).add ((integrable_const (1 : ℝ)).indicator hE_meas.compl)).add hint_l_ind
    have hcs := integral_abs_mul_indicator_le hl2_int hl_int.aestronglyMeasurable hE_meas.compl
    have hhalf_m : (1 / 2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      have h1 : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
      rw [h1]
      have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(R : ℝ) / 4) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (R : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hR_le
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(R : ℝ) / 4)]
    have hsqrt_m : Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m) ≤
        4 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
      have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
      have hsq_le : 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m ≤
          (4 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(R : ℝ) / 4)) 2,
          ← Real.rpow_mul (by norm_num),
          show -(R : ℝ) / 4 * (2 : ℕ) = -(R : ℝ) / 2 by push_cast; ring]
        have h1 : (1 / 2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
            show (2 : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) = (2 : ℝ) ^ (1 + -(R : ℝ) / 2) by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (R : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hR_le
          linarith only [this]
        have h2 : 2 * (k : ℝ) * (d : ℝ) ≤ 8 * ((k : ℝ) * (d : ℝ)) ^ 2 := by
          nlinarith only [hkd1]
        calc 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m
            ≤ (8 * ((k : ℝ) * (d : ℝ)) ^ 2) * (2 * (2 : ℝ) ^ (-(R : ℝ) / 2)) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = (4 * (k : ℝ) * (d : ℝ)) ^ 2 * (2 : ℝ) ^ (-(R : ℝ) / 2) := by ring
      exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by positivity)])
    calc |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂ν -
            ∫ y, MvPolynomial.eval y lPoly ∂ν|
        = |∫ y, (mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) -
            MvPolynomial.eval y lPoly) ∂ν| := by rw [← integral_sub hG_int hl_int]
      _ ≤ ∫ y, |mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) -
            MvPolynomial.eval y lPoly| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, ((1 / 2 : ℝ) ^ m + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y +
            |MvPolynomial.eval y lPoly| * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂ν :=
          integral_mono (hG_int.sub hl_int).norm hint_rhs hpt_abs
      _ = (1 / 2 : ℝ) ^ m + ν.real Eᶜ +
            ∫ y, |MvPolynomial.eval y lPoly| * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y ∂ν := by
          have hint12 : Integrable
              (fun y ↦ (1 / 2 : ℝ) ^ m + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ν :=
            (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hE_meas.compl)
          rw [integral_add hint12 hint_l_ind,
            integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hE_meas.compl),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_indicator_const _ hE_meas.compl, smul_eq_mul, mul_one]
      _ ≤ (1 / 2 : ℝ) ^ m + ν.real Eᶜ +
            Real.sqrt (∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂ν) * Real.sqrt (ν.real Eᶜ) := by
          linarith
      _ ≤ (1 / 2 : ℝ) ^ m + 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m +
            Real.sqrt 4 * Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m) := by
          have hsq1 : Real.sqrt (∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂ν) ≤ Real.sqrt 4 :=
            Real.sqrt_le_sqrt hl2_le
          have hsq2 : Real.sqrt (ν.real Eᶜ) ≤ Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m) :=
            Real.sqrt_le_sqrt hEc_le
          have hmul : Real.sqrt (∫ y, (MvPolynomial.eval y lPoly) ^ 2 ∂ν) * Real.sqrt (ν.real Eᶜ) ≤
              Real.sqrt 4 * Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          linarith
      _ ≤ 14 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
          have hrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hrt4]
          have hkd1 : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith only [hk1, hd1]
          have h1 : (1 / 2 : ℝ) ^ m ≤ 2 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
            have := mul_le_mul_of_nonneg_right hkd1
              (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(R : ℝ) / 4))
            linarith
          have h2 : 2 * (k : ℝ) * (d : ℝ) * (1 / 2 : ℝ) ^ m ≤
              4 * (k : ℝ) * (d : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 4) := by
            have := mul_le_mul_of_nonneg_left hhalf_m (by positivity : 0 ≤ 2 * (k : ℝ) * (d : ℝ))
            linarith
          linarith
  -- Standard Gaussian itself satisfies `IsMomentMatchingGaussian n (2 * d * R)`.
  have hstd_mm : IsMomentMatchingGaussian n (2 * d * R) (stdGaussPi n) :=
    { isProb := inferInstance
      marginal_std := fun j ↦ by
        simpa [stdGaussPi_eq_pi] using
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq
      integrable_poly := fun q _ ↦ integrable_eval_stdGaussPi q
      expect_eq := fun _ _ ↦ rfl }
  have h1 := happrox μ hμ
  have h2 := happrox (stdGaussPi n) hstd_mm
  have hmatch : ∫ y, MvPolynomial.eval y lPoly ∂μ = ∫ y, MvPolynomial.eval y lPoly ∂stdGaussPi n :=
    hμ.expect_eq lPoly hlPoly_deg_le
  have htri : |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
      ∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n| ≤
      |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ -
        ∫ y, MvPolynomial.eval y lPoly ∂μ| +
      |∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n -
        ∫ y, MvPolynomial.eval y lPoly ∂stdGaussPi n| := by
    rw [hmatch]
    have heq : (∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ) -
        (∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n) =
        ((∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂μ) -
          (∫ y, MvPolynomial.eval y lPoly ∂stdGaussPi n)) -
        ((∫ y, mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r) ∂stdGaussPi n) -
          (∫ y, MvPolynomial.eval y lPoly ∂stdGaussPi n)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

end Papers.arxiv_2504_10904
