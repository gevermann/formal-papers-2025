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

public import Papers.arxiv_2504_10904.HermitePolynomials
import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Hypercontractivity (`thm:hc`)

Formalizes Gaussian hypercontractivity (`preliminary.tex:98-106`) for `arXiv:2504.10904`
unconditionally under standard Lean axioms:

* `polyNoiseOp`: the Gaussian noise operator `U_ρ` extended to arbitrary `ρ : ℝ` (including `ρ > 1`)
  on multivariate polynomials via Hermite expansions (`preliminary.tex:98-103`).
* **Theorem 2.6** (`thm_hc`, `preliminary.tex:104-106`): Gaussian hypercontractivity
  `‖p‖_q ≤ ‖U_{√(q-1)} p‖₂` for all real `2 ≤ q` and multivariate polynomials `p`, proved from
  Boolean hypercontractivity (`Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two`) via the discrete
  elementary-symmetric Hermite approximation and multivariate characteristic-function convergence.
* `gaussian_hypercontractivity_even`: even-integer corollary `𝔼[p^(2m)] ≤ 𝔼[(U_{√(2m-1)} p)^2]^m`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Polynomial Finset Real Filter Topology
open Cslib Cslib.BitString
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Extended Gaussian Noise Operator on Polynomials -/

/-- Extended Gaussian noise operator `U_ρ p` defined for arbitrary `ρ : ℝ` (including `ρ > 1`) via
the finite Hermite expansion `U_ρ h_α = ρ^|α| h_α` (`preliminary.tex:98-103`). -/
@[expose] noncomputable def polyNoiseOp {n : ℕ} (ρ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesLe n p.totalDegree,
    ρ ^ (multiNorm α) * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * multiHermite α y

theorem integral_polyNoiseOp_sq {n : ℕ} (ρ : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    ∫ y : Fin n → ℝ, (polyNoiseOp ρ p y) ^ 2 ∂stdGaussPi n =
      ∑ α ∈ multiIndicesLe n p.totalDegree,
        ρ ^ (2 * multiNorm α) * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α ^ 2 := by
  have hfun : ∀ y : Fin n → ℝ, (polyNoiseOp ρ p y) ^ 2 =
      ∑ α ∈ multiIndicesLe n p.totalDegree, ∑ β ∈ multiIndicesLe n p.totalDegree,
        (ρ ^ (multiNorm α) * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α *
          (ρ ^ (multiNorm β) * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) β)) *
        (multiHermite α y * multiHermite β y) := by
    intro y
    unfold polyNoiseOp
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [integral_const_mul]
      have horth : ∀ β, ∫ y, multiHermite α y * multiHermite β y ∂stdGaussPi n =
          if α = β then 1 else 0 := fun β ↦ integral_multiHermite_mul_multiHermite α β
      simp_rw [horth]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hα, ↓reduceIte]
      rw [two_mul, pow_add]; ring
    · intro β _
      exact (integrable_multiHermite_mul α β).const_mul _
  · intro α _
    refine MeasureTheory.integrable_finsetSum _ fun β _ ↦ ?_
    exact (integrable_multiHermite_mul α β).const_mul _

theorem polyNoiseOp_eq_gaussianNoiseOp {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    polyNoiseOp ρ p y = gaussianNoiseOp ρ (fun z ↦ MvPolynomial.eval z p) y := by
  have hfun : (fun z ↦ MvPolynomial.eval z p) =
      fun z ↦ ∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun w ↦ MvPolynomial.eval w p) α * multiHermite α z :=
    funext (eval_eq_sum_hermiteCoeff p)
  rw [hfun]
  unfold gaussianNoiseOp polyNoiseOp
  have hint : ∀ α ∈ multiIndicesLe n p.totalDegree,
      Integrable (fun g : Fin n → ℝ ↦
        hermiteCoeff (fun w ↦ MvPolynomial.eval w p) α *
          multiHermite α (fun i ↦ ρ * y i + Real.sqrt (1 - ρ ^ 2) * g i))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    intro α _
    refine Integrable.const_mul ?_ _
    -- `multiHermite α (ρ y + √(1-ρ²) g)` is a polynomial in `g`, hence integrable!
    let mp : MvPolynomial (Fin n) ℝ :=
      ∏ i : Fin n,
        (MvPolynomial.C (Real.sqrt ((α i)! : ℝ))⁻¹ *
          Polynomial.aeval (MvPolynomial.C (ρ * y i) +
            MvPolynomial.C (Real.sqrt (1 - ρ ^ 2)) * MvPolynomial.X i)
            ((Polynomial.hermite (α i)).map (algebraMap ℤ ℝ)))
    have heq : (fun g : Fin n → ℝ ↦
        multiHermite α (fun i ↦ ρ * y i + Real.sqrt (1 - ρ ^ 2) * g i)) =
        fun g ↦ MvPolynomial.eval g mp := by
      ext g
      rw [multiHermite_def]
      simp only [mp, map_prod, map_mul, MvPolynomial.eval_C]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [normalizedHermite_def, div_eq_inv_mul]
      congr 1
      rw [← Polynomial.eval_map_algebraMap]
      have heval_aeval : ∀ (Q : ℝ[X]) (u : MvPolynomial (Fin n) ℝ),
          MvPolynomial.eval g (Polynomial.aeval u Q) = Q.eval (MvPolynomial.eval g u) := by
        intro Q u
        induction Q using Polynomial.induction_on' with
        | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial k c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rw [heval_aeval]
      simp [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [heq]
    exact integrable_eval_stdGaussPi mp
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul]
  have heig := gaussianNoiseOp_multiHermite hρ α y
  unfold gaussianNoiseOp at heig
  rw [heig, multiNorm_eq_sum]; ring

/-! ### 2. Discrete Hermite Polynomials and Rademacher Moment Convergence -/

/-- Sign of a Boolean bit `(-1)^(b.toNat) ∈ {-1, +1}`. -/
private def radSign (b : Bool) : ℝ := (-1 : ℝ) ^ b.toNat

private theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

private theorem chi_singleton_eq_radSign {ι : Type*} (j : ι) (b : ι → Bool) :
    chi ℝ ({j} : Finset ι) b = radSign (b j) := by
  simp [chi, radSign]

/-- Normalized Rademacher sum `S_M(b) = (1/√M) ∑_{j : Fin M} (-1)^(b j)`. -/
private noncomputable def radSum (M : ℕ) (b : Fin M → Bool) : ℝ :=
  (∑ j : Fin M, radSign (b j)) / Real.sqrt (M : ℝ)

/-- Degree-`k` elementary symmetric sum of `M` Rademacher variables. -/
private def elemSymmBool (M k : ℕ) (b : Fin M → Bool) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k, chi ℝ S b

private theorem elemSymmBool_zero (M : ℕ) (b : Fin M → Bool) :
    elemSymmBool M 0 b = 1 := by
  simp [elemSymmBool, chi]

private theorem elemSymmBool_one (M : ℕ) (b : Fin M → Bool) :
    elemSymmBool M 1 b = ∑ j : Fin M, radSign (b j) := by
  unfold elemSymmBool
  rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [chi, radSign]

private theorem chi_insert_eq {ι : Type*} [DecidableEq ι] {S : Finset ι} {j : ι}
    (hj : j ∉ S) (b : ι → Bool) :
    chi ℝ (insert j S) b = radSign (b j) * chi ℝ S b := by
  simp [chi, radSign, Finset.prod_insert hj]

private theorem radSign_mul_chi_of_mem {ι : Type*} [DecidableEq ι] {S : Finset ι} {j : ι}
    (hj : j ∈ S) (b : ι → Bool) :
    radSign (b j) * chi ℝ S b = chi ℝ (S.erase j) b := by
  have h1 : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
  conv_lhs => rw [h1, chi_insert_eq (Finset.notMem_erase j S)]
  rw [← mul_assoc, ← sq, radSign_sq, one_mul]

/-- Exact three-term recurrence for `elemSymmBool`:
`(k + 1) e_{k+1}(b) = e_1(b) e_k(b) - (M - k + 1) e_{k-1}(b)` for `k ≥ 1`. -/
private theorem elemSymmBool_recurrence (M k : ℕ) (hk : 1 ≤ k) (b : Fin M → Bool) :
    ((k + 1 : ℕ) : ℝ) * elemSymmBool M (k + 1) b =
      elemSymmBool M 1 b * elemSymmBool M k b -
        ((M : ℝ) - (k : ℝ) + 1) * elemSymmBool M (k - 1) b := by
  have hprod : elemSymmBool M 1 b * elemSymmBool M k b =
      (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ∑ j ∈ Finset.univ \ S, chi ℝ (insert j S) b) +
      (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ∑ j ∈ S, chi ℝ (S.erase j) b) := by
    rw [elemSymmBool_one, elemSymmBool, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_mul]
    have hsplit : ∑ j : Fin M, radSign (b j) =
        (∑ j ∈ Finset.univ \ S, radSign (b j)) + ∑ j ∈ S, radSign (b j) := by
      rw [Finset.sum_sdiff (Finset.subset_univ S)]
    rw [hsplit, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact (chi_insert_eq (Finset.mem_sdiff.mp hj).2 b).symm
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact radSign_mul_chi_of_mem hj b
  have hup : (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ∑ j ∈ Finset.univ \ S, chi ℝ (insert j S) b) =
      ((k + 1 : ℕ) : ℝ) * elemSymmBool M (k + 1) b := by
    rw [elemSymmBool, Finset.mul_sum]
    have hbi : ∑ x ∈ (Finset.univ.powersetCard k).sigma (fun S ↦ Finset.univ \ S),
        chi ℝ (insert x.2 x.1) b =
        ∑ y ∈ (Finset.univ.powersetCard (k + 1)).sigma (fun T ↦ T), chi ℝ y.1 b := by
      refine Finset.sum_bij (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨S, j⟩ hx
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx
        rw [Finset.mem_sigma, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]⟩,
          Finset.mem_insert_self j S⟩
      · intro ⟨S₁, j₁⟩ h₁ ⟨S₂, j₂⟩ h₂ heq
        rw [Finset.mem_sigma, Finset.mem_sdiff] at h₁ h₂
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hT, hj⟩
        have hj' : j₁ = j₂ := eq_of_heq hj
        subst hj'
        have hS : S₁ = S₂ := by
          have := congrArg (fun T ↦ T.erase j₁) hT
          simpa [Finset.erase_insert h₁.2.2, Finset.erase_insert h₂.2.2] using this
        subst hS; rfl
      · intro ⟨T, j⟩ hy
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hy
        refine ⟨⟨T.erase j, j⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hy.2, hy.1.2]; omega⟩,
            Finset.mem_univ j, Finset.notMem_erase j T⟩
        · ext <;> simp [Finset.insert_erase hy.2]
      · intro _ _; rfl
    rw [Finset.sum_sigma, Finset.sum_sigma] at hbi
    rw [hbi]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    dsimp only
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  have hdown : (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ∑ j ∈ S, chi ℝ (S.erase j) b) =
      ((M : ℝ) - (k : ℝ) + 1) * elemSymmBool M (k - 1) b := by
    rw [elemSymmBool, Finset.mul_sum]
    have hbi : ∑ x ∈ (Finset.univ.powersetCard k).sigma (fun S ↦ S),
        chi ℝ (x.1.erase x.2) b =
        ∑ y ∈ (Finset.univ.powersetCard (k - 1)).sigma (fun U ↦ Finset.univ \ U), chi ℝ y.1 b := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨S, j⟩ hx
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hx.2, hx.1.2]⟩,
          Finset.mem_univ j, Finset.notMem_erase j S⟩
      · intro ⟨S₁, j₁⟩ h₁ ⟨S₂, j₂⟩ h₂ heq
        rw [Finset.mem_sigma] at h₁ h₂
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hU, hj⟩
        have hj' : j₁ = j₂ := eq_of_heq hj
        subst hj'
        have hS : S₁ = S₂ := by
          have := congrArg (insert j₁) hU
          simpa [Finset.insert_erase h₁.2, Finset.insert_erase h₂.2] using this
        subst hS; rfl
      · intro ⟨U, j⟩ hy
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy
        refine ⟨⟨insert j U, j⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hy.2.2, hy.1.2]; omega⟩,
            Finset.mem_insert_self j U⟩
        · ext <;> simp [Finset.erase_insert hy.2.2]
      · intro _ _; rfl
    rw [Finset.sum_sigma, Finset.sum_sigma] at hbi
    rw [hbi]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hcardU : U.card = k - 1 := (Finset.mem_powersetCard.mp hU).2
    have hleM : k - 1 ≤ M := by
      have := Finset.card_le_univ U
      rw [Fintype.card_fin] at this; omega
    have hcardSdiff : (Finset.univ \ U).card = M - (k - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hcardU]
    dsimp only
    rw [Finset.sum_const, hcardSdiff, nsmul_eq_mul]
    congr 1
    rw [Nat.cast_sub hleM, Nat.cast_sub hk]
    push_cast; ring
  linarith

/-- Discrete Hermite polynomial sequence `H_{M, k}` converging to `Polynomial.hermite k`. -/
private noncomputable def discHermitePoly (M : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
    Polynomial.X * discHermitePoly M (k + 1) -
      Polynomial.C (((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (M : ℝ))) * discHermitePoly M k

private theorem eval_discHermitePoly_eq_elemSymm {M : ℕ} (hM : 1 ≤ M) (k : ℕ) (b : Fin M → Bool) :
    (discHermitePoly M k).eval (radSum M b) =
      (k ! : ℝ) / (Real.sqrt (M : ℝ)) ^ k * elemSymmBool M k b := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [discHermitePoly, elemSymmBool_zero]
    | 1 => simp [discHermitePoly, elemSymmBool_one, radSum, div_eq_mul_inv, mul_comm]
    | k + 2 =>
      simp only [discHermitePoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hrec := elemSymmBool_recurrence M (k + 1) (by omega) b
      simp only [Nat.add_sub_cancel] at hrec
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
      have hsq_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have hrad : radSum M b = elemSymmBool M 1 b / Real.sqrt (M : ℝ) := by
        rw [radSum, elemSymmBool_one]
      rw [hrad]
      have hfac2 : ((k + 2)! : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac1 : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac2, pow_succ _ (k + 1), pow_succ _ k]
      have hterm : ((k + 2 : ℕ) : ℝ) * ((k + 1)! : ℝ) /
          (Real.sqrt (M : ℝ) ^ k * Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
          elemSymmBool M (k + 2) b =
          ((k + 1)! : ℝ) / (Real.sqrt (M : ℝ) ^ k * Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
          (((k + 2 : ℕ) : ℝ) * elemSymmBool M (k + 2) b) := by ring
      rw [hterm, hrec]
      rw [hfac1]
      field_simp [hsq_ne, hM_ne]
      rw [hsq]
      push_cast; ring

private theorem natDegree_discHermitePoly_le (M k : ℕ) :
    (discHermitePoly M k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [discHermitePoly]
    | 1 => simp [discHermitePoly]
    | k + 2 =>
      simp only [discHermitePoly]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have := ih (k + 1) (by omega)
        simp only [Polynomial.natDegree_X]; omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have := ih k (by omega)
        simp only [Polynomial.natDegree_C]; omega

private theorem tendsto_coeff_discHermitePoly (k j : ℕ) :
    Tendsto (fun M : ℕ ↦ (discHermitePoly M k).coeff j) atTop
      (𝓝 (((Polynomial.hermite k).map (algebraMap ℤ ℝ)).coeff j)) := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    match k with
    | 0 => simp [discHermitePoly, Polynomial.hermite_zero]
    | 1 => simp [discHermitePoly]
    | k + 2 =>
      have hh : (Polynomial.hermite (k + 2)).map (algebraMap ℤ ℝ) =
          Polynomial.X * (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ) -
            Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
        rw [Polynomial.hermite_succ_succ]
        simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast]
      rw [hh]
      simp only [discHermitePoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hX : Tendsto (fun M : ℕ ↦ (Polynomial.X * discHermitePoly M (k + 1)).coeff j) atTop
          (𝓝 ((Polynomial.X * (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ)).coeff j)) := by
        cases j with
        | zero => simp
        | succ j =>
          simp only [Polynomial.coeff_X_mul]
          exact ih (k + 1) (by omega) j
      have hc : Tendsto (fun M : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (M : ℝ))) atTop
          (𝓝 ((k + 1 : ℕ) : ℝ)) := by
        have hdiv : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
      exact hX.sub (hc.mul (ih k (by omega) j))

/-- Coefficients expanding `X^r` in the discrete Hermite basis `discHermitePoly M`. -/
private noncomputable def discPowCoeff (M : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k =>
    (if k = 0 then 0 else discPowCoeff M r (k - 1)) +
      ((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (M : ℝ)) * discPowCoeff M r (k + 1)

/-- Coefficients expanding `X^r` in the classical Hermite basis `Polynomial.hermite`. -/
private noncomputable def gaussPowCoeff : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k =>
    (if k = 0 then 0 else gaussPowCoeff r (k - 1)) +
      ((k + 1 : ℕ) : ℝ) * gaussPowCoeff r (k + 1)

private theorem discPowCoeff_eq_zero_of_lt (M r k : ℕ) (h : r < k) :
    discPowCoeff M r k = 0 := by
  induction r generalizing k with
  | zero => simp [discPowCoeff, Nat.ne_of_gt h]
  | succ r ih =>
    simp only [discPowCoeff]
    have h1 : (if k = 0 then (0 : ℝ) else discPowCoeff M r (k - 1)) = 0 := by
      split_ifs with hk0
      · rfl
      · exact ih (k - 1) (by omega)
    rw [h1, ih (k + 1) (by omega)]; ring

private theorem gaussPowCoeff_eq_zero_of_lt (r k : ℕ) (h : r < k) :
    gaussPowCoeff r k = 0 := by
  induction r generalizing k with
  | zero => simp [gaussPowCoeff, Nat.ne_of_gt h]
  | succ r ih =>
    simp only [gaussPowCoeff]
    have h1 : (if k = 0 then (0 : ℝ) else gaussPowCoeff r (k - 1)) = 0 := by
      split_ifs with hk0
      · rfl
      · exact ih (k - 1) (by omega)
    rw [h1, ih (k + 1) (by omega)]; ring

private theorem X_pow_eq_sum_discHermitePoly (M r : ℕ) :
    (Polynomial.X : ℝ[X]) ^ r =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C (discPowCoeff M r k) * discHermitePoly M k := by
  induction r with
  | zero => simp [discPowCoeff, discHermitePoly]
  | succ r ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (r + 1),
        Polynomial.X * (Polynomial.C (discPowCoeff M r k) * discHermitePoly M k) =
          Polynomial.C (discPowCoeff M r k) * discHermitePoly M (k + 1) +
            if k = 0 then 0
            else Polynomial.C ((k : ℝ) * (1 - ((k - 1 : ℕ) : ℝ) / (M : ℝ)) * discPowCoeff M r k) *
              discHermitePoly M (k - 1) := by
      intro k _
      cases k with
      | zero => simp [discHermitePoly]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, discHermitePoly]
        rw [show Polynomial.X *
              (Polynomial.C (discPowCoeff M r (k + 1)) * discHermitePoly M (k + 1)) =
            Polynomial.C (discPowCoeff M r (k + 1)) *
              (Polynomial.X * discHermitePoly M (k + 1)) by ring]
        simp only [map_mul]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    -- Re-index both sums onto `range (r + 2)`:
    have hA : ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (discPowCoeff M r k) * discHermitePoly M (k + 1) =
        ∑ k ∈ Finset.range (r + 2),
          Polynomial.C (if k = 0 then 0 else discPowCoeff M r (k - 1)) * discHermitePoly M k := by
      symm; rw [Finset.sum_range_succ']; simp
    have hB : ∑ k ∈ Finset.range (r + 1),
        (if k = 0 then (0 : ℝ[X])
        else Polynomial.C ((k : ℝ) * (1 - ((k - 1 : ℕ) : ℝ) / (M : ℝ)) * discPowCoeff M r k) *
          discHermitePoly M (k - 1)) =
        ∑ k ∈ Finset.range (r + 2),
          Polynomial.C (((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (M : ℝ)) * discPowCoeff M r (k + 1)) *
            discHermitePoly M k := by
      rw [Finset.sum_range_succ' (f := fun k ↦ if k = 0 then (0 : ℝ[X])
        else Polynomial.C ((k : ℝ) * (1 - ((k - 1 : ℕ) : ℝ) / (M : ℝ)) * discPowCoeff M r k) *
          discHermitePoly M (k - 1))]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one]
      rw [Finset.sum_range_succ (n := r + 1), Finset.sum_range_succ (n := r)]
      simp only [discPowCoeff_eq_zero_of_lt M r (r + 1) (by omega),
        discPowCoeff_eq_zero_of_lt M r (r + 2) (by omega), mul_zero, map_zero, zero_mul, add_zero]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [discPowCoeff, map_add, add_mul]

private theorem X_pow_eq_sum_hermite (r : ℕ) :
    (Polynomial.X : ℝ[X]) ^ r =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (gaussPowCoeff r k) * (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
  induction r with
  | zero => simp [gaussPowCoeff, Polynomial.hermite_zero]
  | succ r ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (r + 1),
        Polynomial.X *
            (Polynomial.C (gaussPowCoeff r k) * (Polynomial.hermite k).map (algebraMap ℤ ℝ)) =
          Polynomial.C (gaussPowCoeff r k) * (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ) +
            if k = 0 then 0
            else Polynomial.C ((k : ℝ) * gaussPowCoeff r k) *
              (Polynomial.hermite (k - 1)).map (algebraMap ℤ ℝ) := by
      intro k _
      cases k with
      | zero => simp [Polynomial.hermite_zero]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        have hh : (Polynomial.hermite (k + 2)).map (algebraMap ℤ ℝ) =
            Polynomial.X * (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ) -
              Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
          rw [Polynomial.hermite_succ_succ]
          simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast]
        rw [hh]; simp only [map_mul]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (gaussPowCoeff r k) * (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ) =
        ∑ k ∈ Finset.range (r + 2),
          Polynomial.C (if k = 0 then 0 else gaussPowCoeff r (k - 1)) *
            (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
      symm; rw [Finset.sum_range_succ']; simp
    have hB : ∑ k ∈ Finset.range (r + 1),
        (if k = 0 then (0 : ℝ[X])
        else Polynomial.C ((k : ℝ) * gaussPowCoeff r k) *
          (Polynomial.hermite (k - 1)).map (algebraMap ℤ ℝ)) =
        ∑ k ∈ Finset.range (r + 2),
          Polynomial.C (((k + 1 : ℕ) : ℝ) * gaussPowCoeff r (k + 1)) *
            (Polynomial.hermite k).map (algebraMap ℤ ℝ) := by
      rw [Finset.sum_range_succ' (f := fun k ↦ if k = 0 then (0 : ℝ[X])
        else Polynomial.C ((k : ℝ) * gaussPowCoeff r k) *
          (Polynomial.hermite (k - 1)).map (algebraMap ℤ ℝ))]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one]
      rw [Finset.sum_range_succ (n := r + 1), Finset.sum_range_succ (n := r)]
      simp only [gaussPowCoeff_eq_zero_of_lt r (r + 1) (by omega),
        gaussPowCoeff_eq_zero_of_lt r (r + 2) (by omega), mul_zero, map_zero, zero_mul, add_zero]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gaussPowCoeff, map_add, add_mul]

private theorem tendsto_discPowCoeff (r k : ℕ) :
    Tendsto (fun M : ℕ ↦ discPowCoeff M r k) atTop (𝓝 (gaussPowCoeff r k)) := by
  induction r generalizing k with
  | zero => simp [discPowCoeff, gaussPowCoeff]
  | succ r ih =>
    simp only [discPowCoeff, gaussPowCoeff]
    have h1 : Tendsto (fun M : ℕ ↦ if k = 0 then (0 : ℝ) else discPowCoeff M r (k - 1)) atTop
        (𝓝 (if k = 0 then 0 else gaussPowCoeff r (k - 1))) := by
      split_ifs
      · exact tendsto_const_nhds
      · exact ih (k - 1)
    have h2 : Tendsto (fun M : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (M : ℝ))) atTop
        (𝓝 ((k + 1 : ℕ) : ℝ)) := by
      have hdiv : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
    exact h1.add (h2.mul (ih (k + 1)))

private theorem expect_elemSymmBool (M k : ℕ) :
    (𝔼 b : Fin M → Bool, elemSymmBool M k b) = if k = 0 then 1 else 0 := by
  unfold elemSymmBool
  rw [Finset.expect_sum_comm]
  cases k with
  | zero => simp [chi]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hne : S ≠ ∅ := by
      intro h; subst h
      have := (Finset.mem_powersetCard.mp hS).2
      simp at this
    have h1 := expect_chi_mul_chi (ι := Fin M) S ∅
    simpa [chi, hne] using h1

private theorem expect_radSum_pow_eq_discPowCoeff {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    (𝔼 b : Fin M → Bool, (radSum M b) ^ r) = discPowCoeff M r 0 := by
  have hexp : ∀ b : Fin M → Bool, (radSum M b) ^ r =
      ∑ k ∈ Finset.range (r + 1), discPowCoeff M r k *
        ((k ! : ℝ) / (Real.sqrt (M : ℝ)) ^ k * elemSymmBool M k b) := by
    intro b
    have h1 := congrArg (Polynomial.evalRingHom (radSum M b)) (X_pow_eq_sum_discHermitePoly M r)
    simp only [map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [eval_discHermitePoly_eq_elemSymm hM]
  simp_rw [hexp]
  rw [Finset.expect_sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range r,
      𝔼 b : Fin M → Bool, discPowCoeff M r (k + 1) *
        (((k + 1)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (k + 1) * elemSymmBool M (k + 1) b) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_expect, expect_elemSymmBool]
    simp
  rw [hrest, zero_add]
  simp [elemSymmBool_zero]

private theorem integral_pow_gaussianReal_eq_gaussPowCoeff (r : ℕ) :
    (∫ t : ℝ, t ^ r ∂gaussianReal 0 1) = gaussPowCoeff r 0 := by
  have hexp : ∀ t : ℝ, t ^ r =
      ∑ k ∈ Finset.range (r + 1), gaussPowCoeff r k * aeval t (Polynomial.hermite k) := by
    intro t
    have h1 := congrArg (Polynomial.evalRingHom t) (X_pow_eq_sum_hermite r)
    simp only [map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_map_algebraMap] at h1
    exact h1
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range r,
        ∫ t : ℝ, gaussPowCoeff r (k + 1) * aeval t (Polynomial.hermite (k + 1)) ∂gaussianReal 0 1 =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul]
      have h0 := integral_aeval_hermite_mul_aeval_hermite 0 (k + 1)
      simp only [Polynomial.hermite_zero, map_one, one_mul, Nat.zero_ne_add_one, ↓reduceIte] at h0
      rw [h0, mul_zero]
    rw [hrest, zero_add, integral_const_mul]
    simp [Polynomial.hermite_zero]
  · intro k _
    have hpoly : (fun t : ℝ ↦ gaussPowCoeff r k * aeval t (Polynomial.hermite k)) =
        fun t ↦ (Polynomial.C (gaussPowCoeff r k) *
          (Polynomial.hermite k).map (algebraMap ℤ ℝ)).eval t := by
      ext t
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    rw [hpoly]
    exact (TauCeti.memLp_two_eval_gaussianReal 0 1 _).integrable one_le_two

private theorem tendsto_expect_radSum_pow (r : ℕ) :
    Tendsto (fun M : ℕ ↦ 𝔼 b : Fin M → Bool, (radSum M b) ^ r) atTop
      (𝓝 (∫ t : ℝ, t ^ r ∂gaussianReal 0 1)) := by
  rw [integral_pow_gaussianReal_eq_gaussPowCoeff]
  refine (tendsto_discPowCoeff r 0).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (expect_radSum_pow_eq_discPowCoeff hM r).symm

/-- Product expectation on `Fin n × Fin M → Bool` splits across coordinates `Fin n`. -/
private theorem expect_prod_boolMatrix {n M : ℕ} (f : Fin n → (Fin M → Bool) → ℝ) :
    (𝔼 b : Fin n × Fin M → Bool, ∏ i : Fin n, f i (fun j ↦ b (i, j))) =
      ∏ i : Fin n, 𝔼 c : Fin M → Bool, f i c := by
  let e : (Fin n × Fin M → Bool) ≃ (Fin n → (Fin M → Bool)) := Equiv.curry (Fin n) (Fin M) Bool
  have h1 : (𝔼 b : Fin n × Fin M → Bool, ∏ i : Fin n, f i (fun j ↦ b (i, j))) =
      𝔼 g : Fin n → (Fin M → Bool), ∏ i : Fin n, f i (g i) := by
    rw [← Fintype.expect_equiv e]
    intro b; rfl
  rw [h1]
  simp only [Finset.expect_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, inv_pow]

/-- Multivariate polynomial expectation at independent Rademacher sums converges to its Gaussian
expectation. -/
private theorem tendsto_expect_eval_radSum {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Tendsto (fun M : ℕ ↦ 𝔼 b : Fin n × Fin M → Bool,
        MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) P) atTop
      (𝓝 (∫ x : Fin n → ℝ, MvPolynomial.eval x P ∂stdGaussPi n)) := by
  have hexp : ∀ M (b : Fin n × Fin M → Bool),
      MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) P =
        ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, (radSum M (fun j ↦ b (i, j))) ^ (s i) := by
    intro M b
    rw [MvPolynomial.eval_eq']
  have hgauss : ∫ x : Fin n → ℝ, MvPolynomial.eval x P ∂stdGaussPi n =
      ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, ∫ t : ℝ, t ^ (s i) ∂gaussianReal 0 1 := by
    have hfn : ∀ x : Fin n → ℝ, MvPolynomial.eval x P =
        ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, (x i) ^ (s i) := by
      intro x
      rw [MvPolynomial.eval_eq']
    simp_rw [hfn]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul, integral_prod_pow_stdGaussPi]
    · intro s _
      exact (integrable_prod_pow_stdGaussPi fun i ↦ s i).const_mul _
  simp_rw [hexp, Finset.expect_sum_comm, ← Finset.mul_expect]
  have hprod_eq : ∀ s : Fin n →₀ ℕ, ∀ M : ℕ,
      (𝔼 b : Fin n × Fin M → Bool, ∏ i : Fin n, (radSum M (fun j ↦ b (i, j))) ^ (s i)) =
        ∏ i : Fin n, 𝔼 c : Fin M → Bool, (radSum M c) ^ (s i) :=
    fun s M ↦ expect_prod_boolMatrix (fun i c ↦ (radSum M c) ^ (s i))
  simp_rw [hprod_eq]
  rw [hgauss]
  refine tendsto_finsetSum P.support fun s _ ↦ ?_
  refine tendsto_const_nhds.mul ?_
  exact tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_expect_radSum_pow (s i)

/-! ### 3. Discrete Approximation of `U_ρ` and Boolean-to-Gaussian Hypercontractivity (`thm:hc`) -/

/-- The discrete multi-Hermite function on `Fin n × Fin M → Bool` built from `elemSymmBool`. -/
private noncomputable def discMultiHermite {n : ℕ} (M : ℕ) (α : Fin n → ℕ)
    (b : Fin n × Fin M → Bool) : ℝ :=
  ∏ i : Fin n,
    (Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) *
      elemSymmBool M (α i) (fun j ↦ b (i, j))

/-- Express `discMultiHermite M α` as a sum of Fourier characters `chi ℝ S` of exact cardinality
`multiNorm α`, so `noiseOp ρ` scales it by `ρ ^ (multiNorm α)`. -/
private theorem noiseOp_discMultiHermite {n : ℕ} (M : ℕ) (ρ : ℝ) (α : Fin n → ℕ)
    (b : Fin n × Fin M → Bool) :
    noiseOp ρ (discMultiHermite M α) b = ρ ^ (multiNorm α) * discMultiHermite M α b := by
  let injMk : Fin n → Fin M ↪ Fin n × Fin M :=
    fun i ↦ ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : ∀ (f : Fin n → Finset (Fin M)),
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        fun i ↦ (f i).map (injMk i) := by
    intro f i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm
  have hchi_prod : ∀ (f : Fin n → Finset (Fin M)) (x : Fin n × Fin M → Bool),
      (∏ i : Fin n, chi ℝ (f i) (fun j ↦ x (i, j))) =
        chi ℝ (Finset.univ.biUnion fun i ↦ (f i).map (injMk i)) x := by
    intro f x
    unfold chi
    rw [Finset.prod_biUnion (hdisj f)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_map]; rfl
  have hcard_union : ∀ f ∈ Fintype.piFinset (fun i : Fin n ↦
      (Finset.univ : Finset (Fin M)).powersetCard (α i)),
      (Finset.univ.biUnion fun i ↦ (f i).map (injMk i)).card =
        multiNorm α := by
    intro f hf
    rw [Finset.card_biUnion (hdisj f)]
    rw [multiNorm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_map]
    exact (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) i)).2
  let c : ℝ := ∏ i : Fin n, Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)
  have hfun : discMultiHermite M α = fun x ↦ c *
      ∑ f ∈ Fintype.piFinset (fun i : Fin n ↦
        (Finset.univ : Finset (Fin M)).powersetCard (α i)),
        chi ℝ (Finset.univ.biUnion fun i ↦ (f i).map (injMk i)) x := by
    ext x
    unfold discMultiHermite elemSymmBool
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ ↦ hchi_prod f x
  rw [hfun, noiseOp_const_mul]
  have hsum_noise : ∀ {κ : Type} (s : Finset κ) (g : κ → (Fin n × Fin M → Bool) → ℝ)
      (x : Fin n × Fin M → Bool),
      noiseOp ρ (fun y ↦ ∑ k ∈ s, g k y) x = ∑ k ∈ s, noiseOp ρ (g k) x := by
    intro κ s g x
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact noiseOp_const ρ 0 x
    | cons a s ha ih =>
      simp only [Finset.sum_cons, noiseOp_add, ih]
  have hsn := hsum_noise (Fintype.piFinset (fun i : Fin n ↦
    (Finset.univ : Finset (Fin M)).powersetCard (α i)))
    (fun f x ↦ chi ℝ (Finset.univ.biUnion fun i ↦ (f i).map (injMk i)) x) b
  rw [hsn]
  have hterms : ∀ f ∈ Fintype.piFinset (fun i : Fin n ↦
      (Finset.univ : Finset (Fin M)).powersetCard (α i)),
      noiseOp ρ (chi ℝ (Finset.univ.biUnion fun i ↦ (f i).map (injMk i))) b =
        ρ ^ (multiNorm α) * chi ℝ (Finset.univ.biUnion fun i ↦ (f i).map (injMk i)) b := by
    intro f hf
    rw [noiseOp_chi, hcard_union f hf]
  rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]; ring

private theorem expect_discMultiHermite_mul {n : ℕ} {M : ℕ} (_hM : 1 ≤ M) (α β : Fin n → ℕ) :
    (𝔼 b : Fin n × Fin M → Bool, discMultiHermite M α b * discMultiHermite M β b) =
      if α = β then
        ∏ i : Fin n, ((α i)! : ℝ) * (M.choose (α i) : ℝ) / (M : ℝ) ^ (α i)
      else 0 := by
  have hfn : ∀ b : Fin n × Fin M → Bool,
      discMultiHermite M α b * discMultiHermite M β b =
        ∏ i : Fin n,
          ((Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) *
            elemSymmBool M (α i) (fun j ↦ b (i, j))) *
          ((Real.sqrt ((β i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (β i)) *
            elemSymmBool M (β i) (fun j ↦ b (i, j))) := by
    intro b; unfold discMultiHermite; rw [← Finset.prod_mul_distrib]
  simp_rw [hfn]
  rw [expect_prod_boolMatrix (f := fun i c ↦
    ((Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) * elemSymmBool M (α i) c) *
    ((Real.sqrt ((β i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (β i)) * elemSymmBool M (β i) c))]
  have h1d : ∀ (a b' : ℕ),
      (𝔼 c : Fin M → Bool, elemSymmBool M a c * elemSymmBool M b' c) =
        if a = b' then (M.choose a : ℝ) else 0 := by
    intro a b'
    unfold elemSymmBool
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    have hinner : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
        (𝔼 c : Fin M → Bool, ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard b',
          chi ℝ S c * chi ℝ T c) =
        if a = b' then 1 else 0 := by
      intro S hS
      rw [Finset.expect_sum_comm]
      simp_rw [expect_chi_mul_chi]
      by_cases hab : a = b'
      · subst hab
        simp [hS]
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hne : S ≠ T := by
          intro h; subst h
          exact hab ((Finset.mem_powersetCard.mp hS).2.symm.trans (Finset.mem_powersetCard.mp hT).2)
        simp [hne]
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hab
    · simp [Finset.card_powersetCard]
    · simp
  by_cases hαβ : α = β
  · subst hαβ
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpull : ∀ c : Fin M → Bool,
        ((Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) * elemSymmBool M (α i) c) *
        ((Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) * elemSymmBool M (α i) c) =
        ((Real.sqrt ((α i)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i)) ^ 2) *
          (elemSymmBool M (α i) c * elemSymmBool M (α i) c) := fun c ↦ by ring
    simp_rw [hpull, ← Finset.mul_expect, h1d]
    simp only [↓reduceIte]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (α i) 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · simp only [hαβ, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, α i₀ ≠ β i₀ := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hpull : ∀ c : Fin M → Bool,
        ((Real.sqrt ((α i₀)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i₀)) * elemSymmBool M (α i₀) c) *
        ((Real.sqrt ((β i₀)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (β i₀)) * elemSymmBool M (β i₀) c) =
        ((Real.sqrt ((α i₀)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (α i₀)) *
          (Real.sqrt ((β i₀)! : ℝ) / (Real.sqrt (M : ℝ)) ^ (β i₀))) *
          (elemSymmBool M (α i₀) c * elemSymmBool M (β i₀) c) := fun c ↦ by ring
    simp_rw [hpull, ← Finset.mul_expect, h1d]
    simp only [hi₀, ↓reduceIte, mul_zero]

private theorem factorial_mul_choose_div_pow_le_one (M k : ℕ) (hM : 1 ≤ M) :
    ((k ! : ℝ) * (M.choose k : ℝ)) / (M : ℝ) ^ k ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_one (pow_pos hMpos k)]
  have hnat : k ! * M.choose k ≤ M ^ k := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have hdvd : k ! ∣ M.descFactorial k := Nat.factorial_dvd_descFactorial M k
    rw [Nat.mul_div_cancel' hdvd]
    exact Nat.descFactorial_le_pow M k
  exact_mod_cast hnat

private theorem discMultiHermite_eq_poly {n : ℕ} {M : ℕ} (hM : 1 ≤ M) (α : Fin n → ℕ)
    (b : Fin n × Fin M → Bool) :
    discMultiHermite M α b =
      ∏ i : Fin n,
        (discHermitePoly M (α i)).eval (radSum M (fun j ↦ b (i, j))) /
          Real.sqrt ((α i)! : ℝ) := by
  unfold discMultiHermite
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_discHermitePoly_eq_elemSymm hM]
  have hpos : Real.sqrt ((α i)! : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (α i)))
  have hsq : Real.sqrt ((α i)! : ℝ) ^ 2 = ((α i)! : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  field_simp [hpos]
  rw [hsq]; ring

private noncomputable def radVec (n M : ℕ) (b : Fin n × Fin M → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ radSum M (fun j ↦ b (i, j)))

private noncomputable def unifBool (n M : ℕ) : Measure (Fin n × Fin M → Bool) :=
  ((Fintype.card (Fin n × Fin M → Bool) : ℝ≥0∞)⁻¹) • Measure.count

private theorem isProbabilityMeasure_unifBool (n M : ℕ) :
    IsProbabilityMeasure (unifBool n M) := by
  refine ⟨?_⟩
  simp only [unifBool, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have hcast : ((Fintype.card (Fin n × Fin M → Bool) : ℕ∞) : ℝ≥0∞) =
      (Fintype.card (Fin n × Fin M → Bool) : ℝ≥0∞) := by simp
  rw [hcast, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)]

private theorem integral_unifBool_real (n M : ℕ) (h : (Fin n × Fin M → Bool) → ℝ) :
    ∫ b, h b ∂(unifBool n M) = 𝔼 b : Fin n × Fin M → Bool, h b := by
  have := isProbabilityMeasure_unifBool n M
  rw [integral_fintype Integrable.of_finite]
  simp only [unifBool, Measure.real, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.expect_univ, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast, Finset.mul_sum]

private theorem integral_unifBool_complex (n M : ℕ) (h : (Fin n × Fin M → Bool) → ℂ) :
    ∫ b, h b ∂(unifBool n M) = 𝔼 b : Fin n × Fin M → Bool, h b := by
  have := isProbabilityMeasure_unifBool n M
  rw [integral_fintype Integrable.of_finite]
  simp only [unifBool, Measure.real, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.expect_univ, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Finset.mul_sum]

private noncomputable def radProbMeasure (n M : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  have := isProbabilityMeasure_unifBool n M
  ⟨(unifBool n M).map (radVec n M),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
      (isProbabilityMeasure_unifBool n M)⟩

private theorem tendsto_cos_div_sqrt_pow (u : ℝ) :
    Tendsto (fun M : ℕ ↦ (Real.cos (u / Real.sqrt (M : ℝ))) ^ M) atTop
      (𝓝 (Real.exp (-(u ^ 2 / 2)))) := by
  have hu0 : Tendsto (fun M : ℕ ↦ u / Real.sqrt (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcos_pos : ∀ᶠ M : ℕ in atTop, 0 < Real.cos (u / Real.sqrt (M : ℝ)) := by
    have hc : Tendsto (fun M : ℕ ↦ Real.cos (u / Real.sqrt (M : ℝ))) atTop (𝓝 1) := by
      have := Real.continuous_cos.continuousAt.tendsto.comp hu0
      simpa only [Function.comp_def, Real.cos_zero] using this
    exact hc.eventually (Ioi_mem_nhds zero_lt_one)
  have hcos_ne : ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.cos x ≠ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
      self_mem_nhdsWithin] with x hx hne
    intro h1'
    have hsin2 : Real.sin (x / 2) = 0 := by
      have hcos2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at this
        linarith
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hx.1])) hsin2
    · exact ne_of_gt
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2])) hsin2
  have hlog_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log (Real.cos (u / Real.sqrt (M : ℝ))))
      atTop (𝓝 (-(u ^ 2 / 2))) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.cos x - 1) / x ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ))) := by
      have hsin := Real.hasDerivAt_sin 0
      rw [Real.cos_zero] at hsin
      have hsin_lim : Tendsto (fun x : ℝ ↦ Real.sin (x / 2) / (x / 2)) (𝓝[≠] 0) (𝓝 1) := by
        have hdiv : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun x : ℝ ↦ x / 2) := continuous_id.div_const 2
            have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
            simpa using ht
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact div_ne_zero hx two_ne_zero
        have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hsin).comp hdiv
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        simp [Real.sin_zero, smul_eq_mul, div_eq_inv_mul]
      have hrew : ∀ x ≠ (0 : ℝ), (Real.cos x - 1) / x ^ 2 =
          -(1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
        intro x hx
        have hcos2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
          have := Real.cos_two_mul' (x / 2)
          rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at this
          linarith
        rw [hcos2]; field_simp [hx]; ring
      have hlim := (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul (hsin_lim.pow 2)
      simp only [one_pow, mul_one] at hlim
      exact hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hrew x hx).symm)
    have h2 : Tendsto (fun x : ℝ ↦ Real.log (Real.cos x) / (Real.cos x - 1))
        (𝓝[≠] 0) (𝓝 1) := by
      have hlog1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
      have hslope := hasDerivAt_iff_tendsto_slope.mp hlog1
      have hcos_tend : Tendsto Real.cos (𝓝[≠] 0) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hcos_ne
        have ht := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa [Real.cos_zero] using ht
      have hcomp := hslope.comp hcos_tend
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope, Real.log_one, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    by_cases hu : u = 0
    · subst hu; simp
    · have hxu : Tendsto (fun M : ℕ ↦ u / Real.sqrt (M : ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0
          (by filter_upwards [Filter.eventually_ge_atTop 1] with M hM
              exact div_ne_zero hu (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hM))))
      have hprod := (h2.comp hxu).mul (h1.comp hxu)
      simp only [one_mul] at hprod
      have hscaled := hprod.const_mul (u ^ 2)
      rw [show u ^ 2 * -(1 / 2 : ℝ) = -(u ^ 2 / 2) by ring] at hscaled
      refine hscaled.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hcos_pos, hxu.eventually hcos_ne]
        with M hM _ hcosne
      have hsub_ne : Real.cos (u / Real.sqrt (M : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hcosne
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hsq : (u / Real.sqrt (M : ℝ)) ^ 2 = u ^ 2 / (M : ℝ) := by
        rw [div_pow, Real.sq_sqrt hMpos.le]
      dsimp only [Function.comp_apply]
      rw [hsq]
      field_simp [hsub_ne, ne_of_gt hMpos, hu]
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [hcos_pos] with M hpos
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private theorem tendsto_radProbMeasure_stdGaussian (n : ℕ) :
    Tendsto (radProbMeasure n) atTop
      (𝓝 (stdGaussian (EuclideanSpace ℝ (Fin n))).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hcf_std : charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) t =
      Complex.exp (-(‖t‖ ^ 2 / 2 : ℝ)) := by
    rw [charFun_stdGaussian]
    congr 1; push_cast; ring
  have hcf_rad : ∀ M ≥ 1,
      charFun (radProbMeasure n M : Measure (EuclideanSpace ℝ (Fin n))) t =
        ∏ i : Fin n, (Complex.ofReal (Real.cos (t i / Real.sqrt (M : ℝ)))) ^ M := by
    intro M hM
    change charFun ((unifBool n M).map (radVec n M)) t = _
    rw [charFun_apply]
    have := isProbabilityMeasure_unifBool n M
    rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
    rw [integral_unifBool_complex]
    have hinner : ∀ b : Fin n × Fin M → Bool,
        Complex.exp ((inner ℝ (radVec n M b) t : ℝ) * Complex.I) =
          ∏ i : Fin n, ∏ j : Fin M,
            Complex.exp (((t i / Real.sqrt (M : ℝ)) * radSign (b (i, j)) : ℝ) * Complex.I) := by
      intro b
      have hdot : inner ℝ (radVec n M b) t =
          ∑ i : Fin n, ∑ j : Fin M, (t i / Real.sqrt (M : ℝ)) * radSign (b (i, j)) := by
        rw [real_inner_comm, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [radVec, WithLp.ofLp_toLp, radSum, RCLike.inner_apply, conj_trivial]
        rw [← Finset.mul_sum]; ring
      rw [hdot]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hinner]
    have hprod_all : (𝔼 b : Fin n × Fin M → Bool,
        ∏ p : Fin n × Fin M,
          Complex.exp (((t p.1 / Real.sqrt (M : ℝ)) * radSign (b p) : ℝ) * Complex.I)) =
        ∏ p : Fin n × Fin M,
          𝔼 s : Bool,
            Complex.exp (((t p.1 / Real.sqrt (M : ℝ)) * radSign s : ℝ) * Complex.I) := by
      simp only [Finset.expect_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_bool, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum,
        Nat.cast_pow, inv_pow]
    have hrew : (fun b : Fin n × Fin M → Bool ↦
        ∏ i : Fin n, ∏ j : Fin M,
          Complex.exp (((t i / Real.sqrt (M : ℝ)) * radSign (b (i, j)) : ℝ) * Complex.I)) =
        fun b ↦ ∏ p : Fin n × Fin M,
          Complex.exp (((t p.1 / Real.sqrt (M : ℝ)) * radSign (b p) : ℝ) * Complex.I) := by
      ext b; rw [Fintype.prod_prod_type]
    rw [hrew, hprod_all, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1d :
        (𝔼 s : Bool, Complex.exp (((t i / Real.sqrt (M : ℝ)) * radSign s : ℝ) * Complex.I)) =
          Complex.ofReal (Real.cos (t i / Real.sqrt (M : ℝ))) := by
      simp only [Finset.expect_univ, Fintype.card_bool, Fintype.sum_bool, radSign,
        Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, mul_neg, mul_one,
        NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Complex.ofReal_neg, neg_mul]
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      push_cast; ring
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1d]
  have hcos_lim : ∀ u : ℝ,
      Tendsto (fun M : ℕ ↦ (Complex.ofReal (Real.cos (u / Real.sqrt (M : ℝ)))) ^ M) atTop
        (𝓝 (Complex.exp (-(u ^ 2 / 2 : ℝ)))) := by
    intro u
    have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cos_div_sqrt_pow u)
    rw [Complex.ofReal_exp, Complex.ofReal_neg] at hcast
    refine hcast.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    simp [Complex.ofReal_pow]
  change Tendsto (fun M ↦ charFun (radProbMeasure n M : Measure _) t) atTop
    (𝓝 (charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) t))
  rw [hcf_std]
  have hnorm_sq : -(‖t‖ ^ 2 / 2 : ℝ) = ∑ i : Fin n, -((t i) ^ 2 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  have hprod_exp : Complex.exp (-(‖t‖ ^ 2 / 2 : ℝ)) =
      ∏ i : Fin n, Complex.exp (-((t i) ^ 2 / 2 : ℝ)) := by
    rw [← Complex.ofReal_neg, hnorm_sq, Complex.ofReal_sum, Complex.exp_sum]
    simp only [Complex.ofReal_neg]
  rw [hprod_exp]
  have htend_prod := tendsto_finsetProd Finset.univ fun i _ ↦ hcos_lim (t i)
  refine htend_prod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (hcf_rad M hM).symm

/-- **Theorem 2.6** (`thm:hc`, `preliminary.tex:104-106`): Gaussian hypercontractivity for
multivariate polynomials and any real exponent `2 ≤ q < ∞`:
`(𝔼_{y ~ 𝒩(0,1)^n}[|p(y)|^q])^(1/q) ≤ √(𝔼_{y ~ 𝒩(0,1)^n}[(U_{√(q-1)} p(y))²])`. -/
theorem thm_hc {n : ℕ} {q : ℝ} (hq : 2 ≤ q) (p : MvPolynomial (Fin n) ℝ) :
    (∫ y : Fin n → ℝ, |MvPolynomial.eval y p| ^ q ∂stdGaussPi n) ^ (1 / q) ≤
      Real.sqrt (∫ y : Fin n → ℝ, (polyNoiseOp (Real.sqrt (q - 1)) p y) ^ 2 ∂stdGaussPi n) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  let ρ : ℝ := (Real.sqrt (q - 1))⁻¹
  have hρ0 : 0 ≤ ρ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have htend_prob := tendsto_radProbMeasure_stdGaussian n
  -- For any truncation `B ≥ 0`, `∫ min(|p(x)|^q, B) ∂stdGaussPi n ≤ R2^(q/2)`.
  let R2 : ℝ := ∫ y : Fin n → ℝ, (polyNoiseOp (Real.sqrt (q - 1)) p y) ^ 2 ∂stdGaussPi n
  have hR2_nn : 0 ≤ R2 := integral_nonneg fun _ ↦ sq_nonneg _
  have htrunc : ∀ B : ℝ, 0 ≤ B →
      ∫ y : Fin n → ℝ, min (|MvPolynomial.eval y p| ^ q) B ∂stdGaussPi n ≤ R2 ^ (q / 2) := by
    intro B hB
    let gB : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun z ↦ min (|MvPolynomial.eval (WithLp.ofLp z) p| ^ q) B,
          ((MvPolynomial.continuous_eval p).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).abs.rpow_const
            (fun _ ↦ Or.inr hq0.le) |>.min continuous_const⟩
        B (fun z y ↦ by
          rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
          constructor <;> linarith [
            le_min (Real.rpow_nonneg (abs_nonneg (MvPolynomial.eval (WithLp.ofLp z) p)) q) hB,
            le_min (Real.rpow_nonneg (abs_nonneg (MvPolynomial.eval (WithLp.ofLp y) p)) q) hB,
            min_le_right (|MvPolynomial.eval (WithLp.ofLp z) p| ^ q) B,
            min_le_right (|MvPolynomial.eval (WithLp.ofLp y) p| ^ q) B])
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend_prob) gB
    have hstd_eq : ∫ z, gB z ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∫ y : Fin n → ℝ, min (|MvPolynomial.eval y p| ^ q) B ∂stdGaussPi n := by
      have hmp := measurePreserving_toLp_pi_gaussianReal (Fin n)
      rw [← hmp.map_eq, integral_map
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable
        gB.continuous.aestronglyMeasurable]
      rfl
    rw [← hstd_eq]
    -- Compare `eval (radSum M) p` with `F_M` via Boolean hypercontractivity.
    let F : (M : ℕ) → (Fin n × Fin M → Bool) → ℝ := fun M b ↦
      ∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * discMultiHermite M α b
    let G : (M : ℕ) → (Fin n × Fin M → Bool) → ℝ := fun M b ↦
      ∑ α ∈ multiIndicesLe n p.totalDegree,
        (Real.sqrt (q - 1)) ^ (multiNorm α) *
          hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * discMultiHermite M α b
    -- Show `lpNorm q (F M) ≤ √R2` for all `M ≥ 1`
    have hFM_le : ∀ M ≥ 1, lpNorm q (F M) ≤ Real.sqrt R2 := by
      intro M hM
      have hnoise : noiseOp ρ (G M) = F M := by
        ext b
        have hsum_noise : ∀ {κ : Type} (s : Finset κ) (g : κ → (Fin n × Fin M → Bool) → ℝ),
            noiseOp ρ (fun y ↦ ∑ k ∈ s, g k y) b = ∑ k ∈ s, noiseOp ρ (g k) b := by
          intro κ s g
          induction s using Finset.cons_induction with
          | empty => simp [noiseOp_const]
          | cons a s ha ih => simp only [Finset.sum_cons, noiseOp_add, ih]
        dsimp only [G, F]
        have hsn := hsum_noise (multiIndicesLe n p.totalDegree)
          (fun α b ↦ (Real.sqrt (q - 1)) ^ (multiNorm α) *
            hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * discMultiHermite M α b)
        rw [hsn]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [noiseOp_const_mul, noiseOp_discMultiHermite]
        have hcancel : ρ ^ multiNorm α * (Real.sqrt (q - 1)) ^ multiNorm α = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hqm1)), one_pow]
        calc (Real.sqrt (q - 1)) ^ multiNorm α * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α *
                (ρ ^ multiNorm α * discMultiHermite M α b)
            = (ρ ^ multiNorm α * (Real.sqrt (q - 1)) ^ multiNorm α) *
                (hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * discMultiHermite M α b) := by ring
          _ = hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * discMultiHermite M α b := by
              rw [hcancel, one_mul]
      have hhc := Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two (q := q) hq hρ0 le_rfl (G M)
      rw [hnoise] at hhc
      refine hhc.trans ?_
      rw [lpNorm_two]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [R2]
      rw [integral_polyNoiseOp_sq]
      have hsq : ∀ b : Fin n × Fin M → Bool, (G M b) ^ 2 =
          ∑ α ∈ multiIndicesLe n p.totalDegree, ∑ β ∈ multiIndicesLe n p.totalDegree,
            ((Real.sqrt (q - 1)) ^ multiNorm α * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α *
              ((Real.sqrt (q - 1)) ^ multiNorm β *
                hermiteCoeff (fun z ↦ MvPolynomial.eval z p) β)) *
            (discMultiHermite M α b * discMultiHermite M β b) := by
        intro b
        dsimp only [G]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
      simp_rw [hsq, Finset.expect_sum_comm, ← Finset.mul_expect, expect_discMultiHermite_mul hM]
      refine Finset.sum_le_sum fun α hα ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hα, ↓reduceIte]
      have hprod_le :
          (∏ i : Fin n, ((α i)! : ℝ) * (M.choose (α i) : ℝ) / (M : ℝ) ^ (α i)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ by positivity)
          (fun i _ ↦ factorial_mul_choose_div_pow_le_one M (α i) hM)
      have hcoeff_eq :
          (Real.sqrt (q - 1)) ^ multiNorm α * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α *
          ((Real.sqrt (q - 1)) ^ multiNorm α * hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α) =
          (Real.sqrt (q - 1)) ^ (2 * multiNorm α) *
            hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α ^ 2 := by
        rw [two_mul, pow_add]; ring
      rw [hcoeff_eq]
      exact mul_le_of_le_one_right (by positivity) hprod_le
    -- Show `lpNorm q (eval (radSum M) p - F M) → 0` via even norm `2 * m ≥ q`.
    let m : ℕ := Nat.ceil q + 1
    have hq_le_2m : q ≤ ((2 * m : ℕ) : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil q]
    let P_diff : ℕ → MvPolynomial (Fin n) ℝ := fun M ↦
      p - ∑ α ∈ multiIndicesLe n p.totalDegree,
        MvPolynomial.C (hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α) *
          ∏ i : Fin n,
            MvPolynomial.C ((Real.sqrt ((α i)! : ℝ))⁻¹) *
              Polynomial.aeval (MvPolynomial.X i) (discHermitePoly M (α i))
    have hdiff_tend : Tendsto (fun M ↦ lpNorm q (fun b : Fin n × Fin M → Bool ↦
        MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b)) atTop (𝓝 0) := by
      have h2m_tend : Tendsto (fun M ↦ 𝔼 b : Fin n × Fin M → Bool,
          (MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b) ^ (2 * m))
          atTop (𝓝 0) := by
        let D : ℕ := 2 * m * p.totalDegree
        let S_supp : Finset (Fin n →₀ ℕ) :=
          (multiIndicesLe n D).image (Finsupp.equivFunOnFinite.symm)
        have hdeg_Pd : ∀ M, (P_diff M).totalDegree ≤ p.totalDegree := by
          intro M
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl ?_)
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc ∑ i : Fin n, (MvPolynomial.C ((Real.sqrt ((α i)! : ℝ))⁻¹) *
                  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
                    (discHermitePoly M (α i))).totalDegree
              ≤ ∑ i : Fin n, α i := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                simp only [MvPolynomial.totalDegree_C, zero_add]
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.algebraMap_eq]
                simp only [MvPolynomial.totalDegree_C, zero_add]
                refine (MvPolynomial.totalDegree_pow _ _).trans ?_
                simp only [MvPolynomial.totalDegree_X, mul_one]
                have h1 := natDegree_discHermitePoly_le M (α i)
                have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                omega
            _ = multiNorm α := rfl
            _ ≤ p.totalDegree := mem_multiIndicesLe.mp hα
        have heval_aeval_X : ∀ (y : Fin n → ℝ) (i : Fin n) (Q : ℝ[X]),
            MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X i) Q) = Q.eval (y i) := by
          intro y i Q
          induction Q using Polynomial.induction_on' with
          | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | monomial k c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hcoeff_Pd : ∀ s : Fin n →₀ ℕ,
            Tendsto (fun M ↦ (P_diff M).coeff s) atTop (𝓝 0) := by
          let P_inf : MvPolynomial (Fin n) ℝ :=
            ∑ α ∈ multiIndicesLe n p.totalDegree,
              MvPolynomial.C (hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α) *
                ∏ i : Fin n,
                  MvPolynomial.C ((Real.sqrt ((α i)! : ℝ))⁻¹) *
                    Polynomial.aeval (MvPolynomial.X i)
                      ((Polynomial.hermite (α i)).map (algebraMap ℤ ℝ))
          have hPinf : P_inf = p := by
            apply MvPolynomial.funext; intro y
            rw [eval_eq_sum_hermiteCoeff p y]
            dsimp only [P_inf]
            simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod]
            refine Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
            rw [multiHermite_def]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [normalizedHermite_def, div_eq_inv_mul, heval_aeval_X,
              Polynomial.eval_map_algebraMap]
          intro s
          have hsub_zero : p.coeff s - P_inf.coeff s = 0 := by rw [hPinf, sub_self]
          rw [← hsub_zero]
          dsimp only [P_diff]
          simp_rw [MvPolynomial.coeff_sub]
          refine tendsto_const_nhds.sub ?_
          dsimp only [P_inf]
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
          refine tendsto_finsetSum _ fun α _ ↦ tendsto_const_nhds.mul ?_
          have hprod_coeff : ∀ (q : Fin n → ℝ[X]),
              (∏ i : Fin n, MvPolynomial.C ((Real.sqrt ((α i)! : ℝ))⁻¹) *
                  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (q i)).coeff s =
                ∏ i : Fin n, (Real.sqrt ((α i)! : ℝ))⁻¹ * (q i).coeff (s i) := by
            intro q
            have h1 : ∀ i : Fin n,
                MvPolynomial.C ((Real.sqrt ((α i)! : ℝ))⁻¹) *
                  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (q i) =
                ∑ k ∈ Finset.range ((q i).natDegree + 1),
                  MvPolynomial.monomial (Finsupp.single i k)
                    ((Real.sqrt ((α i)! : ℝ))⁻¹ * (q i).coeff k) := by
              intro i
              rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
            simp_rw [h1]
            rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
            have hprod_mon : ∀ (t : Finset (Fin n)) (d : Fin n → Fin n →₀ ℕ) (c : Fin n → ℝ),
                ∏ i ∈ t, MvPolynomial.monomial (d i) (c i) =
                  MvPolynomial.monomial (∑ i ∈ t, d i) (∏ i ∈ t, c i) := by
              intro t d c
              induction t using Finset.cons_induction with
              | empty => simp [MvPolynomial.monomial_zero']
              | cons a t ha ih =>
                rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons,
                  Finset.prod_cons]
            have hterm : ∀ (f : Fin n → ℕ),
                (∏ i : Fin n, MvPolynomial.monomial (Finsupp.single i (f i))
                    ((Real.sqrt ((α i)! : ℝ))⁻¹ * (q i).coeff (f i))).coeff s =
                  if (∀ i, f i = s i) then
                    ∏ i : Fin n, (Real.sqrt ((α i)! : ℝ))⁻¹ * (q i).coeff (f i)
                  else 0 := by
              intro f
              rw [hprod_mon, MvPolynomial.coeff_monomial]
              have hiff : (∑ i : Fin n, Finsupp.single i (f i)) = s ↔ ∀ i, f i = s i := by
                constructor
                · intro h i
                  have hi : Finsupp.applyAddHom i (∑ j : Fin n, Finsupp.single j (f j)) = s i :=
                    congrArg (fun u : Fin n →₀ ℕ ↦ u i) h
                  rw [map_sum] at hi
                  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
                  exact hi
                · intro h; ext i
                  change Finsupp.applyAddHom i (∑ j : Fin n, Finsupp.single j (f j)) = s i
                  rw [map_sum]
                  simp [Finsupp.single_apply, h i]
              simp [hiff]
            simp_rw [hterm]
            by_cases hs : ∀ i : Fin n, s i < (q i).natDegree + 1
            · rw [Finset.sum_eq_single (fun i ↦ s i)]
              · simp
              · intro f _ hf; simp [show ¬ ∀ i, f i = s i from fun h ↦ hf (funext h)]
              · intro hnot; exfalso; apply hnot
                rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_range.mpr (hs i)
            · push Not at hs; rcases hs with ⟨i₀, hi₀⟩
              have hz : (q i₀).coeff (s i₀) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hz])]
              refine Finset.sum_eq_zero fun f hf ↦ ?_
              have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hf) i₀)
              simp [show ¬ ∀ i, f i = s i from fun h ↦ by have := h i₀; omega]
          simp_rw [hprod_coeff]
          exact tendsto_finsetProd Finset.univ fun i _ ↦
            tendsto_const_nhds.mul (tendsto_coeff_discHermitePoly (α i) (s i))
        have hcoeff_pow_zero : ∀ k ≥ 1, ∀ s : Fin n →₀ ℕ,
            Tendsto (fun M ↦ ((P_diff M) ^ k).coeff s) atTop (𝓝 0) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            intro s
            cases k with
            | zero => simpa using hcoeff_Pd s
            | succ k =>
              have hmul : ∀ M, ((P_diff M) ^ (k + 2)).coeff s =
                  ∑ ab ∈ Finset.antidiagonal s,
                    ((P_diff M) ^ (k + 1)).coeff ab.1 * (P_diff M).coeff ab.2 := fun M ↦ by
                rw [pow_succ, MvPolynomial.coeff_mul]
              simp_rw [hmul]
              have h0 : (0 : ℝ) = ∑ _ab ∈ Finset.antidiagonal s, (0 : ℝ) := by simp
              rw [h0]
              refine tendsto_finsetSum _ fun ab _ ↦ ?_
              simpa using (ihk (Nat.succ_pos k) ab.1).mul (hcoeff_Pd ab.2)
        have hmem_S : ∀ M, ((P_diff M) ^ (2 * m)).support ⊆ S_supp := by
          intro M s hs
          rw [Finset.mem_image]
          refine ⟨fun i ↦ s i, mem_multiIndicesLe.mpr ?_, by ext i; simp⟩
          calc multiNorm (fun i ↦ s i) = s.sum fun _ e ↦ e := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
            _ ≤ ((P_diff M) ^ (2 * m)).totalDegree := MvPolynomial.le_totalDegree hs
            _ ≤ D := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hdeg_Pd M))
        have hsum_zero : Tendsto (fun M ↦ ∑ s ∈ S_supp, ((P_diff M) ^ (2 * m)).coeff s *
            ∏ i : Fin n, 𝔼 c : Fin M → Bool, (radSum M c) ^ (s i)) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _s ∈ S_supp, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finsetSum S_supp fun s _ ↦ ?_
          have ht := (hcoeff_pow_zero (2 * m) (by omega) s).mul
            (tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_expect_radSum_pow (s i))
          simpa using ht
        refine hsum_zero.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hfn : ∀ b : Fin n × Fin M → Bool,
            (MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b) ^ (2 * m) =
            ∑ s ∈ S_supp, ((P_diff M) ^ (2 * m)).coeff s *
              ∏ i : Fin n, (radSum M (fun j ↦ b (i, j))) ^ (s i) := by
          intro b
          have heq : MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b =
              MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) (P_diff M) := by
            dsimp only [F, P_diff]
            simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
            congr 1
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            congr 1; rw [discMultiHermite_eq_poly hM]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [div_eq_inv_mul, heval_aeval_X]
          rw [heq, ← map_pow, MvPolynomial.eval_eq', ← Finset.sum_subset (hmem_S M)]
          · intro s _ hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        simp_rw [hfn, Finset.expect_sum_comm, ← Finset.mul_expect]
        refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
        exact (expect_prod_boolMatrix (fun i c ↦ (radSum M c) ^ (s i))).symm
      have hroot : Tendsto (fun M ↦ (𝔼 b : Fin n × Fin M → Bool,
          (MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b) ^ (2 * m)) ^
            (1 / ((2 * m : ℕ) : ℝ))) atTop (𝓝 0) := by
        have h := (Real.continuous_rpow_const (q := 1 / ((2 * m : ℕ) : ℝ))
          (by positivity)).continuousAt.tendsto.comp h2m_tend
        simpa [Function.comp_def,
          Real.zero_rpow (by positivity : (1 / ((2 * m : ℕ) : ℝ)) ≠ 0)] using h
      refine squeeze_zero (fun M ↦ lpNorm_nonneg q _) (fun M ↦ ?_) hroot
      refine (lpNorm_le_lpNorm_of_exponent_le hq0 hq_le_2m _).trans ?_
      rw [Cslib.lpNorm, one_div]
      refine le_of_eq (congrArg (· ^ _) (Finset.expect_congr rfl fun b _ ↦ ?_))
      rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    -- Apply Minkowski on `Fin n × Fin M → Bool`.
    have hMink : ∀ M ≥ 1,
        (∫ z, gB z ∂(radProbMeasure n M : Measure _)) ≤
          (Real.sqrt R2 + lpNorm q (fun b : Fin n × Fin M → Bool ↦
            MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b)) ^ q := by
      intro M hM
      have := isProbabilityMeasure_unifBool n M
      rw [show (radProbMeasure n M : Measure _) = (unifBool n M).map (radVec n M) from rfl,
        integral_map (measurable_of_finite _).aemeasurable gB.continuous.aestronglyMeasurable,
        integral_unifBool_real]
      have hmin_le : (𝔼 b : Fin n × Fin M → Bool, gB (radVec n M b)) ≤
          𝔼 b : Fin n × Fin M → Bool,
            |MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p| ^ q :=
        Finset.expect_le_expect fun b _ ↦ min_le_left _ _
      refine hmin_le.trans ?_
      rw [← lpNorm_rpow (by linarith : q ≠ 0)]
      refine Real.rpow_le_rpow (lpNorm_nonneg q _) ?_ hq0.le
      have htri : lpNorm q (fun b : Fin n × Fin M → Bool ↦
            MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p) ≤
          lpNorm q (F M) + lpNorm q (fun b : Fin n × Fin M → Bool ↦
            MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b) := by
        let N : ℝ := (Fintype.card (Fin n × Fin M → Bool) : ℝ)
        have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos
        have h1 : ∀ f : (Fin n × Fin M → Bool) → ℝ,
            Cslib.lpNorm q f = N ^ (-q⁻¹) * (∑ b, |f b| ^ q) ^ q⁻¹ := fun f ↦ by
          rw [Cslib.lpNorm, Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
            Real.mul_rpow (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
            Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le]
        rw [h1, h1, h1, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
        simpa [add_sub_cancel] using Real.Lp_add_le
          (s := (Finset.univ : Finset (Fin n × Fin M → Bool))) (f := F M)
          (g := fun b ↦ MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b)
          (by linarith : (1 : ℝ) ≤ q)
      exact htri.trans (add_le_add (hFM_le M hM) le_rfl)
    have hrhs_tend : Tendsto (fun M ↦
        (Real.sqrt R2 + lpNorm q (fun b : Fin n × Fin M → Bool ↦
          MvPolynomial.eval (fun i ↦ radSum M (fun j ↦ b (i, j))) p - F M b)) ^ q)
        atTop (𝓝 (R2 ^ (q / 2))) := by
      have h1 := tendsto_const_nhds (x := Real.sqrt R2) |>.add hdiff_tend
      rw [add_zero] at h1
      have h2 := (Real.continuous_rpow_const (q := q) hq0.le).continuousAt.tendsto.comp h1
      have hsq : Real.sqrt R2 ^ q = R2 ^ (q / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR2_nn]; congr 1; ring
      simpa [Function.comp_def, hsq] using h2
    exact le_of_tendsto_of_tendsto hweak hrhs_tend
      (Filter.eventually_ge_atTop 1 |>.mono fun M hM ↦ hMink M hM)
  -- Step 3: Let `B → ∞` via Dominated Convergence.
  have hfull : ∫ y : Fin n → ℝ, |MvPolynomial.eval y p| ^ q ∂stdGaussPi n ≤ R2 ^ (q / 2) := by
    have hint_full :
        Integrable (fun y : Fin n → ℝ ↦ |MvPolynomial.eval y p| ^ q) (stdGaussPi n) := by
      let K : ℕ := Nat.ceil q + 1
      have hqK : q ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil q]
      refine ((integrable_const (1 : ℝ)).add (integrable_abs_eval_pow_stdGaussPi p K)).mono'
        (((MvPolynomial.continuous_eval p).abs.rpow_const
          (fun _ ↦ Or.inr hq0.le)).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      by_cases hy : |MvPolynomial.eval y p| ≤ 1
      · exact (Real.rpow_le_one (abs_nonneg _) hy hq0.le).trans
          (le_add_of_nonneg_right (by positivity))
      · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) hqK
        rw [Real.rpow_natCast] at hle
        dsimp only [Pi.add_apply]; linarith
    have htend_B : Tendsto (fun N : ℕ ↦ ∫ y : Fin n → ℝ,
        min (|MvPolynomial.eval y p| ^ q) (N : ℝ) ∂stdGaussPi n) atTop
        (𝓝 (∫ y : Fin n → ℝ, |MvPolynomial.eval y p| ^ q ∂stdGaussPi n)) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ |MvPolynomial.eval y p| ^ q)
        (fun N ↦ (((MvPolynomial.continuous_eval p).abs.rpow_const (fun _ ↦ Or.inr hq0.le)).min
          continuous_const).aestronglyMeasurable)
        hint_full (fun N ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) q) (Nat.cast_nonneg N))]
          exact min_le_left _ _)
        (Filter.Eventually.of_forall fun y ↦
          tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (|MvPolynomial.eval y p| ^ q))
            fun N hN ↦ min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hN)))
    exact le_of_tendsto htend_B
      (Filter.Eventually.of_forall fun N ↦ htrunc (N : ℝ) (Nat.cast_nonneg N))
  calc (∫ y : Fin n → ℝ, |MvPolynomial.eval y p| ^ q ∂stdGaussPi n) ^ (1 / q)
      ≤ (R2 ^ (q / 2)) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          hfull (by positivity)
    _ = Real.sqrt R2 := by
        rw [← Real.rpow_mul hR2_nn, Real.sqrt_eq_rpow]; congr 1; field_simp [ne_of_gt hq0]

/-- Even-integer Gaussian hypercontractivity (`preliminary.tex:104-106` for `p = 2m`):
for any `m ≥ 1` and multivariate polynomial `p : MvPolynomial (Fin n) ℝ`,
`𝔼_y[p(y)^(2m)] ≤ (𝔼_y[(U_{√(2m-1)} p(y))^2])^m`. -/
theorem gaussian_hypercontractivity_even {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (p : MvPolynomial (Fin n) ℝ) :
    (∫ y : Fin n → ℝ, (MvPolynomial.eval y p) ^ (2 * m) ∂stdGaussPi n) ≤
      (∫ y : Fin n → ℝ,
        (polyNoiseOp (Real.sqrt (2 * (m : ℝ) - 1)) p y) ^ 2 ∂stdGaussPi n) ^ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := thm_hc (q := 2 * (m : ℝ)) (by linarith) p
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _) h1 (2 * m)
  have hlhs : ((∫ y : Fin n → ℝ, |MvPolynomial.eval y p| ^ (2 * (m : ℝ)) ∂stdGaussPi n) ^
      (1 / (2 * (m : ℝ)))) ^ (2 * m) =
      ∫ y : Fin n → ℝ, (MvPolynomial.eval y p) ^ (2 * m) ∂stdGaussPi n := by
    rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _),
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by
        have hmne : (2 * (m : ℝ)) ≠ 0 := by positivity
        push_cast; field_simp [hmne], Real.rpow_one]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, sq_abs, ← pow_mul]
  rw [hlhs, pow_mul, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
  exact hpow

end Papers.arxiv_2504_10904
