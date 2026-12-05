module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07937.IdentityBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie-Trotter Error Bound, Pauli Norm Submultiplicativity, and Heisenberg Reshaping Bounds

This module formalizes Section 5 `Lemma 2` (`lem:trotter`, `main.tex:585-623`) of S. D. Sinha and
Y. Tong, *Improved Hamiltonian learning and sparsity testing through Bell sampling*
(`arXiv:2509.07937`), together with two matrix-exponential perturbation bounds used in Section 4:

1. **Lie-Trotter error on the maximally entangled state (`lem_trotter`)**:
   `‖((U(t)^r - exp(-i (H - Ĥ) r t)) ⊗ I) |Φ⟩‖ ≤ T² ‖Ĥ‖_F ‖H‖₂ / r` where
   `U(t) = exp(i Ĥ t) exp(-i H t)` and `t = T / r`.
2. **Pauli `ℓ¹`-`ℓ∞` Taylor remainder bound (`norm_pauliCoeff_timeEvol_sub_firstOrder_le`)**:
   used to prove the support-learning sampling lower bound of Algorithm 3 (`𝒜^I`).
3. **Second-order Heisenberg conjugation bound (`specNorm_conj_timeEvol_sub_firstOrder_le`)**:
   used to prove the Hamiltonian-reshaping error bound `4 M² τ² / r₂` of Algorithm 4 (`𝒜^{II}`).

## Main definitions

* `Papers.arxiv_2509_07937.trotterStep`: single Trotter step `U(t) = exp(i Ĥ t) exp(-i H t)`.
* `Papers.arxiv_2509_07937.pauliL1Norm`, `pauliLInfNorm`: `ℓ¹` and `ℓ∞` norms of Pauli
  coefficients.

## Main results

* `Papers.arxiv_2509_07937.lem_trotter`: Lemma 2 (`lem:trotter`, `main.tex:585-592`).
* `Papers.arxiv_2509_07937.norm_pauliCoeff_timeEvol_sub_firstOrder_le`:
  `|((exp(-i B t) - I + i B t)_x)| ≤ (t ‖B‖_{P,1}) · (t ‖B‖_{P,∞})` when `t ‖B‖_{P,1} ≤ 1`.
* `Papers.arxiv_2509_07937.specNorm_conj_timeEvol_sub_firstOrder_le`:
  `‖exp(i H t) X exp(-i H t) - X - i t [H, X]‖₂ ≤ 2 t² ‖H‖₂² ‖X‖₂`.
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set MeasureTheory intervalIntegral
open scoped Kronecker

/-! ### Continuous linear bridge to the canonical C*-algebra `E →L[ℂ] E` -/

/-- Canonical `ℂ`-algebra isomorphism from `n`-qubit matrices to continuous linear endomorphisms
of `EuclideanSpace ℂ (Fin n → Bool)`. -/
private noncomputable abbrev toCLM (n : ℕ) :=
  Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)

private theorem toCLM_symm_continuous (n : ℕ) : Continuous (toCLM n).symm := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  let v : EuclideanSpace ℂ (Fin n → Bool) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hentry (L : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)) :
      (toCLM n).symm L i j = (L v).ofLp i := by
    have h := congrFun (Matrix.ofLp_toEuclideanCLM ((toCLM n).symm L) v) i
    simp [v, StarAlgEquiv.apply_symm_apply, Matrix.mulVec_single] at h
    exact h.symm
  simp_rw [hentry]
  have h1 : Continuous (fun L : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ]
      EuclideanSpace ℂ (Fin n → Bool) ↦ L v) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n → Bool)) v).continuous
  exact (EuclideanSpace.proj i).continuous.comp h1

/-- `toCLM n` commutes with `NormedSpace.exp`. -/
private theorem toCLM_exp {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    toCLM n (NormedSpace.exp A) = NormedSpace.exp (toCLM n A) := by
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (toCLM n A)
  have hsymm : (toCLM n).symm (NormedSpace.exp (toCLM n A)) = NormedSpace.exp A := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hmap :=
      (hsum.hasSum.map (toCLM n).symm.toAddMonoidHom (toCLM_symm_continuous n)).tsum_eq
    change (toCLM n).symm.toAddMonoidHom (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k
    rw [← hmap]
    refine tsum_congr fun k ↦ ?_
    change (toCLM n).symm (((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) =
      ((k.factorial : ℂ)⁻¹) • A ^ k
    rw [map_smul, map_pow, StarAlgEquiv.symm_apply_apply]
  calc toCLM n (NormedSpace.exp A)
      = toCLM n ((toCLM n).symm (NormedSpace.exp (toCLM n A))) := by rw [hsymm]
    _ = NormedSpace.exp (toCLM n A) := StarAlgEquiv.apply_symm_apply _ _

/-- `toCLM n (timeEvol H t) = NormedSpace.exp (t • toCLM n ((-I) • H))`. -/
private theorem toCLM_timeEvol {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    toCLM n (timeEvol H t) = NormedSpace.exp (t • toCLM n ((-Complex.I) • H)) := by
  rw [timeEvol_eq_exp, toCLM_exp]
  congr 1
  have hsmul : ((-Complex.I * (t : ℂ)) : ℂ) • H = (t : ℂ) • ((-Complex.I) • H) := by
    rw [smul_smul]; congr 1; ring
  rw [hsmul, map_smul]
  exact (algebraMap_smul ℂ t (toCLM n ((-Complex.I) • H))).symm

/-- Complex-linear continuous map sending `L = toCLM n A` to `(A ⊗ I) |Φ⟩`. -/
private noncomputable def clmToBellC (n : ℕ) :
    (EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)) →L[ℂ]
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((toCLM n).symm L ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n)
      map_add' := fun L₁ L₂ ↦ by
        simp [map_add, Matrix.add_kronecker]
      map_smul' := fun c L ↦ by
        simp only [map_smul, RingHom.id_apply]
        have hkr : (c • (toCLM n).symm L) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            c • ((toCLM n).symm L ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          simp [Matrix.kroneckerMap_apply]
          ring
        rw [hkr, map_smul]
        rfl }

/-- Real-linear continuous map sending `L = toCLM n A` to `(A ⊗ I) |Φ⟩`, whose norm equals
`normFrob A`. -/
private noncomputable def clmToBell (n : ℕ) :
    (EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)) →L[ℝ]
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  (clmToBellC n).restrictScalars ℝ

private theorem clmToBell_apply {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    clmToBell n (toCLM n A) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (maxEntangledState n) := by
  simp [clmToBell, clmToBellC]

private theorem norm_clmToBell {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖clmToBell n (toCLM n A)‖ = normFrob A := by
  rw [clmToBell_apply, fact_bell_norm]

/-- Derivative of `t ↦ toCLM n (timeEvol H t)` in `E →L[ℂ] E`. -/
private theorem hasDerivAt_toCLM_timeEvol {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol H u))
      (toCLM n (((-Complex.I) • H) * timeEvol H t)) t := by
  have heq : (fun u : ℝ ↦ toCLM n (timeEvol H u)) =
      fun u : ℝ ↦ NormedSpace.exp (u • toCLM n ((-Complex.I) • H)) :=
    funext fun u ↦ toCLM_timeEvol H u
  rw [heq]
  have hd := hasDerivAt_exp_smul_const' (𝔸 := EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] _)
    (toCLM n ((-Complex.I) • H)) t
  rw [map_mul, toCLM_timeEvol]
  exact hd

private theorem hasDerivAt_toCLM_timeEvol_right {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol H u))
      (toCLM n (timeEvol H t * ((-Complex.I) • H))) t := by
  have heq : (fun u : ℝ ↦ toCLM n (timeEvol H u)) =
      fun u : ℝ ↦ NormedSpace.exp (u • toCLM n ((-Complex.I) • H)) :=
    funext fun u ↦ toCLM_timeEvol H u
  rw [heq]
  have hd := hasDerivAt_exp_smul_const (𝔸 := EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] _)
    (toCLM n ((-Complex.I) • H)) t
  rw [map_mul, toCLM_timeEvol]
  exact hd

/-! ### Lemma 2 (`lem:trotter`, `main.tex:585-623`) -/

/-- A single Trotter step `U(t) = exp(i Ĥ t) exp(-i H t)` (`main.tex:587`). -/
noncomputable def trotterStep {n : ℕ}
    (H Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  timeEvol (-Hhat) t * timeEvol H t

theorem trotterStep_mem_unitaryGroup {n : ℕ}
    {H Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (hHhat : Hhat.IsHermitian) (t : ℝ) :
    trotterStep H Hhat t ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup (Fin n → Bool) ℂ).mul_mem
    (timeEvol_mem_unitaryGroup hHhat.neg t) (timeEvol_mem_unitaryGroup hH t)

/-- Telescoping Frobenius bound for powers of two unitaries: `‖U^r - V^r‖_F ≤ r ‖U - V‖_F`
(`main.tex:599-604`). -/
theorem normFrob_pow_sub_pow_le {n : ℕ}
    {U V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (r : ℕ) :
    normFrob (U ^ r - V ^ r) ≤ (r : ℝ) * normFrob (U - V) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hpow : U ^ (k + 1) - V ^ (k + 1) = U * (U ^ k - V ^ k) + (U - V) * V ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hVk : V ^ k ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      (Matrix.unitaryGroup (Fin n → Bool) ℂ).pow_mem hV k
    calc normFrob (U ^ (k + 1) - V ^ (k + 1))
        = normFrob (U * (U ^ k - V ^ k) + (U - V) * V ^ k) := by rw [hpow]
      _ ≤ normFrob (U * (U ^ k - V ^ k)) + normFrob ((U - V) * V ^ k) := normFrob_add_le _ _
      _ = normFrob (U ^ k - V ^ k) + normFrob (U - V) := by
          rw [normFrob_mul_unitary_left hU, normFrob_mul_unitary_right _ hVk]
      _ ≤ (k : ℝ) * normFrob (U - V) + normFrob (U - V) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * normFrob (U - V) := by push_cast; ring

/-- First-order Taylor bound in normalized Frobenius norm (`main.tex:614`):
`‖exp(-i H t) - I‖_F ≤ |t| ‖H‖_F` for Hermitian `H`. -/
theorem normFrob_timeEvol_sub_one_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    normFrob (timeEvol H t - 1) ≤ |t| * normFrob H := by
  let f : ℝ → EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
    fun s ↦ clmToBell n (toCLM n (timeEvol H s))
  have hdiff : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt f (clmToBell n (toCLM n (((-Complex.I) • H) * timeEvol H s)))
        Set.univ s := fun s _ ↦
    ((clmToBell n).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toCLM_timeEvol H s)).hasDerivWithinAt
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖clmToBell n (toCLM n (((-Complex.I) • H) * timeEvol H s))‖ ≤ normFrob H := by
    intro s _
    rw [norm_clmToBell, normFrob_mul_unitary_right _ (timeEvol_mem_unitaryGroup hH s),
      normFrob_smul, norm_neg, Complex.norm_I, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound convex_univ
    (Set.mem_univ 0) (Set.mem_univ t)
  have hsub : f t - f 0 = clmToBell n (toCLM n (timeEvol H t - 1)) := by
    simp [f, map_sub, timeEvol_zero]
  rw [hsub, norm_clmToBell, sub_zero, Real.norm_eq_abs, mul_comm] at hmvt
  exact hmvt

/-- Single-step Lie-Trotter error bound in normalized Frobenius norm (`main.tex:606-619`):
`‖exp(i Ĥ t) exp(-i H t) - exp(-i (H - Ĥ) t)‖_F ≤ t² ‖Ĥ‖_F ‖H‖₂`. -/
theorem normFrob_trotterStep_sub_timeEvol_le {n : ℕ}
    {H Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (hHhat : Hhat.IsHermitian) (t : ℝ) :
    normFrob (trotterStep H Hhat t - timeEvol (H - Hhat) t) ≤
      t ^ 2 * normFrob Hhat * specNorm H := by
  suffices hnonneg : ∀ (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      A.IsHermitian → B.IsHermitian → ∀ s : ℝ, 0 ≤ s →
        normFrob (trotterStep A B s - timeEvol (A - B) s) ≤
          s ^ 2 * normFrob B * specNorm A by
    rcases le_total 0 t with ht | ht
    · exact hnonneg H Hhat hH hHhat t ht
    · have h := hnonneg (-H) (-Hhat) hH.neg hHhat.neg (-t) (neg_nonneg.mpr ht)
      have h1 : trotterStep (-H) (-Hhat) (-t) = trotterStep H Hhat t := by
        simp [trotterStep, timeEvol_neg_ham]
      have h2 : timeEvol (-H - -Hhat) (-t) = timeEvol (H - Hhat) t := by
        rw [show -H - -Hhat = -(H - Hhat) by abel, timeEvol_neg_ham, neg_neg]
      rw [h1, h2, normFrob_neg, specNorm_neg, neg_sq] at h
      exact h
  intro A B hA hB s hs
  let g : ℝ → EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
    fun τ ↦ clmToBell n (toCLM n (timeEvol (A - B) (s - τ) * timeEvol (-B) τ * timeEvol A τ))
  let g' : ℝ → EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
    fun τ ↦ clmToBell n (toCLM n
      (timeEvol (A - B) (s - τ) *
        (timeEvol (-B) τ * ((-Complex.I) • A) - ((-Complex.I) • A) * timeEvol (-B) τ) *
        timeEvol A τ))
  have hderiv : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol (A - B) (s - u)))
        (toCLM n (timeEvol (A - B) (s - τ) * (Complex.I • (A - B)))) τ := by
      have hcomp := (hasDerivAt_toCLM_timeEvol_right (A - B) (s - τ)).scomp τ
        ((hasDerivAt_id' τ).const_sub s)
      refine hcomp.congr_deriv ?_
      rw [neg_one_smul, ← map_neg]
      congr 1
      simp only [Matrix.mul_smul, mul_neg, neg_smul, neg_neg]
    have h2 : HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol (-B) u))
        (toCLM n ((Complex.I • B) * timeEvol (-B) τ)) τ := by
      convert hasDerivAt_toCLM_timeEvol (-B) τ using 2
      simp [smul_neg, neg_smul]
    have h3 : HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol A u))
        (toCLM n (((-Complex.I) • A) * timeEvol A τ)) τ :=
      hasDerivAt_toCLM_timeEvol A τ
    have hprod := (h1.mul h2).mul h3
    have hprod' : HasDerivAt
        (fun u : ℝ ↦ toCLM n (timeEvol (A - B) (s - u) * timeEvol (-B) u * timeEvol A u))
        (toCLM n
          (timeEvol (A - B) (s - τ) *
            (timeEvol (-B) τ * ((-Complex.I) • A) - ((-Complex.I) • A) * timeEvol (-B) τ) *
            timeEvol A τ)) τ := by
      refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp [map_mul])).congr_deriv ?_
      simp only [Pi.mul_apply, ← map_mul, ← map_add]
      congr 1
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_smul]
      noncomm_ring
    exact (clmToBell n).hasFDerivAt.comp_hasDerivAt τ hprod'
  have hcont : Continuous g' := by
    refine (clmToBell n).continuous.comp ?_
    have hce (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
        Continuous (fun u : ℝ ↦ toCLM n (timeEvol M u)) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_toCLM_timeEvol M u).continuousAt
    have h1 : Continuous (fun u : ℝ ↦ toCLM n (timeEvol (A - B) (s - u))) :=
      (hce (A - B)).comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun u : ℝ ↦ toCLM n (timeEvol (-B) u)) := hce (-B)
    have h3 : Continuous (fun u : ℝ ↦ toCLM n (timeEvol A u)) := hce A
    have hEq : (fun τ ↦ toCLM n (timeEvol (A - B) (s - τ) *
        (timeEvol (-B) τ * ((-Complex.I) • A) - ((-Complex.I) • A) * timeEvol (-B) τ) *
        timeEvol A τ)) =
        fun τ ↦ toCLM n (timeEvol (A - B) (s - τ)) *
          (toCLM n (timeEvol (-B) τ) * toCLM n ((-Complex.I) • A) -
            toCLM n ((-Complex.I) • A) * toCLM n (timeEvol (-B) τ)) *
          toCLM n (timeEvol A τ) := by
      funext τ; simp [map_mul]
    rw [hEq]
    exact (h1.mul ((h2.mul continuous_const).sub (continuous_const.mul h2))).mul h3
  have hftc : ∫ τ in (0 : ℝ)..s, g' τ = g s - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
      (hcont.intervalIntegrable 0 s)
  have hbound : ∀ τ ∈ Set.Ioc 0 s,
      ‖g' τ‖ ≤ 2 * τ * normFrob B * specNorm A := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    rw [norm_clmToBell,
      normFrob_mul_unitary_right _ (timeEvol_mem_unitaryGroup hA τ),
      normFrob_mul_unitary_left (timeEvol_mem_unitaryGroup (hA.sub hB) (s - τ))]
    have hcomm :
        timeEvol (-B) τ * ((-Complex.I) • A) - ((-Complex.I) • A) * timeEvol (-B) τ =
          (-Complex.I) • ((timeEvol (-B) τ - 1) * A - A * (timeEvol (-B) τ - 1)) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_right, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub]
    rw [hcomm, normFrob_smul, norm_neg, Complex.norm_I, one_mul]
    have h1 := normFrob_sub_le ((timeEvol (-B) τ - 1) * A) (A * (timeEvol (-B) τ - 1))
    have h2 := normFrob_mul_le_frob_mul_spec (timeEvol (-B) τ - 1) A
    have h3 := normFrob_mul_le_spec_mul_frob A (timeEvol (-B) τ - 1)
    have h4 := normFrob_timeEvol_sub_one_le hB.neg τ
    rw [abs_of_nonneg hτ0, normFrob_neg] at h4
    nlinarith [specNorm_nonneg A]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs
    (Filter.Eventually.of_forall hbound)
    (((continuous_const.mul continuous_id).mul continuous_const |>.mul
      continuous_const).intervalIntegrable 0 s)
  have hint_id : ∫ τ in (0 : ℝ)..s, τ = s ^ 2 / 2 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun u : ℝ ↦ u * u / 2) τ τ := fun τ _ ↦
      (((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).div_const (2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 s)]
    ring
  have hint_val : ∫ τ in (0 : ℝ)..s, 2 * τ * normFrob B * specNorm A =
      s ^ 2 * normFrob B * specNorm A := by
    have hrewrite : (fun τ : ℝ ↦ 2 * τ * normFrob B * specNorm A) =
        fun τ : ℝ ↦ (2 * normFrob B * specNorm A) * τ := by
      funext τ; ring
    rw [hrewrite, intervalIntegral.integral_const_mul, hint_id]
    ring
  rw [hftc, hint_val] at hint_le
  have hgs : g s - g 0 = clmToBell n (toCLM n (trotterStep A B s - timeEvol (A - B) s)) := by
    simp [g, trotterStep, map_sub, timeEvol_zero, sub_self, sub_zero]
  rw [hgs, norm_clmToBell] at hint_le
  exact hint_le

/-- **Lemma 2** (`lem:trotter`, `main.tex:585-592`): for Hermitian Hamiltonians `H, Ĥ`,
`r ≥ 1` steps, and total evolution time `T` (`t = T / r`), the additive Trotter error on the
maximally entangled state `|Φ⟩` satisfies
`‖((U(t)^r - exp(-i (H - Ĥ) r t)) ⊗ I) |Φ⟩‖ ≤ T² ‖Ĥ‖_F ‖H‖₂ / r`. -/
theorem lem_trotter {n : ℕ}
    {H Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (hHhat : Hhat.IsHermitian)
    {r : ℕ} (hr : 0 < r) (T : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (((trotterStep H Hhat (T / r) ^ r - timeEvol (H - Hhat) ((r : ℝ) * (T / r))) ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
      (maxEntangledState n)‖ ≤
      T ^ 2 * normFrob Hhat * specNorm H / (r : ℝ) := by
  set t := T / (r : ℝ) with ht_def
  rw [fact_bell_norm, timeEvol_nat_mul]
  have hpow := normFrob_pow_sub_pow_le
    (trotterStep_mem_unitaryGroup hH hHhat t)
    (timeEvol_mem_unitaryGroup (hH.sub hHhat) t) r
  have hstep := normFrob_trotterStep_sub_timeEvol_le hH hHhat t
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc normFrob (trotterStep H Hhat t ^ r - timeEvol (H - Hhat) t ^ r)
      ≤ (r : ℝ) * normFrob (trotterStep H Hhat t - timeEvol (H - Hhat) t) := hpow
    _ ≤ (r : ℝ) * (t ^ 2 * normFrob Hhat * specNorm H) :=
        mul_le_mul_of_nonneg_left hstep hrpos.le
    _ = T ^ 2 * normFrob Hhat * specNorm H / (r : ℝ) := by
        rw [ht_def]; field_simp [hrpos.ne']

/-! ### Pauli `ℓ¹` / `ℓ∞` submultiplicativity and Taylor remainder (for Algorithm 3) -/

/-- `ℓ¹` norm of Pauli coefficients `∑ x, ‖pauliCoeff A x‖`. -/
noncomputable def pauliL1Norm {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ∑ x : PauliIdx n, ‖pauliCoeff A x‖

/-- `ℓ∞` norm of Pauli coefficients `max_x ‖pauliCoeff A x‖`. -/
noncomputable def pauliLInfNorm {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖pauliCoeff A x‖

theorem pauliL1Norm_nonneg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ pauliL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem pauliL1Norm_eq_sum {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliL1Norm A = ∑ x : PauliIdx n, ‖pauliCoeff A x‖ := by
  rw [pauliL1Norm]

theorem pauliLInfNorm_nonneg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ pauliLInfNorm A :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (fun x : PauliIdx n ↦ ‖pauliCoeff A x‖) (Finset.mem_univ 0))

theorem pauliLInfNorm_le {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {B : ℝ}
    (h : ∀ x : PauliIdx n, ‖pauliCoeff A x‖ ≤ B) : pauliLInfNorm A ≤ B :=
  Finset.sup'_le _ _ fun x _ ↦ h x

theorem norm_pauliCoeff_le_pauliLInfNorm {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    ‖pauliCoeff A x‖ ≤ pauliLInfNorm A :=
  Finset.le_sup' (fun y : PauliIdx n ↦ ‖pauliCoeff A y‖) (Finset.mem_univ x)

theorem pauliL1Norm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliL1Norm (c • A) = ‖c‖ * pauliL1Norm A := by
  simp only [pauliL1Norm, pauliCoeff_smul, norm_mul, ← Finset.mul_sum]

theorem pauliLInfNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliLInfNorm (c • A) = ‖c‖ * pauliLInfNorm A := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rw [pauliCoeff_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_pauliCoeff_le_pauliLInfNorm A x) (norm_nonneg c)
  · rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
    · rw [← hc0, zero_mul]; exact pauliLInfNorm_nonneg _
    · rw [mul_comm, ← le_div_iff₀ hcpos]
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      rw [le_div_iff₀ hcpos, mul_comm, ← norm_mul, ← pauliCoeff_smul]
      exact norm_pauliCoeff_le_pauliLInfNorm (c • A) x

/-- Key Pauli convolution bound: `‖(A B)_x‖ ≤ ‖A‖_{P,1} · ‖B‖_{P,∞}`. -/
theorem norm_pauliCoeff_mul_le {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    ‖pauliCoeff (A * B) x‖ ≤ pauliL1Norm A * pauliLInfNorm B := by
  have hexp : A * B = ∑ y : PauliIdx n, ∑ z : PauliIdx n,
      (pauliCoeff A y * pauliCoeff B z) • (pauliOp y * pauliOp z) := by
    conv_lhs => rw [pauli_decomposition A, pauli_decomposition B]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_mul_smul_comm]
  rw [hexp, pauliCoeff_sum]
  have hinner (y : PauliIdx n) :
      ‖pauliCoeff (∑ z : PauliIdx n,
          (pauliCoeff A y * pauliCoeff B z) • (pauliOp y * pauliOp z)) x‖ ≤
        ‖pauliCoeff A y‖ * pauliLInfNorm B := by
    rw [pauliCoeff_sum]
    have hterm (z : PauliIdx n) :
        pauliCoeff ((pauliCoeff A y * pauliCoeff B z) • (pauliOp y * pauliOp z)) x =
          if z = y + x then
            pauliCoeff A y * pauliCoeff B z * (pauliOp_mul_eq_phase_smul y z).choose
          else 0 := by
      have hspec := (pauliOp_mul_eq_phase_smul y z).choose_spec
      rw [pauliCoeff_smul]
      conv_lhs => rw [hspec.2]
      rw [pauliCoeff_smul, pauliCoeff_pauliOp]
      have hiff : (x = y + z) ↔ (z = y + x) := by
        rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by_⟩; rcases z with ⟨az, bz⟩
        simp only [Prod.mk_add_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp [← add_assoc, Cslib.BitString.add_self],
            by simp [← add_assoc, Cslib.BitString.add_self]⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp [← add_assoc, Cslib.BitString.add_self],
            by simp [← add_assoc, Cslib.BitString.add_self]⟩
      by_cases hz : z = y + x
      · have hx : x = y + z := hiff.mpr hz
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
        ring
      · have hne : x ≠ y + z := fun h ↦ hz (hiff.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
        ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hph : ‖(pauliOp_mul_eq_phase_smul y (y + x)).choose‖ = 1 :=
      (pauliOp_mul_eq_phase_smul y (y + x)).choose_spec.1
    rw [norm_mul, norm_mul, hph, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_pauliCoeff_le_pauliLInfNorm B (y + x)) (norm_nonneg _)
  calc ‖∑ y : PauliIdx n, pauliCoeff (∑ z : PauliIdx n,
          (pauliCoeff A y * pauliCoeff B z) • (pauliOp y * pauliOp z)) x‖
      ≤ ∑ y : PauliIdx n, ‖pauliCoeff (∑ z : PauliIdx n,
          (pauliCoeff A y * pauliCoeff B z) • (pauliOp y * pauliOp z)) x‖ := norm_sum_le _ _
    _ ≤ ∑ y : PauliIdx n, ‖pauliCoeff A y‖ * pauliLInfNorm B :=
        Finset.sum_le_sum fun y _ ↦ hinner y
    _ = pauliL1Norm A * pauliLInfNorm B := by rw [← Finset.sum_mul, pauliL1Norm]

theorem pauliLInfNorm_mul_le {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliLInfNorm (A * B) ≤ pauliL1Norm A * pauliLInfNorm B :=
  Finset.sup'_le _ _ fun x _ ↦ norm_pauliCoeff_mul_le A B x

theorem pauliLInfNorm_pow_le {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (k : ℕ) :
    pauliLInfNorm (A ^ (k + 1)) ≤ pauliL1Norm A ^ k * pauliLInfNorm A := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc pauliLInfNorm (A ^ (m + 2))
        = pauliLInfNorm (A * A ^ (m + 1)) := by rw [pow_succ']
      _ ≤ pauliL1Norm A * pauliLInfNorm (A ^ (m + 1)) := pauliLInfNorm_mul_le A _
      _ ≤ pauliL1Norm A * (pauliL1Norm A ^ m * pauliLInfNorm A) :=
          mul_le_mul_of_nonneg_left ih (pauliL1Norm_nonneg A)
      _ = pauliL1Norm A ^ (m + 1) * pauliLInfNorm A := by rw [pow_succ', mul_assoc]

/-- Second-order Taylor bound in Pauli `ℓ∞` norm: for any `A` with `‖A‖_{P,1} ≤ 1`,
`‖pauliCoeff (exp A - 1 - A) x‖ ≤ ‖A‖_{P,1} · ‖A‖_{P,∞}`. -/
theorem norm_pauliCoeff_exp_sub_firstOrder_le {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : pauliL1Norm A ≤ 1) (x : PauliIdx n) :
    ‖pauliCoeff (NormedSpace.exp A - 1 - A) x‖ ≤ pauliL1Norm A * pauliLInfNorm A := by
  -- Express `pauliCoeff (exp A) x` as the convergent series `∑' k, (k!⁻¹) * pauliCoeff (A^k) x`.
  let φ : (EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ pauliCoeff ((toCLM n).symm L) x
        map_add' := fun L₁ L₂ ↦ by simp [map_add, pauliCoeff_add]
        map_smul' := fun c L ↦ by simp [map_smul, pauliCoeff_smul] }
  have hsumL : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (toCLM n A)
  have hterm (k : ℕ) : φ (((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) =
      ((k.factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ k) x := by
    have h1 : (toCLM n).symm (((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k) =
        ((k.factorial : ℝ)⁻¹ : ℂ) • A ^ k := by
      rw [map_smul, map_pow, StarAlgEquiv.symm_apply_apply]
      congr 1
    change pauliCoeff ((toCLM n).symm (((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k)) x = _
    rw [h1, pauliCoeff_smul]
  have hmap_sum :
      HasSum (fun k : ℕ ↦ φ (((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k))
        (φ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (toCLM n A) ^ k)) :=
    hsumL.hasSum.map φ.toAddMonoidHom φ.continuous
  have hphi_exp : pauliCoeff (NormedSpace.exp A) x =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ k) x := by
    have h1 : pauliCoeff (NormedSpace.exp A) x = φ (NormedSpace.exp (toCLM n A)) := by
      change pauliCoeff (NormedSpace.exp A) x =
        pauliCoeff ((toCLM n).symm (NormedSpace.exp (toCLM n A))) x
      rw [← toCLM_exp, StarAlgEquiv.symm_apply_apply]
    rw [h1, NormedSpace.exp_eq_tsum (𝕂 := ℂ), ← hmap_sum.tsum_eq]
    exact tsum_congr hterm
  have hsumC : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ k) x) :=
    hmap_sum.summable.congr hterm
  have htail :
      pauliCoeff (NormedSpace.exp A - 1 - A) x =
        ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ (k + 2)) x := by
    rw [pauliCoeff_sub, pauliCoeff_sub, hphi_exp]
    have hsplit1 := hsumC.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit1
    simp only [Nat.factorial_zero, Nat.cast_one, Complex.ofReal_one, inv_one, pow_zero, one_mul,
      Nat.factorial_one, pow_one] at hsplit1
    rw [← hsplit1]
    ring
  rw [htail]
  have hbound_k (k : ℕ) :
      ‖(((k + 2).factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ (k + 2)) x‖ ≤
        (1 / 2 : ℝ) ^ (k + 1) * (pauliL1Norm A * pauliLInfNorm A) := by
    have hfac : (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
      induction k with
      | zero => norm_num
      | succ m ihm =>
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have h3 : (2 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 3 by omega)
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (m + 1)]
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hfac
    have hpowA : pauliL1Norm A ^ (k + 1) ≤ pauliL1Norm A := by
      have hle := pow_le_one₀ (pauliL1Norm_nonneg A) hA (n := k)
      rw [pow_succ']
      exact mul_le_of_le_one_right (pauliL1Norm_nonneg A) hle
    have hcoeff : ‖pauliCoeff (A ^ (k + 2)) x‖ ≤ pauliL1Norm A * pauliLInfNorm A := by
      calc ‖pauliCoeff (A ^ (k + 2)) x‖
          ≤ pauliLInfNorm (A ^ (k + 2)) := norm_pauliCoeff_le_pauliLInfNorm _ x
        _ ≤ pauliL1Norm A ^ (k + 1) * pauliLInfNorm A := pauliLInfNorm_pow_le A (k + 1)
        _ ≤ pauliL1Norm A * pauliLInfNorm A :=
            mul_le_mul_of_nonneg_right hpowA (pauliLInfNorm_nonneg A)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    exact mul_le_mul hinv hcoeff (norm_nonneg _) (by positivity)
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) *
      (pauliL1Norm A * pauliLInfNorm A)) := by
    have h1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_assoc] using (h1.mul_right (1 / 2 : ℝ)).mul_right
      (pauliL1Norm A * pauliLInfNorm A)
  have hsum_norm :
      Summable (fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ (k + 2)) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_k hsum_geom
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ (k + 2)) x‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹ : ℂ) * pauliCoeff (A ^ (k + 2)) x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (pauliL1Norm A * pauliLInfNorm A) :=
        hsum_norm.tsum_le_tsum hbound_k hsum_geom
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * (pauliL1Norm A * pauliLInfNorm A) := tsum_mul_right
    _ = pauliL1Norm A * pauliLInfNorm A := by
        have hgeo : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        rw [hgeo, one_mul]

/-- Specialized Pauli `ℓ∞` Taylor bound for `timeEvol B t = exp(-i t B)` (`0 ≤ t`,
`t · ‖B‖_{P,1} ≤ 1`). -/
theorem norm_pauliCoeff_timeEvol_sub_firstOrder_le {n : ℕ}
    (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hB : t * pauliL1Norm B ≤ 1) (x : PauliIdx n) :
    ‖pauliCoeff (timeEvol B t - 1 - ((-Complex.I * (t : ℂ)) • B)) x‖ ≤
      t ^ 2 * pauliL1Norm B * pauliLInfNorm B := by
  have hA1 : pauliL1Norm (((-Complex.I * (t : ℂ)) : ℂ) • B) = t * pauliL1Norm B := by
    rw [pauliL1Norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have hAinf : pauliLInfNorm (((-Complex.I * (t : ℂ)) : ℂ) • B) = t * pauliLInfNorm B := by
    rw [pauliLInfNorm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have h := norm_pauliCoeff_exp_sub_firstOrder_le (((-Complex.I * (t : ℂ)) : ℂ) • B)
    (by rwa [hA1]) x
  rw [hA1, hAinf] at h
  rw [timeEvol_eq_exp]
  simpa [sq, mul_assoc, mul_left_comm, mul_comm] using h

/-! ### Second-order Heisenberg conjugation bound (for Algorithm 4 Hamiltonian reshaping) -/

/-- Second-order Taylor bound for unitary conjugation in spectral norm:
`‖exp(i H t) X exp(-i H t) - X - i t (H X - X H)‖₂ ≤ 2 t² ‖H‖₂² ‖X‖₂` for Hermitian `H`. -/
theorem specNorm_conj_timeEvol_sub_firstOrder_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    specNorm (timeEvol (-H) t * X * timeEvol H t - X -
        ((Complex.I * (t : ℂ)) • (H * X - X * H))) ≤
      2 * t ^ 2 * specNorm H ^ 2 * specNorm X := by
  let E := EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)
  let φ : ℝ → E := fun s ↦ toCLM n (timeEvol (-H) s * X * timeEvol H s)
  let C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Complex.I • (H * X - X * H)
  let C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Complex.I • (H * C₁ - C₁ * H)
  let φ' : ℝ → E := fun s ↦ toCLM n (timeEvol (-H) s * C₁ * timeEvol H s)
  let φ'' : ℝ → E := fun s ↦ toCLM n (timeEvol (-H) s * C₂ * timeEvol H s)
  have hderiv_conj : ∀ (Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol (-H) u * Y * timeEvol H u))
        (toCLM n (timeEvol (-H) s * (Complex.I • (H * Y - Y * H)) * timeEvol H s)) s := by
    intro Y s
    have h1 : HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol (-H) u))
        (toCLM n (timeEvol (-H) s * (Complex.I • H))) s := by
      convert hasDerivAt_toCLM_timeEvol_right (-H) s using 2
      simp [smul_neg, neg_smul]
    have h2 : HasDerivAt (fun u : ℝ ↦ toCLM n (timeEvol H u))
        (toCLM n (((-Complex.I) • H) * timeEvol H s)) s :=
      hasDerivAt_toCLM_timeEvol H s
    have hmul := (h1.mul_const (toCLM n Y)).mul h2
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp [map_mul])).congr_deriv ?_
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_smul]
    noncomm_ring
  have hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ hderiv_conj X s
  have hd2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s ↦ hderiv_conj C₁ s
  have hnorm_φ'' : ∀ s : ℝ, ‖φ'' s‖ ≤ 4 * specNorm H ^ 2 * specNorm X := by
    intro s
    rw [show ‖φ'' s‖ = specNorm (timeEvol (-H) s * C₂ * timeEvol H s) from
      norm_toEuclideanCLM_eq_specNorm _]
    have hu1 : specNorm (timeEvol (-H) s) = 1 :=
      specNorm_of_unitary (timeEvol_mem_unitaryGroup hH.neg s)
    have hu2 : specNorm (timeEvol H s) = 1 :=
      specNorm_of_unitary (timeEvol_mem_unitaryGroup hH s)
    have hC1 : specNorm C₁ ≤ 2 * specNorm H * specNorm X := by
      calc specNorm C₁
          = specNorm (H * X - X * H) := by simp [C₁, specNorm_smul]
        _ ≤ specNorm (H * X) + specNorm (X * H) := specNorm_sub_le _ _
        _ ≤ specNorm H * specNorm X + specNorm X * specNorm H :=
            add_le_add (specNorm_mul_le H X) (specNorm_mul_le X H)
        _ = 2 * specNorm H * specNorm X := by ring
    have hC2 : specNorm C₂ ≤ 4 * specNorm H ^ 2 * specNorm X := by
      calc specNorm C₂
          = specNorm (H * C₁ - C₁ * H) := by simp [C₂, specNorm_smul]
        _ ≤ specNorm (H * C₁) + specNorm (C₁ * H) := specNorm_sub_le _ _
        _ ≤ specNorm H * specNorm C₁ + specNorm C₁ * specNorm H :=
            add_le_add (specNorm_mul_le H C₁) (specNorm_mul_le C₁ H)
        _ = 2 * specNorm H * specNorm C₁ := by ring
        _ ≤ 2 * specNorm H * (2 * specNorm H * specNorm X) :=
            mul_le_mul_of_nonneg_left hC1 (mul_nonneg zero_le_two (specNorm_nonneg H))
        _ = 4 * specNorm H ^ 2 * specNorm X := by ring
    calc specNorm (timeEvol (-H) s * C₂ * timeEvol H s)
        ≤ specNorm (timeEvol (-H) s * C₂) * specNorm (timeEvol H s) := specNorm_mul_le _ _
      _ ≤ (specNorm (timeEvol (-H) s) * specNorm C₂) * specNorm (timeEvol H s) :=
          mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
      _ = specNorm C₂ := by rw [hu1, hu2, one_mul, mul_one]
      _ ≤ 4 * specNorm H ^ 2 * specNorm X := hC2
  have hdiff_φ' : ∀ s : ℝ, 0 ≤ s → ‖φ' s - φ' 0‖ ≤ s * (4 * specNorm H ^ 2 * specNorm X) := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hd2 u).hasDerivWithinAt) (fun u _ ↦ hnorm_φ'' u) convex_univ
      (Set.mem_univ 0) (Set.mem_univ s)
    rw [sub_zero, Real.norm_of_nonneg hs, mul_comm] at hmvt
    exact hmvt
  let r : ℝ → E := fun s ↦ φ s - φ 0 - s • φ' 0
  have hdr : ∀ s : ℝ, HasDerivAt r (φ' s - φ' 0) s := by
    intro s
    have h1 := (hd1 s).sub (hasDerivAt_const s (φ 0))
    have h2 := (hasDerivAt_id' s).smul_const (φ' 0)
    exact (h1.sub h2).congr_deriv (by simp)
  have hcont_r' : Continuous (fun s : ℝ ↦ φ' s - φ' 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hd2 s).continuousAt).sub continuous_const
  have hftc : ∫ s in (0 : ℝ)..t, (φ' s - φ' 0) = r t - r 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdr s)
      (hcont_r'.intervalIntegrable 0 t)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
    (Filter.Eventually.of_forall fun s hs ↦ hdiff_φ' s hs.1.le)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
  have hint_id : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u * u / 2) s s := fun s _ ↦
      (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const (2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)]
    ring
  have hint_val : ∫ s in (0 : ℝ)..t, s * (4 * specNorm H ^ 2 * specNorm X) =
      2 * t ^ 2 * specNorm H ^ 2 * specNorm X := by
    rw [intervalIntegral.integral_mul_const, hint_id]
    ring
  rw [hftc, hint_val] at hint_le
  have hr0 : r 0 = 0 := by simp [r]
  have hrt : r t = toCLM n (timeEvol (-H) t * X * timeEvol H t - X -
      ((Complex.I * (t : ℂ)) • (H * X - X * H))) := by
    simp only [r, φ, φ', C₁, timeEvol_zero, one_mul, mul_one, map_sub, map_smul]
    congr 1
    rw [smul_comm, mul_smul]
    exact congrArg (fun v : E ↦ Complex.I • v) (algebraMap_smul ℂ t _).symm
  rw [hr0, sub_zero, hrt, show ‖toCLM n (timeEvol (-H) t * X * timeEvol H t - X -
      ((Complex.I * (t : ℂ)) • (H * X - X * H)))‖ =
      specNorm (timeEvol (-H) t * X * timeEvol H t - X -
        ((Complex.I * (t : ℂ)) • (H * X - X * H))) from
      norm_toEuclideanCLM_eq_specNorm _] at hint_le
  exact hint_le

/-- Closed-form exponential of a real multiple of a Pauli operator:
`exp(-i θ P_s) = cos θ · I - i sin θ · P_s`. -/
theorem timeEvol_smul_pauliOp {n : ℕ} (s : PauliIdx n) (θ : ℝ) :
    timeEvol ((θ : ℂ) • pauliOp s) 1 =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        ((-Complex.I * (Real.sin θ : ℂ)) : ℂ) • pauliOp s := by
  have htime : timeEvol ((θ : ℂ) • pauliOp s) 1 = timeEvol (pauliOp s) θ := by
    rw [timeEvol_eq_exp, timeEvol_eq_exp, smul_smul]
    congr 2; push_cast; ring
  rw [htime]
  let E := EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)
  let A : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun u ↦ (Real.cos u : ℂ) • 1 + ((-Complex.I * (Real.sin u : ℂ)) : ℂ) • pauliOp s
  let g : ℝ → E := fun u ↦ toCLM n (timeEvol (-pauliOp s) u) * toCLM n (A u)
  have hderiv : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ ↦ toCLM n (timeEvol (-pauliOp s) v))
        (toCLM n (timeEvol (-pauliOp s) u * (Complex.I • pauliOp s))) u := by
      convert hasDerivAt_toCLM_timeEvol_right (-pauliOp s) u using 2
      simp [smul_neg, neg_smul]
    have h2 : HasDerivAt (fun v : ℝ ↦ toCLM n (A v))
        (toCLM n
          ((-Real.sin u : ℂ) • 1 + ((-Complex.I * (Real.cos u : ℂ)) : ℂ) • pauliOp s)) u := by
      have hc : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ)) (-(Real.sin u : ℂ)) u := by
        simpa using (Real.hasDerivAt_cos u).ofReal_comp
      have hs : HasDerivAt (fun v : ℝ ↦ (-Complex.I * (Real.sin v : ℂ)))
          (-Complex.I * (Real.cos u : ℂ)) u :=
        ((Real.hasDerivAt_sin u).ofReal_comp).const_mul (-Complex.I)
      have hsum := (hc.smul_const (1 : E)).add (hs.smul_const (toCLM n (pauliOp s)))
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
        simp [A, map_add, map_smul])).congr_deriv ?_
      simp [map_add, map_smul]
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    rw [← map_mul, ← map_mul, ← map_add]
    have hcancel :
        timeEvol (-pauliOp s) u * (Complex.I • pauliOp s) * A u +
          timeEvol (-pauliOp s) u *
            ((-Real.sin u : ℂ) • 1 + ((-Complex.I * (Real.cos u : ℂ)) : ℂ) • pauliOp s) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
      have hzero :
          (Complex.I • pauliOp s) * A u +
            ((-Real.sin u : ℂ) • 1 + ((-Complex.I * (Real.cos u : ℂ)) : ℂ) • pauliOp s) = 0 := by
        simp only [A, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, pauliOp_mul_self]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination
          (-(Real.sin u : ℂ) * (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j) * hI2
      rw [hzero, mul_zero]
    rw [hcancel, map_zero]
  have hconst : g θ = g 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hderiv u).differentiableAt) (fun u ↦ (hderiv u).deriv) θ 0
  have hg0 : g 0 = 1 := by simp [g, A]
  rw [hg0] at hconst
  have hinj : timeEvol (-pauliOp s) θ * A θ = 1 := by
    apply (toCLM n).injective
    rw [map_mul, map_one]
    exact hconst
  calc timeEvol (pauliOp s) θ
      = timeEvol (pauliOp s) θ * (timeEvol (-pauliOp s) θ * A θ) := by rw [hinj, mul_one]
    _ = (timeEvol (pauliOp s) θ * timeEvol (pauliOp s) (-θ)) * A θ := by
        rw [timeEvol_neg_ham, Matrix.mul_assoc]
    _ = A θ := by rw [← timeEvol_add, add_neg_cancel, timeEvol_zero, one_mul]

end Papers.arxiv_2509_07937
