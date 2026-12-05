module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.Defs
public import PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Analytic Continuation, Shifted Average Equality, and Fourier-Square Identity (`arXiv:2511.03940`)

This module formalizes the analytic continuation from real quasi-momenta to `(ℂˣ)^S`, Theorem
`\ref{v-yequlambda1-2}` (equality of shifted cell averages `[V] - [Y] = λ₁ - λ₂`), and the
polynomial and rational Fourier-square identities `\eqref{sumv2y2}` (Lemma on line 330) from
Jifeng Chu, Kang Lyu, and Chuan-Fu Yang, *Weak separability and partial Fermi isospectrality of
discrete periodic Schrödinger operators* (`arXiv:2511.03940v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

variable {d : ℕ} {q : Fin d → ℕ}

/-! ### 1. Analytic Continuation from Real Quasi-Momenta to `(ℂˣ)^S` -/

/-- Rescaled Floquet multiplier `z_j = exp(2π i k_j / q_j)` attached to quasi-momentum `k`. -/
private noncomputable def zOfK (q : Fin d → ℕ) (k : Fin d → ℝ) : Fin d → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / (q j : ℂ))

private lemma zOfK_ne_zero (q : Fin d → ℕ) (k : Fin d → ℝ) (j : Fin d) : zOfK q k j ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zOfK_pow_eq (hq : ∀ j, 0 < q j) (k : Fin d → ℝ) (j : Fin d) :
    zOfK q k j ^ q j = Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ)) := by
  have hq0 : (q j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq j).ne'
  rw [zOfK, ← Complex.exp_nat_mul]; congr 1; field_simp [hq0]

private lemma floquetCharPoly_eq_det_zOfK (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℝ) (lam : ℂ) :
    floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam =
      (diagLaplacianMatrix q (zOfK q k) + fourierPotentialMatrix q V -
        lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  rw [floquetCharPoly_def,
    show (fun j : Fin d ↦ Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ))) =
      fun j : Fin d ↦ zOfK q k j ^ q j from funext fun j ↦ (zOfK_pow_eq hq k j).symm,
    ← rescaledBlochCharPoly_eq_blochCharPoly,
    rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hq V (zOfK_ne_zero q k)]

/-- Row-scaled polynomial matrix clearing `z s` denominators in row `n` via `ρ^s_{n_s} z_s`. -/
private noncomputable def rowScaledLaurentPolyMat (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (lam : ℂ) (s : Fin d) : Matrix (FundDom q) (FundDom q) (Polynomial ℂ) :=
  Matrix.of fun n n' ↦
    let a : ℂ := rho q s (n s : ℕ)
    if n = n' then
      let b : ℂ := dftCoeff q V 0 - lam +
        ∑ j ∈ Finset.univ.erase s, (rho q j (n j : ℕ) * z j + (rho q j (n j : ℕ) * z j)⁻¹)
      C (a ^ 2) * X ^ 2 + C (a * b) * X + C (a * (rho q s (n s : ℕ))⁻¹)
    else
      C (a * dftCoeff q V (fundDomToInt n - fundDomToInt n')) * X

private lemma eval_rowScaledLaurentPolyMat_det (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (lam : ℂ) (s : Fin d) {w : ℂ} (hw : w ≠ 0) :
    (rowScaledLaurentPolyMat q V z lam s).det.eval w =
      (∏ n : FundDom q, rho q s (n s : ℕ) * w) *
        (diagLaplacianMatrix q (Function.update z s w) + fourierPotentialMatrix q V -
          lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  have hmap : (rowScaledLaurentPolyMat q V z lam s).map (evalRingHom w) =
      Matrix.diagonal (fun n : FundDom q ↦ rho q s (n s : ℕ) * w) *
        (diagLaplacianMatrix q (Function.update z s w) + fourierPotentialMatrix q V -
          lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)) := by
    ext n n'
    simp only [Matrix.map_apply, coe_evalRingHom, rowScaledLaurentPolyMat, Matrix.of_apply,
      Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hnn
    · subst hnn
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, sub_self, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hne : ∀ j ∈ Finset.univ.erase s, Function.update z s w j = z j := fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase s,
            (rho q j (n j : ℕ) * Function.update z s w j +
              (rho q j (n j : ℕ) * Function.update z s w j)⁻¹)) =
          ∑ j ∈ Finset.univ.erase s,
            (rho q j (n j : ℕ) * z j + (rho q j (n j : ℕ) * z j)⁻¹) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj]
      rw [Function.update_self, hsum_eq, mul_inv]
      have hmul : (rho q s (n s : ℕ) * w) * ((rho q s (n s : ℕ))⁻¹ * w⁻¹) =
          rho q s (n s : ℕ) * (rho q s (n s : ℕ))⁻¹ := by
        calc
          _ = rho q s (n s : ℕ) * (rho q s (n s : ℕ))⁻¹ * (w * w⁻¹) := by ring
          _ = rho q s (n s : ℕ) * (rho q s (n s : ℕ))⁻¹ := by rw [mul_inv_cancel₀ hw, mul_one]
      calc
        _ = (rho q s (n s : ℕ) * w) * (rho q s (n s : ℕ) * w) +
            (rho q s (n s : ℕ) * w) * (dftCoeff q V 0 - lam +
              ∑ j ∈ Finset.univ.erase s,
                (rho q j (n j : ℕ) * z j + (rho q j (n j : ℕ) * z j)⁻¹)) +
            rho q s (n s : ℕ) * (rho q s (n s : ℕ))⁻¹ := by ring
        _ = _ := by rw [← hmul]; ring
    · simp only [eval_mul, eval_C, eval_X, zero_add, mul_zero, sub_zero]; ring
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hmap,
    Matrix.det_mul, Matrix.det_diagonal]

private lemma infinite_range_exp_real :
    (Set.range (fun r : ℝ ↦ ((Real.exp r : ℝ) : ℂ))).Infinite :=
  Set.infinite_range_of_injective (Complex.ofReal_injective.comp Real.exp_injective)

private lemma eq_of_infinite_exp_real_eval_eq (P Q : Polynomial ℂ)
    (h : ∀ r : ℝ, P.eval ((Real.exp r : ℝ) : ℂ) = Q.eval ((Real.exp r : ℝ) : ℂ)) :
    P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q
    (infinite_range_exp_real.mono (by rintro _ ⟨r, rfl⟩; exact h r))

private lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]

private lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

private lemma infinite_range_exp_two_pi_I_div {m : ℕ} (hm : 0 < m) :
    (Set.range (fun k : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))).Infinite := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro θ₁ h₁ θ₂ h₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hre : θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := by
      have h1 : (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) =
          ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        push_cast; linear_combination hn
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [h₁.1, h₂.2]
      · rfl
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        nlinarith [h₁.2, h₂.1]
    subst hn0; simp at hre; linarith
  have hsub : f '' Set.Ioo (0 : ℝ) 1 ⊆
      Set.range (fun k : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) := by
    rintro _ ⟨θ, _, rfl⟩
    refine ⟨θ * (m : ℝ) / (2 * Real.pi), ?_⟩
    dsimp [f]; congr 1; push_cast; field_simp [hm0, hpi]
  exact ((Set.Ioo_infinite zero_lt_one).image hinj).mono hsub

/-- Extension of generalized partial Fermi isospectrality from real `k_j` (`j ∈ S`) to all
nonzero complex multipliers `z_j ≠ 0` (`j ∈ S`). -/
theorem det_diagLaplacian_add_fourierPotential_eq_of_isGenPartialFermiIsospectral
    {hq : ∀ j, 0 < q j} {V Y : (Fin d → ℤ) → ℂ} {S : Finset (Fin d)} {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq V Y S lam1 lam2) :
    ∃ zStar : Fin d → ℂ, (∀ j, zStar j ≠ 0) ∧
      ∀ z : Fin d → ℂ, (∀ j, j ∉ S → z j = zStar j) → (∀ j ∈ S, z j ≠ 0) →
        (diagLaplacianMatrix q z + fourierPotentialMatrix q V -
          lam1 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det =
        (diagLaplacianMatrix q z + fourierPotentialMatrix q Y -
          lam2 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  rw [isGenPartialFermiIsospectral_def] at hiso
  obtain ⟨_, kStar, hkStar⟩ := hiso
  refine ⟨zOfK q kStar, zOfK_ne_zero q kStar, fun z hzOut hzIn ↦ ?_⟩
  have hind : ∀ T : Finset (Fin d), T ⊆ S →
      ∀ (k : Fin d → ℝ) (z' : Fin d → ℂ),
        (∀ j, j ∉ S → k j = kStar j) →
        (∀ j ∈ T, z' j ≠ 0) →
        (∀ j, j ∉ T → z' j = zOfK q k j) →
        (diagLaplacianMatrix q z' + fourierPotentialMatrix q V -
          lam1 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det =
        (diagLaplacianMatrix q z' + fourierPotentialMatrix q Y -
          lam2 • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
    intro T; induction T using Finset.induction_on with
    | empty =>
        intro _ k z' hk _ hz'
        have hz_eq : z' = zOfK q k := funext fun j ↦ hz' j (Finset.notMem_empty j)
        rw [hz_eq, ← floquetCharPoly_eq_det_zOfK hq V k lam1,
          ← floquetCharPoly_eq_det_zOfK hq Y k lam2]
        exact hkStar k hk
    | @insert s T hsT ih =>
        intro hsub k z' hk hz'In hz'Out
        have hsS : s ∈ S := hsub (Finset.mem_insert_self s T)
        have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert s T) hsub
        let PV := (rowScaledLaurentPolyMat q V z' lam1 s).det
        let PY := (rowScaledLaurentPolyMat q Y z' lam2 s).det
        have hagree : ∀ w ∈ Set.range (fun ks : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (ks : ℂ) / (q s : ℂ))),
            PV.eval w = PY.eval w := by
          rintro _ ⟨ks, rfl⟩
          have hw0 : Complex.exp (2 * Real.pi * Complex.I * (ks : ℂ) / (q s : ℂ)) ≠ 0 :=
            Complex.exp_ne_zero _
          rw [eval_rowScaledLaurentPolyMat_det q V z' lam1 s hw0,
            eval_rowScaledLaurentPolyMat_det q Y z' lam2 s hw0]
          congr 1
          let k' : Fin d → ℝ := Function.update k s ks
          let w' := Complex.exp (2 * Real.pi * Complex.I * (ks : ℂ) / (q s : ℂ))
          refine ih hTsub k' (Function.update z' s w') ?_ ?_ ?_
          · intro j hjS
            have hjs : j ≠ s := fun h ↦ hjS (h ▸ hsS)
            simp [k', hjs, hk j hjS]
          · intro j hjT
            have hjs : j ≠ s := fun h ↦ hsT (h ▸ hjT)
            simp [hjs, hz'In j (Finset.mem_insert_of_mem hjT)]
          · intro j hjT
            by_cases hjs : j = s
            · subst hjs; simp [zOfK, k', w']
            · have hjnot : j ∉ insert s T := by simp [hjs, hjT]
              simp [hjs, zOfK, k', hz'Out j hjnot]
        have hpoly : PV = PY := Polynomial.eq_of_infinite_eval_eq PV PY
          ((infinite_range_exp_two_pi_I_div (hq s)).mono fun _ hw ↦ hagree _ hw)
        have hzs0 : z' s ≠ 0 := hz'In s (Finset.mem_insert_self s T)
        have heval := congrArg (eval (z' s)) hpoly
        dsimp [PV, PY] at heval
        rw [eval_rowScaledLaurentPolyMat_det q V z' lam1 s hzs0,
          eval_rowScaledLaurentPolyMat_det q Y z' lam2 s hzs0,
          Function.update_eq_self] at heval
        have hscale0 : (∏ n : FundDom q, rho q s (n s : ℕ) * z' s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun n _ ↦ mul_ne_zero (rho_ne_zero q s _) hzs0
        exact mul_left_cancel₀ hscale0 heval
  exact hind S (Finset.Subset.refl S) kStar z (fun _ _ ↦ rfl) hzIn hzOut

/-! ### 2. Homogeneous Scaling and Top-Degree Leibniz Extraction -/

/-- Linear form `α_n(w) = ∑_{j ∈ S} ρ^j_{n_j} w_j` on `FundDom q`. -/
noncomputable def alpha (q : Fin d → ℕ) (S : Finset (Fin d)) (w : Fin d → ℂ)
    (n : FundDom q) : ℂ :=
  ∑ j ∈ S, rho q j (n j : ℕ) * w j

lemma alpha_apply (q : Fin d → ℕ) (S : Finset (Fin d)) (w : Fin d → ℂ) (n : FundDom q) :
    alpha q S w n = ∑ j ∈ S, rho q j (n j : ℕ) * w j := by unfold alpha; rfl

/-- Inverse-linear form `β_n(w) = ∑_{j ∈ S} (ρ^j_{n_j} w_j)⁻¹` on `FundDom q`. -/
private noncomputable def beta (q : Fin d → ℕ) (S : Finset (Fin d)) (w : Fin d → ℂ)
    (n : FundDom q) : ℂ :=
  ∑ j ∈ S, (rho q j (n j : ℕ) * w j)⁻¹

/-- `w`-independent diagonal term `[V] - λ + ∑_{j ∉ S} (ρ^j_{n_j} z^*_j + (ρ^j_{n_j} z^*_j)⁻¹)`. -/
private noncomputable def diagConst (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (S : Finset (Fin d))
    (zStar : Fin d → ℂ) (lam : ℂ) (n : FundDom q) : ℂ :=
  (latticeAvg q V - lam) +
    ∑ j ∈ Finset.univ \ S, (rho q j (n j : ℕ) * zStar j + (rho q j (n j : ℕ) * zStar j)⁻¹)

/-- Polynomial matrix `t • (A_{z(t)} + B_V - λ I)` along the homogeneous ray `z_j(t) = t w_j`. -/
private noncomputable def scaledPolyMat (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (zStar w : Fin d → ℂ) (lam : ℂ) :
    Matrix (FundDom q) (FundDom q) (Polynomial ℂ) :=
  Matrix.of fun n n' ↦
    if n = n' then
      C (alpha q S w n) * X ^ 2 + C (diagConst q V S zStar lam n) * X + C (beta q S w n)
    else
      C (dftCoeff q V (fundDomToInt n - fundDomToInt n')) * X

private lemma eval_scaledPolyMat_det_eq (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (zStar w : Fin d → ℂ) (lam : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (scaledPolyMat q V S zStar w lam).det.eval t =
      t ^ totalPeriod q *
        (diagLaplacianMatrix q (fun j ↦ if j ∈ S then t * w j else zStar j) +
          fourierPotentialMatrix q V -
          lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  have hmap : (scaledPolyMat q V S zStar w lam).map (evalRingHom t) =
      t • (diagLaplacianMatrix q (fun j ↦ if j ∈ S then t * w j else zStar j) +
        fourierPotentialMatrix q V -
        lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)) := by
    ext n n'
    simp only [Matrix.map_apply, coe_evalRingHom, scaledPolyMat, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, diagLaplacianMatrix_apply,
      fourierPotentialMatrix_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hnn
    · subst hnn
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, sub_self, dftCoeff_zero, mul_one]
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm (∑ j ∈ Finset.univ \ S, _)]
      have hS : (∑ j ∈ S, (rho q j (n j : ℕ) * (if j ∈ S then t * w j else zStar j) +
          (rho q j (n j : ℕ) * (if j ∈ S then t * w j else zStar j))⁻¹)) =
          t * alpha q S w n + t⁻¹ * beta q S w n := by
        simp only [alpha, beta, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [hj, ↓reduceIte, mul_inv]; ring
      have hSc : (∑ j ∈ Finset.univ \ S,
          (rho q j (n j : ℕ) * (if j ∈ S then t * w j else zStar j) +
            (rho q j (n j : ℕ) * (if j ∈ S then t * w j else zStar j))⁻¹)) =
          ∑ j ∈ Finset.univ \ S, (rho q j (n j : ℕ) * zStar j + (rho q j (n j : ℕ) * zStar j)⁻¹) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      rw [hS, hSc, diagConst]
      calc
        _ = alpha q S w n * t ^ 2 +
              (latticeAvg q V - lam + ∑ j ∈ Finset.univ \ S,
                (rho q j (n j : ℕ) * zStar j + (rho q j (n j : ℕ) * zStar j)⁻¹)) * t +
              (t * t⁻¹) * beta q S w n := by
            rw [mul_inv_cancel₀ ht]; ring
        _ = _ := by ring
    · simp only [eval_mul, eval_C, eval_X, zero_add, mul_zero, sub_zero]; ring
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hmap,
    Matrix.det_smul, card_fundDom]

private lemma scaledPolyMat_det_eq_of_isGenPartialFermiIsospectral
    {hq : ∀ j, 0 < q j} {V Y : (Fin d → ℤ) → ℂ} {S : Finset (Fin d)} {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq V Y S lam1 lam2) :
    ∃ zStar : Fin d → ℂ, (∀ j, zStar j ≠ 0) ∧
      ∀ w : Fin d → ℂ, (∀ j ∈ S, w j ≠ 0) →
        (scaledPolyMat q V S zStar w lam1).det = (scaledPolyMat q Y S zStar w lam2).det := by
  obtain ⟨zStar, hzStar, hdet⟩ :=
    det_diagLaplacian_add_fourierPotential_eq_of_isGenPartialFermiIsospectral hiso
  refine ⟨zStar, hzStar, fun w hw ↦ eq_of_infinite_exp_real_eval_eq _ _ fun r ↦ ?_⟩
  have ht : (((Real.exp r : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r)
  rw [eval_scaledPolyMat_det_eq q V S zStar w lam1 ht,
    eval_scaledPolyMat_det_eq q Y S zStar w lam2 ht]
  congr 1
  exact hdet (fun j ↦ if j ∈ S then ((Real.exp r : ℝ) : ℂ) * w j else zStar j)
    (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj, hw j hj])

/-- Quadratic polynomial `a_i X^2 + b_i X + c_i`. -/
private noncomputable def quadPoly {ι : Type*} (a b c : ι → ℂ) (i : ι) : Polynomial ℂ :=
  C (a i) * X ^ 2 + C (b i) * X + C (c i)

private lemma coeff_quadPoly_mul {P : Polynomial ℂ} (a b c : ℂ) (k : ℕ) :
    ((C a * X ^ 2 + C b * X + C c) * P).coeff k =
      a * (if 2 ≤ k then P.coeff (k - 2) else 0) +
        b * (if 1 ≤ k then P.coeff (k - 1) else 0) + c * P.coeff k := by
  rw [add_mul, add_mul, coeff_add, coeff_add, mul_assoc, mul_assoc,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  congr 1; congr 1
  cases k with
  | zero => simp
  | succ k => simp

private lemma natDegree_prod_quadPoly_le {ι : Type*} (s : Finset ι)
    (a b c : ι → ℂ) : (∏ i ∈ s, quadPoly a b c i).natDegree ≤ 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      exact (Polynomial.natDegree_mul_le).trans (by
        have h2 : (quadPoly a b c x).natDegree ≤ 2 := by dsimp [quadPoly]; compute_degree!
        omega)

private lemma coeff_two_mul_card_prod_quadPoly {ι : Type*} (s : Finset ι)
    (a b c : ι → ℂ) : (∏ i ∈ s, quadPoly a b c i).coeff (2 * s.card) = ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      have hdeg := natDegree_prod_quadPoly_le s a b c
      have h1 : (∏ i ∈ s, quadPoly a b c i).coeff (2 * (s.card + 1) - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 : (∏ i ∈ s, quadPoly a b c i).coeff (2 * (s.card + 1)) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : 2 * (s.card + 1) - 2 = 2 * s.card := by omega
      dsimp [quadPoly] at h1 h0 ih ⊢
      rw [coeff_quadPoly_mul, ite_eq_left_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), h2, h1, h0, ih]; ring

private lemma coeff_two_mul_card_sub_one_prod_quadPoly {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : 1 ≤ s.card) (a b c : ι → ℂ) :
    (∏ i ∈ s, quadPoly a b c i).coeff (2 * s.card - 1) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
        Finset.sum_insert hx, Finset.erase_insert hx]
      have hdeg := natDegree_prod_quadPoly_le s a b c
      have h0 : (∏ i ∈ s, quadPoly a b c i).coeff (2 * (s.card + 1) - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 : 2 * (s.card + 1) - 1 - 1 = 2 * s.card := by omega
      have hprod2 := coeff_two_mul_card_prod_quadPoly s a b c
      dsimp [quadPoly] at h0 hprod2 ⊢
      rw [coeff_quadPoly_mul, h1, hprod2, h0, mul_zero, add_zero, mul_comm (b x),
        add_comm (a x * _)]
      simp only [show 1 ≤ 2 * (s.card + 1) - 1 by omega, ↓reduceIte]
      by_cases hs0 : s.card = 0
      · have hemp : s = ∅ := Finset.card_eq_zero.mp hs0; subst hemp
        simp
      · have hs1 : 1 ≤ s.card := Nat.pos_of_ne_zero hs0
        have h2 : 2 * (s.card + 1) - 1 - 2 = 2 * s.card - 1 := by omega
        have hih := ih hs1; dsimp [quadPoly] at hih
        simp only [show 2 ≤ 2 * (s.card + 1) - 1 by omega, ↓reduceIte]
        rw [h2, hih, Finset.mul_sum]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hne : x ≠ i := fun h ↦ hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (Finset.notMem_mono (Finset.erase_subset _ _) hx)]; ring

private lemma det_coeff_eq_sum_perm_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (k : ℕ) :
    M.det.coeff k = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • (∏ i, M i (σ i)).coeff k := by
  rw [← Matrix.det_transpose, Matrix.det_apply, coeff_sum_eq]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp only [Matrix.transpose_apply, Units.smul_def]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma perm_prod_natDegree_le (V : (Fin d → ℤ) → ℂ) (S : Finset (Fin d))
    (zStar w : Fin d → ℂ) (lam : ℂ) (σ : Equiv.Perm (FundDom q)) :
    (∏ n : FundDom q, scaledPolyMat q V S zStar w lam n (σ n)).natDegree ≤
      2 * (Finset.univ.filter (fun n : FundDom q ↦ σ n = n)).card +
        (Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n)).card := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : FundDom q ↦ σ n = n)]
  refine Nat.add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _n ∈ Finset.univ.filter (fun n : FundDom q ↦ σ n = n), 2 :=
        Finset.sum_le_sum fun n hn ↦ by
          have hfix : σ n = n := (Finset.mem_filter.mp hn).2
          simp only [scaledPolyMat, Matrix.of_apply, hfix, ↓reduceIte]; compute_degree!
      _ = 2 * (Finset.univ.filter (fun n : FundDom q ↦ σ n = n)).card := by simp [mul_comm]
  · calc
      _ ≤ ∑ _n ∈ Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n), 1 :=
        Finset.sum_le_sum fun n hn ↦ by
          have hmv : σ n ≠ n := (Finset.mem_filter.mp hn).2
          simp only [scaledPolyMat, Matrix.of_apply, Ne.symm hmv, ↓reduceIte]; compute_degree!
      _ = (Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n)).card := by simp

private lemma coeff_two_mul_card_sub_one_scaledPolyMat_det (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) (S : Finset (Fin d)) (zStar w : Fin d → ℂ) (lam : ℂ) :
    (scaledPolyMat q V S zStar w lam).det.coeff (2 * totalPeriod q - 1) =
      ∑ n : FundDom q,
        (∏ m ∈ Finset.univ.erase n, alpha q S w m) * diagConst q V S zStar lam n := by
  rw [det_coeff_eq_sum_perm_col]
  have hQ1 : 1 ≤ totalPeriod q := totalPeriod_pos hq
  have hperm : ∀ σ : Equiv.Perm (FundDom q),
      (Equiv.Perm.sign σ •
          (∏ n : FundDom q, scaledPolyMat q V S zStar w lam n (σ n)).coeff
            (2 * totalPeriod q - 1)) =
        if σ = 1 then
          ∑ n : FundDom q,
            (∏ m ∈ Finset.univ.erase n, alpha q S w m) * diagConst q V S zStar lam n
        else 0 := by
    intro σ; rw [Units.smul_def, zsmul_eq_mul]; split_ifs with hσ
    · subst hσ
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq]
      have hdiag : (∏ n : FundDom q, scaledPolyMat q V S zStar w lam n n) =
          ∏ n : FundDom q, quadPoly (alpha q S w) (diagConst q V S zStar lam) (beta q S w) n :=
        Finset.prod_congr rfl fun n _ ↦ by simp [scaledPolyMat, quadPoly]
      rw [hdiag, ← card_fundDom, ← Finset.card_univ,
        coeff_two_mul_card_sub_one_prod_quadPoly Finset.univ
          (by rw [Finset.card_univ, card_fundDom]; exact hQ1)]
    · suffices hdeg :
          (∏ n : FundDom q, scaledPolyMat q V S zStar w lam n (σ n)).natDegree <
            2 * totalPeriod q - 1 by
        rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      let fixS := Finset.univ.filter (fun n : FundDom q ↦ σ n = n)
      let moveS := Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n)
      have hcard_sum : fixS.card + moveS.card = totalPeriod q := by
        rw [← card_fundDom, ← Finset.card_univ]
        exact Finset.card_filter_add_card_filter_not (fun n : FundDom q ↦ σ n = n)
      have hmove_ge2 : 2 ≤ moveS.card := by
        obtain ⟨n₀, hn₀⟩ : ∃ n : FundDom q, σ n ≠ n := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        have hn₁ : σ (σ n₀) ≠ σ n₀ := fun h ↦ hn₀ (σ.injective h)
        have hsub : ({n₀, σ n₀} : Finset (FundDom q)) ⊆ moveS := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [moveS, hn₀, hn₁]
        have h2 := Finset.card_le_card hsub; rwa [Finset.card_pair hn₀.symm] at h2
      have hdeg_le := perm_prod_natDegree_le V S zStar w lam σ
      dsimp [fixS, moveS] at hcard_sum hmove_ge2
      simp only [ne_eq] at hcard_sum hmove_ge2 hdeg_le; omega
  simp only [hperm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Extend an identity of polynomials in `(w_j)_{j ∈ S}` from `(ℂˣ)^S` to all `w : Fin d → ℂ`. -/
private lemma poly_eq_on_all_w_of_forall_ne_zero (S : Finset (Fin d))
    (F G : (Fin d → ℂ) → ℂ)
    (hF : ∀ (w : Fin d → ℂ) (s : Fin d),
      ∃ P : Polynomial ℂ, ∀ u : ℂ, F (Function.update w s u) = P.eval u)
    (hG : ∀ (w : Fin d → ℂ) (s : Fin d),
      ∃ P : Polynomial ℂ, ∀ u : ℂ, G (Function.update w s u) = P.eval u)
    (hne : ∀ w : Fin d → ℂ, (∀ j ∈ S, w j ≠ 0) → F w = G w) :
    ∀ w : Fin d → ℂ, F w = G w := by
  have hind : ∀ T : Finset (Fin d), T ⊆ S →
      ∀ w : Fin d → ℂ, (∀ j ∈ S \ T, w j ≠ 0) → F w = G w := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ w hw; exact hne w (by simpa using hw)
    | @insert s T hsT ih =>
        intro hsub w hw
        have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert s T) hsub
        obtain ⟨PF, hPF⟩ := hF w s; obtain ⟨PG, hPG⟩ := hG w s
        have hpoly : PF = PG := eq_of_infinite_exp_real_eval_eq PF PG fun r ↦ by
          rw [← hPF, ← hPG]
          refine ih hTsub (Function.update w s ((Real.exp r : ℝ) : ℂ)) fun j hj ↦ ?_
          rcases Finset.mem_sdiff.mp hj with ⟨hjS, hjT⟩
          by_cases hjs : j = s
          · subst hjs; simp
          · simp only [Function.update_of_ne hjs]
            exact hw j (Finset.mem_sdiff.mpr ⟨hjS, by simp [hjs, hjT]⟩)
        have heval := congrArg (eval (w s)) hpoly
        rw [← hPF, ← hPG, Function.update_eq_self] at heval; exact heval
  intro w; exact hind S (Finset.Subset.refl S) w (by simp)

private lemma poly_in_coord_prod_affine (M : Finset (FundDom q))
    (c₀ c₁ : FundDom q → ℂ) :
    ∃ P : Polynomial ℂ, ∀ u : ℂ, (∏ m ∈ M, (c₀ m + c₁ m * u)) = P.eval u := by
  refine ⟨∏ m ∈ M, (C (c₀ m) + C (c₁ m) * X), fun u ↦ ?_⟩
  rw [← coe_evalRingHom, map_prod]; exact Finset.prod_congr rfl fun m _ ↦ by simp

private lemma alpha_update_eq (S : Finset (Fin d)) (w : Fin d → ℂ) {s : Fin d} (hs : s ∈ S)
    (u : ℂ) (m : FundDom q) :
    alpha q S (Function.update w s u) m =
      (∑ j ∈ S.erase s, rho q j (m j : ℕ) * w j) + rho q s (m s : ℕ) * u := by
  simp only [alpha, ← Finset.add_sum_erase S _ hs, Function.update_self, add_comm]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- First-order deformation polynomial `α_m(w₀) + ρ^s_{m_s} X` along coordinate `s`. -/
noncomputable def alphaPoly (q : Fin d → ℕ) (S : Finset (Fin d)) (w₀ : Fin d → ℂ)
    (s : Fin d) (m : FundDom q) : Polynomial ℂ :=
  C (alpha q S w₀ m) + C (rho q s (m s : ℕ)) * X

lemma eval_alphaPoly (S : Finset (Fin d)) (w₀ : Fin d → ℂ) {s : Fin d} (hs : s ∈ S)
    (u : ℂ) (m : FundDom q) :
    (alphaPoly q S w₀ s m).eval u = alpha q S (Function.update w₀ s (w₀ s + u)) m := by
  simp only [alphaPoly, eval_add, eval_C, eval_mul, eval_X, alpha_update_eq S w₀ hs]
  have h0 : alpha q S w₀ m =
      (∑ j ∈ S.erase s, rho q j (m j : ℕ) * w₀ j) + rho q s (m s : ℕ) * w₀ s := by
    simp only [alpha, ← Finset.add_sum_erase S _ hs, add_comm]
  rw [h0]; ring

private lemma prod_alphaPoly_inter_eq (S : Finset (Fin d)) (w₀ : Fin d → ℂ) (s : Fin d)
    (M : Finset (FundDom q)) :
    (∏ m ∈ M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0),
        alphaPoly q S w₀ s m) =
      C (∏ m ∈ M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0),
          rho q s (m s : ℕ)) *
        X ^ (M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)).card := by
  let Z := Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)
  have hterm : ∀ m ∈ M ∩ Z, alphaPoly q S w₀ s m = C (rho q s (m s : ℕ)) * X := fun m hm ↦ by
    have hm0 : alpha q S w₀ m = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
    simp [alphaPoly, hm0]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]

lemma coeff_prod_alphaPoly_eq_zero_of_lt (S : Finset (Fin d)) (w₀ : Fin d → ℂ) (s : Fin d)
    (M : Finset (FundDom q)) {r : ℕ}
    (hr : r < (M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)).card) :
    (∏ m ∈ M, alphaPoly q S w₀ s m).coeff r = 0 := by
  let Z := Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)
  rw [← Finset.prod_inter_mul_prod_sdiff M Z, prod_alphaPoly_inter_eq, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul']
  simp [Nat.not_le.mpr hr]

lemma coeff_prod_alphaPoly_eq (S : Finset (Fin d)) (w₀ : Fin d → ℂ) (s : Fin d)
    (M : Finset (FundDom q)) :
    (∏ m ∈ M, alphaPoly q S w₀ s m).coeff
        (M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)).card =
      (∏ m ∈ M ∩ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0),
          rho q s (m s : ℕ)) *
        (∏ m ∈ M \ Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0),
          alpha q S w₀ m) := by
  let Z := Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)
  rw [← Finset.prod_inter_mul_prod_sdiff M Z, prod_alphaPoly_inter_eq, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_eval_zero, eval_prod]
  congr 1; exact Finset.prod_congr rfl fun m _ ↦ by simp [alphaPoly]

/-- Theorem `\ref{v-yequlambda1-2}`: if `V` and `Y` are generalized partially Fermi isospectral with
respect to `(S, λ₁, λ₂)` and `#S ≥ 2`, then `[V] - [Y] = λ₁ - λ₂`. -/
theorem shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V Y : (Fin d → ℤ) → ℂ} {S : Finset (Fin d)} (hS2 : 2 ≤ S.card)
    {lam1 lam2 : ℂ} (hiso : IsGenPartialFermiIsospectral hq V Y S lam1 lam2) :
    latticeAvg q V - latticeAvg q Y = lam1 - lam2 := by
  obtain ⟨zStar, _, hdet⟩ := scaledPolyMat_det_eq_of_isGenPartialFermiIsospectral hiso
  have hcoeff_ne : ∀ w : Fin d → ℂ, (∀ j ∈ S, w j ≠ 0) →
      (∑ n : FundDom q,
        (∏ m ∈ Finset.univ.erase n, alpha q S w m) * diagConst q V S zStar lam1 n) =
      (∑ n : FundDom q,
        (∏ m ∈ Finset.univ.erase n, alpha q S w m) * diagConst q Y S zStar lam2 n) := by
    intro w hw
    rw [← coeff_two_mul_card_sub_one_scaledPolyMat_det hq V S zStar w lam1,
      ← coeff_two_mul_card_sub_one_scaledPolyMat_det hq Y S zStar w lam2, hdet w hw]
  have hpoly_coord : ∀ (W : (Fin d → ℤ) → ℂ) (lam : ℂ) (w : Fin d → ℂ) (s : Fin d),
      ∃ P : Polynomial ℂ, ∀ u : ℂ,
        (∑ n : FundDom q,
          (∏ m ∈ Finset.univ.erase n, alpha q S (Function.update w s u) m) *
            diagConst q W S zStar lam n) = P.eval u := by
    intro W lam w s
    by_cases hs : s ∈ S
    · choose Pn hPn using fun n : FundDom q ↦
        poly_in_coord_prod_affine (Finset.univ.erase n)
          (fun m ↦ ∑ j ∈ S.erase s, rho q j (m j : ℕ) * w j) (fun m ↦ rho q s (m s : ℕ))
      refine ⟨∑ n : FundDom q, Pn n * C (diagConst q W S zStar lam n), fun u ↦ ?_⟩
      simp only [eval_sum_eq, eval_mul, eval_C]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← hPn n u]; congr 1; exact Finset.prod_congr rfl fun m _ ↦ alpha_update_eq S w hs u m
    · refine ⟨C (∑ n : FundDom q,
          (∏ m ∈ Finset.univ.erase n, alpha q S w m) * diagConst q W S zStar lam n), fun u ↦ ?_⟩
      simp only [eval_C]; refine Finset.sum_congr rfl fun n _ ↦ congrArg (· * _) <|
        Finset.prod_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ by
          have hjs : j ≠ s := fun h ↦ hs (h ▸ hj); simp [hjs]
  have hcoeff_all :=
    poly_eq_on_all_w_of_forall_ne_zero S _ _ (hpoly_coord V lam1) (hpoly_coord Y lam2) hcoeff_ne
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le one_lt_two hS2)
  let w₀ : Fin d → ℂ := fun j ↦ if j = s then 1 else if j = t then -1 else 0
  have halpha_w₀ : ∀ m : FundDom q,
      alpha q S w₀ m = rho q s (m s : ℕ) - rho q t (m t : ℕ) := by
    intro m; simp only [alpha, w₀, mul_ite, mul_one, mul_neg, mul_zero]
    rw [← Finset.add_sum_erase S _ hs, ← Finset.add_sum_erase (S.erase s) _
      (Finset.mem_erase.mpr ⟨hst.symm, ht⟩)]
    simp only [↓reduceIte, hst.symm]
    have hrest : (∑ j ∈ (S.erase s).erase t,
        if j = s then rho q j (m j : ℕ) else if j = t then -rho q j (m j : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
        have hjs : j ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hjs, hjt]
    rw [hrest]; ring
  have halpha_eq_zero : ∀ m : FundDom q,
      alpha q S w₀ m = 0 ↔ (m s : ℕ) = 0 ∧ (m t : ℕ) = 0 := by
    intro m; rw [halpha_w₀, sub_eq_zero]
    refine ⟨fun heq ↦ ?_, fun ⟨hms, hmt⟩ ↦ by simp [hms, hmt]⟩
    have h1 : rho q s (m s : ℕ) = 1 := rootsOfUnity.eq_one_of_pow_eq_one_of_coprime
      (rho_pow_eq_one q s _) (by rw [heq]; exact rho_pow_eq_one q t _) (hq_cop hst)
    exact ⟨(rho_nat_eq_one_iff (m s)).mp h1, (rho_nat_eq_one_iff (m t)).mp (heq.symm.trans h1)⟩
  let Z := Finset.univ.filter (fun m : FundDom q ↦ alpha q S w₀ m = 0)
  have hK1 : 1 ≤ Z.card :=
    Finset.Nonempty.card_pos ⟨zeroFundDom hq, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (halpha_eq_zero _).mpr (by simp)⟩⟩
  have hpoly_u :
      (∑ n : FundDom q,
        (∏ m ∈ Finset.univ.erase n, alphaPoly q S w₀ s m) * C (diagConst q V S zStar lam1 n)) =
      (∑ n : FundDom q,
        (∏ m ∈ Finset.univ.erase n, alphaPoly q S w₀ s m) * C (diagConst q Y S zStar lam2 n)) :=
    eq_of_infinite_exp_real_eval_eq _ _ fun r ↦ by
      simp only [eval_sum_eq, eval_mul, eval_prod, eval_alphaPoly S w₀ hs, eval_C]
      exact hcoeff_all (Function.update w₀ s (w₀ s + ((Real.exp r : ℝ) : ℂ)))
  have hcoeff_u := congrArg (fun P : Polynomial ℂ ↦ P.coeff (Z.card - 1)) hpoly_u
  simp only [coeff_sum_eq, coeff_mul_C] at hcoeff_u
  have hterm_coeff : ∀ (W : (Fin d → ℤ) → ℂ) (lam : ℂ) (n : FundDom q),
      (∏ m ∈ Finset.univ.erase n, alphaPoly q S w₀ s m).coeff (Z.card - 1) *
          diagConst q W S zStar lam n =
        if n ∈ Z then
          (∏ m ∈ Finset.univ \ Z, alpha q S w₀ m) * diagConst q W S zStar lam n
        else 0 := by
    intro W lam n; split_ifs with hnZ
    · have hinter : Finset.univ.erase n ∩ Z = Z.erase n := by ext m; simp
      have hsdiff : Finset.univ.erase n \ Z = Finset.univ \ Z := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun (hmn : m = n) ↦ h (hmn ▸ hnZ), h⟩⟩
      have hcard : (Finset.univ.erase n ∩ Z).card = Z.card - 1 := by
        rw [hinter, Finset.card_erase_of_mem hnZ]
      rw [← hcard, coeff_prod_alphaPoly_eq S w₀ s (Finset.univ.erase n), hinter, hsdiff]
      have hrho1 : (∏ m ∈ Z.erase n, rho q s (m s : ℕ)) = 1 :=
        Finset.prod_eq_one fun m hm ↦ by
          have hms : (m s : ℕ) = 0 :=
            ((halpha_eq_zero m).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2).1
          simp [hms]
      rw [hrho1, one_mul, mul_comm]
    · have hinter : Finset.univ.erase n ∩ Z = Z := by
        ext m; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun (hmn : m = n) ↦ hnZ (hmn ▸ h), h⟩⟩
      rw [coeff_prod_alphaPoly_eq_zero_of_lt S w₀ s (Finset.univ.erase n) (by rw [hinter]; omega),
        zero_mul]
  simp_rw [hterm_coeff, ← Finset.sum_filter] at hcoeff_u
  have hfilt : Finset.univ.filter (fun n : FundDom q ↦ n ∈ Z) = Z := by ext n; simp
  rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum] at hcoeff_u
  have hC0 : (∏ m ∈ Finset.univ \ Z, alpha q S w₀ m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
  have hsum_eq := mul_left_cancel₀ hC0 hcoeff_u
  simp only [diagConst, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_eq
  have hK0 : (Z.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK1)
  have havg : latticeAvg q V - lam1 = latticeAvg q Y - lam2 :=
    mul_left_cancel₀ hK0 (add_right_cancel hsum_eq)
  linear_combination havg

/-- Corollary of Theorem `\ref{v-yequlambda1-2}`: if `V` and `Y` are partially Fermi isospectral
with respect to `(S, λ)` and `#S ≥ 2`, then `[V] = [Y]`. -/
theorem latticeAvg_eq_of_isPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V Y : (Fin d → ℤ) → ℂ} {S : Finset (Fin d)} (hS2 : 2 ≤ S.card)
    {lam : ℂ} (hiso : IsPartialFermiIsospectral hq V Y S lam) :
    latticeAvg q V = latticeAvg q Y := by
  rw [isPartialFermiIsospectral_def] at hiso
  have h := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop hS2 hiso
  linear_combination h

private lemma swap_mem_filter_moveSet_card_two {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    (Finset.univ.filter (fun n : α ↦ Equiv.swap a b n ≠ n)).card = 2 := by
  have heq : Finset.univ.filter (fun n : α ↦ Equiv.swap a b n ≠ n) = {a, b} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hna : n = a
    · subst hna; simp [Equiv.swap_apply_left, hab, Ne.symm hab]
    · by_cases hnb : n = b
      · subst hnb; simp [Equiv.swap_apply_right, hab, Ne.symm hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hna hnb, hna, hnb]
  rw [heq, Finset.card_pair hab]

private lemma eq_swap_of_moveSet_card_two {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h2 : (Finset.univ.filter (fun n : α ↦ σ n ≠ n)).card = 2) :
    ∃ a b : α, a ≠ b ∧ σ = Equiv.swap a b := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h2
  refine ⟨a, b, hab, Equiv.ext fun x ↦ ?_⟩
  have ha_mem : a ∈ Finset.univ.filter (fun n : α ↦ σ n ≠ n) := by rw [hset]; simp
  have hb_mem : b ∈ Finset.univ.filter (fun n : α ↦ σ n ≠ n) := by rw [hset]; simp
  have ha_mv : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
  have hb_mv : σ b ≠ b := (Finset.mem_filter.mp hb_mem).2
  have hσa : σ a = b := by
    have hmem : σ a ∈ ({a, b} : Finset α) := by
      rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun h ↦ ha_mv (σ.injective h)⟩
    exact (Finset.mem_insert.mp hmem).resolve_left ha_mv |> Finset.mem_singleton.mp
  have hσb : σ b = a := by
    have hmem : σ b ∈ ({a, b} : Finset α) := by
      rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun h ↦ hb_mv (σ.injective h)⟩
    exact (Finset.mem_insert.mp hmem).resolve_right (by simpa using hb_mv)
  by_cases hxa : x = a
  · subst hxa; simp [hσa, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst hxb; simp [hσb, Equiv.swap_apply_right]
    · have hx_fix : σ x = x := by
        by_contra hmv
        have : x ∈ ({a, b} : Finset α) := by
          rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hmv⟩
        simp [hxa, hxb] at this
      rw [hx_fix, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma coeff_two_mul_card_sub_two_swap_prod
    (V : (Fin d → ℤ) → ℂ) (S : Finset (Fin d)) (zStar w : Fin d → ℂ) (lam : ℂ)
    {n n' : FundDom q} (hnn' : n ≠ n') :
    (∏ m : FundDom q, scaledPolyMat q V S zStar w lam m (Equiv.swap n n' m)).coeff
        (2 * totalPeriod q - 2) =
      (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
        (dftCoeff q V (fundDomToInt n - fundDomToInt n') *
          dftCoeff q V (fundDomToInt n' - fundDomToInt n)) := by
  let P := scaledPolyMat q V S zStar w lam
  have hn'_mem : n' ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnn'.symm, Finset.mem_univ n'⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase (Finset.univ.erase n) _ hn'_mem]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hrest : (∏ m ∈ (Finset.univ.erase n).erase n', P m (Equiv.swap n n' m)) =
      ∏ m ∈ (Finset.univ.erase n).erase n',
        quadPoly (alpha q S w) (diagConst q V S zStar lam) (beta q S w) m :=
    Finset.prod_congr rfl fun m hm ↦ by
      have hmn' : m ≠ n' := (Finset.mem_erase.mp hm).1
      have hmn : m ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [P, scaledPolyMat, quadPoly, Equiv.swap_apply_of_ne_of_ne hmn hmn']
  have hpair : P n n' * P n' n =
      C (dftCoeff q V (fundDomToInt n - fundDomToInt n') *
        dftCoeff q V (fundDomToInt n' - fundDomToInt n)) * X ^ 2 := by
    simp only [P, scaledPolyMat, Matrix.of_apply, hnn', hnn'.symm, ↓reduceIte, map_mul]; ring
  have hcard : ((Finset.univ.erase n).erase n').card = totalPeriod q - 2 := by
    rw [Finset.card_erase_of_mem hn'_mem, Finset.card_erase_of_mem (Finset.mem_univ n),
      Finset.card_univ, card_fundDom]; omega
  have hQ2 : 2 ≤ totalPeriod q := by
    have h1 := Finset.card_le_card (Finset.subset_univ ({n, n'} : Finset (FundDom q)))
    rwa [Finset.card_pair hnn', Finset.card_univ, card_fundDom] at h1
  rw [← mul_assoc, hpair, hrest, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  have hsub : 2 * totalPeriod q - 2 - 2 = 2 * ((Finset.univ.erase n).erase n').card := by omega
  rw [ite_eq_left_iff.mpr (by omega), hsub, coeff_two_mul_card_prod_quadPoly]; ring

private lemma coeff_two_mul_card_sub_two_diff_scaledPolyMat_det
    (hQ2 : 2 ≤ totalPeriod q) (V Y : (Fin d → ℤ) → ℂ) (S : Finset (Fin d))
    (zStar w : Fin d → ℂ) {lam1 lam2 : ℂ}
    (havg : latticeAvg q V - lam1 = latticeAvg q Y - lam2) :
    (scaledPolyMat q V S zStar w lam1).det.coeff (2 * totalPeriod q - 2) -
      (scaledPolyMat q Y S zStar w lam2).det.coeff (2 * totalPeriod q - 2) =
    -(1 / 2 : ℂ) *
      ((∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
            (dftCoeff q V (fundDomToInt n - fundDomToInt n') *
              dftCoeff q V (fundDomToInt n' - fundDomToInt n))) -
       (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
            (dftCoeff q Y (fundDomToInt n - fundDomToInt n') *
              dftCoeff q Y (fundDomToInt n' - fundDomToInt n)))) := by
  have hdiagConst : diagConst q V S zStar lam1 = diagConst q Y S zStar lam2 := by
    ext n; simp [diagConst, havg]
  let moveCard (σ : Equiv.Perm (FundDom q)) : ℕ :=
    (Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n)).card
  have hcoeff_single : ∀ (W : (Fin d → ℤ) → ℂ) (lam : ℂ),
      (scaledPolyMat q W S zStar w lam).det.coeff (2 * totalPeriod q - 2) =
        (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n n).coeff (2 * totalPeriod q - 2) -
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
            (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff
              (2 * totalPeriod q - 2) := by
    intro W lam; rw [det_coeff_eq_sum_perm_col]
    have hsplit : ∀ σ : Equiv.Perm (FundDom q),
        (Equiv.Perm.sign σ •
            (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff
              (2 * totalPeriod q - 2)) =
          (if σ = 1 then
            (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n n).coeff (2 * totalPeriod q - 2)
          else 0) -
          (if moveCard σ = 2 then
            (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff
              (2 * totalPeriod q - 2)
          else 0) := by
      intro σ; rw [Units.smul_def, zsmul_eq_mul]
      by_cases h1 : σ = 1
      · subst h1; have hm0 : moveCard 1 ≠ 2 := by simp [moveCard]
        simp [hm0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_sub]
        by_cases h2 : moveCard σ = 2
        · obtain ⟨a, b, hab, rfl⟩ := eq_swap_of_moveSet_card_two h2
          simp [h2, Equiv.Perm.sign_swap hab]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), neg_zero]
          have hge3 : 3 ≤ moveCard σ := by
            have hne0 : moveCard σ ≠ 0 := fun h0 ↦ h1 (Equiv.ext fun n ↦ by
              by_contra hmv
              have : n ∈ Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩
              rw [Finset.card_eq_zero.mp h0] at this; simp at this)
            have hne1' : moveCard σ ≠ 1 := fun h1c ↦ by
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1c
              have ha_in : a ∈ Finset.univ.filter (fun n : FundDom q ↦ σ n ≠ n) := by
                rw [ha]; simp
              have ha_mv : σ a ≠ a := (Finset.mem_filter.mp ha_in).2
              have hσa_in : σ a ∈ ({a} : Finset (FundDom q)) := by
                rw [← ha, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, fun h ↦ ha_mv (σ.injective h)⟩
              exact ha_mv (Finset.mem_singleton.mp hσa_in)
            omega
          have hfix_sum :
              (Finset.univ.filter (fun n : FundDom q ↦ σ n = n)).card + moveCard σ =
                totalPeriod q := by
            rw [← card_fundDom, ← Finset.card_univ]
            exact Finset.card_filter_add_card_filter_not (fun n : FundDom q ↦ σ n = n)
          have hdeg := perm_prod_natDegree_le W S zStar w lam σ
          dsimp [moveCard] at hfix_sum hge3
          simp only [ne_eq] at hfix_sum hge3 hdeg
          rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_filter]
  have hdiag_eq :
      (∏ n : FundDom q, scaledPolyMat q V S zStar w lam1 n n).coeff (2 * totalPeriod q - 2) =
      (∏ n : FundDom q, scaledPolyMat q Y S zStar w lam2 n n).coeff (2 * totalPeriod q - 2) := by
    congr 2; ext n; simp [scaledPolyMat, hdiagConst]
  have hswap_sum : ∀ (W : (Fin d → ℤ) → ℂ) (lam : ℂ),
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
        (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff
          (2 * totalPeriod q - 2)) =
      (1 / 2 : ℂ) *
        ∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
            (dftCoeff q W (fundDomToInt n - fundDomToInt n') *
              dftCoeff q W (fundDomToInt n' - fundDomToInt n)) := by
    intro W lam
    let f : Equiv.Perm (FundDom q) → ℂ := fun σ ↦
      (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff (2 * totalPeriod q - 2)
    have hfib : ∑ p ∈ (Finset.univ : Finset (FundDom q)).offDiag, f (Equiv.swap p.1 p.2) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
          ∑ _p ∈ ((Finset.univ : Finset (FundDom q)).offDiag).filter
            (fun p ↦ Equiv.swap p.1 p.2 = σ), f σ := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun p : FundDom q × FundDom q ↦ Equiv.swap p.1 p.2)
        (t := Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2))]
      · exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun p hp ↦ by
          rw [(Finset.mem_filter.mp hp).2]
      · intro p hp; exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, swap_mem_filter_moveSet_card_two (Finset.mem_offDiag.mp hp).2.2⟩
    have hfib2 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
        (((Finset.univ : Finset (FundDom q)).offDiag).filter
          (fun p ↦ Equiv.swap p.1 p.2 = σ)).card = 2 := by
      intro σ hσ
      obtain ⟨a, b, hab, rfl⟩ := eq_swap_of_moveSet_card_two (Finset.mem_filter.mp hσ).2
      have hset : ((Finset.univ : Finset (FundDom q)).offDiag).filter
          (fun p ↦ Equiv.swap p.1 p.2 = Equiv.swap a b) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hxy, hsw⟩ ↦ ?_,
          by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            [exact ⟨hab, rfl⟩; exact ⟨hab.symm, Equiv.swap_comm _ _⟩]⟩
        have hx_mv : Equiv.swap a b x ≠ x := by rw [← hsw, Equiv.swap_apply_left]; exact hxy.symm
        have hx_ab : x = a ∨ x = b := by
          by_contra hnot; push Not at hnot
          exact hx_mv (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
        rcases hx_ab with rfl | rfl
        · exact Or.inl ⟨rfl, by simpa [Equiv.swap_apply_left] using congrArg (fun e ↦ e x) hsw⟩
        · exact Or.inr ⟨rfl, by simpa [Equiv.swap_apply_right] using congrArg (fun e ↦ e x) hsw⟩
      rw [hset, Finset.card_pair (by simp [hab])]
    have hfib' : ∑ p ∈ (Finset.univ : Finset (FundDom q)).offDiag, f (Equiv.swap p.1 p.2) =
        (2 : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
          f σ := by
      rw [hfib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ ↦ by
        rw [Finset.sum_const, hfib2 σ hσ, nsmul_eq_mul, Nat.cast_ofNat]
    have hoff_eq : (Finset.univ : Finset (FundDom q)).offDiag =
        Finset.univ.biUnion (fun n ↦ (Finset.univ.erase n).image (fun n' ↦ (n, n'))) := by
      ext ⟨n, n'⟩; simp [ne_comm]
    have hoff : ∑ p ∈ (Finset.univ : Finset (FundDom q)).offDiag, f (Equiv.swap p.1 p.2) =
        ∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
            (dftCoeff q W (fundDomToInt n - fundDomToInt n') *
              dftCoeff q W (fundDomToInt n' - fundDomToInt n)) := by
      rw [hoff_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
        exact Finset.sum_congr rfl fun n' hn' ↦
          coeff_two_mul_card_sub_two_swap_prod W S zStar w lam (Finset.mem_erase.mp hn').1.symm
      · intro x _ y _ hxy; simp only [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨b, _, hb⟩
        exact hxy (Prod.mk.inj hb).1.symm
    have hhalf : (1 / 2 : ℂ) * ((2 : ℂ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2), f σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2), f σ := by
      ring
    calc
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2),
          (∏ n : FundDom q, scaledPolyMat q W S zStar w lam n (σ n)).coeff
            (2 * totalPeriod q - 2)) =
        (1 / 2 : ℂ) * ((2 : ℂ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (FundDom q) ↦ moveCard σ = 2), f σ) :=
        hhalf.symm
      _ = (1 / 2 : ℂ) * ∑ p ∈ (Finset.univ : Finset (FundDom q)).offDiag,
            f (Equiv.swap p.1 p.2) := by rw [hfib']
      _ = _ := by rw [hoff]
  rw [hcoeff_single V lam1, hcoeff_single Y lam2, hdiag_eq, hswap_sum V lam1, hswap_sum Y lam2]
  ring

/-- Translation bijection `n ↦ (n + l) mod q` on `FundDom q`. -/
def shiftFundDomEquiv (hq : ∀ j, 0 < q j) (l : FundDom q) : FundDom q ≃ FundDom q where
  toFun n := intToFundDom hq (fundDomToInt n + fundDomToInt l)
  invFun n' := intToFundDom hq (fundDomToInt n' - fundDomToInt l)
  left_inv n := by
    ext j; simp only [intToFundDom_apply, Pi.add_apply, Pi.sub_apply, fundDomToInt_apply]
    rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast,
      Int.natCast_emod, Int.natCast_add]
    have hdiff : (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) % (q j : ℤ) - ((l j : ℕ) : ℤ) =
        ((n j : ℕ) : ℤ) + (-((((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) / (q j : ℤ))) * (q j : ℤ) := by
      linarith [Int.emod_add_mul_ediv (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) (q j : ℤ)]
    rw [hdiff, Int.add_mul_emod_self_right]
    have hlt : ((n j : ℕ) : ℤ) % (q j : ℤ) = ((n j : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt (n j).isLt
    rw [hlt, Int.toNat_natCast]
  right_inv n' := by
    ext j; simp only [intToFundDom_apply, Pi.add_apply, Pi.sub_apply, fundDomToInt_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hq j).ne')),
      Int.emod_add_emod, sub_add_cancel]
    have hlt : ((n' j : ℕ) : ℤ) % (q j : ℤ) = ((n' j : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt (n' j).isLt
    rw [hlt, Int.toNat_natCast]

lemma shiftFundDomEquiv_apply_val (hq : ∀ j, 0 < q j) (l n : FundDom q) (j : Fin d) :
    (shiftFundDomEquiv hq l n j : ℕ) = ((n j : ℕ) + (l j : ℕ)) % q j := by
  simp only [shiftFundDomEquiv, Equiv.coe_fn_mk, intToFundDom_apply, Pi.add_apply,
    fundDomToInt_apply]
  rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]

lemma shiftFundDomEquiv_eq_self_iff (hq : ∀ j, 0 < q j) (l n : FundDom q) :
    shiftFundDomEquiv hq l n = n ↔ l = zeroFundDom hq := by
  refine ⟨fun h ↦ funext fun j ↦ Fin.ext ?_, ?_⟩
  · have hj := congrArg (fun m : FundDom q ↦ (m j : ℕ)) h
    rw [shiftFundDomEquiv_apply_val] at hj
    have hlt1 := (n j).isLt; have hlt2 := (l j).isLt; simp only [zeroFundDom_apply]
    by_cases hsum : (n j : ℕ) + (l j : ℕ) < q j
    · rw [Nat.mod_eq_of_lt hsum] at hj; omega
    · have hsub : (n j : ℕ) + (l j : ℕ) - q j < q j := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hj; omega
  · rintro rfl; ext j; rw [shiftFundDomEquiv_apply_val, zeroFundDom_apply, add_zero,
      Nat.mod_eq_of_lt (n j).isLt]

lemma shiftFundDomEquiv_coord_eq_iff (hq : ∀ j, 0 < q j) (l n : FundDom q) (j : Fin d) :
    (shiftFundDomEquiv hq l n j : ℕ) = (n j : ℕ) ↔ (l j : ℕ) = 0 := by
  rw [shiftFundDomEquiv_apply_val]; have hlt1 := (n j).isLt; have hlt2 := (l j).isLt
  refine ⟨fun hj ↦ ?_, fun hl0 ↦ by rw [hl0, add_zero, Nat.mod_eq_of_lt hlt1]⟩
  by_cases hsum : (n j : ℕ) + (l j : ℕ) < q j
  · rw [Nat.mod_eq_of_lt hsum] at hj; omega
  · have hsub : (n j : ℕ) + (l j : ℕ) - q j < q j := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hj; omega

lemma dftCoeff_sub_const_eq_of_ne_zero (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) (lam : ℂ) {l : FundDom q} (hl : l ≠ zeroFundDom hq) :
    dftCoeff q (fun m ↦ V m - lam) (fundDomToInt l) = dftCoeff q V (fundDomToInt l) := by
  rw [dftCoeff_sub, dftCoeff_const_fundDom hq, ite_eq_right_iff.mpr (fun h ↦ absurd h hl),
    sub_zero]

private lemma normSq_dftCoeff_sub_neg_fundDom (hq : ∀ j, 0 < q j)
    (V₀ : (Fin d → ℤ) → ℝ) (lam : ℂ) (l : FundDom q) :
    Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam) (-fundDomToInt l)) =
      Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam) (fundDomToInt l)) := by
  by_cases hl : l = zeroFundDom hq
  · subst hl; simp
  · have hl_neg : dftCoeff q (fun _ : Fin d → ℤ ↦ lam) (-fundDomToInt l) = 0 := by
      rw [dftCoeff_const hq, ite_eq_right_iff.mpr (fun hall ↦ False.elim (hl (funext fun j ↦
        Fin.ext (by
          have hdvd : (q j : ℤ) ∣ ((l j : ℕ) : ℤ) := dvd_neg.mp (by simpa using hall j)
          simpa using Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hdvd) (l j).isLt))))]
    rw [dftCoeff_sub, hl_neg, sub_zero, dftCoeff_real_conj,
      dftCoeff_sub_const_eq_of_ne_zero hq _ lam hl, Complex.star_def, Complex.normSq_conj]

/-- Equality of zero-frequency shifted Fourier norms `‖V̂₁(0)‖² = ‖Ŷ₁(0)‖²` from
generalized partial Fermi isospectrality on `S` with `#S ≥ 2`. -/
theorem shifted_dftCoeff_zero_normSq_eq
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V₀ Y₀ : (Fin d → ℤ) → ℝ} {S : Finset (Fin d)} (hS2 : 2 ≤ S.card) {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2) :
    Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) 0) =
      Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) 0) := by
  have havg := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop hS2 hiso
  simp only [dftCoeff_zero, latticeAvg_sub, latticeAvg_const hq]; congr 1; linear_combination havg

/-- Lemma (line 330, eq. `\eqref{sumv2y2}`), polynomial form: if `V₀, Y₀` are real `Γ`-periodic
potentials that are generalized partially Fermi isospectral with respect to `(S, λ₁, λ₂)` and
`#S ≥ 2`, then for all `w : Fin d → ℂ`, the quadratic Fourier sums agree. -/
theorem fourier_sq_poly_eq_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V₀ Y₀ : (Fin d → ℤ) → ℝ}
    {S : Finset (Fin d)} (hS2 : 2 ≤ S.card) {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2)
    (w : Fin d → ℂ) :
    (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
        (∏ m ∈ (Finset.univ.erase n).erase (intToFundDom hq (fundDomToInt n + fundDomToInt l)),
          ∑ j ∈ S, rho q j (m j : ℕ) * w j)) =
    (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
        (∏ m ∈ (Finset.univ.erase n).erase (intToFundDom hq (fundDomToInt n + fundDomToInt l)),
          ∑ j ∈ S, rho q j (m j : ℕ) * w j)) := by
  have havg := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop hS2 hiso
  have h0_eq := shifted_dftCoeff_zero_normSq_eq hq hq_cop hS2 hiso
  by_cases hQ1 : totalPeriod q = 1
  · have hsub : Subsingleton (FundDom q) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [card_fundDom, hQ1])
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hl0 : l = zeroFundDom hq := Subsingleton.elim _ _; subst hl0
    simp only [dftCoeff_zero] at h0_eq; simp [h0_eq]
  · have hQ2 : 2 ≤ totalPeriod q := by have hpos := totalPeriod_pos hq; omega
    obtain ⟨zStar, _, hdet⟩ := scaledPolyMat_det_eq_of_isGenPartialFermiIsospectral hiso
    have hdiff_ne : ∀ w' : Fin d → ℂ, (∀ j ∈ S, w' j ≠ 0) →
        (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w' m) *
            (dftCoeff q (fun m ↦ (V₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
              dftCoeff q (fun m ↦ (V₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n))) =
        (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w' m) *
            (dftCoeff q (fun m ↦ (Y₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
              dftCoeff q (fun m ↦ (Y₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n))) := by
      intro w' hw'
      have hsub := coeff_two_mul_card_sub_two_diff_scaledPolyMat_det (lam1 := lam1) (lam2 := lam2)
        hQ2 (fun m ↦ (V₀ m : ℂ)) (fun m ↦ (Y₀ m : ℂ)) S zStar w' (by linear_combination havg)
      rw [hdet w' hw', sub_self] at hsub
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub.symm).resolve_left (by norm_num))
    have hpoly_coord : ∀ (W₀ : (Fin d → ℤ) → ℝ) (w' : Fin d → ℂ) (s : Fin d),
        ∃ P : Polynomial ℂ, ∀ u : ℂ,
          (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
            (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S (Function.update w' s u) m) *
              (dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
                dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n))) =
            P.eval u := by
      intro W₀ w' s
      by_cases hs : s ∈ S
      · choose Pn hPn using fun (p : FundDom q × FundDom q) ↦
          poly_in_coord_prod_affine ((Finset.univ.erase p.1).erase p.2)
            (fun m ↦ ∑ j ∈ S.erase s, rho q j (m j : ℕ) * w' j) (fun m ↦ rho q s (m s : ℕ))
        refine ⟨∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
            Pn (n, n') * C (dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
              dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n)), fun u ↦ ?_⟩
        simp only [eval_sum_eq, eval_mul, eval_C]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
        rw [← hPn (n, n') u]; congr 1
        exact Finset.prod_congr rfl fun m _ ↦ alpha_update_eq S w' hs u m
      · refine ⟨C (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
            (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w' m) *
              (dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
                dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n))),
          fun u ↦ ?_⟩
        simp only [eval_C]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
          congrArg (· * _) <| Finset.prod_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ by
            have hjs : j ≠ s := fun h ↦ hs (h ▸ hj); simp [hjs]
    have hdiff_all :=
      poly_eq_on_all_w_of_forall_ne_zero S _ _ (hpoly_coord V₀) (hpoly_coord Y₀) hdiff_ne w
    have hreindex : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
        (∑ n : FundDom q, ∑ l : FundDom q,
          (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
            (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m)) =
        (∑ n : FundDom q, (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) 0) : ℂ) *
          (∏ m ∈ Finset.univ.erase n, alpha q S w m)) +
        (∑ n : FundDom q, ∑ n' ∈ Finset.univ.erase n,
          (∏ m ∈ (Finset.univ.erase n).erase n', alpha q S w m) *
            (dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n - fundDomToInt n') *
              dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n' - fundDomToInt n))) := by
      intro W₀ lam; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroFundDom hq))]
      congr 1
      · have h0 : shiftFundDomEquiv hq (zeroFundDom hq) n = n :=
          (shiftFundDomEquiv_eq_self_iff hq _ n).mpr rfl
        simp [h0]
      · let e : FundDom q ≃ FundDom q :=
          { toFun := fun l ↦ shiftFundDomEquiv hq l n
            invFun := fun n' ↦ (shiftFundDomEquiv hq n).symm n'
            left_inv := fun l ↦ by
              ext j; simp only [shiftFundDomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                intToFundDom_apply, Pi.add_apply, Pi.sub_apply, fundDomToInt_apply]
              rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast,
                Int.natCast_emod, Int.natCast_add]
              have hdiff : (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) % (q j : ℤ) - ((n j : ℕ) : ℤ) =
                  ((l j : ℕ) : ℤ) +
                    (-((((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) / (q j : ℤ))) * (q j : ℤ) := by
                linarith [Int.emod_add_mul_ediv (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) (q j : ℤ)]
              rw [hdiff, Int.add_mul_emod_self_right]
              have hlt : ((l j : ℕ) : ℤ) % (q j : ℤ) = ((l j : ℕ) : ℤ) := by
                exact_mod_cast Nat.mod_eq_of_lt (l j).isLt
              rw [hlt, Int.toNat_natCast]
            right_inv := fun n' ↦ by
              ext j; simp only [shiftFundDomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                intToFundDom_apply, Pi.add_apply, Pi.sub_apply, fundDomToInt_apply]
              rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hq j).ne')),
                Int.add_emod_emod, add_sub_cancel]
              have hlt : ((n' j : ℕ) : ℤ) % (q j : ℤ) = ((n' j : ℕ) : ℤ) := by
                exact_mod_cast Nat.mod_eq_of_lt (n' j).isLt
              rw [hlt, Int.toNat_natCast] }
        have he0 : e (zeroFundDom hq) = n := (shiftFundDomEquiv_eq_self_iff hq _ n).mpr rfl
        refine Finset.sum_bij (fun l _ ↦ e l)
          (fun l hl ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (e.injective (h.trans he0.symm)),
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun n' hn' ↦ ⟨e.symm n', Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hn').1
            ((e.apply_symm_apply n').symm.trans ((congrArg e h).trans he0)),
            Finset.mem_univ _⟩, e.apply_symm_apply n'⟩)
          fun l hl ↦ ?_
        have hl0 : l ≠ zeroFundDom hq := (Finset.mem_erase.mp hl).1
        have hper : dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (-fundDomToInt l) =
            dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt n - fundDomToInt (e l)) := by
          rw [← isLatticePeriodic_mod (dftCoeff_periodic q _) (-fundDomToInt l),
            ← isLatticePeriodic_mod (dftCoeff_periodic q _) (fundDomToInt n - fundDomToInt (e l))]
          congr 1; ext j
          simp only [Pi.neg_apply, Pi.sub_apply, fundDomToInt_apply, e, shiftFundDomEquiv,
            Equiv.coe_fn_mk, intToFundDom_apply, Pi.add_apply]
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hq j).ne'))]
          have hdiff : ((n j : ℕ) : ℤ) - (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) % (q j : ℤ) =
              -((l j : ℕ) : ℤ) +
                ((((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) / (q j : ℤ)) * (q j : ℤ) := by
            linarith [Int.emod_add_mul_ediv (((n j : ℕ) : ℤ) + ((l j : ℕ) : ℤ)) (q j : ℤ)]
          rw [hdiff, Int.add_mul_emod_self_right]
        rw [← normSq_dftCoeff_sub_neg_fundDom hq W₀ lam l, hper, mul_comm]; congr 1
        have hsub_ne : e l ≠ n := fun h ↦ hl0 (e.injective (h.trans he0.symm))
        have hl_sub : intToFundDom hq (fundDomToInt n - fundDomToInt (e l)) ≠ zeroFundDom hq := by
          intro h; have hmod := congrArg fundDomToInt h
          rw [fundDomToInt_intToFundDom, fundDomToInt_zeroFundDom] at hmod
          apply hsub_ne; ext j; have hj := congrFun hmod j
          simp only [Pi.sub_apply, fundDomToInt_apply, Pi.zero_apply] at hj
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hj
          have hlt1 : ((n j : ℕ) : ℤ) < (q j : ℤ) := Int.ofNat_lt.mpr (n j).isLt
          have hlt2 : ((e l j : ℕ) : ℤ) < (q j : ℤ) := Int.ofNat_lt.mpr (e l j).isLt
          have hk0 : k = 0 := by nlinarith
          subst hk0; omega
        have hdft_sub :
            dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt n - fundDomToInt (e l)) =
              dftCoeff q (fun m ↦ (W₀ m : ℂ)) (fundDomToInt n - fundDomToInt (e l)) := by
          rw [← isLatticePeriodic_mod (dftCoeff_periodic q _) (fundDomToInt n - fundDomToInt (e l)),
            ← fundDomToInt_intToFundDom hq, dftCoeff_sub_const_eq_of_ne_zero hq _ lam hl_sub,
            fundDomToInt_intToFundDom, isLatticePeriodic_mod (dftCoeff_periodic q _)]
        rw [hdft_sub,
          show fundDomToInt (e l) - fundDomToInt n = -(fundDomToInt n - fundDomToInt (e l)) by ring,
          dftCoeff_real_conj]; rw [Complex.star_def, Complex.mul_conj]
    change (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m)) =
      (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m))
    rw [hreindex V₀ lam1, hreindex Y₀ lam2, hdiff_all]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [h0_eq]

/-- Lemma (line 330, eq. `\eqref{sumv2y2}`), rational form: whenever `∑_{j ∈ S} ρ^j_{n_j} w_j ≠ 0`
for every `n ∈ W`, the rational Fourier-square identity `\eqref{sumv2y2}` holds. -/
theorem fourier_sq_rat_eq_of_isGenPartialFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {V₀ Y₀ : (Fin d → ℤ) → ℝ}
    {S : Finset (Fin d)} (hS2 : 2 ≤ S.card) {lam1 lam2 : ℂ}
    (hiso : IsGenPartialFermiIsospectral hq (fun n ↦ (V₀ n : ℂ)) (fun n ↦ (Y₀ n : ℂ)) S lam1 lam2)
    {w : Fin d → ℂ} (hw : ∀ n : FundDom q, (∑ j ∈ S, rho q j (n j : ℕ) * w j) ≠ 0) :
    (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) /
        ((∑ j ∈ S, rho q j (n j : ℕ) * w j) *
          (∑ j ∈ S, rho q j ((intToFundDom hq (fundDomToInt n + fundDomToInt l) j : ℕ)) * w j))) =
    (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) /
        ((∑ j ∈ S, rho q j (n j : ℕ) * w j) *
          (∑ j ∈ S,
            rho q j ((intToFundDom hq (fundDomToInt n + fundDomToInt l) j : ℕ)) * w j))) := by
  have hpoly := fourier_sq_poly_eq_of_isGenPartialFermiIsospectral hq hq_cop hS2 hiso w
  have h0_eq := shifted_dftCoeff_zero_normSq_eq hq hq_cop hS2 hiso
  let H : ℂ := ∏ m : FundDom q, alpha q S w m
  have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hw m
  have hsplit_poly : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
      (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m)) =
      (∑ n : FundDom q, (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) 0) : ℂ) *
        (∏ m ∈ Finset.univ.erase n, alpha q S w m)) +
      H * (∑ n : FundDom q, ∑ l ∈ Finset.univ.erase (zeroFundDom hq),
        (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) /
          (alpha q S w n * alpha q S w (shiftFundDomEquiv hq l n))) := by
    intro W₀ lam; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroFundDom hq)), Finset.mul_sum]
    congr 1
    · have h0 : shiftFundDomEquiv hq (zeroFundDom hq) n = n :=
        (shiftFundDomEquiv_eq_self_iff hq _ n).mpr rfl
      simp [h0]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hnn' : shiftFundDomEquiv hq l n ≠ n :=
        fun h ↦ (Finset.mem_erase.mp hl).1 ((shiftFundDomEquiv_eq_self_iff hq l n).mp h)
      have hn'_mem : shiftFundDomEquiv hq l n ∈ Finset.univ.erase n :=
        Finset.mem_erase.mpr ⟨hnn', Finset.mem_univ _⟩
      have hH_eq : H = alpha q S w n * (alpha q S w (shiftFundDomEquiv hq l n) *
          ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m) := by
        dsimp [H]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
          ← Finset.mul_prod_erase (Finset.univ.erase n) _ hn'_mem]
      rw [hH_eq, div_eq_mul_inv, mul_inv]
      have ha1 : alpha q S w n ≠ 0 := hw n
      have ha2 : alpha q S w (shiftFundDomEquiv hq l n) ≠ 0 := hw _
      calc
        _ = (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) *
              ((alpha q S w n * (alpha q S w n)⁻¹) *
                (alpha q S w (shiftFundDomEquiv hq l n) *
                  (alpha q S w (shiftFundDomEquiv hq l n))⁻¹)) *
              ∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m := by
            rw [mul_inv_cancel₀ ha1, mul_inv_cancel₀ ha2]; ring
        _ = _ := by ring
  change (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) /
        (alpha q S w n * alpha q S w (shiftFundDomEquiv hq l n))) =
    (∑ n : FundDom q, ∑ l : FundDom q,
      (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) /
        (alpha q S w n * alpha q S w (shiftFundDomEquiv hq l n)))
  have hpoly' :
      (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m)) =
      (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) (fundDomToInt l)) : ℂ) *
          (∏ m ∈ (Finset.univ.erase n).erase (shiftFundDomEquiv hq l n), alpha q S w m)) := hpoly
  rw [hsplit_poly V₀ lam1, hsplit_poly Y₀ lam2] at hpoly'
  have h0_sum :
      (∑ n : FundDom q, (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) 0) : ℂ) *
        (∏ m ∈ Finset.univ.erase n, alpha q S w m)) =
      (∑ n : FundDom q, (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) 0) : ℂ) *
        (∏ m ∈ Finset.univ.erase n, alpha q S w m)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [h0_eq]
  have hnonzero_sum :=
    mul_left_cancel₀ hH0 (add_left_cancel (hpoly'.trans (congrArg (· + _) h0_sum.symm)))
  have hsplit_rat : ∀ (W₀ : (Fin d → ℤ) → ℝ) (lam : ℂ),
      (∑ n : FundDom q, ∑ l : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) /
          (alpha q S w n * alpha q S w (shiftFundDomEquiv hq l n))) =
      (∑ n : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) 0) : ℂ) /
          (alpha q S w n * alpha q S w n)) +
      (∑ n : FundDom q, ∑ l ∈ Finset.univ.erase (zeroFundDom hq),
        (Complex.normSq (dftCoeff q (fun m ↦ (W₀ m : ℂ) - lam) (fundDomToInt l)) : ℂ) /
          (alpha q S w n * alpha q S w (shiftFundDomEquiv hq l n))) := by
    intro W₀ lam; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroFundDom hq))]
    have h0 : shiftFundDomEquiv hq (zeroFundDom hq) n = n :=
      (shiftFundDomEquiv_eq_self_iff hq _ n).mpr rfl
    simp [h0]
  rw [hsplit_rat V₀ lam1, hsplit_rat Y₀ lam2,
    show (∑ n : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (V₀ m : ℂ) - lam1) 0) : ℂ) /
          (alpha q S w n * alpha q S w n)) =
      (∑ n : FundDom q,
        (Complex.normSq (dftCoeff q (fun m ↦ (Y₀ m : ℂ) - lam2) 0) : ℂ) /
          (alpha q S w n * alpha q S w n)) from Finset.sum_congr rfl fun n _ ↦ by rw [h0_eq],
    hnonzero_sum]


end Papers.arxiv_2511_03940
