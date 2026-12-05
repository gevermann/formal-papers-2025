module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuradha Mahasinghe, Kaushika De Silva,
   Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang, "Hermitian Matrix Function Synthesis
   without Block-Encoding", arXiv:2512.18249, https://arxiv.org/abs/2512.18249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.Order.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Generalized Quantum Signal Processing (GQSP) and Complementary Polynomials

This module formalizes the Generalized Quantum Signal Processing (GQSP) normalization condition,
the Fejér–Riesz complementary polynomial existence theorem, and the explicit GQSP unitary
operator (`main.tex`, Section 1 lines 118–122 and Section 2.3
lines 181–198).

## Main definitions

* `Papers.arxiv_2512_18249.IsGQSPPair`: the unit-circle normalization condition
  $|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$ for all $\theta \in \mathbb{R}$.
* `Papers.arxiv_2512_18249.revConjPoly`: the degree-`d` conjugate-reciprocal polynomial
  $P^\#_d(x) = \sum_{k=0}^d \overline{c_k} x^{d - k}$.
* `Papers.arxiv_2512_18249.gqspMatrix`: the explicit $2 \times 2$ block GQSP unitary matrix
  $\begin{pmatrix} P(U) & i Q(U)^\dagger \\ i Q(U) & P(U)^\dagger \end{pmatrix}$ acting on
  `Bool × ι`.
* `Papers.arxiv_2512_18249.literalGQSPState`: the literal state printed at `main.tex:193-195`
  with an extra factor of $1/2$.

## Main results

* `Papers.arxiv_2512_18249.isGQSPPair_iff_Icc`: equivalence of the unit-circle normalization
  on $\mathbb{R}$ and on $[0, 2\pi]$.
* `Papers.arxiv_2512_18249.exists_complementary_polynomial`: unconditional Fejér–Riesz
  existence of a complementary polynomial $Q$ with $\deg Q \le \deg P$ and `IsGQSPPair P Q`
  whenever $|P(e^{i\theta})| \le 1$ on the unit circle.
* `Papers.arxiv_2512_18249.gqspMatrix_mem_unitaryGroup` and
  `Papers.arxiv_2512_18249.gqspMatrix_apply_ket_false`: for every unitary `U` and
  `IsGQSPPair P Q`, `gqspMatrix P Q U` is unitary and maps $|0\rangle|\psi\rangle$ to
  $|0\rangle P(U)|\psi\rangle + |1\rangle i Q(U)|\psi\rangle$.
* `Papers.arxiv_2512_18249.literalGQSPState_norm_sq` and
  `Papers.arxiv_2512_18249.literalGQSPState_not_unitary_image`: proof that the literal $1/2$
  prefactor at `main.tex:193-195` yields squared norm $1/4$ on unit inputs and cannot arise from a
  unitary operator.
-/

public section

namespace Papers.arxiv_2512_18249

open Matrix Polynomial Cslib.Quantum Filter Topology
open scoped Matrix.Norms.L2Operator

section GQSP

/-- The GQSP unit-circle normalization condition (`main.tex`, Section 1 line 120 & Section 2.3
line 186): $|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$ for all $\theta \in \mathbb{R}$. -/
def IsGQSPPair (P Q : ℂ[X]) : Prop :=
  ∀ θ : ℝ, ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
    ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1

/-- Equivalence between `IsGQSPPair P Q` on all of $\mathbb{R}$ and on $[0, 2\pi]$
(`main.tex:120, 186`). -/
theorem isGQSPPair_iff_Icc {P Q : ℂ[X]} :
    IsGQSPPair P Q ↔ ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
        ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1 := by
  refine ⟨fun h θ _ ↦ h θ, fun h θ ↦ ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp hfl
    have h2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
    exact ⟨by linarith, by linarith⟩
  have hexp : Complex.exp (Complex.I * θ) = Complex.exp (Complex.I * θ') := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    simp only [θ', Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_ofNat]
    ring
  rw [hexp]
  exact h θ' hθ'_mem

/-- The degree-`d` conjugate-reciprocal polynomial
$P^\#_d(x) = \sum_{k=0}^d \overline{P_k}\, x^{d - k}$. -/
noncomputable def revConjPoly (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (starRingEnd ℂ (P.coeff k)) * X ^ (d - k)

/-- `revConjPoly d P` has degree at most `d`. -/
theorem revConjPoly_natDegree_le (d : ℕ) (P : ℂ[X]) : (revConjPoly d P).natDegree ≤ d := by
  rw [revConjPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
    (Nat.sub_le d k))

/-- On the unit circle $z = e^{i\theta}$, `revConjPoly d P` evaluates to
$e^{i d \theta} \overline{P(e^{i\theta})}$ whenever `P.natDegree ≤ d`. -/
theorem eval_revConjPoly_exp {d : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ d) (θ : ℝ) :
    (revConjPoly d P).eval (Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * θ) ^ d *
        starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ))) := by
  set z : ℂ := Complex.exp (Complex.I * θ)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      Complex.exp_neg]
  have hP_eval : P.eval z = ∑ k ∈ Finset.range (d + 1), P.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  rw [revConjPoly, hP_eval, ← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, map_mul, map_pow, hz_conj]
  have hpow : z ^ d * (z⁻¹) ^ k = z ^ (d - k) := by
    conv_lhs => rw [show d = (d - k) + k by omega]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
  calc
    starRingEnd ℂ (P.coeff k) * z ^ (d - k)
        = starRingEnd ℂ (P.coeff k) * (z ^ d * (z⁻¹) ^ k) := by rw [hpow]
    _ = z ^ d * (starRingEnd ℂ (P.coeff k) * (z⁻¹) ^ k) := by ring

/-- Two complex polynomials agreeing on the entire unit circle
$\{e^{i\theta} : \theta \in \mathbb{R}\}$ are equal. -/
theorem poly_eq_of_eval_exp_eq {F G : ℂ[X]}
    (h : ∀ θ : ℝ,
      F.eval (Complex.exp (Complex.I * θ)) = G.eval (Complex.exp (Complex.I * θ))) :
    F = G := by
  by_contra hne
  have hsub : F - G ≠ 0 := sub_ne_zero.mpr hne
  let θSeq : ℕ → ℝ := fun n ↦ Real.pi / ((n : ℝ) + 2)
  let f : ℕ → ℂ := fun n ↦ Complex.exp (Complex.I * (θSeq n : ℂ))
  have hf_inj : Function.Injective f := by
    intro m n hmn
    simp only [f, Complex.exp_eq_exp_iff_exists_int] at hmn
    obtain ⟨k, hk⟩ := hmn
    have him := congrArg Complex.im hk
    have hre_pi : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_num
    have him_pi : ((2 : ℂ) * (Real.pi : ℂ)).im = 0 := by norm_num
    have hθ_eq : θSeq m = θSeq n + (k : ℝ) * (2 * Real.pi) := by
      have hk' : Complex.I * (θSeq m : ℂ) =
          Complex.I * ((θSeq n + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [hk]
        push_cast
        ring
      have h1 := congrArg Complex.im hk'
      simpa [Complex.mul_im] using h1
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hm_pos : 0 < θSeq m := by unfold θSeq; positivity
    have hn_pos : 0 < θSeq n := by unfold θSeq; positivity
    have hm_lt : θSeq m < Real.pi := by
      unfold θSeq
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hn_lt : θSeq n < Real.pi := by
      unfold θSeq
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hdiff : |θSeq m - θSeq n| < Real.pi := by
        rw [abs_lt]; constructor <;> linarith
      have hmul : θSeq m - θSeq n = (k : ℝ) * (2 * Real.pi) := by linarith
      rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
      nlinarith
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero, θSeq] at hθ_eq
    have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hmul := (div_eq_div_iff hm0 hn0).mp hθ_eq
      exact mul_left_cancel₀ (ne_of_gt hpi) hmul.symm
    exact_mod_cast add_right_cancel hden
  have hf_root : ∀ n : ℕ, f n ∈ (F - G).roots := by
    intro n
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact h (θSeq n)
  have hsub_fin : (Finset.image f (Finset.range ((F - G).roots.card + 1))).card ≤
      (F - G).roots.toFinset.card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (hf_root n)
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range] at hsub_fin
  have hcard_le := Multiset.toFinset_card_le (F - G).roots
  omega

/-- Multiplicativity of `revConjPoly`:
`revConjPoly (m₁ + m₂) (A * B) = revConjPoly m₁ A * revConjPoly m₂ B` whenever
`A.natDegree ≤ m₁` and `B.natDegree ≤ m₂`. -/
theorem revConjPoly_mul {m₁ m₂ : ℕ} {A B : ℂ[X]} (hA : A.natDegree ≤ m₁)
    (hB : B.natDegree ≤ m₂) :
    revConjPoly (m₁ + m₂) (A * B) = revConjPoly m₁ A * revConjPoly m₂ B := by
  refine poly_eq_of_eval_exp_eq fun θ ↦ ?_
  have hAB : (A * B).natDegree ≤ m₁ + m₂ :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hA hB)
  rw [eval_revConjPoly_exp hAB, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_revConjPoly_exp hA, eval_revConjPoly_exp hB, map_mul, pow_add]
  ring

private lemma revConjPoly_X_sub_C (r : ℂ) :
    revConjPoly 1 (X - C r) = C (-starRingEnd ℂ r) * X + 1 := by
  simp [revConjPoly, Finset.sum_range_succ, sub_eq_add_neg]

private lemma revConjPoly_X_sub_C_pow (r : ℂ) (k : ℕ) :
    revConjPoly k ((X - C r) ^ k) = (C (-starRingEnd ℂ r) * X + 1) ^ k := by
  induction k with
  | zero =>
    simp [revConjPoly]
  | succ k ih =>
    rw [pow_succ, show k + 1 = k + 1 from rfl,
      revConjPoly_mul (by simp [Polynomial.natDegree_pow]) (by simp),
      ih, revConjPoly_X_sub_C, pow_succ]

private lemma invConj_invConj {r : ℂ} :
    (starRingEnd ℂ (starRingEnd ℂ r)⁻¹)⁻¹ = r := by
  rw [map_inv₀, starRingEnd_self_apply, inv_inv]

private lemma rootMultiplicity_invConj_of_revConj {d : ℕ} {F : ℂ[X]} (hF0 : F ≠ 0)
    (hFd : F.natDegree ≤ 2 * d) (hself : revConjPoly (2 * d) F = F) {r : ℂ} (hr : r ≠ 0) :
    F.rootMultiplicity r = F.rootMultiplicity (starRingEnd ℂ r)⁻¹ := by
  have hle : ∀ s : ℂ, s ≠ 0 →
      F.rootMultiplicity s ≤ F.rootMultiplicity (starRingEnd ℂ s)⁻¹ := by
    intro s hs
    set k := F.rootMultiplicity s
    have hdvd : (X - C s) ^ k ∣ F := Polynomial.pow_rootMultiplicity_dvd F s
    obtain ⟨H, hH⟩ := hdvd
    have hH0 : H ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hH; exact hF0 hH
    have hdeg_sum : k + H.natDegree = F.natDegree := by
      have hmon : ((X - C s) ^ k).Monic := (Polynomial.monic_X_sub_C s).pow k
      rw [hH, Polynomial.natDegree_mul hmon.ne_zero hH0, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
    have hk_le : k ≤ 2 * d := by omega
    have hH_le : H.natDegree ≤ 2 * d - k := by omega
    have hrev := revConjPoly_mul (m₁ := k) (m₂ := 2 * d - k)
      (A := (X - C s) ^ k) (B := H) (by simp [Polynomial.natDegree_pow]) hH_le
    rw [Nat.add_sub_of_le hk_le, ← hH, hself, revConjPoly_X_sub_C_pow] at hrev
    have hfac : C (-starRingEnd ℂ s) * X + 1 =
        C (-starRingEnd ℂ s) * (X - C (starRingEnd ℂ s)⁻¹) := by
      have hcs : starRingEnd ℂ s ≠ 0 := (_root_.map_ne_zero _).mpr hs
      rw [mul_sub, ← map_mul]
      simp [mul_inv_cancel₀ hcs, sub_neg_eq_add]
    rw [hfac, mul_pow, mul_assoc] at hrev
    have hdvd' : (X - C (starRingEnd ℂ s)⁻¹) ^ k ∣ F := by
      refine ⟨C (-starRingEnd ℂ s) ^ k * revConjPoly (2 * d - k) H, ?_⟩
      rw [hrev]; ring
    exact (Polynomial.le_rootMultiplicity_iff hF0).mpr hdvd'
  have hs' : (starRingEnd ℂ r)⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr hr)
  refine le_antisymm (hle r hr) ?_
  simpa [invConj_invConj] using hle (starRingEnd ℂ r)⁻¹ hs'

private lemma even_rootMultiplicity_of_norm_eq_one {d : ℕ} {P F : ℂ[X]} (hF0 : F ≠ 0)
    (hF_eval : ∀ θ : ℝ, F.eval (Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * θ) ^ d *
        ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ))
    (hP : ∀ θ : ℝ, ‖P.eval (Complex.exp (Complex.I * θ))‖ ≤ 1)
    {r : ℂ} (hr : ‖r‖ = 1) :
    Even (F.rootMultiplicity r) := by
  by_contra hnot
  have hodd : Odd (F.rootMultiplicity r) := Nat.not_even_iff_odd.mp hnot
  set k := F.rootMultiplicity r
  obtain ⟨H, hH_eq, hH_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 r
  change F = (X - C r) ^ k * H at hH_eq
  have hHr_ne : H.eval r ≠ 0 := by
    intro h0
    exact hH_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  set θ₀ : ℝ := Complex.arg r
  have hr_exp : Complex.exp (Complex.I * θ₀) = r := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul, mul_comm (θ₀ : ℂ) Complex.I] at h
    exact h
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((θ₀ + t : ℝ) : ℂ))
  have hγ_eq : γ = fun t : ℝ ↦ r * Complex.exp ((t : ℂ) * Complex.I) := by
    ext t
    simp only [γ, Complex.ofReal_add, mul_add, Complex.exp_add, hr_exp,
      mul_comm Complex.I (t : ℂ)]
  have hγ_deriv : HasDerivAt γ (Complex.I * r) 0 := by
    rw [hγ_eq]
    have h1 : HasDerivAt (fun z : ℂ ↦ z * Complex.I) Complex.I (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const Complex.I
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Complex.I))
        (Complex.exp ((0 : ℂ) * Complex.I) * Complex.I) (0 : ℂ) := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ ↦ r * Complex.exp (z * Complex.I))
        (r * (Complex.exp ((0 : ℂ) * Complex.I) * Complex.I)) ((0 : ℝ) : ℂ) := by
      simpa using h2.const_mul r
    have h4 := h3.comp_ofReal
    simpa [mul_comm] using h4
  have hslope : Tendsto (fun t : ℝ ↦ (γ t - γ 0) / (t : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.I * r)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hγ_deriv
    refine h.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    dsimp only
    rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  let g : ℝ → ℂ := fun t ↦
    ((γ t - γ 0) / (t : ℂ)) ^ k * H.eval (γ t) *
      Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ)))
  let L : ℂ := (Complex.I * r) ^ k * H.eval r * Complex.exp (-(Complex.I * d * θ₀))
  have hL_ne : L ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero k (mul_ne_zero Complex.I_ne_zero ?_)) hHr_ne)
      (Complex.exp_ne_zero _)
    intro hr0; rw [hr0, norm_zero] at hr; norm_num at hr
  have hg_tendsto : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    have hγ_cont : Continuous γ := by
      unfold γ; fun_prop
    have hγ0 : γ 0 = r := by simp [γ, hr_exp]
    have hH_tend :
        Tendsto (fun t : ℝ ↦ H.eval (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 (H.eval r)) := by
      have h1 : Tendsto (fun t : ℝ ↦ H.eval (γ t)) (𝓝 (0 : ℝ)) (𝓝 (H.eval (γ 0))) :=
        (H.continuous.comp hγ_cont).continuousAt
      rw [hγ0] at h1
      exact h1.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hexp_tend :
        Tendsto (fun t : ℝ ↦ Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ))))
          (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.exp (-(Complex.I * d * θ₀)))) := by
      have hc : Continuous
          (fun t : ℝ ↦ Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ)))) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact ((hslope.pow k).mul hH_tend).mul hexp_tend
  have hg_real : ∀ t : ℝ, t ≠ 0 →
      g t = (((1 - ‖P.eval (γ t)‖ ^ 2) / t ^ k : ℝ) : ℂ) := by
    intro t ht
    have hγ0 : γ 0 = r := by simp [γ, hr_exp]
    have hFt : F.eval (γ t) = (γ t - r) ^ k * H.eval (γ t) := by
      conv_lhs => rw [hH_eq]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    have hFe := hF_eval (θ₀ + t)
    have hpow_exp : Complex.exp (Complex.I * ((θ₀ + t : ℝ) : ℂ)) ^ d *
        Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have : (d : ℂ) * (Complex.I * ((θ₀ + t : ℝ) : ℂ)) +
          -(Complex.I * (d : ℂ) * ((θ₀ + t : ℝ) : ℂ)) = 0 := by ring
      rw [this, Complex.exp_zero]
    simp only [g, hγ0, div_pow, Complex.ofReal_div, Complex.ofReal_pow]
    calc
      (γ t - r) ^ k / (t : ℂ) ^ k * H.eval (γ t) *
          Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ)))
          = F.eval (γ t) * Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ))) /
              (t : ℂ) ^ k := by
            rw [hFt]; ring
      _ = (γ t ^ d * ((1 - ‖P.eval (γ t)‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * d * ((θ₀ + t : ℝ) : ℂ))) / (t : ℂ) ^ k := by
            rw [show F.eval (γ t) =
              γ t ^ d * ((1 - ‖P.eval (γ t)‖ ^ 2 : ℝ) : ℂ) from hFe]
      _ = ((1 - ‖P.eval (γ t)‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ k := by
            rw [mul_right_comm, hpow_exp, one_mul]
  have hL_im : L.im = 0 := by
    have h_im : Tendsto (fun t : ℝ ↦ (g t).im) (𝓝[≠] (0 : ℝ)) (𝓝 L.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hg_tendsto
    have h_zero : Tendsto (fun t : ℝ ↦ (g t).im) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      dsimp only
      rw [hg_real t ht, Complex.ofReal_im]
    exact tendsto_nhds_unique h_im h_zero
  have hL_re_nonneg : 0 ≤ L.re := by
    have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
    have h_re : Tendsto (fun t : ℝ ↦ (g t).re) (𝓝[>] (0 : ℝ)) (𝓝 L.re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hg_tendsto).mono_left hsub_nhds
    refine ge_of_tendsto h_re (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    rw [hg_real t (ne_of_gt ht), Complex.ofReal_re]
    have hnum : 0 ≤ 1 - ‖P.eval (γ t)‖ ^ 2 := by
      have h1 := hP (θ₀ + t)
      nlinarith [norm_nonneg (P.eval (γ t))]
    exact div_nonneg hnum (pow_nonneg (le_of_lt ht) k)
  have hL_re_nonpos : L.re ≤ 0 := by
    have hsub_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx)
    have h_re : Tendsto (fun t : ℝ ↦ (g t).re) (𝓝[<] (0 : ℝ)) (𝓝 L.re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hg_tendsto).mono_left hsub_nhds
    refine le_of_tendsto h_re (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    rw [hg_real t (ne_of_lt ht), Complex.ofReal_re]
    have hnum : 0 ≤ 1 - ‖P.eval (γ t)‖ ^ 2 := by
      have h1 := hP (θ₀ + t)
      nlinarith [norm_nonneg (P.eval (γ t))]
    have hden : t ^ k < 0 := hodd.pow_neg ht
    exact div_nonpos_of_nonneg_of_nonpos hnum (le_of_lt hden)
  have hL0 : L = 0 := Complex.ext (le_antisymm hL_re_nonpos hL_re_nonneg) hL_im
  exact hL_ne hL0

/-- **GQSP Complementary Polynomial Existence Theorem (Fejér–Riesz)** (`main.tex`, Section 1
lines 118–121 & Section 2.3 lines 183–187): for every complex polynomial $P \in \mathbb{C}[X]$
satisfying $|P(e^{i\theta})| \le 1$ on the unit circle, there exists a complementary polynomial
$Q \in \mathbb{C}[X]$ with $\deg Q \le \deg P$ such that
$|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$ for all $\theta \in \mathbb{R}$. -/
theorem exists_complementary_polynomial (P : ℂ[X])
    (hP : ∀ θ : ℝ, ‖P.eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧ IsGQSPPair P Q := by
  classical
  set d := P.natDegree
  set F : ℂ[X] := X ^ d - P * revConjPoly d P
  have hF_eval : ∀ θ : ℝ, F.eval (Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * θ) ^ d *
        ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul]
    rw [eval_revConjPoly_exp (le_refl d) θ]
    have hnorm_sq : P.eval (Complex.exp (Complex.I * θ)) *
        starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ))) =
        ((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      Complex.exp (Complex.I * θ) ^ d -
          P.eval (Complex.exp (Complex.I * θ)) *
            (Complex.exp (Complex.I * θ) ^ d *
              starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ))))
          = Complex.exp (Complex.I * θ) ^ d *
            (1 - P.eval (Complex.exp (Complex.I * θ)) *
              starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ)))) := by ring
      _ = Complex.exp (Complex.I * θ) ^ d *
            ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
            rw [hnorm_sq]; push_cast; rfl
  by_cases hF0 : F = 0
  · refine ⟨0, Nat.zero_le _, fun θ ↦ ?_⟩
    have h0 := hF_eval θ
    rw [hF0, Polynomial.eval_zero] at h0
    have hz : Complex.exp (Complex.I * θ) ^ d ≠ 0 := pow_ne_zero d (Complex.exp_ne_zero _)
    have h1 : ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact False.elim (hz h)
      · exact h
    have h2 : 1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp h1
    simp only [Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith
  · have hFd : F.natDegree ≤ 2 * d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le d).trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by
          have := revConjPoly_natDegree_le d P; omega)
    have hself : revConjPoly (2 * d) F = F := by
      refine poly_eq_of_eval_exp_eq fun θ ↦ ?_
      rw [eval_revConjPoly_exp hFd, hF_eval, map_mul, map_pow, Complex.conj_ofReal]
      have hz_conj : starRingEnd ℂ (Complex.exp (Complex.I * θ)) =
          (Complex.exp (Complex.I * θ))⁻¹ := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
          Complex.exp_neg]
      rw [hz_conj, ← mul_assoc]
      congr 1
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.exp_ne_zero _),
        one_pow, mul_one]
    have hroots_card : F.roots.card = F.natDegree := IsAlgClosed.card_roots_eq_natDegree (p := F)
    have hF_fac : C F.leadingCoeff * (F.roots.map fun a ↦ X - C a).prod = F :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
    set S : Finset ℂ := F.roots.toFinset
    set S_lt : Finset ℂ := S.filter fun r ↦ r ≠ 0 ∧ ‖r‖ < 1
    set S_gt : Finset ℂ := S.filter fun r ↦ 1 < ‖r‖
    set S_eq : Finset ℂ := S.filter fun r ↦ ‖r‖ = 1
    set Q₀ : ℂ[X] :=
      (∏ r ∈ S_lt, (X - C r) ^ (F.roots.count r)) *
      (∏ r ∈ S_eq, (X - C r) ^ (F.roots.count r / 2))
    have hcount_eq : ∀ r : ℂ, F.roots.count r = F.rootMultiplicity r := fun r ↦
      Polynomial.count_roots F
    have hbij_gt : ∑ r ∈ S_gt, F.roots.count r = ∑ r ∈ S_lt, F.roots.count r := by
      refine Finset.sum_bij (fun r _ ↦ (starRingEnd ℂ r)⁻¹) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [S_gt, S_lt, S, Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
        have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
        have hmult := rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0
        have hr_mem : (starRingEnd ℂ r)⁻¹ ∈ F.roots := by
          rw [← Multiset.count_pos, hcount_eq, ← hmult, ← hcount_eq, Multiset.count_pos]
          exact hr.1
        refine ⟨hr_mem, inv_ne_zero ((_root_.map_ne_zero _).mpr hr0), ?_⟩
        rw [norm_inv, Complex.norm_conj]
        exact inv_lt_one_of_one_lt₀ hr.2
      · intro r₁ _ r₂ _ h
        have := congrArg (fun z ↦ (starRingEnd ℂ z)⁻¹) h
        simpa [invConj_invConj] using this
      · intro r hr
        simp only [S_lt, S_gt, S, Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
        have hr0 : r ≠ 0 := hr.2.1
        have hmult := rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0
        refine ⟨(starRingEnd ℂ r)⁻¹, ⟨?_, ?_⟩, invConj_invConj⟩
        · rw [← Multiset.count_pos, hcount_eq, ← hmult, ← hcount_eq, Multiset.count_pos]
          exact hr.1
        · rw [norm_inv, Complex.norm_conj]
          exact one_lt_inv₀ (norm_pos_iff.mpr hr0) |>.mpr hr.2.2
      · intro r hr
        simp only [S_gt, Finset.mem_filter] at hr
        have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
        rw [hcount_eq, hcount_eq]
        exact rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0
    have hprod_gt : ∀ z : ℂ, ‖z‖ = 1 →
        ∏ r ∈ S_gt, ‖z - r‖ ^ (F.roots.count r) =
          ∏ r ∈ S_lt, (‖z - r‖ / ‖r‖) ^ (F.roots.count r) := by
      intro z hz
      refine Finset.prod_bij (fun r _ ↦ (starRingEnd ℂ r)⁻¹) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [S_gt, S_lt, S, Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
        have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
        have hmult := rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0
        have hr_mem : (starRingEnd ℂ r)⁻¹ ∈ F.roots := by
          rw [← Multiset.count_pos, hcount_eq, ← hmult, ← hcount_eq, Multiset.count_pos]
          exact hr.1
        refine ⟨hr_mem, inv_ne_zero ((_root_.map_ne_zero _).mpr hr0), ?_⟩
        rw [norm_inv, Complex.norm_conj]
        exact inv_lt_one_of_one_lt₀ hr.2
      · intro r₁ _ r₂ _ h
        have := congrArg (fun w ↦ (starRingEnd ℂ w)⁻¹) h
        simpa [invConj_invConj] using this
      · intro r hr
        simp only [S_lt, S_gt, S, Finset.mem_filter, Multiset.mem_toFinset] at hr ⊢
        have hr0 : r ≠ 0 := hr.2.1
        have hmult := rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0
        refine ⟨(starRingEnd ℂ r)⁻¹, ⟨?_, ?_⟩, invConj_invConj⟩
        · rw [← Multiset.count_pos, hcount_eq, ← hmult, ← hcount_eq, Multiset.count_pos]
          exact hr.1
        · rw [norm_inv, Complex.norm_conj]
          exact one_lt_inv₀ (norm_pos_iff.mpr hr0) |>.mpr hr.2.2
      · intro r hr
        simp only [S_gt, Finset.mem_filter] at hr
        have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
        rw [hcount_eq, hcount_eq, rootMultiplicity_invConj_of_revConj hF0 hFd hself hr0]
        congr 1
        set w : ℂ := (starRingEnd ℂ r)⁻¹
        have hw0 : w ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr hr0)
        have hr_eq : r = (starRingEnd ℂ w)⁻¹ := invConj_invConj.symm
        have hz_conj : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
          norm_num
        have hstep : ‖z - r‖ * ‖w‖ = ‖z - w‖ := by
          rw [hr_eq, ← Complex.norm_conj w, ← norm_mul]
          have hcalc : (z - (starRingEnd ℂ w)⁻¹) * starRingEnd ℂ w =
              z * starRingEnd ℂ (w - z) := by
            have hcw : starRingEnd ℂ w ≠ 0 := (_root_.map_ne_zero _).mpr hw0
            rw [sub_mul, inv_mul_cancel₀ hcw, map_sub, mul_sub, mul_comm z (starRingEnd ℂ z),
              hz_conj]
          rw [hcalc, norm_mul, hz, one_mul, Complex.norm_conj, norm_sub_rev]
        exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hw0) hstep
    have hS_part : S.filter (· ≠ 0) = S_lt ∪ S_eq ∪ S_gt := by
      ext r
      simp only [S_lt, S_eq, S_gt, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hr, hr0⟩
        rcases lt_trichotomy ‖r‖ 1 with h | h | h
        · exact Or.inl (Or.inl ⟨hr, hr0, h⟩)
        · exact Or.inl (Or.inr ⟨hr, h⟩)
        · exact Or.inr ⟨hr, h⟩
      · rintro ((⟨hr, hr0, _⟩ | ⟨hr, h1⟩) | ⟨hr, h1⟩)
        · exact ⟨hr, hr0⟩
        · exact ⟨hr, by intro h0; rw [h0, norm_zero] at h1; norm_num at h1⟩
        · exact ⟨hr, by intro h0; rw [h0, norm_zero] at h1; linarith⟩
    have hdisj_lt_eq : Disjoint S_lt S_eq := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [S_lt, S_eq, Finset.mem_filter] at h1 h2; linarith
    have hdisj_lteq_gt : Disjoint (S_lt ∪ S_eq) S_gt := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
    have hQ0_deg : Q₀.natDegree ≤ d := by
      have h1 : (∏ r ∈ S_lt, (X - C r) ^ (F.roots.count r)).natDegree ≤
          ∑ r ∈ S_lt, F.roots.count r := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have h2 : (∏ r ∈ S_eq, (X - C r) ^ (F.roots.count r / 2)).natDegree ≤
          ∑ r ∈ S_eq, F.roots.count r / 2 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hQ0_le : Q₀.natDegree ≤
          ∑ r ∈ S_lt, F.roots.count r + ∑ r ∈ S_eq, F.roots.count r / 2 :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)
      have h2eq : 2 * ∑ r ∈ S_eq, F.roots.count r / 2 = ∑ r ∈ S_eq, F.roots.count r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [S_eq, Finset.mem_filter] at hr
        have hev := even_rootMultiplicity_of_norm_eq_one hF0 hF_eval hP hr.2
        rw [← hcount_eq] at hev
        obtain ⟨m, hm⟩ := hev
        omega
      have hsum_nz : ∑ r ∈ S.filter (· ≠ 0), F.roots.count r ≤ F.roots.card := by
        calc
          ∑ r ∈ S.filter (· ≠ 0), F.roots.count r
              ≤ ∑ r ∈ S, F.roots.count r :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
          _ = F.roots.card := (Multiset.toFinset_sum_count_eq F.roots)
      rw [hS_part, Finset.sum_union hdisj_lteq_gt, Finset.sum_union hdisj_lt_eq, hbij_gt] at hsum_nz
      omega
    have hdenom_pos : 0 < ∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r) := by
      refine Finset.prod_pos fun r hr ↦ ?_
      simp only [S_lt, Finset.mem_filter] at hr
      exact pow_pos (norm_pos_iff.mpr hr.2.1) _
    set κ : ℝ := Real.sqrt (‖F.leadingCoeff‖ / ∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r))
    set Q : ℂ[X] := C (κ : ℂ) * Q₀
    refine ⟨Q, (Polynomial.natDegree_C_mul_le _ _).trans hQ0_deg, fun θ ↦ ?_⟩
    set z : ℂ := Complex.exp (Complex.I * θ)
    have hz : ‖z‖ = 1 := by
      simp only [z]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hF_norm : ‖F.eval z‖ = 1 - ‖P.eval z‖ ^ 2 := by
      rw [hF_eval, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg]
      have h1 := hP θ
      nlinarith [norm_nonneg (P.eval z)]
    have hnorm_mprod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m ↦
      Multiset.induction_on m (by simp) fun a s ih ↦ by simp [ih]
    have hmprod_toFinset : ∀ (m : Multiset ℂ) (g : ℂ → ℝ),
        (m.map g).prod = ∏ r ∈ m.toFinset, g r ^ m.count r := fun m g ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases ha : a ∈ s
        · have htf : (a ::ₘ s).toFinset = s.toFinset := by ext x; simp [ha]
          rw [Multiset.map_cons, Multiset.prod_cons, ih, htf,
            ← Finset.mul_prod_erase s.toFinset _ (Multiset.mem_toFinset.mpr ha),
            ← Finset.mul_prod_erase s.toFinset _ (Multiset.mem_toFinset.mpr ha)]
          simp only [Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
        · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by simp
          rw [Multiset.map_cons, Multiset.prod_cons, ih, htf,
            Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
            Multiset.count_eq_zero_of_notMem ha, zero_add, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hne]
    have hF_prod :
        ‖F.eval z‖ = ‖F.leadingCoeff‖ * ∏ r ∈ S, ‖z - r‖ ^ (F.roots.count r) := by
      conv_lhs => rw [← hF_fac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map, hnorm_mprod, Multiset.map_map, hmprod_toFinset]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [Function.comp_apply]
    have hS_split : ∏ r ∈ S, ‖z - r‖ ^ (F.roots.count r) =
        ∏ r ∈ S.filter (· ≠ 0), ‖z - r‖ ^ (F.roots.count r) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· ≠ 0)]
      have h0 : ∏ r ∈ S.filter (fun x ↦ ¬x ≠ 0), ‖z - r‖ ^ (F.roots.count r) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        simp only [Finset.mem_filter, not_not] at hr
        rw [hr.2, sub_zero, hz, one_pow]
      rw [h0, mul_one]
    have hQ0_sq : ‖Q₀.eval z‖ ^ 2 =
        (∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r)) *
          ∏ r ∈ S, ‖z - r‖ ^ (F.roots.count r) := by
      rw [hS_split, hS_part, Finset.prod_union hdisj_lteq_gt, Finset.prod_union hdisj_lt_eq,
        hprod_gt z hz]
      have hQ0_norm : ‖Q₀.eval z‖ =
          (∏ r ∈ S_lt, ‖z - r‖ ^ (F.roots.count r)) *
          (∏ r ∈ S_eq, ‖z - r‖ ^ (F.roots.count r / 2)) := by
        rw [Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, map_prod, map_prod]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_prod, norm_pow]
      rw [hQ0_norm, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
      have hlt_comb : (∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r)) *
          ((∏ r ∈ S_lt, ‖z - r‖ ^ (F.roots.count r)) *
            ∏ r ∈ S_lt, (‖z - r‖ / ‖r‖) ^ (F.roots.count r)) =
          ∏ r ∈ S_lt, (‖z - r‖ ^ (F.roots.count r)) ^ 2 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp only [S_lt, Finset.mem_filter] at hr
        have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr.2.1
        rw [div_pow, sq]
        field_simp [pow_ne_zero _ hrn]
      have heq_comb : ∏ r ∈ S_eq, (‖z - r‖ ^ (F.roots.count r / 2)) ^ 2 =
          ∏ r ∈ S_eq, ‖z - r‖ ^ (F.roots.count r) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp only [S_eq, Finset.mem_filter] at hr
        rw [← pow_mul]
        congr 1
        have hev := even_rootMultiplicity_of_norm_eq_one hF0 hF_eval hP hr.2
        rw [← hcount_eq] at hev
        obtain ⟨m, hm⟩ := hev
        omega
      rw [heq_comb]
      calc
        (∏ r ∈ S_lt, (‖z - r‖ ^ (F.roots.count r)) ^ 2) *
            ∏ r ∈ S_eq, ‖z - r‖ ^ (F.roots.count r)
            = ((∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r)) *
                ((∏ r ∈ S_lt, ‖z - r‖ ^ (F.roots.count r)) *
                  ∏ r ∈ S_lt, (‖z - r‖ / ‖r‖) ^ (F.roots.count r))) *
              ∏ r ∈ S_eq, ‖z - r‖ ^ (F.roots.count r) := by rw [hlt_comb]
        _ = (∏ r ∈ S_lt, ‖r‖ ^ (F.roots.count r)) *
              ((∏ r ∈ S_lt, ‖z - r‖ ^ (F.roots.count r)) *
                (∏ r ∈ S_eq, ‖z - r‖ ^ (F.roots.count r)) *
                ∏ r ∈ S_lt, (‖z - r‖ / ‖r‖) ^ (F.roots.count r)) := by ring
    have hQ_sq : ‖Q.eval z‖ ^ 2 = 1 - ‖P.eval z‖ ^ 2 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hdenom_pos)), hQ0_sq,
        ← hF_norm, hF_prod]
      field_simp [ne_of_gt hdenom_pos]
    linarith

/-! ### Algebraic GQSP Unitary Operator -/

section UnitaryGQSP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_pow_mul_conjTranspose_pow_ge {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {d k : ℕ} (hkd : k ≤ d) :
    U ^ (d - k) * Uᴴ ^ d = Uᴴ ^ k := by
  have hmul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm : Commute U Uᴴ := by
    rw [Commute, SemiconjBy, hmul, hmul']
  calc
    U ^ (d - k) * Uᴴ ^ d = U ^ (d - k) * Uᴴ ^ ((d - k) + k) := by
      congr 2; omega
    _ = (U ^ (d - k) * Uᴴ ^ (d - k)) * Uᴴ ^ k := by
      rw [pow_add, Matrix.mul_assoc]
    _ = Uᴴ ^ k := by
      rw [← hcomm.mul_pow, hmul, one_pow, Matrix.one_mul]

/-- Evaluating `revConjPoly d P` at a unitary matrix `U` and multiplying on the right by `(Uᴴ)^d`
yields `(aeval U P)ᴴ`. -/
theorem aeval_revConjPoly_mul_conjTranspose_pow {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {d : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ d) :
    aeval U (revConjPoly d P) * Uᴴ ^ d = (aeval U P)ᴴ := by
  have hP : aeval U P = ∑ k ∈ Finset.range (d + 1), P.coeff k • U ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  rw [revConjPoly, map_sum, Finset.sum_mul, hP, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, conjTranspose_smul, conjTranspose_pow, Complex.star_def]
  rw [unitary_pow_mul_conjTranspose_pow_ge hU hkd]

/-- For any unitary matrix `U` and any polynomial pair `(P, Q)` satisfying `IsGQSPPair P Q`,
$P(U) P(U)^\dagger + Q(U) Q(U)^\dagger = I$. -/
theorem aeval_mul_conjTranspose_add_of_isGQSPPair {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) :
    aeval U P * (aeval U P)ᴴ + aeval U Q * (aeval U Q)ᴴ = 1 := by
  set d := max P.natDegree Q.natDegree
  have hPd : P.natDegree ≤ d := le_max_left _ _
  have hQd : Q.natDegree ≤ d := le_max_right _ _
  have hpoly : P * revConjPoly d P + Q * revConjPoly d Q = X ^ d := by
    refine poly_eq_of_eval_exp_eq fun θ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eval_revConjPoly_exp hPd, eval_revConjPoly_exp hQd]
    have hPnorm : P.eval (Complex.exp (Complex.I * θ)) *
        starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ))) =
        ((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hQnorm : Q.eval (Complex.exp (Complex.I * θ)) *
        starRingEnd ℂ (Q.eval (Complex.exp (Complex.I * θ))) =
        ((‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      P.eval (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) ^ d *
            starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ)))) +
        Q.eval (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) ^ d *
            starRingEnd ℂ (Q.eval (Complex.exp (Complex.I * θ))))
          = Complex.exp (Complex.I * θ) ^ d *
            (P.eval (Complex.exp (Complex.I * θ)) *
                starRingEnd ℂ (P.eval (Complex.exp (Complex.I * θ))) +
              Q.eval (Complex.exp (Complex.I * θ)) *
                starRingEnd ℂ (Q.eval (Complex.exp (Complex.I * θ)))) := by ring
      _ = Complex.exp (Complex.I * θ) ^ d *
            (((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
              ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hPnorm, hQnorm]; push_cast; rfl
      _ = Complex.exp (Complex.I * θ) ^ d := by
            rw [hPQ θ]; simp
  have hmul_eq := congrArg (fun R ↦ aeval U R * Uᴴ ^ d) hpoly
  simp only [map_add, map_mul, map_pow, aeval_X, add_mul, Matrix.mul_assoc] at hmul_eq
  rw [aeval_revConjPoly_mul_conjTranspose_pow hU hPd,
    aeval_revConjPoly_mul_conjTranspose_pow hU hQd] at hmul_eq
  have hUU : U ^ d * Uᴴ ^ d = 1 := by
    simpa using unitary_pow_mul_conjTranspose_pow_ge hU (Nat.zero_le d)
  rw [hUU] at hmul_eq
  exact hmul_eq

/-- For any unitary matrix `U` and polynomials `P, Q`, `aeval U P` commutes with
`(aeval U Q)ᴴ`. -/
theorem commute_aeval_conjTranspose_of_unitary {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (P Q : ℂ[X]) :
    Commute (aeval U P) (aeval U Q)ᴴ := by
  have hmul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm : Commute U Uᴴ := by
    rw [Commute, SemiconjBy, hmul, hmul']
  have hQ_star : (aeval U Q)ᴴ = aeval Uᴴ (Q.map (starRingEnd ℂ)) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range'
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le), conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [conjTranspose_smul, conjTranspose_pow]
  rw [hQ_star, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  exact ((hcomm.pow_pow i j).smul_left _).smul_right _

/-- For any unitary matrix `U` and any polynomial pair `(P, Q)` satisfying `IsGQSPPair P Q`,
$P(U)^\dagger P(U) + Q(U)^\dagger Q(U) = I$. -/
theorem conjTranspose_aeval_mul_add_of_isGQSPPair {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) :
    (aeval U P)ᴴ * aeval U P + (aeval U Q)ᴴ * aeval U Q = 1 := by
  rw [(commute_aeval_conjTranspose_of_unitary hU P P).symm.eq,
    (commute_aeval_conjTranspose_of_unitary hU Q Q).symm.eq]
  exact aeval_mul_conjTranspose_add_of_isGQSPPair hU hPQ

/-- Explicit $2 \times 2$ block GQSP unitary matrix
$G_{P,Q}(U) = \begin{pmatrix} P(U) & i Q(U)^\dagger \\ i Q(U) & P(U)^\dagger \end{pmatrix}$
acting on ancilla-plus-data basis `Bool × ι` (`main.tex`, Section 2.3, lines 188–197). -/
noncomputable def gqspMatrix (P Q : ℂ[X]) (U : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
    match a, b with
    | false, false => aeval U P i j
    | false, true => Complex.I * (aeval U Q)ᴴ i j
    | true, false => Complex.I * aeval U Q i j
    | true, true => (aeval U P)ᴴ i j

/-- Top-left block entry of `gqspMatrix P Q U`. -/
@[simp] theorem gqspMatrix_false_false (P Q : ℂ[X]) (U : Matrix ι ι ℂ) (i j : ι) :
    gqspMatrix P Q U (false, i) (false, j) = aeval U P i j := by
  simp [gqspMatrix]

/-- Top-right block entry of `gqspMatrix P Q U`. -/
@[simp] theorem gqspMatrix_false_true (P Q : ℂ[X]) (U : Matrix ι ι ℂ) (i j : ι) :
    gqspMatrix P Q U (false, i) (true, j) = Complex.I * (aeval U Q)ᴴ i j := by
  simp [gqspMatrix]

/-- Bottom-left block entry of `gqspMatrix P Q U`. -/
@[simp] theorem gqspMatrix_true_false (P Q : ℂ[X]) (U : Matrix ι ι ℂ) (i j : ι) :
    gqspMatrix P Q U (true, i) (false, j) = Complex.I * aeval U Q i j := by
  simp [gqspMatrix]

/-- Bottom-right block entry of `gqspMatrix P Q U`. -/
@[simp] theorem gqspMatrix_true_true (P Q : ℂ[X]) (U : Matrix ι ι ℂ) (i j : ι) :
    gqspMatrix P Q U (true, i) (true, j) = (aeval U P)ᴴ i j := by
  simp [gqspMatrix]

/-- `gqspMatrix P Q U` is a genuine unitary matrix whenever `U` is unitary and `IsGQSPPair P Q`. -/
theorem gqspMatrix_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) :
    gqspMatrix P Q U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hnormL := conjTranspose_aeval_mul_add_of_isGQSPPair hU hPQ
  have hnormR := aeval_mul_conjTranspose_add_of_isGQSPPair hU hPQ
  have hcommPQ : Commute (aeval U P) (aeval U Q) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have hcommPQH : Commute (aeval U P)ᴴ (aeval U Q)ᴴ := by
    rw [Commute, SemiconjBy, ← conjTranspose_mul, ← conjTranspose_mul, hcommPQ.eq]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, conjTranspose_apply,
    gqspMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases a <;> cases b
  · simp only [true_and]
    have hij := congrFun (congrFun hnormL i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] at hij
    rw [← hij, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def]
    ring_nf
    simp
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    have hij := congrFun (congrFun (show (aeval U P)ᴴ * (aeval U Q)ᴴ -
        (aeval U Q)ᴴ * (aeval U P)ᴴ = 0 by rw [hcommPQH.eq, sub_self]) i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, conjTranspose_apply] at hij
    have hmul := congrArg (Complex.I * ·) hij
    rw [mul_zero, mul_sub, Finset.mul_sum, Finset.mul_sum] at hmul
    calc
      ∑ k, star (Complex.I * aeval U Q k i) * star (aeval U P j k) +
          ∑ k, star (aeval U P k i) * (Complex.I * star (aeval U Q j k))
          = ∑ k, Complex.I * (star (aeval U P k i) * star (aeval U Q j k)) -
            ∑ k, Complex.I * (star (aeval U Q k i) * star (aeval U P j k)) := by
          rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def]
            ring
      _ = 0 := hmul
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    have hij := congrFun (congrFun (show aeval U P * aeval U Q -
        aeval U Q * aeval U P = 0 by rw [hcommPQ.eq, sub_self]) i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply] at hij
    have hmul := congrArg (Complex.I * ·) hij
    rw [mul_zero, mul_sub, Finset.mul_sum, Finset.mul_sum] at hmul
    calc
      ∑ k, star (star (aeval U P i k)) * (Complex.I * aeval U Q k j) +
          ∑ k, star (Complex.I * star (aeval U Q i k)) * aeval U P k j
          = ∑ k, Complex.I * (aeval U P i k * aeval U Q k j) -
            ∑ k, Complex.I * (aeval U Q i k * aeval U P k j) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_star]; ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_mul', star_star, Complex.star_def, Complex.conj_I]
            ring
      _ = 0 := hmul
  · simp only [true_and]
    have hij := congrFun (congrFun hnormR i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] at hij
    rw [← hij]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_star]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', star_star, Complex.star_def, Complex.conj_I, ← Complex.star_def]
      ring_nf
      simp

/-- Action of the GQSP unitary `gqspMatrix P Q U` on the input state $|0\rangle |\psi\rangle$:
$G_{P,Q}(U)(|0\rangle |\psi\rangle) = |0\rangle P(U)|\psi\rangle + |1\rangle i Q(U)|\psi\rangle$
(repaired normalization relative to `main.tex:193-195`). -/
theorem gqspMatrix_apply_ket_false (P Q : ℂ[X]) (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (gqspMatrix P Q U)
        (prodState (ket false) ψ) =
      prodState (ket false) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U P) ψ) +
        prodState (ket true)
          (Complex.I • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U Q) ψ) := by
  ext ⟨a, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool, prodState_apply, ket_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, one_mul, gqspMatrix, Matrix.of_apply]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, Finset.sum_const_zero,
      zero_add, Finset.mul_sum, mul_assoc]

private lemma norm_toEuclideanCLM_unitary_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix κ κ ℂ} (hW : W ∈ Matrix.unitaryGroup κ ℂ) (v : EuclideanSpace ℂ κ) :
    ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hinner : inner ℂ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v)
      (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toEuclideanCLM]
    calc
      (W *ᵥ v.ofLp) ⬝ᵥ star (W *ᵥ v.ofLp)
          = star v.ofLp ⬝ᵥ ((Wᴴ * W) *ᵥ v.ofLp) := by
            simp only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
              star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = star v.ofLp ⬝ᵥ v.ofLp := by
            rw [show Wᴴ * W = 1 from by
              simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW,
              Matrix.one_mulVec]
      _ = v.ofLp ⬝ᵥ star v.ofLp := dotProduct_comm _ _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast hinner

/-- Squared norm of the GQSP output state equals `‖ψ‖ ^ 2` when `U` is unitary and
`IsGQSPPair P Q`. -/
theorem norm_gqspMatrix_apply_ket_false_sq {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q)
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (gqspMatrix P Q U)
        (prodState (ket false) ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [norm_toEuclideanCLM_unitary_sq (gqspMatrix_mem_unitaryGroup hU hPQ),
    norm_prodState, norm_ket, one_mul]

/-! ### Counterexample to the literal $1/2$ prefactor in the GQSP state at `main.tex:193-195` -/

/-- The literal GQSP output state expression printed at `main.tex:193-195`:
$\frac{1}{2}|0\rangle P(U)|\psi\rangle + \frac{1}{2}|1\rangle i Q(U)|\psi\rangle$. -/
noncomputable def literalGQSPState (P Q : ℂ[X]) (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Bool × ι) :=
  (2 : ℂ)⁻¹ •
      prodState (ket false) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U P) ψ) +
    (2 : ℂ)⁻¹ • prodState (ket true)
      (Complex.I • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U Q) ψ)

/-- Under the GQSP normalization $|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$, the literal state
at `main.tex:193-195` has squared norm $\frac{1}{4}\|\psi\|^2$ rather than $\|\psi\|^2$. -/
theorem literalGQSPState_norm_sq {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) (ψ : EuclideanSpace ℂ ι) :
    ‖literalGQSPState P Q U ψ‖ ^ 2 = (1 / 4 : ℝ) * ‖ψ‖ ^ 2 := by
  have heq : literalGQSPState P Q U ψ =
      (2 : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (gqspMatrix P Q U)
        (prodState (ket false) ψ) := by
    rw [gqspMatrix_apply_ket_false, smul_add, literalGQSPState]
  rw [heq, norm_smul, mul_pow, norm_gqspMatrix_apply_ket_false_sq hU hPQ ψ]
  norm_num

/-- No unitary operator on `Bool × ι` can map a unit state $|0\rangle|\psi\rangle$ to the literal
vector $\frac{1}{2}|0\rangle P(U)|\psi\rangle + \frac{1}{2}|1\rangle i Q(U)|\psi\rangle$
(`main.tex:193-195`) when $|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$. -/
theorem literalGQSPState_not_unitary_image {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (W : Matrix (Bool × ι) (Bool × ι) ℂ) (hW : W ∈ Matrix.unitaryGroup (Bool × ι) ℂ) :
    Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) W (prodState (ket false) ψ) ≠
      literalGQSPState P Q U ψ := by
  intro heq
  have hnorm_W : ‖Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) W
      (prodState (ket false) ψ)‖ ^ 2 = 1 := by
    rw [norm_toEuclideanCLM_unitary_sq hW, norm_prodState, norm_ket, hψ]
    norm_num
  have hnorm_lit := literalGQSPState_norm_sq hU hPQ ψ
  rw [hψ, one_pow, mul_one] at hnorm_lit
  rw [heq] at hnorm_W
  linarith

end UnitaryGQSP

end GQSP

end Papers.arxiv_2512_18249
