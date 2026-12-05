module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_07215.InteractionPicture

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Three-State Dynamics, Rabi Oscillations, and Higher-Order ODEs

Formalization of the three-state ODE dynamics and Rabi solutions in Section 4
(`\label{dyn_evol}`, `main.tex:215-243`, Eqs. (26)–(29)) of `arXiv:2509.07215v1` under standard
Lean axioms:

1. Three-state interaction-picture ODE system (`threeStateCoupling`, `ThreeStateODESol`),
probability conservation (`threeStateODESol_norm_sq_const`), and ansatz
   `threeStateAnsatzState`.
2. Positive $N = 1$ equivalence (`threeStateAnsatzState_zero_hasDerivAt`,
   `interactionState_zero_eq_threeStateAnsatzState`, `threeStateODESol_zero_of_interactionState`)
   and Case 2 refutations for $n \ge 1$ (`threeStateAnsatz_not_interactionSchrodinger`,
   `summedThreeStateAnsatz_not_interactionSchrodinger`).
3. Generalized finite Rabi frequency `finiteRabiFreqSq` and its large-$d$ limit
   `tendsto_finiteRabiFreqSq_atTop`, resonant 2nd-order ODE
   (`resonant_secondOrder_ode_of_threeStateODESol`), closed-form $N = 1$ Rabi solution
   (`resonantRabiSolA`, `resonantRabiSolBC`, `threeStateODESol_resonantRabiSol`,
   `interactionState_resonant_oneExcitation_eq`), and non-resonant 3rd-order ODE
   (`nonresonant_thirdOrder_ode_of_threeStateODESol`, `nonresonant_thirdOrder_poly_factor`).
4. Case 1 errata counterexamples (`eq28_line234_missing_I_ne`, `eq29_literal_missing_I_ne`).
5. General three-state ODE existence and joint standing non-vacuity
   (`exists_threeStateODESol_init`, `exists_standing_hypotheses_dynamics`).
-/

public section

namespace Papers.arxiv_2509_07215

open Complex Filter Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

/-! ### 1. Private Calculus and Inner-Product Helpers -/

private lemma hasDerivAt_inner_const_left {α : Type*} [Fintype α]
    (v : EuclideanSpace ℂ α) {u : ℝ → EuclideanSpace ℂ α} {u' : EuclideanSpace ℂ α} {t : ℝ}
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s : ℝ ↦ ⟪v, u s⟫_ℂ) ⟪v, u'⟫_ℂ t := by
  let L : EuclideanSpace ℂ α →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ ⟪v, w⟫_ℂ, map_add' := fun x y ↦ inner_add_right v x y
      map_smul' := fun r x ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl }
  exact (ContinuousLinearMap.mk L L.continuous_of_finiteDimensional).hasFDerivAt.comp_hasDerivAt
    t hu

private lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ ‖f s‖ ^ 2) (2 * ((starRingEnd ℂ (f t)) * f').re) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (f s).re ^ 2) (2 * (f t).re * f'.re) t :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2).congr_deriv (by simp)
  have him : HasDerivAt (fun s : ℝ ↦ (f s).im ^ 2) (2 * (f t).im * f'.im) t :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2).congr_deriv (by simp)
  have hfun : (fun s : ℝ ↦ ‖f s‖ ^ 2) = fun s : ℝ ↦ (f s).re ^ 2 + (f s).im ^ 2 :=
    funext fun s ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hfun]; convert hre.add him using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_euclideanNormSq {α : Type*} [Fintype α]
    {u : ℝ → EuclideanSpace ℂ α} {u' : EuclideanSpace ℂ α} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ ‖u s‖ ^ 2) (2 * (⟪u t, u'⟫_ℂ).re) t := by
  classical
  have hcoord (k : α) : HasDerivAt (fun s : ℝ ↦ (u s).ofLp k) (u'.ofLp k) t := by
    have heq : (fun s : ℝ ↦ (u s).ofLp k) = fun s ↦ ⟪EuclideanSpace.single k 1, u s⟫_ℂ :=
      funext fun s ↦ by rw [EuclideanSpace.inner_single_left]; simp
    rw [heq]; convert hasDerivAt_inner_const_left (EuclideanSpace.single k 1) hu using 1
    rw [EuclideanSpace.inner_single_left]; simp
  rw [show (fun s : ℝ ↦ ‖u s‖ ^ 2) = fun s ↦ ∑ k : α, ‖(u s).ofLp k‖ ^ 2 from
    funext fun s ↦ EuclideanSpace.norm_sq_eq _]
  convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_normSq_complex (hcoord k) using 1
  rw [← Finset.mul_sum, PiLp.inner_apply, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma inner_toEuclideanLin_left_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪M.toEuclideanLin u, v⟫_ℂ = ⟪u, Mᴴ.toEuclideanLin v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma herm_schrodinger_normSq_const {α : Type*} [Fintype α] [DecidableEq α]
    (H : ℝ → Matrix α α ℂ) (hH : ∀ s : ℝ, (H s).IsHermitian)
    {u : ℝ → EuclideanSpace ℂ α}
    (hu : ∀ s : ℝ, HasDerivAt u ((-Complex.I) • (H s).toEuclideanLin (u s)) s) (t : ℝ) :
    ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ ‖u r‖ ^ 2) 0 s := by
    have hconj : starRingEnd ℂ ⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ =
        ⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ := by
      rw [inner_conj_symm, inner_toEuclideanLin_left_eq, (hH s).eq]
    have him : (⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ).im = 0 := by
      have h' := congrArg Complex.im hconj; rw [Complex.conj_im] at h'; linarith
    convert hasDerivAt_euclideanNormSq (hu s) using 1
    rw [inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, him]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

private lemma hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (t : ℂ))) t := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul a).cexp

/-! ### 2. Three-State Coupled ODE System (`\label{diff_eqs}`, `main.tex:221-227`) -/

section ThreeStateODE

/-- Coupled three-state interaction rate $\kappa_{g, n} = g \sqrt{(n + 1)(1 - n / d)}$. -/
noncomputable def threeStateCoupling (d : ℕ) (g : ℝ) (n : ℕ) : ℝ :=
  g * Real.sqrt (((n : ℝ) + 1) * (1 - (n : ℝ) / (d : ℝ)))
/-- Definitional expansion of `threeStateCoupling`. -/
lemma threeStateCoupling_def (d : ℕ) (g : ℝ) (n : ℕ) :
    threeStateCoupling d g n = g * Real.sqrt (((n : ℝ) + 1) * (1 - (n : ℝ) / (d : ℝ))) := by rfl

/-- Equivalent form $\kappa_{g, n} = \frac{g}{\sqrt{d}}\sqrt{(n + 1)(d - n)}$ for $n \le d$. -/
theorem threeStateCoupling_eq_div_sqrt {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ d) (g : ℝ) :
    threeStateCoupling d g n =
      (g / Real.sqrt (d : ℝ)) * Real.sqrt (((n : ℝ) + 1) * ((d : ℝ) - (n : ℝ))) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdn : (0 : ℝ) ≤ (d : ℝ) - (n : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  rw [threeStateCoupling_def, show ((n : ℝ) + 1) * (1 - (n : ℝ) / (d : ℝ)) =
      (((n : ℝ) + 1) * ((d : ℝ) - (n : ℝ))) / (d : ℝ) by field_simp [hd0],
    Real.sqrt_div (mul_nonneg (by positivity) hdn), mul_div_assoc', div_mul_eq_mul_div]

private lemma threeStateCoupling_sq {d n : ℕ} (hn : n ≤ d) (g : ℝ) :
    threeStateCoupling d g n ^ 2 = g ^ 2 * ((n : ℝ) + 1) * (1 - (n : ℝ) / (d : ℝ)) := by
  have hnonneg : 0 ≤ ((n : ℝ) + 1) * (1 - (n : ℝ) / (d : ℝ)) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))).mpr (Nat.cast_le.mpr hn)
  rw [threeStateCoupling_def, mul_pow, Real.sq_sqrt hnonneg]; ring

private lemma threeStateCoupling_ne_zero {d n : ℕ} (hd : 1 ≤ d) (hn : n + 1 ≤ d)
    {g : ℝ} (hg : g ≠ 0) : (threeStateCoupling d g n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, threeStateCoupling_eq_div_sqrt hd (by omega)]
  have hdn : (0 : ℝ) < (d : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  exact mul_ne_zero (div_ne_zero hg (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne')
    (Real.sqrt_pos.mpr (mul_pos (by positivity) hdn)).ne'

/-- Coupled three-state interaction-picture ODE system (`\label{diff_eqs}`, `main.tex:221-227`). -/
def ThreeStateODESol (d nx ny : ℕ) (ωx ωy Ωa gx gy : ℝ) (A B C : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt A ((-Complex.I) * ((threeStateCoupling d gx nx : ℂ) *
        Complex.exp (Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (t : ℂ)) * B t +
      (threeStateCoupling d gy ny : ℂ) *
        Complex.exp (Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (t : ℂ)) * C t)) t ∧
    HasDerivAt B ((-Complex.I) * ((threeStateCoupling d gx nx : ℂ) *
        Complex.exp (-Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (t : ℂ)) * A t)) t ∧
    HasDerivAt C ((-Complex.I) * ((threeStateCoupling d gy ny : ℂ) *
        Complex.exp (-Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (t : ℂ)) * A t)) t

/-- Definitional characterization of `ThreeStateODESol`. -/
lemma threeStateODESol_def (d nx ny : ℕ) (ωx ωy Ωa gx gy : ℝ) (A B C : ℝ → ℂ) :
    ThreeStateODESol d nx ny ωx ωy Ωa gx gy A B C ↔
      ∀ t : ℝ,
        HasDerivAt A ((-Complex.I) * ((threeStateCoupling d gx nx : ℂ) *
            Complex.exp (Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (t : ℂ)) * B t +
          (threeStateCoupling d gy ny : ℂ) *
            Complex.exp (Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (t : ℂ)) * C t)) t ∧
        HasDerivAt B ((-Complex.I) * ((threeStateCoupling d gx nx : ℂ) *
            Complex.exp (-Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (t : ℂ)) * A t)) t ∧
        HasDerivAt C ((-Complex.I) * ((threeStateCoupling d gy ny : ℂ) *
            Complex.exp (-Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (t : ℂ)) * A t)) t :=
  Iff.rfl

/-- Probability conservation $|A(t)|^2 + |B(t)|^2 + |C(t)|^2 = |A(0)|^2 + |B(0)|^2 + |C(0)|^2$. -/
theorem threeStateODESol_norm_sq_const {d nx ny : ℕ} {ωx ωy Ωa gx gy : ℝ} {A B C : ℝ → ℂ}
    (hsol : ThreeStateODESol d nx ny ωx ωy Ωa gx gy A B C) (t : ℝ) :
    ‖A t‖ ^ 2 + ‖B t‖ ^ 2 + ‖C t‖ ^ 2 = ‖A 0‖ ^ 2 + ‖B 0‖ ^ 2 + ‖C 0‖ ^ 2 := by
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ ‖A r‖ ^ 2 + ‖B r‖ ^ 2 + ‖C r‖ ^ 2) 0 s := by
    obtain ⟨hA, hB, hC⟩ := (threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol s
    convert ((hasDerivAt_normSq_complex hA).add (hasDerivAt_normSq_complex hB)).add
      (hasDerivAt_normSq_complex hC) using 1
    set κx : ℂ := (threeStateCoupling d gx nx : ℂ)
    set κy : ℂ := (threeStateCoupling d gy ny : ℂ)
    set ex : ℂ := Complex.exp (Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (s : ℂ))
    set ey : ℂ := Complex.exp (Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (s : ℂ))
    have hex : Complex.exp (-Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (s : ℂ)) =
        starRingEnd ℂ ex := by dsimp only [ex]; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
    have hey : Complex.exp (-Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (s : ℂ)) =
        starRingEnd ℂ ey := by dsimp only [ey]; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
    rw [hex, hey]; set u := starRingEnd ℂ (A s) * ex * B s; set v := starRingEnd ℂ (A s) * ey * C s
    have hsum : starRingEnd ℂ (A s) * (-Complex.I * (κx * ex * B s + κy * ey * C s)) +
        starRingEnd ℂ (B s) * (-Complex.I * (κx * starRingEnd ℂ ex * A s)) +
        starRingEnd ℂ (C s) * (-Complex.I * (κy * starRingEnd ℂ ey * A s)) =
        (-Complex.I) * (κx * (u + starRingEnd ℂ u) + κy * (v + starRingEnd ℂ v)) := by
      have hu : starRingEnd ℂ u = starRingEnd ℂ (B s) * starRingEnd ℂ ex * A s := by simp [u]; ring
      have hv : starRingEnd ℂ v = starRingEnd ℂ (C s) * starRingEnd ℂ ey * A s := by simp [v]; ring
      rw [hu, hv]; ring
    have h1 : (κx * (u + starRingEnd ℂ u)).im = 0 := by simp [κx, Complex.add_im, Complex.conj_im]
    have h2 : (κy * (v + starRingEnd ℂ v)).im = 0 := by simp [κy, Complex.add_im, Complex.conj_im]
    rw [← mul_add, ← mul_add, ← Complex.add_re, ← Complex.add_re, hsum]
    simp [Complex.mul_re, h1, h2]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Three-state ansatz $A(t)\ket{j,n_x,n_y,e} + B(t)\ket{j,n_x+1,n_y,g} +
C(t)\ket{j,n_x,n_y+1,g}$. -/
noncomputable def threeStateAnsatzState (d nx ny : ℕ) (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d)
    (A B C : ℝ → ℂ) (t : ℝ) : FiniteTwoDimJCMSpace d :=
  A t • coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited +
    B t • coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround +
    C t • coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround
/-- Definitional expansion of `threeStateAnsatzState`. -/
lemma threeStateAnsatzState_def (d nx ny : ℕ) (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d)
    (A B C : ℝ → ℂ) (t : ℝ) :
    threeStateAnsatzState d nx ny hnx hny A B C t =
      A t • coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited +
        B t • coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround +
        C t • coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround := by rfl
/-- Coordinate evaluation of `threeStateAnsatzState`. -/
@[simp, grind =] lemma threeStateAnsatzState_apply (d nx ny : ℕ) (hnx : nx + 1 ≤ d)
    (hny : ny + 1 ≤ d) (A B C : ℝ → ℂ) (t : ℝ) (k : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (threeStateAnsatzState d nx ny hnx hny A B C t).ofLp k =
      (if k = ((⟨nx, by omega⟩, ⟨ny, by omega⟩), atomExcited) then A t else 0) +
      (if k = ((⟨nx + 1, by omega⟩, ⟨ny, by omega⟩), atomGround) then B t else 0) +
      (if k = ((⟨nx, by omega⟩, ⟨ny + 1, by omega⟩), atomGround) then C t else 0) := by
  simp [threeStateAnsatzState_def, coupledKet_apply]
/-- Every `threeStateAnsatzState` lies in `threeStateSpan d nx ny`. -/
lemma threeStateAnsatzState_mem_threeStateSpan (d nx ny : ℕ) (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d)
    (A B C : ℝ → ℂ) (t : ℝ) :
    threeStateAnsatzState d nx ny hnx hny A B C t ∈ threeStateSpan d nx ny :=
  (mem_threeStateSpan_iff hnx hny _).mpr
    ⟨A t, B t, C t, threeStateAnsatzState_def _ _ _ _ _ _ _ _ _⟩

end ThreeStateODE

/-! ### 3. Positive $N = 1$ Equivalence and Case 2 Refutation for $n \ge 1$ -/

section OneExcitationAndRefutation

private lemma norm_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    ‖coupledKet d nx ny s‖ = 1 :=
  (QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_coupledKet d nx ny s)

private lemma coupling_pred_eq {d : ℕ} (hd : 1 ≤ d) {u : Fin (d + 1)} (hu : 0 < (u : ℕ)) (g : ℝ) :
    ((g / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
        (Real.sqrt ((u : ℝ) * ((d - (u : ℕ) + 1 : ℕ) : ℝ)) : ℂ) =
      (threeStateCoupling d g ((u : ℕ) - 1) : ℂ) := by
  rw [← Complex.ofReal_mul, threeStateCoupling_eq_div_sqrt hd (by have := u.isLt; omega),
    Nat.cast_add, Nat.cast_one, Nat.cast_sub (by have := u.isLt; omega), Nat.cast_sub hu]
  congr 3; push_cast; ring

private lemma intPicture_coupledKet_atomExcited_coeff {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) (nx ny : ℕ) (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited) =
      ((threeStateCoupling d gx nx : ℂ) *
          Complex.exp (-Complex.I * (finiteDetuning d ωx Ωa nx : ℂ) * (t : ℂ))) •
        coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround +
      ((threeStateCoupling d gy ny : ℂ) *
          Complex.exp (-Complex.I * (finiteDetuning d ωy Ωa ny : ℂ) * (t : ℂ))) •
        coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround := by
  have hxlt : ((⟨nx, by omega⟩ : Fin (d + 1)) : ℕ) < d := by simp; omega
  have hylt : ((⟨ny, by omega⟩ : Fin (d + 1)) : ℕ) < d := by simp; omega
  rw [intPicture2JCHam_toEuclideanLin_coupledKet_atomExcited hd]
  simp only [hxlt, hylt, ↓reduceDIte]
  have hcx : ((gx / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
      (Real.sqrt (((nx : ℝ) + 1) * ((d - nx : ℕ) : ℝ)) : ℂ) = (threeStateCoupling d gx nx : ℂ) := by
    rw [← Complex.ofReal_mul, threeStateCoupling_eq_div_sqrt hd (by omega), Nat.cast_sub (by omega)]
  have hcy : ((gy / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
      (Real.sqrt (((ny : ℝ) + 1) * ((d - ny : ℕ) : ℝ)) : ℂ) = (threeStateCoupling d gy ny : ℂ) := by
    rw [← Complex.ofReal_mul, threeStateCoupling_eq_div_sqrt hd (by omega), Nat.cast_sub (by omega)]
  congr 2 <;> [rw [hcx]; rw [hcy]] <;> (congr 2; ring)

private lemma intPicture_coupledKet_atomGround_succ0 {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomGround) =
      ((threeStateCoupling d gx 0 : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωx Ωa 0 : ℂ) * (t : ℂ))) •
        coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited ∧
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (coupledKet d ⟨0, by omega⟩ ⟨1, by omega⟩ atomGround) =
      ((threeStateCoupling d gy 0 : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωy Ωa 0 : ℂ) * (t : ℂ))) •
        coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited := by
  have hcx := coupling_pred_eq hd (u := ⟨1, by omega⟩) (by simp) gx
  have hcy := coupling_pred_eq hd (u := ⟨1, by omega⟩) (by simp) gy
  simp only [Nat.cast_one, Nat.sub_self] at hcx hcy
  constructor
  · rw [intPicture2JCHam_toEuclideanLin_coupledKet_atomGround hd]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, add_zero,
      Nat.cast_one, Nat.sub_self, hcx]
    congr 3; ring
  · rw [intPicture2JCHam_toEuclideanLin_coupledKet_atomGround hd]
    simp only [lt_self_iff_false, Nat.zero_lt_succ, ↓reduceDIte, zero_add,
      Nat.cast_one, Nat.sub_self, hcy]
    congr 3; ring

/-- Positive $N = 1$ differential correspondence: solutions of `ThreeStateODESol d 0 0` solve
the interaction-picture Schrödinger equation. -/
theorem threeStateAnsatzState_zero_hasDerivAt {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy : ℝ) {A B C : ℝ → ℂ}
    (hsol : ThreeStateODESol d 0 0 ωx ωy Ωa gx gy A B C) (t : ℝ) :
    HasDerivAt (threeStateAnsatzState d 0 0 hd hd A B C)
      ((-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (threeStateAnsatzState d 0 0 hd hd A B C t)) t := by
  obtain ⟨hA, hB, hC⟩ := (threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol t
  obtain ⟨hgx, hgy⟩ := intPicture_coupledKet_atomGround_succ0 hd ωx ωy Ωa gx gy t
  let e1 := coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited
  let e2 := coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomGround
  let e3 := coupledKet d ⟨0, by omega⟩ ⟨1, by omega⟩ atomGround
  have hfun : threeStateAnsatzState d 0 0 hd hd A B C =
      ((fun s : ℝ ↦ A s • e1) + fun s : ℝ ↦ B s • e2) + fun s : ℝ ↦ C s • e3 :=
    funext fun s ↦ threeStateAnsatzState_def _ _ _ _ _ _ _ _ _
  refine (hfun.symm ▸ (((hA.smul_const e1).add (hB.smul_const e2)).add
    (hC.smul_const e3))).congr_deriv ?_
  rw [threeStateAnsatzState_def]
  simp only [map_add, map_smul, Nat.zero_add,
    intPicture_coupledKet_atomExcited_coeff hd ωx ωy Ωa gx gy t 0 0 hd hd, hgx, hgy]
  ext p
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2,
    e3]
  ring

/-- Positive $N = 1$ trajectory equivalence: `interactionState` from any initial
`threeStateAnsatzState` equals `threeStateAnsatzState` at all times $t$. -/
theorem interactionState_zero_eq_threeStateAnsatzState {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy : ℝ) {A B C : ℝ → ℂ}
    (hsol : ThreeStateODESol d 0 0 ωx ωy Ωa gx gy A B C) (t : ℝ) :
    interactionState d ωx ωy Ωa gx gy (threeStateAnsatzState d 0 0 hd hd A B C 0) t =
      threeStateAnsatzState d 0 0 hd hd A B C t := by
  let ψ₀ := threeStateAnsatzState d 0 0 hd hd A B C 0
  let u : ℝ → FiniteTwoDimJCMSpace d :=
    fun s ↦ interactionState d ωx ωy Ωa gx gy ψ₀ s - threeStateAnsatzState d 0 0 hd hd A B C s
  have hu (s : ℝ) : HasDerivAt u
      ((-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy s).toEuclideanLin (u s)) s := by
    convert (hasDerivAt_interactionState d ωx ωy Ωa gx gy ψ₀ s).sub
      (threeStateAnsatzState_zero_hasDerivAt hd ωx ωy Ωa gx gy hsol s) using 1
    simp only [u, map_sub, smul_sub]
  have hconst := herm_schrodinger_normSq_const (intPicture2JCHam d ωx ωy Ωa gx gy)
    (isHermitian_intPicture2JCHam d ωx ωy Ωa gx gy) hu t
  have hu0 : u 0 = 0 := by simp [u, ψ₀, interactionState_zero]
  rw [hu0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hconst
  exact sub_eq_zero.mp hconst

private lemma excitationSector_one_eq_threeStateSpan {d : ℕ} (hd : 1 ≤ d) :
    excitationSector d 1 = threeStateSpan d 0 0 := by
  refine le_antisymm ?_ (by simpa using threeStateSpan_le_excitationSector d 0 0)
  intro v hv; rw [mem_excitationSector_iff] at hv; rw [mem_threeStateSpan_iff hd hd]
  refine ⟨v.ofLp ((0, 0), atomExcited), v.ofLp ((⟨1, by omega⟩, 0), atomGround),
    v.ofLp ((0, ⟨1, by omega⟩), atomGround), ?_⟩
  ext ⟨⟨ix, iy⟩, is⟩
  have hcoord : ⟪(totalExcitationOp d).toEuclideanLin (coupledKet d ix iy is), v⟫_ℂ =
      ⟪coupledKet d ix iy is, v⟫_ℂ := by
    rw [inner_toEuclideanLin_left_eq, (isHermitian_totalExcitationOp d).eq]
    simpa using congrArg (fun w ↦ ⟪coupledKet d ix iy is, w⟫_ℂ) hv
  have hin (w : FiniteTwoDimJCMSpace d) : ⟪coupledKet d ix iy is, w⟫_ℂ = w.ofLp ((ix, iy), is) := by
    rw [coupledKet_def, EuclideanSpace.inner_single_left]; simp
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coupledKet_apply]
  rcases (show is = atomExcited ∨ is = atomGround from by fin_cases is <;> simp) with rfl | rfl
  · rw [totalExcitationOp_toEuclideanLin_coupledKet_atomExcited,
      inner_smul_left, hin] at hcoord
    have hmul : ((ix : ℂ) + (iy : ℂ)) * v.ofLp ((ix, iy), atomExcited) = 0 := by
      have hcoord' : ((ix : ℂ) + (iy : ℂ) + 1) * v.ofLp ((ix, iy), atomExcited) =
          v.ofLp ((ix, iy), atomExcited) := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoord
      linear_combination hcoord'
    rcases eq_or_ne ((ix : ℕ) + (iy : ℕ)) 0 with h0 | hne
    · have hx : ix = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hy : iy = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hx hy; simp
    · have hnz : (ix : ℂ) + (iy : ℂ) ≠ 0 := by exact_mod_cast hne
      have hv0 : v.ofLp ((ix, iy), atomExcited) = 0 := (mul_eq_zero.mp hmul).resolve_left hnz
      have hneq : ¬(ix = 0 ∧ iy = 0) := fun ⟨hx, hy⟩ ↦ hne (by simp [hx, hy])
      simp [hv0, hneq]
  · rw [totalExcitationOp_toEuclideanLin_coupledKet_atomGround,
      inner_smul_left, hin] at hcoord
    have hmul : (((ix : ℂ) + (iy : ℂ)) - 1) * v.ofLp ((ix, iy), atomGround) = 0 := by
      have hcoord' : ((ix : ℂ) + (iy : ℂ)) * v.ofLp ((ix, iy), atomGround) =
          v.ofLp ((ix, iy), atomGround) := by
        simpa [Nat.cast_add] using hcoord
      linear_combination hcoord'
    rcases eq_or_ne ((ix : ℕ) + (iy : ℕ)) 1 with h1 | hne
    · rcases show ((ix : ℕ) = 1 ∧ (iy : ℕ) = 0) ∨ ((ix : ℕ) = 0 ∧ (iy : ℕ) = 1) by omega with
        ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hix : ix = ⟨1, by omega⟩ := Fin.ext hx
        have hiy : iy = 0 := Fin.ext (by rw [Fin.val_zero]; exact hy)
        rw [hix, hiy]; simp
      · have hix : ix = 0 := Fin.ext (by rw [Fin.val_zero]; exact hx)
        have hiy : iy = ⟨1, by omega⟩ := Fin.ext hy
        rw [hix, hiy]; simp
    · have hnz : (ix : ℂ) + (iy : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hv0 : v.ofLp ((ix, iy), atomGround) = 0 := (mul_eq_zero.mp hmul).resolve_left hnz
      have hne1 : ¬(ix = ⟨1, by omega⟩ ∧ iy = 0) := fun ⟨hx, hy⟩ ↦ hne (by simp [hx, hy])
      have hne2 : ¬(ix = 0 ∧ iy = ⟨1, by omega⟩) := fun ⟨hx, hy⟩ ↦ hne (by simp [hx, hy])
      simp [hv0, hne1, hne2]

/-- Converse $N = 1$ equivalence: `interactionState` stays in `threeStateSpan d 0 0` and its
basis coordinates solve `ThreeStateODESol d 0 0`. -/
theorem threeStateODESol_zero_of_interactionState {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy : ℝ) {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : ψ₀ ∈ threeStateSpan d 0 0) :
    (∀ t : ℝ, interactionState d ωx ωy Ωa gx gy ψ₀ t ∈ threeStateSpan d 0 0) ∧
    let A : ℝ → ℂ := fun t ↦
      ⟪coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited,
        interactionState d ωx ωy Ωa gx gy ψ₀ t⟫_ℂ
    let B : ℝ → ℂ := fun t ↦
      ⟪coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomGround,
        interactionState d ωx ωy Ωa gx gy ψ₀ t⟫_ℂ
    let C : ℝ → ℂ := fun t ↦
      ⟪coupledKet d ⟨0, by omega⟩ ⟨1, by omega⟩ atomGround,
        interactionState d ωx ωy Ωa gx gy ψ₀ t⟫_ℂ
    (∀ t : ℝ, interactionState d ωx ωy Ωa gx gy ψ₀ t =
        threeStateAnsatzState d 0 0 hd hd A B C t) ∧
      ThreeStateODESol d 0 0 ωx ωy Ωa gx gy A B C := by
  have hmem (t : ℝ) : interactionState d ωx ωy Ωa gx gy ψ₀ t ∈ threeStateSpan d 0 0 := by
    rw [← excitationSector_one_eq_threeStateSpan hd]
    exact interactionState_mem_excitationSector d 1 ωx ωy Ωa gx gy
      (threeStateSpan_le_excitationSector d 0 0 hψ₀) t
  refine ⟨hmem, ?_⟩; dsimp only
  let e1 := coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited
  let e2 := coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomGround
  let e3 := coupledKet d ⟨0, by omega⟩ ⟨1, by omega⟩ atomGround
  have hdecomp (t : ℝ) : interactionState d ωx ωy Ωa gx gy ψ₀ t =
      threeStateAnsatzState d 0 0 hd hd
        (fun s ↦ ⟪e1, interactionState d ωx ωy Ωa gx gy ψ₀ s⟫_ℂ)
        (fun s ↦ ⟪e2, interactionState d ωx ωy Ωa gx gy ψ₀ s⟫_ℂ)
        (fun s ↦ ⟪e3, interactionState d ωx ωy Ωa gx gy ψ₀ s⟫_ℂ) t := by
    rcases (mem_threeStateSpan_iff hd hd _).mp (hmem t) with ⟨a, b, c, h⟩
    rw [threeStateAnsatzState_def, h]
    simp [e1, e2, e3, inner_add_right, inner_smul_right, norm_coupledKet]
  refine ⟨hdecomp, fun t ↦ ?_⟩
  have hdt := hasDerivAt_interactionState d ωx ωy Ωa gx gy ψ₀ t
  obtain ⟨he2, he3⟩ := intPicture_coupledKet_atomGround_succ0 hd ωx ωy Ωa gx gy t
  have he1 := intPicture_coupledKet_atomExcited_coeff hd ωx ωy Ωa gx gy t 0 0 hd hd
  refine ⟨?_, ?_, ?_⟩
  · convert hasDerivAt_inner_const_left e1 hdt using 1
    rw [hdecomp t, threeStateAnsatzState_def]
    simp only [map_add, map_smul, he1, he2, he3]
    simp [e1, e2, e3, inner_add_right, inner_smul_right, norm_coupledKet]; ring
  · convert hasDerivAt_inner_const_left e2 hdt using 1
    rw [hdecomp t, threeStateAnsatzState_def]
    simp only [map_add, map_smul, he1, he2, he3]
    simp [e1, e2, e3, inner_add_right, inner_smul_right, norm_coupledKet]; ring
  · convert hasDerivAt_inner_const_left e3 hdt using 1
    rw [hdecomp t, threeStateAnsatzState_def]
    simp only [map_add, map_smul, he1, he2, he3]
    simp [e1, e2, e3, inner_add_right, inner_smul_right, norm_coupledKet]; ring

private lemma inner_excited_intPicture_atomExcited_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) (wx wy nx ny : Fin (d + 1)) :
    ⟪coupledKet d wx wy atomExcited,
        (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
          (coupledKet d nx ny atomExcited)⟫_ℂ = 0 := by
  rw [intPicture2JCHam_toEuclideanLin_coupledKet_atomExcited hd]
  split_ifs <;> simp [inner_add_right, inner_smul_right]

private lemma inner_excited_intPicture_atomGround {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) (wx wy ux uy : Fin (d + 1)) :
    ⟪coupledKet d wx wy atomExcited,
        (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
          (coupledKet d ux uy atomGround)⟫_ℂ =
      (if 0 < (ux : ℕ) ∧ (wx : ℕ) = (ux : ℕ) - 1 ∧ wy = uy then
        (threeStateCoupling d gx ((ux : ℕ) - 1) : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωx Ωa ((ux : ℕ) - 1) : ℂ) * (t : ℂ))
      else 0) +
      (if 0 < (uy : ℕ) ∧ wx = ux ∧ (wy : ℕ) = (uy : ℕ) - 1 then
        (threeStateCoupling d gy ((uy : ℕ) - 1) : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωy Ωa ((uy : ℕ) - 1) : ℂ) * (t : ℂ))
      else 0) := by
  rw [intPicture2JCHam_toEuclideanLin_coupledKet_atomGround hd, inner_add_right]; congr 1
  · split_ifs with hux hw hw
    · rw [inner_smul_right, inner_coupledKet,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Fin.ext hw.2.1, hw.2.2, rfl⟩ h),
        mul_one, ← coupling_pred_eq hd hux gx]
      congr 2; ring
    · rw [inner_smul_right, inner_coupledKet,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hw ⟨hux, congrArg Fin.val h.1, h.2.1⟩)),
        mul_zero]
    · exact absurd hw.1 hux
    · rw [inner_zero_right]
  · split_ifs with huy hw hw
    · rw [inner_smul_right, inner_coupledKet,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hw.2.1, Fin.ext hw.2.2, rfl⟩ h),
        mul_one, ← coupling_pred_eq hd huy gy]
      congr 2; ring
    · rw [inner_smul_right, inner_coupledKet,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hw ⟨huy, h.1, congrArg Fin.val h.2.1⟩)),
        mul_zero]
    · exact absurd hw.1 huy
    · rw [inner_zero_right]

/-- Case 2 refutation of a single three-state block for $n_x + n_y \ge 1$ and any initial
values of $B(0), C(0)$ with $A(0) = 1$. -/
theorem threeStateAnsatz_not_interactionSchrodinger {d nx ny : ℕ} (hd : 1 ≤ d)
    (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d) (hn : 1 ≤ nx + ny)
    {ωx ωy Ωa gx gy : ℝ} (hgx : gx ≠ 0) (hgy : gy ≠ 0) {A B C : ℝ → ℂ}
    (hsol : ThreeStateODESol d nx ny ωx ωy Ωa gx gy A B C) (hA0 : A 0 = 1) :
    ¬ ∀ t : ℝ, HasDerivAt (threeStateAnsatzState d nx ny hnx hny A B C)
      ((-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (threeStateAnsatzState d nx ny hnx hny A B C t)) t := by
  intro hderiv; let ψ := threeStateAnsatzState d nx ny hnx hny A B C
  by_cases hnx_pos : 1 ≤ nx
  · let w := coupledKet d ⟨nx - 1, by omega⟩ ⟨ny + 1, by omega⟩ atomExcited
    have h0 (t : ℝ) : ⟪w, ψ t⟫_ℂ = 0 := by
      simp [ψ, w, threeStateAnsatzState_def, inner_add_right, inner_smul_right,
        show nx - 1 ≠ nx by omega]
    have hC0_all (t : ℝ) : C t = 0 := by
      have heq := (hasDerivAt_inner_const_left w (hderiv t)).unique
        ((funext h0).symm ▸ hasDerivAt_const t (0 : ℂ))
      rw [threeStateAnsatzState_def] at heq
      simp only [map_add, map_smul, inner_smul_right, inner_add_right, w,
        inner_excited_intPicture_atomExcited_eq_zero hd, inner_excited_intPicture_atomGround hd,
        Fin.ext_iff, show 0 < nx by omega, Nat.add_one_ne_self] at heq
      have hne0 : (-Complex.I) * (C t * ((threeStateCoupling d gx (nx - 1) : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωx Ωa (nx - 1) : ℂ) * (t : ℂ)))) = 0 := by
        simpa [show nx - 1 ≠ nx by omega, show nx - 1 ≠ nx + 1 by omega,
          show ny + 1 ≠ ny by omega] using heq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hne0).resolve_left
        (neg_ne_zero.mpr Complex.I_ne_zero))).resolve_right
        (mul_ne_zero (threeStateCoupling_ne_zero hd (by omega) hgx) (Complex.exp_ne_zero _))
    have hC0' := (show HasDerivAt C 0 0 from (funext hC0_all).symm ▸ hasDerivAt_const 0 0).unique
      ((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol 0).2.2
    simp only [hA0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hC0'
    exact absurd hC0'.symm (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (threeStateCoupling_ne_zero hd hny hgy))
  · have hny_pos : 1 ≤ ny := by omega
    let w := coupledKet d ⟨nx + 1, by omega⟩ ⟨ny - 1, by omega⟩ atomExcited
    have h0 (t : ℝ) : ⟪w, ψ t⟫_ℂ = 0 := by
      simp [ψ, w, threeStateAnsatzState_def, inner_add_right, inner_smul_right,
        show ny - 1 ≠ ny by omega]
    have hB0_all (t : ℝ) : B t = 0 := by
      have heq := (hasDerivAt_inner_const_left w (hderiv t)).unique
        ((funext h0).symm ▸ hasDerivAt_const t (0 : ℂ))
      rw [threeStateAnsatzState_def] at heq
      simp only [map_add, map_smul, inner_smul_right, inner_add_right, w,
        inner_excited_intPicture_atomExcited_eq_zero hd, inner_excited_intPicture_atomGround hd,
        Fin.ext_iff, show 0 < ny by omega] at heq
      have hne0 : (-Complex.I) * (B t * ((threeStateCoupling d gy (ny - 1) : ℂ) *
          Complex.exp (Complex.I * (finiteDetuning d ωy Ωa (ny - 1) : ℂ) * (t : ℂ)))) = 0 := by
        simpa [show ny - 1 ≠ ny by omega, show ny - 1 ≠ ny + 1 by omega,
          show nx + 1 ≠ nx by omega] using heq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hne0).resolve_left
        (neg_ne_zero.mpr Complex.I_ne_zero))).resolve_right
        (mul_ne_zero (threeStateCoupling_ne_zero hd (by omega) hgy) (Complex.exp_ne_zero _))
    have hB0' := (show HasDerivAt B 0 0 from (funext hB0_all).symm ▸ hasDerivAt_const 0 0).unique
      ((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol 0).2.1
    simp only [hA0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hB0'
    exact absurd hB0'.symm (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (threeStateCoupling_ne_zero hd hnx hgx))

/-- Case 2 refutation of the summed Eq. (26) + Eq. (27) ansatz at $n = 1$. -/
theorem summedThreeStateAnsatz_not_interactionSchrodinger {d : ℕ} (hd : 2 ≤ d)
    (ωx ωy Ωa gx gy : ℝ) (hgx : gx ≠ 0) (hgy : gy ≠ 0)
    (A₁₀ B₁₀ C₁₀ A₀₁ B₀₁ C₀₁ : ℝ → ℂ)
    (h10 : ThreeStateODESol d 1 0 ωx ωy Ωa gx gy A₁₀ B₁₀ C₁₀)
    (h01 : ThreeStateODESol d 0 1 ωx ωy Ωa gx gy A₀₁ B₀₁ C₀₁) :
    ¬ ∀ t : ℝ,
      threeStateAnsatzState d 1 0 (by omega) (by omega) A₁₀ B₁₀ C₁₀ t +
        threeStateAnsatzState d 0 1 (by omega) (by omega) A₀₁ B₀₁ C₀₁ t =
      interactionState d ωx ωy Ωa gx gy
        (coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomExcited) t := by
  intro heq_all; have hd1 : 1 ≤ d := by omega
  let e10 := coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomExcited
  let e01 := coupledKet d ⟨0, by omega⟩ ⟨1, by omega⟩ atomExcited
  let ψ : ℝ → FiniteTwoDimJCMSpace d := fun t ↦
    threeStateAnsatzState d 1 0 (by omega) (by omega) A₁₀ B₁₀ C₁₀ t +
      threeStateAnsatzState d 0 1 (by omega) (by omega) A₀₁ B₀₁ C₀₁ t
  have hA10_0 : A₁₀ 0 = 1 := by
    have h0 := congrArg (fun v ↦ ⟪e10, v⟫_ℂ) (heq_all 0)
    rw [interactionState_zero] at h0; dsimp only [ψ, e10] at h0
    simpa [threeStateAnsatzState_def, inner_add_right, inner_smul_right, norm_coupledKet] using h0
  have hC10_all (t : ℝ) : C₁₀ t = 0 := by
    have hfun_e01 : (fun s : ℝ ↦ ⟪e01, ψ s⟫_ℂ) = A₀₁ :=
      funext fun s ↦ by
        simp [ψ, e01, threeStateAnsatzState_def, inner_add_right, inner_smul_right, norm_coupledKet]
    have hphi : HasDerivAt (fun s : ℝ ↦ ⟪e01, ψ s⟫_ℂ)
        ⟪e01, (-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin (ψ t)⟫_ℂ t := by
      have heq_fn : (fun s : ℝ ↦ ⟪e01, ψ s⟫_ℂ) =
          fun s ↦ ⟪e01, interactionState d ωx ωy Ωa gx gy e10 s⟫_ℂ :=
        funext fun s ↦ by dsimp only [ψ, e10]; rw [heq_all s]
      rw [heq_fn]; dsimp only [ψ, e10]; rw [heq_all t]
      exact hasDerivAt_inner_const_left e01 (hasDerivAt_interactionState d ωx ωy Ωa gx gy e10 t)
    have hA01_deriv := ((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp h01 t).1
    rw [← hfun_e01] at hA01_deriv
    have huniq := hA01_deriv.unique hphi
    dsimp only [ψ] at huniq; rw [threeStateAnsatzState_def, threeStateAnsatzState_def] at huniq
    simp only [map_add, map_smul, inner_smul_right, inner_add_right, e01,
      inner_excited_intPicture_atomExcited_eq_zero hd1,
      inner_excited_intPicture_atomGround hd1, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_one_sub_one, Nat.reduceSub, Fin.ext_iff, Nat.zero_ne_one, Nat.one_ne_zero,
      false_and, and_false, and_true, ↓reduceIte, mul_zero, zero_add] at huniq
    have hc0 : (-Complex.I) * ((threeStateCoupling d gx 0 : ℂ) *
        Complex.exp (Complex.I * (finiteDetuning d ωx Ωa 0 : ℂ) * (t : ℂ)) * C₁₀ t) = 0 := by
      linear_combination -huniq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero))).resolve_left
      (mul_ne_zero (threeStateCoupling_ne_zero hd1 (by omega) hgx) (Complex.exp_ne_zero _))
  have hC0' := (show HasDerivAt C₁₀ 0 0 from (funext hC10_all).symm ▸ hasDerivAt_const 0 0).unique
    ((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp h10 0).2.2
  simp only [hA10_0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hC0'
  exact absurd hC0'.symm (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (threeStateCoupling_ne_zero hd1 (by omega) hgy))

end OneExcitationAndRefutation

/-! ### 4. Resonant 2nd-Order ODE, Closed-Form Rabi Evolution, and Non-Resonant 3rd-Order ODE -/

section HigherOrderODEsAndRabi

/-- Squared generalized finite Rabi frequency
$\Omega_m^2 = \Delta(m)^2 + 8 g^2 (m + 1)(1 - m / d)$ (`main.tex:234`). -/
noncomputable def finiteRabiFreqSq (d : ℕ) (ω Ωa g : ℝ) (m : ℕ) : ℝ :=
  (finiteDetuning d ω Ωa m) ^ 2 + 8 * g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ))
/-- Definitional expansion of `finiteRabiFreqSq`. -/
lemma finiteRabiFreqSq_def (d : ℕ) (ω Ωa g : ℝ) (m : ℕ) :
    finiteRabiFreqSq d ω Ωa g m =
      (finiteDetuning d ω Ωa m) ^ 2 + 8 * g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ)) := by
  rfl

/-- Asymptotic bosonic limit
$\lim_{d \to \infty} \Omega_m^2 = (\Omega_a - \omega)^2 + 8g^2(m+1)$. -/
theorem tendsto_finiteRabiFreqSq_atTop (ω Ωa g : ℝ) (m : ℕ) :
    Tendsto (fun d : ℕ ↦ finiteRabiFreqSq d ω Ωa g m) atTop
      (𝓝 ((Ωa - ω) ^ 2 + 8 * g ^ 2 * ((m : ℝ) + 1))) := by
  have hdet := (tendsto_finiteDetuning_atTop ω Ωa m).pow 2
  have hsub : Tendsto (fun d : ℕ ↦ 1 - (m : ℝ) / (d : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hrhs : Tendsto (fun d : ℕ ↦ 8 * g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ))) atTop
      (𝓝 (8 * g ^ 2 * ((m : ℝ) + 1))) := by
    simpa using (tendsto_const_nhds (x := 8 * g ^ 2 * ((m : ℝ) + 1))).mul hsub
  simpa only [finiteRabiFreqSq_def] using hdet.add hrhs

private lemma hasDerivAt_coupledModePhase (δ κ : ℝ) {A X : ℝ → ℂ} {t : ℝ}
    (hX : HasDerivAt X
      ((-Complex.I) * ((κ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ) * (t : ℂ)) * A t)) t) :
    HasDerivAt (fun s : ℝ ↦ (κ : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) * X s)
      (Complex.I * (δ : ℂ) *
          ((κ : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) * X t) -
        Complex.I * ((κ ^ 2 : ℝ) : ℂ) * A t) t := by
  have hexp : Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (δ : ℂ) * (t : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  convert ((hasDerivAt_cexp_mul (Complex.I * (δ : ℂ)) t).const_mul (κ : ℂ)).mul hX using 1
  push_cast; linear_combination Complex.I * (κ : ℂ) ^ 2 * A t * hexp

/-- Resonant second-order ODE (Eq. 28, `main.tex:232`) for $m \le d$. -/
theorem resonant_secondOrder_ode_of_threeStateODESol {d m : ℕ} (hm : m ≤ d)
    {ω Ωa g : ℝ} {A B C : ℝ → ℂ} (hsol : ThreeStateODESol d m m ω ω Ωa g g A B C) :
    ∃ A' A'' : ℝ → ℂ, (∀ t : ℝ, HasDerivAt A (A' t) t ∧ HasDerivAt A' (A'' t) t) ∧
      ∀ t : ℝ, A'' t - Complex.I * (finiteDetuning d ω Ωa m : ℂ) * A' t +
        ((2 * g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ)) : ℝ) : ℂ) * A t = 0 := by
  let δ := finiteDetuning d ω Ωa m; let κ := threeStateCoupling d g m
  let b : ℝ → ℂ := fun t ↦ (κ : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) * B t
  let c : ℝ → ℂ := fun t ↦ (κ : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) * C t
  let A' : ℝ → ℂ := fun t ↦ (-Complex.I) * (b t + c t)
  let A'' : ℝ → ℂ := fun t ↦ (δ : ℂ) * (b t + c t) - ((2 * κ ^ 2 : ℝ) : ℂ) * A t
  refine ⟨A', A'', fun t ↦ ⟨((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol t).1, ?_⟩,
    fun t ↦ ?_⟩
  · obtain ⟨_, hB, hC⟩ := (threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol t
    convert ((hasDerivAt_coupledModePhase δ κ hB).add
      (hasDerivAt_coupledModePhase δ κ hC)).const_mul (-Complex.I) using 1
    dsimp only [A'']; push_cast
    linear_combination ((δ : ℂ) * (b t + c t) - 2 * (κ : ℂ) ^ 2 * A t) * Complex.I_sq
  · rw [show 2 * g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ)) =
      2 * (g ^ 2 * ((m : ℝ) + 1) * (1 - (m : ℝ) / (d : ℝ))) by ring,
      ← threeStateCoupling_sq hm g]; dsimp only [A', A'']; push_cast
    linear_combination (δ : ℂ) * (b t + c t) * Complex.I_sq

/-- Closed-form excited-state amplitude $A(t)$ for the $N = 1$ resonant Rabi oscillation. -/
noncomputable def resonantRabiSolA (d : ℕ) (ω Ωa g t : ℝ) : ℂ :=
  let δ := finiteDetuning d ω Ωa 0; let Ω := Real.sqrt (finiteRabiFreqSq d ω Ωa g 0)
  Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
    (((Real.cos (Ω * t / 2) : ℝ) : ℂ) - Complex.I * ((δ / Ω : ℝ) : ℂ) *
      ((Real.sin (Ω * t / 2) : ℝ) : ℂ))
/-- Definitional expansion of `resonantRabiSolA`. -/
lemma resonantRabiSolA_def (d : ℕ) (ω Ωa g t : ℝ) :
    resonantRabiSolA d ω Ωa g t =
      let δ := finiteDetuning d ω Ωa 0; let Ω := Real.sqrt (finiteRabiFreqSq d ω Ωa g 0)
      Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
        (((Real.cos (Ω * t / 2) : ℝ) : ℂ) - Complex.I * ((δ / Ω : ℝ) : ℂ) *
          ((Real.sin (Ω * t / 2) : ℝ) : ℂ)) := by rfl

/-- Closed-form ground-state amplitude $B(t) = C(t)$ for the $N = 1$ resonant Rabi oscillation. -/
noncomputable def resonantRabiSolBC (d : ℕ) (ω Ωa g t : ℝ) : ℂ :=
  let δ := finiteDetuning d ω Ωa 0; let Ω := Real.sqrt (finiteRabiFreqSq d ω Ωa g 0)
  Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
    (-Complex.I * ((2 * g / Ω : ℝ) : ℂ) * ((Real.sin (Ω * t / 2) : ℝ) : ℂ))
/-- Definitional expansion of `resonantRabiSolBC`. -/
lemma resonantRabiSolBC_def (d : ℕ) (ω Ωa g t : ℝ) :
    resonantRabiSolBC d ω Ωa g t =
      let δ := finiteDetuning d ω Ωa 0; let Ω := Real.sqrt (finiteRabiFreqSq d ω Ωa g 0)
      Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
        (-Complex.I * ((2 * g / Ω : ℝ) : ℂ) * ((Real.sin (Ω * t / 2) : ℝ) : ℂ)) := by rfl

@[simp] private lemma resonantRabiSolA_zero (d : ℕ) (ω Ωa g : ℝ) :
    resonantRabiSolA d ω Ωa g 0 = 1 := by simp [resonantRabiSolA_def]
@[simp] private lemma resonantRabiSolBC_zero (d : ℕ) (ω Ωa g : ℝ) :
    resonantRabiSolBC d ω Ωa g 0 = 0 := by simp [resonantRabiSolBC_def]

/-- Closed-form Rabi amplitudes solve `ThreeStateODESol d 0 0 ω ω Ωa g g`. -/
theorem threeStateODESol_resonantRabiSol (d : ℕ) (ω Ωa g : ℝ) :
    ThreeStateODESol d 0 0 ω ω Ωa g g (resonantRabiSolA d ω Ωa g)
      (resonantRabiSolBC d ω Ωa g) (resonantRabiSolBC d ω Ωa g) := by
  intro t; let δ := finiteDetuning d ω Ωa 0; let Ω := Real.sqrt (finiteRabiFreqSq d ω Ωa g 0)
  have hκ0 : threeStateCoupling d g 0 = g := by simp [threeStateCoupling_def]
  have hΩsq : finiteRabiFreqSq d ω Ωa g 0 = δ ^ 2 + 8 * g ^ 2 := by
    simp [δ, finiteRabiFreqSq_def, finiteDetuning_def]
  have hΩ_sq : Ω ^ 2 = δ ^ 2 + 8 * g ^ 2 := by
    rw [show Ω = Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) from rfl,
      Real.sq_sqrt (by rw [hΩsq]; positivity), hΩsq]
  by_cases hΩ0 : Ω = 0
  · have hzero : δ ^ 2 + 8 * g ^ 2 = 0 := by rw [← hΩ_sq, hΩ0]; norm_num
    have hδ0 : δ = 0 := by nlinarith [sq_nonneg δ, sq_nonneg g]
    have hg0 : g = 0 := by nlinarith [sq_nonneg δ, sq_nonneg g]
    have hA : resonantRabiSolA d ω Ωa g = fun _ ↦ 1 := funext fun s ↦ by
      simp [resonantRabiSolA_def, show finiteDetuning d ω Ωa 0 = δ from rfl,
        show Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) = Ω from rfl, hδ0, hΩ0]
    have hBC : resonantRabiSolBC d ω Ωa g = fun _ ↦ 0 := funext fun s ↦ by
      simp [resonantRabiSolBC_def, hg0]
    rw [hA, hBC, hκ0, hg0]; simp [hasDerivAt_const]
  · have hhalf : HasDerivAt (fun s : ℝ ↦ Ω * s / 2) (Ω / 2) t :=
      (((hasDerivAt_id t).const_mul Ω).div_const 2).congr_deriv (by simp)
    have hcos := ((Real.hasDerivAt_cos (Ω * t / 2)).comp t hhalf).ofReal_comp
    have hsin := ((Real.hasDerivAt_sin (Ω * t / 2)).comp t hhalf).ofReal_comp
    have hexp_pos : Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (-Complex.I * (δ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ0
    have hΩ_sq_c : (Ω : ℂ) ^ 2 = (δ : ℂ) ^ 2 + 8 * (g : ℂ) ^ 2 := by exact_mod_cast hΩ_sq
    have hBC_fun : resonantRabiSolBC d ω Ωa g = fun s : ℝ ↦
        Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (s : ℂ)) *
          (-Complex.I * ((2 * g / Ω : ℝ) : ℂ) * ((Real.sin (Ω * s / 2) : ℝ) : ℂ)) :=
      funext fun s ↦ resonantRabiSolBC_def d ω Ωa g s
    have hA_fun : resonantRabiSolA d ω Ωa g = fun s : ℝ ↦
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (s : ℂ)) *
          (((Real.cos (Ω * s / 2) : ℝ) : ℂ) -
            Complex.I * ((δ / Ω : ℝ) : ℂ) * ((Real.sin (Ω * s / 2) : ℝ) : ℂ)) :=
      funext fun s ↦ resonantRabiSolA_def d ω Ωa g s
    have hBC : HasDerivAt (resonantRabiSolBC d ω Ωa g)
        ((-Complex.I) * ((threeStateCoupling d g 0 : ℂ) *
          Complex.exp (-Complex.I * (finiteDetuning d ω Ωa 0 : ℂ) * (t : ℂ)) *
          resonantRabiSolA d ω Ωa g t)) t := by
      rw [hBC_fun]
      convert (hasDerivAt_cexp_mul (-Complex.I * ((δ / 2 : ℝ) : ℂ)) t).mul
        (hsin.const_mul (-Complex.I * ((2 * g / Ω : ℝ) : ℂ))) using 1
      · rfl
      · rw [resonantRabiSolA_def, hκ0]
        change (-Complex.I) * ((g : ℂ) * Complex.exp (-Complex.I * (δ : ℂ) * (t : ℂ)) *
            (Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
              (((Real.cos (Ω * t / 2) : ℝ) : ℂ) - Complex.I * ((δ / Ω : ℝ) : ℂ) *
                ((Real.sin (Ω * t / 2) : ℝ) : ℂ)))) = _
        have hexp1 (x : ℂ) :
            (-Complex.I) * ((g : ℂ) * Complex.exp (-Complex.I * (δ : ℂ) * (t : ℂ)) *
              (Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) * x)) =
            (-Complex.I) * (g : ℂ) *
              Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) * x := by
          linear_combination (-Complex.I) * (g : ℂ) * x * hexp_neg
        rw [hexp1]; dsimp only [Function.comp_apply]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hΩc]; ring
    refine ⟨?_, hBC, hBC⟩
    rw [hA_fun]
    convert (hasDerivAt_cexp_mul (Complex.I * ((δ / 2 : ℝ) : ℂ)) t).mul
      (hcos.sub (hsin.const_mul (Complex.I * ((δ / Ω : ℝ) : ℂ)))) using 1
    · rfl
    · rw [resonantRabiSolBC_def, hκ0]
      change (-Complex.I) * ((g : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
          (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
            (-Complex.I * ((2 * g / Ω : ℝ) : ℂ) * ((Real.sin (Ω * t / 2) : ℝ) : ℂ))) +
        (g : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
          (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) *
            (-Complex.I * ((2 * g / Ω : ℝ) : ℂ) * ((Real.sin (Ω * t / 2) : ℝ) : ℂ)))) = _
      have hexp2 (x : ℂ) : (-Complex.I) *
          ((g : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
            (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) * x) +
          (g : ℂ) * Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
            (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) * x)) =
          (-Complex.I) * (2 * (g : ℂ) *
            Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ) * (t : ℂ)) * x) := by
        linear_combination (-Complex.I) * (2 * (g : ℂ) * x) * hexp_pos
      rw [hexp2]; dsimp only [Pi.sub_apply, Function.comp_apply]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
      field_simp [hΩc]; ring_nf; rw [Complex.I_sq, hΩ_sq_c]; ring

/-- Exact closed-form interaction-picture state in the $N = 1$ resonant sector. -/
theorem interactionState_resonant_oneExcitation_eq {d : ℕ} (hd : 1 ≤ d) (ω Ωa g t : ℝ) :
    interactionState d ω ω Ωa g g (coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited) t =
      threeStateAnsatzState d 0 0 hd hd (resonantRabiSolA d ω Ωa g)
        (resonantRabiSolBC d ω Ωa g) (resonantRabiSolBC d ω Ωa g) t := by
  have hinit : threeStateAnsatzState d 0 0 hd hd (resonantRabiSolA d ω Ωa g)
      (resonantRabiSolBC d ω Ωa g) (resonantRabiSolBC d ω Ωa g) 0 =
      coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited := by simp [threeStateAnsatzState_def]
  rw [← hinit]
  exact interactionState_zero_eq_threeStateAnsatzState hd ω ω Ωa g g
    (threeStateODESol_resonantRabiSol d ω Ωa g) t

/-- Case 1 counterexample refuting the missing $-\mathrm{i}$ factor in $\dot{\mathcal{B}}_n(t)$
at `main.tex:234` for $d = 1, m = 0, g = 1, t = 0$. -/
theorem eq28_line234_missing_I_ne :
    ∃ A B C : ℝ → ℂ, ThreeStateODESol 1 0 0 0 0 0 1 1 A B C ∧
      A 0 = 1 ∧ B 0 = 0 ∧ C 0 = 0 ∧
      ¬ HasDerivAt B
        ((1 : ℂ) * (Real.sqrt (((0 : ℝ) + 1) * (1 - (0 : ℝ) / (1 : ℝ))) : ℂ) *
          Complex.exp (-Complex.I * (finiteDetuning 1 0 0 0 : ℂ) * (0 : ℂ)) * A 0) 0 := by
  refine ⟨resonantRabiSolA 1 0 0 1, resonantRabiSolBC 1 0 0 1, resonantRabiSolBC 1 0 0 1,
    threeStateODESol_resonantRabiSol 1 0 0 1, resonantRabiSolA_zero 1 0 0 1,
    resonantRabiSolBC_zero 1 0 0 1, resonantRabiSolBC_zero 1 0 0 1, fun hlit ↦ ?_⟩
  have htrue := ((threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp
    (threeStateODESol_resonantRabiSol 1 0 0 1) 0).2.1
  have heq := hlit.unique htrue
  simp only [resonantRabiSolA_zero, mul_one, CharP.cast_eq_zero, zero_add, zero_div, sub_zero,
    Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, threeStateCoupling_def] at heq
  have him := congrArg Complex.im heq; norm_num at him

/-- Non-resonant third-order ODE (Eq. 29, `main.tex:239`) with the repaired $-\mathrm{i}$ factor
on the $A(t)$ term, for $n_x \le d$ and $n_y \le d$. -/
theorem nonresonant_thirdOrder_ode_of_threeStateODESol {d nx ny : ℕ}
    (hnx : nx ≤ d) (hny : ny ≤ d) {ωx ωy Ωa gx gy : ℝ} {A B C : ℝ → ℂ}
    (hsol : ThreeStateODESol d nx ny ωx ωy Ωa gx gy A B C) :
    ∃ A' A'' A''' : ℝ → ℂ,
      (∀ t : ℝ, HasDerivAt A (A' t) t ∧ HasDerivAt A' (A'' t) t ∧ HasDerivAt A'' (A''' t) t) ∧
      ∀ t : ℝ,
        A''' t - Complex.I *
            ((finiteDetuning d ωx Ωa nx + finiteDetuning d ωy Ωa ny : ℝ) : ℂ) * A'' t +
          ((gx ^ 2 * ((nx : ℝ) + 1) * (1 - (nx : ℝ) / (d : ℝ)) +
              gy ^ 2 * ((ny : ℝ) + 1) * (1 - (ny : ℝ) / (d : ℝ)) -
              finiteDetuning d ωx Ωa nx * finiteDetuning d ωy Ωa ny : ℝ) : ℂ) * A' t -
          Complex.I * ((gx ^ 2 * ((nx : ℝ) + 1) * (1 - (nx : ℝ) / (d : ℝ)) *
              finiteDetuning d ωy Ωa ny +
              gy ^ 2 * ((ny : ℝ) + 1) * (1 - (ny : ℝ) / (d : ℝ)) *
              finiteDetuning d ωx Ωa nx : ℝ) : ℂ) * A t = 0 := by
  let δx := finiteDetuning d ωx Ωa nx; let δy := finiteDetuning d ωy Ωa ny
  let κx := threeStateCoupling d gx nx; let κy := threeStateCoupling d gy ny
  let b : ℝ → ℂ := fun t ↦ (κx : ℂ) * Complex.exp (Complex.I * (δx : ℂ) * (t : ℂ)) * B t
  let c : ℝ → ℂ := fun t ↦ (κy : ℂ) * Complex.exp (Complex.I * (δy : ℂ) * (t : ℂ)) * C t
  let A' : ℝ → ℂ := fun t ↦ (-Complex.I) * (b t + c t)
  let A'' : ℝ → ℂ := fun t ↦ (δx : ℂ) * b t + (δy : ℂ) * c t - ((κx ^ 2 + κy ^ 2 : ℝ) : ℂ) * A t
  let A''' : ℝ → ℂ := fun t ↦ Complex.I * ((δx ^ 2 : ℝ) : ℂ) * b t +
    Complex.I * ((δy ^ 2 : ℝ) : ℂ) * c t -
    Complex.I * ((κx ^ 2 * δx + κy ^ 2 * δy : ℝ) : ℂ) * A t -
    ((κx ^ 2 + κy ^ 2 : ℝ) : ℂ) * A' t
  refine ⟨A', A'', A''', fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hA, hB, hC⟩ := (threeStateODESol_def _ _ _ _ _ _ _ _ _ _ _).mp hsol t
    have hb := hasDerivAt_coupledModePhase δx κx hB
    have hc := hasDerivAt_coupledModePhase δy κy hC
    refine ⟨hA, ?_, ?_⟩
    · convert (hb.add hc).const_mul (-Complex.I) using 1; dsimp only [A'']; push_cast
      linear_combination ((δx : ℂ) * b t + (δy : ℂ) * c t -
        ((κx : ℂ) ^ 2 + (κy : ℂ) ^ 2) * A t) * Complex.I_sq
    · convert ((hb.const_mul (δx : ℂ)).add (hc.const_mul (δy : ℂ))).sub
        (hA.const_mul ((κx ^ 2 + κy ^ 2 : ℝ) : ℂ)) using 1
      dsimp only [A''', A']; push_cast; ring
  · rw [← threeStateCoupling_sq hnx gx, ← threeStateCoupling_sq hny gy]
    dsimp only [A', A'', A''', δx, δy, κx, κy]; push_cast; ring

/-- Factorization of Eq. (29)'s characteristic polynomial at perfect resonance. -/
theorem nonresonant_thirdOrder_poly_factor (r : ℂ) (δ κ : ℝ) :
    r ^ 3 - Complex.I * ((δ + δ : ℝ) : ℂ) * r ^ 2 +
        ((κ ^ 2 + κ ^ 2 - δ * δ : ℝ) : ℂ) * r -
        Complex.I * ((κ ^ 2 * δ + κ ^ 2 * δ : ℝ) : ℂ) =
      (r - Complex.I * (δ : ℂ)) *
        (r ^ 2 - Complex.I * (δ : ℂ) * r + ((2 * κ ^ 2 : ℝ) : ℂ)) := by
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Case 1 counterexample refuting literal Eq. (29) (`main.tex:239`) missing $-\mathrm{i}$
on $A$. -/
theorem eq29_literal_missing_I_ne :
    ∃ A B C A' A'' A''' : ℝ → ℂ,
      ThreeStateODESol 1 0 0 2 1 0 1 1 A B C ∧
      A 0 = 1 ∧ B 0 = 0 ∧ C 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt A (A' t) t ∧ HasDerivAt A' (A'' t) t ∧ HasDerivAt A'' (A''' t) t) ∧
      A''' 0 - Complex.I *
          ((finiteDetuning 1 2 0 0 + finiteDetuning 1 1 0 0 : ℝ) : ℂ) * A'' 0 +
        (((1 : ℝ) ^ 2 * ((0 : ℝ) + 1) * (1 - (0 : ℝ) / (1 : ℝ)) +
            (1 : ℝ) ^ 2 * ((0 : ℝ) + 1) * (1 - (0 : ℝ) / (1 : ℝ)) -
            finiteDetuning 1 2 0 0 * finiteDetuning 1 1 0 0 : ℝ) : ℂ) * A' 0 +
        (((1 : ℝ) ^ 2 * ((0 : ℝ) + 1) * (1 - (0 : ℝ) / (1 : ℝ)) * finiteDetuning 1 1 0 0 +
            (1 : ℝ) ^ 2 * ((0 : ℝ) + 1) * (1 - (0 : ℝ) / (1 : ℝ)) *
              finiteDetuning 1 2 0 0 : ℝ) : ℂ) * A 0 ≠ 0 := by
  let ψ₀ : FiniteTwoDimJCMSpace 1 := coupledKet 1 0 0 atomExcited
  have hψ₀ : ψ₀ ∈ threeStateSpan 1 0 0 :=
    (mem_threeStateSpan_iff le_rfl le_rfl _).mpr ⟨1, 0, 0, by simp [ψ₀]⟩
  obtain ⟨_, _, hsol⟩ := threeStateODESol_zero_of_interactionState le_rfl 2 1 0 1 1 hψ₀
  obtain ⟨A', A'', A''', hderivs, heq⟩ :=
    nonresonant_thirdOrder_ode_of_threeStateODESol (Nat.zero_le 1) (Nat.zero_le 1) hsol
  have hA0 : ⟪coupledKet 1 ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited,
      interactionState 1 2 1 0 1 1 ψ₀ 0⟫_ℂ = 1 := by
    simp [ψ₀, interactionState_zero, norm_coupledKet]
  have hB0 : ⟪coupledKet 1 ⟨1, by omega⟩ ⟨0, by omega⟩ atomGround,
      interactionState 1 2 1 0 1 1 ψ₀ 0⟫_ℂ = 0 := by
    simp [ψ₀, interactionState_zero]
  have hC0 : ⟪coupledKet 1 ⟨0, by omega⟩ ⟨1, by omega⟩ atomGround,
      interactionState 1 2 1 0 1 1 ψ₀ 0⟫_ℂ = 0 := by
    simp [ψ₀, interactionState_zero]
  refine ⟨_, _, _, A', A'', A''', hsol, hA0, hB0, hC0, hderivs, fun hlit ↦ ?_⟩
  have hdiff := congrArg₂ (· - ·) hlit (heq 0)
  simp only [sub_zero, finiteDetuning_def] at hdiff
  rw [hA0] at hdiff; norm_num at hdiff; ring_nf at hdiff
  have him := congrArg Complex.im hdiff; norm_num at him

end HigherOrderODEsAndRabi

/-! ### 5. General Three-State ODE Existence and Joint Standing Non-Vacuity -/

section ThreeStateODEExistence

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- General existence of a global solution `(A, B, C)` to `ThreeStateODESol` with initial
conditions `A 0 = 1`, `B 0 = 0`, `C 0 = 0` for arbitrary real parameters. -/
theorem exists_threeStateODESol_init (d nx ny : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    ∃ A B C : ℝ → ℂ, ThreeStateODESol d nx ny ωx ωy Ωa gx gy A B C ∧
      A 0 = 1 ∧ B 0 = 0 ∧ C 0 = 0 := by
  let δx := finiteDetuning d ωx Ωa nx
  let δy := finiteDetuning d ωy Ωa ny
  let κx := threeStateCoupling d gx nx
  let κy := threeStateCoupling d gy ny
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (if κx = 0 then 0 else -Complex.I)
    else if i = 0 ∧ j = 2 then (if κy = 0 then 0 else -Complex.I)
    else if i = 1 ∧ j = 0 then (-Complex.I) * (κx : ℂ) ^ 2
    else if i = 1 ∧ j = 1 then Complex.I * (δx : ℂ)
    else if i = 2 ∧ j = 0 then (-Complex.I) * (κy : ℂ) ^ 2
    else if i = 2 ∧ j = 2 then Complex.I * (δy : ℂ)
    else 0
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦ NormedSpace.exp (t • M)
  let A : ℝ → ℂ := fun t ↦ E t 0 0
  let b : ℝ → ℂ := fun t ↦ E t 1 0
  let c : ℝ → ℂ := fun t ↦ E t 2 0
  let B : ℝ → ℂ := fun t ↦
    if κx = 0 then 0
    else ((κx⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (δx : ℂ) * (t : ℂ)) * b t
  let C : ℝ → ℂ := fun t ↦
    if κy = 0 then 0
    else ((κy⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (δy : ℂ) * (t : ℂ)) * c t
  have hE (i : Fin 3) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ E s i 0) ((M * E t) i 0) t :=
    ({ toLinearMap := Matrix.entryLinearMap ℝ ℂ i 0
       cont := continuous_id.matrix_elem i 0 } :
      Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t)
  have hE0 : E 0 = 1 := by simp [E]
  refine ⟨A, B, C, fun t ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (hE 0 t).congr_deriv ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hx : M 0 1 * b t =
        (-Complex.I) * ((κx : ℂ) * Complex.exp (Complex.I * (δx : ℂ) * (t : ℂ)) * B t) := by
      by_cases hkx : κx = 0
      · simp [M, B, hkx]
      · simp only [M, B, hkx, ↓reduceIte, Complex.ofReal_inv]
        have hexp : Complex.exp (Complex.I * (δx : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (δx : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have hkx_c : (κx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkx
        calc (-Complex.I) * b t
          _ = (-Complex.I) * ((κx : ℂ) * (κx : ℂ)⁻¹) *
                (Complex.exp (Complex.I * (δx : ℂ) * (t : ℂ)) *
                  Complex.exp (-Complex.I * (δx : ℂ) * (t : ℂ))) * b t := by
              rw [mul_inv_cancel₀ hkx_c, hexp, mul_one, mul_one]
          _ = (-Complex.I) * ((κx : ℂ) * Complex.exp (Complex.I * (δx : ℂ) * (t : ℂ)) *
                ((κx : ℂ)⁻¹ * Complex.exp (-Complex.I * (δx : ℂ) * (t : ℂ)) * b t)) := by ring
    have hy : M 0 2 * c t =
        (-Complex.I) * ((κy : ℂ) * Complex.exp (Complex.I * (δy : ℂ) * (t : ℂ)) * C t) := by
      by_cases hky : κy = 0
      · simp [M, C, hky]
      · simp only [M, C, hky, ↓reduceIte, Complex.ofReal_inv]
        have hexp : Complex.exp (Complex.I * (δy : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (δy : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have hky_c : (κy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hky
        calc (-Complex.I) * c t
          _ = (-Complex.I) * ((κy : ℂ) * (κy : ℂ)⁻¹) *
                (Complex.exp (Complex.I * (δy : ℂ) * (t : ℂ)) *
                  Complex.exp (-Complex.I * (δy : ℂ) * (t : ℂ))) * c t := by
              rw [mul_inv_cancel₀ hky_c, hexp, mul_one, mul_one]
          _ = (-Complex.I) * ((κy : ℂ) * Complex.exp (Complex.I * (δy : ℂ) * (t : ℂ)) *
                ((κy : ℂ)⁻¹ * Complex.exp (-Complex.I * (δy : ℂ) * (t : ℂ)) * c t)) := by ring
    have h00 : M 0 0 = 0 := by simp [M]
    change M 0 0 * A t + M 0 1 * b t + M 0 2 * c t = _
    rw [h00, zero_mul, zero_add, hx, hy, ← mul_add]
  · by_cases hkx : κx = 0
    · have hBf : B = fun _ ↦ 0 := funext fun s ↦ by simp [B, hkx]
      rw [hBf]; simp [κx, hkx, hasDerivAt_const]
    · have hBf : B = fun s : ℝ ↦
          ((κx⁻¹ : ℝ) : ℂ) * Complex.exp ((-Complex.I * (δx : ℂ)) * (s : ℂ)) * b s :=
        funext fun s ↦ by simp only [B, hkx, ↓reduceIte, mul_assoc]
      rw [hBf]
      convert ((hasDerivAt_cexp_mul (-Complex.I * (δx : ℂ)) t).const_mul ((κx⁻¹ : ℝ) : ℂ)).mul
        (hE 1 t) using 1
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have h10 : M 1 0 = (-Complex.I) * (κx : ℂ) ^ 2 := by simp [M]
      have h11 : M 1 1 = Complex.I * (δx : ℂ) := by simp [M]
      have h12 : M 1 2 = 0 := by simp [M]
      have hkxc : (κx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkx
      change (-Complex.I) * ((κx : ℂ) * Complex.exp (-Complex.I * (δx : ℂ) * (t : ℂ)) * A t) =
        ((κx⁻¹ : ℝ) : ℂ) * ((-Complex.I * (δx : ℂ)) *
          Complex.exp ((-Complex.I * (δx : ℂ)) * (t : ℂ))) * b t +
        ((κx⁻¹ : ℝ) : ℂ) * Complex.exp ((-Complex.I * (δx : ℂ)) * (t : ℂ)) *
          (M 1 0 * A t + M 1 1 * b t + M 1 2 * c t)
      rw [h10, h11, h12, zero_mul, add_zero, Complex.ofReal_inv,
        show (-Complex.I * (δx : ℂ)) * (t : ℂ) = -Complex.I * (δx : ℂ) * (t : ℂ) by ring]
      field_simp [hkxc]; ring
  · by_cases hky : κy = 0
    · have hCf : C = fun _ ↦ 0 := funext fun s ↦ by simp [C, hky]
      rw [hCf]; simp [κy, hky, hasDerivAt_const]
    · have hCf : C = fun s : ℝ ↦
          ((κy⁻¹ : ℝ) : ℂ) * Complex.exp ((-Complex.I * (δy : ℂ)) * (s : ℂ)) * c s :=
        funext fun s ↦ by simp only [C, hky, ↓reduceIte, mul_assoc]
      rw [hCf]
      convert ((hasDerivAt_cexp_mul (-Complex.I * (δy : ℂ)) t).const_mul ((κy⁻¹ : ℝ) : ℂ)).mul
        (hE 2 t) using 1
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have h20 : M 2 0 = (-Complex.I) * (κy : ℂ) ^ 2 := by simp [M]
      have h21 : M 2 1 = 0 := by simp [M]
      have h22 : M 2 2 = Complex.I * (δy : ℂ) := by simp [M]
      have hkyc : (κy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hky
      change (-Complex.I) * ((κy : ℂ) * Complex.exp (-Complex.I * (δy : ℂ) * (t : ℂ)) * A t) =
        ((κy⁻¹ : ℝ) : ℂ) * ((-Complex.I * (δy : ℂ)) *
          Complex.exp ((-Complex.I * (δy : ℂ)) * (t : ℂ))) * c t +
        ((κy⁻¹ : ℝ) : ℂ) * Complex.exp ((-Complex.I * (δy : ℂ)) * (t : ℂ)) *
          (M 2 0 * A t + M 2 1 * b t + M 2 2 * c t)
      rw [h20, h21, h22, zero_mul, add_zero, Complex.ofReal_inv,
        show (-Complex.I * (δy : ℂ)) * (t : ℂ) = -Complex.I * (δy : ℂ) * (t : ℂ) by ring]
      field_simp [hkyc]; ring
  · simp [A, hE0]
  · simp [B, b, hE0]
  · simp [C, c, hE0]

/-- Joint non-vacuity witness showing that the standing parameters `d = 2, ωx = 2, ωy = 1,
Ωa = 1, gx = 1, gy = 1` simultaneously satisfy positivity, index bounds, `ThreeStateODESol`
solvability with `A 0 = 1, B 0 = 0, C 0 = 0`, and both Case 2 dynamical refutations. -/
theorem exists_standing_hypotheses_dynamics :
    ∃ (d : ℕ) (hd : 2 ≤ d) (ωx ωy Ωa gx gy : ℝ),
      1 ≤ d ∧ 0 < ωx ∧ 0 < ωy ∧ 0 < Ωa ∧ gx ≠ 0 ∧ gy ≠ 0 ∧
      (∃ A B C : ℝ → ℂ, ThreeStateODESol d 1 0 ωx ωy Ωa gx gy A B C ∧
        A 0 = 1 ∧ B 0 = 0 ∧ C 0 = 0 ∧
        ¬ ∀ t : ℝ, HasDerivAt (threeStateAnsatzState d 1 0 (by omega) (by omega) A B C)
          ((-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
            (threeStateAnsatzState d 1 0 (by omega) (by omega) A B C t)) t) ∧
      (∃ A₁₀ B₁₀ C₁₀ A₀₁ B₀₁ C₀₁ : ℝ → ℂ,
        ThreeStateODESol d 1 0 ωx ωy Ωa gx gy A₁₀ B₁₀ C₁₀ ∧
        A₁₀ 0 = 1 ∧ B₁₀ 0 = 0 ∧ C₁₀ 0 = 0 ∧
        ThreeStateODESol d 0 1 ωx ωy Ωa gx gy A₀₁ B₀₁ C₀₁ ∧
        A₀₁ 0 = 1 ∧ B₀₁ 0 = 0 ∧ C₀₁ 0 = 0 ∧
        ¬ ∀ t : ℝ,
          threeStateAnsatzState d 1 0 (by omega) (by omega) A₁₀ B₁₀ C₁₀ t +
            threeStateAnsatzState d 0 1 (by omega) (by omega) A₀₁ B₀₁ C₀₁ t =
          interactionState d ωx ωy Ωa gx gy
            (coupledKet d ⟨1, by omega⟩ ⟨0, by omega⟩ atomExcited) t) := by
  obtain ⟨A, B, C, h10, hA0, hB0, hC0⟩ := exists_threeStateODESol_init 2 1 0 2 1 1 1 1
  obtain ⟨A', B', C', h01, hA0', hB0', hC0'⟩ := exists_threeStateODESol_init 2 0 1 2 1 1 1 1
  refine ⟨2, le_rfl, 2, 1, 1, 1, 1, by omega, by norm_num, one_pos, one_pos, one_ne_zero,
    one_ne_zero, ?_, ?_⟩
  · exact ⟨A, B, C, h10, hA0, hB0, hC0,
      threeStateAnsatz_not_interactionSchrodinger (by omega) le_rfl (by omega) (by omega)
        one_ne_zero one_ne_zero h10 hA0⟩
  · exact ⟨A, B, C, A', B', C', h10, hA0, hB0, hC0, h01, hA0', hB0', hC0',
      summedThreeStateAnsatz_not_interactionSchrodinger le_rfl 2 1 1 1 1 one_ne_zero one_ne_zero
        A B C A' B' C' h10 h01⟩

end ThreeStateODEExistence

end Papers.arxiv_2509_07215
