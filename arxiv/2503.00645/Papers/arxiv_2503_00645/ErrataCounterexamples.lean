module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.SHOLibrary
public import Papers.arxiv_2503_00645.HenonHeilesLax
public import Papers.arxiv_2503_00645.KdVWeakLax
public import Papers.arxiv_2503_00645.NLSWeakLax

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2503.00645v1`

This module provides compiling counterexamples on genuine mathematical carriers demonstrating
that the literal printed formulas in eight places of Adriazola, Zhu, Kevrekidis, and Aceves,
*Computer Assisted Discovery of Integrability via SILO: Sparse Identification of Lax Operators*
(`arXiv:2503.00645v1`), do not hold as written without the minor algebraic/sign adjustments
documented in `README.md#formalization-notes`:

1. **`eq:SecondSHOLax` (`main.tex:173-180`)**: `P₂ = [[0, -ω/(2b)], [2ω/b, 0]]` fails
   `dL₂/dt = [L₂, P₂]` along `(q(t), p(t)) = (cos t, -sin t)` (`m = ω = a = b = 1`).
2. **`eq:SmallSHOTrace` (`main.tex:226`)**: `tr(L̃^2)` at `(1, 0, 1, 0, 1, 1)` equals `8`, whereas
   `2((ξ₁^2 + ξ₂^2)q^2 + (ξ₃^2 + ξ₄^2)p^2 + (ξ₁ξ₃ + ξ₂ξ₄)qp)` equals `6`.
3. **1-DOF general potential Lax partner (`main.tex:307-315`)**: `P = skewTwo (V'(q) / √(2 V(q)))`
   (without the `1 / 2` factor) fails `dL/dt = [L, P]` for `V(q) = q^2 / 2` along
   `(cos t, -sin t)`.
4. **Integrable Hénon–Heiles Lax blocks (`main.tex:342-358`)**: unhalved diagonals `p_y ∓ p_x` in
   `L₁, L₂` fail `dL₁/dt = [L₁, P₁]` for `A = B = 1, ε = 1/3, k = 0` along the solution
   `(x(t), y(t), px(t), py(t)) = (0, -1 + t, 0, 1)` at `t = 0`.
5. **Weak KdV dispersive sign (`eq:weak_kdv`, `main.tex:592`)**: for `α = β = δ = 1, ε = 0` and
   compactly supported smooth `u(x) = x^3 b(x) ∈ H^4(ℝ)` with `u_t = -u_{xxx}`, the weak Lax
   equation holds for all `φ ∈ 𝓢(ℝ, ℝ)`, whereas `u_t(0) + (ε - δ) u_{xxx}(0) = -12 ≠ 0`.
6. **Sparsest weak NLS equation sign (`thm:weakNLS2`, `main.tex:774`)**: for `α = β = 1, γ = 0`
   and compactly supported smooth `ψ(x) = x^2 b(x) ∈ H^3(ℝ; ℂ)` with `ψ_t = -i ψ_{xx}`, the weak
   Lax equation holds for all `u, v ∈ 𝓢(ℝ, ℂ)`, whereas `i ψ_t(0) = 2 ≠ -2 = -β ψ_{xx}(0)`.
7. **Rescaled KdV coefficient sign (`main.tex:544-548`)**: the printed `(c, d, e) = (4, 6, -3)`
   fails `KDVFiveParamScaling 1 (-1) 4 6 (-3)` and fails `[L, P] w = (u_{xxx} - 6 u u_x) w`
   at `u(x) = x + 1, w(x) = 1, x = 0` (uniqueness forces `d = -6`).
8. **Focusing NLS Hamiltonian sign (`eq:NLSHam`, `main.tex:647, 661-662`)**: the printed positive
   quartic coefficient `1 / (1 - p^2)` (for `0 < p < 1`) yields variational gradients conflicting
   with both `eq:NLS` and the conjugate gradient printed at `main.tex:661`.
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap Matrix

public section

noncomputable section

/-! ### 1. Counterexample to Literal `eq:SecondSHOLax` (`main.tex:173-180`) -/

/-- Literal printed companion matrix `P₂ = [[0, -w/(2b)], [2w/b, 0]]` in `eq:SecondSHOLax`. -/
def shoSecondPPrinted (b w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -w / (2 * b); 2 * w / b, 0]

/-- Along the exact SHO trajectory `q(t) = cos t`, `p(t) = -sin t` (`m = 1, ω = 1`), the literal
printed pair `(shoSecondL 1 1 1, shoSecondPPrinted 1 1)` fails `L₂'(0) = [L₂(0), P₂]`. -/
theorem erratum_shoSecond_printed_not_laxPair :
    IsSHOSolution 1 1 (fun s ↦ Real.cos s) (fun s ↦ -1 * 1 * Real.sin s) 0 ∧
      ¬ Matrix.IsLaxPairAt
        (fun s ↦ shoSecondL 1 1 1 (Real.cos s) (-1 * 1 * Real.sin s))
        (fun _ ↦ shoSecondPPrinted 1 1) 0 := by
  refine ⟨by simpa using isSHOSolution_cos_sin one_ne_zero 1 0, fun hLP ↦ ?_⟩
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at hLP
  have h10 := hLP 1 0
  have hderiv : HasDerivAt
      (fun s ↦ shoSecondL 1 1 1 (Real.cos s) (-1 * 1 * Real.sin s) 1 0) (-1) 0 := by
    have hfun : (fun s ↦ shoSecondL 1 1 1 (Real.cos s) (-1 * 1 * Real.sin s) 1 0) =
        fun s ↦ -Real.sin s := by
      ext s
      simp [shoSecondL_one_zero]
    rw [hfun]
    convert (Real.hasDerivAt_sin 0).neg using 1
    simp
  have heq := hderiv.unique h10
  simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    shoSecondL_one_zero, shoSecondL_one_one, shoSecondPPrinted] at heq
  norm_num at heq

/-! ### 2. Counterexample to Literal `eq:SmallSHOTrace` (`main.tex:226`) -/

/-- At `(ξ₁, ξ₂, ξ₃, ξ₄, q, p) = (1, 0, 1, 0, 1, 1)`, `tr(L̃^2) = 8`, whereas the printed
formula `2((ξ₁^2 + ξ₂^2)q^2 + (ξ₃^2 + ξ₄^2)p^2 + (ξ₁ξ₃ + ξ₂ξ₄)qp)` evaluates to `6`. -/
theorem erratum_shoFourParam_trace_cross_term :
    (shoFourParamL 1 0 1 0 1 1 ^ 2).trace = 8 ∧
      2 * ((1 ^ 2 + 0 ^ 2) * 1 ^ 2 + (1 ^ 2 + 0 ^ 2) * 1 ^ 2 +
        (1 * 1 + 0 * 0) * 1 * 1) = (6 : ℝ) := by
  rw [trace_shoFourParamL_sq]
  norm_num

/-! ### 3. Counterexample to Literal 1-DOF Potential Partner (`main.tex:307-315`) -/

/-- Literal printed partner `P = skewTwo (V'(q) / √(2 V(q)))` without the `1 / 2` factor. -/
noncomputable def oneDofPotentialPPrinted (V V' : ℝ → ℝ) (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.skewTwo (V' q / Real.sqrt (2 * V q))

/-- For `V(q) = q^2 / 2` along `(q(t), p(t)) = (cos t, -sin t)` at `t = 0`, the unscaled partner
`oneDofPotentialPPrinted` fails `L'(0) = [L(0), P(0)]`. -/
theorem erratum_oneDofPotential_printed_not_laxPair :
    let V : ℝ → ℝ := fun q ↦ q ^ 2 / 2
    let V' : ℝ → ℝ := fun q ↦ q
    0 < V (Real.cos 0) ∧
      HasDerivAt V (V' (Real.cos 0)) (Real.cos 0) ∧
      HasDerivAt (fun s ↦ Real.cos s) (-Real.sin 0) 0 ∧
      HasDerivAt (fun s ↦ -Real.sin s) (-V' (Real.cos 0)) 0 ∧
      ¬ Matrix.IsLaxPairAt
        (fun s ↦ oneDofPotentialL V (Real.cos s) (-Real.sin s))
        (fun s ↦ oneDofPotentialPPrinted V V' (Real.cos s)) 0 := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, fun hLP ↦ ?_⟩
  · convert ((hasDerivAt_id' (Real.cos 0)).pow 2).div_const 2 using 1
    simp
  · simpa using Real.hasDerivAt_cos 0
  · convert (Real.hasDerivAt_sin 0).neg using 1
  · rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at hLP
    have h00 := hLP 0 0
    have hderiv : HasDerivAt
        (fun s ↦ oneDofPotentialL (fun q ↦ q ^ 2 / 2) (Real.cos s) (-Real.sin s) 0 0) (-1) 0 := by
      have hfun : (fun s ↦ oneDofPotentialL (fun q ↦ q ^ 2 / 2) (Real.cos s) (-Real.sin s) 0 0) =
          fun s ↦ -Real.sin s := by
        ext s
        simp [oneDofPotentialL_apply]
      rw [hfun]
      convert (Real.hasDerivAt_sin 0).neg using 1
      simp
    have heq := hderiv.unique h00
    simp [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      oneDofPotentialL_apply, oneDofPotentialPPrinted,
      Matrix.tracelessSymmTwo_zero_zero, Matrix.tracelessSymmTwo_zero_one,
      Matrix.tracelessSymmTwo_one_zero,
      Matrix.skewTwo_zero_zero, Matrix.skewTwo_zero_one,
      Matrix.skewTwo_one_zero] at heq
    norm_num at heq

/-! ### 4. Counterexample to Literal Hénon–Heiles Diagonal Entries (`main.tex:342-358`) -/

/-- Literal printed first Hénon–Heiles Lax block `L₁` with unhalved diagonal entries
`py - px` and `px - py`. -/
noncomputable def hhBlockL₁Printed (A k x y px py : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![py - px, y - x - k; hhQuadraticEntry A k (y - x), px - py]

/-- Along the exact integrable Hénon–Heiles trajectory `(x, y, px, py) = (0, -1 + t, 0, 1)` at
`t = 0` (`A = B = 1, ε = 1/3, k = 0`), the unhalved block `hhBlockL₁Printed` fails
`L₁'(0) = [L₁(0), P₁(0)]`. -/
theorem erratum_hhBlock_printed_not_laxPair :
    IsHHSolution 1 1 (1 / 3) (fun _ ↦ 0) (fun s ↦ -1 + s) (fun _ ↦ 0) (fun _ ↦ 1) 0 ∧
      ¬ Matrix.IsLaxPairAt
        (fun s ↦ hhBlockL₁Printed 1 0 0 (-1 + s) 0 1)
        (fun s ↦ hhBlockP₁ 1 0 0 (-1 + s)) 0 := by
  rw [isHHSolution_iff]
  refine ⟨⟨hasDerivAt_const (0 : ℝ) (0 : ℝ), ?_, ?_, ?_⟩, fun hLP ↦ ?_⟩
  · convert (hasDerivAt_id' (0 : ℝ)).const_add (-1 : ℝ) using 1
  · convert hasDerivAt_const (0 : ℝ) (0 : ℝ) using 1
    ring
  · convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1
    ring
  · rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at hLP
    have h01 := hLP 0 1
    have hderiv : HasDerivAt (fun s ↦ hhBlockL₁Printed 1 0 0 (-1 + s) 0 1 0 1) 1 0 := by
      have hfun : (fun s ↦ hhBlockL₁Printed 1 0 0 (-1 + s) 0 1 0 1) = fun s ↦ -1 + s := by
        ext s
        simp [hhBlockL₁Printed]
      rw [hfun]
      convert (hasDerivAt_id' (0 : ℝ)).const_add (-1 : ℝ) using 1
    have heq := hderiv.unique h01
    simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hhBlockL₁Printed, hhBlockP₁_zero_zero, hhBlockP₁_zero_one] at heq
    norm_num at heq

/-! ### 5 & 6. Counterexamples to Literal Weak KdV (`eq:weak_kdv`)
and Weak NLS (`thm:weakNLS2`) Signs -/

private def realBump : ℝ → ℝ :=
  fun x ↦ (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two) x

private lemma realBump_contDiff : ContDiff ℝ ∞ realBump :=
  (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).contDiff

private lemma realBump_hasCompactSupport : HasCompactSupport realBump :=
  (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).hasCompactSupport

private lemma realBump_eventuallyEq_one : realBump =ᶠ[nhds 0] fun _ ↦ (1 : ℝ) :=
  (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).eventuallyEq_one

/-- Compactly supported smooth test profile `x^3 b(x)` with `b ≡ 1` near `0`. -/
def cubicBump : ℝ → ℝ := fun x ↦ x ^ 3 * realBump x

private lemma cubicBump_contDiff : ContDiff ℝ ∞ cubicBump :=
  (contDiff_id.pow 3).mul realBump_contDiff

private lemma cubicBump_hasCompactSupport : HasCompactSupport cubicBump :=
  realBump_hasCompactSupport.mul_left

private lemma iteratedDeriv_three_cubicBump_zero : iteratedDeriv 3 cubicBump 0 = 6 := by
  have hev : cubicBump =ᶠ[nhds 0] fun x : ℝ ↦ x ^ 3 := by
    filter_upwards [realBump_eventuallyEq_one] with x hx
    simp [cubicBump, hx]
  rw [hev.iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := funext fun x ↦ by
    simp
  have hd2 : deriv (fun x : ℝ ↦ 3 * x ^ 2) = fun x : ℝ ↦ 6 * x := funext fun x ↦ by
    have h : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (6 * x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (3 : ℝ) using 1
      simp; ring
    exact h.deriv
  rw [hd1, hd2]
  simp

/-- Compactly supported smooth complex test profile `x^2 b(x)` with `b ≡ 1` near `0`. -/
def complexQuadBump : ℝ → ℂ := fun x ↦ ((x ^ 2 * realBump x : ℝ) : ℂ)

private lemma complexQuadBump_contDiff : ContDiff ℝ ∞ complexQuadBump :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).mul realBump_contDiff)

private lemma complexQuadBump_hasCompactSupport : HasCompactSupport complexQuadBump :=
  (realBump_hasCompactSupport.mul_left).comp_left Complex.ofReal_zero

private lemma iteratedDeriv_two_complexQuadBump_zero :
    iteratedDeriv 2 complexQuadBump 0 = 2 := by
  have hev : complexQuadBump =ᶠ[nhds 0] fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) := by
    filter_upwards [realBump_eventuallyEq_one] with x hx
    simp [complexQuadBump, hx]
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) = fun x : ℝ ↦ ((2 * x : ℝ) : ℂ) :=
    funext fun x ↦ by
      have h : HasDerivAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ((2 * x : ℝ) : ℂ) x := by
        convert ((hasDerivAt_id' x).pow 2).ofReal_comp using 1
        simp
      exact h.deriv
  rw [hd1]
  have h2 : HasDerivAt (fun y : ℝ ↦ ((2 * y : ℝ) : ℂ)) 2 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).ofReal_comp using 1
    simp
  exact h2.deriv

/-- Counterexample to the dispersive sign `β (ε - δ) u_{xxx}` in `eq:weak_kdv` (`main.tex:592`):
for `α = β = δ = 1, ε = 0`, `u(x) = x^3 b(x) ∈ H^4(ℝ)` and `u_t = -u_{xxx}` satisfy the weak
Lax condition for all `φ ∈ 𝓢(ℝ, ℝ)` (and solve `α u_t + β (δ - ε) u_{xxx} + α ε u u_x = 0`
everywhere), whereas `α u_t(0) + β (ε - δ) u_{xxx}(0) + α ε u(0) u_x(0) = -12 ≠ 0`. -/
theorem erratum_weakKdV_dispersive_sign :
    let u_slice : ℝ → ℝ := cubicBump
    let u_t : ℝ → ℝ := fun x ↦ -iteratedDeriv 3 cubicBump x
    TauCeti.MemSobolevOneDim 4 u_slice ∧
      (∀ φ : 𝓢(ℝ, ℝ),
        (∫ x, (1 * u_t x * φ x -
          (kdvWeakL 1 1 u_slice (kdvWeakP 1 0 u_slice φ) x -
            kdvWeakP 1 0 u_slice (kdvWeakL 1 1 u_slice φ) x))) = 0) ∧
      (1 * u_t 0 + 1 * (0 - 1) * iteratedDeriv 3 u_slice 0 +
        1 * 0 * u_slice 0 * deriv u_slice 0 ≠ 0) := by
  dsimp only
  have hu : TauCeti.MemSobolevOneDim 4 cubicBump :=
    memSobolevOneDim_of_contDiff_hasCompactSupport cubicBump_contDiff cubicBump_hasCompactSupport 4
  have hut_sob : TauCeti.MemSobolevOneDim 1 (fun x ↦ -iteratedDeriv 3 cubicBump x) := by
    convert (hu.iteratedDeriv 3).neg using 1
  refine ⟨hu, fun φ ↦ ?_, ?_⟩
  · rw [kdvWeak_integral_identity 1 1 1 0 hu hut_sob.memLp φ]
    have hφ1 : TauCeti.MemSobolevOneDim 1 (φ : ℝ → ℝ) :=
      (memSobolevOneDim_of_schwartz 1 φ).mono (by decide)
    have hu2 : TauCeti.MemSobolevOneDim 1 (iteratedDeriv 2 cubicBump) := by
      simpa using (hu.iteratedDeriv 2).mono (by decide : 1 ≤ 2)
    have hibp : (∫ x, iteratedDeriv 2 cubicBump x * deriv φ x) =
        -(∫ x, iteratedDeriv 3 cubicBump x * φ x) := by
      have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hu2 hφ1
      have hsucc : deriv (iteratedDeriv 2 cubicBump) = iteratedDeriv 3 cubicBump :=
        (iteratedDeriv_succ (n := 2) (f := cubicBump)).symm
      simpa only [hsucc] using h
    rw [hibp]
    have hcancel : (fun x ↦ (1 * -iteratedDeriv 3 cubicBump x -
        1 * 1 * iteratedDeriv 3 cubicBump x +
        1 * 0 * cubicBump x * deriv cubicBump x) * φ x) =
        fun x ↦ -2 * (iteratedDeriv 3 cubicBump x * φ x) := by
      ext x
      ring
    rw [hcancel, MeasureTheory.integral_const_mul]
    ring
  · rw [iteratedDeriv_three_cubicBump_zero]
    norm_num

/-- Counterexample to the sign `-β ψ_{xx} - γ |ψ|^2 ψ` in `thm:weakNLS2` (`main.tex:774`):
for `α = β = 1, γ = 0`, `ψ(x) = x^2 b(x) ∈ H^3(ℝ; ℂ)` and `ψ_t = -i ψ_{xx}` satisfy the weak
Lax condition for all `u, v ∈ 𝓢(ℝ, ℂ)` (and solve `i ψ_t = +β ψ_{xx} + γ |ψ|^2 ψ` everywhere),
whereas `i ψ_t(0) = 2 ≠ -2 = -β ψ_{xx}(0) - γ |ψ(0)|^2 ψ(0)`. -/
theorem erratum_weakNLS2_sign :
    let ψ : ℝ → ℂ := complexQuadBump
    let ψ_t : ℝ → ℂ := fun x ↦ -Complex.I * iteratedDeriv 2 complexQuadBump x
    MemComplexSobolevOneDim 3 ψ ∧
      (∀ (u v : 𝓢(ℝ, ℂ)),
        ∫ x, (nlsWeakTwoL 1 ψ_t ![u, v] x 1 -
          Complex.I * (nlsWeakTwoL 1 ψ (fun i y ↦ nlsWeakTwoP 1 0 ψ ![u, v] y i) x 1 -
            nlsWeakTwoP 1 0 ψ (fun i y ↦ nlsWeakTwoL 1 ψ ![u, v] y i) x 1)) = 0) ∧
      (Complex.I * ψ_t 0 ≠
        -(1 : ℂ) * iteratedDeriv 2 ψ 0 - (0 : ℂ) * (Complex.normSq (ψ 0) : ℂ) * ψ 0) := by
  dsimp only
  have hψ : MemComplexSobolevOneDim 3 complexQuadBump :=
    memComplexSobolevOneDim_of_contDiff_hasCompactSupport
      complexQuadBump_contDiff complexQuadBump_hasCompactSupport 3
  refine ⟨hψ, fun u v ↦ ?_, ?_⟩
  · have hcomm : ∀ x,
        nlsWeakTwoL 1 complexQuadBump
            (fun i y ↦ nlsWeakTwoP 1 0 complexQuadBump ![u, v] y i) x 1 -
          nlsWeakTwoP 1 0 complexQuadBump
            (fun i y ↦ nlsWeakTwoL 1 complexQuadBump ![u, v] y i) x 1 =
        1 * 1 * star (complexQuadBump x) * iteratedDeriv 2 (u : ℝ → ℂ) x +
          1 * 0 * (Complex.normSq (complexQuadBump x) : ℂ) *
            star (complexQuadBump x) * u x := fun x ↦
      congr_fun (nlsWeakTwo_commutator 1 1 0 complexQuadBump ![u, v] x) 1
    simp_rw [hcomm, nlsWeakTwoL_apply_one, Matrix.cons_val_zero]
    have hibp := integral_complex_mul_iteratedDeriv_two_schwartz (hψ.mono (by decide)).star u
    have hsplit : (fun x ↦ 1 * star (-Complex.I * iteratedDeriv 2 complexQuadBump x) * u x -
        Complex.I * (1 * 1 * star (complexQuadBump x) * iteratedDeriv 2 (u : ℝ → ℂ) x +
          1 * 0 * (Complex.normSq (complexQuadBump x) : ℂ) *
            star (complexQuadBump x) * u x)) =
        fun x ↦ Complex.I * (iteratedDeriv 2 (starRingEnd ℂ ∘ complexQuadBump) x * u x -
          (starRingEnd ℂ ∘ complexQuadBump) x * iteratedDeriv 2 (u : ℝ → ℂ) x) := by
      ext x
      have hd2 : iteratedDeriv 2 (starRingEnd ℂ ∘ complexQuadBump) x =
          star (iteratedDeriv 2 complexQuadBump x) :=
        iteratedDeriv_two_star (complexQuadBump_contDiff.of_le (by decide)) x
      dsimp only [Function.comp_apply]
      rw [hd2]
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I]
      ring
    have hu0 := u.memLp 2 MeasureTheory.volume
    have hu2 := schwartz_iteratedDeriv_memLp 2 u
    rw [hsplit, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub
        (f := fun x ↦ iteratedDeriv 2 (starRingEnd ℂ ∘ complexQuadBump) x * u x)
        (g := fun x ↦ (starRingEnd ℂ ∘ complexQuadBump) x * iteratedDeriv 2 (u : ℝ → ℂ) x)
        ((hψ.star.iteratedDeriv 2).memLp.integrable_mul hu0)
        (hψ.star.memLp.integrable_mul hu2),
      hibp, sub_self, mul_zero]
  · rw [iteratedDeriv_two_complexQuadBump_zero]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    intro heq
    have hcontra : (4 : ℂ) = 0 := by
      linear_combination heq + 2 * hi2
    norm_num at hcontra

/-! ### 7. Counterexample to Literal Rescaled KdV Coefficients (`main.tex:544-548`) -/

/-- The printed rescaled KdV coefficients `(c, d, e) = (4, 6, -3)` at `main.tex:548` fail
`KDVFiveParamScaling 1 (-1) 4 6 (-3)` and fail full operator compatibility
`[L, P] w = (u_{xxx} - 6 u u_x) w` at `u(x) = x + 1`, `w(x) = 1`, `x = 0` (`6 ≠ -6`). -/
theorem erratum_kdvRescaled_printed_fails :
    let u : ℝ → ℝ := fun y ↦ y + 1
    let w : ℝ → ℝ := fun _ ↦ 1
    ¬ KDVFiveParamScaling 1 (-1) 4 6 (-3) ∧
      ContDiff ℝ 3 u ∧ ContDiff ℝ 5 w ∧
      kdvFiveParamL 1 (-1) u (kdvFiveParamP 4 6 (-3) u w) 0 -
        kdvFiveParamP 4 6 (-3) u (kdvFiveParamL 1 (-1) u w) 0 ≠
        (iteratedDeriv 3 u 0 - 6 * u 0 * deriv u 0) * w 0 := by
  dsimp only
  have hu : ContDiff ℝ 3 (fun y : ℝ ↦ y + 1) := contDiff_id.add contDiff_const
  have hw : ContDiff ℝ 5 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  refine ⟨?_, hu, hw, ?_⟩
  · simp only [kdvFiveParamScaling_iff]
    norm_num
  · have hd1 : deriv (fun y : ℝ ↦ y + 1) = fun _ ↦ 1 :=
      funext fun y ↦ ((hasDerivAt_id y).add_const (1 : ℝ)).deriv
    have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ y + 1) = fun _ ↦ 0 := by
      rw [iteratedDeriv_two_eq, hd1]
      ext y
      exact deriv_const y 1
    have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ y + 1) 0 = 0 := by
      rw [iteratedDeriv_succ, hd2]
      exact deriv_const 0 0
    have hw1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := deriv_const 0 1
    have hw2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
      rw [iteratedDeriv_two_eq]
      simp
    rw [kdvFiveParam_operator_commutator 1 (-1) 4 6 (-3) hu hw 0, hd1, hd3, hw1, hw2]
    norm_num

/-! ### 8. Counterexample to Literal Focusing NLS Hamiltonian Sign (`main.tex:647, 661-662`) -/

/-- Counterexample to the positive quartic coefficient `c = 1 / (1 - p^2)` printed in `eq:NLSHam`
(`main.tex:647, 661-662`): for `p = 1/2` (`0 < p < 1`) and `ψ = complexCauchyProfile ∈ H^2(ℝ; ℂ)`,
the true Fréchet variation of the printed Hamiltonian disagrees with both `eq:NLS` and
`main.tex:661`, and the two printed expressions `main.tex:661-662` are not complex conjugates. -/
theorem erratum_nlsHamiltonian_printed_sign :
    let p : ℝ := 1 / 2
    let c : ℝ := 1 / (1 - p ^ 2)
    let ψ : ℝ → ℂ := complexCauchyProfile
    0 < p ∧ p < 1 ∧ MemComplexSobolevOneDim 2 ψ ∧ ψ 0 = 1 ∧
      (∀ η : 𝓢(ℝ, ℂ),
        HasDerivAt (fun s : ℝ ↦ nlsHamiltonian c (fun x ↦ ψ x + (s : ℂ) * η x))
          (∫ x : ℝ, (nlsHamiltonianGradConj c ψ x * star (η x) +
            nlsHamiltonianGrad c ψ x * η x).re) 0) ∧
      nlsHamiltonianGradConj c ψ 0 ≠
        -iteratedDeriv 2 ψ 0 +
          (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ 0) : ℂ) * ψ 0 ∧
      nlsHamiltonianGrad c ψ 0 ≠
        -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) 0 -
          (2 / (1 - (p : ℂ) ^ 2)) * (Complex.normSq (ψ 0) : ℂ) * star (ψ 0) ∧
      star (-iteratedDeriv 2 ψ 0 +
          (2 / (1 - (p : ℂ) ^ 2)) * (Complex.normSq (ψ 0) : ℂ) * ψ 0) ≠
        -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) 0 -
          (2 / (1 - (p : ℂ) ^ 2)) * (Complex.normSq (ψ 0) : ℂ) * star (ψ 0) := by
  dsimp only
  have hψ : MemComplexSobolevOneDim 2 complexCauchyProfile :=
    memComplexSobolevOneDim_complexCauchyProfile 2
  refine ⟨by norm_num, by norm_num, hψ, complexCauchyProfile_zero,
    fun η ↦ hasDerivAt_nlsHamiltonian _ hψ η, ?_, ?_, ?_⟩
  · rw [nlsHamiltonianGradConj_apply, complexCauchyProfile_zero]
    simp only [Complex.normSq_one, Complex.ofReal_one, mul_one]
    intro heq
    have hcontra : (2 * ((1 / (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ)) -
        2 / (((1 / 2 : ℝ) : ℂ) ^ 2 - 1) = 0 := by
      linear_combination heq
    norm_num at hcontra
  · rw [nlsHamiltonianGrad_apply, complexCauchyProfile_zero]
    simp only [Complex.normSq_one, Complex.ofReal_one, star_one, mul_one]
    intro heq
    have hcontra : (2 * ((1 / (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ)) +
        2 / (1 - ((1 / 2 : ℝ) : ℂ) ^ 2) = 0 := by
      linear_combination heq
    norm_num at hcontra
  · rw [complexCauchyProfile_zero]
    have hstar : (starRingEnd ℂ) (iteratedDeriv 2 complexCauchyProfile 0) =
        iteratedDeriv 2 (starRingEnd ℂ ∘ complexCauchyProfile) 0 :=
      (iteratedDeriv_two_star (hψ.contDiff.of_le (by decide)) 0).symm
    simp only [star_add, star_neg, Complex.star_def, map_div₀, map_ofNat, map_one, map_sub,
      map_pow, Complex.conj_ofReal, Complex.ofReal_one, mul_one]
    rw [hstar]
    intro heq
    have hcontra : 2 / (1 - ((1 / 2 : ℝ) : ℂ) ^ 2) + 2 / (1 - ((1 / 2 : ℝ) : ℂ) ^ 2) = 0 := by
      linear_combination heq
    norm_num at hcontra

end

end

end Papers.arxiv_2503_00645
