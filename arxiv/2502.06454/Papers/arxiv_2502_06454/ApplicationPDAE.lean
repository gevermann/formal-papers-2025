module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyid Ali Benabdallah and Messaoud
   Souilah, "Existence and Uniqueness of Local Solutions for a Class of Partial
   Differential-Algebraic Equations", arXiv:2502.06454, https://arxiv.org/abs/2502.06454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06454.AbstractPDAE
public import Papers.arxiv_2502_06454.Sobolev1D
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# Nonlinear Fourth-Order Coupled 1D PDAE Application

This module formalizes Section 4 (Problem `(P')`, Equation (7), Propositions 4.1–4.4,
Theorem 4.5, Lemma 4.6, and Theorem 4.7)
of Benabdallah and Souilah (`arXiv:2502.06454`) unconditionally under standard Lean axioms.

## Main Declarations

* `ApplicationE` and `ApplicationX`: the Hilbert state space `E = L²(Ω) × L²(Ω)` and the
  product state space `X = E × H₀²(Ω)` on a bounded open set `Ω ⊆ ℝ`.
* `appXInner`, `appXNorm`, and `exists_appXNorm_equiv`: the paper's Hilbert inner product and
  norm `‖(u, v, w)‖ = (‖u‖_{L²}² + ‖v‖_{L²}² + ‖w_{xx}‖_{L²}²)^{1/2}` on `X`, together with
  its norm equivalence to `PDAEProductSpace E H₀²(Ω)`.
* `appL` and `appLEquiv`: the fourth-order elliptic operator `L(w) = w_{xxxx} + w` from
  `H₀²(Ω)` to `H⁻²(Ω)` and its bounded linear invertibility (`Proposition 4.1`).
* `appG` and `norm_appG_le`: the coupling operator `G(u, v) = u + v` from `E` to `H⁻²(Ω)`
  with `‖G(V)‖_{H⁻²} ≤ √2 ‖V‖_E` (`Proposition 4.2`).
* `laplacian1D`, `appA`, `isDissipative_appA`, `isMDissipative_appA`, and
  `exists_contractionSemigroup_appA`: the 1D Dirichlet Laplacian pair `A(u, v) = (u_{xx}, v_{xx})`
  on `D(A) = (H²(Ω) ∩ H₀¹(Ω))²`, dissipativity (`Proposition 4.3`),
  maximality (`Proposition 4.4`), and generation of a `C₀`-semigroup of
  contractions (`Theorem 4.5`).
* `appF` and `isLocallyLip_appF`: the quadratic nonlinearity `F(u, v, w) = (wv + uw, wv + u)`
  and its local Lipschitz continuity (`Lemma 4.6`).
* `existsUnique_maximal_applicationPDAE` and `existsUnique_maximal_problemPPrime`: local
  existence, uniqueness, maximality, and blow-up alternative (`Theorem 4.7`) for the abstract
  reformulation Equation (7) (`L(w) = G(V)`) and for the literal sign in Problem `(P')`
  (`0 = w_{xxxx} + w + u + v`, i.e. `L(w) = -G(V)`).
* `applicationPDAE_nonvacuous_unitInterval` and `problemPPrime_nonvacuous_unitInterval`: concrete
  non-vacuity witnesses on `Ω = (0, 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2502_06454

/-! ## Hilbert and Product State Spaces on `Ω ⊆ ℝ` -/

/-- The Hilbert space `E = L²(Ω) × L²(Ω)` with inner product
`⟪(u₁, v₁), (u₂, v₂)⟫ = ⟪u₁, u₂⟫_{L²} + ⟪v₁, v₂⟫_{L²}` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
abbrev ApplicationE (Omega : Opens ℝ) := WithLp 2 (L2Space Omega × L2Space Omega)

/-- The product Banach state space `X = E × H₀²(Ω)` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
abbrev ApplicationX (Omega : Opens ℝ) := PDAEProductSpace (ApplicationE Omega) (H20Space Omega)

/-- Squared norm on `ApplicationE Omega` equals the sum of squared `L²(Ω)` component norms. -/
theorem applicationE_norm_sq_eq (Omega : Opens ℝ) (V : ApplicationE Omega) :
    ‖V‖ ^ 2 = ‖V.fst‖ ^ 2 + ‖V.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, real_inner_self_eq_norm_sq]

/-- Inner product on `ApplicationX Omega` given by
`⟪(u₁, v₁, w₁), (u₂, v₂, w₂)⟫_X = ⟪u₁, u₂⟫_{L²} + ⟪v₁, v₂⟫_{L²} + ⟪w_{1xx}, w_{2xx}⟫_{L²}`
([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
def appXInner (Omega : Opens ℝ) (U₁ U₂ : ApplicationX Omega) : ℝ :=
  ⟪U₁.fst, U₂.fst⟫_ℝ + ⟪h20SecondDerivL Omega U₁.snd, h20SecondDerivL Omega U₂.snd⟫_ℝ

/-- The paper's Hilbert norm `‖(u, v, w)‖_X = (‖u‖_{L²}² + ‖v‖_{L²}² + ‖w_{xx}‖_{L²}²)^{1/2}`
([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
def appXNorm (Omega : Opens ℝ) (U : ApplicationX Omega) : ℝ :=
  Real.sqrt (‖U.fst‖ ^ 2 + ‖h20SecondDerivL Omega U.snd‖ ^ 2)

/-- Norm equivalence between `appXNorm Omega` and the canonical `WithLp 1` product norm on
`ApplicationX Omega` for any bounded open set `Ω ⊆ ℝ`. -/
theorem exists_appXNorm_equiv (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ U : ApplicationX Omega, c₁ * ‖U‖ ≤ appXNorm Omega U ∧ appXNorm Omega U ≤ c₂ * ‖U‖ := by
  obtain ⟨C, hC, hpoin⟩ := exists_norm_h20_le_secondDeriv hOmega
  set M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / (M * Real.sqrt 2), 1, by positivity, zero_lt_one, fun U => ⟨?_, ?_⟩⟩
  · have hsec_le : ‖U.snd‖ ≤ M * ‖h20SecondDerivL Omega U.snd‖ :=
      (hpoin U.snd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hfst_le : ‖U.fst‖ ≤ M * ‖U.fst‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    have hsum : ‖U‖ ≤ M * (‖U.fst‖ + ‖h20SecondDerivL Omega U.snd‖) := by
      rw [pdaeProductSpace_norm_eq]; linarith
    have hsq : (‖U.fst‖ + ‖h20SecondDerivL Omega U.snd‖) ^ 2 ≤
        (Real.sqrt 2 * appXNorm Omega U) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), appXNorm,
        Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖U.fst‖ - ‖h20SecondDerivL Omega U.snd‖)]
    have hnorm_nonneg : 0 ≤ appXNorm Omega U := Real.sqrt_nonneg _
    have hlin : ‖U.fst‖ + ‖h20SecondDerivL Omega U.snd‖ ≤ Real.sqrt 2 * appXNorm Omega U :=
      nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    have hprod : ‖U‖ ≤ (M * Real.sqrt 2) * appXNorm Omega U := by
      calc ‖U‖ ≤ M * (‖U.fst‖ + ‖h20SecondDerivL Omega U.snd‖) := hsum
        _ ≤ M * (Real.sqrt 2 * appXNorm Omega U) := mul_le_mul_of_nonneg_left hlin hM.le
        _ = (M * Real.sqrt 2) * appXNorm Omega U := by ring
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [one_mul, appXNorm]
    have h2 : ‖h20SecondDerivL Omega U.snd‖ ≤ ‖U.snd‖ := by
      have hsq : ‖h20SecondDerivL Omega U.snd‖ ^ 2 ≤ ‖U.snd‖ ^ 2 := by
        change ‖h20SecondDerivL Omega U.snd‖ ^ 2 ≤ ‖(U.snd : H2Space Omega)‖ ^ 2
        rw [h20_norm_sq_eq]; nlinarith [sq_nonneg ‖h20ValueL Omega U.snd‖,
          sq_nonneg ‖h20FirstDerivL Omega U.snd‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    have hsq : ‖U.fst‖ ^ 2 + ‖h20SecondDerivL Omega U.snd‖ ^ 2 ≤ ‖U‖ ^ 2 := by
      rw [pdaeProductSpace_norm_eq]
      have h2sq : ‖h20SecondDerivL Omega U.snd‖ ^ 2 ≤ ‖U.snd‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [norm_nonneg U.fst, norm_nonneg U.snd]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

/-! ## Operator `L(w) = w_{xxxx} + w` and Invertibility (`Proposition 4.1`) -/

private theorem norm_h20ValueL_le (Omega : Opens ℝ) (w : H20Space Omega) :
    ‖h20ValueL Omega w‖ ≤ ‖w‖ := by
  have hsq : ‖h20ValueL Omega w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    change ‖h20ValueL Omega w‖ ^ 2 ≤ ‖(w : H2Space Omega)‖ ^ 2
    rw [h20_norm_sq_eq]; nlinarith [sq_nonneg ‖h20FirstDerivL Omega w‖,
      sq_nonneg ‖h20SecondDerivL Omega w‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

private theorem norm_h20SecondDerivL_le (Omega : Opens ℝ) (w : H20Space Omega) :
    ‖h20SecondDerivL Omega w‖ ≤ ‖w‖ := by
  have hsq : ‖h20SecondDerivL Omega w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    change ‖h20SecondDerivL Omega w‖ ^ 2 ≤ ‖(w : H2Space Omega)‖ ^ 2
    rw [h20_norm_sq_eq]; nlinarith [sq_nonneg ‖h20ValueL Omega w‖,
      sq_nonneg ‖h20FirstDerivL Omega w‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- The symmetric continuous bilinear form `a(w, ϕ) = ⟪w_{xx}, ϕ_{xx}⟫_{L²} + ⟪w, ϕ⟫_{L²}`
on `H₀²(Ω)` associated to `L(w) = w_{xxxx} + w` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore, expose]
def appLBilin (Omega : Opens ℝ) : H20Space Omega →L[ℝ] H20Space Omega →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w =>
        { toFun := fun phi =>
            ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega phi⟫_ℝ +
              ⟪h20ValueL Omega w, h20ValueL Omega phi⟫_ℝ
          map_add' := fun phi₁ phi₂ => by
            simp only [map_add, inner_add_right]; ring
          map_smul' := fun c phi => by
            simp only [map_smul, inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun w₁ w₂ => by
        ext phi
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left]
        ring
      map_smul' := fun c w => by
        ext phi
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]
        ring }
    2
    (fun w phi => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs]
      have h1 : |⟪h20SecondDerivL Omega w, h20SecondDerivL Omega phi⟫_ℝ| ≤ ‖w‖ * ‖phi‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_h20SecondDerivL_le Omega w) (norm_h20SecondDerivL_le Omega phi)
            (norm_nonneg _) (norm_nonneg _))
      have h2 : |⟪h20ValueL Omega w, h20ValueL Omega phi⟫_ℝ| ≤ ‖w‖ * ‖phi‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_h20ValueL_le Omega w) (norm_h20ValueL_le Omega phi)
            (norm_nonneg _) (norm_nonneg _))
      linarith [abs_add_le ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega phi⟫_ℝ
        ⟪h20ValueL Omega w, h20ValueL Omega phi⟫_ℝ])

/-- The fourth-order elliptic operator `L : H₀²(Ω) →L[ℝ] H⁻²(Ω)` given weakly by
`⟨L(w), ϕ⟩ = ⟪w_{xx}, ϕ_{xx}⟫_{L²} + ⟪w, ϕ⟫_{L²}` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore, expose]
def appL (Omega : Opens ℝ) : H20Space Omega →L[ℝ] HMinus2Space Omega :=
  appLBilin Omega

/-- Evaluation formula for `appL Omega`. -/
theorem appL_apply_apply (Omega : Opens ℝ) (w phi : H20Space Omega) :
    appL Omega w phi =
      ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega phi⟫_ℝ +
        ⟪h20ValueL Omega w, h20ValueL Omega phi⟫_ℝ := rfl

/-- Coercivity of the bilinear form `appLBilin Omega` on any bounded open set `Ω ⊆ ℝ`
([Benabdallah--Souilah, Proposition 4.1, Step 2]). -/
theorem isCoercive_appLBilin (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    IsCoercive (appLBilin Omega) := by
  obtain ⟨C, hC, hpoin⟩ := exists_norm_h20_le_secondDeriv hOmega
  refine ⟨1 / C ^ 2, by positivity, fun w => ?_⟩
  have h1 : ‖w‖ ^ 2 ≤ C ^ 2 * ‖h20SecondDerivL Omega w‖ ^ 2 := by
    nlinarith [hpoin w, norm_nonneg w, norm_nonneg (h20SecondDerivL Omega w)]
  have h2 : ‖w‖ ^ 2 ≤ C ^ 2 * appLBilin Omega w w := by
    change ‖w‖ ^ 2 ≤ C ^ 2 *
      (⟪h20SecondDerivL Omega w, h20SecondDerivL Omega w⟫_ℝ +
        ⟪h20ValueL Omega w, h20ValueL Omega w⟫_ℝ)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖h20ValueL Omega w‖]
  rw [mul_assoc, ← sq, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Hilbert embedding `w ↦ (w_{xx}, w)` from `H₀²(Ω)` into `E = L²(Ω) × L²(Ω)`. -/
@[nolint defsWithUnderscore]
def appH20Embed (Omega : Opens ℝ) : H20Space Omega →L[ℝ] ApplicationE Omega :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (h20SecondDerivL Omega w, h20ValueL Omega w)
      map_add' := fun w₁ w₂ => by
        apply WithLp.ofLp_injective
        simp only [map_add]
        rfl
      map_smul' := fun c w => by
        apply WithLp.ofLp_injective
        simp only [RingHom.id_apply, map_smul]
        rfl }
    (Real.sqrt 2)
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖WithLp.toLp 2 (h20SecondDerivL Omega w, h20ValueL Omega w)‖ ^ 2 ≤
          (Real.sqrt 2 * ‖w‖) ^ 2 := by
        rw [applicationE_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        have h1 : ‖h20SecondDerivL Omega w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_h20SecondDerivL_le Omega w) 2
        have h2 : ‖h20ValueL Omega w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_h20ValueL_le Omega w) 2
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq))

/-- Closed range of `appH20Embed Omega` in the Hilbert space `E = L²(Ω) × L²(Ω)`. -/
@[nolint defsWithUnderscore]
def appH20Range (Omega : Opens ℝ) : Submodule ℝ (ApplicationE Omega) :=
  LinearMap.range (appH20Embed Omega).toLinearMap

theorem isClosed_appH20Range (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    IsClosed (appH20Range Omega : Set (ApplicationE Omega)) := by
  obtain ⟨c, hc, hcoerc⟩ := isCoercive_appLBilin Omega hOmega
  have hlower : ∀ w : H20Space Omega, Real.sqrt c * ‖w‖ ≤ ‖appH20Embed Omega w‖ := fun w => by
    have hsq : (Real.sqrt c * ‖w‖) ^ 2 ≤ ‖appH20Embed Omega w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, applicationE_norm_sq_eq]
      change c * ‖w‖ ^ 2 ≤ ‖h20SecondDerivL Omega w‖ ^ 2 + ‖h20ValueL Omega w‖ ^ 2
      have hw := hcoerc w
      change c * ‖w‖ * ‖w‖ ≤
        ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega w⟫_ℝ +
          ⟪h20ValueL Omega w, h20ValueL Omega w⟫_ℝ at hw
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hw
      nlinarith [sq_nonneg ‖w‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  have hanti : AntilipschitzWith (Real.sqrt c)⁻¹.toNNReal (appH20Embed Omega) := by
    refine AddMonoidHomClass.antilipschitz_of_bound (appH20Embed Omega) fun w => ?_
    have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hcoe : ((Real.sqrt c)⁻¹.toNNReal : ℝ) = (Real.sqrt c)⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)
    rw [hcoe, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact hlower w
  have : CompleteSpace (H20Space Omega) :=
    (TauCeti.wkp0Submodule volume Omega 2 2).isClosed.completeSpace_coe
  exact hanti.isClosed_range (appH20Embed Omega).uniformContinuous

/-- Continuous linear equivalence `H₀²(Ω) ≃L[ℝ] H⁻²(Ω)` induced by `appL` via Riesz representation
on the closed Hilbert graph subspace `appH20Range Omega ⊆ E`
([Benabdallah--Souilah, Proposition 4.1]). -/
@[nolint defsWithUnderscore]
def appLEquiv (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    H20Space Omega ≃L[ℝ] HMinus2Space Omega := by
  have : CompleteSpace (appH20Range Omega) :=
    (isClosed_appH20Range Omega hOmega).completeSpace_coe
  let c := Classical.choose (isCoercive_appLBilin Omega hOmega)
  have hc : 0 < c := (Classical.choose_spec (isCoercive_appLBilin Omega hOmega)).1
  have hcoerc := (Classical.choose_spec (isCoercive_appLBilin Omega hOmega)).2
  have hlower : ∀ w : H20Space Omega, Real.sqrt c * ‖w‖ ≤ ‖appH20Embed Omega w‖ := fun w => by
    have hsq : (Real.sqrt c * ‖w‖) ^ 2 ≤ ‖appH20Embed Omega w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, applicationE_norm_sq_eq]
      change c * ‖w‖ ^ 2 ≤ ‖h20SecondDerivL Omega w‖ ^ 2 + ‖h20ValueL Omega w‖ ^ 2
      have hw := hcoerc w
      change c * ‖w‖ * ‖w‖ ≤
        ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega w⟫_ℝ +
          ⟪h20ValueL Omega w, h20ValueL Omega w⟫_ℝ at hw
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hw
      nlinarith [sq_nonneg ‖w‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  have hinj : Function.Injective (appH20Embed Omega) := by
    intro w₁ w₂ heq
    have hzero : ‖appH20Embed Omega (w₁ - w₂)‖ = 0 := by
      rw [map_sub, heq, sub_self, norm_zero]
    have hle := hlower (w₁ - w₂)
    rw [hzero] at hle
    have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hnorm0 : ‖w₁ - w₂‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let eLin : H20Space Omega ≃ₗ[ℝ] appH20Range Omega :=
    LinearEquiv.ofInjective (appH20Embed Omega).toLinearMap hinj
  let e : H20Space Omega ≃L[ℝ] appH20Range Omega :=
    { eLin with
      continuous_toFun := (appH20Embed Omega).continuous.subtype_mk _
      continuous_invFun := by
        have hlip : LipschitzWith (Real.sqrt c)⁻¹.toNNReal eLin.symm := by
          refine AddMonoidHomClass.lipschitz_of_bound_nnNorm eLin.symm
            (Real.sqrt c)⁻¹.toNNReal fun y => ?_
          have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
          have hcoe : ((Real.sqrt c)⁻¹.toNNReal : ℝ) = (Real.sqrt c)⁻¹ :=
            Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, hcoe,
            inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
          have hy : (appH20Embed Omega (eLin.symm y) : ApplicationE Omega) =
              (y : ApplicationE Omega) :=
            congrArg Subtype.val (eLin.apply_symm_apply y)
          calc Real.sqrt c * ‖eLin.symm y‖
              ≤ ‖appH20Embed Omega (eLin.symm y)‖ := hlower (eLin.symm y)
            _ = ‖(y : ApplicationE Omega)‖ := by rw [hy]
            _ = ‖y‖ := rfl
        exact hlip.continuous }
  let riesz : appH20Range Omega ≃L[ℝ] StrongDual ℝ (appH20Range Omega) :=
    (InnerProductSpace.toDual ℝ (appH20Range Omega)).toContinuousLinearEquiv
  let dualMap : StrongDual ℝ (appH20Range Omega) ≃L[ℝ] HMinus2Space Omega :=
    { toFun := fun f => f.comp e.toContinuousLinearMap
      invFun := fun g => g.comp e.symm.toContinuousLinearMap
      map_add' := fun f₁ f₂ => by ext w; rfl
      map_smul' := fun r f => by ext w; rfl
      left_inv := fun f => by ext y; simp
      right_inv := fun g => by ext w; simp
      continuous_toFun := (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).continuous
      continuous_invFun := (ContinuousLinearMap.precomp ℝ e.symm.toContinuousLinearMap).continuous }
  refine
    { toLinearMap := (appL Omega).toLinearMap
      invFun := fun g => e.symm (riesz.symm (dualMap.symm g))
      left_inv := fun w => ?_
      right_inv := fun g => ?_
      continuous_toFun := (appL Omega).continuous
      continuous_invFun :=
        e.symm.continuous.comp (riesz.symm.continuous.comp dualMap.symm.continuous) }
  · change e.symm (riesz.symm (dualMap.symm (appL Omega w))) = w
    suffices h : riesz.symm (dualMap.symm (appL Omega w)) = e w by rw [h, e.symm_apply_apply]
    apply riesz.injective
    ext y
    rw [riesz.apply_symm_apply]
    change appL Omega w (e.symm y) = ⟪e w, y⟫_ℝ
    have hy : (appH20Embed Omega (e.symm y) : ApplicationE Omega) = (y : ApplicationE Omega) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    rw [appL_apply_apply]
    change ⟪h20SecondDerivL Omega w, h20SecondDerivL Omega (e.symm y)⟫_ℝ +
      ⟪h20ValueL Omega w, h20ValueL Omega (e.symm y)⟫_ℝ =
      ⟪(appH20Embed Omega w : ApplicationE Omega), (y : ApplicationE Omega)⟫_ℝ
    rw [← hy, WithLp.prod_inner_apply]
    rfl
  · ext phi
    change appL Omega (e.symm (riesz.symm (dualMap.symm g))) phi = g phi
    set y : appH20Range Omega := riesz.symm (dualMap.symm g)
    have hy : (appH20Embed Omega (e.symm y) : ApplicationE Omega) = (y : ApplicationE Omega) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    rw [appL_apply_apply]
    have hinner : ⟪h20SecondDerivL Omega (e.symm y), h20SecondDerivL Omega phi⟫_ℝ +
        ⟪h20ValueL Omega (e.symm y), h20ValueL Omega phi⟫_ℝ =
        ⟪y, e phi⟫_ℝ := by
      change ⟪(appH20Embed Omega (e.symm y) : ApplicationE Omega),
          (appH20Embed Omega phi : ApplicationE Omega)⟫_ℝ =
        ⟪(y : ApplicationE Omega), (appH20Embed Omega phi : ApplicationE Omega)⟫_ℝ
      rw [hy]
    rw [hinner]
    have hriesz : riesz y (e phi) = (dualMap.symm g) (e phi) :=
      DFunLike.congr_fun (riesz.apply_symm_apply (dualMap.symm g)) (e phi)
    change riesz y (e phi) = g phi
    rw [hriesz]
    change g (e.symm (e phi)) = g phi
    rw [e.symm_apply_apply]

/-- `appLEquiv` agrees pointwise with `appL`. -/
theorem appLEquiv_apply (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (w : H20Space Omega) :
    appLEquiv Omega hOmega w = appL Omega w := by rfl

/-- **Proposition 4.1** of Benabdallah and Souilah:
on any bounded open set `Ω ⊆ ℝ`, `L : H₀²(Ω) → H⁻²(Ω)` is continuous, linear, and bijective. -/
theorem bijective_appL (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    Function.Bijective (appL Omega) := by
  exact (appLEquiv Omega hOmega).bijective

/-! ## Coupling Operator `G(V) = u + v` (`Proposition 4.2`) -/

/-- Underlying linear map of the coupling operator `G : E →ₗ[ℝ] H⁻²(Ω)`. -/
@[nolint defsWithUnderscore, expose]
def appGLinear (Omega : Opens ℝ) : ApplicationE Omega →ₗ[ℝ] HMinus2Space Omega where
  toFun V :=
    ((InnerProductSpace.toDual ℝ (L2Space Omega)) (V.fst + V.snd)).comp (h20ValueL Omega)
  map_add' V₁ V₂ := by
    ext phi
    rw [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, WithLp.add_fst, WithLp.add_snd,
      add_add_add_comm, inner_add_left]
  map_smul' c V := by
    ext phi
    rw [RingHom.id_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, WithLp.smul_fst, WithLp.smul_snd, ← smul_add,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- Operator-norm bound `‖appGLinear Omega V‖ ≤ √2 ‖V‖`. -/
theorem appG_bound (Omega : Opens ℝ) (V : ApplicationE Omega) :
    ‖appGLinear Omega V‖ ≤ Real.sqrt 2 * ‖V‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun phi => ?_
  change |⟪V.fst + V.snd, h20ValueL Omega phi⟫_ℝ| ≤ Real.sqrt 2 * ‖V‖ * ‖phi‖
  have hsum_sq : (‖V.fst‖ + ‖V.snd‖) ^ 2 ≤ (Real.sqrt 2 * ‖V‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), applicationE_norm_sq_eq]
    nlinarith [sq_nonneg (‖V.fst‖ - ‖V.snd‖)]
  have hsum : ‖V.fst‖ + ‖V.snd‖ ≤ Real.sqrt 2 * ‖V‖ :=
    nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsum_sq)
  calc |⟪V.fst + V.snd, h20ValueL Omega phi⟫_ℝ|
      ≤ ‖V.fst + V.snd‖ * ‖h20ValueL Omega phi‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖V.fst‖ + ‖V.snd‖) * ‖phi‖ :=
        mul_le_mul (norm_add_le _ _) (norm_h20ValueL_le Omega phi)
          (norm_nonneg _) (by positivity)
    _ ≤ (Real.sqrt 2 * ‖V‖) * ‖phi‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

/-- The continuous linear coupling operator `G : E →L[ℝ] H⁻²(Ω)` mapping `V = (u, v)` to the
functional `ϕ ↦ ⟪u + v, ϕ⟫_{L²(Ω)}` ([Benabdallah--Souilah, Section 4], Equation (7) and
Proposition 4.2). Note that Problem `(P')` (`main.tex:219`) writes
`0 = w_{xxxx} + w + u + v` (i.e. `L(w) = -G(V)`), whereas Equation (7) (`main.tex:243,262,264`)
writes `0 = L(w) - G(V)` with `G(V) = u + v`. -/
@[nolint defsWithUnderscore, expose]
def appG (Omega : Opens ℝ) : ApplicationE Omega →L[ℝ] HMinus2Space Omega where
  toLinearMap := appGLinear Omega
  cont := AddMonoidHomClass.continuous_of_bound (appGLinear Omega) (Real.sqrt 2) (appG_bound Omega)

/-- Evaluation formula for `appG Omega`. -/
theorem appG_apply_apply (Omega : Opens ℝ) (V : ApplicationE Omega) (phi : H20Space Omega) :
    appG Omega V phi = ⟪V.fst + V.snd, h20ValueL Omega phi⟫_ℝ := rfl

/-- **Proposition 4.2** of Benabdallah and Souilah:
the linear operator `G : E → H⁻²(Ω)` satisfies `‖G(V)‖_{H⁻²(Ω)} ≤ √2 ‖V‖_E`. -/
theorem norm_appG_le (Omega : Opens ℝ) (V : ApplicationE Omega) :
    ‖appG Omega V‖ ≤ Real.sqrt 2 * ‖V‖ := by
  have hnorm : ‖appG Omega‖ ≤ Real.sqrt 2 :=
    ContinuousLinearMap.opNorm_le_bound (appG Omega) (Real.sqrt_nonneg 2) (appG_bound Omega)
  exact ((appG Omega).le_opNorm V).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg V))

/-! ## Dirichlet Laplacian `A` and Lumer–Phillips Generation (`Propositions 4.3–4.4`,
`Theorem 4.5`) -/

/-- The subspace `H²(Ω) ∩ H₀¹(Ω)` inside `H²(Ω)`. -/
@[nolint defsWithUnderscore]
def h2InterH10Submodule (Omega : Opens ℝ) : Submodule ℝ (H2Space Omega) where
  carrier := {u : H2Space Omega |
    TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2}
  zero_mem' := by
    change TauCeti.Wkp.lowerOrder 1 (0 : H2Space Omega) ∈ TauCeti.w1p0Submodule volume Omega 2
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]
    exact (TauCeti.w1p0Submodule volume Omega 2).zero_mem
  add_mem' {u v} hu hv := by
    have hu' : TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) 1 u ∈
        TauCeti.w1p0Submodule volume Omega 2 := by
      rw [TauCeti.Wkp.lowerOrderL_apply]; exact hu
    have hv' : TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) 1 v ∈
        TauCeti.w1p0Submodule volume Omega 2 := by
      rw [TauCeti.Wkp.lowerOrderL_apply]; exact hv
    change TauCeti.Wkp.lowerOrder 1 (u + v) ∈ TauCeti.w1p0Submodule volume Omega 2
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_add]
    exact (TauCeti.w1p0Submodule volume Omega 2).add_mem hu' hv'
  smul_mem' c {u} hu := by
    have hu' : TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) 1 u ∈
        TauCeti.w1p0Submodule volume Omega 2 := by
      rw [TauCeti.Wkp.lowerOrderL_apply]; exact hu
    change TauCeti.Wkp.lowerOrder 1 (c • u) ∈ TauCeti.w1p0Submodule volume Omega 2
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_smul]
    exact (TauCeti.w1p0Submodule volume Omega 2).smul_mem c hu'

/-- Inclusion of `H²(Ω) ∩ H₀¹(Ω)` into `L²(Ω)`. -/
@[nolint defsWithUnderscore]
def valH2InterH10 (Omega : Opens ℝ) : h2InterH10Submodule Omega →ₗ[ℝ] L2Space Omega :=
  (h2ValueL Omega).toLinearMap.domRestrict (h2InterH10Submodule Omega)

theorem injective_valH2InterH10 (Omega : Opens ℝ) :
    Function.Injective (valH2InterH10 Omega) := by
  intro u₁ u₂ heq
  have hv : h2ValueL Omega u₁.1 = h2ValueL Omega u₂.1 := heq
  rw [h2ValueL_apply, h2ValueL_apply] at hv
  exact Subtype.ext (TauCeti.Wkp.ext 2 hv)

/-- The 1D Dirichlet Laplacian `u ↦ u_{xx}` with domain `H²(Ω) ∩ H₀¹(Ω)` in `L²(Ω)`. -/
@[nolint defsWithUnderscore]
def laplacian1D (Omega : Opens ℝ) : L2Space Omega →ₗ.[ℝ] L2Space Omega where
  domain := LinearMap.range (valH2InterH10 Omega)
  toFun :=
    ((h2SecondDerivL Omega).toLinearMap.domRestrict (h2InterH10Submodule Omega)).comp
      (LinearEquiv.ofInjective (valH2InterH10 Omega)
        (injective_valH2InterH10 Omega)).symm.toLinearMap

private theorem mem_laplacian1D_domain (Omega : Opens ℝ) (u : H2Space Omega)
    (hu : u ∈ h2InterH10Submodule Omega) :
    h2ValueL Omega u ∈ (laplacian1D Omega).domain :=
  LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩

private theorem laplacian1D_apply_val (Omega : Opens ℝ) (u : H2Space Omega)
    (hu : u ∈ h2InterH10Submodule Omega) :
    laplacian1D Omega ⟨h2ValueL Omega u, mem_laplacian1D_domain Omega u hu⟩ =
      h2SecondDerivL Omega u := by
  have hsymm :
      (LinearEquiv.ofInjective (valH2InterH10 Omega) (injective_valH2InterH10 Omega)).symm
        ⟨valH2InterH10 Omega ⟨u, hu⟩, LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩⟩ = ⟨u, hu⟩ :=
    LinearEquiv.symm_apply_apply
      (LinearEquiv.ofInjective (valH2InterH10 Omega) (injective_valH2InterH10 Omega)) ⟨u, hu⟩
  change ((h2SecondDerivL Omega).toLinearMap.domRestrict (h2InterH10Submodule Omega))
    ((LinearEquiv.ofInjective (valH2InterH10 Omega) (injective_valH2InterH10 Omega)).symm
      ⟨valH2InterH10 Omega ⟨u, hu⟩, LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩⟩) =
    h2SecondDerivL Omega u
  rw [hsymm]
  rfl

/-- The diagonal 1D Dirichlet Laplacian `A(u, v) = (u_{xx}, v_{xx})` on
`D(A) = (H²(Ω) ∩ H₀¹(Ω)) × (H²(Ω) ∩ H₀¹(Ω))` in `E = L²(Ω) × L²(Ω)`
([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
def appA (Omega : Opens ℝ) : ApplicationE Omega →ₗ.[ℝ] ApplicationE Omega where
  domain :=
    (laplacian1D Omega).domain.comap
        (WithLp.fstL 2 ℝ (L2Space Omega) (L2Space Omega)).toLinearMap ⊓
      (laplacian1D Omega).domain.comap
        (WithLp.sndL 2 ℝ (L2Space Omega) (L2Space Omega)).toLinearMap
  toFun :=
    { toFun := fun V =>
        WithLp.toLp 2 (laplacian1D Omega ⟨V.1.fst, V.2.1⟩, laplacian1D Omega ⟨V.1.snd, V.2.2⟩)
      map_add' := fun V₁ V₂ => by
        apply WithLp.ofLp_injective
        apply Prod.ext
        · exact (laplacian1D Omega).map_add ⟨V₁.1.fst, V₁.2.1⟩ ⟨V₂.1.fst, V₂.2.1⟩
        · exact (laplacian1D Omega).map_add ⟨V₁.1.snd, V₁.2.2⟩ ⟨V₂.1.snd, V₂.2.2⟩
      map_smul' := fun c V => by
        apply WithLp.ofLp_injective
        apply Prod.ext
        · exact (laplacian1D Omega).map_smul c ⟨V.1.fst, V.2.1⟩
        · exact (laplacian1D Omega).map_smul c ⟨V.1.snd, V.2.2⟩ }

/-- **Proposition 4.3** of Benabdallah and Souilah:
the operator `A` is dissipative on `E`, i.e., `⟪A V, V⟫_E ≤ 0` for all `V ∈ D(A)`. -/
theorem isDissipative_appA (Omega : Opens ℝ) :
    TauCeti.Semigroups.IsDissipative (appA Omega) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  rintro ⟨V, hV1, hV2⟩
  obtain ⟨⟨u, hu⟩, hVu⟩ := LinearMap.mem_range.mp hV1
  obtain ⟨⟨v, hv⟩, hVv⟩ := LinearMap.mem_range.mp hV2
  have hVu' : h2ValueL Omega u = V.fst := hVu
  have hVv' : h2ValueL Omega v = V.snd := hVv
  rw [WithLp.prod_inner_apply]
  change ⟪laplacian1D Omega ⟨V.fst, hV1⟩, V.fst⟫_ℝ +
    ⟪laplacian1D Omega ⟨V.snd, hV2⟩, V.snd⟫_ℝ ≤ 0
  have hfst_eq : (⟨V.fst, hV1⟩ : (laplacian1D Omega).domain) =
      ⟨h2ValueL Omega u, mem_laplacian1D_domain Omega u hu⟩ := Subtype.ext hVu'.symm
  have hsnd_eq : (⟨V.snd, hV2⟩ : (laplacian1D Omega).domain) =
      ⟨h2ValueL Omega v, mem_laplacian1D_domain Omega v hv⟩ := Subtype.ext hVv'.symm
  rw [hfst_eq, hsnd_eq, ← hVu', ← hVv',
    laplacian1D_apply_val Omega u hu, laplacian1D_apply_val Omega v hv]
  have hu_le : ⟪h2SecondDerivL Omega u, h2ValueL Omega u⟫_ℝ ≤ 0 := by
    rw [inner_h2SecondDeriv_value_eq Omega u hu]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hv_le : ⟪h2SecondDerivL Omega v, h2ValueL Omega v⟫_ℝ ≤ 0 := by
    rw [inner_h2SecondDeriv_value_eq Omega v hv]
    exact neg_nonpos.mpr (sq_nonneg _)
  linarith

/-- **Proposition 4.4** of Benabdallah and Souilah:
the operator `A` is m-dissipative (`R(I - A) = E`). -/
theorem isMDissipative_appA (Omega : Opens ℝ) :
    TauCeti.Semigroups.IsMDissipative (appA Omega) := by
  refine (isDissipative_appA Omega).isMDissipative zero_lt_one fun g => ?_
  dsimp only
  obtain ⟨u, ⟨hu0, hueq⟩, _⟩ := existsUnique_elliptic1D_h2_inter_h10 Omega g.fst
  obtain ⟨v, ⟨hv0, hveq⟩, _⟩ := existsUnique_elliptic1D_h2_inter_h10 Omega g.snd
  refine ⟨⟨WithLp.toLp 2 (h2ValueL Omega u, h2ValueL Omega v),
    ⟨mem_laplacian1D_domain Omega u hu0, mem_laplacian1D_domain Omega v hv0⟩⟩, ?_⟩
  rw [one_smul]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change h2ValueL Omega u -
      laplacian1D Omega ⟨h2ValueL Omega u, mem_laplacian1D_domain Omega u hu0⟩ = g.fst
    rw [laplacian1D_apply_val Omega u hu0]; exact hueq
  · change h2ValueL Omega v -
      laplacian1D Omega ⟨h2ValueL Omega v, mem_laplacian1D_domain Omega v hv0⟩ = g.snd
    rw [laplacian1D_apply_val Omega v hv0]; exact hveq

/-- Density of `D(A) = (H²(Ω) ∩ H₀¹(Ω))²` in `E = L²(Ω) × L²(Ω)`. -/
theorem dense_domain_appA (Omega : Opens ℝ) :
    Dense ((appA Omega).domain : Set (ApplicationE Omega)) := by
  have hrange_eq : Set.range (valH2InterH10 Omega) =
      (h2ValueL Omega) ''
        {u : H2Space Omega |
          TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2} := by
    ext x; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  have hd : Dense (Set.range (valH2InterH10 Omega)) := by
    rw [hrange_eq]; exact dense_h2_inter_h10_values Omega
  have hprod : Dense (Set.range (valH2InterH10 Omega) ×ˢ Set.range (valH2InterH10 Omega)) :=
    hd.prod hd
  rw [dense_iff_closure_eq]; ext V
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  have hmem : (V.fst, V.snd) ∈
      closure (Set.range (valH2InterH10 Omega) ×ˢ Set.range (valH2InterH10 Omega)) :=
    hprod (V.fst, V.snd)
  rw [closure_prod_eq] at hmem
  have h1 : V.fst ∈ closure (Set.range (valH2InterH10 Omega)) := hmem.1
  have h2 : V.snd ∈ closure (Set.range (valH2InterH10 Omega)) := hmem.2
  rw [Metric.mem_closure_iff] at h1 h2 ⊢
  intro ε hε
  obtain ⟨x, ⟨⟨u, hu⟩, rfl⟩, hxu⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨y, ⟨⟨v, hv⟩, rfl⟩, hyv⟩ := h2 (ε / 2) (half_pos hε)
  let W : ApplicationE Omega :=
    WithLp.toLp 2 (valH2InterH10 Omega ⟨u, hu⟩, valH2InterH10 Omega ⟨v, hv⟩)
  have hW_mem : W ∈ (appA Omega).domain :=
    ⟨LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩, LinearMap.mem_range.mpr ⟨⟨v, hv⟩, rfl⟩⟩
  refine ⟨W, hW_mem, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖V - W‖ ^ 2 ≤
      (dist V.fst (valH2InterH10 Omega ⟨u, hu⟩) +
        dist V.snd (valH2InterH10 Omega ⟨v, hv⟩)) ^ 2 := by
    rw [applicationE_norm_sq_eq, dist_eq_norm, dist_eq_norm]
    simp only [W, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (V.fst - valH2InterH10 Omega ⟨u, hu⟩),
      norm_nonneg (V.snd - valH2InterH10 Omega ⟨v, hv⟩)]
  have hlin := nonneg_le_nonneg_of_sq_le_sq (add_nonneg dist_nonneg dist_nonneg)
    (by simpa only [sq] using hsq)
  linarith

/-- **Theorem 4.5** of Benabdallah and Souilah:
the operator `A` generates a `C₀`-semigroup of contractions on `E = L²(Ω) × L²(Ω)`. -/
theorem exists_contractionSemigroup_appA (Omega : Opens ℝ) :
    ∃ T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE Omega),
      T.toStronglyContinuousSemigroup.generator = appA Omega :=
  (isMDissipative_appA Omega).exists_contractionSemigroup_generator_eq (dense_domain_appA Omega)

/-! ## Nonlinearity `F(u, v, w) = (wv + uw, wv + u)` (`Lemma 4.6`) -/

/-- The quadratic nonlinear reaction operator `F : X → E` given by
`F(u, v, w) = (wv + uw, wv + u)` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
def appF (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (U : ApplicationX Omega) : ApplicationE Omega :=
  WithLp.toLp 2
    (mulH20L2 Omega hOmega U.snd U.fst.snd + mulH20L2 Omega hOmega U.snd U.fst.fst,
     mulH20L2 Omega hOmega U.snd U.fst.snd + U.fst.fst)

/-- **Lemma 4.6** of Benabdallah and Souilah:
the nonlinear operator `F : X → E` is locally Lipschitz continuous. -/
theorem isLocallyLip_appF (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ L_C : ℝ, 0 ≤ L_C ∧ ∀ U₁ U₂ : ApplicationX Omega,
      ‖U₁‖ ≤ C → ‖U₂‖ ≤ C → ‖appF Omega hOmega U₁ - appF Omega hOmega U₂‖ ≤ L_C * ‖U₁ - U₂‖ := by
  obtain ⟨C_emb, hC_emb, hemb⟩ := exists_norm_embedH20ToLInfty_le Omega hOmega
  refine ⟨5 * C_emb * C + 1, by positivity, fun U₁ U₂ hU₁ hU₂ => ?_⟩
  let u₁ := U₁.fst.fst; let v₁ := U₁.fst.snd; let w₁ := U₁.snd
  let u₂ := U₂.fst.fst; let v₂ := U₂.fst.snd; let w₂ := U₂.snd
  have hu₁ : ‖u₁‖ ≤ C := by
    have h1 : ‖u₁‖ ≤ ‖U₁.fst‖ := by
      have hsq : ‖u₁‖ ^ 2 ≤ ‖U₁.fst‖ ^ 2 := by
        dsimp only [u₁]
        rw [applicationE_norm_sq_eq]; nlinarith [sq_nonneg ‖U₁.fst.snd‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    exact h1.trans ((pdaeProductSpace_fst_norm_le U₁).trans hU₁)
  have hv₁ : ‖v₁‖ ≤ C := by
    have h1 : ‖v₁‖ ≤ ‖U₁.fst‖ := by
      have hsq : ‖v₁‖ ^ 2 ≤ ‖U₁.fst‖ ^ 2 := by
        dsimp only [v₁]
        rw [applicationE_norm_sq_eq]; nlinarith [sq_nonneg ‖U₁.fst.fst‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    exact h1.trans ((pdaeProductSpace_fst_norm_le U₁).trans hU₁)
  have hw₂ : ‖w₂‖ ≤ C := (pdaeProductSpace_snd_norm_le U₂).trans hU₂
  have hdu : ‖u₁ - u₂‖ ≤ ‖U₁ - U₂‖ := by
    have h1 : ‖u₁ - u₂‖ ≤ ‖(U₁ - U₂).fst‖ := by
      have hsq : ‖u₁ - u₂‖ ^ 2 ≤ ‖(U₁ - U₂).fst‖ ^ 2 := by
        dsimp only [u₁, u₂]
        rw [applicationE_norm_sq_eq]
        simp only [WithLp.sub_fst]
        nlinarith [sq_nonneg ‖U₁.fst.snd - U₂.fst.snd‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    exact h1.trans (pdaeProductSpace_fst_norm_le (U₁ - U₂))
  have hdv : ‖v₁ - v₂‖ ≤ ‖U₁ - U₂‖ := by
    have h1 : ‖v₁ - v₂‖ ≤ ‖(U₁ - U₂).fst‖ := by
      have hsq : ‖v₁ - v₂‖ ^ 2 ≤ ‖(U₁ - U₂).fst‖ ^ 2 := by
        dsimp only [v₁, v₂]
        rw [applicationE_norm_sq_eq]
        simp only [WithLp.sub_fst, WithLp.sub_snd]
        nlinarith [sq_nonneg ‖U₁.fst.fst - U₂.fst.fst‖]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    exact h1.trans (pdaeProductSpace_fst_norm_le (U₁ - U₂))
  have hdw : ‖w₁ - w₂‖ ≤ ‖U₁ - U₂‖ := pdaeProductSpace_snd_norm_le (U₁ - U₂)
  have hbilin : ∀ {w_a w_b : H20Space Omega} {f_a f_b : L2Space Omega},
      ‖w_b‖ ≤ C → ‖f_a‖ ≤ C →
        ‖mulH20L2 Omega hOmega w_a f_a - mulH20L2 Omega hOmega w_b f_b‖ ≤
          C_emb * C * (‖w_a - w_b‖ + ‖f_a - f_b‖) := by
    intro w_a w_b f_a f_b hwb hfa
    have hsplit : mulH20L2 Omega hOmega w_a f_a - mulH20L2 Omega hOmega w_b f_b =
        mulH20L2 Omega hOmega (w_a - w_b) f_a + mulH20L2 Omega hOmega w_b (f_a - f_b) := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have ht1 : ‖mulH20L2 Omega hOmega (w_a - w_b) f_a‖ ≤ C_emb * C * ‖w_a - w_b‖ := by
      calc ‖mulH20L2 Omega hOmega (w_a - w_b) f_a‖
          ≤ ‖embedH20ToLInfty Omega hOmega (w_a - w_b)‖ * ‖f_a‖ :=
            norm_mul_embedH20ToLInfty_le Omega hOmega _ _
        _ ≤ (C_emb * ‖w_a - w_b‖) * C :=
            mul_le_mul (hemb _) hfa (norm_nonneg _) (by positivity)
        _ = C_emb * C * ‖w_a - w_b‖ := by ring
    have ht2 : ‖mulH20L2 Omega hOmega w_b (f_a - f_b)‖ ≤ C_emb * C * ‖f_a - f_b‖ := by
      calc ‖mulH20L2 Omega hOmega w_b (f_a - f_b)‖
          ≤ ‖embedH20ToLInfty Omega hOmega w_b‖ * ‖f_a - f_b‖ :=
            norm_mul_embedH20ToLInfty_le Omega hOmega _ _
        _ ≤ (C_emb * ‖w_b‖) * ‖f_a - f_b‖ :=
            mul_le_mul_of_nonneg_right (hemb _) (norm_nonneg _)
        _ ≤ (C_emb * C) * ‖f_a - f_b‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwb hC_emb.le) (norm_nonneg _)
    linarith [norm_add_le (mulH20L2 Omega hOmega (w_a - w_b) f_a)
      (mulH20L2 Omega hOmega w_b (f_a - f_b))]
  have hwv : ‖mulH20L2 Omega hOmega w₁ v₁ - mulH20L2 Omega hOmega w₂ v₂‖ ≤
      2 * C_emb * C * ‖U₁ - U₂‖ := by
    have hb := hbilin (w_a := w₁) (w_b := w₂) (f_a := v₁) (f_b := v₂) hw₂ hv₁
    have hsum : C_emb * C * (‖w₁ - w₂‖ + ‖v₁ - v₂‖) ≤ 2 * C_emb * C * ‖U₁ - U₂‖ := by
      have hcc : 0 ≤ C_emb * C := by positivity
      calc C_emb * C * (‖w₁ - w₂‖ + ‖v₁ - v₂‖)
          ≤ C_emb * C * (‖U₁ - U₂‖ + ‖U₁ - U₂‖) := mul_le_mul_of_nonneg_left (by linarith) hcc
        _ = 2 * C_emb * C * ‖U₁ - U₂‖ := by ring
    exact hb.trans hsum
  have hwu : ‖mulH20L2 Omega hOmega w₁ u₁ - mulH20L2 Omega hOmega w₂ u₂‖ ≤
      2 * C_emb * C * ‖U₁ - U₂‖ := by
    have hb := hbilin (w_a := w₁) (w_b := w₂) (f_a := u₁) (f_b := u₂) hw₂ hu₁
    have hsum : C_emb * C * (‖w₁ - w₂‖ + ‖u₁ - u₂‖) ≤ 2 * C_emb * C * ‖U₁ - U₂‖ := by
      have hcc : 0 ≤ C_emb * C := by positivity
      calc C_emb * C * (‖w₁ - w₂‖ + ‖u₁ - u₂‖)
          ≤ C_emb * C * (‖U₁ - U₂‖ + ‖U₁ - U₂‖) := mul_le_mul_of_nonneg_left (by linarith) hcc
        _ = 2 * C_emb * C * ‖U₁ - U₂‖ := by ring
    exact hb.trans hsum
  have hcomp1 : ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).fst‖ ≤
      4 * C_emb * C * ‖U₁ - U₂‖ := by
    simp only [WithLp.sub_fst, appF, WithLp.toLp_fst]
    change ‖(mulH20L2 Omega hOmega w₁ v₁ + mulH20L2 Omega hOmega w₁ u₁) -
        (mulH20L2 Omega hOmega w₂ v₂ + mulH20L2 Omega hOmega w₂ u₂)‖ ≤ 4 * C_emb * C * ‖U₁ - U₂‖
    rw [show (mulH20L2 Omega hOmega w₁ v₁ + mulH20L2 Omega hOmega w₁ u₁) -
        (mulH20L2 Omega hOmega w₂ v₂ + mulH20L2 Omega hOmega w₂ u₂) =
        (mulH20L2 Omega hOmega w₁ v₁ - mulH20L2 Omega hOmega w₂ v₂) +
          (mulH20L2 Omega hOmega w₁ u₁ - mulH20L2 Omega hOmega w₂ u₂) by abel]
    linarith [norm_add_le (mulH20L2 Omega hOmega w₁ v₁ - mulH20L2 Omega hOmega w₂ v₂)
      (mulH20L2 Omega hOmega w₁ u₁ - mulH20L2 Omega hOmega w₂ u₂)]
  have hcomp2 : ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).snd‖ ≤
      (2 * C_emb * C + 1) * ‖U₁ - U₂‖ := by
    simp only [WithLp.sub_snd, appF, WithLp.toLp_snd]
    change ‖(mulH20L2 Omega hOmega w₁ v₁ + u₁) - (mulH20L2 Omega hOmega w₂ v₂ + u₂)‖ ≤
        (2 * C_emb * C + 1) * ‖U₁ - U₂‖
    rw [show (mulH20L2 Omega hOmega w₁ v₁ + u₁) - (mulH20L2 Omega hOmega w₂ v₂ + u₂) =
        (mulH20L2 Omega hOmega w₁ v₁ - mulH20L2 Omega hOmega w₂ v₂) + (u₁ - u₂) by abel]
    linarith [norm_add_le (mulH20L2 Omega hOmega w₁ v₁ - mulH20L2 Omega hOmega w₂ v₂) (u₁ - u₂)]
  have hsq : ‖appF Omega hOmega U₁ - appF Omega hOmega U₂‖ ^ 2 ≤
      ((5 * C_emb * C + 1) * ‖U₁ - U₂‖) ^ 2 := by
    rw [applicationE_norm_sq_eq, mul_pow]
    have h1 : ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).fst‖ ^ 2 ≤
        (4 * C_emb * C * ‖U₁ - U₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcomp1 2
    have h2 : ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).snd‖ ^ 2 ≤
        ((2 * C_emb * C + 1) * ‖U₁ - U₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcomp2 2
    have hcoeff : (4 * C_emb * C) ^ 2 + (2 * C_emb * C + 1) ^ 2 ≤ (5 * C_emb * C + 1) ^ 2 := by
      have hcc : 0 ≤ C_emb * C := by positivity
      nlinarith [sq_nonneg (C_emb * C)]
    calc ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).fst‖ ^ 2 +
          ‖(appF Omega hOmega U₁ - appF Omega hOmega U₂).snd‖ ^ 2
        ≤ (4 * C_emb * C * ‖U₁ - U₂‖) ^ 2 + ((2 * C_emb * C + 1) * ‖U₁ - U₂‖) ^ 2 := by linarith
      _ = ((4 * C_emb * C) ^ 2 + (2 * C_emb * C + 1) ^ 2) * ‖U₁ - U₂‖ ^ 2 := by ring
      _ ≤ (5 * C_emb * C + 1) ^ 2 * ‖U₁ - U₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-- Time-continuity of the autonomous operator `(t, U) ↦ appF Omega hOmega U`. -/
theorem isTimeContinuous_const_appF (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    IsTimeContinuous (fun _ (U : ApplicationX Omega) => appF Omega hOmega U) :=
  fun _ => continuousOn_const

/-- Uniform-in-time local Lipschitz continuity of `(t, U) ↦ appF Omega hOmega U`. -/
theorem isLocallyLipUniformOnBounded_const_appF (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    IsLocallyLipUniformOnBounded (fun _ (U : ApplicationX Omega) => appF Omega hOmega U) :=
  fun _ _ _ hC =>
    let ⟨L_C, hL_C, hLip⟩ := isLocallyLip_appF Omega hOmega hC
    ⟨L_C, hL_C, fun _ _ U₁ U₂ hU₁ hU₂ => hLip U₁ U₂ hU₁ hU₂⟩

/-! ## Local Existence and Uniqueness (`Theorem 4.7`) -/

/-- Mild solution on `[0, tmax)` to the abstract reformulation Equation (7)
(`main.tex:243,262,264`) of the fourth-order coupled 1D PDAE on `Ω ⊆ ℝ`, where
`0 = L(w) - G(V) = w_{xxxx} + w - (u + v)` ([Benabdallah--Souilah, Section 4]). See
`IsProblemPPrimeMildSolIco` for the literal algebraic sign `0 = w_{xxxx} + w + u + v` in
Problem `(P')` (`main.tex:219`). -/
@[nolint defsWithUnderscore]
abbrev IsApplicationPDAEMildSolIco (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE Omega))
    (V₀ : ApplicationE Omega) (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX Omega) : Prop :=
  IsPDAEMildSolIco T.toStronglyContinuousSemigroup
    (fun _ U => appF Omega hOmega U) (appL Omega) (fun _ V => appG Omega V) V₀ tmax U

/-- Mild solution on `[0, tmax)` to the literal Problem `(P')` (`main.tex:219`) on
`Ω ⊆ ℝ`, whose algebraic constraint `0 = w_{xxxx} + w + u + v` corresponds to
`appL Omega w = -appG Omega V` ([Benabdallah--Souilah, Section 4]). -/
@[nolint defsWithUnderscore]
abbrev IsProblemPPrimeMildSolIco (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE Omega))
    (V₀ : ApplicationE Omega) (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX Omega) : Prop :=
  IsPDAEMildSolIco T.toStronglyContinuousSemigroup
    (fun _ U => appF Omega hOmega U) (appL Omega) (fun _ V => -appG Omega V) V₀ tmax U

/-- **Theorem 4.7** of Benabdallah and Souilah for the abstract reformulation Equation (7)
(`0 = L(w) - G(V) = w_{xxxx} + w - (u + v)`):
for any bounded open set `Ω ⊆ ℝ` and every initial datum `V₀ = (u₀, v₀) ∈ E = L²(Ω) × L²(Ω)`,
the coupled fourth-order nonlinear PDAE of Equation (7) admits a unique maximal
local mild solution `U = (u, v, w) ∈ C([0, tmax), X)` with `0 < tmax ≤ +∞`, together with the
finite-time blow-up alternative `lim_{t → tmax⁻} ‖V(t)‖_E = +∞` when `tmax < +∞`. -/
theorem existsUnique_maximal_applicationPDAE (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) (V₀ : ApplicationE Omega) :
    ∃ (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE Omega))
      (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX Omega),
      T.toStronglyContinuousSemigroup.generator = appA Omega ∧
      0 < tmax ∧
      (∀ t, ¬InHalfOpenNNReal t tmax → U t = 0) ∧
      IsApplicationPDAEMildSolIco Omega hOmega T V₀ tmax U ∧
      (∀ (tmax' : WithTop ℝ≥0) (U' : ℝ → ApplicationX Omega),
        IsApplicationPDAEMildSolIco Omega hOmega T V₀ tmax' U' →
          tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → U' t = U t) ∧
      (∀ Tmax : ℝ≥0, tmax = (Tmax : WithTop ℝ≥0) →
        Tendsto (fun t => ‖(U t).fst‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop ∧
        Tendsto (fun t => ‖U t‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop) := by
  obtain ⟨T, hT_gen⟩ := exists_contractionSemigroup_appA Omega
  obtain ⟨tmax, U, htmax, hzero, hsol, hmax, hblow⟩ :=
    existsUnique_maximal_pdaeMildSol T.toStronglyContinuousSemigroup
      (isTimeContinuous_const_appF Omega hOmega)
      (isLocallyLipUniformOnBounded_const_appF Omega hOmega)
      (appLEquiv Omega hOmega)
      (G := fun _ V => appG Omega V)
      (fun _ => continuousOn_const)
      (fun _ _ _ _ => ⟨Real.sqrt 2, by positivity, fun _ _ V₁ V₂ _ _ => by
        rw [← map_sub (appG Omega) V₁ V₂]; exact norm_appG_le Omega (V₁ - V₂)⟩)
      V₀
  have hLeq : ((appLEquiv Omega hOmega : H20Space Omega ≃L[ℝ] HMinus2Space Omega) :
      H20Space Omega →L[ℝ] HMinus2Space Omega) = appL Omega := by
    ext w phi; exact DFunLike.congr_fun (appLEquiv_apply Omega hOmega w) phi
  rw [hLeq] at hsol hmax
  refine ⟨T, tmax, U, hT_gen, htmax, hzero, hsol, ?_, hblow⟩
  intro tmax' U' hsol'
  exact hmax tmax' U' hsol'

/-- **Theorem 4.7** of Benabdallah and Souilah for the literal algebraic constraint of
Problem `(P')` (`0 = w_{xxxx} + w + u + v`, `main.tex:219`), obtained identically with coupling
operator `-appG Omega` (`V ↦ -(u + v)`). -/
theorem existsUnique_maximal_problemPPrime (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) (V₀ : ApplicationE Omega) :
    ∃ (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE Omega))
      (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX Omega),
      T.toStronglyContinuousSemigroup.generator = appA Omega ∧
      0 < tmax ∧
      (∀ t, ¬InHalfOpenNNReal t tmax → U t = 0) ∧
      IsProblemPPrimeMildSolIco Omega hOmega T V₀ tmax U ∧
      (∀ (tmax' : WithTop ℝ≥0) (U' : ℝ → ApplicationX Omega),
        IsProblemPPrimeMildSolIco Omega hOmega T V₀ tmax' U' →
          tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → U' t = U t) ∧
      (∀ Tmax : ℝ≥0, tmax = (Tmax : WithTop ℝ≥0) →
        Tendsto (fun t => ‖(U t).fst‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop ∧
        Tendsto (fun t => ‖U t‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop) := by
  obtain ⟨T, hT_gen⟩ := exists_contractionSemigroup_appA Omega
  obtain ⟨tmax, U, htmax, hzero, hsol, hmax, hblow⟩ :=
    existsUnique_maximal_pdaeMildSol T.toStronglyContinuousSemigroup
      (isTimeContinuous_const_appF Omega hOmega)
      (isLocallyLipUniformOnBounded_const_appF Omega hOmega)
      (appLEquiv Omega hOmega)
      (G := fun _ V => -appG Omega V)
      (fun _ => continuousOn_const)
      (fun _ _ _ _ => ⟨Real.sqrt 2, by positivity, fun _ _ V₁ V₂ _ _ => by
        rw [neg_sub_neg, ← map_sub (appG Omega) V₂ V₁, norm_sub_rev]
        exact norm_appG_le Omega (V₂ - V₁)⟩)
      V₀
  have hLeq : ((appLEquiv Omega hOmega : H20Space Omega ≃L[ℝ] HMinus2Space Omega) :
      H20Space Omega →L[ℝ] HMinus2Space Omega) = appL Omega := by
    ext w phi; exact DFunLike.congr_fun (appLEquiv_apply Omega hOmega w) phi
  rw [hLeq] at hsol hmax
  refine ⟨T, tmax, U, hT_gen, htmax, hzero, hsol, ?_, hblow⟩
  intro tmax' U' hsol'
  exact hmax tmax' U' hsol'

/-! ## Concrete Non-Vacuity Benchmark on `Ω = (0, 1)` -/

/-- The bounded open unit interval `(0, 1) ⊆ ℝ`. -/
@[nolint defsWithUnderscore, expose]
def unitIntervalOpen : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- Non-vacuity benchmark: all hypotheses of `Theorem 4.7` (Equation (7)) are jointly satisfied
on the non-degenerate bounded open domain `Ω = (0, 1) ⊆ ℝ`, yielding a contraction semigroup
generated by `appA`, invertible operator `appL`, and a unique maximal mild solution. -/
theorem applicationPDAE_nonvacuous_unitInterval :
    ∃ (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE unitIntervalOpen))
      (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX unitIntervalOpen),
      T.toStronglyContinuousSemigroup.generator = appA unitIntervalOpen ∧
      0 < tmax ∧
      IsApplicationPDAEMildSolIco unitIntervalOpen (Metric.isBounded_Ioo 0 1) T 0 tmax U := by
  obtain ⟨T, tmax, U, hgen, htmax, _, hsol, _, _⟩ :=
    existsUnique_maximal_applicationPDAE unitIntervalOpen (Metric.isBounded_Ioo 0 1) 0
  exact ⟨T, tmax, U, hgen, htmax, hsol⟩

/-- Non-vacuity benchmark for the literal Problem `(P')` sign (`0 = w_{xxxx} + w + u + v`) on
`Ω = (0, 1) ⊆ ℝ`. -/
theorem problemPPrime_nonvacuous_unitInterval :
    ∃ (T : TauCeti.Semigroups.ContractionSemigroup (ApplicationE unitIntervalOpen))
      (tmax : WithTop ℝ≥0) (U : ℝ → ApplicationX unitIntervalOpen),
      T.toStronglyContinuousSemigroup.generator = appA unitIntervalOpen ∧
      0 < tmax ∧
      IsProblemPPrimeMildSolIco unitIntervalOpen (Metric.isBounded_Ioo 0 1) T 0 tmax U := by
  obtain ⟨T, tmax, U, hgen, htmax, _, hsol, _, _⟩ :=
    existsUnique_maximal_problemPPrime unitIntervalOpen (Metric.isBounded_Ioo 0 1) 0
  exact ⟨T, tmax, U, hgen, htmax, hsol⟩

end Papers.arxiv_2502_06454

end
