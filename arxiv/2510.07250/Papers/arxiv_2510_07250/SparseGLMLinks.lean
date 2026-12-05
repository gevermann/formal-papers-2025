module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_07250.NonlinearExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Even Link Assumptions and Gaussian Inner-Product Tails (`arXiv:2510.07250`, Section 3.2)

Supporting infrastructure for the MSLR-to-GLM reduction in Section 3.2
of Lou, Bresler, and Pananjady (`arXiv:2510.07250`):

- `EvenLinkAssumptions`, together with the single-observation
  TV reduction bound `probTvDist_nonlinearReductionKernel_of_evenLinkAssumptions` on bounded
  parameter sets $\Theta$.
- Concrete verifications for even monomials `θ ^ B` (`evenLinkAssumptions_monomial`), even
  globally analytic links `globallyAnalyticClass R`
  (`evenLinkAssumptions_of_mem_globallyAnalyticClass`), `cos (a * θ)`, `sech`, `(1 + θ^2)⁻¹`,
  `exp (-θ^2)`, and finite linear combinations of even globally analytic links.
- Gaussian inner-product projection law `map_inner_stdGaussian` and two-sided sub-Gaussian tail
  estimate `gaussianReal_abs_ge_le`.

## Source correspondence

- `applications.tex` lines 138--172
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

private lemma constCThm2_def' : constCThm2 = 60000 := constCThm2_def

/-! ### Assumption `assump:link-linear-model` (`EvenLinkAssumptions`) and instances -/

/-- Even-link assumptions for the MSLR-to-GLM reduction:
`f` is even, satisfies `LinkAssumptions f cLink cTildeLink`, and admits a polylogarithmic schedule
`(paramN ε, tauConst, tauExp)` controlling `constCLinkB`, `linkL`, `linkLTilde`, and the Theorem 2
threshold terms. -/
structure EvenLinkAssumptions (f : ℝ → ℝ) (cLink : ℕ) (cTildeLink : ℝ) where
  /-- Symmetry condition `f (-x) = f x`. -/
  even : ∀ x : ℝ, f (-x) = f x
  /-- Derivative moment regularity (`LinkAssumptions`). -/
  linkAssump : LinkAssumptions f cLink cTildeLink
  /-- Polylogarithmic exponent of `τ^2` in `log(tauConst / ε)`. -/
  tauExp : ℕ
  /-- Threshold constant `tauConst ≥ 1` governing the polylogarithmic lower bound on `τ^2`. -/
  tauConst : ℝ
  /-- Lower bound `1 ≤ tauConst`. -/
  htauConst : 1 ≤ tauConst
  /-- Truncation order schedule `N(ε)` for `ε ∈ (0, 1)`. -/
  paramN : ℝ → ℕ
  /-- Base order bound `constCLinkB cLink ≤ 2 * N + 1`. -/
  hN_ge : ∀ {ε : ℝ}, 0 < ε → ε < 1 → constCLinkB cLink ≤ 2 * (paramN ε : ℝ) + 1
  /-- Polylogarithmic truncation order bound from Theorem 2(b). -/
  hN_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    (2 * Real.exp 1 * Real.log (4 * constCLinkB cLink / ε)) ^ (2 * (1 + cLink)) ≤
      2 * (paramN ε : ℝ) + 1
  /-- Upper boundedness of the `linkLTilde` defining set at order `2 * paramN ε`. -/
  hLTildeBdd : ∀ {ε τ : ℝ}, 0 < ε → ε < 1 → 0 < τ →
    BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * paramN ε),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * paramN ε : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|})
  /-- Compatibility of the polylogarithmic threshold `tauConst * (log (tauConst / ε)) ^ tauExp
  ≤ τ^2` with Theorem 2(b)'s parameter conditions. -/
  htau_ge : ∀ {ε τ : ℝ}, 0 < ε → ε < 1 → 0 < τ →
    tauConst * (Real.log (tauConst / ε)) ^ tauExp ≤ τ ^ 2 →
    constCThm2 * (cTildeLink ⊔ 1) ^ 4 *
        (linkL f cTildeLink (2 * paramN ε) ⊔ linkLTilde f cTildeLink (2 * paramN ε) τ ⊔ 1) ^ 2 *
        (paramN ε : ℝ) ^ 2 ≤ τ ^ 2 ∧
      64 * (Real.log (96 / ε)) ^ 2 ≤ tauConst * (Real.log (tauConst / ε)) ^ tauExp ∧
      8 * Real.log (120 / ε) ≤ tauConst * (Real.log (tauConst / ε)) ^ tauExp

/-- Uniform single-observation TV deficiency guarantee derived from `EvenLinkAssumptions`
via `thm_gaussian_mean_nonlinear_part2`. -/
theorem probTvDist_nonlinearReductionKernel_of_evenLinkAssumptions
    {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink : ℝ} (hE : EvenLinkAssumptions f cLink cTildeLink)
    {Θ : Set ℝ} (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
    {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hτ_pos : 0 < τ)
    (hτ_ge : hE.tauConst * (Real.log (hE.tauConst / ε)) ^ hE.tauExp +
      constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2) :
    let N := hE.paramN ε
    let T := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
    1 ≤ N ∧
      sSup ((fun θ : ℝ ↦ probTvDist
        ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
        (nonlinearTargetMeasure f τ θ)) '' Θ) ≤ ε := by
  intro N T
  have h1000 := constCLinkB_ge_thousand cLink
  have hN_ge := hE.hN_ge hε0 hε1
  have hN1 : 1 ≤ N := by
    have hlt : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hlt
  have hsSup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
    by_cases hne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      exact (sq_nonneg θ₀).trans (le_csSup hΘ_bdd ⟨θ₀, hθ₀, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  have hlog_nn : 0 ≤ hE.tauConst * (Real.log (hE.tauConst / ε)) ^ hE.tauExp := by
    have hlog0 : 0 ≤ Real.log (hE.tauConst / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr (hε1.le.trans hE.htauConst))
    exact mul_nonneg (zero_le_one.trans hE.htauConst) (pow_nonneg hlog0 _)
  have hτ_poly : hE.tauConst * (Real.log (hE.tauConst / ε)) ^ hE.tauExp ≤ τ ^ 2 := by
    linarith [mul_nonneg constCThm2_pos.le hsSup_nn]
  obtain ⟨hτ_link, h64, h8⟩ := hE.htau_ge hε0 hε1 hτ_pos hτ_poly
  have hτ_thm : constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 *
      (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
      (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    rw [mul_max_of_nonneg _ _ constCThm2_pos.le]
    refine max_le ?_ (by linarith)
    calc constCThm2 * ((cTildeLink ⊔ 1) ^ 4 *
          (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
        = constCThm2 * (cTildeLink ⊔ 1) ^ 4 *
            (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 *
            (N : ℝ) ^ 2 := by ring
      _ ≤ τ ^ 2 := hτ_link
  have hτ_eps : max (64 * (Real.log (96 / ε)) ^ 2)
      (8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    have h4 : 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤
        constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
      rw [constCThm2_def']; nlinarith
    exact max_le (h64.trans hτ_poly) (by linarith)
  exact ⟨hN1, thm_gaussian_mean_nonlinear_part2 hE.linkAssump hτ_pos hε0 hε1 hN_ge
    (hE.hN_eps hε0 hε1) hΘ_bdd (hE.hLTildeBdd hε0 hε1 hτ_pos) hτ_thm hτ_eps⟩

/-- Verification of `EvenLinkAssumptions` for even monomial links `θ ↦ θ ^ B` (`1 ≤ B`,
`Even B`), including the sparse phase retrieval link `θ ↦ θ ^ 2`. -/
def evenLinkAssumptions_monomial {B : ℕ} (hB : 1 ≤ B) (hEven : Even B) :
    EvenLinkAssumptions (fun θ : ℝ ↦ θ ^ B) (2 * B + 1) (4 * Real.exp 1 * (B : ℝ)) :=
  let cLink : ℕ := 2 * B + 1
  let cTilde : ℝ := 4 * Real.exp 1 * (B : ℝ)
  let B₀ : ℝ := constCLinkB cLink
  let C₁ : ℝ := max (4 * B₀) (Real.exp B₀)
  let kB : ℝ := (2 * Real.exp 1) ^ (4 * (B + 1)) + 1
  let cB : ℝ := max C₁ (constCThm2 * cTilde ^ 4 * kB ^ 2)
  have hB₀_1000 : 1000 ≤ B₀ := constCLinkB_ge_thousand cLink
  have hcB_ge : 4000 ≤ cB :=
    ((by linarith : (4000 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)).trans (le_max_left _ _)
  { even := fun x ↦ hEven.neg_pow x
    linkAssump := linkAssumptions_monomial hB
    tauExp := 8 * (B + 1)
    tauConst := cB
    htauConst := by linarith
    paramN := fun ε ↦ Nat.ceil ((2 * Real.exp 1 * Real.log (cB / ε)) ^ (4 * (B + 1)))
    hN_ge := fun {ε} hε0 hε1 ↦ by
      let L : ℝ := Real.log (cB / ε)
      have hcB_pos : 0 < cB := by linarith
      have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hcB_pos.le hε0 hε1.le))
      have hL_ge_1 : 1 ≤ L := by linarith
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2eL_ge1 : 1 ≤ 2 * Real.exp 1 * L := by nlinarith
      have hpow_ge_L : L ≤ (2 * Real.exp 1 * L) ^ (4 * (B + 1)) :=
        (by nlinarith : L ≤ 2 * Real.exp 1 * L).trans (le_self_pow₀ h2eL_ge1 (by omega))
      have hN_ge_real : (2 * Real.exp 1 * L) ^ (4 * (B + 1)) ≤
          ((Nat.ceil ((2 * Real.exp 1 * L) ^ (4 * (B + 1))) : ℕ) : ℝ) := Nat.le_ceil _
      change B₀ ≤ _
      linarith [hL_ge_B₀.trans (hpow_ge_L.trans hN_ge_real)]
    hN_eps := fun {ε} hε0 _ ↦ by
      let L : ℝ := Real.log (cB / ε)
      have hlog_pos : 0 < Real.log (4 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      have hlog_le : Real.log (4 * B₀ / ε) ≤ L := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)
      have hN_ge_real : (2 * Real.exp 1 * L) ^ (4 * (B + 1)) ≤
          ((Nat.ceil ((2 * Real.exp 1 * L) ^ (4 * (B + 1))) : ℕ) : ℝ) := Nat.le_ceil _
      rw [show 2 * (1 + cLink) = 4 * (B + 1) by dsimp [cLink]; omega]
      exact (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans (hN_ge_real.trans (by linarith))
    hLTildeBdd := fun {ε τ} _ _ hτ_pos ↦ bddAbove_linkLTilde_monomial hB _ hτ_pos
    htau_ge := fun {ε τ} hε0 hε1 _ hτ_ge ↦ by
      let L : ℝ := Real.log (cB / ε)
      let N : ℕ := Nat.ceil ((2 * Real.exp 1 * L) ^ (4 * (B + 1)))
      have hcB_pos : 0 < cB := by linarith
      have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hcB_pos.le hε0 hε1.le))
      have hL_ge_1 : 1 ≤ L := by linarith
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2eL_ge1 : 1 ≤ 2 * Real.exp 1 * L := by nlinarith
      have hpow_ge_L : L ≤ (2 * Real.exp 1 * L) ^ (4 * (B + 1)) :=
        (by nlinarith : L ≤ 2 * Real.exp 1 * L).trans (le_self_pow₀ h2eL_ge1 (by omega))
      have hN_ge_real : (2 * Real.exp 1 * L) ^ (4 * (B + 1)) ≤ (N : ℝ) := Nat.le_ceil _
      have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by
        exact_mod_cast (lt_of_lt_of_le (by linarith) (hpow_ge_L.trans hN_ge_real) : (0 : ℝ) < N))
      have hcTilde_ge8 : 8 ≤ cTilde := by nlinarith [(by exact_mod_cast hB : (1 : ℝ) ≤ (B : ℝ))]
      have hcTilde_max : cTilde ⊔ 1 = cTilde := max_eq_left (by linarith)
      have hN_ub : (N : ℝ) ≤ kB * L ^ (4 * (B + 1)) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * Real.exp 1 * L) ^ (4 * (B + 1)))
        have hLpow1 : 1 ≤ L ^ (4 * (B + 1)) := one_le_pow₀ hL_ge_1
        have hmp := mul_pow (2 * Real.exp 1) L (4 * (B + 1))
        dsimp [kB]
        nlinarith
      have hmain_le : constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) ≤ cB * L ^ (8 * (B + 1)) := by
        rw [hcTilde_max]
        have hN2 : (N : ℝ) ^ 2 ≤ kB ^ 2 * L ^ (8 * (B + 1)) := by
          simpa [mul_pow, ← pow_mul, show 4 * (B + 1) * 2 = 8 * (B + 1) by omega] using
            pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub 2
        calc constCThm2 * (cTilde ^ 4 * (N : ℝ) ^ 2)
            ≤ constCThm2 * (cTilde ^ 4 * (kB ^ 2 * L ^ (8 * (B + 1)))) := by
              gcongr; exact constCThm2_pos.le
          _ ≤ cB * L ^ (8 * (B + 1)) := by
              rw [show constCThm2 * (cTilde ^ 4 * (kB ^ 2 * L ^ (8 * (B + 1)))) =
                (constCThm2 * cTilde ^ 4 * kB ^ 2) * L ^ (8 * (B + 1)) by ring]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hτ_8nB : 8 * ((2 * N : ℕ) : ℝ) * (B : ℝ) ≤ τ ^ 2 := by
        have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 :=
          le_self_pow₀ (by exact_mod_cast hN1) (by decide : 2 ≠ 0)
        have hB_pow4 : (B : ℝ) ≤ (cTilde ⊔ 1) ^ 4 := by
          rw [hcTilde_max]
          have hB_cT : (B : ℝ) ≤ cTilde := by
            dsimp [cTilde]; nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))]
          exact hB_cT.trans (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0))
        have h16 : (16 : ℝ) ≤ constCThm2 := by rw [constCThm2_def']; norm_num
        have h8_le_main : 8 * ((2 * N : ℕ) : ℝ) * (B : ℝ) ≤
            constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) := by
          push_cast
          calc 8 * (2 * (N : ℝ)) * (B : ℝ) = 16 * (B : ℝ) * (N : ℝ) := by ring
            _ ≤ constCThm2 * (cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2 := by gcongr
            _ = constCThm2 * ((cTilde ⊔ 1) ^ 4 * (N : ℝ) ^ 2) := by ring
        exact h8_le_main.trans (hmain_le.trans hτ_ge)
      have hML : linkL (fun θ : ℝ ↦ θ ^ B) cTilde (2 * N) ⊔
          linkLTilde (fun θ : ℝ ↦ θ ^ B) cTilde (2 * N) τ ⊔ 1 = 1 :=
        sup_eq_right.mpr (sup_le (linkL_monomial_le_one hB (2 * N))
          (linkLTilde_monomial_le_one hB (2 * N) hτ_8nB))
      have hlog96 : Real.log (96 / ε) ≤ L := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [hcB_ge]) hε0.le)
      have hlog120 : Real.log (120 / ε) ≤ L := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [hcB_ge]) hε0.le)
      have hL2 : L ^ 2 ≤ L ^ (8 * (B + 1)) := pow_le_pow_right₀ hL_ge_1 (by omega)
      have hL1 : L ≤ L ^ (8 * (B + 1)) := le_self_pow₀ hL_ge_1 (by omega)
      have h64 : 64 * (Real.log (96 / ε)) ^ 2 ≤ cB * L ^ (8 * (B + 1)) := by
        have h96 : 0 ≤ Real.log (96 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
        have hsq : (Real.log (96 / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h96 hlog96 2
        nlinarith [sq_nonneg L]
      have h8 : 8 * Real.log (120 / ε) ≤ cB * L ^ (8 * (B + 1)) := by
        have : 0 ≤ L ^ (8 * (B + 1)) := pow_nonneg (zero_le_one.trans hL_ge_1) _
        nlinarith
      refine ⟨?_, h64, h8⟩
      change constCThm2 * (cTilde ⊔ 1) ^ 4 *
          (linkL (fun θ : ℝ ↦ θ ^ B) cTilde (2 * N) ⊔
            linkLTilde (fun θ : ℝ ↦ θ ^ B) cTilde (2 * N) τ ⊔ 1) ^ 2 *
          (N : ℝ) ^ 2 ≤ τ ^ 2
      rw [hML, one_pow, mul_one]
      exact (le_of_eq (by ring)).trans (hmain_le.trans hτ_ge) }

/-- Verification of `EvenLinkAssumptions f 0 (2 * R)` for any even globally analytic link
`f ∈ globallyAnalyticClass R` (`0 < R`). -/
def evenLinkAssumptions_of_mem_globallyAnalyticClass {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) (heven : ∀ x : ℝ, f (-x) = f x) :
    EvenLinkAssumptions f 0 (2 * R) :=
  let B₀ : ℝ := constCLinkB 0
  let k₀ : ℝ := 4 * (Real.exp 1) ^ 2 + 1
  let C₁ : ℝ := max (4 * B₀) (Real.exp B₀)
  let C : ℝ := max C₁ (constCThm2 * 16 * k₀ ^ 2)
  let sc : ℝ := C * (max R 1) ^ 4
  have hB₀_1000 : 1000 ≤ B₀ := constCLinkB_ge_thousand 0
  have hC₁_ge : 4000 ≤ C₁ := (by linarith : (4000 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)
  have hC_ge : 4000 ≤ C := hC₁_ge.trans (le_max_left _ _)
  have hmaxR : 1 ≤ (max R 1) ^ 4 := one_le_pow₀ (le_max_right R 1)
  have hsc_ge : C ≤ sc := le_mul_of_one_le_right (by linarith) hmaxR
  { even := heven
    linkAssump := linkAssumptions_of_mem_globallyAnalyticClass hR hf
    tauExp := 4
    tauConst := sc
    htauConst := by linarith
    paramN := fun ε ↦ Nat.ceil (4 * (Real.exp 1) ^ 2 * (Real.log (C / ε)) ^ 2)
    hN_ge := fun {ε} hε0 hε1 ↦ by
      let L : ℝ := Real.log (C / ε)
      have hC_pos : 0 < C := by linarith
      have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hC_pos.le hε0 hε1.le))
      have hL_ge_1 : 1 ≤ L := by linarith
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hB_sq : B₀ ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2 :=
        (hL_ge_B₀.trans (le_self_pow₀ hL_ge_1 (by decide : 2 ≠ 0))).trans
          (le_mul_of_one_le_left (by positivity) (by nlinarith))
      have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤
          ((Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
      change B₀ ≤ _
      linarith
    hN_eps := fun {ε} hε0 _ ↦ by
      let L : ℝ := Real.log (C / ε)
      have hlog_pos : 0 < Real.log (4 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      have hsq : (Real.log (4 * B₀ / ε)) ^ 2 ≤ L ^ 2 := by
        gcongr
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)
      have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤
          ((Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
      rw [show (2 * Real.exp 1 * Real.log (4 * constCLinkB 0 / ε)) ^ (2 * (1 + 0)) =
        4 * (Real.exp 1) ^ 2 * (Real.log (4 * B₀ / ε)) ^ 2 by ring]
      nlinarith [sq_nonneg (Real.exp 1)]
    hLTildeBdd := fun {ε τ} _ _ _ ↦ bddAbove_linkLTilde_of_mem_globallyAnalyticClass hR hf _ τ
    htau_ge := fun {ε τ} hε0 hε1 _ hτ_ge ↦ by
      let L : ℝ := Real.log (C / ε)
      let Ls : ℝ := Real.log (sc / ε)
      let N : ℕ := Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2)
      have hC_pos : 0 < C := by linarith
      have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hC_pos.le hε0 hε1.le))
      have hL_ge_1 : 1 ≤ L := by linarith
      have hL_le_Ls : L ≤ Ls :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hsc_ge hε0.le)
      have hLs_ge_1 : 1 ≤ Ls := hL_ge_1.trans hL_le_Ls
      have hN_ub : (N : ℝ) ≤ k₀ * L ^ 2 := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2)
        dsimp [k₀]
        nlinarith [one_le_pow₀ hL_ge_1 (n := 2)]
      have hML : linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1 = 1 :=
        sup_eq_right.mpr (sup_le (linkL_le_one_of_mem_globallyAnalyticClass hR hf (2 * N))
          (linkLTilde_le_one_of_mem_globallyAnalyticClass hR hf (2 * N) τ))
      have h2R_le : (2 * R) ⊔ 1 ≤ 2 * max R 1 :=
        sup_le (mul_le_mul_of_nonneg_left (le_max_left R 1) zero_le_two)
          (by linarith [le_max_right R 1])
      have hmain_le : constCThm2 * ((2 * R ⊔ 1) ^ 4 * (N : ℝ) ^ 2) ≤ sc * Ls ^ 4 := by
        have hpow4 : (2 * R ⊔ 1) ^ 4 ≤ 16 * (max R 1) ^ 4 :=
          (pow_le_pow_left₀ (by positivity) h2R_le 4).trans_eq (by ring)
        have hN2 : (N : ℝ) ^ 2 ≤ k₀ ^ 2 * L ^ 4 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub 2).trans_eq (by ring)
        have hC_k : constCThm2 * 16 * k₀ ^ 2 ≤ C := le_max_right _ _
        have hL4 : L ^ 4 ≤ Ls ^ 4 := pow_le_pow_left₀ (by positivity) hL_le_Ls 4
        calc constCThm2 * ((2 * R ⊔ 1) ^ 4 * (N : ℝ) ^ 2)
            ≤ constCThm2 * (16 * (max R 1) ^ 4 * (k₀ ^ 2 * L ^ 4)) := by
              gcongr; exact constCThm2_pos.le
          _ = (constCThm2 * 16 * k₀ ^ 2) * (max R 1) ^ 4 * L ^ 4 := by ring
          _ ≤ sc * L ^ 4 := by dsimp [sc]; gcongr
          _ ≤ sc * Ls ^ 4 := by gcongr
      have h96 : 0 < Real.log (96 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      have h120 : 0 < Real.log (120 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      have hlog96 : Real.log (96 / ε) ≤ Ls := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [hC_ge, hsc_ge]) hε0.le)
      have hlog120 : Real.log (120 / ε) ≤ Ls := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [hC_ge, hsc_ge]) hε0.le)
      have hLs2 : Ls ^ 2 ≤ Ls ^ 4 := pow_le_pow_right₀ hLs_ge_1 (by decide : 2 ≤ 4)
      have hLs1 : Ls ≤ Ls ^ 4 := le_self_pow₀ hLs_ge_1 (by decide : 4 ≠ 0)
      have h64 : 64 * (Real.log (96 / ε)) ^ 2 ≤ sc * Ls ^ 4 := by
        have hsq : (Real.log (96 / ε)) ^ 2 ≤ Ls ^ 2 := pow_le_pow_left₀ h96.le hlog96 2
        nlinarith [sq_nonneg Ls]
      have h8 : 8 * Real.log (120 / ε) ≤ sc * Ls ^ 4 := by
        have : 0 ≤ Ls ^ 4 := by positivity
        nlinarith
      refine ⟨?_, h64, h8⟩
      change constCThm2 * ((2 * R) ⊔ 1) ^ 4 *
          (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 *
          (N : ℝ) ^ 2 ≤ τ ^ 2
      rw [hML, one_pow, mul_one]
      exact (le_of_eq (by ring)).trans (hmain_le.trans hτ_ge) }

/-- Concrete `EvenLinkAssumptions` instance for `θ ↦ Real.cos (a * θ)`. -/
def evenLinkAssumptions_cos (a : ℝ) :
    EvenLinkAssumptions (fun θ : ℝ ↦ Real.cos (a * θ)) 0 (2 * (2 * |a| ⊔ 1)) :=
  evenLinkAssumptions_of_mem_globallyAnalyticClass (R := (2 * |a| ⊔ 1)) (by positivity)
    (by
      have h := cos_affine_mem_globallyAnalyticClass_of_le (a := a) 0 (R := 2 * |a| ⊔ 1)
        (by positivity) (le_max_left _ _)
      simpa only [add_zero] using h)
    fun x ↦ by simp only [mul_neg, Real.cos_neg]

/-- Concrete `EvenLinkAssumptions` instance for `θ ↦ 2 / (Real.exp θ + Real.exp (-θ))`. -/
def evenLinkAssumptions_sech :
    EvenLinkAssumptions (fun θ : ℝ ↦ 2 / (Real.exp θ + Real.exp (-θ))) 0 (2 * (8 * Real.exp 1)) :=
  evenLinkAssumptions_of_mem_globallyAnalyticClass (by positivity)
    sech_mem_globallyAnalyticClass fun x ↦ by simp only [neg_neg, add_comm]

/-- Concrete `EvenLinkAssumptions` instance for `θ ↦ (1 + θ ^ 2)⁻¹`. -/
def evenLinkAssumptions_inv_one_add_sq :
    EvenLinkAssumptions (fun θ : ℝ ↦ (1 + θ ^ 2)⁻¹) 0 (2 * (8 * Real.exp 1)) :=
  evenLinkAssumptions_of_mem_globallyAnalyticClass (by positivity)
    inv_one_add_sq_mem_globallyAnalyticClass fun x ↦ by simp only [neg_sq]

/-- Concrete `EvenLinkAssumptions` instance for `θ ↦ Real.exp (-θ ^ 2)`. -/
def evenLinkAssumptions_exp_neg_sq :
    EvenLinkAssumptions (fun θ : ℝ ↦ Real.exp (-θ ^ 2)) 0 (2 * (8 * Real.exp 1)) :=
  evenLinkAssumptions_of_mem_globallyAnalyticClass (by positivity)
    exp_neg_sq_mem_globallyAnalyticClass fun x ↦ by simp only [neg_sq]

/-- Membership in `globallyAnalyticClass` is closed under finite linear combinations with
radius `max 1 (∑ k, |c k|) * max_k R k`. -/
theorem mem_globallyAnalyticClass_linear_combination {K : ℕ} [NeZero K] {g : Fin K → ℝ → ℝ}
    {R c : Fin K → ℝ} (hR : ∀ k : Fin K, 0 < R k)
    (hg : ∀ k : Fin K, g k ∈ globallyAnalyticClass (R k)) (hc : 0 < ∑ k : Fin K, |c k|) :
    (fun x : ℝ ↦ ∑ k : Fin K, c k * g k x) ∈
      globallyAnalyticClass
        (max 1 (∑ k : Fin K, |c k|) * Finset.univ.sup' Finset.univ_nonempty R) := by
  let f : ℝ → ℝ := fun x ↦ ∑ k : Fin K, c k * g k x
  let S : ℝ := ∑ k : Fin K, |c k|
  let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty R
  let Rf : ℝ := max 1 S * Rmax
  have hRmax_pos : 0 < Rmax := by
    obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
    exact lt_of_lt_of_le (hR k₀) (Finset.le_sup' R (Finset.mem_univ k₀))
  have hRf_pos : 0 < Rf := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hRmax_pos
  have hsmooth : ContDiff ℝ ⊤ f := ContDiff.sum fun k _ ↦ contDiff_const.mul (hg k).1
  refine ⟨hsmooth, fun x ↦ ?_⟩
  have hderiv : ∀ (j : ℕ), iteratedDeriv j f x = ∑ k : Fin K, c k * iteratedDeriv j (g k) x := by
    intro j
    have hcd : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        ContDiffAt ℝ j (fun y : ℝ ↦ c k * g k y) x := fun k _ ↦
      ((contDiff_const.mul (hg k).1).of_le le_top).contDiffAt
    change iteratedDeriv j (fun y ↦ ∑ k ∈ (Finset.univ : Finset (Fin K)), c k * g k y) x = _
    rw [iteratedDeriv_fun_sum hcd]
    exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field (c k) (g k)
  have hterm_le : ∀ j : ℕ, 1 ≤ j →
      |iteratedDeriv j f x| / (Rf ^ j * (j ! : ℝ)) ≤
        ∑ k : Fin K, (|c k| / S) * (|iteratedDeriv j (g k) x| / (R k ^ j * (j ! : ℝ))) := by
    intro j hj
    have hdiv_le : ∀ k : Fin K,
        |c k| / Rf ^ j ≤ (|c k| / S) / R k ^ j := fun k ↦ by
      have hkR : R k ≤ Rmax := Finset.le_sup' R (Finset.mem_univ k)
      have hRk : 0 < R k := hR k
      by_cases hS1 : S ≤ 1
      · have hmax : max 1 S = 1 := max_eq_left hS1
        have hpow : R k ^ j ≤ Rf ^ j := by
          dsimp [Rf]; rw [hmax, one_mul]; exact pow_le_pow_left₀ hRk.le hkR j
        have hc_le : |c k| ≤ |c k| / S := le_div_self (abs_nonneg (c k)) hc hS1
        gcongr
      · have hS1' : 1 < S := lt_of_not_ge hS1
        have hmax : max 1 S = S := max_eq_right hS1'.le
        have hSpow : S ≤ S ^ j := le_self_pow₀ hS1'.le (by omega : j ≠ 0)
        have hpow : S * R k ^ j ≤ Rf ^ j := by
          dsimp [Rf]; rw [hmax, mul_pow]
          exact mul_le_mul hSpow (pow_le_pow_left₀ hRk.le hkR j) (by positivity) (by positivity)
        calc |c k| / Rf ^ j ≤ |c k| / (S * R k ^ j) := by gcongr
          _ = (|c k| / S) / R k ^ j := (div_div _ _ _).symm
    calc |iteratedDeriv j f x| / (Rf ^ j * (j ! : ℝ))
        ≤ (∑ k : Fin K, |c k| * |iteratedDeriv j (g k) x|) / (Rf ^ j * (j ! : ℝ)) := by
          gcongr
          rw [hderiv]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
      _ = ∑ k : Fin K, (|c k| / Rf ^ j) * (|iteratedDeriv j (g k) x| / (j ! : ℝ)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin K, ((|c k| / S) / R k ^ j) * (|iteratedDeriv j (g k) x| / (j ! : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hdiv_le k) (by positivity)
      _ = ∑ k : Fin K, (|c k| / S) * (|iteratedDeriv j (g k) x| / (R k ^ j * (j ! : ℝ))) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
  have hmaj : Summable fun j : ℕ ↦ ∑ k : Fin K,
      (|c k| / S) * (|iteratedDeriv (j + 1) (g k) x| / (R k ^ (j + 1) * ((j + 1)! : ℝ))) :=
    summable_sum fun k _ ↦ ((hg k).2 x).1.mul_left (|c k| / S)
  have hsumm : Summable fun j : ℕ ↦
      |iteratedDeriv (j + 1) f x| / (Rf ^ (j + 1) * ((j + 1)! : ℝ)) :=
    hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ hterm_le (j + 1) (Nat.succ_pos j)
  refine ⟨hsumm, (hsumm.tsum_le_tsum (fun j ↦ hterm_le (j + 1) (Nat.succ_pos j)) hmaj).trans ?_⟩
  rw [Summable.tsum_finsetSum fun k _ ↦ ((hg k).2 x).1.mul_left (|c k| / S)]
  calc ∑ k : Fin K, ∑' j : ℕ,
        (|c k| / S) * (|iteratedDeriv (j + 1) (g k) x| / (R k ^ (j + 1) * ((j + 1)! : ℝ)))
      = ∑ k : Fin K, (|c k| / S) * ∑' j : ℕ,
          (|iteratedDeriv (j + 1) (g k) x| / (R k ^ (j + 1) * ((j + 1)! : ℝ))) := by
        exact Finset.sum_congr rfl fun k _ ↦ tsum_mul_left
    _ ≤ ∑ k : Fin K, (|c k| / S) * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((hg k).2 x).2 (by positivity)
    _ = (∑ k : Fin K, |c k|) / S := by
        simp_rw [mul_one, ← Finset.sum_div]
    _ = 1 := div_self hc.ne'

/-- `EvenLinkAssumptions` for linear combinations of even globally analytic link functions. -/
def evenLinkAssumptions_linear_combination_globallyAnalytic {K : ℕ} [NeZero K]
    {g : Fin K → ℝ → ℝ} {R c : Fin K → ℝ} (hR : ∀ k : Fin K, 0 < R k)
    (hg : ∀ k : Fin K, g k ∈ globallyAnalyticClass (R k))
    (heven : ∀ (k : Fin K) (x : ℝ), g k (-x) = g k x) (hc : 0 < ∑ k : Fin K, |c k|) :
    EvenLinkAssumptions (fun x : ℝ ↦ ∑ k : Fin K, c k * g k x) 0
      (2 * (max 1 (∑ k : Fin K, |c k|) * Finset.univ.sup' Finset.univ_nonempty R)) :=
  have hRf_pos : 0 < max 1 (∑ k : Fin K, |c k|) * Finset.univ.sup' Finset.univ_nonempty R := by
    obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
    have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty R :=
      lt_of_lt_of_le (hR k₀) (Finset.le_sup' R (Finset.mem_univ k₀))
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hsup
  evenLinkAssumptions_of_mem_globallyAnalyticClass hRf_pos
    (mem_globallyAnalyticClass_linear_combination hR hg hc)
    fun x ↦ Finset.sum_congr rfl fun k _ ↦ by rw [heven k x]

/-! ### Gaussian inner-product projection law and sub-Gaussian tail bound -/

/-- Projection of `stdGaussian (EuclideanSpace ℝ (Fin d))` onto `v` has distribution
`gaussianReal 0 (Real.toNNReal (‖v‖ ^ 2))`. -/
theorem map_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ⟪x, v⟫) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖v‖ ^ 2)) := by
  refine Measure.ext_of_charFun ?_
  ext t
  have hmap_char :
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ⟪x, v⟫)) t =
        charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (t • v) := by
    have hce : Continuous fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) := by fun_prop
    rw [charFun_apply_real, charFun_apply, integral_map _ hce.aestronglyMeasurable]
    · congr 1; ext x
      simp only [real_inner_smul_right, Complex.ofReal_mul]
    · exact (continuous_id.inner continuous_const).measurable.aemeasurable
  rw [hmap_char, charFun_stdGaussian, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow,
    Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  have hsq : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [hsq]
  ring

/-- Two-sided Gaussian tail inequality: for `0 ≤ σ ≤ 1` and `0 ≤ t`,
`P(|Z| ≥ t) ≤ exp (-t ^ 2 / 2)` for `Z ~ gaussianReal 0 (Real.toNNReal (σ ^ 2))`. -/
theorem gaussianReal_abs_ge_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))).real {x : ℝ | t ≤ |x|} ≤
      Real.exp (-t ^ 2 / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), Real.toNNReal_zero,
      ProbabilityTheory.gaussianReal_zero_var]
    have hnot : (0 : ℝ) ∉ {x : ℝ | t ≤ |x|} := by simp [ht_pos]
    rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hmap : ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
        (ProbabilityTheory.gaussianReal 0 1).map (σ * ·) := by
      symm
      rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hpre : (σ * ·) ⁻¹' {x : ℝ | t ≤ |x|} =
        Set.Ici (t / σ) ∪ Set.Iic (-(t / σ)) := by
      ext z
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic,
        abs_mul, abs_of_pos hσ_pos, ← div_le_iff₀' hσ_pos, le_abs, le_neg]
    have htail : ∀ u : ℝ, 0 ≤ u →
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi u) ≤
          (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 2) := by
      intro u hu
      rw [measureReal_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioi]
      simp_rw [ProbabilityTheory.gaussianPDF_def]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn)
          (Filter.Eventually.of_forall fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
        ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ioi
          fun x _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
      have hsub : ∫ x in Set.Ioi u, ProbabilityTheory.gaussianPDFReal 0 1 x ≤
          Real.exp (-u ^ 2 / 2) * ∫ x in Set.Ioi (0 : ℝ),
            ProbabilityTheory.gaussianPDFReal 0 1 x := by
        rw [← MeasureTheory.integral_const_mul]
        have hmono : ∫ x in Set.Ioi u, ProbabilityTheory.gaussianPDFReal 0 1 x ≤
            ∫ x in Set.Ioi u, Real.exp (-u ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 (x -
              u) := by
          refine MeasureTheory.setIntegral_mono_on
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn ?_ measurableSet_Ioi
            fun x hx ↦ ?_
          · have hint :=
              ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).comp_sub_right u).const_mul
              (Real.exp (-u ^ 2 / 2))
            exact hint.integrableOn
          · simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
              Set.mem_Ioi] at hx ⊢
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hxu : 0 ≤ x - u := sub_nonneg.mpr hx.le
            nlinarith
        have hpre : (· + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext z; simp
        have hcomp : ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-u ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 x =
            ∫ x in Set.Ioi u, Real.exp (-u ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 (x -
              u) := by
          have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
            (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
              (fun z ↦ Real.exp (-u ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 z) x) u
          rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_indicator measurableSet_Ioi, ← h1]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          by_cases hx : u < x
          · have hx0 : (0 : ℝ) < x - u := sub_pos.mpr hx
            simp [Set.indicator_of_mem, hx, hx0]
          · have hx0 : ¬ ((0 : ℝ) < x - u) := by linarith
            simp [Set.indicator_of_notMem, hx, hx0]
        exact hmono.trans_eq hcomp.symm
      have hhalf : ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x = 1 / 2 := by
        have htot : (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x) = 1 :=
          ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
        have heven : ∫ x in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x =
            ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x := by
          have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) =
              ProbabilityTheory.gaussianReal 0 1 := by
            simpa [neg_zero] using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
          have h0 : (ProbabilityTheory.gaussianReal 0 1).real {0} = 0 := by
            have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
            simp [measureReal_def]
          have hIic : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) =
              (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici 0) := by
            conv_lhs => rw [← hneg]
            rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic,
              show (fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext z; simp, ← measureReal_def]
          have hIci : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici 0) =
              (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 0) := by
            have hs : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by ext z; simp [le_iff_eq_or_lt, eq_comm]
            rw [hs, measureReal_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
              measurableSet_Ioi, h0, zero_add]
          have h1 : ∀ s : Set ℝ, MeasurableSet s →
              (ProbabilityTheory.gaussianReal 0 1).real s =
                ∫ x in s, ProbabilityTheory.gaussianPDFReal 0 1 x := fun s hs ↦ by
            rw [measureReal_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
              withDensity_apply _ hs]
            simp_rw [ProbabilityTheory.gaussianPDF_def]
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
                (Filter.Eventually.of_forall fun x ↦
                  ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
              ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg hs
                fun x _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
          rw [← h1 _ measurableSet_Iic, ← h1 _ measurableSet_Ioi, hIic, hIci]
        have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
        rw [show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 from Set.compl_Ioi, heven, htot] at hsplit
        linarith
      rw [hhalf] at hsub
      linarith
    have hIci_eq : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (t / σ)) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (t / σ)) := by
      have hs : Set.Ici (t / σ) = {t / σ} ∪ Set.Ioi (t / σ) := by
        ext z; simp [le_iff_eq_or_lt, eq_comm]
      have hdisj : Disjoint ({t / σ} : Set ℝ) (Set.Ioi (t / σ)) := by
        rw [Set.disjoint_singleton_left]; exact Set.notMem_Ioi.mpr le_rfl
      have hnull : (ProbabilityTheory.gaussianReal 0 1).real {t / σ} = 0 := by
        have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        simp [measureReal_def]
      rw [hs, measureReal_union hdisj measurableSet_Ioi, hnull, zero_add]
    have hIic_eq : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-(t / σ))) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (t / σ)) := by
      have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) =
          ProbabilityTheory.gaussianReal 0 1 := by
        simpa [neg_zero] using
          (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
      have hpre_neg : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-(t / σ)) = Set.Ici (t / σ) := by
        ext z; simp
      calc (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-(t / σ)))
          = ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x)).real
              (Set.Iic (-(t / σ))) := by rw [hneg]
        _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (t / σ)) := by
              rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic,
                hpre_neg, ← measureReal_def]
        _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (t / σ)) := hIci_eq
    have hq_le : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (t / σ)) ≤
        (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
      have hdiv_ge : t ≤ t / σ := le_div_self ht_pos.le hσ_pos hσ1
      have hq := htail (t / σ) (by positivity)
      have hexp : Real.exp (-(t / σ) ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ ht_pos.le hdiv_ge 2])
      exact hq.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    calc (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))).real {x : ℝ | t ≤ |x|}
        = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (t / σ) ∪ Set.Iic (-(t / σ))) := by
            rw [hmap, measureReal_def, Measure.map_apply (measurable_const_mul σ) hmeas_set, hpre,
              ← measureReal_def]
      _ ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (t / σ)) +
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-(t / σ))) :=
          measureReal_union_le _ _
      _ = 2 * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (t / σ)) := by
            rw [hIci_eq, hIic_eq]; ring
      _ ≤ 2 * ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) := by gcongr
      _ = Real.exp (-t ^ 2 / 2) := by ring

end Papers.arxiv_2510_07250
