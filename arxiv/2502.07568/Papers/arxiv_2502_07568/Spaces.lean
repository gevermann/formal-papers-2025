module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07568.OrliczSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Orlicz-Sobolev and Fractional Orlicz-Sobolev Spaces (`arXiv:2502.07568v2`, Sections 2.2, 2.4)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
integer-order and fractional Orlicz-Sobolev spaces `W^1 L^A(Ω)`, `W^1 E^A(Ω)`, `W^1_0 L^A(Ω)`,
`W^1_0 E^A(Ω)` and `W^s L^A(E)`, `W^s E^A(E)`, `W^s_0 L^A(Ω)`, `W^s_0 E^A(Ω)`, together with
weak-gradient measurability and finiteness characterizations for `limitEnergy`, from
`CFBS_arxiv.tex` (`arXiv:2502.07568v2`, Section 2.2 lines 279–382
and Section 2.4 line 443).

## Main declarations

* **Orlicz-Sobolev spaces `W^1 L^A(Ω)`, `W^1 E^A(Ω)`, `W^1_0 L^A(Ω)`, `W^1_0 E^A(Ω)`**:
  `MemOrliczSobolev`, `memOrliczSobolev_iff`,
  `MemOrliczSobolevHeart`, `memOrliczSobolevHeart_iff`,
  `eOrliczSobolevNorm`, `eOrliczSobolevNorm_def`,
  `eOrliczSobolevNorm_eq_of_hasWeakFDerivOn`,
  `MemOrliczSobolevZero`, `memOrliczSobolevZero_iff`,
  `MemOrliczSobolevZeroHeart`, `memOrliczSobolevZeroHeart_iff`,
  `memOrliczSobolev_iff_memOrliczSobolevHeart_of_satisfiesDelta2`,
  `memOrliczSobolevHeart_testFunction`,
  `memOrliczSobolevZero_testFunction`,
  `memOrliczSobolevZeroHeart_testFunction`,
  `MemOrliczSobolevZeroHeart.memOrliczSobolevZero`,
  `locallyIntegrable_of_hasWeakFDerivOn_top`,
  `memOrliczSobolev_top_of_limitEnergy_lt_top`,
  `limitEnergy_lt_top_of_hasWeakFDerivOn_lintegral`.
* **Fractional Orlicz-Sobolev spaces `W^s L^A(E)`, `W^s E^A(E)`, `W^s_0 L^A(Ω)`,
  `W^s_0 E^A(Ω)`**:
  `fracMeasure`, `fracMeasure_def`,
  `fracEnergy_eq_orliczModular`, `MemFracOrliczSobolev`,
  `memFracOrliczSobolev_iff`, `MemFracOrliczSobolevHeart`,
  `memFracOrliczSobolevHeart_iff`, `eFracOrliczSobolevNorm`,
  `eFracOrliczSobolevNorm_def`, `MemFracOrliczSobolevZero`,
  `memFracOrliczSobolevZero_iff`, `MemFracOrliczSobolevZeroHeart`,
  `memFracOrliczSobolevZeroHeart_iff`,
  `memFracOrliczSobolev_iff_memFracOrliczSobolevHeart_of_satisfiesDelta2`,
  `memFracOrliczSobolevHeart_testFunction`,
  `memFracOrliczSobolevZero_testFunction`,
  `memFracOrliczSobolevZeroHeart_testFunction`,
  `MemFracOrliczSobolevZeroHeart.memFracOrliczSobolevZero`,
  `memFracOrliczSobolev_of_fracEnergy_lt_top`.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 1 `\eqref{J.lim}` (lines 183–193) and Section 2.2 (lines 279–382):
  `MemOrliczSobolev`, `MemOrliczSobolevHeart`, `MemOrliczSobolevZero`,
  `MemOrliczSobolevZeroHeart`, `fracMeasure`, `MemFracOrliczSobolev`,
  `MemFracOrliczSobolevHeart`, `MemFracOrliczSobolevZero`,
  `MemFracOrliczSobolevZeroHeart`, `fracEnergy_eq_orliczModular`,
  `memFracOrliczSobolev_of_fracEnergy_lt_top`,
  `MemFracOrliczSobolevZeroHeart.memFracOrliczSobolevZero`, `Δ₂` equivalences, and test
  function membership.
* Section 2.4 (line 443) and Section 3 (`Theorem \ref{teo.liminf}`, line 608):
  `locallyIntegrable_of_hasWeakFDerivOn_top`,
  `memOrliczSobolev_top_of_limitEnergy_lt_top`,
  `limitEnergy_lt_top_of_hasWeakFDerivOn_lintegral`.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Distributions InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

/-! ### Orlicz-Sobolev spaces `W^1 L^A(Ω)`, `W^1 E^A(Ω)`, `W^1_0 L^A(Ω)`, `W^1_0 E^A(Ω)` -/

section OrliczSobolev

section Defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Membership in `W^1 L^A(Ω)`: `u ∈ L^A(Ω)` and `u` admits a weak gradient `g ∈ L^A(Ω)`. -/
def MemOrliczSobolev (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemOrlicz (toYoungFunction A) u (μ.restrict Ω) ∧
    ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) ∧
      MemOrlicz (toYoungFunction A) g (μ.restrict Ω)

@[simp, grind =]
theorem memOrliczSobolev_iff {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} :
    MemOrliczSobolev A μ Ω u ↔
      MemOrlicz (toYoungFunction A) u (μ.restrict Ω) ∧
        ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) ∧
          MemOrlicz (toYoungFunction A) g (μ.restrict Ω) := Iff.rfl

/-- Membership in `W^1 E^A(Ω)`: `u ∈ E^A(Ω)` and `u` admits a weak gradient `g ∈ E^A(Ω)`. -/
def MemOrliczSobolevHeart (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemOrliczHeart A u (μ.restrict Ω) ∧
    ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) ∧
      MemOrliczHeart A g (μ.restrict Ω)

@[simp, grind =]
theorem memOrliczSobolevHeart_iff {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} :
    MemOrliczSobolevHeart A μ Ω u ↔
      MemOrliczHeart A u (μ.restrict Ω) ∧
        ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) ∧
          MemOrliczHeart A g (μ.restrict Ω) := Iff.rfl

/-- Extended Orlicz-Sobolev norm `‖u‖_{1,A} = ‖u‖_A + ‖∇u‖_A` on `Ω`. -/
def eOrliczSobolevNorm (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : ℝ≥0∞ :=
  eLuxemburgNorm (toYoungFunction A) u (μ.restrict Ω) +
    ⨅ (g : E → E) (_ : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))),
      eLuxemburgNorm (toYoungFunction A) g (μ.restrict Ω)

theorem eOrliczSobolevNorm_def (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    eOrliczSobolevNorm A μ Ω u =
      eLuxemburgNorm (toYoungFunction A) u (μ.restrict Ω) +
        ⨅ (g : E → E) (_ : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))),
          eLuxemburgNorm (toYoungFunction A) g (μ.restrict Ω) := (rfl)

/-- Membership in `W^1_0 E^A(Ω)`: closure of `𝓓(Ω, ℝ)` in `W^1 E^A(E)` (`eOrliczSobolevNorm`
on `⊤`). -/
def MemOrliczSobolevZeroHeart (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemOrliczSobolevHeart A μ ⊤ u ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ), eOrliczSobolevNorm A μ ⊤ (u - (φ : E → ℝ)) < ε

@[simp, grind =]
theorem memOrliczSobolevZeroHeart_iff {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} :
    MemOrliczSobolevZeroHeart A μ Ω u ↔
      MemOrliczSobolevHeart A μ ⊤ u ∧
        ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ), eOrliczSobolevNorm A μ ⊤ (u - (φ : E → ℝ)) < ε :=
  Iff.rfl

/-- Membership in `W^1_0 L^A(Ω)`: `u ∈ W^1 L^A(E)` and `u = 0` a.e. outside `Ω`. -/
def MemOrliczSobolevZero (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemOrliczSobolev A μ ⊤ u ∧ u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0

@[simp, grind =]
theorem memOrliczSobolevZero_iff {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} :
    MemOrliczSobolevZero A μ Ω u ↔
      MemOrliczSobolev A μ ⊤ u ∧ u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 := Iff.rfl

end Defs

section Properties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

section Base
variable {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E}

theorem MemOrliczSobolev.memOrlicz {u : E → ℝ} (hu : MemOrliczSobolev A μ Ω u) :
    MemOrlicz (toYoungFunction A) u (μ.restrict Ω) := hu.1

theorem MemOrliczSobolevHeart.memOrliczHeart {u : E → ℝ} (hu : MemOrliczSobolevHeart A μ Ω u) :
    MemOrliczHeart A u (μ.restrict Ω) := hu.1

theorem MemOrliczSobolevZeroHeart.memOrliczSobolevHeart {u : E → ℝ}
    (hu : MemOrliczSobolevZeroHeart A μ Ω u) : MemOrliczSobolevHeart A μ ⊤ u := hu.1

theorem eOrliczSobolevNorm_congr_ae {u v : E → ℝ} (huv : u =ᵐ[μ.restrict Ω] v) :
    eOrliczSobolevNorm A μ Ω u = eOrliczSobolevNorm A μ Ω v := by
  have hiff : ∀ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)) ↔
      TauCeti.HasWeakFDerivOn μ Ω v (fun x ↦ innerSL ℝ (g x)) := fun g ↦
    ⟨fun hg ↦ hg.congr_ae huv, fun hg ↦ hg.congr_ae huv.symm⟩
  simp only [eOrliczSobolevNorm_def, eLuxemburgNorm_congr_ae huv, hiff]

theorem eOrliczSobolevNorm_eq_of_hasWeakFDerivOn [FiniteDimensional ℝ E] [BorelSpace E]
    {u : E → ℝ} {g : E → E} (hg : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    eOrliczSobolevNorm A μ Ω u =
      eLuxemburgNorm (toYoungFunction A) u (μ.restrict Ω) +
        eLuxemburgNorm (toYoungFunction A) g (μ.restrict Ω) := by
  rw [eOrliczSobolevNorm_def]; congr 1
  refine le_antisymm (iInf₂_le g hg) (le_iInf₂ fun g' hg' ↦ ?_)
  have hae_g : g =ᵐ[μ.restrict Ω] g' := (hg.ae_eq hg').mono fun x hx ↦ by
    have hdiff : innerSL ℝ (g x - g' x) (g x - g' x) = 0 := by simp [map_sub, hx]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hdiff
    exact sub_eq_zero.1 hdiff
  exact le_of_eq (eLuxemburgNorm_congr_ae hae_g)

@[simp]
theorem eOrliczSobolevNorm_neg (u : E → ℝ) :
    eOrliczSobolevNorm A μ Ω (-u) = eOrliczSobolevNorm A μ Ω u := by
  have hneg : ∀ {w : E → ℝ} {g : E → E},
      TauCeti.HasWeakFDerivOn μ Ω w (fun x ↦ innerSL ℝ (g x)) →
        TauCeti.HasWeakFDerivOn μ Ω (-w) (fun x ↦ innerSL ℝ ((-g) x)) := fun hg ↦
    hg.neg.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)
  rw [eOrliczSobolevNorm_def, eOrliczSobolevNorm_def, eLuxemburgNorm_neg]; congr 1
  refine le_antisymm (le_iInf₂ fun g hg ↦ ?_) (le_iInf₂ fun g hg ↦ ?_)
  · exact (iInf₂_le (-g) (hneg hg)).trans_eq (eLuxemburgNorm_neg _ _ _)
  · exact (iInf₂_le (-g) ((hneg hg).congr_ae (Eventually.of_forall fun x ↦ neg_neg (u x)))).trans_eq
      (eLuxemburgNorm_neg _ _ _)

theorem MemOrliczSobolev.congr_ae {u v : E → ℝ} (hu : MemOrliczSobolev A μ Ω u)
    (huv : u =ᵐ[μ.restrict Ω] v) : MemOrliczSobolev A μ Ω v :=
  ⟨hu.1.congr_ae huv, let ⟨g, hg, hgm⟩ := hu.2; ⟨g, hg.congr_ae huv, hgm⟩⟩

theorem MemOrliczSobolevHeart.congr_ae {u v : E → ℝ} (hu : MemOrliczSobolevHeart A μ Ω u)
    (huv : u =ᵐ[μ.restrict Ω] v) : MemOrliczSobolevHeart A μ Ω v :=
  ⟨hu.1.congr_ae huv, let ⟨g, hg, hgm⟩ := hu.2; ⟨g, hg.congr_ae huv, hgm⟩⟩

theorem MemOrliczSobolev.neg {u : E → ℝ} (hu : MemOrliczSobolev A μ Ω u) :
    MemOrliczSobolev A μ Ω (-u) :=
  let ⟨g, hg, hgm⟩ := hu.2
  ⟨hu.1.neg, -g, hg.neg.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp), hgm.neg⟩

theorem MemOrliczSobolevHeart.neg {u : E → ℝ} (hu : MemOrliczSobolevHeart A μ Ω u) :
    MemOrliczSobolevHeart A μ Ω (-u) :=
  let ⟨g, hg, hgm⟩ := hu.2
  ⟨hu.1.neg, -g, hg.neg.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp), hgm.neg⟩

theorem MemOrliczSobolevZeroHeart.congr_ae {u v : E → ℝ} (hu : MemOrliczSobolevZeroHeart A μ Ω u)
    (huv : u =ᵐ[μ] v) : MemOrliczSobolevZeroHeart A μ Ω v :=
  ⟨hu.1.congr_ae (ae_restrict_of_ae huv), fun ε hε ↦ let ⟨φ, hφ⟩ := hu.2 ε hε
    ⟨φ, by rwa [← eOrliczSobolevNorm_congr_ae (ae_restrict_of_ae (huv.sub (ae_eq_refl _)))]⟩⟩

theorem MemOrliczSobolevZeroHeart.neg {u : E → ℝ} (hu : MemOrliczSobolevZeroHeart A μ Ω u) :
    MemOrliczSobolevZeroHeart A μ Ω (-u) :=
  ⟨hu.1.neg, fun ε hε ↦ let ⟨φ, hφ⟩ := hu.2 ε hε
    ⟨-φ, by rwa [show (-u) - ((-φ : 𝓓(Ω, ℝ)) : E → ℝ) = -(u - (φ : E → ℝ)) by ext x; simp; ring,
      eOrliczSobolevNorm_neg]⟩⟩

theorem MemOrliczSobolevZero.memOrliczSobolev {u : E → ℝ} (hu : MemOrliczSobolevZero A μ Ω u) :
    MemOrliczSobolev A μ ⊤ u := hu.1

theorem MemOrliczSobolevZero.ae_eq_zero_compl {u : E → ℝ}
    (hu : MemOrliczSobolevZero A μ Ω u) : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 := hu.2

theorem MemOrliczSobolevZero.congr_ae {u v : E → ℝ} (hu : MemOrliczSobolevZero A μ Ω u)
    (huv : u =ᵐ[μ] v) : MemOrliczSobolevZero A μ Ω v :=
  ⟨hu.1.congr_ae (ae_restrict_of_ae huv),
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae huv)) hu.2⟩

theorem MemOrliczSobolevZero.neg {u : E → ℝ} (hu : MemOrliczSobolevZero A μ Ω u) :
    MemOrliczSobolevZero A μ Ω (-u) :=
  ⟨hu.1.neg, hu.2.mono fun _ hx ↦ by simp [hx]⟩

end Base

section WithNFunction
variable {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} {Ω : Opens E}
include hA

theorem MemOrliczSobolevHeart.memOrliczSobolev {u : E → ℝ} (hu : MemOrliczSobolevHeart A μ Ω u) :
    MemOrliczSobolev A μ Ω u :=
  let ⟨g, hg, hgm⟩ := hu.2; ⟨hu.1.memOrlicz hA, g, hg, hgm.memOrlicz hA⟩

theorem eOrliczSobolevNorm_zero : eOrliczSobolevNorm A μ Ω 0 = 0 := by
  rw [eOrliczSobolevNorm_def, eLuxemburgNorm_zero_of_map_zero hA.isYoungFunction.map_zero,
    zero_add, ← nonpos_iff_eq_zero]
  exact (iInf₂_le (0 : E → E) ((TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω)
    (F := ℝ)).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp))).trans_eq
    (eLuxemburgNorm_zero_of_map_zero hA.isYoungFunction.map_zero _)

theorem eOrliczSobolevNorm_const_smul (c : ℝ) (u : E → ℝ) :
    eOrliczSobolevNorm A μ Ω (c • u) = ‖c‖ₑ * eOrliczSobolevNorm A μ Ω u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [eOrliczSobolevNorm_zero hA]
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  rw [eOrliczSobolevNorm_def, eOrliczSobolevNorm_def,
    eLuxemburgNorm_const_smul hA.isYoungFunction c u, mul_add]; congr 1
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.inv_mul_le_iff hc0 eNorm_ne_top]
    refine le_iInf₂ fun g hg ↦ (mul_le_mul_of_nonneg_left (iInf₂_le (c • g) ((hg.const_smul
      c).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp))) zero_le).trans_eq ?_
    rw [eLuxemburgNorm_const_smul hA.isYoungFunction, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 eNorm_ne_top, one_mul]
  · refine le_iInf₂ fun g hg ↦ (mul_le_mul_of_nonneg_left (iInf₂_le (c⁻¹ • g)
      (((hg.const_smul c⁻¹).congr_ae (Eventually.of_forall fun x ↦
        inv_mul_cancel_left₀ hc (u x))).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)))
      zero_le).trans_eq ?_
    rw [eLuxemburgNorm_const_smul hA.isYoungFunction, ← mul_assoc, ← eNorm_mul,
      mul_inv_cancel₀ hc, eNorm_one, one_mul]

theorem eOrliczSobolevNorm_add_le [FiniteDimensional ℝ E] [BorelSpace E] {u₁ u₂ : E → ℝ}
    (hu₁ : MemOrliczSobolev A μ Ω u₁) (hu₂ : MemOrliczSobolev A μ Ω u₂) :
    eOrliczSobolevNorm A μ Ω (u₁ + u₂) ≤
      eOrliczSobolevNorm A μ Ω u₁ + eOrliczSobolevNorm A μ Ω u₂ := by
  obtain ⟨g₁, hg₁, hg₁m⟩ := hu₁.2; obtain ⟨g₂, hg₂, hg₂m⟩ := hu₂.2
  rw [eOrliczSobolevNorm_eq_of_hasWeakFDerivOn (g := g₁ + g₂) ((hg₁.add hg₂).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)), eOrliczSobolevNorm_eq_of_hasWeakFDerivOn hg₁,
    eOrliczSobolevNorm_eq_of_hasWeakFDerivOn hg₂]
  exact (add_le_add (eLuxemburgNorm_add_le hA.isYoungFunction hu₁.1.aestronglyMeasurable
    hu₂.1.aestronglyMeasurable) (eLuxemburgNorm_add_le hA.isYoungFunction
    hg₁m.aestronglyMeasurable hg₂m.aestronglyMeasurable)).trans_eq (by ring)

theorem MemOrliczSobolev.zero : MemOrliczSobolev A μ Ω 0 :=
  ⟨MemOrlicz.zero hA.isYoungFunction _, 0, (TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω)
    (F := ℝ)).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp),
    MemOrlicz.zero hA.isYoungFunction _⟩

theorem MemOrliczSobolev.add [OpensMeasurableSpace E] {u v : E → ℝ} (hu : MemOrliczSobolev A μ Ω u)
    (hv : MemOrliczSobolev A μ Ω v) : MemOrliczSobolev A μ Ω (u + v) :=
  let ⟨g₁, hg₁, hg₁m⟩ := hu.2; let ⟨g₂, hg₂, hg₂m⟩ := hv.2
  ⟨hu.1.add hA.isYoungFunction hv.1, g₁ + g₂,
    (hg₁.add hg₂).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp),
    hg₁m.add hA.isYoungFunction hg₂m⟩

theorem MemOrliczSobolev.sub [OpensMeasurableSpace E] {u v : E → ℝ} (hu : MemOrliczSobolev A μ Ω u)
    (hv : MemOrliczSobolev A μ Ω v) : MemOrliczSobolev A μ Ω (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemOrliczSobolev.const_smul (c : ℝ) {u : E → ℝ} (hu : MemOrliczSobolev A μ Ω u) :
    MemOrliczSobolev A μ Ω (c • u) :=
  let ⟨g, hg, hgm⟩ := hu.2
  ⟨hu.1.const_smul hA.isYoungFunction c, c • g,
    (hg.const_smul c).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp),
    hgm.const_smul hA.isYoungFunction c⟩

theorem MemOrliczSobolevHeart.zero : MemOrliczSobolevHeart A μ Ω 0 :=
  ⟨MemOrliczHeart.zero hA _, 0, (TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω)
    (F := ℝ)).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp), MemOrliczHeart.zero hA _⟩

theorem MemOrliczSobolevHeart.add [OpensMeasurableSpace E] {u v : E → ℝ}
    (hu : MemOrliczSobolevHeart A μ Ω u) (hv : MemOrliczSobolevHeart A μ Ω v) :
    MemOrliczSobolevHeart A μ Ω (u + v) :=
  let ⟨g₁, hg₁, hg₁m⟩ := hu.2; let ⟨g₂, hg₂, hg₂m⟩ := hv.2
  ⟨hu.1.add hA hv.1, g₁ + g₂,
    (hg₁.add hg₂).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp), hg₁m.add hA hg₂m⟩

theorem MemOrliczSobolevHeart.sub [OpensMeasurableSpace E] {u v : E → ℝ}
    (hu : MemOrliczSobolevHeart A μ Ω u) (hv : MemOrliczSobolevHeart A μ Ω v) :
    MemOrliczSobolevHeart A μ Ω (u - v) := by simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemOrliczSobolevHeart.const_smul (c : ℝ) {u : E → ℝ} (hu : MemOrliczSobolevHeart A μ Ω u) :
    MemOrliczSobolevHeart A μ Ω (c • u) :=
  let ⟨g, hg, hgm⟩ := hu.2
  ⟨hu.1.const_smul hA c, c • g,
    (hg.const_smul c).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp),
    hgm.const_smul hA c⟩

/-- **Global `Δ₂` equivalence `W^1 L^A(Ω) = W^1 E^A(Ω)`**. -/
theorem memOrliczSobolev_iff_memOrliczSobolevHeart_of_satisfiesDelta2
    (hΔ2 : SatisfiesDelta2 (toYoungFunction A)) {u : E → ℝ} :
    MemOrliczSobolev A μ Ω u ↔ MemOrliczSobolevHeart A μ Ω u := by
  simp only [memOrliczSobolev_iff, memOrliczSobolevHeart_iff,
    memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2 hA hΔ2]

theorem memOrliczSobolevHeart_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (φ : 𝓓(Ω, ℝ)) : MemOrliczSobolevHeart A μ Ω (φ : E → ℝ) :=
  ⟨memOrliczHeart_restrict_testFunction hA φ, fun x ↦ ∇ (φ : E → ℝ) x,
    TauCeti.hasWeakFDerivOn_testFunction φ, memOrliczHeart_restrict_gradient_testFunction hA φ⟩

theorem memOrliczSobolevZeroHeart_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (φ : 𝓓(Ω, ℝ)) : MemOrliczSobolevZeroHeart A μ Ω (φ : E → ℝ) := by
  let φ' : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, (Set.subset_univ _).trans_eq Opens.coe_top.symm⟩
  exact ⟨memOrliczSobolevHeart_testFunction hA φ', fun ε hε ↦ ⟨φ, by
    simpa [sub_self, eOrliczSobolevNorm_zero hA] using ENNReal.coe_pos.2 hε⟩⟩

theorem MemOrliczSobolevZeroHeart.zero : MemOrliczSobolevZeroHeart A μ Ω 0 :=
  ⟨MemOrliczSobolevHeart.zero hA, fun ε hε ↦ ⟨0, by
    simpa [eOrliczSobolevNorm_zero hA] using ENNReal.coe_pos.2 hε⟩⟩

theorem MemOrliczSobolevZeroHeart.add [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    {u v : E → ℝ} (hu : MemOrliczSobolevZeroHeart A μ Ω u)
    (hv : MemOrliczSobolevZeroHeart A μ Ω v) : MemOrliczSobolevZeroHeart A μ Ω (u + v) := by
  refine ⟨hu.1.add hA hv.1, fun ε hε ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hu.2 (ε / 2) (half_pos hε); obtain ⟨ψ, hψ⟩ := hv.2 (ε / 2) (half_pos hε)
  refine ⟨φ + ψ, ?_⟩
  let φ' : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, (Set.subset_univ _).trans_eq Opens.coe_top.symm⟩
  let ψ' : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, (Set.subset_univ _).trans_eq Opens.coe_top.symm⟩
  have hsub_u := (hu.1.sub hA (memOrliczSobolevHeart_testFunction hA φ')).memOrliczSobolev hA
  have hsub_v := (hv.1.sub hA (memOrliczSobolevHeart_testFunction hA ψ')).memOrliczSobolev hA
  rw [show (u + v) - ((φ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) = (u - (φ : E → ℝ)) + (v - (ψ : E → ℝ)) by
    ext x; simp [FunLike.coe_add]; ring]
  exact (eOrliczSobolevNorm_add_le hA hsub_u hsub_v).trans_lt
    ((ENNReal.add_lt_add hφ hψ).trans_eq (by rw [← ENNReal.coe_add, add_halves]))

theorem MemOrliczSobolevZeroHeart.sub [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    {u v : E → ℝ} (hu : MemOrliczSobolevZeroHeart A μ Ω u)
    (hv : MemOrliczSobolevZeroHeart A μ Ω v) : MemOrliczSobolevZeroHeart A μ Ω (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemOrliczSobolevZeroHeart.const_smul (c : ℝ) {u : E → ℝ}
    (hu : MemOrliczSobolevZeroHeart A μ Ω u) : MemOrliczSobolevZeroHeart A μ Ω (c • u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemOrliczSobolevZeroHeart.zero hA
  · refine ⟨hu.1.const_smul hA c, fun ε hε ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hu.2 (ε / ‖c‖₊) (div_pos hε (nnNorm_pos.2 hc))
    refine ⟨c • φ, ?_⟩
    rw [show c • u - ((c • φ : 𝓓(Ω, ℝ)) : E → ℝ) = c • (u - (φ : E → ℝ)) by
      ext x; simp [FunLike.coe_smul]; ring, eOrliczSobolevNorm_const_smul hA c]
    exact (ENNReal.mul_lt_mul_right (eNorm_ne_zero.2 hc) eNorm_ne_top hφ).trans_eq (by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, mul_div_cancel₀ _ (nnNorm_ne_zero_iff.2 hc)])

/-- Inclusion `W^1_0 E^A(Ω) ⊆ W^1_0 L^A(Ω)`. -/
theorem MemOrliczSobolevZeroHeart.memOrliczSobolevZero [OpensMeasurableSpace E]
    {u : E → ℝ} (hu : MemOrliczSobolevZeroHeart A μ Ω u) :
    MemOrliczSobolevZero A μ Ω u := by
  have hu_mem : MemOrliczSobolev A μ ⊤ u := hu.1.memOrliczSobolev hA
  have hu_meas : AEStronglyMeasurable u μ := by
    simpa [Opens.coe_top, Measure.restrict_univ] using hu_mem.1.aestronglyMeasurable
  refine memOrliczSobolevZero_iff.2 ⟨hu_mem, ?_⟩
  rw [← eLuxemburgNorm_eq_zero_iff_ae_eq_zero hA.isYoungFunction
    hu_meas.restrict, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨φ, hφ⟩ := hu.2 ε hε
  have hcongr : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] (u - (φ : E → ℝ)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
  have hle_rest :
      eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ)) (μ.restrict (Ω : Set E)ᶜ) ≤
        eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ)) (μ.restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ, eLuxemburgNorm_def, eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
      iInf₂_le_of_le c hc <| iInf_le _ <|
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans hint
  rw [eLuxemburgNorm_congr_ae hcongr]
  have hφ_lux : eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ))
      (μ.restrict (⊤ : Opens E)) < ↑ε := by
    rw [eOrliczSobolevNorm_def] at hφ
    exact le_self_add.trans_lt hφ
  exact (hle_rest.trans_lt hφ_lux).le

theorem MemOrliczSobolevZero.zero : MemOrliczSobolevZero A μ Ω 0 :=
  ⟨MemOrliczSobolev.zero hA, EventuallyEq.rfl⟩

theorem MemOrliczSobolevZero.add [OpensMeasurableSpace E] {u v : E → ℝ}
    (hu : MemOrliczSobolevZero A μ Ω u) (hv : MemOrliczSobolevZero A μ Ω v) :
    MemOrliczSobolevZero A μ Ω (u + v) :=
  ⟨hu.1.add hA hv.1, by filter_upwards [hu.2, hv.2] with x h1 h2; simp [h1, h2]⟩

theorem MemOrliczSobolevZero.sub [OpensMeasurableSpace E] {u v : E → ℝ}
    (hu : MemOrliczSobolevZero A μ Ω u) (hv : MemOrliczSobolevZero A μ Ω v) :
    MemOrliczSobolevZero A μ Ω (u - v) :=
  ⟨hu.1.sub hA hv.1, by filter_upwards [hu.2, hv.2] with x h1 h2; simp [h1, h2]⟩

theorem MemOrliczSobolevZero.const_smul (c : ℝ) {u : E → ℝ}
    (hu : MemOrliczSobolevZero A μ Ω u) : MemOrliczSobolevZero A μ Ω (c • u) :=
  ⟨hu.1.const_smul hA c, hu.2.mono fun _ hx ↦ by simp [hx]⟩

theorem memOrliczSobolevZero_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (φ : 𝓓(Ω, ℝ)) : MemOrliczSobolevZero A μ Ω (φ : E → ℝ) := by
  let φ' : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, (Set.subset_univ _).trans_eq Opens.coe_top.symm⟩
  refine ⟨(memOrliczSobolevHeart_testFunction hA φ').memOrliczSobolev hA, ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
  exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)

end WithNFunction

section LimitEnergy
variable {μ : Measure E}

/-- A weak gradient `g` on the whole space `⊤` is locally integrable on `E`. -/
theorem locallyIntegrable_of_hasWeakFDerivOn_top [FiniteDimensional ℝ E] {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x))) : LocallyIntegrable g μ := by
  have h := hg.locallyIntegrableOn_gradient
  rw [Opens.coe_top] at h
  exact locallyIntegrableOn_univ.1 h

/-- Finiteness of the limit energy `limitEnergy A μ u < ∞` for `u ∈ L^A(E)` implies
`u ∈ W^1 L^A(E)` (`CFBS_arxiv.tex`, Section 2.4 line 443 and Theorem 3.5 line 608). -/
theorem memOrliczSobolev_top_of_limitEnergy_lt_top [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) (hJ : limitEnergy A μ u < ∞) :
    MemOrliczSobolev A μ ⊤ u := by
  rw [limitEnergy_def] at hJ
  simp only [iInf_lt_iff, exists_prop] at hJ
  obtain ⟨g, hg, hg_lt⟩ := hJ
  have hg_meas : AEStronglyMeasurable g μ :=
    (locallyIntegrable_of_hasWeakFDerivOn_top hg).aestronglyMeasurable
  have hg_mem : MemOrlicz (toYoungFunction A) g μ := by
    by_cases hE : Subsingleton E
    · rw [show g = 0 from funext fun x ↦ Subsingleton.elim (g x) 0]
      exact MemOrlicz.zero hA.isYoungFunction _
    · rw [not_subsingleton_iff_nontrivial] at hE
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      let e : E := ‖w‖⁻¹ • w
      have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
      obtain ⟨c, hc, h_lo⟩ := exists_pos_mul_le_limitYoungFunc (μ := μ) hA he
      have hmod_lt : orliczModular (toYoungFunction A) ((1 / 4 : ℝ) • g) μ < ∞ := by
        have hle : orliczModular (toYoungFunction A) ((1 / 4 : ℝ) • g) μ ≤
            ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ := by
          rw [orliczModular_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun x ↦ ?_
          rw [toYoungFunction_apply, coe_nnNorm, Pi.smul_apply, norm_smul,
            Real.norm_of_nonneg (by positivity),
            show (1 / 4 : ℝ) * ‖g x‖ = ‖g x‖ / 4 by ring,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : c * A (‖g x‖ / 4) ≤ limitYoungFuncVec A μ (g x) := by
            rw [limitYoungFuncVec_eq_limitYoungFunc hA he (g x)]
            exact h_lo ‖g x‖
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt)
      have hquarter : MemOrlicz (toYoungFunction A) ((1 / 4 : ℝ) • g) μ :=
        memOrlicz_iff.2 ⟨hg_meas.const_smul _,
          eLuxemburgNorm_lt_top_of_orliczModular_lt_top hA.isYoungFunction hmod_lt⟩
      rw [show g = (4 : ℝ) • ((1 / 4 : ℝ) • g) by
        ext x; rw [Pi.smul_apply, Pi.smul_apply, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
          one_smul]]
      exact hquarter.const_smul hA.isYoungFunction (4 : ℝ)
  rw [memOrliczSobolev_iff, Opens.coe_top, Measure.restrict_univ]
  exact ⟨hu, g, hg, hg_mem⟩

/-- If `u` admits a weak gradient `g` on `⊤` with `∫⁻ x, ENNReal.ofReal (A ‖g x‖) ∂μ < ∞`, then
`limitEnergy A μ u < ∞` (`CFBS_arxiv.tex`, Section 2.4 line 443). -/
theorem limitEnergy_lt_top_of_hasWeakFDerivOn_lintegral [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ ⊤ u (fun x ↦ innerSL ℝ (g x)))
    (hg_int : ∫⁻ x, ENNReal.ofReal (A ‖g x‖) ∂μ < ∞) : limitEnergy A μ u < ∞ := by
  rw [limitEnergy_eq_of_hasWeakFDerivOn A hg]
  by_cases hE : Subsingleton E
  · have h0 : ∀ x : E, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) = 0 := fun x ↦ by
      rw [Subsingleton.elim (g x) 0, limitYoungFuncVec_zero A μ hA.map_zero, ENNReal.ofReal_zero]
    simp_rw [h0, lintegral_zero]
    exact ENNReal.zero_lt_top
  · rw [not_subsingleton_iff_nontrivial] at hE
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hw]
    have hle : ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (g x)) ∂μ ≤
        ENNReal.ofReal (μ.toSphere.real Set.univ) * ∫⁻ x, ENNReal.ofReal (A ‖g x‖) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [limitYoungFuncVec_eq_limitYoungFunc hA he (g x)]
      exact limitYoungFunc_le_mul hA he ‖g x‖
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int)

end LimitEnergy

end Properties

end OrliczSobolev

/-! ### Fractional Orlicz-Sobolev spaces `W^s L^A(E)`, `W^s E^A(E)`, `W^s_0 L^A(Ω)`,
`W^s_0 E^A(Ω)` -/

section FractionalOrliczSobolev

section Defs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Singular kernel measure `dν = ‖x - y‖ ^ (-d) d(μ × μ)` on `E × E`. -/
def fracMeasure (μ : Measure E) : Measure (E × E) :=
  (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ))))

theorem fracMeasure_def (μ : Measure E) :
    fracMeasure μ =
      (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))) :=
  (rfl)

/-- Membership in `W^s L^A(E)`. -/
def MemFracOrliczSobolev (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) : Prop :=
  MemOrlicz (toYoungFunction A) u μ ∧
    MemOrlicz (toYoungFunction A) (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ)

@[simp, grind =]
theorem memFracOrliczSobolev_iff {A : ℝ → ℝ} {μ : Measure E} {s : ℝ} {u : E → ℝ} :
    MemFracOrliczSobolev A μ s u ↔
      MemOrlicz (toYoungFunction A) u μ ∧
        MemOrlicz (toYoungFunction A) (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ) :=
  Iff.rfl

/-- Membership in `W^s E^A(E)`. -/
def MemFracOrliczSobolevHeart (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) : Prop :=
  MemOrliczHeart A u μ ∧
    MemOrliczHeart A (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ)

@[simp, grind =]
theorem memFracOrliczSobolevHeart_iff {A : ℝ → ℝ} {μ : Measure E} {s : ℝ} {u : E → ℝ} :
    MemFracOrliczSobolevHeart A μ s u ↔
      MemOrliczHeart A u μ ∧
        MemOrliczHeart A (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ) :=
  Iff.rfl

/-- Extended fractional Orlicz-Sobolev norm `‖u‖_{s,A} = ‖u‖_A + ‖D^s u‖_{A, dν}`. -/
def eFracOrliczSobolevNorm (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  eLuxemburgNorm (toYoungFunction A) u μ +
    eLuxemburgNorm (toYoungFunction A) (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ)

theorem eFracOrliczSobolevNorm_def (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (u : E → ℝ) :
    eFracOrliczSobolevNorm A μ s u =
      eLuxemburgNorm (toYoungFunction A) u μ +
        eLuxemburgNorm (toYoungFunction A) (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ) :=
  (rfl)

/-- Membership in `W^s_0 E^A(Ω)`. -/
def MemFracOrliczSobolevZeroHeart (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (Ω : Opens E)
    (u : E → ℝ) : Prop :=
  MemFracOrliczSobolevHeart A μ s u ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ), eFracOrliczSobolevNorm A μ s (u - (φ : E → ℝ)) < ε

@[simp, grind =]
theorem memFracOrliczSobolevZeroHeart_iff {A : ℝ → ℝ} {μ : Measure E} {s : ℝ} {Ω : Opens E}
    {u : E → ℝ} :
    MemFracOrliczSobolevZeroHeart A μ s Ω u ↔
      MemFracOrliczSobolevHeart A μ s u ∧
        ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ), eFracOrliczSobolevNorm A μ s (u - (φ : E → ℝ)) < ε :=
  Iff.rfl

/-- Membership in `W^s_0 L^A(Ω)`: `u ∈ W^s L^A(E)` and `u = 0` a.e. outside `Ω`. -/
def MemFracOrliczSobolevZero (A : ℝ → ℝ) (μ : Measure E) (s : ℝ) (Ω : Opens E)
    (u : E → ℝ) : Prop :=
  MemFracOrliczSobolev A μ s u ∧ u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0

@[simp, grind =]
theorem memFracOrliczSobolevZero_iff {A : ℝ → ℝ} {μ : Measure E} {s : ℝ} {Ω : Opens E}
    {u : E → ℝ} :
    MemFracOrliczSobolevZero A μ s Ω u ↔
      MemFracOrliczSobolev A μ s u ∧ u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 :=
  Iff.rfl

end Defs

section Properties
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma uncurry_fracDiffQuot_zero (s : ℝ) :
    Function.uncurry (fracDiffQuot s (0 : E → ℝ)) = 0 := by ext ⟨x, y⟩; simp [fracDiffQuot_apply]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma uncurry_fracDiffQuot_add (s : ℝ) (u v : E → ℝ) :
    Function.uncurry (fracDiffQuot s (u + v)) =
      Function.uncurry (fracDiffQuot s u) + Function.uncurry (fracDiffQuot s v) := by
  ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, Pi.add_apply, fracDiffQuot_apply]; ring

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma uncurry_fracDiffQuot_neg (s : ℝ) (u : E → ℝ) :
    Function.uncurry (fracDiffQuot s (-u)) = -Function.uncurry (fracDiffQuot s u) := by
  ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, Pi.neg_apply, fracDiffQuot_apply]; ring

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma uncurry_fracDiffQuot_const_smul (s c : ℝ) (u : E → ℝ) :
    Function.uncurry (fracDiffQuot s (c • u)) = c • Function.uncurry (fracDiffQuot s u) := by
  ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, Pi.smul_apply, smul_eq_mul,
    fracDiffQuot_apply]; ring

private lemma fracDiffQuot_ae_eq_of_ae_eq {μ : Measure E} (s : ℝ) {u v : E → ℝ}
    (huv : u =ᵐ[μ] v) :
    Function.uncurry (fracDiffQuot s u) =ᵐ[fracMeasure μ]
      Function.uncurry (fracDiffQuot s v) := by
  refine (withDensity_absolutelyContinuous (μ.prod μ) _).ae_eq ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp huv,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp huv] with p h1 h2
  change u p.1 = v p.1 at h1; change u p.2 = v p.2 at h2
  change fracDiffQuot s u p.1 p.2 = fracDiffQuot s v p.1 p.2
  rw [fracDiffQuot_apply, fracDiffQuot_apply, h1, h2]

section FracBase
variable {A : ℝ → ℝ} {μ : Measure E} {s : ℝ}

theorem MemFracOrliczSobolev.congr_ae {u v : E → ℝ} (hu : MemFracOrliczSobolev A μ s u)
    (huv : u =ᵐ[μ] v) : MemFracOrliczSobolev A μ s v :=
  ⟨hu.1.congr_ae huv, hu.2.congr_ae (fracDiffQuot_ae_eq_of_ae_eq s huv)⟩

theorem MemFracOrliczSobolevHeart.congr_ae {u v : E → ℝ}
    (hu : MemFracOrliczSobolevHeart A μ s u) (huv : u =ᵐ[μ] v) :
    MemFracOrliczSobolevHeart A μ s v :=
  ⟨hu.1.congr_ae huv, hu.2.congr_ae (fracDiffQuot_ae_eq_of_ae_eq s huv)⟩

theorem MemFracOrliczSobolev.neg {u : E → ℝ} (hu : MemFracOrliczSobolev A μ s u) :
    MemFracOrliczSobolev A μ s (-u) :=
  ⟨hu.1.neg, by rw [uncurry_fracDiffQuot_neg]; exact hu.2.neg⟩

theorem MemFracOrliczSobolevHeart.neg {u : E → ℝ} (hu : MemFracOrliczSobolevHeart A μ s u) :
    MemFracOrliczSobolevHeart A μ s (-u) :=
  ⟨hu.1.neg, by rw [uncurry_fracDiffQuot_neg]; exact hu.2.neg⟩

@[simp]
theorem eFracOrliczSobolevNorm_neg (u : E → ℝ) :
    eFracOrliczSobolevNorm A μ s (-u) = eFracOrliczSobolevNorm A μ s u := by
  rw [eFracOrliczSobolevNorm_def, eFracOrliczSobolevNorm_def, uncurry_fracDiffQuot_neg,
    eLuxemburgNorm_neg, eLuxemburgNorm_neg]

theorem MemFracOrliczSobolevZeroHeart.memFracOrliczSobolevHeart {Ω : Opens E} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u) : MemFracOrliczSobolevHeart A μ s u := hu.1

theorem MemFracOrliczSobolevZeroHeart.congr_ae {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u) (huv : u =ᵐ[μ] v) :
    MemFracOrliczSobolevZeroHeart A μ s Ω v := by
  refine ⟨hu.1.congr_ae huv, fun ε hε ↦ let ⟨φ, hφ⟩ := hu.2 ε hε; ⟨φ, ?_⟩⟩
  rwa [eFracOrliczSobolevNorm_def, eLuxemburgNorm_congr_ae (huv.symm.sub (ae_eq_refl _)),
    eLuxemburgNorm_congr_ae (fracDiffQuot_ae_eq_of_ae_eq s (huv.symm.sub (ae_eq_refl _)))]

theorem MemFracOrliczSobolevZeroHeart.neg {Ω : Opens E} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u) : MemFracOrliczSobolevZeroHeart A μ s Ω (-u) :=
  ⟨hu.1.neg, fun ε hε ↦ let ⟨φ, hφ⟩ := hu.2 ε hε
    ⟨-φ, by rwa [show (-u) - ((-φ : 𝓓(Ω, ℝ)) : E → ℝ) = -(u - (φ : E → ℝ)) by ext x; simp; ring,
      eFracOrliczSobolevNorm_neg]⟩⟩

theorem MemFracOrliczSobolevZero.memFracOrliczSobolev {Ω : Opens E} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) : MemFracOrliczSobolev A μ s u := hu.1

theorem MemFracOrliczSobolevZero.ae_eq_zero_compl {Ω : Opens E} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 := hu.2

theorem MemFracOrliczSobolevZero.congr_ae {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) (huv : u =ᵐ[μ] v) :
    MemFracOrliczSobolevZero A μ s Ω v :=
  ⟨hu.1.congr_ae huv,
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae huv)) hu.2⟩

theorem MemFracOrliczSobolevZero.neg {Ω : Opens E} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) : MemFracOrliczSobolevZero A μ s Ω (-u) :=
  ⟨hu.1.neg, hu.2.mono fun _ hx ↦ by simp [hx]⟩

end FracBase

section FracWithNFunction
variable {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} {s : ℝ}
include hA

/-- Relation between `fracEnergy` and `orliczModular` with respect to `fracMeasure`. -/
theorem fracEnergy_eq_orliczModular [BorelSpace E] [SecondCountableTopology E] [SigmaFinite μ]
    {u : E → ℝ} (hu : AEMeasurable u μ) :
    fracEnergy A μ s u = ENNReal.ofReal (1 - s) *
      orliczModular (toYoungFunction A) (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ) := by
  let w : E × E → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))
  have hw_meas : Measurable w := ENNReal.continuous_ofReal.measurable.comp
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  have h1 := hu.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
  have h2 := hu.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
  have hm_prod : AEMeasurable (fun p : E × E ↦
      ENNReal.ofReal (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) *
        ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ)))) (μ.prod μ) :=
    ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hA.continuous.measurable.comp_aemeasurable
        ((continuous_abs.measurable.comp_aemeasurable (h1.sub h2)).div
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
            s).aemeasurable))).mul hw_meas.aemeasurable).congr
      (Eventually.of_forall fun p ↦ (ENNReal.ofReal_mul (hA.nonneg _)).symm)
  rw [fracEnergy_def, orliczModular_def, fracMeasure_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  calc
    ∫⁻ x, fracEnergyDensity A μ s u x ∂μ
        = ENNReal.ofReal (1 - s) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A (|u x - u y| / ‖x - y‖ ^ s) *
            ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x ↦ by rw [fracEnergyDensity_def]
    _ = ENNReal.ofReal (1 - s) * ∫⁻ p : E × E,
          ENNReal.ofReal (A (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ s) *
            ‖p.1 - p.2‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂(μ.prod μ) := by
          rw [← lintegral_prod _ hm_prod]
    _ = ENNReal.ofReal (1 - s) * ∫⁻ p : E × E,
          w p * toYoungFunction A ‖Function.uncurry (fracDiffQuot s u) p‖₊ ∂(μ.prod μ) := by
          congr 1; refine lintegral_congr fun p ↦ ?_; dsimp [w]
          rw [ENNReal.ofReal_mul (hA.nonneg _), mul_comm, toYoungFunction_apply, coe_nnNorm,
            Function.uncurry_apply_pair, fracDiffQuot_apply, Real.norm_eq_abs,
            abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]

theorem MemFracOrliczSobolevHeart.memFracOrliczSobolev {u : E → ℝ}
    (hu : MemFracOrliczSobolevHeart A μ s u) : MemFracOrliczSobolev A μ s u :=
  ⟨hu.1.memOrlicz hA, hu.2.memOrlicz hA⟩

theorem MemFracOrliczSobolev.zero : MemFracOrliczSobolev A μ s 0 :=
  ⟨MemOrlicz.zero hA.isYoungFunction _,
    by rw [uncurry_fracDiffQuot_zero]; exact MemOrlicz.zero hA.isYoungFunction _⟩

theorem MemFracOrliczSobolev.add {u v : E → ℝ} (hu : MemFracOrliczSobolev A μ s u)
    (hv : MemFracOrliczSobolev A μ s v) : MemFracOrliczSobolev A μ s (u + v) :=
  ⟨hu.1.add hA.isYoungFunction hv.1,
    by rw [uncurry_fracDiffQuot_add]; exact hu.2.add hA.isYoungFunction hv.2⟩

theorem MemFracOrliczSobolev.sub {u v : E → ℝ} (hu : MemFracOrliczSobolev A μ s u)
    (hv : MemFracOrliczSobolev A μ s v) : MemFracOrliczSobolev A μ s (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemFracOrliczSobolev.const_smul (c : ℝ) {u : E → ℝ} (hu : MemFracOrliczSobolev A μ s u) :
    MemFracOrliczSobolev A μ s (c • u) :=
  ⟨hu.1.const_smul hA.isYoungFunction c,
    by rw [uncurry_fracDiffQuot_const_smul]; exact hu.2.const_smul hA.isYoungFunction c⟩

theorem MemFracOrliczSobolevHeart.zero : MemFracOrliczSobolevHeart A μ s 0 :=
  ⟨MemOrliczHeart.zero hA _, by rw [uncurry_fracDiffQuot_zero]; exact MemOrliczHeart.zero hA _⟩

theorem MemFracOrliczSobolevHeart.add {u v : E → ℝ} (hu : MemFracOrliczSobolevHeart A μ s u)
    (hv : MemFracOrliczSobolevHeart A μ s v) : MemFracOrliczSobolevHeart A μ s (u + v) :=
  ⟨hu.1.add hA hv.1, by rw [uncurry_fracDiffQuot_add]; exact hu.2.add hA hv.2⟩

theorem MemFracOrliczSobolevHeart.sub {u v : E → ℝ} (hu : MemFracOrliczSobolevHeart A μ s u)
    (hv : MemFracOrliczSobolevHeart A μ s v) : MemFracOrliczSobolevHeart A μ s (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemFracOrliczSobolevHeart.const_smul (c : ℝ) {u : E → ℝ}
    (hu : MemFracOrliczSobolevHeart A μ s u) : MemFracOrliczSobolevHeart A μ s (c • u) :=
  ⟨hu.1.const_smul hA c, by rw [uncurry_fracDiffQuot_const_smul]; exact hu.2.const_smul hA c⟩

theorem eFracOrliczSobolevNorm_zero : eFracOrliczSobolevNorm A μ s 0 = 0 := by
  rw [eFracOrliczSobolevNorm_def, uncurry_fracDiffQuot_zero,
    eLuxemburgNorm_zero_of_map_zero hA.isYoungFunction.map_zero,
    eLuxemburgNorm_zero_of_map_zero hA.isYoungFunction.map_zero, add_zero]

theorem eFracOrliczSobolevNorm_const_smul (c : ℝ) (u : E → ℝ) :
    eFracOrliczSobolevNorm A μ s (c • u) = ‖c‖ₑ * eFracOrliczSobolevNorm A μ s u := by
  rw [eFracOrliczSobolevNorm_def, eFracOrliczSobolevNorm_def, uncurry_fracDiffQuot_const_smul,
    eLuxemburgNorm_const_smul hA.isYoungFunction c,
    eLuxemburgNorm_const_smul hA.isYoungFunction c, mul_add]

theorem eFracOrliczSobolevNorm_add_le {u₁ u₂ : E → ℝ} (hu₁ : MemFracOrliczSobolev A μ s u₁)
    (hu₂ : MemFracOrliczSobolev A μ s u₂) :
    eFracOrliczSobolevNorm A μ s (u₁ + u₂) ≤
      eFracOrliczSobolevNorm A μ s u₁ + eFracOrliczSobolevNorm A μ s u₂ := by
  rw [eFracOrliczSobolevNorm_def, eFracOrliczSobolevNorm_def, eFracOrliczSobolevNorm_def,
    uncurry_fracDiffQuot_add]
  exact (add_le_add (eLuxemburgNorm_add_le hA.isYoungFunction hu₁.1.aestronglyMeasurable
    hu₂.1.aestronglyMeasurable) (eLuxemburgNorm_add_le hA.isYoungFunction
    hu₁.2.aestronglyMeasurable hu₂.2.aestronglyMeasurable)).trans_eq (by ring)

/-- **Global `Δ₂` equivalence `W^s L^A(E) = W^s E^A(E)`**. -/
theorem memFracOrliczSobolev_iff_memFracOrliczSobolevHeart_of_satisfiesDelta2
    (hΔ2 : SatisfiesDelta2 (toYoungFunction A)) {u : E → ℝ} :
    MemFracOrliczSobolev A μ s u ↔ MemFracOrliczSobolevHeart A μ s u := by
  simp only [memFracOrliczSobolev_iff, memFracOrliczSobolevHeart_iff,
    memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2 hA hΔ2]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma ofReal_nFunc_rpow_mul_le {r a c q d : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (hc : 0 ≤ c)
    (hq1 : r ^ q ≤ 1) (ha : a ≤ r ^ q * c) :
    ENNReal.ofReal (A a) * ENNReal.ofReal (r ^ (-d)) ≤
      ENNReal.ofReal (A c) * ENNReal.ofReal (r ^ (q - d)) := by
  have hA_le := (hA.strictMonoOn_Ici.monotoneOn ha0
    (mul_nonneg (Real.rpow_nonneg hr.le q) hc) ha).trans
    (isNFunction_mul_le_of_le_one hA (Real.rpow_nonneg hr.le q) hq1 hc)
  have hpow : r ^ q * r ^ (-d) = r ^ (q - d) := by rw [← Real.rpow_add hr]; ring_nf
  rw [← ENNReal.ofReal_mul (hA.nonneg _), ← ENNReal.ofReal_mul (hA.nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hA_le
    (Real.rpow_nonneg hr.le (-d))).trans_eq (by rw [← hpow]; ring))

private lemma testFunction_rpow_row_le [BorelSpace E]
    [μ.IsAddHaarMeasure] {k : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hk : 0 < k) {φ : E → ℝ}
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hM_bd : ∀ x, |φ x| ≤ M)
    (hLip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (A (|φ x - φ y| / (k * ‖x - y‖ ^ s))) *
        ENNReal.ofReal (‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ ≤
      ENNReal.ofReal (A (L / k)) * (∫⁻ z in Metric.ball (0 : E) 1,
        ENNReal.ofReal (‖z‖ ^ (1 - s - (Module.finrank ℝ E : ℝ))) ∂μ) +
      ENNReal.ofReal (A (2 * M / k)) * ∫⁻ z in {z : E | 1 / 2 < ‖z‖},
        ENNReal.ofReal (‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) ∂μ := by
  let d : ℕ := Module.finrank ℝ E
  rw [← lintegral_add_compl (s := Metric.ball x 1) _ measurableSet_ball]
  refine add_le_add ?_ ?_
  · calc
      ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (A (|φ x - φ y| / (k * ‖x - y‖ ^ s))) *
          ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ))) ∂μ
          ≤ ∫⁻ y in Metric.ball x 1,
              ENNReal.ofReal (A (L / k)) * ENNReal.ofReal (‖x - y‖ ^ (1 - s - (d : ℝ))) ∂μ := by
            refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
            rcases eq_or_ne (x - y) 0 with hxy0 | hxy0
            · simp [sub_eq_zero.1 hxy0, hA.map_zero]
            · have hnr : 0 < ‖x - y‖ := norm_pos_iff.2 hxy0
              have hlt1 : ‖x - y‖ < 1 := by
                simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
              have harg : |φ x - φ y| / (k * ‖x - y‖ ^ s) ≤ ‖x - y‖ ^ (1 - s) * (L / k) := by
                rw [div_le_iff₀ (mul_pos hk (Real.rpow_pos_of_pos hnr s))]
                calc
                  |φ x - φ y| ≤ L * ‖x - y‖ := hLip x y
                  _ = L * (‖x - y‖ ^ (1 - s) * ‖x - y‖ ^ s) := by
                      rw [← Real.rpow_add hnr, sub_add_cancel, Real.rpow_one]
                  _ = ‖x - y‖ ^ (1 - s) * (L / k) * (k * ‖x - y‖ ^ s) := by
                      field_simp [hk.ne']
              exact ofReal_nFunc_rpow_mul_le hA hnr (div_nonneg (abs_nonneg _)
                (mul_nonneg hk.le (Real.rpow_nonneg hnr.le s))) (div_nonneg hL hk.le)
                (Real.rpow_le_one hnr.le hlt1.le (sub_pos.2 hs1).le) harg
      _ = ENNReal.ofReal (A (L / k)) *
            ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (‖z‖ ^ (1 - s - (d : ℝ))) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; rw [← lintegral_indicator measurableSet_ball,
            ← lintegral_indicator measurableSet_ball]
          have heq : ∀ y, (Metric.ball x 1).indicator
              (fun z ↦ ENNReal.ofReal (‖x - z‖ ^ (1 - s - (d : ℝ)))) y =
              (Metric.ball (0 : E) 1).indicator
                (fun z ↦ ENNReal.ofReal (‖z‖ ^ (1 - s - (d : ℝ)))) (y - x) := fun y ↦ by
            have hmem : y ∈ Metric.ball x 1 ↔ y - x ∈ Metric.ball (0 : E) 1 := by
              simp [Metric.mem_ball, dist_eq_norm]
            by_cases hy : y ∈ Metric.ball x 1
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.1 hy), norm_sub_rev x y]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.2 hy)]
          simp_rw [heq]; exact lintegral_sub_right_eq_self _ x
  · calc
      ∫⁻ y in (Metric.ball x 1)ᶜ, ENNReal.ofReal (A (|φ x - φ y| / (k * ‖x - y‖ ^ s))) *
          ENNReal.ofReal (‖x - y‖ ^ (-(d : ℝ))) ∂μ
          ≤ ∫⁻ y in (Metric.ball x 1)ᶜ,
              ENNReal.ofReal (A (2 * M / k)) * ENNReal.ofReal (‖x - y‖ ^ (-((d : ℝ) + s))) ∂μ := by
            refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
            have hge1 : 1 ≤ ‖x - y‖ := by
              simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
            have hnr : 0 < ‖x - y‖ := zero_lt_one.trans_le hge1
            have harg : |φ x - φ y| / (k * ‖x - y‖ ^ s) ≤ ‖x - y‖ ^ (-s) * (2 * M / k) := by
              have h2M : |φ x - φ y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM_bd x, hM_bd y])
              refine (div_le_div_of_nonneg_right h2M
                (mul_nonneg hk.le (Real.rpow_nonneg hnr.le s))).trans_eq ?_
              rw [Real.rpow_neg hnr.le]; field_simp [hk.ne', (Real.rpow_pos_of_pos hnr s).ne']
            exact (ofReal_nFunc_rpow_mul_le hA hnr (div_nonneg (abs_nonneg _)
              (mul_nonneg hk.le (Real.rpow_nonneg hnr.le s)))
              (div_nonneg (mul_nonneg zero_le_two hM) hk.le)
              (Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.2 hs0.le)) harg).trans_eq
              (by ring_nf)
      _ ≤ ENNReal.ofReal (A (2 * M / k)) *
            ∫⁻ z in {z : E | 1 / 2 < ‖z‖}, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← lintegral_indicator measurableSet_ball.compl, ← lintegral_indicator
            (measurableSet_lt measurable_const continuous_norm.measurable)]
          refine (lintegral_mono fun y ↦ ?_).trans_eq (lintegral_sub_right_eq_self _ x)
          by_cases hy : 1 ≤ ‖x - y‖
          · have h1 : y ∈ (Metric.ball x 1)ᶜ := by
              simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using hy
            have h2 : y - x ∈ {z : E | 1 / 2 < ‖z‖} := by
              change 1 / 2 < ‖y - x‖; rw [norm_sub_rev]; linarith
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, norm_sub_rev x y]
          · have h1 : y ∉ (Metric.ball x 1)ᶜ := by
              simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using not_le.1 hy
            rw [Set.indicator_of_notMem h1]; exact zero_le

/-- Every test function `φ : 𝓓(Ω, ℝ)` belongs to `W^s E^A(E)` whenever `0 < s < 1`. -/
theorem memFracOrliczSobolevHeart_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hs0 : 0 < s) (hs1 : s < 1) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemFracOrliczSobolevHeart A μ s (φ : E → ℝ) := by
  refine ⟨memOrliczHeart_testFunction hA φ, ?_⟩
  have hmeas : AEStronglyMeasurable (Function.uncurry (fracDiffQuot s (φ : E → ℝ)))
      (fracMeasure μ) := by
    rw [show Function.uncurry (fracDiffQuot s (φ : E → ℝ)) =
        fun p : E × E ↦ ((φ : E → ℝ) p.1 - (φ : E → ℝ) p.2) / ‖p.1 - p.2‖ ^ s from
      funext fun p ↦ fracDiffQuot_apply s _ p.1 p.2]
    exact (((φ.continuous.comp continuous_fst).sub
      (φ.continuous.comp continuous_snd)).measurable.div ((continuous_norm.comp
      (continuous_fst.sub continuous_snd)).measurable.pow_const s)).aestronglyMeasurable
  refine memOrliczHeart_iff.2 ⟨hmeas, fun k hk ↦ ?_⟩
  by_cases hE : Subsingleton E
  · have h0 : ∀ p : E × E,
        ENNReal.ofReal (A (‖Function.uncurry (fracDiffQuot s (φ : E → ℝ)) p‖ / k)) = 0 :=
      fun p ↦ by rw [Function.uncurry_apply_pair, fracDiffQuot_apply, Subsingleton.elim p.1 p.2,
        sub_self, zero_div, norm_zero, zero_div, hA.map_zero, ENNReal.ofReal_zero]
    simp_rw [h0]; rw [lintegral_zero]; exact ENNReal.zero_lt_top
  rw [not_subsingleton_iff_nontrivial] at hE
  let d : ℕ := Module.finrank ℝ E; let K : Set E := tsupport (φ : E → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport
  obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨L₀, hL₀⟩ := (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  let M : ℝ := max M₀ 0; let L : ℝ := max L₀ 0
  have hLip : ∀ x y : E, |(φ : E → ℝ) x - (φ : E → ℝ) y| ≤ L * ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ φ.contDiff.differentiable (by simp) z)
      (fun z _ ↦ (hL₀ z).trans (le_max_left _ _)) (mem_univ y) (mem_univ x)
  let F : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (A (|((φ : E → ℝ) p.1 - (φ : E → ℝ) p.2)| / (k * ‖p.1 - p.2‖ ^ s))) *
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(d : ℝ)))
  have hw_meas : Measurable (fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-(d : ℝ)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
      (((continuous_abs.comp ((φ.continuous.comp continuous_fst).sub
        (φ.continuous.comp continuous_snd))).measurable).div
        (measurable_const.mul ((continuous_norm.comp
          (continuous_fst.sub continuous_snd)).measurable.pow_const s))))).mul hw_meas
  have hF_eq : ∫⁻ p : E × E,
      ENNReal.ofReal (A (‖Function.uncurry (fracDiffQuot s (φ : E → ℝ)) p‖ / k)) ∂(fracMeasure μ) =
      ∫⁻ p : E × E, F p ∂(μ.prod μ) := by
    rw [fracMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr fun p ↦ ?_; dsimp only [Pi.mul_apply, F]
    rw [mul_comm, Function.uncurry_apply_pair, fracDiffQuot_apply, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s), div_div,
      mul_comm (‖p.1 - p.2‖ ^ s) k]
  let S₁ : E × E → ℝ≥0∞ := (K ×ˢ Set.univ).indicator F
  let S₂ : E × E → ℝ≥0∞ := (Set.univ ×ˢ K).indicator F
  have hS₁_meas : Measurable S₁ := hF_meas.indicator (hK_cpt.measurableSet.prod MeasurableSet.univ)
  have hS₂_meas : Measurable S₂ := hF_meas.indicator (MeasurableSet.univ.prod hK_cpt.measurableSet)
  have hF_le : ∀ p : E × E, F p ≤ S₁ p + S₂ p := fun p ↦ by
    dsimp only [S₁, S₂]
    by_cases hp1 : p.1 ∈ K
    · rw [Set.indicator_of_mem (Set.mk_mem_prod hp1 (Set.mem_univ p.2))]; exact le_self_add
    · by_cases hp2 : p.2 ∈ K
      · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ p.1) hp2)]; exact le_add_self
      · simp [F, image_eq_zero_of_notMem_tsupport hp1, image_eq_zero_of_notMem_tsupport hp2,
          hA.map_zero]
  have hS₂_eq : ∫⁻ p : E × E, S₂ p ∂(μ.prod μ) = ∫⁻ p : E × E, S₁ p ∂(μ.prod μ) := by
    rw [lintegral_prod _ hS₂_meas.aemeasurable, lintegral_prod_symm _ hS₁_meas.aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_; dsimp only [S₁, S₂]
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) hy),
        Set.indicator_of_mem (Set.mk_mem_prod hy (Set.mem_univ x))]
      dsimp only [F]; rw [abs_sub_comm ((φ : E → ℝ) x) ((φ : E → ℝ) y), norm_sub_rev x y]
    · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Set.univ ×ˢ K ↦ hy hm.2),
        Set.indicator_of_notMem (fun hm : (y, x) ∈ K ×ˢ Set.univ ↦ hy hm.1)]
  let C₁ : ℝ≥0∞ := ENNReal.ofReal (A (L / k)) *
    ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (‖z‖ ^ (1 - s - (d : ℝ))) ∂μ
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (A (2 * M / k)) *
    ∫⁻ z in {z : E | 1 / 2 < ‖z‖}, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) ∂μ
  have hC₁_fin : C₁ < ∞ := by
    have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ (1 - s - (d : ℝ))) (Metric.ball 0 1) μ := by
      refine integrableOn_ball_of_norm_le_rpow Module.finrank_pos (α := (d : ℝ) - (1 - s))
        (C := 1) (by linarith) ?_ (continuous_norm.measurable.pow_const _).aestronglyMeasurable
      filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul,
        show -((d : ℝ) - (1 - s)) = 1 - s - (d : ℝ) by ring]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_congr fun z ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]).trans_lt hint.hasFiniteIntegral.lt_top)
  have hC₂_fin : C₂ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((Measure.setLIntegral_ofReal_norm_rpow_neg_le μ (s := (d : ℝ) + s) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2)).trans_lt
      (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top))
  have hS₁_fin : ∫⁻ p : E × E, S₁ p ∂(μ.prod μ) < ∞ := by
    rw [lintegral_prod _ hS₁_meas.aemeasurable]
    calc
      ∫⁻ x : E, ∫⁻ y : E, S₁ (x, y) ∂μ ∂μ = ∫⁻ x in K, ∫⁻ y : E, F (x, y) ∂μ ∂μ := by
          rw [← lintegral_indicator hK_cpt.measurableSet]; refine lintegral_congr fun x ↦ ?_
          dsimp only [S₁]
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]
            exact lintegral_congr fun y ↦
              Set.indicator_of_mem (Set.mk_mem_prod hx (Set.mem_univ y)) F
          · rw [Set.indicator_of_notMem hx]
            simp [Set.indicator_of_notMem (fun hm : (x, _) ∈ K ×ˢ Set.univ ↦ hx hm.1)]
      _ ≤ ∫⁻ _ in K, (C₁ + C₂) ∂μ := setLIntegral_mono' hK_cpt.measurableSet fun x _ ↦
            testFunction_rpow_row_le hA hs0 hs1 hk (le_max_right _ _) (le_max_right _ _)
              (fun z ↦ (hM₀ z).trans (le_max_left _ _)) hLip x
      _ = μ K * (C₁ + C₂) := by rw [setLIntegral_const, mul_comm]
      _ < ∞ := ENNReal.mul_lt_top hK_cpt.measure_lt_top (ENNReal.add_lt_top.2 ⟨hC₁_fin, hC₂_fin⟩)
  rw [hF_eq]; refine (lintegral_mono hF_le).trans_lt ?_
  rw [lintegral_add_left hS₁_meas, hS₂_eq]; exact ENNReal.add_lt_top.2 ⟨hS₁_fin, hS₁_fin⟩

/-- Every test function `φ : 𝓓(Ω, ℝ)` belongs to `W^s_0 E^A(Ω)` whenever `0 < s < 1`. -/
theorem memFracOrliczSobolevZeroHeart_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hs0 : 0 < s) (hs1 : s < 1) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemFracOrliczSobolevZeroHeart A μ s Ω (φ : E → ℝ) :=
  ⟨memFracOrliczSobolevHeart_testFunction hA hs0 hs1 φ, fun ε hε ↦ ⟨φ, by
    simpa [sub_self, eFracOrliczSobolevNorm_zero hA] using ENNReal.coe_pos.2 hε⟩⟩

theorem MemFracOrliczSobolevZeroHeart.zero (Ω : Opens E) :
    MemFracOrliczSobolevZeroHeart A μ s Ω 0 :=
  ⟨MemFracOrliczSobolevHeart.zero hA, fun ε hε ↦ ⟨0, by
    simpa [eFracOrliczSobolevNorm_zero hA] using ENNReal.coe_pos.2 hε⟩⟩

theorem MemFracOrliczSobolevZeroHeart.add [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hs0 : 0 < s) (hs1 : s < 1) {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u)
    (hv : MemFracOrliczSobolevZeroHeart A μ s Ω v) :
    MemFracOrliczSobolevZeroHeart A μ s Ω (u + v) := by
  refine ⟨hu.1.add hA hv.1, fun ε hε ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hu.2 (ε / 2) (half_pos hε); obtain ⟨ψ, hψ⟩ := hv.2 (ε / 2) (half_pos hε)
  refine ⟨φ + ψ, ?_⟩
  have hsub_u :=
    (hu.1.sub hA (memFracOrliczSobolevHeart_testFunction hA hs0 hs1 φ)).memFracOrliczSobolev hA
  have hsub_v :=
    (hv.1.sub hA (memFracOrliczSobolevHeart_testFunction hA hs0 hs1 ψ)).memFracOrliczSobolev hA
  rw [show (u + v) - ((φ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) = (u - (φ : E → ℝ)) + (v - (ψ : E → ℝ)) by
    ext x; simp [FunLike.coe_add]; ring]
  exact (eFracOrliczSobolevNorm_add_le hA hsub_u hsub_v).trans_lt
    ((ENNReal.add_lt_add hφ hψ).trans_eq (by rw [← ENNReal.coe_add, add_halves]))

theorem MemFracOrliczSobolevZeroHeart.sub [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hs0 : 0 < s) (hs1 : s < 1) {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u)
    (hv : MemFracOrliczSobolevZeroHeart A μ s Ω v) :
    MemFracOrliczSobolevZeroHeart A μ s Ω (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hA hs0 hs1 hv.neg

theorem MemFracOrliczSobolevZeroHeart.const_smul {Ω : Opens E} (c : ℝ) {u : E → ℝ}
    (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u) :
    MemFracOrliczSobolevZeroHeart A μ s Ω (c • u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemFracOrliczSobolevZeroHeart.zero hA Ω
  · refine ⟨hu.1.const_smul hA c, fun ε hε ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hu.2 (ε / ‖c‖₊) (div_pos hε (nnNorm_pos.2 hc))
    refine ⟨c • φ, ?_⟩
    rw [show c • u - ((c • φ : 𝓓(Ω, ℝ)) : E → ℝ) = c • (u - (φ : E → ℝ)) by
      ext x; simp [FunLike.coe_smul]; ring, eFracOrliczSobolevNorm_const_smul hA c]
    exact (ENNReal.mul_lt_mul_right (eNorm_ne_zero.2 hc) eNorm_ne_top hφ).trans_eq (by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, mul_div_cancel₀ _ (nnNorm_ne_zero_iff.2 hc)])

theorem MemFracOrliczSobolevZero.zero (Ω : Opens E) :
    MemFracOrliczSobolevZero A μ s Ω 0 :=
  ⟨MemFracOrliczSobolev.zero hA, EventuallyEq.rfl⟩

theorem MemFracOrliczSobolevZero.add {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) (hv : MemFracOrliczSobolevZero A μ s Ω v) :
    MemFracOrliczSobolevZero A μ s Ω (u + v) :=
  ⟨hu.1.add hA hv.1, by filter_upwards [hu.2, hv.2] with x h1 h2; simp [h1, h2]⟩

theorem MemFracOrliczSobolevZero.sub {Ω : Opens E} {u v : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) (hv : MemFracOrliczSobolevZero A μ s Ω v) :
    MemFracOrliczSobolevZero A μ s Ω (u - v) :=
  ⟨hu.1.sub hA hv.1, by filter_upwards [hu.2, hv.2] with x h1 h2; simp [h1, h2]⟩

theorem MemFracOrliczSobolevZero.const_smul {Ω : Opens E} (c : ℝ) {u : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) : MemFracOrliczSobolevZero A μ s Ω (c • u) :=
  ⟨hu.1.const_smul hA c, hu.2.mono fun _ hx ↦ by simp [hx]⟩

/-- Every test function `φ : 𝓓(Ω, ℝ)` belongs to `W^s_0 L^A(Ω)` whenever `0 < s < 1`. -/
theorem memFracOrliczSobolevZero_testFunction [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hs0 : 0 < s) (hs1 : s < 1) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemFracOrliczSobolevZero A μ s Ω (φ : E → ℝ) := by
  refine ⟨(memFracOrliczSobolevHeart_testFunction hA hs0 hs1 φ).memFracOrliczSobolev hA, ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
  exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)

/-- Inclusion `W^s_0 E^A(Ω) ⊆ W^s_0 L^A(Ω)`. -/
theorem MemFracOrliczSobolevZeroHeart.memFracOrliczSobolevZero [OpensMeasurableSpace E]
    {Ω : Opens E} {u : E → ℝ} (hu : MemFracOrliczSobolevZeroHeart A μ s Ω u) :
    MemFracOrliczSobolevZero A μ s Ω u := by
  have hu_mem : MemFracOrliczSobolev A μ s u := hu.1.memFracOrliczSobolev hA
  refine ⟨hu_mem, ?_⟩
  rw [← eLuxemburgNorm_eq_zero_iff_ae_eq_zero hA.isYoungFunction
    hu_mem.1.aestronglyMeasurable.restrict, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨φ, hφ⟩ := hu.2 ε hε
  have hcongr : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] (u - (φ : E → ℝ)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
  have hle_rest :
      eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ)) (μ.restrict (Ω : Set E)ᶜ) ≤
        eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ)) μ := by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
      iInf₂_le_of_le c hc <| iInf_le _ <|
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans hint
  rw [eLuxemburgNorm_congr_ae hcongr]
  have hφ_lux : eLuxemburgNorm (toYoungFunction A) (u - (φ : E → ℝ)) μ < ↑ε := by
    rw [eFracOrliczSobolevNorm_def] at hφ
    exact le_self_add.trans_lt hφ
  exact (hle_rest.trans_lt hφ_lux).le

/-- Any function `u ∈ L^A(E)` with finite fractional energy `fracEnergy A μ s u < ∞` belongs
to `W^s L^A(E)`. -/
theorem memFracOrliczSobolev_of_fracEnergy_lt_top [BorelSpace E] [SecondCountableTopology E]
    [SigmaFinite μ] (hs1 : s < 1) {u : E → ℝ}
    (hu : MemOrlicz (toYoungFunction A) u μ) (hE : fracEnergy A μ s u < ∞) :
    MemFracOrliczSobolev A μ s u := by
  refine ⟨hu, ?_⟩
  have h1 := hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
  have h2 := hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
  have hm_prod : AEMeasurable (Function.uncurry (fracDiffQuot s u)) (μ.prod μ) := by
    rw [show Function.uncurry (fracDiffQuot s u) =
        fun p : E × E ↦ (u p.1 - u p.2) / ‖p.1 - p.2‖ ^ s from
      funext fun p ↦ fracDiffQuot_apply s u p.1 p.2]
    exact (h1.sub h2).div
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
        s).aemeasurable
  have hac : fracMeasure μ ≪ μ.prod μ := by
    rw [fracMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  have hm_frac : AEStronglyMeasurable (Function.uncurry (fracDiffQuot s u)) (fracMeasure μ) :=
    (hm_prod.mono_ac hac).aestronglyMeasurable
  have hmod_lt : orliczModular (toYoungFunction A) (Function.uncurry (fracDiffQuot s u))
      (fracMeasure μ) < ∞ := by
    rw [fracEnergy_eq_orliczModular hA hu.aestronglyMeasurable.aemeasurable] at hE
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hs1)).ne'] at hE
    exact lt_irrefl ∞ hE
  exact memOrlicz_iff.2 ⟨hm_frac,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hA.isYoungFunction hmod_lt⟩

end FracWithNFunction

end Properties

end FractionalOrliczSobolev

end Papers.arxiv_2502_07568
