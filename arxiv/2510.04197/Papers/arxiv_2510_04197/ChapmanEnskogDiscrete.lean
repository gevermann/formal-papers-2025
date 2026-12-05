module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogEuler
public import Papers.arxiv_2510_04197.ChapmanEnskogTransport
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.MaxwellianMoments
public import Papers.arxiv_2510_04197.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Table-1 Hydrodynamic Consistency

Formalization of the discrete Table-1 quadrature Chapman--Enskog derivation (Sec. 2.3.3--2.3.4
`_main.tex:791-1056`, Appendix B `_main.tex:1889-2365`, Appendix E `_main.tex:2655-2716`) of
`arXiv:2510.04197v2`, showing recovery of Euler equations at `O(ε)` and Navier--Stokes--Fourier
fluxes (including the Split-II `Pr > 1` trace-fix correction and monatomic recovery) at `O(ε²)`.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Discrete Table-1 `ε²` Chapman--Enskog hydrodynamic consistency -/

/-- Second energy-flux moment tensor for discrete populations under splits `I` and `II`. -/
def discMoment2Energy {d Q : ℕ} (split : EnergySplit)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α β : Fin d) : ℝ :=
  match split with
  | .totalEnergy => discM2 v g α β
  | .internalNonTranslational =>
      discM2 v g α β + (1 / 2 : ℝ) * ∑ γ : Fin d, discM4 v f α β γ γ

@[simp, grind =] theorem discMoment2Energy_totalEnergy {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α β : Fin d) :
    discMoment2Energy .totalEnergy v f g α β = discM2 v g α β :=
  discMoment2Energy.eq_1 v f g α β
@[simp, grind =] theorem discMoment2Energy_internalNonTranslational {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (f g : Fin Q → ℝ) (α β : Fin d) :
    discMoment2Energy .internalNonTranslational v f g α β =
      discM2 v g α β + (1 / 2 : ℝ) * ∑ γ : Fin d, discM4 v f α β γ γ :=
  discMoment2Energy.eq_2 v f g α β

/-- Exact equilibrium-quadrature moment conditions required for order-`ε²` NSF recovery
(`_main.tex:796, 2655-2716`): moments 0--3 of `f₀` (plus `∑ γ M_4(f₀)_{αβγγ}` for Split `II`),
and energy moments up to rank 2 (`M_0, M_1, M_2` of `g₀`). -/
def HasEquilibriumQuadMoments (split : EnergySplit) {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) (f₀ g₀ : Fin Q → ℝ) : Prop :=
  discM0 f₀ = ρ ∧ (∀ α : Fin d, discM1 v f₀ α = ρ * u α) ∧
  (∀ α β : Fin d, discM2 v f₀ α β = ρ * u α * u β + pressure ρ R T * (if α = β then 1 else 0)) ∧
  (∀ α β γ : Fin d,
    discM3 v f₀ α β γ = ρ * u α * u β * u γ + pressure ρ R T * cyc3 u α β γ) ∧
  discEnergy split v f₀ g₀ = totalEnergy ρ Cᵥ T u ∧
  (∀ α : Fin d, discEnergyFlux split v f₀ g₀ α = u α * (totalEnergy ρ Cᵥ T u + pressure ρ R T)) ∧
  (∀ α β : Fin d, discMoment2Energy split v f₀ g₀ α β = pressure ρ R T * u α * u β +
    (totalEnergy ρ Cᵥ T u + pressure ρ R T) * (u α * u β + R * T * (if α = β then 1 else 0)))

theorem hasEquilibriumQuadMoments_def (split : EnergySplit) {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) (f₀ g₀ : Fin Q → ℝ) :
    HasEquilibriumQuadMoments split v ρ u R Cᵥ T f₀ g₀ ↔
      (discM0 f₀ = ρ ∧ (∀ α : Fin d, discM1 v f₀ α = ρ * u α) ∧
      (∀ α β : Fin d,
        discM2 v f₀ α β = ρ * u α * u β + pressure ρ R T * (if α = β then 1 else 0)) ∧
      (∀ α β γ : Fin d,
        discM3 v f₀ α β γ = ρ * u α * u β * u γ + pressure ρ R T * cyc3 u α β γ) ∧
      discEnergy split v f₀ g₀ = totalEnergy ρ Cᵥ T u ∧
      (∀ α : Fin d,
        discEnergyFlux split v f₀ g₀ α = u α * (totalEnergy ρ Cᵥ T u + pressure ρ R T)) ∧
      (∀ α β : Fin d, discMoment2Energy split v f₀ g₀ α β = pressure ρ R T * u α * u β +
        (totalEnergy ρ Cᵥ T u + pressure ρ R T) *
          (u α * u β + R * T * (if α = β then 1 else 0)))) := by
  rw [HasEquilibriumQuadMoments.eq_1]

@[grind =]
theorem hasEquilibriumQuadMoments_iff (split : EnergySplit) {d Q : ℕ}
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) (f₀ g₀ : Fin Q → ℝ) :
    HasEquilibriumQuadMoments split v ρ u R Cᵥ T f₀ g₀ ↔
      (discM0 f₀ = ρ ∧ (∀ α : Fin d, discM1 v f₀ α = ρ * u α) ∧
      (∀ α β : Fin d,
        discM2 v f₀ α β = ρ * u α * u β + pressure ρ R T * (if α = β then 1 else 0)) ∧
      (∀ α β γ : Fin d,
        discM3 v f₀ α β γ = ρ * u α * u β * u γ + pressure ρ R T * cyc3 u α β γ) ∧
      discEnergy split v f₀ g₀ = totalEnergy ρ Cᵥ T u ∧
      (∀ α : Fin d,
        discEnergyFlux split v f₀ g₀ α = u α * (totalEnergy ρ Cᵥ T u + pressure ρ R T)) ∧
      (∀ α β : Fin d, discMoment2Energy split v f₀ g₀ α β = pressure ρ R T * u α * u β +
        (totalEnergy ρ Cᵥ T u + pressure ρ R T) *
          (u α * u β + R * T * (if α = β then 1 else 0)))) :=
  hasEquilibriumQuadMoments_def split v ρ u R Cᵥ T f₀ g₀

private lemma disc_sum_balance_eq_zero {Q : ℕ} (τ₁ τ₂ : ℝ) {A B C D : Fin Q → ℝ}
    (hC : ∑ i : Fin Q, C i = 0) (hD : ∑ i : Fin Q, D i = 0)
    (heq : ∀ i : Fin Q, A i + B i = -(1 / τ₁) * C i + (1 / τ₁ - 1 / τ₂) * D i) :
    (∑ i : Fin Q, A i) + (∑ i : Fin Q, B i) = 0 := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hC, hD, mul_zero, mul_zero, add_zero]

private lemma disc_ceOrder1_of_table1_moments {d Q : ℕ} (hd : 0 < d) (split : EnergySplit)
    (Pr : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : ε ≠ 0) {ρ E : ℝ} {f₀ g₀ f₁ g₁ fStar₁ gStar₁ : Fin Q → ℝ}
    (hf0 : discM0 f₀ = ρ) (hf1 : discM1 v f₀ = ρ • u) (hfE : discEnergy split v f₀ g₀ = E)
    (hcons : HasDiscConservedMoments split ρ u E v (f₀ + ε • f₁) (g₀ + ε • g₁) f₀ g₀
      (f₀ + ε • fStar₁) (g₀ + ε • gStar₁))
    (htab : HasDiscTable1Moments split Pr v u (f₀ + ε • f₁) (g₀ + ε • g₁) f₀ g₀
      (f₀ + ε • fStar₁) (g₀ + ε • gStar₁)) :
    (discM0 fStar₁ = 0 ∧ discM0 f₁ = 0) ∧
    (discM1 v fStar₁ = 0 ∧ discM1 v f₁ = 0) ∧
    (discEnergy split v fStar₁ gStar₁ = 0 ∧ discEnergy split v f₁ g₁ = 0) ∧
    (if Pr < 1 then (∀ α β, discM2 v fStar₁ α β = 0) ∧
      (∀ α, discHeatFlux split v u fStar₁ gStar₁ α = discHeatFlux split v u f₁ g₁ α)
    else if 1 < Pr then
      (∀ α β, discTracelessM2 v fStar₁ α β = discTracelessM2 v f₁ α β) ∧
      (split = .totalEnergy → ∀ α β, discM2 v fStar₁ α β = discM2 v f₁ α β) ∧
      (split = .internalNonTranslational → discTraceM2 v fStar₁ = 0) ∧
      (∀ α, discHeatFlux split v u fStar₁ gStar₁ α = 0)
    else fStar₁ = 0 ∧ gStar₁ = 0) := by
  have hm0_lin : ∀ h₁ h₂ : Fin Q → ℝ, discM0 (h₁ + ε • h₂) = discM0 h₁ + ε * discM0 h₂ :=
    fun h₁ h₂ ↦ by
      simp only [discM0_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  have hm1_lin : ∀ h₁ h₂ : Fin Q → ℝ, ∀ α, discM1 v (h₁ + ε • h₂) α =
      discM1 v h₁ α + ε * discM1 v h₂ α := fun h₁ h₂ α ↦ by
    simp only [discM1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm (v _ α) ε, ← Finset.mul_sum]
  have hm2_lin : ∀ f : Fin Q → ℝ, ∀ α β, discM2 v (f₀ + ε • f) α β =
      discM2 v f₀ α β + ε * discM2 v f α β := fun f α β ↦ by
    simp only [discM2_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm (v _ α * v _ β) ε, ← Finset.mul_sum]
  have htr_lin : ∀ f : Fin Q → ℝ, discTraceM2 v (f₀ + ε • f) =
      discTraceM2 v f₀ + ε * discTraceM2 v f := fun f ↦ by
    simp only [discTraceM2_def, hm2_lin, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htl_lin : ∀ f : Fin Q → ℝ, ∀ α β, discTracelessM2 v (f₀ + ε • f) α β =
      discTracelessM2 v f₀ α β + ε * discTracelessM2 v f α β := fun f α β ↦ by
    simp only [discTracelessM2_def, hm2_lin, htr_lin]; ring
  have hen_lin : ∀ f g : Fin Q → ℝ, discEnergy split v (f₀ + ε • f) (g₀ + ε • g) =
      discEnergy split v f₀ g₀ + ε * discEnergy split v f g := fun f g ↦ by
    cases split
    · simp only [discEnergy_totalEnergy, hm0_lin]
    · simp only [discEnergy_internalNonTranslational, hm0_lin, htr_lin]; ring
  have hflx_lin : ∀ f g : Fin Q → ℝ, ∀ α, discEnergyFlux split v (f₀ + ε • f) (g₀ + ε • g) α =
      discEnergyFlux split v f₀ g₀ α + ε * discEnergyFlux split v f g α := fun f g α ↦ by
    cases split
    · simp only [discEnergyFlux_totalEnergy_apply, hm1_lin]
    · simp only [discEnergyFlux_internalNonTranslational_apply, hm1_lin, discM3Contracted_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm (v _ α * ‖v _‖ ^ 2) ε, ← Finset.mul_sum]; ring
  have hhf_lin : ∀ f g : Fin Q → ℝ, ∀ α, discHeatFlux split v u (f₀ + ε • f) (g₀ + ε • g) α =
      discHeatFlux split v u f₀ g₀ α + ε * discHeatFlux split v u f g α := fun f g α ↦ by
    simp only [discHeatFlux_def, hflx_lin, hm2_lin, mul_add, Finset.sum_add_distrib,
      mul_left_comm (u _) ε, ← Finset.mul_sum]; ring
  rw [hasDiscConservedMoments_def] at hcons
  rcases hcons with ⟨⟨hmS, hm1c, hmE⟩, ⟨hpS, hp1c, hpE⟩, ⟨heS, he1c, heE⟩⟩
  have h0S : discM0 fStar₁ = 0 := mul_left_cancel₀ hε (by
    have := hm0_lin f₀ fStar₁; rw [hmS, hf0] at this; linarith)
  have h01 : discM0 f₁ = 0 := mul_left_cancel₀ hε (by
    have := hm0_lin f₀ f₁; rw [hm1c, hf0] at this; linarith)
  have h1S : discM1 v fStar₁ = 0 := by
    ext α; exact mul_left_cancel₀ hε (by
      have := hm1_lin f₀ fStar₁ α
      have hp := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hpS
      have hfp := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hf1
      rw [hp, hfp] at this; simp only [PiLp.zero_apply, mul_zero]; linarith)
  have h11 : discM1 v f₁ = 0 := by
    ext α; exact mul_left_cancel₀ hε (by
      have := hm1_lin f₀ f₁ α
      have hp := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hp1c
      have hfp := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w α) hf1
      rw [hp, hfp] at this; simp only [PiLp.zero_apply, mul_zero]; linarith)
  have heS0 : discEnergy split v fStar₁ gStar₁ = 0 := mul_left_cancel₀ hε (by
    have := hen_lin fStar₁ gStar₁; rw [heS, hfE] at this; linarith)
  have he10 : discEnergy split v f₁ g₁ = 0 := mul_left_cancel₀ hε (by
    have := hen_lin f₁ g₁; rw [he1c, hfE] at this; linarith)
  refine ⟨⟨h0S, h01⟩, ⟨h1S, h11⟩, ⟨heS0, he10⟩, ?_⟩
  have hpt := hasDiscTable1Moments_pressure_tensor hd split Pr v u (f₀ + ε • f₁) (g₀ + ε • g₁)
    f₀ g₀ (f₀ + ε • fStar₁) (g₀ + ε • gStar₁) htab
  have hhf := hasDiscTable1Moments_heatFlux split Pr v u (f₀ + ε • f₁) (g₀ + ε • g₁)
    f₀ g₀ (f₀ + ε • fStar₁) (g₀ + ε • gStar₁) htab
  rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun α β ↦ mul_left_cancel₀ hε (by
        have := hpt.1 hlt.le α β; rw [hm2_lin fStar₁ α β] at this; linarith),
      fun α ↦ mul_left_cancel₀ hε (by
        have := hhf.1 hlt α; rw [hhf_lin fStar₁ gStar₁ α, hhf_lin f₁ g₁ α] at this; linarith)⟩
  · simp only [lt_irrefl, ↓reduceIte]
    rw [hasDiscTable1Moments_def] at htab
    cases split <;> dsimp at htab <;>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))] at htab <;>
      rcases htab with ⟨hf_eq, hg_eq⟩ <;>
      exact ⟨funext fun i ↦ mul_left_cancel₀ hε (by
          have := congr_fun hf_eq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          change ε * fStar₁ i = ε * 0; linarith),
        funext fun i ↦ mul_left_cancel₀ hε (by
          have := congr_fun hg_eq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          change ε * gStar₁ i = ε * 0; linarith)⟩
  · simp only [hgt.asymm, hgt, ↓reduceIte]
    refine ⟨fun α β ↦ mul_left_cancel₀ hε (by
        have := hpt.2.1 hgt α β; rw [htl_lin fStar₁ α β, htl_lin f₁ α β] at this; linarith),
      fun hsp α β ↦ mul_left_cancel₀ hε (by
        have := hpt.2.2 hsp hgt α β; rw [hm2_lin fStar₁ α β, hm2_lin f₁ α β] at this; linarith),
      fun hsp ↦ ?_, fun α ↦ mul_left_cancel₀ hε (by
        have := hhf.2 hgt.le α; rw [hhf_lin fStar₁ gStar₁ α] at this; linarith)⟩
    subst hsp
    rw [hasDiscTable1Moments_def] at htab; dsimp at htab
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)] at htab
    have htr := (splitII_traceFix_trace_and_traceless hd v (f₀ + ε • f₁) f₀ (f₀ + ε • fStar₁)
      htab.1.2.2.1).1
    exact mul_left_cancel₀ hε (by rw [htr_lin fStar₁] at htr; linarith)

/-- Discrete Table-1 order-`ε¹` Euler recovery (`_main.tex:791-1056, 1889-1929, 2713-2715`):
because discrete velocity sums are finite, `dt1` and `dxCoord` commute automatically without extra
commutation hypotheses. -/
theorem disc_table1_ce_order1_euler {d Q : ℕ} (hd : 0 < d) (split : EnergySplit) (Pr τ₁ τ₂ ε : ℝ)
    (hε : ε ≠ 0) (R Cᵥ : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ g₀ f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hf0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ f₀ (s, t₂, x) i) t₁)
    (hf0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ f₀ (t₁, t₂, y) i) x)
    (hg0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ g₀ (s, t₂, x) i) t₁)
    (hg0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ g₀ (t₁, t₂, y) i) x)
    (heqm_t1 : ∀ᶠ s in 𝓝 t₁, HasEquilibriumQuadMoments split v (ρ (s, t₂, x)) (u (s, t₂, x))
      R Cᵥ (T (s, t₂, x)) (f₀ (s, t₂, x)) (g₀ (s, t₂, x)))
    (heqm_x : ∀ᶠ y in 𝓝 x, HasEquilibriumQuadMoments split v (ρ (t₁, t₂, y)) (u (t₁, t₂, y))
      R Cᵥ (T (t₁, t₂, y)) (f₀ (t₁, t₂, y)) (g₀ (t₁, t₂, y)))
    (hf1_eq : ∀ i : Fin Q, dt1 (fun z ↦ f₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x =
      -(1 / τ₁) * f₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * fStar₁ (t₁, t₂, x) i)
    (hg1_eq : ∀ i : Fin Q, dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
      -(1 / τ₁) * g₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * gStar₁ (t₁, t₂, x) i)
    (htab : HasDiscTable1Moments split Pr v (u (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • f₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • g₁ (t₁, t₂, x))
      (f₀ (t₁, t₂, x)) (g₀ (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • fStar₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • gStar₁ (t₁, t₂, x)))
    (hcons : HasDiscConservedMoments split (ρ (t₁, t₂, x)) (u (t₁, t₂, x))
      (totalEnergy (ρ (t₁, t₂, x)) Cᵥ (T (t₁, t₂, x)) (u (t₁, t₂, x))) v
      (f₀ (t₁, t₂, x) + ε • f₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • g₁ (t₁, t₂, x))
      (f₀ (t₁, t₂, x)) (g₀ (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • fStar₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • gStar₁ (t₁, t₂, x))) :
    SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x := by
  have heqm0 := heqm_t1.self_of_nhds
  have hf1_eq_m1 : discM1 v (f₀ (t₁, t₂, x)) = ρ (t₁, t₂, x) • u (t₁, t₂, x) := by
    ext α; rw [heqm0.2.1 α, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨⟨hm0S, hm01⟩, ⟨hm1S, hm11⟩, ⟨heS, he1⟩, _⟩ :=
    disc_ceOrder1_of_table1_moments hd split Pr v (u (t₁, t₂, x)) hε heqm0.1 hf1_eq_m1
      heqm0.2.2.2.2.1 hcons htab
  rw [satisfiesEulerOrder1_iff]; refine ⟨?_, fun β ↦ ?_, ?_⟩
  · have hbal := disc_sum_balance_eq_zero τ₁ τ₂ (A := fun i ↦ dt1 (fun z ↦ f₀ z i) t₁ t₂ x)
        (B := fun i ↦ ∑ α : Fin d, v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x)
        (by simpa [discM0_def] using hm01) (by simpa [discM0_def] using hm0S) hf1_eq
    rw [← dt1_sum Finset.univ fun i _ ↦ hf0_t1 i, Finset.sum_comm] at hbal
    rw [dt1_congr_nhds (G := ρ) (heqm_t1.mono fun s hs ↦ by simpa [discM0_def] using hs.1)] at hbal
    have hdx_eq : ∀ α : Fin d,
        (∑ i : Fin Q, v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
          dxCoord α (fun z ↦ ρ z * u z α) t₁ t₂ x := fun α ↦ by
      rw [← dxCoord_congr_nhds α (F := fun z ↦ ∑ i : Fin Q, v i α * f₀ z i)
          (G := fun z ↦ ρ z * u z α) (heqm_x.mono fun y hy ↦ by
            simpa [discM1_apply] using hy.2.1 α),
        dxCoord_sum α Finset.univ fun i _ ↦ (hf0_x i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (dxCoord_const_mul α (v i α) (hf0_x i)).symm
    simp_rw [hdx_eq] at hbal; simpa only [divVec_apply] using hbal
  · have h1S_c : ∑ i : Fin Q, v i β * fStar₁ (t₁, t₂, x) i = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w β) hm1S
      simpa [discM1_apply] using this
    have h11_c : ∑ i : Fin Q, v i β * f₁ (t₁, t₂, x) i = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w β) hm11
      simpa [discM1_apply] using this
    have hbal := disc_sum_balance_eq_zero τ₁ τ₂
        (A := fun i ↦ v i β * dt1 (fun z ↦ f₀ z i) t₁ t₂ x)
        (B := fun i ↦ ∑ α : Fin d, v i α * v i β * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x)
        h11_c h1S_c fun i ↦ by
      have hv := congr_arg (v i β * ·) (hf1_eq i)
      dsimp only at hv; rw [mul_add, Finset.mul_sum] at hv
      have hsw : ∑ α : Fin d, v i α * v i β * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x =
          ∑ α : Fin d, v i β * (v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) :=
        Finset.sum_congr rfl fun α _ ↦ by ring
      linarith
    have hdt_eq : (∑ i : Fin Q, v i β * dt1 (fun z ↦ f₀ z i) t₁ t₂ x) =
        dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x := by
      rw [← dt1_congr_nhds (F := fun z ↦ ∑ i : Fin Q, v i β * f₀ z i)
          (G := fun z ↦ ρ z * u z β) (heqm_t1.mono fun s hs ↦ by
            simpa [discM1_apply] using hs.2.1 β),
        dt1_sum Finset.univ fun i _ ↦ (hf0_t1 i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (dt1_const_mul (v i β) (hf0_t1 i)).symm
    have hdx_eq : ∀ α : Fin d,
        (∑ i : Fin Q, v i α * v i β * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
          dxCoord α (fun z ↦ ρ z * u z α * u z β +
            pressure (ρ z) R (T z) * (if α = β then 1 else 0)) t₁ t₂ x := fun α ↦ by
      rw [← dxCoord_congr_nhds α (F := fun z ↦ ∑ i : Fin Q, v i α * v i β * f₀ z i)
          (G := fun z ↦ ρ z * u z α * u z β + pressure (ρ z) R (T z) * (if α = β then 1 else 0))
          (heqm_x.mono fun y hy ↦ by simpa [discM2_def] using hy.2.2.1 α β),
        dxCoord_sum α Finset.univ fun i _ ↦ (hf0_x i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (dxCoord_const_mul α (v i α * v i β) (hf0_x i)).symm
    rw [hdt_eq, Finset.sum_comm] at hbal; simp_rw [hdx_eq] at hbal
    simpa only [divTensor_apply] using hbal
  · cases split
    · have he1' : ∑ i : Fin Q, g₁ (t₁, t₂, x) i = 0 := by
        simpa [discEnergy_totalEnergy, discM0_def] using he1
      have heS' : ∑ i : Fin Q, gStar₁ (t₁, t₂, x) i = 0 := by
        simpa [discEnergy_totalEnergy, discM0_def] using heS
      have hbal := disc_sum_balance_eq_zero τ₁ τ₂
        (A := fun i ↦ dt1 (fun z ↦ g₀ z i) t₁ t₂ x)
        (B := fun i ↦ ∑ α : Fin d, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x)
        he1' heS' hg1_eq
      have hdt_eq : (∑ i : Fin Q, dt1 (fun z ↦ g₀ z i) t₁ t₂ x) =
          dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x := by
        rw [← dt1_congr_nhds (F := fun z ↦ ∑ i : Fin Q, g₀ z i)
            (G := fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) (heqm_t1.mono fun s hs ↦ by
              dsimp only
              simpa [discEnergy_totalEnergy, discM0_def] using hs.2.2.2.2.1),
          dt1_sum Finset.univ fun i _ ↦ hg0_t1 i]
      have hdx_eq : ∀ α : Fin d, (∑ i : Fin Q, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x) =
          dxCoord α (fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
            t₁ t₂ x := fun α ↦ by
        rw [← dxCoord_congr_nhds α (F := fun z ↦ ∑ i : Fin Q, v i α * g₀ z i)
            (G := fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
            (heqm_x.mono fun y hy ↦ by
              have h := hy.2.2.2.2.2.1 α
              rw [discEnergyFlux_totalEnergy_apply, discM1_apply, mul_comm] at h; exact h),
          dxCoord_sum α Finset.univ fun i _ ↦ (hg0_x i).const_mul (v i α)]
        exact Finset.sum_congr rfl fun i _ ↦ (dxCoord_const_mul α (v i α) (hg0_x i)).symm
      rw [hdt_eq, Finset.sum_comm] at hbal; simp_rw [hdx_eq] at hbal
      simpa only [divVec_apply] using hbal
    · have he1' : ∑ i : Fin Q, (g₁ (t₁, t₂, x) i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₁ (t₁, t₂, x) i) =
          0 := by rw [← discEnergy_internalNonTranslational_eq_sum]; exact he1
      have heS' : ∑ i : Fin Q,
          (gStar₁ (t₁, t₂, x) i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * fStar₁ (t₁, t₂, x) i) = 0 := by
        rw [← discEnergy_internalNonTranslational_eq_sum]; exact heS
      have hbal := disc_sum_balance_eq_zero τ₁ τ₂
          (A := fun i ↦ dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dt1 (fun z ↦ f₀ z i) t₁ t₂ x)
          (B := fun i ↦ ∑ α : Fin d, v i α * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x))
          he1' heS' fun i ↦ by
        have h1 := hg1_eq i; have h2 := congr_arg ((1 / 2 : ℝ) * ‖v i‖ ^ 2 * ·) (hf1_eq i)
        dsimp only at h2; rw [mul_add, Finset.mul_sum] at h2
        have hsw : ∑ α : Fin d, v i α * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
              (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
            (∑ α : Fin d, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x) +
            ∑ α : Fin d, (1 / 2 : ℝ) * ‖v i‖ ^ 2 *
              (v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
      have hdt_eq : (∑ i : Fin Q, (dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dt1 (fun z ↦ f₀ z i) t₁ t₂ x)) =
          dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x := by
        rw [← dt1_congr_nhds
            (F := fun z ↦ ∑ i : Fin Q, (g₀ z i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₀ z i))
            (G := fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) (heqm_t1.mono fun s hs ↦ by
              dsimp only; rw [← discEnergy_internalNonTranslational_eq_sum]; exact hs.2.2.2.2.1),
          dt1_sum Finset.univ fun i _ ↦ (hg0_t1 i).add ((hf0_t1 i).const_mul _)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [dt1_add (hg0_t1 i) ((hf0_t1 i).const_mul _), dt1_const_mul _ (hf0_t1 i)]
      have hdx_eq : ∀ α : Fin d, (∑ i : Fin Q, v i α * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x)) =
          dxCoord α (fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
            t₁ t₂ x := fun α ↦ by
        rw [← dxCoord_congr_nhds α
            (F := fun z ↦ ∑ i : Fin Q, v i α * (g₀ z i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₀ z i))
            (G := fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
            (heqm_x.mono fun y hy ↦ by
              have h := hy.2.2.2.2.2.1 α
              rw [discEnergyFlux_internalNonTranslational, WithLp.ofLp_sum, Finset.sum_apply] at h
              simp only [PiLp.smul_apply, smul_eq_mul, mul_comm _ (v _ α)] at h
              rw [mul_comm] at h; exact h),
          dxCoord_sum α Finset.univ fun i _ ↦
            ((hg0_x i).add ((hf0_x i).const_mul _)).const_mul (v i α)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [dxCoord_const_mul α (v i α) ((hg0_x i).add ((hf0_x i).const_mul _)),
            dxCoord_add α (hg0_x i) ((hf0_x i).const_mul _),
            dxCoord_const_mul α ((1 / 2 : ℝ) * ‖v i‖ ^ 2) (hf0_x i)]
      rw [hdt_eq, Finset.sum_comm] at hbal; simp_rw [hdx_eq] at hbal
      simpa only [divVec_apply] using hbal

private lemma disc_table1_m2_streaming_balance {d Q : ℕ} (split : EnergySplit) (τ₁ τ₂ : ℝ)
    {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ g₀ f₁ fStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x)
    (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (hf0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ f₀ (s, t₂, x) i) t₁)
    (hf0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ f₀ (t₁, t₂, y) i) x)
    (heqm_t1 : ∀ᶠ s in 𝓝 t₁, HasEquilibriumQuadMoments split v (ρ (s, t₂, x)) (u (s, t₂, x))
      R Cᵥ (T (s, t₂, x)) (f₀ (s, t₂, x)) (g₀ (s, t₂, x)))
    (heqm_x : ∀ᶠ y in 𝓝 x, HasEquilibriumQuadMoments split v (ρ (t₁, t₂, y)) (u (t₁, t₂, y))
      R Cᵥ (T (t₁, t₂, y)) (f₀ (t₁, t₂, y)) (g₀ (t₁, t₂, y)))
    (hf1_eq : ∀ i : Fin Q, dt1 (fun z ↦ f₀ z i) t₁ t₂ x +
        ∑ γ : Fin d, v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x =
      -(1 / τ₁) * f₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * fStar₁ (t₁, t₂, x) i)
    (α β : Fin d) :
    -(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β +
        (1 / τ₁ - 1 / τ₂) * discM2 v (fStar₁ (t₁, t₂, x)) α β =
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)) := by
  have hsum : (∑ i : Fin Q, v i α * v i β * dt1 (fun z ↦ f₀ z i) t₁ t₂ x) +
      ∑ γ : Fin d, ∑ i : Fin Q, v i α * v i β * v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x =
      -(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β +
      (1 / τ₁ - 1 / τ₂) * discM2 v (fStar₁ (t₁, t₂, x)) α β := by
    have hpt : ∀ i : Fin Q, v i α * v i β * dt1 (fun z ↦ f₀ z i) t₁ t₂ x +
        ∑ γ : Fin d, v i α * v i β * v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x =
        -(1 / τ₁) * (v i α * v i β * f₁ (t₁, t₂, x) i) +
        (1 / τ₁ - 1 / τ₂) * (v i α * v i β * fStar₁ (t₁, t₂, x) i) := fun i ↦ by
      have hv := congr_arg (v i α * v i β * ·) (hf1_eq i)
      dsimp only at hv; rw [mul_add, Finset.mul_sum] at hv
      have hsw : ∑ γ : Fin d, v i α * v i β * v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x =
          ∑ γ : Fin d, v i α * v i β * (v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x) :=
        Finset.sum_congr rfl fun γ _ ↦ by ring
      linarith
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [Finset.sum_comm] at hs
    simp only [discM2_def]; exact hs
  have hdt_eq : (∑ i : Fin Q, v i α * v i β * dt1 (fun z ↦ f₀ z i) t₁ t₂ x) =
      dt1 (fun z ↦ ρ z * u z α * u z β +
        pressure (ρ z) R (T z) * (if α = β then 1 else 0)) t₁ t₂ x := by
    rw [← dt1_congr_nhds (F := fun z ↦ ∑ i : Fin Q, v i α * v i β * f₀ z i)
        (G := fun z ↦ ρ z * u z α * u z β + pressure (ρ z) R (T z) * (if α = β then 1 else 0))
        (heqm_t1.mono fun s hs ↦ by simpa [discM2_def] using hs.2.2.1 α β),
      dt1_sum Finset.univ fun i _ ↦ (hf0_t1 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ (dt1_const_mul (v i α * v i β) (hf0_t1 i)).symm
  have hdx_eq : ∀ γ : Fin d,
      (∑ i : Fin Q, v i α * v i β * v i γ * dxCoord γ (fun z ↦ f₀ z i) t₁ t₂ x) =
        dxCoord γ (fun z ↦ ρ z * u z α * u z β * u z γ +
          pressure (ρ z) R (T z) * cyc3 (u z) α β γ) t₁ t₂ x := fun γ ↦ by
    rw [← dxCoord_congr_nhds γ (F := fun z ↦ ∑ i : Fin Q, v i α * v i β * v i γ * f₀ z i)
        (G := fun z ↦ ρ z * u z α * u z β * u z γ + pressure (ρ z) R (T z) * cyc3 (u z) α β γ)
        (heqm_x.mono fun y hy ↦ by simpa [discM3_def] using hy.2.2.2.1 α β γ),
      dxCoord_sum γ Finset.univ fun i _ ↦ (hf0_x i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦
      (dxCoord_const_mul γ (v i α * v i β * v i γ) (hf0_x i)).symm
  rw [hdt_eq] at hsum; simp_rw [hdx_eq] at hsum
  rw [← hsum, ce_order1_pressure_tensor_streaming_rhs hCᵥ hc1 heul α β]

private lemma disc_table1_energyFlux_streaming_balance {d Q : ℕ} (split : EnergySplit) (τ₁ τ₂ : ℝ)
    {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ g₀ f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x)
    (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (hf0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ f₀ (s, t₂, x) i) t₁)
    (hf0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ f₀ (t₁, t₂, y) i) x)
    (hg0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ g₀ (s, t₂, x) i) t₁)
    (hg0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ g₀ (t₁, t₂, y) i) x)
    (heqm_t1 : ∀ᶠ s in 𝓝 t₁, HasEquilibriumQuadMoments split v (ρ (s, t₂, x)) (u (s, t₂, x))
      R Cᵥ (T (s, t₂, x)) (f₀ (s, t₂, x)) (g₀ (s, t₂, x)))
    (heqm_x : ∀ᶠ y in 𝓝 x, HasEquilibriumQuadMoments split v (ρ (t₁, t₂, y)) (u (t₁, t₂, y))
      R Cᵥ (T (t₁, t₂, y)) (f₀ (t₁, t₂, y)) (g₀ (t₁, t₂, y)))
    (hf1_eq : ∀ i : Fin Q, dt1 (fun z ↦ f₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x =
      -(1 / τ₁) * f₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * fStar₁ (t₁, t₂, x) i)
    (hg1_eq : ∀ i : Fin Q, dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
      -(1 / τ₁) * g₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * gStar₁ (t₁, t₂, x) i)
    (β : Fin d) :
    -(1 / τ₁) * discEnergyFlux split v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β +
        (1 / τ₁ - 1 / τ₂) * discEnergyFlux split v (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) β =
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x +
      ∑ α : Fin d, u (t₁, t₂, x) α * (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) := by
  cases split
  · have hsum : (∑ i : Fin Q, v i β * dt1 (fun z ↦ g₀ z i) t₁ t₂ x) +
        ∑ α : Fin d, ∑ i : Fin Q, v i α * v i β * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
        -(1 / τ₁) * discEnergyFlux .totalEnergy v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β +
        (1 / τ₁ - 1 / τ₂) *
          discEnergyFlux .totalEnergy v (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) β := by
      have hpt : ∀ i : Fin Q, v i β * dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
          ∑ α : Fin d, v i α * v i β * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
          -(1 / τ₁) * (v i β * g₁ (t₁, t₂, x) i) +
          (1 / τ₁ - 1 / τ₂) * (v i β * gStar₁ (t₁, t₂, x) i) := fun i ↦ by
        have hv := congr_arg (v i β * ·) (hg1_eq i)
        dsimp only at hv; rw [mul_add, Finset.mul_sum] at hv
        have hsw : ∑ α : Fin d, v i α * v i β * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
            ∑ α : Fin d, v i β * (v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x) :=
          Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
      have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpt i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      rw [Finset.sum_comm] at hs
      simp only [discEnergyFlux_totalEnergy_apply, discM1_apply]; exact hs
    have hdt_eq : (∑ i : Fin Q, v i β * dt1 (fun z ↦ g₀ z i) t₁ t₂ x) =
        dt1 (fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)))
          t₁ t₂ x := by
      rw [← dt1_congr_nhds (F := fun z ↦ ∑ i : Fin Q, v i β * g₀ z i)
          (G := fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)))
          (heqm_t1.mono fun s hs ↦ by
            have h := hs.2.2.2.2.2.1 β
            rw [discEnergyFlux_totalEnergy_apply, discM1_apply] at h; exact h),
        dt1_sum Finset.univ fun i _ ↦ (hg0_t1 i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (dt1_const_mul (v i β) (hg0_t1 i)).symm
    have hdx_eq : ∀ α : Fin d,
        (∑ i : Fin Q, v i α * v i β * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x) =
          dxCoord α (fun z ↦ ρ z * R * T z * u z α * u z β +
            (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              (u z α * u z β + R * T z * (if α = β then 1 else 0))) t₁ t₂ x := fun α ↦ by
      rw [← dxCoord_congr_nhds α (F := fun z ↦ ∑ i : Fin Q, v i α * v i β * g₀ z i)
          (G := fun z ↦ ρ z * R * T z * u z α * u z β +
            (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              (u z α * u z β + R * T z * (if α = β then 1 else 0)))
          (heqm_x.mono fun y hy ↦ by
            have h := hy.2.2.2.2.2.2 α β
            rw [discMoment2Energy_totalEnergy, discM2_def] at h
            simpa only [pressure_def] using h),
        dxCoord_sum α Finset.univ fun i _ ↦ (hg0_x i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (dxCoord_const_mul α (v i α * v i β) (hg0_x i)).symm
    rw [hdt_eq] at hsum; simp_rw [hdx_eq] at hsum
    rw [← hsum, ce_order1_energyFlux_streaming_rhs hCᵥ hc1 heul β]
  · have hsum : (∑ i : Fin Q, v i β * (dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
          (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dt1 (fun z ↦ f₀ z i) t₁ t₂ x)) +
        ∑ α : Fin d, ∑ i : Fin Q, v i α * v i β * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
          (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
        -(1 / τ₁) *
          discEnergyFlux .internalNonTranslational v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β +
        (1 / τ₁ - 1 / τ₂) * discEnergyFlux .internalNonTranslational v
          (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) β := by
      have hpt : ∀ i : Fin Q, v i β * (dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dt1 (fun z ↦ f₀ z i) t₁ t₂ x) +
          ∑ α : Fin d, v i α * v i β * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
            (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
          -(1 / τ₁) * (v i β * g₁ (t₁, t₂, x) i +
            (1 / 2 : ℝ) * (v i β * ‖v i‖ ^ 2 * f₁ (t₁, t₂, x) i)) +
          (1 / τ₁ - 1 / τ₂) * (v i β * gStar₁ (t₁, t₂, x) i +
            (1 / 2 : ℝ) * (v i β * ‖v i‖ ^ 2 * fStar₁ (t₁, t₂, x) i)) := fun i ↦ by
        have h1 := congr_arg (v i β * ·) (hg1_eq i)
        have h2 := congr_arg (v i β * ((1 / 2 : ℝ) * ‖v i‖ ^ 2) * ·) (hf1_eq i)
        dsimp only at h1 h2; rw [mul_add, Finset.mul_sum] at h1 h2
        have hsw : ∑ α : Fin d, v i α * v i β * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
              (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) =
            (∑ α : Fin d, v i β * (v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x)) +
            ∑ α : Fin d, v i β * ((1 / 2 : ℝ) * ‖v i‖ ^ 2) *
              (v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp only [discEnergyFlux_internalNonTranslational_apply, discM1_apply, discM3Contracted_def]
      congr 1 <;> congr 1 <;> rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdt_eq : (∑ i : Fin Q, v i β * (dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
          (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dt1 (fun z ↦ f₀ z i) t₁ t₂ x)) =
        dt1 (fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)))
          t₁ t₂ x := by
      rw [← dt1_congr_nhds
          (F := fun z ↦ ∑ i : Fin Q, v i β * (g₀ z i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₀ z i))
          (G := fun z ↦ u z β * (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)))
          (heqm_t1.mono fun s hs ↦ by
            have h := hs.2.2.2.2.2.1 β
            rw [discEnergyFlux_internalNonTranslational, WithLp.ofLp_sum, Finset.sum_apply] at h
            simp only [PiLp.smul_apply, smul_eq_mul, mul_comm _ (v _ β)] at h; exact h),
        dt1_sum Finset.univ fun i _ ↦
          ((hg0_t1 i).add ((hf0_t1 i).const_mul _)).const_mul (v i β)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dt1_const_mul (v i β) ((hg0_t1 i).add ((hf0_t1 i).const_mul _)),
          dt1_add (hg0_t1 i) ((hf0_t1 i).const_mul _),
          dt1_const_mul ((1 / 2 : ℝ) * ‖v i‖ ^ 2) (hf0_t1 i)]
    have hdx_eq : ∀ α : Fin d,
        (∑ i : Fin Q, v i α * v i β * (dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x +
          (1 / 2 : ℝ) * ‖v i‖ ^ 2 * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x)) =
          dxCoord α (fun z ↦ ρ z * R * T z * u z α * u z β +
            (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              (u z α * u z β + R * T z * (if α = β then 1 else 0))) t₁ t₂ x := fun α ↦ by
      rw [← dxCoord_congr_nhds α
          (F := fun z ↦ ∑ i : Fin Q, v i α * v i β * (g₀ z i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₀ z i))
          (G := fun z ↦ ρ z * R * T z * u z α * u z β +
            (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) *
              (u z α * u z β + R * T z * (if α = β then 1 else 0)))
          (heqm_x.mono fun y hy ↦ by
            have h := hy.2.2.2.2.2.2 α β
            rw [discMoment2Energy_internalNonTranslational, discM2_def] at h
            simp only [discM4_def] at h; rw [Finset.sum_comm] at h
            have hnorm : (∑ i : Fin Q, v i α * v i β *
                (g₀ (t₁, t₂, y) i + (1 / 2 : ℝ) * ‖v i‖ ^ 2 * f₀ (t₁, t₂, y) i)) =
                (∑ i : Fin Q, v i α * v i β * g₀ (t₁, t₂, y) i) + (1 / 2 : ℝ) *
                  ∑ i : Fin Q, ∑ γ : Fin d, v i α * v i β * v i γ * v i γ * f₀ (t₁, t₂, y) i := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
              simp only [sq, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun γ _ ↦ by ring
            dsimp only; rw [hnorm]; simpa only [pressure_def] using h),
        dxCoord_sum α Finset.univ fun i _ ↦
          ((hg0_x i).add ((hf0_x i).const_mul _)).const_mul (v i α * v i β)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dxCoord_const_mul α (v i α * v i β) ((hg0_x i).add ((hf0_x i).const_mul _)),
          dxCoord_add α (hg0_x i) ((hf0_x i).const_mul _),
          dxCoord_const_mul α ((1 / 2 : ℝ) * ‖v i‖ ^ 2) (hf0_x i)]
    rw [hdt_eq] at hsum; simp_rw [hdx_eq] at hsum
    rw [← hsum, ce_order1_energyFlux_streaming_rhs hCᵥ hc1 heul β]

/-- Discrete Table-1 order-`ε²` Navier--Stokes--Fourier flux consistency
(`_main.tex:791-1056, 2105-2365`): across both splits and all `Pr` regimes (with BGK
`Pr = 1 → τ₁ = τ₂`),
1. `discTracelessM2 v (f₁ z) α β` equals the traceless part of `(τ_NS)_{αβ}` unconditionally;
2. `discM2 v (f₁ z) α β = (τ_NS)_{αβ}` when `Pr ≤ 1 ∨ split = .totalEnergy ∨ Cᵥ = d * R / 2`
   (while Split II `Pr > 1` retains `τ₁` on `tr M_2(f₁)`);
3. `discHeatFlux split v (u z) (f₁ z) (g₁ z) β = (q_F)_β` unconditionally for all `Cᵥ`;
4. `discEnergyFlux split v (f₁ z) (g₁ z) β = (q_NSF)_β` (`q_NSF = q_F + q_H`) when
   `Pr ≤ 1 ∨ split = .totalEnergy ∨ Cᵥ = d * R / 2`. -/
theorem disc_table1_ce_nsf_fluxes {d Q : ℕ} (hd : 0 < d) (split : EnergySplit) (Pr τ₁ τ₂ ε : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hPr1 : Pr = 1 → τ₁ = τ₂) (hε : ε ≠ 0)
    {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ g₀ f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x)
    (hf0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ f₀ (s, t₂, x) i) t₁)
    (hf0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ f₀ (t₁, t₂, y) i) x)
    (hg0_t1 : ∀ i : Fin Q, DifferentiableAt ℝ (fun s ↦ g₀ (s, t₂, x) i) t₁)
    (hg0_x : ∀ i : Fin Q, DifferentiableAt ℝ (fun y ↦ g₀ (t₁, t₂, y) i) x)
    (heqm_t1 : ∀ᶠ s in 𝓝 t₁, HasEquilibriumQuadMoments split v (ρ (s, t₂, x)) (u (s, t₂, x))
      R Cᵥ (T (s, t₂, x)) (f₀ (s, t₂, x)) (g₀ (s, t₂, x)))
    (heqm_x : ∀ᶠ y in 𝓝 x, HasEquilibriumQuadMoments split v (ρ (t₁, t₂, y)) (u (t₁, t₂, y))
      R Cᵥ (T (t₁, t₂, y)) (f₀ (t₁, t₂, y)) (g₀ (t₁, t₂, y)))
    (hf1_eq : ∀ i : Fin Q, dt1 (fun z ↦ f₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ f₀ z i) t₁ t₂ x =
      -(1 / τ₁) * f₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * fStar₁ (t₁, t₂, x) i)
    (hg1_eq : ∀ i : Fin Q, dt1 (fun z ↦ g₀ z i) t₁ t₂ x +
        ∑ α : Fin d, v i α * dxCoord α (fun z ↦ g₀ z i) t₁ t₂ x =
      -(1 / τ₁) * g₁ (t₁, t₂, x) i + (1 / τ₁ - 1 / τ₂) * gStar₁ (t₁, t₂, x) i)
    (htab : HasDiscTable1Moments split Pr v (u (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • f₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • g₁ (t₁, t₂, x))
      (f₀ (t₁, t₂, x)) (g₀ (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • fStar₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • gStar₁ (t₁, t₂, x)))
    (hcons : HasDiscConservedMoments split (ρ (t₁, t₂, x)) (u (t₁, t₂, x))
      (totalEnergy (ρ (t₁, t₂, x)) Cᵥ (T (t₁, t₂, x)) (u (t₁, t₂, x))) v
      (f₀ (t₁, t₂, x) + ε • f₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • g₁ (t₁, t₂, x))
      (f₀ (t₁, t₂, x)) (g₀ (t₁, t₂, x))
      (f₀ (t₁, t₂, x) + ε • fStar₁ (t₁, t₂, x)) (g₀ (t₁, t₂, x) + ε • gStar₁ (t₁, t₂, x))) :
    let pField : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ pressure (ρ z) R (T z)
    (∀ α β : Fin d, discTracelessM2 v (f₁ (t₁, t₂, x)) α β =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β -
        (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
          ∑ γ : Fin d, nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x γ γ) ∧
    ((Pr ≤ 1 ∨ split = .totalEnergy ∨ Cᵥ = (d : ℝ) * R / 2) → ∀ α β : Fin d,
      discM2 v (f₁ (t₁, t₂, x)) α β = nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β) ∧
    (split = .internalNonTranslational → 1 < Pr →
      discTraceM2 v (f₁ (t₁, t₂, x)) = -(τ₁ * pField (t₁, t₂, x) *
        (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x)) ∧
    (∀ β : Fin d, discHeatFlux split v (u (t₁, t₂, x)) (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β =
      fourierHeatFlux Pr τ₁ τ₂ R Cᵥ pField T t₁ t₂ x β) ∧
    ((Pr ≤ 1 ∨ split = .totalEnergy ∨ Cᵥ = (d : ℝ) * R / 2) → ∀ β : Fin d,
      discEnergyFlux split v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β =
        nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ pField T u t₁ t₂ x β) := by
  intro pField
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heqm0 := heqm_t1.self_of_nhds
  have hf1_eq_m1 : discM1 v (f₀ (t₁, t₂, x)) = ρ (t₁, t₂, x) • u (t₁, t₂, x) := by
    ext α; rw [heqm0.2.1 α, PiLp.smul_apply, smul_eq_mul]
  have hsol := disc_ceOrder1_of_table1_moments hd split Pr v (u (t₁, t₂, x)) hε heqm0.1 hf1_eq_m1
    heqm0.2.2.2.2.1 hcons htab
  have heul := disc_table1_ce_order1_euler hd split Pr τ₁ τ₂ ε hε R Cᵥ v ρ T u
    f₀ g₀ f₁ g₁ fStar₁ gStar₁ t₁ t₂ x hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1 heqm_x hf1_eq hg1_eq
    htab hcons
  have hm2_bal : ∀ α β : Fin d, -(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β +
      (1 / τ₁ - 1 / τ₂) * discM2 v (fStar₁ (t₁, t₂, x)) α β =
      pField (t₁, t₂, x) * (dxCoord α (fun z ↦ u z β) t₁ t₂ x +
        dxCoord β (fun z ↦ u z α) t₁ t₂ x -
        (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)) :=
    disc_table1_m2_streaming_balance split τ₁ τ₂ hCᵥ v ρ T u f₀ g₀ f₁ fStar₁ t₁ t₂ x
      hc1 heul hf0_t1 hf0_x heqm_t1 heqm_x hf1_eq
  have hf_bal : ∀ β : Fin d,
      -(1 / τ₁) * discEnergyFlux split v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β +
        (1 / τ₁ - 1 / τ₂) *
          discEnergyFlux split v (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) β =
      pField (t₁, t₂, x) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x +
      ∑ α : Fin d, u (t₁, t₂, x) α * (pField (t₁, t₂, x) *
        (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
          (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0))) :=
    disc_table1_energyFlux_streaming_balance split τ₁ τ₂ hCᵥ v ρ T u f₀ g₀ f₁ g₁ fStar₁ gStar₁
      t₁ t₂ x hc1 heul hf0_t1 hf0_x hg0_t1 hg0_x heqm_t1 heqm_x hf1_eq hg1_eq
  have htr_S : ∑ γ : Fin d, (dxCoord γ (fun z ↦ u z γ) t₁ t₂ x +
        dxCoord γ (fun z ↦ u z γ) t₁ t₂ x -
        (R / Cᵥ) * divVec (fun z δ ↦ u z δ) t₁ t₂ x * (if γ = γ then (1 : ℝ) else 0)) =
      (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z δ ↦ u z δ) t₁ t₂ x := by
    simp only [eq_self, ↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← divVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htr_bal : -(1 / τ₁) * discTraceM2 v (f₁ (t₁, t₂, x)) +
      (1 / τ₁ - 1 / τ₂) * discTraceM2 v (fStar₁ (t₁, t₂, x)) =
      pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x := by
    have hs := Finset.sum_congr rfl fun γ (_ : γ ∈ Finset.univ) ↦ hm2_bal γ γ
    rw [← Finset.mul_sum, htr_S] at hs
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← discTraceM2_def] at hs
    rw [hs]; ring
  have htl_bal : ∀ α β : Fin d, -(1 / τ₁) * discTracelessM2 v (f₁ (t₁, t₂, x)) α β +
      (1 / τ₁ - 1 / τ₂) * discTracelessM2 v (fStar₁ (t₁, t₂, x)) α β =
      pField (t₁, t₂, x) * (dxCoord α (fun z ↦ u z β) t₁ t₂ x +
        dxCoord β (fun z ↦ u z α) t₁ t₂ x -
        (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)) -
      (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
        (pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x) :=
    fun α β ↦ by
      simp only [discTracelessM2_def]
      calc -(1 / τ₁) * (discM2 v (f₁ (t₁, t₂, x)) α β -
              (if α = β then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v (f₁ (t₁, t₂, x))) +
            (1 / τ₁ - 1 / τ₂) * (discM2 v (fStar₁ (t₁, t₂, x)) α β -
              (if α = β then (1 : ℝ) else 0) / (d : ℝ) * discTraceM2 v (fStar₁ (t₁, t₂, x)))
          = (-(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β +
              (1 / τ₁ - 1 / τ₂) * discM2 v (fStar₁ (t₁, t₂, x)) α β) -
            (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
              (-(1 / τ₁) * discTraceM2 v (f₁ (t₁, t₂, x)) +
                (1 / τ₁ - 1 / τ₂) * discTraceM2 v (fStar₁ (t₁, t₂, x))) := by ring
        _ = _ := by rw [hm2_bal α β, htr_bal]
  have htr_ns : ∑ γ : Fin d, nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x γ γ =
      -(tauMom Pr τ₁ τ₂ * pField (t₁, t₂, x) *
        (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z δ ↦ u z δ) t₁ t₂ x) := by
    simp only [nsStressTensor_apply, shearViscosity_apply, ↓reduceIte, mul_one,
      Finset.sum_neg_distrib]
    rw [← Finset.mul_sum]
    have htr_S' : ∑ γ : Fin d, (dxCoord γ (fun z ↦ u z γ) t₁ t₂ x +
        dxCoord γ (fun z ↦ u z γ) t₁ t₂ x -
        (R / Cᵥ) * divVec (fun z δ ↦ u z δ) t₁ t₂ x) =
        (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z δ ↦ u z δ) t₁ t₂ x := by
      simpa only [eq_self, ↓reduceIte, mul_one] using htr_S
    rw [htr_S']; ring
  have htl_of_m2 : (∀ α β : Fin d, discM2 v (f₁ (t₁, t₂, x)) α β =
        nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β) →
      ∀ α β : Fin d, discTracelessM2 v (f₁ (t₁, t₂, x)) α β =
        nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β -
          (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
            ∑ γ : Fin d, nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x γ γ :=
    fun hm2 α β ↦ by
      simp only [discTracelessM2_def, discTraceM2_def, hm2]
  have hE_of_m2 : (∀ α β : Fin d, discM2 v (f₁ (t₁, t₂, x)) α β =
        nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β) →
      (∀ β : Fin d, discHeatFlux split v (u (t₁, t₂, x)) (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β =
        fourierHeatFlux Pr τ₁ τ₂ R Cᵥ pField T t₁ t₂ x β) →
      ∀ β : Fin d, discEnergyFlux split v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β =
        nsfEnergyFlux Pr τ₁ τ₂ R Cᵥ pField T u t₁ t₂ x β := fun hm2 hq β ↦ by
    have hqβ := hq β
    rw [discHeatFlux_def] at hqβ
    simp_rw [hm2] at hqβ
    rw [nsfEnergyFlux_apply, ← hqβ, viscousHeatingVec_apply]; ring
  have hm2_all_cases : (Pr ≤ 1 ∨ split = .totalEnergy) → ∀ α β : Fin d,
      discM2 v (f₁ (t₁, t₂, x)) α β = nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β := by
    rintro (hPr | rfl) α β
    · rw [nsStressTensor_apply, shearViscosity_apply, tauMom_of_le_one hPr]
      rcases lt_or_eq_of_le hPr with hlt | rfl
      · have hs := hsol.2.2.2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hs
        have h0 := hm2_bal α β
        rw [hs.1 α β, mul_zero, add_zero] at h0
        calc discM2 v (f₁ (t₁, t₂, x)) α β
            = -τ₁ * (-(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₁]
          _ = -τ₁ * _ := by rw [h0]
          _ = _ := by ring
      · have hs := hsol.2.2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)] at hs
        have hz : discM2 v (fStar₁ (t₁, t₂, x)) α β = 0 := by simp [discM2_def, hs.1]
        have h0 := hm2_bal α β
        rw [hz, mul_zero, add_zero] at h0
        calc discM2 v (f₁ (t₁, t₂, x)) α β
            = -τ₁ * (-(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₁]
          _ = -τ₁ * _ := by rw [h0]
          _ = _ := by ring
    · rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
      · have hs := hsol.2.2.2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hs
        have h0 := hm2_bal α β
        rw [hs.1 α β, mul_zero, add_zero] at h0
        rw [nsStressTensor_apply, shearViscosity_apply, tauMom_of_le_one hlt.le]
        calc discM2 v (f₁ (t₁, t₂, x)) α β
            = -τ₁ * (-(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₁]
          _ = -τ₁ * _ := by rw [h0]
          _ = _ := by ring
      · have hs := hsol.2.2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)] at hs
        have hz : discM2 v (fStar₁ (t₁, t₂, x)) α β = 0 := by simp [discM2_def, hs.1]
        have h0 := hm2_bal α β
        rw [hz, mul_zero, add_zero] at h0
        rw [nsStressTensor_apply, shearViscosity_apply, tauMom_of_le_one le_rfl]
        calc discM2 v (f₁ (t₁, t₂, x)) α β
            = -τ₁ * (-(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₁]
          _ = -τ₁ * _ := by rw [h0]
          _ = _ := by ring
      · have hs := hsol.2.2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hs
        have h0 := hm2_bal α β
        rw [hs.2.1 rfl α β] at h0
        have h1 : -(1 / τ₁) * discM2 v (f₁ (t₁, t₂, x)) α β +
            (1 / τ₁ - 1 / τ₂) * discM2 v (f₁ (t₁, t₂, x)) α β =
            -(1 / τ₂) * discM2 v (f₁ (t₁, t₂, x)) α β := by ring
        rw [h1] at h0
        rw [nsStressTensor_apply, shearViscosity_apply, tauMom_of_one_lt hgt]
        calc discM2 v (f₁ (t₁, t₂, x)) α β
            = -τ₂ * (-(1 / τ₂) * discM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₂]
          _ = -τ₂ * _ := by rw [h0]
          _ = _ := by ring
  have htl_all : ∀ α β : Fin d, discTracelessM2 v (f₁ (t₁, t₂, x)) α β =
      nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β -
        (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
          ∑ γ : Fin d, nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x γ γ := by
    by_cases hPr : Pr ≤ 1
    · exact htl_of_m2 (hm2_all_cases (Or.inl hPr))
    · have hgt : 1 < Pr := lt_of_not_ge hPr
      have hs := hsol.2.2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hs
      intro α β
      have h0 := htl_bal α β
      rw [hs.1 α β] at h0
      have h1 : -(1 / τ₁) * discTracelessM2 v (f₁ (t₁, t₂, x)) α β +
          (1 / τ₁ - 1 / τ₂) * discTracelessM2 v (f₁ (t₁, t₂, x)) α β =
          -(1 / τ₂) * discTracelessM2 v (f₁ (t₁, t₂, x)) α β := by ring
      rw [h1] at h0
      rw [nsStressTensor_apply, shearViscosity_apply, htr_ns, tauMom_of_one_lt hgt]
      calc discTracelessM2 v (f₁ (t₁, t₂, x)) α β
          = -τ₂ * (-(1 / τ₂) * discTracelessM2 v (f₁ (t₁, t₂, x)) α β) := by field_simp [hτ₂]
        _ = -τ₂ * _ := by rw [h0]
        _ = _ := by ring
  have htr_splitII : split = .internalNonTranslational → 1 < Pr →
      discTraceM2 v (f₁ (t₁, t₂, x)) = -(τ₁ * pField (t₁, t₂, x) *
        (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x) := fun hsp hgt ↦ by
    have hs := hsol.2.2.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hs
    have htrS := hs.2.2.1 hsp
    have h0 := htr_bal; rw [htrS, mul_zero, add_zero] at h0
    calc discTraceM2 v (f₁ (t₁, t₂, x))
        = -τ₁ * (-(1 / τ₁) * discTraceM2 v (f₁ (t₁, t₂, x))) := by field_simp [hτ₁]
      _ = -τ₁ * _ := by rw [h0]
      _ = _ := by ring
  have hm2_monatomic : Cᵥ = (d : ℝ) * R / 2 → ∀ α β : Fin d,
      discM2 v (f₁ (t₁, t₂, x)) α β = nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β := by
    intro hCv α β
    by_cases hPr : Pr ≤ 1
    · exact hm2_all_cases (Or.inl hPr) α β
    · cases hsp : split
      · exact hm2_all_cases (Or.inr hsp) α β
      · have hgt : 1 < Pr := lt_of_not_ge hPr
        have hR0 : R ≠ 0 := by intro h; rw [h, mul_zero, zero_div] at hCv; exact hCᵥ hCv
        have h0 : 2 - (d : ℝ) * R / Cᵥ = 0 := by rw [hCv]; field_simp [hd0, hR0]; ring
        have htr1 : discTraceM2 v (f₁ (t₁, t₂, x)) = 0 := by
          rw [htr_splitII hsp hgt, h0]; ring
        have htrns0 : ∑ γ : Fin d, nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x γ γ = 0 := by
          rw [htr_ns, h0]; ring
        have htl := htl_all α β
        rw [discTracelessM2_def, htr1, htrns0] at htl; linarith
  have hm2_cond : (Pr ≤ 1 ∨ split = .totalEnergy ∨ Cᵥ = (d : ℝ) * R / 2) → ∀ α β : Fin d,
      discM2 v (f₁ (t₁, t₂, x)) α β = nsStressTensor Pr τ₁ τ₂ R Cᵥ pField u t₁ t₂ x α β := by
    rintro (h | h | h)
    · exact hm2_all_cases (Or.inl h)
    · exact hm2_all_cases (Or.inr h)
    · exact hm2_monatomic h
  have hq_all : ∀ β : Fin d,
      discHeatFlux split v (u (t₁, t₂, x)) (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β =
        fourierHeatFlux Pr τ₁ τ₂ R Cᵥ pField T t₁ t₂ x β := fun β ↦ by
    let F₁ := discEnergyFlux split v (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β
    let Fₛ := discEnergyFlux split v (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)) β
    let Q₁ := discHeatFlux split v (u (t₁, t₂, x)) (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) β
    let H := ∑ α : Fin d, u (t₁, t₂, x) α * (pField (t₁, t₂, x) *
      (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
        (R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)))
    have hint := hf_bal β
    change -(1 / τ₁) * F₁ + (1 / τ₁ - 1 / τ₂) * Fₛ =
      pField (t₁, t₂, x) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x + H at hint
    rw [fourierHeatFlux_apply, thermalConductivity_apply]
    rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
    · have hs := hsol.2.2.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hs
      have hm2 := hm2_all_cases (Or.inl hlt.le)
      have hF1 : F₁ = Q₁ - τ₁ * H := by
        dsimp only [Q₁, F₁]; rw [discHeatFlux_def]
        have : ∑ α : Fin d, u (t₁, t₂, x) α * discM2 v (f₁ (t₁, t₂, x)) α β = -(τ₁ * H) := by
          simp_rw [hm2, nsStressTensor_apply, shearViscosity_apply, tauMom_of_le_one hlt.le]
          dsimp only [H]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
      have hFs : Fₛ = Q₁ := by
        have h := hs.2 β; rw [discHeatFlux_def] at h
        have h0 : ∑ α : Fin d, u (t₁, t₂, x) α * discM2 v (fStar₁ (t₁, t₂, x)) α β = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [hs.1 α β, mul_zero]
        dsimp only [Fₛ]; rw [h0, sub_zero] at h; exact h
      rw [hF1, hFs] at hint
      have hsmp : -(1 / τ₁) * (Q₁ - τ₁ * H) + (1 / τ₁ - 1 / τ₂) * Q₁ = -(1 / τ₂) * Q₁ + H := by
        field_simp [hτ₁, hτ₂]; ring
      rw [hsmp] at hint; rw [tauTh_of_le_one hlt.le]
      have hq : -(1 / τ₂) * Q₁ =
          pField (t₁, t₂, x) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by linarith
      calc Q₁ = -τ₂ * (-(1 / τ₂) * Q₁) := by field_simp [hτ₂]
        _ = _ := by rw [hq]; ring
    · have hs := hsol.2.2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)] at hs
      have hτeq := hPr1 rfl
      have hm2 := hm2_all_cases (Or.inl le_rfl)
      have hF1 : F₁ = Q₁ - τ₁ * H := by
        dsimp only [Q₁, F₁]; rw [discHeatFlux_def]
        have : ∑ α : Fin d, u (t₁, t₂, x) α * discM2 v (f₁ (t₁, t₂, x)) α β = -(τ₁ * H) := by
          simp_rw [hm2, nsStressTensor_apply, shearViscosity_apply, tauMom_of_le_one le_rfl]
          dsimp only [H]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
      have hFs : Fₛ = 0 := by
        dsimp only [Fₛ]
        cases split <;> simp [discEnergyFlux_totalEnergy_apply,
          discEnergyFlux_internalNonTranslational_apply, discM1_apply, discM3Contracted_def,
          hs.1, hs.2]
      rw [hF1, hFs, mul_zero, add_zero] at hint
      have hsmp : -(1 / τ₁) * (Q₁ - τ₁ * H) = -(1 / τ₁) * Q₁ + H := by
        field_simp [hτ₁]; ring
      rw [hsmp] at hint; rw [tauTh_of_le_one le_rfl, ← hτeq]
      have hq : -(1 / τ₁) * Q₁ =
          pField (t₁, t₂, x) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by linarith
      calc Q₁ = -τ₁ * (-(1 / τ₁) * Q₁) := by field_simp [hτ₁]
        _ = _ := by rw [hq]; ring
    · have hs := hsol.2.2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h] at hs
      have hdiag : ∑ α : Fin d, u (t₁, t₂, x) α * ((if α = β then (1 : ℝ) else 0) / (d : ℝ)) =
          u (t₁, t₂, x) β / (d : ℝ) := by
        rw [Finset.sum_eq_single β (fun α _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ β) h)]; simp [div_eq_mul_inv]
      let T2 := ∑ α : Fin d, u (t₁, t₂, x) α * discTracelessM2 v (f₁ (t₁, t₂, x)) α β
      have hT2 : -(1 / τ₂) * T2 = H - (u (t₁, t₂, x) β / (d : ℝ)) *
          (pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x) := by
        have htl_sum : T2 = -(τ₂ * H - (u (t₁, t₂, x) β / (d : ℝ)) * (τ₂ * pField (t₁, t₂, x) *
            (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x)) := by
          dsimp only [T2]; simp_rw [htl_all, htr_ns, nsStressTensor_apply, shearViscosity_apply,
            tauMom_of_one_lt hgt]
          have h1 : (∑ α : Fin d, u (t₁, t₂, x) α * (τ₂ * pField (t₁, t₂, x) *
              (dxCoord α (fun z ↦ u z β) t₁ t₂ x + dxCoord β (fun z ↦ u z α) t₁ t₂ x -
                R / Cᵥ * divVec (fun z γ ↦ u z γ) t₁ t₂ x * (if α = β then 1 else 0)))) =
              τ₂ * H := by
            dsimp only [H]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
          have h2 : (∑ α : Fin d, u (t₁, t₂, x) α * ((if α = β then (1 : ℝ) else 0) / (d : ℝ) *
              (τ₂ * pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) *
                divVec (fun z γ ↦ u z γ) t₁ t₂ x))) =
              (u (t₁, t₂, x) β / (d : ℝ)) * (τ₂ * pField (t₁, t₂, x) *
                (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x) := by
            rw [← hdiag, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
          rw [← h1, ← h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
        rw [htl_sum]; field_simp [hτ₂]
      have hF1_dec : F₁ = Q₁ + T2 +
          (u (t₁, t₂, x) β / (d : ℝ)) * discTraceM2 v (f₁ (t₁, t₂, x)) := by
        dsimp only [Q₁, F₁, T2]; rw [discHeatFlux_def]
        have hm2_exp : ∑ α : Fin d, u (t₁, t₂, x) α * discM2 v (f₁ (t₁, t₂, x)) α β =
            T2 + (u (t₁, t₂, x) β / (d : ℝ)) * discTraceM2 v (f₁ (t₁, t₂, x)) := by
          dsimp only [T2]; simp_rw [discTracelessM2_def, mul_sub, Finset.sum_sub_distrib,
            ← mul_assoc, ← Finset.sum_mul, hdiag]; ring
        linarith
      have hFs_dec : Fₛ = T2 +
          (u (t₁, t₂, x) β / (d : ℝ)) * discTraceM2 v (fStar₁ (t₁, t₂, x)) := by
        have hq0 := hs.2.2.2 β; rw [discHeatFlux_def] at hq0
        have hm2_exp : ∑ α : Fin d, u (t₁, t₂, x) α * discM2 v (fStar₁ (t₁, t₂, x)) α β =
            T2 + (u (t₁, t₂, x) β / (d : ℝ)) * discTraceM2 v (fStar₁ (t₁, t₂, x)) := by
          have hm2S : ∀ α : Fin d, discM2 v (fStar₁ (t₁, t₂, x)) α β =
              discTracelessM2 v (f₁ (t₁, t₂, x)) α β +
                (if α = β then (1 : ℝ) else 0) / (d : ℝ) *
                  discTraceM2 v (fStar₁ (t₁, t₂, x)) := fun α ↦ by
            rw [← hs.1 α β, discTracelessM2_def]; ring
          dsimp only [T2]
          simp_rw [hm2S, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hdiag]
        dsimp only [Fₛ]; linarith
      have htr_comb : -(1 / τ₁) * discTraceM2 v (f₁ (t₁, t₂, x)) +
          (1 / τ₁ - 1 / τ₂) * discTraceM2 v (fStar₁ (t₁, t₂, x)) =
          pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x :=
        htr_bal
      have hlhs : -(1 / τ₁) * F₁ + (1 / τ₁ - 1 / τ₂) * Fₛ = -(1 / τ₁) * Q₁ + H := by
        rw [hF1_dec, hFs_dec]
        calc -(1 / τ₁) * (Q₁ + T2 + u (t₁, t₂, x) β / (d : ℝ) * discTraceM2 v (f₁ (t₁, t₂, x))) +
              (1 / τ₁ - 1 / τ₂) * (T2 + u (t₁, t₂, x) β / (d : ℝ) *
                discTraceM2 v (fStar₁ (t₁, t₂, x)))
            = -(1 / τ₁) * Q₁ + (-(1 / τ₂) * T2) + (u (t₁, t₂, x) β / (d : ℝ)) *
                (-(1 / τ₁) * discTraceM2 v (f₁ (t₁, t₂, x)) +
                  (1 / τ₁ - 1 / τ₂) * discTraceM2 v (fStar₁ (t₁, t₂, x))) := by ring
          _ = -(1 / τ₁) * Q₁ + (H - u (t₁, t₂, x) β / (d : ℝ) *
                (pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) * divVec (fun z γ ↦ u z γ) t₁ t₂ x)) +
                u (t₁, t₂, x) β / (d : ℝ) * (pField (t₁, t₂, x) * (2 - (d : ℝ) * R / Cᵥ) *
                  divVec (fun z γ ↦ u z γ) t₁ t₂ x) := by rw [hT2, htr_comb]
          _ = -(1 / τ₁) * Q₁ + H := by ring
      rw [hlhs] at hint; rw [tauTh_of_one_lt hgt]
      have hq : -(1 / τ₁) * Q₁ =
          pField (t₁, t₂, x) * heatCapacityP R Cᵥ * dxCoord β T t₁ t₂ x := by linarith
      calc Q₁ = -τ₁ * (-(1 / τ₁) * Q₁) := by field_simp [hτ₁]
        _ = _ := by rw [hq]; ring
  refine ⟨htl_all, hm2_cond, htr_splitII, hq_all, fun hcond ↦ hE_of_m2 (hm2_cond hcond) hq_all⟩

end Papers.arxiv_2510_04197
