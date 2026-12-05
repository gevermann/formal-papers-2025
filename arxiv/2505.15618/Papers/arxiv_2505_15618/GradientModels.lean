module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_15618.SSEPTransport

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient Condition, `α`-SSEP, and KMP Model (`arXiv:2505.15618v1`)

Formalization of Section 8.2 (gradient condition, `α`-SSEP, and KMP model) of Bernard Derrida,
*Lecture notes on large deviations in non-equilibrium diffusive systems* (`arXiv:2505.15618v1`,
SciPost Phys. Lect. Notes 106 (2025), DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under
standard Lean axioms:

1. **Gradient condition and product Bernoulli expectations** (Section 8.2, `\label{grad}`–
   `\label{e92b}`): telescoping steady-state current sum, Fick diffusivity derivative formula
   `D(ρ) = d/dρ ⟨φ⟩_eq(ρ)`, equilibrium Bernoulli product probability `ssepEqBernoulliProb`
   bridged to `ProbabilityTheory.bernoulliHomMeasure`, and cylinder monomial expectations.
2. **`α`-SSEP / next-nearest-neighbor exclusion** (Section 8.2, `\label{alpha}`–`\label{ds-ssep}`):
   Markov jump generator `alphaSsepBulkGenerator` and `alphaSsepGenerator` combining rate-`1`
   nearest-neighbor hops with rate-`α` second-neighbor hop-overs (`110 ↔ 011`), detailed balance
   and Bernoulli stationarity, exact microscopic bond current `alphaSsepBondCurrentMean` derived
   from the generator, gradient representation with `alphaSsepGradObs`, diffusivity `1 + 4 * α * ρ`,
   and mobility `2 * ρ * (1 - ρ) * (1 + 4 * α * ρ)` via `ssep_einstein_relation`.
3. **KMP model** (Section 8.2): uniform pairwise energy-sharing kernel
   `kmpPairKernel`, rate-`2` gradient current `ρ_i - ρ_{i+1}`, inductive microcanonical partition
   integral `kmpPartition L N = N ^ (L - 1) / (L - 1)!`, Stirling limit `(1 / L) * log Z_L(L ρ) →
   log ρ + 1`, true free energy `kmpFreeEnergy ρ = -1 - log ρ`, mobility `2 * ρ ^ 2`, and
   refutation of the printed sign in `kmpFreeEnergyPrinted ρ = 1 - log ρ`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 8.2 (lines 1099–1176): `\label{grad}`, `\label{kmp}` (cross-referencing Figure
    `alphaSSEP5.pdf`
    and the sign convention `-f(ρ) = lim (1/L) log Z_L(L ρ)` at lines 1571 and 2009; line 1138
    prints `n_1` as a typographical variant for `n_i`, written `⟨n_i⟩ - ⟨n_{i+1}⟩` at line 1142).

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Section 8.2, line 1160: under
  the paper's free-energy convention `-f(ρ) = lim_{L → ∞} (1 / L) log Z_L(L ρ)` (`main.tex` lines
  1571, 2009), the KMP partition function `Z_L(N) = N^(L-1) / (L-1)!` gives
  `lim_{L → ∞} (1 / L) log Z_L(L ρ) = log ρ + 1`, so `f(ρ) = -1 - log ρ` (`kmpFreeEnergy`), not
  the printed `1 - log ρ` (`kmpFreeEnergyPrinted`, which has opposite constant sign at `ρ = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology Nat

/-! ### Section 8.2: Gradient Condition and Equilibrium Bernoulli Product Expectations -/

section GradientCondition

/-- **Telescoping steady-state gradient sum (`range`)**: if `J i = phi i - phi (i + 1)` for all
`i < L`, then `∑ i ∈ Finset.range L, J i = phi 0 - phi L`. -/
theorem sum_range_grad_current {J phi : ℕ → ℝ} {L : ℕ} (hJ : ∀ i < L, J i = phi i - phi (i + 1)) :
    ∑ i ∈ Finset.range L, J i = phi 0 - phi L := by
  have hsub : ∑ i ∈ Finset.range L, J i = ∑ i ∈ Finset.range L, (phi i - phi (i + 1)) :=
    Finset.sum_congr rfl fun i hi ↦ hJ i (Finset.mem_range.mp hi)
  rw [hsub, Finset.sum_range_sub']

/-- **Averaged telescoping gradient sum**: under boundary equilibrium expectations
`phi 0 = φEq ρ₁` and `phi L = φEq ρ₂`, `(1 / L) * ∑_{i < L} J i = (φEq ρ₁ - φEq ρ₂) / L`. -/
private theorem inv_mul_sum_range_grad_current {J phi : ℕ → ℝ} {φEq : ℝ → ℝ} {L : ℕ} {ρ₁ ρ₂ : ℝ}
    (hJ : ∀ i < L, J i = phi i - phi (i + 1)) (h0 : phi 0 = φEq ρ₁) (hL : phi L = φEq ρ₂) :
    (1 / (L : ℝ)) * ∑ i ∈ Finset.range L, J i = (φEq ρ₁ - φEq ρ₂) / (L : ℝ) := by
  rw [sum_range_grad_current hJ, h0, hL, one_div_mul_eq_div]

/-- **Telescoping steady-state gradient sum (`Fin`)**: if `J i = phi i.1 - phi (i.1 + 1)` for all
`i : Fin L`, then `∑ i : Fin L, J i = phi 0 - phi L`. -/
theorem sum_fin_grad_current {L : ℕ} {J : Fin L → ℝ} {phi : ℕ → ℝ}
    (hJ : ∀ i : Fin L, J i = phi i.1 - phi (i.1 + 1)) :
    ∑ i : Fin L, J i = phi 0 - phi L := by
  have hsub : ∑ i : Fin L, J i = ∑ i : Fin L, (phi i.1 - phi (i.1 + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ hJ i
  rw [hsub, Fin.sum_univ_eq_sum_range (fun i ↦ phi i - phi (i + 1)) L, Finset.sum_range_sub']

/-- **Fick diffusivity from gradient potential**: the rescaled linear-response
quotient `(φEq ρ₁ - φEq ρ₂) / (ρ₁ - ρ₂)` converges to `deriv φEq ρ₁` as `ρ₂ → ρ₁`. -/
theorem tendsto_grad_current_div_sub {φEq : ℝ → ℝ} {ρ₁ d : ℝ} (hd : HasDerivAt φEq d ρ₁) :
    Tendsto (fun ρ₂ : ℝ ↦ (φEq ρ₁ - φEq ρ₂) / (ρ₁ - ρ₂)) (𝓝[≠] ρ₁) (𝓝 d) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ₂ hne
  have hne' : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hne'' : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field]
  field_simp [hne', hne'']
  ring

/-- **Diffusive Fick scaling bridge for gradient models**: if `Dhat L ρ = (deriv φEq ρ) / L`,
then `Dhat` together with any Fick-scaled mobility `σhat` satisfies `IsFickDiffusive`. -/
theorem isFickDiffusive_of_grad {φEq : ℝ → ℝ} {σhat : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ ρ : ℝ, Tendsto (fun L : ℕ ↦ (L : ℝ) * σhat L ρ) atTop (𝓝 (σ ρ))) :
    IsFickDiffusive (fun L ρ ↦ deriv φEq ρ / (L : ℝ)) σhat (deriv φEq) σ := by
  intro ρ
  refine ⟨?_, hσ ρ⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL0]

/-- Equilibrium product Bernoulli probability vector `∏ i, (if c i then ρ else 1 - ρ)` on
`Fin L → Bool` at particle density `ρ`. -/
noncomputable def ssepEqBernoulliProb (L : ℕ) (ρ : ℝ) (c : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, if c i then ρ else 1 - ρ

/-- Definitional expansion of `ssepEqBernoulliProb`. -/
theorem ssepEqBernoulliProb_def (L : ℕ) (ρ : ℝ) :
    ssepEqBernoulliProb L ρ = fun c : Fin L → Bool ↦ ∏ i : Fin L, if c i then ρ else 1 - ρ :=
  rfl

/-- Pointwise evaluation of `ssepEqBernoulliProb`. -/
@[simp, grind =]
theorem ssepEqBernoulliProb_apply (L : ℕ) (ρ : ℝ) (c : Fin L → Bool) :
    ssepEqBernoulliProb L ρ c = ∏ i : Fin L, if c i then ρ else 1 - ρ := rfl

/-- `ssepEqBernoulliProb L ρ` is entrywise nonnegative whenever `0 ≤ ρ ≤ 1`. -/
theorem ssepEqBernoulliProb_nonneg {L : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (c : Fin L → Bool) : 0 ≤ ssepEqBernoulliProb L ρ c := by
  rw [ssepEqBernoulliProb_apply]
  exact Finset.prod_nonneg fun i _ ↦ by cases c i <;> simp <;> linarith

/-- `ssepEqBernoulliProb L ρ` is strictly positive whenever `0 < ρ < 1`. -/
theorem ssepEqBernoulliProb_pos {L : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (c : Fin L → Bool) : 0 < ssepEqBernoulliProb L ρ c := by
  rw [ssepEqBernoulliProb_apply]
  exact Finset.prod_pos fun i _ ↦ by cases c i <;> simp <;> linarith

/-- `ssepEqBernoulliProb` is invariant under coordinate swaps `swapCoord i j`. -/
theorem ssepEqBernoulliProb_swapCoord (L : ℕ) (ρ : ℝ) (i j : Fin L) (c : Fin L → Bool) :
    ssepEqBernoulliProb L ρ (swapCoord i j c) = ssepEqBernoulliProb L ρ c := by
  simp only [ssepEqBernoulliProb_apply, swapCoord_def, Function.comp_apply]
  exact Fintype.prod_equiv (@Equiv.swap (Fin L) (Classical.decEq (Fin L)) i j)
    (fun k ↦ if c ((@Equiv.swap (Fin L) (Classical.decEq (Fin L)) i j) k) then ρ else 1 - ρ)
    (fun k ↦ if c k then ρ else 1 - ρ) (fun _ ↦ rfl)

/-- Bridge to `ProbabilityTheory.bernoulliHomMeasure`: singleton real measure under
`bernoulliHomMeasure (Fin L) p` equals `ssepEqBernoulliProb L (p : ℝ)`. -/
theorem bernoulliHomMeasure_real_singleton_eq_ssepEqBernoulliProb (L : ℕ) (p : unitInterval)
    (c : Fin L → Bool) :
    (bernoulliHomMeasure (Fin L) p).real {c} = ssepEqBernoulliProb L (p : ℝ) c := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton, ssepEqBernoulliProb_apply]

/-- Finite-volume Bochner integral against `bernoulliHomMeasure (Fin L) p` expressed as a
finite sum against `ssepEqBernoulliProb L (p : ℝ)`. -/
theorem integral_bernoulliHomMeasure_eq_sum (L : ℕ) (p : unitInterval)
    (f : (Fin L → Bool) → ℝ) :
    ∫ c, f c ∂(bernoulliHomMeasure (Fin L) p) =
      ∑ c : Fin L → Bool, f c * ssepEqBernoulliProb L (p : ℝ) c := by
  rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [ssepEqBernoulliProb_apply, mul_comm]

/-- Product expectation factorization under `ssepEqBernoulliProb`:
`∑ c, (∏ i, g i (c i)) * P(c) = ∏ i, (ρ * g i true + (1 - ρ) * g i false)`. -/
theorem sum_prod_mul_ssepEqBernoulliProb (L : ℕ) (ρ : ℝ) (g : Fin L → Bool → ℝ) :
    ∑ c : Fin L → Bool, (∏ i : Fin L, g i (c i)) * ssepEqBernoulliProb L ρ c =
      ∏ i : Fin L, (ρ * g i true + (1 - ρ) * g i false) := by
  have hterm : ∀ c : Fin L → Bool,
      (∏ i : Fin L, g i (c i)) * ssepEqBernoulliProb L ρ c =
        ∏ i : Fin L, g i (c i) * (if c i then ρ else 1 - ρ) := fun c ↦ by
    rw [ssepEqBernoulliProb_apply, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c,
    ← Fintype.prod_sum (fun i b ↦ g i b * if b then ρ else 1 - ρ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- `ssepEqBernoulliProb L ρ` sums to `1` over `Fin L → Bool` for all `L` and `ρ`. -/
theorem sum_ssepEqBernoulliProb (L : ℕ) (ρ : ℝ) :
    ∑ c : Fin L → Bool, ssepEqBernoulliProb L ρ c = 1 := by
  have h := sum_prod_mul_ssepEqBernoulliProb L ρ (fun _ _ ↦ 1)
  simpa using h

/-- Exact equilibrium expectation of any cylinder monomial `∏ i ∈ s, occInd (c i)` under
`ssepEqBernoulliProb L ρ`: equals `ρ ^ s.card`. -/
theorem sum_prod_occInd_mul_ssepEqBernoulliProb (L : ℕ) (ρ : ℝ) (s : Finset (Fin L)) :
    ∑ c : Fin L → Bool, (∏ i ∈ s, occInd (c i)) * ssepEqBernoulliProb L ρ c = ρ ^ s.card := by
  classical
  let g : Fin L → Bool → ℝ := fun i b ↦ if i ∈ s then occInd b else 1
  have hprod : ∀ c : Fin L → Bool, (∏ i ∈ s, occInd (c i)) = ∏ i : Fin L, g i (c i) := fun c ↦ by
    have hs : s ⊆ Finset.univ := Finset.subset_univ s
    rw [← Finset.prod_subset hs (fun i _ hi ↦ by simp [g, hi])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [g, hi]
  simp_rw [hprod]
  rw [sum_prod_mul_ssepEqBernoulliProb]
  have hrhs : ∀ i : Fin L,
      ρ * g i true + (1 - ρ) * g i false = if i ∈ s then ρ else 1 := fun i ↦ by
    by_cases hi : i ∈ s <;> simp [g, hi]
  rw [Finset.prod_congr rfl fun i _ ↦ hrhs i, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

/-- Single-site occupation mean under `ssepEqBernoulliProb L ρ` equals `ρ`. -/
theorem siteOccMean_ssepEqBernoulliProb (L : ℕ) (ρ : ℝ) (i : Fin L) :
    siteOccMean (ssepEqBernoulliProb L ρ) i = ρ := by
  simpa [siteOccMean_def] using sum_prod_occInd_mul_ssepEqBernoulliProb L ρ {i}

/-- Two-site occupation correlation under `ssepEqBernoulliProb L ρ` at distinct sites `i ≠ j`
equals `ρ ^ 2`. -/
theorem twoSiteOccMean_ssepEqBernoulliProb_of_ne (L : ℕ) (ρ : ℝ) {i j : Fin L} (hij : i ≠ j) :
    twoSiteOccMean (ssepEqBernoulliProb L ρ) i j = ρ ^ 2 := by
  have h := sum_prod_occInd_mul_ssepEqBernoulliProb L ρ {i, j}
  rw [Finset.card_pair hij] at h
  simp_rw [Finset.prod_pair hij] at h
  simpa [twoSiteOccMean_def, mul_assoc] using h

/-- Integral of `occInd (c i)` under `bernoulliHomMeasure (Fin L) p` equals `(p : ℝ)`. -/
theorem integral_occInd_bernoulliHomMeasure (L : ℕ) (p : unitInterval) (i : Fin L) :
    ∫ c : Fin L → Bool, occInd (c i) ∂(bernoulliHomMeasure (Fin L) p) = (p : ℝ) := by
  rw [integral_bernoulliHomMeasure_eq_sum]
  exact siteOccMean_ssepEqBernoulliProb L (p : ℝ) i

/-- Integral of `occInd (c i) * occInd (c j)` under `bernoulliHomMeasure (Fin L) p` for distinct
sites `i ≠ j` equals `(p : ℝ) ^ 2`. -/
theorem integral_twoSite_occInd_bernoulliHomMeasure_of_ne (L : ℕ) (p : unitInterval)
    {i j : Fin L} (hij : i ≠ j) :
    ∫ c : Fin L → Bool, occInd (c i) * occInd (c j) ∂(bernoulliHomMeasure (Fin L) p) =
      (p : ℝ) ^ 2 := by
  rw [integral_bernoulliHomMeasure_eq_sum]
  exact twoSiteOccMean_ssepEqBernoulliProb_of_ne L (p : ℝ) hij

end GradientCondition

/-! ### Section 8.2: `α`-SSEP / Next-Nearest-Neighbor Exclusion -/

section AlphaSSEP

private theorem sum_two_support_alpha {L : ℕ} (f : (Fin L → Bool) → ℝ) {a b : Fin L → Bool}
    (hba : b ≠ a) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : Fin L → Bool, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦
      h0 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
    add_zero]

private theorem sum_mul_ssepBond_mulVec {L : ℕ} (u v : Fin L)
    (f p : (Fin L → Bool) → ℝ) :
    ∑ c' : Fin L → Bool, f c' * (ssepBondGenerator L u v *ᵥ p) c' =
      ∑ c : Fin L → Bool, (f (swapCoord u v c) - f c) * p c := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases heq : c u = c v
  · have hsw : swapCoord u v c = c := funext fun m ↦ by
      by_cases hmu : m = u
      · subst hmu; simp [heq]
      · by_cases hmv : m = v
        · subst hmv; simp [heq]
        · exact swapCoord_of_ne c hmu hmv
    rw [hsw, sub_self, zero_mul]
    exact Finset.sum_eq_zero fun c' _ ↦ by
      rw [ssepBondGenerator_of_eq L u v heq c', zero_mul, mul_zero]
  · have hswap : swapCoord u v c ≠ c := fun h ↦
      heq (by simpa only [swapCoord_left] using (congrFun h u).symm)
    rw [sum_two_support_alpha _ hswap fun c' h1 h2 ↦ by
      rw [ssepBondGenerator_of_ne L u v h1 h2, zero_mul, mul_zero],
      ssepBondGenerator_def, asepBondGenerator_diag, ← ssepBondGenerator_def,
      ssepBondGenerator_swap_of_ne L u v heq, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    cases c u <;> simp <;> ring

/-- Next-nearest-neighbor hop-over generator on triple `(i, mid, j)`: when the intermediate
site `mid` is occupied (`c mid = true`), particles exchange between `i` and `j` at rate `α`. -/
noncomputable def alphaHopOverGenerator (L : ℕ) (α : ℝ) (i mid j : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := fun c' c ↦
  if c mid then α * ssepBondGenerator L i j c' c else 0

/-- Definitional expansion of `alphaHopOverGenerator`. -/
theorem alphaHopOverGenerator_def (L : ℕ) (α : ℝ) (i mid j : Fin L) :
    alphaHopOverGenerator L α i mid j = fun c' c ↦
      if c mid then α * ssepBondGenerator L i j c' c else 0 := rfl

/-- Pointwise entry of `alphaHopOverGenerator`. -/
@[simp, grind =]
theorem alphaHopOverGenerator_apply (L : ℕ) (α : ℝ) (i mid j : Fin L) (c' c : Fin L → Bool) :
    alphaHopOverGenerator L α i mid j c' c =
      if c mid then α * ssepBondGenerator L i j c' c else 0 := rfl

/-- `alphaHopOverGenerator` is a column-Markov generator whenever `0 ≤ α`. -/
theorem isColMarkovGenerator_alphaHopOverGenerator (L : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (i mid j : Fin L) : IsColMarkovGenerator (alphaHopOverGenerator L α i mid j) := by
  have hgen := isColMarkovGenerator_ssepBondGenerator L i j
  refine ⟨fun c' c hc'c ↦ ?_, fun c ↦ ?_⟩
  · rw [alphaHopOverGenerator_apply]
    split_ifs
    · exact mul_nonneg hα (hgen.1 c' c hc'c)
    · exact le_rfl
  · simp only [alphaHopOverGenerator_apply]
    split_ifs
    · rw [← Finset.mul_sum, hgen.2 c, mul_zero]
    · simp

/-- `alphaHopOverGenerator` satisfies detailed balance for every `α, β` and every energy `E`
depending solely on `occCount`, provided `mid ≠ i` and `mid ≠ j`. -/
theorem hasDetailedBalance_alphaHopOverGenerator (L : ℕ) (α : ℝ) {i mid j : Fin L}
    (hmi : mid ≠ i) (hmj : mid ≠ j) {E : (Fin L → Bool) → ℝ}
    (hE : ∃ f : ℝ → ℝ, ∀ c, E c = f (occCount c)) (β : ℝ) :
    HasDetailedBalance (alphaHopOverGenerator L α i mid j) E β := by
  rcases hE with ⟨f, hf⟩
  intro c c'
  by_cases hcc' : c' = c
  · subst hcc'; rfl
  · by_cases hswap : c' = swapCoord i j c
    · have hswap' : c = swapCoord i j c' := by subst hswap; rw [swapCoord_swapCoord]
      have hmid : c' mid = c mid := by rw [hswap, swapCoord_of_ne c hmi hmj]
      have heqE : E c' = E c := by rw [hswap, hf, hf, occCount_swapCoord]
      simp only [alphaHopOverGenerator_apply, hmid]
      split_ifs
      · by_cases hij : c i = c j
        · have hij' : c' i = c' j := by
            rw [hswap, swapCoord_left, swapCoord_right]; exact hij.symm
          rw [ssepBondGenerator_of_eq L i j hij, ssepBondGenerator_of_eq L i j hij',
            mul_zero, zero_mul, zero_mul]
        · have hij' : c' i ≠ c' j := by
            rw [hswap, swapCoord_left, swapCoord_right]; exact Ne.symm hij
          have h1 : ssepBondGenerator L i j c' c = 1 := by
            rw [hswap]; exact ssepBondGenerator_swap_of_ne L i j hij
          have h2 : ssepBondGenerator L i j c c' = 1 := by
            rw [hswap']; exact ssepBondGenerator_swap_of_ne L i j hij'
          rw [h1, h2, heqE]
      · simp
    · have hswap2 : c ≠ swapCoord i j c' := fun h ↦ hswap (by rw [h, swapCoord_swapCoord])
      simp only [alphaHopOverGenerator_apply]
      have h01 : ssepBondGenerator L i j c' c = 0 := ssepBondGenerator_of_ne L i j hcc' hswap
      have h02 : ssepBondGenerator L i j c c' = 0 :=
        ssepBondGenerator_of_ne L i j (Ne.symm hcc') hswap2
      split_ifs <;> simp [h01, h02]

/-- Bulk `α`-SSEP Markov generator on `Fin L → Bool`: nearest-neighbor SSEP hops (rate `1`) plus
second-neighbor hop-overs `(k, k + 1, k + 2)` when `k + 1` is occupied (rate `α`). -/
noncomputable def alphaSsepBulkGenerator (L : ℕ) (α : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  ssepBulkGenerator L +
    ∑ k : Fin (L - 2),
      alphaHopOverGenerator L α ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩

/-- Definitional expansion of `alphaSsepBulkGenerator`. -/
theorem alphaSsepBulkGenerator_def (L : ℕ) (α : ℝ) :
    alphaSsepBulkGenerator L α = ssepBulkGenerator L +
      ∑ k : Fin (L - 2),
        alphaHopOverGenerator L α ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ :=
  rfl

/-- `alphaSsepBulkGenerator L α` is a column-Markov generator whenever `0 ≤ α`. -/
theorem isColMarkovGenerator_alphaSsepBulkGenerator (L : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    IsColMarkovGenerator (alphaSsepBulkGenerator L α) := by
  rw [alphaSsepBulkGenerator_def]
  exact (isColMarkovGenerator_ssepBulkGenerator L).add
    (isColMarkovGenerator_sum fun _ _ ↦ isColMarkovGenerator_alphaHopOverGenerator L hα _ _ _)

/-- `alphaSsepBulkGenerator L α` satisfies detailed balance at every `β` for every energy `E`
depending solely on `occCount`. -/
theorem hasDetailedBalance_alphaSsepBulkGenerator (L : ℕ) (α : ℝ)
    {E : (Fin L → Bool) → ℝ} (hE : ∃ f : ℝ → ℝ, ∀ c, E c = f (occCount c)) (β : ℝ) :
    HasDetailedBalance (alphaSsepBulkGenerator L α) E β := by
  rw [alphaSsepBulkGenerator_def]
  refine (hasDetailedBalance_ssepBulkGenerator L hE β).add fun c c' ↦ ?_
  simp only [Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmi : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hmj : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  exact hasDetailedBalance_alphaHopOverGenerator L α hmi hmj hE β c c'

/-- Open-boundary `α`-SSEP Markov generator on `Fin L → Bool` (`L ≥ 1`) with boundary rates
`rLIn, rLOut` at site `0` and `rRIn, rROut` at site `L - 1`. -/
noncomputable def alphaSsepGenerator (L : ℕ) [NeZero L] (α rLIn rLOut rRIn rROut : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  alphaSsepBulkGenerator L α + ssepLeftGenerator L rLIn rLOut + ssepRightGenerator L rROut rRIn

/-- Definitional expansion of `alphaSsepGenerator`. -/
theorem alphaSsepGenerator_def (L : ℕ) [NeZero L] (α rLIn rLOut rRIn rROut : ℝ) :
    alphaSsepGenerator L α rLIn rLOut rRIn rROut =
      alphaSsepBulkGenerator L α + ssepLeftGenerator L rLIn rLOut +
        ssepRightGenerator L rROut rRIn :=
  rfl

/-- `alphaSsepGenerator` is a column-Markov generator when all hop and boundary rates are
nonnegative. -/
theorem isColMarkovGenerator_alphaSsepGenerator (L : ℕ) [NeZero L]
    {α rLIn rLOut rRIn rROut : ℝ} (hα : 0 ≤ α) (h1 : 0 ≤ rLIn) (h2 : 0 ≤ rLOut)
    (h3 : 0 ≤ rRIn) (h4 : 0 ≤ rROut) :
    IsColMarkovGenerator (alphaSsepGenerator L α rLIn rLOut rRIn rROut) :=
  ((isColMarkovGenerator_alphaSsepBulkGenerator L hα).add
    (isColMarkovGenerator_ssepLeftGenerator L h1 h2)).add
    (isColMarkovGenerator_ssepRightGenerator L h4 h3)

private theorem sum_mul_alphaHopOver_mulVec {L : ℕ} (α : ℝ) {i mid j : Fin L}
    (hmi : mid ≠ i) (hmj : mid ≠ j) (f p : (Fin L → Bool) → ℝ) :
    ∑ c' : Fin L → Bool, f c' * (alphaHopOverGenerator L α i mid j *ᵥ p) c' =
      ∑ c : Fin L → Bool,
        (if c mid then α * (f (swapCoord i j c) - f c) else 0) * p c := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hmid : c mid
  · simp only [hmid, ↓reduceIte, alphaHopOverGenerator_apply]
    have hbond : ∑ c' : Fin L → Bool, f c' * (α * ssepBondGenerator L i j c' c * p c) =
        α * (f (swapCoord i j c) - f c) * p c := by
      by_cases heq : c i = c j
      · have hsw : swapCoord i j c = c := funext fun m ↦ by
          by_cases hmu : m = i
          · subst hmu; simp [heq]
          · by_cases hmv : m = j
            · subst hmv; simp [heq]
            · exact swapCoord_of_ne c hmu hmv
        rw [hsw, sub_self, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun c' _ ↦ by
          rw [ssepBondGenerator_of_eq L i j heq c', mul_zero, zero_mul, mul_zero]
      · have hswap : swapCoord i j c ≠ c := fun h ↦
          heq (by simpa only [swapCoord_left] using (congrFun h i).symm)
        rw [sum_two_support_alpha _ hswap fun c' h1 h2 ↦ by
          rw [ssepBondGenerator_of_ne L i j h1 h2, mul_zero, zero_mul, mul_zero],
          ssepBondGenerator_def, asepBondGenerator_diag, ← ssepBondGenerator_def,
          ssepBondGenerator_swap_of_ne L i j heq, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        cases c i <;> simp <;> ring
    exact hbond
  · simp only [hmid, Bool.false_eq_true, ↓reduceIte, alphaHopOverGenerator_apply, zero_mul,
      mul_zero, Finset.sum_const_zero]

private theorem ssepBond_mulVec_of_swap_inv {L : ℕ} (i j : Fin L) {p : (Fin L → Bool) → ℝ}
    (hp : ∀ c, p (swapCoord i j c) = p c) (c' : Fin L → Bool) :
    (ssepBondGenerator L i j *ᵥ p) c' = 0 := by
  have h1 : ∀ f : (Fin L → Bool) → ℝ,
      ∑ c : Fin L → Bool, f c * (ssepBondGenerator L i j *ᵥ p) c = 0 := fun f ↦ by
    rw [sum_mul_ssepBond_mulVec]
    calc ∑ c : Fin L → Bool, (f (swapCoord i j c) - f c) * p c
        = ∑ c : Fin L → Bool, f (swapCoord i j c) * p c - ∑ c : Fin L → Bool, f c * p c := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = ∑ c : Fin L → Bool, f (swapCoord i j c) * p (swapCoord i j c) -
            ∑ c : Fin L → Bool, f c * p c := by
          congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [hp c]
      _ = 0 := by
          rw [Fintype.sum_equiv (swapCoordEquiv i j)
            (fun c ↦ f (swapCoord i j c) * p (swapCoord i j c))
            (fun c ↦ f c * p c) (fun _ ↦ rfl), sub_self]
  classical
  simpa [Pi.single_apply] using h1 (Pi.single c' 1)

/-- Product Bernoulli distribution `ssepEqBernoulliProb L ρ` is stationary (annihilated) under
`alphaSsepBulkGenerator L α` for all `L, α, ρ`. -/
theorem alphaSsepBulkGenerator_mulVec_ssepEqBernoulliProb (L : ℕ) (α ρ : ℝ) :
    alphaSsepBulkGenerator L α *ᵥ ssepEqBernoulliProb L ρ = 0 := by
  have hbond : ∀ i j : Fin L, ssepBondGenerator L i j *ᵥ ssepEqBernoulliProb L ρ = 0 :=
    fun i j ↦ funext fun c' ↦ ssepBond_mulVec_of_swap_inv i j
      (ssepEqBernoulliProb_swapCoord L ρ i j) c'
  ext c'
  rw [Pi.zero_apply, alphaSsepBulkGenerator_def, Matrix.add_mulVec, Pi.add_apply,
    ssepBulkGenerator_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
  have hbulk0 : ∑ k : Fin (L - 1),
      (ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ *ᵥ
        ssepEqBernoulliProb L ρ) c' = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hbond _ _, Pi.zero_apply]
  have hhop0 : (∑ k : Fin (L - 2),
      alphaHopOverGenerator L α ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ *ᵥ
        ssepEqBernoulliProb L ρ) c' = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, alphaHopOverGenerator_apply]
    have hmi : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hmj : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hswap_mid : ∀ c : Fin L → Bool,
        c ⟨k.1 + 1, by omega⟩ = swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c
          ⟨k.1 + 1, by omega⟩ :=
      fun c ↦ (swapCoord_of_ne c hmi hmj).symm
    have hterm : ∑ c : Fin L → Bool,
        (if c ⟨k.1 + 1, by omega⟩ then
          α * ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c' c
        else 0) * ssepEqBernoulliProb L ρ c =
        if c' ⟨k.1 + 1, by omega⟩ then
          α * (ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ *ᵥ
            ssepEqBernoulliProb L ρ) c'
        else 0 := by
      by_cases hc' : c' ⟨k.1 + 1, by omega⟩
      · simp only [hc', ↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c ⟨k.1 + 1, by omega⟩
        · simp only [hc, ↓reduceIte]; ring
        · have hne1 : c' ≠ c := fun h ↦ hc (h ▸ hc')
          have hne2 : c' ≠ swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c := fun h ↦ by
            have := congrFun h ⟨k.1 + 1, by omega⟩
            rw [← hswap_mid c] at this; exact hc (this ▸ hc')
          simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_mul,
            ssepBondGenerator_of_ne L _ _ hne1 hne2, mul_zero]
      · simp only [hc', Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc : c ⟨k.1 + 1, by omega⟩
        · have hne1 : c' ≠ c := fun h ↦ hc' (h ▸ hc)
          have hne2 : c' ≠ swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c := fun h ↦ by
            have := congrFun h ⟨k.1 + 1, by omega⟩
            rw [← hswap_mid c] at this; exact hc' (this ▸ hc)
          simp only [hc, ↓reduceIte, ssepBondGenerator_of_ne L _ _ hne1 hne2, mul_zero, zero_mul]
        · simp [hc]
    rw [hterm, hbond _ _]
    simp
  rw [hbulk0, Matrix.sum_mulVec, hhop0, add_zero]

/-- Exact microscopic `α`-SSEP bond current `J_i` across bond `(i, i + 1)` (`i : Fin (L - 1)`).
For interior bonds `0 < i.1` and `i.1 + 2 < L`, all six nearest-neighbor and hop-over terms from
`main.tex` lines 1136–1139 contribute (noting that `main.tex:1138` prints `n_1` as a typo for
`n_i`). -/
noncomputable def alphaSsepBondCurrentMean {L : ℕ} (α : ℝ) (p : (Fin L → Bool) → ℝ)
    (i : Fin (L - 1)) : ℝ :=
  ssepBondCurrentMean p i +
    (if hi0 : 0 < i.1 then
      α * ∑ c : Fin L → Bool,
        (occInd (c ⟨i.1 - 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
            (1 - occInd (c ⟨i.1 + 1, by omega⟩)) -
          occInd (c ⟨i.1 + 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
            (1 - occInd (c ⟨i.1 - 1, by omega⟩))) * p c
    else 0) +
    (if hi2 : i.1 + 2 < L then
      α * ∑ c : Fin L → Bool,
        (occInd (c ⟨i.1, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
            (1 - occInd (c ⟨i.1 + 2, by omega⟩)) -
          occInd (c ⟨i.1 + 2, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
            (1 - occInd (c ⟨i.1, by omega⟩))) * p c
    else 0)

/-- Definitional expansion of `alphaSsepBondCurrentMean`. -/
theorem alphaSsepBondCurrentMean_def {L : ℕ} (α : ℝ) (p : (Fin L → Bool) → ℝ)
    (i : Fin (L - 1)) :
    alphaSsepBondCurrentMean α p i = ssepBondCurrentMean p i +
      (if hi0 : 0 < i.1 then
        α * ∑ c : Fin L → Bool,
          (occInd (c ⟨i.1 - 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
              (1 - occInd (c ⟨i.1 + 1, by omega⟩)) -
            occInd (c ⟨i.1 + 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
              (1 - occInd (c ⟨i.1 - 1, by omega⟩))) * p c
      else 0) +
      (if hi2 : i.1 + 2 < L then
        α * ∑ c : Fin L → Bool,
          (occInd (c ⟨i.1, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
              (1 - occInd (c ⟨i.1 + 2, by omega⟩)) -
            occInd (c ⟨i.1 + 2, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
              (1 - occInd (c ⟨i.1, by omega⟩))) * p c
      else 0) := rfl

private noncomputable def rightMass {L : ℕ} (i : ℕ) (c : Fin L → Bool) : ℝ :=
  ∑ j : Fin L, if i < j.1 then occInd (c j) else 0

private theorem rightMass_swapCoord_of_le {L : ℕ} {i : ℕ} {u v : Fin L}
    (hu : u.1 ≤ i) (hv : v.1 ≤ i) (c : Fin L → Bool) :
    rightMass i (swapCoord u v c) = rightMass i c := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hju : j ≠ u := fun h ↦ by subst h; omega
    have hjv : j ≠ v := fun h ↦ by subst h; omega
    rw [swapCoord_of_ne c hju hjv]
  · rfl

private theorem rightMass_swapCoord_of_gt {L : ℕ} {i : ℕ} {u v : Fin L}
    (hu : i < u.1) (hv : i < v.1) (c : Fin L → Bool) :
    rightMass i (swapCoord u v c) = rightMass i c := by
  simp only [rightMass]
  have hterm : ∀ j : Fin L,
      (if i < j.1 then occInd (swapCoord u v c j) else 0) =
        if i < (Equiv.swap u v j).1 then occInd (c (Equiv.swap u v j)) else 0 := fun j ↦ by
    by_cases hju : j = u
    · subst hju; simp [hu, hv]
    · by_cases hjv : j = v
      · subst hjv; simp [hu, hv]
      · rw [swapCoord_of_ne c hju hjv, Equiv.swap_apply_of_ne_of_ne hju hjv]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  exact Fintype.sum_equiv (Equiv.swap u v)
    (fun j ↦ if i < (Equiv.swap u v j).1 then occInd (c (Equiv.swap u v j)) else 0)
    (fun j ↦ if i < j.1 then occInd (c j) else 0) (fun _ ↦ rfl)

private theorem rightMass_swapCoord_cross {L : ℕ} {i : ℕ} {u v : Fin L}
    (hu : u.1 ≤ i) (hv : i < v.1) (c : Fin L → Bool) :
    rightMass i (swapCoord u v c) - rightMass i c = occInd (c u) - occInd (c v) := by
  have huv : u ≠ v := fun h ↦ by subst h; omega
  simp only [rightMass, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single v]
  · simp [hv]
  · intro j _ hjv
    by_cases hju : j = u
    · have hnu : ¬ i < j.1 := by rw [hju]; omega
      simp [hnu]
    · rw [swapCoord_of_ne c hju hjv, sub_self]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- **Generator derivation of `alphaSsepBondCurrentMean`**: the rate of change of total particle
mass strictly to the right of site `i` under `alphaSsepBulkGenerator L α` equals
`alphaSsepBondCurrentMean α p i`. -/
theorem alphaSsepBondCurrentMean_eq_generator_rightMass {L : ℕ} (α : ℝ)
    (p : (Fin L → Bool) → ℝ) (i : Fin (L - 1)) :
    ∑ c' : Fin L → Bool,
        (∑ j : Fin L, if i.1 < j.1 then occInd (c' j) else 0) *
          (alphaSsepBulkGenerator L α *ᵥ p) c' =
      alphaSsepBondCurrentMean α p i := by
  have hbulk : ∑ c' : Fin L → Bool, rightMass i.1 c' * (ssepBulkGenerator L *ᵥ p) c' =
      ssepBondCurrentMean p i := by
    rw [ssepBulkGenerator_eq_sum, Matrix.sum_mulVec]
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hbond : ∀ k : Fin (L - 1),
        ∑ c' : Fin L → Bool, rightMass i.1 c' *
            (ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ *ᵥ p) c' =
          if k = i then ssepBondCurrentMean p i else 0 := fun k ↦ by
      rw [sum_mul_ssepBond_mulVec]
      by_cases hki : k = i
      · subst hki
        have hdiff : ∀ c : Fin L → Bool,
            rightMass k.1 (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c) - rightMass k.1 c =
              occInd (c ⟨k.1, by omega⟩) * (1 - occInd (c ⟨k.1 + 1, by omega⟩)) -
                occInd (c ⟨k.1 + 1, by omega⟩) * (1 - occInd (c ⟨k.1, by omega⟩)) := fun c ↦ by
          rw [rightMass_swapCoord_cross (by dsimp; omega) (by dsimp; omega) c]; ring
        simp_rw [hdiff]
        rfl
      · simp only [hki, ↓reduceIte]
        have hne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [rightMass_swapCoord_of_le (by dsimp; omega) (by dsimp; omega), sub_self, zero_mul]
        · rw [rightMass_swapCoord_of_gt (by dsimp; omega) (by dsimp; omega), sub_self, zero_mul]
    simp only [hbond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hhop : ∑ c' : Fin L → Bool, rightMass i.1 c' *
        ((∑ k : Fin (L - 2), alphaHopOverGenerator L α
          ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩) *ᵥ p) c' =
      (if hi0 : 0 < i.1 then
        α * ∑ c : Fin L → Bool,
          (occInd (c ⟨i.1 - 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
              (1 - occInd (c ⟨i.1 + 1, by omega⟩)) -
            occInd (c ⟨i.1 + 1, by omega⟩) * occInd (c ⟨i.1, by omega⟩) *
              (1 - occInd (c ⟨i.1 - 1, by omega⟩))) * p c
      else 0) +
      (if hi2 : i.1 + 2 < L then
        α * ∑ c : Fin L → Bool,
          (occInd (c ⟨i.1, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
              (1 - occInd (c ⟨i.1 + 2, by omega⟩)) -
            occInd (c ⟨i.1 + 2, by omega⟩) * occInd (c ⟨i.1 + 1, by omega⟩) *
              (1 - occInd (c ⟨i.1, by omega⟩))) * p c
      else 0) := by
    rw [Matrix.sum_mulVec]
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hkterm : ∀ k : Fin (L - 2),
        ∑ c' : Fin L → Bool, rightMass i.1 c' *
            (alphaHopOverGenerator L α ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
              ⟨k.1 + 2, by omega⟩ *ᵥ p) c' =
          if k.1 + 1 = i.1 then
            α * ∑ c : Fin L → Bool,
              (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                  (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
                occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                  (1 - occInd (c ⟨k.1, by omega⟩))) * p c
          else if k.1 = i.1 then
            α * ∑ c : Fin L → Bool,
              (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                  (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
                occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                  (1 - occInd (c ⟨k.1, by omega⟩))) * p c
          else 0 := fun k ↦ by
      have hmi : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hmj : (⟨k.1 + 1, by omega⟩ : Fin L) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [sum_mul_alphaHopOver_mulVec α hmi hmj]
      split_ifs with h1 h2
      · have heq : ∀ c : Fin L → Bool,
            (if c ⟨k.1 + 1, by omega⟩ then
              α * (rightMass i.1 (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c) -
                rightMass i.1 c)
            else 0) * p c =
            α * ((occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c) := fun c ↦ by
          rw [rightMass_swapCoord_cross (by dsimp; omega) (by dsimp; omega) c]
          cases c ⟨k.1 + 1, by omega⟩ <;> simp; ring
        simp_rw [heq, ← Finset.mul_sum]
      · have heq : ∀ c : Fin L → Bool,
            (if c ⟨k.1 + 1, by omega⟩ then
              α * (rightMass i.1 (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c) -
                rightMass i.1 c)
            else 0) * p c =
            α * ((occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c) := fun c ↦ by
          rw [rightMass_swapCoord_cross (by dsimp; omega) (by dsimp; omega) c]
          cases c ⟨k.1 + 1, by omega⟩ <;> simp; ring
        simp_rw [heq, ← Finset.mul_sum]
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hsame : rightMass i.1 (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ c) =
            rightMass i.1 c := by
          by_cases hle : k.1 + 2 ≤ i.1
          · exact rightMass_swapCoord_of_le (by dsimp; omega) (by dsimp; omega) c
          · exact rightMass_swapCoord_of_gt (by dsimp; omega) (by dsimp; omega) c
        rw [hsame, sub_self, mul_zero, ite_self, zero_mul]
    simp_rw [hkterm]
    have hsplit : ∀ k : Fin (L - 2),
        (if k.1 + 1 = i.1 then
          α * ∑ c : Fin L → Bool,
            (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c
        else if k.1 = i.1 then
          α * ∑ c : Fin L → Bool,
            (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c
        else 0) =
        (if k.1 + 1 = i.1 then
          α * ∑ c : Fin L → Bool,
            (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c
        else 0) +
        (if k.1 = i.1 then
          α * ∑ c : Fin L → Bool,
            (occInd (c ⟨k.1, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1 + 2, by omega⟩)) -
              occInd (c ⟨k.1 + 2, by omega⟩) * occInd (c ⟨k.1 + 1, by omega⟩) *
                (1 - occInd (c ⟨k.1, by omega⟩))) * p c
        else 0) := fun k ↦ by
      by_cases hk1 : k.1 + 1 = i.1
      · simp [hk1, show k.1 ≠ i.1 by omega]
      · simp [hk1]
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
    congr 1
    · by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin (L - 2))]
        · dsimp only
          have h1 : (i.1 - 1 + 1 = i.1) := by omega
          have e2 : (⟨i.1 - 1 + 2, by omega⟩ : Fin L) = ⟨i.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [h1, ↓reduceIte, e2, Finset.mul_sum]
        · intro k _ hk
          have hne : k.1 + 1 ≠ i.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi0, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hne : k.1 + 1 ≠ i.1 := by omega
          simp [hne]
    · by_cases hi2 : i.1 + 2 < L
      · simp only [hi2, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (L - 2))]
        · dsimp only
          simp only [↓reduceIte, Finset.mul_sum]
        · intro k _ hk
          have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi2, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hne : k.1 ≠ i.1 := by omega
          simp [hne]
  rw [alphaSsepBulkGenerator_def, Matrix.add_mulVec]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change (∑ c', rightMass i.1 c' * (ssepBulkGenerator L *ᵥ p) c') +
    (∑ c', rightMass i.1 c' * ((∑ k : Fin (L - 2), alphaHopOverGenerator L α
      ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩) *ᵥ p) c') = _
  rw [hbulk, hhop, alphaSsepBondCurrentMean_def, add_assoc]

/-- **Microscopic continuity equation for `α`-SSEP**: at every interior site `i` (`0 < i.1` and
`i.1 + 1 < L`), `siteOccMean (alphaSsepGenerator ... *ᵥ p) i = J_{i-1} - J_i`. -/
theorem siteOccMean_alphaSsepGenerator_interior {L : ℕ} [NeZero L]
    (α rLIn rLOut rRIn rROut : ℝ) (p : (Fin L → Bool) → ℝ) {i : Fin L}
    (hi0 : 0 < i.1) (hiL : i.1 + 1 < L) :
    siteOccMean (alphaSsepGenerator L α rLIn rLOut rRIn rROut *ᵥ p) i =
      alphaSsepBondCurrentMean α p ⟨i.1 - 1, by omega⟩ -
        alphaSsepBondCurrentMean α p ⟨i.1, by omega⟩ := by
  have hi_ne0 : i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hi_nel : i ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [alphaSsepGenerator_def, Matrix.add_mulVec, Matrix.add_mulVec, siteOccMean_add,
    siteOccMean_add, siteOccMean_ssepLeftGenerator, siteOccMean_ssepRightGenerator]
  simp only [hi_ne0, hi_nel, ↓reduceIte, add_zero]
  rw [← alphaSsepBondCurrentMean_eq_generator_rightMass α p ⟨i.1 - 1, by omega⟩,
    ← alphaSsepBondCurrentMean_eq_generator_rightMass α p ⟨i.1, by omega⟩,
    siteOccMean_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← sub_mul]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have h1 : i.1 - 1 < i.1 := by omega
    simp [h1]
  · intro j _ hji
    have hjne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    have hiff : (i.1 - 1 < j.1) ↔ (i.1 < j.1) := by omega
    by_cases hj : i.1 < j.1
    · simp [hiff.mpr hj, hj]
    · simp [show ¬ i.1 - 1 < j.1 from fun h ↦ hj (hiff.mp h), hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Local gradient observable `φ_k(c) = n_k + α (n_{k-1} n_k + n_k n_{k+1})` (with boundary
terms omitted at `0` and `L - 1`) for the `α`-SSEP. -/
noncomputable def alphaSsepGradObs {L : ℕ} (α : ℝ) (k : Fin L) (c : Fin L → Bool) : ℝ :=
  occInd (c k) + α *
    ((if hk : 0 < k.1 then occInd (c ⟨k.1 - 1, by omega⟩) * occInd (c k) else 0) +
     (if hk : k.1 + 1 < L then occInd (c k) * occInd (c ⟨k.1 + 1, hk⟩) else 0))

/-- Definitional expansion of `alphaSsepGradObs`. -/
theorem alphaSsepGradObs_def {L : ℕ} (α : ℝ) (k : Fin L) (c : Fin L → Bool) :
    alphaSsepGradObs α k c = occInd (c k) + α *
      ((if hk : 0 < k.1 then occInd (c ⟨k.1 - 1, by omega⟩) * occInd (c k) else 0) +
       (if hk : k.1 + 1 < L then occInd (c k) * occInd (c ⟨k.1 + 1, hk⟩) else 0)) := rfl

/-- Interior evaluation of `alphaSsepGradObs` when `0 < k.1` and `k.1 + 1 < L`. -/
theorem alphaSsepGradObs_interior {L : ℕ} (α : ℝ) {k : Fin L} (hk0 : 0 < k.1)
    (hkL : k.1 + 1 < L) (c : Fin L → Bool) :
    alphaSsepGradObs α k c = occInd (c k) + α *
      (occInd (c ⟨k.1 - 1, by omega⟩) * occInd (c k) +
       occInd (c k) * occInd (c ⟨k.1 + 1, hkL⟩)) := by
  rw [alphaSsepGradObs_def]; simp only [hk0, hkL, ↓reduceDIte]

/-- **Gradient identity for `α`-SSEP (`main.tex:1141–1142`)**: for every interior bond
`(i, i + 1)` (`0 < i.1` and `i.1 + 2 < L`), `J_i = ⟨φ_i⟩ - ⟨φ_{i+1}⟩`. -/
theorem alphaSsepBondCurrentMean_eq_grad {L : ℕ} (α : ℝ) (p : (Fin L → Bool) → ℝ)
    {i : Fin (L - 1)} (hi0 : 0 < i.1) (hi2 : i.1 + 2 < L) :
    alphaSsepBondCurrentMean α p i =
      (∑ c : Fin L → Bool, alphaSsepGradObs α ⟨i.1, by omega⟩ c * p c) -
        (∑ c : Fin L → Bool, alphaSsepGradObs α ⟨i.1 + 1, by omega⟩ c * p c) := by
  rw [alphaSsepBondCurrentMean_def]
  simp only [hi0, hi2, ↓reduceDIte]
  rw [ssepBondCurrentMean_eq_sub, siteOccMean_def, siteOccMean_def, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [alphaSsepGradObs_interior α (by dsimp; omega) (by dsimp; omega) c,
    alphaSsepGradObs_interior α (by dsimp; omega) hi2 c]
  have eprev : (⟨i.1 + 1 - 1, by omega⟩ : Fin L) = ⟨i.1, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel i.1 1)
  rw [eprev]
  ring

/-- Equilibrium expectation of `alphaSsepGradObs α k` under product Bernoulli `ssepEqBernoulliProb`
for interior sites `0 < k.1`, `k.1 + 1 < L` equals `ρ + 2 * α * ρ ^ 2`. -/
theorem alphaSsepGradObsMean_ssepEqBernoulliProb {L : ℕ} (α ρ : ℝ) {k : Fin L}
    (hk0 : 0 < k.1) (hkL : k.1 + 1 < L) :
    ∑ c : Fin L → Bool, alphaSsepGradObs α k c * ssepEqBernoulliProb L ρ c =
      ρ + 2 * α * ρ ^ 2 := by
  have hk_prev : (⟨k.1 - 1, by omega⟩ : Fin L) ≠ k := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hk_next : k ≠ (⟨k.1 + 1, hkL⟩ : Fin L) := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h1 : ∑ c : Fin L → Bool, occInd (c k) * ssepEqBernoulliProb L ρ c = ρ :=
    siteOccMean_ssepEqBernoulliProb L ρ k
  have h2 : ∑ c : Fin L → Bool,
      occInd (c ⟨k.1 - 1, by omega⟩) * occInd (c k) * ssepEqBernoulliProb L ρ c = ρ ^ 2 :=
    twoSiteOccMean_ssepEqBernoulliProb_of_ne L ρ hk_prev
  have h3 : ∑ c : Fin L → Bool,
      occInd (c k) * occInd (c ⟨k.1 + 1, hkL⟩) * ssepEqBernoulliProb L ρ c = ρ ^ 2 :=
    twoSiteOccMean_ssepEqBernoulliProb_of_ne L ρ hk_next
  have hterm : ∀ c : Fin L → Bool,
      alphaSsepGradObs α k c * ssepEqBernoulliProb L ρ c =
        occInd (c k) * ssepEqBernoulliProb L ρ c +
          α * (occInd (c ⟨k.1 - 1, by omega⟩) * occInd (c k) * ssepEqBernoulliProb L ρ c +
            occInd (c k) * occInd (c ⟨k.1 + 1, hkL⟩) * ssepEqBernoulliProb L ρ c) := fun c ↦ by
    rw [alphaSsepGradObs_interior α hk0 hkL c]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, h3]
  ring

/-- Diffusivity of the `α`-SSEP: `D(ρ) = 1 + 4 * α * ρ`. -/
noncomputable def alphaSsepDiffusivity (α ρ : ℝ) : ℝ := 1 + 4 * α * ρ

/-- Definitional expansion of `alphaSsepDiffusivity`. -/
theorem alphaSsepDiffusivity_def (α ρ : ℝ) : alphaSsepDiffusivity α ρ = 1 + 4 * α * ρ := rfl

/-- Pointwise evaluation of `alphaSsepDiffusivity`. -/
@[simp, grind =]
theorem alphaSsepDiffusivity_apply (α ρ : ℝ) : alphaSsepDiffusivity α ρ = 1 + 4 * α * ρ := rfl

/-- Derivative of the `α`-SSEP equilibrium gradient potential `ρ ↦ ρ + 2 * α * ρ ^ 2` equals
`alphaSsepDiffusivity α ρ = 1 + 4 * α * ρ`. -/
theorem hasDerivAt_alphaSsepGradObsMean (α ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r + 2 * α * r ^ 2) (alphaSsepDiffusivity α ρ) ρ := by
  have hd : HasDerivAt (fun r : ℝ ↦ r + (2 * α) * r ^ 2)
      (1 + (2 * α) * (2 * ρ ^ 1)) ρ :=
    (hasDerivAt_id ρ).add ((hasDerivAt_pow 2 ρ).const_mul (2 * α))
  refine hd.congr_deriv ?_
  rw [alphaSsepDiffusivity_apply]; ring

/-- `deriv` form of `hasDerivAt_alphaSsepGradObsMean`. -/
theorem deriv_alphaSsepGradObsMean (α ρ : ℝ) :
    deriv (fun r : ℝ ↦ r + 2 * α * r ^ 2) ρ = alphaSsepDiffusivity α ρ :=
  (hasDerivAt_alphaSsepGradObsMean α ρ).deriv

/-- Mobility of the `α`-SSEP: `σ(ρ) = 2 * ρ * (1 - ρ) * (1 + 4 * α * ρ)`. -/
noncomputable def alphaSsepMobility (α ρ : ℝ) : ℝ := 2 * ρ * (1 - ρ) * (1 + 4 * α * ρ)

/-- Definitional expansion of `alphaSsepMobility`. -/
theorem alphaSsepMobility_def (α ρ : ℝ) :
    alphaSsepMobility α ρ = 2 * ρ * (1 - ρ) * (1 + 4 * α * ρ) := rfl

/-- Pointwise evaluation of `alphaSsepMobility`. -/
@[simp, grind =]
theorem alphaSsepMobility_apply (α ρ : ℝ) :
    alphaSsepMobility α ρ = 2 * ρ * (1 - ρ) * (1 + 4 * α * ρ) := rfl

/-- **Einstein relation for `α`-SSEP**: on `(0, 1)`,
`2 * D(ρ) = σ(ρ) * f''(ρ)` with `ssepFreeEnergy` iff `σ(ρ) = alphaSsepMobility α ρ`. -/
theorem alphaSsep_einstein_relation {σ : ℝ → ℝ} {e₀ α ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (heinst : 2 * alphaSsepDiffusivity α ρ = σ ρ * deriv (deriv (ssepFreeEnergy e₀)) ρ) :
    σ ρ = alphaSsepMobility α ρ := by
  rw [ssep_einstein_relation hρ heinst, alphaSsepDiffusivity_apply, alphaSsepMobility_apply]

/-- Conversely, `alphaSsepMobility α` and `alphaSsepDiffusivity α` satisfy the SSEP Einstein
relation on `(0, 1)`. -/
theorem two_mul_alphaSsepDiffusivity_eq_mobility_mul_deriv2 (e₀ α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    2 * alphaSsepDiffusivity α ρ =
      alphaSsepMobility α ρ * deriv (deriv (ssepFreeEnergy e₀)) ρ := by
  rw [alphaSsepDiffusivity_apply, alphaSsepMobility_apply, deriv_deriv_ssepFreeEnergy e₀ hρ]
  have hρ0 : ρ ≠ 0 := hρ.1.ne'; have hρ1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.2.ne'
  field_simp [hρ0, hρ1]

end AlphaSSEP

/-! ### Section 8.2: The KMP Model and Erratum 7 -/

section KMPModel

/-- Two-site uniform energy-sharing update operator for the Kipnis–Marchioro–Presutti (KMP)
model: `∫ z in 0..1, g ((x + y) * z, (x + y) * (1 - z))`. -/
noncomputable def kmpPairKernel (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, g ((x + y) * z, (x + y) * (1 - z))

/-- Definitional expansion of `kmpPairKernel`. -/
theorem kmpPairKernel_def (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    kmpPairKernel g x y = ∫ z in (0 : ℝ)..1, g ((x + y) * z, (x + y) * (1 - z)) := rfl

/-- Expected post-update left-site energy under `kmpPairKernel` equals `(x + y) / 2`. -/
theorem kmpPairKernel_fst (x y : ℝ) : kmpPairKernel Prod.fst x y = (x + y) / 2 := by
  rw [kmpPairKernel_def]
  dsimp only
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num; ring

/-- Expected post-update right-site energy under `kmpPairKernel` equals `(x + y) / 2`. -/
theorem kmpPairKernel_snd (x y : ℝ) : kmpPairKernel Prod.snd x y = (x + y) / 2 := by
  rw [kmpPairKernel_def]
  have heq : (fun z : ℝ ↦ ((x + y) * z, (x + y) * (1 - z)).2) =
      fun z ↦ (x + y) - (x + y) * z := by ext z; dsimp; ring
  have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun w ↦ (x + y) * w - (x + y) * w ^ 2 / 2) ((x + y) - (x + y) * z) z :=
    fun z _ ↦ (((hasDerivAt_id z).const_mul (x + y)).sub
      (((hasDerivAt_pow 2 z).const_mul (x + y)).div_const 2)).congr_deriv (by ring)
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  ring

/-- `kmpPairKernel` conserves total pair energy `x + y`. -/
theorem kmpPairKernel_add (x y : ℝ) : kmpPairKernel (fun p ↦ p.1 + p.2) x y = x + y := by
  rw [kmpPairKernel_def]
  have heq : (fun z : ℝ ↦ (x + y) * z + (x + y) * (1 - z)) = fun _ ↦ x + y := by
    ext z; ring
  rw [heq, intervalIntegral.integral_const]
  norm_num

/-- On a two-site isolated system of fixed total energy `N`, `kmpPairKernel` preserves the
uniform microcanonical integral over `[0, N]`. -/
theorem kmpPairKernel_microcanonical_eq {g : ℝ × ℝ → ℝ} (_hg : Continuous g) (N : ℝ) :
    ∫ r in (0 : ℝ)..N, kmpPairKernel g r (N - r) = ∫ r in (0 : ℝ)..N, g (r, N - r) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hinner : ∀ r : ℝ, kmpPairKernel g r (N - r) =
        ∫ z in (0 : ℝ)..1, g (N * z, N - N * z) := fun r ↦ by
      rw [kmpPairKernel_def]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [show r + (N - r) = N by ring, show N * (1 - z) = N - N * z by ring]
    rw [intervalIntegral.integral_congr fun r _ ↦ hinner r, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ g (u, N - u))
      (a := (0 : ℝ)) (b := 1) hN
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    rw [hsub, mul_inv_cancel_left₀ hN]

/-- Expected rate-`2` KMP bond energy current across bond `(i, i + 1)`:
`2 * (ρ i - kmpPairKernel Prod.fst (ρ i) (ρ (i + 1)))`. -/
noncomputable def kmpBondCurrent (ρ : ℕ → ℝ) (i : ℕ) : ℝ :=
  2 * (ρ i - kmpPairKernel Prod.fst (ρ i) (ρ (i + 1)))

/-- Definitional expansion of `kmpBondCurrent`. -/
theorem kmpBondCurrent_def (ρ : ℕ → ℝ) (i : ℕ) :
    kmpBondCurrent ρ i = 2 * (ρ i - kmpPairKernel Prod.fst (ρ i) (ρ (i + 1))) := rfl

/-- Gradient identity for KMP: `kmpBondCurrent ρ i = ρ i - ρ (i + 1)`. -/
theorem kmpBondCurrent_eq_sub (ρ : ℕ → ℝ) (i : ℕ) :
    kmpBondCurrent ρ i = ρ i - ρ (i + 1) := by
  rw [kmpBondCurrent_def, kmpPairKernel_fst]; ring

/-- Discrete Laplacian evolution and current divergence at interior site `i ≥ 1` for KMP. -/
theorem kmpSiteRate_eq_diff (ρ : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    2 * (kmpPairKernel Prod.snd (ρ (i - 1)) (ρ i) - ρ i) +
        2 * (kmpPairKernel Prod.fst (ρ i) (ρ (i + 1)) - ρ i) =
      kmpBondCurrent ρ (i - 1) - kmpBondCurrent ρ i := by
  rw [kmpPairKernel_snd, kmpPairKernel_fst, kmpBondCurrent_eq_sub, kmpBondCurrent_eq_sub,
    show i - 1 + 1 = i by omega]
  ring

/-- Inductive microcanonical KMP partition integral `Z_L(N)` for `L` sites and total energy `N`:
`Z_1(N) = 1` and `Z_{L+1}(N) = ∫ r in 0..N, Z_L(N - r)`. -/
noncomputable def kmpPartition : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | L + 2, N => ∫ r in (0 : ℝ)..N, kmpPartition (L + 1) (N - r)

/-- Base value `kmpPartition 0 N = 0`. -/
@[simp, grind =]
theorem kmpPartition_zero (N : ℝ) : kmpPartition 0 N = 0 := rfl

/-- Base value `kmpPartition 1 N = 1`. -/
@[simp, grind =]
theorem kmpPartition_one (N : ℝ) : kmpPartition 1 N = 1 := rfl

/-- Inductive recurrence `kmpPartition (L + 1) N = ∫ r in 0..N, kmpPartition L (N - r)` for `1 ≤ L`.
-/
theorem kmpPartition_succ {L : ℕ} (hL : 1 ≤ L) (N : ℝ) :
    kmpPartition (L + 1) N = ∫ r in (0 : ℝ)..N, kmpPartition L (N - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rfl

/-- **Closed form of the KMP partition function**: `kmpPartition L N = N ^ (L - 1) / (L - 1)!`
for all `1 ≤ L` and `0 ≤ N`. -/
theorem kmpPartition_eq {L : ℕ} (hL : 1 ≤ L) {N : ℝ} (hN : 0 ≤ N) :
    kmpPartition L N = N ^ (L - 1) / ((L - 1)! : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  clear hL
  rw [Nat.add_sub_cancel]
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    rw [kmpPartition_succ (by omega : 1 ≤ k + 1)]
    have hcongr : ∫ r in (0 : ℝ)..N, kmpPartition (k + 1) (N - r) =
        ∫ r in (0 : ℝ)..N, (N - r) ^ k / (k ! : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hN] at hr
      exact ih (sub_nonneg.mpr hr.2)
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k / (k ! : ℝ))
      (a := (0 : ℝ)) (b := N) N
    rw [sub_self, sub_zero] at hsub
    rw [hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private theorem tendsto_log_div_natCast_atTop :
    Tendsto (fun L : ℕ ↦ Real.log (L : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private theorem tendsto_inv_mul_log_factorial_sub_log :
    Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) * Real.log (L ! : ℝ) - Real.log (L : ℝ))
      atTop (𝓝 (-1)) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Tendsto (fun L : ℕ ↦ Real.log (Stirling.stirlingSeq L) / (L : ℝ))
      atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log hsqrt).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
    exact hlog.div_atTop tendsto_natCast_atTop_atTop
  have hlog2 : Tendsto (fun L : ℕ ↦ Real.log (2 * (L : ℝ)) / (2 * (L : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℕ ↦ (Real.log 2 / 2) * (L : ℝ)⁻¹ +
        (1 / 2) * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
      have ha := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (Real.log 2 / 2)
      have hb := tendsto_log_div_natCast_atTop.const_mul (1 / 2 : ℝ)
      simpa using ha.add hb
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul two_ne_zero hLpos.ne']
    ring
  have hsum := (hst.add hlog2).sub_const (1 : ℝ)
  rw [add_zero, zero_sub] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf := Stirling.log_stirlingSeq_formula L
  rw [Real.log_div hLpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hf
  rw [hf]
  field_simp [hLpos.ne']
  ring

/-- **Stirling free-energy limit for KMP**: for every `ρ > 0`,
`(1 / L) * log (kmpPartition L (L * ρ)) → log ρ + 1` as `L → ∞`. -/
theorem tendsto_inv_mul_log_kmpPartition {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) * Real.log (kmpPartition L ((L : ℝ) * ρ)))
      atTop (𝓝 (Real.log ρ + 1)) := by
  have hlim : Tendsto (fun L : ℕ ↦ Real.log ρ - Real.log ρ / (L : ℝ) -
      ((1 / (L : ℝ)) * Real.log (L ! : ℝ) - Real.log (L : ℝ))) atTop (𝓝 (Real.log ρ + 1)) := by
    have hdiv : Tendsto (fun L : ℕ ↦ Real.log ρ / (L : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log ρ)
    have h := ((tendsto_const_nhds (x := Real.log ρ)).sub hdiv).sub
      tendsto_inv_mul_log_factorial_sub_log
    simpa [sub_neg_eq_add] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart : kmpPartition L ((L : ℝ) * ρ) =
      ((L : ℝ) ^ L * ρ ^ L) / (ρ * (L ! : ℝ)) := by
    rw [kmpPartition_eq hL (mul_nonneg hLpos.le hρ.le)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ', pow_succ', mul_pow]
    field_simp [hLpos.ne', hρ.ne', (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
  rw [hpart, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hρ.ne' (Nat.cast_pos.mpr (Nat.factorial_pos L)).ne',
    Real.log_pow, Real.log_pow]
  field_simp [hLpos.ne']
  ring

/-- KMP diffusivity `D(ρ) = 1`. -/
noncomputable def kmpDiffusivity (_ρ : ℝ) : ℝ := 1

/-- Definitional expansion of `kmpDiffusivity`. -/
theorem kmpDiffusivity_def (ρ : ℝ) : kmpDiffusivity ρ = 1 := rfl

/-- Pointwise evaluation of `kmpDiffusivity`. -/
@[simp, grind =]
theorem kmpDiffusivity_apply (ρ : ℝ) : kmpDiffusivity ρ = 1 := rfl

/-- KMP mobility `σ(ρ) = 2 * ρ ^ 2`. -/
noncomputable def kmpMobility (ρ : ℝ) : ℝ := 2 * ρ ^ 2

/-- Definitional expansion of `kmpMobility`. -/
theorem kmpMobility_def (ρ : ℝ) : kmpMobility ρ = 2 * ρ ^ 2 := rfl

/-- Pointwise evaluation of `kmpMobility`. -/
@[simp, grind =]
theorem kmpMobility_apply (ρ : ℝ) : kmpMobility ρ = 2 * ρ ^ 2 := rfl

/-- True per-site KMP equilibrium free energy `f(ρ) = -1 - log ρ` under the convention
`-f(ρ) = lim_{L → ∞} (1 / L) log Z_L(L ρ)` (`main.tex` lines 1571 and 2009). -/
noncomputable def kmpFreeEnergy (ρ : ℝ) : ℝ := -1 - Real.log ρ

/-- Definitional expansion of `kmpFreeEnergy`. -/
theorem kmpFreeEnergy_def (ρ : ℝ) : kmpFreeEnergy ρ = -1 - Real.log ρ := rfl

/-- Pointwise evaluation of `kmpFreeEnergy`. -/
@[simp, grind =]
theorem kmpFreeEnergy_apply (ρ : ℝ) : kmpFreeEnergy ρ = -1 - Real.log ρ := rfl

/-- Printed KMP free-energy formula `f_printed(ρ) = 1 - log ρ` (`main.tex` line 1160). -/
noncomputable def kmpFreeEnergyPrinted (ρ : ℝ) : ℝ := 1 - Real.log ρ

/-- Definitional expansion of `kmpFreeEnergyPrinted`. -/
theorem kmpFreeEnergyPrinted_def (ρ : ℝ) : kmpFreeEnergyPrinted ρ = 1 - Real.log ρ := rfl

/-- Pointwise evaluation of `kmpFreeEnergyPrinted`. -/
@[simp, grind =]
theorem kmpFreeEnergyPrinted_apply (ρ : ℝ) : kmpFreeEnergyPrinted ρ = 1 - Real.log ρ := rfl

/-- Under `-f(ρ) = lim_{L → ∞} (1 / L) log Z_L(L ρ)`, the KMP thermodynamic limit equals
`kmpFreeEnergy ρ = -1 - log ρ`. -/
theorem tendsto_neg_inv_mul_log_kmpPartition {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun L : ℕ ↦ -((1 / (L : ℝ)) * Real.log (kmpPartition L ((L : ℝ) * ρ))))
      atTop (𝓝 (kmpFreeEnergy ρ)) := by
  rw [kmpFreeEnergy_apply, show -1 - Real.log ρ = -(Real.log ρ + 1) by ring]
  exact (tendsto_inv_mul_log_kmpPartition hρ).neg

/-- First derivative of `kmpFreeEnergy` for `ρ ≠ 0`: `f'(ρ) = -ρ⁻¹`. -/
theorem hasDerivAt_kmpFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt kmpFreeEnergy (-ρ⁻¹) ρ := by
  have hd : HasDerivAt (fun x : ℝ ↦ -1 - Real.log x) (0 - ρ⁻¹) ρ :=
    (hasDerivAt_const ρ (-1 : ℝ)).sub (Real.hasDerivAt_log hρ)
  have heq : kmpFreeEnergy = fun x : ℝ ↦ -1 - Real.log x := funext kmpFreeEnergy_def
  rw [heq]
  simpa using hd

/-- `deriv` form of `hasDerivAt_kmpFreeEnergy`. -/
theorem deriv_kmpFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) : deriv kmpFreeEnergy ρ = -ρ⁻¹ :=
  (hasDerivAt_kmpFreeEnergy hρ).deriv

/-- Second derivative of `kmpFreeEnergy` for `ρ ≠ 0`: `f''(ρ) = 1 / ρ ^ 2`. -/
theorem hasDerivAt_deriv_kmpFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (deriv kmpFreeEnergy) (1 / ρ ^ 2) ρ := by
  have heq : deriv kmpFreeEnergy =ᶠ[𝓝 ρ] fun x : ℝ ↦ -x⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with x hx; exact deriv_kmpFreeEnergy hx
  have hd : HasDerivAt (fun x : ℝ ↦ -x⁻¹) (-(-(ρ ^ 2)⁻¹)) ρ := (hasDerivAt_inv hρ).neg
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [neg_neg, one_div]

/-- `deriv` form of `hasDerivAt_deriv_kmpFreeEnergy`: `f''(ρ) = 1 / ρ ^ 2`. -/
theorem deriv_deriv_kmpFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv kmpFreeEnergy) ρ = 1 / ρ ^ 2 :=
  (hasDerivAt_deriv_kmpFreeEnergy hρ).deriv

/-- **KMP Einstein relation**: `2 * kmpDiffusivity ρ = kmpMobility ρ * f''(ρ)`
for `ρ ≠ 0`, yielding `σ(ρ) = 2 * ρ ^ 2`. -/
theorem kmp_einstein_relation {ρ : ℝ} (hρ : ρ ≠ 0) :
    2 * kmpDiffusivity ρ = kmpMobility ρ * deriv (deriv kmpFreeEnergy) ρ := by
  rw [kmpDiffusivity_apply, kmpMobility_apply, deriv_deriv_kmpFreeEnergy hρ]
  field_simp [hρ]

/-- **Erratum 7 (`main.tex:1160`)**: at `ρ = 1`, `kmpFreeEnergyPrinted 1 = 1` differs in sign
from `kmpFreeEnergy 1 = -1`. -/
theorem kmpFreeEnergyPrinted_one_ne :
    kmpFreeEnergyPrinted 1 = 1 ∧ kmpFreeEnergy 1 = -1 ∧
      kmpFreeEnergyPrinted 1 ≠ kmpFreeEnergy 1 := by
  refine ⟨by simp, by simp, ?_⟩
  simp; norm_num

/-- **Erratum 7 (universal refutation for all `ρ > 0`)**: under `-f(ρ) = lim (1/L) log Z_L(L ρ)`,
`kmpFreeEnergyPrinted ρ` is never equal to the KMP free-energy limit. -/
theorem kmpFreeEnergyPrinted_ne_neg_lim {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Tendsto (fun L : ℕ ↦ -((1 / (L : ℝ)) * Real.log (kmpPartition L ((L : ℝ) * ρ))))
      atTop (𝓝 (kmpFreeEnergyPrinted ρ)) := by
  intro hpr
  have heq := tendsto_nhds_unique hpr (tendsto_neg_inv_mul_log_kmpPartition hρ)
  rw [kmpFreeEnergyPrinted_apply, kmpFreeEnergy_apply] at heq
  linarith

end KMPModel


end Papers.arxiv_2505_15618
