module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14649.AppendixBounds
public import Papers.arxiv_2505_14649.EnergyDefs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact

/-!
# Existence of Multilayer Skyrmion Energy Minimizers

Formalization of the reduced energy landscape analysis and existence of interior minimizers for
an `N`-layer skyrmion stack at fixed lateral positions from N. J. Dubicki, V. V. Slastikov,
A. Bernand-Mantel, and C. B. Muratov, *Skyrmion stacking in stray field-coupled ultrathin
ferromagnetic multilayers* (`arXiv:2505.14649`).

Starting from uniform bounds and joint continuity of the pairwise stray-field interaction and the
reduced energy `energyFN` on `[0, ∞)^N × ℝ^N`, we minimize over rotation angles, establish a
uniform lower bound and compact-box minimizer on `[0, L0⁻¹]^N × [-π, π]^N`, exclude skyrmion
collapse (`ρ_j = 0`) by inserting a small Bloch skyrmion (`θ_j = π / 2`), and exclude skyrmion
bursting (`ρ_j = L0⁻¹`) for sufficiently small dipolar and DMI couplings when `L0 > L0Bar`. All
results are proved under standard Lean axioms.

## Main declarations

* `abs_pairInteraction_le`, `continuousOn_pairInteraction`, `continuousOn_energyFN`,
  `continuous_energyFN_angle`: uniform pairwise interaction bound and continuity of
  `pairInteraction` and `energyFN`.
* `exists_angle_minimizer`, `energyFNReduced`, `energyFNReduced_def`, `energyFNReduced_le`,
  `exists_eq_energyFNReduced`: minimization over rotation angles and reduced radial energy.
* `energyFN_lower_bound`, `exists_compact_minimizer`: uniform lower bound and existence of a
  minimizer on the compact box `[0, L0⁻¹]^N × [-π, π]^N`.
* `compact_minimizer_pos`, `selfAnisotropyTerm_inv_gt`, `compact_minimizer_lt_inv`: exclusion of
  skyrmion collapse and skyrmion bursting at the boundary.
* `theorem_FN_minimizer`, `theorem_FN_minimizer_nonvacuous`: existence of interior minimizers on
  the admissible domain and an explicit two-layer witness.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{t:FN}`: `theorem_FN_minimizer`, `theorem_FN_minimizer_nonvacuous`.
  - `\label{energy0222}`: `exists_angle_minimizer`, `energyFNReduced`.
  - `\label{energy02221}`: `energyFN_lower_bound`, `exists_compact_minimizer`.
  - `\label{s:landscape}` (Steps 3--4): `compact_minimizer_pos`, `compact_minimizer_lt_inv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2505_14649

/-! ### Uniform bound and continuity of `pairInteraction` and `energyFN` -/

/-- Uniform upper bound on the pairwise stray-field interaction energy for nonnegative radii. -/
theorem abs_pairInteraction_le (dbar : ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    |pairInteraction dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂| ≤
      |dbar| * (Real.pi ^ 3 + 8 * Real.pi) * Real.sqrt (ρ₁ * ρ₂) := by
  rcases hρ₁.eq_or_lt with rfl | hρ₁_pos
  · simp [pairInteraction_zero_left]
  rcases hρ₂.eq_or_lt with rfl | hρ₂_pos
  · simp [pairInteraction_zero_right]
  set α : ℝ := Real.sqrt (ρ₂ / ρ₁)
  set lam : ℝ := ‖r₁ - r₂‖ / Real.sqrt (ρ₁ * ρ₂)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hρ₂_pos hρ₁_pos)
  have hα_inv : Real.sqrt (ρ₁ / ρ₂) = α⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  have hvv : |Fvv α lam| ≤ 1 := abs_Fvv_le_one hα_pos lam
  have hss : |Fss α lam| ≤ 1 := abs_Fss_le_one hα_pos lam
  have hvs : |Fvs α lam| + |Fvs α⁻¹ lam| ≤ 2 :=
    (abs_Fvs_add_inv_le_two_and_eq_iff hα_pos (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).1
  have hc₁ := Real.abs_cos_le_one θ₁
  have hc₂ := Real.abs_cos_le_one θ₂
  have ht1 : |3 * Real.cos θ₁ * Real.cos θ₂ * Fvv α lam - Fss α lam| ≤ 4 := by
    have hm : |3 * Real.cos θ₁ * Real.cos θ₂ * Fvv α lam| ≤ 3 := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h12 : |Real.cos θ₁| * |Real.cos θ₂| ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ₁)]
      nlinarith [abs_nonneg (Fvv α lam), mul_nonneg (abs_nonneg (Real.cos θ₁))
        (abs_nonneg (Real.cos θ₂))]
    exact (abs_sub _ _).trans (by linarith)
  have ht2 : |Real.cos θ₁ * Fvs α lam - Real.cos θ₂ * Fvs α⁻¹ lam| ≤ 2 := by
    have h1 : |Real.cos θ₁ * Fvs α lam| ≤ |Fvs α lam| := by
      rw [abs_mul]; nlinarith [abs_nonneg (Fvs α lam)]
    have h2 : |Real.cos θ₂ * Fvs α⁻¹ lam| ≤ |Fvs α⁻¹ lam| := by
      rw [abs_mul]; nlinarith [abs_nonneg (Fvs α⁻¹ lam)]
    exact (abs_sub _ _).trans (by linarith)
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sqrt (ρ₁ * ρ₂) := Real.sqrt_nonneg _
  rw [pairInteraction_def, hα_inv]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 3 / 4),
    abs_of_nonneg hs, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpi]
  have hb1 : |dbar| * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) *
      |3 * Real.cos θ₁ * Real.cos θ₂ * Fvv α lam - Fss α lam| ≤
      |dbar| * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) * 4 := by gcongr
  have hb2 : 4 * Real.pi * |dbar| * Real.sqrt (ρ₁ * ρ₂) *
      |Real.cos θ₁ * Fvs α lam - Real.cos θ₂ * Fvs α⁻¹ lam| ≤
      4 * Real.pi * |dbar| * Real.sqrt (ρ₁ * ρ₂) * 2 := by gcongr
  linarith

/-- Joint continuity of `pairInteraction` on `[0, ∞) × [0, ∞) × ℝ × ℝ`. -/
theorem continuousOn_pairInteraction (dbar : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ pairInteraction dbar p.1 p.2.1 p.2.2.1 p.2.2.2 r₁ r₂)
      (Set.Ici 0 ×ˢ Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ
  intro p₀ hp₀
  by_cases hpos : 0 < p₀.1 ∧ 0 < p₀.2.1
  · rcases hpos with ⟨h1, h2⟩
    have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1) p₀ := continuousAt_fst
    have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) p₀ :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hcos₁ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Real.cos p.2.2.1) p₀ :=
      Real.continuous_cos.continuousAt.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
    have hcos₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Real.cos p.2.2.2) p₀ :=
      Real.continuous_cos.continuousAt.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
    have hsqrt : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Real.sqrt (p.1 * p.2.1)) p₀ :=
      Real.continuous_sqrt.continuousAt.comp (hc1.mul hc2)
    have hlam : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ ‖r₁ - r₂‖ / Real.sqrt (p.1 * p.2.1)) p₀ :=
      continuousAt_const.div hsqrt (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
    let f₁ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ :=
      fun p ↦ (Real.sqrt (p.2.1 / p.1), ‖r₁ - r₂‖ / Real.sqrt (p.1 * p.2.1))
    let f₂ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ :=
      fun p ↦ (Real.sqrt (p.1 / p.2.1), ‖r₁ - r₂‖ / Real.sqrt (p.1 * p.2.1))
    have hf₁ : ContinuousAt f₁ p₀ :=
      (Real.continuous_sqrt.continuousAt.comp (hc2.div hc1 h1.ne')).prodMk hlam
    have hf₂ : ContinuousAt f₂ p₀ :=
      (Real.continuous_sqrt.continuousAt.comp (hc1.div hc2 h2.ne')).prodMk hlam
    have ho₁ : Set.Ioi (0 : ℝ) ×ˢ Set.univ ∈ 𝓝 (f₁ p₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Real.sqrt_pos.mpr (div_pos h2 h1), trivial⟩
    have ho₂ : Set.Ioi (0 : ℝ) ×ˢ Set.univ ∈ 𝓝 (f₂ p₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Real.sqrt_pos.mpr (div_pos h1 h2), trivial⟩
    have hFvv := ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Fvv q.1 q.2) (f := f₁)
      (continuousOn_Fvv.continuousAt ho₁) hf₁
    have hFss := ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Fss q.1 q.2) (f := f₁)
      (continuousOn_Fss.continuousAt ho₁) hf₁
    have hFvs₁ := ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Fvs q.1 q.2) (f := f₁)
      (continuousOn_Fvs.continuousAt ho₁) hf₁
    have hFvs₂ := ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Fvs q.1 q.2) (f := f₂)
      (continuousOn_Fvs.continuousAt ho₂) hf₂
    have hfull := (((continuousAt_const (y := dbar * (Real.pi ^ 3 / 4))).mul hsqrt).mul
      ((((continuousAt_const (y := (3 : ℝ))).mul hcos₁).mul hcos₂).mul hFvv |>.sub hFss)).sub
      (((continuousAt_const (y := 4 * Real.pi * dbar)).mul hsqrt).mul
        ((hcos₁.mul hFvs₁).sub (hcos₂.mul hFvs₂)))
    exact (hfull.congr (Filter.Eventually.of_forall fun p ↦
      (pairInteraction_def dbar p.1 p.2.1 p.2.2.1 p.2.2.2 r₁ r₂).symm)).continuousWithinAt
  · have hzero_or : p₀.1 = 0 ∨ p₀.2.1 = 0 := by
      rcases hp₀.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hp₀.2.1.eq_or_lt with h2 | h2
        · exact Or.inr h2.symm
        · exact absurd ⟨h1, h2⟩ hpos
    have hzero : pairInteraction dbar p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 r₁ r₂ = 0 := by
      rcases hzero_or with h1 | h2
      · rw [h1, pairInteraction_zero_left]
      · rw [h2, pairInteraction_zero_right]
    have hval : |dbar| * (Real.pi ^ 3 + 8 * Real.pi) * Real.sqrt (p₀.1 * p₀.2.1) = 0 := by
      rcases hzero_or with h | h <;> simp [h]
    rw [ContinuousWithinAt, hzero]
    have hcont : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦
        |dbar| * (Real.pi ^ 3 + 8 * Real.pi) * Real.sqrt (p.1 * p.2.1) :=
      continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_fst.mul (continuous_fst.comp continuous_snd)))
    have hlim : Tendsto
        (fun p : ℝ × ℝ × ℝ × ℝ ↦
          |dbar| * (Real.pi ^ 3 + 8 * Real.pi) * Real.sqrt (p.1 * p.2.1))
        (𝓝[S] p₀) (𝓝 0) := by
      have ht := (hcont.continuousWithinAt (x := p₀) (s := S)).tendsto
      rwa [hval] at ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [Real.norm_eq_abs]
    exact abs_pairInteraction_le dbar hp.1 hp.2.1 p.2.2.1 p.2.2.2 r₁ r₂

/-- Continuity of `energyFN` on `[0, ∞)^N × ℝ^N` for fixed lateral skyrmion positions. -/
theorem continuousOn_energyFN (N : ℕ) (kbar dbar : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ energyFN N kbar dbar p.1 p.2 r)
      {p : (Fin N → ℝ) × (Fin N → ℝ) | ∀ n, 0 ≤ p.1 n} := by
  let D : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | ∀ n, 0 ≤ p.1 n}
  have h1 : ContinuousOn
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        ∑ n : Fin N,
          (selfAnisotropyTerm (p.1 n) - 8 * Real.pi * kbar * p.1 n * Real.cos (p.2 n) +
            dbar * (Real.pi ^ 3 / 8) * p.1 n * (3 * Real.cos (p.2 n) ^ 2 - 1))) D := by
    refine continuousOn_finsetSum Finset.univ fun n _ ↦ ?_
    have hρn : Continuous fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ p.1 n :=
      (continuous_apply n).comp continuous_fst
    have hθn : Continuous fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Real.cos (p.2 n) :=
      Real.continuous_cos.comp ((continuous_apply n).comp continuous_snd)
    exact (((continuous_selfAnisotropyTerm.comp hρn).sub
      ((continuous_const.mul hρn).mul hθn)).add
      ((continuous_const.mul hρn).mul
        ((continuous_const.mul (hθn.pow 2)).sub continuous_const))).continuousOn
  have h2 : ContinuousOn
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
          pairInteraction dbar (p.1 n) (p.1 k) (p.2 n) (p.2 k) (r n) (r k)) D := by
    refine continuousOn_finsetSum Finset.univ fun n _ ↦
      continuousOn_finsetSum _ fun k _ ↦ ?_
    have hmap : Continuous fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (p.1 n, p.1 k, p.2 n, p.2 k) :=
      ((continuous_apply n).comp continuous_fst).prodMk
        (((continuous_apply k).comp continuous_fst).prodMk
          (((continuous_apply n).comp continuous_snd).prodMk
            ((continuous_apply k).comp continuous_snd)))
    exact (continuousOn_pairInteraction dbar (r n) (r k)).comp hmap.continuousOn
      fun p hp ↦ ⟨hp n, hp k, trivial, trivial⟩
  exact (h1.add h2).congr fun p _ ↦ energyFN_def N kbar dbar p.1 p.2 r

/-- Continuity of `energyFN` in the rotation angles for any fixed radii and positions. -/
theorem continuous_energyFN_angle (N : ℕ) (kbar dbar : ℝ) (ρ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : Fin N → ℝ ↦ energyFN N kbar dbar ρ θ r) := by
  have h1 : Continuous fun θ : Fin N → ℝ ↦
      ∑ n : Fin N,
        (selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
          dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1)) := by
    refine continuous_finsetSum Finset.univ fun n _ ↦ ?_
    have hc : Continuous fun θ : Fin N → ℝ ↦ Real.cos (θ n) :=
      Real.continuous_cos.comp (continuous_apply n)
    exact (continuous_const.sub (continuous_const.mul hc)).add
      (continuous_const.mul ((continuous_const.mul (hc.pow 2)).sub continuous_const))
  have h2 : Continuous fun θ : Fin N → ℝ ↦
      ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
        pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k) := by
    refine continuous_finsetSum Finset.univ fun n _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    have hcn : Continuous fun θ : Fin N → ℝ ↦ Real.cos (θ n) :=
      Real.continuous_cos.comp (continuous_apply n)
    have hck : Continuous fun θ : Fin N → ℝ ↦ Real.cos (θ k) :=
      Real.continuous_cos.comp (continuous_apply k)
    refine Continuous.congr ?_ fun θ ↦
      (pairInteraction_def dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k)).symm
    exact (continuous_const.mul
      ((((continuous_const.mul hcn).mul hck).mul continuous_const).sub continuous_const)).sub
      (continuous_const.mul ((hcn.mul continuous_const).sub (hck.mul continuous_const)))
  exact (h1.add h2).congr fun θ ↦ (energyFN_def N kbar dbar ρ θ r).symm

/-! ### Angle minimization and reduced radial energy -/

/-- Existence of a global angle minimizer in `[-π, π)^N` for any fixed radii and positions. -/
theorem exists_angle_minimizer (N : ℕ) (kbar dbar : ℝ) (ρ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : Fin N → ℝ, (∀ n, θ n ∈ Set.Ico (-Real.pi) Real.pi) ∧
      ∀ θ' : Fin N → ℝ, energyFN N kbar dbar ρ θ r ≤ energyFN N kbar dbar ρ θ' r := by
  let K : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_nonempty : K.Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  obtain ⟨θ₀, _, hmin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty (continuous_energyFN_angle N kbar dbar ρ r).continuousOn
  obtain ⟨θ, hθ_mem, _, hθ_eq⟩ := energyFN_angle_mod_two_pi N kbar dbar ρ θ₀ r
  refine ⟨θ, hθ_mem, fun θ' ↦ ?_⟩
  obtain ⟨θ'', hθ''_mem, _, hθ''_eq⟩ := energyFN_angle_mod_two_pi N kbar dbar ρ θ' r
  rw [hθ_eq, ← hθ''_eq]
  exact hmin (a := θ'') fun n _ ↦ ⟨(hθ''_mem n).1, (hθ''_mem n).2.le⟩

/-- Reduced `N`-skyrmion stack energy obtained by minimizing `energyFN` over all rotation
angles. -/
def energyFNReduced (N : ℕ) (kbar dbar : ℝ) (ρ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf ((fun θ ↦ energyFN N kbar dbar ρ θ r) '' Set.univ)

/-- Definitional unfolding of `energyFNReduced`. -/
theorem energyFNReduced_def (N : ℕ) (kbar dbar : ℝ) (ρ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    energyFNReduced N kbar dbar ρ r =
      sInf ((fun θ ↦ energyFN N kbar dbar ρ θ r) '' Set.univ) := by rfl

/-- The angle-minimized reduced energy is a lower bound for `energyFN` at every angle
configuration. -/
theorem energyFNReduced_le (N : ℕ) (kbar dbar : ℝ) (ρ θ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    energyFNReduced N kbar dbar ρ r ≤ energyFN N kbar dbar ρ θ r := by
  obtain ⟨θ₀, _, hmin⟩ := exists_angle_minimizer N kbar dbar ρ r
  rw [energyFNReduced_def]
  refine csInf_le ⟨energyFN N kbar dbar ρ θ₀ r, ?_⟩ ⟨θ, trivial, rfl⟩
  rintro _ ⟨θ', _, rfl⟩
  exact hmin θ'

/-- Attainment of `energyFNReduced` by an angle configuration in `[-π, π)^N`. -/
theorem exists_eq_energyFNReduced (N : ℕ) (kbar dbar : ℝ) (ρ : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : Fin N → ℝ, (∀ n, θ n ∈ Set.Ico (-Real.pi) Real.pi) ∧
      energyFN N kbar dbar ρ θ r = energyFNReduced N kbar dbar ρ r := by
  obtain ⟨θ, hθ_mem, hmin⟩ := exists_angle_minimizer N kbar dbar ρ r
  refine ⟨θ, hθ_mem, le_antisymm ?_ (energyFNReduced_le N kbar dbar ρ θ r)⟩
  rw [energyFNReduced_def]
  refine le_csInf ⟨energyFN N kbar dbar ρ 0 r, 0, trivial, rfl⟩ ?_
  rintro _ ⟨θ', _, rfl⟩
  exact hmin θ'

/-! ### Uniform lower bound and compact box minimizer -/

private lemma card_filter_lt_add_gt_le {N : ℕ} (n : Fin N) :
    ((Finset.univ.filter (fun k : Fin N ↦ n < k)).card : ℝ) +
      ((Finset.univ.filter (fun k : Fin N ↦ k < n)).card : ℝ) ≤ (N : ℝ) := by
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N ↦ n < k))
      (Finset.univ.filter (fun k : Fin N ↦ k < n)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hcard : (Finset.univ.filter (fun k : Fin N ↦ n < k)).card +
      (Finset.univ.filter (fun k : Fin N ↦ k < n)).card ≤ N := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  exact_mod_cast hcard

private lemma two_mul_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma sum_lt_add_le_card_mul_sum {N : ℕ} {f : Fin N → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k), (f n + f k) ≤
      ∑ n : Fin N, (N : ℝ) * f n := by
  have hsplit :
      (∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k), (f n + f k)) =
      (∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k), f n) +
      (∑ k : Fin N, ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n < k), f k) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  nlinarith [card_filter_lt_add_gt_le n, hf n]

/-- Uniform lower bound on `energyFN` for nonnegative dipolar coupling and nonnegative radii. -/
theorem energyFN_lower_bound {N : ℕ} {kbar dbar : ℝ} {ρ θ : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hdbar : 0 ≤ dbar) (hρ : ∀ n, 0 ≤ ρ n) :
    ∑ n : Fin N,
        (selfAnisotropyTerm (ρ n) -
          (8 * Real.pi * |kbar| +
            dbar * (Real.pi ^ 3 / 8 + (N : ℝ) * (Real.pi ^ 3 / 2 + 4 * Real.pi))) * ρ n) ≤
      energyFN N kbar dbar ρ θ r := by
  rw [energyFN_def]
  have hpi := Real.pi_pos
  have hsingle :
      ∑ n : Fin N,
          (selfAnisotropyTerm (ρ n) - 8 * Real.pi * |kbar| * ρ n -
            dbar * (Real.pi ^ 3 / 8) * ρ n) ≤
        ∑ n : Fin N,
          (selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
            dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hρn := hρ n
    have hk : kbar * Real.cos (θ n) ≤ |kbar| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one (θ n), abs_nonneg kbar]
    have h1 : 8 * Real.pi * kbar * ρ n * Real.cos (θ n) ≤ 8 * Real.pi * |kbar| * ρ n := by
      have := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 8 * Real.pi * ρ n)
      linarith
    have h2 : -dbar * (Real.pi ^ 3 / 8) * ρ n ≤
        dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1) := by
      have : 0 ≤ dbar * (Real.pi ^ 3 / 8) * ρ n := by positivity
      nlinarith [sq_nonneg (Real.cos (θ n))]
    linarith
  have hpair :
      -(dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi)) * ∑ n : Fin N, (N : ℝ) * ρ n ≤
        ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
          pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k) := by
    have hstep1 :
        ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
            (-(dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi)) * (ρ n + ρ k)) ≤
          ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k),
            pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k) := by
      refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have habs := abs_pairInteraction_le dbar (hρ n) (hρ k) (θ n) (θ k) (r n) (r k)
      rw [abs_of_nonneg hdbar] at habs
      have hcoef : 0 ≤ dbar * (Real.pi ^ 3 + 8 * Real.pi) := by positivity
      nlinarith [neg_le_of_abs_le habs, two_mul_sqrt_mul_le (hρ n) (hρ k)]
    have hsum := sum_lt_add_le_card_mul_sum hρ
    have hstep2 :
        -(dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi)) * ∑ n : Fin N, (N : ℝ) * ρ n ≤
          -(dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi)) *
            ∑ n : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n < k), (ρ n + ρ k) := by
      have : 0 ≤ dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi) := by positivity
      nlinarith
    exact hstep2.trans (by simpa only [Finset.mul_sum] using hstep1)
  have hlhs :
      ∑ n : Fin N,
          (selfAnisotropyTerm (ρ n) -
            (8 * Real.pi * |kbar| +
              dbar * (Real.pi ^ 3 / 8 + (N : ℝ) * (Real.pi ^ 3 / 2 + 4 * Real.pi))) * ρ n) =
        (∑ n : Fin N,
            (selfAnisotropyTerm (ρ n) - 8 * Real.pi * |kbar| * ρ n -
              dbar * (Real.pi ^ 3 / 8) * ρ n)) +
          -(dbar * (Real.pi ^ 3 / 2 + 4 * Real.pi)) * ∑ n : Fin N, (N : ℝ) * ρ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hlhs]
  exact add_le_add hsingle hpair

/-- Existence of a global minimizer of `energyFN` on the compact box
`[0, L0⁻¹]^N × [-π, π]^N`. -/
theorem exists_compact_minimizer (N : ℕ) (kbar dbar : ℝ) {L0 : ℝ} (hL0 : 0 < L0)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ (ρ θ : Fin N → ℝ),
      ((∀ n, ρ n ∈ Set.Icc 0 L0⁻¹) ∧ (∀ n, θ n ∈ Set.Icc (-Real.pi) Real.pi)) ∧
      ∀ (ρ' θ' : Fin N → ℝ),
        (∀ n, ρ' n ∈ Set.Icc 0 L0⁻¹) → (∀ n, θ' n ∈ Set.Icc (-Real.pi) Real.pi) →
        energyFN N kbar dbar ρ θ r ≤ energyFN N kbar dbar ρ' θ' r := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 L0⁻¹) ×ˢ
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_nonempty : S.Nonempty :=
    ⟨(fun _ ↦ 0, fun _ ↦ 0), fun _ _ ↦ ⟨le_rfl, inv_nonneg.mpr hL0.le⟩,
      fun _ _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  obtain ⟨⟨ρ, θ⟩, hp_mem, hp_min⟩ := hS_compact.exists_isMinOn hS_nonempty
    ((continuousOn_energyFN N kbar dbar r).mono fun _ hp n ↦ (hp.1 n trivial).1)
  refine ⟨ρ, θ, ⟨fun n ↦ hp_mem.1 n trivial, fun n ↦ hp_mem.2 n trivial⟩,
    fun ρ' θ' hρ' hθ' ↦ hp_min (a := (ρ', θ')) ⟨fun n _ ↦ hρ' n, fun n _ ↦ hθ' n⟩⟩

/-! ### Exclusion of skyrmion collapse -/

private lemma energyFN_sub_of_zero_at {N : ℕ} {kbar dbar : ℝ}
    {ρ₁ θ₁ ρ₂ θ₂ : Fin N → ℝ} {r : Fin N → EuclideanSpace ℝ (Fin 2)} {j : Fin N}
    (hρ : ∀ n, n ≠ j → ρ₁ n = ρ₂ n) (hθ : ∀ n, n ≠ j → θ₁ n = θ₂ n)
    (hzero : ρ₂ j = 0) :
    energyFN N kbar dbar ρ₁ θ₁ r - energyFN N kbar dbar ρ₂ θ₂ r =
      (selfAnisotropyTerm (ρ₁ j) - 8 * Real.pi * kbar * ρ₁ j * Real.cos (θ₁ j) +
        dbar * (Real.pi ^ 3 / 8) * ρ₁ j * (3 * Real.cos (θ₁ j) ^ 2 - 1)) +
      ((∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k),
        pairInteraction dbar (ρ₁ j) (ρ₁ k) (θ₁ j) (θ₁ k) (r j) (r k)) +
      (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n < j),
        pairInteraction dbar (ρ₁ n) (ρ₁ j) (θ₁ n) (θ₁ j) (r n) (r j))) := by
  let S : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ := fun ρ θ n ↦
    selfAnisotropyTerm (ρ n) - 8 * Real.pi * kbar * ρ n * Real.cos (θ n) +
      dbar * (Real.pi ^ 3 / 8) * ρ n * (3 * Real.cos (θ n) ^ 2 - 1)
  let P : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → Fin N → ℝ := fun ρ θ n k ↦
    pairInteraction dbar (ρ n) (ρ k) (θ n) (θ k) (r n) (r k)
  rw [energyFN_def, energyFN_def]
  change (∑ n, S ρ₁ θ₁ n) + (∑ n, ∑ k ∈ Finset.univ.filter (fun k ↦ n < k), P ρ₁ θ₁ n k) -
      ((∑ n, S ρ₂ θ₂ n) + (∑ n, ∑ k ∈ Finset.univ.filter (fun k ↦ n < k), P ρ₂ θ₂ n k)) =
    S ρ₁ θ₁ j + ((∑ k ∈ Finset.univ.filter (fun k ↦ j < k), P ρ₁ θ₁ j k) +
      ∑ n ∈ Finset.univ.filter (fun n ↦ n < j), P ρ₁ θ₁ n j)
  have hsingle : (∑ n, S ρ₁ θ₁ n) - (∑ n, S ρ₂ θ₂ n) = S ρ₁ θ₁ j := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single j (fun n _ hnj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)).trans
      ?_
    · dsimp only [S]; rw [hρ n hnj, hθ n hnj, sub_self]
    · dsimp only [S]; rw [hzero, selfAnisotropyTerm_zero]; ring
  have hpair :
      (∑ n, ∑ k ∈ Finset.univ.filter (fun k ↦ n < k), P ρ₁ θ₁ n k) -
        (∑ n, ∑ k ∈ Finset.univ.filter (fun k ↦ n < k), P ρ₂ θ₂ n k) =
      (∑ k ∈ Finset.univ.filter (fun k ↦ j < k), P ρ₁ θ₁ j k) +
        (∑ n ∈ Finset.univ.filter (fun n ↦ n < j), P ρ₁ θ₁ n j) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [P]; rw [hzero, pairInteraction_zero_left, sub_zero]
    · have hsub : Finset.univ.filter (fun n : Fin N ↦ n < j) ⊆ Finset.univ.erase j := fun n hn ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hn).2.ne, Finset.mem_univ n⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt : n < j := (Finset.mem_filter.mp hn).2
        have hj : j ∈ Finset.univ.filter (fun k : Fin N ↦ n < k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
        refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd hj h)).trans ?_
        · dsimp only [P]; rw [hρ n hlt.ne, hρ k hkj, hθ n hlt.ne, hθ k hkj, sub_self]
        · dsimp only [P]; rw [hzero, pairInteraction_zero_right, sub_zero]
      · intro n hn hn_not
        have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn_not
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := fun hkj ↦ hn_not (hkj ▸ (Finset.mem_filter.mp hk).2)
        dsimp only [P]; rw [hρ n hnj, hρ k hkj, hθ n hnj, hθ k hkj, sub_self]
  linarith

private lemma abs_pairInteraction_collapse_le {dbar ρm ε θm : ℝ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 2)} {Css Cvs : ℝ}
    (hdbar : 0 < dbar) (hρm : 0 < ρm) (hε0 : 0 < ε) (hεle : ε ≤ ρm)
    (hCss_pos : 0 < Css) (hCvs_pos : 0 < Cvs)
    (hCss : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Fss α 0 ≤ Css * α ^ 3 * (|Real.log α| + 1))
    (hCvs : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Fvs α 0 ≤ Cvs * α ^ 3 * (|Real.log α| + 1)) :
    |pairInteraction dbar ε ρm (Real.pi / 2) θm r₁ r₂| ≤
        dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) *
          ((|Real.log ρm| + 1) / ρm) * ε ^ 2 * (|Real.log ε| + 1) ∧
      |pairInteraction dbar ρm ε θm (Real.pi / 2) r₁ r₂| ≤
        dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) *
          ((|Real.log ρm| + 1) / ρm) * ε ^ 2 * (|Real.log ε| + 1) := by
  set α : ℝ := Real.sqrt (ε / ρm)
  set lam : ℝ := ‖r₁ - r₂‖ / Real.sqrt (ρm * ε)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hε0 hρm)
  have hα_mem : α ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hα_pos, Real.sqrt_le_one.mpr ((div_le_one hρm).mpr hεle)⟩
  have hFss : |Fss α lam| ≤ Css * α ^ 3 * (|Real.log α| + 1) :=
    (abs_Fss_le_zero hα_pos lam).trans (hCss α hα_mem)
  have hFvs : |Fvs α lam| ≤ Cvs * α ^ 3 * (|Real.log α| + 1) :=
    (abs_Fvs_le_zero hα_pos lam).trans (hCvs α hα_mem)
  have hprod : Real.sqrt (ρm * ε) * α ^ 3 = ε ^ 2 / ρm := by
    dsimp only [α]
    rw [Real.sqrt_mul hρm.le, Real.sqrt_div hε0.le]
    have hρs : Real.sqrt ρm ≠ 0 := (Real.sqrt_pos.mpr hρm).ne'
    calc Real.sqrt ρm * Real.sqrt ε * (Real.sqrt ε / Real.sqrt ρm) ^ 3
        = (Real.sqrt ε ^ 2) ^ 2 / Real.sqrt ρm ^ 2 := by field_simp [hρs]
      _ = ε ^ 2 / ρm := by rw [Real.sq_sqrt hε0.le, Real.sq_sqrt hρm.le]
  have hlog : |Real.log α| + 1 ≤ (|Real.log ρm| + 1) * (|Real.log ε| + 1) := by
    have hlogα : Real.log α = (Real.log ε - Real.log ρm) / 2 := by
      dsimp only [α]
      rw [Real.log_sqrt (div_nonneg hε0.le hρm.le), Real.log_div hε0.ne' hρm.ne']
    have habs : |Real.log α| ≤ |Real.log ε| + |Real.log ρm| := by
      rw [hlogα, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (Real.log ε) (Real.log ρm), abs_nonneg (Real.log ε - Real.log ρm)]
    nlinarith [abs_nonneg (Real.log ρm), abs_nonneg (Real.log ε)]
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sqrt (ρm * ε) := Real.sqrt_nonneg _
  have hcore :
      dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρm * ε) * |Fss α lam| +
          4 * Real.pi * dbar * Real.sqrt (ρm * ε) * |Fvs α lam| ≤
        dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) *
          ((|Real.log ρm| + 1) / ρm) * ε ^ 2 * (|Real.log ε| + 1) := by
    have h1 : dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρm * ε) * |Fss α lam| ≤
        dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρm * ε) * (Css * α ^ 3 * (|Real.log α| + 1)) := by
      gcongr
    have h2 : 4 * Real.pi * dbar * Real.sqrt (ρm * ε) * |Fvs α lam| ≤
        4 * Real.pi * dbar * Real.sqrt (ρm * ε) * (Cvs * α ^ 3 * (|Real.log α| + 1)) := by
      gcongr
    have hsum :
        dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρm * ε) * |Fss α lam| +
            4 * Real.pi * dbar * Real.sqrt (ρm * ε) * |Fvs α lam| ≤
          dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) *
            (Real.sqrt (ρm * ε) * α ^ 3) * (|Real.log α| + 1) := by linarith
    rw [hprod] at hsum
    have hcoef : 0 ≤ dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) * (ε ^ 2 / ρm) := by
      positivity
    calc _ ≤ dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) * (ε ^ 2 / ρm) *
            ((|Real.log ρm| + 1) * (|Real.log ε| + 1)) :=
          hsum.trans (mul_le_mul_of_nonneg_left hlog hcoef)
      _ = _ := by ring
  have hcos_mul : |Real.cos θm| * |Fvs α lam| ≤ |Fvs α lam| := by
    nlinarith [Real.abs_cos_le_one θm, abs_nonneg (Fvs α lam)]
  have h2 : 4 * Real.pi * dbar * Real.sqrt (ρm * ε) * (|Real.cos θm| * |Fvs α lam|) ≤
      4 * Real.pi * dbar * Real.sqrt (ρm * ε) * |Fvs α lam| := by gcongr
  constructor
  · have hα_inv : Real.sqrt (ρm / ε) = α⁻¹ := by rw [← Real.sqrt_inv, inv_div]
    rw [pairInteraction_def, Real.cos_pi_div_two]
    simp only [mul_zero, zero_mul, zero_sub]
    rw [mul_comm ε ρm, hα_inv, Fss_inv]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos hdbar, abs_of_pos hpi, abs_of_nonneg hs,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 3 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · rw [pairInteraction_def, Real.cos_pi_div_two]
    simp only [mul_zero, zero_mul, zero_sub, sub_zero]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos hdbar, abs_of_pos hpi, abs_of_nonneg hs,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 3 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

private lemma tendsto_collapse_ratio (C : ℝ) :
    Tendsto (fun ε : ℝ ↦ selfAnisotropyTerm ε / ε + C * ε * (|Real.log ε| + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set c : ℝ := Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4
  have hc : 0 < c := by positivity
  have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε : ℝ ↦ selfAnisotropyTerm ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦ -4 * Real.pi * Real.log c * ε - 8 * Real.pi * (ε * Real.log ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid.const_mul (-4 * Real.pi * Real.log c)).sub (hmul_log.const_mul (8 * Real.pi))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [selfAnisotropyTerm_def]
    change -4 * Real.pi * Real.log c * ε - 8 * Real.pi * (ε * Real.log ε) =
      -4 * Real.pi * ε ^ 2 * Real.log (c * ε ^ 2) / ε
    rw [Real.log_mul hc.ne' (pow_pos hε 2).ne', Real.log_pow]
    push_cast; field_simp [hε.ne']; ring
  have h2 : Tendsto (fun ε : ℝ ↦ C * ε * (|Real.log ε| + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have habs : Tendsto (fun ε : ℝ ↦ |ε * Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [abs_zero] using hmul_log.abs
    have hlim : Tendsto (fun ε : ℝ ↦ C * (|ε * Real.log ε| + ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (habs.add hid).const_mul C
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [abs_mul, abs_of_pos hε]; ring
  simpa using h1.add h2

/-- Any minimizer of `energyFN` on `[0, L0⁻¹]^N × [-π, π]^N` with `dbar > 0` and `L0 > 0` has
strictly positive skyrmion radii in every layer. -/
theorem compact_minimizer_pos {N : ℕ} {kbar dbar L0 : ℝ} {ρ θ : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hdbar : 0 < dbar) (hL0 : 0 < L0)
    (hρ : ∀ n, ρ n ∈ Set.Icc 0 L0⁻¹) (hθ : ∀ n, θ n ∈ Set.Icc (-Real.pi) Real.pi)
    (hmin : ∀ (ρ' θ' : Fin N → ℝ),
      (∀ n, ρ' n ∈ Set.Icc 0 L0⁻¹) → (∀ n, θ' n ∈ Set.Icc (-Real.pi) Real.pi) →
      energyFN N kbar dbar ρ θ r ≤ energyFN N kbar dbar ρ' θ' r) :
    ∀ j, 0 < ρ j := by
  classical
  intro j
  rcases (hρ j).1.eq_or_lt with hzero | hpos
  swap; · exact hpos
  exfalso
  obtain ⟨Css, hCss_pos, hCss⟩ := exists_Fss_zero_le_mul_cube_log
  obtain ⟨Cvs, hCvs_pos, hCvs⟩ := exists_Fvs_zero_le_mul_cube_log
  let T : Finset ℝ := insert L0⁻¹ ((Finset.univ.filter fun m : Fin N ↦ 0 < ρ m).image ρ)
  let εmax : ℝ := T.min' (Finset.insert_nonempty _ _)
  have hεmax_pos : 0 < εmax := by
    have hmem : εmax ∈ T := Finset.min'_mem T _
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; exact inv_pos.mpr hL0
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp h
      rw [← hm_eq]; exact (Finset.mem_filter.mp hm).2
  have hεmax_le_L0 : εmax ≤ L0⁻¹ := Finset.min'_le T L0⁻¹ (Finset.mem_insert_self _ _)
  have hεmax_le_ρ : ∀ m, 0 < ρ m → εmax ≤ ρ m := fun m hm ↦
    Finset.min'_le T (ρ m) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩))
  let Ccoeff : Fin N → ℝ := fun m ↦
    if 0 < ρ m then
      dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) * ((|Real.log (ρ m)| + 1) / ρ m)
    else 0
  have hCcoeff_nonneg : ∀ m, 0 ≤ Ccoeff m := by
    intro m; dsimp only [Ccoeff]
    split_ifs with hm
    · have := Real.pi_pos
      have : 0 ≤ |Real.log (ρ m)| + 1 := by linarith [abs_nonneg (Real.log (ρ m))]
      positivity
    · exact le_rfl
  let Ctot : ℝ := ∑ m : Fin N, Ccoeff m
  have hratio : Tendsto
      (fun ε : ℝ ↦
        selfAnisotropyTerm ε / ε + Ctot * ε * (|Real.log ε| + 1) - dbar * (Real.pi ^ 3 / 8))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(dbar * (Real.pi ^ 3 / 8)))) := by
    simpa using (tendsto_collapse_ratio Ctot).sub_const (dbar * (Real.pi ^ 3 / 8))
  have hneg : -(dbar * (Real.pi ^ 3 / 8)) < 0 := by
    have := Real.pi_pos
    have : 0 < dbar * (Real.pi ^ 3 / 8) := by positivity
    linarith
  have hev_neg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      selfAnisotropyTerm ε / ε + Ctot * ε * (|Real.log ε| + 1) - dbar * (Real.pi ^ 3 / 8) < 0 :=
    hratio.eventually (Iio_mem_nhds hneg)
  have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) εmax := Ioo_mem_nhdsGT hεmax_pos
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_neg⟩ := (hev_small.and hev_neg).exists
  let ρε : Fin N → ℝ := Function.update ρ j ε
  let θε : Fin N → ℝ := Function.update θ j (Real.pi / 2)
  have hρε_mem : ∀ n, ρε n ∈ Set.Icc 0 L0⁻¹ := fun n ↦ by
    dsimp only [ρε]; by_cases hnj : n = j
    · subst hnj; rw [Function.update_self]; exact ⟨hε_pos.le, hε_lt.le.trans hεmax_le_L0⟩
    · rw [Function.update_of_ne hnj]; exact hρ n
  have hθε_mem : ∀ n, θε n ∈ Set.Icc (-Real.pi) Real.pi := fun n ↦ by
    dsimp only [θε]; by_cases hnj : n = j
    · subst hnj; rw [Function.update_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [Function.update_of_ne hnj]; exact hθ n
  have hle_min : 0 ≤ energyFN N kbar dbar ρε θε r - energyFN N kbar dbar ρ θ r :=
    sub_nonneg.mpr (hmin ρε θε hρε_mem hθε_mem)
  have hdiff := energyFN_sub_of_zero_at (kbar := kbar) (dbar := dbar) (r := r) (j := j)
    (ρ₁ := ρε) (θ₁ := θε) (ρ₂ := ρ) (θ₂ := θ)
    (fun n hnj ↦ Function.update_of_ne hnj _ _)
    (fun n hnj ↦ Function.update_of_ne hnj _ _) hzero.symm
  have hρε_j : ρε j = ε := Function.update_self j ε ρ
  have hθε_j : θε j = Real.pi / 2 := Function.update_self j (Real.pi / 2) θ
  have hpair_m : ∀ m : Fin N, m ≠ j →
      pairInteraction dbar (ρε j) (ρε m) (θε j) (θε m) (r j) (r m) ≤
        Ccoeff m * (ε ^ 2 * (|Real.log ε| + 1)) ∧
      pairInteraction dbar (ρε m) (ρε j) (θε m) (θε j) (r m) (r j) ≤
        Ccoeff m * (ε ^ 2 * (|Real.log ε| + 1)) := by
    intro m hmj
    rw [hρε_j, hθε_j]
    dsimp only [ρε, θε]
    rw [Function.update_of_ne hmj, Function.update_of_ne hmj]
    rcases (hρ m).1.eq_or_lt with hρm0 | hρm_pos
    · have hlog : 0 ≤ |Real.log ε| + 1 := by linarith [abs_nonneg (Real.log ε)]
      have h0 : 0 ≤ Ccoeff m * (ε ^ 2 * (|Real.log ε| + 1)) :=
        mul_nonneg (hCcoeff_nonneg m) (by positivity)
      rw [← hρm0, pairInteraction_zero_right, pairInteraction_zero_left]
      exact ⟨h0, h0⟩
    · have hCm : Ccoeff m = dbar * (Real.pi ^ 3 / 4 * Css + 4 * Real.pi * Cvs) *
          ((|Real.log (ρ m)| + 1) / ρ m) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hρm_pos h
      rw [hCm]
      constructor
      · have hb := (abs_pairInteraction_collapse_le (θm := θ m) (r₁ := r j) (r₂ := r m)
          hdbar hρm_pos hε_pos (hε_lt.le.trans (hεmax_le_ρ m hρm_pos))
          hCss_pos hCvs_pos hCss hCvs).1
        exact (le_abs_self _).trans (by linarith)
      · have hb := (abs_pairInteraction_collapse_le (θm := θ m) (r₁ := r m) (r₂ := r j)
          hdbar hρm_pos hε_pos (hε_lt.le.trans (hεmax_le_ρ m hρm_pos))
          hCss_pos hCvs_pos hCss hCvs).2
        exact (le_abs_self _).trans (by linarith)
  have hright := Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin N ↦ j < k))
    fun k hk ↦ (hpair_m k (Finset.mem_filter.mp hk).2.ne').1
  have hleft := Finset.sum_le_sum (s := Finset.univ.filter (fun n : Fin N ↦ n < j))
    fun n hn ↦ (hpair_m n (Finset.mem_filter.mp hn).2.ne).2
  rw [← Finset.sum_mul] at hright hleft
  have hsum_le_tot :
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k), Ccoeff k) +
        (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n < j), Ccoeff n) ≤ Ctot := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    exact Finset.sum_le_univ_sum_of_nonneg hCcoeff_nonneg
  have hfac : 0 ≤ ε ^ 2 * (|Real.log ε| + 1) := by
    have : 0 ≤ |Real.log ε| + 1 := by linarith [abs_nonneg (Real.log ε)]
    positivity
  have hpair_tot := mul_le_mul_of_nonneg_right hsum_le_tot hfac
  have hself_eval :
      selfAnisotropyTerm (ρε j) - 8 * Real.pi * kbar * ρε j * Real.cos (θε j) +
          dbar * (Real.pi ^ 3 / 8) * ρε j * (3 * Real.cos (θε j) ^ 2 - 1) =
        selfAnisotropyTerm ε - dbar * (Real.pi ^ 3 / 8) * ε := by
    rw [hρε_j, hθε_j, Real.cos_pi_div_two]; ring
  have hmul :
      ε * (selfAnisotropyTerm ε / ε + Ctot * ε * (|Real.log ε| + 1) - dbar * (Real.pi ^ 3 / 8)) =
        selfAnisotropyTerm ε - dbar * (Real.pi ^ 3 / 8) * ε +
          Ctot * ε ^ 2 * (|Real.log ε| + 1) := by
    field_simp [hε_pos.ne']; ring
  linarith [mul_neg_of_pos_of_neg hε_pos hε_neg]

/-! ### Exclusion of skyrmion bursting -/

/-- Strict lower bound `12 * π * L0⁻¹ ^ 2 < selfAnisotropyTerm L0⁻¹` for every cutoff length
`L0 > L0Bar`. -/
theorem selfAnisotropyTerm_inv_gt {L0 : ℝ} (hL0 : L0Bar < L0) :
    12 * Real.pi * L0⁻¹ ^ 2 < selfAnisotropyTerm L0⁻¹ := by
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  have hsq : Real.exp (4 + 2 * Real.eulerMascheroniConstant) < 4 * L0 ^ 2 := by
    have h2 : 4 * L0Bar ^ 2 = Real.exp (4 + 2 * Real.eulerMascheroniConstant) := by
      rw [L0Bar_def]
      calc 4 * ((1 / 2 : ℝ) * Real.exp (2 + Real.eulerMascheroniConstant)) ^ 2
          = Real.exp (2 + Real.eulerMascheroniConstant) *
              Real.exp (2 + Real.eulerMascheroniConstant) := by ring
        _ = Real.exp (4 + 2 * Real.eulerMascheroniConstant) := by
            rw [← Real.exp_add]; congr 1; ring
    nlinarith [L0Bar_pos]
  have harg_pos : 0 < Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * L0⁻¹ ^ 2 := by
    positivity
  have harg_lt :
      Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * L0⁻¹ ^ 2 < Real.exp (-3) := by
    rw [show Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * L0⁻¹ ^ 2 =
        Real.exp (1 + 2 * Real.eulerMascheroniConstant) / (4 * L0 ^ 2) by
      field_simp [hL0_pos.ne'], div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * L0 ^ 2)]
    have hmul : Real.exp (-3) * Real.exp (4 + 2 * Real.eulerMascheroniConstant) =
        Real.exp (1 + 2 * Real.eulerMascheroniConstant) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hmul]
    exact mul_lt_mul_of_pos_left hsq (Real.exp_pos (-3))
  have hlog : Real.log (Real.exp (1 + 2 * Real.eulerMascheroniConstant) / 4 * L0⁻¹ ^ 2) < -3 := by
    simpa [Real.log_exp] using Real.log_lt_log harg_pos harg_lt
  rw [selfAnisotropyTerm_def]
  have hfac : 0 < 4 * Real.pi * L0⁻¹ ^ 2 := by have := Real.pi_pos; positivity
  nlinarith

/-- Any minimizer of `energyFN` on `[0, L0⁻¹]^N × [-π, π]^N` with `L0 > L0Bar` and sufficiently
small dipolar and DMI couplings satisfies `ρ j < L0⁻¹` in every layer. -/
theorem compact_minimizer_lt_inv {N : ℕ} {kbar dbar L0 : ℝ} {ρ θ : Fin N → ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hL0 : L0Bar < L0)
    (hdbar_pos : 0 < dbar)
    (hdbar_lt : dbar < 12 * Real.pi * L0⁻¹ /
      (8 * Real.pi + Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi)))
    (hkbar_lt : |kbar| < 12 * Real.pi * L0⁻¹ /
      (8 * Real.pi + Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi)))
    (hρ : ∀ n, ρ n ∈ Set.Icc 0 L0⁻¹) (hθ : ∀ n, θ n ∈ Set.Icc (-Real.pi) Real.pi)
    (hmin : ∀ (ρ' θ' : Fin N → ℝ),
      (∀ n, ρ' n ∈ Set.Icc 0 L0⁻¹) → (∀ n, θ' n ∈ Set.Icc (-Real.pi) Real.pi) →
      energyFN N kbar dbar ρ θ r ≤ energyFN N kbar dbar ρ' θ' r) :
    ∀ j, ρ j < L0⁻¹ := by
  intro j
  rcases (hρ j).2.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  have hL0_inv_pos : 0 < L0⁻¹ := inv_pos.mpr hL0_pos
  have hpi := Real.pi_pos
  let ρ₀ : Fin N → ℝ := Function.update ρ j 0
  have hρ₀_mem : ∀ n, ρ₀ n ∈ Set.Icc 0 L0⁻¹ := fun n ↦ by
    dsimp only [ρ₀]; by_cases hnj : n = j
    · subst hnj; rw [Function.update_self]; exact ⟨le_rfl, hL0_inv_pos.le⟩
    · rw [Function.update_of_ne hnj]; exact hρ n
  have hle_zero : energyFN N kbar dbar ρ θ r - energyFN N kbar dbar ρ₀ θ r ≤ 0 :=
    sub_nonpos.mpr (hmin ρ₀ θ hρ₀_mem hθ)
  have hdiff := energyFN_sub_of_zero_at (kbar := kbar) (dbar := dbar) (r := r) (j := j)
    (ρ₁ := ρ) (θ₁ := θ) (ρ₂ := ρ₀) (θ₂ := θ)
    (fun n hnj ↦ (Function.update_of_ne hnj 0 ρ).symm) (fun _ _ ↦ rfl)
    (Function.update_self j 0 ρ)
  have hself_lb :
      selfAnisotropyTerm L0⁻¹ - 8 * Real.pi * |kbar| * L0⁻¹ - dbar * (Real.pi ^ 3 / 4) * L0⁻¹ ≤
        selfAnisotropyTerm (ρ j) - 8 * Real.pi * kbar * ρ j * Real.cos (θ j) +
          dbar * (Real.pi ^ 3 / 8) * ρ j * (3 * Real.cos (θ j) ^ 2 - 1) := by
    rw [heq]
    have hk : kbar * Real.cos (θ j) ≤ |kbar| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; nlinarith [Real.abs_cos_le_one (θ j), abs_nonneg kbar]
    have h1 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 8 * Real.pi * L0⁻¹)
    have hd_pos : 0 < dbar * (Real.pi ^ 3 / 8) * L0⁻¹ := by positivity
    nlinarith [sq_nonneg (Real.cos (θ j))]
  have hpair_term_lb : ∀ m : Fin N,
      -(dbar * (Real.pi ^ 3 + 8 * Real.pi) * L0⁻¹) ≤
        pairInteraction dbar (ρ j) (ρ m) (θ j) (θ m) (r j) (r m) ∧
      -(dbar * (Real.pi ^ 3 + 8 * Real.pi) * L0⁻¹) ≤
        pairInteraction dbar (ρ m) (ρ j) (θ m) (θ j) (r m) (r j) := by
    intro m
    have hsqrt_le : Real.sqrt (L0⁻¹ * ρ m) ≤ L0⁻¹ :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hρ m).2 hL0_inv_pos.le)).trans_eq
        (Real.sqrt_mul_self hL0_inv_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : 0 ≤ dbar * (Real.pi ^ 3 + 8 * Real.pi))
    constructor
    · rw [heq]
      have habs := abs_pairInteraction_le dbar (hρ j).1 (hρ m).1 (θ j) (θ m) (r j) (r m)
      rw [abs_of_pos hdbar_pos, heq] at habs
      nlinarith [neg_le_of_abs_le habs]
    · rw [heq]
      have habs := abs_pairInteraction_le dbar (hρ m).1 (hρ j).1 (θ m) (θ j) (r m) (r j)
      rw [abs_of_pos hdbar_pos, heq, mul_comm (ρ m) L0⁻¹] at habs
      nlinarith [neg_le_of_abs_le habs]
  have h1 := Finset.sum_le_sum (s := Finset.univ.filter (fun k : Fin N ↦ j < k))
    fun k _ ↦ (hpair_term_lb k).1
  have h2 := Finset.sum_le_sum (s := Finset.univ.filter (fun n : Fin N ↦ n < j))
    fun n _ ↦ (hpair_term_lb n).2
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
  have hpair_lb :
      -((N : ℝ) * (dbar * (Real.pi ^ 3 + 8 * Real.pi) * L0⁻¹)) ≤
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k),
            pairInteraction dbar (ρ j) (ρ k) (θ j) (θ k) (r j) (r k)) +
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n < j),
            pairInteraction dbar (ρ n) (ρ j) (θ n) (θ j) (r n) (r j)) := by
    have hB : 0 ≤ dbar * (Real.pi ^ 3 + 8 * Real.pi) * L0⁻¹ := by positivity
    nlinarith [card_filter_lt_add_gt_le j]
  set den : ℝ := 8 * Real.pi + Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi)
  have hden_pos : 0 < den := by positivity
  set dbar0 : ℝ := 12 * Real.pi * L0⁻¹ / den
  have hstrict_lin :
      8 * Real.pi * |kbar| + dbar * (Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi)) <
        12 * Real.pi * L0⁻¹ := by
    have ha := mul_lt_mul_of_pos_left hkbar_lt (by positivity : 0 < 8 * Real.pi)
    have hb := mul_lt_mul_of_pos_right hdbar_lt
      (by positivity : 0 < Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi))
    have hsum :
        8 * Real.pi * dbar0 + dbar0 * (Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi)) =
          12 * Real.pi * L0⁻¹ := by
      dsimp only [dbar0, den]; field_simp [hden_pos.ne']; ring
    linarith
  have hstrict_mul := mul_lt_mul_of_pos_right hstrict_lin hL0_inv_pos
  have hsq_eq : 12 * Real.pi * L0⁻¹ * L0⁻¹ = 12 * Real.pi * L0⁻¹ ^ 2 := by ring
  linarith [selfAnisotropyTerm_inv_gt hL0]

/-! ### Existence of interior minimizers on the admissible domain -/

/-- Existence of a minimizer of the reduced `N`-skyrmion stack energy `energyFN` on the admissible
domain `admissibleSet N L0` for every `L0 > L0Bar` and sufficiently small couplings `dbar, |kbar|`
uniformly in the lateral skyrmion positions. -/
theorem theorem_FN_minimizer (N : ℕ) {L0 : ℝ} (hL0 : L0Bar < L0) :
    ∃ dbar0 > 0, ∀ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (dbar kbar : ℝ),
      0 < dbar → dbar < dbar0 → |kbar| < dbar0 →
      ∃ (ρ θ : Fin N → ℝ),
        (ρ, θ) ∈ admissibleSet N L0 ∧
        ∀ (ρ' θ' : Fin N → ℝ), (ρ', θ') ∈ admissibleSet N L0 →
          energyFN N kbar dbar ρ θ r ≤ energyFN N kbar dbar ρ' θ' r := by
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  let dbar0 : ℝ := 12 * Real.pi * L0⁻¹ /
    (8 * Real.pi + Real.pi ^ 3 / 4 + (N : ℝ) * (Real.pi ^ 3 + 8 * Real.pi))
  have hdbar0_pos : 0 < dbar0 := by have := Real.pi_pos; positivity
  refine ⟨dbar0, hdbar0_pos, fun r dbar kbar hdbar_pos hdbar_lt hkbar_lt ↦ ?_⟩
  obtain ⟨ρ, θ₀, ⟨hρ_mem, hθ₀_mem⟩, hmin⟩ := exists_compact_minimizer N kbar dbar hL0_pos r
  have hρ_pos : ∀ j, 0 < ρ j :=
    compact_minimizer_pos hdbar_pos hL0_pos hρ_mem hθ₀_mem hmin
  have hρ_lt : ∀ j, ρ j < L0⁻¹ :=
    compact_minimizer_lt_inv hL0 hdbar_pos hdbar_lt hkbar_lt hρ_mem hθ₀_mem hmin
  obtain ⟨θ, hθ_mem, _, hθ_eq⟩ := energyFN_angle_mod_two_pi N kbar dbar ρ θ₀ r
  refine ⟨ρ, θ, mem_admissibleSet_iff.mpr ⟨fun j ↦ ⟨hρ_pos j, hρ_lt j⟩, fun j ↦ hθ_mem j⟩, ?_⟩
  intro ρ' θ' hmem'
  rw [mem_admissibleSet_iff] at hmem'
  rw [hθ_eq]
  exact hmin ρ' θ' (fun j ↦ ⟨(hmem'.1 j).1.le, (hmem'.1 j).2.le⟩)
    (fun j ↦ ⟨(hmem'.2 j).1, (hmem'.2 j).2.le⟩)

/-- Intended-domain non-vacuity witness for `theorem_FN_minimizer` on a two-layer skyrmion stack
with distinct centers and cutoff length `L0 = L0Bar + 1`. -/
theorem theorem_FN_minimizer_nonvacuous :
    ∃ (dbar0 : ℝ), 0 < dbar0 ∧
      ∃ (ρ θ : Fin 2 → ℝ),
        (ρ, θ) ∈ admissibleSet 2 (L0Bar + 1) ∧
        ∀ (ρ' θ' : Fin 2 → ℝ), (ρ', θ') ∈ admissibleSet 2 (L0Bar + 1) →
          energyFN 2 0 (dbar0 / 2) ρ θ ![0, EuclideanSpace.single 0 1] ≤
            energyFN 2 0 (dbar0 / 2) ρ' θ' ![0, EuclideanSpace.single 0 1] := by
  obtain ⟨dbar0, hdbar0_pos, hthm⟩ := theorem_FN_minimizer 2 (lt_add_one L0Bar)
  exact ⟨dbar0, hdbar0_pos, hthm ![0, EuclideanSpace.single 0 1] (dbar0 / 2) 0
    (half_pos hdbar0_pos) (half_lt_self hdbar0_pos) (by simpa using hdbar0_pos)⟩

end Papers.arxiv_2505_14649
