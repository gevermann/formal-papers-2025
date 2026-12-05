module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharacteristicExtension

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Null-Derivative Bounds, Non-Blow-Up Estimates, and Strip Transfer Helpers

Uniform bounds on null derivatives `L⁺ u` and `L⁻ u` on compact strips from `|u| ≤ M`, uniform
`L^∞` bounds up to `T₀` from non-blow-up (`¬ BlowsUpAt u T₀`), and slice-derivative/neighborhood
transfer lemmas between sub-strips, formalized from Simão Correia, José Natário, and Jorge Drumond
Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».null_bdd_on_compactStrip`: uniform null derivative bounds on
  `[0, T₀] × [0, 1]` from `|u| ≤ M`.
- `Papers.«arxiv-2507.21227».bdd_of_not_blowsUpAt`: uniform spatial `L^∞` bound on `[0, T₀)` from
  `¬ BlowsUpAt u T₀`.
- `Papers.«arxiv-2507.21227».partialTauOn_bdry_zero_on`, `partialTauOn_strip_eq`,
  `partialLambda_strip_eq`, `partialTauSqOn_strip_eq`,
  `compactStrip_mem_nhdsWithin_stripDomain`, `stripDomain_mem_nhdsWithin_stripDomain`: strip
  transfer and boundary helpers used in maximal continuation.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`, lines 851–1044): uniform gradient bounds
  from `‖u‖_{L^∞}` and blow-up alternative reduction.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Boundary Time Derivative Helper and Null-Derivative Bounds -/

/-- If `u(τ, y) = 0` for all `τ ∈ J` on a `UniqueDiffOn` set `J`, then `u̇(τ, y) = 0` on `J`. -/
theorem partialTauOn_bdry_zero_on {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ × ℝ → ℝ} {y : ℝ} (hbdry : ∀ τ ∈ J, u (τ, y) = 0) {τ : ℝ} (hτ : τ ∈ J) :
    partialTauOn J u (τ, y) = 0 := by
  rw [partialTauOn_def]
  exact ((hasDerivWithinAt_const τ J (0 : ℝ)).congr (fun r hr ↦ hbdry r hr)
    (hbdry τ hτ)).derivWithin (hJ τ hτ)

/-- On any compact strip `[0, T₀] × [0, 1]`, boundedness `|u| ≤ M` of a `C^1` characteristic
wave solution with zero initial data `(u, u̇) = (0, 0)` and Dirichlet or Robin boundary conditions
yields a uniform bound on `|L⁺ u|` and `|L⁻ u|` depending only on `bc`, `M`,
`stripSupNorm 0 T₀ K`, and `Nat.ceil T₀`. -/
theorem null_bdd_on_compactStrip (bc : BdryCondition) {K u : ℝ × ℝ → ℝ} {T₀ M : ℝ}
    (hT₀ : 0 < T₀) (hM : 0 ≤ M) (hK : ContinuousOn K (compactStrip 0 T₀))
    (hw : SatisfiesCharacteristicWaveOn (Set.Icc 0 T₀) K u)
    (hi0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hit : ∀ y ∈ rodInterval, partialTauOn (Set.Icc 0 T₀) u (0, y) = 0)
    (hbdry : match bc with
      | .dirichlet => ∀ τ ∈ Set.Icc 0 T₀, u (τ, 0) = 0 ∧ u (τ, 1) = 0
      | .robin σ => ∀ τ ∈ Set.Icc 0 T₀,
          partialLambda u (τ, 0) = σ * Real.sinh (u (τ, 0)) ∧
            partialLambda u (τ, 1) = -σ * Real.sinh (u (τ, 1)))
    (hu_bd : ∀ p ∈ compactStrip 0 T₀, |u p| ≤ M) :
    let C := 2 * bcoeff bc * Real.sinh M + 2 * stripSupNorm 0 T₀ K * Real.exp (2 * M)
    ∀ p ∈ compactStrip 0 T₀,
      |nullPlusOn (Set.Icc 0 T₀) u p| ≤ (Nat.ceil T₀ : ℝ) * C ∧
        |nullMinusOn (Set.Icc 0 T₀) u p| ≤ (Nat.ceil T₀ : ℝ) * C := by
  intro C
  let J : Set ℝ := Set.Icc 0 T₀
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hT₀
  let v := nullPlusOn J u; let w := nullMinusOn J u
  let Kmax := stripSupNorm 0 T₀ K
  have hKmax : 0 ≤ Kmax := stripSupNorm_nonneg 0 T₀ K
  have hKM : 0 ≤ Kmax * Real.exp (2 * M) := mul_nonneg hKmax (Real.exp_pos _).le
  have hb_nn : 0 ≤ 2 * bcoeff bc * Real.sinh M :=
    mul_nonneg (mul_nonneg zero_le_two (bcoeff_nonneg bc)) (Real.sinh_nonneg_iff.mpr hM)
  have hint_bd : ∀ {s₁ s₂ : ℝ} {γ : ℝ → ℝ}, s₁ ≤ s₂ → s₂ - s₁ ≤ 1 →
      (∀ s ∈ Set.Icc s₁ s₂, (s, γ s) ∈ compactStrip 0 T₀) →
      |∫ s in s₁..s₂, K (s, γ s) * Real.exp (-2 * u (s, γ s))| ≤ Kmax * Real.exp (2 * M) :=
    fun {s₁ s₂ γ} hs₁₂ hlen hmem ↦ by
      have h1 := abs_integral_le_const_mul
        (φ := fun s ↦ K (s, γ s) * Real.exp (-2 * u (s, γ s)))
        (τ₀ := s₁) (τ₁ := s₁ + 1) le_rfl hs₁₂ (by linarith) hKM fun s hs ↦ by
          have hm := hmem s hs
          have habs_u := abs_le.mp (hu_bd _ hm)
          rw [abs_mul, abs_of_pos (Real.exp_pos (-2 * u (s, γ s)))]
          exact mul_le_mul (abs_le_stripSupNorm hK hm)
            (Real.exp_le_exp.mpr (by linarith [habs_u.1])) (Real.exp_pos _).le hKmax
      exact h1.trans_eq (by ring)
  have hbd_zero : ∀ s ∈ J, |w (s, 0)| ≤ |v (s, 0)| + 2 * bcoeff bc * Real.sinh M := fun s hs ↦ by
    have hu0 : |u (s, 0)| ≤ M := hu_bd _ (mem_compactStrip_const_zero hs)
    have hrel : w (s, 0) = bdryTerm bc (u (s, 0)) (v (s, 0)) := by
      cases bc with
      | dirichlet =>
          rw [bdryTerm_dirichlet]; dsimp only [v, w]
          rw [nullPlusOn_def, nullMinusOn_def,
            partialTauOn_bdry_zero_on hJ (fun r hr ↦ (hbdry r hr).1) hs]; ring
      | robin σ =>
          rw [bdryTerm_robin]; dsimp only [v, w]
          rw [nullPlusOn_def, nullMinusOn_def, (hbdry s hs).1]; ring
    exact hrel ▸ abs_bdryTerm_le bc hu0
  have hbd_one : ∀ s ∈ J, |v (s, 1)| ≤ |w (s, 1)| + 2 * bcoeff bc * Real.sinh M := fun s hs ↦ by
    have hu1 : |u (s, 1)| ≤ M := hu_bd _ (mem_compactStrip_const_one hs)
    have hrel : v (s, 1) = bdryTerm bc (u (s, 1)) (w (s, 1)) := by
      cases bc with
      | dirichlet =>
          rw [bdryTerm_dirichlet]; dsimp only [v, w]
          rw [nullPlusOn_def, nullMinusOn_def,
            partialTauOn_bdry_zero_on hJ (fun r hr ↦ (hbdry r hr).2) hs]; ring
      | robin σ =>
          rw [bdryTerm_robin]; dsimp only [v, w]
          rw [nullPlusOn_def, nullMinusOn_def, (hbdry s hs).2]; ring
    exact hrel ▸ abs_bdryTerm_le bc hu1
  have hind : ∀ k : ℕ, ∀ p ∈ compactStrip 0 T₀, p.1 ≤ (k : ℝ) →
      |v p| ≤ (k : ℝ) * C ∧ |w p| ≤ (k : ℝ) * C := by
    intro k; induction k with
    | zero =>
      rintro ⟨τ, y⟩ hp hτ
      have hτ0 : τ = 0 := le_antisymm (by simpa using hτ) (mem_compactStrip_iff.mp hp).1.1
      subst hτ0
      have hy := (mem_compactStrip_iff.mp hp).2
      have hul : partialLambda u (0, y) = 0 := by
        rw [partialLambda_def]
        exact ((hasDerivWithinAt_const y rodInterval (0 : ℝ)).congr hi0 (hi0 y hy)).derivWithin
          (uniqueDiffOn_rodInterval y hy)
      have hv0 : v (0, y) = 0 := by dsimp [v]; rw [nullPlusOn_def, hit y hy, hul, add_zero]
      have hw0 : w (0, y) = 0 := by dsimp [w]; rw [nullMinusOn_def, hit y hy, hul, sub_zero]
      simp [hv0, hw0]
    | succ k ih =>
      rintro ⟨τ, y⟩ hp hτ
      have hp_m := mem_compactStrip_iff.mp hp
      have hy_m := mem_rodInterval_iff.mp hp_m.2
      by_cases hlek : τ ≤ (k : ℝ)
      · have ihp := ih (τ, y) hp hlek
        have hC_nn : 0 ≤ C := by dsimp only [C]; linarith
        have hstep : (k : ℝ) * C ≤ ((k + 1 : ℕ) : ℝ) * C := by push_cast; nlinarith
        exact ⟨ihp.1.trans hstep, ihp.2.trans hstep⟩
      · push Not at hlek
        let a : ℝ := (k : ℝ)
        have haJ : a ∈ J := ⟨Nat.cast_nonneg k, hlek.le.trans hp_m.1.2⟩
        have hτ_a : τ - a ≤ 1 := by push_cast [a] at *; linarith
        have hv_bnd : |v (τ, y)| ≤ ((k + 1 : ℕ) : ℝ) * C := by
          by_cases hcase : τ + y ≤ 1 + a
          · have hy0 : τ + y - a ∈ rodInterval :=
              mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩
            have hwave := hw.nullPlus_along_minus hlek.le haJ hp_m.1 hy0
              (by rw [show τ + y - τ = y by ring]; exact hp_m.2)
            rw [show τ + y - τ = y by ring] at hwave
            have hint := hint_bd hlek.le hτ_a (γ := fun s ↦ τ + y - s) fun s hs ↦
              mem_compactStrip_iff.mpr ⟨⟨haJ.1.trans hs.1, hs.2.trans hp_m.1.2⟩,
                mem_rodInterval_iff.mpr ⟨by linarith [hs.2, hy_m.1], by linarith [hs.1]⟩⟩
            have hih := (ih (a, τ + y - a) (mem_compactStrip_iff.mpr ⟨haJ, hy0⟩) le_rfl).1
            have habs : |v (τ, y)| ≤ |v (a, τ + y - a)| + Kmax * Real.exp (2 * M) := by
              rw [show v (τ, y) = v (a, τ + y - a) +
                (-∫ s in a..τ, K (s, τ + y - s) * Real.exp (-2 * u (s, τ + y - s))) by
                  dsimp [v]; linear_combination hwave]
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_neg]; exact hint
            have heqC : ((k + 1 : ℕ) : ℝ) * C = a * C + C := by push_cast [a]; ring
            dsimp only [C, Kmax] at *; linarith [hb_nn, hKM]
          · push Not at hcase
            let s₁ : ℝ := τ + y - 1
            have hs₁_lo : a ≤ s₁ := by dsimp [s₁]; linarith
            have hs₁_hi : s₁ ≤ τ := by dsimp [s₁]; linarith [hy_m.2]
            have hs₁J : s₁ ∈ J := ⟨haJ.1.trans hs₁_lo, hs₁_hi.trans hp_m.1.2⟩
            have hy_r : 2 - τ - y + a ∈ rodInterval :=
              mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩
            have hwave_v := hw.nullPlus_along_minus hs₁_hi hs₁J hp_m.1
              (by rw [show τ + y - s₁ = 1 by dsimp [s₁]; ring]; exact one_mem_rodInterval)
              (by rw [show τ + y - τ = y by ring]; exact hp_m.2)
            rw [show τ + y - s₁ = 1 by dsimp [s₁]; ring,
              show τ + y - τ = y by ring] at hwave_v
            have hwave_w := hw.nullMinus_along_plus hs₁_lo haJ hs₁J hy_r
              (by rw [show 2 - τ - y + s₁ = 1 by dsimp [s₁]; ring]; exact one_mem_rodInterval)
            rw [show 2 - τ - y + s₁ = 1 by dsimp [s₁]; ring] at hwave_w
            have hint1 := hint_bd hs₁_hi (by dsimp [s₁]; linarith [hy_m.1])
              (γ := fun s ↦ τ + y - s) fun s hs ↦ mem_compactStrip_iff.mpr
                ⟨⟨hs₁J.1.trans hs.1, hs.2.trans hp_m.1.2⟩,
                  mem_rodInterval_iff.mpr ⟨by linarith [hy_m.1, hs.2], by linarith [hs.1]⟩⟩
            have hint2 := hint_bd hs₁_lo (by dsimp [s₁]; linarith)
              (γ := fun s ↦ 2 - τ - y + s) fun s hs ↦ mem_compactStrip_iff.mpr
                ⟨⟨haJ.1.trans hs.1, hs.2.trans hs₁J.2⟩,
                  mem_rodInterval_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
            have hih := (ih (a, 2 - τ - y + a) (mem_compactStrip_iff.mpr ⟨haJ, hy_r⟩) le_rfl).2
            have hw1 : |w (s₁, 1)| ≤ a * C + Kmax * Real.exp (2 * M) := by
              rw [show w (s₁, 1) = w (a, 2 - τ - y + a) +
                (-∫ s in a..s₁, K (s, 2 - τ - y + s) * Real.exp (-2 * u (s, 2 - τ - y + s))) by
                  dsimp [w]; linear_combination hwave_w]
              refine (abs_add_le _ _).trans (add_le_add hih ?_)
              rw [abs_neg]; exact hint2
            have hv_diff : |v (τ, y)| ≤ |v (s₁, 1)| + Kmax * Real.exp (2 * M) := by
              rw [show v (τ, y) = v (s₁, 1) +
                (-∫ s in s₁..τ, K (s, τ + y - s) * Real.exp (-2 * u (s, τ + y - s))) by
                  dsimp [v]; linear_combination hwave_v]
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_neg]; exact hint1
            have heqC : ((k + 1 : ℕ) : ℝ) * C = a * C + C := by push_cast [a]; ring
            dsimp only [C, Kmax] at *; linarith [hbd_one s₁ hs₁J]
        have hw_bnd : |w (τ, y)| ≤ ((k + 1 : ℕ) : ℝ) * C := by
          by_cases hcase : τ - y ≤ a
          · have hy0 : y - τ + a ∈ rodInterval :=
              mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩
            have hwave := hw.nullMinus_along_plus hlek.le haJ hp_m.1 hy0
              (by rw [sub_add_cancel]; exact hp_m.2)
            rw [sub_add_cancel] at hwave
            have hint := hint_bd hlek.le hτ_a (γ := fun s ↦ y - τ + s) fun s hs ↦
              mem_compactStrip_iff.mpr ⟨⟨haJ.1.trans hs.1, hs.2.trans hp_m.1.2⟩,
                mem_rodInterval_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2, hy_m.2]⟩⟩
            have hih := (ih (a, y - τ + a) (mem_compactStrip_iff.mpr ⟨haJ, hy0⟩) le_rfl).2
            have habs : |w (τ, y)| ≤ |w (a, y - τ + a)| + Kmax * Real.exp (2 * M) := by
              rw [show w (τ, y) = w (a, y - τ + a) +
                (-∫ s in a..τ, K (s, y - τ + s) * Real.exp (-2 * u (s, y - τ + s))) by
                  dsimp [w]; linear_combination hwave]
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_neg]; exact hint
            have heqC : ((k + 1 : ℕ) : ℝ) * C = a * C + C := by push_cast [a]; ring
            dsimp only [C, Kmax] at *; linarith [hb_nn, hKM]
          · push Not at hcase
            let s₁ : ℝ := τ - y
            have hs₁_lo : a ≤ s₁ := by dsimp [s₁]; linarith
            have hs₁_hi : s₁ ≤ τ := by dsimp [s₁]; linarith [hy_m.1]
            have hs₁J : s₁ ∈ J := ⟨haJ.1.trans hs₁_lo, hs₁_hi.trans hp_m.1.2⟩
            have hy_r : τ - y - a ∈ rodInterval :=
              mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩
            have hwave_w := hw.nullMinus_along_plus hs₁_hi hs₁J hp_m.1
              (by rw [show y - τ + s₁ = 0 by dsimp [s₁]; ring]; exact zero_mem_rodInterval)
              (by rw [sub_add_cancel]; exact hp_m.2)
            rw [show y - τ + s₁ = 0 by dsimp [s₁]; ring, sub_add_cancel] at hwave_w
            have hwave_v := hw.nullPlus_along_minus hs₁_lo haJ hs₁J hy_r
              (by rw [show τ - y - s₁ = 0 by dsimp [s₁]; ring]; exact zero_mem_rodInterval)
            rw [show τ - y - s₁ = 0 by dsimp [s₁]; ring] at hwave_v
            have hint1 := hint_bd hs₁_hi (by dsimp [s₁]; linarith [hy_m.2])
              (γ := fun s ↦ y - τ + s) fun s hs ↦ mem_compactStrip_iff.mpr
                ⟨⟨hs₁J.1.trans hs.1, hs.2.trans hp_m.1.2⟩,
                  mem_rodInterval_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2, hy_m.2]⟩⟩
            have hint2 := hint_bd hs₁_lo (by dsimp [s₁]; linarith)
              (γ := fun s ↦ τ - y - s) fun s hs ↦ mem_compactStrip_iff.mpr
                ⟨⟨haJ.1.trans hs.1, hs.2.trans hs₁J.2⟩,
                  mem_rodInterval_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
            have hih := (ih (a, τ - y - a) (mem_compactStrip_iff.mpr ⟨haJ, hy_r⟩) le_rfl).1
            have hv0 : |v (s₁, 0)| ≤ a * C + Kmax * Real.exp (2 * M) := by
              rw [show v (s₁, 0) = v (a, τ - y - a) +
                (-∫ s in a..s₁, K (s, τ - y - s) * Real.exp (-2 * u (s, τ - y - s))) by
                  dsimp [v]; linear_combination hwave_v]
              refine (abs_add_le _ _).trans (add_le_add hih ?_)
              rw [abs_neg]; exact hint2
            have hw_diff : |w (τ, y)| ≤ |w (s₁, 0)| + Kmax * Real.exp (2 * M) := by
              rw [show w (τ, y) = w (s₁, 0) +
                (-∫ s in s₁..τ, K (s, y - τ + s) * Real.exp (-2 * u (s, y - τ + s))) by
                  dsimp [w]; linear_combination hwave_w]
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_neg]; exact hint1
            have heqC : ((k + 1 : ℕ) : ℝ) * C = a * C + C := by push_cast [a]; ring
            dsimp only [C, Kmax] at *; linarith [hbd_zero s₁ hs₁J]
        exact ⟨hv_bnd, hw_bnd⟩
  intro p hp
  exact hind (Nat.ceil T₀) p hp ((mem_compactStrip_iff.mp hp).1.2.trans (Nat.le_ceil T₀))

/-- If `u` is continuous on `[0, T₀) × [0, 1]` (`T₀ > 0`) and `¬ BlowsUpAt u T₀`, then
`τ ↦ ‖u(τ, ·)‖_{L^∞}` is uniformly bounded on `[0, T₀)`. -/
theorem bdd_of_not_blowsUpAt {u : ℝ × ℝ → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hu : ContinuousOn u (stripDomain (ENNReal.ofReal T₀))) (hnob : ¬ BlowsUpAt u T₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Ico 0 T₀, spatialSupNorm u τ ≤ M := by
  rw [blowsUpAt_def, not_and] at hnob
  have hlt : Filter.limsup (fun τ ↦ ENNReal.ofReal (spatialSupNorm u τ)) (𝓝[<] T₀) < ⊤ :=
    lt_top_iff_ne_top.mpr (hnob hT₀)
  let L := Filter.limsup (fun τ ↦ ENNReal.ofReal (spatialSupNorm u τ)) (𝓝[<] T₀)
  let B : ℝ := L.toReal + 1
  have hLB : L < ENNReal.ofReal B := by
    calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hlt.ne).symm
      _ < ENNReal.ofReal B :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
            (by dsimp [B]; linarith)
  have hev : ∀ᶠ τ in 𝓝[<] T₀, ENNReal.ofReal (spatialSupNorm u τ) < ENNReal.ofReal B :=
    Filter.eventually_lt_of_limsup_lt hLB
  rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset] at hev
  obtain ⟨t₁, ht₁_lt, ht₁_sub⟩ := hev
  let tcut : ℝ := max 0 t₁
  have htcut_nn : 0 ≤ tcut := le_max_left 0 t₁
  have htcut_lt : tcut < T₀ := max_lt hT₀ ht₁_lt
  have hsup_cont : ContinuousOn (spatialSupNorm u) (Set.Ico 0 T₀) := by
    rw [← timeInterval_ofReal T₀]
    exact continuousOn_spatialSupNorm (by rwa [← stripDomain_def])
  obtain ⟨τm, _, hτm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, htcut_nn⟩
    (hsup_cont.mono (Set.Icc_subset_Ico_right htcut_lt))
  refine ⟨max (spatialSupNorm u τm) B, le_trans (spatialSupNorm_nonneg u τm) (le_max_left _ _),
    fun τ hτ ↦ ?_⟩
  by_cases hle : τ ≤ tcut
  · exact (hτm ⟨hτ.1, hle⟩).trans (le_max_left _ _)
  · have hmem : τ ∈ Set.Ico t₁ T₀ := ⟨(le_max_right 0 t₁).trans (not_le.mp hle).le, hτ.2⟩
    have hlt' : ENNReal.ofReal (spatialSupNorm u τ) < ENNReal.ofReal B := ht₁_sub hmem
    exact (((ENNReal.ofReal_lt_ofReal_iff (by dsimp [B]; positivity : 0 < B)).mp hlt').le).trans
      (le_max_right _ _)

/-! ### 2. Local Transfer Lemmas on Sub-Strips -/

/-- Equality of `partialTauOn K₁ u₁` and `partialTauOn K₂ u₂` when `u₁ = u₂` on `K₁ × [0, 1]`. -/
theorem partialTauOn_strip_eq {K₁ K₂ : Set ℝ} (hK₁ : UniqueDiffOn ℝ K₁)
    (hK₂ : UniqueDiffOn ℝ K₂) (hsub : K₁ ⊆ K₂) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (K₂ ×ˢ rodInterval))
    (heq : Set.EqOn u₁ u₂ (K₁ ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ K₁ ×ˢ rodInterval) :
    partialTauOn K₁ u₁ p = partialTauOn K₂ u₂ p := by
  have h1 : partialTauOn K₁ u₁ p = partialTauOn K₁ u₂ p := by
    rw [partialTauOn_def, partialTauOn_def]
    exact derivWithin_congr (fun τ hτ ↦ heq ⟨hτ, hp.2⟩) (heq hp)
  rw [h1]
  exact partialTauOn_mono hK₁ hK₂ hsub hu₂ hp

/-- Equality of `partialLambda u₁` and `partialLambda u₂` when `u₁ = u₂` on `K₁ × [0, 1]`. -/
theorem partialLambda_strip_eq {K₁ : Set ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (heq : Set.EqOn u₁ u₂ (K₁ ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ K₁ ×ˢ rodInterval) :
    partialLambda u₁ p = partialLambda u₂ p := by
  rw [partialLambda_def, partialLambda_def]
  exact derivWithin_congr (fun y hy ↦ heq ⟨hp.1, hy⟩) (heq hp)

/-- Equality of second time partial derivatives when `u₁ = u₂` on `K₁ × [0, 1]` and `u₂` is `C^2`.
-/
theorem partialTauSqOn_strip_eq {K₁ K₂ : Set ℝ} (hK₁ : UniqueDiffOn ℝ K₁)
    (hK₂ : UniqueDiffOn ℝ K₂) (hsub : K₁ ⊆ K₂) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 2 u₂ (K₂ ×ˢ rodInterval))
    (heq : Set.EqOn u₁ u₂ (K₁ ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ K₁ ×ˢ rodInterval) :
    partialTauSqOn K₁ u₁ p = partialTauSqOn K₂ u₂ p := by
  have hcongr : Set.EqOn (partialTauOn K₁ u₁) (partialTauOn K₂ u₂) (K₁ ×ˢ rodInterval) :=
    fun q hq ↦ partialTauOn_strip_eq hK₁ hK₂ hsub (hu₂.of_le one_le_two) heq hq
  have h1 : partialTauSqOn K₁ u₁ p = partialTauOn K₁ (partialTauOn K₂ u₂) p := by
    rw [partialTauSqOn_def, partialTauOn_def, partialTauOn_def]
    exact derivWithin_congr (fun τ hτ ↦ hcongr ⟨hτ, hp.2⟩) (hcongr hp)
  have hu2_1 : ContDiffOn ℝ 1 u₂ (K₂ ×ˢ rodInterval) := hu₂.of_le one_le_two
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u₂ (K₂ ×ˢ rodInterval)) (K₂ ×ˢ rodInterval) :=
    hu₂.fderivWithin (hK₂.prod uniqueDiffOn_rodInterval) (m := 1) (by norm_num)
  have ht2 : ContDiffOn ℝ 1 (partialTauOn K₂ u₂) (K₂ ×ˢ rodInterval) :=
    (hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hq ↦ partialTauOn_eq_fderivWithin hK₂ hu2_1 hq
  rw [h1, partialTauSqOn_def]
  exact partialTauOn_mono hK₁ hK₂ hsub ht2 hp

/-- Any compact strip `[0, τ₁] × [0, 1]` contains a `stripDomain T` neighborhood around points
with `p.1 < τ₁`. -/
theorem compactStrip_mem_nhdsWithin_stripDomain {T : ℝ≥0∞} {τ₁ : ℝ} {p : ℝ × ℝ}
    (hp_lt : p.1 < τ₁) :
    compactStrip 0 τ₁ ∈ 𝓝[stripDomain T] p := by
  refine mem_nhdsWithin.mpr ⟨Set.Iio τ₁ ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
    ⟨hp_lt, trivial⟩, fun q ⟨hq1, hqS⟩ ↦ ?_⟩
  have hqm := mem_stripDomain_iff.mp hqS
  exact mem_compactStrip_iff.mpr ⟨⟨(mem_timeInterval_iff.mp hqm.1).1, hq1.1.le⟩, hqm.2⟩

/-- For `T' ≤ T`, `stripDomain T'` is a neighborhood inside `stripDomain T` around any point with
`p.1 ∈ timeInterval T'`. -/
theorem stripDomain_mem_nhdsWithin_stripDomain {T' T : ℝ≥0∞} {p : ℝ × ℝ}
    (hp' : p.1 ∈ timeInterval T') :
    stripDomain T' ∈ 𝓝[stripDomain T] p := by
  have hp_mem := mem_timeInterval_iff.mp hp'
  obtain ⟨τcut, hτcut_lt, hτcut_T'⟩ : ∃ τcut : ℝ, p.1 < τcut ∧ τcut ∈ timeInterval T' := by
    rcases eq_or_ne T' ⊤ with rfl | hne
    · exact ⟨p.1 + 1, by linarith, by simp; linarith [hp_mem.1]⟩
    · have hTeq : T' = ENNReal.ofReal T'.toReal := (ENNReal.ofReal_toReal hne).symm
      rw [hTeq, timeInterval_ofReal] at hp' ⊢
      exact ⟨(p.1 + T'.toReal) / 2, by linarith [hp'.2],
        ⟨by linarith [hp'.1, hp'.2], by linarith [hp'.2]⟩⟩
  refine mem_nhdsWithin.mpr ⟨Set.Iio τcut ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
    ⟨hτcut_lt, trivial⟩, fun q ⟨hq1, hqS⟩ ↦ ?_⟩
  have hqm := mem_stripDomain_iff.mp hqS
  exact mem_stripDomain_iff.mpr ⟨Icc_subset_timeInterval hτcut_T'
    ⟨(mem_timeInterval_iff.mp hqm.1).1, hq1.1.le⟩, hqm.2⟩

end Papers.arxiv_2507_21227
