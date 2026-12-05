module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.LyapunovFixedPoint

/-!
# Coupled Operator Lyapunov Integral Equations (`\eqref{7bis}`)

Formalizes the Collatz fixed-point solution triple and analytical estimates for the coupled
operator Lyapunov system (`\eqref{7bis}`, `\eqref{A1-A2}`, `\eqref{h11}`–`\eqref{h12}`,
`\eqref{lower-bound-for-Pii}`, `main.tex` lines 335–446) of Atamas, Dashkovskiy, and Slynko
(`arXiv:2503.09471v1`):
* Construction of the coupled operator Lyapunov triple `lyapunovOp11`, `lyapunovOp22`,
  `lyapunovOp12` on `[t₀, ∞)` via Collatz's generalized Banach fixed-point theorem
  (`IsCollatzContraction.fixedPoint`), proving:
  1. the coupled integral equations `\eqref{7bis}` (`lyapunovOp11_eq_integral`,
     `lyapunovOp22_eq_integral`, `lyapunovOp12_eq_integral`);
  2. continuity on `[t₀, ∞)` (`continuousOn_lyapunovOp11`, `continuousOn_lyapunovOp22`,
     `continuousOn_lyapunovOp12`);
  3. cone positivity on `[t₀, ∞)` (`isConePositiveOp_lyapunovOp11`, `isConePositiveOp_lyapunovOp22`,
     `isConePositiveOp_lyapunovOp12`);
  4. operator norm upper bounds `\eqref{h11}`, `\eqref{h22}`, `\eqref{h12}` (`norm_lyapunovOp11_le`,
     `norm_lyapunovOp22_le`, `norm_lyapunovOp12_le`);
  5. coercive quadratic lower bounds `\eqref{lower-bound-for-Pii}` (`lyapunovOp11_inner_ge`,
     `lyapunovOp22_inner_ge`).

## Main declarations

* `Papers.arxiv_2503_09471.IsIntegralGainAdmissible`,
  `Papers.arxiv_2503_09471.lyapunovOp11`, `Papers.arxiv_2503_09471.lyapunovOp22`,
  `Papers.arxiv_2503_09471.lyapunovOp12`.

## Source correspondence

* `main.tex` lines 335–446 (`\eqref{7bis}`, `\eqref{A1-A2}`, `\eqref{lower-bound-for-Pii}`):
  `IsIntegralGainAdmissible`, `lyapunovOp11`, `lyapunovOp22`, `lyapunovOp12`, and their
  integral-equation, continuity, cone-positivity, upper-bound, and coercivity theorems.

## Formalization notes

* In `main.tex` lines 271–273 and 410–425, the componentwise adjugate coefficients swap
  `1 - \pi_{22}(t_0)` with `1 - \pi_{11}(t_0)`; `norm_lyapunovOp11_le` and
  `norm_lyapunovOp22_le` bound `lyapunovOp11` and `lyapunovOp22` by the exact adjugate bounds
  `hDiag₁` and `hDiag₂`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

section CoupledOperators

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private noncomputable def lyapunovFixedPoint
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ : ℝ) :
    (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂)) := by
  classical
  exact if h : ∃ u, collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ u = u then h.choose else 0

/-- Diagonal Lyapunov operator `P₁₁(t)` for `t ≥ t₀` solving `\eqref{7bis}` via Collatz's
generalized Banach fixed-point theorem. -/
noncomputable def lyapunovOp11
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ t : ℝ) : H₁ →L[ℝ] H₁ :=
  unscaleOp ω₁ t₀ (lyapunovFixedPoint q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀).1 t

/-- Diagonal Lyapunov operator `P₂₂(t)` for `t ≥ t₀` solving `\eqref{7bis}` via Collatz's
generalized Banach fixed-point theorem. -/
noncomputable def lyapunovOp22
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ t : ℝ) : H₂ →L[ℝ] H₂ :=
  unscaleOp ω₂ t₀ (lyapunovFixedPoint q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀).2 t

/-- Off-diagonal Lyapunov operator `P₁₂(t)` for `t ≥ t₀` defined from `(P₁₁, P₂₂)` via the
third equation of `\eqref{7bis}`. -/
noncomputable def lyapunovOp12
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ t : ℝ) : H₂ →L[ℝ] H₁ :=
  offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
    (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)
    (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) t

private lemma lyapunovFixedPoint_eq {q₁ q₂ ω₁ ω₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂} {t₀ : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : IsCollatzContraction M (collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)) :
    lyapunovFixedPoint q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ = hT.fixedPoint := by
  classical
  have hex : ∃ u, collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ u = u :=
    ⟨hT.fixedPoint, hT.apply_fixedPoint⟩
  dsimp only [lyapunovFixedPoint]
  split_ifs with h
  · exact hT.eq_fixedPoint_of_isFixedPt h.choose_spec
  · exact False.elim (h hex)

theorem continuousOn_lyapunovOp11 {τ t₀ : ℝ}
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (ht₀ : τ ≤ t₀) :
    ContinuousOn (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) (Ici t₀) :=
  continuousOn_unscaleOp (isAdmissibleWeight_mono ht₀ hω₁) _

theorem continuousOn_lyapunovOp22 {τ t₀ : ℝ}
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀) :
    ContinuousOn (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) (Ici t₀) :=
  continuousOn_unscaleOp (isAdmissibleWeight_mono ht₀ hω₂) _

theorem integrableOn_lyapunov12_integrand {τ t₀ : ℝ}
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀) :
    ∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₁₂ s +
        (A₂₁ s).adjoint ∘L lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume :=
  (offDiagLyapunovInt_props_weighted (h₁₁.mono_tau ht₀) (h₁₂.mono_tau ht₀) (h₂₁.mono_tau ht₀)
    (h₂₂.mono_tau ht₀) (isDecoupledEvolutionBound_mono ht₀ hB₁)
    (isDecoupledEvolutionBound_mono ht₀ hB₂) (continuousOn_lyapunovOp11 _ _ _ _ _ _ _ _ hω₁ ht₀)
    (continuousOn_lyapunovOp22 _ _ _ _ _ _ _ _ hω₂ ht₀)
    (fun _ hs ↦ norm_unscaleOp_le (isAdmissibleWeight_mono ht₀ hω₁) _ hs)
    (fun _ hs ↦ norm_unscaleOp_le (isAdmissibleWeight_mono ht₀ hω₂) _ hs)
    hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1).1

theorem continuousOn_lyapunovOp12 {τ t₀ : ℝ}
    {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀) :
    ContinuousOn (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) (Ici t₀) :=
  (offDiagLyapunovInt_props_weighted (h₁₁.mono_tau ht₀) (h₁₂.mono_tau ht₀) (h₂₁.mono_tau ht₀)
    (h₂₂.mono_tau ht₀) (isDecoupledEvolutionBound_mono ht₀ hB₁)
    (isDecoupledEvolutionBound_mono ht₀ hB₂) (continuousOn_lyapunovOp11 _ _ _ _ _ _ _ _ hω₁ ht₀)
    (continuousOn_lyapunovOp22 _ _ _ _ _ _ _ _ hω₂ ht₀)
    (fun _ hs ↦ norm_unscaleOp_le (isAdmissibleWeight_mono ht₀ hω₁) _ hs)
    (fun _ hs ↦ norm_unscaleOp_le (isAdmissibleWeight_mono ht₀ hω₂) _ hs)
    hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1).2.1

theorem lyapunovOp12_eq_integral
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂) (t₀ t : ℝ) :
    lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t =
      ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₁₂ s +
          (A₂₁ s).adjoint ∘L lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s) ∘L
        evolutionOp A₂₂ s t := by
  rw [lyapunovOp12, offDiagLyapunovInt_eq_integral]

section FixedPointAPIs

variable {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
  (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
private lemma lyapunovFixedPoint_spec :
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (q₁ s • (1 : H₁ →L[ℝ] H₁) + lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint) ∘L
      evolutionOp A₁₁ s t) (Ioi t) volume) ∧
    (∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₂₂ s t).adjoint ∘L
      (q₂ s • (1 : H₂ →L[ℝ] H₂) + (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
        (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume) ∧
    (∀ t : ℝ, t₀ ≤ t → lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t =
      ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (q₁ s • (1 : H₁ →L[ℝ] H₁) + lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
          (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint) ∘L
        evolutionOp A₁₁ s t) ∧
    (∀ t : ℝ, t₀ ≤ t → lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t =
      ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
        (q₂ s • (1 : H₂ →L[ℝ] H₂) +
          (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
          (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s) ∘L
        evolutionOp A₂₂ s t) ∧
    (∀ t : ℝ, t₀ ≤ t → ‖lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t) ∧
    (∀ t : ℝ, t₀ ≤ t → ‖lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t) := by
  obtain ⟨hA₁₁, hA₂₂, hA₁₂, hA₂₁, hB₁', hB₂', hq₁', hq₂', hω₁', hω₂'⟩ :=
    restrict_admissible_data h₁₁ h₂₂ h₁₂ h₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀
  have hT := isCollatzContraction_collatzLyapunovOp_loc h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ
  set u := lyapunovFixedPoint q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀
  have hfix : collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ u = u := by
    dsimp [u]; rw [lyapunovFixedPoint_eq hT, hT.apply_fixedPoint]
  obtain ⟨hiu₁, _, _, hbu₁⟩ := diagUncoupledInt_props hA₁₁ hB₁' hq₁' hω₁'
    hadm.2.2.1 hadm.2.2.2.2.1
  obtain ⟨hiu₂, _, _, hbu₂⟩ := diagUncoupledInt_props hA₂₂ hB₂' hq₂' hω₂'
    hadm.2.2.2.1 hadm.2.2.2.2.2.1
  have huc₁ := continuousOn_unscaleOp hω₁' u.1; have huc₂ := continuousOn_unscaleOp hω₂' u.2
  have hub₁ : ∀ s : ℝ, t₀ ≤ s → ‖unscaleOp ω₁ t₀ u.1 s‖ ≤ ‖u.1‖ / ω₁ s :=
    fun _ hs ↦ norm_unscaleOp_le hω₁' u.1 hs
  have hub₂ : ∀ s : ℝ, t₀ ≤ s → ‖unscaleOp ω₂ t₀ u.2 s‖ ≤ ‖u.2‖ / ω₂ s :=
    fun _ hs ↦ norm_unscaleOp_le hω₂' u.2 hs
  obtain ⟨hic₁, _, _⟩ := diagCouplingInt₁_props (norm_nonneg u.1) (norm_nonneg u.2)
    hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hω₁' hadm huc₁ huc₂ hub₁ hub₂
  obtain ⟨hic₂, _, _⟩ := diagCouplingInt₂_props (norm_nonneg u.1) (norm_nonneg u.2)
    hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hω₂' hadm huc₁ huc₂ hub₁ hub₂
  have hP₁₂_eq : offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂ (unscaleOp ω₁ t₀ u.1) (unscaleOp ω₂ t₀ u.2) =
      lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ := rfl
  have hsplit₁ (t s : ℝ) : (evolutionOp A₁₁ s t).adjoint ∘L
        (q₁ s • (1 : H₁ →L[ℝ] H₁) + lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
          (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint) ∘L
        evolutionOp A₁₁ s t =
      q₁ s • ((evolutionOp A₁₁ s t).adjoint ∘L evolutionOp A₁₁ s t) +
        (evolutionOp A₁₁ s t).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
            (unscaleOp ω₁ t₀ u.1) (unscaleOp ω₂ t₀ u.2) s ∘L A₂₁ s +
          (A₂₁ s).adjoint ∘L (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
            (unscaleOp ω₁ t₀ u.1) (unscaleOp ω₂ t₀ u.2) s).adjoint) ∘L
          evolutionOp A₁₁ s t := by
    rw [hP₁₂_eq]; ext x; simp [ContinuousLinearMap.comp_apply]; abel
  have hsplit₂ (t s : ℝ) : (evolutionOp A₂₂ s t).adjoint ∘L
        (q₂ s • (1 : H₂ →L[ℝ] H₂) +
          (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
          (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s) ∘L
        evolutionOp A₂₂ s t =
      q₂ s • ((evolutionOp A₂₂ s t).adjoint ∘L evolutionOp A₂₂ s t) +
        (evolutionOp A₂₂ s t).adjoint ∘L ((A₁₂ s).adjoint ∘L offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
            (unscaleOp ω₁ t₀ u.1) (unscaleOp ω₂ t₀ u.2) s +
          (offDiagLyapunovInt A₁₁ A₁₂ A₂₁ A₂₂
            (unscaleOp ω₁ t₀ u.1) (unscaleOp ω₂ t₀ u.2) s).adjoint ∘L A₁₂ s) ∘L
          evolutionOp A₂₂ s t := by
    rw [hP₁₂_eq]; ext x; simp [ContinuousLinearMap.comp_apply]; abel
  have hcl (W t) :=
    collatzLyapunovOp_apply hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hq₁' hq₂' hω₁' hω₂' hadm W t
  have hb₁ : ‖(collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ 0).1‖ ≤
      weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ :=
    (BoundedContinuousFunction.norm_le ((mul_nonneg (hω₁'.2 t₀ le_rfl).le
      (norm_nonneg _)).trans (hbu₁ t₀ le_rfl))).mpr fun t ↦ by
      rw [(hcl 0 t).1, Prod.fst_zero, Prod.snd_zero, diagCouplingInt₁_unscaleOp_zero,
        add_zero, norm_smul, Real.norm_of_nonneg (hω₁'.2 t.1 t.2).le]; exact hbu₁ t.1 t.2
  have hb₂ : ‖(collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ 0).2‖ ≤
      weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ :=
    (BoundedContinuousFunction.norm_le ((mul_nonneg (hω₂'.2 t₀ le_rfl).le
      (norm_nonneg _)).trans (hbu₂ t₀ le_rfl))).mpr fun t ↦ by
      rw [(hcl 0 t).2, Prod.fst_zero, Prod.snd_zero, diagCouplingInt₂_unscaleOp_zero,
        add_zero, norm_smul, Real.norm_of_nonneg (hω₂'.2 t.1 t.2).le]; exact hbu₂ t.1 t.2
  have hnorm_fp := hT.norm_fixedPoint_le hb₁ hb₂
  rw [← lyapunovFixedPoint_eq hT] at hnorm_fp
  refine ⟨fun t ht ↦ IntegrableOn.congr_fun ((hiu₁ t ht).add (hic₁ t ht))
      (fun s _ ↦ by simpa only [Pi.add_apply] using (hsplit₁ t s).symm) measurableSet_Ioi,
    fun t ht ↦ IntegrableOn.congr_fun ((hiu₂ t ht).add (hic₂ t ht))
      (fun s _ ↦ by simpa only [Pi.add_apply] using (hsplit₂ t s).symm) measurableSet_Ioi,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h_at := (congrArg (fun x ↦ x.1 ⟨t, ht⟩) hfix).symm.trans (hcl u ⟨t, ht⟩).1
    rw [lyapunovOp11, unscaleOp_of_le ω₁ u.1 ht, h_at, inv_smul_smul₀ (hω₁'.2 t ht).ne',
      diagUncoupledInt_add_diagCouplingInt₁ (hiu₁ t ht) (hic₁ t ht), hP₁₂_eq]
  · have h_at := (congrArg (fun x ↦ x.2 ⟨t, ht⟩) hfix).symm.trans (hcl u ⟨t, ht⟩).2
    rw [lyapunovOp22, unscaleOp_of_le ω₂ u.2 ht, h_at, inv_smul_smul₀ (hω₂'.2 t ht).ne',
      diagUncoupledInt_add_diagCouplingInt₂ (hiu₂ t ht) (hic₂ t ht), hP₁₂_eq]
  · rw [lyapunovOp11, hDiag₁_def]
    calc ‖unscaleOp ω₁ t₀ u.1 t‖ ≤ ‖u.1‖ / ω₁ t := norm_unscaleOp_le hω₁' u.1 ht
      _ ≤ _ := div_le_div_of_nonneg_right hnorm_fp.1 (hω₁'.2 t ht).le
      _ = _ := by rw [div_div, mul_comm (1 - _ + _) (ω₁ t), ← div_div]; ring
  · rw [lyapunovOp22, hDiag₂_def]
    calc ‖unscaleOp ω₂ t₀ u.2 t‖ ≤ ‖u.2‖ / ω₂ t := norm_unscaleOp_le hω₂' u.2 ht
      _ ≤ _ := div_le_div_of_nonneg_right hnorm_fp.2 (hω₂'.2 t ht).le
      _ = _ := by rw [div_div, mul_comm (1 - _ + _) (ω₂ t), ← div_div]; ring

theorem integrableOn_lyapunov11_integrand :
    ∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₁₁ s t).adjoint ∘L
      (q₁ s • (1 : H₁ →L[ℝ] H₁) + lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
        (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint) ∘L
      evolutionOp A₁₁ s t) (Ioi t) volume :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).1

theorem integrableOn_lyapunov22_integrand :
    ∀ t : ℝ, t₀ ≤ t → IntegrableOn (fun s ↦ (evolutionOp A₂₂ s t).adjoint ∘L
      (q₂ s • (1 : H₂ →L[ℝ] H₂) + (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
        (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s) ∘L
      evolutionOp A₂₂ s t) (Ioi t) volume :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).2.1

/-- First integral equation of `\eqref{7bis}` satisfied by `lyapunovOp11`. -/
theorem lyapunovOp11_eq_integral :
    ∀ t : ℝ, t₀ ≤ t → lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t =
      ∫ s in Ioi t, (evolutionOp A₁₁ s t).adjoint ∘L
        (q₁ s • (1 : H₁ →L[ℝ] H₁) + lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
          (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint) ∘L
        evolutionOp A₁₁ s t :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).2.2.1

/-- Second integral equation of `\eqref{7bis}` satisfied by `lyapunovOp22`. -/
theorem lyapunovOp22_eq_integral :
    ∀ t : ℝ, t₀ ≤ t → lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t =
      ∫ s in Ioi t, (evolutionOp A₂₂ s t).adjoint ∘L
        (q₂ s • (1 : H₂ →L[ℝ] H₂) +
          (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
          (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s) ∘L
        evolutionOp A₂₂ s t :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).2.2.2.1

/-- Operator norm bound `\eqref{h11}` for `lyapunovOp11`. -/
theorem norm_lyapunovOp11_le :
    ∀ t : ℝ, t₀ ≤ t → ‖lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).2.2.2.2.1

/-- Operator norm bound `\eqref{h22}` for `lyapunovOp22`. -/
theorem norm_lyapunovOp22_le :
    ∀ t : ℝ, t₀ ≤ t → ‖lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  (lyapunovFixedPoint_spec h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ).2.2.2.2.2

/-- Operator norm bound `\eqref{h12}` for `lyapunovOp12`. -/
theorem norm_lyapunovOp12_le :
    ∀ t : ℝ, t₀ ≤ t → ‖lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  (offDiagLyapunovInt_props (h₁₁.mono_tau ht₀) (h₁₂.mono_tau ht₀) (h₂₁.mono_tau ht₀)
    (h₂₂.mono_tau ht₀) (isDecoupledEvolutionBound_mono ht₀ hB₁)
    (isDecoupledEvolutionBound_mono ht₀ hB₂) (continuousOn_lyapunovOp11 _ _ _ _ _ _ _ _ hω₁ ht₀)
    (continuousOn_lyapunovOp22 _ _ _ _ _ _ _ _ hω₂ ht₀)
    (norm_lyapunovOp11_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ)
    (norm_lyapunovOp22_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ)
    hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2.2

end FixedPointAPIs

private lemma coercive_quad_integral_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ t₀ t : ℝ} {q α β γ δ : ℝ → ℝ}
    {A : ℝ → H →L[ℝ] H} {K : ProperCone ℝ H} (hW : IsWazewskiSystem τ A K)
    (hB : IsDecoupledEvolutionBound τ A α β γ δ) (hq : IsAdmissibleWeight τ q)
    (ht₀ : τ ≤ t₀) (ht : t₀ ≤ t) {mid : ℝ → H →L[ℝ] H}
    (hint_qd : IntegrableOn (fun s ↦ q s * δ s ^ 2) (Ioi t) volume)
    (hint : IntegrableOn (fun s ↦ (evolutionOp A s t).adjoint ∘L
      (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) (Ioi t) volume)
    {x : H} (hcoup : ∀ᵐ s ∂volume.restrict (Ioi t),
      0 ≤ ⟪evolutionOp A s t x, mid s (evolutionOp A s t x)⟫_ℝ) :
    phiWeight q γ δ t * ‖x‖ ^ 2 ≤ ⟪x, (∫ s in Ioi t, (evolutionOp A s t).adjoint ∘L
      (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) x⟫_ℝ := by
  let φ : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ H x).comp (ContinuousLinearMap.apply ℝ H x)
  have hev : (∫ s in Ioi t, ⟪x, ((evolutionOp A s t).adjoint ∘L
      (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) x⟫_ℝ) =
      ⟪x, (∫ s in Ioi t, (evolutionOp A s t).adjoint ∘L
        (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) x⟫_ℝ := φ.integral_comp_comm hint
  rw [← hev, phiWeight_def]
  have hdom : IntegrableOn (fun s ↦ γ t ^ 2 * (q s * δ s ^ 2) * ‖x‖ ^ 2) (Ioi t) volume :=
    ((hint_qd.const_mul (γ t ^ 2)).mul_const (‖x‖ ^ 2))
  have hpt : ∀ᵐ s ∂volume.restrict (Ioi t),
      γ t ^ 2 * (q s * δ s ^ 2) * ‖x‖ ^ 2 ≤ ⟪x, ((evolutionOp A s t).adjoint ∘L
        (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) x⟫_ℝ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hcoup] with s (hs : t < s) hc
    have hτt := ht₀.trans ht; have hτs := hτt.trans hs.le
    set y := evolutionOp A s t x
    have hsplit : ⟪x, ((evolutionOp A s t).adjoint ∘L
          (q s • (1 : H →L[ℝ] H) + mid s) ∘L evolutionOp A s t) x⟫_ℝ =
        q s * ‖y‖ ^ 2 + ⟪y, mid s y⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        smul_apply, one_apply_eq_self, map_add, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rfl
    have hγt := (hB.2.2.2.2.1 t hτt).2.2.1
    have hδs := (hB.2.2.2.2.1 s hτs).2.2.2
    have hsq : (γ t * δ s * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hB.norm_apply_ge hW.locIntegrable hτt hs.le x) 2
    rw [hsplit]
    calc γ t ^ 2 * (q s * δ s ^ 2) * ‖x‖ ^ 2
      _ = q s * (γ t * δ s * ‖x‖) ^ 2 := by ring
      _ ≤ q s * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (hq.2 s hτs).le
      _ ≤ q s * ‖y‖ ^ 2 + ⟪y, mid s y⟫_ℝ := le_add_of_nonneg_right hc
  calc γ t ^ 2 * (∫ s in Ioi t, q s * δ s ^ 2) * ‖x‖ ^ 2
    _ = ∫ s in Ioi t, γ t ^ 2 * (q s * δ s ^ 2) * ‖x‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul]
    _ ≤ _ := integral_mono_ae hdom (φ.integrable_comp hint) hpt

section ConeAndCoercivity

variable {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
  (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
  (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂) (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁)
  (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
  (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

private lemma isClosed_conePositiveOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (t₀ : ℝ) (K : ProperCone ℝ H) :
    IsClosed {U : Ici t₀ →ᵇ (H →L[ℝ] H) | ∀ t : Ici t₀, IsConePositiveOp K K (U t)} := by
  have heq : {U : Ici t₀ →ᵇ (H →L[ℝ] H) | ∀ t : Ici t₀, IsConePositiveOp K K (U t)} =
      ⋂ t : Ici t₀, ⋂ x ∈ K, {U : Ici t₀ →ᵇ (H →L[ℝ] H) | U t x ∈ K} := by
    ext U; simp only [isConePositiveOp_def, mem_ofPred_eq, mem_iInter]
  rw [heq]; exact isClosed_iInter fun t ↦ isClosed_biInter fun x _ ↦
    K.isClosed.preimage ((ContinuousLinearMap.apply ℝ H x).continuous.comp
      (continuous_eval.comp (continuous_id.prodMk (continuous_const (y := t)))))

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
private lemma isConePositiveOp_lyapunovOp_pair :
    (∀ t : ℝ, t₀ ≤ t → IsConePositiveOp K₁ K₁ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t)) ∧
    (∀ t : ℝ, t₀ ≤ t → IsConePositiveOp K₂ K₂ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t)) := by
  obtain ⟨hA₁₁, hA₂₂, hA₁₂, hA₂₁, hB₁', hB₂', hq₁', hq₂', hω₁', hω₂'⟩ :=
    restrict_admissible_data hW₁.locIntegrable hW₂.locIntegrable h₁₂ h₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀
  have hT := isCollatzContraction_collatzLyapunovOp_loc hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
  let C₁ : Set (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) := {U | ∀ t : Ici t₀, IsConePositiveOp K₁ K₁ (U t)}
  let C₂ : Set (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂)) := {U | ∀ t : Ici t₀, IsConePositiveOp K₂ K₂ (U t)}
  have h0_mem : (0 : (Ici t₀ →ᵇ (H₁ →L[ℝ] H₁)) × (Ici t₀ →ᵇ (H₂ →L[ℝ] H₂))) ∈ C₁ ×ˢ C₂ :=
    ⟨fun _ _ _ ↦ K₁.zero_mem, fun _ _ _ ↦ K₂.zero_mem⟩
  have hmaps : MapsTo (collatzLyapunovOp q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) (C₁ ×ˢ C₂) (C₁ ×ˢ C₂) := by
    rintro ⟨U₁, U₂⟩ ⟨hU₁, hU₂⟩
    have hu₁_pos (s : ℝ) (hs : t₀ ≤ s) : IsConePositiveOp K₁ K₁ (unscaleOp ω₁ t₀ U₁ s) :=
      unscaleOp_of_le ω₁ U₁ hs ▸ (hU₁ ⟨s, hs⟩).smul_of_nonneg (inv_nonneg.mpr (hω₁'.2 s hs).le)
    have hu₂_pos (s : ℝ) (hs : t₀ ≤ s) : IsConePositiveOp K₂ K₂ (unscaleOp ω₂ t₀ U₂ s) :=
      unscaleOp_of_le ω₂ U₂ hs ▸ (hU₂ ⟨s, hs⟩).smul_of_nonneg (inv_nonneg.mpr (hω₂'.2 s hs).le)
    have huc₁ := continuousOn_unscaleOp hω₁' U₁; have huc₂ := continuousOn_unscaleOp hω₂' U₂
    have hub₁ : ∀ s : ℝ, t₀ ≤ s → ‖unscaleOp ω₁ t₀ U₁ s‖ ≤ ‖U₁‖ / ω₁ s :=
      fun _ hs ↦ norm_unscaleOp_le hω₁' U₁ hs
    have hub₂ : ∀ s : ℝ, t₀ ≤ s → ‖unscaleOp ω₂ t₀ U₂ s‖ ≤ ‖U₂‖ / ω₂ s :=
      fun _ hs ↦ norm_unscaleOp_le hω₂' U₂ hs
    have hp₁₂_int := (offDiagLyapunovInt_props_weighted hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂'
      huc₁ huc₂ hub₁ hub₂ hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1).1
    have hp₁₂_pos (s : ℝ) (hs : t₀ ≤ s) := isConePositiveOp_offDiagLyapunovInt hW₁ hW₂ hpos₁₂
      hpos₂₁ ht₀ hu₁_pos hu₂_pos hs (hp₁₂_int s hs)
    obtain ⟨hiu₁, _, _, _⟩ := diagUncoupledInt_props hA₁₁ hB₁' hq₁' hω₁'
      hadm.2.2.1 hadm.2.2.2.2.1
    obtain ⟨hiu₂, _, _, _⟩ := diagUncoupledInt_props hA₂₂ hB₂' hq₂' hω₂'
      hadm.2.2.2.1 hadm.2.2.2.2.2.1
    obtain ⟨hic₁, _, _⟩ := diagCouplingInt₁_props (norm_nonneg U₁) (norm_nonneg U₂)
      hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hω₁' hadm huc₁ huc₂ hub₁ hub₂
    obtain ⟨hic₂, _, _⟩ := diagCouplingInt₂_props (norm_nonneg U₁) (norm_nonneg U₂)
      hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂' hω₂' hadm huc₁ huc₂ hub₁ hub₂
    have hcl (t) := collatzLyapunovOp_apply hA₁₁ hA₁₂ hA₂₁ hA₂₂ hB₁' hB₂'
      hq₁' hq₂' hω₁' hω₂' hadm (U₁, U₂) t
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hc_pos := diagCouplingInt₁_conePos hW₁ hW₂ hpos₂₁ ht₀ hp₁₂_pos t.2 (hic₁ t.1 t.2)
      rw [(hcl t).1]
      exact ((diagUncoupledInt_conePos hW₁ hq₁' ht₀ t.2 (hiu₁ t.1 t.2)).add hc_pos).smul_of_nonneg
        (hω₁'.2 t.1 t.2).le
    · have hc_pos := diagCouplingInt₂_conePos hW₁ hW₂ hpos₁₂ ht₀ hp₁₂_pos t.2 (hic₂ t.1 t.2)
      rw [(hcl t).2]
      exact ((diagUncoupledInt_conePos hW₂ hq₂' ht₀ t.2 (hiu₂ t.1 t.2)).add hc_pos).smul_of_nonneg
        (hω₂'.2 t.1 t.2).le
  have hmem := hT.fixedPoint_mem_prod_of_isClosed
    (isClosed_conePositiveOp t₀ K₁) (isClosed_conePositiveOp t₀ K₂) h0_mem hmaps
  rw [← lyapunovFixedPoint_eq hT] at hmem
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [lyapunovOp11, unscaleOp_of_le ω₁ _ ht]
    exact (hmem.1 ⟨t, ht⟩).smul_of_nonneg (inv_nonneg.mpr (hω₁'.2 t ht).le)
  · rw [lyapunovOp22, unscaleOp_of_le ω₂ _ ht]
    exact (hmem.2 ⟨t, ht⟩).smul_of_nonneg (inv_nonneg.mpr (hω₂'.2 t ht).le)

attribute [irreducible] lyapunovOp11 lyapunovOp22 lyapunovOp12

/-- Cone positivity `P₁₁(t)(K₁) ⊆ K₁` for `t ≥ t₀`. -/
theorem isConePositiveOp_lyapunovOp11 :
    ∀ t : ℝ, t₀ ≤ t → IsConePositiveOp K₁ K₁ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) :=
  (isConePositiveOp_lyapunovOp_pair hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ).1

/-- Cone positivity `P₂₂(t)(K₂) ⊆ K₂` for `t ≥ t₀`. -/
theorem isConePositiveOp_lyapunovOp22 :
    ∀ t : ℝ, t₀ ≤ t → IsConePositiveOp K₂ K₂ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) :=
  (isConePositiveOp_lyapunovOp_pair hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ).2

/-- Cone positivity `P₁₂(t)(K₂) ⊆ K₁` for `t ≥ t₀`. -/
theorem isConePositiveOp_lyapunovOp12 :
    ∀ t : ℝ, t₀ ≤ t → IsConePositiveOp K₂ K₁ (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := by
  obtain ⟨hp₁₁, hp₂₂⟩ := isConePositiveOp_lyapunovOp_pair hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
  have hint := integrableOn_lyapunov12_integrand hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hω₁ hω₂ ht₀ hadm
  intro t ht
  rw [lyapunovOp12_eq_integral, ← offDiagLyapunovInt_eq_integral]
  exact isConePositiveOp_offDiagLyapunovInt hW₁ hW₂ hpos₁₂ hpos₂₁ ht₀ hp₁₁ hp₂₂ ht (hint t ht)

/-- Coercive quadratic lower bound `\eqref{lower-bound-for-Pii}` on `K₁`:
`φ₁(t) ‖x₁‖² ≤ ⟪x₁, P₁₁(t) x₁⟫` for `x₁ ∈ K₁` and `t ≥ t₀`. -/
theorem lyapunovOp11_inner_ge {t : ℝ} (ht : t₀ ≤ t) {x₁ : H₁} (hx₁ : x₁ ∈ K₁) :
    phiWeight q₁ γ₁ δ₁ t * ‖x₁‖ ^ 2 ≤
      ⟪x₁, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x₁⟫_ℝ := by
  rw [lyapunovOp11_eq_integral hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht]
  have hp₁₂ := isConePositiveOp_lyapunovOp12 hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂
    hω₁ hω₂ ht₀ hadm hρ
  let mid : ℝ → H₁ →L[ℝ] H₁ := fun s ↦
    lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s ∘L A₂₁ s +
      (A₂₁ s).adjoint ∘L (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint
  have hint₁₁ := integrableOn_lyapunov11_integrand hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  simp_rw [add_assoc] at hint₁₁ ⊢
  refine coercive_quad_integral_ge (mid := mid) hW₁ hB₁ hq₁ ht₀ ht (hadm.1 t ht) hint₁₁ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₀.trans (ht.trans hs.le)) hpos₂₁]
    with s (hs : t < s) hp₂₁_s
  set y := evolutionOp A₁₁ s t x₁
  have hyK : y ∈ K₁ := hW₁.evolutionOp_pos (ht₀.trans ht) hs.le x₁ hx₁
  have h1 : ⟪y, mid s y⟫_ℝ =
      2 * ⟪y, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s (A₂₁ s y)⟫_ℝ := by
    simp only [mid, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm _ y]; ring
  rw [h1]
  have hzK := hp₁₂ s (ht.trans hs.le) (A₂₁ s y) (hp₂₁_s y hyK)
  exact mul_nonneg (by norm_num) (hW₁.isSelfDual.mem_iff_forall_inner_nonneg.mp hyK _ hzK)

/-- Coercive quadratic lower bound `\eqref{lower-bound-for-Pii}` on `K₂`:
`φ₂(t) ‖x₂‖² ≤ ⟪x₂, P₂₂(t) x₂⟫` for `x₂ ∈ K₂` and `t ≥ t₀`. -/
theorem lyapunovOp22_inner_ge {t : ℝ} (ht : t₀ ≤ t) {x₂ : H₂} (hx₂ : x₂ ∈ K₂) :
    phiWeight q₂ γ₂ δ₂ t * ‖x₂‖ ^ 2 ≤
      ⟪x₂, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x₂⟫_ℝ := by
  rw [lyapunovOp22_eq_integral hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht]
  have hp₁₂ := isConePositiveOp_lyapunovOp12 hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂
    hω₁ hω₂ ht₀ hadm hρ
  let mid : ℝ → H₂ →L[ℝ] H₂ := fun s ↦
    (A₁₂ s).adjoint ∘L lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s +
      (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s).adjoint ∘L A₁₂ s
  have hint₂₂ := integrableOn_lyapunov22_integrand hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  simp_rw [add_assoc] at hint₂₂ ⊢
  refine coercive_quad_integral_ge (mid := mid) hW₂ hB₂ hq₂ ht₀ ht (hadm.2.1 t ht) hint₂₂ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₀.trans (ht.trans hs.le)) hpos₁₂]
    with s (hs : t < s) hp₁₂_s
  set y := evolutionOp A₂₂ s t x₂
  have hyK : y ∈ K₂ := hW₂.evolutionOp_pos (ht₀.trans ht) hs.le x₂ hx₂
  have h1 : ⟪y, mid s y⟫_ℝ =
      2 * ⟪A₁₂ s y, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s y⟫_ℝ := by
    simp only [mid, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm _ (A₁₂ s y)]; ring
  rw [h1]
  exact mul_nonneg (by norm_num)
    (hW₁.isSelfDual.mem_iff_forall_inner_nonneg.mp (hp₁₂_s y hyK) _
      (hp₁₂ s (ht.trans hs.le) y hyK))

end ConeAndCoercivity

end CoupledOperators

end Papers.arxiv_2503_09471
