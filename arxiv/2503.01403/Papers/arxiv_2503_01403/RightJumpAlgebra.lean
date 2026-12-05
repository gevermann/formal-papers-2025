module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baki Keskin, "Inverse nodal problems for
   Dirac differential operators with jump condition", arXiv:2503.01403 (v1),
   https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2503_01403.PrincipalAsymptotics

/-!
# Algebraic Jump-Matching Identities ($\sigma^+$ and $w$-Split Terms)

Helper identities for the $\sigma^+$ component and the jump-propagated $w$-expansion on
$[\pi / 2, \pi]$ used in Theorem 1 (`arXiv:2503.01403v1`, equations (11)–(12)).

## Main declarations

- `Papers.«arxiv-2503.01403».right_jump_sp_terms`: algebraic reduction of the $\sigma^+$ terms.
- `Papers.«arxiv-2503.01403».right_jump_sm_wh1_eq`,
  `Papers.«arxiv-2503.01403».right_jump_sm_wh2_eq`: split of the $\sigma^-$ components into a
  shifted `gaugeAsympApprox` from $\pi / 2$ plus explicit remainder exponentials.

## Source correspondence

- Equations (11)–(12) jump matching in Theorem 1:
  `main.tex`, lines 229–257.
-/

open Complex Set

namespace Papers.arxiv_2503_01403

public section

private lemma exp_xmh (μ : ℂ) (x : ℝ) :
    Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.exp (-I * μ * (x : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_xmhp (μ : ℂ) (x : ℝ) :
    Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.exp (I * μ * (x : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_xmh_flip (μ : ℂ) (x : ℝ) :
    Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_xmhp_flip (μ : ℂ) (x : ℝ) :
    Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Algebraic reduction of the $\sigma^+$ terms in the jump-matched asymptotic approximation on
$[\pi / 2, \pi]$. -/
lemma right_jump_sp_terms (L : DiscontinuousDiracProblem) (μ : ℂ) (hμ : μ ≠ 0) (x : ℝ) :
    let w₁₀ : ℂ := Complex.exp (I * (L.θ : ℂ))
    let w₂₀ : ℂ := Complex.exp (-I * (L.θ : ℂ))
    let wh := gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ (Real.pi / 2)
    let rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
    let sp : ℂ := (sigmaPlus L.σ : ℂ)
    let P₁ : ℂ := Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ))
    let P₂ : ℂ := Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ))
    let Q₁ : ℂ := wh.1 - P₁
    let Q₂ : ℂ := wh.2 - P₂
    (Complex.exp (I * (rho L.V x : ℂ)) * (sp *
        (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₁ + Q₁) +
          ((L.m : ℂ) * P₂ / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * (rho L.V x : ℂ)) -
              Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf)) +
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₁)) +
      Complex.exp (-I * (rho L.V x : ℂ)) * (sp *
        (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₂ + Q₂) +
          ((L.m : ℂ) * P₁ / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * (rho L.V x : ℂ)) -
              Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf)) -
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₂))) / 2 =
    sp * (Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) +
      ((L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
        Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) +
      ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) *
        Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ))) ∧
    I * (Complex.exp (I * (rho L.V x : ℂ)) * (sp *
        (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₁ + Q₁) +
          ((L.m : ℂ) * P₂ / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * (rho L.V x : ℂ)) -
              Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf)) +
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₁)) -
      Complex.exp (-I * (rho L.V x : ℂ)) * (sp *
        (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₂ + Q₂) +
          ((L.m : ℂ) * P₁ / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * (rho L.V x : ℂ)) -
              Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf)) -
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₂))) / 2 =
    sp * (Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) -
      ((L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
        Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
      ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) *
        Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ))) := by
  intro w₁₀ w₂₀ wh rhalf sp P₁ P₂ Q₁ Q₂
  have ha_xmh := exp_xmh μ x
  have ha_xmhp := exp_xmhp μ x
  have ha_xmh_flip := exp_xmh_flip μ x
  have ha_xmhp_flip := exp_xmhp_flip μ x
  have hwh1 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₁ + Q₁) +
      ((L.m : ℂ) * P₂ / (2 * μ)) *
        (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V x : ℂ)) -
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf)) +
      (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₁ =
      (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1 := by
    have hPQ : P₁ + Q₁ = wh.1 := by dsimp only [Q₁]; ring
    rw [hPQ]
    dsimp only [gaugeAsympApprox, P₁, P₂, wh, w₁₀, w₂₀, rhalf]
    simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hs1 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
          Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
          Complex.exp (-I * μ * (x : ℂ)) := by
      rw [mul_sub, ← mul_assoc, ha_xmh_flip, ha_xmh]
    have hs2 : Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (-I * (L.θ : ℂ)) *
        (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V x : ℂ)) -
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ))) =
        (Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-2 * I * (rho L.V x : ℂ)) -
          Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ))) *
          Complex.exp (-I * (L.θ : ℂ)) := by
      calc _ = ((Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
              Complex.exp (-2 * I * (rho L.V x : ℂ)) -
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
              Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ))) *
            Complex.exp (-I * (L.θ : ℂ)) := by ring
        _ = _ := by rw [ha_xmhp, ha_xmh_flip]
    have hs3 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ))) =
        Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) := by
      rw [← mul_assoc, ha_xmh]
    have hx_split : (x : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) + ((x - Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hadd1 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ)) +
          ((L.m : ℂ) * Complex.exp (-I * (L.θ : ℂ)) / (2 * μ) *
              (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) +
            I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ) *
              Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (I * (L.θ : ℂ)))) =
        Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) +
          ((L.m : ℂ) * Complex.exp (-I * (L.θ : ℂ)) / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
              Complex.exp (-I * μ * (x : ℂ))) +
          (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) := by
      calc _ = (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (I * (L.θ : ℂ)))) +
              ((L.m : ℂ) * Complex.exp (-I * (L.θ : ℂ)) / (2 * μ)) *
                (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                      Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                    Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)))) +
              (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (I * (L.θ : ℂ)))) := by ring
        _ = _ := by rw [hs3, hs1]; ring
    calc _ = (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ)) +
                ((L.m : ℂ) * Complex.exp (-I * (L.θ : ℂ)) / (2 * μ) *
                    (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                        Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                      Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) +
                  I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ) *
                    Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (I * (L.θ : ℂ))))) +
            ((L.m : ℂ) / (2 * μ)) *
              (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) *
                (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)))) +
            (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
              (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (I * (L.θ : ℂ)))) := by ring
      _ = _ := by rw [hadd1, hs2, hs3, hx_split]; ring
  have hwh2 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * (P₂ + Q₂) +
      ((L.m : ℂ) * P₁ / (2 * μ)) *
        (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V x : ℂ)) -
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf)) -
      (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) * P₂ =
      (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2 := by
    have hPQ : P₂ + Q₂ = wh.2 := by dsimp only [Q₂]; ring
    rw [hPQ]
    dsimp only [gaugeAsympApprox, P₁, P₂, wh, w₁₀, w₂₀, rhalf]
    simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hs1 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
          Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
          Complex.exp (I * μ * (x : ℂ)) := by
      rw [mul_sub, ← mul_assoc, ha_xmhp_flip, ha_xmhp]
    have hs2 : Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (I * (L.θ : ℂ)) *
        (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V x : ℂ)) -
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ))) =
        (Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (2 * I * (rho L.V x : ℂ)) -
          Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ))) *
          Complex.exp (I * (L.θ : ℂ)) := by
      calc _ = ((Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
              Complex.exp (2 * I * (rho L.V x : ℂ)) -
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
              Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ))) *
            Complex.exp (I * (L.θ : ℂ)) := by ring
        _ = _ := by rw [ha_xmh, ha_xmhp_flip]
    have hs3 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ))) =
        Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) := by
      rw [← mul_assoc, ha_xmhp]
    have hx_split : (x : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) + ((x - Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hadd1 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) +
          ((L.m : ℂ) * Complex.exp (I * (L.θ : ℂ)) / (2 * μ) *
              (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) -
            I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ) *
              Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (-I * (L.θ : ℂ)))) =
        Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) +
          ((L.m : ℂ) * Complex.exp (I * (L.θ : ℂ)) / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
                Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
              Complex.exp (I * μ * (x : ℂ))) -
          (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) := by
      calc _ = (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (-I * (L.θ : ℂ)))) +
              ((L.m : ℂ) * Complex.exp (I * (L.θ : ℂ)) / (2 * μ)) *
                (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                      Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                    Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)))) -
              (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
                (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                  (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-I * (L.θ : ℂ)))) := by ring
        _ = _ := by rw [hs3, hs1]; ring
    calc _ = (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) +
                ((L.m : ℂ) * Complex.exp (I * (L.θ : ℂ)) / (2 * μ) *
                    (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                        Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) -
                      Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) -
                  I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ) *
                    Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (-I * (L.θ : ℂ))))) +
            ((L.m : ℂ) / (2 * μ)) *
              (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ)) *
                (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho L.V x : ℂ)) -
                  Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)))) -
            (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
              (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (-I * (L.θ : ℂ)))) := by ring
      _ = _ := by rw [hadd1, hs2, hs3, hx_split]; ring
  obtain ⟨hbt1, hbt2⟩ := backTransform_gaugeAsympApprox_eq L.m L.V μ hμ 0 x w₁₀ w₂₀
  have hA : (Complex.exp (I * (rho L.V 0 : ℂ)) * w₁₀ +
      Complex.exp (-I * (rho L.V 0 : ℂ)) * w₂₀) / 2 = (Real.cos L.θ : ℂ) := by
    simp only [rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, w₁₀, w₂₀]
    have hneg : -I * (L.θ : ℂ) = -(I * (L.θ : ℂ)) := by ring
    rw [hneg, ← complex_cos_real_exp]
  have hB : I * (Complex.exp (I * (rho L.V 0 : ℂ)) * w₁₀ -
      Complex.exp (-I * (rho L.V 0 : ℂ)) * w₂₀) / 2 = -(Real.sin L.θ : ℂ) := by
    simp only [rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, w₁₀, w₂₀]
    rw [complex_sin_real_exp]
    have hneg : -I * (L.θ : ℂ) = -(I * (L.θ : ℂ)) := by ring
    rw [hneg]
    field_simp [Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have hα : μ * ((x - 0 : ℝ) : ℂ) - (rho L.V x : ℂ) + (rho L.V 0 : ℂ) =
      μ * (x : ℂ) - (rho L.V x : ℂ) := by simp
  have hcos_sub : (Real.cos L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) +
      (Real.sin L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) =
      Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
    rw [Complex.cos_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
      Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hsin_sub : (Real.cos L.θ : ℂ) * Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
      (Real.sin L.θ : ℂ) * Complex.cos (μ * (x : ℂ) - (rho L.V x : ℂ)) =
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)) := by
    rw [Complex.sin_sub (μ * (x : ℂ) - (rho L.V x : ℂ)) (L.θ : ℂ),
      Complex.ofReal_cos, Complex.ofReal_sin]; ring
  refine ⟨?_, ?_⟩
  · rw [hwh1, hwh2]
    have hfactor : (Complex.exp (I * (rho L.V x : ℂ)) *
          (sp * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1) +
        Complex.exp (-I * (rho L.V x : ℂ)) *
          (sp * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2)) / 2 =
        sp * ((Complex.exp (I * (rho L.V x : ℂ)) *
              (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1 +
            Complex.exp (-I * (rho L.V x : ℂ)) *
              (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2) / 2) := by ring
    rw [hfactor, hbt1, hA, hB, hα]
    simp only [sub_zero]
    congr 1
    linear_combination hcos_sub + ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * hsin_sub
  · rw [hwh1, hwh2]
    have hfactor : I * (Complex.exp (I * (rho L.V x : ℂ)) *
          (sp * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1) -
        Complex.exp (-I * (rho L.V x : ℂ)) *
          (sp * (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2)) / 2 =
        sp * (I * (Complex.exp (I * (rho L.V x : ℂ)) *
              (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).1 -
            Complex.exp (-I * (rho L.V x : ℂ)) *
              (gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ x).2) / 2) := by ring
    rw [hfactor, hbt2, hA, hB, hα]
    simp only [sub_zero]
    congr 1
    linear_combination hsin_sub - ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * hcos_sub

/-- Rewrites the first $\sigma^-$ component into the $\pi / 2$-propagated `gaugeAsympApprox` plus
explicit remainder exponentials. -/
lemma right_jump_sm_wh1_eq (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) :
    let w₁₀ : ℂ := Complex.exp (I * (L.θ : ℂ))
    let w₂₀ : ℂ := Complex.exp (-I * (L.θ : ℂ))
    let wh := gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ (Real.pi / 2)
    let rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
    let P₁ : ℂ := Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ))
    let P₂ : ℂ := Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ))
    let Q₂ : ℂ := wh.2 - P₂
    let v₁₀ : ℂ := Complex.exp (-2 * I * rhalf) * P₂
    let v₂₀ : ℂ := Complex.exp (2 * I * rhalf) * P₁
    Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (-2 * I * rhalf) * (P₂ + Q₂)) +
      ((L.m : ℂ) * (Complex.exp (2 * I * rhalf) * P₁) / (2 * μ)) *
        (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho L.V x : ℂ)) -
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * I * rhalf)) +
      (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (-2 * I * rhalf) * P₂) =
      (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).1 +
        ((L.m : ℂ) / (2 * μ)) *
          (Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) -
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
          Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) := by
  intro w₁₀ w₂₀ wh rhalf P₁ P₂ Q₂ v₁₀ v₂₀
  have ha_xmh := exp_xmh μ x
  have ha_xmh_flip := exp_xmh_flip μ x
  have hcancel : Complex.exp (-2 * I * rhalf) * Complex.exp (2 * I * rhalf) = 1 := by
    rw [← Complex.exp_add]; simp
  have hs1 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (-2 * I * rhalf) *
        (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
          Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)))) =
      Complex.exp (-I * μ * (x : ℂ)) -
        Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) := by
    calc _ = (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            (Complex.exp (-2 * I * rhalf) * Complex.exp (2 * I * rhalf)) -
          (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            Complex.exp (-2 * I * rhalf) := by ring
      _ = _ := by rw [ha_xmh, hcancel, mul_one, ha_xmh_flip]
  have hs2 : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (-2 * I * rhalf) * P₂) =
      Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
        Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) := by
    dsimp only [P₂]
    calc _ = (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) := by ring
      _ = _ := by rw [ha_xmh_flip]
  have hq2_formula : Q₂ = ((L.m : ℂ) * w₁₀ / (2 * μ)) *
      (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
        Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) -
      (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₂ := by
    dsimp only [Q₂, wh, gaugeAsympApprox, P₂, w₁₀, w₂₀, rhalf]
    simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hq2_exp : Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (-2 * I * rhalf) * Q₂) =
      ((L.m : ℂ) / (2 * μ)) *
          (Complex.exp (-I * μ * (x : ℂ)) * Complex.exp (I * (L.θ : ℂ)) -
            Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (-2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ))) -
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (-I * μ * ((x - Real.pi : ℝ) : ℂ)) *
          Complex.exp (-2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ)) := by
    rw [hq2_formula]
    calc _ = ((L.m : ℂ) * w₁₀ / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (-2 * I * rhalf) *
                (Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) -
                  Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))))) -
          (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (-2 * I * rhalf) * P₂)) := by ring
      _ = _ := by rw [hs1, hs2]; dsimp only [w₁₀]; ring
  dsimp only [gaugeAsympApprox, v₁₀, v₂₀]
  calc _ = (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (-2 * I * rhalf) * P₂) +
          ((L.m : ℂ) * (Complex.exp (2 * I * rhalf) * P₁) / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * (rho L.V x : ℂ)) -
              Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (-2 * I * rhalf)) +
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (-2 * I * rhalf) * P₂)) +
          Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (-2 * I * rhalf) * Q₂) := by ring
    _ = _ := by rw [hq2_exp]; dsimp only [rhalf]; ring

/-- Rewrites the second $\sigma^-$ component into the $\pi / 2$-propagated `gaugeAsympApprox` plus
explicit remainder exponentials. -/
lemma right_jump_sm_wh2_eq (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) :
    let w₁₀ : ℂ := Complex.exp (I * (L.θ : ℂ))
    let w₂₀ : ℂ := Complex.exp (-I * (L.θ : ℂ))
    let wh := gaugeAsympApprox L.m L.V μ 0 w₁₀ w₂₀ (Real.pi / 2)
    let rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
    let P₁ : ℂ := Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (I * (L.θ : ℂ))
    let P₂ : ℂ := Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-I * (L.θ : ℂ))
    let Q₁ : ℂ := wh.1 - P₁
    let v₁₀ : ℂ := Complex.exp (-2 * I * rhalf) * P₂
    let v₂₀ : ℂ := Complex.exp (2 * I * rhalf) * P₁
    Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (2 * I * rhalf) * (P₁ + Q₁)) +
      ((L.m : ℂ) * (Complex.exp (-2 * I * rhalf) * P₂) / (2 * μ)) *
        (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho L.V x : ℂ)) -
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (2 * I * rhalf)) -
      (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
        (Complex.exp (2 * I * rhalf) * P₁) =
      (gaugeAsympApprox L.m L.V μ (Real.pi / 2) v₁₀ v₂₀ x).2 +
        ((L.m : ℂ) / (2 * μ)) *
          (Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) +
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
          Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) := by
  intro w₁₀ w₂₀ wh rhalf P₁ P₂ Q₁ v₁₀ v₂₀
  have ha_xmhp := exp_xmhp μ x
  have ha_xmhp_flip := exp_xmhp_flip μ x
  have hcancel : Complex.exp (2 * I * rhalf) * Complex.exp (-2 * I * rhalf) = 1 := by
    rw [← Complex.exp_add]; simp
  have hs1 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (2 * I * rhalf) *
        (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
          Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ)))) =
      Complex.exp (I * μ * (x : ℂ)) -
        Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) * Complex.exp (2 * I * rhalf) := by
    calc _ = (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            (Complex.exp (2 * I * rhalf) * Complex.exp (-2 * I * rhalf)) -
          (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            Complex.exp (2 * I * rhalf) := by ring
      _ = _ := by rw [ha_xmhp, hcancel, mul_one, ha_xmhp_flip]
  have hs2 : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (2 * I * rhalf) * P₁) =
      Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
        Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) := by
    dsimp only [P₁]
    calc _ = (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) *
            Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) := by ring
      _ = _ := by rw [ha_xmhp_flip]
  have hq1_formula : Q₁ = ((L.m : ℂ) * w₂₀ / (2 * μ)) *
      (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
        Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))) +
      (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) * P₁ := by
    dsimp only [Q₁, wh, gaugeAsympApprox, P₁, w₁₀, w₂₀, rhalf]
    simp only [sub_zero, rho_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hq1_exp : Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
      (Complex.exp (2 * I * rhalf) * Q₁) =
      ((L.m : ℂ) / (2 * μ)) *
          (Complex.exp (I * μ * (x : ℂ)) * Complex.exp (-I * (L.θ : ℂ)) -
            Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
              Complex.exp (2 * I * rhalf) * Complex.exp (-I * (L.θ : ℂ))) +
        (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
          Complex.exp (I * μ * ((x - Real.pi : ℝ) : ℂ)) *
          Complex.exp (2 * I * rhalf) * Complex.exp (I * (L.θ : ℂ)) := by
    rw [hq1_formula]
    calc _ = ((L.m : ℂ) * w₂₀ / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (2 * I * rhalf) *
                (Complex.exp (I * μ * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.exp (-2 * I * rhalf) -
                  Complex.exp (-I * μ * ((Real.pi / 2 : ℝ) : ℂ))))) +
          (I * (L.m : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
              (Complex.exp (2 * I * rhalf) * P₁)) := by ring
      _ = _ := by rw [hs1, hs2]; dsimp only [w₂₀]; ring
  dsimp only [gaugeAsympApprox, v₁₀, v₂₀]
  calc _ = (Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (2 * I * rhalf) * P₁) +
          ((L.m : ℂ) * (Complex.exp (-2 * I * rhalf) * P₂) / (2 * μ)) *
            (Complex.exp (-I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * (rho L.V x : ℂ)) -
              Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
                Complex.exp (2 * I * rhalf)) -
          (I * (L.m : ℂ) ^ 2 * ((x - Real.pi / 2 : ℝ) : ℂ) / (2 * μ)) *
            Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (2 * I * rhalf) * P₁)) +
          Complex.exp (I * μ * ((x - Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (2 * I * rhalf) * Q₁) := by ring
    _ = _ := by rw [hq1_exp]; dsimp only [rhalf]; ring

end

end Papers.arxiv_2503_01403
