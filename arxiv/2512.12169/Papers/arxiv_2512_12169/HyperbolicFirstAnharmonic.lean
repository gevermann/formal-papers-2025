module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Some Novel
   Aspects of the Plane Pendulum in Classical Mechanics", arXiv:2512.12169 (v1),
   https://arxiv.org/abs/2512.12169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12169.Equations
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Periodic and Hyperbolic Solutions of the Hyperbolic First Anharmonic Pendulum

Formalizes Appendix B (`Eqs. (B1)–(B27)`, `(B36)–(B42)`) and the harmonic approximation
(`Eqs. (1.1)–(1.2)`) for the hyperbolic plane pendulum `θ_{tt} = -a sinh(θ)` (`Eq. (20)`) of
Avinash Khare and Avadh Saxena, *Some Novel Aspects of the Plane Pendulum in Classical Mechanics*
(`arXiv:2512.12169v1`). Covers the Taylor expansion `sinh(θ) = θ + θ^3 / 6 + O(θ^5)` (`Eq. (B1)`),
exact periodic and hyperbolic solutions I–VIII of the defocusing cubic equation
`θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`), hyperbolic pendulum specializations `b = a / 6`, time periods,
`n → 1⁻` limits, addition identity `Eq. (B26)`, and formal disproofs with sharp repairs for errata.

## Main declarations

* `hypHarmonicPendulumSol` — harmonic approximation `A sin(√a t)` (`Eqs. (1.1)–(1.2)`)
* `sinh_first_anharmonic_bound`, `sinh_first_anharmonic_isBigO` — `Eq. (B1)` cubic truncation
* `hypSolI` — Jacobi `cn` periodic solution (`Eqs. (B3)–(B6)`)
* `hypSolII` — complex PT-invariant `dn + i √n sn` solution (`Eqs. (B7)–(B10)`)
* `hypSolIII` — complex PT-invariant `cn + i sn` solution (`Eqs. (B11)–(B14)`)
* `hypSolIV` — complex hyperbolic `sech + i tanh` limit (`Eqs. (B15)–(B17)`)
* `hypSolV` — real superposed `dn + √n cn` solution (`Eqs. (B18)–(B21)` repaired)
* `hypSolVI` — rational `sn / (1 + B cn^2)` solution and `Eq. (B26)` (`Eqs. (B22)–(B27)`)
* `hypSolVII` — complex PT-invariant `(dn + i √n sn) / (D + cn)` (`Eqs. (B36)–(B39)`)
* `hypSolVIII`, `hypSolVIII_pendulum_amplitude` — complex hyperbolic
  `(sech + i tanh) / (D + sech)` limit (`Eqs. (B40)–(B42)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`),
Appendix B (`Eqs. (B1)–(B27)`, `(B36)–(B42)`).

## Formalization Notes

Documents and proves counterexamples with sharp repairs for `Eqs. (B10), (B14), (B18)–(B21)`
(`√m` vs `√n`, wrong sign `+a` vs `-a`, `√6` vs `√3`), `Eq. (B27)` (missing real `Δ`, wrong
prefactor, `Eq. (1.29)` vs `(1.27)`), and `Eq. (B39)`.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### Private calculus, algebraic, periodicity, and half-period helpers -/

private theorem hasDerivAt_mul_const_left (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private theorem hasSecondDerivAt_comp_mul_const {f f' f'' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u ∧ HasDerivAt f' (f'' u) u) (β t : ℝ) :
    HasDerivAt (fun s ↦ f (β * s)) (β * f' (β * t)) t ∧
      HasDerivAt (fun s ↦ β * f' (β * s)) (β ^ 2 * f'' (β * t)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  refine ⟨by simpa [Function.comp_def, mul_comm] using (hf (β * t)).1.comp t hlin, ?_⟩
  simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm, sq] using
    ((hf (β * t)).2.comp t hlin).const_mul β

private theorem hasSecondDerivAt_jacSn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ β * jacCn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacSn hn0 hn1 u,
      (hasDerivAt_jacCn hn0 hn1 u).mul (hasDerivAt_jacDn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination β ^ 2 * jacSn (β * t) n * (n * hcn2 + hdn2)

private theorem hasSecondDerivAt_jacCn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacCn hn0 hn1 u,
      ((hasDerivAt_jacSn hn0 hn1 u).neg).mul (hasDerivAt_jacDn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · dsimp only [Pi.neg_apply]
    have hsn2 : jacSn (β * t) n ^ 2 = 1 - jacCn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination -β ^ 2 * jacCn (β * t) n * (2 * n * hsn2 - hdn2)

private theorem hasSecondDerivAt_jacDn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
        (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacDn hn0 hn1 u,
      ((hasDerivAt_jacSn hn0 hn1 u).const_mul (-n)).mul (hasDerivAt_jacCn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination -β ^ 2 * jacDn (β * t) n * (2 * hdn2 - n * hcn2)

private theorem hasSecondDerivAt_tanh_scaled (β t : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (β * s)) (β * sechR (β * t) ^ 2) t ∧
      HasDerivAt (fun s ↦ β * sechR (β * s) ^ 2)
        (-2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2) t := by
  have hlin := hasDerivAt_mul_const_left β t
  have h1 : HasDerivAt (fun s ↦ Real.tanh (β * s)) (β * sechR (β * t) ^ 2) t := by
    convert (Real.hasDerivAt_tanh (β * t)).comp t hlin using 1
    · ext s; rfl
    · rw [sechR_apply]; field_simp
  have h2 : HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t := by
    convert (hasDerivAt_sechR (β * t)).comp t hlin using 1
    · ext s; rfl
    · ring
  refine ⟨h1, ?_⟩
  convert (h2.pow 2).const_mul β using 1; ring

private theorem hasSecondDerivAt_sechR_scaled (β t : ℝ) :
    HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t ∧
      HasDerivAt (fun s ↦ -β * Real.tanh (β * s) * sechR (β * s))
        (β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  obtain ⟨ht1, _⟩ := hasSecondDerivAt_tanh_scaled β t
  have hs1 : HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t := by
    convert (hasDerivAt_sechR (β * t)).comp t hlin using 1
    · ext s; rfl
    · ring
  refine ⟨hs1, ?_⟩
  convert (ht1.const_mul (-β)).mul hs1 using 1
  have ht2 : Real.tanh (β * t) ^ 2 = 1 - sechR (β * t) ^ 2 := by
    linarith [tanh_sq_add_sechR_sq (β * t)]
  linear_combination -β ^ 2 * sechR (β * t) * ht2

private theorem jacobi_complex_sq_rels {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (u : ℝ) :
    (√n : ℂ) ^ 2 = (n : ℂ) ∧
      (jacCn u n : ℂ) ^ 2 = 1 - (jacSn u n : ℂ) ^ 2 ∧
      (jacDn u n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn u n : ℂ) ^ 2 ∧
      (jacCn u n : ℂ) ^ 3 = (1 - (jacSn u n : ℂ) ^ 2) * (jacCn u n : ℂ) ∧
      (jacDn u n : ℂ) ^ 3 = (1 - (n : ℂ) * (jacSn u n : ℂ) ^ 2) * (jacDn u n : ℂ) := by
  have h1 : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0
  have hsc : (jacSn u n : ℂ) ^ 2 + (jacCn u n : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacSn_sq_add_jacCn_sq u n
  have h2 : (jacCn u n : ℂ) ^ 2 = 1 - (jacSn u n : ℂ) ^ 2 := by linear_combination hsc
  have h3 : (jacDn u n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn u n : ℂ) ^ 2 := by
    exact_mod_cast jacDn_sq hn0 hn1 u
  exact ⟨h1, h2, h3, by linear_combination (jacCn u n : ℂ) * h2,
    by linear_combination (jacDn u n : ℂ) * h3⟩

private theorem hasSecondDerivOn_unique {θ r₁ r₂ : ℝ → ℝ}
    (h1 : HasSecondDerivOn θ r₁ univ) (h2 : HasSecondDerivOn θ r₂ univ) (t : ℝ) :
    r₁ t = r₂ t := by
  obtain ⟨f', hf'⟩ := h1; obtain ⟨g', hg'⟩ := h2
  have hfg : f' = g' := funext fun s ↦ (hf' s trivial).1.deriv.symm.trans (hg' s trivial).1.deriv
  subst hfg; exact (hf' t trivial).2.deriv.symm.trans (hg' t trivial).2.deriv

private theorem hasComplexSecondDerivOn_unique {θ r₁ r₂ : ℝ → ℂ}
    (h1 : HasComplexSecondDerivOn θ r₁ univ)
    (h2 : HasComplexSecondDerivOn θ r₂ univ) (t : ℝ) :
    r₁ t = r₂ t := by
  obtain ⟨f', hf'⟩ := h1; obtain ⟨g', hg'⟩ := h2
  have hfg : f' = g' := funext fun s ↦ (hf' s trivial).1.deriv.symm.trans (hg' s trivial).1.deriv
  subst hfg; exact (hf' t trivial).2.deriv.symm.trans (hg' t trivial).2.deriv

private theorem complex_div_ofReal_im_ne_of_pos {a0 b0 c0 a1 b1 c1 : ℝ}
    (hb0 : b0 = 0) (_hc0 : c0 ≠ 0) (hb1 : 0 < b1) (hc1 : 0 < c1) :
    (((a1 : ℂ) + Complex.I * (b1 : ℂ)) / (c1 : ℂ)).im ≠
      (((a0 : ℂ) + Complex.I * (b0 : ℂ)) / (c0 : ℂ)).im := by
  simp only [Complex.div_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hb0, mul_zero, zero_mul,
    add_zero, one_mul, zero_add, zero_div, sub_zero]
  have hnsq : 0 < Complex.normSq (c1 : ℂ) :=
    Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hc1.ne')
  have hpos : 0 < b1 * c1 / Complex.normSq (c1 : ℂ) := by positivity
  linarith

private theorem complex_defocusingCubic_b_unique {a b₁ b₂ : ℝ} {θ : ℝ → ℂ}
    (h1 : IsComplexDefocusingCubicSol a b₁ θ) (h2 : IsComplexDefocusingCubicSol a b₂ θ)
    {t : ℝ} (ht : θ t ≠ 0) : b₁ = b₂ := by
  have heq := hasComplexSecondDerivOn_unique h1 h2 t
  have hsub : ((b₁ : ℂ) - (b₂ : ℂ)) * θ t ^ 3 = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hsub with hb | h0
  · exact Complex.ofReal_injective (sub_eq_zero.mp hb)
  · exact absurd ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h0) ht

private theorem hasSecondDerivOn_div (P P' P'' Q Q' Q'' rhs : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (P' t) t ∧ HasDerivAt P' (P'' t) t)
    (hQ : ∀ t, HasDerivAt Q (Q' t) t ∧ HasDerivAt Q' (Q'' t) t)
    (hQ0 : ∀ t, Q t ≠ 0)
    (hid : ∀ t, (P'' t * Q t - P t * Q'' t) * Q t - 2 * (P' t * Q t - P t * Q' t) * Q' t =
      rhs t * Q t ^ 3) :
    HasSecondDerivOn (fun t ↦ P t / Q t) rhs univ := by
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  obtain ⟨hP1, hP2⟩ := hP t; obtain ⟨hQ1, hQ2⟩ := hQ t; have hQt := hQ0 t
  refine ⟨hP1.div hQ1 hQt, ?_⟩
  have hnum : HasDerivAt (fun s ↦ P' s * Q s - P s * Q' s)
      ((P'' t * Q t + P' t * Q' t) - (P' t * Q' t + P t * Q'' t)) t :=
    (hP2.mul hQ1).sub (hP1.mul hQ2)
  convert hnum.div (hQ1.pow 2) (pow_ne_zero 2 hQt) using 1
  dsimp only [Pi.pow_apply]
  rw [eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hQt))]
  linear_combination -Q t * hid t

private theorem hasComplexSecondDerivOn_rat_lin_comb (c₁ c₂ : ℂ)
    (f f' f'' g g' g'' h h' h'' : ℝ → ℝ) (D a b : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t)
    (hQ0 : ∀ t, D + h t ≠ 0)
    (hid : ∀ t,
      let P : ℂ := c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)
      let P' : ℂ := c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ)
      let P'' : ℂ := c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)
      let Q : ℂ := (D : ℂ) + (h t : ℂ)
      2 * ((P'' * Q - P * (h'' t : ℂ)) * Q - 2 * (P' * Q - P * (h' t : ℂ)) * (h' t : ℂ)) =
        -2 * (a : ℂ) * P * Q ^ 2 - 2 * (b : ℂ) * P ^ 3) :
    IsComplexDefocusingCubicSol a b
      (fun t ↦ (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) / ((D : ℂ) + (h t : ℂ))) := by
  let P : ℝ → ℂ := fun t ↦ c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)
  let P' : ℝ → ℂ := fun t ↦ c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ)
  let P'' : ℝ → ℂ := fun t ↦ c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)
  let Q : ℝ → ℂ := fun t ↦ (D : ℂ) + (h t : ℂ)
  let Q' : ℝ → ℂ := fun t ↦ (h' t : ℂ)
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := hf t; obtain ⟨hg1, hg2⟩ := hg t; obtain ⟨hh1, hh2⟩ := hh t
  have hP1 : HasDerivAt P (P' t) t :=
    (hf1.ofReal_comp.const_mul c₁).add (hg1.ofReal_comp.const_mul (Complex.I * c₂))
  have hP2 : HasDerivAt P' (P'' t) t :=
    (hf2.ofReal_comp.const_mul c₁).add (hg2.ofReal_comp.const_mul (Complex.I * c₂))
  have hQ1 : HasDerivAt Q (Q' t) t := hh1.ofReal_comp.const_add (D : ℂ)
  have hQt : Q t ≠ 0 := by dsimp [Q]; exact_mod_cast hQ0 t
  refine ⟨hP1.div hQ1 hQt, ?_⟩
  have hnum : HasDerivAt (fun s ↦ P' s * Q s - P s * Q' s)
      ((P'' t * Q t + P' t * Q' t) - (P' t * Q' t + P t * (h'' t : ℂ))) t :=
    (hP2.mul hQ1).sub (hP1.mul hh2.ofReal_comp)
  convert hnum.div (hQ1.pow 2) (pow_ne_zero 2 hQt) using 1
  dsimp only [P, P', P'', Q, Q', Pi.pow_apply]
  generalize hPc : c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ) = Pc
  generalize hP'c : c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ) = P'c
  generalize hP''c : c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ) = P''c
  have hQct : (D : ℂ) + (h t : ℂ) ≠ 0 := hQt
  generalize hQc : (D : ℂ) + (h t : ℂ) = Qc at hQct ⊢
  have hq : 2 * ((P''c * Qc - Pc * (h'' t : ℂ)) * Qc -
      2 * (P'c * Qc - Pc * (h' t : ℂ)) * (h' t : ℂ)) =
      -2 * (a : ℂ) * Pc * Qc ^ 2 - 2 * (b : ℂ) * Pc ^ 3 := by
    rw [← hPc, ← hP'c, ← hP''c, ← hQc]; exact hid t
  have hdiv : -(a : ℂ) * (Pc / Qc) - (b : ℂ) * (Pc / Qc) ^ 3 =
      (-(a : ℂ) * Pc * Qc ^ 2 - (b : ℂ) * Pc ^ 3) / Qc ^ 3 := by field_simp [hQct]
  rw [hdiv, div_eq_div_iff (pow_ne_zero 3 hQct) (pow_ne_zero 2 (pow_ne_zero 2 hQct))]
  linear_combination -(1 / 2 : ℂ) * Qc ^ 4 * hq

private theorem hasComplexSecondDerivOn_lin_comb (c₁ c₂ : ℂ)
    (f f' f'' g g' g'' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hid : ∀ t,
      let P : ℂ := c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)
      let P'' : ℂ := c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)
      2 * P'' = -2 * (a : ℂ) * P - 2 * (b : ℂ) * P ^ 3) :
    IsComplexDefocusingCubicSol a b (fun t ↦ c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) := by
  refine ⟨fun t ↦ c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ), fun t _ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := hf t; obtain ⟨hg1, hg2⟩ := hg t
  refine ⟨(hf1.ofReal_comp.const_mul c₁).add (hg1.ofReal_comp.const_mul (Complex.I * c₂)), ?_⟩
  convert (hf2.ofReal_comp.const_mul c₁).add (hg2.ofReal_comp.const_mul (Complex.I * c₂)) using 1
  linear_combination -(1 / 2 : ℂ) * hid t

private theorem complex_two_mul_lin_comb_cube (b A B X Y : ℂ) :
    2 * b * (A * X + Complex.I * B * Y) ^ 3 =
      (2 * b * A ^ 2) * (A * X ^ 3 + 3 * Complex.I * B * X ^ 2 * Y) -
        (2 * b * B ^ 2) * (3 * A * X * Y ^ 2 + Complex.I * B * Y ^ 3) := by
  linear_combination (2 * b * (3 * A * B ^ 2 * X * Y ^ 2 + Complex.I * B ^ 3 * Y ^ 3)) *
    Complex.I_sq

private theorem hyp_pendulum_amplitude_eq {a b c d A2 β2 : ℝ} (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A2 = c * β2) (ha : a = d * β2 / 2) :
    A2 = 6 * c / d := by
  have hβ0 : β2 ≠ 0 := fun h0 ↦ ha0 (by rw [ha, h0]; ring)
  have h1 : a * A2 = 3 * c * β2 := by rw [hba] at hb; linarith
  calc A2 = (a * A2) / a := by field_simp [ha0]
    _ = (3 * c * β2) / (d * β2 / 2) := by rw [h1, ha]
    _ = 6 * c / d := by field_simp [hd0, hβ0]; ring

private theorem hyp_period_mul_eq {a b d β A2 K : ℝ} (hβ0 : 0 < β)
    (hd0 : 0 < d) (hba : b = a / 6) (hb : 2 * b * A2 = d * β ^ 2) :
    β * (4 * K * √(3 * d / (a * A2))) = 4 * K := by
  have h1 : 3 * d / (a * A2) = (1 / β) ^ 2 := by
    rw [hba] at hb
    have h3 : a * A2 = 3 * d * β ^ 2 := by linarith
    rw [h3]; field_simp [hβ0.ne', hd0.ne']
  rw [h1, Real.sqrt_sq (by positivity)]; field_simp [hβ0.ne']

private theorem hyp_periodic_four_km {n β T : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hβT : β * T = 4 * ellipticKM n) :
    Function.Periodic (fun t ↦ jacSn (β * t) n) T ∧
      Function.Periodic (fun t ↦ jacCn (β * t) n) T ∧
        Function.Periodic (fun t ↦ jacDn (β * t) n) T := by
  have hdn := jacDn_periodic hn0 hn1
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only; rw [mul_add, hβT]; exact jacSn_periodic hn0 hn1 (β * t)
  · dsimp only; rw [mul_add, hβT]; exact jacCn_periodic hn0 hn1 (β * t)
  · dsimp only
    rw [mul_add, hβT, show 4 * ellipticKM n = 2 * ellipticKM n + 2 * ellipticKM n by ring,
      ← add_assoc]
    exact (hdn (β * t + 2 * ellipticKM n)).trans (hdn (β * t))

private theorem ellipticKM_pos_of_mem_Ico {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    0 < ellipticKM n := by
  rw [ellipticKM_apply]
  exact TauCeti.Real.legendreK_pos (sqrt_sq_lt_one_of_mem_Ico hn0 hn1)

private theorem jacobiAm_even_km {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (m : ℤ) :
    TauCeti.Real.jacobiAm (√n) ((2 * m : ℤ) * ellipticKM n) = m * Real.pi := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have h := TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2 0 m
  rw [TauCeti.Real.jacobiAm_zero] at h
  convert h using 1
  · simp only [ellipticKM_apply]; push_cast; ring
  · ring

private theorem jacobiAm_odd_km {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (m : ℤ) :
    TauCeti.Real.jacobiAm (√n) ((2 * m + 1 : ℤ) * ellipticKM n) =
      (2 * (m : ℝ) + 1) * Real.pi / 2 := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have h :=
    TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2 (TauCeti.Real.legendreK (√n)) m
  rw [TauCeti.Real.jacobiAm_legendreK hk2] at h
  have harg : ((2 * m + 1 : ℤ) : ℝ) * ellipticKM n =
      TauCeti.Real.legendreK (√n) + 2 * (m : ℝ) * TauCeti.Real.legendreK (√n) := by
    simp only [ellipticKM_apply]; push_cast; ring
  rw [harg, h]; ring

private theorem jacobiAm_four_sqrt_two_km_bounds {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    5 * Real.pi / 2 < TauCeti.Real.jacobiAm (√n) (4 * √2 * ellipticKM n) ∧
      TauCeti.Real.jacobiAm (√n) (4 * √2 * ellipticKM n) < 3 * Real.pi := by
  have hlo : 5 < 4 * √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hhi : 4 * √2 < 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hK := ellipticKM_pos_of_mem_Ico hn0 hn1
  have hmono := TauCeti.Real.strictMono_jacobiAm (√n)
  have h5 : TauCeti.Real.jacobiAm (√n) (5 * ellipticKM n) = 5 * Real.pi / 2 := by
    convert jacobiAm_odd_km hn0 hn1 2 using 2
    · norm_num
    · push_cast; norm_num
  have h6 : TauCeti.Real.jacobiAm (√n) (6 * ellipticKM n) = 3 * Real.pi := by
    convert jacobiAm_even_km hn0 hn1 3 using 2; push_cast; norm_num
  exact ⟨h5 ▸ hmono (by nlinarith), h6 ▸ hmono (by nlinarith)⟩

private theorem jacSn_four_sqrt_two_km_pos {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    0 < jacSn (4 * √2 * ellipticKM n) n := by
  obtain ⟨h1, h2⟩ := jacobiAm_four_sqrt_two_km_bounds hn0 hn1
  rw [jacSn_apply, TauCeti.Real.jacobiSn_def, ← Real.sin_sub_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)

private theorem jacCn_four_sqrt_two_km_neg {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacCn (4 * √2 * ellipticKM n) n < 0 := by
  obtain ⟨h1, h2⟩ := jacobiAm_four_sqrt_two_km_bounds hn0 hn1
  rw [jacCn_apply, TauCeti.Real.jacobiCn_def, ← Real.cos_sub_two_pi]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])

private theorem jacSn_eight_sqrt_two_km_neg {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacSn (8 * √2 * ellipticKM n) n < 0 := by
  have hlo : 11 < 8 * √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hhi : 8 * √2 < 12 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hK := ellipticKM_pos_of_mem_Ico hn0 hn1
  have hmono := TauCeti.Real.strictMono_jacobiAm (√n)
  have h11 : TauCeti.Real.jacobiAm (√n) (11 * ellipticKM n) = 11 * Real.pi / 2 := by
    convert jacobiAm_odd_km hn0 hn1 5 using 2
    · norm_num
    · push_cast; norm_num
  have h12 : TauCeti.Real.jacobiAm (√n) (12 * ellipticKM n) = 6 * Real.pi := by
    convert jacobiAm_even_km hn0 hn1 6 using 2; push_cast; norm_num
  have hb1 : 11 * Real.pi / 2 < TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n) :=
    h11 ▸ hmono (by nlinarith)
  have hb2 : TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n) < 6 * Real.pi :=
    h12 ▸ hmono (by nlinarith)
  rw [jacSn_apply, TauCeti.Real.jacobiSn_def]
  have hsin : Real.sin (TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n)) =
      -Real.sin (6 * Real.pi - TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n)) := by
    have hsub :=
      Real.sin_sub_int_mul_two_pi (TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n)) 3
    have harg : TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n) - ((3 : ℤ) : ℝ) * (2 * Real.pi) =
        -(6 * Real.pi - TauCeti.Real.jacobiAm (√n) (8 * √2 * ellipticKM n)) := by
      push_cast; ring
    rw [← hsub, harg, Real.sin_neg]
  rw [hsin, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private theorem tendsto_ofReal_sqrt_nhdsLT_one :
    Tendsto (fun n : ℝ ↦ (√n : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
  have h1 : Tendsto (fun n : ℝ ↦ (√n : ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((√1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt).tendsto
  simpa using h1.mono_left nhdsWithin_le_nhds

private theorem tendsto_sechC_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ sechC (β * t)) atTop (𝓝 (0 : ℂ)) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cosh x)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_cosh_atTop
  have hc : Tendsto (fun t : ℝ ↦ ((Real.cosh (β * t))⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
        (hinv.comp (tendsto_id.const_mul_atTop hβ))
  convert hc using 2 with t; simp [sechC_apply]

private theorem tendsto_sechC_atBot {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ sechC (β * t)) atBot (𝓝 (0 : ℂ)) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cosh x)⁻¹) atBot (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_cosh_atBot
  have hc : Tendsto (fun t : ℝ ↦ ((Real.cosh (β * t))⁻¹ : ℂ)) atBot (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
        (hinv.comp (tendsto_id.const_mul_atBot hβ))
  convert hc using 2 with t; simp [sechC_apply]

/-! ### 1. Harmonic approximation and first anharmonic equation (`Eqs. (B1)–(B2)`) -/

/-- Harmonic approximation trajectory `θ(t) = A sin(√a t)` for small oscillations of the
hyperbolic plane pendulum (`Eqs. (20), (1.1)–(1.2)`). -/
@[expose] noncomputable def hypHarmonicPendulumSol (A a t : ℝ) : ℝ :=
  A * Real.sin (√a * t)

@[simp]
theorem hypHarmonicPendulumSol_apply (A a t : ℝ) :
    hypHarmonicPendulumSol A a t = A * Real.sin (√a * t) := rfl

/-- `θ(t) = A sin(√a t)` solves `θ_{tt} = -a θ` for `0 ≤ a` (`Eq. (1.1)`). -/
theorem hypHarmonicPendulumSol_ode {A a : ℝ} (ha : 0 ≤ a) :
    HasSecondDerivOn (hypHarmonicPendulumSol A a)
      (fun t ↦ -a * hypHarmonicPendulumSol A a t) univ := by
  refine ⟨fun t ↦ A * √a * Real.cos (√a * t), fun t _ ↦ ?_⟩
  have hlin := hasDerivAt_mul_const_left (√a) t
  have h1 : HasDerivAt (fun s ↦ Real.sin (√a * s)) (Real.cos (√a * t) * √a) t :=
    (Real.hasDerivAt_sin (√a * t)).comp t hlin
  have h2 : HasDerivAt (fun s ↦ Real.cos (√a * s)) (-Real.sin (√a * t) * √a) t :=
    (Real.hasDerivAt_cos (√a * t)).comp t hlin
  have h1' : HasDerivAt (hypHarmonicPendulumSol A a) (A * √a * Real.cos (√a * t)) t := by
    convert h1.const_mul A using 1
    · ext s; simp [hypHarmonicPendulumSol_apply]
    · ring
  refine ⟨h1', ?_⟩
  convert h2.const_mul (A * √a) using 1
  simp only [hypHarmonicPendulumSol_apply]
  calc -a * (A * Real.sin (√a * t)) = -(√a ^ 2) * (A * Real.sin (√a * t)) := by rw [Real.sq_sqrt ha]
    _ = A * √a * (-Real.sin (√a * t) * √a) := by ring

/-- Amplitude-independent period `T = 2 π / √a` in the harmonic approximation (`0 < a`,
`Eq. (1.2)`). -/
theorem hypHarmonicPendulumSol_periodic (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Function.Periodic (hypHarmonicPendulumSol A a) (2 * Real.pi / √a) := by
  intro t
  have hsq : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  simp only [hypHarmonicPendulumSol_apply]
  rw [show √a * (t + 2 * Real.pi / √a) = √a * t + 2 * Real.pi by field_simp [hsq],
    Real.sin_add_two_pi]

/-- Explicit cubic Taylor remainder bound for `sinh(θ) = θ + θ^3 / 6 + O(θ^5)` on `|θ| ≤ 1`
(`Eq. (B1)`). -/
theorem sinh_first_anharmonic_bound {θ : ℝ} (hθ : |θ| ≤ 1) :
    |Real.sinh θ - (θ + θ ^ 3 / 6)| ≤ Real.cosh 1 / 120 * |θ| ^ 5 := by
  have hs := Real.hasSum_sinh θ
  have hshift : HasSum (fun n : ℕ ↦ θ ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ))
      (Real.sinh θ - (θ + θ ^ 3 / 6)) := by
    convert (hasSum_nat_add_iff' 2).2 hs using 2
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have hcosh1 := Real.hasSum_cosh 1
  have hdom : ∀ n : ℕ,
      ‖θ ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)‖ ≤
        (|θ| ^ 5 / 120) * ((1 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : 120 * (2 * n).factorial ≤ (2 * (n + 2) + 1).factorial := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hLHS : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hRHS : (2 * (k + 1 + 2) + 1).factorial =
            (2 * k + 7) * (2 * k + 6) * (2 * (k + 2) + 1).factorial := by
          rw [show 2 * (k + 1 + 2) + 1 = (2 * (k + 2) + 2) + 1 by ring,
            Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hLHS, hRHS]
        calc 120 * ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial)
            = (2 * k + 2) * (2 * k + 1) * (120 * (2 * k).factorial) := by ring
          _ ≤ (2 * k + 7) * (2 * k + 6) * (2 * (k + 2) + 1).factorial :=
              Nat.mul_le_mul (by nlinarith) ih
    have hpow : |θ| ^ (2 * (n + 2) + 1) ≤ |θ| ^ 5 := by
      rw [show 2 * (n + 2) + 1 = 5 + 2 * n by ring, pow_add]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg θ) hθ) (by positivity)
    have hfacr : (120 : ℝ) * ((2 * n).factorial : ℝ) ≤
        ((2 * (n + 2) + 1).factorial : ℝ) := by exact_mod_cast hfac
    have hpos1 : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    calc |θ| ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)
        ≤ |θ| ^ 5 / (120 * ((2 * n).factorial : ℝ)) := by gcongr
      _ = (|θ| ^ 5 / 120) * ((1 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
          simp only [one_pow]; ring
  have hmajor := hcosh1.mul_left (|θ| ^ 5 / 120)
  have hsum_norm : Summable
      (fun n : ℕ ↦ ‖θ ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmajor.summable
  have hle : ‖Real.sinh θ - (θ + θ ^ 3 / 6)‖ ≤ (|θ| ^ 5 / 120) * Real.cosh 1 := by
    rw [← hshift.tsum_eq, ← hmajor.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hdom hmajor.summable)
  rw [Real.norm_eq_abs] at hle; linarith

/-- First anharmonic cubic truncation `sinh(θ) = θ + θ^3 / 6 + O(θ^5)` as `θ → 0` (`Eq. (B1)`). -/
theorem sinh_first_anharmonic_isBigO :
    (fun θ : ℝ ↦ Real.sinh θ - (θ + θ ^ 3 / 6)) =O[𝓝 0] (fun θ ↦ θ ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.cosh 1 / 120, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hθ
  simpa [Real.norm_eq_abs, abs_pow] using sinh_first_anharmonic_bound hθ.le

/-! ### 2. Solution I: Jacobi `cn` periodic solution (`Eqs. (B3)–(B6)`) -/

/-- Solution I: Jacobi `cn` periodic solution `θ(t) = A √n cn(β t, n)` (`Eq. (B3)`). -/
@[expose] noncomputable def hypSolI (A β n t : ℝ) : ℝ :=
  A * √n * jacCn (β * t) n

@[simp]
theorem hypSolI_apply (A β n t : ℝ) :
    hypSolI A β n t = A * √n * jacCn (β * t) n := rfl

/-- Solution I satisfies `θ_{tt} = -a θ - b θ^3` when `0 ≤ n < 1`, `b A^2 = 2 β^2`, and
`a = (1 - 2 n) β^2` (positive `a` for `0 < n < 1 / 2`; `Eqs. (B3)–(B4)`). -/
theorem hypSolI_ode {A β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = (1 - 2 * n) * β ^ 2) :
    IsDefocusingCubicSol a b (hypSolI A β n) := by
  refine ⟨fun t ↦ A * √n * (-β * jacSn (β * t) n * jacDn (β * t) n), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_jacCn_scaled hn0 hn1 β t
  refine ⟨h1.const_mul (A * √n), ?_⟩
  convert h2.const_mul (A * √n) using 1
  simp only [hypSolI_apply]
  have hsqrt : √n ^ 3 = n * √n := by
    calc √n ^ 3 = √n ^ 2 * √n := by ring
      _ = n * √n := by rw [Real.sq_sqrt hn0]
  rw [ha]
  linear_combination -A * √n ^ 3 * jacCn (β * t) n ^ 3 * hb -
    2 * β ^ 2 * A * jacCn (β * t) n ^ 3 * hsqrt

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution I: `A^2 = 12 / (1 - 2 n)`
(`Eq. (B5)`). -/
theorem hypSolI_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn : 1 - 2 * n ≠ 0)
    (hba : b = a / 6) (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = (1 - 2 * n) * β ^ 2) :
    A ^ 2 = 12 / (1 - 2 * n) := by
  have h := hyp_pendulum_amplitude_eq (c := 4) (d := 2 * (1 - 2 * n)) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 (mul_ne_zero two_ne_zero hn) hba (by linarith) (by linarith)
  rw [h]; field_simp [hn]; ring

/-- Time period `T(n) = 4 K(n) √(12 / (a A^2))` of Solution I (`Eq. (B6)`). -/
theorem hypSolI_periodic {A β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : b * A ^ 2 = 2 * β ^ 2) :
    Function.Periodic (hypSolI A β n) (4 * ellipticKM n * √(12 / (a * A ^ 2))) := by
  have hβT : β * (4 * ellipticKM n * √(12 / (a * A ^ 2))) = 4 * ellipticKM n := by
    simpa [show (3 : ℝ) * 4 = 12 by norm_num] using
      hyp_period_mul_eq (d := 4) (A2 := A ^ 2) (K := ellipticKM n) hβ0 (by norm_num) hba
        (by linarith)
  have hper := (hyp_periodic_four_km hn0 hn1 hβT).2.1
  intro t; have h1 := hper t; dsimp only at h1; simp only [hypSolI_apply, h1]

/-! ### 3. Solution II: complex PT-invariant `dn + i √n sn` (`Eqs. (B7)–(B10)`) -/

/-- Solution II: complex PT-invariant solution `θ(t) = A dn(β t, n) + i B √n sn(β t, n)`
(`Eq. (B7)`). -/
@[expose] noncomputable def hypSolII (A B β n t : ℝ) : ℂ :=
  (A : ℂ) * (jacDn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ)

@[simp]
theorem hypSolII_apply (A B β n t : ℝ) :
    hypSolII A B β n t =
      (A : ℂ) * (jacDn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ) := rfl

/-- Solution II satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 ≤ n < 1`, `B^2 = A^2`,
`2 b A^2 = β^2`, and `a = (2 n - 1) β^2 / 2` (positive `a` for `1 / 2 < n < 1`;
`Eqs. (B7)–(B8)`). -/
theorem hypSolII_ode {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolII A B β n) := by
  have hsol := hasComplexSecondDerivOn_lin_comb (A : ℂ) ((B : ℂ) * (√n : ℂ))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) a b
    (hasSecondDerivAt_jacDn_scaled hn0 hn1 β) (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) ?_
  · convert hsol using 2 with t; simp only [hypSolII_apply]; ring
  · intro t
    obtain ⟨hsqrt2, _, hdn2, _, hdn3⟩ := jacobi_complex_sq_rels hn0 hn1.le (β * t)
    have h2a : 2 * (a : ℂ) = (2 * (n : ℂ) - 1) * (β : ℂ) ^ 2 := by
      exact_mod_cast show 2 * a = (2 * n - 1) * β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hb
    have hbBc : 2 * (b : ℂ) * ((B : ℂ) * (√n : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
      have hc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hAB ▸ hb
      linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hc
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc, hdn3, hdn2,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]; ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution II: `A^2 = 6 / (2 n - 1)`
(`Eq. (B9)`). -/
theorem hypSolII_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn : 2 * n - 1 ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    A ^ 2 = 6 / (2 * n - 1) := by
  simpa using hyp_pendulum_amplitude_eq (c := 1) (d := 2 * n - 1) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 hn hba (by linarith) ha

/-- Repaired time period `T(n) = 4 K(n) √(3 / (a A^2))` of Solution II (correcting `6` to `3`
in `Eq. (B10)`). -/
theorem hypSolII_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) :
    Function.Periodic (hypSolII A B β n) (4 * ellipticKM n * √(3 / (a * A ^ 2))) := by
  have hβT : β * (4 * ellipticKM n * √(3 / (a * A ^ 2))) = 4 * ellipticKM n := by
    simpa using hyp_period_mul_eq (d := 1) (A2 := A ^ 2) (K := ellipticKM n)
      hβ0 zero_lt_one hba (by linarith)
  have hper := hyp_periodic_four_km hn0 hn1 hβT
  intro t; have h1 := hper.1 t; have h3 := hper.2.2 t; dsimp only at h1 h3
  simp only [hypSolII_apply, h1, h3]

/-- Counterexample refuting verbatim `Eq. (B10)` (`4 K(n) √(6 / (a A^2))`) for Solution II. -/
theorem hypSolII_eqB10_counterexample :
    ∃ A B β n a b : ℝ, 1 / 2 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = A ∧ 2 * b * A ^ 2 = β ^ 2 ∧ a = (2 * n - 1) * β ^ 2 / 2 ∧
      A ^ 2 = 6 / (2 * n - 1) ∧ IsComplexDefocusingCubicSol a b (hypSolII A B β n) ∧
      ¬ Function.Periodic (hypSolII A B β n) (4 * ellipticKM n * √(6 / (a * A ^ 2))) := by
  refine ⟨√12, √12, 1, 3 / 4, 1 / 4, 1 / 24, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact hypSolII_ode (by norm_num) (by norm_num) rfl
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  · intro hper
    have him := congrArg Complex.im (hper 0)
    have harg : 4 * ellipticKM (3 / 4) * √(6 / (1 / 4 * √12 ^ 2)) =
        4 * √2 * ellipticKM (3 / 4) := by
      rw [Real.sq_sqrt (by norm_num), show (6 : ℝ) / (1 / 4 * 12) = 2 by norm_num]; ring
    rw [harg] at him
    have him0 : √12 * (√(3 / 4) * jacSn (4 * √2 * ellipticKM (3 / 4)) (3 / 4)) = 0 := by
      simpa [hypSolII_apply, jacSn_apply, TauCeti.Real.jacobiSn_zero] using him
    have hsn := jacSn_four_sqrt_two_km_pos (n := 3 / 4) (by norm_num) (by norm_num)
    have : 0 < √12 * (√(3 / 4) * jacSn (4 * √2 * ellipticKM (3 / 4)) (3 / 4)) := by positivity
    linarith

/-! ### 4. Solution III: complex PT-invariant `cn + i sn` (`Eqs. (B11)–(B14)`) -/

/-- Solution III: complex PT-invariant solution `θ(t) = √n (A cn(β t, n) + i B sn(β t, n))`
(`Eq. (B11)`). -/
@[expose] noncomputable def hypSolIII (A B β n t : ℝ) : ℂ :=
  (√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ))

@[simp]
theorem hypSolIII_apply (A B β n t : ℝ) :
    hypSolIII A B β n t =
      (√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ)) := rfl

/-- Solution III satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 ≤ n < 1`, `B^2 = A^2`,
`2 b A^2 = β^2`, and `a = (2 - n) β^2 / 2` (`Eqs. (B11)–(B12)`). -/
theorem hypSolIII_ode {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolIII A B β n) := by
  have hsol := hasComplexSecondDerivOn_lin_comb ((√n : ℂ) * (A : ℂ)) ((√n : ℂ) * (B : ℂ))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) a b
    (hasSecondDerivAt_jacCn_scaled hn0 hn1 β) (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) ?_
  · convert hsol using 2 with t; simp only [hypSolIII_apply]; ring
  · intro t
    obtain ⟨hsqrt2, hcn2, _, hcn3, _⟩ := jacobi_complex_sq_rels hn0 hn1.le (β * t)
    have h2a : 2 * (a : ℂ) = (2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
      exact_mod_cast show 2 * a = (2 - n) * β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
      have hbc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hb
      linear_combination (2 * (b : ℂ) * (A : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hbc
    have hbBc : 2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
      have hbc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hAB ▸ hb
      linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hbc
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc, hcn3, hcn2,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]; ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution III: `A^2 = 6 / (2 - n)`
(`Eq. (B13)`). -/
theorem hypSolIII_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn : 2 - n ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 / (2 - n) := by
  simpa using hyp_pendulum_amplitude_eq (c := 1) (d := 2 - n) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 hn hba (by linarith) ha

/-- Repaired time period `T(n) = 4 K(n) √(3 / (a A^2))` of Solution III (correcting `6` to `3`
in `Eq. (B14)`). -/
theorem hypSolIII_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) :
    Function.Periodic (hypSolIII A B β n) (4 * ellipticKM n * √(3 / (a * A ^ 2))) := by
  have hβT : β * (4 * ellipticKM n * √(3 / (a * A ^ 2))) = 4 * ellipticKM n := by
    simpa using hyp_period_mul_eq (d := 1) (A2 := A ^ 2) (K := ellipticKM n)
      hβ0 zero_lt_one hba (by linarith)
  have hper := hyp_periodic_four_km hn0 hn1 hβT
  intro t; have h1 := hper.1 t; have h2 := hper.2.1 t; dsimp only at h1 h2
  simp only [hypSolIII_apply, h1, h2]

/-- Counterexample refuting verbatim `Eq. (B14)` (`4 K(n) √(6 / (a A^2))`) for Solution III. -/
theorem hypSolIII_eqB14_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = A ∧ 2 * b * A ^ 2 = β ^ 2 ∧ a = (2 - n) * β ^ 2 / 2 ∧
      A ^ 2 = 6 / (2 - n) ∧ IsComplexDefocusingCubicSol a b (hypSolIII A B β n) ∧
      ¬ Function.Periodic (hypSolIII A B β n) (4 * ellipticKM n * √(6 / (a * A ^ 2))) := by
  refine ⟨2, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, by norm_num, by norm_num, by norm_num,
    hypSolIII_ode (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num), ?_⟩
  intro hper
  have him := congrArg Complex.im (hper 0)
  have harg : 4 * ellipticKM (1 / 2) * √(6 / (3 / 4 * 2 ^ 2)) =
      4 * √2 * ellipticKM (1 / 2) := by
    rw [show (6 : ℝ) / (3 / 4 * 2 ^ 2) = 2 by norm_num]; ring
  rw [harg] at him
  have him0 : √(1 / 2) * (2 * jacSn (4 * √2 * ellipticKM (1 / 2)) (1 / 2)) = 0 := by
    simpa [hypSolIII_apply, jacSn_apply, TauCeti.Real.jacobiSn_zero] using him
  have hsn := jacSn_four_sqrt_two_km_pos (n := 1 / 2) (by norm_num) (by norm_num)
  have : 0 < √(1 / 2) * (2 * jacSn (4 * √2 * ellipticKM (1 / 2)) (1 / 2)) := by positivity
  linarith

/-! ### 5. Solution IV: complex hyperbolic `sech + i tanh` limit (`Eqs. (B15)–(B17)`) -/

/-- Solution IV: complex hyperbolic `n = 1` limit `θ(t) = A sech(β t) + i B tanh(β t)`
(`Eq. (B15)`). -/
@[expose] noncomputable def hypSolIV (A B β t : ℝ) : ℂ :=
  (A : ℂ) * sechC (β * t) + Complex.I * (B : ℂ) * (Real.tanh (β * t) : ℂ)

@[simp]
theorem hypSolIV_apply (A B β t : ℝ) :
    hypSolIV A B β t =
      (A : ℂ) * sechC (β * t) + Complex.I * (B : ℂ) * (Real.tanh (β * t) : ℂ) := rfl

/-- Solution IV satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `B^2 = A^2`,
`2 b A^2 = β^2`, and `a = β^2 / 2` (`Eqs. (B15)–(B16)`). -/
theorem hypSolIV_ode {A B β a b : ℝ}
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolIV A B β) := by
  have hsol := hasComplexSecondDerivOn_lin_comb (A : ℂ) (B : ℂ)
    (fun t ↦ sechR (β * t)) (fun t ↦ -β * Real.tanh (β * t) * sechR (β * t))
    (fun t ↦ β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3))
    (fun t ↦ Real.tanh (β * t)) (fun t ↦ β * sechR (β * t) ^ 2)
    (fun t ↦ -2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2) a b
    (hasSecondDerivAt_sechR_scaled β) (hasSecondDerivAt_tanh_scaled β) ?_
  · convert hsol using 2 with t
    simp only [hypSolIV_apply, sechC_apply, sechR_apply]; push_cast; rfl
  · intro t
    have hts : (Real.tanh (β * t) : ℂ) ^ 2 + (sechR (β * t) : ℂ) ^ 2 = 1 := by
      exact_mod_cast tanh_sq_add_sechR_sq (β * t)
    have ht2 : (Real.tanh (β * t) : ℂ) ^ 2 = 1 - (sechR (β * t) : ℂ) ^ 2 := by
      linear_combination hts
    have ht3 : (Real.tanh (β * t) : ℂ) ^ 3 =
        (1 - (sechR (β * t) : ℂ) ^ 2) * (Real.tanh (β * t) : ℂ) := by
      linear_combination (Real.tanh (β * t) : ℂ) * ht2
    have h2a : 2 * (a : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast show 2 * a = β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hb
    have hbBc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hAB ▸ hb
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc, ht3, ht2,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
    ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution IV: `A^2 = 6` (`Eq. (B17)`). -/
theorem hypSolIV_pendulum_amplitude {A β a b : ℝ} (ha0 : a ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = β ^ 2 / 2) :
    A ^ 2 = 6 := by
  simpa using hyp_pendulum_amplitude_eq (c := 1) (d := 1) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 one_ne_zero hba (by linarith) (by linarith)

/-- As `n → 1⁻`, Solution II converges pointwise to Solution IV (`Eqs. (B7), (B15)`). -/
theorem hypSolII_tendsto_hypSolIV_nhdsLT_one (A B β t : ℝ) :
    Tendsto (fun n ↦ hypSolII A B β n t) (𝓝[<] 1) (𝓝 (hypSolIV A B β t)) := by
  have hdn : Tendsto (fun n ↦ (jacDn (β * t) n : ℂ)) (𝓝[<] 1) (𝓝 (sechC (β * t))) := by
    simpa [Function.comp_def, sechC_apply, sechR_apply] using
      (Complex.continuous_ofReal.tendsto (sechR (β * t))).comp (tendsto_jacDn_nhdsLT_one (β * t))
  have hsn : Tendsto (fun n ↦ (jacSn (β * t) n : ℂ)) (𝓝[<] 1)
      (𝓝 (Real.tanh (β * t) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_jacSn_nhdsLT_one (β * t))
  simpa [hypSolII_apply, hypSolIV_apply] using
    (hdn.const_mul (A : ℂ)).add ((tendsto_ofReal_sqrt_nhdsLT_one.const_mul (Complex.I * B)).mul hsn)

/-- As `n → 1⁻`, Solution III converges pointwise to Solution IV (`Eqs. (B11), (B15)`). -/
theorem hypSolIII_tendsto_hypSolIV_nhdsLT_one (A B β t : ℝ) :
    Tendsto (fun n ↦ hypSolIII A B β n t) (𝓝[<] 1) (𝓝 (hypSolIV A B β t)) := by
  have hcn : Tendsto (fun n ↦ (jacCn (β * t) n : ℂ)) (𝓝[<] 1) (𝓝 (sechC (β * t))) := by
    simpa [Function.comp_def, sechC_apply, sechR_apply] using
      (Complex.continuous_ofReal.tendsto (sechR (β * t))).comp (tendsto_jacCn_nhdsLT_one (β * t))
  have hsn : Tendsto (fun n ↦ (jacSn (β * t) n : ℂ)) (𝓝[<] 1)
      (𝓝 (Real.tanh (β * t) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_jacSn_nhdsLT_one (β * t))
  simpa [hypSolIII_apply, hypSolIV_apply] using
    tendsto_ofReal_sqrt_nhdsLT_one.mul ((hcn.const_mul (A : ℂ)).add (hsn.const_mul (Complex.I * B)))

/-- Asymptotic limit of Solution IV as `t → +∞` (`0 < β`): `θ(t) → i B` (`Eq. (B15)`). -/
theorem hypSolIV_tendsto_atTop (A B : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (hypSolIV A B β) atTop (𝓝 (Complex.I * (B : ℂ))) := by
  have htanh : Tendsto (fun t ↦ (Real.tanh (β * t) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
      (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hβ))
  convert ((tendsto_sechC_atTop hβ).const_mul (A : ℂ)).add
    (htanh.const_mul (Complex.I * (B : ℂ))) using 1
  · ext t; rfl
  · simp

/-- Asymptotic limit of Solution IV as `t → -∞` (`0 < β`): `θ(t) → -i B` (`Eq. (B15)`). -/
theorem hypSolIV_tendsto_atBot (A B : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (hypSolIV A B β) atBot (𝓝 (-(Complex.I * (B : ℂ)))) := by
  have htanh : Tendsto (fun t ↦ (Real.tanh (β * t) : ℂ)) atBot (𝓝 (-1 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp
      (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hβ))
  convert ((tendsto_sechC_atBot hβ).const_mul (A : ℂ)).add
    (htanh.const_mul (Complex.I * (B : ℂ))) using 1
  · ext t; rfl
  · simp

/-! ### 6. Solution V: real superposed `dn + √n cn` (`Eqs. (B18)–(B21)` repaired) -/

/-- Solution V (repairing `√m` to `√n` in `Eq. (B18)`): real superposed solution
`θ(t) = A dn(β t, n) + B √n cn(β t, n)`. -/
@[expose] noncomputable def hypSolV (A B β n t : ℝ) : ℝ :=
  A * jacDn (β * t) n + B * √n * jacCn (β * t) n

@[simp]
theorem hypSolV_apply (A B β n t : ℝ) :
    hypSolV A B β n t = A * jacDn (β * t) n + B * √n * jacCn (β * t) n := rfl

/-- Repaired ODE for Solution V (`Eqs. (B18)–(B19)`): for `0 ≤ n < 1`, `B^2 = A^2`,
`2 b A^2 = β^2`, and `a = (1 + n) β^2 / 2`, `hypSolV` satisfies `θ_{tt} = +a θ - b θ^3`
(`IsDefocusingCubicSol (-a) b`), NOT `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`). -/
theorem hypSolV_ode_repaired {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (1 + n) * β ^ 2 / 2) :
    IsDefocusingCubicSol (-a) b (hypSolV A B β n) := by
  refine ⟨fun t ↦ A * (-n * β * jacSn (β * t) n * jacCn (β * t) n) +
      B * √n * (-β * jacSn (β * t) n * jacDn (β * t) n), fun t _ ↦ ?_⟩
  obtain ⟨hdn1, hdn2⟩ := hasSecondDerivAt_jacDn_scaled hn0 hn1 β t
  obtain ⟨hcn1, hcn2⟩ := hasSecondDerivAt_jacCn_scaled hn0 hn1 β t
  refine ⟨(hdn1.const_mul A).add (hcn1.const_mul (B * √n)), ?_⟩
  convert (hdn2.const_mul A).add (hcn2.const_mul (B * √n)) using 1
  simp only [hypSolV_apply]
  have hsqrt2 : √n ^ 2 = n := Real.sq_sqrt hn0
  have hsc : jacSn (β * t) n ^ 2 + jacCn (β * t) n ^ 2 = 1 := jacSn_sq_add_jacCn_sq (β * t) n
  have hdn2eq : jacDn (β * t) n ^ 2 = 1 - n * jacSn (β * t) n ^ 2 := jacDn_sq hn0 hn1.le (β * t)
  have hcn2eq : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by linarith
  have hb' : b * A ^ 2 = β ^ 2 / 2 := by linarith
  have hbB' : b * B ^ 2 = β ^ 2 / 2 := by rw [hAB]; linarith
  set S := jacSn (β * t) n; set C := jacCn (β * t) n; set D := jacDn (β * t) n
  have hdn3 : D ^ 3 = (1 - n * S ^ 2) * D := by linear_combination D * hdn2eq
  have hcn3 : C ^ 3 = (1 - S ^ 2) * C := by linear_combination C * hcn2eq
  calc -(-a) * (A * D + B * √n * C) - b * (A * D + B * √n * C) ^ 3
      = a * (A * D + B * √n * C) - (b * A ^ 2) * (A * D ^ 3 + 3 * B * √n * D ^ 2 * C) -
          (b * B ^ 2) * (3 * A * √n ^ 2 * D * C ^ 2 + B * √n ^ 2 * √n * C ^ 3) := by ring
    _ = ((1 + n) * β ^ 2 / 2) * (A * D + B * √n * C) -
          (β ^ 2 / 2) * (A * ((1 - n * S ^ 2) * D) + 3 * B * √n * (1 - n * S ^ 2) * C) -
          (β ^ 2 / 2) * (3 * A * n * D * (1 - S ^ 2) + B * n * √n * ((1 - S ^ 2) * C)) := by
          rw [ha, hb', hbB', hsqrt2, hdn3, hdn2eq, hcn2eq, hcn3]
    _ = A * (β ^ 2 * ((2 - n) * D - 2 * ((1 - n * S ^ 2) * D))) +
          B * √n * (β ^ 2 * ((2 * n - 1) * C - 2 * n * ((1 - S ^ 2) * C))) := by ring
    _ = A * (β ^ 2 * ((2 - n) * D - 2 * D ^ 3)) +
          B * √n * (β ^ 2 * ((2 * n - 1) * C - 2 * n * C ^ 3)) := by rw [← hdn3, ← hcn3]

/-- Hyperbolic-like amplitude relation `A^2 = 6 / (1 + n)` when `b = a / 6` in the repaired
`+a θ - b θ^3` equation (`Eq. (B20)` algebraic formula). -/
theorem hypSolV_amplitude_eq {A β n a b : ℝ} (ha0 : a ≠ 0) (hn : 1 + n ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (1 + n) * β ^ 2 / 2) :
    A ^ 2 = 6 / (1 + n) := by
  simpa using hyp_pendulum_amplitude_eq (c := 1) (d := 1 + n) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 hn hba (by linarith) ha

/-- General disproof of verbatim `Eq. (B19)`: for any `0 ≤ n < 1`, `a ≠ 0`, `A ≠ 0`, `B^2 = A^2`,
`2 b A^2 = β^2`, and `a = (1 + n) β^2 / 2`, `hypSolV` is NOT a solution of `Eq. (B2)`. -/
theorem hypSolV_not_defocusingCubic {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (ha0 : a ≠ 0) (hA0 : A ≠ 0) (hAB : B ^ 2 = A ^ 2)
    (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (1 + n) * β ^ 2 / 2) :
    ¬ IsDefocusingCubicSol a b (hypSolV A B β n) := by
  intro hbad
  have heq := hasSecondDerivOn_unique (hypSolV_ode_repaired hn0 hn1 hAB hb ha) hbad 0
  have hth0 : hypSolV A B β n 0 = 0 := by
    have : 2 * a * hypSolV A B β n 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero ha0)
  simp only [hypSolV_apply, mul_zero, jacDn_apply, jacCn_apply,
    TauCeti.Real.jacobiDn_zero, TauCeti.Real.jacobiCn_zero, mul_one] at hth0
  have hsq : A ^ 2 = B ^ 2 * n := by
    calc A ^ 2 = (-B * √n) ^ 2 := by rw [show A = -B * √n by linarith]
      _ = B ^ 2 * √n ^ 2 := by ring
      _ = B ^ 2 * n := by rw [Real.sq_sqrt hn0]
  rw [hAB] at hsq
  rcases mul_eq_zero.mp (by linarith : A ^ 2 * (1 - n) = 0) with h0 | h0
  · exact hA0 (sq_eq_zero_iff.mp h0)
  · linarith

/-- Concrete counterexample refuting verbatim `Eqs. (B19)–(B20)` for Solution V (`n = 1 / 2`,
`β = 1`, `a = 3 / 4`, `b = 1 / 8`, `A = B = 2`). -/
theorem hypSolV_eqB19_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = A ∧ 2 * b * A ^ 2 = β ^ 2 ∧ a = (1 + n) * β ^ 2 / 2 ∧
      A ^ 2 = 6 / (1 + n) ∧ IsDefocusingCubicSol (-a) b (hypSolV A B β n) ∧
      ¬ IsDefocusingCubicSol a b (hypSolV A B β n) :=
  ⟨2, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl, by norm_num, by norm_num, by norm_num,
    hypSolV_ode_repaired (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num),
    hypSolV_not_defocusingCubic (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
      (by norm_num) (by norm_num)⟩

/-- Repaired time period `T(n) = 4 K(n) √(3 / (a A^2))` of Solution V (correcting `6` to `3`
in `Eq. (B21)`). -/
theorem hypSolV_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) :
    Function.Periodic (hypSolV A B β n) (4 * ellipticKM n * √(3 / (a * A ^ 2))) := by
  have hβT : β * (4 * ellipticKM n * √(3 / (a * A ^ 2))) = 4 * ellipticKM n := by
    simpa using hyp_period_mul_eq (d := 1) (A2 := A ^ 2) (K := ellipticKM n)
      hβ0 zero_lt_one hba (by linarith)
  have hper := hyp_periodic_four_km hn0 hn1 hβT
  intro t; have h2 := hper.2.1 t; have h3 := hper.2.2 t; dsimp only at h2 h3
  simp only [hypSolV_apply, h2, h3]

/-- Counterexample refuting verbatim `Eq. (B21)` (`4 K(n) √(6 / (a A^2))`) for Solution V. -/
theorem hypSolV_eqB21_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = A ∧ 2 * b * A ^ 2 = β ^ 2 ∧ a = (1 + n) * β ^ 2 / 2 ∧
      ¬ Function.Periodic (hypSolV A B β n) (4 * ellipticKM n * √(6 / (a * A ^ 2))) := by
  refine ⟨2, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  intro hper
  have h0 := hper 0
  have harg : 4 * ellipticKM (1 / 2) * √(6 / (3 / 4 * 2 ^ 2)) =
      4 * √2 * ellipticKM (1 / 2) := by
    rw [show (6 : ℝ) / (3 / 4 * 2 ^ 2) = 2 by norm_num]; ring
  simp only [hypSolV_apply, mul_zero, zero_add, one_mul, jacDn_apply, jacCn_apply,
    TauCeti.Real.jacobiDn_zero, TauCeti.Real.jacobiCn_zero, mul_one] at h0
  rw [harg] at h0
  have hdn_le := TauCeti.Real.jacobiDn_le_one (√(1 / 2)) (4 * √2 * ellipticKM (1 / 2))
  have hcn_lt := jacCn_four_sqrt_two_km_neg (n := 1 / 2) (by norm_num) (by norm_num)
  rw [jacCn_apply] at hcn_lt
  have hr : 0 < √(1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-! ### 7. Solution VI: rational `sn / (1 + B cn^2)` and `Eqs. (B22)–(B27)` -/

/-- Solution VI: rational periodic solution `θ(t) = A sn(β t, n) / (1 + B cn^2(β t, n))`
(`Eq. (B22)`). -/
@[expose] noncomputable def hypSolVI (A B β n t : ℝ) : ℝ :=
  A * jacSn (β * t) n / (1 + B * jacCn (β * t) n ^ 2)

@[simp]
theorem hypSolVI_apply (A B β n t : ℝ) :
    hypSolVI A B β n t = A * jacSn (β * t) n / (1 + B * jacCn (β * t) n ^ 2) := rfl

private theorem hypSolVI_denom_ne_zero {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (u : ℝ) :
    1 + (√n / (1 - √n)) * jacCn u n ^ 2 ≠ 0 := by
  have hr0 : 0 < √n := Real.sqrt_pos.mpr hn0
  have hr1 : √n < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)
  have hB : 0 < √n / (1 - √n) := div_pos hr0 (sub_pos.mpr hr1)
  have hcn2 : 0 ≤ jacCn u n ^ 2 := sq_nonneg _
  positivity

/-- Sharp positivity threshold for `a = (1 + n - 6 √n) β^2 > 0` in Solution VI (`Eq. (B23)`):
on `0 ≤ n ≤ 1`, `1 + n - 6 √n > 0` iff `n < 17 - 12 √2` (`≈ 0.02944 > 1 / 36`). -/
theorem hypSolVI_a_coeff_pos_iff {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1) :
    0 < 1 + n - 6 * √n ↔ n < 17 - 12 * √2 := by
  have hnr : √n ^ 2 = n := Real.sq_sqrt hn0
  have h2r : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √n := Real.sqrt_nonneg n
  have hr1 : √n ≤ 1 := Real.sqrt_le_one.mpr hn1
  have h2pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hpos
    have hsq : (2 * √2) ^ 2 < (3 - √n) ^ 2 := by nlinarith
    have hlin : 2 * √2 < 3 - √n := by nlinarith
    have hsq2 : √n ^ 2 < (3 - 2 * √2) ^ 2 := by nlinarith
    nlinarith
  · intro hlt
    have hsq2 : √n ^ 2 < (3 - 2 * √2) ^ 2 := by nlinarith
    have hlin : √n < 3 - 2 * √2 := by nlinarith
    have hsq : (2 * √2) ^ 2 < (3 - √n) ^ 2 := by nlinarith
    nlinarith

/-- Witness `n = 7 / 250` showing Solution VI's `a > 0` regime extends strictly past `1 / 36`. -/
theorem hypSolVI_domain_wider_than_one_thirty_sixth :
    ∃ n : ℝ, 1 / 36 < n ∧ n < 17 - 12 * √2 ∧ 0 < 1 + n - 6 * √n := by
  refine ⟨7 / 250, by norm_num, ?_, ?_⟩
  · have h2 : 12 * √2 < 17 - 7 / 250 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  · exact (hypSolVI_a_coeff_pos_iff (by norm_num) (by norm_num)).mpr (by
      have h2 : 12 * √2 < 17 - 7 / 250 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith)

/-- Solution VI satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 < n < 1`,
`B = √n / (1 - √n)`, `a = (1 + n - 6 √n) β^2`, and `b A^2 = 8 √n β^2` (`Eqs. (B22)–(B23)`). -/
theorem hypSolVI_ode {A B β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hB : B = √n / (1 - √n)) (ha : a = (1 + n - 6 * √n) * β ^ 2)
    (hb : b * A ^ 2 = 8 * √n * β ^ 2) :
    IsDefocusingCubicSol a b (hypSolVI A B β n) := by
  have hr1 : 1 - √n ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)))
  have hQ0 : ∀ t, (1 - √n) + √n * jacCn (β * t) n ^ 2 ≠ 0 := by
    intro t; have h0 := hypSolVI_denom_ne_zero hn0 hn1 (β * t)
    intro h1; apply h0
    have h2 : 1 + √n / (1 - √n) * jacCn (β * t) n ^ 2 =
        ((1 - √n) + √n * jacCn (β * t) n ^ 2) / (1 - √n) := by field_simp [hr1]
    rw [h2, h1, zero_div]
  have hQderiv : ∀ t,
      HasDerivAt (fun s ↦ 2 * √n * jacCn (β * s) n * (-β * jacSn (β * s) n * jacDn (β * s) n))
        (2 * √n * ((-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 +
          jacCn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n -
            2 * n * jacCn (β * t) n ^ 3)))) t := by
    intro t
    convert ((hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t).1.const_mul (2 * √n)).mul
      (hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t).2 using 1; ring
  have hsol := hasSecondDerivOn_div
    (fun t ↦ A * (1 - √n) * jacSn (β * t) n)
    (fun t ↦ A * (1 - √n) * (β * jacCn (β * t) n * jacDn (β * t) n))
    (fun t ↦ A * (1 - √n) * (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)))
    (fun t ↦ (1 - √n) + √n * jacCn (β * t) n ^ 2)
    (fun t ↦ 2 * √n * jacCn (β * t) n * (-β * jacSn (β * t) n * jacDn (β * t) n))
    (fun t ↦ 2 * √n * ((-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 +
      jacCn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))))
    (fun t ↦ -a * hypSolVI A B β n t - b * hypSolVI A B β n t ^ 3)
    (fun t ↦ ⟨(hasSecondDerivAt_jacSn_scaled hn0.le hn1 β t).1.const_mul _,
      (hasSecondDerivAt_jacSn_scaled hn0.le hn1 β t).2.const_mul _⟩)
    (fun t ↦ ⟨(by convert (((hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t).1.pow 2).const_mul
        (√n)).const_add (1 - √n) using 1; ring), hQderiv t⟩)
    hQ0 ?_
  · rw [isDefocusingCubicSol_iff]; convert hsol using 1
    ext t; simp only [hypSolVI_apply, hB]; field_simp [hr1]
  · intro t
    set Q := (1 - √n) + √n * jacCn (β * t) n ^ 2
    have hQt : Q ≠ 0 := hQ0 t
    have hqeq : hypSolVI A B β n t = A * (1 - √n) * jacSn (β * t) n / Q := by
      simp only [hypSolVI_apply, hB, Q]; field_simp [hr1]
    rw [hqeq, show (-a * (A * (1 - √n) * jacSn (β * t) n / Q) -
        b * (A * (1 - √n) * jacSn (β * t) n / Q) ^ 3) * Q ^ 3 =
        -a * (A * (1 - √n) * jacSn (β * t) n) * Q ^ 2 -
          (b * A ^ 2) * A * (1 - √n) ^ 3 * jacSn (β * t) n ^ 3 by field_simp [hQt], ha, hb]
    have hsqrt2 : √n ^ 2 = n := Real.sq_sqrt hn0.le
    have hsqrt3 : √n ^ 3 = n * √n := by rw [pow_succ, hsqrt2]
    have hsqrt4 : √n ^ 4 = n ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsqrt2]
    have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 : jacDn (β * t) n ^ 2 = 1 - n * jacSn (β * t) n ^ 2 := jacDn_sq hn0.le hn1.le (β * t)
    have hcn4 : jacCn (β * t) n ^ 4 = (1 - jacSn (β * t) n ^ 2) ^ 2 := by
      linear_combination (jacCn (β * t) n ^ 2 + (1 - jacSn (β * t) n ^ 2)) * hcn2
    have hcn6 : jacCn (β * t) n ^ 6 = (1 - jacSn (β * t) n ^ 2) ^ 3 := by
      linear_combination (jacCn (β * t) n ^ 4 + jacCn (β * t) n ^ 2 * (1 - jacSn (β * t) n ^ 2) +
        (1 - jacSn (β * t) n ^ 2) ^ 2) * hcn2
    dsimp only [Q]; ring_nf
    rw [hcn6, hcn4, hcn2, hdn2, hsqrt4, hsqrt3, hsqrt2]; ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution VI:
`A^2 = 48 √n / (1 + n - 6 √n)` (`Eq. (B24)`). -/
theorem hypSolVI_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (_hn : 1 + n - 6 * √n ≠ 0)
    (hba : b = a / 6) (ha : a = (1 + n - 6 * √n) * β ^ 2) (hb : b * A ^ 2 = 8 * √n * β ^ 2) :
    A ^ 2 = 48 * √n / (1 + n - 6 * √n) := by
  have hβ : β ≠ 0 := fun h0 ↦ ha0 (by rw [ha, h0]; ring)
  have h1 : a * A ^ 2 = 48 * √n * β ^ 2 := by rw [hba] at hb; linarith
  calc A ^ 2 = (a * A ^ 2) / a := by field_simp [ha0]
    _ = (48 * √n * β ^ 2) / ((1 + n - 6 * √n) * β ^ 2) := by rw [h1, ha]
    _ = 48 * √n / (1 + n - 6 * √n) := by field_simp [_hn, hβ]

/-- Time period `T(n) = 4 K(n) √((1 + n - 6 √n) / a)` of Solution VI (`Eq. (B25)`). -/
theorem hypSolVI_periodic {A B β n a : ℝ} (ha0 : 0 < a) (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (ha : a = (1 + n - 6 * √n) * β ^ 2) :
    Function.Periodic (hypSolVI A B β n) (4 * ellipticKM n * √((1 + n - 6 * √n) / a)) := by
  have hpos : 0 < 1 + n - 6 * √n := by nlinarith [sq_pos_of_pos hβ0]
  have h1 : (1 + n - 6 * √n) / a = (1 / β) ^ 2 := by
    rw [ha]; field_simp [hβ0.ne', ha0.ne', hpos.ne']
  have hβT : β * (4 * ellipticKM n * √((1 + n - 6 * √n) / a)) = 4 * ellipticKM n := by
    rw [h1, Real.sqrt_sq (by positivity)]; field_simp [hβ0.ne']
  have hper := hyp_periodic_four_km hn0 hn1 hβT
  intro t; have h1' := hper.1 t; have h2' := hper.2.1 t; dsimp only at h1' h2'
  simp only [hypSolVI_apply, h1', h2']

/-- Jacobi elliptic addition identity (`Eq. (B26)`):
`sn(y + Δ, n) + sn(y - Δ, n) = 2 sn(y, n) cn(Δ, n) / (dn(Δ, n) (1 + B cn^2(y, n)))`
where `B = n sn^2(Δ, n) / dn^2(Δ, n)`. -/
theorem jacSn_add_add_jacSn_sub {n B y Δ : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hB : B = n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) :
    jacSn (y + Δ) n + jacSn (y - Δ) n =
      2 * jacSn y n * jacCn Δ n / (jacDn Δ n * (1 + B * jacCn y n ^ 2)) := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have hden_pos : 0 < 1 - (√n) ^ 2 * jacSn y n ^ 2 * jacSn Δ n ^ 2 :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 y Δ
  rw [Real.sq_sqrt hn0] at hden_pos
  have hden : 1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 ≠ 0 := hden_pos.ne'
  have hadd : jacSn (y + Δ) n =
      (jacSn y n * jacCn Δ n * jacDn Δ n + jacSn Δ n * jacCn y n * jacDn y n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, Real.sq_sqrt hn0] using
      TauCeti.Real.jacobiSn_add hk2 y Δ
  have hsub : jacSn (y - Δ) n =
      (jacSn y n * jacCn Δ n * jacDn Δ n - jacSn Δ n * jacCn y n * jacDn y n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    have h := TauCeti.Real.jacobiSn_add hk2 y (-Δ)
    rw [← sub_eq_add_neg, Real.sq_sqrt hn0, TauCeti.Real.jacobiSn_neg,
      TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg] at h
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, neg_sq, mul_neg, neg_mul,
      ← sub_eq_add_neg] using h
  have hsc : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hdn2 : jacDn Δ n ^ 2 = 1 - n * jacSn Δ n ^ 2 := jacDn_sq hn0 hn1.le Δ
  have hdn0 : jacDn Δ n ≠ 0 := (jacDn_pos hn0 hn1 Δ).ne'
  have hden_eq : jacDn Δ n ^ 2 * (1 + B * jacCn y n ^ 2) =
      1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 := by
    have hmul : jacDn Δ n ^ 2 * (1 + B * jacCn y n ^ 2) =
        jacDn Δ n ^ 2 + n * jacSn Δ n ^ 2 * jacCn y n ^ 2 := by
      rw [hB]; field_simp [pow_ne_zero 2 hdn0]
    rw [hmul, hdn2]
    linear_combination (n * jacSn Δ n ^ 2) * hsc
  rw [hadd, hsub, ← add_div, ← hden_eq,
    show (jacSn y n * jacCn Δ n * jacDn Δ n + jacSn Δ n * jacCn y n * jacDn y n) +
      (jacSn y n * jacCn Δ n * jacDn Δ n - jacSn Δ n * jacCn y n * jacDn y n) =
      jacDn Δ n * (2 * jacSn y n * jacCn Δ n) by ring,
    sq, mul_assoc (jacDn Δ n), mul_div_mul_left _ _ hdn0]

/-- No real shift `Δ` realizes `B = √n / (1 - √n)` in `Eqs. (B26)–(B27)` for `0 < n < 1`
(requiring `sn^2(Δ, n) = 1 / √n > 1`, i.e., complex `Δ`). -/
theorem hypSolVI_no_real_delta {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (Δ : ℝ) :
    n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2 ≠ √n / (1 - √n) := by
  have hr0 : 0 < √n := Real.sqrt_pos.mpr hn0
  have hr1 : √n < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)
  have hdn0 : jacDn Δ n ^ 2 ≠ 0 := pow_ne_zero 2 (jacDn_pos hn0.le hn1 Δ).ne'
  have hdn2 : jacDn Δ n ^ 2 = 1 - n * jacSn Δ n ^ 2 := jacDn_sq hn0.le hn1.le Δ
  have hsn1 : jacSn Δ n ^ 2 ≤ 1 := by linarith [jacSn_sq_add_jacCn_sq Δ n, sq_nonneg (jacCn Δ n)]
  intro h
  have h1 : n * jacSn Δ n ^ 2 * (1 - √n) = √n * jacDn Δ n ^ 2 :=
    (div_eq_div_iff hdn0 (sub_ne_zero.mpr hr1.ne')).mp h
  rw [hdn2] at h1
  have hns : n * jacSn Δ n ^ 2 = √n := by linarith
  have hnr : n = √n ^ 2 := (Real.sq_sqrt hn0.le).symm
  nlinarith

/-- Counterexample refuting verbatim real two-kink formula `Eq. (B27)` for Solution VI across all
`Δ : ℝ` (`n = 1 / 64`, `a = 1`, `b = 1 / 6`, evaluated at `t = K(n) / β`). -/
theorem hypSolVI_eqB27_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n < 1 / 36 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = √n / (1 - √n) ∧ a = (1 + n - 6 * √n) * β ^ 2 ∧ b * A ^ 2 = 8 * √n * β ^ 2 ∧
      IsDefocusingCubicSol a b (hypSolVI A B β n) ∧
      ∀ Δ : ℝ, ∃ t : ℝ, hypSolVI A B β n t ≠
        2 * √n / (a * √(1 + n - 6 * √n)) * (jacSn (β * t + Δ) n + jacSn (β * t - Δ) n) := by
  have h64 : √(1 / 64 : ℝ) = 1 / 8 := by
    rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h17 : √(17 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨8 * √6 / √17, 1 / 7, 8 / √17, 1 / 64, 1, 1 / 6, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h64]; norm_num
  · rw [h64, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [h64, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · exact hypSolVI_ode (by norm_num) (by norm_num) (by rw [h64]; norm_num)
      (by rw [h64, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [h64, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num)
  · intro Δ
    refine ⟨ellipticKM (1 / 64) / (8 / √17), ?_⟩
    have harg : (8 / √17) * (ellipticKM (1 / 64) / (8 / √17)) = ellipticKM (1 / 64) := by
      field_simp [h17]
    have hsn1 : jacSn (ellipticKM (1 / 64)) (1 / 64) = 1 := by
      simpa [jacSn_apply, ellipticKM_apply] using
        TauCeti.Real.jacobiSn_legendreK (k := √(1 / 64)) (by rw [h64]; norm_num)
    have hcn0 : jacCn (ellipticKM (1 / 64)) (1 / 64) = 0 := by
      simpa [jacCn_apply, ellipticKM_apply] using
        TauCeti.Real.jacobiCn_legendreK (k := √(1 / 64)) (by rw [h64]; norm_num)
    have h1764 : √(1 + (1 / 64 : ℝ) - 6 * √(1 / 64)) = √17 / 8 := by
      rw [h64, show (1 + 1 / 64 - 6 * (1 / 8) : ℝ) = 17 / 64 by norm_num,
        Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb1 : |jacSn (ellipticKM (1 / 64) + Δ) (1 / 64)| ≤ 1 := by
      rw [jacSn_apply, TauCeti.Real.jacobiSn_def]; exact Real.abs_sin_le_one _
    have hb2 : |jacSn (ellipticKM (1 / 64) - Δ) (1 / 64)| ≤ 1 := by
      rw [jacSn_apply, TauCeti.Real.jacobiSn_def]; exact Real.abs_sin_le_one _
    have hsum_le : jacSn (ellipticKM (1 / 64) + Δ) (1 / 64) +
        jacSn (ellipticKM (1 / 64) - Δ) (1 / 64) ≤ 2 := by
      linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2]
    intro heq
    rw [h1764] at heq
    simp only [hypSolVI_apply, harg, hsn1, hcn0, h64] at heq
    have heq' : 8 * √6 / √17 = (2 / √17) *
        (jacSn (ellipticKM (1 / 64) + Δ) (1 / 64) + jacSn (ellipticKM (1 / 64) - Δ) (1 / 64)) := by
      field_simp [h17] at heq ⊢; linarith
    have h6gt : 1 < √6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
    have h17pos : 0 < √17 := Real.sqrt_pos.mpr (by norm_num)
    have hle : (2 / √17) * (jacSn (ellipticKM (1 / 64) + Δ) (1 / 64) +
        jacSn (ellipticKM (1 / 64) - Δ) (1 / 64)) ≤ 4 / √17 := by
      linarith [mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 / √17 by positivity),
        show (2 / √17) * 2 = 4 / √17 by ring]
    have hlt : 4 / √17 < 8 * √6 / √17 := div_lt_div_of_pos_right (by linarith) h17pos
    linarith

/-! ### 8. Solution VII: complex PT-invariant `(dn + i √n sn) / (D + cn)` (`Eqs. (B36)–(B39)`) -/

/-- Solution VII: complex PT-invariant rational solution
`θ(t) = (A dn(β t, n) + i B √n sn(β t, n)) / (D + cn(β t, n))` (`Eq. (B36)`). -/
@[expose] noncomputable def hypSolVII (A B D β n t : ℝ) : ℂ :=
  ((A : ℂ) * (jacDn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ)) /
    ((D : ℂ) + (jacCn (β * t) n : ℂ))

@[simp]
theorem hypSolVII_apply (A B D β n t : ℝ) :
    hypSolVII A B D β n t =
      ((A : ℂ) * (jacDn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ)) /
        ((D : ℂ) + (jacCn (β * t) n : ℂ)) := rfl

private theorem one_lt_D_add_jacCn {D : ℝ} (hD : 1 < D) (u n : ℝ) : 0 < D + jacCn u n := by
  have hcn : -1 ≤ jacCn u n := by
    rw [jacCn_apply, TauCeti.Real.jacobiCn_def]; exact Real.neg_one_le_cos _
  linarith

/-- Solution VII satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 ≤ n < 1`, `1 < D`,
`2 b A^2 = (D^2 - 1) β^2`, `2 n b B^2 = (n D^2 + 1 - n) β^2`, and `a = (2 n - 1) β^2 / 2`
(`Eqs. (B36)–(B37)`). -/
theorem hypSolVII_ode {A B D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 < D)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (hbB : 2 * n * b * B ^ 2 = (n * D ^ 2 + 1 - n) * β ^ 2)
    (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolVII A B D β n) := by
  have hsol := hasComplexSecondDerivOn_rat_lin_comb (A : ℂ) ((B : ℂ) * (√n : ℂ))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    D a b (hasSecondDerivAt_jacDn_scaled hn0 hn1 β) (hasSecondDerivAt_jacSn_scaled hn0 hn1 β)
    (hasSecondDerivAt_jacCn_scaled hn0 hn1 β) (fun t ↦ (one_lt_D_add_jacCn hD (β * t) n).ne') ?_
  · convert hsol using 2 with t; simp only [hypSolVII_apply]; ring
  · intro t
    have hsqrt2 : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0
    have hsc : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
    have hcn2 : (jacCn (β * t) n : ℂ) ^ 2 = 1 - (jacSn (β * t) n : ℂ) ^ 2 := by
      linear_combination hsc
    have hdn2 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
      exact_mod_cast jacDn_sq hn0 hn1.le (β * t)
    have hcn3 : (jacCn (β * t) n : ℂ) ^ 3 =
        (1 - (jacSn (β * t) n : ℂ) ^ 2) * (jacCn (β * t) n : ℂ) := by
      linear_combination (jacCn (β * t) n : ℂ) * hcn2
    have hdn3 : (jacDn (β * t) n : ℂ) ^ 3 =
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2) * (jacDn (β * t) n : ℂ) := by
      linear_combination (jacDn (β * t) n : ℂ) * hdn2
    have h2a : 2 * (a : ℂ) = (2 * (n : ℂ) - 1) * (β : ℂ) ^ 2 := by
      exact_mod_cast show 2 * a = (2 * n - 1) * β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by exact_mod_cast hbA
    have hbBc : 2 * (b : ℂ) * ((B : ℂ) * (√n : ℂ)) ^ 2 =
        ((n : ℂ) * (D : ℂ) ^ 2 + 1 - (n : ℂ)) * (β : ℂ) ^ 2 := by
      have hc : 2 * (n : ℂ) * (b : ℂ) * (B : ℂ) ^ 2 =
          ((n : ℂ) * (D : ℂ) ^ 2 + 1 - (n : ℂ)) * (β : ℂ) ^ 2 := by exact_mod_cast hbB
      linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * hsqrt2 + hc
    have hcn4 : (jacCn (β * t) n : ℂ) ^ 4 = (1 - (jacSn (β * t) n : ℂ) ^ 2) ^ 2 := by
      linear_combination ((jacCn (β * t) n : ℂ) ^ 2 + (1 - (jacSn (β * t) n : ℂ) ^ 2)) * hcn2
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
    ring_nf
    rw [hdn3, hcn4, hcn3, hdn2, hcn2]
    ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution VII:
`A^2 = 6 (D^2 - 1) / (2 n - 1)` (`Eq. (B38)`). -/
theorem hypSolVII_pendulum_amplitude {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn : 2 * n - 1 ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    A ^ 2 = 6 * (D ^ 2 - 1) / (2 * n - 1) :=
  hyp_pendulum_amplitude_eq ha0 hn hba hbA ha

/-- Repaired time period `T(n) = 4 K(n) √(3 (D^2 - 1) / (a A^2))` of Solution VII (correcting `6`
to `3` in `Eq. (B39)`). -/
theorem hypSolVII_periodic {A B D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 < D) (hba : b = a / 6)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2) :
    Function.Periodic (hypSolVII A B D β n)
      (4 * ellipticKM n * √(3 * (D ^ 2 - 1) / (a * A ^ 2))) := by
  have hβT : β * (4 * ellipticKM n * √(3 * (D ^ 2 - 1) / (a * A ^ 2))) = 4 * ellipticKM n :=
    hyp_period_mul_eq hβ0 (by nlinarith) hba hbA
  have hper := hyp_periodic_four_km hn0 hn1 hβT
  intro t; have h1 := hper.1 t; have h2 := hper.2.1 t; have h3 := hper.2.2 t
  dsimp only at h1 h2 h3; simp only [hypSolVII_apply, h1, h2, h3]

/-- Counterexample refuting verbatim `Eq. (B39)` (`4 K(n) √(6 (D^2 - 1) / (a A^2))`) for
Solution VII. -/
theorem hypSolVII_eqB39_counterexample :
    ∃ A B D β n a b : ℝ, 1 / 2 < n ∧ n < 1 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧ 2 * n * b * B ^ 2 = (n * D ^ 2 + 1 - n) * β ^ 2 ∧
      a = (2 * n - 1) * β ^ 2 / 2 ∧ A ^ 2 = 6 * (D ^ 2 - 1) / (2 * n - 1) ∧
      IsComplexDefocusingCubicSol a b (hypSolVII A B D β n) ∧
      ¬ Function.Periodic (hypSolVII A B D β n)
        (4 * ellipticKM n * √(6 * (D ^ 2 - 1) / (a * A ^ 2))) := by
  refine ⟨6, √52, 2, 1, 3 / 4, 1 / 4, 1 / 24, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact hypSolVII_ode (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  · intro hper
    have him := congrArg Complex.im (hper 0)
    have harg : 4 * ellipticKM (3 / 4) * √(6 * (2 ^ 2 - 1) / (1 / 4 * 6 ^ 2)) =
        4 * √2 * ellipticKM (3 / 4) := by
      rw [show 6 * ((2 : ℝ) ^ 2 - 1) / (1 / 4 * 6 ^ 2) = 2 by norm_num]; ring
    simp only [hypSolVII_apply, one_mul, mul_zero, zero_add, harg] at him
    have hsn := jacSn_four_sqrt_two_km_pos (n := 3 / 4) (by norm_num) (by norm_num)
    have hne := complex_div_ofReal_im_ne_of_pos
      (a0 := 6 * jacDn 0 (3 / 4)) (b0 := √52 * √(3 / 4) * jacSn 0 (3 / 4))
      (c0 := 2 + jacCn 0 (3 / 4)) (a1 := 6 * jacDn (4 * √2 * ellipticKM (3 / 4)) (3 / 4))
      (b1 := √52 * √(3 / 4) * jacSn (4 * √2 * ellipticKM (3 / 4)) (3 / 4))
      (c1 := 2 + jacCn (4 * √2 * ellipticKM (3 / 4)) (3 / 4))
      (by simp [jacSn_apply, TauCeti.Real.jacobiSn_zero])
      (one_lt_D_add_jacCn (by norm_num) 0 (3 / 4)).ne' (by positivity)
      (one_lt_D_add_jacCn (by norm_num) _ _)
    apply hne; convert him using 2 <;> push_cast <;> ring

/-! ### 9. Solution VIII: complex hyperbolic `(sech + i tanh) / (D + sech)` (`Eqs. (B40)–(B42)`) -/

/-- Solution VIII: complex hyperbolic `n = 1` limit
`θ(t) = (A sech(β t) + i B tanh(β t)) / (D + sech(β t))` (`Eq. (B40)`). -/
@[expose] noncomputable def hypSolVIII (A B D β t : ℝ) : ℂ :=
  ((A : ℂ) * sechC (β * t) + Complex.I * (B : ℂ) * (Real.tanh (β * t) : ℂ)) /
    ((D : ℂ) + sechC (β * t))

@[simp]
theorem hypSolVIII_apply (A B D β t : ℝ) :
    hypSolVIII A B D β t =
      ((A : ℂ) * sechC (β * t) + Complex.I * (B : ℂ) * (Real.tanh (β * t) : ℂ)) /
        ((D : ℂ) + sechC (β * t)) := rfl

private theorem one_lt_D_add_sechR {D : ℝ} (hD : 1 < D) (u : ℝ) : 0 < D + sechR u := by
  have hs : 0 ≤ sechR u := inv_nonneg.mpr (Real.cosh_pos u).le
  linarith

/-- Solution VIII satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `1 < D`,
`2 b A^2 = (D^2 - 1) β^2`, `2 b B^2 = D^2 β^2`, and `a = β^2 / 2` (`Eqs. (B40)–(B41)`). -/
theorem hypSolVIII_ode {A B D β a b : ℝ} (hD : 1 < D)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = D ^ 2 * β ^ 2)
    (ha : a = β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolVIII A B D β) := by
  have hsol := hasComplexSecondDerivOn_rat_lin_comb (A : ℂ) (B : ℂ)
    (fun t ↦ sechR (β * t)) (fun t ↦ -β * Real.tanh (β * t) * sechR (β * t))
    (fun t ↦ β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3))
    (fun t ↦ Real.tanh (β * t)) (fun t ↦ β * sechR (β * t) ^ 2)
    (fun t ↦ -2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2)
    (fun t ↦ sechR (β * t)) (fun t ↦ -β * Real.tanh (β * t) * sechR (β * t))
    (fun t ↦ β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3))
    D a b (hasSecondDerivAt_sechR_scaled β) (hasSecondDerivAt_tanh_scaled β)
    (hasSecondDerivAt_sechR_scaled β) (fun t ↦ (one_lt_D_add_sechR hD (β * t)).ne') ?_
  · convert hsol using 2 with t
    simp only [hypSolVIII_apply, sechC_apply, sechR_apply]; push_cast; rfl
  · intro t
    have hts : (Real.tanh (β * t) : ℂ) ^ 2 + (sechR (β * t) : ℂ) ^ 2 = 1 := by
      exact_mod_cast tanh_sq_add_sechR_sq (β * t)
    have h2a : 2 * (a : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast show 2 * a = β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by exact_mod_cast hbA
    have hbBc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (D : ℂ) ^ 2 * (β : ℂ) ^ 2 := by exact_mod_cast hbB
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc, show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
    linear_combination (-4 * (A : ℂ) * (β : ℂ) ^ 2 * (sechR (β * t) : ℂ) ^ 2 * (D : ℂ) +
      4 * Complex.I * (B : ℂ) * (β : ℂ) ^ 2 * (sechR (β * t) : ℂ) ^ 2 *
        (Real.tanh (β * t) : ℂ) -
      (D : ℂ) ^ 2 * (β : ℂ) ^ 2 * (3 * (A : ℂ) * (sechR (β * t) : ℂ) +
        Complex.I * (B : ℂ) * (Real.tanh (β * t) : ℂ))) * hts

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution VIII: `A^2 = 6 (D^2 - 1)`
(`Eq. (B42)`). -/
theorem hypSolVIII_pendulum_amplitude {A D β a b : ℝ} (ha0 : a ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2) (ha : a = β ^ 2 / 2) :
    A ^ 2 = 6 * (D ^ 2 - 1) := by
  simpa using hyp_pendulum_amplitude_eq ha0 one_ne_zero hba hbA (by linarith)

/-- As `n → 1⁻`, Solution VII converges pointwise to Solution VIII (`Eqs. (B36), (B40)`). -/
theorem hypSolVII_tendsto_hypSolVIII_nhdsLT_one (A B : ℝ) {D : ℝ} (hD : 1 < D) (β t : ℝ) :
    Tendsto (fun n ↦ hypSolVII A B D β n t) (𝓝[<] 1) (𝓝 (hypSolVIII A B D β t)) := by
  have hdn : Tendsto (fun n ↦ (jacDn (β * t) n : ℂ)) (𝓝[<] 1) (𝓝 (sechC (β * t))) := by
    simpa [Function.comp_def, sechC_apply, sechR_apply] using
      (Complex.continuous_ofReal.tendsto (sechR (β * t))).comp (tendsto_jacDn_nhdsLT_one (β * t))
  have hcn : Tendsto (fun n ↦ (jacCn (β * t) n : ℂ)) (𝓝[<] 1) (𝓝 (sechC (β * t))) := by
    simpa [Function.comp_def, sechC_apply, sechR_apply] using
      (Complex.continuous_ofReal.tendsto (sechR (β * t))).comp (tendsto_jacCn_nhdsLT_one (β * t))
  have hsn : Tendsto (fun n ↦ (jacSn (β * t) n : ℂ)) (𝓝[<] 1)
      (𝓝 (Real.tanh (β * t) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_jacSn_nhdsLT_one (β * t))
  have hden0 : (D : ℂ) + sechC (β * t) ≠ 0 := by
    rw [sechC_apply, ← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_inv,
      ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by have := (Real.cosh_pos (β * t)).le; positivity)
  convert (((hdn.const_mul (A : ℂ)).add
    ((tendsto_ofReal_sqrt_nhdsLT_one.const_mul (Complex.I * B)).mul hsn)).div
    (hcn.const_add (D : ℂ)) hden0) using 1
  · ext n; rfl
  · simp [hypSolVIII_apply]

/-- Asymptotic limit of Solution VIII as `t → +∞` (`0 < β`, `D ≠ 0`): `θ(t) → i B / D`
(`Eq. (B40)`). -/
theorem hypSolVIII_tendsto_atTop (A B : ℝ) {D β : ℝ} (hD : D ≠ 0) (hβ : 0 < β) :
    Tendsto (hypSolVIII A B D β) atTop (𝓝 (Complex.I * (B : ℂ) / (D : ℂ))) := by
  have htanh : Tendsto (fun t ↦ (Real.tanh (β * t) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
      (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hβ))
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  convert (((tendsto_sechC_atTop hβ).const_mul (A : ℂ)).add
    (htanh.const_mul (Complex.I * (B : ℂ)))).div
    ((tendsto_sechC_atTop hβ).const_add (D : ℂ)) (by simpa using hDc) using 1
  · ext t; rfl
  · simp

/-- Asymptotic limit of Solution VIII as `t → -∞` (`0 < β`, `D ≠ 0`): `θ(t) → -i B / D`
(`Eq. (B40)`). -/
theorem hypSolVIII_tendsto_atBot (A B : ℝ) {D β : ℝ} (hD : D ≠ 0) (hβ : 0 < β) :
    Tendsto (hypSolVIII A B D β) atBot (𝓝 (-(Complex.I * (B : ℂ)) / (D : ℂ))) := by
  have htanh : Tendsto (fun t ↦ (Real.tanh (β * t) : ℂ)) atBot (𝓝 (-1 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp
      (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hβ))
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  convert (((tendsto_sechC_atBot hβ).const_mul (A : ℂ)).add
    (htanh.const_mul (Complex.I * (B : ℂ)))).div
    ((tendsto_sechC_atBot hβ).const_add (D : ℂ)) (by simpa using hDc) using 1
  · ext t; rfl
  · simp

end Papers.arxiv_2512_12169

