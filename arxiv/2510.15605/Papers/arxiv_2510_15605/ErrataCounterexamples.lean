module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yelda Gülfırat, Mehmet Ünver, "New
   generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators",
   arXiv:2510.15605 (v1), https://arxiv.org/abs/2510.15605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15605.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples to the Literal Formulas of Section 3

This module formalizes standard Lean axioms disproofs for the literal closed-form formulas of
Section 3 of Gülfırat and Ünver (arXiv:2510.15605v1):

- **Note 2** (Definition 9 and Proposition 1): All four literal algebraic operations
  (`A₁ ⊕_q A₂`, `A₁ ⊗_q A₂`, `λ_q A₁`, `A₁^{λ_q}`) violate the `q`-rung orthopair constraint
  `(μ^{Re})^q + (ν^{Re})^q ≤ 1` at `q = 2` (and `λ = 1 ≥ 0`) on valid `CCQROFV 2` inputs,
  under both readings of the LaTeX expression `\mathrm{erf}(t)^q` (`erf (t ^ q)` and
  `(erf t) ^ q`).
- **Note 3** (Theorems 2 and 3): Both literal closed-form aggregation formulas for
  `CCq-ROFWA` and `CCq-ROFWG` violate `(μ^{Re})^q + (ν^{Re})^q ≤ 1` at `q = 2`, `n = 2`,
  equal weights `ω = (1/2, 1/2)`, on strictly interior valid `CCQROFV 2` inputs.
-/

public section

namespace Papers.arxiv_2510_15605

open unitInterval
open TauCeti.Real (erf)
open Real (erfInv)

/-! ### Literal Definition 9 Formulas: Reading A (`powInside`) -/

/-- Real-part membership formula for literal Definition 9(i) (`A₁ ⊕_q A₂`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalAddPowInside_μRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (1 - (erfInv (erf (1 - (A₁.μRe : ℝ) ^ q) *
    erf (1 - (A₂.μRe : ℝ) ^ q) / erf 1)) ^ q) ^ (1 / q)

/-- Definitional equation for `literalAddPowInside_μRe`. -/
theorem literalAddPowInside_μRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalAddPowInside_μRe q A₁ A₂ =
      (1 - (erfInv (erf (1 - (A₁.μRe : ℝ) ^ q) *
        erf (1 - (A₂.μRe : ℝ) ^ q) / erf 1)) ^ q) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(i) (`A₁ ⊕_q A₂`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalAddPowInside_νRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (erfInv (erf ((A₁.νRe : ℝ) ^ q) * erf ((A₂.νRe : ℝ) ^ q) / erf 1)) ^ (1 / q)

/-- Definitional equation for `literalAddPowInside_νRe`. -/
theorem literalAddPowInside_νRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalAddPowInside_νRe q A₁ A₂ =
      (erfInv (erf ((A₁.νRe : ℝ) ^ q) * erf ((A₂.νRe : ℝ) ^ q) / erf 1)) ^ (1 / q) := by rfl

/-- Real-part membership formula for literal Definition 9(ii) (`A₁ ⊗_q A₂`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalMulPowInside_μRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (erfInv (erf ((A₁.μRe : ℝ) ^ q) * erf ((A₂.μRe : ℝ) ^ q) / erf 1)) ^ (1 / q)

/-- Definitional equation for `literalMulPowInside_μRe`. -/
theorem literalMulPowInside_μRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalMulPowInside_μRe q A₁ A₂ =
      (erfInv (erf ((A₁.μRe : ℝ) ^ q) * erf ((A₂.μRe : ℝ) ^ q) / erf 1)) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(ii) (`A₁ ⊗_q A₂`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalMulPowInside_νRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (1 - (erfInv (erf (1 - (A₁.νRe : ℝ) ^ q) *
    erf (1 - (A₂.νRe : ℝ) ^ q) / erf 1)) ^ q) ^ (1 / q)

/-- Definitional equation for `literalMulPowInside_νRe`. -/
theorem literalMulPowInside_νRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalMulPowInside_νRe q A₁ A₂ =
      (1 - (erfInv (erf (1 - (A₁.νRe : ℝ) ^ q) *
        erf (1 - (A₂.νRe : ℝ) ^ q) / erf 1)) ^ q) ^ (1 / q) := by rfl

/-- Real-part membership formula for literal Definition 9(iii) (`l_q A`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalSmulPowInside_μRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (1 - erfInv ((erf ((1 - (A.μRe : ℝ)) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalSmulPowInside_μRe`. -/
theorem literalSmulPowInside_μRe_def (q l : ℝ) (A : CCQROFV q) :
    literalSmulPowInside_μRe q l A =
      (1 - erfInv ((erf ((1 - (A.μRe : ℝ)) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(iii) (`l_q A`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalSmulPowInside_νRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (erfInv ((erf ((A.νRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalSmulPowInside_νRe`. -/
theorem literalSmulPowInside_νRe_def (q l : ℝ) (A : CCQROFV q) :
    literalSmulPowInside_νRe q l A =
      (erfInv ((erf ((A.νRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part membership formula for literal Definition 9(iv) (`A^{l_q}`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalPowPowInside_μRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (erfInv ((erf ((A.μRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalPowPowInside_μRe`. -/
theorem literalPowPowInside_μRe_def (q l : ℝ) (A : CCQROFV q) :
    literalPowPowInside_μRe q l A =
      (erfInv ((erf ((A.μRe : ℝ) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(iv) (`A^{l_q}`), reading
`\mathrm{erf}(t)^q` as `erf (t ^ q)`. -/
noncomputable def literalPowPowInside_νRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (1 - erfInv ((erf ((1 - (A.νRe : ℝ)) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalPowPowInside_νRe`. -/
theorem literalPowPowInside_νRe_def (q l : ℝ) (A : CCQROFV q) :
    literalPowPowInside_νRe q l A =
      (1 - erfInv ((erf ((1 - (A.νRe : ℝ)) ^ q)) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-! ### Literal Definition 9 Formulas: Reading B (`powOutside`) -/

/-- Real-part membership formula for literal Definition 9(i) (`A₁ ⊕_q A₂`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalAddPowOutside_μRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  literalAddPowInside_μRe q A₁ A₂

/-- Definitional equation for `literalAddPowOutside_μRe`. -/
theorem literalAddPowOutside_μRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalAddPowOutside_μRe q A₁ A₂ = literalAddPowInside_μRe q A₁ A₂ := by rfl

/-- Real-part non-membership formula for literal Definition 9(i) (`A₁ ⊕_q A₂`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalAddPowOutside_νRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (erfInv ((erf (A₁.νRe : ℝ)) ^ q * (erf (A₂.νRe : ℝ)) ^ q / erf 1)) ^ (1 / q)

/-- Definitional equation for `literalAddPowOutside_νRe`. -/
theorem literalAddPowOutside_νRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalAddPowOutside_νRe q A₁ A₂ =
      (erfInv ((erf (A₁.νRe : ℝ)) ^ q * (erf (A₂.νRe : ℝ)) ^ q / erf 1)) ^ (1 / q) := by rfl

/-- Real-part membership formula for literal Definition 9(ii) (`A₁ ⊗_q A₂`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalMulPowOutside_μRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  (erfInv ((erf (A₁.μRe : ℝ)) ^ q * (erf (A₂.μRe : ℝ)) ^ q / erf 1)) ^ (1 / q)

/-- Definitional equation for `literalMulPowOutside_μRe`. -/
theorem literalMulPowOutside_μRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalMulPowOutside_μRe q A₁ A₂ =
      (erfInv ((erf (A₁.μRe : ℝ)) ^ q * (erf (A₂.μRe : ℝ)) ^ q / erf 1)) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(ii) (`A₁ ⊗_q A₂`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalMulPowOutside_νRe (q : ℝ) (A₁ A₂ : CCQROFV q) : ℝ :=
  literalMulPowInside_νRe q A₁ A₂

/-- Definitional equation for `literalMulPowOutside_νRe`. -/
theorem literalMulPowOutside_νRe_def (q : ℝ) (A₁ A₂ : CCQROFV q) :
    literalMulPowOutside_νRe q A₁ A₂ = literalMulPowInside_νRe q A₁ A₂ := by rfl

/-- Real-part membership formula for literal Definition 9(iii) (`l_q A`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalSmulPowOutside_μRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (1 - erfInv (((erf (1 - (A.μRe : ℝ))) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalSmulPowOutside_μRe`. -/
theorem literalSmulPowOutside_μRe_def (q l : ℝ) (A : CCQROFV q) :
    literalSmulPowOutside_μRe q l A =
      (1 - erfInv (((erf (1 - (A.μRe : ℝ))) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(iii) (`l_q A`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalSmulPowOutside_νRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (erfInv (((erf (A.νRe : ℝ)) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalSmulPowOutside_νRe`. -/
theorem literalSmulPowOutside_νRe_def (q l : ℝ) (A : CCQROFV q) :
    literalSmulPowOutside_νRe q l A =
      (erfInv (((erf (A.νRe : ℝ)) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part membership formula for literal Definition 9(iv) (`A^{l_q}`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalPowPowOutside_μRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (erfInv (((erf (A.μRe : ℝ)) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalPowPowOutside_μRe`. -/
theorem literalPowPowOutside_μRe_def (q l : ℝ) (A : CCQROFV q) :
    literalPowPowOutside_μRe q l A =
      (erfInv (((erf (A.μRe : ℝ)) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Definition 9(iv) (`A^{l_q}`), reading
`\mathrm{erf}(t)^q` as `(erf t) ^ q`. -/
noncomputable def literalPowPowOutside_νRe (q l : ℝ) (A : CCQROFV q) : ℝ :=
  (1 - erfInv (((erf (1 - (A.νRe : ℝ))) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q)

/-- Definitional equation for `literalPowPowOutside_νRe`. -/
theorem literalPowPowOutside_νRe_def (q l : ℝ) (A : CCQROFV q) :
    literalPowPowOutside_νRe q l A =
      (1 - erfInv (((erf (1 - (A.νRe : ℝ))) ^ q) ^ l / (erf 1) ^ (l - 1))) ^ (1 / q) := by rfl

/-! ### Private Helpers for Note 2 Counterexamples -/

private def mkUnit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : I := ⟨x, h0, h1⟩

private def swapμν {q : ℝ} (A : CCQROFV q) : CCQROFV q where
  μRe := A.νRe
  μIm := A.νIm
  νRe := A.μRe
  νIm := A.μIm
  r := A.r
  re_rung := by rw [add_comm]; exact A.re_rung
  im_rung := by rw [add_comm]; exact A.im_rung

private lemma rpow_half_rpow_two {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = x := by
  rw [← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_eq_sq (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  norm_cast

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = x := by
  rw [← rpow_two_eq_sq, rpow_half_rpow_two hx]

private lemma erf_le_linear {x : ℝ} (hx : 0 ≤ x) :
    erf x ≤ 2 / √Real.pi * x := by
  let g : ℝ → ℝ := fun t ↦ 2 / √Real.pi * t - erf t
  have hderiv : ∀ t : ℝ, HasDerivAt g (2 / √Real.pi * (1 - Real.exp (-t ^ 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 / √Real.pi * s) (2 / √Real.pi * 1) t :=
      (hasDerivAt_id t).const_mul (2 / √Real.pi)
    have h2 := TauCeti.Real.hasDerivAt_erf t
    convert h1.sub h2 using 1
    ring
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ ?_)
    rw [(hderiv t).deriv]
    have hexp : Real.exp (-t ^ 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpi : 0 < 2 / √Real.pi := by positivity
    exact mul_nonneg hpi.le (by linarith)
  have h0 : g 0 ≤ g x := hmono hx
  simp only [g, mul_zero, TauCeti.Real.erf_zero, sub_zero] at h0
  linarith

private lemma erf_ge_poly {x : ℝ} (hx : 0 ≤ x) :
    2 / √Real.pi * (x - x ^ 3 / 3) ≤ erf x := by
  let f : ℝ → ℝ := fun t ↦ erf t - 2 / √Real.pi * (t - t ^ 3 / 3)
  have hderiv : ∀ t : ℝ,
      HasDerivAt f (2 / √Real.pi * (Real.exp (-t ^ 2) - (1 - t ^ 2))) t := fun t ↦ by
    have h1 := TauCeti.Real.hasDerivAt_erf t
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) ((3 * t ^ 2) / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 / √Real.pi * (s - s ^ 3 / 3))
        (2 / √Real.pi * (1 - (3 * t ^ 2) / 3)) t :=
      ((hasDerivAt_id t).sub h3).const_mul (2 / √Real.pi)
    convert h1.sub h2 using 1
    ring
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ ?_)
    rw [(hderiv t).deriv]
    have hexp : 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := by
      have h := Real.add_one_le_exp (-t ^ 2)
      linarith
    have hpi : 0 < 2 / √Real.pi := by positivity
    exact mul_nonneg hpi.le (by linarith)
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, TauCeti.Real.erf_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_self, mul_zero] at h0
  linarith

/-! ### Note 2: Eight Disproof Theorems for Literal Definition 9 / Proposition 1 -/

/-- Disproof of Proposition 1 for literal Definition 9(i) (`A₁ ⊕_q A₂`) under Reading A
(`erf (t ^ q)`): at `q = 2`, the literal formula yields `(μ^{Re})^2 + (ν^{Re})^2 = 431 / 400 > 1`
on valid `CCQROFV 2` inputs. -/
theorem literalAddPowInside_violates_rung :
    ∃ A₁ A₂ : CCQROFV 2,
      1 < (literalAddPowInside_μRe 2 A₁ A₂) ^ (2 : ℝ) +
        (literalAddPowInside_νRe 2 A₁ A₂) ^ (2 : ℝ) := by
  let A₁ : CCQROFV 2 :=
    ⟨mkUnit 0 (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit 1 (by norm_num) (by norm_num), mkUnit 1 (by norm_num) (by norm_num),
      mkUnit 0 (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  let A₂ : CCQROFV 2 :=
    ⟨mkUnit (1 / 2) (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit (4 / 5) (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit 0 (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  refine ⟨A₁, A₂, ?_⟩
  have herf1 : erf 1 ≠ 0 := (TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1)).ne'
  have hμ : literalAddPowInside_μRe 2 A₁ A₂ = ((7 / 16 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [literalAddPowInside_μRe_def]
    simp only [A₁, A₂, mkUnit]
    have h1 : (1 : ℝ) - (0 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    have h2 : (1 : ℝ) - (1 / 2 : ℝ) ^ (2 : ℝ) = 3 / 4 := by norm_num
    rw [h1, h2, mul_div_cancel_left₀ _ herf1, Real.erfInv_erf]
    norm_num
  have hν : literalAddPowInside_νRe 2 A₁ A₂ = ((16 / 25 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [literalAddPowInside_νRe_def]
    simp only [A₁, A₂, mkUnit]
    have h1 : (1 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    have h2 : (4 / 5 : ℝ) ^ (2 : ℝ) = 16 / 25 := by norm_num
    rw [h1, h2, mul_div_cancel_left₀ _ herf1, Real.erfInv_erf]
  rw [hμ, hν, rpow_half_rpow_two (by norm_num), rpow_half_rpow_two (by norm_num)]
  norm_num

/-- Disproof of Proposition 1 for literal Definition 9(i) (`A₁ ⊕_q A₂`) under Reading B
(`(erf t) ^ q`): at `q = 2`, the literal formula violates `(μ^{Re})^2 + (ν^{Re})^2 ≤ 1` on valid
`CCQROFV 2` inputs. -/
theorem literalAddPowOutside_violates_rung :
    ∃ A₁ A₂ : CCQROFV 2,
      1 < (literalAddPowOutside_μRe 2 A₁ A₂) ^ (2 : ℝ) +
        (literalAddPowOutside_νRe 2 A₁ A₂) ^ (2 : ℝ) := by
  let A₁ : CCQROFV 2 :=
    ⟨mkUnit 0 (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit 1 (by norm_num) (by norm_num), mkUnit 1 (by norm_num) (by norm_num),
      mkUnit 0 (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  let A₂ : CCQROFV 2 :=
    ⟨mkUnit (19 / 20) (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit (3 / 10) (by norm_num) (by norm_num), mkUnit 0 (by norm_num) (by norm_num),
      mkUnit 0 (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  refine ⟨A₁, A₂, ?_⟩
  have herf1_pos : 0 < erf 1 := TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1)
  have herf1_lt : erf 1 < 1 := TauCeti.Real.erf_lt_one 1
  have herf3_pos : 0 < erf (3 / 10) := TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 3 / 10)
  have herf3_lt : erf (3 / 10) < 1 := TauCeti.Real.erf_lt_one (3 / 10)
  have hμ : (literalAddPowOutside_μRe 2 A₁ A₂) ^ (2 : ℝ) = 1 - (39 / 400 : ℝ) ^ 2 := by
    rw [literalAddPowOutside_μRe_def, literalAddPowInside_μRe_def]
    simp only [A₁, A₂, mkUnit]
    have h1 : (1 : ℝ) - (0 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    have h2 : (1 : ℝ) - (19 / 20 : ℝ) ^ (2 : ℝ) = 39 / 400 := by norm_num
    rw [h1, h2, mul_div_cancel_left₀ _ herf1_pos.ne', Real.erfInv_erf]
    simp only [rpow_two_eq_sq]
    exact rpow_half_sq (by norm_num)
  have harg_mem : erf 1 * (erf (3 / 10)) ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 0 < erf 1 * (erf (3 / 10)) ^ 2 := by positivity
      linarith
    · have hsq : (erf (3 / 10)) ^ 2 < 1 := by nlinarith
      nlinarith
  have harg_pos : 0 < erfInv (erf 1 * (erf (3 / 10)) ^ 2) := by
    rw [Real.erfInv_pos_iff]
    exact ⟨by positivity, harg_mem.2⟩
  have hν : (literalAddPowOutside_νRe 2 A₁ A₂) ^ (2 : ℝ) =
      erfInv (erf 1 * (erf (3 / 10)) ^ 2) := by
    rw [literalAddPowOutside_νRe_def]
    simp only [A₁, A₂, mkUnit, rpow_two_eq_sq]
    have hsimp : erf 1 ^ 2 * erf (3 / 10) ^ 2 / erf 1 = erf 1 * erf (3 / 10) ^ 2 := by
      field_simp [herf1_pos.ne']
    rw [hsimp, rpow_half_sq harg_pos.le]
  rw [hμ, hν]
  suffices hlt : (39 / 400 : ℝ) ^ 2 < erfInv (erf 1 * (erf (3 / 10)) ^ 2) by linarith
  rw [Real.lt_erfInv_iff harg_mem]
  have hupper : erf ((39 / 400 : ℝ) ^ 2) ≤ 2 / √Real.pi * (39 / 400 : ℝ) ^ 2 :=
    erf_le_linear (by positivity)
  have hlo1 : 2 / √Real.pi * (2 / 3 : ℝ) ≤ erf 1 := by
    have h := erf_ge_poly (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
    exact h
  have hlo3 : 2 / √Real.pi * (291 / 1000 : ℝ) ≤ erf (3 / 10) := by
    have h := erf_ge_poly (by norm_num : (0 : ℝ) ≤ 3 / 10)
    norm_num at h
    exact h
  have hsq3 : (2 / √Real.pi * (291 / 1000 : ℝ)) ^ 2 ≤ (erf (3 / 10)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlo3 2
  have hprod : (2 / √Real.pi * (2 / 3 : ℝ)) * (2 / √Real.pi * (291 / 1000 : ℝ)) ^ 2 ≤
      erf 1 * (erf (3 / 10)) ^ 2 :=
    mul_le_mul hlo1 hsq3 (by positivity) herf1_pos.le
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hstrict :
      2 / √Real.pi * (39 / 400 : ℝ) ^ 2 <
        (2 / √Real.pi * (2 / 3 : ℝ)) * (2 / √Real.pi * (291 / 1000 : ℝ)) ^ 2 := by
    have hrewrite :
        (2 / √Real.pi * (2 / 3 : ℝ)) * (2 / √Real.pi * (291 / 1000 : ℝ)) ^ 2 =
          2 / √Real.pi * (4 * (2 / 3 : ℝ) * (291 / 1000 : ℝ) ^ 2 / Real.pi) := by
      have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      field_simp [hsqrt_pos.ne', Real.pi_pos.ne']
      rw [hsq]
      ring
    rw [hrewrite]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  linarith

/-- Disproof of Proposition 1 for literal Definition 9(ii) (`A₁ ⊗_q A₂`) under Reading A
(`erf (t ^ q)`). -/
theorem literalMulPowInside_violates_rung :
    ∃ A₁ A₂ : CCQROFV 2,
      1 < (literalMulPowInside_μRe 2 A₁ A₂) ^ (2 : ℝ) +
        (literalMulPowInside_νRe 2 A₁ A₂) ^ (2 : ℝ) := by
  obtain ⟨A₁, A₂, h⟩ := literalAddPowInside_violates_rung
  refine ⟨swapμν A₁, swapμν A₂, ?_⟩
  rw [literalMulPowInside_μRe_def, literalMulPowInside_νRe_def, add_comm]
  simpa only [swapμν, literalAddPowInside_μRe_def, literalAddPowInside_νRe_def] using h

/-- Disproof of Proposition 1 for literal Definition 9(ii) (`A₁ ⊗_q A₂`) under Reading B
(`(erf t) ^ q`). -/
theorem literalMulPowOutside_violates_rung :
    ∃ A₁ A₂ : CCQROFV 2,
      1 < (literalMulPowOutside_μRe 2 A₁ A₂) ^ (2 : ℝ) +
        (literalMulPowOutside_νRe 2 A₁ A₂) ^ (2 : ℝ) := by
  obtain ⟨A₁, A₂, h⟩ := literalAddPowOutside_violates_rung
  refine ⟨swapμν A₁, swapμν A₂, ?_⟩
  rw [literalMulPowOutside_μRe_def, literalMulPowOutside_νRe_def,
    literalMulPowInside_νRe_def, add_comm]
  simpa only [swapμν, literalAddPowOutside_μRe_def, literalAddPowInside_μRe_def,
    literalAddPowOutside_νRe_def] using h

/-- Disproof of Proposition 1 for literal Definition 9(iii) (`λ_q A`) under Reading A
(`erf (t ^ q)`): at `q = 2`, `λ = 1`, the literal formula yields `21 / 16 > 1` on a strictly
interior `CCQROFV 2`. -/
theorem literalSmulPowInside_violates_rung :
    ∃ (l : ℝ) (A : CCQROFV 2), 0 ≤ l ∧
      1 < (literalSmulPowInside_μRe 2 l A) ^ (2 : ℝ) +
        (literalSmulPowInside_νRe 2 l A) ^ (2 : ℝ) := by
  let A : CCQROFV 2 :=
    ⟨mkUnit (1 / 2) (by norm_num) (by norm_num), mkUnit (1 / 2) (by norm_num) (by norm_num),
      mkUnit (3 / 4) (by norm_num) (by norm_num), mkUnit (3 / 4) (by norm_num) (by norm_num),
      mkUnit (1 / 2) (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  refine ⟨1, A, by norm_num, ?_⟩
  have hμ : literalSmulPowInside_μRe 2 1 A = ((3 / 4 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [literalSmulPowInside_μRe_def]
    simp only [A, mkUnit, sub_self, Real.rpow_zero, div_one, Real.rpow_one]
    have h1 : (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 / 4 := by norm_num
    rw [h1, Real.erfInv_erf]
    norm_num
  have hν : literalSmulPowInside_νRe 2 1 A = ((9 / 16 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [literalSmulPowInside_νRe_def]
    simp only [A, mkUnit, sub_self, Real.rpow_zero, div_one, Real.rpow_one]
    have h1 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by norm_num
    rw [h1, Real.erfInv_erf]
  rw [hμ, hν, rpow_half_rpow_two (by norm_num), rpow_half_rpow_two (by norm_num)]
  norm_num

/-- Disproof of Proposition 1 for literal Definition 9(iii) (`λ_q A`) under Reading B
(`(erf t) ^ q`): at `q = 2`, `λ = 1`, strict monotonicity of `erf` and `erfInv` yields a rung sum
strictly exceeding `1` on a strictly interior `CCQROFV 2`. -/
theorem literalSmulPowOutside_violates_rung :
    ∃ (l : ℝ) (A : CCQROFV 2), 0 ≤ l ∧
      1 < (literalSmulPowOutside_μRe 2 l A) ^ (2 : ℝ) +
        (literalSmulPowOutside_νRe 2 l A) ^ (2 : ℝ) := by
  let A : CCQROFV 2 :=
    ⟨mkUnit (1 / 2) (by norm_num) (by norm_num), mkUnit (1 / 2) (by norm_num) (by norm_num),
      mkUnit (3 / 4) (by norm_num) (by norm_num), mkUnit (3 / 4) (by norm_num) (by norm_num),
      mkUnit (1 / 2) (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  refine ⟨1, A, by norm_num, ?_⟩
  have he12_pos : 0 < erf (1 / 2) := TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have he12_lt : erf (1 / 2) < 1 := TauCeti.Real.erf_lt_one (1 / 2)
  have he34_pos : 0 < erf (3 / 4) := TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have he34_lt : erf (3 / 4) < 1 := TauCeti.Real.erf_lt_one (3 / 4)
  have he_lt : erf (1 / 2) < erf (3 / 4) := TauCeti.Real.strictMono_erf (by norm_num)
  have h12_mem : (erf (1 / 2)) ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have h34_mem : (erf (3 / 4)) ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have h12_le_one : erfInv ((erf (1 / 2)) ^ 2) ≤ 1 := by
    rw [Real.erfInv_le_iff h12_mem]
    have h12_lt_e1 : erf (1 / 2) < erf 1 := TauCeti.Real.strictMono_erf (by norm_num)
    nlinarith
  have h34_nonneg : 0 ≤ erfInv ((erf (3 / 4)) ^ 2) := by
    have hpos : 0 < erfInv ((erf (3 / 4)) ^ 2) := by
      rw [Real.erfInv_pos_iff]
      exact ⟨by positivity, h34_mem.2⟩
    exact hpos.le
  have hμ : (literalSmulPowOutside_μRe 2 1 A) ^ (2 : ℝ) =
      1 - erfInv ((erf (1 / 2)) ^ 2) := by
    rw [literalSmulPowOutside_μRe_def]
    simp only [A, mkUnit, sub_self, Real.rpow_zero, div_one, Real.rpow_one, rpow_two_eq_sq]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, rpow_half_sq (by linarith)]
  have hν : (literalSmulPowOutside_νRe 2 1 A) ^ (2 : ℝ) =
      erfInv ((erf (3 / 4)) ^ 2) := by
    rw [literalSmulPowOutside_νRe_def]
    simp only [A, mkUnit, sub_self, Real.rpow_zero, div_one, Real.rpow_one, rpow_two_eq_sq]
    exact rpow_half_sq h34_nonneg
  rw [hμ, hν]
  have hsq_lt : (erf (1 / 2)) ^ 2 < (erf (3 / 4)) ^ 2 := by nlinarith
  have hinv_lt : erfInv ((erf (1 / 2)) ^ 2) < erfInv ((erf (3 / 4)) ^ 2) :=
    Real.strictMonoOn_erfInv h12_mem h34_mem hsq_lt
  linarith

/-- Disproof of Proposition 1 for literal Definition 9(iv) (`A^{λ_q}`) under Reading A
(`erf (t ^ q)`). -/
theorem literalPowPowInside_violates_rung :
    ∃ (l : ℝ) (A : CCQROFV 2), 0 ≤ l ∧
      1 < (literalPowPowInside_μRe 2 l A) ^ (2 : ℝ) +
        (literalPowPowInside_νRe 2 l A) ^ (2 : ℝ) := by
  obtain ⟨l, A, hl, h⟩ := literalSmulPowInside_violates_rung
  refine ⟨l, swapμν A, hl, ?_⟩
  rw [literalPowPowInside_μRe_def, literalPowPowInside_νRe_def, add_comm]
  simpa only [swapμν, literalSmulPowInside_μRe_def, literalSmulPowInside_νRe_def] using h

/-- Disproof of Proposition 1 for literal Definition 9(iv) (`A^{λ_q}`) under Reading B
(`(erf t) ^ q`). -/
theorem literalPowPowOutside_violates_rung :
    ∃ (l : ℝ) (A : CCQROFV 2), 0 ≤ l ∧
      1 < (literalPowPowOutside_μRe 2 l A) ^ (2 : ℝ) +
        (literalPowPowOutside_νRe 2 l A) ^ (2 : ℝ) := by
  obtain ⟨l, A, hl, h⟩ := literalSmulPowOutside_violates_rung
  refine ⟨l, swapμν A, hl, ?_⟩
  rw [literalPowPowOutside_μRe_def, literalPowPowOutside_νRe_def, add_comm]
  simpa only [swapμν, literalSmulPowOutside_μRe_def, literalSmulPowOutside_νRe_def] using h

/-! ### Literal Theorem 2 & Theorem 3 Aggregation Formulas and Note 3 Disproofs -/

/-- Real-part membership formula for literal Theorem 2 (`CCq-ROFWA`). -/
noncomputable def literalThm2_μRe {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) : ℝ :=
  (1 - (erfInv (∏ i : Fin n,
    (erf (1 - ((A i).μRe : ℝ))) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ q) ^ (1 / q)

/-- Definitional equation for `literalThm2_μRe`. -/
theorem literalThm2_μRe_def {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) :
    literalThm2_μRe q ω A =
      (1 - (erfInv (∏ i : Fin n,
        (erf (1 - ((A i).μRe : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ q) ^ (1 / q) := by rfl

/-- Real-part non-membership formula for literal Theorem 2 (`CCq-ROFWA`). -/
noncomputable def literalThm2_νRe {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) : ℝ :=
  erfInv (∏ i : Fin n, (erf ((A i).νRe : ℝ)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))

/-- Definitional equation for `literalThm2_νRe`. -/
theorem literalThm2_νRe_def {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) :
    literalThm2_νRe q ω A =
      erfInv (∏ i : Fin n,
        (erf ((A i).νRe : ℝ)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ))) := by rfl

/-- Real-part membership formula for literal Theorem 3 (`CCq-ROFWG`). -/
noncomputable def literalThm3_μRe {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) : ℝ :=
  erfInv (∏ i : Fin n, (erf ((A i).μRe : ℝ)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))

/-- Definitional equation for `literalThm3_μRe`. -/
theorem literalThm3_μRe_def {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) :
    literalThm3_μRe q ω A =
      erfInv (∏ i : Fin n,
        (erf ((A i).μRe : ℝ)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ))) := by rfl

/-- Real-part non-membership formula for literal Theorem 3 (`CCq-ROFWG`). -/
noncomputable def literalThm3_νRe {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) : ℝ :=
  (1 - (erfInv (∏ i : Fin n,
    (erf (1 - ((A i).νRe : ℝ))) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ q) ^ (1 / q)

/-- Definitional equation for `literalThm3_νRe`. -/
theorem literalThm3_νRe_def {n : ℕ} (q : ℝ) (ω : Fin n → ℝ) (A : Fin n → CCQROFV q) :
    literalThm3_νRe q ω A =
      (1 - (erfInv (∏ i : Fin n,
        (erf (1 - ((A i).νRe : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ q) ^ (1 / q) := by rfl

/-- Disproof of literal Theorem 2 (`CCq-ROFWA`): at `q = 2`, `n = 2`, weights `(1/2, 1/2)`, and
constant strictly interior input `μ = 1/2, ν = 3/4`, the literal formula produces
`(μ^{Re})^2 + (ν^{Re})^2 = 21 / 16 > 1`. -/
theorem literalThm2_violates_rung :
    ∃ (ω : Fin 2 → ℝ) (A : Fin 2 → CCQROFV 2),
      (∀ i, 0 ≤ ω i ∧ ω i ≤ 1) ∧ (∑ i, ω i = 1) ∧
      1 < (literalThm2_μRe 2 ω A) ^ (2 : ℝ) + (literalThm2_νRe 2 ω A) ^ (2 : ℝ) := by
  let A₀ : CCQROFV 2 :=
    ⟨mkUnit (1 / 2) (by norm_num) (by norm_num), mkUnit (1 / 2) (by norm_num) (by norm_num),
      mkUnit (3 / 4) (by norm_num) (by norm_num), mkUnit (3 / 4) (by norm_num) (by norm_num),
      mkUnit (1 / 2) (by norm_num) (by norm_num),
      by simp only [mkUnit]; norm_num, by simp only [mkUnit]; norm_num⟩
  let ω : Fin 2 → ℝ := fun _ ↦ 1 / 2
  refine ⟨ω, fun _ ↦ A₀, fun _ ↦ by simp only [ω]; norm_num, ?_, ?_⟩
  · simp [ω]
  · have he12_nonneg : 0 ≤ erf (1 / 2) :=
      (TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
    have he34_nonneg : 0 ≤ erf (3 / 4) :=
      (TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 3 / 4)).le
    have hμ : literalThm2_μRe 2 ω (fun _ ↦ A₀) = ((3 / 4 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [literalThm2_μRe_def]
      simp only [ω, A₀, mkUnit, Fin.prod_univ_two, Nat.cast_ofNat, sub_self, Real.rpow_zero,
        div_one]
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf, ← Real.rpow_add' he12_nonneg (by norm_num)]
      norm_num [Real.erfInv_erf]
    have hν : literalThm2_νRe 2 ω (fun _ ↦ A₀) = 3 / 4 := by
      rw [literalThm2_νRe_def]
      simp only [ω, A₀, mkUnit, Fin.prod_univ_two, Nat.cast_ofNat, sub_self, Real.rpow_zero,
        div_one]
      rw [← Real.rpow_add' he34_nonneg (by norm_num)]
      norm_num [Real.erfInv_erf]
    rw [hμ, hν, rpow_half_rpow_two (by norm_num)]
    norm_num

/-- Disproof of literal Theorem 3 (`CCq-ROFWG`): at `q = 2`, `n = 2`, weights `(1/2, 1/2)`, and
constant strictly interior input `μ = 3/4, ν = 1/2`, the literal formula produces
`(μ^{Re})^2 + (ν^{Re})^2 = 21 / 16 > 1`. -/
theorem literalThm3_violates_rung :
    ∃ (ω : Fin 2 → ℝ) (A : Fin 2 → CCQROFV 2),
      (∀ i, 0 ≤ ω i ∧ ω i ≤ 1) ∧ (∑ i, ω i = 1) ∧
      1 < (literalThm3_μRe 2 ω A) ^ (2 : ℝ) + (literalThm3_νRe 2 ω A) ^ (2 : ℝ) := by
  obtain ⟨ω, A, hω, hsum, h⟩ := literalThm2_violates_rung
  refine ⟨ω, fun i ↦ swapμν (A i), hω, hsum, ?_⟩
  rw [literalThm3_μRe_def, literalThm3_νRe_def, add_comm]
  simpa only [swapμν, literalThm2_μRe_def, literalThm2_νRe_def] using h

end Papers.arxiv_2510_15605
