module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellComposition
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Module.Rat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Field
import TauCeti.RingTheory.Binomial

/-!
# 1PI Transformation Laws, Generating Polynomials, and Diagram Expansion (Sections 2 & 4)

Formalization of Section 2 (1PI transformation formulas via Faà di Bruno / incomplete Bell
polynomials and low-order vacuum covariance, `counting.tex:133-165`, esp. `139-145`, `152-158`,
`162-165`) and the Section 4 algebraic setup (`counting.tex:937-940`, `969-972`, `997-1082`,
`1094-1096`) of Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*,
`arXiv:2510.24866v3` (`CC BY 4.0`, `counting.tex`).

## Main declarations

- **Section 2 (`counting.tex:133-165`)**: `transformed1PI`, `transformed1PI_one`,
  `transformed1PI_one_of_vac`, `transformed1PI_two`, `transformed1PI_two_of_vac`,
  `transformed1PI_four_of_vac`, `iteratedDeriv_comp_eq_transformed1PI_at`,
  `iteratedDeriv_comp_eq_transformed1PI`, `iteratedDeriv_comp_one_of_vac`,
  `iteratedDeriv_comp_two_of_vac`, `iteratedDeriv_comp_four_of_vac`.
- **On-shell subtraction & vertex building blocks (`counting.tex:997-1019, 1094-1096`)**:
  `aPhys`, `tildeA`, `bCoeff`, `aPhys_add_two_eq`, `aPhys_zero_eq`, `tildeA_of_linear`.
- **Refined counting & amputated amplitude (`counting.tex:937-940, 969-972`)**:
  `refinedCountingCoeff`, `propFactor`, `amputatedAmplitude`.
- **Generating-function reduction & tensor formula (`counting.tex:1023-1082`)**:
  `fPoly`, `gPoly`, `refinedCountingCoeff_aPhys_eq_y_form`, `fSeries`, `gSeries`,
  `coeff_coe_fPoly`, `coeff_coe_gPoly`, `coeff_coe_fPoly_pow`, `coeff_coe_gPoly_pow`,
  `unsimplifiedTensorTerm`, `unsimplifiedTensorSum`,
  `refinedCountingCoeff_aPhys_eq_unsimplifiedTensorTerm`,
  `amputatedAmplitude_eq_unsimplifiedTensorSum`, `exists_diagramExpansion_witness`.

## Formalization notes

- **`counting.tex:1004-1006`**: printed with $-(i + 1 - l)$ and $\tilde{a}_{i+1} + l b_{i+1} z_1$;
  from `counting.tex:998` at $m = i + 2$ and `counting.tex:1009`, the subtraction is
  $-(i + 2 - l)$, yielding $a_{i+2, l} = \tilde{a}_{i+1} + (l - 1) b_{i+1} z_1$
  (`aPhys_add_two_eq`).
- **`counting.tex:1024, 1037`**: the contact term is printed as $\tilde{a}_{n-1} - b_{n-2} z_1$
  rather than $\tilde{a}_{n-1} - b_{n-1} z_1$ (`counting.tex:1018`), and `counting.tex:1024`
  prints $\partial^{2k-2} / \partial y^{2k-4}$ instead of $\partial^{2k-2} / \partial y^{2k-2}$
  (`counting.tex:1037`).
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. 1PI Transformation Laws & Smooth Bridge (Section 2) -/

section TransformationLaws

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th transformed 1PI function under a field redefinition $\phi \mapsto \psi(\phi)$
(`counting.tex:152-158`):
$\sum_{k=1}^n \Gamma^{(k)} B_{n, k}(z_1, \dots, z_{n-k+1})$. -/
def transformed1PI (Γderiv z : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 n, Γderiv k * Combinatorics.incompleteBellPoly n k z

/-- Definitional unfolding of `transformed1PI`. -/
theorem transformed1PI_def (Γderiv z : ℕ → R) (n : ℕ) :
    transformed1PI Γderiv z n =
      ∑ k ∈ Finset.Icc 1 n, Γderiv k * Combinatorics.incompleteBellPoly n k z := by rfl

/-- At $n = 0$, the transformed 1PI sum is empty and vanishes. -/
@[simp]
theorem transformed1PI_zero (Γderiv z : ℕ → R) : transformed1PI Γderiv z 0 = 0 := by
  simp [transformed1PI_def]

/-- First-order 1PI transformation (`counting.tex:139-141`):
`transformed1PI Γderiv z 1 = Γderiv 1 * z 1`. -/
theorem transformed1PI_one (Γderiv z : ℕ → R) :
    transformed1PI Γderiv z 1 = Γderiv 1 * z 1 := by
  rw [transformed1PI_def, Finset.Icc_self, Finset.sum_singleton,
    Combinatorics.incompleteBellPoly_one le_rfl]

/-- Vacuum covariance at $n = 1$ (`counting.tex:139-141`): if `Γderiv 1 = 0`, then
`transformed1PI Γderiv z 1 = 0`. -/
theorem transformed1PI_one_of_vac {Γderiv : ℕ → R} (z : ℕ → R) (hvac : Γderiv 1 = 0) :
    transformed1PI Γderiv z 1 = 0 := by
  rw [transformed1PI_one, hvac, zero_mul]

/-- Second-order 1PI transformation (`counting.tex:143-145`):
`transformed1PI Γderiv z 2 = Γderiv 1 * z 2 + Γderiv 2 * z 1 ^ 2`. -/
theorem transformed1PI_two (Γderiv z : ℕ → R) :
    transformed1PI Γderiv z 2 = Γderiv 1 * z 2 + Γderiv 2 * z 1 ^ 2 := by
  rw [transformed1PI_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), Combinatorics.incompleteBellPoly_two_one,
    Combinatorics.incompleteBellPoly_two_two]

/-- Vacuum covariance at $n = 2$ (`counting.tex:143-145`): if `Γderiv 1 = 0`, then
`transformed1PI Γderiv z 2 = z 1 ^ 2 * Γderiv 2`. -/
theorem transformed1PI_two_of_vac {Γderiv : ℕ → R} (z : ℕ → R) (hvac : Γderiv 1 = 0) :
    transformed1PI Γderiv z 2 = z 1 ^ 2 * Γderiv 2 := by
  rw [transformed1PI_two, hvac, zero_mul, zero_add, mul_comm]

/-- Four-point 1PI transformation under vacuum (`counting.tex:162-165`): if `Γderiv 1 = 0`, then
`transformed1PI Γderiv z 4` equals
`Γderiv 4 * z 1 ^ 4 + 6 * Γderiv 3 * z 1 ^ 2 * z 2 + 3 * Γderiv 2 * z 2 ^ 2 +
  4 * Γderiv 2 * z 1 * z 3`. -/
theorem transformed1PI_four_of_vac {Γderiv : ℕ → R} (z : ℕ → R) (hvac : Γderiv 1 = 0) :
    transformed1PI Γderiv z 4 =
      Γderiv 4 * z 1 ^ 4 + 6 * Γderiv 3 * z 1 ^ 2 * z 2 +
        3 * Γderiv 2 * z 2 ^ 2 + 4 * Γderiv 2 * z 1 * z 3 := by
  have hb42 : Combinatorics.incompleteBellPoly 4 2 z = 4 * z 1 * z 3 + 3 * z 2 ^ 2 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ_Icc (by decide : 1 ≤ 3),
      show 3 - 1 = 2 by decide, show Finset.Icc 0 2 = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 0),
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 1),
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 2),
      show 0 + 1 = 1 by decide, show 1 + 1 = 2 by decide, show 2 + 1 = 3 by decide,
      show 3 - 0 = 3 by decide, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
      show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide]
    norm_num
    ring
  have hb43 : Combinatorics.incompleteBellPoly 4 3 z = 6 * z 1 ^ 2 * z 2 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ_Icc (by decide : 2 ≤ 3),
      show 3 - 2 = 1 by decide, show Finset.Icc 0 1 = {0, 1} by decide,
      Finset.sum_pair (by decide),
      show 3 - 0 = 3 by decide, show 3 - 1 = 2 by decide,
      show 0 + 1 = 1 by decide, show 1 + 1 = 2 by decide,
      Combinatorics.incompleteBellPoly_three_two,
      Combinatorics.incompleteBellPoly_two_two,
      show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 1 = 3 by decide]
    norm_num
    ring
  rw [transformed1PI_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hvac, zero_mul, zero_add, hb42, hb43, Combinatorics.incompleteBellPoly_self]
  ring

end Algebraic

section Smooth

open scoped ContDiff

/-- Smooth Faà di Bruno bridge at a point for arbitrary regularity `m : ℕ∞ω` (`(n : ℕ∞ω) ≤ m`):
for `1 ≤ n`, the $n$-th iterated derivative of `Γ ∘ ψ` at `φ₀` equals `transformed1PI`. -/
theorem iteratedDeriv_comp_eq_transformed1PI_at {Γ ψ : ℝ → ℝ} {φ₀ : ℝ} {m : ℕ∞ω}
    (hΓ : ContDiffAt ℝ m Γ (ψ φ₀)) (hψ : ContDiffAt ℝ m ψ φ₀)
    {n : ℕ} (hnm : (n : ℕ∞ω) ≤ m) (hn : 1 ≤ n) :
    iteratedDeriv n (Γ ∘ ψ) φ₀ =
      transformed1PI (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
        (fun j ↦ iteratedDeriv j ψ φ₀) n := by
  rw [transformed1PI_def]
  exact Calculus.iteratedDeriv_comp_eq_sum_incompleteBellPoly_Icc hΓ hψ hnm hn

/-- Smooth `ContDiff ℝ ⊤` bridge for `transformed1PI` (`counting.tex:152-158`): for `1 ≤ n`,
`iteratedDeriv n (Γ ∘ ψ) φ₀` equals `transformed1PI` evaluated on the derivatives of `Γ` and
`ψ`. -/
theorem iteratedDeriv_comp_eq_transformed1PI {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (Γ ∘ ψ) φ₀ =
      transformed1PI (fun k ↦ iteratedDeriv k Γ (ψ φ₀))
        (fun j ↦ iteratedDeriv j ψ φ₀) n :=
  iteratedDeriv_comp_eq_transformed1PI_at hΓ.contDiffAt hψ.contDiffAt le_top hn

/-- Analytic vacuum invariance at $n = 1$ (`counting.tex:139-141`): if `deriv Γ (ψ φ₀) = 0`,
then `iteratedDeriv 1 (Γ ∘ ψ) φ₀ = 0`. -/
theorem iteratedDeriv_comp_one_of_vac {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ) (hvac : deriv Γ (ψ φ₀) = 0) :
    iteratedDeriv 1 (Γ ∘ ψ) φ₀ = 0 := by
  rw [iteratedDeriv_comp_eq_transformed1PI φ₀ hΓ hψ le_rfl]
  refine transformed1PI_one_of_vac _ ?_
  simpa [iteratedDeriv_one] using hvac

/-- Analytic 2-point covariance under vacuum (`counting.tex:143-145`): if
`deriv Γ (ψ φ₀) = 0`, then
`iteratedDeriv 2 (Γ ∘ ψ) φ₀ = deriv ψ φ₀ ^ 2 * iteratedDeriv 2 Γ (ψ φ₀)`. -/
theorem iteratedDeriv_comp_two_of_vac {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ) (hvac : deriv Γ (ψ φ₀) = 0) :
    iteratedDeriv 2 (Γ ∘ ψ) φ₀ = deriv ψ φ₀ ^ 2 * iteratedDeriv 2 Γ (ψ φ₀) := by
  rw [iteratedDeriv_comp_eq_transformed1PI φ₀ hΓ hψ (by decide),
    transformed1PI_two_of_vac _ (by simpa [iteratedDeriv_one] using hvac), iteratedDeriv_one]

/-- Analytic 4-point 1PI transformation under vacuum (`counting.tex:162-165`): if
`deriv Γ (ψ φ₀) = 0`, then `iteratedDeriv 4 (Γ ∘ ψ) φ₀` expands as
`iteratedDeriv 4 Γ (ψ φ₀) * deriv ψ φ₀ ^ 4 +
  6 * iteratedDeriv 3 Γ (ψ φ₀) * deriv ψ φ₀ ^ 2 * iteratedDeriv 2 ψ φ₀ +
  3 * iteratedDeriv 2 Γ (ψ φ₀) * iteratedDeriv 2 ψ φ₀ ^ 2 +
  4 * iteratedDeriv 2 Γ (ψ φ₀) * deriv ψ φ₀ * iteratedDeriv 3 ψ φ₀`. -/
theorem iteratedDeriv_comp_four_of_vac {Γ ψ : ℝ → ℝ} (φ₀ : ℝ)
    (hΓ : ContDiff ℝ ⊤ Γ) (hψ : ContDiff ℝ ⊤ ψ) (hvac : deriv Γ (ψ φ₀) = 0) :
    iteratedDeriv 4 (Γ ∘ ψ) φ₀ =
      iteratedDeriv 4 Γ (ψ φ₀) * deriv ψ φ₀ ^ 4 +
        6 * iteratedDeriv 3 Γ (ψ φ₀) * deriv ψ φ₀ ^ 2 * iteratedDeriv 2 ψ φ₀ +
        3 * iteratedDeriv 2 Γ (ψ φ₀) * iteratedDeriv 2 ψ φ₀ ^ 2 +
        4 * iteratedDeriv 2 Γ (ψ φ₀) * deriv ψ φ₀ * iteratedDeriv 3 ψ φ₀ := by
  rw [iteratedDeriv_comp_eq_transformed1PI φ₀ hΓ hψ (by decide),
    transformed1PI_four_of_vac _ (by simpa [iteratedDeriv_one] using hvac), iteratedDeriv_one]

end Smooth

end TransformationLaws

/-! ### 2. On-Shell Subtraction & Vertex Building Blocks (`counting.tex:997-1019, 1094-1096`) -/

section VertexBlocks

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Physical $m$-point vertex weight with $l$ off-shell legs and $m - l$ on-shell external
legs (`counting.tex:997-999`):
$a_{m, l} = \frac{\delta^m \Gamma}{\delta \phi^m} - \Gamma^{(1)} z_m -
  (m - l) \Gamma^{(2)} z_1 z_{m - 1}$. -/
def aPhys (Γderiv z : ℕ → R) (m l : ℕ) : R :=
  transformed1PI Γderiv z m - Γderiv 1 * z m - ((m : R) - (l : R)) * Γderiv 2 * z 1 * z (m - 1)

/-- Definitional unfolding of `aPhys`. -/
theorem aPhys_def (Γderiv z : ℕ → R) (m l : ℕ) :
    aPhys Γderiv z m l =
      transformed1PI Γderiv z m - Γderiv 1 * z m -
        ((m : R) - (l : R)) * Γderiv 2 * z 1 * z (m - 1) := by rfl

/-- Shifted non-covariant vertex building block $\tilde{a}_r$ (`counting.tex:1008-1010`):
$\tilde{a}_r = \frac{\delta^{r+1} \Gamma}{\delta \phi^{r+1}} - \Gamma^{(1)} z_{r+1} -
  r \Gamma^{(2)} z_1 z_r$. -/
def tildeA (Γderiv z : ℕ → R) (r : ℕ) : R :=
  transformed1PI Γderiv z (r + 1) - Γderiv 1 * z (r + 1) - (r : R) * Γderiv 2 * z 1 * z r

/-- Definitional unfolding of `tildeA`. -/
theorem tildeA_def (Γderiv z : ℕ → R) (r : ℕ) :
    tildeA Γderiv z r =
      transformed1PI Γderiv z (r + 1) - Γderiv 1 * z (r + 1) -
        (r : R) * Γderiv 2 * z 1 * z r := by rfl

omit [Algebra ℚ R] in
/-- Auxiliary 2-point derivative block $b_r = \Gamma^{(2)} z_r$ (`counting.tex:1012-1013`). -/
def bCoeff (Γderiv z : ℕ → R) (r : ℕ) : R :=
  Γderiv 2 * z r

omit [Algebra ℚ R] in
/-- Definitional unfolding of `bCoeff`. -/
theorem bCoeff_def (Γderiv z : ℕ → R) (r : ℕ) : bCoeff Γderiv z r = Γderiv 2 * z r := by rfl

/-- Adjusted `counting.tex:1004-1006` decomposition of `aPhys Γderiv z (i + 2) l`:
`aPhys Γderiv z (i + 2) l` equals
`tildeA Γderiv z (i + 1) + ((l : R) - 1) * bCoeff Γderiv z (i + 1) * z 1`. -/
theorem aPhys_add_two_eq (Γderiv z : ℕ → R) (i l : ℕ) :
    aPhys Γderiv z (i + 2) l =
      tildeA Γderiv z (i + 1) + ((l : R) - 1) * bCoeff Γderiv z (i + 1) * z 1 := by
  rw [aPhys_def, tildeA_def, bCoeff_def, show (i + 2 : ℕ) - 1 = i + 1 by omega]
  push_cast
  ring

/-- Contact-vertex identity (`counting.tex:1017-1019`): for `1 ≤ n`,
`aPhys Γderiv z n 0 = tildeA Γderiv z (n - 1) - bCoeff Γderiv z (n - 1) * z 1`. -/
theorem aPhys_zero_eq (Γderiv z : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    aPhys Γderiv z n 0 = tildeA Γderiv z (n - 1) - bCoeff Γderiv z (n - 1) * z 1 := by
  rw [aPhys_def, tildeA_def, bCoeff_def]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hnR : (n : R) = ((n - 1 : ℕ) : R) + 1 := by
    conv_lhs => rw [← hn1]
    push_cast
    rfl
  rw [hn1, hnR]
  push_cast
  ring

private lemma incompleteBellPoly_single_one (n k : ℕ) (c : R) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ if m = 1 then c else 0) =
      if n = k then c ^ n else 0 := by
  let x : ℕ → R := fun m ↦ if m = 1 then c else 0
  have hx : PowerSeries.expGenSeries x = PowerSeries.C c * PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp [x]
    · simp [x]
  have hpow := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [PowerSeries.coeff_smul, smul_eq_mul, hx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow] at hpow
  have hmul := congrArg ((n.factorial : R) * ·) hpow.symm
  have hfac_n : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [← mul_assoc, hfac_n, one_mul] at hmul
  rw [hmul]
  split_ifs with hnk
  · subst hnk
    have hfac_k : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
    calc
      (n.factorial : R) * (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (c ^ n * 1))
        = (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * c ^ n := by ring
      _ = c ^ n := by rw [hfac_k, one_mul]
  · simp

/-- When `z m = 0` for all `m ≥ 2`, `transformed1PI Γderiv z n` reduces to `Γderiv n * z 1 ^ n`
for every `1 ≤ n`. -/
theorem transformed1PI_of_linear (Γderiv z : ℕ → R) (hz : ∀ m, 2 ≤ m → z m = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    transformed1PI Γderiv z n = Γderiv n * z 1 ^ n := by
  have hz_congr : ∀ k, Combinatorics.incompleteBellPoly n k z =
      Combinatorics.incompleteBellPoly n k (fun m ↦ if m = 1 then z 1 else 0) := fun k ↦
    Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ by
      by_cases hm : m = 1
      · simp [hm]
      · simp [hm, hz m (by omega)]
  rw [transformed1PI_def]
  simp_rw [hz_congr, incompleteBellPoly_single_one]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [Ne.symm hkn]
  · intro hmem
    exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem

/-- Linear-redefinition limit (`counting.tex:1094-1096`): if `Γderiv 1 = 0`, `z m = 0` for all
`2 ≤ m`, and `2 ≤ r`, then `tildeA Γderiv z r = Γderiv (r + 1) * z 1 ^ (r + 1)`. -/
theorem tildeA_of_linear (Γderiv z : ℕ → R) (hvac : Γderiv 1 = 0)
    (hz : ∀ m, 2 ≤ m → z m = 0) {r : ℕ} (hr : 2 ≤ r) :
    tildeA Γderiv z r = Γderiv (r + 1) * z 1 ^ (r + 1) := by
  rw [tildeA_def, transformed1PI_of_linear Γderiv z hz (by omega : 1 ≤ r + 1), hvac, hz r hr]
  ring

end VertexBlocks

/-! ### 3. Refined Counting Polynomial & Amputated Connected Amplitude -/

section RefinedCounting

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Refined tree-counting polynomial $\mathcal{F}_{n, k}(a)$ (`counting.tex:937-940`):
- $\mathcal{F}_{n, 0}(a) = 0$;
- $\mathcal{F}_{n, 1}(a) = a_{n, 0}$;
- for $k \ge 2$, the $[X^{n-2} Y^{2k-2}]$ coefficient of
  $\frac{n! (k-2)!}{k!} \left(\sum_{i=1}^{n-k-1} \sum_{l=1}^{i+2}
    \frac{a_{i+2, l}}{(i+2-l)! (l-1)!} Y^l X^i\right)^k$. -/
noncomputable def refinedCountingCoeff (a : ℕ → ℕ → R) (n : ℕ) : ℕ → R
  | 0 => 0
  | 1 => a n 0
  | k' + 2 =>
    let k := k' + 2
    let innerY : ℕ → Polynomial R := fun i ↦
      ∑ l ∈ Finset.Icc 1 (i + 2),
        Polynomial.C
          (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) * a (i + 2) l) *
          Polynomial.X ^ l
    let genPoly : Polynomial (Polynomial R) :=
      ∑ i ∈ Finset.Icc 1 (n - k - 1), Polynomial.C (innerY i) * Polynomial.X ^ i
    algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
      ((genPoly ^ k).coeff (n - 2)).coeff (2 * k - 2)

/-- Zeroth-order refined counting coefficient vanishes. -/
@[simp]
theorem refinedCountingCoeff_zero (a : ℕ → ℕ → R) (n : ℕ) :
    refinedCountingCoeff a n 0 = 0 := by rfl

/-- First-order (contact) refined counting coefficient (`counting.tex:937-940`):
`refinedCountingCoeff a n 1 = a n 0`. -/
@[simp]
theorem refinedCountingCoeff_one (a : ℕ → ℕ → R) (n : ℕ) :
    refinedCountingCoeff a n 1 = a n 0 := by rfl

/-- Explicit polynomial-coefficient formula for `refinedCountingCoeff a n k` when `2 ≤ k`. -/
theorem refinedCountingCoeff_of_two_le (a : ℕ → ℕ → R) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    refinedCountingCoeff a n k =
      algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        (((∑ i ∈ Finset.Icc 1 (n - k - 1),
            Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
              Polynomial.C
                (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                  a (i + 2) l) * Polynomial.X ^ l) * Polynomial.X ^ i) ^ k).coeff
            (n - 2)).coeff (2 * k - 2) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Propagator transformation weight $(-1)^{k-1} z_1^{-(2k-2)} (\Gamma^{(2)})^{-(k-1)}$
attached to a diagram with $k$ vertices (`counting.tex:1014, 1023-1026`). -/
noncomputable def propFactor {S : Type*} [CommRing S] (z1 G2 : S) (hz1 : IsUnit z1)
    (hG2 : IsUnit G2) (k : ℕ) : S :=
  (-1 : S) ^ (k - 1) * (↑(hz1.unit⁻¹) : S) ^ (2 * k - 2) * (↑(hG2.unit⁻¹) : S) ^ (k - 1)

/-- Definitional unfolding of `propFactor`. -/
theorem propFactor_def {S : Type*} [CommRing S] (z1 G2 : S) (hz1 : IsUnit z1) (hG2 : IsUnit G2)
    (k : ℕ) :
    propFactor z1 G2 hz1 hG2 k =
      (-1 : S) ^ (k - 1) * (↑(hz1.unit⁻¹) : S) ^ (2 * k - 2) *
        (↑(hG2.unit⁻¹) : S) ^ (k - 1) := by rfl

/-- At $k = 1$ (contact diagram, 0 propagators), `propFactor` equals `1`. -/
@[simp]
theorem propFactor_one {S : Type*} [CommRing S] (z1 G2 : S) (hz1 : IsUnit z1) (hG2 : IsUnit G2) :
    propFactor z1 G2 hz1 hG2 1 = 1 := by
  simp [propFactor_def]

/-- Transformed $n$-point on-shell amputated connected amplitude with $S_n$ permutation average
suppressed (`counting.tex:969-972`):
$\sum_{k=1}^{n-2} \Delta^{1-k} \mathcal{F}_{n, k}(a_{\mathrm{phys}})$. -/
noncomputable def amputatedAmplitude (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    propFactor (z 1) (Γderiv 2) hz1 hG2 k * refinedCountingCoeff (aPhys Γderiv z) n k

/-- Definitional unfolding of `amputatedAmplitude`. -/
theorem amputatedAmplitude_def (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        propFactor (z 1) (Γderiv 2) hz1 hG2 k *
          refinedCountingCoeff (aPhys Γderiv z) n k := by rfl

end RefinedCounting

/-! ### 4. Generating Polynomials (`counting.tex:1023-1026` -> `1036-1038` -> `1079-1082`) -/

section GeneratingReduction

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- First bivariate generating polynomial $f(X, Y)$ (`counting.tex:1029-1031`):
$\sum_{i=1}^M \frac{\tilde{a}_{i+1}}{(i+1)!} (1 + Y)^{i+1} X^i$. -/
noncomputable def fPoly (Γderiv z : ℕ → R) (M : ℕ) : Polynomial (Polynomial R) :=
  ∑ i ∈ Finset.Icc 1 M,
    Polynomial.C
      (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (i + 1)) *
        (Polynomial.X + 1) ^ (i + 1)) *
      Polynomial.X ^ i

/-- Definitional unfolding of `fPoly`. -/
theorem fPoly_def (Γderiv z : ℕ → R) (M : ℕ) :
    fPoly Γderiv z M =
      ∑ i ∈ Finset.Icc 1 M,
        Polynomial.C
          (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (i + 1)) *
            (Polynomial.X + 1) ^ (i + 1)) *
          Polynomial.X ^ i := by rfl

/-- Second bivariate generating polynomial $g(X, Y)$ (`counting.tex:1032-1034`):
$\sum_{i=1}^M \frac{b_{i+1}}{i!} (1 + Y)^i X^i$. -/
noncomputable def gPoly (Γderiv z : ℕ → R) (M : ℕ) : Polynomial (Polynomial R) :=
  ∑ i ∈ Finset.Icc 1 M,
    Polynomial.C
      (Polynomial.C (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
        (Polynomial.X + 1) ^ i) *
      Polynomial.X ^ i

/-- Definitional unfolding of `gPoly`. -/
theorem gPoly_def (Γderiv z : ℕ → R) (M : ℕ) :
    gPoly Γderiv z M =
      ∑ i ∈ Finset.Icc 1 M,
        Polynomial.C
          (Polynomial.C (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
            (Polynomial.X + 1) ^ i) *
          Polynomial.X ^ i := by rfl

private lemma innerY_aPhys_eq (Γderiv z : ℕ → R) (i : ℕ) :
    (∑ l ∈ Finset.Icc 1 (i + 2),
        Polynomial.C
          (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
            aPhys Γderiv z (i + 2) l) * Polynomial.X ^ l) =
      Polynomial.X *
        (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (i + 1)) *
            (Polynomial.X + 1) ^ (i + 1) +
          Polynomial.X * Polynomial.C (z 1) *
            (Polynomial.C (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
              (Polynomial.X + 1) ^ i)) := by
  have hshift :
      (∑ l ∈ Finset.Icc 1 (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
              aPhys Γderiv z (i + 2) l) * Polynomial.X ^ l) =
        Polynomial.X * ∑ l ∈ Finset.range (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
              (tildeA Γderiv z (i + 1) + (l : R) * bCoeff Γderiv z (i + 1) * z 1)) *
            Polynomial.X ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ hl₁ l₂ hl₂ h
      rw [Finset.mem_Icc] at hl₁ hl₂
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      exact ⟨l + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos l, by omega⟩, Nat.add_sub_cancel l 1⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl.1
      rw [Nat.add_sub_cancel, show i + 2 - (m + 1) = i + 1 - m by omega,
        aPhys_add_two_eq, show ((m + 1 : ℕ) : R) - 1 = (m : R) by push_cast; ring, pow_succ']
      ring
  rw [hshift]
  congr 1
  have hsplit :
      (∑ l ∈ Finset.range (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
              (tildeA Γderiv z (i + 1) + (l : R) * bCoeff Γderiv z (i + 1) * z 1)) *
            Polynomial.X ^ l) =
        (∑ l ∈ Finset.range (i + 2),
            Polynomial.C
              (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
                tildeA Γderiv z (i + 1)) * Polynomial.X ^ l) +
          ∑ l ∈ Finset.range (i + 2),
            Polynomial.C
              (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
                ((l : R) * bCoeff Γderiv z (i + 1) * z 1)) * Polynomial.X ^ l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_add, map_add, add_mul]
  have hpart1 :
      (∑ l ∈ Finset.range (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
              tildeA Γderiv z (i + 1)) * Polynomial.X ^ l) =
        Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (i + 1)) *
          (Polynomial.X + 1) ^ (i + 1) := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch_q : (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) =
        ((i + 1).factorial : ℚ)⁻¹ * ((i + 1).choose l : ℚ) := by
      have hch : ((i + 1).choose l : ℚ) * (l.factorial : ℚ) * ((i + 1 - l).factorial : ℚ) =
          ((i + 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hli
      have h1 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have h2 : ((i + 1 - l).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1 - l))
      have h3 : ((i + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
      field_simp
      linarith
    rw [hch_q, one_pow, mul_one, ← Polynomial.C_eq_natCast (R := R)]
    simp only [map_mul, map_natCast]
    ring
  have hpart2 :
      (∑ l ∈ Finset.range (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
              ((l : R) * bCoeff Γderiv z (i + 1) * z 1)) * Polynomial.X ^ l) =
        Polynomial.X * Polynomial.C (z 1) *
          (Polynomial.C (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
            (Polynomial.X + 1) ^ i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch_q : (((i + 1 - (l + 1)).factorial * (l + 1).factorial : ℚ)⁻¹) *
        ((l + 1 : ℕ) : ℚ) = (i.factorial : ℚ)⁻¹ * (i.choose l : ℚ) := by
      have hch : (i.choose l : ℚ) * (l.factorial : ℚ) * ((i - l).factorial : ℚ) =
          (i.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hli
      have h1 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have h2 : ((i - l).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - l))
      have h3 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h4 : ((l + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
      rw [Nat.add_sub_add_right, Nat.factorial_succ l]
      push_cast
      field_simp
      linarith
    have hmulR : algebraMap ℚ R (((i + 1 - (l + 1)).factorial * (l + 1).factorial : ℚ)⁻¹) *
        (((l + 1 : ℕ) : R) * bCoeff Γderiv z (i + 1) * z 1) =
        z 1 * (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
          (i.choose l : R) := by
      calc
        algebraMap ℚ R (((i + 1 - (l + 1)).factorial * (l + 1).factorial : ℚ)⁻¹) *
            (((l + 1 : ℕ) : R) * bCoeff Γderiv z (i + 1) * z 1)
          = (algebraMap ℚ R (((i + 1 - (l + 1)).factorial * (l + 1).factorial : ℚ)⁻¹) *
              algebraMap ℚ R ((l + 1 : ℕ) : ℚ)) * (bCoeff Γderiv z (i + 1) * z 1) := by
              simp [mul_assoc]
        _ = (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * algebraMap ℚ R (i.choose l : ℚ)) *
              (bCoeff Γderiv z (i + 1) * z 1) := by
              rw [← map_mul, hch_q, map_mul]
        _ = z 1 * (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * bCoeff Γderiv z (i + 1)) *
              (i.choose l : R) := by
              rw [map_natCast]; ring
    have hCnat : (i.choose l : Polynomial R) = Polynomial.C (i.choose l : R) :=
      (Polynomial.C_eq_natCast (i.choose l)).symm
    rw [hmulR, one_pow, mul_one, pow_succ', hCnat]
    simp only [map_mul]
    ring
  rw [hsplit, hpart1, hpart2]

/-- Polynomial reduction (`counting.tex:1023-1026` -> `counting.tex:1036-1038`):
for `3 ≤ n` and `2 ≤ k ≤ n - 2`, `refinedCountingCoeff (aPhys Γderiv z) n k` is given by the
$(X^{n-2} Y^{2k-2})$ coefficient of `C Y ^ k * (fPoly + C (Y * C (z 1)) * gPoly) ^ k`. -/
theorem refinedCountingCoeff_aPhys_eq_y_form (Γderiv z : ℕ → R) {n k : ℕ}
    (_hn : 3 ≤ n) (hk2 : 2 ≤ k) (_hkn : k ≤ n - 2) :
    refinedCountingCoeff (aPhys Γderiv z) n k =
      algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        (((Polynomial.C Polynomial.X ^ k *
          (fPoly Γderiv z (n - k - 1) +
            Polynomial.C (Polynomial.X * Polynomial.C (z 1)) *
              gPoly Γderiv z (n - k - 1)) ^ k).coeff (n - 2)).coeff (2 * k - 2)) := by
  rw [refinedCountingCoeff_of_two_le _ _ hk2]
  have hgen :
      (∑ i ∈ Finset.Icc 1 (n - k - 1),
          Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
            Polynomial.C
              (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                aPhys Γderiv z (i + 2) l) * Polynomial.X ^ l) * Polynomial.X ^ i) =
        Polynomial.C Polynomial.X *
          (fPoly Γderiv z (n - k - 1) +
            Polynomial.C (Polynomial.X * Polynomial.C (z 1)) * gPoly Γderiv z (n - k - 1)) := by
    simp_rw [innerY_aPhys_eq]
    rw [fPoly_def, gPoly_def, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_add]
    ring
  rw [hgen, mul_pow]

private lemma ordBellPoly_congr_sub {S : Type*} [Semiring S] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x y : ℕ → S} (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    ordBellPoly n k x = ordBellPoly n k y := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction k' generalizing n with
  | zero =>
    rw [zero_add, ordBellPoly_one hkn, ordBellPoly_one hkn]
    exact h n hkn (by omega)
  | succ k' ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hlt : n' + 1 - j < k' + 1
    · rw [ordBellPoly_eq_zero_of_lt hlt, ordBellPoly_eq_zero_of_lt hlt, mul_zero, mul_zero]
    · have hle : k' + 1 ≤ n' + 1 - j := Nat.le_of_not_lt hlt
      rw [h j hj.1 (by omega), ih hle fun m hm1 hm2 ↦ h m hm1 (by omega)]

private lemma ordBellPoly_mul_pow_mul {A : Type*} [CommSemiring A] (d p : ℕ) (c r : A)
    (u : ℕ → A) :
    ordBellPoly d p (fun i ↦ c * r ^ i * u i) = c ^ p * r ^ d * ordBellPoly d p u := by
  have hfun : (fun i ↦ c * r ^ i * u i) = fun i ↦ c * (r ^ i * u i) := by
    ext i
    ring
  rw [hfun, ordBellPoly_smul, ordBellPoly_pow_mul]
  ring

private lemma ordBellPoly_eq_inv_factorial_mul_incomplete (d p : ℕ) (x : ℕ → R) :
    ordBellPoly d p (fun i ↦ algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) =
      algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
        Combinatorics.incompleteBellPoly d p x := by
  rw [Combinatorics.incompleteBellPoly_def, ← mul_assoc, ← map_mul]
  have hd0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq : ((p.factorial : ℚ) / (d.factorial : ℚ)) * ((d.factorial : ℚ) / (p.factorial : ℚ)) =
      1 := by
    field_simp
  rw [hq, map_one, one_mul]

/-- Exact polynomial-coefficient formula for `(fPoly Γderiv z M) ^ p`. -/
theorem coeff_fPoly_pow (Γderiv z : ℕ → R) (M p d : ℕ) :
    ((fPoly Γderiv z M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ if r ≤ M then algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)
              else 0)) := by
  rw [fPoly_def, Polynomial.coeff_pow_sum_Icc]
  let u : ℕ → R := fun r ↦
    if r ≤ M then algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1) else 0
  have hcongr :
      (fun m ↦ if m ≤ M then
          Polynomial.C (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (m + 1)) *
            (Polynomial.X + 1) ^ (m + 1)
        else 0) =
        fun m ↦ (Polynomial.X + 1) * (Polynomial.X + 1) ^ m *
          Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * u m) := by
    funext m
    by_cases hm : m ≤ M
    · have hfac : (((m + 1).factorial : ℚ)⁻¹) =
          (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ := by
        have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      simp only [hm, ↓reduceIte, u, hfac, map_mul, pow_succ']
      ring
    · simp [hm, u]
  rw [hcongr, ordBellPoly_mul_pow_mul, ← map_ordBellPoly Polynomial.C,
    ordBellPoly_eq_inv_factorial_mul_incomplete, pow_add]

/-- Untruncated polynomial-coefficient formula for `(fPoly Γderiv z M) ^ p` when
`d - p + 1 ≤ M`. -/
theorem coeff_fPoly_pow_of_le (Γderiv z : ℕ → R) {M p d : ℕ} (hd : d - p + 1 ≤ M) :
    ((fPoly Γderiv z M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1))) := by
  rw [coeff_fPoly_pow]
  by_cases hp : p = 0
  · subst hp
    cases d <;> simp
  · by_cases hdp : d < p
    · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hdp,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hdp]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
      have hpd : p ≤ d := Nat.le_of_not_lt hdp
      congr 3
      exact Combinatorics.incompleteBellPoly_congr_sub hp1 hpd fun r _ hr ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show r ≤ M by omega) h)]

/-- Exact polynomial-coefficient formula for `(gPoly Γderiv z M) ^ q`. -/
theorem coeff_gPoly_pow (Γderiv z : ℕ → R) (M q d : ℕ) :
    ((gPoly Γderiv z M) ^ q).coeff d =
      (Polynomial.X + 1) ^ d *
        Polynomial.C (Γderiv 2 ^ q * algebraMap ℚ R ((q.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d q
            (fun r ↦ if r ≤ M then z (r + 1) else 0)) := by
  rw [gPoly_def, Polynomial.coeff_pow_sum_Icc]
  let u : ℕ → R := fun r ↦ if r ≤ M then z (r + 1) else 0
  have hcongr :
      (fun m ↦ if m ≤ M then
          Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * bCoeff Γderiv z (m + 1)) *
            (Polynomial.X + 1) ^ m
        else 0) =
        fun m ↦ Polynomial.C (Γderiv 2) * (Polynomial.X + 1) ^ m *
          Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * u m) := by
    funext m
    by_cases hm : m ≤ M
    · simp only [hm, ↓reduceIte, u, bCoeff_def, map_mul]
      ring
    · simp [hm, u]
  rw [hcongr, ordBellPoly_mul_pow_mul, ← map_ordBellPoly Polynomial.C,
    ordBellPoly_eq_inv_factorial_mul_incomplete, ← map_pow Polynomial.C]
  simp only [map_mul]
  ring

/-- Untruncated polynomial-coefficient formula for `(gPoly Γderiv z M) ^ q` when
`d - q + 1 ≤ M`. -/
theorem coeff_gPoly_pow_of_le (Γderiv z : ℕ → R) {M q d : ℕ} (hd : d - q + 1 ≤ M) :
    ((gPoly Γderiv z M) ^ q).coeff d =
      (Polynomial.X + 1) ^ d *
        Polynomial.C (Γderiv 2 ^ q * algebraMap ℚ R ((q.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d q (fun r ↦ z (r + 1))) := by
  rw [coeff_gPoly_pow]
  by_cases hq : q = 0
  · subst hq
    cases d <;> simp
  · by_cases hdq : d < q
    · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hdq,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hdq]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have hqd : q ≤ d := Nat.le_of_not_lt hdq
      congr 3
      exact Combinatorics.incompleteBellPoly_congr_sub hq1 hqd fun r _ hr ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show r ≤ M by omega) h)]

/-! #### Formal power-series bridge for `fPoly` and `gPoly` -/

/-- Untruncated exponential generating series over `Polynomial R` matching `fPoly` up to degree
`M`. -/
noncomputable def fSeries (Γderiv z : ℕ → R) : PowerSeries (Polynomial R) :=
  PowerSeries.C (Polynomial.X + 1) *
    PowerSeries.expGenSeries (fun r ↦
      Polynomial.C (algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
        (Polynomial.X + 1) ^ r)

/-- Untruncated exponential generating series over `Polynomial R` matching `gPoly` up to degree
`M`. -/
noncomputable def gSeries (Γderiv z : ℕ → R) : PowerSeries (Polynomial R) :=
  PowerSeries.expGenSeries
    (fun r ↦ Polynomial.C (bCoeff Γderiv z (r + 1)) * (Polynomial.X + 1) ^ r)

private lemma coeff_fPoly (Γderiv z : ℕ → R) (M d : ℕ) :
    (fPoly Γderiv z M).coeff d =
      if 1 ≤ d ∧ d ≤ M then
        Polynomial.C (algebraMap ℚ R (((d + 1).factorial : ℚ)⁻¹) * tildeA Γderiv z (d + 1)) *
          (Polynomial.X + 1) ^ (d + 1)
      else 0 := by
  rw [fPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d ∈ Finset.Icc 1 M
  · rw [Finset.sum_eq_single d]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hd) h)]
    · intro i _ hne
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.symm hne
    · exact fun h ↦ absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [eq_comm, ite_eq_right_iff]
      intro h
      exact absurd (Finset.mem_Icc.mpr h) hd
    · intro i hi
      rw [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hi) hd

private lemma coeff_gPoly (Γderiv z : ℕ → R) (M d : ℕ) :
    (gPoly Γderiv z M).coeff d =
      if 1 ≤ d ∧ d ≤ M then
        Polynomial.C (algebraMap ℚ R ((d.factorial : ℚ)⁻¹) * bCoeff Γderiv z (d + 1)) *
          (Polynomial.X + 1) ^ d
      else 0 := by
  rw [gPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d ∈ Finset.Icc 1 M
  · rw [Finset.sum_eq_single d]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hd) h)]
    · intro i _ hne
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.symm hne
    · exact fun h ↦ absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [eq_comm, ite_eq_right_iff]
      intro h
      exact absurd (Finset.mem_Icc.mpr h) hd
    · intro i hi
      rw [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hi) hd

/-- Generating-series bridge for `fPoly`: for `d ≤ M`, the `X^d` coefficient of `fPoly` equals
that of `fSeries`. -/
theorem coeff_coe_fPoly (Γderiv z : ℕ → R) {M d : ℕ} (hd : d ≤ M) :
    PowerSeries.coeff d (fPoly Γderiv z M : PowerSeries (Polynomial R)) =
      PowerSeries.coeff d (fSeries Γderiv z) := by
  rw [Polynomial.coeff_coe, coeff_fPoly, fSeries, PowerSeries.coeff_C_mul]
  cases d with
  | zero =>
    rw [ite_eq_right_iff.mpr (by omega), PowerSeries.coeff_expGenSeries_zero, mul_zero]
  | succ d =>
    have h1 : 1 ≤ d + 1 := Nat.succ_pos d
    have hfac : (((d + 2).factorial : ℚ)⁻¹) =
        ((d + 1).factorial : ℚ)⁻¹ * ((d + 2 : ℕ) : ℚ)⁻¹ := by
      have h0 : ((d + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
      have h2 : ((d + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))
      rw [Nat.factorial_succ (d + 1)]
      push_cast
      field_simp
      ring
    simp only [h1, hd, and_self, ↓reduceIte, PowerSeries.coeff_expGenSeries_succ, map_mul, hfac,
      pow_succ', ← RingHom.map_rat_algebraMap (Polynomial.C (R := R))]
    ring

/-- Generating-series bridge for `gPoly`: for `d ≤ M`, the `X^d` coefficient of `gPoly` equals
that of `gSeries`. -/
theorem coeff_coe_gPoly (Γderiv z : ℕ → R) {M d : ℕ} (hd : d ≤ M) :
    PowerSeries.coeff d (gPoly Γderiv z M : PowerSeries (Polynomial R)) =
      PowerSeries.coeff d (gSeries Γderiv z) := by
  rw [Polynomial.coeff_coe, coeff_gPoly, gSeries]
  cases d with
  | zero =>
    rw [ite_eq_right_iff.mpr (by omega), PowerSeries.coeff_expGenSeries_zero]
  | succ d =>
    have h1 : 1 ≤ d + 1 := Nat.succ_pos d
    simp only [h1, hd, and_self, ↓reduceIte, PowerSeries.coeff_expGenSeries_succ, map_mul,
      ← RingHom.map_rat_algebraMap (Polynomial.C (R := R))]
    ring

/-- Power-generating bridge for `fPoly`: for `d - p + 1 ≤ M`, `[X^d](fPoly ^ p)` equals
`[X^d](fSeries ^ p)`. -/
theorem coeff_coe_fPoly_pow (Γderiv z : ℕ → R) {M p d : ℕ} (hd : d - p + 1 ≤ M) :
    PowerSeries.coeff d ((fPoly Γderiv z M : PowerSeries (Polynomial R)) ^ p) =
      PowerSeries.coeff d (fSeries Γderiv z ^ p) := by
  have hf0 : PowerSeries.constantCoeff (fPoly Γderiv z M : PowerSeries (Polynomial R)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_fPoly]
    simp
  have hs0 : PowerSeries.constantCoeff (fSeries Γderiv z) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fSeries, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_expGenSeries_zero, mul_zero]
  rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero hs0]
  cases p with
  | zero => cases d <;> simp
  | succ p =>
    by_cases hdp : d < p + 1
    · rw [ordBellPoly_eq_zero_of_lt hdp, ordBellPoly_eq_zero_of_lt hdp]
    · refine ordBellPoly_congr_sub (Nat.succ_pos p) (Nat.le_of_not_lt hdp) fun m _ hm ↦ ?_
      exact coeff_coe_fPoly Γderiv z (by omega)

/-- Power-generating bridge for `gPoly`: for `d - q + 1 ≤ M`, `[X^d](gPoly ^ q)` equals
`[X^d](gSeries ^ q)`. -/
theorem coeff_coe_gPoly_pow (Γderiv z : ℕ → R) {M q d : ℕ} (hd : d - q + 1 ≤ M) :
    PowerSeries.coeff d ((gPoly Γderiv z M : PowerSeries (Polynomial R)) ^ q) =
      PowerSeries.coeff d (gSeries Γderiv z ^ q) := by
  have hg0 : PowerSeries.constantCoeff (gPoly Γderiv z M : PowerSeries (Polynomial R)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_gPoly]
    simp
  have hs0 : PowerSeries.constantCoeff (gSeries Γderiv z) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gSeries,
      PowerSeries.coeff_expGenSeries_zero]
  rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hg0,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero hs0]
  cases q with
  | zero => cases d <;> simp
  | succ q =>
    by_cases hdq : d < q + 1
    · rw [ordBellPoly_eq_zero_of_lt hdq, ordBellPoly_eq_zero_of_lt hdq]
    · refine ordBellPoly_congr_sub (Nat.succ_pos q) (Nat.le_of_not_lt hdq) fun m _ hm ↦ ?_
      exact coeff_coe_gPoly Γderiv z (by omega)

/-! #### Unsimplified tensor expansion (`counting.tex:1079-1082`) -/

section TensorFormula

attribute [local instance] TauCeti.moduleNNRat

/-- Single-$k$ summand of the unsimplified tensor formula (`counting.tex:1079-1082`):
$\sum_{j=0}^k \sum_{m=0}^{n-2} \binom{k-2}{j} \binom{n-2}{m} j! \frac{(n+k-j-2)!}{(n-2)!}
  z_1^j (\Gamma^{(2)})^j B_{n-m-2, k-j}(\tilde{a}_2 / 2, \dots) B_{m, j}(z_2, \dots)$. -/
noncomputable def unsimplifiedTensorTerm (Γderiv z : ℕ → R) (n k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
    Ring.choose ((k : R) - 2) j * ((n - 2).choose m : R) *
      algebraMap ℚ R (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
      z 1 ^ j * Γderiv 2 ^ j *
      Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
        (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
      Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1))

/-- Definitional unfolding of `unsimplifiedTensorTerm`. -/
theorem unsimplifiedTensorTerm_def (Γderiv z : ℕ → R) (n k : ℕ) :
    unsimplifiedTensorTerm Γderiv z n k =
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
        Ring.choose ((k : R) - 2) j * ((n - 2).choose m : R) *
          algebraMap ℚ R
            (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
          z 1 ^ j * Γderiv 2 ^ j *
          Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
          Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) := by rfl

/-- Integer-cast variant of `unsimplifiedTensorTerm` avoiding local `BinomialRing R` synthesis. -/
theorem unsimplifiedTensorTerm_eq_sum_intCast (Γderiv z : ℕ → R) (n k : ℕ) :
    unsimplifiedTensorTerm Γderiv z n k =
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
        ((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
          algebraMap ℚ R
            (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
          z 1 ^ j * Γderiv 2 ^ j *
          Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
          Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) := by
  rw [unsimplifiedTensorTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hcast : (((k : ℤ) - 2 : ℤ) : R) = (k : R) - 2 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [← hcast, TauCeti.Ring.choose_intCast]

/-- Natural-binomial variant of `unsimplifiedTensorTerm` for `2 ≤ k`. -/
theorem unsimplifiedTensorTerm_of_two_le (Γderiv z : ℕ → R) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    unsimplifiedTensorTerm Γderiv z n k =
      ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
        ((k - 2).choose j : R) * ((n - 2).choose m : R) *
          algebraMap ℚ R
            (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
          z 1 ^ j * Γderiv 2 ^ j *
          Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
          Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) := by
  rw [unsimplifiedTensorTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hk_cast : ((k : R) - 2) = ((k - 2 : ℕ) : R) := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hk_cast, Ring.choose_natCast]

/-- Evaluation of `unsimplifiedTensorTerm` at `k = 1` for `3 ≤ n`:
`unsimplifiedTensorTerm Γderiv z n 1` equals
`tildeA Γderiv z (n - 1) - bCoeff Γderiv z (n - 1) * z 1`. -/
theorem unsimplifiedTensorTerm_one (Γderiv z : ℕ → R) {n : ℕ} (hn : 3 ≤ n) :
    unsimplifiedTensorTerm Γderiv z n 1 =
      tildeA Γderiv z (n - 1) - bCoeff Γderiv z (n - 1) * z 1 := by
  rw [unsimplifiedTensorTerm_def, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_one]
  have hj0 :
      (∑ m ∈ Finset.range (n - 1),
          Ring.choose ((1 : R) - 2) 0 * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((Nat.factorial 0 * (n + 1 - 0 - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z 1 ^ 0 * Γderiv 2 ^ 0 *
            Combinatorics.incompleteBellPoly (n - m - 2) (1 - 0)
              (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
            Combinatorics.incompleteBellPoly m 0 (fun r ↦ z (r + 1))) =
        tildeA Γderiv z (n - 1) := by
    rw [Finset.sum_eq_single 0]
    · have hsub0 : n - 0 - 2 = n - 2 := by omega
      have hsub1 : n + 1 - 0 - 2 = n - 1 := by omega
      have hbell1 :
          Combinatorics.incompleteBellPoly (n - 2) 1
              (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) =
            algebraMap ℚ R (((n - 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (n - 1) := by
        rw [Combinatorics.incompleteBellPoly_one (by omega : 1 ≤ n - 2),
          show n - 2 + 1 = n - 1 by omega]
      have hq :
          ((Nat.factorial 0 * (n - 1).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            ((n - 1 : ℕ) : ℚ)⁻¹ = 1 := by
        have hsucc : n - 1 = (n - 2) + 1 := by omega
        have hn1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac : ((n - 2).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
        rw [hsucc, Nat.factorial_succ, Nat.factorial_zero]
        push_cast
        field_simp
      rw [hsub0, hsub1, Ring.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        pow_zero, Combinatorics.incompleteBellPoly_zero_zero, hbell1]
      calc
        1 * 1 * algebraMap ℚ R ((Nat.factorial 0 * (n - 1).factorial : ℚ) / (n - 2).factorial) *
            1 * 1 * (algebraMap ℚ R ((n - 1 : ℕ) : ℚ)⁻¹ * tildeA Γderiv z (n - 1)) * 1
          = (algebraMap ℚ R ((Nat.factorial 0 * (n - 1).factorial : ℚ) / (n - 2).factorial) *
              algebraMap ℚ R ((n - 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (n - 1) := by ring
        _ = tildeA Γderiv z (n - 1) := by rw [← map_mul, hq, map_one, one_mul]
    · intro m hm hm0
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hm0)
      rw [Combinatorics.incompleteBellPoly_succ_zero, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hj1 :
      (∑ m ∈ Finset.range (n - 1),
          Ring.choose ((1 : R) - 2) 1 * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((Nat.factorial 1 * (n + 1 - 1 - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z 1 ^ 1 * Γderiv 2 ^ 1 *
            Combinatorics.incompleteBellPoly (n - m - 2) (1 - 1)
              (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
            Combinatorics.incompleteBellPoly m 1 (fun r ↦ z (r + 1))) =
        -(bCoeff Γderiv z (n - 1) * z 1) := by
    rw [Finset.sum_eq_single (n - 2)]
    · have hsub0 : n - (n - 2) - 2 = 0 := by omega
      have hsub1 : n + 1 - 1 - 2 = n - 2 := by omega
      have hbell2 :
          Combinatorics.incompleteBellPoly (n - 2) 1 (fun r ↦ z (r + 1)) = z (n - 1) := by
        rw [Combinatorics.incompleteBellPoly_one (by omega : 1 ≤ n - 2),
          show n - 2 + 1 = n - 1 by omega]
      have hq :
          ((Nat.factorial 1 * (n - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) = 1 := by
        have hfac : ((n - 2).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
        rw [Nat.factorial_one]
        push_cast
        field_simp
      rw [hsub0, hsub1, Nat.sub_self, Ring.choose_one_right, Nat.choose_self, Nat.cast_one,
        hq, map_one, pow_one, pow_one, Combinatorics.incompleteBellPoly_zero_zero, hbell2,
        bCoeff_def]
      ring
    · intro m hm hm_ne
      rw [Finset.mem_range] at hm
      have hpos : 1 ≤ n - m - 2 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hpos
      rw [Nat.sub_self, hd, Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hj0, hj1, sub_eq_add_neg]

end TensorFormula

/-- Full unsimplified tensor sum with $S_n$ permutation average suppressed
(`counting.tex:1079-1082`). -/
noncomputable def unsimplifiedTensorSum (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    propFactor (z 1) (Γderiv 2) hz1 hG2 k * unsimplifiedTensorTerm Γderiv z n k

/-- Definitional unfolding of `unsimplifiedTensorSum`. -/
theorem unsimplifiedTensorSum_def (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    unsimplifiedTensorSum Γderiv z hz1 hG2 n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        propFactor (z 1) (Γderiv 2) hz1 hG2 k * unsimplifiedTensorTerm Γderiv z n k := by rfl

private lemma refinedCountingCoeff_aPhys_eq_tensor_of_two_le (Γderiv z : ℕ → R) {n k : ℕ}
    (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    refinedCountingCoeff (aPhys Γderiv z) n k = unsimplifiedTensorTerm Γderiv z n k := by
  rw [refinedCountingCoeff_aPhys_eq_y_form Γderiv z hn hk2 hkn,
    unsimplifiedTensorTerm_of_two_le Γderiv z n hk2]
  let M : ℕ := n - k - 1
  let F := fPoly Γderiv z M
  let G := gPoly Γderiv z M
  have hpow :
      Polynomial.C Polynomial.X ^ k *
          (F + Polynomial.C (Polynomial.X * Polynomial.C (z 1)) * G) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (Polynomial.X ^ (k + j) * Polynomial.C (z 1 ^ j * (k.choose j : R))) *
            (F ^ (k - j) * G ^ j) := by
    rw [add_comm F _, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, map_mul, map_pow, Polynomial.C_eq_natCast, pow_add]
    ring
  rw [hpow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul_coeff :
      (F ^ (k - j) * G ^ j).coeff (n - 2) =
        ∑ m ∈ Finset.range (n - 1),
          (F ^ (k - j)).coeff (n - 2 - m) * (G ^ j).coeff m := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega, ← Finset.sum_range_reflect
        (fun m ↦ (F ^ (k - j)).coeff m * (G ^ j).coeff (n - 2 - m)) (n - 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n - 2 := by
      rw [Finset.mem_range] at hm
      omega
    rw [show n - 1 - 1 - m = n - 2 - m by omega, Nat.sub_sub_self hm_le]
  rw [hmul_coeff, Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n - 2 := by
    rw [Finset.mem_range] at hm
    omega
  rw [← mul_assoc]
  by_cases hvalid : j ≤ m ∧ k - j ≤ n - 2 - m
  · have hM1 : (n - 2 - m) - (k - j) + 1 ≤ M := by omega
    have hM2 : m - j + 1 ≤ M := by omega
    rw [coeff_fPoly_pow_of_le Γderiv z hM1, coeff_gPoly_pow_of_le Γderiv z hM2]
    have hpoly_eq :
        Polynomial.X ^ (k + j) * Polynomial.C (z 1 ^ j * (k.choose j : R)) *
            ((Polynomial.X + 1) ^ (k - j + (n - 2 - m)) *
              Polynomial.C (algebraMap ℚ R (((k - j).factorial : ℚ) /
                  ((n - 2 - m).factorial : ℚ)) *
                Combinatorics.incompleteBellPoly (n - 2 - m) (k - j)
                  (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)))) *
            ((Polynomial.X + 1) ^ m *
              Polynomial.C (Γderiv 2 ^ j * algebraMap ℚ R ((j.factorial : ℚ) /
                  (m.factorial : ℚ)) *
                Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)))) =
          (Polynomial.X ^ (k + j) * (Polynomial.X + 1) ^ (n + k - j - 2)) *
            Polynomial.C (z 1 ^ j * (k.choose j : R) *
              (algebraMap ℚ R (((k - j).factorial : ℚ) / ((n - 2 - m).factorial : ℚ)) *
                Combinatorics.incompleteBellPoly (n - 2 - m) (k - j)
                  (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1))) *
              (Γderiv 2 ^ j * algebraMap ℚ R ((j.factorial : ℚ) / (m.factorial : ℚ)) *
                Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)))) := by
      have hexp : k - j + (n - 2 - m) + m = n + k - j - 2 := by omega
      rw [← hexp, pow_add]
      simp_rw [map_mul]
      ring
    rw [hpoly_eq, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_mul']
    by_cases hjk2 : j ≤ k - 2
    · have hle_deg : k + j ≤ 2 * k - 2 := by omega
      have hdiff : 2 * k - 2 - (k + j) = k - 2 - j := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle_deg h), hdiff, Polynomial.coeff_X_add_one_pow]
      have hch_k : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
          (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      have hch_k2 : ((k - 2).choose j : ℚ) * (j.factorial : ℚ) * ((k - 2 - j).factorial : ℚ) =
          ((k - 2).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk2
      have hch_n2 : ((n - 2).choose m : ℚ) * (m.factorial : ℚ) * ((n - 2 - m).factorial : ℚ) =
          ((n - 2).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
      have hch_nk : ((n + k - j - 2).choose (k - 2 - j) : ℚ) *
            ((k - 2 - j).factorial : ℚ) * (n.factorial : ℚ) =
          ((n + k - j - 2).factorial : ℚ) := by
        have hch_nat := Nat.choose_mul_factorial_mul_factorial
          (by omega : k - 2 - j ≤ n + k - j - 2)
        rw [show n + k - j - 2 - (k - 2 - j) = n by omega] at hch_nat
        exact_mod_cast hch_nat
      have hq :
          ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
            ((n + k - j - 2).choose (k - 2 - j) : ℚ) * (k.choose j : ℚ) *
            ((k - j).factorial : ℚ) / ((n - 2 - m).factorial : ℚ) *
            ((j.factorial : ℚ) / (m.factorial : ℚ)) =
          ((k - 2).choose j : ℚ) * ((n - 2).choose m : ℚ) *
            ((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) := by
        have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have h3 : ((k - j).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
        have h4 : ((k - 2 - j).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2 - j))
        have h5 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h6 : ((n - 2 - m).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 - m))
        have h7 : ((n - 2).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
        have h8 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hc1 : (k.choose j : ℚ) =
            (k.factorial : ℚ) / ((j.factorial : ℚ) * ((k - j).factorial : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero h2 h3)]; linarith
        have hc2 : ((k - 2).choose j : ℚ) =
            ((k - 2).factorial : ℚ) / ((j.factorial : ℚ) * ((k - 2 - j).factorial : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero h2 h4)]; linarith
        have hc3 : ((n - 2).choose m : ℚ) =
            ((n - 2).factorial : ℚ) / ((m.factorial : ℚ) * ((n - 2 - m).factorial : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero h5 h6)]; linarith
        have hc4 : ((n + k - j - 2).choose (k - 2 - j) : ℚ) =
            ((n + k - j - 2).factorial : ℚ) /
              (((k - 2 - j).factorial : ℚ) * (n.factorial : ℚ)) := by
          rw [eq_div_iff (mul_ne_zero h4 h8)]; linarith
        rw [hc1, hc2, hc3, hc4]
        field_simp
      have hcast_eq :
          algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
            (((n + k - j - 2).choose (k - 2 - j) : R) * (k.choose j : R) *
              algebraMap ℚ R (((k - j).factorial : ℚ) / ((n - 2 - m).factorial : ℚ)) *
              algebraMap ℚ R ((j.factorial : ℚ) / (m.factorial : ℚ))) =
            ((k - 2).choose j : R) * ((n - 2).choose m : R) *
              algebraMap ℚ R
                ((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) := by
        rw [← map_natCast (algebraMap ℚ R) ((n + k - j - 2).choose (k - 2 - j)),
          ← map_natCast (algebraMap ℚ R) (k.choose j),
          ← map_natCast (algebraMap ℚ R) ((k - 2).choose j),
          ← map_natCast (algebraMap ℚ R) ((n - 2).choose m)]
        simp_rw [← map_mul, ← mul_assoc]
        congr 1
        rw [← hq]
        ring
      rw [show n - 2 - m = n - m - 2 by omega] at hcast_eq ⊢
      calc
        algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
            (((n + k - j - 2).choose (k - 2 - j) : R) *
              (z 1 ^ j * (k.choose j : R) *
                (algebraMap ℚ R (((k - j).factorial : ℚ) / ((n - m - 2).factorial : ℚ)) *
                  Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
                    (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1))) *
                (Γderiv 2 ^ j * algebraMap ℚ R ((j.factorial : ℚ) / (m.factorial : ℚ)) *
                  Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)))))
          = (algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
              (((n + k - j - 2).choose (k - 2 - j) : R) * (k.choose j : R) *
                algebraMap ℚ R (((k - j).factorial : ℚ) / ((n - m - 2).factorial : ℚ)) *
                algebraMap ℚ R ((j.factorial : ℚ) / (m.factorial : ℚ)))) *
              z 1 ^ j * Γderiv 2 ^ j *
              Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
                (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
              Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) := by ring
        _ = ((k - 2).choose j : R) * ((n - 2).choose m : R) *
              algebraMap ℚ R
                ((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              z 1 ^ j * Γderiv 2 ^ j *
              Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
                (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeA Γderiv z (r + 1)) *
              Combinatorics.incompleteBellPoly m j (fun r ↦ z (r + 1)) := by
            rw [hcast_eq]
    · have hnot : ¬ k + j ≤ 2 * k - 2 := by omega
      have hlt : k - 2 < j := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul, mul_zero,
        Nat.choose_eq_zero_of_lt hlt]
      simp
  · rw [not_and_or] at hvalid
    rcases hvalid with hm_lt | hnm_lt
    · have hmj : m < j := by omega
      rw [coeff_gPoly_pow, Combinatorics.incompleteBellPoly_eq_zero_of_lt hmj,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hmj]
      simp
    · have hkjm : n - 2 - m < k - j := by omega
      have hkjmr : n - m - 2 < k - j := by omega
      rw [coeff_fPoly_pow, Combinatorics.incompleteBellPoly_eq_zero_of_lt hkjm,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hkjmr]
      simp

/-- Main termwise theorem (`counting.tex:1036-1038` = `counting.tex:1079-1082`): for all
`3 ≤ n` and `k ∈ Finset.Icc 1 (n - 2)`,
`refinedCountingCoeff (aPhys Γderiv z) n k = unsimplifiedTensorTerm Γderiv z n k`. -/
theorem refinedCountingCoeff_aPhys_eq_unsimplifiedTensorTerm (Γderiv z : ℕ → R) {n k : ℕ}
    (hn : 3 ≤ n) (hk : k ∈ Finset.Icc 1 (n - 2)) :
    refinedCountingCoeff (aPhys Γderiv z) n k = unsimplifiedTensorTerm Γderiv z n k := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  by_cases hkeq : k = 1
  · subst hkeq
    rw [refinedCountingCoeff_one, aPhys_zero_eq Γderiv z (by omega : 1 ≤ n),
      unsimplifiedTensorTerm_one Γderiv z hn]
  · exact refinedCountingCoeff_aPhys_eq_tensor_of_two_le Γderiv z hn (by omega : 2 ≤ k) hkn

/-- Amputated connected amplitude equals the unsimplified tensor sum
(`counting.tex:969-972` = `counting.tex:1079-1082`) for every `n : ℕ`. -/
theorem amputatedAmplitude_eq_unsimplifiedTensorSum (Γderiv z : ℕ → R) (hz1 : IsUnit (z 1))
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    amputatedAmplitude Γderiv z hz1 hG2 n = unsimplifiedTensorSum Γderiv z hz1 hG2 n := by
  by_cases hn : 3 ≤ n
  · rw [amputatedAmplitude_def, unsimplifiedTensorSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [refinedCountingCoeff_aPhys_eq_unsimplifiedTensorTerm Γderiv z hn hk]
  · have hsub : n - 2 = 0 := by omega
    rw [amputatedAmplitude_def, unsimplifiedTensorSum_def, hsub]
    simp

/-! ### 5. Non-Vacuity & Low-Point Witnesses -/

/-- Concrete rational witness verifying:
1. the Table 4 (`counting.tex:955`) refined counting evaluation
   `refinedCountingCoeff (aPhys Γ z) 4 2 = 3 * aPhys Γ z 3 1 ^ 2`,
2. non-vanishing `transformed1PI`, `refinedCountingCoeff`, and `amputatedAmplitude` at $n = 4$
   matching `unsimplifiedTensorSum`, and
3. the linear-limit specialization `tildeA_of_linear` at $r = 2$. -/
theorem exists_diagramExpansion_witness :
    ∃ (Γderiv z : ℕ → ℚ) (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)),
      transformed1PI Γderiv z 1 = 0 ∧
      transformed1PI Γderiv z 2 = 8 ∧
      refinedCountingCoeff (aPhys Γderiv z) 4 2 = 2352 ∧
      amputatedAmplitude Γderiv z hz1 hG2 4 = unsimplifiedTensorSum Γderiv z hz1 hG2 4 ∧
      amputatedAmplitude Γderiv z hz1 hG2 4 = -152 ∧
      tildeA Γderiv (fun m ↦ if m = 1 then (2 : ℚ) else 0) 2 = 24 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (k : ℚ)
  let z : ℕ → ℚ := fun m ↦ if m = 1 then 2 else 1
  have hz1 : IsUnit (z 1) := by norm_num [z]
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  have ha31 : aPhys Γderiv z 3 1 = 28 := by
    rw [aPhys_def, transformed1PI_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Combinatorics.incompleteBellPoly_three_one, Combinatorics.incompleteBellPoly_three_two,
      Combinatorics.incompleteBellPoly_three_three]
    norm_num [Γderiv, z]
  have h42 : refinedCountingCoeff (aPhys Γderiv z) 4 2 = 2352 := by
    rw [refinedCountingCoeff_of_two_le _ _ le_rfl]
    simp only [show 4 - 2 - 1 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
      show 1 + 2 = 3 by decide, show 4 - 2 = 2 by decide, pow_one]
    set innerY : Polynomial ℚ := ∑ l ∈ Finset.Icc 1 3,
      Polynomial.C (algebraMap ℚ ℚ (((3 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
        aPhys Γderiv z 3 l) * Polynomial.X ^ l
    have hpow2 : (Polynomial.C innerY * Polynomial.X) ^ 2 =
        Polynomial.C (innerY ^ 2) * Polynomial.X ^ 2 := by
      rw [mul_pow, ← Polynomial.C_pow]
    have hinner1 : innerY.coeff 1 = 14 := by
      dsimp only [innerY]
      rw [Polynomial.finsetSum_coeff, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [ha31]
      norm_num [Nat.factorial]
    have hinner0 : innerY.coeff 0 = 0 := by
      dsimp only [innerY]
      rw [Polynomial.finsetSum_coeff, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [Polynomial.coeff_C_mul_X_pow]
      norm_num
    rw [hpow2, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hinner0, hinner1]
    norm_num [Nat.factorial]
  have ha40 : aPhys Γderiv z 4 0 = 142 := by
    have hb42 : Combinatorics.incompleteBellPoly 4 2 z = 11 := by
      rw [Combinatorics.incompleteBellPoly_succ_succ_Icc (by decide : 1 ≤ 3),
        show 3 - 1 = 2 by decide, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 0),
        Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 1),
        Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 3 - 2)]
      norm_num [Nat.choose, z]
    have hb43 : Combinatorics.incompleteBellPoly 4 3 z = 24 := by
      rw [Combinatorics.incompleteBellPoly_succ_succ_Icc (by decide : 2 ≤ 3),
        show 3 - 2 = 1 by decide, show Finset.Icc 0 1 = {0, 1} by decide,
        Finset.sum_pair (by decide),
        Combinatorics.incompleteBellPoly_three_two,
        Combinatorics.incompleteBellPoly_two_two]
      norm_num [Nat.choose, z]
    rw [aPhys_def, transformed1PI_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Combinatorics.incompleteBellPoly_one (by decide : 1 ≤ 4), hb42, hb43,
      Combinatorics.incompleteBellPoly_self]
    norm_num [Γderiv, z]
  refine ⟨Γderiv, z, hz1, hG2, ?_, ?_, h42,
    amputatedAmplitude_eq_unsimplifiedTensorSum Γderiv z hz1 hG2 4, ?_, ?_⟩
  · exact transformed1PI_one_of_vac z (by simp [Γderiv])
  · rw [transformed1PI_two_of_vac z (by simp [Γderiv])]
    norm_num [Γderiv, z]
  · rw [amputatedAmplitude_def, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
      Finset.sum_pair (by decide), propFactor_one, one_mul, refinedCountingCoeff_one, ha40, h42,
      propFactor_def]
    simp [z, Γderiv]
    norm_num
  · rw [tildeA_of_linear Γderiv _ (by simp [Γderiv]) (fun m hm ↦ by simp [show m ≠ 1 by omega])
      le_rfl]
    norm_num [Γderiv]

end GeneratingReduction

end Papers.arxiv_2510_24866
