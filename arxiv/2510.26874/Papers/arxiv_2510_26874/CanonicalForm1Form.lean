module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26874.CanonicalFormAndHomology
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed 1-Forms `dG₁`–`dG₄` and `V`-Elimination Symmetry PDEs (`Section 7.2e`)

Formalizes Section 7.2e (`Sections/Canonical_form.tex:507-545`) of
`arXiv:2510.26874v1`:
- Explicit 1-form components `G_{ŵ₁}, G_{ŵ₂}, G_γ, G_x` for `dG₁` and its `Λ ↦ -Λ` partner `dG₃`;
- Pullback 1-forms `dG₂ = σ*(dG₁)` and `dG₄ = σ*(dG₃)` under `σ(ŵ₁, ŵ₂, γ, x) = (ŵ₂, ŵ₁, γ, -x)`;
- Closedness (`∂_a G_b = ∂_b G_a` across all 6 variable pairs) for `dG₁`, `dG₂`, `dG₃`, and `dG₄`;
- Symmetry relations connecting `G₁`–`G₄` (`Canonical_form.tex:540-545`) and literal-substitution
  non-closedness note (`gForm2_literal_sub_not_closed`);
- Joint non-vacuity (`block3_and_gForm_nonvacuous`) and `L522`/`L528` counterexamples.
-/

namespace Papers.arxiv_2510_26874

open Filter Set Complex

public section

private lemma d_add {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t)
    (hg : HasDerivAt g dg t) : HasDerivAt (fun s ↦ f s + g s) (df + dg) t := hf.add hg
private lemma d_sub {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t)
    (hg : HasDerivAt g dg t) : HasDerivAt (fun s ↦ f s - g s) (df - dg) t := hf.sub hg
private lemma d_neg {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ -f s) (-df) t := hf.neg
private lemma d_mul {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t)
    (hg : HasDerivAt g dg t) : HasDerivAt (fun s ↦ f s * g s) (df * g t + f t * dg) t := hf.mul hg
private lemma d_sq {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * df) t := (hf.pow 2).congr_deriv (by ring)
private lemma d_cube {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f t ^ 2 * df) t := (hf.pow 3).congr_deriv (by ring)
private lemma d_div {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t)
    (hg : HasDerivAt g dg t) (h0 : g t ≠ 0) :
    HasDerivAt (fun s ↦ f s / g s) ((df * g t - f t * dg) / g t ^ 2) t := hf.div hg h0
private lemma d_inv {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ (f s)⁻¹) (-df / f t ^ 2) t := (hf.inv h0).congr_deriv (by ring)

private lemma kPerpSq_symm' (w₁ w₂ γ : ℂ) : kPerpSq w₂ w₁ γ = kPerpSq w₁ w₂ γ := by
  rw [kPerpSq_def, kPerpSq_def]; ring
private lemma lambdaVar_symm' (w₁ w₂ γ x : ℂ) :
    lambdaVar w₂ w₁ γ x = lambdaVar w₁ w₂ γ x := by rw [lambdaVar_def, lambdaVar_def, kPerpSq_symm']
private lemma lambdaVar_neg_x (w₁ w₂ γ x : ℂ) :
    lambdaVar w₁ w₂ γ (-x) = lambdaVar w₁ w₂ γ x := by rw [lambdaVar_def, lambdaVar_def]; ring

/-! ## Section 7.2e: Signed Family `G₁` / `G₃`, Pullbacks `G₂` / `G₄`, and Closedness -/
section ClosedOneForms

/-- Signed pole `z_-^{(sgn)}` using `sgn * Λ` (`sgn = 1` for `G₁`, `sgn = -1` for `G₃`). -/
noncomputable def zMinusSigned (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  w₂ * (Complex.I * x * (w₂ - γ * w₁) - Complex.I * w₁ * (sgn * Lambda w₁ w₂ γ x)) /
    kPerpSq w₁ w₂ γ

/-- Signed exponential-radical prefactor `e^{-z_-^{(sgn)}} / (2 k_⊥² λ^{3/2})` (`L518-534`). -/
noncomputable def gFormPrefactorSigned (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  Complex.exp (-zMinusSigned sgn w₁ w₂ γ x) /
    (2 * kPerpSq w₁ w₂ γ * lambdaVar w₁ w₂ γ x ^ (3 / 2 : ℂ))

/-- Signed `G_{ŵ₁}` 1-form component (repaired `I₁(ŵ₂)` at `L522`, with `Λ ↦ sgn * Λ`). -/
noncomputable def gFormW1Signed (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  gFormPrefactorSigned sgn w₁ w₂ γ x *
    ((w₁ * w₂ ^ 2 * lambdaVar w₁ w₂ γ x * (γ ^ 2 - 1) + Complex.I * x * (w₁ - γ * w₂) *
        (kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * (sgn * Lambda w₁ w₂ γ x))) *
        Complex.besselI 0 w₂ +
      w₂ * lambdaVar w₁ w₂ γ x *
        (Complex.I * x * (w₁ - γ * w₂) + Complex.I * w₂ * (sgn * Lambda w₁ w₂ γ x)) *
        Complex.besselI 1 w₂)

/-- Signed `G_{ŵ₂}` 1-form component (repaired `I₁(ŵ₂)` at `L528`, with `Λ ↦ sgn * Λ`). -/
noncomputable def gFormW2Signed (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  gFormPrefactorSigned sgn w₁ w₂ γ x *
    ((lambdaVar w₁ w₂ γ x *
          (w₂ ^ 3 - 3 * γ * w₁ * w₂ ^ 2 + (2 + γ ^ 2) * w₁ ^ 2 * w₂ - γ * w₁ ^ 3) -
        Complex.I * x * (γ * w₁ - w₂) *
          (kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * (sgn * Lambda w₁ w₂ γ x))) *
        Complex.besselI 0 w₂ -
      w₁ * lambdaVar w₁ w₂ γ x *
        (Complex.I * x * (w₁ - γ * w₂) + Complex.I * w₂ * (sgn * Lambda w₁ w₂ γ x)) *
        Complex.besselI 1 w₂)

/-- Signed `G_γ` 1-form component (`Canonical_form.tex:531-533`, with `Λ ↦ sgn * Λ`). -/
noncomputable def gFormGammaSigned (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  Complex.exp (-zMinusSigned sgn w₁ w₂ γ x) * w₁ * w₂ *
    ((γ ^ 2 - 1) * (w₁ * lambdaVar w₁ w₂ γ x * (w₁ - γ * w₂) + Complex.I * x *
        (kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * (sgn * Lambda w₁ w₂ γ x))) *
        Complex.besselI 0 w₂ +
      lambdaVar w₁ w₂ γ x *
        (Complex.I * x * (γ ^ 2 - 1) * w₂ + Complex.I * (w₁ - γ * w₂) * (sgn * Lambda w₁ w₂ γ x)) *
        Complex.besselI 1 w₂) /
    (2 * kPerpSq w₁ w₂ γ * lambdaVar w₁ w₂ γ x ^ (3 / 2 : ℂ) * (1 - γ ^ 2))

/-- Signed `G_x` 1-form component (`Canonical_form.tex:534`, with `Λ ↦ sgn * Λ`). -/
noncomputable def gFormXSigned (sgn w₁ w₂ γ x : ℂ) : ℂ :=
  Complex.exp (-zMinusSigned sgn w₁ w₂ γ x) *
    ((kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * (sgn * Lambda w₁ w₂ γ x)) * Complex.besselI 0 w₂ +
      w₂ * lambdaVar w₁ w₂ γ x * Complex.besselI 1 w₂) /
    (2 * Complex.I * lambdaVar w₁ w₂ γ x ^ (3 / 2 : ℂ))

/-- Exponential-radical prefactor `e^{-z_-} / (2 k_⊥² λ^{3/2})` (`L518-534`). -/
noncomputable def gFormPrefactor (w₁ w₂ γ x : ℂ) : ℂ := gFormPrefactorSigned 1 w₁ w₂ γ x
/-- Corrected `G_{ŵ₁}` component (`Canonical_form.tex:518-524`, with `I₁(ŵ₂)` at `L522`). -/
noncomputable def gFormW1 (w₁ w₂ γ x : ℂ) : ℂ := gFormW1Signed 1 w₁ w₂ γ x
/-- Corrected `G_{ŵ₂}` component (`Canonical_form.tex:525-530`, with `I₁(ŵ₂)` at `L528`). -/
noncomputable def gFormW2 (w₁ w₂ γ x : ℂ) : ℂ := gFormW2Signed 1 w₁ w₂ γ x
/-- `G_γ` component (`Canonical_form.tex:531-533`). -/
noncomputable def gFormGamma (w₁ w₂ γ x : ℂ) : ℂ := gFormGammaSigned 1 w₁ w₂ γ x
/-- `G_x` component (`Canonical_form.tex:534`). -/
noncomputable def gFormX (w₁ w₂ γ x : ℂ) : ℂ := gFormXSigned 1 w₁ w₂ γ x

/-- `dG₃` `ŵ₁`-component obtained via `Λ ↦ -Λ` (`Canonical_form.tex:542`). -/
noncomputable def gForm3W1 (w₁ w₂ γ x : ℂ) : ℂ := gFormW1Signed (-1) w₁ w₂ γ x
/-- `dG₃` `ŵ₂`-component obtained via `Λ ↦ -Λ` (`Canonical_form.tex:542`). -/
noncomputable def gForm3W2 (w₁ w₂ γ x : ℂ) : ℂ := gFormW2Signed (-1) w₁ w₂ γ x
/-- `dG₃` `γ`-component obtained via `Λ ↦ -Λ` (`Canonical_form.tex:542`). -/
noncomputable def gForm3Gamma (w₁ w₂ γ x : ℂ) : ℂ := gFormGammaSigned (-1) w₁ w₂ γ x
/-- `dG₃` `x`-component obtained via `Λ ↦ -Λ` (`Canonical_form.tex:542`). -/
noncomputable def gForm3X (w₁ w₂ γ x : ℂ) : ℂ := gFormXSigned (-1) w₁ w₂ γ x

/-- `dG₂ = σ*(dG₁)` `ŵ₁`-component under `σ(ŵ₁, ŵ₂, γ, x) = (ŵ₂, ŵ₁, γ, -x)` (`L541`). -/
noncomputable def gForm2W1 (w₁ w₂ γ x : ℂ) : ℂ := gFormW2 w₂ w₁ γ (-x)
/-- `dG₂ = σ*(dG₁)` `ŵ₂`-component under `σ(ŵ₁, ŵ₂, γ, x) = (ŵ₂, ŵ₁, γ, -x)` (`L541`). -/
noncomputable def gForm2W2 (w₁ w₂ γ x : ℂ) : ℂ := gFormW1 w₂ w₁ γ (-x)
/-- `dG₂ = σ*(dG₁)` `γ`-component under `σ(ŵ₁, ŵ₂, γ, x) = (ŵ₂, ŵ₁, γ, -x)` (`L541`). -/
noncomputable def gForm2Gamma (w₁ w₂ γ x : ℂ) : ℂ := gFormGamma w₂ w₁ γ (-x)
/-- `dG₂ = σ*(dG₁)` `x`-component under `σ(ŵ₁, ŵ₂, γ, x) = (ŵ₂, ŵ₁, γ, -x)` (`L541`). -/
noncomputable def gForm2X (w₁ w₂ γ x : ℂ) : ℂ := -gFormX w₂ w₁ γ (-x)

/-- `dG₄ = σ*(dG₃)` `ŵ₁`-component combining `x ↦ -x, ŵ₁ ↔ ŵ₂, Λ ↦ -Λ` (`L543`). -/
noncomputable def gForm4W1 (w₁ w₂ γ x : ℂ) : ℂ := gForm3W2 w₂ w₁ γ (-x)
/-- `dG₄ = σ*(dG₃)` `ŵ₂`-component combining `x ↦ -x, ŵ₁ ↔ ŵ₂, Λ ↦ -Λ` (`L543`). -/
noncomputable def gForm4W2 (w₁ w₂ γ x : ℂ) : ℂ := gForm3W1 w₂ w₁ γ (-x)
/-- `dG₄ = σ*(dG₃)` `γ`-component combining `x ↦ -x, ŵ₁ ↔ ŵ₂, Λ ↦ -Λ` (`L543`). -/
noncomputable def gForm4Gamma (w₁ w₂ γ x : ℂ) : ℂ := gForm3Gamma w₂ w₁ γ (-x)
/-- `dG₄ = σ*(dG₃)` `x`-component combining `x ↦ -x, ŵ₁ ↔ ŵ₂, Λ ↦ -Λ` (`L543`). -/
noncomputable def gForm4X (w₁ w₂ γ x : ℂ) : ℂ := -gForm3X w₂ w₁ γ (-x)

/-- Symmetry relations linking `G₁`, `G₂`, `G₃`, `G₄` (`Canonical_form.tex:540-545`). -/
theorem gForm_symmetry_identities (w₁ w₂ γ x : ℂ) :
    gForm2W1 w₁ w₂ γ x = gFormW2 w₂ w₁ γ (-x) ∧
      gForm2W2 w₁ w₂ γ x = gFormW1 w₂ w₁ γ (-x) ∧
      gForm2Gamma w₁ w₂ γ x = gFormGamma w₂ w₁ γ (-x) ∧
      gForm2X w₁ w₂ γ x = -gFormX w₂ w₁ γ (-x) ∧
      gForm4W1 w₁ w₂ γ x = gForm3W2 w₂ w₁ γ (-x) ∧
      gForm4W2 w₁ w₂ γ x = gForm3W1 w₂ w₁ γ (-x) ∧
      gForm4Gamma w₁ w₂ γ x = gForm3Gamma w₂ w₁ γ (-x) ∧
      gForm4X w₁ w₂ γ x = -gForm3X w₂ w₁ γ (-x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Printed `G_{ŵ₁}` with the `Canonical_form.tex:522` `I₁(ŵ₁)` typo. -/
noncomputable def gFormW1Printed (w₁ w₂ γ x : ℂ) : ℂ := gFormPrefactor w₁ w₂ γ x *
  ((w₁ * w₂ ^ 2 * lambdaVar w₁ w₂ γ x * (γ ^ 2 - 1) + Complex.I * x * (w₁ - γ * w₂) *
      (kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * Lambda w₁ w₂ γ x)) * Complex.besselI 0 w₂ +
    w₂ * lambdaVar w₁ w₂ γ x *
      (Complex.I * x * (w₁ - γ * w₂) + Complex.I * w₂ * Lambda w₁ w₂ γ x) * Complex.besselI 1 w₁)

/-- Printed `G_{ŵ₂}` with the `Canonical_form.tex:528` `I₁(ŵ₁)` typo. -/
noncomputable def gFormW2Printed (w₁ w₂ γ x : ℂ) : ℂ := gFormPrefactor w₁ w₂ γ x *
  ((lambdaVar w₁ w₂ γ x *
        (w₂ ^ 3 - 3 * γ * w₁ * w₂ ^ 2 + (2 + γ ^ 2) * w₁ ^ 2 * w₂ - γ * w₁ ^ 3) -
      Complex.I * x * (γ * w₁ - w₂) *
        (kPerpSq w₁ w₂ γ - Complex.I * w₁ * w₂ * Lambda w₁ w₂ γ x)) * Complex.besselI 0 w₂ -
    w₁ * lambdaVar w₁ w₂ γ x *
      (Complex.I * x * (w₁ - γ * w₂) + Complex.I * w₂ * Lambda w₁ w₂ γ x) * Complex.besselI 1 w₁)

private noncomputable def gDkp' (w₁ w₂ γ dw₁ dw₂ dγ : ℂ) : ℂ :=
  2 * (w₁ - γ * w₂) * dw₁ + 2 * (w₂ - γ * w₁) * dw₂ - 2 * w₁ * w₂ * dγ
private noncomputable def gDlam' (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  gDkp' w₁ w₂ γ dw₁ dw₂ dγ + 2 * x * dx
private noncomputable def gDL' (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  (gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx / (2 * lambdaVar w₁ w₂ γ x) + γ * dγ / (γ ^ 2 - 1)) *
    Lambda w₁ w₂ γ x
private lemma hasDerivAt_cpow_half' {f : ℂ → ℂ} {f' t : ℂ} (hf : HasDerivAt f f' t)
    (h0 : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ f s ^ (1 / 2 : ℂ)) ((f' / (2 * f t)) * f t ^ (1 / 2 : ℂ)) t := by
  have hz := Complex.slitPlane_ne_zero h0
  have h1 : f t ^ (1 / 2 - 1 : ℂ) * f t = f t ^ (1 / 2 : ℂ) := by
    conv_rhs => rw [show (1 / 2 : ℂ) = (1 / 2 - 1) + 1 by norm_num, Complex.cpow_add _ _ hz,
      Complex.cpow_one]
  refine (hf.cpow_const h0).congr_deriv ?_; rw [← h1]; field_simp [hz]
private lemma hasDerivAt_kPerpSq' {w₁ w₂ γ : ℂ → ℂ} {dw₁ dw₂ dγ t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t) :
    HasDerivAt (fun s ↦ kPerpSq (w₁ s) (w₂ s) (γ s)) (gDkp' (w₁ t) (w₂ t) (γ t) dw₁ dw₂ dγ) t :=
  ((d_sub (d_add (d_sq h1) (d_sq h2)) (d_mul (d_mul (hg.const_mul 2) h1) h2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [kPerpSq_def])).congr_deriv (by simp [gDkp']; ring)
private lemma hasDerivAt_lambdaVar' {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t)
    (hx : HasDerivAt x dx t) : HasDerivAt (fun s ↦ lambdaVar (w₁ s) (w₂ s) (γ s) (x s))
      (gDlam' (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  ((d_add (d_sq hx) (hasDerivAt_kPerpSq' h1 h2 hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [lambdaVar_def])).congr_deriv (by simp [gDlam']; ring)
private lemma hasDerivAt_Lambda' {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t)
    (hx : HasDerivAt x dx t)
    (hLam : (γ t ^ 2 - 1) * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Lambda (w₁ s) (w₂ s) (γ s) (x s))
      (gDL' (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  ((hasDerivAt_cpow_half' (d_mul ((d_sq hg).sub_const 1)
    (hasDerivAt_lambdaVar' h1 h2 hg hx)) hLam).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ Lambda_def _ _ _ _)).congr_deriv (by
        have h0 := Complex.slitPlane_ne_zero hLam
        simp only [gDL', Lambda_def]
        field_simp [left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]; ring)
private lemma hasDerivAt_besselI_int_zero (z : ℂ) :
    HasDerivAt (Complex.besselI 0) (Complex.besselI 1 z) z := by
  have h := Complex.hasDerivAt_besselI_int 0 z; norm_num at h
  rw [show Complex.besselI (-1 : ℂ) z = Complex.besselI 1 z by
    simpa using Complex.besselI_neg_int 1 z] at h; exact h.congr_deriv (by ring)
private lemma hasDerivAt_besselI_int_one {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (Complex.besselI 1) (Complex.besselI 0 z - Complex.besselI 1 z / z) z := by
  have h := Complex.hasDerivAt_besselI_int 1 z; norm_num at h
  have hrec := Complex.two_mul_self_mul_besselI 1 z; norm_num at hrec
  refine h.congr_deriv ?_; field_simp [hz]; linear_combination hrec
private lemma hasDerivAt_inv_cpow_three_halves {f : ℂ → ℂ} {f' t : ℂ} (hf : HasDerivAt f f' t)
    (h0 : f t ∈ Complex.slitPlane) : HasDerivAt (fun s ↦ (f s ^ (3 / 2 : ℂ))⁻¹)
      ((-(3 / 2 : ℂ) * f' / f t) * (f t ^ (3 / 2 : ℂ))⁻¹) t := by
  have hz := Complex.slitPlane_ne_zero h0
  have hp0 : f t ^ (3 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have hpow : f t ^ (3 / 2 - 1 : ℂ) * f t = f t ^ (3 / 2 : ℂ) := by
    conv_rhs => rw [show (3 / 2 : ℂ) = (3 / 2 - 1) + 1 by norm_num, Complex.cpow_add _ _ hz,
      Complex.cpow_one]
  refine ((hf.cpow_const (c := (3 / 2 : ℂ)) h0).inv hp0).congr_deriv ?_
  rw [show (f t ^ (3 / 2 : ℂ))⁻¹ = (f t ^ (3 / 2 - 1 : ℂ) * f t) / (f t ^ (3 / 2 : ℂ)) ^ 2 by
    rw [hpow, sq]; field_simp [hp0]]; field_simp [hz, hp0]
private lemma hasDerivAt_gFormTemplate {Phi P Q w₂ : ℂ → ℂ} {dlogPhi dP dQ dw₂ t : ℂ}
    (hPhi : HasDerivAt Phi (Phi t * dlogPhi) t) (hP : HasDerivAt P dP t) (hQ : HasDerivAt Q dQ t)
    (hw₂ : HasDerivAt w₂ dw₂ t) (hI1' : HasDerivAt (fun s ↦ Complex.besselI 1 (w₂ s))
      (dw₂ * (Complex.besselI 0 (w₂ t) - Complex.besselI 1 (w₂ t) / w₂ t)) t) :
    HasDerivAt (fun s ↦ Phi s * (P s * Complex.besselI 0 (w₂ s) + Q s * Complex.besselI 1 (w₂ s)))
      (Phi t * ((dP + P t * dlogPhi + dw₂ * Q t) * Complex.besselI 0 (w₂ t) +
        (dQ + Q t * dlogPhi + dw₂ * (P t - Q t / w₂ t)) * Complex.besselI 1 (w₂ t))) t :=
  (d_mul hPhi (d_add (d_mul hP ((hasDerivAt_besselI_int_zero (w₂ t)).comp t hw₂))
    (d_mul hQ hI1'))).congr_deriv (by dsimp only [Function.comp_apply]; ring)
private noncomputable def gLog0 (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  -gDkp' w₁ w₂ γ dw₁ dw₂ dγ / kPerpSq w₁ w₂ γ -
    (3 / 2 : ℂ) * gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx / lambdaVar w₁ w₂ γ x
private noncomputable def gLog1i (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  let dzmN := dw₂ * x * (w₂ - γ * w₁) +
    w₂ * (dx * (w₂ - γ * w₁) + x * (dw₂ - (dγ * w₁ + γ * dw₁)));
  -((dzmN * kPerpSq w₁ w₂ γ - w₂ * x * (w₂ - γ * w₁) * gDkp' w₁ w₂ γ dw₁ dw₂ dγ) /
    kPerpSq w₁ w₂ γ ^ 2)
private noncomputable def gLog1Li (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  let dLc := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx / (2 * lambdaVar w₁ w₂ γ x) + γ * dγ / (γ ^ 2 - 1);
  let dzmN := -(dw₁ * w₂ + w₁ * dw₂) - w₁ * w₂ * dLc;
  -((dzmN * kPerpSq w₁ w₂ γ + w₁ * w₂ * gDkp' w₁ w₂ γ dw₁ dw₂ dγ) / kPerpSq w₁ w₂ γ ^ 2)
private noncomputable def gLogPhiSigned (sgn w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  gLog0 w₁ w₂ γ x dw₁ dw₂ dγ dx + gLog1i w₁ w₂ γ x dw₁ dw₂ dγ dx * Complex.I +
    gLog1Li w₁ w₂ γ x dw₁ dw₂ dγ dx * (Complex.I * (sgn * Lambda w₁ w₂ γ x))
private structure GCtx (w₁ w₂ γ x : ℂ → ℂ) (dw₁ dw₂ dγ dx t : ℂ) : Prop where
  h1 : HasDerivAt w₁ dw₁ t
  h2 : HasDerivAt w₂ dw₂ t
  hg : HasDerivAt γ dγ t
  hx : HasDerivAt x dx t
  hw₂ : w₂ t ≠ 0
  hkp : kPerpSq (w₁ t) (w₂ t) (γ t) ≠ 0
  hlam : lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ∈ Complex.slitPlane
  hLam : (γ t ^ 2 - 1) * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ∈ Complex.slitPlane
private lemma hasDerivAt_gFormPrefactorSigned {sgn : ℂ} {w₁ w₂ γ x : ℂ → ℂ}
    {dw₁ dw₂ dγ dx t : ℂ} (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ gFormPrefactorSigned sgn (w₁ s) (w₂ s) (γ s) (x s))
      (gFormPrefactorSigned sgn (w₁ t) (w₂ t) (γ t) (x t) *
        gLogPhiSigned sgn (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t := by
  have hzm := d_div (d_mul c.h2 (d_sub (d_mul (c.hx.const_mul Complex.I)
    (d_sub c.h2 (d_mul c.hg c.h1))) (d_mul (c.h1.const_mul Complex.I)
      ((hasDerivAt_Lambda' c.h1 c.h2 c.hg c.hx c.hLam).const_mul sgn))))
    (hasDerivAt_kPerpSq' c.h1 c.h2 c.hg) c.hkp
  have hlam0 := Complex.slitPlane_ne_zero c.hlam
  have hp0 := (Complex.cpow_ne_zero_iff (y := (3 / 2 : ℂ))).mpr (Or.inl hlam0)
  refine (((d_mul (d_neg hzm).cexp (d_mul (d_inv (hasDerivAt_kPerpSq' c.h1 c.h2 c.hg) c.hkp)
    (hasDerivAt_inv_cpow_three_halves
      (hasDerivAt_lambdaVar' c.h1 c.h2 c.hg c.hx) c.hlam))).const_mul
    (2⁻¹ : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [gFormPrefactorSigned, zMinusSigned]; ring)).congr_deriv ?_
  simp only [gFormPrefactorSigned, gLogPhiSigned, gLog0, gLog1i, gLog1Li, zMinusSigned, gDL']
  field_simp [c.hkp, hlam0, hp0, left_ne_zero_of_mul (Complex.slitPlane_ne_zero c.hLam)]; ring
private abbrev GCoeffs := (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ × ℂ)
private noncomputable def gCoeffs (P dP : ℂ × ℂ × ℂ × ℂ × ℂ) (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) :
    GCoeffs :=
  let (p0, p1, p2, q1, q3) := P; let (dp0, dp1, dp2, dq1, dq3) := dP;
  let l0 := gLog0 w₁ w₂ γ x dw₁ dw₂ dγ dx; let l1 := gLog1i w₁ w₂ γ x dw₁ dw₂ dγ dx;
  let l3 := gLog1Li w₁ w₂ γ x dw₁ dw₂ dγ dx; let R := (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x;
  let dLc := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx / (2 * lambdaVar w₁ w₂ γ x) + γ * dγ / (γ ^ 2 - 1);
  ((dp0 + p0 * l0 - p1 * l1, dp1 + p0 * l1 + p1 * l0 + p2 * l3 * R + dw₂ * q1,
    dp2 + p2 * dLc + p2 * l0 - p1 * l3, p0 * l3 + p2 * l1 + dw₂ * q3),
   (-q1 * l1 - q3 * l3 * R + dw₂ * p0, dq1 + q1 * l0 + dw₂ * (p1 - q1 / w₂),
    -q1 * l3 - q3 * l1 + dw₂ * p2, dq3 + q3 * dLc + q3 * l0 - dw₂ * (q3 / w₂)))
private noncomputable def gValSigned (sgn : ℂ) (P dP : ℂ × ℂ × ℂ × ℂ × ℂ)
    (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  let c := gCoeffs P dP w₁ w₂ γ x dw₁ dw₂ dγ dx; let sL := sgn * Lambda w₁ w₂ γ x;
  gFormPrefactorSigned sgn w₁ w₂ γ x *
    ((c.1.1 + c.1.2.1 * Complex.I + c.1.2.2.1 * sL + c.1.2.2.2 * (Complex.I * sL)) *
      Complex.besselI 0 w₂ + (c.2.1 + c.2.2.1 * Complex.I + c.2.2.2.1 * sL +
      c.2.2.2.2 * (Complex.I * sL)) * Complex.besselI 1 w₂)
private lemma gValSigned_eq_of {sgn : ℂ} {P dP P' dP' : ℂ × ℂ × ℂ × ℂ × ℂ}
    {w₁ w₂ γ x dw₁₁ dw₂₁ dγ₁ dx₁ dw₁₂ dw₂₂ dγ₂ dx₂ : ℂ}
    (h : gCoeffs P dP w₁ w₂ γ x dw₁₁ dw₂₁ dγ₁ dx₁ = gCoeffs P' dP' w₁ w₂ γ x dw₁₂ dw₂₂ dγ₂ dx₂) :
    gValSigned sgn P dP w₁ w₂ γ x dw₁₁ dw₂₁ dγ₁ dx₁ =
      gValSigned sgn P' dP' w₁ w₂ γ x dw₁₂ dw₂₂ dγ₂ dx₂ := by
  simp only [gValSigned, h]
private noncomputable def gTSigned (sgn p0 p1 p2 q1 q3 w₁ w₂ γ x : ℂ) : ℂ :=
  gFormPrefactorSigned sgn w₁ w₂ γ x *
    ((p0 + p1 * Complex.I + p2 * (sgn * Lambda w₁ w₂ γ x)) * Complex.besselI 0 w₂ +
      (q1 * Complex.I + q3 * (Complex.I * (sgn * Lambda w₁ w₂ γ x))) * Complex.besselI 1 w₂)
private lemma hasDerivAt_gForm_core {sgn : ℂ} (hsgn : sgn ^ 2 = 1)
    {w₁ w₂ γ x p0 p1 p2 q1 q3 : ℂ → ℂ} {dw₁ dw₂ dγ dx dp0 dp1 dp2 dq1 dq3 t : ℂ}
    (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) (hp0 : HasDerivAt p0 dp0 t) (hp1 : HasDerivAt p1 dp1 t)
    (hp2 : HasDerivAt p2 dp2 t) (hq1 : HasDerivAt q1 dq1 t) (hq3 : HasDerivAt q3 dq3 t) :
    HasDerivAt (fun s ↦ gTSigned sgn (p0 s) (p1 s) (p2 s) (q1 s) (q3 s) (w₁ s) (w₂ s) (γ s) (x s))
      (gValSigned sgn (p0 t, p1 t, p2 t, q1 t, q3 t) (dp0, dp1, dp2, dq1, dq3)
        (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t := by
  have hL := (hasDerivAt_Lambda' c.h1 c.h2 c.hg c.hx c.hLam).const_mul sgn
  refine (hasDerivAt_gFormTemplate (hasDerivAt_gFormPrefactorSigned c)
    ((d_add (d_add hp0 (hp1.mul_const Complex.I)) (d_mul hp2 hL)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring))
    ((d_add (hq1.mul_const Complex.I) ((d_mul hq3 hL).const_mul Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)) c.h2
    (((hasDerivAt_besselI_int_one c.hw₂).comp t c.h2).congr_deriv (by ring))).congr_deriv ?_
  simp only [gValSigned, gCoeffs, gLogPhiSigned, gDL']; ring_nf
  have hsLsq' : Lambda (w₁ t) (w₂ t) (γ t) (x t) ^ 2 =
      (γ t ^ 2 - 1) * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) :=
    Lambda_sq (Complex.slitPlane_ne_zero c.hLam)
  rw [show sgn ^ 2 = 1 from hsgn, hsLsq', Complex.I_sq]; ring
private noncomputable def gDW1 (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) :
    (ℂ × ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ × ℂ × ℂ) :=
  let K := kPerpSq w₁ w₂ γ; let L := lambdaVar w₁ w₂ γ x; let u := w₁ - γ * w₂;
  let dK := gDkp' w₁ w₂ γ dw₁ dw₂ dγ; let dL := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx;
  let du := dw₁ - (dγ * w₂ + γ * dw₂);
  ((w₁ * w₂ ^ 2 * L * (γ ^ 2 - 1), x * u * K, x * u * w₁ * w₂, w₂ * L * x * u, w₂ ^ 2 * L),
   (((dw₁ * w₂ ^ 2 + w₁ * (2 * w₂ * dw₂)) * L + w₁ * w₂ ^ 2 * dL) * (γ ^ 2 - 1) +
      w₁ * w₂ ^ 2 * L * (2 * γ * dγ), (dx * u + x * du) * K + x * u * dK,
    ((dx * u + x * du) * w₁ + x * u * dw₁) * w₂ + x * u * w₁ * dw₂,
    ((dw₂ * L + w₂ * dL) * x + w₂ * L * dx) * u + w₂ * L * x * du, 2 * w₂ * dw₂ * L + w₂ ^ 2 * dL))
private lemma hasDerivAt_gFormW1Signed {sgn : ℂ} (hsgn : sgn ^ 2 = 1)
    {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ} (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ gFormW1Signed sgn (w₁ s) (w₂ s) (γ s) (x s))
      (let d := gDW1 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx
       gValSigned sgn d.1 d.2 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  have hK := hasDerivAt_kPerpSq' c.h1 c.h2 c.hg
  have hL := hasDerivAt_lambdaVar' c.h1 c.h2 c.hg c.hx
  have hu := d_sub c.h1 (d_mul c.hg c.h2); have hxu := d_mul c.hx hu
  (hasDerivAt_gForm_core hsgn c
    (d_mul (d_mul (d_mul c.h1 (d_sq c.h2)) hL) ((d_sq c.hg).sub_const 1))
    (d_mul hxu hK) (d_mul (d_mul hxu c.h1) c.h2) (d_mul (d_mul (d_mul c.h2 hL) c.hx) hu)
    (d_mul (d_sq c.h2) hL)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [gFormW1Signed, gTSigned]; ring_nf; rw [Complex.I_sq]; ring)
private noncomputable def gDW2 (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) :
    (ℂ × ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ × ℂ × ℂ) :=
  let K := kPerpSq w₁ w₂ γ; let L := lambdaVar w₁ w₂ γ x; let u := w₁ - γ * w₂;
  let dK := gDkp' w₁ w₂ γ dw₁ dw₂ dγ; let dL := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx;
  let du := dw₁ - (dγ * w₂ + γ * dw₂); let v := γ * w₁ - w₂; let dv := dγ * w₁ + γ * dw₁ - dw₂;
  let pol := w₂ ^ 3 - 3 * γ * w₁ * w₂ ^ 2 + (2 + γ ^ 2) * w₁ ^ 2 * w₂ - γ * w₁ ^ 3;
  let dpol := 3 * w₂ ^ 2 * dw₂ - ((3 * dγ * w₁ + 3 * γ * dw₁) * w₂ ^ 2 + 3 * γ * w₁ * (2 * w₂ *
    dw₂)) + ((2 * γ * dγ * w₁ ^ 2 + (2 + γ ^ 2) * (2 * w₁ * dw₁)) * w₂ + (2 + γ ^ 2) * w₁ ^ 2 *
    dw₂) - (dγ * w₁ ^ 3 + γ * (3 * w₁ ^ 2 * dw₁));
  ((L * pol, -x * v * K, -x * v * w₁ * w₂, -w₁ * L * x * u, -w₁ * w₂ * L), (dL * pol + L * dpol,
    (-dx * v + -x * dv) * K + -x * v * dK, ((-dx * v + -x * dv) * w₁ + -x * v * dw₁) * w₂ +
    -x * v * w₁ * dw₂, ((-dw₁ * L + -w₁ * dL) * x + -w₁ * L * dx) * u + -w₁ * L * x * du,
    (-dw₁ * w₂ + -w₁ * dw₂) * L + -w₁ * w₂ * dL))
private lemma hasDerivAt_gFormW2Signed {sgn : ℂ} (hsgn : sgn ^ 2 = 1)
    {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ} (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ gFormW2Signed sgn (w₁ s) (w₂ s) (γ s) (x s))
      (let d := gDW2 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx
       gValSigned sgn d.1 d.2 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  have hK := hasDerivAt_kPerpSq' c.h1 c.h2 c.hg
  have hL := hasDerivAt_lambdaVar' c.h1 c.h2 c.hg c.hx
  have hu := d_sub c.h1 (d_mul c.hg c.h2); have hnxv := d_mul (d_neg c.hx) (d_sub (d_mul c.hg c.h1)
    c.h2)
  have hpol := d_sub (d_add (d_sub (d_cube c.h2) (d_mul (d_mul (c.hg.const_mul 3) c.h1)
    (d_sq c.h2))) (d_mul (d_mul ((d_sq c.hg).const_add 2) (d_sq c.h1)) c.h2))
    (d_mul c.hg (d_cube c.h1))
  (hasDerivAt_gForm_core hsgn c (d_mul hL hpol) (d_mul hnxv hK) (d_mul (d_mul hnxv c.h1) c.h2)
    (d_mul (d_mul (d_mul (d_neg c.h1) hL) c.hx) hu)
    (d_mul (d_mul (d_neg c.h1) c.h2) hL)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [gFormW2Signed, gTSigned]; ring_nf; rw [Complex.I_sq]; ring)
private noncomputable def gDGamma (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) :
    (ℂ × ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ × ℂ × ℂ) :=
  let K := kPerpSq w₁ w₂ γ; let L := lambdaVar w₁ w₂ γ x; let u := w₁ - γ * w₂;
  let dK := gDkp' w₁ w₂ γ dw₁ dw₂ dγ; let dL := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx;
  let du := dw₁ - (dγ * w₂ + γ * dw₂);
  ((-w₁ ^ 2 * w₂ * L * u, -w₁ * w₂ * x * K, -w₁ ^ 2 * w₂ ^ 2 * x, -w₁ * w₂ ^ 2 * x * L,
    -(w₁ * w₂ * L * u / (γ ^ 2 - 1))),
   (((-(2 * w₁ * dw₁) * w₂ + -(w₁ ^ 2) * dw₂) * L + -(w₁ ^ 2) * w₂ * dL) * u + -(w₁ ^ 2) * w₂ * L *
      du, ((-dw₁ * w₂ + -w₁ * dw₂) * x + -w₁ * w₂ * dx) * K + -w₁ * w₂ * x * dK,
    (-(2 * w₁ * dw₁) * w₂ ^ 2 + -(w₁ ^ 2) * (2 * w₂ * dw₂)) * x + -(w₁ ^ 2) * w₂ ^ 2 * dx,
    ((-dw₁ * w₂ ^ 2 + -w₁ * (2 * w₂ * dw₂)) * x + -w₁ * w₂ ^ 2 * dx) * L + -w₁ * w₂ ^ 2 * x * dL,
    -(((((dw₁ * w₂ + w₁ * dw₂) * L + w₁ * w₂ * dL) * u + w₁ * w₂ * L * du) * (γ ^ 2 - 1) -
      w₁ * w₂ * L * u * (2 * γ * dγ)) / (γ ^ 2 - 1) ^ 2)))
private lemma hasDerivAt_gFormGammaSigned {sgn : ℂ} (hsgn : sgn ^ 2 = 1)
    {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ} (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ gFormGammaSigned sgn (w₁ s) (w₂ s) (γ s) (x s))
      (let d := gDGamma (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx
       gValSigned sgn d.1 d.2 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t := by
  have hg2 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero c.hLam)
  have hK := hasDerivAt_kPerpSq' c.h1 c.h2 c.hg
  have hL := hasDerivAt_lambdaVar' c.h1 c.h2 c.hg c.hx
  have hu := d_sub c.h1 (d_mul c.hg c.h2)
  refine (hasDerivAt_gForm_core hsgn c (d_mul (d_mul (d_mul (d_neg (d_sq c.h1)) c.h2) hL) hu)
    (d_mul (d_mul (d_mul (d_neg c.h1) c.h2) c.hx) hK) (d_mul (d_mul (d_neg (d_sq c.h1))
      (d_sq c.h2)) c.hx) (d_mul (d_mul (d_mul (d_neg c.h1) (d_sq c.h2)) c.hx) hL)
    (d_neg (d_div (d_mul (d_mul (d_mul c.h1 c.h2) hL) hu) ((d_sq c.hg).sub_const 1)
      hg2))).congr_of_eventuallyEq ?_
  filter_upwards [((d_sq c.hg).sub_const 1).continuousAt.tendsto.eventually
    (isOpen_ne.mem_nhds hg2)] with s hs
  have h1g : 1 - γ s ^ 2 ≠ 0 := fun h ↦ hs (by linear_combination -h)
  simp only [gFormGammaSigned, gFormPrefactorSigned, gTSigned]; field_simp [h1g, hs]
  ring_nf; rw [Complex.I_sq]; ring
private noncomputable def gDX (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) :
    (ℂ × ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ × ℂ × ℂ) :=
  let K := kPerpSq w₁ w₂ γ; let L := lambdaVar w₁ w₂ γ x;
  let dK := gDkp' w₁ w₂ γ dw₁ dw₂ dγ; let dL := gDlam' w₁ w₂ γ x dw₁ dw₂ dγ dx;
  ((0, -K ^ 2, -K * w₁ * w₂, -K * w₂ * L, 0),
   (0, -(2 * K * dK), (-dK * w₁ + -K * dw₁) * w₂ + -K * w₁ * dw₂,
     (-dK * w₂ + -K * dw₂) * L + -K * w₂ * dL, 0))
private lemma hasDerivAt_gFormXSigned {sgn : ℂ} (hsgn : sgn ^ 2 = 1)
    {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ} (c : GCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ gFormXSigned sgn (w₁ s) (w₂ s) (γ s) (x s))
      (let d := gDX (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx
       gValSigned sgn d.1 d.2 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t := by
  have hK := hasDerivAt_kPerpSq' c.h1 c.h2 c.hg
  have hL := hasDerivAt_lambdaVar' c.h1 c.h2 c.hg c.hx
  refine (hasDerivAt_gForm_core hsgn c (hasDerivAt_const t 0) (d_neg (d_sq hK))
    (d_mul (d_mul (d_neg hK) c.h1) c.h2) (d_mul (d_mul (d_neg hK) c.h2) hL)
    (hasDerivAt_const t 0)).congr_of_eventuallyEq ?_
  filter_upwards [hK.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds c.hkp),
    hL.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds (Complex.slitPlane_ne_zero c.hlam))]
    with s hsK hsL
  have hp0 := (Complex.cpow_ne_zero_iff (y := (3 / 2 : ℂ))).mpr (Or.inl hsL)
  simp only [gFormXSigned, gFormPrefactorSigned, gTSigned]
  field_simp [hsK, hp0, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Unified **closedness** of the signed family (`sgn^2 = 1`), covering both `dG₁` (`sgn = 1`)
and `dG₃` (`sgn = -1`, `Λ ↦ -Λ`). -/
theorem gFormSigned_closed {sgn w₁ w₂ γ x : ℂ} (hsgn : sgn ^ 2 = 1) (hw₂ : w₂ ≠ 0)
    (hkp : kPerpSq w₁ w₂ γ ≠ 0) (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gFormW2Signed sgn t w₂ γ x) w₁ =
      deriv (fun t ↦ gFormW1Signed sgn w₁ t γ x) w₂ ∧
    deriv (fun t ↦ gFormGammaSigned sgn t w₂ γ x) w₁ =
      deriv (fun t ↦ gFormW1Signed sgn w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gFormXSigned sgn t w₂ γ x) w₁ =
      deriv (fun t ↦ gFormW1Signed sgn w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gFormGammaSigned sgn w₁ t γ x) w₂ =
      deriv (fun t ↦ gFormW2Signed sgn w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gFormXSigned sgn w₁ t γ x) w₂ =
      deriv (fun t ↦ gFormW2Signed sgn w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gFormXSigned sgn w₁ w₂ t x) γ =
      deriv (fun t ↦ gFormGammaSigned sgn w₁ w₂ γ t) x := by
  let c (a : ℂ) {t : ℂ} : HasDerivAt (fun _ : ℂ ↦ a) 0 t := hasDerivAt_const t a
  let hi (t : ℂ) := hasDerivAt_id' t
  have hlam0 := Complex.slitPlane_ne_zero hlam
  have hg2 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hLam)
  refine ⟨
    ((hasDerivAt_gFormW2Signed hsgn ⟨hi w₁, c w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormW1Signed hsgn
        ⟨c w₁, hi w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.symm,
    ((hasDerivAt_gFormGammaSigned hsgn ⟨hi w₁, c w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormW1Signed hsgn
        ⟨c w₁, c w₂, hi γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.symm,
    ((hasDerivAt_gFormXSigned hsgn ⟨hi w₁, c w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormW1Signed hsgn
        ⟨c w₁, c w₂, c γ, hi x, hw₂, hkp, hlam, hLam⟩).deriv.symm,
    ((hasDerivAt_gFormGammaSigned hsgn ⟨c w₁, hi w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormW2Signed hsgn
        ⟨c w₁, c w₂, hi γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.symm,
    ((hasDerivAt_gFormXSigned hsgn ⟨c w₁, hi w₂, c γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormW2Signed hsgn
        ⟨c w₁, c w₂, c γ, hi x, hw₂, hkp, hlam, hLam⟩).deriv.symm,
    ((hasDerivAt_gFormXSigned hsgn ⟨c w₁, c w₂, hi γ, c x, hw₂, hkp, hlam, hLam⟩).deriv.trans
      ?_).trans (hasDerivAt_gFormGammaSigned hsgn
        ⟨c w₁, c w₂, c γ, hi x, hw₂, hkp, hlam, hLam⟩).deriv.symm⟩ <;>
    refine gValSigned_eq_of ?_
  all_goals
    dsimp only [gDW1, gDW2, gDGamma, gDX, gCoeffs, gLog0, gLog1i, gLog1Li, gDlam', gDkp']
    simp only [Prod.mk.injEq]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      (field_simp [hw₂, hkp, hlam0, hg2]; simp only [lambdaVar_def, kPerpSq_def]; ring)

/-- **Integrability / closedness of `dG₁`** (`Canonical_form.tex:508-535`): with `I₁(ŵ₂)` in
`L522` and `L528`, all 6 exterior-derivative curl pairs `∂_a G_b = ∂_b G_a` vanish identically. -/
theorem gForm_closed {w₁ w₂ γ x : ℂ} (hw₂ : w₂ ≠ 0) (hkp : kPerpSq w₁ w₂ γ ≠ 0)
    (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gFormW2 t w₂ γ x) w₁ = deriv (fun t ↦ gFormW1 w₁ t γ x) w₂ ∧
    deriv (fun t ↦ gFormGamma t w₂ γ x) w₁ = deriv (fun t ↦ gFormW1 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gFormX t w₂ γ x) w₁ = deriv (fun t ↦ gFormW1 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gFormGamma w₁ t γ x) w₂ = deriv (fun t ↦ gFormW2 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gFormX w₁ t γ x) w₂ = deriv (fun t ↦ gFormW2 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gFormX w₁ w₂ t x) γ = deriv (fun t ↦ gFormGamma w₁ w₂ γ t) x :=
  gFormSigned_closed (one_pow 2) hw₂ hkp hlam hLam

/-- **Integrability / closedness of `dG₃`** (`Canonical_form.tex:542`, `Λ ↦ -Λ`): all 6
exterior-derivative curl pairs `∂_a (G₃)_b = ∂_b (G₃)_a` vanish identically. -/
theorem gForm3_closed {w₁ w₂ γ x : ℂ} (hw₂ : w₂ ≠ 0) (hkp : kPerpSq w₁ w₂ γ ≠ 0)
    (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gForm3W2 t w₂ γ x) w₁ = deriv (fun t ↦ gForm3W1 w₁ t γ x) w₂ ∧
    deriv (fun t ↦ gForm3Gamma t w₂ γ x) w₁ = deriv (fun t ↦ gForm3W1 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm3X t w₂ γ x) w₁ = deriv (fun t ↦ gForm3W1 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm3Gamma w₁ t γ x) w₂ = deriv (fun t ↦ gForm3W2 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm3X w₁ t γ x) w₂ = deriv (fun t ↦ gForm3W2 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm3X w₁ w₂ t x) γ = deriv (fun t ↦ gForm3Gamma w₁ w₂ γ t) x :=
  gFormSigned_closed (neg_sq 1 |>.trans (one_pow 2)) hw₂ hkp hlam hLam

private lemma sigma_pullback_closed {sgn w₁ w₂ γ x : ℂ} (hsgn : sgn ^ 2 = 1) (hw₁ : w₁ ≠ 0)
    (hkp : kPerpSq w₁ w₂ γ ≠ 0) (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gFormW1Signed sgn w₂ t γ (-x)) w₁ =
      deriv (fun t ↦ gFormW2Signed sgn t w₁ γ (-x)) w₂ ∧
    deriv (fun t ↦ gFormGammaSigned sgn w₂ t γ (-x)) w₁ =
      deriv (fun t ↦ gFormW2Signed sgn w₂ w₁ t (-x)) γ ∧
    deriv (fun t ↦ -gFormXSigned sgn w₂ t γ (-x)) w₁ =
      deriv (fun t ↦ gFormW2Signed sgn w₂ w₁ γ (-t)) x ∧
    deriv (fun t ↦ gFormGammaSigned sgn t w₁ γ (-x)) w₂ =
      deriv (fun t ↦ gFormW1Signed sgn w₂ w₁ t (-x)) γ ∧
    deriv (fun t ↦ -gFormXSigned sgn t w₁ γ (-x)) w₂ =
      deriv (fun t ↦ gFormW1Signed sgn w₂ w₁ γ (-t)) x ∧
    deriv (fun t ↦ -gFormXSigned sgn w₂ w₁ t (-x)) γ =
      deriv (fun t ↦ gFormGammaSigned sgn w₂ w₁ γ (-t)) x := by
  have hkp' : kPerpSq w₂ w₁ γ ≠ 0 := by rwa [kPerpSq_symm']
  have hlam' : lambdaVar w₂ w₁ γ (-x) ∈ Complex.slitPlane := by
    rwa [lambdaVar_neg_x, lambdaVar_symm']
  have hLam' : (γ ^ 2 - 1) * lambdaVar w₂ w₁ γ (-x) ∈ Complex.slitPlane := by
    rwa [lambdaVar_neg_x, lambdaVar_symm']
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := gFormSigned_closed hsgn hw₁ hkp' hlam' hLam'
  let c (a : ℂ) {t : ℂ} : HasDerivAt (fun _ : ℂ ↦ a) 0 t := hasDerivAt_const t a
  let hi (t : ℂ) := hasDerivAt_id' t
  let dNeg {f : ℂ → ℂ} {df a : ℂ} (h : HasDerivAt f df a) :
      deriv (fun t ↦ -f t) a = -deriv f a := by rw [h.deriv, (d_neg h).deriv]
  let dCompNeg {f : ℂ → ℂ} {df a : ℂ} (h : HasDerivAt f df (-a)) :
      deriv (fun t ↦ f (-t)) a = -deriv f (-a) := by
    have hc : HasDerivAt (fun t ↦ f (-t)) (-df) a :=
      ((h.comp a (hasDerivAt_id' a).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    rw [hc.deriv, h.deriv]
  have dXw2 := dNeg
    (hasDerivAt_gFormXSigned hsgn ⟨c w₂, hi w₁, c γ, c (-x), hw₁, hkp', hlam', hLam'⟩)
  have dW2x := dCompNeg
    (hasDerivAt_gFormW2Signed hsgn ⟨c w₂, c w₁, c γ, hi (-x), hw₁, hkp', hlam', hLam'⟩)
  have dXw1 := dNeg
    (hasDerivAt_gFormXSigned hsgn ⟨hi w₂, c w₁, c γ, c (-x), hw₁, hkp', hlam', hLam'⟩)
  have dW1x := dCompNeg
    (hasDerivAt_gFormW1Signed hsgn ⟨c w₂, c w₁, c γ, hi (-x), hw₁, hkp', hlam', hLam'⟩)
  have dXg := dNeg
    (hasDerivAt_gFormXSigned hsgn ⟨c w₂, c w₁, hi γ, c (-x), hw₁, hkp', hlam', hLam'⟩)
  have dGx := dCompNeg
    (hasDerivAt_gFormGammaSigned hsgn ⟨c w₂, c w₁, c γ, hi (-x), hw₁, hkp', hlam', hLam'⟩)
  exact ⟨h12.symm, h23, by rw [dXw2, dW2x, h24], h13, by rw [dXw1, dW1x, h14],
    by rw [dXg, dGx, h34]⟩

/-- **Integrability / closedness of `dG₂ = σ*(dG₁)`** (`Canonical_form.tex:541`): all 6
exterior-derivative curl pairs vanish identically when `ŵ₁ ≠ 0`. -/
theorem gForm2_closed {w₁ w₂ γ x : ℂ} (hw₁ : w₁ ≠ 0) (hkp : kPerpSq w₁ w₂ γ ≠ 0)
    (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gForm2W2 t w₂ γ x) w₁ = deriv (fun t ↦ gForm2W1 w₁ t γ x) w₂ ∧
    deriv (fun t ↦ gForm2Gamma t w₂ γ x) w₁ = deriv (fun t ↦ gForm2W1 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm2X t w₂ γ x) w₁ = deriv (fun t ↦ gForm2W1 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm2Gamma w₁ t γ x) w₂ = deriv (fun t ↦ gForm2W2 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm2X w₁ t γ x) w₂ = deriv (fun t ↦ gForm2W2 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm2X w₁ w₂ t x) γ = deriv (fun t ↦ gForm2Gamma w₁ w₂ γ t) x := by
  have h := sigma_pullback_closed (one_pow 2) hw₁ hkp hlam hLam
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Integrability / closedness of `dG₄ = σ*(dG₃)`** (`Canonical_form.tex:543`): all 6
exterior-derivative curl pairs vanish identically when `ŵ₁ ≠ 0`. -/
theorem gForm4_closed {w₁ w₂ γ x : ℂ} (hw₁ : w₁ ≠ 0) (hkp : kPerpSq w₁ w₂ γ ≠ 0)
    (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ gForm4W2 t w₂ γ x) w₁ = deriv (fun t ↦ gForm4W1 w₁ t γ x) w₂ ∧
    deriv (fun t ↦ gForm4Gamma t w₂ γ x) w₁ = deriv (fun t ↦ gForm4W1 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm4X t w₂ γ x) w₁ = deriv (fun t ↦ gForm4W1 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm4Gamma w₁ t γ x) w₂ = deriv (fun t ↦ gForm4W2 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ gForm4X w₁ t γ x) w₂ = deriv (fun t ↦ gForm4W2 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ gForm4X w₁ w₂ t x) γ = deriv (fun t ↦ gForm4Gamma w₁ w₂ γ t) x := by
  have h := sigma_pullback_closed (neg_sq 1 |>.trans (one_pow 2)) hw₁ hkp hlam hLam
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Joint non-vacuity** of the Block 3 and `dG₁`–`dG₄` regularity locus at `(2, 1, 2, 2)` and
`(1, 1, 2, 2)`. -/
theorem block3_and_gForm_nonvacuous :
    ((2 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ kPerpSq 2 1 2 ≠ 0 ∧ lambdaVar 2 1 2 2 ∈ Complex.slitPlane ∧
      ((2 : ℂ) ^ 2 - 1) * lambdaVar 2 1 2 2 ∈ Complex.slitPlane) ∧
    ((1 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ kPerpSq 1 1 2 ≠ 0 ∧ lambdaVar 1 1 2 2 ∈ Complex.slitPlane ∧
      ((2 : ℂ) ^ 2 - 1) * lambdaVar 1 1 2 2 ∈ Complex.slitPlane) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩⟩ <;>
    first | (simp [kPerpSq_def]; norm_num) |
      (refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
       simp [lambdaVar_def, kPerpSq_def]; norm_num)

private lemma besselI_one_one_ne_two : Complex.besselI 1 2 ≠ Complex.besselI 1 1 := by
  have hmono : StrictMonoOn (Real.besselI ((1 : ℤ) : ℝ)) (Icc (1 : ℝ) 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 2)
      (Real.contDiff_besselI_int 1).continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [Real.deriv_besselI_int_eq_add_div 1 x]; norm_num
    linarith [@Real.besselI_pos 0 x (by norm_num) (by linarith [hx.1]),
      @Real.besselI_pos 2 x (by norm_num) (by linarith [hx.1])]
  intro h; have hre := congrArg Complex.re h
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
    Complex.besselI_ofReal_re 1 2, Complex.besselI_ofReal_re 1 1] at hre
  exact (show Real.besselI 1 1 < Real.besselI 1 2 by
    simpa using hmono (by simp) (by simp) (by norm_num)).ne' hre

private lemma errF1_deriv_ne_zero :
    let F₁ : ℂ → ℂ := fun t ↦ gFormPrefactor 2 1 2 t *
      (1 * lambdaVar 2 1 2 t * (Complex.I * t * (2 - 2 * 1) + Complex.I * 1 * Lambda 2 1 2 t))
    HasDerivAt F₁ (Complex.exp (-zMinus 2 1 2 2) * (-(4 + Lambda 2 1 2 2) / 6)) 2 ∧
      Complex.exp (-zMinus 2 1 2 2) * (-(4 + Lambda 2 1 2 2) / 6) *
        (Complex.besselI 1 2 - Complex.besselI 1 1) ≠ 0 := by
  intro F₁; have hloc := block3_and_gForm_nonvacuous.1
  have hc : ∀ a : ℂ, HasDerivAt (fun _ : ℂ ↦ a) 0 2 := fun a ↦ hasDerivAt_const 2 a
  have hF := d_mul (hasDerivAt_gFormPrefactorSigned (sgn := 1) ⟨hc 2, hc 1, hc 2, hasDerivAt_id' 2,
    hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, hloc.2.2.2.2⟩) (d_mul (hasDerivAt_lambdaVar' (hc 2) (hc 1)
    (hc 2) (hasDerivAt_id' 2)) (d_add (hc 0) ((hasDerivAt_Lambda' (hc 2) (hc 1) (hc 2)
    (hasDerivAt_id' 2) hloc.2.2.2.2).const_mul Complex.I)))
  have hd : HasDerivAt F₁ (Complex.exp (-zMinus 2 1 2 2) * (-(4 + Lambda 2 1 2 2) / 6)) 2 := by
    refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [F₁, gFormPrefactor, gFormPrefactorSigned, zMinusSigned, one_mul]
      ring)).congr_deriv ?_
    have hL2 : Lambda 2 1 2 2 ^ 2 = 3 := by
      rw [Lambda_sq (Complex.slitPlane_ne_zero hloc.2.2.2.2)]
      simp [lambdaVar_def, kPerpSq_def]; norm_num
    simp only [gFormPrefactorSigned, gLogPhiSigned, gLog0, gLog1i, gLog1Li, gDL', gDlam', gDkp',
      zMinus_def, zMinusSigned, Complex.one_cpow,
      show kPerpSq 2 1 2 = -3 by simp [kPerpSq_def]; norm_num,
      show lambdaVar 2 1 2 2 = 1 by simp [lambdaVar_def, kPerpSq_def]; norm_num]
    ring_nf; simp only [hL2, Complex.I_sq]; ring
  have hfac0 : (-(4 + Lambda 2 1 2 2) / 6 : ℂ) ≠ 0 := by
    rw [show Lambda 2 1 2 2 = (Real.sqrt 3 : ℂ) by
      simp only [Lambda_def, lambdaVar_def, kPerpSq_def]
      rw [show ((2 : ℂ) ^ 2 - 1) * ((2 : ℂ) ^ 2 + ((2 : ℂ) ^ 2 + 1 ^ 2 - 2 * 2 * 2 * 1)) =
          ((3 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]]
    intro h; have hre := congrArg Complex.re h; simp at hre
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  exact ⟨hd, mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hfac0)
    (sub_ne_zero.mpr besselI_one_one_ne_two)⟩

private lemma erratum_ne_of_diff {P G : ℂ → ℂ} {dG dX c : ℂ} (hc : c ≠ 0)
    (hDiff : HasDerivAt (fun t ↦ P t - G t) c 2) (hG : HasDerivAt G dG 2) (hCl : dX = deriv G 2) :
    deriv P 2 ≠ dX := by
  have hP : HasDerivAt P (c + dG) 2 :=
    (hDiff.add hG).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; ring)
  intro heq; rw [hP.deriv, hCl, hG.deriv] at heq; exact hc (by linear_combination heq)

/-- Case-1 erratum (`Canonical_form.tex:522`): keeping printed `I₁(ŵ₁)` in `G_{ŵ₁}` breaks
closedness `∂_x G_{ŵ₁} = ∂_{ŵ₁} G_x` at `(ŵ₁, ŵ₂, γ, x) = (2, 1, 2, 2)`. -/
theorem gFormW1_L522_erratum_counterexample :
    deriv (fun t ↦ gFormW1Printed 2 1 2 t) 2 ≠ deriv (fun t ↦ gFormX t 1 2 2) 2 := by
  have hloc := block3_and_gForm_nonvacuous.1; obtain ⟨hdF, hne⟩ := errF1_deriv_ne_zero
  have hc : ∀ a : ℂ, HasDerivAt (fun _ : ℂ ↦ a) 0 2 := fun a ↦ hasDerivAt_const 2 a
  exact erratum_ne_of_diff hne ((hdF.mul_const (Complex.besselI 1 2 - Complex.besselI 1 1))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [gFormW1Printed, gFormW1Signed, gFormPrefactor, gFormPrefactorSigned, one_mul]
      ring))
    (hasDerivAt_gFormW1Signed (sgn := 1) (one_pow 2) ⟨hc 2, hc 1, hc 2, hasDerivAt_id' 2,
      hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, hloc.2.2.2.2⟩)
    (gForm_closed hloc.2.1 hloc.2.2.1 hloc.2.2.2.1 hloc.2.2.2.2).2.2.1

/-- Case-1 erratum (`Canonical_form.tex:528`): keeping printed `I₁(ŵ₁)` in `G_{ŵ₂}` breaks
closedness `∂_x G_{ŵ₂} = ∂_{ŵ₂} G_x` at `(ŵ₁, ŵ₂, γ, x) = (2, 1, 2, 2)`. -/
theorem gFormW2_L528_erratum_counterexample :
    deriv (fun t ↦ gFormW2Printed 2 1 2 t) 2 ≠ deriv (fun t ↦ gFormX 2 t 2 2) 1 := by
  have hloc := block3_and_gForm_nonvacuous.1; obtain ⟨hdF, hne⟩ := errF1_deriv_ne_zero
  have hc : ∀ a : ℂ, HasDerivAt (fun _ : ℂ ↦ a) 0 2 := fun a ↦ hasDerivAt_const 2 a
  exact erratum_ne_of_diff (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hne)
    ((((hdF.const_mul (-2)).mul_const (Complex.besselI 1 2 - Complex.besselI 1 1))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [gFormW2Printed, gFormW2Signed, gFormPrefactor, gFormPrefactorSigned, one_mul]
        ring)).congr_deriv (by ring))
    (hasDerivAt_gFormW2Signed (sgn := 1) (one_pow 2) ⟨hc 2, hc 1, hc 2, hasDerivAt_id' 2,
      hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, hloc.2.2.2.2⟩)
    (gForm_closed hloc.2.1 hloc.2.2.1 hloc.2.2.2.1 hloc.2.2.2.2).2.2.2.2.1

/-- Ambiguity note (`Canonical_form.tex:541, 544`): interpreting
`(∂_a G₁)|_{x ↦ -x, ŵ₁ ↔ ŵ₂}` literally without transforming the differential index/sign
(`σ*(dG₁)`) violates closedness `∂_{ŵ₁} G₂_x = ∂_x G₂_{ŵ₁}` at `(2, 2, 2, 3)`. -/
theorem gForm2_literal_sub_not_closed :
    deriv (fun t ↦ gFormX 2 t 2 (-3)) 2 ≠ deriv (fun s ↦ gFormW1 2 2 2 (-s)) 3 := by
  have hloc : (2 : ℂ) ≠ 0 ∧ kPerpSq 2 2 2 ≠ 0 ∧ lambdaVar 2 2 2 (-3) ∈ Complex.slitPlane ∧
      ((2 : ℂ) ^ 2 - 1) * lambdaVar 2 2 2 (-3) ∈ Complex.slitPlane := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp [kPerpSq_def]; norm_num
    · refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simp [lambdaVar_def, kPerpSq_def]; norm_num
    · refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simp [lambdaVar_def, kPerpSq_def]; norm_num
  have hc : ∀ a t : ℂ, HasDerivAt (fun _ : ℂ ↦ a) 0 t := fun a t ↦ hasDerivAt_const t a
  have hX := hasDerivAt_gFormXSigned (sgn := 1) (one_pow 2)
    ⟨hc 2 2, hasDerivAt_id' 2, hc 2 2, hc (-3) 2, hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2⟩
  have hW : HasDerivAt (fun s ↦ gFormW1Signed 1 2 2 2 (-s))
      ((let d := gDW1 2 2 2 (-3) 0 0 0 1
        gValSigned 1 d.1 d.2 2 2 2 (-3) 0 0 0 1) * (-1 : ℂ)) 3 :=
    ((hasDerivAt_gFormW1Signed (sgn := 1) (one_pow 2) ⟨hc 2 (-3), hc 2 (-3), hc 2 (-3),
      hasDerivAt_id' (-3), hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2⟩).comp 3
      (hasDerivAt_id' (3 : ℂ)).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hLam_val : Lambda 2 2 2 (-3) = (Real.sqrt 3 : ℂ) := by
    simp only [Lambda_def, lambdaVar_def, kPerpSq_def]
    rw [show ((2 : ℂ) ^ 2 - 1) * ((-3 : ℂ) ^ 2 + (2 ^ 2 + 2 ^ 2 - 2 * 2 * 2 * 2)) =
        ((3 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]
  have hdiff : deriv (fun t ↦ gFormX 2 t 2 (-3)) 2 - deriv (fun s ↦ gFormW1 2 2 2 (-s)) 3 =
      Complex.exp (-zMinus 2 2 2 (-3)) *
        ((-26 * Lambda 2 2 2 (-3) + 39 * Complex.I) * Complex.besselI 0 2) := by
    rw [show (fun t ↦ gFormX 2 t 2 (-3)) = (fun t ↦ gFormXSigned 1 2 t 2 (-3)) from rfl,
      show (fun s ↦ gFormW1 2 2 2 (-s)) = (fun s ↦ gFormW1Signed 1 2 2 2 (-s)) from rfl,
      hX.deriv, hW.deriv]
    simp only [gValSigned, gDX, gDW1, gCoeffs, gFormPrefactorSigned, zMinusSigned, zMinus_def,
      gLog0, gLog1i, gLog1Li, gDlam', gDkp', Complex.one_cpow,
      show kPerpSq 2 2 2 = -8 by simp [kPerpSq_def]; norm_num,
      show lambdaVar 2 2 2 (-3) = 1 by simp [lambdaVar_def, kPerpSq_def]; norm_num]
    ring
  intro heq
  rw [heq, sub_self] at hdiff
  have hfac0 : (-26 * Lambda 2 2 2 (-3) + 39 * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [hLam_val] at him; simp at him
  have hI0 : Complex.besselI 0 2 ≠ 0 := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.besselI_ofReal_re 0 2, Complex.ofReal_re] at hre
    exact (Real.besselI_zero_left_pos 2).ne' hre
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hfac0 hI0) hdiff.symm

end ClosedOneForms

end

end Papers.arxiv_2510_26874
