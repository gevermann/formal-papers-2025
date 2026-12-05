module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.Preliminaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surface Nematic Uniformity and Intrinsic Distortion Components

This module formalizes Section 3.1 (`\label{sec:uniform}`, lines 408–445) of Pedrini and Virga,
*Surface Nematic Uniformity* (`arXiv:2505.06037v1`):

1. **Nematic frame and intrinsic distortion components**: covariant gradient `∇_c n = n_perp ⊗ c`,
   bend vector `b = n × curl_s n`, signed bend component `b_perp = b · n_perp`, splay
   `S = div_s n`, `c = -b_perp • n + S • n_perp`, zero covariant twist `n · curl_c n = 0`, and
   extrinsic ambient twist `n · curl_s n = d₁ · n_perp`.
2. **Surface uniformity**: `IsUniformNematicFieldWith` and `IsUniformNematicField` on `U`,
   with equivalences between constant connector components, constant bend and splay distortions,
   and `∇_c n = n_perp ⊗ (-b_perp n + S n_perp)`.

## Main declarations

* `Papers.arxiv_2505_06037.bendVec`, `Papers.arxiv_2505_06037.bendPerp`,
  `Papers.arxiv_2505_06037.splay`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.covVecSurfaceGrad_e₁`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.c_eq_neg_bendPerp_smul_add_splay_smul`.
* `Papers.arxiv_2505_06037.IsUniformNematicFieldWith`,
  `Papers.arxiv_2505_06037.IsUniformNematicField`,
  `Papers.arxiv_2505_06037.isUniformNematicFieldWith_iff_covVecSurfaceGrad`,
  `Papers.arxiv_2505_06037.isUniformNematicFieldWith_iff_bendPerp_splay`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:uniform}` (lines 408–445):
  - `\label{eq:gliding_laws_n}`, `\label{eq:connector_identity_n}`: `HasGlidingLaws`,
    `HasGlidingLaws.c_eq`, `HasGlidingLaws.d₁_eq`, `HasGlidingLaws.d₂_eq`.
  - `\label{eq:covariant_gradient_n}`: `HasGlidingLaws.covVecSurfaceGrad_e₁`.
  - `\label{eq:c_1_c_2}`, `\label{eq:c_2}`: `bendVec`, `bendPerp`, `splay`,
    `HasGlidingLaws.neg_bendPerp_eq_dotProduct_curls_normal`,
    `HasGlidingLaws.neg_bendPerp_eq_dotProduct_curlc_normal`, `HasGlidingLaws.splay_eq_divc`,
    `HasGlidingLaws.dotProduct_e₁_curlc_eq_zero`, `HasGlidingLaws.dotProduct_e₁_curls_eq`.
  - Uniformity (lines 442–445): `IsUniformNematicFieldWith`, `IsUniformNematicField`,
    `isUniformNematicFieldWith_iff_covVecSurfaceGrad`,
    `isUniformNematicFieldWith_iff_bendPerp_splay`.

## Formalization notes

None in Section 3.1.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### 1. Nematic frame, covariant gradient, splay/bend distortion, and surface uniformity -/

section NematicDistortionAndUniformity

/-- From the gliding laws of an oriented frame `(e₁, e₂, ν)` at `x`, `c = (∇_s e₁(x))ᵀ e₂(x)`. -/
theorem HasGlidingLaws.c_eq {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    c = (dirVecSurfaceGrad (νField x) e₁ x)ᵀ *ᵥ e₂ x := by
  rw [hg.grad_e₁, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, hf.unit_e₂.dotProduct_self,
    hf.orth_ν_e₂, one_smul, zero_smul, add_zero]

/-- From the gliding laws of an oriented frame `(e₁, e₂, ν)` at `x`, `d₁ = (∇_s e₁(x))ᵀ ν(x)`. -/
theorem HasGlidingLaws.d₁_eq {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    d₁ = (dirVecSurfaceGrad (νField x) e₁ x)ᵀ *ᵥ νField x := by
  rw [hg.grad_e₁, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, dotProduct_comm (e₂ x), hf.orth_ν_e₂,
    hf.unit_ν.dotProduct_self, zero_smul, one_smul, zero_add]

/-- From the gliding laws of an oriented frame `(e₁, e₂, ν)` at `x`, `d₂ = (∇_s e₂(x))ᵀ ν(x)`. -/
theorem HasGlidingLaws.d₂_eq {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    d₂ = (dirVecSurfaceGrad (νField x) e₂ x)ᵀ *ᵥ νField x := by
  rw [hg.grad_e₂, transpose_add, transpose_neg, transpose_vecMulVec, transpose_vecMulVec,
    add_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    dotProduct_comm (e₁ x), hf.orth_ν_e₁, hf.unit_ν.dotProduct_self, zero_smul, neg_zero,
    one_smul, zero_add]

/-- Gliding connectors `(c, d₁, d₂)` of an oriented surface frame at `x` are unique. -/
theorem HasGlidingLaws.eq_connectors {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ c' d₁' d₂' x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) (hg' : HasGlidingLaws e₁ e₂ νField c' d₁' d₂' x) :
    c = c' ∧ d₁ = d₁' ∧ d₂ = d₂' :=
  ⟨(hg.c_eq hf).trans (hg'.c_eq hf).symm, (hg.d₁_eq hf).trans (hg'.d₁_eq hf).symm,
    (hg.d₂_eq hf).trans (hg'.d₂_eq hf).symm⟩

/-- Covariant gradient representation (Eq. 29): `∇_c e₁(x) = e₂(x) ⊗ c`. -/
theorem HasGlidingLaws.covVecSurfaceGrad_e₁ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    covVecSurfaceGrad (νField x) e₁ x = Matrix.vecMulVec (e₂ x) c := by
  rw [covVecSurfaceGrad_def, hg.grad_e₁, Matrix.mul_add, Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec, tangentProj_mulVec_eq_self hf.tang_e₂,
    tangentProj_mulVec_self hf.unit_ν, zero_vecMulVec, add_zero]

/-- Covariant gradient representation of the conormal field: `∇_c e₂(x) = -e₁(x) ⊗ c`. -/
theorem HasGlidingLaws.covVecSurfaceGrad_e₂ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x) :
    covVecSurfaceGrad (νField x) e₂ x = -Matrix.vecMulVec (e₁ x) c := by
  rw [covVecSurfaceGrad_def, hg.grad_e₂, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec, tangentProj_mulVec_eq_self hf.tang_e₁,
    tangentProj_mulVec_self hf.unit_ν, zero_vecMulVec, add_zero]

/-- The surface bend vector `b(x) = n(x) × curl_s n(x)` (Section 3, line 440). -/
@[expose] def bendVec (νField n : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct (n x) (curls (νField x) n x)

/-- The intrinsic signed bend component `b_perp(x) = (n(x) × curl_s n(x)) · n_perp(x)`
(Eq. 30a). -/
@[expose] def bendPerp (νField n n_perp : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (bendVec νField n x) (n_perp x)

/-- The surface splay `S(x) = div_s n(x)` (Eq. 30b). -/
@[expose] def splay (νField n : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  divs (νField x) n x

/-- Explicit expansion of `curl_c n`: `curl_c n(x) = (c · n(x)) • ν(x)`. -/
theorem HasGlidingLaws.curlc_e₁ {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    curlc (νField x) n x = dotProduct c (n x) • νField x := by
  rw [curlc_def, hg.covVecSurfaceGrad_e₁ hf, axialVec_vecMulVec]
  conv_lhs => rw [hf.tangential_expansion hg.tang_c]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    smul_zero, add_zero, hf.cross_e₁_e₂]

private lemma axialVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (A + B) = axialVec A + axialVec B := by
  ext i; fin_cases i <;> simp [axialVec_def] <;> ring

/-- Explicit expansion of `curl_s n` in an oriented surface frame. -/
theorem HasGlidingLaws.curls_e₁ {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    curls (νField x) n x =
      dotProduct d₁ (n_perp x) • n x - dotProduct d₁ (n x) • n_perp x +
        dotProduct c (n x) • νField x := by
  have h1 : crossProduct c (n_perp x) = dotProduct c (n x) • νField x := by
    conv_lhs => rw [hf.tangential_expansion hg.tang_c]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
      smul_zero, add_zero, hf.cross_e₁_e₂]
  have h2 : crossProduct d₁ (νField x) =
      dotProduct d₁ (n_perp x) • n x - dotProduct d₁ (n x) • n_perp x := by
    have hnxv : crossProduct (n x) (νField x) = -n_perp x := by
      rw [← cross_anticomm (νField x) (n x), hf.cross_ν_e₁]
    conv_lhs => rw [hf.tangential_expansion hg.tang_d₁]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hnxv,
      hf.cross_e₂_ν, smul_neg]
    module
  rw [curls_def, hg.grad_e₁, axialVec_add, axialVec_vecMulVec, axialVec_vecMulVec, h1, h2]
  module

/-- Intrinsic bend relation (Eq. 30a): `-b_perp(x) = c · n(x)`. -/
theorem HasGlidingLaws.neg_bendPerp_eq_dotProduct_c {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    -bendPerp νField n n_perp x = dotProduct c (n x) := by
  have hnxv : crossProduct (n x) (νField x) = -n_perp x := by
    rw [← cross_anticomm (νField x) (n x), hf.cross_ν_e₁]
  dsimp only [bendPerp, bendVec]
  rw [hg.curls_e₁ hf]
  simp only [map_add, map_sub, map_smul, cross_self, smul_zero, zero_sub, hf.cross_e₁_e₂, hnxv,
    smul_neg, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul, hf.orth_ν_e₂,
    hf.unit_e₂.dotProduct_self]
  ring

/-- Bend–curl relation (Eq. 30a): `-b_perp(x) = curl_s n(x) · ν(x)`. -/
theorem HasGlidingLaws.neg_bendPerp_eq_dotProduct_curls_normal
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    -bendPerp νField n n_perp x = dotProduct (curls (νField x) n x) (νField x) := by
  rw [hg.neg_bendPerp_eq_dotProduct_c hf, hg.curls_e₁ hf]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    show dotProduct (n x) (νField x) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₁,
    show dotProduct (n_perp x) (νField x) = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₂,
    hf.unit_ν.dotProduct_self]
  ring

/-- Covariant bend–curl relation (Eq. 30a): `-b_perp(x) = curl_c n(x) · ν(x)`. -/
theorem HasGlidingLaws.neg_bendPerp_eq_dotProduct_curlc_normal
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    -bendPerp νField n n_perp x = dotProduct (curlc (νField x) n x) (νField x) := by
  rw [hg.neg_bendPerp_eq_dotProduct_c hf, hg.curlc_e₁ hf, smul_dotProduct, smul_eq_mul,
    hf.unit_ν.dotProduct_self, mul_one]

/-- Intrinsic splay relation (Eq. 30b): `S(x) = c · n_perp(x)`. -/
theorem HasGlidingLaws.splay_eq_dotProduct_c {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    splay νField n x = dotProduct c (n_perp x) := by
  dsimp only [splay]
  rw [divs_def, vecSurfaceDiv_def, hg.grad_e₁, Matrix.trace_add, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm (n_perp x) c, hg.tang_d₁, add_zero]

/-- Splay–divergence equality (Eq. 30b): `S(x) = div_c n(x)`. -/
theorem HasGlidingLaws.splay_eq_divc {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    splay νField n x = divc (νField x) n x := by
  rw [hg.splay_eq_dotProduct_c, divc_def, hg.covVecSurfaceGrad_e₁ hf,
    Matrix.trace_vecMulVec, dotProduct_comm]

/-- Expansion of the spin connector in terms of bend and splay (Eq. 30 / Eq. A1):
`c = -b_perp(x) • n(x) + S(x) • n_perp(x)`. -/
theorem HasGlidingLaws.c_eq_neg_bendPerp_smul_add_splay_smul
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    c = (-bendPerp νField n n_perp x) • n x + splay νField n x • n_perp x := by
  rw [hg.neg_bendPerp_eq_dotProduct_c hf, hg.splay_eq_dotProduct_c]
  exact hf.tangential_expansion hg.tang_c

/-- Vanishing covariant twist: `T = n(x) · curl_c n(x) = 0` (Section 3, line 440). -/
theorem HasGlidingLaws.dotProduct_e₁_curlc_eq_zero
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    dotProduct (n x) (curlc (νField x) n x) = 0 := by
  rw [hg.curlc_e₁ hf, dotProduct_smul, smul_eq_mul, dotProduct_comm (n x), hf.orth_ν_e₁, mul_zero]

/-- Extrinsic ambient surface twist: `n(x) · curl_s n(x) = d₁ · n_perp(x)`
(Section 3, line 440). -/
theorem HasGlidingLaws.dotProduct_e₁_curls_eq {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x) :
    dotProduct (n x) (curls (νField x) n x) = dotProduct d₁ (n_perp x) := by
  rw [hg.curls_e₁ hf]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hf.unit_e₁.dotProduct_self, hf.orth_e₁_e₂, dotProduct_comm (n x) (νField x), hf.orth_ν_e₁]
  ring

/-- When `∇_s ν(x)` is symmetric, `n(x) · curl_s n(x) = d₁ · n_perp(x) = d₂ · n(x)`. -/
theorem HasGlidingLaws.dotProduct_e₁_curls_eq_d₂ {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    dotProduct (n x) (curls (νField x) n x) = dotProduct d₂ (n x) := by
  rw [hg.dotProduct_e₁_curls_eq hf, hg.connector_symmetry hf hsymm]

/-- A tangential unit vector field `n` on `U` is *uniform with distortion constants
`(b_perp, S)`* when at every `x ∈ U`, `(n x, n_perp x, νField x)` is a differentiable oriented
surface frame satisfying the gliding laws with constant spin connector components
`c = (-b_perp) • n x + S • n_perp x`. -/
@[expose] def IsUniformNematicFieldWith (n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : Set (Fin 3 → ℝ)) (b_perp S : ℝ) : Prop :=
  ∀ x ∈ U, IsOrientedSurfaceFrame (n x) (n_perp x) (νField x) ∧
    DifferentiableAt ℝ n x ∧ DifferentiableAt ℝ n_perp x ∧ DifferentiableAt ℝ νField x ∧
    ∃ c d₁ d₂, HasGlidingLaws n n_perp νField c d₁ d₂ x ∧
      c = (-b_perp) • n x + S • n_perp x

/-- A tangential unit vector field `n` on `U` is *uniform* when there exist constants
`(b_perp, S)` for which `IsUniformNematicFieldWith n n_perp νField U b_perp S` holds
(Section 3, line 442). -/
@[expose] def IsUniformNematicField (n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : Set (Fin 3 → ℝ)) : Prop :=
  ∃ b_perp S : ℝ, IsUniformNematicFieldWith n n_perp νField U b_perp S

/-- Uniqueness of the distortion constants `(b_perp, S)` of a uniform nematic field on a nonempty
domain `U`. -/
theorem IsUniformNematicFieldWith.unique_constants
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {U : Set (Fin 3 → ℝ)}
    {b₁ S₁ b₂ S₂ : ℝ} (hne : U.Nonempty)
    (h₁ : IsUniformNematicFieldWith n n_perp νField U b₁ S₁)
    (h₂ : IsUniformNematicFieldWith n n_perp νField U b₂ S₂) :
    b₁ = b₂ ∧ S₁ = S₂ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hf, _, _, _, c₁, d₁, d₂, hg₁, hc₁⟩ := h₁ x hx
  obtain ⟨_, _, _, _, c₂, d₁', d₂', hg₂, hc₂⟩ := h₂ x hx
  obtain ⟨rfl, -, -⟩ := hg₁.eq_connectors hf hg₂
  have hdiff := hc₁.symm.trans hc₂
  have hdot1 := congrArg (dotProduct · (n x)) hdiff
  have hdot2 := congrArg (dotProduct · (n_perp x)) hdiff
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
    hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁] at hdot1 hdot2
  exact ⟨by linarith, by linarith⟩

/-- Connector-component characterization of `IsUniformNematicFieldWith`. -/
theorem isUniformNematicFieldWith_iff_dotProduct
    {n n_perp νField c d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {U : Set (Fin 3 → ℝ)}
    (hf : ∀ x ∈ U, IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : ∀ x ∈ U, HasGlidingLaws n n_perp νField (c x) (d₁ x) (d₂ x) x) (b_perp S : ℝ) :
    IsUniformNematicFieldWith n n_perp νField U b_perp S ↔
      ∀ x ∈ U, dotProduct (c x) (n x) = -b_perp ∧ dotProduct (c x) (n_perp x) = S := by
  constructor
  · intro h x hx
    obtain ⟨_, _, _, _, c', d₁', d₂', hg', hc'⟩ := h x hx
    obtain ⟨hc_eq, -, -⟩ := (hg x hx).eq_connectors (hf x hx) hg'
    rw [hc_eq, hc']
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, (hf x hx).unit_e₁.dotProduct_self,
      (hf x hx).unit_e₂.dotProduct_self, (hf x hx).orth_e₁_e₂, (hf x hx).orth_e₂_e₁]
    exact ⟨by ring, by ring⟩
  · intro h x hx
    refine ⟨hf x hx, (hg x hx).diff_e₁, (hg x hx).diff_e₂, (hg x hx).diff_ν,
      c x, d₁ x, d₂ x, hg x hx, ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    calc c x = dotProduct (c x) (n x) • n x + dotProduct (c x) (n_perp x) • n_perp x :=
            (hf x hx).tangential_expansion (hg x hx).tang_c
      _ = (-b_perp) • n x + S • n_perp x := by rw [h1, h2]

/-- Bend–splay characterization of `IsUniformNematicFieldWith` (Eqs. 30a–30b). -/
theorem isUniformNematicFieldWith_iff_bendPerp_splay
    {n n_perp νField c d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {U : Set (Fin 3 → ℝ)}
    (hf : ∀ x ∈ U, IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : ∀ x ∈ U, HasGlidingLaws n n_perp νField (c x) (d₁ x) (d₂ x) x) (b_perp S : ℝ) :
    IsUniformNematicFieldWith n n_perp νField U b_perp S ↔
      ∀ x ∈ U, bendPerp νField n n_perp x = b_perp ∧ splay νField n x = S := by
  rw [isUniformNematicFieldWith_iff_dotProduct hf hg b_perp S]
  refine forall₂_congr fun x hx ↦ ?_
  rw [← (hg x hx).neg_bendPerp_eq_dotProduct_c (hf x hx), ← (hg x hx).splay_eq_dotProduct_c]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Covariant-gradient characterization of `IsUniformNematicFieldWith` (Eq. 29 & line 443). -/
theorem isUniformNematicFieldWith_iff_covVecSurfaceGrad
    {n n_perp νField c d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {U : Set (Fin 3 → ℝ)}
    (hf : ∀ x ∈ U, IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : ∀ x ∈ U, HasGlidingLaws n n_perp νField (c x) (d₁ x) (d₂ x) x) (b_perp S : ℝ) :
    IsUniformNematicFieldWith n n_perp νField U b_perp S ↔
      ∀ x ∈ U, covVecSurfaceGrad (νField x) n x =
        Matrix.vecMulVec (n_perp x) ((-b_perp) • n x + S • n_perp x) := by
  constructor
  · intro h x hx
    obtain ⟨_, _, _, _, c', d₁', d₂', hg', hc'⟩ := h x hx
    rw [hg'.covVecSurfaceGrad_e₁ (hf x hx), hc']
  · intro h x hx
    refine ⟨hf x hx, (hg x hx).diff_e₁, (hg x hx).diff_e₂, (hg x hx).diff_ν,
      c x, d₁ x, d₂ x, hg x hx, ?_⟩
    have hcov := (hg x hx).covVecSurfaceGrad_e₁ (hf x hx)
    rw [h x hx] at hcov
    have hmul := congrArg (·ᵀ *ᵥ n_perp x) hcov
    simp only [transpose_vecMulVec, vecMulVec_mulVec_real, (hf x hx).unit_e₂.dotProduct_self,
      one_smul] at hmul
    exact hmul.symm

/-- Covariant-gradient characterization of `IsUniformNematicField` (Section 3, line 443). -/
theorem isUniformNematicField_iff_covVecSurfaceGrad
    {n n_perp νField c d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {U : Set (Fin 3 → ℝ)}
    (hf : ∀ x ∈ U, IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : ∀ x ∈ U, HasGlidingLaws n n_perp νField (c x) (d₁ x) (d₂ x) x) :
    IsUniformNematicField n n_perp νField U ↔
      ∃ b_perp S : ℝ, ∀ x ∈ U, covVecSurfaceGrad (νField x) n x =
        Matrix.vecMulVec (n_perp x) ((-b_perp) • n x + S • n_perp x) := by
  simp only [IsUniformNematicField, isUniformNematicFieldWith_iff_covVecSurfaceGrad hf hg]

end NematicDistortionAndUniformity

end Papers.arxiv_2505_06037
