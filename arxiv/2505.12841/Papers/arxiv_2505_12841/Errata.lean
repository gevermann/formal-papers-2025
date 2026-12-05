module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, Iskander A. Taimanov, "The
   Ozawa solution to the Davey--Stewartson II equations and surface theory", arXiv:2505.12841
   (v1), https://arxiv.org/abs/2505.12841v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2505_12841.DiracWeierstrass
public import Papers.arxiv_2505_12841.OzawaPotential
public import Papers.arxiv_2505_12841.OzawaSurface
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Source Statement Discrepancies and Repairs (`arXiv:2505.12841v1`)

This module records formal counterexamples and sharp repairs for two typographical/normalization
discrepancies in `main.tex` (`arXiv:2505.12841v1`):

1. **Equation `\label{ozawa}` (`main.tex:359-362`)**: the displayed exponential phase reads
   `\exp(-i(z^2 + \bar{z}^2)/8)` (omitting `t` in the denominator, whereas Section 2
   `main.tex:423` writes `\exp(-i(z^2 + \bar{z}^2)/(8t))`). Without `t` in the denominator,
   the potential does not satisfy the Section 2 Dirac equation `\mathcal{D}_{\widetilde{U}}
   \widetilde{\Psi} = 0` for the Section 2 transformed spinor `\widetilde{\Psi}` at `t = 2, z = 1`.
2. **Equation `\label{dsii}` (`main.tex:259`) vs. Section 2 phase (`main.tex:419-424`)**: under
   the paper's Wirtinger convention `\partial = \frac{1}{2}(\partial_x - i\partial_y)`
   (`main.tex:284-285`), the pseudo-conformal transformation `\widetilde{U}_\alpha(z, t) =
   t^{-1} \exp(i\alpha(z^2 + \bar{z}^2)/t) U_0(z/t)` solves Equation `\label{dsii}` iff
   `\alpha = 1/4` (`\exp(i(z^2 + \bar{z}^2)/(4t))`), whereas `\alpha = -1/8`
   (`\exp(-i(z^2 + \bar{z}^2)/(8t))`) fails `\label{dsii}` at `(t, z) = (1, 0)`.

## Main declarations

* `Papers.arxiv_2505_12841.ozawaPotentialLiteralEq14`: literal formula printed in Equation
  `\label{ozawa}` (`main.tex:361`) without `t` in the exponent denominator.
* `Papers.arxiv_2505_12841.ozawaPotentialLiteralEq14_not_isDiracSol`: counterexample showing
  `ozawaPotentialLiteralEq14 2` fails the Dirac equation `\mathcal{D}_{\widetilde{U}}
  \widetilde{\Psi} = 0` with the Section 2 spinor `ozawaPsiMat 2`.
* `Papers.arxiv_2505_12841.ozawaPotential_erratum1_repair`: sharp repair using `8t` in the
  denominator (`ozawaPotential`).
* `Papers.arxiv_2505_12841.ozawaPotential_not_isDSIISolution`: counterexample showing
  `(ozawaPotential, ozawaCompanionV)` (`\alpha = -1/8`) fails Equation `\label{dsii}` at
  `(t, z) = (1, 0)`.
* `Papers.arxiv_2505_12841.ozawaPotential_dsii_repair`: sharp repair (`\alpha = 1/4`,
  `ozawaPotentialDSII`) solving Equation `\label{dsii}` for all `t \neq 0` and `z \in \mathbb{C}`.
-/

public section

open Complex ComplexConjugate TauCeti

namespace Papers.arxiv_2505_12841

/-! ### Discrepancy 1: Missing `t` in the exponent denominator of Equation `\label{ozawa}` -/

/-- Literal formula printed in Equation `\label{ozawa}` (`main.tex:361`), in which the exponent
denominator is written `8` rather than `8t`. -/
noncomputable def ozawaPotentialLiteralEq14 (t : ℝ) (z : ℂ) : ℂ :=
  (1 / (t : ℂ)) * Complex.exp (-I * (z ^ 2 + conj z ^ 2) / 8) *
    (1 / (1 + ((‖z‖ ^ 2 / t ^ 2 : ℝ) : ℂ)))

private lemma cexp_neg_I_div_four_ne_div_eight :
    Complex.exp (-I / 4) ≠ Complex.exp (-I / 8) := by
  intro h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp only [div_ofNat_im, neg_im, I_im, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re,
    re_ofNat, im_ofNat, intCast_re, intCast_im] at him
  have hpi : (n : ℝ) * Real.pi = -1 / 16 := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases lt_or_ge n 0 with hn_neg | hn_nonneg
  · have hnZ : n ≤ -1 := Int.le_sub_one_of_lt hn_neg
    have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast hnZ
    have hmul : (n : ℝ) * Real.pi ≤ (-1 : ℝ) * 3 := by nlinarith
    linarith
  · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nonneg
    have hmul : (0 : ℝ) ≤ (n : ℝ) * Real.pi := mul_nonneg hnR Real.pi_pos.le
    linarith

/-- **Counterexample for Equation `\label{ozawa}` (`main.tex:361`)**: at `t = 2 \neq 0`, the literal
formula `ozawaPotentialLiteralEq14 2` with denominator `8` (instead of `8t`) fails the Dirac
equation `\mathcal{D}_{\widetilde{U}} \widetilde{\Psi} = 0` for the Section 2 transformed spinor
`ozawaPsiMat 2` (`main.tex:451-457`). -/
theorem ozawaPotentialLiteralEq14_not_isDiracSol :
    ¬ IsDiracSol (ozawaPotentialLiteralEq14 2)
      (fun z ↦ ozawaPsiMat 2 z 0 0) (fun z ↦ ozawaPsiMat 2 z 1 0) := by
  intro hbad
  have hgood := (ozawaPsiMat_isDiracSol (by norm_num : (2 : ℝ) ≠ 0)).1
  rw [isDiracSol_iff] at hbad hgood
  have hb1 := (hbad 1).1
  have hg1 := (hgood 1).1
  have hstat : (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) = stationaryPotential :=
    funext fun z ↦ (stationaryPotential_apply z).symm
  have hU_eq : pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) 2 1 =
      ozawaPotential 2 1 := by
    rw [hstat, ozawaPotential_apply]
  rw [hU_eq] at hg1
  have hdiff :
      (ozawaPotentialLiteralEq14 2 1 - ozawaPotential 2 1) * ozawaPsiMat 2 1 0 0 = 0 := by
    linear_combination hb1 - hg1
  have hpsi_ne : ozawaPsiMat 2 1 0 0 ≠ 0 := by
    rw [ozawaPsiMat_zero_zero]
    simp only [ofReal_ofNat, map_one, mul_one, norm_one, one_pow]
    push_cast
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hpot_eq : ozawaPotentialLiteralEq14 2 1 = ozawaPotential 2 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpsi_ne)
  rw [ozawaPotentialLiteralEq14, ozawaPotential_eq_div_sq] at hpot_eq
  simp only [ofReal_ofNat, one_pow, map_one, norm_one] at hpot_eq
  push_cast at hpot_eq
  have hexp1 : -I * (1 + 1) / (8 : ℂ) = -I / 4 := by ring
  have hexp2 : -I * (1 + 1) / (8 * (2 : ℂ)) = -I / 8 := by ring
  rw [hexp1, hexp2] at hpot_eq
  have h1 : (1 / (2 : ℂ)) * Complex.exp (-I / 4) * (1 / (1 + 1 / 2 ^ 2)) =
      ((2 / 5 : ℂ)) * Complex.exp (-I / 4) := by ring
  have h2 : (1 / (2 : ℂ)) * Complex.exp (-I / 8) * (1 / (1 + 1 / 2 ^ 2)) =
      ((2 / 5 : ℂ)) * Complex.exp (-I / 8) := by ring
  rw [h1, h2] at hpot_eq
  exact cexp_neg_I_div_four_ne_div_eight (mul_left_cancel₀ (by norm_num) hpot_eq)

/-- **Sharp repair for Equation `\label{ozawa}`**: restoring `t` in the denominator (`8t`, as in
Section 2 `main.tex:423`) makes `ozawaPotential t` satisfy the Dirac equation with `ozawaPsiMat t`
for every `t \neq 0`. -/
theorem ozawaPotential_erratum1_repair {t : ℝ} (ht : t ≠ 0) :
    IsDiracSol (ozawaPotential t)
      (fun z ↦ ozawaPsiMat t z 0 0) (fun z ↦ ozawaPsiMat t z 1 0) := by
  have h := (ozawaPsiMat_isDiracSol ht).1
  have hstat : (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) = stationaryPotential :=
    funext fun z ↦ (stationaryPotential_apply z).symm
  have hU : pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) t =
      ozawaPotential t := by
    ext z
    rw [hstat, ozawaPotential_apply]
  rwa [hU] at h

/-! ### Discrepancy 2: Phase factor `-i(z^2 + \bar{z}^2)/(8t)` vs `i(z^2 + \bar{z}^2)/(4t)` -/

private lemma ozawaPotential_at_zero (s : ℝ) :
    ozawaPotential s 0 = (s : ℂ)⁻¹ := by
  rw [ozawaPotential_eq_div_sq]
  simp

private lemma deriv_ozawaPotential_at_zero_one :
    deriv (fun s : ℝ ↦ ozawaPotential s 0) 1 = -1 := by
  have heq : (fun s : ℝ ↦ ozawaPotential s 0) = fun s : ℝ ↦ (s : ℂ)⁻¹ :=
    funext ozawaPotential_at_zero
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ)⁻¹) (-1 : ℂ) (1 : ℝ) := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp
    convert hd1.inv (by norm_num : ((1 : ℝ) : ℂ) ≠ 0) using 1
    norm_num
  rw [hd.deriv]

private lemma ozawaPotential_one_eq_mul_exp (w : ℂ) :
    ozawaPotential 1 w =
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) * stationaryPotential w := by
  rw [ozawaPotential_apply, pseudoConformalPotential_eq_phase, pseudoConformalPotentialPhase_apply]
  simp only [ofReal_one, div_one, one_mul]

private lemma planarWirtingerDeriv_mul_exp_neg_eighth {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (z : ℂ) :
    planarWirtingerDeriv
        (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) * f w) z =
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2)) *
        ((-I * z / 4) * f z + planarWirtingerDeriv f z) := by
  have heq : (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) * f w) =
      fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2) *
        (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2) * f w) := by
    ext w
    have hexp : Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) =
        Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2) *
          Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hE1_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) := by
    fun_prop
  have hE2_eq : (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) =
      fun w : ℂ ↦ conj (Complex.exp (-I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) := by
    ext w; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, conj_I, map_pow, Complex.conj_ofReal]; ring
  have hE2_diff :
      Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) := by
    rw [hE2_eq]; exact Complex.conjCLE.differentiable.comp (by fun_prop)
  have hE2_dz : planarWirtingerDeriv
      (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) z = 0 := by
    rw [hE2_eq, planarWirtingerDeriv_conj_fun,
      planarWirtingerDerivBar_of_differentiableAt (by fun_prop), map_zero]
  have hE1_dz : planarWirtingerDeriv
      (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) z =
        (-I * z / 4) * Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) := by
    rw [planarWirtingerDeriv_cexp_mul_sq]
    push_cast
    ring
  rw [heq, planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2))
      (g := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2) * f w)
      (hE2_diff z) ((hE1_diff.mul hf) z),
    hE2_dz, zero_mul, add_zero,
    planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2))
      (g := f) (hE1_diff z) (hf z), hE1_dz]
  have hexp : Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) *
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) =
        Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) *
        (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) * planarWirtingerDeriv f z +
          (-I * z / 4) * Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) * f z)
      = (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) *
          Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2)) *
          ((-I * z / 4) * f z + planarWirtingerDeriv f z) := by ring
    _ = _ := by rw [hexp]

private lemma planarWirtingerDerivBar_mul_exp_neg_eighth {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (z : ℂ) :
    planarWirtingerDerivBar
        (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) * f w) z =
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2)) *
        ((-I * conj z / 4) * f z + planarWirtingerDerivBar f z) := by
  have heq : (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) * f w) =
      fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2) *
        (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2) * f w) := by
    ext w
    have hexp : Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) =
        Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2) *
          Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hE1_diff : Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) := by
    fun_prop
  have hE2_eq : (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) =
      fun w : ℂ ↦ conj (Complex.exp (-I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) := by
    ext w; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, conj_I, map_pow, Complex.conj_ofReal]; ring
  have hE2_diff :
      Differentiable ℝ (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) := by
    rw [hE2_eq]; exact Complex.conjCLE.differentiable.comp (by fun_prop)
  have hE1_dbar : planarWirtingerDerivBar
      (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2)) z = 0 :=
    planarWirtingerDerivBar_of_differentiableAt (by fun_prop)
  have hE2_dbar : planarWirtingerDerivBar
      (fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2)) z =
        (-I * conj z / 4) * Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) := by
    rw [planarWirtingerDerivBar_cexp_mul_conj_sq]
    push_cast
    ring
  rw [heq, planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * w ^ 2))
      (g := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2) * f w)
      (hE1_diff z) ((hE2_diff.mul hf) z),
    hE1_dbar, zero_mul, add_zero,
    planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj w ^ 2))
      (g := f) (hE2_diff z) (hf z), hE2_dbar]
  have hexp : Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) *
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) =
        Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (z ^ 2 + conj z ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) *
        (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) * planarWirtingerDerivBar f z +
          (-I * conj z / 4) * Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2) * f z)
      = (Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * z ^ 2) *
          Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * conj z ^ 2)) *
          ((-I * conj z / 4) * f z + planarWirtingerDerivBar f z) := by ring
    _ = _ := by rw [hexp]

private lemma stationaryPotential_diff : Differentiable ℝ stationaryPotential :=
  stationaryPotential_contDiff.differentiable (by simp)

private lemma planarWirtingerDeriv_stat (z : ℂ) :
    planarWirtingerDeriv stationaryPotential z = -conj z / (1 + z * conj z) ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := conjCLE.differentiableAt
  have hD : DifferentiableAt ℝ (fun w : ℂ ↦ 1 + w * conj w) z :=
    (differentiableAt_const 1).add (h1.mul h2)
  have hDne : 1 + z * conj z ≠ 0 := by
    have : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hdD : planarWirtingerDeriv (fun w : ℂ ↦ 1 + w * conj w) z = conj z := by
    rw [planarWirtingerDeriv_add (f₁ := fun _ : ℂ ↦ (1 : ℂ)) (f₂ := fun w : ℂ ↦ w * conj w)
        (differentiableAt_const 1) (h1.mul h2),
      planarWirtingerDeriv_const,
      planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
        (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
      planarWirtingerDeriv_id, planarWirtingerDeriv_conj]
    ring
  have hprod : planarWirtingerDeriv (fun w ↦ stationaryPotential w * (1 + w * conj w)) z = 0 := by
    have hev : (fun w ↦ stationaryPotential w * (1 + w * conj w)) =ᶠ[nhds z]
        fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [hD.continuousAt.eventually_ne hDne] with w hw
      rw [stationaryPotential_eq_div_one_add_mul_conj, one_div_mul_cancel hw]
    rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_const]
  rw [planarWirtingerDeriv_mul (stationaryPotential_diff z) hD, hdD] at hprod
  rw [eq_div_iff (pow_ne_zero 2 hDne)]
  calc planarWirtingerDeriv stationaryPotential z * (1 + z * conj z) ^ 2
      = (planarWirtingerDeriv stationaryPotential z * (1 + z * conj z)) * (1 + z * conj z) := by
          ring
    _ = (-(stationaryPotential z * conj z)) * (1 + z * conj z) := by
          rw [eq_neg_of_add_eq_zero_right hprod]
    _ = -conj z * (stationaryPotential z * (1 + z * conj z)) := by ring
    _ = -conj z := by
          rw [stationaryPotential_eq_div_one_add_mul_conj, one_div_mul_cancel hDne, mul_one]

private lemma planarWirtingerDerivBar_stat (z : ℂ) :
    planarWirtingerDerivBar stationaryPotential z = -z / (1 + z * conj z) ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := conjCLE.differentiableAt
  have hD : DifferentiableAt ℝ (fun w : ℂ ↦ 1 + w * conj w) z :=
    (differentiableAt_const 1).add (h1.mul h2)
  have hDne : 1 + z * conj z ≠ 0 := by
    have : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hbD : planarWirtingerDerivBar (fun w : ℂ ↦ 1 + w * conj w) z = z := by
    rw [planarWirtingerDerivBar_add (f₁ := fun _ : ℂ ↦ (1 : ℂ)) (f₂ := fun w : ℂ ↦ w * conj w)
        (differentiableAt_const 1) (h1.mul h2),
      planarWirtingerDerivBar_const,
      planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
        (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
      planarWirtingerDerivBar_id, planarWirtingerDerivBar_conj]
    ring
  have hprod :
      planarWirtingerDerivBar (fun w ↦ stationaryPotential w * (1 + w * conj w)) z = 0 := by
    have hev : (fun w ↦ stationaryPotential w * (1 + w * conj w)) =ᶠ[nhds z]
        fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [hD.continuousAt.eventually_ne hDne] with w hw
      rw [stationaryPotential_eq_div_one_add_mul_conj, one_div_mul_cancel hw]
    rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_const]
  rw [planarWirtingerDerivBar_mul (stationaryPotential_diff z) hD, hbD] at hprod
  rw [eq_div_iff (pow_ne_zero 2 hDne)]
  calc planarWirtingerDerivBar stationaryPotential z * (1 + z * conj z) ^ 2
      = (planarWirtingerDerivBar stationaryPotential z * (1 + z * conj z)) * (1 + z * conj z) := by
          ring
    _ = (-(stationaryPotential z * z)) * (1 + z * conj z) := by
          rw [eq_neg_of_add_eq_zero_right hprod]
    _ = -z * (stationaryPotential z * (1 + z * conj z)) := by ring
    _ = -z := by
          rw [stationaryPotential_eq_div_one_add_mul_conj, one_div_mul_cancel hDne, mul_one]

private lemma planarWirtingerDeriv2_ozawaPotential_one_zero :
    planarWirtingerDeriv (fun w ↦ planarWirtingerDeriv (ozawaPotential 1) w) 0 = -I / 4 := by
  have hD_diff : Differentiable ℝ (fun u : ℂ ↦ 1 + u * conj u) :=
    (differentiable_const (𝕜 := ℝ) (1 : ℂ)).add
      ((differentiable_id (𝕜 := ℝ)).mul conjCLE.differentiable)
  have hDne : ∀ u : ℂ, (1 + u * conj u) ^ 2 ≠ 0 := by
    intro u
    apply pow_ne_zero 2
    have : 1 + u * conj u = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hdstat_diff : Differentiable ℝ (fun u : ℂ ↦ planarWirtingerDeriv stationaryPotential u) := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDeriv stationaryPotential u) =
        fun u : ℂ ↦ -conj u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDeriv_stat, div_eq_mul_inv]
    rw [heq2]
    exact conjCLE.differentiable.neg.mul ((hD_diff.pow 2).inv hDne)
  have hlin_diff : Differentiable ℝ (fun w : ℂ ↦ -I * w / 4) :=
    ((differentiable_id.const_mul (-I)).div_const 4).restrictScalars ℝ
  have hinner_diff : Differentiable ℝ (fun w : ℂ ↦
      (-I * w / 4) * stationaryPotential w + planarWirtingerDeriv stationaryPotential w) :=
    (hlin_diff.mul stationaryPotential_diff).add hdstat_diff
  have heq : (fun w ↦ planarWirtingerDeriv (ozawaPotential 1) w) = fun w : ℂ ↦
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) *
        ((-I * w / 4) * stationaryPotential w + planarWirtingerDeriv stationaryPotential w) := by
    ext w
    rw [funext ozawaPotential_one_eq_mul_exp,
      planarWirtingerDeriv_mul_exp_neg_eighth stationaryPotential_diff]
  have hlin_dz : planarWirtingerDeriv (fun w : ℂ ↦ -I * w / 4) 0 = -I / 4 := by
    have ha : (fun w : ℂ ↦ -I * w / 4) = fun w ↦ (-I / 4) * w := by ext w; ring
    rw [ha, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_id, mul_one]
  have hd2_zero :
      planarWirtingerDeriv (fun u ↦ planarWirtingerDeriv stationaryPotential u) 0 = 0 := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDeriv stationaryPotential u) =
        fun u : ℂ ↦ -conj u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDeriv_stat, div_eq_mul_inv]
    have h1 : DifferentiableAt ℝ (fun u : ℂ ↦ -conj u) 0 := conjCLE.differentiable.neg 0
    have h2 : DifferentiableAt ℝ (fun u : ℂ ↦ ((1 + u * conj u) ^ 2)⁻¹) 0 :=
      ((hD_diff.pow 2).inv hDne) 0
    have hneg : (fun u : ℂ ↦ -conj u) = fun u ↦ (-1 : ℂ) * conj u := by ext u; ring
    rw [heq2, planarWirtingerDeriv_mul h1 h2, hneg, planarWirtingerDeriv_const_mul,
      planarWirtingerDeriv_conj]
    simp
  rw [heq, planarWirtingerDeriv_mul_exp_neg_eighth hinner_diff 0,
    planarWirtingerDeriv_add
      (f₁ := fun w : ℂ ↦ (-I * w / 4) * stationaryPotential w)
      (f₂ := fun w : ℂ ↦ planarWirtingerDeriv stationaryPotential w)
      ((hlin_diff.mul stationaryPotential_diff) 0) (hdstat_diff 0),
    planarWirtingerDeriv_mul
      (f := fun w : ℂ ↦ -I * w / 4) (g := stationaryPotential)
      (hlin_diff 0) (stationaryPotential_diff 0),
    hlin_dz, hd2_zero, planarWirtingerDeriv_stat, stationaryPotential_apply]
  simp

private lemma planarWirtingerDerivBar2_ozawaPotential_one_zero :
    planarWirtingerDerivBar (fun w ↦ planarWirtingerDerivBar (ozawaPotential 1) w) 0 = -I / 4 := by
  have hD_diff : Differentiable ℝ (fun u : ℂ ↦ 1 + u * conj u) :=
    (differentiable_const (𝕜 := ℝ) (1 : ℂ)).add
      ((differentiable_id (𝕜 := ℝ)).mul conjCLE.differentiable)
  have hDne : ∀ u : ℂ, (1 + u * conj u) ^ 2 ≠ 0 := by
    intro u
    apply pow_ne_zero 2
    have : 1 + u * conj u = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hdbarstat_diff : Differentiable ℝ
      (fun u : ℂ ↦ planarWirtingerDerivBar stationaryPotential u) := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDerivBar stationaryPotential u) =
        fun u : ℂ ↦ -u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDerivBar_stat, div_eq_mul_inv]
    rw [heq2]
    exact (differentiable_id (𝕜 := ℝ)).neg.mul ((hD_diff.pow 2).inv hDne)
  have hconj_lin_diff : Differentiable ℝ (fun w : ℂ ↦ -I * conj w / 4) := by
    have ha : (fun w : ℂ ↦ -I * conj w / 4) = fun w ↦ (-I / 4) * conj w := by ext w; ring
    rw [ha]
    exact conjCLE.differentiable.const_mul (𝕜 := ℝ) (-I / 4)
  have hinner_diff : Differentiable ℝ (fun w : ℂ ↦
      (-I * conj w / 4) * stationaryPotential w + planarWirtingerDerivBar stationaryPotential w) :=
    (hconj_lin_diff.mul stationaryPotential_diff).add hdbarstat_diff
  have heq : (fun w ↦ planarWirtingerDerivBar (ozawaPotential 1) w) = fun w : ℂ ↦
      Complex.exp (I * ((-1 / 8 : ℝ) : ℂ) * (w ^ 2 + conj w ^ 2)) *
        ((-I * conj w / 4) * stationaryPotential w +
          planarWirtingerDerivBar stationaryPotential w) := by
    ext w
    rw [funext ozawaPotential_one_eq_mul_exp,
      planarWirtingerDerivBar_mul_exp_neg_eighth stationaryPotential_diff]
  have hconj_lin_dbar : planarWirtingerDerivBar (fun w : ℂ ↦ -I * conj w / 4) 0 = -I / 4 := by
    have ha : (fun w : ℂ ↦ -I * conj w / 4) = fun w ↦ (-I / 4) * conj w := by ext w; ring
    rw [ha, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_conj, mul_one]
  have hdb2_zero :
      planarWirtingerDerivBar (fun u ↦ planarWirtingerDerivBar stationaryPotential u) 0 = 0 := by
    have heq2 : (fun u : ℂ ↦ planarWirtingerDerivBar stationaryPotential u) =
        fun u : ℂ ↦ -u * ((1 + u * conj u) ^ 2)⁻¹ := by
      ext u
      rw [planarWirtingerDerivBar_stat, div_eq_mul_inv]
    have h1 : DifferentiableAt ℝ (fun u : ℂ ↦ -u) 0 := (differentiable_id (𝕜 := ℝ)).neg 0
    have h2 : DifferentiableAt ℝ (fun u : ℂ ↦ ((1 + u * conj u) ^ 2)⁻¹) 0 :=
      ((hD_diff.pow 2).inv hDne) 0
    have hneg : (fun u : ℂ ↦ -u) = fun u ↦ (-1 : ℂ) * u := by ext u; ring
    rw [heq2, planarWirtingerDerivBar_mul h1 h2, hneg, planarWirtingerDerivBar_const_mul,
      planarWirtingerDerivBar_id]
    simp
  rw [heq, planarWirtingerDerivBar_mul_exp_neg_eighth hinner_diff 0,
    planarWirtingerDerivBar_add
      (f₁ := fun w : ℂ ↦ (-I * conj w / 4) * stationaryPotential w)
      (f₂ := fun w : ℂ ↦ planarWirtingerDerivBar stationaryPotential w)
      ((hconj_lin_diff.mul stationaryPotential_diff) 0) (hdbarstat_diff 0),
    planarWirtingerDerivBar_mul
      (f := fun w : ℂ ↦ -I * conj w / 4) (g := stationaryPotential)
      (hconj_lin_diff 0) (stationaryPotential_diff 0),
    hconj_lin_dbar, hdb2_zero, planarWirtingerDerivBar_stat, stationaryPotential_apply]
  simp

/-- **Counterexample for Equation `\label{dsii}` (`main.tex:259`) with Section 2 phase
`\alpha = -1/8` (`main.tex:419-424`)**: paired with the unique decaying companion field
`ozawaCompanionV`, the potential `ozawaPotential` (`\exp(-i(z^2 + \bar{z}^2)/(8t))`) fails the
Davey--Stewartson II time-evolution equation at `(t, z) = (1, 0)`. -/
theorem ozawaPotential_not_isDSIISolution :
    ¬ IsDSIISolution ozawaPotential ozawaCompanionV 1 0 := by
  intro hsol
  rw [isDSIISolution_iff] at hsol
  have heq := hsol.1
  rw [deriv_ozawaPotential_at_zero_one, planarWirtingerDeriv2_ozawaPotential_one_zero,
    planarWirtingerDerivBar2_ozawaPotential_one_zero] at heq
  have hV0 : ozawaCompanionV 1 0 = 0 := by
    rw [ozawaCompanionV_apply, stationaryCompanionV_apply]
    simp
  rw [hV0] at heq
  simp only [map_zero, add_zero, zero_mul] at heq
  have hcontra : (-1 : ℂ) = 1 / 2 := by
    calc (-1 : ℂ) = I * (-I / 4 + -I / 4) := heq
      _ = -(I * I) / 2 := by ring
      _ = 1 / 2 := by rw [I_mul_I]; norm_num
  norm_num at hcontra

/-- **Sharp repair for Equation `\label{dsii}`**: replacing the phase exponent
`-i(z^2 + \bar{z}^2)/(8t)` by `i(z^2 + \bar{z}^2)/(4t)` (`\alpha = 1/4`, `ozawaPotentialDSII`)
yields an exact global solution of Equation `\label{dsii}` for every `t \neq 0` and `z \in
\mathbb{C}`. -/
theorem ozawaPotential_dsii_repair {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    IsDSIISolution ozawaPotentialDSII ozawaCompanionV t z :=
  ozawaPotentialDSII_isDSIISolution ht z

end Papers.arxiv_2505_12841
