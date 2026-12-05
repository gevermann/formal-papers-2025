module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import Mathlib.Analysis.Complex.Schwarz
public import «Papers».arxiv_2511_01648.«TetrablockRealization»

/-!
# Section 5: Schur Realization and Nevanlinna–Pick Reduction for $\Gamma_{E(3;3;1,1,1)}$

This module formalizes Theorems 5.1 and 5.2 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`, Section 5, lines 1298–1420), together with exact counterexamples and sharp
repairs for the three discrepancies in the source statements:

1. **Theorem 5.1 (`gamma33_schur_realization`, `gamma33_psi3_defect_identity`)**:
   For $x \in \mathcal{O}(\mathbb{D}, \Gamma_{E(3;3;1,1,1)})$ and every $z_2 \in \mathbb{D}$, there
   exists a unique (on $\mathbb{D}$) $F^{(z_2)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$
   realizing `gamma33Pencil (x ·) z₂` with per-$z_2$ boundary-modulus balance
   $\|F_{01}^{(z_2),*}\| = \|F_{10}^{(z_2),*}\|$ a.e. on $\mathbb{T}$, $F_{10}^{(z_2)} \equiv 0$
   or outer, and $F_{10}^{(z_2)}(0) \ge 0$, satisfying the exact two-point defect formula for
   $\Psi^{(3)}(x(\lambda), z_1, z_2)$ whenever $1 - F_{11}^{(z_2)}(\lambda) z_1 \neq 0$ and
   $1 - F_{11}^{(w_2)}(\mu) w_1 \neq 0$ (automatic for $z_1, w_1 \in \mathbb{D}$).
   *Counterexample (`counterexample_thm51_sup_uniqueness`)*: replacing per-$z_2$ equality by
   $\sup_{|z_2|<1} |F_{01}^{(z_2),*}| = \sup_{|z_2|<1} |F_{10}^{(z_2),*}|$ destroys uniqueness.
2. **Theorem 5.2 (`gamma33_nevanlinnaPick_forward`, `gamma33_nevanlinnaPick_slice_iff`,
   `gamma33_nevanlinnaPick_coherent_iff`)**:
   `(1) → (2)` holds unconditionally (`gamma33_nevanlinnaPick_forward`), whereas the unguarded
   converse `(2) → (1)` fails (`counterexample_thm52_reverse_unguarded`) because per-$z_2$
   interpolation gives only a $z_2$-dependent family of tetrablock maps. Both the per-$z_2$
   tetrablock equivalence (`gamma33_nevanlinnaPick_slice_iff`) and the coherent holomorphic
   equivalence (`gamma33_nevanlinnaPick_coherent_iff`) are proved sharply.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. The Section 5 Rational Functions $\Psi^{(3)}$ and Pick Slices for
$\Gamma_{E(3;3;1,1,1)}$ -/

/-- The Section 5 rational function $\Psi^{(3)}(x, z_1, z_2) =
\frac{x_0 - x_2 z_2 - x_4 z_1 + x_6 z_1 z_2}{1 - x_1 z_2 - x_3 z_1 + x_5 z_1 z_2}$
associated with $x \in \mathbb{C}^7$ (Theorem 5.1, `Rich_Structure-2.tex` line 1307). -/
def gamma33Psi3 (x : Fin 7 → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  (x 0 - x 2 * z₂ - x 4 * z₁ + x 6 * z₁ * z₂) /
    (1 - x 1 * z₂ - x 3 * z₁ + x 5 * z₁ * z₂)

theorem gamma33Psi3_def (x : Fin 7 → ℂ) (z₁ z₂ : ℂ) :
    gamma33Psi3 x z₁ z₂ =
      (x 0 - x 2 * z₂ - x 4 * z₁ + x 6 * z₁ * z₂) /
        (1 - x 1 * z₂ - x 3 * z₁ + x 5 * z₁ * z₂) := rfl

/-- The Section 5 Theorem 5.2 tetrablock interpolation slice at $z_2 \in \mathbb{D}$:
$x^{(z_2)} = \left(\frac{x_3 - z_2 x_5}{1 - z_2 x_1},\ \frac{x_0 - z_2 x_2}{1 - z_2 x_1},\
\frac{x_4 - z_2 x_6}{1 - z_2 x_1}\right)$ (`Rich_Structure-2.tex` line 1388). -/
def gamma33PickSlice (x : Fin 7 → ℂ) (z₂ : ℂ) : Fin 3 → ℂ :=
  ![(x 3 - z₂ * x 5) / (1 - z₂ * x 1),
    (x 0 - z₂ * x 2) / (1 - z₂ * x 1),
    (x 4 - z₂ * x 6) / (1 - z₂ * x 1)]

theorem gamma33PickSlice_def (x : Fin 7 → ℂ) (z₂ : ℂ) :
    gamma33PickSlice x z₂ =
      ![(x 3 - z₂ * x 5) / (1 - z₂ * x 1),
        (x 0 - z₂ * x 2) / (1 - z₂ * x 1),
        (x 4 - z₂ * x 6) / (1 - z₂ * x 1)] := rfl

/-- `gamma33PickSlice x z₂` swaps the first two coordinates of `gamma33Pencil x z₂`. -/
theorem gamma33PickSlice_eq_swap (x : Fin 7 → ℂ) (z₂ : ℂ) :
    gamma33PickSlice x z₂ =
      ![gamma33Pencil x z₂ 1, gamma33Pencil x z₂ 0, gamma33Pencil x z₂ 2] := by
  ext i
  fin_cases i <;> simp [gamma33PickSlice, gamma33Pencil, mul_comm z₂ (x 1)]

private lemma tetrablock_swap_mem_iff {y : Fin 3 → ℂ} :
    ![y 1, y 0, y 2] ∈ closedTetrablock ↔ y ∈ closedTetrablock := by
  simp only [mem_closedTetrablock_iff_psd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [mul_comm (y 1) (y 0)]
  constructor
  · rintro ⟨hd1, hd0, hD⟩
    exact ⟨hd0, hd1, by linarith⟩
  · rintro ⟨hd0, hd1, hD⟩
    exact ⟨hd1, hd0, by linarith⟩

private lemma differentiableOn_gamma33Pencil {x : ℂ → Fin 7 → ℂ}
    (hx_hol : DifferentiableOn ℂ x unitDisc) (hx_mem : ∀ w ∈ unitDisc, x w ∈ closedGamma33)
    {z₂ : ℂ} (hz₂ : z₂ ∈ unitDisc) :
    DifferentiableOn ℂ (fun w ↦ gamma33Pencil (x w) z₂) unitDisc := by
  have hcoord (k : Fin 7) : DifferentiableOn ℂ (fun w ↦ x w k) unitDisc :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) k).differentiableOn.comp
      hx_hol (mapsTo_univ _ _)
  have hden_nz : ∀ w ∈ unitDisc, 1 - x w 1 * z₂ ≠ 0 := fun w hw h0 ↦ by
    obtain ⟨hx1, _⟩ := mem_closedGamma33_iff_pencil.mp (hx_mem w hw)
    have hlt : ‖x w 1 * z₂‖ < 1 := by
      rw [norm_mul]
      calc ‖x w 1‖ * ‖z₂‖ ≤ 1 * ‖z₂‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
        _ < 1 := by simpa using mem_unitDisc_iff.mp hz₂
    have heq : x w 1 * z₂ = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hden_hol : DifferentiableOn ℂ (fun w ↦ 1 - x w 1 * z₂) unitDisc :=
    (differentiableOn_const 1).sub ((hcoord 1).mul (differentiableOn_const z₂))
  rw [differentiableOn_pi]; intro i; fin_cases i
  · exact ((hcoord 0).sub ((differentiableOn_const z₂).mul (hcoord 2))).div hden_hol hden_nz
  · exact ((hcoord 3).sub ((differentiableOn_const z₂).mul (hcoord 5))).div hden_hol hden_nz
  · exact ((hcoord 4).sub ((differentiableOn_const z₂).mul (hcoord 6))).div hden_hol hden_nz

private lemma lftValue2_gamma33Pencil_eq {x : Fin 7 → ℂ} {F : Matrix (Fin 2) (Fin 2) ℂ}
    {z₁ z₂ : ℂ} (hF : tetrablockMap F = gamma33Pencil x z₂) (h1x : 1 - x 1 * z₂ ≠ 0)
    (hden : lftDenominator2 F z₁ ≠ 0) :
    lftValue2 F z₁ = gamma33Psi3 x z₁ z₂ := by
  set d : ℂ := 1 - x 1 * z₂
  have hF00 : F 0 0 = (x 0 - z₂ * x 2) / d := congrFun hF 0
  have hF11 : F 1 1 = (x 3 - z₂ * x 5) / d := congrFun hF 1
  have hFdet : F 0 0 * F 1 1 - F 0 1 * F 1 0 = (x 4 - z₂ * x 6) / d := by
    simpa [tetrablockMap, gamma33Pencil, Matrix.det_fin_two] using congrFun hF 2
  have hFprod : F 0 1 * F 1 0 = F 0 0 * F 1 1 - (x 4 - z₂ * x 6) / d := by
    linear_combination -hFdet
  set q : ℂ := 1 - x 1 * z₂ - x 3 * z₁ + x 5 * z₁ * z₂
  have hF11_den : 1 - F 1 1 * z₁ = q / d := by
    rw [hF11]
    field_simp [h1x]
    dsimp only [q, d]
    ring
  have hq_nz : q ≠ 0 := by
    intro hq0
    apply hden
    change 1 - F 1 1 * z₁ = 0
    rw [hF11_den, hq0, zero_div]
  dsimp only [lftValue2, gamma33Psi3]
  rw [show lftDenominator2 F z₁ = q / d from hF11_den]
  calc F 0 0 + F 0 1 * z₁ * (q / d)⁻¹ * F 1 0
      = F 0 0 + (F 0 1 * F 1 0) * z₁ * (q / d)⁻¹ := by ring
    _ = (x 0 - z₂ * x 2) / d +
          ((x 0 - z₂ * x 2) / d * ((x 3 - z₂ * x 5) / d) - (x 4 - z₂ * x 6) / d) * z₁ *
            (q / d)⁻¹ := by rw [hFprod, hF00, hF11]
    _ = (x 0 - x 2 * z₂ - x 4 * z₁ + x 6 * z₁ * z₂) / q := by
        field_simp [h1x, hq_nz]
        dsimp only [q, d]
        ring

/-! ### 2. Theorem 5.1: Schur Realization & Defect Identity on $\Gamma_{E(3;3;1,1,1)}$ -/

/-- **Theorem 5.1 (`\label{nevalina}`, realization part, sharp form)**:
For any holomorphic map $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ and every $z_2 \in \mathbb{D}$,
there exists a unique (up to `Set.EqOn _ _ unitDisc`) $F^{(z_2)} \in \mathcal{S}_1(\mathbb{C}^2,
\mathbb{C}^2)$ satisfying:
1. $F^{(z_2)}_{00}(\lambda) = \frac{x_0(\lambda) - z_2 x_2(\lambda)}{1 - x_1(\lambda) z_2}$,
   $F^{(z_2)}_{11}(\lambda) = \frac{x_3(\lambda) - z_2 x_5(\lambda)}{1 - x_1(\lambda) z_2}$, and
   $\det F^{(z_2)}(\lambda) = \frac{x_4(\lambda) - z_2 x_6(\lambda)}{1 - x_1(\lambda) z_2}$;
2. $\|F^{(z_2),*}_{01}(t)\| = \|F^{(z_2),*}_{10}(t)\|$ for a.e. $t \in \mathbb{T}$;
3. $F^{(z_2)}_{10} \equiv 0$ on $\mathbb{D}$ or $F^{(z_2)}_{10}$ is outer on $\mathbb{D}$, with
   $F^{(z_2)}_{10}(0) \ge 0$. -/
theorem gamma33_schur_realization {x : ℂ → Fin 7 → ℂ}
    (hx_hol : DifferentiableOn ℂ x unitDisc) (hx_mem : ∀ w ∈ unitDisc, x w ∈ closedGamma33)
    {z₂ : ℂ} (hz₂ : z₂ ∈ unitDisc) :
    (∃ F : MatricialSchur 2,
      IsCanonicalTetrablockRealization (fun w ↦ gamma33Pencil (x w) z₂) F) ∧
      ∀ F₁ F₂ : MatricialSchur 2,
        IsCanonicalTetrablockRealization (fun w ↦ gamma33Pencil (x w) z₂) F₁ →
        IsCanonicalTetrablockRealization (fun w ↦ gamma33Pencil (x w) z₂) F₂ →
        Set.EqOn F₁ F₂ unitDisc :=
  exists_unique_tetrablock_schur_realization (differentiableOn_gamma33Pencil hx_hol hx_mem hz₂)
    fun w hw ↦ (mem_closedGamma33_iff_pencil.mp (hx_mem w hw)).2 z₂ hz₂

/-- **Theorem 5.1 (`\label{nevalina}`, defect identity)**:
For $x \in \mathcal{O}(\mathbb{D}, \Gamma_{E(3;3;1,1,1)})$ and any family $F^{(z_2)} \in
\mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ realizing `gamma33Pencil (x ·) z₂`, the exact
two-point defect identity holds for all $\lambda, \mu, z_2, w_2 \in \mathbb{D}$ and
$z_1, w_1 \in \mathbb{C}$ such that $1 - F^{(z_2)}_{11}(\lambda) z_1 \neq 0$ and
$1 - F^{(w_2)}_{11}(\mu) w_1 \neq 0$ (automatic when $z_1, w_1 \in \mathbb{D}$). -/
theorem gamma33_psi3_defect_identity {x : ℂ → Fin 7 → ℂ}
    (hx_mem : ∀ w ∈ unitDisc, x w ∈ closedGamma33)
    {F : ℂ → MatricialSchur 2}
    (hF : ∀ z₂ ∈ unitDisc, ∀ w ∈ unitDisc, tetrablockMap (F z₂ w) = gamma33Pencil (x w) z₂)
    {lam mu z₂ w₂ z₁ w₁ : ℂ} (hlam : lam ∈ unitDisc) (hmu : mu ∈ unitDisc)
    (hz₂ : z₂ ∈ unitDisc) (hw₂ : w₂ ∈ unitDisc)
    (hden₁ : lftDenominator2 (F z₂ lam) z₁ ≠ 0) (hden₂ : lftDenominator2 (F w₂ mu) w₁ ≠ 0) :
    1 - starRingEnd ℂ (gamma33Psi3 (x mu) w₁ w₂) * gamma33Psi3 (x lam) z₁ z₂ =
      (1 - starRingEnd ℂ w₁ * z₁) * starRingEnd ℂ (lftGamma2 (F w₂ mu) w₁) *
          lftGamma2 (F z₂ lam) z₁ +
        dotProduct (star (lftEta2 (F w₂ mu) w₁))
          ((1 - (F w₂ mu)ᴴ * F z₂ lam) *ᵥ lftEta2 (F z₂ lam) z₁) := by
  have h1x_lam : 1 - x lam 1 * z₂ ≠ 0 := by
    have hx1 := (mem_closedGamma33_iff_pencil.mp (hx_mem lam hlam)).1
    intro h0
    have hlt : ‖x lam 1 * z₂‖ < 1 := by
      rw [norm_mul]
      calc ‖x lam 1‖ * ‖z₂‖ ≤ 1 * ‖z₂‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
        _ < 1 := by simpa using mem_unitDisc_iff.mp hz₂
    have heq : x lam 1 * z₂ = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1x_mu : 1 - x mu 1 * w₂ ≠ 0 := by
    have hx1 := (mem_closedGamma33_iff_pencil.mp (hx_mem mu hmu)).1
    intro h0
    have hlt : ‖x mu 1 * w₂‖ < 1 := by
      rw [norm_mul]
      calc ‖x mu 1‖ * ‖w₂‖ ≤ 1 * ‖w₂‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
        _ < 1 := by simpa using mem_unitDisc_iff.mp hw₂
    have heq : x mu 1 * w₂ = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [← lftValue2_gamma33Pencil_eq (hF z₂ hz₂ lam hlam) h1x_lam hden₁,
    ← lftValue2_gamma33Pencil_eq (hF w₂ hw₂ mu hmu) h1x_mu hden₂]
  exact lftDefectIdentity2 (F z₂ lam) (F w₂ mu) hden₁ hden₂

private lemma norm_diag0_antidiag_matrix_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖!![(0 : ℂ), a; b, 0]‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero,
    norm_mul]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr ha
  have hb2 : ‖b‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr hb
  have hv0 : 0 ≤ ‖v.ofLp 0‖ ^ 2 := sq_nonneg _
  have hv1 : 0 ≤ ‖v.ofLp 1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hb2 hv0, mul_le_mul_of_nonneg_right ha2 hv1]

/-- **Counterexample to Theorem 5.1 (`Rich_Structure-2.tex` line 1301) with global $\sup_{|z_2|<1}$
boundary-modulus condition**:
for the constant map $x(\lambda) \equiv (0, 0, 0, 0, -1/4, 0, 0) \in \mathcal{O}(\mathbb{D},
\Gamma_{E(3;3;1,1,1)})$, two distinct $z_2$-families $F_1^{(z_2)} \equiv
\left(\begin{smallmatrix} 0 & 1/2 \\ 1/2 & 0 \end{smallmatrix}\right)$ and
$F_2^{(z_2)}$ (taking $\left(\begin{smallmatrix} 0 & 1/3 \\ 3/4 & 0 \end{smallmatrix}\right)$ at
$z_2 = 0$ and $\left(\begin{smallmatrix} 0 & 3/4 \\ 1/3 & 0 \end{smallmatrix}\right)$ elsewhere)
both realize `gamma33Pencil (x ·) z₂`, satisfy $F_{10}^{(z_2)}$ outer with $F_{10}^{(z_2)}(0) > 0$,
and satisfy $\sup_{z_2 \in \mathbb{D}} \|F_{01}^{(z_2),*}(t)\| =
\sup_{z_2 \in \mathbb{D}} \|F_{10}^{(z_2),*}(t)\|$ for all $t \in \mathbb{T}$, yet
$F_1^{(0)}(0) \neq F_2^{(0)}(0)$. -/
theorem counterexample_thm51_sup_uniqueness :
    ∃ (x : ℂ → Fin 7 → ℂ) (F₁ F₂ : ℂ → MatricialSchur 2),
      DifferentiableOn ℂ x unitDisc ∧
      (∀ w ∈ unitDisc, x w ∈ closedGamma33) ∧
      (∀ z₂ ∈ unitDisc, ∀ w ∈ unitDisc, tetrablockMap (F₁ z₂ w) = gamma33Pencil (x w) z₂) ∧
      (∀ z₂ ∈ unitDisc, ∀ w ∈ unitDisc, tetrablockMap (F₂ z₂ w) = gamma33Pencil (x w) z₂) ∧
      (∀ z₂ ∈ unitDisc,
        Complex.IsOuterElement ((F₁ z₂).entryHInfty 1 0) ∧
        Complex.IsOuterElement ((F₂ z₂).entryHInfty 1 0) ∧
        (0 ≤ (F₁ z₂ 0 1 0).re ∧ (F₁ z₂ 0 1 0).im = 0) ∧
        (0 ≤ (F₂ z₂ 0 1 0).re ∧ (F₂ z₂ 0 1 0).im = 0)) ∧
      (∀ t : UnitAddCircle,
        (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 0 1) t‖) =
          (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 1 0) t‖) ∧
        (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 0 1) t‖) =
          (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 1 0) t‖)) ∧
      F₁ 0 0 ≠ F₂ 0 0 := by
  let x₀ : Fin 7 → ℂ := ![0, 0, 0, 0, (-1 / 4 : ℂ), 0, 0]
  have hx₀_mem : x₀ ∈ closedGamma33 := by
    rw [mem_closedGamma33_iff_pencil]
    refine ⟨by simp [x₀], fun z₂ _ ↦ ?_⟩
    rw [mem_closedTetrablock_iff_psd]
    have hp : gamma33Pencil x₀ z₂ = ![0, 0, (-1 / 4 : ℂ)] := by
      ext i; fin_cases i <;> simp [gamma33Pencil, x₀]
    rw [hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_sub,
      norm_neg, norm_zero]
    norm_num
  let makeConst (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : MatricialSchur 2 :=
    { toFun := fun _ ↦ !![(0 : ℂ), a; b, 0]
      differentiableOn' := differentiableOn_const _
      norm_le_one' := fun _ _ ↦ norm_diag0_antidiag_matrix_le_one ha hb }
  have outer_posConst (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
      Complex.IsOuterElement
        (toHInftyOfBounded (differentiableOn_const (c : ℂ))
          (fun _ _ ↦ by simpa [Real.norm_of_nonneg hc.le] using hc1)) := by
    let f := toHInftyOfBounded (differentiableOn_const (c : ℂ))
      (fun _ _ ↦ by simpa [Real.norm_of_nonneg hc.le] using hc1)
    have hbd_lim : ∀ t : UnitAddCircle, Complex.HasRadialBoundaryLimitAt f t (c : ℂ) := fun t ↦ by
      rw [Complex.hasRadialBoundaryLimitAt_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr1
      rw [Complex.bcfZeroExtend_of_mem _ hmem]
      rfl
    have hconst : ∀ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue f t‖ = Real.log c :=
      fun t ↦ by rw [(hbd_lim t).radialBoundaryValue_eq, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
    rw [Complex.isOuterElement_iff]
    refine ⟨fun _ ↦ Complex.ofReal_ne_zero.mpr hc.ne',
      Eventually.of_forall fun t ↦ ⟨(c : ℂ), hbd_lim t⟩,
      Eventually.of_forall fun t ↦ by
        rw [(hbd_lim t).radialBoundaryValue_eq]
        exact Complex.ofReal_ne_zero.mpr hc.ne',
      (integrable_const (Real.log c)).congr (Eventually.of_forall fun t ↦ (hconst t).symm), ?_⟩
    have hint_eq : (∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue f t‖) =
        ∫ _ : UnitAddCircle, Real.log c :=
      integral_congr_ae (Eventually.of_forall hconst)
    rw [hint_eq, MeasureTheory.integral_const, smul_eq_mul]
    have hf0 : f.1 ⟨0, zero_mem_unitDisc⟩ = (c : ℂ) := rfl
    rw [hf0, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have hvol : volume.real (univ : Set UnitAddCircle) = 1 := by
      simp [Measure.real_def, AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol, one_mul]
  let S₁ : MatricialSchur 2 := makeConst (1 / 2 : ℂ) (1 / 2 : ℂ) (by norm_num) (by norm_num)
  let S₂a : MatricialSchur 2 := makeConst (1 / 3 : ℂ) (3 / 4 : ℂ) (by norm_num) (by norm_num)
  let S₂b : MatricialSchur 2 := makeConst (3 / 4 : ℂ) (1 / 3 : ℂ) (by norm_num) (by norm_num)
  let F₁ : ℂ → MatricialSchur 2 := fun _ ↦ S₁
  let F₂ : ℂ → MatricialSchur 2 := fun z₂ ↦ if z₂ = 0 then S₂a else S₂b
  have houter_mk (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
      (hbr : b = (r : ℂ)) :
      Complex.IsOuterElement ((makeConst a b ha hb).entryHInfty 1 0) := by
    have heq : (makeConst a b ha hb).entryHInfty 1 0 =
        toHInftyOfBounded (differentiableOn_const (r : ℂ))
          (fun _ _ ↦ by simpa [Real.norm_of_nonneg hr0.le] using hr1) := by
      apply Subtype.ext; ext z
      change (makeConst a b ha hb).toFun z.1 1 0 = (r : ℂ)
      dsimp only [makeConst]
      simp [hbr]
    rw [heq]; exact outer_posConst r hr0 hr1
  have hbd_const_val (M : MatricialSchur 2) (i j : Fin 2) (c : ℂ)
      (hc : ∀ z ∈ unitDisc, M z i j = c) (t : UnitAddCircle) :
      ‖Complex.radialBoundaryValue (M.entryHInfty i j) t‖ = ‖c‖ := by
    have hlim : Complex.HasRadialBoundaryLimitAt (M.entryHInfty i j) t c := by
      rw [Complex.hasRadialBoundaryLimitAt_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr1
      rw [Complex.bcfZeroExtend_of_mem _ hmem]
      exact (hc _ hmem).symm
    rw [hlim.radialBoundaryValue_eq]
  refine ⟨fun _ ↦ x₀, F₁, F₂, differentiableOn_const _, fun _ _ ↦ hx₀_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₂ _ w _
    ext k; fin_cases k <;> simp [F₁, S₁, makeConst, tetrablockMap, gamma33Pencil, x₀,
      Matrix.det_fin_two]; norm_num
  · intro z₂ _ w _
    by_cases hz : z₂ = 0
    · ext k; fin_cases k <;> simp [F₂, hz, S₂a, makeConst, tetrablockMap, gamma33Pencil, x₀,
        Matrix.det_fin_two]; norm_num
    · ext k; fin_cases k <;> simp [F₂, hz, S₂b, makeConst, tetrablockMap, gamma33Pencil, x₀,
        Matrix.det_fin_two]; norm_num
  · intro z₂ _
    refine ⟨houter_mk (1 / 2) (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
        (by norm_num) (by push_cast; rfl), ?_, ?_, ?_⟩
    · by_cases hz : z₂ = 0
      · simp only [F₂, hz, ↓reduceIte]
        exact houter_mk (1 / 3) (3 / 4) (by norm_num) (by norm_num) (3 / 4) (by norm_num)
          (by norm_num) (by push_cast; rfl)
      · simp only [F₂, hz, ↓reduceIte]
        exact houter_mk (3 / 4) (1 / 3) (by norm_num) (by norm_num) (1 / 3) (by norm_num)
          (by norm_num) (by push_cast; rfl)
    · simp [F₁, S₁, makeConst]
    · by_cases hz : z₂ = 0
      · simp [F₂, hz, S₂a, makeConst]; norm_num
      · simp [F₂, hz, S₂b, makeConst]
  · intro t
    have : Nonempty unitDisc := ⟨⟨0, zero_mem_unitDisc⟩⟩
    have hF1_eq : (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 0 1) t‖) =
        ‖(1 / 2 : ℂ)‖ := by
      have hc : ∀ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 0 1) t‖ =
          ‖(1 / 2 : ℂ)‖ := fun z₂ ↦ hbd_const_val (F₁ z₂.1) 0 1 (1 / 2 : ℂ) (fun _ _ ↦ rfl) t
      simp_rw [hc]
      exact ciSup_const
    have hF1_eq' : (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 1 0) t‖) =
        ‖(1 / 2 : ℂ)‖ := by
      have hc : ∀ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₁ z₂.1).entryHInfty 1 0) t‖ =
          ‖(1 / 2 : ℂ)‖ := fun z₂ ↦ hbd_const_val (F₁ z₂.1) 1 0 (1 / 2 : ℂ) (fun _ _ ↦ rfl) t
      simp_rw [hc]
      exact ciSup_const
    have hbdd2_01 : BddAbove (Set.range fun z₂ : unitDisc ↦
        ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 0 1) t‖) :=
      ⟨1, by
        rintro _ ⟨z₂, rfl⟩
        exact (Complex.norm_radialBoundaryValue_le_norm _ t).trans
          ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
            (F₂ z₂.1).norm_entry_le_one z.2 0 1)⟩
    have hbdd2_10 : BddAbove (Set.range fun z₂ : unitDisc ↦
        ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 1 0) t‖) :=
      ⟨1, by
        rintro _ ⟨z₂, rfl⟩
        exact (Complex.norm_radialBoundaryValue_le_norm _ t).trans
          ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
            (F₂ z₂.1).norm_entry_le_one z.2 1 0)⟩
    have hF2_eq : (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 0 1) t‖) =
        (3 / 4 : ℝ) := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun z₂ ↦ ?_
        by_cases hz : z₂.1 = 0
        · have hv := hbd_const_val (F₂ z₂.1) 0 1 (1 / 3 : ℂ)
            (fun _ _ ↦ by simp [F₂, hz, S₂a, makeConst]) t
          rw [hv]; norm_num
        · have hv := hbd_const_val (F₂ z₂.1) 0 1 (3 / 4 : ℂ)
            (fun _ _ ↦ by simp [F₂, hz, S₂b, makeConst]) t
          rw [hv]; norm_num
      · let z₁₂ : unitDisc := ⟨(1 / 2 : ℂ), by simp; norm_num⟩
        have hv := hbd_const_val (F₂ z₁₂.1) 0 1 (3 / 4 : ℂ)
          (fun _ _ ↦ by simp [F₂, z₁₂, S₂b, makeConst]) t
        calc (3 / 4 : ℝ) = ‖(3 / 4 : ℂ)‖ := by norm_num
          _ = ‖Complex.radialBoundaryValue ((F₂ z₁₂.1).entryHInfty 0 1) t‖ := hv.symm
          _ ≤ _ := le_ciSup hbdd2_01 z₁₂
    have hF2_eq' : (⨆ z₂ : unitDisc, ‖Complex.radialBoundaryValue ((F₂ z₂.1).entryHInfty 1 0) t‖) =
        (3 / 4 : ℝ) := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun z₂ ↦ ?_
        by_cases hz : z₂.1 = 0
        · have hv := hbd_const_val (F₂ z₂.1) 1 0 (3 / 4 : ℂ)
            (fun _ _ ↦ by simp [F₂, hz, S₂a, makeConst]) t
          rw [hv]; norm_num
        · have hv := hbd_const_val (F₂ z₂.1) 1 0 (1 / 3 : ℂ)
            (fun _ _ ↦ by simp [F₂, hz, S₂b, makeConst]) t
          rw [hv]; norm_num
      · let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
        have hv := hbd_const_val (F₂ z₀.1) 1 0 (3 / 4 : ℂ)
          (fun _ _ ↦ by simp [F₂, z₀, S₂a, makeConst]) t
        calc (3 / 4 : ℝ) = ‖(3 / 4 : ℂ)‖ := by norm_num
          _ = ‖Complex.radialBoundaryValue ((F₂ z₀.1).entryHInfty 1 0) t‖ := hv.symm
          _ ≤ _ := le_ciSup hbdd2_10 z₀
    exact ⟨hF1_eq.trans hF1_eq'.symm, hF2_eq.trans hF2_eq'.symm⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp only [F₁, F₂, ↓reduceIte, S₁, S₂a, makeConst, MatricialSchur.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01

/-! ### 3. Theorem 5.2: Nevanlinna–Pick Reduction for $\Gamma_{E(3;3;1,1,1)}$ -/

/-- **Theorem 5.2, `(1) → (2)` (unconditional forward direction)**:
if $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ is holomorphic and interpolates $x(\lambda_j) = x_j$,
then for every $z_2 \in \mathbb{D}$ there exist $b_j^{(z_2)}, c_j^{(z_2)}$ solving the
$2 \times 2$ matricial Nevanlinna–Pick problem for `gamma33PickSlice (xs j) z₂`. -/
theorem gamma33_nevanlinnaPick_forward {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {xs : Fin n → Fin 7 → ℂ}
    (hx : ∃ x : ℂ → Fin 7 → ℂ,
      DifferentiableOn ℂ x unitDisc ∧
      (∀ w ∈ unitDisc, x w ∈ closedGamma33) ∧
      (∀ j, x (pts j) = xs j)) :
    ∀ z₂ ∈ unitDisc, ∃ b c : Fin n → ℂ,
      (∀ j, b j * c j =
        gamma33PickSlice (xs j) z₂ 0 * gamma33PickSlice (xs j) z₂ 1 -
          gamma33PickSlice (xs j) z₂ 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma33PickSlice (xs j) z₂ 0, b j; c j, gamma33PickSlice (xs j) z₂ 1] := by
  obtain ⟨x, hx_hol, hx_mem, hx_interp⟩ := hx
  intro z₂ hz₂
  let y : ℂ → Fin 3 → ℂ := fun w ↦ gamma33PickSlice (x w) z₂
  have hp_hol := differentiableOn_gamma33Pencil hx_hol hx_mem hz₂
  have hy_hol : DifferentiableOn ℂ y unitDisc := by
    change DifferentiableOn ℂ (fun w k ↦ gamma33PickSlice (x w) z₂ k) unitDisc
    rw [differentiableOn_pi]; intro k; fin_cases k
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).differentiableOn.comp
        hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
        simp [gamma33PickSlice_eq_swap]
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).differentiableOn.comp
        hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
        simp [gamma33PickSlice_eq_swap]
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableOn.comp
        hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
        simp [gamma33PickSlice_eq_swap]
  have hy_mem : ∀ w ∈ unitDisc, y w ∈ closedTetrablock := fun w hw ↦ by
    dsimp only [y]
    rw [gamma33PickSlice_eq_swap]
    exact tetrablock_swap_mem_iff.mpr ((mem_closedGamma33_iff_pencil.mp (hx_mem w hw)).2 z₂ hz₂)
  exact (tetrablock_nevanlinnaPick_iff hpts).mp ⟨y, hy_hol, hy_mem, fun j ↦ by
    dsimp only [y]; rw [hx_interp j]⟩

/-- **Counterexample to the unguarded `(2) → (1)` converse of Theorem 5.2**:
for $n = 2$ nodes $\lambda_1 = 0, \lambda_2 = 1/2 \in \mathbb{D}$ and values
$x_1 = 0 \in G_{E(3;3;1,1,1)}$, $x_2 = (0, 3/4, 0, 0, 0, 0, 0) \in G_{E(3;3;1,1,1)}$, the slice
data `gamma33PickSlice x_j z₂` vanishes identically for all $z_2 \in \mathbb{D}$ (so the zero
Schur function $F \equiv 0$ solves the $2 \times 2$ Pick problem at every $z_2 \in \mathbb{D}$),
yet no holomorphic $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ can satisfy $x(0) = x_1$ and
$x(1/2) = x_2$, since $\|x(\lambda)_1\| \le 1$ on $\mathbb{D}$ forces $\|x(1/2)_1\| \le 1/2 < 3/4$
by the Schwarz lemma. -/
theorem counterexample_thm52_reverse_unguarded :
    ∃ (pts : Fin 2 → ℂ) (xs : Fin 2 → Fin 7 → ℂ),
      (∀ j, pts j ∈ unitDisc) ∧
      pts 0 ≠ pts 1 ∧
      (∀ j, xs j ∈ openGamma33) ∧
      (∀ z₂ ∈ unitDisc, ∃ b c : Fin 2 → ℂ,
        (∀ j, b j * c j =
          gamma33PickSlice (xs j) z₂ 0 * gamma33PickSlice (xs j) z₂ 1 -
            gamma33PickSlice (xs j) z₂ 2) ∧
        ∃ F : MatricialSchur 2,
          ∀ j, F (pts j) =
            !![gamma33PickSlice (xs j) z₂ 0, b j; c j, gamma33PickSlice (xs j) z₂ 1]) ∧
      ¬ (∃ x : ℂ → Fin 7 → ℂ,
        DifferentiableOn ℂ x unitDisc ∧
        (∀ w ∈ unitDisc, x w ∈ closedGamma33) ∧
        (∀ j, x (pts j) = xs j)) := by
  let pts : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  let x₁ : Fin 7 → ℂ := 0
  let x₂ : Fin 7 → ℂ := ![0, (3 / 4 : ℂ), 0, 0, 0, 0, 0]
  let xs : Fin 2 → Fin 7 → ℂ := ![x₁, x₂]
  have hpts : ∀ j, pts j ∈ unitDisc := fun j ↦ by
    fin_cases j
    · simp [pts]
    · simp [pts]; norm_num
  have hdiff : pts 0 ≠ pts 1 := by simp [pts]
  have hop1 : x₁ ∈ openGamma33 := by
    refine ⟨0, ?_, ?_⟩
    · simp
    · ext k; fin_cases k <;> simp [x₁, gamma33Map]
  have hop2 : x₂ ∈ openGamma33 := by
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, (3 / 4 : ℂ), 0]
    refine ⟨A, ?_, ?_⟩
    · have hA_norm : ‖A‖ = (3 / 4 : ℝ) := by
        rw [Matrix.l2_opNorm_diagonal]
        refine le_antisymm ?_ ?_
        · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
          fin_cases i <;> simp <;> norm_num
        · exact le_trans (by norm_num) (norm_le_pi_norm ![0, (3 / 4 : ℂ), 0] 1)
      exact (structuredSingularValue_le_opNorm diagSubspace3 A).trans_lt (by rw [hA_norm]; norm_num)
    · ext k
      fin_cases k
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map]
      · simp [x₂, A, gamma33Map, Matrix.det_diagonal, Fin.prod_univ_three]
  have hxs_open : ∀ j, xs j ∈ openGamma33 := fun j ↦ by
    fin_cases j
    · exact hop1
    · exact hop2
  have hslice_zero : ∀ j, ∀ z₂ ∈ unitDisc, gamma33PickSlice (xs j) z₂ = 0 := fun j z₂ _ ↦ by
    fin_cases j
    · ext k; fin_cases k <;> simp [xs, x₁, gamma33PickSlice]
    · ext k; fin_cases k <;> simp [xs, x₂, gamma33PickSlice]
  have hpick : ∀ z₂ ∈ unitDisc, ∃ b c : Fin 2 → ℂ,
      (∀ j, b j * c j =
        gamma33PickSlice (xs j) z₂ 0 * gamma33PickSlice (xs j) z₂ 1 -
          gamma33PickSlice (xs j) z₂ 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma33PickSlice (xs j) z₂ 0, b j; c j, gamma33PickSlice (xs j) z₂ 1] := by
    intro z₂ hz₂
    refine ⟨0, 0, fun j ↦ by simp [hslice_zero j z₂ hz₂],
      ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp⟩, fun j ↦ ?_⟩
    ext r s
    fin_cases r <;> fin_cases s <;> simp [hslice_zero j z₂ hz₂]
  refine ⟨pts, xs, hpts, hdiff, hxs_open, hpick, ?_⟩
  rintro ⟨x, hx_hol, hx_mem, hx_interp⟩
  let g : ℂ → ℂ := fun w ↦ x w 1
  have hg_hol : DifferentiableOn ℂ g unitDisc :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 1).differentiableOn.comp
      hx_hol (mapsTo_univ _ _)
  have hg_bd : ∀ w ∈ unitDisc, ‖g w‖ ≤ 1 := fun w hw ↦
    (mem_closedGamma33_iff_pencil.mp (hx_mem w hw)).1
  have hg0 : g 0 = 0 := by
    have := congrFun (hx_interp 0) 1
    simpa [g, pts, xs, x₁] using this
  have hle_half : ‖g (1 / 2 : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ :=
    Complex.norm_le_norm_of_mapsTo_ball (hg_hol.mono fun _ hw ↦ hw)
      (fun w hw ↦ mem_closedBall_zero_iff.mpr (hg_bd w hw)) hg0 (by simp; norm_num)
  have hg_half : g (1 / 2 : ℂ) = (3 / 4 : ℂ) := by
    have := congrFun (hx_interp 1) 1
    simpa [g, pts, xs, x₂] using this
  rw [hg_half] at hle_half
  norm_num at hle_half

/-- **Theorem 5.2 (per-$z_2$ tetrablock equivalence)**:
the matricial Nevanlinna–Pick conditions `(2)` across $z_2 \in \mathbb{D}$ hold if and only if, for
each $z_2 \in \mathbb{D}$, there exists a holomorphic tetrablock map
$y^{(z_2)} : \mathbb{D} \to \Gamma_{E(2;2;1,1)}$ interpolating `gamma33PickSlice (xs j) z₂` at
$\lambda_j$ (matching lines 1403–1418 of `Rich_Structure-2.tex`). -/
theorem gamma33_nevanlinnaPick_slice_iff {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {xs : Fin n → Fin 7 → ℂ} :
    (∀ z₂ ∈ unitDisc, ∃ y : ℂ → Fin 3 → ℂ,
      DifferentiableOn ℂ y unitDisc ∧
      (∀ w ∈ unitDisc, y w ∈ closedTetrablock) ∧
      (∀ j, y (pts j) = gamma33PickSlice (xs j) z₂)) ↔
    (∀ z₂ ∈ unitDisc, ∃ b c : Fin n → ℂ,
      (∀ j, b j * c j =
        gamma33PickSlice (xs j) z₂ 0 * gamma33PickSlice (xs j) z₂ 1 -
          gamma33PickSlice (xs j) z₂ 2) ∧
      ∃ F : MatricialSchur 2,
        ∀ j, F (pts j) =
          !![gamma33PickSlice (xs j) z₂ 0, b j; c j, gamma33PickSlice (xs j) z₂ 1]) :=
  forall₂_congr fun _ _ ↦ tetrablock_nevanlinnaPick_iff hpts

/-- **Theorem 5.2 (sharp coherent equivalence)**:
there exists a holomorphic map $x : \mathbb{D} \to \Gamma_{E(3;3;1,1,1)}$ interpolating
$x(\lambda_j) = x_j$ if and only if there exist a holomorphic map $x : \mathbb{D} \to \mathbb{C}^7$
with $x(\lambda_j) = x_j$ and $\|x(\lambda)_1\| \le 1$ together with a family of $2 \times 2$
matricial Schur solutions $F^{(z_2)} \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$
($z_2 \in \mathbb{D}$) realizing `gamma33PickSlice (x ·) z₂` on $\mathbb{D}$ (in particular
solving the matricial Nevanlinna–Pick problem at every node $\lambda_j$). -/
theorem gamma33_nevanlinnaPick_coherent_iff {n : ℕ} {pts : Fin n → ℂ}
    (hpts : ∀ j, pts j ∈ unitDisc) {xs : Fin n → Fin 7 → ℂ} :
    (∃ x : ℂ → Fin 7 → ℂ,
      DifferentiableOn ℂ x unitDisc ∧
      (∀ w ∈ unitDisc, x w ∈ closedGamma33) ∧
      (∀ j, x (pts j) = xs j)) ↔
    (∃ x : ℂ → Fin 7 → ℂ,
      DifferentiableOn ℂ x unitDisc ∧
      (∀ w ∈ unitDisc, ‖x w 1‖ ≤ 1) ∧
      (∀ j, x (pts j) = xs j) ∧
      ∀ z₂ ∈ unitDisc, ∃ F : MatricialSchur 2,
        (∀ w ∈ unitDisc,
          F w 0 0 = gamma33PickSlice (x w) z₂ 0 ∧
          F w 1 1 = gamma33PickSlice (x w) z₂ 1 ∧
          (F w).det = gamma33PickSlice (x w) z₂ 2) ∧
        ∀ j,
          F (pts j) = !![gamma33PickSlice (xs j) z₂ 0, F (pts j) 0 1;
            F (pts j) 1 0, gamma33PickSlice (xs j) z₂ 1] ∧
          F (pts j) 0 1 * F (pts j) 1 0 =
            gamma33PickSlice (xs j) z₂ 0 * gamma33PickSlice (xs j) z₂ 1 -
              gamma33PickSlice (xs j) z₂ 2) := by
  constructor
  · rintro ⟨x, hx_hol, hx_mem, hx_interp⟩
    refine ⟨x, hx_hol, fun w hw ↦ (mem_closedGamma33_iff_pencil.mp (hx_mem w hw)).1,
      hx_interp, fun z₂ hz₂ ↦ ?_⟩
    let y : ℂ → Fin 3 → ℂ := fun w ↦ gamma33PickSlice (x w) z₂
    have hp_hol := differentiableOn_gamma33Pencil hx_hol hx_mem hz₂
    have hy_hol : DifferentiableOn ℂ y unitDisc := by
      change DifferentiableOn ℂ (fun w k ↦ gamma33PickSlice (x w) z₂ k) unitDisc
      rw [differentiableOn_pi]; intro k; fin_cases k
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).differentiableOn.comp
          hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
          simp [gamma33PickSlice_eq_swap]
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).differentiableOn.comp
          hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
          simp [gamma33PickSlice_eq_swap]
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).differentiableOn.comp
          hp_hol (mapsTo_univ _ _)).congr fun w _ ↦ by
          simp [gamma33PickSlice_eq_swap]
    have hy_mem : ∀ w ∈ unitDisc, y w ∈ closedTetrablock := fun w hw ↦ by
      dsimp only [y]
      rw [gamma33PickSlice_eq_swap]
      exact tetrablock_swap_mem_iff.mpr ((mem_closedGamma33_iff_pencil.mp (hx_mem w hw)).2 z₂ hz₂)
    obtain ⟨⟨F, htet, -, -, -⟩, -⟩ := exists_unique_tetrablock_schur_realization hy_hol hy_mem
    refine ⟨F, fun w hw ↦ ?_, fun j ↦ ?_⟩
    · have hw0 : F w 0 0 = y w 0 := congrFun (htet w hw) 0
      have hw1 : F w 1 1 = y w 1 := congrFun (htet w hw) 1
      have hw2 : (F w).det = y w 2 := congrFun (htet w hw) 2
      exact ⟨hw0, hw1, hw2⟩
    · have hj0 : F (pts j) 0 0 = gamma33PickSlice (xs j) z₂ 0 := by
        simpa [y, hx_interp j] using congrFun (htet (pts j) (hpts j)) 0
      have hj1 : F (pts j) 1 1 = gamma33PickSlice (xs j) z₂ 1 := by
        simpa [y, hx_interp j] using congrFun (htet (pts j) (hpts j)) 1
      have hj2 : (F (pts j)).det = gamma33PickSlice (xs j) z₂ 2 := by
        simpa [y, hx_interp j] using congrFun (htet (pts j) (hpts j)) 2
      refine ⟨?_, ?_⟩
      · ext r s; fin_cases r <;> fin_cases s <;> simp [hj0, hj1]
      · rw [Matrix.det_fin_two] at hj2
        rw [← hj0, ← hj1, ← hj2]
        ring
  · rintro ⟨x, hx_hol, hx1, hx_interp, hF_all⟩
    refine ⟨x, hx_hol, fun w hw ↦ ?_, hx_interp⟩
    rw [mem_closedGamma33_iff_pencil]
    refine ⟨hx1 w hw, fun z₂ hz₂ ↦ ?_⟩
    obtain ⟨F, hFw, -⟩ := hF_all z₂ hz₂
    obtain ⟨h0, h1, h2⟩ := hFw w hw
    have hmem : tetrablockMap (F w) ∈ closedTetrablock :=
      ⟨F w, (structuredSingularValue_le_opNorm diagSubspace2 (F w)).trans (F.norm_le_one hw), rfl⟩
    have heq : tetrablockMap (F w) = gamma33PickSlice (x w) z₂ := by
      ext k; fin_cases k <;> assumption
    rw [heq, gamma33PickSlice_eq_swap] at hmem
    exact tetrablock_swap_mem_iff.mp hmem

end Papers.arxiv_2511_01648

